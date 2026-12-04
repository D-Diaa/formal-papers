/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTransfer
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlOddBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Prime All-Rank Exterior Classes via Parabolic Corestriction

Constructs the all-rank exterior generators `oddEGen N j ∈ H^{2r(j+1)-1}(GL_N(F); ZMod ℓ)` via
parabolic corestriction from `parabolicSubgroup F r N` and computes their exact torus restriction
`weylHom (ZMod ℓ) (N / r) r (PolyExtAlg.yGen j)`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–5.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 2. All-Rank Exterior Classes via Parabolic Corestriction -/

section OddParabolicExterior

variable (F : Type) [Field F] [Fintype F]
variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- Auxiliary parabolic class in `CohomologyRing (ZMod ℓ) (parabolicSubgroup F r N)` given by
`parabolicFst^* (oddBaseE) * parabolicSnd^* (oddCGen (N - r) (j - 1))`. -/
private def oddParabRingClass (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    groupCohomology.CohomologyRing (ZMod ℓ)
      (parabolicSubgroup F (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd) N) :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  have hrN : r ≤ N := by
    have hm_pos : 1 ≤ N / r := Nat.pos_of_ne_zero fun h0 ↦ by
      have := j.isLt; dsimp only [r] at h0; omega
    have h1 := Nat.div_mul_le_self N r
    nlinarith
  let a₁ := groupCohomology.cohomologyRingMap (k := ZMod ℓ) (parabolicFst (F := F) hrN)
    (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) _ (ZMod ℓ)) m : Type))
      (2 * r - 1) (oddBaseE F ℓ hodd hndvd))
  let a₂ := if hj : 0 < j.val then
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (parabolicSnd (F := F) hrN)
        (oddCGen F ℓ hodd hndvd (N - r) ⟨j.val - 1, by
          have h1 : N / r = (N - r) / r + 1 := by
            have hadd := Nat.add_div_right (N - r) (by omega : 0 < r)
            rw [Nat.sub_add_cancel hrN] at hadd
            exact hadd
          have hjlt : j.val < N / r := j.isLt
          change j.val - 1 < (N - r) / r
          omega⟩)
    else 1
  a₁ * a₂

private lemma oddParabRingClass_homogeneous (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ)
        (parabolicSubgroup F r N) (ZMod ℓ)) m : Type))
      (2 * r * (j.val + 1) - 1) (oddParabRingClass F ℓ hodd hndvd N j (2 * r * (j.val + 1) - 1)) =
      oddParabRingClass F ℓ hodd hndvd N j := by
  intro r
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  dsimp only [oddParabRingClass]
  by_cases hj : 0 < j.val
  · rw [dite_eq_left hj]
    have hj_lt : j.val - 1 < (N - r) / r := by
      have hjlt : j.val < N / r := j.isLt
      have hrN : r ≤ N := by
        have := Nat.div_mul_le_self N r; nlinarith
      have hadd := Nat.add_div_right (N - r) (by omega : 0 < r)
      rw [Nat.sub_add_cancel hrN] at hadd
      omega
    have hcg : oddCGen F ℓ hodd hndvd (N - r) ⟨j.val - 1, hj_lt⟩ =
        DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin (N - r)) F) (ZMod ℓ)) m : Type))
          (2 * r * j.val)
          (oddCGen F ℓ hodd hndvd (N - r) ⟨j.val - 1, hj_lt⟩ (2 * r * j.val)) := by
      ext k
      by_cases hk : k = 2 * r * j.val
      · subst hk; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hk]
        exact oddCGen_deg F ℓ hodd hndvd (N - r) ⟨j.val - 1, hj_lt⟩ k (by
          intro heq; apply hk; rw [heq]
          have : j.val - 1 + 1 = j.val := by omega
          rw [this])
    rw [hcg, groupCohomology.cohomologyRingMap_of, groupCohomology.cohomologyRingMap_of,
      DirectSum.of_mul_of]
    have hdeg : (2 * r - 1) + 2 * r * j.val = 2 * r * (j.val + 1) - 1 := by
      zify [show 1 ≤ 2 * r by omega, show 1 ≤ 2 * r * (j.val + 1) by nlinarith]; ring
    have hc : ∀ {u v : ℕ} (_h : u = v)
        (z : groupCohomology (Rep.trivial (ZMod ℓ) (parabolicSubgroup F r N) (ZMod ℓ)) u),
        DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ)
          (parabolicSubgroup F r N) (ZMod ℓ)) m : Type)) v
          ((DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ)
            (parabolicSubgroup F r N) (ZMod ℓ)) m : Type)) u z) v) =
        DirectSum.of _ u z := by
      rintro _ _ rfl z; rw [DirectSum.of_eq_same]
    exact hc hdeg _
  · rw [dite_eq_right hj, mul_one, groupCohomology.cohomologyRingMap_of]
    have hj0 : j.val = 0 := by omega
    have hdeg : 2 * r - 1 = 2 * r * (j.val + 1) - 1 := by rw [hj0]; simp
    have hc : ∀ {u v : ℕ} (_h : u = v)
        (z : groupCohomology (Rep.trivial (ZMod ℓ) (parabolicSubgroup F r N) (ZMod ℓ)) u),
        DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ)
          (parabolicSubgroup F r N) (ZMod ℓ)) m : Type)) v
          ((DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ)
            (parabolicSubgroup F r N) (ZMod ℓ)) m : Type)) u z) v) =
        DirectSum.of _ u z := by
      rintro _ _ rfl z; rw [DirectSum.of_eq_same]
    exact hc hdeg _

/-- **All-Rank Exterior Generator** `e_{(j+1)r} ∈ H^{2r(j+1)-1}(GL_N(F); ZMod ℓ)` obtained by
parabolic corestriction of `oddParabRingClass N j`. -/
def oddEGen (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let d := 2 * r * (j.val + 1) - 1
  DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod ℓ)) m : Type)) d
    (TauCeti.groupCohomology.corestriction (parabolicSubgroup F r N)
      (Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod ℓ)) d
      (oddParabRingClass F ℓ hodd hndvd N j d))

theorem oddEGen_deg (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ)
    (hd : d ≠
      2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) - 1) :
    oddEGen F ℓ hodd hndvd N j d = 0 := by
  unfold oddEGen
  exact DirectSum.of_eq_of_ne _ _ _ hd

/-- **Exact Torus Restriction of `oddEGen N j`**: restricts on `T_m` to
`weylHom (ZMod ℓ) m r (PolyExtAlg.yGen j)` ON THE NOSE! -/
theorem oddEGen_res_torus (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    let m := N / r
    let torE := torusCohomologyRingEquiv ℓ (oddTorusOrder F ℓ hndvd) m
      (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
    torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N)
        (oddEGen F ℓ hodd hndvd N j)) =
      weylHom (ZMod ℓ) m r (PolyExtAlg.yGen j) := by
  intro r m torE
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    have := j.isLt; dsimp only [m, r] at h0; omega
  have hm_le : m * r ≤ N := Nat.div_mul_le_self N r
  have hm_lt : N < (m + 1) * r := by
    have h1 := Nat.lt_div_mul_add (a := N) (b := r) (by omega)
    change N < m * r + r at h1
    nlinarith
  have hrN : r ≤ N := by nlinarith
  let n := oddTorusOrder F ℓ hndvd
  let P := parabolicSubgroup F r N
  let T := (oddTorusHom F ℓ hndvd N).range
  let d := 2 * r * (j.val + 1) - 1
  let eT : CyclicTorus n m ≃* T :=
    MulEquiv.ofBijective (oddTorusHom F ℓ hndvd N).rangeRestrict
      ⟨fun a b h ↦ by
        have h1 : oddTorusHom F ℓ hndvd N a = oddTorusHom F ℓ hndvd N b := congrArg Subtype.val h
        rw [oddTorusHom_eq_glExtToGlF, oddTorusHom_eq_glExtToGlF] at h1
        have h2 := glExtToGlF_injective F r hr m N hm_le h1
        funext i
        apply oddCyclicHom_injective F ℓ hndvd
        apply Units.ext
        have h3 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin m) _ ↦ M.1 i i) h2
        simpa [glDiagUnits_val] using h3,
      (oddTorusHom F ℓ hndvd N).rangeRestrict_surjective⟩
  let g : Fin m → T := fun i ↦
    eT (Pi.mulSingle i (oddZetaIncl F ℓ hndvd (cyclicGrpGen ℓ)))
  let s : Fin m → Matrix.GeneralLinearGroup (Fin N) F := fun i ↦
    glExtToGlF F r hr m N hm_le (glPermMat (Equiv.swap ⟨0, hm_pos⟩ i))
  have hT_comm : ∀ a b : T, a * b = b * a := fun a b ↦ by
    rw [← eT.apply_symm_apply a, ← eT.apply_symm_apply b, ← map_mul eT, ← map_mul eT,
      mul_comm (eT.symm a)]
  have hg_pow : ∀ i : Fin m, (g i) ^ ℓ = 1 := fun i ↦ by
    rw [← map_pow]
    have h1 : (Pi.mulSingle i (oddZetaIncl F ℓ hndvd (cyclicGrpGen ℓ)) :
        CyclicTorus n m) ^ ℓ = 1 := by
      funext k
      by_cases hki : k = i
      · subst hki; simp only [Pi.pow_apply, Pi.mulSingle_eq_same, Pi.one_apply, ← map_pow]
        have : cyclicGrpGen ℓ ^ ℓ = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [this, map_one]
      · simp [Pi.mulSingle_eq_of_ne hki]
    rw [h1, map_one]
  -- Explicit block-entry formula for `oddTorusHom t`:
  have he_inl : ∀ (p : Fin m × Fin r),
      (extBlockSplitEquiv r m N hm_le (Sum.inl p)).val = p.1.val * r + p.2.val :=
    extBlockSplitEquiv_inl_val r m N hm_le
  have he_inr : ∀ (t : Fin (N - m * r)),
      (extBlockSplitEquiv r m N hm_le (Sum.inr t)).val = m * r + t.val :=
    extBlockSplitEquiv_inr_val r m N hm_le
  have htor_mulVec : ∀ (t : CyclicTorus n m) (v : Fin N → F) (k : Fin N),
      ((oddTorusHom F ℓ hndvd N t).1.mulVec v) k =
        match (extBlockSplitEquiv r m N hm_le).symm k with
        | Sum.inl p =>
          ((extBlockHom F r hr (oddCyclicHom F ℓ hndvd (t p.1))).1.mulVec
            (fun y : Fin r ↦ v (extBlockSplitEquiv r m N hm_le (Sum.inl (p.1, y))))) p.2
        | Sum.inr _ => v k := fun t v k ↦ by
    rw [oddTorusHom_eq_glExtToGlF, glExtToGlF_val]
    let e := extBlockSplitEquiv r m N hm_le
    rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hsym_inl : ∀ p, (extBlockSplitEquiv
        (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd) N hm_le).symm
        (e (Sum.inl p)) = Sum.inl p := fun p ↦ e.symm_apply_apply (Sum.inl p)
    have hsym_inr : ∀ z, (extBlockSplitEquiv
        (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd) N hm_le).symm
        (e (Sum.inr z)) = Sum.inr z := fun z ↦ e.symm_apply_apply (Sum.inr z)
    simp_rw [hsym_inl, hsym_inr]
    change ∑ p : Fin m × Fin r, _ + ∑ z : Fin (N - m * r), _ = _
    cases hk : e.symm k with
    | inl p =>
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (N - m * r))))
          (fun z _ ↦ by simp [Matrix.fromBlocks]), add_zero,
        Fintype.sum_prod_type, Finset.sum_eq_single p.1]
      · simp [Matrix.mulVec, dotProduct, glDiagUnits_val, extBlockHom_val]; rfl
      · intro a _ ha
        exact Finset.sum_eq_zero fun y _ ↦ by simp [glDiagUnits_val, Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    | inr z =>
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m × Fin r)))
          (fun p _ ↦ by simp [Matrix.fromBlocks]), zero_add,
        Finset.sum_eq_single z]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, one_mul]
        have : e (Sum.inr z) = k := by rw [← hk, e.apply_symm_apply]
        rw [this]
      · intro w _ hw; simp [Matrix.fromBlocks, Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hgi_zeta : ∀ i : Fin m,
      oddCyclicHom F ℓ hndvd ((Pi.mulSingle i (oddZetaIncl F ℓ hndvd (cyclicGrpGen ℓ)) :
        CyclicTorus n m) i) = oddZeta F ℓ hndvd := fun i ↦ by
    have : Fact (1 < ℓ) := ⟨hℓ.out.one_lt⟩
    rw [Pi.mulSingle_eq_same, oddCyclicHom_oddZetaIncl,
      show (Multiplicative.toAdd (cyclicGrpGen ℓ)).val = 1 from ZMod.val_one ℓ, pow_one]
  have hgi_one : ∀ (i a : Fin m), a ≠ i →
      oddCyclicHom F ℓ hndvd ((Pi.mulSingle i (oddZetaIncl F ℓ hndvd (cyclicGrpGen ℓ)) :
        CyclicTorus n m) a) = 1 := fun i a hne ↦ by
    rw [Pi.mulSingle_eq_of_ne hne, map_one]
  have hmem_blk_iff : ∀ (i : Fin m) (k : Fin N),
      (i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r) ↔
        ∃ y : Fin r, (extBlockSplitEquiv r m N hm_le).symm k = Sum.inl (i, y) := fun i k ↦ by
    let e := extBlockSplitEquiv r m N hm_le
    constructor
    · rintro ⟨hlo, hhi⟩
      have hmul : (i.val + 1) * r = i.val * r + r := by ring
      refine ⟨⟨k.val - i.val * r, by omega⟩, e.injective ?_⟩
      rw [e.apply_symm_apply]; apply Fin.ext; rw [he_inl]; dsimp only; omega
    · rintro ⟨y, hy⟩
      have hk : k = e (Sum.inl (i, y)) := by rw [← hy, e.apply_symm_apply]
      rw [hk, he_inl]; have := y.isLt; constructor <;> nlinarith
  have hg_out : ∀ (i : Fin m) (v : Fin N → F) (k : Fin N),
      ¬ (i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r) →
        ((g i).1.1.mulVec v) k = v k := fun i v k hnot ↦ by
    change ((oddTorusHom F ℓ hndvd N _).1.mulVec v) k = v k
    rw [htor_mulVec]
    cases hk : (extBlockSplitEquiv r m N hm_le).symm k with
    | inr _ => rfl
    | inl p =>
      dsimp only
      have hne : p.1 ≠ i := fun h ↦ hnot ((hmem_blk_iff i k).mpr ⟨p.2, h ▸ hk⟩)
      rw [hgi_one i p.1 hne, map_one, Units.val_one, Matrix.one_mulVec]
      have : extBlockSplitEquiv r m N hm_le (Sum.inl (p.1, p.2)) = k := by
        rw [← hk, (extBlockSplitEquiv r m N hm_le).apply_symm_apply]
      rw [this]
  have hg_in : ∀ (i : Fin m) (v : Fin N → F) (k : Fin N),
      (i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r) →
        ((g i).1.1.mulVec v) k =
          ((g i).1.1.mulVec (fun z ↦
            if i.val * r ≤ z.val ∧ z.val < (i.val + 1) * r then v z else 0)) k := fun i v k hin ↦ by
    change ((oddTorusHom F ℓ hndvd N _).1.mulVec v) k =
      ((oddTorusHom F ℓ hndvd N _).1.mulVec _) k
    rw [htor_mulVec, htor_mulVec]
    rcases (hmem_blk_iff i k).mp hin with ⟨y, hy⟩
    rw [hy]
    dsimp only
    congr 2; funext y'
    have hy'_in : i.val * r ≤ (extBlockSplitEquiv r m N hm_le (Sum.inl (i, y'))).val ∧
        (extBlockSplitEquiv r m N hm_le (Sum.inl (i, y'))).val < (i.val + 1) * r :=
      (hmem_blk_iff i _).mpr ⟨y', (extBlockSplitEquiv r m N hm_le).symm_apply_apply _⟩
    rw [ite_eq_left hy'_in]
  -- Transport `extBlockHom_irred_of_adamsOrder` to `blockCoordSubspace F r N i.val`!
  have hirred_base := extBlockHom_irred_of_adamsOrder F hndvd (oddZeta F ℓ hndvd)
    (orderOf_oddZeta F ℓ hndvd)
  have hg_nofix : ∀ (i : Fin m) (v : Fin N → F),
      v ∈ blockCoordSubspace F r N i.val → v ≠ 0 → ((g i).1.1.mulVec v) ≠ v :=
      fun i v hv hne hfix ↦ by
    let vB : Fin r → F := fun y ↦ v (extBlockSplitEquiv r m N hm_le (Sum.inl (i, y)))
    have hvB_fix : (extBlockHom F r hr (oddZeta F ℓ hndvd)).1.mulVec vB = vB := by
      funext y
      have h1 := congrFun hfix (extBlockSplitEquiv r m N hm_le (Sum.inl (i, y)))
      change ((oddTorusHom F ℓ hndvd N _).1.mulVec v) _ = _ at h1
      rw [htor_mulVec, (extBlockSplitEquiv r m N hm_le).symm_apply_apply] at h1
      dsimp only at h1
      rw [hgi_zeta i] at h1
      exact h1
    have hvB0 : vB = 0 := hirred_base.1 vB hvB_fix
    apply hne; funext k
    by_cases hk : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
    · rcases (hmem_blk_iff i k).mp hk with ⟨y, hy⟩
      have hk_eq : k = extBlockSplitEquiv r m N hm_le (Sum.inl (i, y)) := by
        rw [← hy, (extBlockSplitEquiv r m N hm_le).apply_symm_apply]
      rw [hk_eq]; exact congrFun hvB0 y
    · exact mem_blockCoordSubspace_iff.mp hv k hk
  have hg_irred : ∀ (i : Fin m) (U : Submodule F (Fin N → F)),
      U ≤ blockCoordSubspace F r N i.val →
      (∀ v ∈ U, (g i).1.1.mulVec v ∈ U) →
      (∃ v ∈ U, v ≠ 0) → U = blockCoordSubspace F r N i.val :=
      fun i U hUle hUinv ⟨v₀, hv₀U, hv₀ne⟩ ↦ by
    let projB : (Fin N → F) →ₗ[F] (Fin r → F) :=
      { toFun := fun v y ↦ v (extBlockSplitEquiv r m N hm_le (Sum.inl (i, y)))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let UB : Submodule F (Fin r → F) := U.map projB
    have hUB_inv : ∀ w ∈ UB, (extBlockHom F r hr (oddZeta F ℓ hndvd)).1.mulVec w ∈ UB := by
      rintro _ ⟨v, hvU, rfl⟩
      refine ⟨(g i).1.1.mulVec v, hUinv v hvU, ?_⟩
      funext y
      change ((oddTorusHom F ℓ hndvd N _).1.mulVec v) _ = _
      rw [htor_mulVec, (extBlockSplitEquiv r m N hm_le).symm_apply_apply]
      dsimp only
      rw [hgi_zeta i]
      rfl
    have hUB_ne : ∃ w ∈ UB, w ≠ 0 := by
      refine ⟨projB v₀, ⟨v₀, hv₀U, rfl⟩, fun h0 ↦ hv₀ne (funext fun k ↦ ?_)⟩
      by_cases hk : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
      · rcases (hmem_blk_iff i k).mp hk with ⟨y, hy⟩
        have hk_eq : k = extBlockSplitEquiv r m N hm_le (Sum.inl (i, y)) := by
          rw [← hy, (extBlockSplitEquiv r m N hm_le).apply_symm_apply]
        rw [hk_eq]; exact congrFun h0 y
      · exact mem_blockCoordSubspace_iff.mp (hUle hv₀U) k hk
    have hUB_top : UB = ⊤ := hirred_base.2 UB hUB_inv hUB_ne
    refine le_antisymm hUle fun v hv ↦ ?_
    have hmem : projB v ∈ UB := by rw [hUB_top]; trivial
    rcases hmem with ⟨u, huU, huv⟩
    have heq : u = v := funext fun k ↦ by
      by_cases hk : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
      · rcases (hmem_blk_iff i k).mp hk with ⟨y, hy⟩
        have hk_eq : k = extBlockSplitEquiv r m N hm_le (Sum.inl (i, y)) := by
          rw [← hy, (extBlockSplitEquiv r m N hm_le).apply_symm_apply]
        rw [hk_eq]; exact congrFun huv y
      · rw [mem_blockCoordSubspace_iff.mp (hUle huU) k hk, mem_blockCoordSubspace_iff.mp hv k hk]
    rwa [← heq]
  have hs_mulVec : ∀ (i : Fin m) (v : Fin N → F) (k : Fin N),
      ((s i).1.mulVec v) k =
        match (extBlockSplitEquiv r m N hm_le).symm k with
        | Sum.inl p => v (extBlockSplitEquiv r m N hm_le
            (Sum.inl (Equiv.swap ⟨0, hm_pos⟩ i p.1, p.2)))
        | Sum.inr _ => v k := fun i v k ↦ by
    let e := extBlockSplitEquiv r m N hm_le
    dsimp only [s]
    rw [glExtToGlF_val, glPermMat_val, Matrix.mulVec, dotProduct, ← e.sum_comp,
      Fintype.sum_sum_type]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hsym_inl : ∀ p, (extBlockSplitEquiv r m N hm_le).symm (e (Sum.inl p)) = Sum.inl p :=
      fun p ↦ e.symm_apply_apply (Sum.inl p)
    have hsym_inr : ∀ z, (extBlockSplitEquiv r m N hm_le).symm (e (Sum.inr z)) = Sum.inr z :=
      fun z ↦ e.symm_apply_apply (Sum.inr z)
    simp_rw [hsym_inl, hsym_inr]
    change ∑ p : Fin m × Fin r, _ + ∑ z : Fin (N - m * r), _ = _
    cases hk : e.symm k with
    | inl p =>
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (N - m * r))))
          (fun z _ ↦ by simp [Matrix.fromBlocks]), add_zero,
        Fintype.sum_prod_type, Finset.sum_eq_single (Equiv.swap ⟨0, hm_pos⟩ i p.1)]
      · rw [Finset.sum_eq_single p.2]
        · rw [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, monomialMatrix_apply]
          simp; rfl
        · intro y _ hy
          rw [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, monomialMatrix_apply]
          simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        have hne : p.1 ≠ Equiv.swap ⟨0, hm_pos⟩ i a := fun heq ↦
          ha (by rw [heq, Equiv.swap_apply_self])
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, monomialMatrix_apply]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    | inr z =>
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m × Fin r)))
          (fun p _ ↦ by simp [Matrix.fromBlocks]), zero_add,
        Finset.sum_eq_single z]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, one_mul]
        have : e (Sum.inr z) = k := by rw [← hk, e.apply_symm_apply]
        rw [this]
      · intro w _ hw; simp [Matrix.fromBlocks, Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hs_map : ∀ (i : Fin m) (v : Fin N → F),
      (s i).1.mulVec v ∈ blockCoordSubspace F r N i.val ↔ v ∈ stdCoordSubspace F r N := fun i v ↦ by
    rw [mem_blockCoordSubspace_iff, mem_stdCoordSubspace_iff]
    have hstd_iff : ∀ k : Fin N, k.val < r ↔
        ∃ y : Fin r, (extBlockSplitEquiv r m N hm_le).symm k = Sum.inl (⟨0, hm_pos⟩, y) :=
      fun k ↦ by have := hmem_blk_iff ⟨0, hm_pos⟩ k; simpa using this
    constructor
    · intro h k hk
      cases hks : (extBlockSplitEquiv r m N hm_le).symm k with
      | inr z =>
        have hnot_i : ¬ (i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r) := fun hin ↦ by
          rcases (hmem_blk_iff i k).mp hin with ⟨y, hy⟩; rw [hks] at hy; cases hy
        have hv0 := h k hnot_i
        rwa [hs_mulVec, hks] at hv0
      | inl p =>
        have hp_ne0 : p.1 ≠ ⟨0, hm_pos⟩ := fun h0 ↦ by
          have := (hstd_iff k).mpr ⟨p.2, h0 ▸ hks⟩; omega
        let k' := extBlockSplitEquiv r m N hm_le (Sum.inl (Equiv.swap ⟨0, hm_pos⟩ i p.1, p.2))
        have hnot_i : ¬ (i.val * r ≤ k'.val ∧ k'.val < (i.val + 1) * r) := fun hin ↦ by
          rcases (hmem_blk_iff i k').mp hin with ⟨y, hy⟩
          rw [(extBlockSplitEquiv r m N hm_le).symm_apply_apply] at hy
          have heq := congrArg (fun z : (Fin m × Fin r) ⊕ _ ↦ z) hy
          simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
          exact hp_ne0 (by
            have := congrArg (Equiv.swap ⟨0, hm_pos⟩ i) heq.1
            simpa using this)
        have hv0 := h k' hnot_i
        rw [hs_mulVec, (extBlockSplitEquiv r m N hm_le).symm_apply_apply] at hv0
        dsimp only at hv0
        rw [Equiv.swap_apply_self] at hv0
        have hk_eq : extBlockSplitEquiv r m N hm_le (Sum.inl p) = k := by
          rw [← hks, (extBlockSplitEquiv r m N hm_le).apply_symm_apply]
        rwa [hk_eq] at hv0
    · intro h k hnot_i
      rw [hs_mulVec]
      cases hks : (extBlockSplitEquiv r m N hm_le).symm k with
      | inr z =>
        apply h k
        have : k = extBlockSplitEquiv r m N hm_le (Sum.inr z) := by
          rw [← hks, (extBlockSplitEquiv r m N hm_le).apply_symm_apply]
        rw [this, he_inr]; nlinarith
      | inl p =>
        have hp_nei : p.1 ≠ i := fun hi ↦ hnot_i ((hmem_blk_iff i k).mpr ⟨p.2, hi ▸ hks⟩)
        have hsw_ne0 : Equiv.swap ⟨0, hm_pos⟩ i p.1 ≠ ⟨0, hm_pos⟩ := fun h0 ↦
          hp_nei (by have := congrArg (Equiv.swap ⟨0, hm_pos⟩ i) h0; simpa using this)
        apply h
        rw [he_inl]
        have hpos : 1 ≤ (Equiv.swap ⟨0, hm_pos⟩ i p.1).val :=
          Nat.pos_of_ne_zero fun h0 ↦ hsw_ne0 (Fin.ext h0)
        nlinarith
  have hs_conj_tor : ∀ (i : Fin m) (t : CyclicTorus n m),
      (s i)⁻¹ * oddTorusHom F ℓ hndvd N t * s i =
        oddTorusHom F ℓ hndvd N (cyclicTorusPermHom n m (Equiv.swap ⟨0, hm_pos⟩ i) t) :=
      fun i t ↦ by
    dsimp only [s]
    rw [oddTorusHom_eq_glExtToGlF, oddTorusHom_eq_glExtToGlF, ← map_inv, ← map_mul, ← map_mul,
      glPermMat_conj_glDiagUnits]
    simp only [cyclicTorusPermHom_apply]
    rfl
  have hT_stab : ∀ (i : Fin m) (t : T), (s i)⁻¹ * t.1 * s i ∈ P := fun i t ↦ by
    have ht_eq : t.1 = oddTorusHom F ℓ hndvd N (eT.symm t) := by
      change t.1 = (eT (eT.symm t)).1; rw [eT.apply_symm_apply]
    rw [ht_eq, hs_conj_tor, mem_parabolicSubgroup_iff]
    intro a b ha hb
    have hmv : ((oddTorusHom F ℓ hndvd N
          (cyclicTorusPermHom n m (Equiv.swap ⟨0, hm_pos⟩ i) (eT.symm t))).1.mulVec
          (Pi.single b (1 : F))) a =
        (oddTorusHom F ℓ hndvd N
          (cyclicTorusPermHom n m (Equiv.swap ⟨0, hm_pos⟩ i) (eT.symm t))).1 a b := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hmv, htor_mulVec]
    cases ha_s : (extBlockSplitEquiv r m N hm_le).symm a with
    | inr z =>
      dsimp only
      have hab : a ≠ b := fun h ↦ by omega
      simp [Pi.single_eq_of_ne hab]
    | inl p =>
      dsimp only
      have hp_ne0 : p.1 ≠ ⟨0, hm_pos⟩ := fun h0 ↦ by
        have ha_eq : a = extBlockSplitEquiv r m N hm_le (Sum.inl p) := by
          rw [← ha_s, (extBlockSplitEquiv r m N hm_le).apply_symm_apply]
        rw [ha_eq, he_inl, h0] at ha; have := p.2.isLt; simp at ha; omega
      have hzero : (fun y : Fin r ↦ (Pi.single b (1 : F) : Fin N → F)
          (extBlockSplitEquiv r m N hm_le (Sum.inl (p.1, y)))) = 0 := by
        funext y
        have hne : extBlockSplitEquiv r m N hm_le (Sum.inl (p.1, y)) ≠ b := fun h ↦ by
          have hv := congrArg Fin.val h; rw [he_inl] at hv
          have hp1 : 1 ≤ p.1.val := Nat.pos_of_ne_zero fun h0 ↦ hp_ne0 (Fin.ext h0)
          nlinarith
        simp [Pi.single_eq_of_ne hne]
      rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
  -- Apply `GlCohomTransfer.res_parabolic_corestriction_eq_sum`!
  have hcore := res_parabolic_corestriction_eq_sum (F := F) ℓ hr hrN hm_le hm_lt T hT_comm g hg_pow
    hg_out hg_in hg_nofix hg_irred s hs_map hT_stab d (oddParabRingClass F ℓ hodd hndvd N j d)
  -- Pull back along `eT : CyclicTorus n m ≃* T` and convert to `CohomologyRing`:
  have hfacT : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N) =
      (groupCohomology.cohomologyRingMap (k := ZMod ℓ) eT.toMonoidHom).comp
        (groupCohomology.cohomologyRingMap (k := ZMod ℓ) T.subtype) := by
    rw [← groupCohomology.cohomologyRingMap_comp]; congr 1
  have hres_ring : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N)
      (oddEGen F ℓ hodd hndvd N j) =
      ∑ i : Fin m,
        groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          ({ toFun := fun t : CyclicTorus n m ↦
              ⟨(s i)⁻¹ * oddTorusHom F ℓ hndvd N t * s i, hT_stab i (eT t)⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : CyclicTorus n m →* P)
          (oddParabRingClass F ℓ hodd hndvd N j) := by
    rw [hfacT, AlgHom.comp_apply]
    unfold oddEGen
    rw [groupCohomology.cohomologyRingMap_of]
    have hcongrT : groupCohomology.map (A := Rep.trivial (ZMod ℓ) _ (ZMod ℓ)) T.subtype
        (𝟙 (Rep.trivial (ZMod ℓ) T (ZMod ℓ))) d =
        groupCohomology.map (A := Rep.trivial (ZMod ℓ) _ (ZMod ℓ)) T.subtype
          (𝟙 (Rep.res T.subtype (Rep.trivial (ZMod ℓ) _ (ZMod ℓ)))) d :=
      groupCohomology.map_congr rfl rfl d
    have hval : groupCohomology.map (A := Rep.trivial (ZMod ℓ) _ (ZMod ℓ)) T.subtype
        (𝟙 (Rep.trivial (ZMod ℓ) T (ZMod ℓ))) d
          (TauCeti.groupCohomology.corestriction P (Rep.trivial (ZMod ℓ) _ (ZMod ℓ)) d
            (oddParabRingClass F ℓ hodd hndvd N j d)) =
        ∑ i : Fin m, groupCohomology.map (A := Rep.trivial (ZMod ℓ) P (ZMod ℓ))
          ({ toFun := fun t : T ↦ ⟨(s i)⁻¹ * t.1 * s i, hT_stab i t⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : T →* P)
          (𝟙 (Rep.trivial (ZMod ℓ) T (ZMod ℓ))) d
          (oddParabRingClass F ℓ hodd hndvd N j d) := by
      refine ((ConcreteCategory.congr_hom hcongrT _).trans hcore).trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl d) _
    rw [hval, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let φ₁ : T →* P :=
      { toFun := fun t ↦ ⟨(s i)⁻¹ * t.1 * s i, hT_stab i t⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    let φ₂ : CyclicTorus n m →* P :=
      { toFun := fun t ↦ ⟨(s i)⁻¹ * oddTorusHom F ℓ hndvd N t * s i, hT_stab i (eT t)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    have hL : DirectSum.of (fun k ↦ (groupCohomology (Rep.trivial (ZMod ℓ) T (ZMod ℓ)) k : Type)) d
        (groupCohomology.map φ₁ (𝟙 (Rep.trivial (ZMod ℓ) T (ZMod ℓ))) d
          (oddParabRingClass F ℓ hodd hndvd N j d)) =
        groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ₁
          (oddParabRingClass F ℓ hodd hndvd N j) := by
      conv_rhs => rw [← oddParabRingClass_homogeneous F ℓ hodd hndvd N j]
      exact (groupCohomology.cohomologyRingMap_of (k := ZMod ℓ) φ₁ d _).symm
    change groupCohomology.cohomologyRingMap (k := ZMod ℓ) eT.toMonoidHom
      (DirectSum.of (fun k ↦ (groupCohomology (Rep.trivial (ZMod ℓ) T (ZMod ℓ)) k : Type)) d
        (groupCohomology.map φ₁ (𝟙 (Rep.trivial (ZMod ℓ) T (ZMod ℓ))) d
          (oddParabRingClass F ℓ hodd hndvd N j d))) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ₂ (oddParabRingClass F ℓ hodd hndvd N j)
    rw [hL, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
    congr 1
  -- Compute each summand `i : Fin m` in `PolyExtAlg (ZMod ℓ) m`!
  rw [hres_ring, map_sum]
  have hterm : ∀ i : Fin m,
      torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          ({ toFun := fun t : CyclicTorus n m ↦
              ⟨(s i)⁻¹ * oddTorusHom F ℓ hndvd N t * s i, hT_stab i (eT t)⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : CyclicTorus n m →* P)
          (oddParabRingClass F ℓ hodd hndvd N j)) =
        PolyExtAlg.polyIncl (MvPolynomial.aeval
          (fun a : Fin m ↦ (MvPolynomial.X a : MvPolynomial (Fin m) (ZMod ℓ)) ^ r)
          (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) (ZMod ℓ) (j.val + 1)))) *
          weylPowerHom (ZMod ℓ) m r (PolyExtAlg.yGen i) := fun i ↦ by
    let φi : CyclicTorus n m →* P :=
      { toFun := fun t ↦ ⟨(s i)⁻¹ * oddTorusHom F ℓ hndvd N t * s i, hT_stab i (eT t)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    -- Identify `parabolicFst ∘ φi = oddBaseHom ∘ eval i`!
    have hfst_eq : (parabolicFst (F := F) hrN).comp φi =
        (oddBaseHom F ℓ hndvd).comp (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i) := by
      ext t a b
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, parabolicFst_val_apply,
        Pi.evalMonoidHom_apply, oddBaseHom_apply]
      have hφ_val : (φi t).1 = (s i)⁻¹ * oddTorusHom F ℓ hndvd N t * s i := rfl
      rw [hφ_val, hs_conj_tor]
      have ha_eq : (⟨a.val, lt_of_lt_of_le a.isLt hrN⟩ : Fin N) =
          extBlockSplitEquiv r m N hm_le (Sum.inl (⟨0, hm_pos⟩, a)) := by
        apply Fin.ext; rw [he_inl]; simp
      have hb_eq : (⟨b.val, lt_of_lt_of_le b.isLt hrN⟩ : Fin N) =
          extBlockSplitEquiv r m N hm_le (Sum.inl (⟨0, hm_pos⟩, b)) := by
        apply Fin.ext; rw [he_inl]; simp
      have hmv := htor_mulVec (cyclicTorusPermHom n m (Equiv.swap ⟨0, hm_pos⟩ i) t)
        (Pi.single ⟨b.val, lt_of_lt_of_le b.isLt hrN⟩ (1 : F))
        ⟨a.val, lt_of_lt_of_le a.isLt hrN⟩
      have hlhs : ((oddTorusHom F ℓ hndvd N
            (cyclicTorusPermHom n m (Equiv.swap ⟨0, hm_pos⟩ i) t)).1.mulVec
            (Pi.single ⟨b.val, lt_of_lt_of_le b.isLt hrN⟩ (1 : F)))
          ⟨a.val, lt_of_lt_of_le a.isLt hrN⟩ =
          (oddTorusHom F ℓ hndvd N (cyclicTorusPermHom n m (Equiv.swap ⟨0, hm_pos⟩ i) t)).1
            ⟨a.val, lt_of_lt_of_le a.isLt hrN⟩ ⟨b.val, lt_of_lt_of_le b.isLt hrN⟩ := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hlhs, hmv, ha_eq, (extBlockSplitEquiv r m N hm_le).symm_apply_apply]
      dsimp only
      have hvec : (fun y : Fin r ↦ (Pi.single ⟨b.val, lt_of_lt_of_le b.isLt hrN⟩ (1 : F) :
            Fin N → F) (extBlockSplitEquiv r m N hm_le (Sum.inl (⟨0, hm_pos⟩, y)))) =
          Pi.single b (1 : F) := by
        funext y
        by_cases hyb : y = b
        · subst hyb; rw [← hb_eq]; simp
        · have hne : extBlockSplitEquiv r m N hm_le (Sum.inl (⟨0, hm_pos⟩, y)) ≠
              ⟨b.val, lt_of_lt_of_le b.isLt hrN⟩ := fun h ↦ by
            have hv := congrArg Fin.val h
            rw [he_inl] at hv
            exact hyb (Fin.ext (by simpa using hv))
          simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hyb]
      rw [hvec]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, cyclicTorusPermHom_apply]
      rfl
    -- Identify `parabolicSnd ∘ φi = oddTorusHom (N - r) ∘ dropCoord i`!
    have hm_sub : (N - r) / r = m - 1 := by
      have hadd := Nat.add_div_right (N - r) (by omega : 0 < r)
      rw [Nat.sub_add_cancel hrN] at hadd
      dsimp only [m]
      omega
    let embDrop : Fin ((N - r) / r) ↪ Fin m :=
      ⟨fun k ↦ Equiv.swap ⟨0, hm_pos⟩ i ⟨k.val + 1, by have := k.isLt; omega⟩,
        fun a b hab ↦ Fin.ext <| by
          have := (Equiv.swap ⟨0, hm_pos⟩ i).injective hab
          have := congrArg Fin.val this; dsimp only at this; omega⟩
    let dropTor : CyclicTorus n m →* CyclicTorus n ((N - r) / r) :=
      MonoidHom.pi fun k ↦ Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) (embDrop k)
    have hsnd_eq : (parabolicSnd (F := F) hrN).comp φi =
        (oddTorusHom F ℓ hndvd (N - r)).comp dropTor := by
      ext t a b
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, parabolicSnd_val_apply]
      have hφ_val : (φi t).1 = (s i)⁻¹ * oddTorusHom F ℓ hndvd N t * s i := rfl
      have ha_comm : (⟨r + a.val, by have := a.isLt; omega⟩ : Fin N) =
          ⟨a.val + r, by have := a.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      have hb_comm : (⟨r + b.val, by have := b.isLt; omega⟩ : Fin N) =
          ⟨b.val + r, by have := b.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hφ_val, hs_conj_tor, ha_comm, hb_comm]
      have hdiv_le : ((N - r) / r) * r ≤ N - r := Nat.div_mul_le_self (N - r) r
      have hmvL := htor_mulVec (cyclicTorusPermHom n m (Equiv.swap ⟨0, hm_pos⟩ i) t)
        (Pi.single ⟨b.val + r, by have := b.isLt; omega⟩ (1 : F))
        ⟨a.val + r, by have := a.isLt; omega⟩
      have hlhs : ((oddTorusHom F ℓ hndvd N
            (cyclicTorusPermHom n m (Equiv.swap ⟨0, hm_pos⟩ i) t)).1.mulVec
            (Pi.single ⟨b.val + r, by have := b.isLt; omega⟩ (1 : F)))
          ⟨a.val + r, by have := a.isLt; omega⟩ =
          (oddTorusHom F ℓ hndvd N (cyclicTorusPermHom n m (Equiv.swap ⟨0, hm_pos⟩ i) t)).1
            ⟨a.val + r, by have := a.isLt; omega⟩ ⟨b.val + r, by have := b.isLt; omega⟩ := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hlhs, hmvL]
      -- Compute RHS similarly via `oddTorusHom_eq_glExtToGlF`:
      rw [oddTorusHom_eq_glExtToGlF, glExtToGlF_val]
      have hmr_eq : m * r = ((N - r) / r) * r + r := by
        rw [hm_sub, Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
      have he_shift : ∀ c : Fin (N - r),
          (extBlockSplitEquiv r m N hm_le).symm ⟨c.val + r, by have := c.isLt; omega⟩ =
            match (extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le).symm c with
            | Sum.inl p => Sum.inl (⟨p.1.val + 1, by have := p.1.isLt; omega⟩, p.2)
            | Sum.inr z => Sum.inr ⟨z.val, by have := z.isLt; omega⟩ := fun c ↦ by
        apply (extBlockSplitEquiv r m N hm_le).injective
        rw [(extBlockSplitEquiv r m N hm_le).apply_symm_apply]
        cases hc : (extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le).symm c with
        | inl p =>
          have hc_eq : c = extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le (Sum.inl p) := by
            rw [← hc, (extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le).apply_symm_apply]
          apply Fin.ext; dsimp only; rw [he_inl, hc_eq, extBlockSplitEquiv_inl_val]
          dsimp only; ring
        | inr z =>
          have hc_eq : c = extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le (Sum.inr z) := by
            rw [← hc, (extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le).apply_symm_apply]
          apply Fin.ext; dsimp only; rw [he_inr, hc_eq, extBlockSplitEquiv_inr_val]
          dsimp only; omega
      rw [he_shift a]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      cases ha' : (extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le).symm a with
      | inr za =>
        dsimp only
        cases hb' : (extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le).symm b with
        | inl pb =>
          have hne : (⟨a.val + r, by have := a.isLt; omega⟩ : Fin N) ≠
              ⟨b.val + r, by have := b.isLt; omega⟩ := fun h ↦ by
            have hab : a = b := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
            rw [hab, hb'] at ha'; cases ha'
          simp [Pi.single_eq_of_ne hne, Matrix.fromBlocks]
        | inr zb =>
          have hiff : (⟨a.val + r, by have := a.isLt; omega⟩ : Fin N) =
              ⟨b.val + r, by have := b.isLt; omega⟩ ↔ za = zb := by
            constructor
            · intro h
              have hab : a = b := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
              rw [hab, hb'] at ha'; exact (Sum.inr.inj ha').symm
            · intro h; subst h
              have hab : a = b :=
                (extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le).symm.injective
                  (ha'.trans hb'.symm)
              rw [hab]
          by_cases h : za = zb
          · rw [hiff.mpr h, Pi.single_eq_same]; simp [Matrix.fromBlocks, h]
          · rw [Pi.single_eq_of_ne (mt hiff.mp h)]; simp [Matrix.fromBlocks, h]
      | inl pa =>
        dsimp only
        cases hb' : (extBlockSplitEquiv r ((N - r) / r) (N - r) hdiv_le).symm b with
        | inr zb =>
          have hzero : (fun y : Fin r ↦ (Pi.single ⟨b.val + r, by have := b.isLt; omega⟩ (1 : F) :
              Fin N → F) (extBlockSplitEquiv r m N hm_le
                (Sum.inl (⟨pa.1.val + 1, by have := pa.1.isLt; omega⟩, y)))) = 0 := by
            funext y
            have hne : extBlockSplitEquiv r m N hm_le
                (Sum.inl (⟨pa.1.val + 1, by have := pa.1.isLt; omega⟩, y)) ≠
                ⟨b.val + r, by have := b.isLt; omega⟩ := fun h ↦ by
              have hsym := congrArg (extBlockSplitEquiv r m N hm_le).symm h
              rw [(extBlockSplitEquiv r m N hm_le).symm_apply_apply, he_shift b, hb'] at hsym
              cases hsym
            simp [Pi.single_eq_of_ne hne]
          rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]; simp [Matrix.fromBlocks]
        | inl pb =>
          by_cases hpab : pa.1 = pb.1
          · have hvec : (fun y : Fin r ↦ (Pi.single ⟨b.val + r, by have := b.isLt; omega⟩ (1 : F) :
                  Fin N → F) (extBlockSplitEquiv r m N hm_le
                    (Sum.inl (⟨pa.1.val + 1, by have := pa.1.isLt; omega⟩, y)))) =
                Pi.single pb.2 (1 : F) := by
              funext y
              by_cases hy : y = pb.2
              · subst hy
                have heq : extBlockSplitEquiv r m N hm_le
                    (Sum.inl (⟨pa.1.val + 1, by have := pa.1.isLt; omega⟩, pb.2)) =
                    ⟨b.val + r, by have := b.isLt; omega⟩ :=
                  (extBlockSplitEquiv r m N hm_le).symm.injective (by
                    rw [(extBlockSplitEquiv r m N hm_le).symm_apply_apply, he_shift b, hb']
                    dsimp only
                    congr 1
                    exact Prod.ext (Fin.ext (by dsimp only; rw [hpab])) rfl)
                rw [heq]; simp
              · have hne : extBlockSplitEquiv r m N hm_le
                    (Sum.inl (⟨pa.1.val + 1, by have := pa.1.isLt; omega⟩, y)) ≠
                    ⟨b.val + r, by have := b.isLt; omega⟩ := fun h ↦ by
                  have hsym := congrArg (extBlockSplitEquiv r m N hm_le).symm h
                  rw [(extBlockSplitEquiv r m N hm_le).symm_apply_apply, he_shift b, hb'] at hsym
                  exact hy (congrArg Prod.snd (Sum.inl.inj hsym))
                simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hy]
            rw [hvec]
            simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.fromBlocks, glDiagUnits_val,
              extBlockHom_val, cyclicTorusPermHom_apply, dropTor, embDrop, hpab]
            rfl
          · have hzero : (fun y : Fin r ↦ (Pi.single ⟨b.val + r, by have := b.isLt; omega⟩ (1 : F) :
                Fin N → F) (extBlockSplitEquiv r m N hm_le
                  (Sum.inl (⟨pa.1.val + 1, by have := pa.1.isLt; omega⟩, y)))) = 0 := by
              funext y
              have hne : extBlockSplitEquiv r m N hm_le
                  (Sum.inl (⟨pa.1.val + 1, by have := pa.1.isLt; omega⟩, y)) ≠
                  ⟨b.val + r, by have := b.isLt; omega⟩ := fun h ↦ by
                have hsym := congrArg (extBlockSplitEquiv r m N hm_le).symm h
                rw [(extBlockSplitEquiv r m N hm_le).symm_apply_apply, he_shift b, hb'] at hsym
                have h1 := congrArg (fun p : Fin m × Fin r ↦ p.1.val) (Sum.inl.inj hsym)
                dsimp only at h1; exact hpab (Fin.ext (by omega))
              simp [Pi.single_eq_of_ne hne]
            rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
            simp [Matrix.fromBlocks, glDiagUnits_val, hpab]
    -- Now compute `torE.symm (φi^* (oddParabRingClass N j))`!
    unfold oddParabRingClass
    rw [map_mul, map_mul, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hfst_eq,
      groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, oddBaseE_res_cyclic]
    have ha1 : torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i)
          (cyclicCohomologyRingEquivPolyExt ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
            (weylPowerHom (ZMod ℓ) 1 r (PolyExtAlg.yGen 0)))) =
        weylPowerHom (ZMod ℓ) m r (PolyExtAlg.yGen i) := by
      apply torE.injective
      rw [torE.apply_symm_apply, weylPowerHom_yGen, weylPowerHom_yGen, map_pow PolyExtAlg.polyIncl,
        map_pow PolyExtAlg.polyIncl, ← PolyExtAlg.xGen_eq_polyIncl, ← PolyExtAlg.xGen_eq_polyIncl,
        map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        cyclicCohomologyRingEquivPolyExt_xGen, cyclicCohomologyRingEquivPolyExt_yGen,
        torusCohomologyRingEquiv_xGen, torusCohomologyRingEquiv_yGen]
    rw [ha1]
    -- Compute `a₂`:
    have hpderiv_eq : MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) (ZMod ℓ) (j.val + 1)) =
        ∑ s ∈ (Finset.univ.erase i).powersetCard j.val,
          ∏ b ∈ s, (MvPolynomial.X b : MvPolynomial (Fin m) (ZMod ℓ)) := by
      unfold MvPolynomial.esymm
      rw [map_sum]
      have hpd_prod : ∀ s : Finset (Fin m),
          MvPolynomial.pderiv i (∏ b ∈ s, (MvPolynomial.X b : MvPolynomial (Fin m) (ZMod ℓ))) =
            if i ∈ s then ∏ b ∈ s.erase i, MvPolynomial.X b else 0 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hbt ih =>
          rw [Finset.prod_insert hbt, MvPolynomial.pderiv_mul, ih]
          by_cases hbi : b = i
          · subst hbi; simp [hbt, Finset.erase_insert hbt]
          · rw [MvPolynomial.pderiv_X_of_ne hbi, zero_mul, zero_add]
            by_cases hit : i ∈ t
            · have hins : i ∈ insert b t := Finset.mem_insert_of_mem hit
              have hbt' : b ∉ t.erase i := fun h ↦ hbt (Finset.mem_of_mem_erase h)
              simp only [hit, hins, ↓reduceIte, Finset.erase_insert_of_ne hbi,
                Finset.prod_insert hbt']
            · have hins : i ∉ insert b t := by simp [Ne.symm hbi, hit]
              simp [hit, hins]
      have h1 : ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard (j.val + 1),
            MvPolynomial.pderiv i (∏ b ∈ s, (MvPolynomial.X b : MvPolynomial (Fin m) (ZMod ℓ))) =
          ∑ s ∈ ((Finset.univ : Finset (Fin m)).powersetCard (j.val + 1)).filter (i ∈ ·),
            ∏ b ∈ s.erase i, MvPolynomial.X b := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun s _ ↦ hpd_prod s
      rw [h1]
      refine Finset.sum_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs
        rw [Finset.mem_powersetCard]
        exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩,
          by rw [Finset.card_erase_of_mem hs.2, hs.1.2]; omega⟩
      · intro s₁ hs₁ s₂ hs₂ hEq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, hEq]
      · intro t ht
        rw [Finset.mem_powersetCard] at ht
        have hit : i ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
        refine ⟨insert i t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hit, ht.2]⟩,
          Finset.mem_insert_self i t⟩, Finset.erase_insert hit⟩
    by_cases hj : 0 < j.val
    · have hj_sub : j.val - 1 < (N - r) / r := by
        have hjlt : j.val < m := j.isLt
        omega
      rw [dite_eq_left hj, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hsnd_eq,
        groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
      let torE' := torusCohomologyRingEquiv ℓ n ((N - r) / r)
        (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
      have hcg : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd (N - r))
          (oddCGen F ℓ hodd hndvd (N - r) ⟨j.val - 1, hj_sub⟩) =
          torE' (weylHom (ZMod ℓ) ((N - r) / r) r (PolyExtAlg.xGen ⟨j.val - 1, hj_sub⟩)) := by
        rw [← oddCGen_res_torus F ℓ hodd hndvd (N - r) ⟨j.val - 1, hj_sub⟩,
          torE'.apply_symm_apply]
      rw [hcg]
      have hdrop_poly : ∀ p : MvPolynomial (Fin ((N - r) / r)) (ZMod ℓ),
          torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ) dropTor
            (torE' (PolyExtAlg.polyIncl p))) =
            PolyExtAlg.polyIncl (MvPolynomial.rename embDrop p) := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes,
            AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]
        | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X p₁ k hp =>
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp, map_mul, MvPolynomial.rename_X]
          congr 1
          apply torE.injective
          rw [torE.apply_symm_apply, ← PolyExtAlg.xGen_eq_polyIncl, ← PolyExtAlg.xGen_eq_polyIncl,
            torusCohomologyRingEquiv_xGen, torusCohomologyRingEquiv_xGen,
            ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
          rfl
      have hweyl_x : weylHom (ZMod ℓ) ((N - r) / r) r (PolyExtAlg.xGen ⟨j.val - 1, hj_sub⟩) =
          PolyExtAlg.polyIncl (MvPolynomial.aeval
            (fun k : Fin ((N - r) / r) ↦
              (MvPolynomial.X k : MvPolynomial (Fin ((N - r) / r)) (ZMod ℓ)) ^ r)
            (MvPolynomial.esymm (Fin ((N - r) / r)) (ZMod ℓ) j.val)) := by
        have hpb_x : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod ℓ) ((N - r) / r))
            (PolyExtAlg.polyIncl (MvPolynomial.X ⟨j.val - 1, hj_sub⟩)) =
            PolyExtAlg.polyIncl
              (esymmPolyHom (ZMod ℓ) ((N - r) / r) (MvPolynomial.X ⟨j.val - 1, hj_sub⟩)) := by
          apply PolyExtAlg.ext; intro I
          rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.polyIncl_coeff, PolyExtAlg.polyIncl_coeff]
          split_ifs <;> simp
        rw [weylHom_apply, solomonHom_apply, PolyExtAlg.xGen_eq_polyIncl, hpb_x,
          esymmPolyHom_X, PolyExtAlg.extMap_polyIncl, weylPowerHom_polyIncl]
        have : j.val - 1 + 1 = j.val := by omega
        rw [this]
      rw [hweyl_x, hdrop_poly, hpderiv_eq]
      -- Commute `weylPowerHom r (yGen i)` and `polyIncl _` (polynomials are central):
      have hcomm : weylPowerHom (ZMod ℓ) m r (PolyExtAlg.yGen i) *
          PolyExtAlg.polyIncl (MvPolynomial.rename embDrop
            (MvPolynomial.aeval (fun k ↦ (MvPolynomial.X k) ^ r)
              (MvPolynomial.esymm (Fin ((N - r) / r)) (ZMod ℓ) j.val))) =
          PolyExtAlg.polyIncl (MvPolynomial.rename embDrop
            (MvPolynomial.aeval (fun k ↦ (MvPolynomial.X k) ^ r)
              (MvPolynomial.esymm (Fin ((N - r) / r)) (ZMod ℓ) j.val))) *
          weylPowerHom (ZMod ℓ) m r (PolyExtAlg.yGen i) := by
        rw [weylPowerHom_yGen, mul_assoc, PolyExtAlg.mul_polyIncl, ← mul_assoc, ← map_mul,
          mul_comm, map_mul, mul_assoc]
      rw [hcomm]
      congr 2
      -- Match `rename embDrop (aeval (X^r) (esymm j)) = aeval (X^r) (esymmWithout i j)`!
      rw [MvPolynomial.esymm, map_sum, map_sum, map_sum]
      refine Finset.sum_bij (fun s _ ↦ s.map embDrop) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_powersetCard] at hs ⊢
        refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩,
          by rw [Finset.card_map, hs.2]⟩
        rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
        intro heq
        have hemb : embDrop k = Equiv.swap ⟨0, hm_pos⟩ i ⟨k.val + 1, by have := k.isLt; omega⟩ :=
          rfl
        have h0 := congrArg (Equiv.swap ⟨0, hm_pos⟩ i) (hemb.symm.trans heq)
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h0
        have := congrArg Fin.val h0; simp at this
      · intro s₁ _ s₂ _ hEq; exact Finset.map_injective embDrop hEq
      · intro t ht
        rw [Finset.mem_powersetCard] at ht
        let pre : Finset (Fin ((N - r) / r)) :=
          Finset.univ.filter fun k ↦ embDrop k ∈ t
        have hemb_hit : ∀ x ∈ t, ∃ k : Fin ((N - r) / r), embDrop k = x := fun x hx ↦ by
          have hne : x ≠ i := (Finset.mem_erase.mp (ht.1 hx)).1
          have hsw_pos : 0 < (Equiv.swap ⟨0, hm_pos⟩ i x).val :=
            Nat.pos_of_ne_zero fun h0 ↦ hne (by
              have h1 : Equiv.swap ⟨0, hm_pos⟩ i x = ⟨0, hm_pos⟩ := Fin.ext h0
              have h2 := congrArg (Equiv.swap ⟨0, hm_pos⟩ i) h1
              simpa using h2)
          refine ⟨⟨(Equiv.swap ⟨0, hm_pos⟩ i x).val - 1, by
            have := (Equiv.swap ⟨0, hm_pos⟩ i x).isLt; omega⟩, ?_⟩
          change Equiv.swap ⟨0, hm_pos⟩ i ⟨(Equiv.swap ⟨0, hm_pos⟩ i x).val - 1 + 1, _⟩ = x
          have hfin : (⟨(Equiv.swap ⟨0, hm_pos⟩ i x).val - 1 + 1, by
              have := (Equiv.swap ⟨0, hm_pos⟩ i x).isLt; omega⟩ : Fin m) =
              Equiv.swap ⟨0, hm_pos⟩ i x := Fin.ext (by dsimp only; omega)
          rw [hfin, Equiv.swap_apply_self]
        have hmap : pre.map embDrop = t := by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, pre]
          exact ⟨fun ⟨_, hk, hEq⟩ ↦ hEq ▸ hk, fun hx ↦
            let ⟨k, hk⟩ := hemb_hit x hx; ⟨k, hk.symm ▸ hx, hk⟩⟩
        refine ⟨pre, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
        rw [← Finset.card_map embDrop, hmap, ht.2]
      · intro s _
        rw [map_prod, map_prod, map_prod, Finset.prod_map]
        refine Finset.prod_congr rfl fun k _ ↦ by simp [MvPolynomial.rename_X]
    · rw [dite_eq_right hj, map_one, map_one, mul_one, hpderiv_eq]
      have hj0 : j.val = 0 := by omega
      simp [hj0]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  have hpb_y : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod ℓ) m) (PolyExtAlg.yGen j) =
      PolyExtAlg.yGen j := by
    apply PolyExtAlg.ext; intro I
    rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.yGen_coeff]
    split_ifs <;> simp
  rw [weylHom_apply, solomonHom_apply, hpb_y, PolyExtAlg.extMap_yGen, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, weylPowerHom_polyIncl, esymmJacobian_apply]

end OddParabolicExterior

end PaperLib.Algebra.KTheory.QuillenFiniteField
