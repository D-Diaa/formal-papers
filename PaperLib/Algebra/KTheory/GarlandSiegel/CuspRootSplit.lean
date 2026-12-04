/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootLift

/-!
# Exact Central Cover Splittings over Cusp Unipotent Subgroups

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`CuspRootLift`, the column-filtered cusp unipotent subgroups and exact homomorphic splittings of
real central covers (`5 ≤ N`):

1. **Cusp Column Filtration (`CuspCol`, `cuspColSub`, `cuspUpperSub`)**:
   filters the `δ`-conjugated upper-unitriangular subgroup of `congElem F₀ N` with off-diagonal
   entries in `(cuspStep d) • 𝓞 F₀` by active columns `< m`, proving multiplicative and inversion
   closure.
2. **Exact Cusp Splitting (`exists_cusp_split`, `cuspSplit`, `5 ≤ N`)**:
   combines column coordinate factorization with the Steinberg relations of `cuspLift` to construct
   an exact group homomorphism `cuspUpperSub δ d →* CentralCover (congElem F₀ N) α` splitting
   `coverBase`.
-/

public noncomputable section

open NumberField
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootLift
open scoped BigOperators commutatorElement Matrix MatrixGroups NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootSplit

/-! ### 1. Cusp Column Filtration (`CuspCol`, `cuspColSub`, `cuspUpperSub`) -/

/-- Upper-unitriangular cusp matrix predicate with active columns `< m` and entries in
`(cuspStep d) • 𝓞 F₀` (`\label{def:gs-crs-sub}`). -/
@[expose]
def CuspCol {F₀ : Type*} [Field F₀] {N : ℕ} (d m : ℕ)
    (V : Matrix (Fin N) (Fin N) F₀) : Prop :=
  ColTri m V ∧
    ∀ i j : Fin N, i < j → ∃ r : 𝓞 F₀, (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r = V i j

/-- Identity matrix satisfies `CuspCol d m` (`\label{def:gs-crs-sub}`). -/
@[scoped simp]
theorem cuspCol_one {F₀ : Type*} [Field F₀] {N : ℕ} (d m : ℕ) :
    CuspCol d m (1 : Matrix (Fin N) (Fin N) F₀) :=
  ⟨colTri_one m, fun i j hij ↦ ⟨0, by rw [map_zero, mul_zero, Matrix.one_apply_ne hij.ne]⟩⟩

/-- Multiplicative closure of `CuspCol d m` (`\label{def:gs-crs-sub}`). -/
theorem cuspCol_mul {F₀ : Type*} [Field F₀] {N d m : ℕ}
    {A B : Matrix (Fin N) (Fin N) F₀} (hA : CuspCol d m A) (hB : CuspCol d m B) :
    CuspCol d m (A * B) := by
  refine ⟨colTri_mul hA.1 hB.1, fun i j hij ↦ ?_⟩
  let termR (k : Fin N) : 𝓞 F₀ :=
    if hki : k = i then (hB.2 i j hij).choose
    else if hkj : k = j then (hA.2 i j hij).choose
    else if hmid : i < k ∧ k < j then
      (cuspStep d : 𝓞 F₀) * (hA.2 i k hmid.1).choose * (hB.2 k j hmid.2).choose
    else 0
  refine ⟨∑ k : Fin N, termR k, ?_⟩
  rw [map_sum, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [termR]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceDIte, hA.1.1 k, one_mul]
    exact (hB.2 k j hij).choose_spec
  · simp only [hki, ↓reduceDIte]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceDIte, hB.1.1 k, mul_one]
      exact (hA.2 i k hij).choose_spec
    · simp only [hkj, ↓reduceDIte]
      by_cases hmid : i < k ∧ k < j
      · rw [dite_eq_left_of_eq_true (eq_true hmid), map_mul, map_mul, map_natCast]
        let ra := (hA.2 i k hmid.1).choose
        let rb := (hB.2 k j hmid.2).choose
        have ha_eq : (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ ra = A i k :=
          (hA.2 i k hmid.1).choose_spec
        have hb_eq : (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ rb = B k j :=
          (hB.2 k j hmid.2).choose_spec
        calc (cuspStep d : F₀) *
              ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ ra * algebraMap (𝓞 F₀) F₀ rb)
            = ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ ra) *
                ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ rb) := by ring
          _ = A i k * B k j := by rw [ha_eq, hb_eq]
      · rw [dite_eq_right_of_eq_false (eq_false hmid), map_zero, mul_zero]
        rcases lt_or_gt_of_ne hki with hlt_i | hgt_i
        · rw [hA.1.2.1 i k hlt_i, zero_mul]
        · have hgt_j : j < k := lt_of_le_of_ne (not_lt.mp fun hlt_j ↦ hmid ⟨hgt_i, hlt_j⟩)
            (Ne.symm hkj)
          rw [hB.1.2.1 k j hgt_j, mul_zero]

/-- Left-inverse closure `B * A = 1 → CuspCol d m A → CuspCol d m B`
(`\label{def:gs-crs-sub}`). -/
theorem cuspCol_inv {F₀ : Type*} [Field F₀] {N d m : ℕ}
    {A B : Matrix (Fin N) (Fin N) F₀} (hBA : B * A = 1) (hA : CuspCol d m A) :
    CuspCol d m B := by
  have hB_tri : ColTri m B := colTri_inv hBA hA.1
  refine ⟨hB_tri, ?_⟩
  have hstep : ∀ s : ℕ, ∀ i j : Fin N, j.1 = i.1 + s → i < j →
      ∃ r : 𝓞 F₀, (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r = B i j := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro i j hjs hij
      have hz : (B * A) i j = 0 := by
        rw [hBA]
        exact Matrix.one_apply_ne hij.ne
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        hA.1.1 j, mul_one] at hz
      have hBij : B i j = -∑ k ∈ Finset.univ.erase j, B i k * A k j :=
        eq_neg_of_add_eq_zero_left hz
      have hterm : ∀ k ∈ Finset.univ.erase j,
          ∃ r : 𝓞 F₀, (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r = B i k * A k j := by
        intro k hk
        have hkj_ne : k ≠ j := (Finset.mem_erase.mp hk).1
        rcases lt_trichotomy k i with hki | rfl | hik
        · refine ⟨0, ?_⟩
          rw [map_zero, mul_zero, hB_tri.2.1 i k hki, zero_mul]
        · refine ⟨(hA.2 k j hij).choose, ?_⟩
          rw [hB_tri.1 k, one_mul]
          exact (hA.2 k j hij).choose_spec
        · rcases lt_or_gt_of_ne hkj_ne with hkj_lt | hkj_gt
          · obtain ⟨rb, hrb⟩ := ih (k.1 - i.1) (by omega) i k (by omega) hik
            obtain ⟨ra, hra⟩ := hA.2 k j hkj_lt
            refine ⟨(cuspStep d : 𝓞 F₀) * rb * ra, ?_⟩
            rw [map_mul, map_mul, map_natCast, ← hrb, ← hra]
            ring
          · refine ⟨0, ?_⟩
            rw [map_zero, mul_zero, hA.1.2.1 k j hkj_gt, mul_zero]
      choose rk hrk using hterm
      refine ⟨-∑ k ∈ (Finset.univ.erase j).attach, rk k.1 k.2, ?_⟩
      rw [map_neg, mul_neg, hBij]
      congr 1
      rw [map_sum, Finset.mul_sum, ← Finset.sum_attach (Finset.univ.erase j)]
      exact Finset.sum_congr rfl fun k _ ↦ hrk k.1 k.2
  exact fun i j hij ↦ hstep (j.1 - i.1) i j (by omega) hij

/-- Subgroup of `congElem F₀ N` with `cuspMat δ γ` satisfying `CuspCol d m`
(`\label{def:gs-crs-sub}`). -/
@[expose]
def cuspColSub {F₀ : Type*} [Field F₀] {N : ℕ} (δ : GL (Fin N) F₀) (d m : ℕ) :
    Subgroup (congElem F₀ N) where
  carrier := { γ | CuspCol d m (cuspMat δ γ) }
  one_mem' := by
    change CuspCol d m (cuspMat δ 1)
    rw [cuspMat_one]
    exact cuspCol_one d m
  mul_mem' {x y} hx hy := by
    change CuspCol d m (cuspMat δ (x * y))
    rw [cuspMat_mul]
    exact cuspCol_mul hx hy
  inv_mem' {x} hx := by
    have hBA : cuspMat δ x⁻¹ * cuspMat δ x = 1 := by
      rw [← cuspMat_mul, inv_mul_cancel, cuspMat_one]
    exact cuspCol_inv hBA hx

/-- Membership characterization for `cuspColSub δ d m` (`\label{def:gs-crs-sub}`). -/
@[scoped simp]
theorem mem_cuspCol {F₀ : Type*} [Field F₀] {N : ℕ} {δ : GL (Fin N) F₀} {d m : ℕ}
    {γ : congElem F₀ N} :
    γ ∈ cuspColSub δ d m ↔ CuspCol d m (cuspMat δ γ) :=
  Iff.rfl

/-- Full cusp upper-unitriangular subgroup `cuspColSub δ d N ≤ congElem F₀ N`
(`\label{def:gs-crs-sub}`). -/
@[expose]
def cuspUpperSub {F₀ : Type*} [Field F₀] {N : ℕ} (δ : GL (Fin N) F₀) (d : ℕ) :
    Subgroup (congElem F₀ N) :=
  cuspColSub δ d N

/-- Membership characterization for `cuspUpperSub δ d` (`\label{def:gs-crs-sub}`). -/
@[scoped simp]
theorem mem_cuspUpper {F₀ : Type*} [Field F₀] {N : ℕ} {δ : GL (Fin N) F₀} {d : ℕ}
    {γ : congElem F₀ N} :
    γ ∈ cuspUpperSub δ d ↔
      ((∀ i : Fin N, cuspMat δ γ i i = 1) ∧
        (∀ i j : Fin N, j < i → cuspMat δ γ i j = 0)) ∧
      (∀ i j : Fin N, i < j →
        ∃ r : 𝓞 F₀, (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r = cuspMat δ γ i j) := by
  rw [cuspUpperSub, mem_cuspCol, CuspCol]
  refine ⟨fun ⟨⟨h1, h2, _⟩, hdiv⟩ ↦ ⟨⟨h1, h2⟩, hdiv⟩,
    fun ⟨⟨h1, h2⟩, hdiv⟩ ↦ ⟨⟨h1, h2, fun _ j _ hNj ↦ False.elim (by omega)⟩, hdiv⟩⟩

/-! ### 2. Exact Cusp Splitting `cuspSplit` (`5 ≤ N`) -/

private def castCol {N m : ℕ} (hm : m < N) (t : Fin m) : Fin N :=
  ⟨t.1, lt_trans t.2 hm⟩

private theorem castCol_lt {N m : ℕ} (hm : m < N) (t : Fin m) :
    castCol hm t < ⟨m, hm⟩ :=
  t.2

private theorem castCol_ne {N m : ℕ} (hm : m < N) (t : Fin m) :
    castCol hm t ≠ ⟨m, hm⟩ :=
  fin_ne_val (ne_of_lt t.2)

private theorem eq_cusp_quot {F₀ : Type*} [Field F₀] [CharZero F₀] {d : ℕ} (hd : 0 < d)
    {r s : 𝓞 F₀}
    (h : (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ r =
      (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ s) :
    r = s := by
  have hm_ne : (cuspStep d : F₀) ≠ 0 := Nat.cast_ne_zero.mpr (cuspStep_pos hd).ne'
  exact Subtype.ext (mul_left_cancel₀ hm_ne h)

/-- Existence of an exact group homomorphism `cuspUpperSub δ d →* CentralCover (congElem F₀ N) α`
splitting `coverBase` (`5 ≤ N`) (`\label{thm:gs-crs-split}`). -/
theorem exists_cusp_split {F₀ : Type*} [Field F₀] [CharZero F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)] :
    ∃ φ : cuspUpperSub δ d →* CentralCover (congElem F₀ N) α,
      ∀ u : cuspUpperSub δ d, (φ u).base = u.1 := by
  let colBase {m : ℕ} (hm : m < N) (c : Fin m → 𝓞 F₀) : congElem F₀ N :=
    finProd m fun t ↦ cuspTransvec hBass hN δ d hclear (castCol_ne hm t) (c t)
  have colBase_mat : ∀ {m : ℕ} (hm : m < N) (c : Fin m → 𝓞 F₀),
      cuspMat δ (colBase hm c) =
        1 + ∑ t : Fin m, Matrix.single (castCol hm t) ⟨m, hm⟩
          ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (c t)) := by
    intro m hm c
    have hstep : ∀ (k : ℕ) (hk : k ≤ m),
        cuspMat δ (finProd k fun t : Fin k ↦
          cuspTransvec hBass hN δ d hclear
            (castCol_ne hm ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
            (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) =
        1 + ∑ t : Fin k, Matrix.single (castCol hm ⟨t.1, lt_of_lt_of_le t.2 hk⟩) ⟨m, hm⟩
          ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) := by
      intro k hk
      induction k with
      | zero => simp [finProd_zero]
      | succ k ih =>
          let f : Fin (k + 1) → congElem F₀ N := fun t ↦
            cuspTransvec hBass hN δ d hclear
              (castCol_ne hm ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
          change cuspMat δ (finProd (k + 1) f) = _
          rw [finProd_succ, cuspMat_mul]
          have hf_eq : (f ∘ Fin.castSucc) = fun t : Fin k ↦
              cuspTransvec hBass hN δ d hclear
                (castCol_ne hm ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩)
                (c ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩) := rfl
          have hf_last : cuspMat δ (f (Fin.last k)) =
              Matrix.transvection (castCol hm ⟨k, hk⟩) ⟨m, hm⟩
                ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (c ⟨k, hk⟩)) :=
            cuspTransvec_mat hBass hN δ d hclear _ _
          rw [hf_eq, ih (Nat.le_of_succ_le hk), hf_last]
          dsimp only [Matrix.transvection]
          rw [mul_add, mul_one, add_mul, one_mul, Finset.sum_mul]
          have hzero : (∑ x : Fin k,
              Matrix.single (castCol hm ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hk)⟩)
                (⟨m, hm⟩ : Fin N)
                ((cuspStep d : F₀) *
                  algebraMap (𝓞 F₀) F₀ (c ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_of_succ_le hk)⟩)) *
              Matrix.single (castCol hm ⟨k, hk⟩) (⟨m, hm⟩ : Fin N)
                ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (c ⟨k, hk⟩))) = 0 :=
            Finset.sum_eq_zero fun _ _ ↦ single_mul_ne (castCol_ne hm ⟨k, hk⟩).symm _ _
          rw [hzero, add_zero, Fin.sum_univ_castSucc]
          simp [add_assoc]
    exact hstep m le_rfl
  have colBase_mem : ∀ {m : ℕ} (hm : m < N) (c : Fin m → 𝓞 F₀),
      colBase hm c ∈ cuspColSub δ d (m + 1) := by
    intro m hm c
    rw [mem_cuspCol, colBase_mat]
    refine ⟨⟨fun i ↦ ?_, fun i j hji ↦ ?_, fun i j hij hmj ↦ ?_⟩, fun i j hij ↦ ?_⟩
    · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply]
      suffices hz : (∑ t : Fin m, Matrix.single (castCol hm t) ⟨m, hm⟩
          ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (c t)) i i) = 0 by
        rw [hz, add_zero]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hti : castCol hm t = i
      · subst hti
        simp [(castCol_ne hm t).symm]
      · simp [hti]
    · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), zero_add, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hti : castCol hm t = i
      · subst hti
        have hlt : j.1 < t.1 := hji
        have hne : (⟨m, hm⟩ : Fin N) ≠ j := fin_ne_val (ne_of_gt (lt_trans hlt t.2))
        simp [hne]
      · simp [hti]
    · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij), zero_add, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : (⟨m, hm⟩ : Fin N) ≠ j := fin_ne_val (ne_of_lt hmj)
      by_cases hti : castCol hm t = i
      · simp [hti, hne]
      · simp [hti]
    · rw [Matrix.add_apply, Matrix.one_apply_ne hij.ne, zero_add, Matrix.sum_apply]
      by_cases hjm : j = ⟨m, hm⟩
      · subst hjm
        have hi_lt : i.1 < m := hij
        let ti : Fin m := ⟨i.1, hi_lt⟩
        refine ⟨c ti, ?_⟩
        rw [Finset.sum_eq_single ti]
        · have hi_eq : castCol hm ti = i := Fin.ext rfl
          simp [hi_eq]
        · intro t _ htti
          have ht_ne : castCol hm t ≠ i :=
            fun heq ↦ htti (Fin.ext (congrArg (Fin.val (n := N)) heq))
          simp [ht_ne]
        · intro htu
          exact False.elim (htu (Finset.mem_univ ti))
      · refine ⟨0, ?_⟩
        rw [map_zero, mul_zero]
        symm
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        by_cases hti : castCol hm t = i
        · simp [hti, Ne.symm hjm]
        · simp [hti]
  have colBase_add : ∀ {m : ℕ} (hm : m < N) (c₁ c₂ : Fin m → 𝓞 F₀),
      colBase hm (c₁ + c₂) = colBase hm c₁ * colBase hm c₂ := by
    intro m hm c₁ c₂
    dsimp only [colBase]
    have hterm : (fun t : Fin m ↦ cuspTransvec hBass hN δ d hclear (castCol_ne hm t)
          (c₁ t + c₂ t)) =
        fun t ↦ cuspTransvec hBass hN δ d hclear (castCol_ne hm t) (c₁ t) *
          cuspTransvec hBass hN δ d hclear (castCol_ne hm t) (c₂ t) := by
      funext t
      exact (cuspTransvec_add hBass hN δ d hclear (castCol_ne hm t) (c₁ t) (c₂ t)).symm
    change finProd m (fun t ↦ cuspTransvec hBass hN δ d hclear (castCol_ne hm t)
      (c₁ t + c₂ t)) = _
    rw [hterm]
    exact finProd_mul m fun s t ↦
      cuspTransvec_comm hBass hN δ d hclear (castCol_ne hm s) (castCol_ne hm t)
        (castCol_ne hm t).symm (castCol_ne hm s) _ _
  have colBase_zero : ∀ {m : ℕ} (hm : m < N), colBase hm (0 : Fin m → 𝓞 F₀) = 1 := by
    intro m hm
    dsimp only [colBase]
    have hone : (fun t : Fin m ↦ cuspTransvec hBass hN δ d hclear (castCol_ne hm t) 0) =
        fun _ ↦ 1 := by
      funext t
      exact cuspTransvec_zero hBass hN δ d hclear (castCol_ne hm t)
    change finProd m (fun t ↦ cuspTransvec hBass hN δ d hclear (castCol_ne hm t) 0) = 1
    rw [hone, finProd_one]
  let colCover {m : ℕ} (hm : m < N) (c : Fin m → 𝓞 F₀) : CentralCover (congElem F₀ N) α :=
    finProd m fun t ↦ cuspLift hBass hN δ d hclear (α := α) (castCol_ne hm t) (c t)
  have colCover_base : ∀ {m : ℕ} (hm : m < N) (c : Fin m → 𝓞 F₀),
      (colCover hm c).base = colBase hm c := by
    intro m hm c
    change coverBase (α := α) (colCover hm c) = colBase hm c
    rw [finProd_map (coverBase (α := α))]
    congr 1
    funext t
    exact cuspLift_base hBass hN δ d hclear (castCol_ne hm t) (c t)
  have colCover_add : ∀ {m : ℕ} (hm : m < N) (c₁ c₂ : Fin m → 𝓞 F₀),
      colCover hm (c₁ + c₂) = colCover hm c₁ * colCover hm c₂ := by
    intro m hm c₁ c₂
    dsimp only [colCover]
    have hterm : (fun t : Fin m ↦
          cuspLift hBass hN δ d hclear (α := α) (castCol_ne hm t) (c₁ t + c₂ t)) =
        fun t ↦ cuspLift hBass hN δ d hclear (α := α) (castCol_ne hm t) (c₁ t) *
          cuspLift hBass hN δ d hclear (α := α) (castCol_ne hm t) (c₂ t) := by
      funext t
      exact (cuspLift_add hBass hN δ hd hclear (castCol_ne hm t) (c₁ t) (c₂ t)).symm
    change finProd m (fun t ↦
      cuspLift hBass hN δ d hclear (α := α) (castCol_ne hm t) (c₁ t + c₂ t)) = _
    rw [hterm]
    exact finProd_mul m fun s t ↦
      cuspLift_comm hBass hN δ hd hclear (castCol_ne hm s) (castCol_ne hm t)
        (castCol_ne hm t).symm (castCol_ne hm s) _ _
  let colCoord {m : ℕ} (hm : m < N) (u : cuspColSub δ d (m + 1)) : Fin m → 𝓞 F₀ :=
    fun t ↦ (u.2.2 (castCol hm t) ⟨m, hm⟩ (castCol_lt hm t)).choose
  have colCoord_spec : ∀ {m : ℕ} (hm : m < N) (u : cuspColSub δ d (m + 1)) (t : Fin m),
      (cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (colCoord hm u t) =
        cuspMat δ u.1 (castCol hm t) ⟨m, hm⟩ :=
    fun {_} hm u t ↦ (u.2.2 (castCol hm t) ⟨_, hm⟩ (castCol_lt hm t)).choose_spec
  have colCoord_base : ∀ {m : ℕ} (hm : m < N) (c : Fin m → 𝓞 F₀),
      colCoord hm ⟨colBase hm c, colBase_mem hm c⟩ = c := by
    intro m hm c
    funext t
    apply eq_cusp_quot hd
    rw [colCoord_spec hm ⟨colBase hm c, colBase_mem hm c⟩ t]
    change cuspMat δ (colBase hm c) (castCol hm t) ⟨m, hm⟩ = _
    rw [colBase_mat, Matrix.add_apply, Matrix.one_apply_ne (castCol_ne hm t), zero_add,
      Matrix.sum_apply, Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      have hne : castCol hm s ≠ castCol hm t :=
        fin_ne_val (fun hv ↦ hst (Fin.ext hv))
      simp [hne]
    · intro htu
      exact False.elim (htu (Finset.mem_univ t))
  have tail_mem : ∀ {m : ℕ} (hm : m < N) (u : cuspColSub δ d (m + 1)),
      colBase hm (-colCoord hm u) * u.1 ∈ cuspColSub δ d m := by
    intro m hm u
    have hsucc : colBase hm (-colCoord hm u) * u.1 ∈ cuspColSub δ d (m + 1) :=
      (cuspColSub δ d (m + 1)).mul_mem (colBase_mem hm _) u.2
    rw [mem_cuspCol] at hsucc ⊢
    refine ⟨⟨hsucc.1.1, hsucc.1.2.1, fun i j hij hmj ↦ ?_⟩, hsucc.2⟩
    by_cases hjm : j.1 = m
    · have hi_lt : i.1 < m := by omega
      let ti : Fin m := ⟨i.1, hi_lt⟩
      have hj_eq : j = ⟨m, hm⟩ := Fin.ext hjm
      subst hj_eq
      rw [cuspMat_mul, colBase_mat, add_mul, one_mul, Finset.sum_mul,
        Matrix.add_apply, Matrix.sum_apply]
      have hsum : (∑ t : Fin m,
          (Matrix.single (castCol hm t) (⟨m, hm⟩ : Fin N)
            ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ ((-colCoord hm u) t)) *
          cuspMat δ u.1) i ⟨m, hm⟩) = -cuspMat δ u.1 i ⟨m, hm⟩ := by
        rw [Finset.sum_eq_single ti]
        · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m, hm⟩]
          · have hi_fin : castCol hm ti = i := Fin.ext rfl
            simp only [hi_fin, Matrix.single_apply_same, u.2.1.1 ⟨m, hm⟩, mul_one,
              Pi.neg_apply, map_neg, mul_neg]
            have hspec := colCoord_spec hm u ti
            rw [hi_fin] at hspec
            rw [hspec]
          · intro k _ hkm
            have hi_fin : castCol hm ti = i := Fin.ext rfl
            simp [hi_fin, hkm.symm]
          · intro hmu
            exact False.elim (hmu (Finset.mem_univ _))
        · intro s _ hsti
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hs_ne : castCol hm s ≠ i :=
            fun heq ↦ hsti (Fin.ext (congrArg (Fin.val (n := N)) heq))
          simp [hs_ne]
        · intro hti
          exact False.elim (hti (Finset.mem_univ ti))
      rw [hsum, add_neg_cancel]
    · exact hsucc.1.2.2 i j hij (by omega)
  have conj_base_mem : ∀ {m n : ℕ} (hm : m ≤ n) (hn : n < N)
      {v : congElem F₀ N} (hv : v ∈ cuspColSub δ d m) (c : Fin n → 𝓞 F₀),
      ∃ cb : Fin n → 𝓞 F₀, v * colBase hn c * v⁻¹ = colBase hn cb := by
    intro m n hm hn v hv c
    have hvi : v⁻¹ ∈ cuspColSub δ d m := (cuspColSub δ d m).inv_mem hv
    have hv_le : cuspColSub δ d m ≤ cuspColSub δ d (n + 1) := fun g hg ↦
      ⟨⟨hg.1.1, hg.1.2.1, fun i j hij hnj ↦ hg.1.2.2 i j hij (by omega)⟩, hg.2⟩
    let w : cuspColSub δ d (n + 1) :=
      ⟨v * colBase hn c * v⁻¹,
        (cuspColSub δ d (n + 1)).mul_mem
          ((cuspColSub δ d (n + 1)).mul_mem (hv_le hv) (colBase_mem hn c)) (hv_le hvi)⟩
    refine ⟨colCoord hn w, cuspMat_inj δ ?_⟩
    let nIdx : Fin N := ⟨n, hn⟩
    have hvn : cuspMat δ w.1 =
        1 + ∑ t : Fin n,
          (cuspMat δ v * Matrix.single (castCol hn t) nIdx
            ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (c t))) * cuspMat δ v⁻¹ := by
      have hv_inv : cuspMat δ v * cuspMat δ v⁻¹ = 1 := by
        rw [← cuspMat_mul, mul_inv_cancel, cuspMat_one]
      change cuspMat δ (v * colBase hn c * v⁻¹) = _
      rw [cuspMat_mul, cuspMat_mul, colBase_mat, mul_add, mul_one, add_mul, hv_inv,
        Finset.mul_sum, Finset.sum_mul]
    have hcol_vinv : ∀ k : Fin N, cuspMat δ v⁻¹ nIdx k = if nIdx = k then 1 else 0 := by
      intro k
      rcases lt_trichotomy k nIdx with hlt | rfl | hgt
      · simp only [ne_of_gt hlt, ↓reduceIte]
        exact hvi.1.2.1 nIdx k hlt
      · simp only [↓reduceIte]
        exact hvi.1.1 _
      · simp only [ne_of_lt hgt, ↓reduceIte]
        exact hvi.1.2.2 nIdx k hgt (le_trans hm (le_of_lt hgt))
    have hmat : cuspMat δ w.1 = 1 + ∑ s : Fin n,
        Matrix.single (castCol hn s) nIdx (cuspMat δ w.1 (castCol hn s) nIdx) := by
      ext i j
      by_cases hjn : j = nIdx
      · subst hjn
        by_cases hin : i.1 < n
        · let si : Fin n := ⟨i.1, hin⟩
          rw [Matrix.add_apply, Matrix.one_apply_ne (fin_ne_val (ne_of_lt hin)), zero_add,
            Matrix.sum_apply, Finset.sum_eq_single si]
          · have hi_eq : castCol hn si = i := Fin.ext rfl
            simp [hi_eq]
          · intro s _ hssi
            have hs_ne : castCol hn s ≠ i :=
              fun heq ↦ hssi (Fin.ext (congrArg (Fin.val (n := N)) heq))
            simp [hs_ne]
          · intro hsi
            exact False.elim (hsi (Finset.mem_univ si))
        · have hin_le : n ≤ i.1 := not_lt.mp hin
          have hsum_z : (∑ t : Fin n,
              ((cuspMat δ v * Matrix.single (castCol hn t) nIdx
                ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (c t))) *
                cuspMat δ v⁻¹) i nIdx) = 0 := by
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_eq_single (castCol hn t)]
            · by_cases hkn : k = nIdx
              · subst hkn
                simp only [Matrix.single_apply_same]
                have hti : castCol hn t < i :=
                  show (castCol hn t).1 < i.1 from lt_of_lt_of_le t.2 hin_le
                rw [hv.1.2.1 i (castCol hn t) hti, zero_mul, zero_mul]
              · simp [Ne.symm hkn]
            · intro l _ hlt
              simp [Ne.symm hlt]
            · intro htu
              exact False.elim (htu (Finset.mem_univ _))
          have hrhs_z : (∑ s : Fin n,
              Matrix.single (castCol hn s) nIdx
                (cuspMat δ w.1 (castCol hn s) nIdx) i nIdx) = 0 := by
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hs_ne : castCol hn s ≠ i :=
              fin_ne_val (ne_of_lt (lt_of_lt_of_le s.2 hin_le))
            simp [hs_ne]
          conv_lhs => rw [hvn, Matrix.add_apply, Matrix.sum_apply, hsum_z]
          conv_rhs => rw [Matrix.add_apply, Matrix.sum_apply, hrhs_z]
      · have hsum_z : (∑ t : Fin n,
            ((cuspMat δ v * Matrix.single (castCol hn t) nIdx
              ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (c t))) *
              cuspMat δ v⁻¹) i j) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_eq_single nIdx]
          · simp only [hcol_vinv j, Ne.symm hjn, ↓reduceIte, mul_zero]
          · intro k _ hkn
            rw [Matrix.mul_apply]
            have hz : (∑ x : Fin N, cuspMat δ v i x *
                Matrix.single (castCol hn t) nIdx
                  ((cuspStep d : F₀) * algebraMap (𝓞 F₀) F₀ (c t)) x k) = 0 := by
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              by_cases hxt : x = castCol hn t
              · subst hxt
                simp [Ne.symm hkn]
              · simp [Ne.symm hxt]
            rw [hz, zero_mul]
          · intro hnu
            exact False.elim (hnu (Finset.mem_univ _))
        have hrhs_z : (∑ s : Fin n,
            Matrix.single (castCol hn s) nIdx
              (cuspMat δ w.1 (castCol hn s) nIdx) i j) = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          by_cases hsi : castCol hn s = i
          · simp [hsi, Ne.symm hjn]
          · simp [hsi]
        conv_lhs => rw [hvn, Matrix.add_apply, Matrix.sum_apply, hsum_z]
        conv_rhs => rw [Matrix.add_apply, Matrix.sum_apply, hrhs_z]
    change cuspMat δ w.1 = cuspMat δ (colBase hn (colCoord hn w))
    rw [hmat, colBase_mat]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [colCoord_spec hn w s]
  have root_conj_col : ∀ {p q : Fin N} (hpq : p < q) {n : ℕ} (hqn : q.1 < n) (hn : n < N)
      (r : 𝓞 F₀) (c : Fin n → 𝓞 F₀) (cb : Fin n → 𝓞 F₀),
      cuspTransvec hBass hN δ d hclear (ne_of_lt hpq) r * colBase hn c *
        (cuspTransvec hBass hN δ d hclear (ne_of_lt hpq) r)⁻¹ = colBase hn cb →
      cuspLift hBass hN δ d hclear (α := α) (ne_of_lt hpq) r * colCover hn c *
        (cuspLift hBass hN δ d hclear (α := α) (ne_of_lt hpq) r)⁻¹ = colCover hn cb := by
    intro p q hpq n hqn hn r c cb hcb_eq
    let g := cuspLift hBass hN δ d hclear (α := α) (ne_of_lt hpq) r
    let qFin : Fin n := ⟨q.1, hqn⟩
    let pFin : Fin n := ⟨p.1, lt_trans hpq hqn⟩
    let dc : Fin n → 𝓞 F₀ := c + fun t ↦ if t = pFin then (cuspStep d : 𝓞 F₀) * r * c qFin else 0
    have hpn_ne : p ≠ ⟨n, hn⟩ := fin_ne_val (ne_of_lt (lt_trans hpq hqn))
    have hstep : ∀ (k : ℕ) (hk : k ≤ n),
        g * (finProd k fun t : Fin k ↦
            cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) * g⁻¹ =
          (finProd k fun t : Fin k ↦
            cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) *
          (if q.1 < k then
            cuspLift hBass hN δ d hclear (α := α) hpn_ne ((cuspStep d : 𝓞 F₀) * r * c qFin)
          else 1) := by
      intro k hk
      induction k with
      | zero => simp [finProd_zero]
      | succ k ih =>
          let f : Fin (k + 1) → CentralCover (congElem F₀ N) α := fun t ↦
            cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (c ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
          change g * finProd (k + 1) f * g⁻¹ = finProd (k + 1) f * _
          rw [finProd_succ]
          let tk : Fin n := ⟨k, hk⟩
          let xk := cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn tk) (c tk)
          have hfxk : f (Fin.last k) = xk := rfl
          rw [hfxk]
          have hconj_mul : g * (finProd k (f ∘ Fin.castSucc) * xk) * g⁻¹ =
              (g * finProd k (f ∘ Fin.castSucc) * g⁻¹) * (g * xk * g⁻¹) := by group
          have ihk := ih (Nat.le_of_succ_le hk)
          have hf_eq : (f ∘ Fin.castSucc) = fun t : Fin k ↦
              cuspLift hBass hN δ d hclear (α := α)
                (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩)
                (c ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩) := rfl
          rw [hconj_mul, hf_eq, ihk]
          by_cases hqk_eq : q.1 = k
          · have hnot : ¬ q.1 < k := by omega
            have hlt_succ : q.1 < k + 1 := by omega
            simp only [hnot, ↓reduceIte, mul_one, hlt_succ]
            have hgxk : g * xk * g⁻¹ =
                xk * cuspLift hBass hN δ d hclear (α := α) hpn_ne
                  ((cuspStep d : 𝓞 F₀) * r * c qFin) := by
              have htk_eq : tk = qFin := Fin.ext hqk_eq.symm
              dsimp only [g, xk]
              rw [htk_eq]
              have hch : ⁅cuspLift hBass hN δ d hclear (α := α) (ne_of_lt hpq) r,
                  cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn qFin) (c qFin)⁆ =
                  cuspLift hBass hN δ d hclear (α := α) hpn_ne
                    ((cuspStep d : 𝓞 F₀) * r * c qFin) := by
                have hrl : cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn qFin) (c qFin) =
                    cuspLift hBass hN δ d hclear (α := α)
                      (fin_ne_val (ne_of_lt hqn) : q ≠ ⟨n, hn⟩) (c qFin) := by
                  cases q
                  rfl
                rw [hrl]
                exact cuspLift_chain hBass hN δ hd hclear (ne_of_lt hpq) _ hpn_ne r (c qFin)
              have hextra := cuspLift_comm (α := α) hBass hN δ hd hclear
                (castCol_ne hn qFin) hpn_ne hpn_ne.symm (castCol_ne hn qFin) (c qFin)
                ((cuspStep d : 𝓞 F₀) * r * c qFin)
              calc cuspLift hBass hN δ d hclear (α := α) (ne_of_lt hpq) r *
                    cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn qFin) (c qFin) *
                    (cuspLift hBass hN δ d hclear (ne_of_lt hpq) r)⁻¹
                  = ⁅cuspLift hBass hN δ d hclear (α := α) (ne_of_lt hpq) r,
                      cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn qFin) (c qFin)⁆ *
                      cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn qFin) (c qFin) := by
                        rw [commutatorElement_def]
                        group
                _ = cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn qFin) (c qFin) *
                      cuspLift hBass hN δ d hclear hpn_ne
                        ((cuspStep d : 𝓞 F₀) * r * c qFin) := by
                        rw [hch, hextra.symm.eq]
            rw [hgxk]
            group
          · have hgxk : g * xk * g⁻¹ = xk := by
              have hcomm : Commute g xk :=
                cuspLift_comm hBass hN δ hd hclear (ne_of_lt hpq) (castCol_ne hn tk)
                  (fun heq ↦ hqk_eq (congrArg Fin.val heq)) hpn_ne r (c tk)
              rw [hcomm.eq]
              group
            rw [hgxk]
            by_cases hqk : q.1 < k
            · have hlt_succ : q.1 < k + 1 := by omega
              simp only [hqk, ↓reduceIte, hlt_succ]
              have hextra := cuspLift_comm (α := α) hBass hN δ hd hclear hpn_ne
                (castCol_ne hn tk) (castCol_ne hn tk).symm hpn_ne
                ((cuspStep d : 𝓞 F₀) * r * c qFin) (c tk)
              rw [mul_assoc, hextra.eq, ← mul_assoc]
            · have hnot_succ : ¬ q.1 < k + 1 := by omega
              simp [hqk, hnot_succ]
    have hlhs : g * colCover hn c * g⁻¹ = colCover hn dc := by
      have hs := hstep n le_rfl
      simp only [hqn, ↓reduceIte] at hs
      have hextra_eq : cuspLift hBass hN δ d hclear (α := α) hpn_ne
            ((cuspStep d : 𝓞 F₀) * r * c qFin) =
          colCover hn (fun t ↦ if t = pFin then (cuspStep d : 𝓞 F₀) * r * c qFin else 0) := by
        have hprod_single : ∀ (k : ℕ) (hk : k ≤ n),
            (finProd k fun t : Fin k ↦
              cuspLift hBass hN δ d hclear (α := α)
                (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
                (if (⟨t.1, lt_of_lt_of_le t.2 hk⟩ : Fin n) = pFin then
                  (cuspStep d : 𝓞 F₀) * r * c qFin else 0)) =
            if p.1 < k then
              cuspLift hBass hN δ d hclear (α := α) hpn_ne ((cuspStep d : 𝓞 F₀) * r * c qFin)
            else 1 := by
          intro k hk
          induction k with
          | zero => simp [finProd_zero]
          | succ k ih =>
              let fs : Fin (k + 1) → CentralCover (congElem F₀ N) α := fun t ↦
                cuspLift hBass hN δ d hclear (α := α)
                  (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
                  (if (⟨t.1, lt_of_lt_of_le t.2 hk⟩ : Fin n) = pFin then
                    (cuspStep d : 𝓞 F₀) * r * c qFin else 0)
              change finProd (k + 1) fs = _
              rw [finProd_succ]
              have hfs_eq : (fs ∘ Fin.castSucc) = fun t : Fin k ↦
                  cuspLift hBass hN δ d hclear (α := α)
                    (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩)
                    (if (⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩ : Fin n) = pFin then
                      (cuspStep d : 𝓞 F₀) * r * c qFin else 0) := rfl
              have hfs_last : fs (Fin.last k) =
                  cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn ⟨k, hk⟩)
                    (if (⟨k, hk⟩ : Fin n) = pFin then
                      (cuspStep d : 𝓞 F₀) * r * c qFin else 0) := rfl
              rw [hfs_eq, ih (Nat.le_of_succ_le hk), hfs_last]
              by_cases hpk_eq : p.1 = k
              · have hnot : ¬ p.1 < k := by omega
                have hlt : p.1 < k + 1 := by omega
                have ht_eq : (⟨k, hk⟩ : Fin n) = pFin := Fin.ext hpk_eq.symm
                simp only [hnot, ↓reduceIte, one_mul, ht_eq, hlt]
                cases p
                dsimp only at hpk_eq
                subst hpk_eq
                rfl
              · have ht_ne : (⟨k, hk⟩ : Fin n) ≠ pFin :=
                  fun heq ↦ hpk_eq (congrArg Fin.val heq).symm
                simp only [ht_ne, ↓reduceIte, cuspLift_zero hBass hN δ hd hclear, mul_one]
                by_cases hpk : p.1 < k
                · have hlt : p.1 < k + 1 := by omega
                  simp [hpk, hlt]
                · have hnot : ¬ p.1 < k + 1 := by omega
                  simp [hpk, hnot]
        have hps := hprod_single n le_rfl
        have hp_lt_n : p.1 < n := lt_trans hpq hqn
        simp only [hp_lt_n, ↓reduceIte] at hps
        exact hps.symm
      have hcc : (finProd n fun t : Fin n ↦
          cuspLift hBass hN δ d hclear (α := α) (castCol_ne hn ⟨t.1, lt_of_lt_of_le t.2 le_rfl⟩)
            (c ⟨t.1, lt_of_lt_of_le t.2 le_rfl⟩)) = colCover hn c := rfl
      rw [hcc] at hs
      rw [hs, hextra_eq, ← colCover_add]
    have hdc_eq : dc = cb := by
      have hb := congrArg CentralCover.base hlhs
      change coverBase (α := α) (g * colCover hn c * g⁻¹) = (colCover hn dc).base at hb
      rw [map_mul, map_mul, map_inv, coverBase_apply, coverBase_apply, cuspLift_base,
        colCover_base, colCover_base, hcb_eq] at hb
      have hsub_eq : (⟨colBase hn cb, colBase_mem hn cb⟩ : cuspColSub δ d (n + 1)) =
          ⟨colBase hn dc, colBase_mem hn dc⟩ := Subtype.ext hb
      have hc_eq := congrArg (colCoord hn) hsub_eq
      rw [colCoord_base, colCoord_base] at hc_eq
      exact hc_eq.symm
    rwa [← hdc_eq]
  have col_conj_col : ∀ {m n : ℕ} (hmn : m < n) (hn : n < N)
      (b : Fin m → 𝓞 F₀) (c cb : Fin n → 𝓞 F₀),
      colBase (lt_trans hmn hn) b * colBase hn c * (colBase (lt_trans hmn hn) b)⁻¹ =
        colBase hn cb →
      colCover (lt_trans hmn hn) b * colCover hn c * (colCover (lt_trans hmn hn) b)⁻¹ =
        colCover hn cb := by
    intro m n hmn hn b c cb
    let hmN : m < N := lt_trans hmn hn
    have hstep : ∀ (k : ℕ) (hk : k ≤ m) (ca cb_k : Fin n → 𝓞 F₀),
        (finProd k fun t : Fin k ↦
            cuspTransvec hBass hN δ d hclear (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) * colBase hn ca *
          (finProd k fun t : Fin k ↦
            cuspTransvec hBass hN δ d hclear (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩))⁻¹ = colBase hn cb_k →
        (finProd k fun t : Fin k ↦
            cuspLift hBass hN δ d hclear (α := α) (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) * colCover hn ca *
          (finProd k fun t : Fin k ↦
            cuspLift hBass hN δ d hclear (α := α) (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩))⁻¹ = colCover hn cb_k := by
      intro k hk
      induction k with
      | zero =>
          intro ca cb_k h0
          simp only [finProd_zero, one_mul, inv_one, mul_one] at h0 ⊢
          have hsub : (⟨colBase hn ca, colBase_mem hn ca⟩ : cuspColSub δ d (n + 1)) =
              ⟨colBase hn cb_k, colBase_mem hn cb_k⟩ := Subtype.ext h0
          have hc_eq := congrArg (colCoord hn) hsub
          rw [colCoord_base, colCoord_base] at hc_eq
          rw [hc_eq]
      | succ k ih =>
          intro ca cb_k hsucc
          let fp : Fin (k + 1) → CentralCover (congElem F₀ N) α := fun t ↦
            cuspLift hBass hN δ d hclear (α := α) (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
          let fb : Fin (k + 1) → congElem F₀ N := fun t ↦
            cuspTransvec hBass hN δ d hclear (castCol_ne hmN ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
              (b ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
          change finProd (k + 1) fb * colBase hn ca * (finProd (k + 1) fb)⁻¹ = _ at hsucc
          change finProd (k + 1) fp * colCover hn ca * (finProd (k + 1) fp)⁻¹ = _
          rw [finProd_succ] at hsucc ⊢
          let tk : Fin m := ⟨k, hk⟩
          let pk : Fin N := castCol hmN tk
          let qm : Fin N := ⟨m, hmN⟩
          have hpq : pk < qm := hk
          let rk := cuspLift hBass hN δ d hclear (α := α) (ne_of_lt hpq) (b tk)
          let bk := cuspTransvec hBass hN δ d hclear (ne_of_lt hpq) (b tk)
          have hfp_last : fp (Fin.last k) = rk := rfl
          have hfb_last : fb (Fin.last k) = bk := rfl
          rw [hfb_last] at hsucc
          rw [hfp_last]
          have hbk_mem : bk ∈ cuspColSub δ d (m + 1) := by
            rw [mem_cuspCol]
            dsimp only [bk]
            rw [cuspTransvec_mat]
            refine ⟨⟨fun i ↦ ?_, fun i l hil ↦ ?_, fun i l hil hml ↦ ?_⟩, fun i l hil ↦ ?_⟩
            · rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq]
              by_cases hpi : pk = i
              · subst hpi
                simp [(ne_of_lt hpq).symm]
              · simp [hpi]
            · rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hil),
                zero_add]
              by_cases hpi : pk = i
              · subst hpi
                have hlt : l.1 < k := hil
                have hne : qm ≠ l := fin_ne_val (ne_of_gt (lt_trans hlt hk))
                simp [hne]
              · simp [hpi]
            · rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hil),
                zero_add]
              have hne : qm ≠ l := fin_ne_val (ne_of_lt hml)
              by_cases hpi : pk = i
              · simp [hpi, hne]
              · simp [hpi]
            · rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hil.ne, zero_add]
              by_cases hpi : pk = i
              · by_cases hql : qm = l
                · refine ⟨b tk, ?_⟩
                  simp [hpi, hql]
                · exact ⟨0, by simp [hpi, hql]⟩
              · exact ⟨0, by simp [hpi]⟩
          obtain ⟨cmid, hcmid⟩ := conj_base_mem (by omega : m + 1 ≤ n) hn hbk_mem ca
          have hrk_conj := root_conj_col hpq hmn hn (b tk) ca cmid hcmid
          have hassoc_p : (finProd k (fp ∘ Fin.castSucc) * rk) * colCover hn ca *
              (finProd k (fp ∘ Fin.castSucc) * rk)⁻¹ =
              finProd k (fp ∘ Fin.castSucc) * (rk * colCover hn ca * rk⁻¹) *
                (finProd k (fp ∘ Fin.castSucc))⁻¹ := by group
          have hassoc_b : (finProd k (fb ∘ Fin.castSucc) * bk) * colBase hn ca *
              (finProd k (fb ∘ Fin.castSucc) * bk)⁻¹ =
              finProd k (fb ∘ Fin.castSucc) * (bk * colBase hn ca * bk⁻¹) *
                (finProd k (fb ∘ Fin.castSucc))⁻¹ := by group
          rw [hassoc_b, hcmid] at hsucc
          rw [hassoc_p, hrk_conj]
          exact ih (Nat.le_of_succ_le hk) cmid cb_k hsucc
    exact hstep m le_rfl c cb
  have hsplit_m : ∀ (m : ℕ) (hm : m ≤ N),
      ∃ φ_m : cuspColSub δ d m →* CentralCover (congElem F₀ N) α,
        (∀ u : cuspColSub δ d m, (φ_m u).base = u.1) ∧
        (∀ {n : ℕ} (_hmn : m ≤ n) (hn : n < N) (v : cuspColSub δ d m) (c cb : Fin n → 𝓞 F₀),
          v.1 * colBase hn c * v.1⁻¹ = colBase hn cb →
          φ_m v * colCover hn c * (φ_m v)⁻¹ = colCover hn cb) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hu_one : ∀ u : cuspColSub δ d 0, u.1 = 1 := fun u ↦ by
          apply cuspMat_inj δ
          rw [cuspMat_one]
          ext i j
          rcases lt_trichotomy i j with hij | rfl | hji
          · rw [u.2.1.2.2 i j hij (Nat.zero_le _), Matrix.one_apply_ne hij.ne]
          · rw [u.2.1.1 i, Matrix.one_apply_eq]
          · rw [u.2.1.2.1 i j hji, Matrix.one_apply_ne hji.ne']
        refine ⟨1, fun u ↦ (hu_one u).symm, fun {n} _ hn v c cb hcb ↦ ?_⟩
        rw [hu_one v, one_mul, inv_one, mul_one] at hcb
        simp only [MonoidHom.one_apply, one_mul, inv_one, mul_one]
        have hsub : (⟨colBase hn c, colBase_mem hn c⟩ : cuspColSub δ d (n + 1)) =
            ⟨colBase hn cb, colBase_mem hn cb⟩ := Subtype.ext hcb
        have hc_eq := congrArg (colCoord hn) hsub
        rw [colCoord_base, colCoord_base] at hc_eq
        rw [hc_eq]
    | succ m ih =>
        intro hm
        obtain ⟨φ_prev, hprev_base, hprev_conj⟩ := ih (Nat.le_of_succ_le hm)
        let f_succ (u : cuspColSub δ d (m + 1)) : CentralCover (congElem F₀ N) α :=
          colCover hm (colCoord hm u) * φ_prev ⟨colBase hm (-colCoord hm u) * u.1, tail_mem hm u⟩
        have hf_base : ∀ u : cuspColSub δ d (m + 1), (f_succ u).base = u.1 := fun u ↦ by
          change (colCover hm (colCoord hm u)).base * (φ_prev _).base = u.1
          rw [colCover_base, hprev_base]
          have hinv : colBase hm (colCoord hm u) * colBase hm (-colCoord hm u) = 1 := by
            rw [← colBase_add, add_neg_cancel, colBase_zero]
          calc colBase hm (colCoord hm u) * (colBase hm (-colCoord hm u) * u.1)
              = (colBase hm (colCoord hm u) * colBase hm (-colCoord hm u)) * u.1 := by group
            _ = u.1 := by rw [hinv, one_mul]
        have hf_conj : ∀ {n : ℕ} (hmn : m + 1 ≤ n) (hn : n < N) (v : cuspColSub δ d (m + 1))
            (c cb : Fin n → 𝓞 F₀),
            v.1 * colBase hn c * v.1⁻¹ = colBase hn cb →
            f_succ v * colCover hn c * (f_succ v)⁻¹ = colCover hn cb := by
          intro n hmn hn v c cb hcb
          let t : cuspColSub δ d m := ⟨colBase hm (-colCoord hm v) * v.1, tail_mem hm v⟩
          have hv_decomp : v.1 = colBase hm (colCoord hm v) * t.1 := by
            dsimp only [t]
            have hinv : colBase hm (colCoord hm v) * colBase hm (-colCoord hm v) = 1 := by
              rw [← colBase_add, add_neg_cancel, colBase_zero]
            calc v.1 = (colBase hm (colCoord hm v) * colBase hm (-colCoord hm v)) * v.1 := by
                  rw [hinv, one_mul]
              _ = colBase hm (colCoord hm v) * (colBase hm (-colCoord hm v) * v.1) := by group
          obtain ⟨cmid, hcmid⟩ := conj_base_mem (by omega : m ≤ n) hn t.2 c
          have ht_conj := hprev_conj (by omega : m ≤ n) hn t c cmid hcmid
          have hb_conj_eq : colBase hm (colCoord hm v) * colBase hn cmid *
              (colBase hm (colCoord hm v))⁻¹ = colBase hn cb := by
            rw [← hcmid]
            have hassoc : v.1 * colBase hn c * v.1⁻¹ =
                colBase hm (colCoord hm v) * (t.1 * colBase hn c * t.1⁻¹) *
                  (colBase hm (colCoord hm v))⁻¹ := by
              conv_lhs => rw [hv_decomp]
              group
            exact hassoc.symm.trans hcb
          have hcol_conj := col_conj_col (by omega : m < n) hn (colCoord hm v) cmid cb hb_conj_eq
          dsimp only [f_succ]
          have hp_assoc : (colCover hm (colCoord hm v) * φ_prev t) * colCover hn c *
              (colCover hm (colCoord hm v) * φ_prev t)⁻¹ =
              colCover hm (colCoord hm v) * (φ_prev t * colCover hn c * (φ_prev t)⁻¹) *
                (colCover hm (colCoord hm v))⁻¹ := by group
          rw [hp_assoc, ht_conj, hcol_conj]
        have hf_mul : ∀ u v : cuspColSub δ d (m + 1), f_succ (u * v) = f_succ u * f_succ v := by
          intro u v
          let cu := colCoord hm u
          let cv := colCoord hm v
          let tu : cuspColSub δ d m := ⟨colBase hm (-cu) * u.1, tail_mem hm u⟩
          let tv : cuspColSub δ d m := ⟨colBase hm (-cv) * v.1, tail_mem hm v⟩
          have hu_eq : u.1 = colBase hm cu * tu.1 := by
            dsimp only [tu]
            have hinv : colBase hm cu * colBase hm (-cu) = 1 := by
              rw [← colBase_add, add_neg_cancel, colBase_zero]
            calc u.1 = (colBase hm cu * colBase hm (-cu)) * u.1 := by rw [hinv, one_mul]
              _ = colBase hm cu * (colBase hm (-cu) * u.1) := by group
          have hv_eq : v.1 = colBase hm cv * tv.1 := by
            dsimp only [tv]
            have hinv : colBase hm cv * colBase hm (-cv) = 1 := by
              rw [← colBase_add, add_neg_cancel, colBase_zero]
            calc v.1 = (colBase hm cv * colBase hm (-cv)) * v.1 := by rw [hinv, one_mul]
              _ = colBase hm cv * (colBase hm (-cv) * v.1) := by group
          obtain ⟨cw, hcw⟩ := conj_base_mem le_rfl hm tu.2 cv
          have huv_eq : (u * v).1 = colBase hm (cu + cw) * (tu * tv).1 := by
            change u.1 * v.1 = colBase hm (cu + cw) * (tu.1 * tv.1)
            rw [hu_eq, hv_eq, colBase_add]
            calc colBase hm cu * tu.1 * (colBase hm cv * tv.1)
                = colBase hm cu * (tu.1 * colBase hm cv * tu.1⁻¹) * (tu.1 * tv.1) := by group
              _ = colBase hm cu * colBase hm cw * (tu.1 * tv.1) := by rw [hcw]
          have hcoord_uv : colCoord hm (u * v) = cu + cw := by
            funext s
            apply eq_cusp_quot hd
            rw [colCoord_spec hm (u * v) s]
            have hsm_lt : castCol hm s < ⟨m, hm⟩ := s.2
            have htail_zero : cuspMat δ (tu * tv).1 (castCol hm s) ⟨m, hm⟩ = 0 :=
              (tu * tv).2.1.2.2 (castCol hm s) ⟨m, hm⟩ hsm_lt le_rfl
            rw [huv_eq, cuspMat_mul, colBase_mat, add_mul, one_mul, Finset.sum_mul,
              Matrix.add_apply, htail_zero, zero_add, Matrix.sum_apply, Finset.sum_eq_single s]
            · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m, hm⟩]
              · simp only [Matrix.single_apply_same, (tu * tv).2.1.1 ⟨m, hm⟩, mul_one]
              · intro k _ hkm
                simp [hkm.symm]
              · intro hmu
                exact False.elim (hmu (Finset.mem_univ _))
            · intro t _ hts
              rw [Matrix.mul_apply]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              have ht_ne : castCol hm t ≠ castCol hm s :=
                fin_ne_val (fun hv ↦ hts (Fin.ext hv))
              simp [ht_ne]
            · intro hsu
              exact False.elim (hsu (Finset.mem_univ s))
          have htail_uv :
              (⟨colBase hm (-colCoord hm (u * v)) * (u * v).1, tail_mem hm (u * v)⟩ :
                cuspColSub δ d m) = tu * tv := by
            apply Subtype.ext
            dsimp only
            rw [hcoord_uv, huv_eq]
            have hinv : colBase hm (-(cu + cw)) * colBase hm (cu + cw) = 1 := by
              rw [← colBase_add, neg_add_cancel, colBase_zero]
            calc colBase hm (-(cu + cw)) * (colBase hm (cu + cw) * (tu * tv).1)
                = (colBase hm (-(cu + cw)) * colBase hm (cu + cw)) * (tu * tv).1 := by group
              _ = (tu * tv).1 := by rw [hinv, one_mul]
          dsimp only [f_succ]
          rw [htail_uv, hcoord_uv, colCover_add, φ_prev.map_mul tu tv]
          have hconj_tu := hprev_conj le_rfl hm tu cv cw hcw
          calc colCover hm cu * colCover hm cw * (φ_prev tu * φ_prev tv)
              = colCover hm cu * (φ_prev tu * colCover hm cv * (φ_prev tu)⁻¹) *
                  φ_prev tu * φ_prev tv := by
                    rw [hconj_tu]
                    group
            _ = (colCover hm cu * φ_prev tu) * (colCover hm cv * φ_prev tv) := by group
        exact ⟨MonoidHom.mk' f_succ hf_mul, hf_base, hf_conj⟩
  obtain ⟨φ_N, hN_base, _⟩ := hsplit_m N le_rfl
  exact ⟨φ_N, hN_base⟩

/-- Exact group homomorphism `cuspUpperSub δ d →* CentralCover (congElem F₀ N) α` splitting
`coverBase` over the cusp upper-unitriangular congruence subgroup (`5 ≤ N`)
(`\label{thm:gs-crs-split}`). -/
@[expose]
def cuspSplit {F₀ : Type*} [Field F₀] [CharZero F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)] :
    cuspUpperSub δ d →* CentralCover (congElem F₀ N) α :=
  Classical.choose (exists_cusp_split hBass hN δ hd hclear α)

/-- Base-section property `(cuspSplit ... u).base = u.1` (`\label{thm:gs-crs-split}`). -/
@[scoped simp]
theorem cuspSplit_base {F₀ : Type*} [Field F₀] [CharZero F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    (u : cuspUpperSub δ d) :
    (cuspSplit hBass hN δ hd hclear (α := α) u).base = u.1 :=
  Classical.choose_spec (exists_cusp_split hBass hN δ hd hclear α) u

/-! ### 3. Ground Realization over `ℚ` at Rank `5` -/

/-- Ground witness exercising `CuspCol`, `cuspColSub`, and `cuspUpperSub` over `ℚ` at rank `5`
(`\label{prop:gs-crs-ground}`). -/
theorem ground_cusp_split :
    CuspCol 1 2 (1 : Matrix (Fin 5) (Fin 5) ℚ) ∧
      (1 : congElem ℚ 5) ∈ cuspColSub (1 : GL (Fin 5) ℚ) 1 2 ∧
      (1 : congElem ℚ 5) ∈ cuspUpperSub (1 : GL (Fin 5) ℚ) 1 :=
  ⟨cuspCol_one 1 2, (cuspColSub 1 1 2).one_mem, (cuspUpperSub 1 1).one_mem⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootSplit

end
