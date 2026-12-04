module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbPlaneMatrices

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Smoothness of `Hilb^m(𝔸²)` at Staircase Monomial Ideals

For every monomial staircase ideal `staircaseIdeal K d hd` of colength `m` in `K[X, Y]` over an
algebraically closed field `K`, an explicit one-parameter matrix polarization over `K[t]` deforms
`staircaseIdeal K d hd` at `t = 0` to `m` distinct grid points at `t = 1`. Combining Krull-dimension
transfer (`le_ringKrullDim_localization_of_prime_le_two_maximals`) with the tangent-space bound
`finrank_hom_staircaseIdeal_le` proves `mem_smoothDimLocus_staircaseIdeal`.

## Main declarations

- `TauCeti.AlgebraicGeometry.mem_smoothDimLocus_staircaseIdeal`: smoothness of relative dimension
  `2 * m` at any `K`-point classifying a staircase monomial ideal in `Hilb^m(𝔸²_K)`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

/-! ### 3. Staircase polarization and smoothness at monomial staircase ideals -/

section StaircasePolarization

variable {K : Type u} [Field K]

private def boxWeight (h0 : ℕ) (xy : ℕ × ℕ) : ℕ :=
  xy.1 * (h0 + 1) + xy.2

private lemma boxWeight_injOn {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ} (hr : ∀ a, r ≤ a → d a = 0) :
    Set.InjOn (boxWeight (d 0)) (monomialBox d r : Set (ℕ × ℕ)) := by
  intro x hx y hy heq
  rw [Finset.mem_coe, mem_monomialBox_iff hd hr] at hx hy
  have hx2 : x.2 < d 0 + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le hx (hd (Nat.zero_le x.1)))
  have hy2 : y.2 < d 0 + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le hy (hd (Nat.zero_le y.1)))
  dsimp only [boxWeight] at heq
  have h1 : x.1 = y.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (x.1 + 1) * (d 0 + 1) ≤ y.1 * (d 0 + 1) := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have : (y.1 + 1) * (d 0 + 1) ≤ x.1 * (d 0 + 1) := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  have h2 : x.2 = y.2 := by rw [h1] at heq; omega
  exact Prod.ext h1 h2

private lemma boxWeight_mono {h0 : ℕ} {x y : ℕ × ℕ} (h1 : x.1 ≤ y.1) (h2 : x.2 ≤ y.2) :
    boxWeight h0 x ≤ boxWeight h0 y := by
  dsimp only [boxWeight]
  have := Nat.mul_le_mul_right (h0 + 1) h1
  omega

private noncomputable def orderedBoxEquiv {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) : Fin (monomialBox d r).card ≃ monomialBox d r :=
  let S := (monomialBox d r).image (boxWeight (d 0))
  have hcard : S.card = (monomialBox d r).card :=
    Finset.card_image_of_injOn (boxWeight_injOn hd hr)
  let e1 : Fin (monomialBox d r).card ≃ S :=
    (finCongr hcard.symm).trans (S.orderIsoOfFin rfl).toEquiv
  let e2 : monomialBox d r ≃ S :=
    Equiv.ofBijective
      (fun x ↦ ⟨boxWeight (d 0) x.1, Finset.mem_image_of_mem _ x.2⟩)
      ⟨fun x y h ↦ Subtype.ext (boxWeight_injOn hd hr x.2 y.2 (congrArg Subtype.val h)),
       fun ⟨w, hw⟩ ↦ by
         obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.1 hw
         exact ⟨⟨xy, hxy⟩, rfl⟩⟩
  e1.trans e2.symm

private lemma boxWeight_orderedBoxEquiv_strictMono {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) :
    StrictMono fun i : Fin (monomialBox d r).card ↦
      boxWeight (d 0) (orderedBoxEquiv hd hr i).1 := by
  intro i j hij
  have hval : ∀ k : Fin (monomialBox d r).card,
      boxWeight (d 0) (orderedBoxEquiv hd hr k).1 =
        (((monomialBox d r).image (boxWeight (d 0))).orderIsoOfFin rfl
          (finCongr (Finset.card_image_of_injOn (boxWeight_injOn hd hr)).symm k)).1 := by
    intro k
    dsimp only [orderedBoxEquiv, Equiv.trans_apply]
    set S := (monomialBox d r).image (boxWeight (d 0))
    set w : S := (S.orderIsoOfFin rfl)
      (finCongr (Finset.card_image_of_injOn (boxWeight_injOn hd hr)).symm k)
    let e2 : monomialBox d r ≃ S :=
      Equiv.ofBijective
        (fun x ↦ ⟨boxWeight (d 0) x.1, Finset.mem_image_of_mem _ x.2⟩)
        ⟨fun x y h ↦ Subtype.ext (boxWeight_injOn hd hr x.2 y.2 (congrArg Subtype.val h)),
         fun ⟨u, hu⟩ ↦ by
           obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.1 hu
           exact ⟨⟨xy, hxy⟩, rfl⟩⟩
    exact congrArg Subtype.val (e2.apply_symm_apply w)
  dsimp only
  rw [hval i, hval j]
  exact ((monomialBox d r).image (boxWeight (d 0))).orderIsoOfFin rfl |>.strictMono
    (show finCongr _ i < finCongr _ j from hij)

private lemma orderedBoxEquiv_zero {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (hm : 0 < (monomialBox d r).card) :
    (orderedBoxEquiv hd hr ⟨0, hm⟩).1 = (0, 0) := by
  have h0mem : (0, 0) ∈ monomialBox d r := by
    rw [mem_monomialBox_iff hd hr]
    by_contra h0
    have hd0 : d 0 = 0 := Nat.eq_zero_of_not_pos h0
    have hemp : monomialBox d r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro xy hxy
      rw [mem_monomialBox_iff hd hr] at hxy
      have := lt_of_lt_of_le hxy (hd (Nat.zero_le xy.1))
      rw [hd0] at this
      exact Nat.not_lt_zero _ this
    rw [hemp, Finset.card_empty] at hm
    exact Nat.lt_irrefl 0 hm
  let k0 := (orderedBoxEquiv hd hr).symm ⟨(0, 0), h0mem⟩
  have hk0 : k0 = ⟨0, hm⟩ := by
    by_contra hne
    have hlt : (⟨0, hm⟩ : Fin (monomialBox d r).card) < k0 :=
      lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hne)
    have hw := boxWeight_orderedBoxEquiv_strictMono hd hr hlt
    have hk0_eq : (orderedBoxEquiv hd hr k0).1 = (0, 0) := by
      simp [k0]
    dsimp only at hw
    rw [hk0_eq] at hw
    dsimp only [boxWeight] at hw
    omega
  rw [← hk0]
  simp [k0]

private noncomputable def polarTX {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (α : ℕ ↪ K) :
    Matrix (Fin (monomialBox d r).card) (Fin (monomialBox d r).card) (Polynomial K) :=
  let e := orderedBoxEquiv hd hr
  Matrix.of fun j i ↦
    (if j = i then Polynomial.X * Polynomial.C (α (e j).1.1) else 0) +
    (if (e i).1.1 + 1 = (e j).1.1 ∧ (e i).1.2 = (e j).1.2 then 1 else 0)

private noncomputable def polarTY {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (β : ℕ ↪ K) :
    Matrix (Fin (monomialBox d r).card) (Fin (monomialBox d r).card) (Polynomial K) :=
  let e := orderedBoxEquiv hd hr
  Matrix.of fun j i ↦
    (if j = i then Polynomial.X * Polynomial.C (β (e j).1.2) else 0) +
    (if (e i).1.1 = (e j).1.1 ∧ (e i).1.2 + 1 = (e j).1.2 then 1 else 0)

private lemma polarTX_mul_polarTY {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (α β : ℕ ↪ K) :
    polarTX hd hr α * polarTY hd hr β = polarTY hd hr β * polarTX hd hr α := by
  refine Matrix.ext fun j i ↦ ?_
  change (∑ k, polarTX hd hr α j k * polarTY hd hr β k i) =
    ∑ k, polarTY hd hr β j k * polarTX hd hr α k i
  simp only [polarTX, polarTY, Matrix.of_apply, add_mul, mul_add, Finset.sum_add_distrib]
  set e := orderedBoxEquiv hd hr
  have h1 : (∑ k, (if j = k then Polynomial.X * Polynomial.C (α (e j).1.1) else 0) *
        (if k = i then Polynomial.X * Polynomial.C (β (e k).1.2) else 0)) =
      (∑ k, (if j = k then Polynomial.X * Polynomial.C (β (e j).1.2) else 0) *
        (if k = i then Polynomial.X * Polynomial.C (α (e k).1.1) else 0)) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  have h2 : (∑ k, (if j = k then Polynomial.X * Polynomial.C (α (e j).1.1) else 0) *
        (if (e i).1.1 = (e k).1.1 ∧ (e i).1.2 + 1 = (e k).1.2 then 1 else 0)) =
      (∑ k, (if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2 then 1 else 0) *
        (if k = i then Polynomial.X * Polynomial.C (α (e k).1.1) else 0)) := by
    have hL : (∑ k, (if j = k then Polynomial.X * Polynomial.C (α (e j).1.1) else 0) *
          (if (e i).1.1 = (e k).1.1 ∧ (e i).1.2 + 1 = (e k).1.2 then 1 else 0)) =
        Polynomial.X * Polynomial.C (α (e j).1.1) *
          (if (e i).1.1 = (e j).1.1 ∧ (e i).1.2 + 1 = (e j).1.2 then 1 else 0) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hR : (∑ k, (if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2 then 1 else 0) *
          (if k = i then Polynomial.X * Polynomial.C (α (e k).1.1) else 0)) =
        (if (e i).1.1 = (e j).1.1 ∧ (e i).1.2 + 1 = (e j).1.2 then 1 else 0) *
          (Polynomial.X * Polynomial.C (α (e i).1.1)) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hL, hR]
    split_ifs with h
    · rw [h.1]; ring
    · ring
  have h3 : (∑ k, (if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2 then 1 else 0) *
        (if k = i then Polynomial.X * Polynomial.C (β (e k).1.2) else 0)) =
      (∑ k, (if j = k then Polynomial.X * Polynomial.C (β (e j).1.2) else 0) *
        (if (e i).1.1 + 1 = (e k).1.1 ∧ (e i).1.2 = (e k).1.2 then 1 else 0)) := by
    have hL : (∑ k, (if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2 then 1 else 0) *
          (if k = i then Polynomial.X * Polynomial.C (β (e k).1.2) else 0)) =
        (if (e i).1.1 + 1 = (e j).1.1 ∧ (e i).1.2 = (e j).1.2 then 1 else 0) *
          (Polynomial.X * Polynomial.C (β (e i).1.2)) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hR : (∑ k, (if j = k then Polynomial.X * Polynomial.C (β (e j).1.2) else 0) *
          (if (e i).1.1 + 1 = (e k).1.1 ∧ (e i).1.2 = (e k).1.2 then 1 else 0)) =
        Polynomial.X * Polynomial.C (β (e j).1.2) *
          (if (e i).1.1 + 1 = (e j).1.1 ∧ (e i).1.2 = (e j).1.2 then 1 else 0) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hL, hR]
    split_ifs with h
    · rw [h.2]; ring
    · ring
  have h4 : (∑ k, (if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2 then
        (1 : Polynomial K) else 0) *
        (if (e i).1.1 = (e k).1.1 ∧ (e i).1.2 + 1 = (e k).1.2 then 1 else 0)) =
      (∑ k, (if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2 then (1 : Polynomial K) else 0) *
        (if (e i).1.1 + 1 = (e k).1.1 ∧ (e i).1.2 = (e k).1.2 then 1 else 0)) := by
    by_cases hstep : (e i).1.1 + 1 = (e j).1.1 ∧ (e i).1.2 + 1 = (e j).1.2
    · have hjmem := (mem_monomialBox_iff hd hr).1 (e j).2
      have hk1_mem : ((e i).1.1, (e j).1.2) ∈ monomialBox d r := by
        rw [mem_monomialBox_iff hd hr]
        exact lt_of_lt_of_le hjmem (hd (by omega))
      have hk2_mem : ((e j).1.1, (e i).1.2) ∈ monomialBox d r := by
        rw [mem_monomialBox_iff hd hr]
        dsimp only
        omega
      let k1 := e.symm ⟨((e i).1.1, (e j).1.2), hk1_mem⟩
      let k2 := e.symm ⟨((e j).1.1, (e i).1.2), hk2_mem⟩
      have hL : ∀ k, (if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2 then
            (1 : Polynomial K) else 0) *
          (if (e i).1.1 = (e k).1.1 ∧ (e i).1.2 + 1 = (e k).1.2 then 1 else 0) =
          if k = k1 then 1 else 0 := fun k ↦ by
        by_cases hk : k = k1
        · subst hk
          have hek : (e k1).1 = ((e i).1.1, (e j).1.2) := by simp [k1]
          simp [hek, hstep]
        · simp only [hk, ↓reduceIte]
          split_ifs with ha hb
          · exfalso
            exact hk (e.injective (Subtype.ext (Prod.ext
              (by simp [k1, hb.1]) (by simp [k1, ha.2]))))
          all_goals simp
      have hR : ∀ k, (if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2 then
            (1 : Polynomial K) else 0) *
          (if (e i).1.1 + 1 = (e k).1.1 ∧ (e i).1.2 = (e k).1.2 then 1 else 0) =
          if k = k2 then 1 else 0 := fun k ↦ by
        by_cases hk : k = k2
        · subst hk
          have hek : (e k2).1 = ((e j).1.1, (e i).1.2) := by simp [k2]
          simp [hek, hstep]
        · simp only [hk, ↓reduceIte]
          split_ifs with ha hb
          · exfalso
            exact hk (e.injective (Subtype.ext (Prod.ext
              (by simp [k2, ha.1]) (by simp [k2, hb.2]))))
          all_goals simp
      simp_rw [hL, hR]
      simp
    · have hL0 : ∀ k, (if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2 then
            (1 : Polynomial K) else 0) *
          (if (e i).1.1 = (e k).1.1 ∧ (e i).1.2 + 1 = (e k).1.2 then 1 else 0) = 0 := fun k ↦ by
        split_ifs with ha hb
        · exfalso; exact hstep ⟨by omega, by omega⟩
        all_goals simp
      have hR0 : ∀ k, (if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2 then
            (1 : Polynomial K) else 0) *
          (if (e i).1.1 + 1 = (e k).1.1 ∧ (e i).1.2 = (e k).1.2 then 1 else 0) = 0 := fun k ↦ by
        split_ifs with ha hb
        · exfalso; exact hstep ⟨by omega, by omega⟩
        all_goals simp
      simp_rw [hL0, hR0]
  linear_combination h1 + h2 + h3 + h4

private lemma polarTX_mulVec_apply {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (α : ℕ ↪ K)
    (v : Fin (monomialBox d r).card → Polynomial K) (j : Fin (monomialBox d r).card) :
    ((polarTX hd hr α).mulVec v) j =
      Polynomial.X * Polynomial.C (α (orderedBoxEquiv hd hr j).1.1) * v j +
      ∑ k, (if (orderedBoxEquiv hd hr k).1.1 + 1 = (orderedBoxEquiv hd hr j).1.1 ∧
        (orderedBoxEquiv hd hr k).1.2 = (orderedBoxEquiv hd hr j).1.2 then v k else 0) := by
  simp only [Matrix.mulVec, dotProduct, polarTX, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma polarTY_mulVec_apply {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (β : ℕ ↪ K)
    (v : Fin (monomialBox d r).card → Polynomial K) (j : Fin (monomialBox d r).card) :
    ((polarTY hd hr β).mulVec v) j =
      Polynomial.X * Polynomial.C (β (orderedBoxEquiv hd hr j).1.2) * v j +
      ∑ k, (if (orderedBoxEquiv hd hr k).1.1 = (orderedBoxEquiv hd hr j).1.1 ∧
        (orderedBoxEquiv hd hr k).1.2 + 1 = (orderedBoxEquiv hd hr j).1.2 then v k else 0) := by
  simp only [Matrix.mulVec, dotProduct, polarTY, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma polar_monom_eval_props {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (hm : 0 < (monomialBox d r).card) (α β : ℕ ↪ K) :
    ∀ p q : ℕ, q < d p →
      (∀ j : Fin (monomialBox d r).card,
        ((orderedBoxEquiv hd hr j).1.1 > p ∨ (orderedBoxEquiv hd hr j).1.2 > q) →
          evalVec (polarTX hd hr α) (polarTY hd hr β) (Pi.single ⟨0, hm⟩ 1)
            (planeMonom K p q) j = 0) ∧
      (∀ j : Fin (monomialBox d r).card,
        (orderedBoxEquiv hd hr j).1.1 = p ∧ (orderedBoxEquiv hd hr j).1.2 = q →
          evalVec (polarTX hd hr α) (polarTY hd hr β) (Pi.single ⟨0, hm⟩ 1)
            (planeMonom K p q) j = 1) := by
  set e := orderedBoxEquiv hd hr
  let TX := polarTX hd hr α
  let TY := polarTY hd hr β
  let v₀ : Fin (monomialBox d r).card → Polynomial K := Pi.single ⟨0, hm⟩ 1
  have h0eq : (e ⟨0, hm⟩).1 = (0, 0) := orderedBoxEquiv_zero hd hr hm
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero =>
      intro _
      rw [evalVec_planeMonom, pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mulVec]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hne : j ≠ ⟨0, hm⟩ := fun h ↦ by rw [h, h0eq] at hj; omega
        exact Pi.single_eq_of_ne hne _
      · have heq : j = ⟨0, hm⟩ := e.injective (Subtype.ext (Prod.ext (by rw [h0eq]; exact hj.1)
          (by rw [h0eq]; exact hj.2)))
        rw [heq, Pi.single_eq_same]
    | succ q ihq =>
      intro hq1
      have hq : q < d 0 := lt_trans (Nat.lt_succ_self q) hq1
      obtain ⟨hvan, hdiag⟩ := ihq hq
      have hstep : evalVec TX TY v₀ (planeMonom K 0 (q + 1)) =
          TY.mulVec (evalVec TX TY v₀ (planeMonom K 0 q)) := by
        rw [evalVec_planeMonom, evalVec_planeMonom, pow_zero, Matrix.one_mul, Matrix.one_mul,
          pow_succ', Matrix.mulVec_mulVec]
      rw [hstep]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rw [polarTY_mulVec_apply]
        have h1 : evalVec TX TY v₀ (planeMonom K 0 q) j = 0 := hvan j (by omega)
        rw [h1, mul_zero, zero_add]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · have hk' : (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2 := hk
          exact hvan k (by omega)
        · rfl
      · rw [polarTY_mulVec_apply]
        have h1 : evalVec TX TY v₀ (planeMonom K 0 q) j = 0 := hvan j (by omega)
        rw [h1, mul_zero, zero_add]
        have hk0_mem : (0, q) ∈ monomialBox d r := (mem_monomialBox_iff hd hr).2 hq
        let k0 := e.symm ⟨(0, q), hk0_mem⟩
        have hterm : ∀ k, (if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2
            then evalVec TX TY v₀ (planeMonom K 0 q) k else 0) = if k = k0 then 1 else 0 := by
          intro k
          by_cases hk : k = k0
          · subst hk
            have hek : (e k0).1 = (0, q) := by simp [k0]
            have hcond : (e k0).1.1 = (e j).1.1 ∧ (e k0).1.2 + 1 = (e j).1.2 :=
              ⟨by rw [hek, hj.1], by rw [hek, hj.2]⟩
            simp only [hcond, ↓reduceIte]
            exact hdiag k0 ⟨by rw [hek], by rw [hek]⟩
          · simp only [hk, ↓reduceIte]
            split_ifs with hc
            · exfalso
              have h1 : (e k).1.1 = (e k0).1.1 := by simp [k0, hc.1, hj.1]
              have h2 : (e k).1.2 = (e k0).1.2 := by
                have hc2 := hc.2
                have hj2 := hj.2
                have hk02 : (e k0).1.2 = q := by simp [k0]
                omega
              exact hk (e.injective (Subtype.ext (Prod.ext h1 h2)))
            · rfl
        have hsum : (∑ k, if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2
            then evalVec TX TY v₀ (planeMonom K 0 q) k else 0) = 1 := by
          simp_rw [hterm]; simp
        exact hsum
  | succ p ihp =>
    intro q hqp1
    have hqp : q < d p := lt_of_lt_of_le hqp1 (hd (Nat.le_succ p))
    obtain ⟨hvan, hdiag⟩ := ihp q hqp
    have hstep : evalVec TX TY v₀ (planeMonom K (p + 1) q) =
        TX.mulVec (evalVec TX TY v₀ (planeMonom K p q)) := by
      rw [evalVec_planeMonom, evalVec_planeMonom, pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hstep]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [polarTX_mulVec_apply]
      have h1 : evalVec TX TY v₀ (planeMonom K p q) j = 0 := hvan j (by omega)
      rw [h1, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · have hk' : (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2 := hk
        exact hvan k (by omega)
      · rfl
    · rw [polarTX_mulVec_apply]
      have h1 : evalVec TX TY v₀ (planeMonom K p q) j = 0 := hvan j (by omega)
      rw [h1, mul_zero, zero_add]
      have hk0_mem : (p, q) ∈ monomialBox d r := (mem_monomialBox_iff hd hr).2 hqp
      let k0 := e.symm ⟨(p, q), hk0_mem⟩
      have hterm : ∀ k, (if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2
          then evalVec TX TY v₀ (planeMonom K p q) k else 0) = if k = k0 then 1 else 0 := by
        intro k
        by_cases hk : k = k0
        · subst hk
          have hek : (e k0).1 = (p, q) := by simp [k0]
          have hcond : (e k0).1.1 + 1 = (e j).1.1 ∧ (e k0).1.2 = (e j).1.2 :=
            ⟨by rw [hek, hj.1], by rw [hek, hj.2]⟩
          simp only [hcond, ↓reduceIte]
          exact hdiag k0 ⟨by rw [hek], by rw [hek]⟩
        · simp only [hk, ↓reduceIte]
          split_ifs with hc
          · exfalso
            have h1 : (e k).1.1 = (e k0).1.1 := by
              have hc1 := hc.1
              have hj1 := hj.1
              have hk01 : (e k0).1.1 = p := by simp [k0]
              omega
            have h2 : (e k).1.2 = (e k0).1.2 := by simp [k0, hc.2, hj.2]
            exact hk (e.injective (Subtype.ext (Prod.ext h1 h2)))
          · rfl
      have hsum : (∑ k, if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2
          then evalVec TX TY v₀ (planeMonom K p q) k else 0) = 1 := by
        simp_rw [hterm]; simp
      exact hsum

private lemma isUnit_det_polarBasisMatrix {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (hm : 0 < (monomialBox d r).card) (α β : ℕ ↪ K) :
    IsUnit (evalBasisMatrix (polarTX hd hr α) (polarTY hd hr β)
      (Pi.single ⟨0, hm⟩ 1)
      (fun i ↦ planeMonom K (orderedBoxEquiv hd hr i).1.1 (orderedBoxEquiv hd hr i).1.2)).det := by
  set e := orderedBoxEquiv hd hr
  let U := evalBasisMatrix (polarTX hd hr α) (polarTY hd hr β) (Pi.single ⟨0, hm⟩ 1)
    (fun i ↦ planeMonom K (e i).1.1 (e i).1.2)
  have htri : U.BlockTriangular id := by
    intro j i hij
    have hlt : boxWeight (d 0) (e i).1 < boxWeight (d 0) (e j).1 :=
      boxWeight_orderedBoxEquiv_strictMono hd hr hij
    have hor : (e j).1.1 > (e i).1.1 ∨ (e j).1.2 > (e i).1.2 := by
      by_contra h
      push Not at h
      have hle := boxWeight_mono (h0 := d 0) h.1 h.2
      omega
    dsimp only [U]
    rw [evalBasisMatrix_apply]
    exact (polar_monom_eval_props hd hr hm α β (e i).1.1 (e i).1.2
      ((mem_monomialBox_iff hd hr).1 (e i).2)).1 j hor
  have hdiag : ∀ i, U i i = 1 := fun i ↦ by
    dsimp only [U]
    rw [evalBasisMatrix_apply]
    exact (polar_monom_eval_props hd hr hm α β (e i).1.1 (e i).1.2
      ((mem_monomialBox_iff hd hr).1 (e i).2)).2 i ⟨rfl, rfl⟩
  have hdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [hdiag]
  rw [hdet]
  exact isUnit_one

private lemma evalVec_polar_zero_apply {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (hm : 0 < (monomialBox d r).card) (α β : ℕ ↪ K)
    (p : MvPolynomial (Fin 2) K) (j : Fin (monomialBox d r).card) :
    evalVec ((polarTX hd hr α).map (Polynomial.aeval (0 : K)))
      ((polarTY hd hr β).map (Polynomial.aeval (0 : K)))
      ((Polynomial.aeval (0 : K)) ∘ Pi.single ⟨0, hm⟩ (1 : Polynomial K)) p j =
      p.coeff (planeDeg (orderedBoxEquiv hd hr j).1.1 (orderedBoxEquiv hd hr j).1.2) := by
  set e := orderedBoxEquiv hd hr
  let ρ0 : Polynomial K →ₐ[K] K := Polynomial.aeval 0
  let TX0 := (polarTX hd hr α).map ρ0
  let TY0 := (polarTY hd hr β).map ρ0
  let v0 : Fin (monomialBox d r).card → K := ρ0 ∘ Pi.single ⟨0, hm⟩ (1 : Polynomial K)
  have h0eq : (e ⟨0, hm⟩).1 = (0, 0) := orderedBoxEquiv_zero hd hr hm
  have hv0 : v0 = Pi.single ⟨0, hm⟩ (1 : K) := by
    funext k
    dsimp only [v0, Function.comp_apply]
    by_cases hk : k = ⟨0, hm⟩
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  have hTX0 : ∀ v j', (TX0.mulVec v) j' =
      ∑ k, if (e k).1.1 + 1 = (e j').1.1 ∧ (e k).1.2 = (e j').1.2 then v k else 0 := by
    intro v j'
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [TX0, ρ0, Matrix.map_apply, polarTX, Matrix.of_apply, map_add]
    split_ifs <;> simp
  have hTY0 : ∀ v j', (TY0.mulVec v) j' =
      ∑ k, if (e k).1.1 = (e j').1.1 ∧ (e k).1.2 + 1 = (e j').1.2 then v k else 0 := by
    intro v j'
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [TY0, ρ0, Matrix.map_apply, polarTY, Matrix.of_apply, map_add]
    split_ifs <;> simp
  have hmon : ∀ a b : ℕ, ∀ j',
      ((TX0 ^ a * TY0 ^ b).mulVec v0) j' =
        if (e j').1.1 = a ∧ (e j').1.2 = b then (1 : K) else 0 := by
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero =>
        intro j'
        rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mulVec, hv0]
        by_cases hj' : j' = ⟨0, hm⟩
        · subst hj'; simp [h0eq]
        · have hnot : ¬ ((e j').1.1 = 0 ∧ (e j').1.2 = 0) := by
            rintro ⟨h1, h2⟩
            exact hj' (e.injective (Subtype.ext (Prod.ext (by rw [h0eq]; exact h1)
              (by rw [h0eq]; exact h2))))
          simp [Pi.single_eq_of_ne hj', hnot]
      | succ b ihb =>
        intro j'
        have ihb' : ∀ k, ((TY0 ^ b).mulVec v0) k =
            if (e k).1.1 = 0 ∧ (e k).1.2 = b then (1 : K) else 0 := fun k ↦ by
          simpa only [pow_zero, Matrix.one_mul] using ihb k
        rw [pow_zero, Matrix.one_mul, pow_succ', ← Matrix.mulVec_mulVec, hTY0]
        simp_rw [ihb']
        by_cases hhit : (e j').1.1 = 0 ∧ (e j').1.2 = b + 1
        · have hR : (if (e j').1.1 = 0 ∧ (e j').1.2 = b + 1 then (1 : K) else 0) = 1 := by
            simp [hhit]
          rw [hR]
          have hjmem := (mem_monomialBox_iff hd hr).1 (e j').2
          have hk0_mem : (0, b) ∈ monomialBox d r := by
            rw [mem_monomialBox_iff hd hr]
            dsimp only
            rw [← hhit.1]
            omega
          let k0 := e.symm ⟨(0, b), hk0_mem⟩
          have hterm : ∀ k, (if (e k).1.1 = (e j').1.1 ∧ (e k).1.2 + 1 = (e j').1.2
              then (if (e k).1.1 = 0 ∧ (e k).1.2 = b then (1 : K) else 0) else 0) =
              if k = k0 then 1 else 0 := fun k ↦ by
            by_cases hk : k = k0
            · subst hk
              have hek : (e k0).1 = (0, b) := by simp [k0]
              simp [hek, hhit]
            · simp only [hk, ↓reduceIte]
              split_ifs with h1 h2
              · exfalso
                exact hk (e.injective (Subtype.ext (Prod.ext (by simp [k0, h2.1])
                  (by simp [k0, h2.2]))))
              all_goals rfl
          simp_rw [hterm]; simp
        · have hR : (if (e j').1.1 = 0 ∧ (e j').1.2 = b + 1 then (1 : K) else 0) = 0 := by
            simp [hhit]
          rw [hR]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with h1 h2
          · exfalso; exact hhit ⟨by omega, by omega⟩
          all_goals rfl
    | succ a iha =>
      intro b j'
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hTX0]
      simp_rw [iha b]
      by_cases hhit : (e j').1.1 = a + 1 ∧ (e j').1.2 = b
      · have hR : (if (e j').1.1 = a + 1 ∧ (e j').1.2 = b then (1 : K) else 0) = 1 := by
          simp [hhit]
        rw [hR]
        have hjmem := (mem_monomialBox_iff hd hr).1 (e j').2
        have hk0_mem : (a, b) ∈ monomialBox d r := by
          rw [mem_monomialBox_iff hd hr]
          have : b < d (a + 1) := by rw [← hhit.1, ← hhit.2]; exact hjmem
          exact lt_of_lt_of_le this (hd (Nat.le_succ a))
        let k0 := e.symm ⟨(a, b), hk0_mem⟩
        have hterm : ∀ k, (if (e k).1.1 + 1 = (e j').1.1 ∧ (e k).1.2 = (e j').1.2
            then (if (e k).1.1 = a ∧ (e k).1.2 = b then (1 : K) else 0) else 0) =
            if k = k0 then 1 else 0 := fun k ↦ by
          by_cases hk : k = k0
          · subst hk
            have hek : (e k0).1 = (a, b) := by simp [k0]
            simp [hek, hhit]
          · simp only [hk, ↓reduceIte]
            split_ifs with h1 h2
            · exfalso
              exact hk (e.injective (Subtype.ext (Prod.ext (by simp [k0, h2.1])
                (by simp [k0, h2.2]))))
            all_goals rfl
        simp_rw [hterm]; simp
      · have hR : (if (e j').1.1 = a + 1 ∧ (e j').1.2 = b then (1 : K) else 0) = 0 := by
          simp [hhit]
        rw [hR]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with h1 h2
        · exfalso; exact hhit ⟨by omega, by omega⟩
        all_goals rfl
  induction p using MvPolynomial.induction_on' with
  | monomial f c =>
    rw [evalVec_def, evalMat_monomial, Matrix.smul_mulVec, Pi.smul_apply, Algebra.algebraMap_self,
      RingHom.id_apply, smul_eq_mul, hmon (f 0) (f 1) j, MvPolynomial.coeff_monomial]
    by_cases hf : f = planeDeg (e j).1.1 (e j).1.2
    · subst hf; simp
    · have hne : ¬ ((e j).1.1 = f 0 ∧ (e j).1.2 = f 1) := fun ⟨h0, h1⟩ ↦
        hf (by rw [← planeDeg_eq_self f, h0, h1])
      simp [hf, hne]
  | add p₁ p₂ h₁ h₂ =>
    rw [evalVec_add, Pi.add_apply, h₁, h₂]
    exact (map_add (MvPolynomial.lcoeff K _) p₁ p₂).symm

private noncomputable def eigenFactor (α : ℕ ↪ K) (a a' : ℕ) : K :=
  if a ≤ a' then ∏ k ∈ Finset.Ico a a', (α a - α (k + 1))⁻¹ else 0

private lemma eigenFactor_self (α : ℕ ↪ K) (a : ℕ) : eigenFactor α a a = 1 := by
  simp [eigenFactor]

private lemma eigenFactor_of_lt (α : ℕ ↪ K) {a a' : ℕ} (h : a' < a) :
    eigenFactor α a a' = 0 := by
  simp [eigenFactor, Nat.not_le.2 h]

private lemma eigenFactor_step (α : ℕ ↪ K) {a p : ℕ} (h : a ≤ p) :
    α (p + 1) * eigenFactor α a (p + 1) + eigenFactor α a p = α a * eigenFactor α a (p + 1) := by
  have h1 : eigenFactor α a (p + 1) = (α a - α (p + 1))⁻¹ * eigenFactor α a p := by
    simp only [eigenFactor, h, Nat.le_succ_of_le h, ↓reduceIte]
    rw [Nat.Ico_succ_right_eq_insert_Ico h, Finset.prod_insert (by simp)]
  have hne : α a - α (p + 1) ≠ 0 := sub_ne_zero.2 fun heq ↦ by
    have := α.injective heq
    omega
  rw [h1]
  have hring : (α (p + 1) * (α a - α (p + 1))⁻¹ + 1) = α a * (α a - α (p + 1))⁻¹ := by
    field_simp [hne]
    ring
  calc α (p + 1) * ((α a - α (p + 1))⁻¹ * eigenFactor α a p) + eigenFactor α a p
      = (α (p + 1) * (α a - α (p + 1))⁻¹ + 1) * eigenFactor α a p := by ring
    _ = α a * ((α a - α (p + 1))⁻¹ * eigenFactor α a p) := by rw [hring]; ring

private noncomputable def eigenMatrix {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (α β : ℕ ↪ K) :
    Matrix (Fin (monomialBox d r).card) (Fin (monomialBox d r).card) K :=
  let e := orderedBoxEquiv hd hr
  Matrix.of fun j i ↦ eigenFactor α (e i).1.1 (e j).1.1 * eigenFactor β (e i).1.2 (e j).1.2

private lemma isUnit_det_eigenMatrix {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (α β : ℕ ↪ K) :
    IsUnit (eigenMatrix hd hr α β).det := by
  set e := orderedBoxEquiv hd hr
  set V := eigenMatrix hd hr α β
  have htri : V.BlockTriangular OrderDual.toDual := by
    intro j i hij
    have hlt : boxWeight (d 0) (e j).1 < boxWeight (d 0) (e i).1 :=
      boxWeight_orderedBoxEquiv_strictMono hd hr hij
    have hor : (e j).1.1 < (e i).1.1 ∨ (e j).1.2 < (e i).1.2 := by
      by_contra h
      push Not at h
      have hle := boxWeight_mono (h0 := d 0) h.1 h.2
      omega
    dsimp only [V, eigenMatrix, Matrix.of_apply]
    rcases hor with ha | hb
    · rw [eigenFactor_of_lt α ha, zero_mul]
    · rw [eigenFactor_of_lt β hb, mul_zero]
  have hdiag : ∀ i, V i i = 1 := fun i ↦ by
    simp [V, eigenMatrix, eigenFactor_self]
  have hdet : V.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular V htri]
    simp [hdiag]
  rw [hdet]
  exact isUnit_one

private lemma polarOne_mul_eigenMatrix {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (α β : ℕ ↪ K) :
    (polarTX hd hr α).map (Polynomial.aeval (1 : K)) * eigenMatrix hd hr α β =
      eigenMatrix hd hr α β *
        Matrix.diagonal (fun i ↦ α (orderedBoxEquiv hd hr i).1.1) ∧
    (polarTY hd hr β).map (Polynomial.aeval (1 : K)) * eigenMatrix hd hr α β =
      eigenMatrix hd hr α β *
        Matrix.diagonal (fun i ↦ β (orderedBoxEquiv hd hr i).1.2) := by
  set e := orderedBoxEquiv hd hr
  set V := eigenMatrix hd hr α β
  constructor
  · ext j i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hrow : ∑ k, ((polarTX hd hr α).map (Polynomial.aeval (1 : K)) j k) * V k i =
        α (e j).1.1 * V j i +
        ∑ k, if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2 then V k i else 0 := by
      have hterm : ∀ k, ((polarTX hd hr α).map (Polynomial.aeval (1 : K)) j k) * V k i =
          (if j = k then α (e j).1.1 * V k i else 0) +
          (if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2 then V k i else 0) := fun k ↦ by
        simp only [Matrix.map_apply, polarTX, Matrix.of_apply, map_add]
        split_ifs <;> simp [e, add_mul]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hrow]
    rcases lt_trichotomy (e j).1.1 (e i).1.1 with hlt | heq | hgt
    · have h0 : V j i = 0 := by
        dsimp only [V, eigenMatrix, Matrix.of_apply]
        rw [eigenFactor_of_lt α hlt, zero_mul]
      rw [h0, mul_zero, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · dsimp only [V, eigenMatrix, Matrix.of_apply]
        rw [eigenFactor_of_lt α (show (e k).1.1 < (e i).1.1 by omega), zero_mul]
      · rfl
    · have hsum0 : (∑ k, if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2
          then V k i else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · dsimp only [V, eigenMatrix, Matrix.of_apply]
          rw [eigenFactor_of_lt α (show (e k).1.1 < (e i).1.1 by omega), zero_mul]
        · rfl
      rw [hsum0, add_zero, heq, mul_comm]
    · let p := (e j).1.1 - 1
      have hp1 : p + 1 = (e j).1.1 := by omega
      have hle : (e i).1.1 ≤ p := by omega
      have hjmem := (mem_monomialBox_iff hd hr).1 (e j).2
      have hk0_mem : (p, (e j).1.2) ∈ monomialBox d r := by
        rw [mem_monomialBox_iff hd hr]
        exact lt_of_lt_of_le hjmem (hd (by omega))
      let k0 := e.symm ⟨(p, (e j).1.2), hk0_mem⟩
      have hsum : (∑ k, if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2
          then V k i else 0) = V k0 i := by
        have hterm : ∀ k, (if (e k).1.1 + 1 = (e j).1.1 ∧ (e k).1.2 = (e j).1.2
            then V k i else 0) = if k = k0 then V k0 i else 0 := fun k ↦ by
          by_cases hk : k = k0
          · subst hk
            have hek : (e k0).1 = (p, (e j).1.2) := by simp [k0]
            simp [hek, hp1]
          · simp only [hk, ↓reduceIte]
            split_ifs with hc
            · exfalso
              have h1 : (e k).1.1 = (e k0).1.1 := by
                have hc1 := hc.1
                have hk01 : (e k0).1.1 = p := by simp [k0]
                omega
              have h2 : (e k).1.2 = (e k0).1.2 := by simp [k0, hc.2]
              exact hk (e.injective (Subtype.ext (Prod.ext h1 h2)))
            · rfl
        simp_rw [hterm]; simp
      rw [hsum]
      have hek0 : (e k0).1 = (p, (e j).1.2) := by simp [k0]
      have hV1 : V j i =
          eigenFactor α (e i).1.1 (e j).1.1 * eigenFactor β (e i).1.2 (e j).1.2 := rfl
      have hV2 : V k0 i =
          eigenFactor α (e i).1.1 p * eigenFactor β (e i).1.2 (e j).1.2 := by
        change eigenFactor α (e i).1.1 (e k0).1.1 * eigenFactor β (e i).1.2 (e k0).1.2 = _
        rw [hek0]
      rw [hV1, hV2, ← hp1]
      have hst := eigenFactor_step α hle
      calc α (p + 1) * (eigenFactor α (e i).1.1 (p + 1) * eigenFactor β (e i).1.2 (e j).1.2) +
            eigenFactor α (e i).1.1 p * eigenFactor β (e i).1.2 (e j).1.2
          = (α (p + 1) * eigenFactor α (e i).1.1 (p + 1) + eigenFactor α (e i).1.1 p) *
              eigenFactor β (e i).1.2 (e j).1.2 := by ring
        _ = (α (e i).1.1 * eigenFactor α (e i).1.1 (p + 1)) *
              eigenFactor β (e i).1.2 (e j).1.2 := by rw [hst]
        _ = eigenFactor α (e i).1.1 (p + 1) * eigenFactor β (e i).1.2 (e j).1.2 *
              α (e i).1.1 := by ring
  · ext j i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hrow : ∑ k, ((polarTY hd hr β).map (Polynomial.aeval (1 : K)) j k) * V k i =
        β (e j).1.2 * V j i +
        ∑ k, if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2 then V k i else 0 := by
      have hterm : ∀ k, ((polarTY hd hr β).map (Polynomial.aeval (1 : K)) j k) * V k i =
          (if j = k then β (e j).1.2 * V k i else 0) +
          (if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2 then V k i else 0) := fun k ↦ by
        simp only [Matrix.map_apply, polarTY, Matrix.of_apply, map_add]
        split_ifs <;> simp [e, add_mul]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hrow]
    rcases lt_trichotomy (e j).1.2 (e i).1.2 with hlt | heq | hgt
    · have h0 : V j i = 0 := by
        dsimp only [V, eigenMatrix, Matrix.of_apply]
        rw [eigenFactor_of_lt β hlt, mul_zero]
      rw [h0, mul_zero, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · dsimp only [V, eigenMatrix, Matrix.of_apply]
        rw [eigenFactor_of_lt β (show (e k).1.2 < (e i).1.2 by omega), mul_zero]
      · rfl
    · have hsum0 : (∑ k, if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2
          then V k i else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · dsimp only [V, eigenMatrix, Matrix.of_apply]
          rw [eigenFactor_of_lt β (show (e k).1.2 < (e i).1.2 by omega), mul_zero]
        · rfl
      rw [hsum0, add_zero, heq, mul_comm]
    · let q := (e j).1.2 - 1
      have hq1 : q + 1 = (e j).1.2 := by omega
      have hle : (e i).1.2 ≤ q := by omega
      have hjmem := (mem_monomialBox_iff hd hr).1 (e j).2
      have hk0_mem : ((e j).1.1, q) ∈ monomialBox d r := by
        rw [mem_monomialBox_iff hd hr]; dsimp only; omega
      let k0 := e.symm ⟨((e j).1.1, q), hk0_mem⟩
      have hsum : (∑ k, if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2
          then V k i else 0) = V k0 i := by
        have hterm : ∀ k, (if (e k).1.1 = (e j).1.1 ∧ (e k).1.2 + 1 = (e j).1.2
            then V k i else 0) = if k = k0 then V k0 i else 0 := fun k ↦ by
          by_cases hk : k = k0
          · subst hk
            have hek : (e k0).1 = ((e j).1.1, q) := by simp [k0]
            simp [hek, hq1]
          · simp only [hk, ↓reduceIte]
            split_ifs with hc
            · exfalso
              have h1 : (e k).1.1 = (e k0).1.1 := by simp [k0, hc.1]
              have h2 : (e k).1.2 = (e k0).1.2 := by
                have hc2 := hc.2
                have hk02 : (e k0).1.2 = q := by simp [k0]
                omega
              exact hk (e.injective (Subtype.ext (Prod.ext h1 h2)))
            · rfl
        simp_rw [hterm]; simp
      rw [hsum]
      have hek0 : (e k0).1 = ((e j).1.1, q) := by simp [k0]
      have hV1 : V j i =
          eigenFactor α (e i).1.1 (e j).1.1 * eigenFactor β (e i).1.2 (e j).1.2 := rfl
      have hV2 : V k0 i =
          eigenFactor α (e i).1.1 (e j).1.1 * eigenFactor β (e i).1.2 q := by
        change eigenFactor α (e i).1.1 (e k0).1.1 * eigenFactor β (e i).1.2 (e k0).1.2 = _
        rw [hek0]
      rw [hV1, hV2, ← hq1]
      have hst := eigenFactor_step β hle
      calc β (q + 1) * (eigenFactor α (e i).1.1 (e j).1.1 * eigenFactor β (e i).1.2 (q + 1)) +
            eigenFactor α (e i).1.1 (e j).1.1 * eigenFactor β (e i).1.2 q
          = eigenFactor α (e i).1.1 (e j).1.1 *
              (β (q + 1) * eigenFactor β (e i).1.2 (q + 1) + eigenFactor β (e i).1.2 q) := by ring
        _ = eigenFactor α (e i).1.1 (e j).1.1 *
              (β (e i).1.2 * eigenFactor β (e i).1.2 (q + 1)) := by rw [hst]
        _ = eigenFactor α (e i).1.1 (e j).1.1 * eigenFactor β (e i).1.2 (q + 1) *
              β (e i).1.2 := by ring

private lemma evalMat_polarOne_mul_eigenMatrix {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (α β : ℕ ↪ K) (p : MvPolynomial (Fin 2) K) :
    evalMat ((polarTX hd hr α).map (Polynomial.aeval (1 : K)))
        ((polarTY hd hr β).map (Polynomial.aeval (1 : K))) p * eigenMatrix hd hr α β =
      eigenMatrix hd hr α β *
        Matrix.diagonal (fun i ↦
          evalAtPt (α (orderedBoxEquiv hd hr i).1.1, β (orderedBoxEquiv hd hr i).1.2) p) := by
  obtain ⟨hVX, hVY⟩ := polarOne_mul_eigenMatrix hd hr α β
  set e := orderedBoxEquiv hd hr
  let TX1 := (polarTX hd hr α).map (Polynomial.aeval (1 : K))
  let TY1 := (polarTY hd hr β).map (Polynomial.aeval (1 : K))
  set V := eigenMatrix hd hr α β
  have hVX_pow : ∀ a : ℕ, TX1 ^ a * V =
      V * Matrix.diagonal (fun i ↦ α (e i).1.1 ^ a) := by
    intro a
    induction a with
    | zero => simp [Matrix.diagonal_one]
    | succ a ih =>
      rw [pow_succ, Matrix.mul_assoc, hVX, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i j; by_cases h : i = j <;> simp [h, pow_succ]
  have hVY_pow : ∀ b : ℕ, TY1 ^ b * V =
      V * Matrix.diagonal (fun i ↦ β (e i).1.2 ^ b) := by
    intro b
    induction b with
    | zero => simp [Matrix.diagonal_one]
    | succ b ih =>
      rw [pow_succ, Matrix.mul_assoc, hVY, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i j; by_cases h : i = j <;> simp [h, pow_succ]
  induction p using MvPolynomial.induction_on' with
  | monomial f c =>
    rw [evalMat_monomial, Matrix.smul_mul, Matrix.mul_assoc, hVY_pow, ← Matrix.mul_assoc,
      hVX_pow, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Algebra.algebraMap_self,
      RingHom.id_apply, ← Matrix.mul_smul]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, evalAtPt_def,
        MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      change _ = c * (α (e i).1.1 ^ f 0 * β (e i).1.2 ^ f 1)
      ring
    · simp [h]
  | add p₁ p₂ h₁ h₂ =>
    rw [evalMat_add, Matrix.add_mul, h₁, h₂, ← Matrix.mul_add]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, map_add]

private lemma mem_smoothDimLocus_staircaseIdeal_ordered [IsAlgClosed K]
    {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ} (hr : ∀ a, r ≤ a → d a = 0)
    (hm : 0 < (monomialBox d r).card)
    (ev₀ : HilbChartRing K (MvPolynomial (Fin 2) K) (monomialBox d r).card
      (fun i ↦ planeMonom K (orderedBoxEquiv hd hr i).1.1 (orderedBoxEquiv hd hr i).1.2) →ₐ[K] K)
    (hI₀ : ((hilbChartHomEquiv K (MvPolynomial (Fin 2) K) (monomialBox d r).card
        (fun i ↦ planeMonom K (orderedBoxEquiv hd hr i).1.1 (orderedBoxEquiv hd hr i).1.2) K
        ev₀).1.hilbIdeal
        (hilbChartHomEquiv K (MvPolynomial (Fin 2) K) (monomialBox d r).card
          (fun i ↦ planeMonom K (orderedBoxEquiv hd hr i).1.1 (orderedBoxEquiv hd hr i).1.2) K
          ev₀).2.2).map
        (Algebra.TensorProduct.lid K (MvPolynomial (Fin 2) K)).toRingHom =
      staircaseIdeal K d hd) :
    AlgHom.kernelPoint ev₀ ∈
      smoothDimLocus (Spec.map (CommRingCat.ofHom
        (algebraMap K (HilbChartRing K (MvPolynomial (Fin 2) K) (monomialBox d r).card
          (fun i ↦ planeMonom K (orderedBoxEquiv hd hr i).1.1
            (orderedBoxEquiv hd hr i).1.2)))))
        (2 * (monomialBox d r).card) := by
  let P := MvPolynomial (Fin 2) K
  let m := (monomialBox d r).card
  let e := orderedBoxEquiv hd hr
  let cOrd : Fin m → P := fun i ↦ planeMonom K (e i).1.1 (e i).1.2
  let α : ℕ ↪ K := Infinite.natEmbedding K
  let TX := polarTX hd hr α
  let TY := polarTY hd hr α
  let v₀ : Fin m → Polynomial K := Pi.single ⟨0, hm⟩ 1
  have hcomm : TX * TY = TY * TX := polarTX_mul_polarTY hd hr α α
  have hU : IsUnit (evalBasisMatrix TX TY v₀ cOrd).det :=
    isUnit_det_polarBasisMatrix hd hr hm α α
  let γ : HilbChartRing K P m cOrd →ₐ[K] Polynomial K :=
    hilbChartHomOfMatrices TX TY hcomm v₀ cOrd hU
  let ρ0 : Polynomial K →ₐ[K] K := Polynomial.aeval 0
  let ρ1 : Polynomial K →ₐ[K] K := Polynomial.aeval 1
  let ev0' : HilbChartRing K P m cOrd →ₐ[K] K := ρ0.comp γ
  let ev1 : HilbChartRing K P m cOrd →ₐ[K] K := ρ1.comp γ
  have hcomm0 : TX.map ρ0 * TY.map ρ0 = TY.map ρ0 * TX.map ρ0 := by
    change ρ0.toRingHom.mapMatrix TX * ρ0.toRingHom.mapMatrix TY =
      ρ0.toRingHom.mapMatrix TY * ρ0.toRingHom.mapMatrix TX
    rw [← map_mul, ← map_mul, hcomm]
  have hU0 : IsUnit (evalBasisMatrix (TX.map ρ0) (TY.map ρ0) (ρ0 ∘ v₀) cOrd).det := by
    rw [← evalBasisMatrix_map]
    change IsUnit (ρ0.toRingHom.mapMatrix (evalBasisMatrix TX TY v₀ cOrd)).det
    rw [← RingHom.map_det]
    exact hU.map ρ0.toRingHom
  have hcomm1 : TX.map ρ1 * TY.map ρ1 = TY.map ρ1 * TX.map ρ1 := by
    change ρ1.toRingHom.mapMatrix TX * ρ1.toRingHom.mapMatrix TY =
      ρ1.toRingHom.mapMatrix TY * ρ1.toRingHom.mapMatrix TX
    rw [← map_mul, ← map_mul, hcomm]
  have hU1 : IsUnit (evalBasisMatrix (TX.map ρ1) (TY.map ρ1) (ρ1 ∘ v₀) cOrd).det := by
    rw [← evalBasisMatrix_map]
    change IsUnit (ρ1.toRingHom.mapMatrix (evalBasisMatrix TX TY v₀ cOrd)).det
    rw [← RingHom.map_det]
    exact hU.map ρ1.toRingHom
  have hev0'_eq : ev0' =
      hilbChartHomOfMatrices (TX.map ρ0) (TY.map ρ0) hcomm0 (ρ0 ∘ v₀) cOrd hU0 :=
    comp_hilbChartHomOfMatrices ρ0 TX TY hcomm v₀ cOrd hU hcomm0 hU0
  have hev1_eq : ev1 = hilbChartHomOfMatrices (TX.map ρ1) (TY.map ρ1) hcomm1 (ρ1 ∘ v₀) cOrd hU1 :=
    comp_hilbChartHomOfMatrices ρ1 TX TY hcomm v₀ cOrd hU hcomm1 hU1
  have hI0'_eq : ((hilbChartHomEquiv K P m cOrd K ev0').1.hilbIdeal
      (hilbChartHomEquiv K P m cOrd K ev0').2.2).map
      (Algebra.TensorProduct.lid K P).toRingHom = staircaseIdeal K d hd := by
    rw [hev0'_eq]
    ext p
    rw [mem_hilbIdeal_hilbChartHomOfMatrices_iff, funext_iff, mem_staircaseIdeal_iff]
    dsimp only [TX, TY, v₀, ρ0]
    simp_rw [Pi.zero_apply, evalVec_polar_zero_apply hd hr hm α α p]
    constructor
    · intro h a b hlt
      let j := e.symm ⟨(a, b), (mem_monomialBox_iff hd hr).2 hlt⟩
      have hj := h j
      have hej : (e j).1 = (a, b) := by simp [j]
      rwa [hej] at hj
    · intro h j
      exact h (e j).1.1 (e j).1.2 ((mem_monomialBox_iff hd hr).1 (e j).2)
  have hev0_eq : ev0' = ev₀ := by
    apply (hilbChartHomEquiv K P m cOrd K).injective
    refine Subtype.ext (Module.Grassmannian.ext ?_)
    ext z
    let eLid := Algebra.TensorProduct.lid K P
    have hmem : ∀ (f : HilbChartRing K P m cOrd →ₐ[K] K),
        z ∈ (hilbChartHomEquiv K P m cOrd K f).1.toSubmodule ↔
        eLid z ∈ ((hilbChartHomEquiv K P m cOrd K f).1.hilbIdeal
          (hilbChartHomEquiv K P m cOrd K f).2.2).map eLid.toRingHom := fun f ↦ by
      rw [Ideal.mem_map_iff_of_surjective eLid.toRingEquiv.toRingHom eLid.surjective]
      constructor
      · intro hz; exact ⟨z, (mem_hilbIdeal _ _).2 hz, rfl⟩
      · rintro ⟨w, hw, hweq⟩
        rw [← eLid.injective hweq, ← mem_hilbIdeal]
        exact hw
    rw [hmem ev0', hmem ev₀, hI0'_eq, hI₀]
  let pts : Fin m → K × K := fun i ↦ (α (e i).1.1, α (e i).1.2)
  have hker1 : ∀ p : P,
      p ∈ ((hilbChartHomEquiv K P m cOrd K ev1).1.hilbIdeal
        (hilbChartHomEquiv K P m cOrd K ev1).2.2).map
        (Algebra.TensorProduct.lid K P).toRingHom ↔
        ∀ i : Fin m, evalAtPt (pts i) p = 0 := by
    intro p
    rw [hev1_eq, mem_hilbIdeal_hilbChartHomOfMatrices_iff]
    let V := eigenMatrix hd hr α α
    have hVunit : IsUnit V.det := isUnit_det_eigenMatrix hd hr α α
    let w : Fin m → K := V⁻¹.mulVec (ρ1 ∘ v₀)
    have hv_eq : ∀ q : P, evalVec (TX.map ρ1) (TY.map ρ1) (ρ1 ∘ v₀) q =
        V.mulVec (fun i ↦ evalAtPt (pts i) q * w i) := fun q ↦ by
      have hVw : V.mulVec w = ρ1 ∘ v₀ := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hVunit, Matrix.one_mulVec]
      rw [evalVec_def, ← hVw, Matrix.mulVec_mulVec, evalMat_polarOne_mul_eigenMatrix hd hr α α q,
        ← Matrix.mulVec_mulVec]
      congr 1
      funext i
      simp [Matrix.mulVec_diagonal, pts, e]
    have hw_ne : ∀ i : Fin m, w i ≠ 0 := by
      intro i0 hi0
      let U1 := evalBasisMatrix (TX.map ρ1) (TY.map ρ1) (ρ1 ∘ v₀) cOrd
      let u : Fin m → K := U1⁻¹.mulVec (V.mulVec (Pi.single i0 1))
      let q : P := ∑ k, u k • cOrd k
      have hq_eval : evalVec (TX.map ρ1) (TY.map ρ1) (ρ1 ∘ v₀) q =
          V.mulVec (Pi.single i0 1) := by
        have h1 : evalVec (TX.map ρ1) (TY.map ρ1) (ρ1 ∘ v₀) q = U1.mulVec u := by
          funext j
          have hlin : ∀ (s : Finset (Fin m)),
              evalVec (TX.map ρ1) (TY.map ρ1) (ρ1 ∘ v₀) (∑ k ∈ s, u k • cOrd k) j =
              ∑ k ∈ s, evalVec (TX.map ρ1) (TY.map ρ1) (ρ1 ∘ v₀) (cOrd k) j * u k := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp [evalVec_zero]
            | cons k s hks ih =>
              rw [Finset.sum_cons, Finset.sum_cons, evalVec_add, Pi.add_apply, evalVec_smul,
                Pi.smul_apply, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
                mul_comm, ih]
          simpa only [q, U1, Matrix.mulVec, dotProduct, evalBasisMatrix_apply] using
            hlin Finset.univ
        rw [h1]
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U1 hU1, Matrix.one_mulVec]
      have hcancel : (fun i ↦ evalAtPt (pts i) q * w i) = Pi.single i0 1 := by
        have hEq : V.mulVec (fun i ↦ evalAtPt (pts i) q * w i) = V.mulVec (Pi.single i0 1) :=
          (hv_eq q).symm.trans hq_eval
        calc (fun i ↦ evalAtPt (pts i) q * w i)
            = (V⁻¹ * V).mulVec (fun i ↦ evalAtPt (pts i) q * w i) := by
              rw [Matrix.nonsing_inv_mul V hVunit, Matrix.one_mulVec]
          _ = V⁻¹.mulVec (V.mulVec (Pi.single i0 1)) := by
              rw [← Matrix.mulVec_mulVec, hEq]
          _ = Pi.single i0 1 := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hVunit, Matrix.one_mulVec]
      have hi0_eq := congrFun hcancel i0
      simp only [Pi.single_eq_same, hi0, mul_zero] at hi0_eq
      exact zero_ne_one hi0_eq
    rw [hv_eq p]
    constructor
    · intro h i
      have h0 : (fun j ↦ evalAtPt (pts j) p * w j) = 0 := by
        calc (fun j ↦ evalAtPt (pts j) p * w j)
            = (V⁻¹ * V).mulVec (fun j ↦ evalAtPt (pts j) p * w j) := by
              rw [Matrix.nonsing_inv_mul V hVunit, Matrix.one_mulVec]
          _ = V⁻¹.mulVec (V.mulVec (fun j ↦ evalAtPt (pts j) p * w j)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h, Matrix.mulVec_zero]
      have hi := congrFun h0 i
      exact (mul_eq_zero.1 hi).resolve_right (hw_ne i)
    · intro h
      have h0 : (fun i ↦ evalAtPt (pts i) p * w i) = 0 := funext fun i ↦ by
        simp [h i]
      rw [h0, Matrix.mulVec_zero]
  have hsm1 := mem_smoothDimLocus_of_distinctPoints cOrd ev1 pts hker1
  have hm1_max : (AlgHom.kernelPoint ev1).asIdeal.IsMaximal := by
    rw [AlgHom.kernelPoint_asIdeal]
    exact RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨algebraMap K _ a, ev1.commutes a⟩
  have hm0_max : (AlgHom.kernelPoint ev₀).asIdeal.IsMaximal := by
    rw [AlgHom.kernelPoint_asIdeal]
    exact RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨algebraMap K _ a, ev₀.commutes a⟩
  obtain ⟨hreg1, hht1⟩ := isRegularLocalRing_and_height_of_mem_smoothDimLocus_spec hsm1
  have hdom1 : IsDomain (Localization.AtPrime (AlgHom.kernelPoint ev1).asIdeal) :=
    TauCeti.IsRegularLocalRing.isDomain
  let 𝔮 : Ideal (HilbChartRing K P m cOrd) := RingHom.ker γ.toRingHom
  have h𝔮_prime : 𝔮.IsPrime := RingHom.ker_isPrime _
  have hle0 : 𝔮 ≤ (AlgHom.kernelPoint ev₀).asIdeal := by
    intro x hx
    rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker, ← hev0_eq]
    change ρ0 (γ x) = 0
    have hgx : γ x = 0 := hx
    rw [hgx, map_zero]
  have hle1 : 𝔮 ≤ (AlgHom.kernelPoint ev1).asIdeal := by
    intro x hx
    rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker]
    change ρ1 (γ x) = 0
    have hgx : γ x = 0 := hx
    rw [hgx, map_zero]
  have hdim_loc : ((2 * m : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (AlgHom.kernelPoint ev₀).asIdeal) :=
    le_ringKrullDim_localization_of_prime_le_two_maximals (K := K) hle0 hle1 hht1
  have htan : Module.finrank K (staircaseIdeal K d hd →ₗ[P] (P ⧸ staircaseIdeal K d hd)) ≤
      2 * m := finrank_hom_staircaseIdeal_le hd hr
  let eStalkSpec : (Spec (.of (HilbChartRing K P m cOrd))).presheaf.stalk
        (AlgHom.kernelPoint ev₀) ≃+*
      Localization.AtPrime (AlgHom.kernelPoint ev₀).asIdeal :=
    (Spec.stalkIso (.of (HilbChartRing K P m cOrd))
      (AlgHom.kernelPoint ev₀)).commRingCatIsoToRingEquiv
  let eStalkHilb : (hilbScheme K P m).presheaf.stalk
        (hilbChartι K P m cOrd (AlgHom.kernelPoint ev₀)) ≃+*
      (Spec (.of (HilbChartRing K P m cOrd))).presheaf.stalk (AlgHom.kernelPoint ev₀) :=
    (asIso ((hilbChartι K P m cOrd).stalkMap (AlgHom.kernelPoint ev₀))).commRingCatIsoToRingEquiv
  have hdim_hilb : ((2 * m : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim ((hilbScheme K P m).presheaf.stalk
        (hilbChartι K P m cOrd (AlgHom.kernelPoint ev₀))) := by
    rw [ringKrullDim_eq_of_ringEquiv (eStalkHilb.trans eStalkSpec)]
    exact hdim_loc
  obtain ⟨hreg_hilb, hdim_eq_hilb⟩ :=
    isRegularLocalRing_stalk_hilbChart_of_le cOrd ev₀ (staircaseIdeal K d hd) hI₀.symm htan
      hdim_hilb
  have hreg_loc : IsRegularLocalRing (Localization.AtPrime (AlgHom.kernelPoint ev₀).asIdeal) :=
    IsRegularLocalRing.of_ringEquiv (eStalkHilb.trans eStalkSpec)
  have hdim_eq_loc : ringKrullDim (Localization.AtPrime (AlgHom.kernelPoint ev₀).asIdeal) =
      ((2 * m : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv (eStalkHilb.trans eStalkSpec)]
    exact hdim_eq_hilb
  have hmem := mem_smoothDimLocus_spec_of_isRegularLocalRing
    (K := K) (AlgHom.kernelPoint ev₀).asIdeal hdim_eq_loc
  have hpt : (⟨(AlgHom.kernelPoint ev₀).asIdeal, inferInstance⟩ :
      PrimeSpectrum (HilbChartRing K P m cOrd)) = AlgHom.kernelPoint ev₀ :=
    PrimeSpectrum.ext rfl
  rwa [hpt] at hmem

/-- Over an algebraically closed field `K`, for an antitone height profile `d : ℕ → ℕ` vanishing
from `r` onwards and an enumeration `eB : Fin m ≃ monomialBox d r`, any `K`-point `ev₀` of the
standard affine Hilbert chart `HilbChartRing K (MvPolynomial (Fin 2) K) m _` classifying
`staircaseIdeal K d hd` has kernel point `AlgHom.kernelPoint ev₀` in `smoothDimLocus` of relative
dimension `2 * m` over `Spec K`. -/
theorem mem_smoothDimLocus_staircaseIdeal [IsAlgClosed K]
    {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ} (hr : ∀ a, r ≤ a → d a = 0)
    {m : ℕ} (eB : Fin m ≃ monomialBox d r)
    (ev₀ : HilbChartRing K (MvPolynomial (Fin 2) K) m
      (fun i ↦ planeMonom K (eB i).1.1 (eB i).1.2) →ₐ[K] K)
    (hI₀ : ((hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m
        (fun i ↦ planeMonom K (eB i).1.1 (eB i).1.2) K ev₀).1.hilbIdeal
        (hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m
          (fun i ↦ planeMonom K (eB i).1.1 (eB i).1.2) K ev₀).2.2).map
        (Algebra.TensorProduct.lid K (MvPolynomial (Fin 2) K)).toRingHom =
      staircaseIdeal K d hd) :
    AlgHom.kernelPoint ev₀ ∈
      smoothDimLocus (Spec.map (CommRingCat.ofHom
        (algebraMap K (HilbChartRing K (MvPolynomial (Fin 2) K) m
          (fun i ↦ planeMonom K (eB i).1.1 (eB i).1.2)))))
        (2 * m) := by
  let P := MvPolynomial (Fin 2) K
  by_cases hm0 : m = 0
  · subst hm0
    let cB : Fin 0 → P := fun i ↦ planeMonom K (eB i).1.1 (eB i).1.2
    have hsm0 : SmoothOfRelativeDimension (2 * 0)
        (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P 0 cB)))) := by
      have hid : SmoothOfRelativeDimension 0
          (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
        have h : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
          rw [← Spec.map_id]; rfl
        rw [h]; infer_instance
      simpa only [mul_zero] using
        smoothOfRelativeDimension_spec_of_algEquiv (hilbChartRingZeroEquiv K cB)
    exact (mem_smoothDimLocus_iff _ _).2 ⟨⊤, trivial, by
      have h : SmoothOfRelativeDimension (0 + 2 * 0)
          ((⊤ : (Spec (.of (HilbChartRing K P 0 cB))).Opens).ι ≫
            Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P 0 cB)))) :=
        inferInstance
      simpa only [zero_add] using h⟩
  · let cB : Fin m → P := fun i ↦ planeMonom K (eB i).1.1 (eB i).1.2
    let cOrd : Fin (monomialBox d r).card → P :=
      fun i ↦ planeMonom K (orderedBoxEquiv hd hr i).1.1 (orderedBoxEquiv hd hr i).1.2
    have hm : m = (monomialBox d r).card := by
      have := Fintype.card_congr eB
      simpa only [Fintype.card_fin, Fintype.card_coe] using this
    have hm_pos : 0 < (monomialBox d r).card := by omega
    let σ : Fin m ≃ Fin (monomialBox d r).card := eB.trans (orderedBoxEquiv hd hr).symm
    have hc_eq : (fun j ↦ (AlgEquiv.refl (R := K) (A₁ := P)) (cB (σ.symm j))) = cOrd := by
      funext j
      simp [cB, cOrd, σ]
    let eChart : HilbChartRing K P m cB ≃ₐ[K] HilbChartRing K P (monomialBox d r).card cOrd :=
      (hilbChartRingCongrEquiv K (AlgEquiv.refl) σ cB).trans (hilbChartRingEqEquiv K hc_eq)
    let evOrd : HilbChartRing K P (monomialBox d r).card cOrd →ₐ[K] K :=
      ev₀.comp eChart.symm.toAlgHom
    have hIord : ((hilbChartHomEquiv K P (monomialBox d r).card cOrd K evOrd).1.hilbIdeal
        (hilbChartHomEquiv K P (monomialBox d r).card cOrd K evOrd).2.2).map
        (Algebra.TensorProduct.lid K P).toRingHom = staircaseIdeal K d hd := by
      have hsame : ∀ p : P,
          (chartEquiv K (fun j ↦ (1 : K) ⊗ₜ[K] cOrd j)
            ⟨(hilbChartHomEquiv K P (monomialBox d r).card cOrd K evOrd).1,
             (hilbChartHomEquiv K P (monomialBox d r).card cOrd K evOrd).2.1⟩).1
            ((1 : K) ⊗ₜ[K] p) =
          fun j ↦ (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] cB i)
            ⟨(hilbChartHomEquiv K P m cB K ev₀).1,
             (hilbChartHomEquiv K P m cB K ev₀).2.1⟩).1
            ((1 : K) ⊗ₜ[K] p) (σ.symm j) := by
        intro p
        funext j
        rw [chart_hilbChartHomEquiv_eq, chart_hilbChartHomEquiv_eq,
          chartEquiv_chartHomEquiv_apply_tmul cOrd (evOrd.comp (hilbChartMk K P _ cOrd)) p j,
          chartEquiv_chartHomEquiv_apply_tmul cB (ev₀.comp (hilbChartMk K P m cB)) p (σ.symm j)]
        simp only [AlgHom.comp_apply, evOrd]
        congr 1
        apply eChart.injective
        change eChart (eChart.symm _) = _
        rw [eChart.apply_symm_apply]
        dsimp only [eChart, AlgEquiv.trans_apply]
        rw [hilbChartRingCongrEquiv_apply_mk, hilbChartRingEqEquiv_apply_mk]
        simp [σ]
      have hId : (hilbChartHomEquiv K P (monomialBox d r).card cOrd K evOrd).1.hilbIdeal
          (hilbChartHomEquiv K P (monomialBox d r).card cOrd K evOrd).2.2 =
          (hilbChartHomEquiv K P m cB K ev₀).1.hilbIdeal
            (hilbChartHomEquiv K P m cB K ev₀).2.2 := by
        ext z
        rw [mem_hilbIdeal, mem_hilbIdeal,
          ← ker_chartEquiv_apply _ ⟨(hilbChartHomEquiv K P _ cOrd K evOrd).1,
            (hilbChartHomEquiv K P _ cOrd K evOrd).2.1⟩,
          ← ker_chartEquiv_apply _ ⟨(hilbChartHomEquiv K P m cB K ev₀).1,
            (hilbChartHomEquiv K P m cB K ev₀).2.1⟩,
          LinearMap.mem_ker, LinearMap.mem_ker, funext_iff, funext_iff]
        let eLid := Algebra.TensorProduct.lid K P
        have hz : z = (1 : K) ⊗ₜ[K] eLid z := eLid.injective (by simp [eLid])
        rw [hz, hsame (eLid z)]
        exact ⟨fun h i ↦ by simpa using h (σ i), fun h j ↦ h (σ.symm j)⟩
      rw [hId, hI₀]
    have hmemOrd := mem_smoothDimLocus_staircaseIdeal_ordered hd hr hm_pos evOrd hIord
    let iso : Spec (.of (HilbChartRing K P (monomialBox d r).card cOrd)) ≅
        Spec (.of (HilbChartRing K P m cB)) :=
      Scheme.Spec.mapIso eChart.toRingEquiv.toCommRingCatIso.op
    have hcomm : iso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB))) =
        Spec.map (CommRingCat.ofHom
          (algebraMap K (HilbChartRing K P (monomialBox d r).card cOrd))) := by
      change Spec.map (CommRingCat.ofHom eChart.toRingHom) ≫ _ = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext r
      exact eChart.commutes r
    have hpre := preimage_smoothDimLocus_eq iso
      (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB)))) (2 * m)
    rw [hcomm] at hpre
    have hmemPre : AlgHom.kernelPoint evOrd ∈
        iso.hom ⁻¹ᵁ smoothDimLocus
          (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m cB)))) (2 * m) := by
      rw [hpre]
      rwa [hm]
    have himg : iso.hom (AlgHom.kernelPoint evOrd) = AlgHom.kernelPoint ev₀ := by
      apply PrimeSpectrum.ext
      rw [AlgHom.kernelPoint_asIdeal]
      ext x
      change eChart x ∈ (AlgHom.kernelPoint evOrd).asIdeal ↔ ev₀ x = 0
      rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker]
      change evOrd (eChart x) = 0 ↔ ev₀ x = 0
      simp [evOrd]
    rw [← himg]
    exact hmemPre

end StaircasePolarization

end TauCeti.AlgebraicGeometry
