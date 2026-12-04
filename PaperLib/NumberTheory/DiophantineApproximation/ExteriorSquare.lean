/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.PlaceExtension
public import TauCeti.Order.Hom.PowersetCard

/-!
# Exterior-Square Twisted Systems and Uniform Height Lower Bounds

Provides the exterior-square (`⋀^2`) infrastructure and uniform twisted-height lower bound used in
the inductive proof of Roy–Thunder's Absolute Minkowski Theorem (`AbsoluteMinkowski`):

1. `exists_twistedHeight_ge_uniform`: uniform positive lower bound `cmin > 0` on
   `twistedHeight (liftForms K E L) (liftWeights K E c) Q x` across all finite extensions `E / K`
   and all nonzero `x : Fin n → E`.
2. `pairDim`, `pairEquiv`, `pairIdx`, `cauchy_binet_two`: indexation of `⋀^2 K^n` and the
   elementary `2 × 2` Cauchy–Binet identity.
3. `wedgeMap`, `ker_wedgeMap`, `compoundMat2`, `wedgeForms`, `wedgeWeights`, and
   `twistedHeight_wedgeMap_eq_twistedSubspaceDet`: functorial properties of exterior-square twisted
   systems.
-/

public section

noncomputable section

open Module Set Set.powersetCard TauCeti TauCeti.GlobalNumberFields
open NumberField NumberField.InfinitePlace
open IsDedekindDomain
open scoped NumberField Matrix

namespace NumberField

universe u

private theorem finite_range_of_out_eq {α β : Type*} {S : Finset α} {f : α → β} {f₀ : β}
    (hf : ∀ v ∉ S, f v = f₀) : (Set.range f).Finite := by
  refine ((S.finite_toSet.image f).insert f₀).subset ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ S
  · exact Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩
  · left
    exact hf v hv

/-- A square matrix over a field with linearly independent rows has nonzero determinant. -/
theorem det_of_linearIndependent_rows {K : Type*} [Field K] {n : ℕ}
    {l : Fin n → Fin n → K} (hl : LinearIndependent K l) :
    (Matrix.of l).det ≠ 0 := by
  intro h0
  have hT : (Matrix.of l)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact h0
  obtain ⟨g, hg0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hT
  have hlin : ∑ i : Fin n, g i • l i = 0 := by
    ext j
    have h := congrFun hmul j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  exact hg0 (funext (Fintype.linearIndependent_iff.mp hl g hlin))

/-! ### Uniform lower bound on twisted heights across all extensions -/

section UniformLowerBound

/-- **Uniform Positive Lower Bound on Twisted Heights**:
for any admissible twisted system `(L, c, Q)` over `K`, there exists `cmin > 0` such that
`cmin ≤ twistedHeight (liftForms K E L) (liftWeights K E c) Q x` for every finite extension
`E / K` and every nonzero vector `x : Fin n → E`. -/
theorem exists_twistedHeight_ge_uniform {K : Type u} [Field K] [NumberField K]
    {n : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) :
    ∃ cmin : ℝ, 0 < cmin ∧
      ∀ (E : Type u) [Field E] [NumberField E] [Algebra K E] (x : Fin n → E),
        x ≠ 0 → cmin ≤ twistedHeight (liftForms K E L) (liftWeights K E c) Q x := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun E _ _ _ x hx ↦ ?_⟩
    exact (hx (Subsingleton.elim x 0)).elim
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let A (v : Place K) : Matrix (Fin n) (Fin n) K := (Matrix.of (L v))⁻¹
  have hA_mul (v : Place K) : A v * Matrix.of (L v) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_of_linearIndependent_rows (hL v)))
  have hA_out {v : Place K} (hv : v ∉ S) : A v = 1 := by
    have hM1 : Matrix.of (L v) = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      rw [Matrix.of_apply, hLout v hv, coordForms_apply, Matrix.one_apply, Pi.single_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have h1 := hA_mul v
    rw [hM1, Matrix.mul_one] at h1
    exact h1
  let M_v (v : Place K) : ℝ :=
    max 1 (⨆ p : Fin n × Fin n, normAbs v (A v p.1 p.2) * Q ^ c v p.2)
  have hM_ge1 (v : Place K) : 1 ≤ M_v v := le_max_left _ _
  have hM_out {v : Place K} (hv : v ∉ S) : M_v v = 1 := by
    refine le_antisymm (max_le le_rfl (ciSup_le fun p ↦ ?_)) (hM_ge1 v)
    rw [hA_out hv, hcout v hv, Pi.zero_apply, Real.rpow_zero, mul_one, Matrix.one_apply]
    split_ifs <;> simp
  have hfin_M : Function.HasFiniteMulSupport M_v := by
    refine S.finite_toSet.subset fun v hv ↦ ?_
    by_contra hvS
    exact hv (hM_out hvS)
  have hprodM_pos : 0 < ∏ᶠ v : Place K, M_v v := by
    rw [finprod_eq_prod _ hfin_M]
    exact Finset.prod_pos fun v _ ↦ zero_lt_one.trans_le (hM_ge1 v)
  let cmin : ℝ := ((n : ℝ) * ∏ᶠ v : Place K, M_v v)⁻¹
  have hcmin_pos : 0 < cmin := inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hn_pos) hprodM_pos)
  refine ⟨cmin, hcmin_pos, fun E _ _ _ x hx ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hx_expand (w : Place E) :
      x j₀ = ∑ i : Fin n,
        algebraMap K E (A (placeDown K w) j₀ i) * (liftForms K E L w i ⬝ᵥ x) := by
    have h1 : ∑ i : Fin n,
        algebraMap K E (A (placeDown K w) j₀ i) * (liftForms K E L w i ⬝ᵥ x) =
        ∑ j : Fin n,
          algebraMap K E ((A (placeDown K w) * Matrix.of (L (placeDown K w))) j₀ j) * x j := by
      simp_rw [dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.of_apply, liftForms_apply, map_mul, mul_assoc]
    rw [h1, hA_mul]
    simp only [Matrix.one_apply]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hloc (w : Place E) :
      normAbs w (x j₀) ≤
        placeArchFactor (n : ℝ) w *
          (M_v (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E) *
            twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x) := by
    rw [hx_expand w]
    have hsum := normAbs_sum_le w Finset.univ
      (fun i : Fin n ↦
        algebraMap K E (A (placeDown K w) j₀ i) * (liftForms K E L w i ⬝ᵥ x))
    rw [Finset.card_univ, Fintype.card_fin, max_eq_right (by exact_mod_cast hn_pos)] at hsum
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_
      (placeArchFactor_nonneg (Nat.cast_nonneg n) w))
    have _ : Nonempty ↥(Finset.univ : Finset (Fin n)) := ⟨⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩⟩
    refine ciSup_le fun ⟨i, _⟩ ↦ ?_
    rw [map_mul, normAbs_algebraMap]
    have hdeg_nn : 0 ≤ (localDeg K w : ℝ) / Module.finrank K E := by positivity
    have hQpow_eq :
        (Q ^ c (placeDown K w) i) ^ ((localDeg K w : ℝ) / Module.finrank K E) *
          Q ^ (-liftWeights K E c w i) = 1 := by
      rw [← Real.rpow_mul hQ.le, liftWeights_apply, ← Real.rpow_add hQ]
      have : c (placeDown K w) i * ((localDeg K w : ℝ) / Module.finrank K E) +
          -(((localDeg K w : ℝ) / Module.finrank K E) * c (placeDown K w) i) = 0 := by ring
      rw [this, Real.rpow_zero]
    have h1 :
        normAbs (placeDown K w) (A (placeDown K w) j₀ i) ^
            ((localDeg K w : ℝ) / Module.finrank K E) *
          normAbs w (liftForms K E L w i ⬝ᵥ x) =
        (normAbs (placeDown K w) (A (placeDown K w) j₀ i) * Q ^ c (placeDown K w) i) ^
            ((localDeg K w : ℝ) / Module.finrank K E) *
          (normAbs w (liftForms K E L w i ⬝ᵥ x) * Q ^ (-liftWeights K E c w i)) := by
      rw [Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)]
      calc _ = normAbs (placeDown K w) (A (placeDown K w) j₀ i) ^
                ((localDeg K w : ℝ) / Module.finrank K E) *
              normAbs w (liftForms K E L w i ⬝ᵥ x) * 1 := (mul_one _).symm
        _ = normAbs (placeDown K w) (A (placeDown K w) j₀ i) ^
                ((localDeg K w : ℝ) / Module.finrank K E) *
              normAbs w (liftForms K E L w i ⬝ᵥ x) *
              ((Q ^ c (placeDown K w) i) ^ ((localDeg K w : ℝ) / Module.finrank K E) *
                Q ^ (-liftWeights K E c w i)) := by rw [hQpow_eq]
        _ = _ := by ring
    rw [h1]
    have hM_le : normAbs (placeDown K w) (A (placeDown K w) j₀ i) * Q ^ c (placeDown K w) i ≤
        M_v (placeDown K w) :=
      (le_ciSup (f := fun p : Fin n × Fin n ↦
        normAbs (placeDown K w) (A (placeDown K w) p.1 p.2) * Q ^ c (placeDown K w) p.2)
        (Set.finite_range _).bddAbove (j₀, i)).trans (le_max_right _ _)
    have hH_le : normAbs w (liftForms K E L w i ⬝ᵥ x) * Q ^ (-liftWeights K E c w i) ≤
        twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x := by
      rw [twistedLocalHeight_def]
      exact le_ciSup (f := fun r : Fin n ↦
        normAbs w (liftForms K E L w r ⬝ᵥ x) * Q ^ (-liftWeights K E c w r))
        (Set.finite_range _).bddAbove i
    exact mul_le_mul
      (Real.rpow_le_rpow (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
        hM_le hdeg_nn)
      hH_le
      (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
      (Real.rpow_nonneg (zero_le_one.trans (hM_ge1 _)) _)
  have hfin_x : Function.HasFiniteMulSupport (fun w : Place E ↦ normAbs w (x j₀)) :=
    hasFiniteMulSupport_normAbs hj₀
  have hfin_arch : Function.HasFiniteMulSupport (placeArchFactor (n : ℝ) (K := E)) :=
    hasFiniteMulSupport_placeArchFactor _
  have hfin_Mrpow :
      Function.HasFiniteMulSupport
        (fun w : Place E ↦ M_v (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E)) := by
    refine (liftPlaces (E := E) K S).finite_toSet.subset fun w hw ↦ ?_
    by_contra hnot
    have hnotS : placeDown K w ∉ S := fun hS ↦ hnot (mem_liftPlaces.mpr hS)
    exact hw (by simp [hM_out hnotS])
  have hfin_H :
      Function.HasFiniteMulSupport
        (fun w : Place E ↦ twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x) :=
    hasFiniteMulSupport_twistedLocalHeight (liftForms_linearIndependent hL)
      (finite_range_of_out_eq (f₀ := fun i : Fin n ↦ Pi.single i (1 : E)) fun w hw ↦ by
        rw [liftForms_out hLout hw]; ext i j; exact congrFun (coordForms_apply w i) j)
      (hasFiniteSupport_of_out_eq_zero fun w hw ↦ liftWeights_out hcout hw) hx
  have hfin_MH :
      Function.HasFiniteMulSupport
        (fun w : Place E ↦
          M_v (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E) *
            twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x) :=
    hfin_Mrpow.mul hfin_H
  have hprod_le : (1 : ℝ) ≤ (n : ℝ) * (∏ᶠ v : Place K, M_v v) *
      twistedHeight (liftForms K E L) (liftWeights K E c) Q x := by
    calc (1 : ℝ) = ∏ᶠ w : Place E, normAbs w (x j₀) := (finprod_normAbs_eq_one hj₀).symm
      _ ≤ ∏ᶠ w : Place E, placeArchFactor (n : ℝ) w *
            (M_v (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E) *
              twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x) :=
          finprod_le_finprod₀ hfin_x (fun w ↦ normAbs_nonneg w _)
            (hfin_arch.mul hfin_MH) hloc
      _ = (∏ᶠ w : Place E, placeArchFactor (n : ℝ) w) *
            ∏ᶠ w : Place E,
              M_v (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E) *
                twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x :=
          finprod_mul_distrib hfin_arch hfin_MH
      _ = (∏ᶠ w : Place E, placeArchFactor (n : ℝ) w) *
            ((∏ᶠ w : Place E, M_v (placeDown K w) ^ ((localDeg K w : ℝ) / Module.finrank K E)) *
              ∏ᶠ w : Place E, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x) := by
          rw [finprod_mul_distrib hfin_Mrpow hfin_H]
      _ = (n : ℝ) * (∏ᶠ v : Place K, M_v v) *
            twistedHeight (liftForms K E L) (liftWeights K E c) Q x := by
          rw [finprod_placeArchFactor_eq (Nat.cast_pos.mpr hn_pos),
            finprod_rpow_localDeg_div_finrank (E := E) K hfin_M
              (fun v ↦ zero_le_one.trans (hM_ge1 v)),
            ← twistedHeight_of_ne_zero hx, mul_assoc]
  rw [show cmin = 1 / ((n : ℝ) * ∏ᶠ v : Place K, M_v v) by simp [cmin],
    div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) hprodM_pos)]
  linarith

end UniformLowerBound

/-! ### Exterior square (`⋀^2`) forms, weights, and Cauchy–Binet identities -/

section ExteriorSquare

/-- Dimension `C(n, 2)` of the exterior square `⋀^2 K^n`. -/
def pairDim (n : ℕ) : ℕ := Fintype.card (powersetCard (Fin n) 2)

/-- Enumeration of 2-element subsets of `Fin n` by `Fin (pairDim n)`. -/
def pairEquiv (n : ℕ) : powersetCard (Fin n) 2 ≃ Fin (pairDim n) :=
  Fintype.equivFin (powersetCard (Fin n) 2)

/-- The `r`-th index (`r : Fin 2`) of the `a`-th ordered pair in `Fin n`. -/
def pairIdx (n : ℕ) (a : Fin (pairDim n)) (r : Fin 2) : Fin n :=
  ofFinEmbEquiv.symm ((pairEquiv n).symm a) r

theorem pairIdx_lt (n : ℕ) (a : Fin (pairDim n)) : pairIdx n a 0 < pairIdx n a 1 :=
  (ofFinEmbEquiv.symm ((pairEquiv n).symm a)).strictMono (by decide : (0 : Fin 2) < 1)

theorem pairIdx_ne (n : ℕ) (a : Fin (pairDim n)) : pairIdx n a 0 ≠ pairIdx n a 1 :=
  (pairIdx_lt n a).ne

theorem pairIdx_inj {n : ℕ} {a b : Fin (pairDim n)}
    (h0 : pairIdx n a 0 = pairIdx n b 0) (h1 : pairIdx n a 1 = pairIdx n b 1) : a = b := by
  apply (pairEquiv n).symm.injective
  apply ofFinEmbEquiv.symm.injective
  ext r
  fin_cases r
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1

theorem exists_pairIdx_eq {n : ℕ} {i j : Fin n} (hij : i < j) :
    ∃ a : Fin (pairDim n), pairIdx n a 0 = i ∧ pairIdx n a 1 = j := by
  let f : Fin 2 ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun r : Fin 2 ↦ if r = 0 then i else j) (by
      intro r₁ r₂ hr
      fin_cases r₁ <;> fin_cases r₂
      · exact (lt_irrefl _ hr).elim
      · simpa using hij
      · exact absurd hr (by decide)
      · exact (lt_irrefl _ hr).elim)
  let a : Fin (pairDim n) := pairEquiv n (ofFinEmbEquiv f)
  refine ⟨a, ?_, ?_⟩
  · simp [pairIdx, a, f, OrderEmbedding.ofStrictMono]
  · simp [pairIdx, a, f, OrderEmbedding.ofStrictMono]

/-- Summing over `Fin (pairDim n)` is summing over ordered pairs `i < j` in `Fin n`. -/
theorem sum_pairDim_eq {R : Type*} [AddCommMonoid R] {n : ℕ} (g : Fin n → Fin n → R) :
    ∑ a : Fin (pairDim n), g (pairIdx n a 0) (pairIdx n a 1) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), g p.1 p.2 := by
  refine Finset.sum_bij (fun a _ ↦ (pairIdx n a 0, pairIdx n a 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairIdx_lt n a⟩
  · intro a _ b _ h
    exact pairIdx_inj (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro p hp
    obtain ⟨a, h0, h1⟩ := exists_pairIdx_eq (Finset.mem_filter.mp hp).2
    exact ⟨a, Finset.mem_univ a, Prod.ext h0 h1⟩

/-- Elementary `2 × 2` Cauchy–Binet identity over any commutative ring. -/
theorem cauchy_binet_two {R : Type*} [CommRing R] {n : ℕ} (u₀ u₁ v₀ v₁ : Fin n → R) :
    (∑ i : Fin n, u₀ i * v₀ i) * (∑ j : Fin n, u₁ j * v₁ j) -
    (∑ i : Fin n, u₀ i * v₁ i) * (∑ j : Fin n, u₁ j * v₀ j) =
    ∑ a : Fin (pairDim n),
      (u₀ (pairIdx n a 0) * u₁ (pairIdx n a 1) - u₀ (pairIdx n a 1) * u₁ (pairIdx n a 0)) *
      (v₀ (pairIdx n a 0) * v₁ (pairIdx n a 1) - v₀ (pairIdx n a 1) * v₁ (pairIdx n a 0)) := by
  rw [sum_pairDim_eq (fun i j ↦ (u₀ i * u₁ j - u₀ j * u₁ i) * (v₀ i * v₁ j - v₀ j * v₁ i))]
  let F : Fin n × Fin n → R := fun p ↦
    u₀ p.1 * v₀ p.1 * (u₁ p.2 * v₁ p.2) - u₀ p.1 * v₁ p.1 * (u₁ p.2 * v₀ p.2)
  have hLHS :
      (∑ i : Fin n, u₀ i * v₀ i) * (∑ j : Fin n, u₁ j * v₁ j) -
      (∑ i : Fin n, u₀ i * v₁ i) * (∑ j : Fin n, u₁ j * v₀ j) =
      ∑ p : Fin n × Fin n, F p := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
      ← Finset.sum_sub_distrib]
    rfl
  rw [hLHS]
  let Slt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let Sge := Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬(p.1 < p.2))
  let Seq := Sge.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  let Sgt := Sge.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  have hsplit1 : ∑ p : Fin n × Fin n, F p = (∑ p ∈ Slt, F p) + ∑ p ∈ Sge, F p :=
    (Finset.sum_filter_add_sum_filter_not _ _ F).symm
  have hsplit2 : ∑ p ∈ Sge, F p = (∑ p ∈ Seq, F p) + ∑ p ∈ Sgt, F p :=
    (Finset.sum_filter_add_sum_filter_not _ _ F).symm
  have hSeq : ∑ p ∈ Seq, F p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
    simp only [F, heq]; ring
  have hSgt : ∑ p ∈ Sgt, F p = ∑ p ∈ Slt, F (p.2, p.1) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).1
      have hne := (Finset.mem_filter.mp hp).2
      have hnotlt := (Finset.mem_filter.mp h1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      refine ⟨(p.2, p.1), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr hlt.le⟩,
        hlt.ne'⟩
  rw [hsplit1, hsplit2, hSeq, zero_add, hSgt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [F]; ring

/-- The linear map `y ↦ x₀ ∧ y` from `R^n` to `R^{pairDim n}`. -/
def wedgeMap {R : Type*} [CommRing R] {n : ℕ} (x₀ : Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin (pairDim n) → R) where
  toFun y a := x₀ (pairIdx n a 0) * y (pairIdx n a 1) - x₀ (pairIdx n a 1) * y (pairIdx n a 0)
  map_add' y₁ y₂ := by ext a; simp only [Pi.add_apply]; ring
  map_smul' r y := by ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem wedgeMap_apply {R : Type*} [CommRing R] {n : ℕ} (x₀ y : Fin n → R)
    (a : Fin (pairDim n)) :
    wedgeMap x₀ y a =
      x₀ (pairIdx n a 0) * y (pairIdx n a 1) - x₀ (pairIdx n a 1) * y (pairIdx n a 0) := by
  rfl

@[simp]
theorem wedgeMap_self {R : Type*} [CommRing R] {n : ℕ} (x₀ : Fin n → R) :
    wedgeMap x₀ x₀ = 0 := by
  ext a; simp only [wedgeMap_apply, Pi.zero_apply]; ring

theorem wedgeMap_eq_plucker {R : Type*} [CommRing R] {n : ℕ} (x₀ y : Fin n → R)
    (a : Fin (pairDim n)) :
    wedgeMap x₀ y a = plucker ![x₀, y] ((pairEquiv n).symm a) := by
  rw [wedgeMap_apply, plucker_apply, Matrix.det_fin_two]
  rfl

theorem liftVec_wedgeMap {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (x₀ y : Fin n → K) :
    liftVec K E (wedgeMap x₀ y) = wedgeMap (liftVec K E x₀) (liftVec K E y) := by
  ext a
  simp only [liftVec_apply, wedgeMap_apply, map_sub, map_mul]

/-- The kernel of `wedgeMap x₀` (for `x₀ ≠ 0`) is precisely the line `K • x₀`. -/
theorem ker_wedgeMap {K : Type*} [Field K] {n : ℕ} {x₀ : Fin n → K} (hx₀ : x₀ ≠ 0) :
    LinearMap.ker (wedgeMap x₀) = Submodule.span K ({x₀} : Set (Fin n → K)) := by
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hy
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx₀
    refine ⟨y j₀ / x₀ j₀, ?_⟩
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hjj₀ : j = j₀
    · subst hjj₀; exact div_mul_cancel₀ _ hj₀
    · rcases lt_or_gt_of_ne hjj₀ with hlt | hgt
      · obtain ⟨a, ha0, ha1⟩ := exists_pairIdx_eq hlt
        have h0 := congrFun hy a
        rw [wedgeMap_apply, Pi.zero_apply, ha0, ha1] at h0
        have hcross : y j₀ * x₀ j = y j * x₀ j₀ := by linear_combination h0
        rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hj₀]
      · obtain ⟨a, ha0, ha1⟩ := exists_pairIdx_eq hgt
        have h0 := congrFun hy a
        rw [wedgeMap_apply, Pi.zero_apply, ha0, ha1] at h0
        have hcross : y j₀ * x₀ j = y j * x₀ j₀ := by linear_combination -h0
        rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hj₀]
  · rintro ⟨t, rfl⟩
    rw [map_smul, wedgeMap_self, smul_zero]

/-- The second compound matrix `⋀^2 M` of an `n × n` matrix `M`. -/
def compoundMat2 {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (pairDim n)) (Fin (pairDim n)) R :=
  Matrix.of fun a b ↦
    M (pairIdx n a 0) (pairIdx n b 0) * M (pairIdx n a 1) (pairIdx n b 1) -
    M (pairIdx n a 0) (pairIdx n b 1) * M (pairIdx n a 1) (pairIdx n b 0)

@[simp]
theorem compoundMat2_apply {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (a b : Fin (pairDim n)) :
    compoundMat2 M a b =
      M (pairIdx n a 0) (pairIdx n b 0) * M (pairIdx n a 1) (pairIdx n b 1) -
      M (pairIdx n a 0) (pairIdx n b 1) * M (pairIdx n a 1) (pairIdx n b 0) := by
  rfl

theorem compoundMat2_mul {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    compoundMat2 (A * B) = compoundMat2 A * compoundMat2 B := by
  ext a b
  rw [compoundMat2_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, compoundMat2_apply]
  have hcb := cauchy_binet_two (fun i ↦ A (pairIdx n a 0) i) (fun i ↦ A (pairIdx n a 1) i)
    (fun i ↦ B i (pairIdx n b 0)) (fun i ↦ B i (pairIdx n b 1))
  rw [hcb]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

theorem compoundMat2_one {R : Type*} [CommRing R] {n : ℕ} :
    compoundMat2 (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext a b
  rw [compoundMat2_apply]
  by_cases hab : a = b
  · subst hab
    have hne := pairIdx_ne n a
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, Matrix.one_apply_eq, Matrix.one_apply_ne hne,
      Matrix.one_apply_ne hne.symm]
    ring
  · rw [Matrix.one_apply_ne hab]
    have hlt_a := pairIdx_lt n a
    have hlt_b := pairIdx_lt n b
    have hnotboth : ¬(pairIdx n a 0 = pairIdx n b 0 ∧ pairIdx n a 1 = pairIdx n b 1) :=
      fun ⟨h0, h1⟩ ↦ hab (pairIdx_inj h0 h1)
    have hnotcross : ¬(pairIdx n a 0 = pairIdx n b 1 ∧ pairIdx n a 1 = pairIdx n b 0) := by
      rintro ⟨h0, h1⟩
      exact (lt_asymm hlt_a) (h0.symm ▸ h1.symm ▸ hlt_b)
    have hterm1 : (1 : Matrix (Fin n) (Fin n) R) (pairIdx n a 0) (pairIdx n b 0) *
        (1 : Matrix (Fin n) (Fin n) R) (pairIdx n a 1) (pairIdx n b 1) = 0 := by
      by_cases h0 : pairIdx n a 0 = pairIdx n b 0
      · have h1 : pairIdx n a 1 ≠ pairIdx n b 1 := fun h1 ↦ hnotboth ⟨h0, h1⟩
        rw [Matrix.one_apply_ne h1, mul_zero]
      · rw [Matrix.one_apply_ne h0, zero_mul]
    have hterm2 : (1 : Matrix (Fin n) (Fin n) R) (pairIdx n a 0) (pairIdx n b 1) *
        (1 : Matrix (Fin n) (Fin n) R) (pairIdx n a 1) (pairIdx n b 0) = 0 := by
      by_cases h0 : pairIdx n a 0 = pairIdx n b 1
      · have h1 : pairIdx n a 1 ≠ pairIdx n b 0 := fun h1 ↦ hnotcross ⟨h0, h1⟩
        rw [Matrix.one_apply_ne h1, mul_zero]
      · rw [Matrix.one_apply_ne h0, zero_mul]
    rw [hterm1, hterm2, sub_zero]

/-- The exterior-square linear forms `⋀^2 L_v` on `K^{pairDim n}`. -/
def wedgeForms {K : Type*} [Field K] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (v : Place K) :
    Fin (pairDim n) → Fin (pairDim n) → K :=
  fun a b ↦ compoundMat2 (Matrix.of (L v)) a b

@[simp]
theorem wedgeForms_apply {K : Type*} [Field K] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (v : Place K) (a b : Fin (pairDim n)) :
    wedgeForms L v a b =
      L v (pairIdx n a 0) (pairIdx n b 0) * L v (pairIdx n a 1) (pairIdx n b 1) -
      L v (pairIdx n a 0) (pairIdx n b 1) * L v (pairIdx n a 1) (pairIdx n b 0) := by
  rfl

/-- The exterior-square weights `c_v(i) + c_v(j)` indexed by `Fin (pairDim n)`. -/
def wedgeWeights {K : Type*} [Field K] {n : ℕ}
    (c : Place K → Fin n → ℝ) (v : Place K) (a : Fin (pairDim n)) : ℝ :=
  c v (pairIdx n a 0) + c v (pairIdx n a 1)

@[simp]
theorem wedgeWeights_apply {K : Type*} [Field K] {n : ℕ}
    (c : Place K → Fin n → ℝ) (v : Place K) (a : Fin (pairDim n)) :
    wedgeWeights c v a = c v (pairIdx n a 0) + c v (pairIdx n a 1) := by
  rfl

theorem wedgeForms_dotProduct_wedgeMap {K : Type*} [Field K] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (v : Place K) (a : Fin (pairDim n))
    (x₀ y : Fin n → K) :
    wedgeForms L v a ⬝ᵥ wedgeMap x₀ y =
      (L v (pairIdx n a 0) ⬝ᵥ x₀) * (L v (pairIdx n a 1) ⬝ᵥ y) -
      (L v (pairIdx n a 1) ⬝ᵥ x₀) * (L v (pairIdx n a 0) ⬝ᵥ y) := by
  have hcb := cauchy_binet_two (L v (pairIdx n a 0)) (L v (pairIdx n a 1)) x₀ y
  have h0 : (L v (pairIdx n a 0) ⬝ᵥ x₀) * (L v (pairIdx n a 1) ⬝ᵥ y) -
      (L v (pairIdx n a 1) ⬝ᵥ x₀) * (L v (pairIdx n a 0) ⬝ᵥ y) =
      (∑ i : Fin n, L v (pairIdx n a 0) i * x₀ i) * (∑ j : Fin n, L v (pairIdx n a 1) j * y j) -
      (∑ i : Fin n, L v (pairIdx n a 0) i * y i) * (∑ j : Fin n, L v (pairIdx n a 1) j * x₀ j) := by
    simp only [dotProduct]; ring
  rw [h0, hcb, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [wedgeForms_apply, wedgeMap_apply]

theorem wedgeForms_linearIndependent {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v)) (v : Place K) :
    LinearIndependent K (wedgeForms L v) := by
  have hdet := det_of_linearIndependent_rows (hL v)
  have hmul : compoundMat2 (Matrix.of (L v))⁻¹ * compoundMat2 (Matrix.of (L v)) = 1 := by
    rw [← compoundMat2_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      compoundMat2_one]
  have hdet_ne : (compoundMat2 (Matrix.of (L v)))ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmv : (compoundMat2 (Matrix.of (L v)))ᵀ *ᵥ g = 0 := by
    ext b
    have h := congrFun hg b
    simpa [Matrix.mulVec, dotProduct, wedgeForms, mul_comm] using h
  have hg0 : g = 0 := by
    by_contra hne
    exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨g, hne, hmv⟩)
  intro a; exact congrFun hg0 a

theorem wedgeForms_out {K : Type*} [Field K] {n : ℕ}
    {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    (hLout : ∀ v ∉ S, L v = coordForms K n v) {v : Place K} (hv : v ∉ S) :
    wedgeForms L v = coordForms K (pairDim n) v := by
  have hM1 : Matrix.of (L v) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    rw [Matrix.of_apply, hLout v hv, coordForms_apply, Matrix.one_apply, Pi.single_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  ext a b
  change compoundMat2 (Matrix.of (L v)) a b = _
  rw [hM1, compoundMat2_one, Matrix.one_apply, coordForms_apply, Pi.single_apply]
  by_cases hab : a = b <;> simp [hab, eq_comm]

theorem wedgeWeights_out {K : Type*} [Field K] {n : ℕ}
    {S : Finset (Place K)} {c : Place K → Fin n → ℝ}
    (hcout : ∀ v ∉ S, c v = 0) {v : Place K} (hv : v ∉ S) :
    wedgeWeights c v = 0 := by
  ext a
  simp [wedgeWeights_apply, hcout v hv]

theorem liftForms_wedgeForms {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {n : ℕ} (L : Place K → Fin n → Fin n → K) :
    liftForms K E (wedgeForms L) = wedgeForms (liftForms K E L) := by
  ext w a b
  simp only [liftForms_apply, wedgeForms_apply, map_sub, map_mul]

theorem liftWeights_wedgeWeights {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {n : ℕ} (c : Place K → Fin n → ℝ) :
    liftWeights K E (wedgeWeights c) = wedgeWeights (liftWeights K E c) := by
  ext w a
  simp only [liftWeights_apply, wedgeWeights_apply, mul_add]

theorem liftSubmodule_map_wedgeMap {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (V : Submodule K (Fin n → K)) (x₀ : Fin n → K) :
    liftSubmodule K E (V.map (wedgeMap x₀)) =
      (liftSubmodule K E V).map (wedgeMap (liftVec K E x₀)) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    let b := Module.finBasis K (V.map (wedgeMap x₀))
    let bE := liftBasis (E := E) b
    have hsum : z = ∑ i, bE.repr ⟨z, hz⟩ i • liftVec K E (b i : Fin (pairDim n) → K) := by
      have h := congrArg Subtype.val (bE.sum_repr ⟨z, hz⟩).symm
      simpa only [bE, Submodule.coe_sum, SetLike.val_smul, liftBasis_coe] using h
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨y, hyV, hy⟩ := (b i).2
    exact ⟨liftVec K E y, mem_liftSubmodule_of_mem (E := E) hyV,
      by rw [← liftVec_wedgeMap, hy]⟩
  · rw [Submodule.map_le_iff_le_comap]
    intro z hz
    let b := Module.finBasis K V
    let bE := liftBasis (E := E) b
    have hsum : z = ∑ i, bE.repr ⟨z, hz⟩ i • liftVec K E (b i : Fin n → K) := by
      have h := congrArg Subtype.val (bE.sum_repr ⟨z, hz⟩).symm
      simpa only [bE, Submodule.coe_sum, SetLike.val_smul, liftBasis_coe] using h
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    change wedgeMap (liftVec K E x₀) (liftVec K E (b i : Fin n → K)) ∈
      liftSubmodule K E (V.map (wedgeMap x₀))
    rw [← liftVec_wedgeMap]
    exact mem_liftSubmodule_of_mem (E := E) ⟨(b i : Fin n → K), (b i).2, rfl⟩

/-- The twisted height of `x₀ ∧ y` under `(wedgeForms L, wedgeWeights c)` equals the twisted
subspace determinant of `span {x₀, y}` under `(L, c)`. -/
theorem twistedHeight_wedgeMap_eq_twistedSubspaceDet {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    {Q : ℝ} {x₀ y : Fin n → K} (hLI : LinearIndependent K ![x₀, y]) :
    twistedHeight (wedgeForms L) (wedgeWeights c) Q (wedgeMap x₀ y) =
      twistedSubspaceDet L c Q (Submodule.span K ({x₀, y} : Set (Fin n → K))) := by
  have hx₀_ne : x₀ ≠ 0 := hLI.ne_zero 0
  have hwy_ne : wedgeMap x₀ y ≠ 0 := by
    intro h0
    have hy_mem : y ∈ Submodule.span K ({x₀} : Set (Fin n → K)) := by
      rw [← ker_wedgeMap hx₀_ne]; exact h0
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hy_mem
    have hlin : ∑ k : Fin 2, (![t, (-1 : K)] k) • (![x₀, y] k) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_smul, one_smul, ht, add_neg_cancel]
    have hcoeff := Fintype.linearIndependent_iff.mp hLI ![t, (-1 : K)] hlin 1
    simp at hcoeff
  have hne_pair : Nonempty (Fin (pairDim n)) := by
    obtain ⟨a, _⟩ := Function.ne_iff.mp hwy_ne
    exact ⟨a⟩
  have hne_pc : Nonempty (powersetCard (Fin n) 2) :=
    ⟨(pairEquiv n).symm (Classical.arbitrary _)⟩
  have hrange : Set.range ![x₀, y] = ({x₀, y} : Set (Fin n → K)) := by
    ext z; simp [eq_comm, or_comm]
  let b : Module.Basis (Fin 2) K (Submodule.span K ({x₀, y} : Set (Fin n → K))) :=
    (Module.Basis.span hLI).map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span K) hrange))
  have hb_coe (k : Fin 2) : (b k : Fin n → K) = ![x₀, y] k := by
    simp [b]
  rw [twistedSubspaceDet_eq_of_basis L c Q b, twistedHeight_of_ne_zero hwy_ne]
  congr 1
  ext v
  rw [twistedLocalHeight_def, localTwistedSubspaceDet_def]
  refine le_antisymm (ciSup_le fun a ↦ ?_) (ciSup_le fun s ↦ ?_)
  · have hsum : ∑ i ∈ ((pairEquiv n).symm a).1, c v i = wedgeWeights c v a := by
      rw [← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm, Fin.sum_univ_two]
      rfl
    have hpl : plucker (fun k i ↦ L v i ⬝ᵥ (b k : Fin n → K)) ((pairEquiv n).symm a) =
        wedgeForms L v a ⬝ᵥ wedgeMap x₀ y := by
      rw [plucker_apply, Matrix.det_fin_two, wedgeForms_dotProduct_wedgeMap]
      simp only [hb_coe, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rfl
    rw [← hpl, ← hsum]
    exact le_ciSup (f := fun s : powersetCard (Fin n) 2 ↦
      normAbs v (plucker (fun k i ↦ L v i ⬝ᵥ (b k : Fin n → K)) s) *
        Q ^ (-∑ i ∈ s.1, c v i)) (Set.finite_range _).bddAbove ((pairEquiv n).symm a)
  · let a := pairEquiv n s
    have hs : (pairEquiv n).symm a = s := Equiv.symm_apply_apply _ _
    have hsum : ∑ i ∈ s.1, c v i = wedgeWeights c v a := by
      rw [← hs, ← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm, Fin.sum_univ_two]
      rfl
    have hpl : plucker (fun k i ↦ L v i ⬝ᵥ (b k : Fin n → K)) s =
        wedgeForms L v a ⬝ᵥ wedgeMap x₀ y := by
      rw [← hs, plucker_apply, Matrix.det_fin_two, wedgeForms_dotProduct_wedgeMap]
      simp only [hb_coe, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rfl
    rw [hpl, hsum]
    exact le_ciSup (f := fun a' : Fin (pairDim n) ↦
      normAbs v (wedgeForms L v a' ⬝ᵥ wedgeMap x₀ y) * Q ^ (-wedgeWeights c v a'))
      (Set.finite_range _).bddAbove a

end ExteriorSquare

end NumberField

end
