module

public import PaperLib.AlgebraicGeometry.Stability.SlopeLattice
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Asymptotic Polynomial Dominance and the Slope–Gieseker Stability Hierarchy

This module defines the asymptotic dominance order (`Polynomial.AsympLE`, `Polynomial.AsympLT`) on
univariate polynomials `K[X]`, defines Gieseker polynomial semistability and stability
(`Order.IsGiesekerSemistable`, `Order.IsGiesekerStable`) on bounded orders and lattices equipped
with Hilbert-type polynomial assignments `P : L → K[X]`, and establishes the Huybrechts–Lehn
implication hierarchy relating slope stability and Gieseker stability together with sharp degree-one
coincidence and higher-degree diamond-lattice separation witnesses.

## Main declarations

- `Polynomial.AsympLE`, `Polynomial.AsympLT`, `Polynomial.asympLinearOrder`: asymptotic dominance
  relations and linear order structure on `K[X]`.
- `Order.IsGiesekerSemistable`, `Order.IsGiesekerStable`: Gieseker polynomial semistability and
  stability predicates on bounded orders at leading degree `d`.
- `Order.IsLatticeStable.isGiesekerStable`, `Order.IsGiesekerStable.isGiesekerSemistable`,
  `Order.IsGiesekerSemistable.isLatticeSemistable`, `Order.slope_gieseker_hierarchy`: the
  three-step implication chain from slope stability to Gieseker stability, Gieseker semistability,
  and slope semistability.
- `Order.isGiesekerStable_one_iff_isLatticeStable`,
  `Order.isGiesekerSemistable_one_iff_isLatticeSemistable`: exact equivalence of Gieseker and slope
  stability (and semistability) at polynomial degree `d = 1`.
- `Order.exists_finset_fin_two_isGiesekerStable_not_isLatticeStable`,
  `Order.exists_finset_fin_two_isLatticeSemistable_not_isGiesekerSemistable`,
  `Order.exists_finset_fin_two_gieseker_witnesses`: explicit rank-`2` diamond-lattice strict
  separation witnesses on `Finset (Fin 2)` for every polynomial degree `d ≥ 2`.
-/

@[expose] public section

namespace Polynomial

/-! ### Section 1: Asymptotic Polynomial Dominance on `K[X]` -/

section Defs

variable {K : Type*} [Ring K] [Preorder K]

/-- Asymptotic dominance `P ≼_asymp Q` on univariate polynomials: either `P = Q` or `Q - P` has
strictly positive leading coefficient. -/
def AsympLE (P Q : K[X]) : Prop :=
  P = Q ∨ 0 < (Q - P).leadingCoeff

/-- Definitional unfolding of `Polynomial.AsympLE`. -/
lemma asympLE_def (P Q : K[X]) :
    P.AsympLE Q = (P = Q ∨ 0 < (Q - P).leadingCoeff) := rfl

/-- `P.AsympLE Q` holds if and only if `P = Q` or `0 < (Q - P).leadingCoeff`. -/
@[simp, grind =]
lemma asympLE_iff {P Q : K[X]} :
    P.AsympLE Q ↔ P = Q ∨ 0 < (Q - P).leadingCoeff := Iff.rfl

/-- Strict asymptotic dominance `P ≺_asymp Q` on univariate polynomials: `P ≠ Q` and `Q - P` has
strictly positive leading coefficient. -/
def AsympLT (P Q : K[X]) : Prop :=
  P ≠ Q ∧ 0 < (Q - P).leadingCoeff

/-- Definitional unfolding of `Polynomial.AsympLT`. -/
lemma asympLT_def (P Q : K[X]) :
    P.AsympLT Q = (P ≠ Q ∧ 0 < (Q - P).leadingCoeff) := rfl

/-- `P.AsympLT Q` holds if and only if `P ≠ Q` and `0 < (Q - P).leadingCoeff`. -/
@[simp, grind =]
lemma asympLT_iff {P Q : K[X]} :
    P.AsympLT Q ↔ P ≠ Q ∧ 0 < (Q - P).leadingCoeff := Iff.rfl

/-- Strict asymptotic dominance is equivalent to positivity of `(Q - P).leadingCoeff` alone, since
`(0 : K[X]).leadingCoeff = 0`. -/
lemma asympLT_iff_leadingCoeff_sub_pos {P Q : K[X]} :
    P.AsympLT Q ↔ 0 < (Q - P).leadingCoeff := by
  rw [asympLT_iff, and_iff_right_of_imp]
  rintro h rfl
  simp at h

/-- Reflexivity of asymptotic polynomial dominance `Polynomial.AsympLE`. -/
@[refl]
lemma AsympLE.refl (P : K[X]) : P.AsympLE P := Or.inl rfl

/-- Strictly asymptotically dominated polynomials are distinct. -/
lemma AsympLT.ne {P Q : K[X]} (h : P.AsympLT Q) : P ≠ Q := h.1

/-- Irreflexivity of strict asymptotic dominance `Polynomial.AsympLT`. -/
lemma AsympLT.irrefl {P : K[X]} (h : P.AsympLT P) : False := h.1 rfl

/-- Strict asymptotic dominance implies weak asymptotic dominance. -/
lemma AsympLT.asympLE {P Q : K[X]} (h : P.AsympLT Q) : P.AsympLE Q := Or.inr h.2

/-- Strict asymptotic dominance holds if and only if weak dominance and inequality hold. -/
lemma asympLT_iff_asympLE_and_ne {P Q : K[X]} :
    P.AsympLT Q ↔ P.AsympLE Q ∧ P ≠ Q := by
  rw [asympLT_iff, asympLE_iff]
  exact ⟨fun ⟨hne, hpos⟩ ↦ ⟨Or.inr hpos, hne⟩,
    fun ⟨h, hne⟩ ↦ ⟨hne, h.resolve_left hne⟩⟩

/-- Right translation invariance of asymptotic polynomial dominance `Polynomial.AsympLE`. -/
lemma asympLE_add_iff_right (P Q R : K[X]) :
    (P + R).AsympLE (Q + R) ↔ P.AsympLE Q := by
  rw [asympLE_iff, asympLE_iff, add_left_inj, add_sub_add_right_eq_sub]

/-- Left translation invariance of asymptotic polynomial dominance `Polynomial.AsympLE`. -/
lemma asympLE_add_iff_left (P Q R : K[X]) :
    (R + P).AsympLE (R + Q) ↔ P.AsympLE Q := by
  rw [asympLE_iff, asympLE_iff, add_right_inj, add_sub_add_left_eq_sub]

/-- Right translation invariance of strict asymptotic dominance `Polynomial.AsympLT`. -/
lemma asympLT_add_iff_right (P Q R : K[X]) :
    (P + R).AsympLT (Q + R) ↔ P.AsympLT Q := by
  rw [asympLT_iff_leadingCoeff_sub_pos, asympLT_iff_leadingCoeff_sub_pos, add_sub_add_right_eq_sub]

/-- Left translation invariance of strict asymptotic dominance `Polynomial.AsympLT`. -/
lemma asympLT_add_iff_left (P Q R : K[X]) :
    (R + P).AsympLT (R + Q) ↔ P.AsympLT Q := by
  rw [asympLT_iff_leadingCoeff_sub_pos, asympLT_iff_leadingCoeff_sub_pos, add_sub_add_left_eq_sub]

end Defs

section PartialOrder

variable {K : Type*} [Ring K] [PartialOrder K]

/-- Antisymmetry of asymptotic polynomial dominance `Polynomial.AsympLE`. -/
lemma AsympLE.antisymm [IsOrderedAddMonoid K] {P Q : K[X]}
    (hPQ : P.AsympLE Q) (hQP : Q.AsympLE P) : P = Q := by
  rcases hPQ with rfl | hpos₁
  · rfl
  rcases hQP with rfl | hpos₂
  · rfl
  have hneg : P - Q = -(Q - P) := (neg_sub Q P).symm
  rw [hneg, leadingCoeff_neg, Left.neg_pos_iff] at hpos₂
  exact (lt_asymm hpos₁ hpos₂).elim

/-- On constant polynomials, `Polynomial.AsympLE` reduces to the base order `≤`. -/
lemma asympLE_C_iff [IsOrderedAddMonoid K] {a b : K} :
    (C a).AsympLE (C b) ↔ a ≤ b := by
  rw [asympLE_iff, C_inj, ← C_sub, leadingCoeff_C, sub_pos, le_iff_eq_or_lt]

/-- On constant polynomials, `Polynomial.AsympLT` reduces to the base strict order `<`. -/
lemma asympLT_C_iff [IsOrderedAddMonoid K] {a b : K} :
    (C a).AsympLT (C b) ↔ a < b := by
  rw [asympLT_iff_leadingCoeff_sub_pos, ← C_sub, leadingCoeff_C, sub_pos]

/-- The sum of two polynomials with strictly positive leading coefficients has strictly positive
leading coefficient. -/
lemma leadingCoeff_add_pos [IsStrictOrderedRing K] {A B : K[X]}
    (hA : 0 < A.leadingCoeff) (hB : 0 < B.leadingCoeff) :
    0 < (A + B).leadingCoeff := by
  rcases lt_trichotomy A.natDegree B.natDegree with hlt | heq | hgt
  · rwa [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)]
  · have hsum_pos : 0 < A.leadingCoeff + B.leadingCoeff := add_pos hA hB
    have hcoeff : (A + B).coeff B.natDegree = A.leadingCoeff + B.leadingCoeff := by
      rw [coeff_add, ← heq, ← leadingCoeff, heq, ← leadingCoeff]
    have hle : (A + B).natDegree ≤ B.natDegree := by
      refine (natDegree_add_le A B).trans ?_
      rw [heq, max_self]
    have hnd : (A + B).natDegree = B.natDegree :=
      natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ hsum_pos.ne')
    rwa [leadingCoeff, hnd, hcoeff]
  · rwa [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hgt)]

/-- Transitivity of strict asymptotic dominance `Polynomial.AsympLT`. -/
lemma AsympLT.trans [IsStrictOrderedRing K] {P Q R : K[X]}
    (hPQ : P.AsympLT Q) (hQR : Q.AsympLT R) : P.AsympLT R := by
  rw [asympLT_iff_leadingCoeff_sub_pos] at hPQ hQR ⊢
  have hsub : R - P = (R - Q) + (Q - P) := by abel
  rw [hsub]
  exact leadingCoeff_add_pos hQR hPQ

/-- Transitivity of asymptotic polynomial dominance `Polynomial.AsympLE`. -/
lemma AsympLE.trans [IsStrictOrderedRing K] {P Q R : K[X]}
    (hPQ : P.AsympLE Q) (hQR : Q.AsympLE R) : P.AsympLE R := by
  rcases hPQ with rfl | hPQ'
  · exact hQR
  rcases hQR with rfl | hQR'
  · exact Or.inr hPQ'
  exact (AsympLT.trans (asympLT_iff_leadingCoeff_sub_pos.mpr hPQ')
    (asympLT_iff_leadingCoeff_sub_pos.mpr hQR')).asympLE

/-- Mixed transitivity: `P ≺_asymp Q` and `Q ≼_asymp R` imply `P ≺_asymp R`. -/
lemma AsympLT.trans_asympLE [IsStrictOrderedRing K] {P Q R : K[X]}
    (hPQ : P.AsympLT Q) (hQR : Q.AsympLE R) : P.AsympLT R := by
  rcases hQR with rfl | hQR'
  · exact hPQ
  exact hPQ.trans (asympLT_iff_leadingCoeff_sub_pos.mpr hQR')

/-- Mixed transitivity: `P ≼_asymp Q` and `Q ≺_asymp R` imply `P ≺_asymp R`. -/
lemma AsympLE.trans_asympLT [IsStrictOrderedRing K] {P Q R : K[X]}
    (hPQ : P.AsympLE Q) (hQR : Q.AsympLT R) : P.AsympLT R := by
  rcases hPQ with rfl | hPQ'
  · exact hQR
  exact (asympLT_iff_leadingCoeff_sub_pos.mpr hPQ').trans hQR

/-- Asymptotic dominance `Polynomial.AsympLE` is a partial order on `K[X]`. -/
instance instIsPartialOrderAsympLE [IsStrictOrderedRing K] : IsPartialOrder K[X] AsympLE where
  refl := AsympLE.refl
  trans _ _ _ := AsympLE.trans
  antisymm _ _ := AsympLE.antisymm

/-- Strict asymptotic dominance `Polynomial.AsympLT` is a strict order on `K[X]`. -/
instance instIsStrictOrderAsympLT [IsStrictOrderedRing K] : IsStrictOrder K[X] AsympLT where
  irrefl _ := AsympLT.irrefl
  trans _ _ _ := AsympLT.trans

end PartialOrder

section LinearOrder

variable {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Trichotomy of strict asymptotic dominance on `K[X]`. -/
lemma asympLT_trichotomy (P Q : K[X]) : P.AsympLT Q ∨ P = Q ∨ Q.AsympLT P := by
  by_cases hPQ : P = Q
  · exact Or.inr (Or.inl hPQ)
  have hsub_ne : Q - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hPQ)
  have hlc_ne : (Q - P).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsub_ne
  rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
  · refine Or.inr (Or.inr (asympLT_iff_leadingCoeff_sub_pos.mpr ?_))
    have hneg_eq : P - Q = -(Q - P) := (neg_sub Q P).symm
    rw [hneg_eq, leadingCoeff_neg, Left.neg_pos_iff]
    exact hneg
  · exact Or.inl ⟨hPQ, hpos⟩

/-- Totality of asymptotic dominance `Polynomial.AsympLE` on `K[X]`. -/
lemma asympLE_total (P Q : K[X]) : P.AsympLE Q ∨ Q.AsympLE P := by
  rcases asympLT_trichotomy P Q with hlt | rfl | hgt
  · exact Or.inl hlt.asympLE
  · exact Or.inl (.refl P)
  · exact Or.inr hgt.asympLE

/-- Negation of `Polynomial.AsympLE` is equivalent to reversed `Polynomial.AsympLT`. -/
lemma not_asympLE_iff {P Q : K[X]} : ¬ P.AsympLE Q ↔ Q.AsympLT P := by
  refine ⟨fun h ↦ ?_, fun h hle ↦ (h.trans_asympLE hle).irrefl⟩
  rcases asympLT_trichotomy P Q with hlt | rfl | hgt
  · exact (h hlt.asympLE).elim
  · exact (h (.refl P)).elim
  · exact hgt

/-- Negation of `Polynomial.AsympLT` is equivalent to reversed `Polynomial.AsympLE`. -/
lemma not_asympLT_iff {P Q : K[X]} : ¬ P.AsympLT Q ↔ Q.AsympLE P := by
  refine ⟨fun h ↦ ?_, fun h hlt ↦ (hlt.trans_asympLE h).irrefl⟩
  rcases asympLT_trichotomy P Q with hlt | rfl | hgt
  · exact (h hlt).elim
  · exact .refl P
  · exact hgt.asympLE

/-- Asymptotic dominance `Polynomial.AsympLE` is a total (linear) order on `K[X]`. -/
instance instIsLinearOrderAsympLE : IsLinearOrder K[X] AsympLE where
  total := asympLE_total

/-- Strict asymptotic dominance `Polynomial.AsympLT` is a strict total order on `K[X]`. -/
instance instIsStrictTotalOrderAsympLT : IsStrictTotalOrder K[X] AsympLT where
  trichotomous P Q hPQ hQP := (asympLT_trichotomy P Q).elim (fun h ↦ (hPQ h).elim)
    (fun h ↦ h.elim id fun h' ↦ (hQP h').elim)

variable (K) in
/-- Bundled `LinearOrder` structure on `K[X]` induced by `Polynomial.AsympLE` and
`Polynomial.AsympLT`. -/
@[instance_reducible]
noncomputable def asympLinearOrder : LinearOrder K[X] where
  le := AsympLE
  lt := AsympLT
  le_refl := AsympLE.refl
  le_trans _ _ _ := AsympLE.trans
  le_antisymm _ _ := AsympLE.antisymm
  le_total := asympLE_total
  lt_iff_le_not_ge P Q := by
    rw [not_asympLE_iff]
    exact ⟨fun h ↦ ⟨h.asympLE, h⟩, fun ⟨_, h⟩ ↦ h⟩
  toDecidableLE := Classical.decRel AsympLE

/-- The `≤` relation of `Polynomial.asympLinearOrder` agrees with `Polynomial.AsympLE`. -/
lemma asympLinearOrder_le_iff {P Q : K[X]} :
    @LE.le K[X] (asympLinearOrder K).toLE P Q ↔ P.AsympLE Q := Iff.rfl

/-- The `<` relation of `Polynomial.asympLinearOrder` agrees with `Polynomial.AsympLT`. -/
lemma asympLinearOrder_lt_iff {P Q : K[X]} :
    @LT.lt K[X] (asympLinearOrder K).toLT P Q ↔ P.AsympLT Q := Iff.rfl

end LinearOrder

section CommScalar

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive constant multiplication preserves and reflects `Polynomial.AsympLT`. -/
lemma asympLT_C_mul_iff_of_pos {c : K} (hc : 0 < c) {P Q : K[X]} :
    (C c * P).AsympLT (C c * Q) ↔ P.AsympLT Q := by
  rw [asympLT_iff_leadingCoeff_sub_pos, asympLT_iff_leadingCoeff_sub_pos, ← mul_sub,
    leadingCoeff_mul, leadingCoeff_C, mul_pos_iff_of_pos_left hc]

/-- Positive constant multiplication preserves and reflects `Polynomial.AsympLE`. -/
lemma asympLE_C_mul_iff_of_pos {c : K} (hc : 0 < c) {P Q : K[X]} :
    (C c * P).AsympLE (C c * Q) ↔ P.AsympLE Q := by
  rw [← not_iff_not, not_asympLE_iff, not_asympLE_iff, asympLT_C_mul_iff_of_pos hc]

end CommScalar

end Polynomial

namespace Order

open scoped Polynomial

/-! ### Section 2: Gieseker Polynomial Stability on Bounded Orders -/

section Defs

variable {L K : Type*} [Preorder L] [BoundedOrder L] [CommRing K] [Preorder K]

/-- A bounded order `L` equipped with a polynomial assignment `P : L → K[X]` at leading degree `d`
is *Gieseker semistable* if `⊥ < ⊤` and `(P ⊤).coeff d • P x ≼_asymp (P x).coeff d • P ⊤` for all
`⊥ < x`. -/
def IsGiesekerSemistable (P : L → K[X]) (d : ℕ) : Prop :=
  (⊥ : L) < ⊤ ∧ ∀ x : L, ⊥ < x →
    (Polynomial.C ((P ⊤).coeff d) * P x).AsympLE (Polynomial.C ((P x).coeff d) * P ⊤)

/-- Definitional unfolding of `Order.IsGiesekerSemistable`. -/
lemma isGiesekerSemistable_def (P : L → K[X]) (d : ℕ) :
    IsGiesekerSemistable P d =
      ((⊥ : L) < ⊤ ∧ ∀ x : L, ⊥ < x →
        (Polynomial.C ((P ⊤).coeff d) * P x).AsympLE (Polynomial.C ((P x).coeff d) * P ⊤)) := rfl

/-- Characterization of `Order.IsGiesekerSemistable` via cross-multiplied `AsympLE`. -/
@[grind =]
lemma isGiesekerSemistable_iff {P : L → K[X]} {d : ℕ} :
    IsGiesekerSemistable P d ↔
      (⊥ : L) < ⊤ ∧ ∀ x : L, ⊥ < x →
        (Polynomial.C ((P ⊤).coeff d) * P x).AsympLE (Polynomial.C ((P x).coeff d) * P ⊤) :=
  Iff.rfl

/-- A bounded order `L` equipped with a polynomial assignment `P : L → K[X]` at leading degree `d`
is *Gieseker stable* if `⊥ < ⊤` and `(P ⊤).coeff d • P x ≺_asymp (P x).coeff d • P ⊤` for all
`⊥ < x < ⊤`. -/
def IsGiesekerStable (P : L → K[X]) (d : ℕ) : Prop :=
  (⊥ : L) < ⊤ ∧ ∀ x : L, ⊥ < x → x < ⊤ →
    (Polynomial.C ((P ⊤).coeff d) * P x).AsympLT (Polynomial.C ((P x).coeff d) * P ⊤)

/-- Definitional unfolding of `Order.IsGiesekerStable`. -/
lemma isGiesekerStable_def (P : L → K[X]) (d : ℕ) :
    IsGiesekerStable P d =
      ((⊥ : L) < ⊤ ∧ ∀ x : L, ⊥ < x → x < ⊤ →
        (Polynomial.C ((P ⊤).coeff d) * P x).AsympLT (Polynomial.C ((P x).coeff d) * P ⊤)) := rfl

/-- Characterization of `Order.IsGiesekerStable` via cross-multiplied `AsympLT`. -/
@[grind =]
lemma isGiesekerStable_iff {P : L → K[X]} {d : ℕ} :
    IsGiesekerStable P d ↔
      (⊥ : L) < ⊤ ∧ ∀ x : L, ⊥ < x → x < ⊤ →
        (Polynomial.C ((P ⊤).coeff d) * P x).AsympLT (Polynomial.C ((P x).coeff d) * P ⊤) :=
  Iff.rfl

/-- Gieseker semistability is invariant under bounded order isomorphisms. -/
lemma isGiesekerSemistable_comp_orderIso_iff {L₁ L₂ : Type*} [PartialOrder L₁] [BoundedOrder L₁]
    [PartialOrder L₂] [BoundedOrder L₂] (e : L₁ ≃o L₂) (P : L₂ → K[X]) (d : ℕ) :
    IsGiesekerSemistable (P ∘ e) d ↔ IsGiesekerSemistable P d := by
  rw [isGiesekerSemistable_iff, isGiesekerSemistable_iff]
  have hbt : ((⊥ : L₁) < ⊤) ↔ ((⊥ : L₂) < ⊤) := by
    rw [← e.lt_iff_lt, OrderIso.map_bot, OrderIso.map_top]
  refine and_congr hbt ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx : (⊥ : L₁) < e.symm y := by
      rwa [← e.lt_iff_lt, OrderIso.map_bot, e.apply_symm_apply]
    simpa only [Function.comp_apply, OrderIso.map_top, e.apply_symm_apply] using h (e.symm y) hx
  · have hy : (⊥ : L₂) < e x := by rwa [← OrderIso.map_bot e, e.lt_iff_lt]
    simpa only [Function.comp_apply, OrderIso.map_top] using h (e x) hy

/-- Gieseker stability is invariant under bounded order isomorphisms. -/
lemma isGiesekerStable_comp_orderIso_iff {L₁ L₂ : Type*} [PartialOrder L₁] [BoundedOrder L₁]
    [PartialOrder L₂] [BoundedOrder L₂] (e : L₁ ≃o L₂) (P : L₂ → K[X]) (d : ℕ) :
    IsGiesekerStable (P ∘ e) d ↔ IsGiesekerStable P d := by
  rw [isGiesekerStable_iff, isGiesekerStable_iff]
  have hbt : ((⊥ : L₁) < ⊤) ↔ ((⊥ : L₂) < ⊤) := by
    rw [← e.lt_iff_lt, OrderIso.map_bot, OrderIso.map_top]
  refine and_congr hbt ⟨fun h y hy hyt ↦ ?_, fun h x hx hxt ↦ ?_⟩
  · have hx : (⊥ : L₁) < e.symm y := by
      rwa [← e.lt_iff_lt, OrderIso.map_bot, e.apply_symm_apply]
    have hxt : e.symm y < (⊤ : L₁) := by
      rwa [← e.lt_iff_lt, OrderIso.map_top, e.apply_symm_apply]
    simpa only [Function.comp_apply, OrderIso.map_top, e.apply_symm_apply] using
      h (e.symm y) hx hxt
  · have hy : (⊥ : L₂) < e x := by rwa [← OrderIso.map_bot e, e.lt_iff_lt]
    have hyt : e x < (⊤ : L₂) := by rwa [← OrderIso.map_top e, e.lt_iff_lt]
    simpa only [Function.comp_apply, OrderIso.map_top] using h (e x) hy hyt

end Defs

/-! ### Section 3: The Slope–Gieseker Stability Hierarchy -/

/-- Every Gieseker-stable polynomial assignment on a bounded partial order is Gieseker
semistable. -/
theorem IsGiesekerStable.isGiesekerSemistable {L K : Type*} [PartialOrder L] [BoundedOrder L]
    [CommRing K] [Preorder K] {P : L → K[X]} {d : ℕ} (h : IsGiesekerStable P d) :
    IsGiesekerSemistable P d := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | hxt
  · exact .refl _
  · exact (h.2 x hx hxt).asympLE

section GiesekerDiff

variable {L K : Type*} [PartialOrder L] [BoundedOrder L] [CommRing K]

/-- Cross-multiplied polynomial difference `D_x = coeff_d(P_x) P_⊤ - coeff_d(P_⊤) P_x` has
`natDegree ≤ d - 1` whenever `1 ≤ d` and `P_x`, `P_⊤` have `natDegree ≤ d`. -/
private lemma natDegree_giesekerDiff_le {P : L → K[X]} {d : ℕ} (hd : 1 ≤ d) {x : L}
    (hx : (P x).natDegree ≤ d) (htop : (P ⊤).natDegree ≤ d) :
    (Polynomial.C ((P x).coeff d) * P ⊤ - Polynomial.C ((P ⊤).coeff d) * P x).natDegree ≤
      d - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hdm' : d ≤ m := by omega
  rcases eq_or_lt_of_le hdm' with rfl | hdm
  · exact sub_eq_zero.mpr (mul_comm _ _)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hx.trans_lt hdm),
      Polynomial.coeff_eq_zero_of_natDegree_lt (htop.trans_lt hdm), mul_zero, mul_zero, sub_self]

/-- The degree-`(d - 1)` coefficient of `coeff_d(P_x) P_⊤ - coeff_d(P_⊤) P_x` equals
`-relSlopeDet rk deg ⊥ x ⊥ ⊤` when `P ⊥ = 0`, `coeff_d(P_y) = rk y`, and
`coeff_{d-1}(P_y) = deg y`. -/
private lemma coeff_giesekerDiff_sub_one {rk : L → ℕ} {deg : L → K} {P : L → K[X]} {d : ℕ}
    (hP_bot : P ⊥ = 0) (hrk : ∀ y : L, (P y).coeff d = (rk y : K))
    (hsub : ∀ y : L, (P y).coeff (d - 1) = deg y) (x : L) :
    (Polynomial.C ((P x).coeff d) * P ⊤ - Polynomial.C ((P ⊤).coeff d) * P x).coeff (d - 1) =
      -relSlopeDet rk deg ⊥ x ⊥ ⊤ := by
  have hrk_bot : (rk ⊥ : K) = 0 := by simpa [hP_bot] using (hrk ⊥).symm
  have hdeg_bot : deg ⊥ = 0 := by simpa [hP_bot] using (hsub ⊥).symm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    hrk x, hrk ⊤, hsub x, hsub ⊤, relSlopeDet_def, hrk_bot, hdeg_bot]
  ring

end GiesekerDiff

section Hierarchy

variable {L K : Type*} [PartialOrder L] [BoundedOrder L]
  [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Slope stability implies Gieseker stability whenever `1 ≤ d`, `P ⊥ = 0`, every `x > ⊥` has
`(P x).natDegree ≤ d`, `(P y).coeff d = rk y`, and `(P y).coeff (d - 1) = deg y`. -/
theorem IsLatticeStable.isGiesekerStable {rk : L → ℕ} {deg : L → K} {P : L → K[X]} {d : ℕ}
    (hst : IsLatticeStable rk deg) (hd : 1 ≤ d) (hP_bot : P ⊥ = 0)
    (hdeg_le : ∀ x : L, ⊥ < x → (P x).natDegree ≤ d)
    (hrk : ∀ y : L, (P y).coeff d = (rk y : K))
    (hsub : ∀ y : L, (P y).coeff (d - 1) = deg y) :
    IsGiesekerStable P d := by
  rw [isLatticeStable_iff] at hst
  refine ⟨hst.1, fun x hx hxt ↦ ?_⟩
  rw [Polynomial.asympLT_iff_leadingCoeff_sub_pos]
  set D := Polynomial.C ((P x).coeff d) * P ⊤ - Polynomial.C ((P ⊤).coeff d) * P x
  have hD_le : D.natDegree ≤ d - 1 :=
    natDegree_giesekerDiff_le hd (hdeg_le x hx) (hdeg_le ⊤ hst.1)
  have hD_coeff : D.coeff (d - 1) = -relSlopeDet rk deg ⊥ x ⊥ ⊤ :=
    coeff_giesekerDiff_sub_one hP_bot hrk hsub x
  have hD_pos : 0 < D.coeff (d - 1) := by
    rw [hD_coeff, Left.neg_pos_iff]
    exact hst.2 x hx hxt
  have hD_nd : D.natDegree = d - 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hD_le hD_pos.ne'
  rwa [Polynomial.leadingCoeff, hD_nd]

/-- Gieseker semistability implies slope semistability whenever `1 ≤ d`, `P ⊥ = 0`, every `x > ⊥`
has `(P x).natDegree ≤ d`, `(P y).coeff d = rk y`, and `(P y).coeff (d - 1) = deg y`. -/
theorem IsGiesekerSemistable.isLatticeSemistable {rk : L → ℕ} {deg : L → K} {P : L → K[X]}
    {d : ℕ} (hss : IsGiesekerSemistable P d) (hd : 1 ≤ d) (hP_bot : P ⊥ = 0)
    (hdeg_le : ∀ x : L, ⊥ < x → (P x).natDegree ≤ d)
    (hrk : ∀ y : L, (P y).coeff d = (rk y : K))
    (hsub : ∀ y : L, (P y).coeff (d - 1) = deg y) :
    IsLatticeSemistable rk deg := by
  rw [isGiesekerSemistable_iff] at hss
  rw [isLatticeSemistable_iff]
  refine ⟨hss.1, fun x ↦ ?_⟩
  rcases eq_bot_or_bot_lt x with rfl | hx
  · simp
  set D := Polynomial.C ((P x).coeff d) * P ⊤ - Polynomial.C ((P ⊤).coeff d) * P x
  have hD_le : D.natDegree ≤ d - 1 :=
    natDegree_giesekerDiff_le hd (hdeg_le x hx) (hdeg_le ⊤ hss.1)
  have hD_coeff : D.coeff (d - 1) = -relSlopeDet rk deg ⊥ x ⊥ ⊤ :=
    coeff_giesekerDiff_sub_one hP_bot hrk hsub x
  by_contra! hpos
  have hneg : D.coeff (d - 1) < 0 := by
    rw [hD_coeff, Left.neg_neg_iff]
    exact hpos
  have hD_nd : D.natDegree = d - 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hD_le hneg.ne
  have hD_lc : D.leadingCoeff < 0 := by rwa [Polynomial.leadingCoeff, hD_nd]
  rcases hss.2 x hx with heq | hlc_pos
  · have hD_zero : D = 0 := sub_eq_zero.mpr heq.symm
    simp [hD_zero] at hD_lc
  · exact (lt_asymm hD_lc hlc_pos).elim

/-- **The Slope–Gieseker Stability Hierarchy**: for a polynomial assignment `P : L → K[X]` of exact
degree `d ≥ 1` on nonzero elements with `P ⊥ = 0`, leading coefficient `rk`, and subleading
coefficient `deg`, slope stability implies Gieseker stability, which implies Gieseker
semistability, which implies slope semistability. -/
theorem slope_gieseker_hierarchy {rk : L → ℕ} {deg : L → K} {P : L → K[X]} {d : ℕ}
    (hd : 1 ≤ d) (hP_bot : P ⊥ = 0)
    (hdeg : ∀ x : L, ⊥ < x → (P x).degree = d)
    (hrk : ∀ y : L, (P y).coeff d = (rk y : K))
    (hsub : ∀ y : L, (P y).coeff (d - 1) = deg y) :
    (IsLatticeStable rk deg → IsGiesekerStable P d) ∧
      (IsGiesekerStable P d → IsGiesekerSemistable P d) ∧
      (IsGiesekerSemistable P d → IsLatticeSemistable rk deg) := by
  have hdeg_le : ∀ x : L, ⊥ < x → (P x).natDegree ≤ d := fun x hx ↦
    (Polynomial.natDegree_le_iff_degree_le.mpr (hdeg x hx).le)
  exact ⟨fun h ↦ h.isGiesekerStable hd hP_bot hdeg_le hrk hsub,
    fun h ↦ h.isGiesekerSemistable,
    fun h ↦ h.isLatticeSemistable hd hP_bot hdeg_le hrk hsub⟩

/-- At polynomial degree `d = 1`, Gieseker stability is equivalent to slope stability because the
cross-difference polynomial `D_x` has `natDegree ≤ 0` and equals `-relSlopeDet rk deg ⊥ x ⊥ ⊤`. -/
theorem isGiesekerStable_one_iff_isLatticeStable {rk : L → ℕ} {deg : L → K} {P : L → K[X]}
    (hP_bot : P ⊥ = 0) (hdeg_le : ∀ x : L, ⊥ < x → (P x).natDegree ≤ 1)
    (hrk : ∀ y : L, (P y).coeff 1 = (rk y : K))
    (hsub : ∀ y : L, (P y).coeff 0 = deg y) :
    IsGiesekerStable P 1 ↔ IsLatticeStable rk deg := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isGiesekerStable le_rfl hP_bot hdeg_le hrk hsub⟩
  rw [isGiesekerStable_iff] at h
  rw [isLatticeStable_iff]
  refine ⟨h.1, fun x hx hxt ↦ ?_⟩
  have hlt := Polynomial.asympLT_iff_leadingCoeff_sub_pos.mp (h.2 x hx hxt)
  set D := Polynomial.C ((P x).coeff 1) * P ⊤ - Polynomial.C ((P ⊤).coeff 1) * P x
  have hD_le : D.natDegree ≤ 0 := natDegree_giesekerDiff_le le_rfl (hdeg_le x hx) (hdeg_le ⊤ h.1)
  have hD_nd : D.natDegree = 0 := Nat.eq_zero_of_le_zero hD_le
  have hD_coeff : D.coeff 0 = -relSlopeDet rk deg ⊥ x ⊥ ⊤ :=
    coeff_giesekerDiff_sub_one (d := 1) hP_bot hrk hsub x
  rw [Polynomial.leadingCoeff, hD_nd, hD_coeff, Left.neg_pos_iff] at hlt
  exact hlt

/-- At polynomial degree `d = 1`, Gieseker semistability is equivalent to slope semistability. -/
theorem isGiesekerSemistable_one_iff_isLatticeSemistable {rk : L → ℕ} {deg : L → K} {P : L → K[X]}
    (hP_bot : P ⊥ = 0) (hdeg_le : ∀ x : L, ⊥ < x → (P x).natDegree ≤ 1)
    (hrk : ∀ y : L, (P y).coeff 1 = (rk y : K))
    (hsub : ∀ y : L, (P y).coeff 0 = deg y) :
    IsGiesekerSemistable P 1 ↔ IsLatticeSemistable rk deg := by
  refine ⟨fun h ↦ h.isLatticeSemistable le_rfl hP_bot hdeg_le hrk hsub, fun h ↦ ?_⟩
  rw [isLatticeSemistable_iff] at h
  rw [isGiesekerSemistable_iff]
  refine ⟨h.1, fun x hx ↦ ?_⟩
  set D := Polynomial.C ((P x).coeff 1) * P ⊤ - Polynomial.C ((P ⊤).coeff 1) * P x
  have hD_le : D.natDegree ≤ 0 := natDegree_giesekerDiff_le le_rfl (hdeg_le x hx) (hdeg_le ⊤ h.1)
  have hD_eq : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hD_le
  have hD_coeff : D.coeff 0 = -relSlopeDet rk deg ⊥ x ⊥ ⊤ :=
    coeff_giesekerDiff_sub_one (d := 1) hP_bot hrk hsub x
  have hnonneg : 0 ≤ D.coeff 0 := by
    rw [hD_coeff, Left.nonneg_neg_iff]
    exact h.2 x
  rw [Polynomial.asympLE_iff]
  change _ = _ ∨ 0 < D.leadingCoeff
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hD0 : D = 0 := by rw [hD_eq, ← hzero, map_zero]
    exact Or.inl (sub_eq_zero.mp hD0).symm
  · refine Or.inr ?_
    rwa [hD_eq, Polynomial.leadingCoeff_C]

end Hierarchy

/-! ### Section 4: Strict-Separation Diamond Witnesses on `Finset (Fin 2)` -/

section DiamondWitnesses

private instance instIsModularRankFinsetCard {α : Type*} [DecidableEq α] [Fintype α] :
    IsModularRank (fun s : Finset α ↦ s.card) where
  rk_bot := Finset.card_empty
  strictMono _ _ h := Finset.card_lt_card h
  rk_sup_add_rk_inf s t := Finset.card_union_add_card_inter s t

private instance instIsModularDegreeZero {L G : Type*} [Lattice L] [BoundedOrder L]
    [AddCommMonoid G] : IsModularDegree (fun _ : L ↦ (0 : G)) where
  deg_bot := rfl
  deg_sup_add_deg_inf _ _ := rfl

/-- Polynomial assignment on the four-element diamond lattice `Finset (Fin 2)` that is Gieseker
stable at degree `d ≥ 2` (`P_⊤ = 2 X^d`, `P_{0} = P_{1} = X^d - 1`) while having zero slope
everywhere (hence not slope-stable). -/
noncomputable def diamondGiesekerStablePoly (d : ℕ) (s : Finset (Fin 2)) : ℤ[X] :=
  if s.card = 0 then 0
  else if s.card = 2 then Polynomial.C 2 * Polynomial.X ^ d
  else Polynomial.X ^ d - Polynomial.C 1

/-- Polynomial assignment on the four-element diamond lattice `Finset (Fin 2)` that is
slope-semistable (`deg = 0`) while failing Gieseker semistability at degree `d ≥ 2`
(`P_⊤ = 2 X^d`, `P_{0} = X^d + 1`, `P_{1} = X^d - 1`). -/
noncomputable def diamondSlopeSemistablePoly (d : ℕ) (s : Finset (Fin 2)) : ℤ[X] :=
  if s.card = 0 then 0
  else if s.card = 2 then Polynomial.C 2 * Polynomial.X ^ d
  else if (0 : Fin 2) ∈ s then Polynomial.X ^ d + Polynomial.C 1
  else Polynomial.X ^ d - Polynomial.C 1

private lemma finset_fin_two_card_le (s : Finset (Fin 2)) : s.card ≤ 2 := by
  simpa using s.card_le_univ

private lemma degree_X_pow_add_C_int {d : ℕ} (hd : 2 ≤ d) (c : ℤ) :
    (Polynomial.X ^ d + Polynomial.C c : ℤ[X]).degree = d := by
  have hd_pos : 0 < d := by omega
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow d
  · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hd_pos

private lemma degree_C_two_mul_X_pow_int (d : ℕ) :
    (Polynomial.C 2 * Polynomial.X ^ d : ℤ[X]).degree = d := by
  rw [Polynomial.degree_C_mul (by norm_num), Polynomial.degree_X_pow]

/-- Strict separation of the first outer implication (`IsGiesekerStable` does not imply
`IsLatticeStable`): on the four-element modular diamond lattice `Finset (Fin 2)` of top rank `2`,
`Order.diamondGiesekerStablePoly d` (`d ≥ 2`) satisfies all hypotheses of the Slope–Gieseker
hierarchy and is Gieseker stable, yet `(Finset.card, 0)` is not slope-stable. -/
theorem exists_finset_fin_two_isGiesekerStable_not_isLatticeStable {d : ℕ} (hd : 2 ≤ d) :
    let rk : Finset (Fin 2) → ℕ := Finset.card
    let deg : Finset (Fin 2) → ℤ := fun _ ↦ 0
    let P := diamondGiesekerStablePoly d
    Nontrivial (Finset (Fin 2)) ∧ IsModularRank rk ∧ IsModularDegree deg ∧ rk ⊤ = 2 ∧
      P ⊥ = 0 ∧ (∀ s : Finset (Fin 2), ⊥ < s → (P s).degree = d) ∧
      (∀ s : Finset (Fin 2), ⊥ < s → 0 < rk s) ∧
      (∀ s : Finset (Fin 2), (P s).coeff d = (rk s : ℤ)) ∧
      (∀ s : Finset (Fin 2), (P s).coeff (d - 1) = deg s) ∧
      IsGiesekerStable P d ∧ ¬ IsLatticeStable rk deg := by
  intro rk deg P
  have hbt : (⊥ : Finset (Fin 2)) < ⊤ := by decide
  have hrk_top : rk ⊤ = 2 := by decide
  have hd1 : d - 1 ≠ d := by omega
  have hd0 : d ≠ 0 := by omega
  have hd1_ne0 : d - 1 ≠ 0 := by omega
  have hP_bot : P ⊥ = 0 := by simp [P, diamondGiesekerStablePoly]
  have hP_top : P ⊤ = Polynomial.C 2 * Polynomial.X ^ d := by
    simp [P, diamondGiesekerStablePoly]
  have hdeg : ∀ s : Finset (Fin 2), ⊥ < s → (P s).degree = d := by
    intro s hs
    have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs.ne')
    have hle := finset_fin_two_card_le s
    obtain hc1 | hc2 : s.card = 1 ∨ s.card = 2 := by omega
    · have : P s = Polynomial.X ^ d + Polynomial.C (-1) := by
        simp [P, diamondGiesekerStablePoly, hc1, sub_eq_add_neg]
      rw [this]
      exact degree_X_pow_add_C_int hd (-1)
    · have : P s = Polynomial.C 2 * Polynomial.X ^ d := by
        simp [P, diamondGiesekerStablePoly, hc2]
      rw [this]
      exact degree_C_two_mul_X_pow_int d
  have hrk_coeff : ∀ s : Finset (Fin 2), (P s).coeff d = (rk s : ℤ) := by
    intro s
    have hle := finset_fin_two_card_le s
    obtain hc0 | hc1 | hc2 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    · simp [P, rk, diamondGiesekerStablePoly, hc0]
    · simp [P, rk, diamondGiesekerStablePoly, hc1, Polynomial.coeff_one, hd0]
    · simp [P, rk, diamondGiesekerStablePoly, hc2]
  have hsub_coeff : ∀ s : Finset (Fin 2), (P s).coeff (d - 1) = deg s := by
    intro s
    have hle := finset_fin_two_card_le s
    obtain hc0 | hc1 | hc2 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    · simp [P, deg, diamondGiesekerStablePoly, hc0]
    · simp [P, deg, diamondGiesekerStablePoly, hc1, Polynomial.coeff_one, hd1, hd1_ne0]
    · simp [P, deg, diamondGiesekerStablePoly, hc2, hd1]
  refine ⟨⟨⟨⊥, ⊤, hbt.ne⟩⟩, instIsModularRankFinsetCard, instIsModularDegreeZero, hrk_top,
    hP_bot, hdeg, fun s hs ↦ IsModularRank.rk_pos_iff.mpr hs, hrk_coeff, hsub_coeff, ?_, ?_⟩
  · rw [isGiesekerStable_iff]
    refine ⟨hbt, fun s hs hst ↦ ?_⟩
    have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs.ne')
    have hlt_top : s.card < 2 := by simpa [hrk_top] using Finset.card_lt_card hst
    have hc1 : s.card = 1 := by omega
    have hPs : P s = Polynomial.X ^ d - Polynomial.C 1 := by
      simp [P, diamondGiesekerStablePoly, hc1]
    rw [Polynomial.asympLT_iff_leadingCoeff_sub_pos, hrk_coeff ⊤, hrk_coeff s,
      show (rk ⊤ : ℤ) = 2 by rw [hrk_top]; rfl, show (rk s : ℤ) = 1 by simp [rk, hc1],
      hP_top, hPs]
    have hdiff : Polynomial.C (1 : ℤ) * (Polynomial.C 2 * Polynomial.X ^ d) -
        Polynomial.C (2 : ℤ) * (Polynomial.X ^ d - Polynomial.C 1) = Polynomial.C 2 := by
      simp only [map_one, one_mul, mul_sub, mul_one]
      abel
    rw [hdiff, Polynomial.leadingCoeff_C]
    omega
  · rw [isLatticeStable_iff]
    rintro ⟨_, hst⟩
    have h0_bot : (⊥ : Finset (Fin 2)) < {0} := by decide
    have h0_top : ({0} : Finset (Fin 2)) < ⊤ := by decide
    have := hst {0} h0_bot h0_top
    simp [relSlopeDet_def, deg] at this

/-- Strict separation of the second outer implication (`IsLatticeSemistable` does not imply
`IsGiesekerSemistable`): on the four-element modular diamond lattice `Finset (Fin 2)` of top rank
`2`, `(Finset.card, 0)` is slope-semistable while `Order.diamondSlopeSemistablePoly d` (`d ≥ 2`) is
not Gieseker semistable. -/
theorem exists_finset_fin_two_isLatticeSemistable_not_isGiesekerSemistable {d : ℕ} (hd : 2 ≤ d) :
    let rk : Finset (Fin 2) → ℕ := Finset.card
    let deg : Finset (Fin 2) → ℤ := fun _ ↦ 0
    let P := diamondSlopeSemistablePoly d
    Nontrivial (Finset (Fin 2)) ∧ IsModularRank rk ∧ IsModularDegree deg ∧ rk ⊤ = 2 ∧
      P ⊥ = 0 ∧ (∀ s : Finset (Fin 2), ⊥ < s → (P s).degree = d) ∧
      (∀ s : Finset (Fin 2), ⊥ < s → 0 < rk s) ∧
      (∀ s : Finset (Fin 2), (P s).coeff d = (rk s : ℤ)) ∧
      (∀ s : Finset (Fin 2), (P s).coeff (d - 1) = deg s) ∧
      IsLatticeSemistable rk deg ∧ ¬ IsGiesekerSemistable P d := by
  intro rk deg P
  have hbt : (⊥ : Finset (Fin 2)) < ⊤ := by decide
  have hrk_top : rk ⊤ = 2 := by decide
  have hd1 : d - 1 ≠ d := by omega
  have hd0 : d ≠ 0 := by omega
  have hd1_ne0 : d - 1 ≠ 0 := by omega
  have hP_bot : P ⊥ = 0 := by simp [P, diamondSlopeSemistablePoly]
  have hP_top : P ⊤ = Polynomial.C 2 * Polynomial.X ^ d := by
    simp [P, diamondSlopeSemistablePoly]
  have hdeg : ∀ s : Finset (Fin 2), ⊥ < s → (P s).degree = d := by
    intro s hs
    have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs.ne')
    have hle := finset_fin_two_card_le s
    obtain hc1 | hc2 : s.card = 1 ∨ s.card = 2 := by omega
    · by_cases h0 : (0 : Fin 2) ∈ s
      · have : P s = Polynomial.X ^ d + Polynomial.C 1 := by
          simp [P, diamondSlopeSemistablePoly, hc1, h0]
        rw [this]
        exact degree_X_pow_add_C_int hd 1
      · have : P s = Polynomial.X ^ d + Polynomial.C (-1) := by
          simp [P, diamondSlopeSemistablePoly, hc1, h0, sub_eq_add_neg]
        rw [this]
        exact degree_X_pow_add_C_int hd (-1)
    · have : P s = Polynomial.C 2 * Polynomial.X ^ d := by
        simp [P, diamondSlopeSemistablePoly, hc2]
      rw [this]
      exact degree_C_two_mul_X_pow_int d
  have hrk_coeff : ∀ s : Finset (Fin 2), (P s).coeff d = (rk s : ℤ) := by
    intro s
    have hle := finset_fin_two_card_le s
    obtain hc0 | hc1 | hc2 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    · simp [P, rk, diamondSlopeSemistablePoly, hc0]
    · by_cases h0 : (0 : Fin 2) ∈ s <;>
        simp [P, rk, diamondSlopeSemistablePoly, hc1, h0, Polynomial.coeff_one, hd0]
    · simp [P, rk, diamondSlopeSemistablePoly, hc2]
  have hsub_coeff : ∀ s : Finset (Fin 2), (P s).coeff (d - 1) = deg s := by
    intro s
    have hle := finset_fin_two_card_le s
    obtain hc0 | hc1 | hc2 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    · simp [P, deg, diamondSlopeSemistablePoly, hc0]
    · by_cases h0 : (0 : Fin 2) ∈ s <;>
        simp [P, deg, diamondSlopeSemistablePoly, hc1, h0, Polynomial.coeff_one, hd1, hd1_ne0]
    · simp [P, deg, diamondSlopeSemistablePoly, hc2, hd1]
  refine ⟨⟨⟨⊥, ⊤, hbt.ne⟩⟩, instIsModularRankFinsetCard, instIsModularDegreeZero, hrk_top,
    hP_bot, hdeg, fun s hs ↦ IsModularRank.rk_pos_iff.mpr hs, hrk_coeff, hsub_coeff,
    ⟨hbt, fun _ ↦ by simp [relSlopeDet_def, deg]⟩, ?_⟩
  rw [isGiesekerSemistable_iff]
  rintro ⟨_, hss⟩
  have h0_bot : (⊥ : Finset (Fin 2)) < {0} := by decide
  have h0_le := hss {0} h0_bot
  have hc1 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hP0 : P {0} = Polynomial.X ^ d + Polynomial.C 1 := by
    simp [P, diamondSlopeSemistablePoly, hc1]
  rw [hrk_coeff ⊤, hrk_coeff {0}, show (rk ⊤ : ℤ) = 2 by rw [hrk_top]; rfl,
    show (rk {0} : ℤ) = 1 by simp [rk, hc1], hP_top, hP0, Polynomial.asympLE_iff] at h0_le
  have hdiff : Polynomial.C (1 : ℤ) * (Polynomial.C 2 * Polynomial.X ^ d) -
      Polynomial.C (2 : ℤ) * (Polynomial.X ^ d + Polynomial.C 1) = Polynomial.C (-2) := by
    have hc2 : Polynomial.C (-2 : ℤ) = -Polynomial.C (2 : ℤ) := map_neg Polynomial.C 2
    rw [hc2]
    simp only [map_one, one_mul, mul_add, mul_one]
    abel
  rcases h0_le with heq | hpos
  · have hzero : Polynomial.C (-2 : ℤ) = 0 := hdiff.symm.trans (sub_eq_zero.mpr heq.symm)
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hzero
    simp at this
  · rw [hdiff, Polynomial.leadingCoeff_C] at hpos
    omega

/-- Authentic `[Nontrivial]` positive and negative witnesses on `ℤ[X]` and `Finset (Fin 2)` for
`Polynomial.AsympLE`, `Polynomial.AsympLT`, `Order.IsGiesekerStable`, and
`Order.IsGiesekerSemistable`. -/
theorem exists_finset_fin_two_gieseker_witnesses :
    Nontrivial ℤ[X] ∧ Nontrivial (Finset (Fin 2)) ∧
      (∃ P Q : ℤ[X], P.AsympLT Q) ∧
      (∃ P Q : ℤ[X], ¬ P.AsympLE Q) ∧
      (∃ P : Finset (Fin 2) → ℤ[X], IsGiesekerStable P 2) ∧
      (∃ P : Finset (Fin 2) → ℤ[X], IsGiesekerSemistable P 2 ∧ ¬ IsGiesekerStable P 2) ∧
      (∃ P : Finset (Fin 2) → ℤ[X], ¬ IsGiesekerSemistable P 2) := by
  have h1 := exists_finset_fin_two_isGiesekerStable_not_isLatticeStable (d := 2) (by omega)
  have h2 := exists_finset_fin_two_isLatticeSemistable_not_isGiesekerSemistable (d := 2) (by omega)
  refine ⟨inferInstance, h1.1,
    ⟨0, 1, by simp [Polynomial.asympLT_iff]⟩,
    ⟨1, 0, by simp [Polynomial.asympLE_iff]⟩,
    ⟨diamondGiesekerStablePoly 2, h1.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨fun s ↦ Polynomial.C (s.card : ℤ) * Polynomial.X ^ 2, ?_, ?_⟩,
    ⟨diamondSlopeSemistablePoly 2, h2.2.2.2.2.2.2.2.2.2.2⟩⟩
  · refine ⟨by decide, fun s _ ↦ ?_⟩
    have heq : Polynomial.C ((Polynomial.C ((⊤ : Finset (Fin 2)).card : ℤ) *
          Polynomial.X ^ 2 : ℤ[X]).coeff 2) * (Polynomial.C (s.card : ℤ) * Polynomial.X ^ 2) =
        Polynomial.C ((Polynomial.C (s.card : ℤ) * Polynomial.X ^ 2 : ℤ[X]).coeff 2) *
          (Polynomial.C ((⊤ : Finset (Fin 2)).card : ℤ) * Polynomial.X ^ 2) := by
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      ring
    exact heq ▸ .refl _
  · rw [isGiesekerStable_iff]
    rintro ⟨_, hst⟩
    have h0 := hst {0} (by decide) (by decide)
    have heq : Polynomial.C ((Polynomial.C ((⊤ : Finset (Fin 2)).card : ℤ) *
          Polynomial.X ^ 2 : ℤ[X]).coeff 2) * (Polynomial.C (({0} : Finset (Fin 2)).card : ℤ) *
          Polynomial.X ^ 2) =
        Polynomial.C ((Polynomial.C (({0} : Finset (Fin 2)).card : ℤ) *
          Polynomial.X ^ 2 : ℤ[X]).coeff 2) *
          (Polynomial.C ((⊤ : Finset (Fin 2)).card : ℤ) * Polynomial.X ^ 2) := by
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      ring
    exact (heq ▸ h0).irrefl

end DiamondWitnesses

end Order
