module

public import PaperLib.Order.WellQuasiOrder.MaximalOrderType

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.Lex
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Maximal Order Types under Disjoint Sums and Cartesian Products

This module builds on `PaperLib.Order.WellQuasiOrder.MaximalOrderType` to establish the
algebraic calculus of maximal order types for well-quasi-ordered partially ordered sets under
standard Lean axioms:

1. **Disjoint sums and finite indexed sums**: the De Jongh–Parikh disjoint sum theorem
   `Order.maximalOrderType_sum` ($o(X \oplus Y) = o(X) \# o(Y)$) and its finite indexed
   specialization `Order.maximalOrderType_sigma_fin`.
2. **Cartesian products and finite indexed products**: the De Jongh–Parikh Cartesian product
   theorem `Order.maximalOrderType_prod` ($o(X \times Y) = o(X) \otimes o(Y)$) and its finite
   indexed specialization `Order.maximalOrderType_pi_fin`.

## Main declarations

- `Order.maximalOrderType_sum`, `Order.maximalOrderType_sigma_fin`,
  `Order.maximalOrderType_prod`, `Order.maximalOrderType_pi_fin`.
-/

@[expose] public section

open Function Set
open scoped Cardinal Ordinal

universe u

namespace Order

section SumAndProd

private def withLinearOrder (X : Type u) (_L : LinearOrder X) : Type u := X

@[instance_reducible]
private instance instLinearOrderWithLinearOrder (X : Type u) (L : LinearOrder X) :
    LinearOrder (withLinearOrder X L) := L

private def withLinearOrderEquiv (X : Type u) (L : LinearOrder X) :
    withLinearOrder X L ≃ X := Equiv.refl X

/-- **De Jongh–Parikh Disjoint Sum Theorem**: for any well-quasi-ordered partially ordered sets `X`
and `Y`, the maximal order type of the disjoint sum `X ⊕ Y` equals the Hessenberg natural sum
`nadd (maximalOrderType X) (maximalOrderType Y)`. -/
@[simp]
theorem maximalOrderType_sum (X Y : Type u) [PartialOrder X] [PartialOrder Y]
    [WellQuasiOrderedLE X] [WellQuasiOrderedLE Y] :
    maximalOrderType (X ⊕ Y) = Ordinal.nadd (maximalOrderType X) (maximalOrderType Y) := by
  have hle : ∀ (A B : Type u) [PartialOrder A] [PartialOrder B]
      [WellQuasiOrderedLE A] [WellQuasiOrderedLE B],
      maximalOrderType (A ⊕ B) ≤ Ordinal.nadd (maximalOrderType A) (maximalOrderType B) := by
    intro A B _ _ _ _
    let iso : A ⊕ B ≃o (range Sum.inl ∪ range Sum.inr : Set (A ⊕ B)) :=
      { toFun := fun z ↦
          ⟨z, Sum.casesOn z (fun a ↦ Or.inl ⟨a, rfl⟩) (fun b ↦ Or.inr ⟨b, rfl⟩)⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    let isoA : A ≃o (range (Sum.inl : A → A ⊕ B)) :=
      { toFun := fun a ↦ ⟨Sum.inl a, mem_range.mpr ⟨a, rfl⟩⟩
        invFun := fun z ↦ (mem_range.mp z.2).choose
        left_inv := fun a ↦ Sum.inl.inj (mem_range.mp ⟨a, rfl⟩).choose_spec
        right_inv := fun z ↦ Subtype.ext (mem_range.mp z.2).choose_spec
        map_rel_iff' := Sum.inl_le_inl_iff }
    let isoB : B ≃o (range (Sum.inr : B → A ⊕ B)) :=
      { toFun := fun b ↦ ⟨Sum.inr b, mem_range.mpr ⟨b, rfl⟩⟩
        invFun := fun z ↦ (mem_range.mp z.2).choose
        left_inv := fun b ↦ Sum.inr.inj (mem_range.mp ⟨b, rfl⟩).choose_spec
        right_inv := fun z ↦ Subtype.ext (mem_range.mp z.2).choose_spec
        map_rel_iff' := Sum.inr_le_inr_iff }
    rw [maximalOrderType_congr iso, maximalOrderType_congr isoA, maximalOrderType_congr isoB]
    exact maximalOrderType_union_le_nadd _ _
  refine le_antisymm (hle X Y) ?_
  suffices ∀ (γ : Ordinal.{u}) (A B : Type u) [PartialOrder A] [PartialOrder B]
      [WellQuasiOrderedLE A] [WellQuasiOrderedLE B],
      Ordinal.nadd (maximalOrderType A) (maximalOrderType B) = γ →
        γ ≤ maximalOrderType (A ⊕ B) from this _ X Y rfl
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro A B _ _ _ _ hγ
    refine not_lt.mp fun hlt ↦ ?_
    have hlt' : maximalOrderType (A ⊕ B) <
        Ordinal.nadd (maximalOrderType A) (maximalOrderType B) := hγ ▸ hlt
    have hleft : ∀ {P Q : Type u} [PartialOrder P] [PartialOrder Q]
        [WellQuasiOrderedLE P] [WellQuasiOrderedLE Q] {α' : Ordinal.{u}},
        Ordinal.nadd (maximalOrderType P) (maximalOrderType Q) = γ →
        α' < maximalOrderType P →
        Ordinal.nadd α' (maximalOrderType Q) < maximalOrderType (P ⊕ Q) := by
      intro P Q _ _ _ _ α' hPQ hα'
      rw [maximalOrderType_eq_iSup_compl_Ici P, Ordinal.lt_iSup_iff] at hα'
      obtain ⟨p, hp⟩ := hα'
      have hp_le : α' ≤ maximalOrderType {p' : P // ¬ p ≤ p'} := Order.le_of_lt_add_one hp
      have hp_lt : Ordinal.nadd (maximalOrderType {p' : P // ¬ p ≤ p'}) (maximalOrderType Q) < γ :=
        hPQ ▸ Ordinal.nadd_lt_nadd_of_lt_of_le (maximalOrderType_compl_Ici_lt p) le_rfl
      let isoRes : {z : P ⊕ Q // ¬ Sum.inl p ≤ z} ≃o {p' : P // ¬ p ≤ p'} ⊕ Q :=
        { toFun := fun z ↦ match hz : z.1 with
            | Sum.inl p' => Sum.inl ⟨p', fun hle ↦ z.2 (hz ▸ Sum.inl_le_inl_iff.mpr hle)⟩
            | Sum.inr q => Sum.inr q
          invFun := fun w ↦ match w with
            | Sum.inl p' => ⟨Sum.inl p'.1, fun hle ↦ p'.2 (Sum.inl_le_inl_iff.mp hle)⟩
            | Sum.inr q => ⟨Sum.inr q, fun hle ↦ Sum.not_inl_le_inr hle⟩
          left_inv := fun ⟨z, hz⟩ ↦ by cases z <;> rfl
          right_inv := fun w ↦ by cases w <;> rfl
          map_rel_iff' := fun {z₁ z₂} ↦ by
            rcases z₁ with ⟨p₁ | q₁, h₁⟩ <;> rcases z₂ with ⟨p₂ | q₂, h₂⟩ <;>
              simp [Sum.inl_le_inl_iff, Sum.inr_le_inr_iff,
                Sum.not_inl_le_inr, Sum.not_inr_le_inl] }
      calc Ordinal.nadd α' (maximalOrderType Q)
          ≤ Ordinal.nadd (maximalOrderType {p' : P // ¬ p ≤ p'}) (maximalOrderType Q) :=
            Ordinal.nadd_le_nadd hp_le le_rfl
        _ ≤ maximalOrderType ({p' : P // ¬ p ≤ p'} ⊕ Q) := ih _ hp_lt _ Q rfl
        _ = maximalOrderType {z : P ⊕ Q // ¬ Sum.inl p ≤ z} :=
            (maximalOrderType_congr isoRes).symm
        _ < maximalOrderType (P ⊕ Q) := maximalOrderType_compl_Ici_lt (Sum.inl p)
    rcases Ordinal.lt_nadd_iff_exists hlt' with ⟨α', hα', hle_α'⟩ | ⟨β', hβ', hle_β'⟩
    · exact (hle_α'.trans_lt (hleft hγ hα')).false
    · let commIso : A ⊕ B ≃o B ⊕ A :=
        { toEquiv := Equiv.sumComm A B
          map_rel_iff' := fun {z₁ z₂} ↦ by
            cases z₁ <;> cases z₂ <;>
              simp [Sum.inl_le_inl_iff, Sum.inr_le_inr_iff,
                Sum.not_inl_le_inr, Sum.not_inr_le_inl] }
      have hBA : Ordinal.nadd (maximalOrderType B) (maximalOrderType A) = γ :=
        (Ordinal.nadd_comm _ _).trans hγ
      have hlt_BA := hleft hBA hβ'
      rw [Ordinal.nadd_comm β', ← maximalOrderType_congr commIso] at hlt_BA
      exact (hle_β'.trans_lt hlt_BA).false

/-- Finite indexed disjoint union formula for `Order.maximalOrderType` over `Fin n`. -/
theorem maximalOrderType_sigma_fin {n : ℕ} (X : Fin n → Type u)
    [∀ i, PartialOrder (X i)] [∀ i, WellQuasiOrderedLE (X i)] :
    maximalOrderType (Σ i : Fin n, X i) =
      Ordinal.naddList (List.ofFn fun i : Fin n ↦ maximalOrderType (X i)) := by
  induction n with
  | zero =>
    have : IsEmpty (Σ i : Fin 0, X i) := ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i⟩
    simp
  | succ n ih =>
    let toF (z : Σ i : Fin (n + 1), X i) : X 0 ⊕ (Σ i : Fin n, X i.succ) :=
      Fin.cases (motive := fun i ↦ X i → X 0 ⊕ (Σ j : Fin n, X j.succ))
        Sum.inl (fun j x' ↦ Sum.inr ⟨j, x'⟩) z.1 z.2
    let invF (w : X 0 ⊕ (Σ i : Fin n, X i.succ)) : Σ i : Fin (n + 1), X i :=
      w.elim (fun x ↦ ⟨0, x⟩) (fun p ↦ ⟨p.1.succ, p.2⟩)
    let iso : (Σ i : Fin (n + 1), X i) ≃o X 0 ⊕ (Σ i : Fin n, X i.succ) :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨i, x⟩ ↦ by
          refine Fin.cases (motive := fun i ↦ ∀ x : X i, invF (toF ⟨i, x⟩) = ⟨i, x⟩)
            (fun _ ↦ rfl) (fun _ _ ↦ rfl) i x
        right_inv := fun w ↦ by
          rcases w with x | ⟨j, x⟩
          · rfl
          · change toF ⟨j.succ, x⟩ = Sum.inr ⟨j, x⟩
            simp [toF]
        map_rel_iff' := fun {a b} ↦ by
          rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
          let S := Σ k : Fin (n + 1), X k
          let W := X 0 ⊕ (Σ k : Fin n, X k.succ)
          refine Fin.cases (motive := fun i ↦ ∀ x : X i,
              toF ⟨i, x⟩ ≤ toF ⟨j, y⟩ ↔ (Sigma.mk i x : S) ≤ Sigma.mk j y)
            (fun x' ↦ Fin.cases (motive := fun j ↦ ∀ y : X j,
                toF ⟨0, x'⟩ ≤ toF ⟨j, y⟩ ↔ (Sigma.mk 0 x' : S) ≤ Sigma.mk j y)
              (fun y' ↦ by
                change (Sum.inl x' : W) ≤ Sum.inl y' ↔ (Sigma.mk 0 x' : S) ≤ Sigma.mk 0 y'
                rw [Sum.inl_le_inl_iff, Sigma.mk_le_mk_iff])
              (fun j' y' ↦ by
                change (Sum.inl x' : W) ≤ Sum.inr (Sigma.mk j' y') ↔
                  (Sigma.mk 0 x' : S) ≤ Sigma.mk j'.succ y'
                refine iff_of_false Sum.not_inl_le_inr fun h ↦ ?_
                rcases Sigma.le_def.mp h with ⟨hij, _⟩
                exact Fin.succ_ne_zero j' hij.symm) j y)
            (fun i' x' ↦ Fin.cases (motive := fun j ↦ ∀ y : X j,
                toF ⟨i'.succ, x'⟩ ≤ toF ⟨j, y⟩ ↔ (Sigma.mk i'.succ x' : S) ≤ Sigma.mk j y)
              (fun y' ↦ by
                change (Sum.inr (Sigma.mk i' x') : W) ≤ Sum.inl y' ↔
                  (Sigma.mk i'.succ x' : S) ≤ Sigma.mk 0 y'
                refine iff_of_false Sum.not_inr_le_inl fun h ↦ ?_
                rcases Sigma.le_def.mp h with ⟨hij, _⟩
                exact Fin.succ_ne_zero i' hij)
              (fun j' y' ↦ by
                change (Sum.inr (Sigma.mk i' x') : W) ≤ Sum.inr (Sigma.mk j' y') ↔
                  (Sigma.mk i'.succ x' : S) ≤ Sigma.mk j'.succ y'
                rw [Sum.inr_le_inr_iff]
                refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
                · have h' := Sigma.le_def.mp h
                  dsimp only at h'
                  rcases h' with ⟨rfl, hxy⟩
                  exact Sigma.mk_le_mk_iff.mpr hxy
                · have h' := Sigma.le_def.mp h
                  dsimp only at h'
                  rcases h' with ⟨hij, hxy⟩
                  have hij' : i' = j' := Fin.succ_inj.mp hij
                  subst hij'
                  exact Sigma.mk_le_mk_iff.mpr hxy) j y) i x }
    rw [maximalOrderType_congr iso, maximalOrderType_sum, ih (fun i ↦ X i.succ),
      List.ofFn_succ, Ordinal.naddList_cons]

private lemma maximalOrderType_prod_le_nmul (X Y : Type u) [PartialOrder X] [PartialOrder Y]
    [WellQuasiOrderedLE X] [WellQuasiOrderedLE Y] :
    maximalOrderType (X × Y) ≤ Ordinal.nmul (maximalOrderType X) (maximalOrderType Y) := by
  suffices ∀ (γ : Ordinal.{u}) (A B : Type u) [PartialOrder A] [PartialOrder B]
      [WellQuasiOrderedLE A] [WellQuasiOrderedLE B],
      Ordinal.nadd (maximalOrderType A) (maximalOrderType B) = γ →
        maximalOrderType (A × B) ≤ Ordinal.nmul (maximalOrderType A) (maximalOrderType B) from
    this _ X Y rfl
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro A B _ _ _ _ hγ
    by_cases hA0 : maximalOrderType A = 0
    · have : IsEmpty A := maximalOrderType_eq_zero_iff.mp hA0
      simp
    · by_cases hB0 : maximalOrderType B = 0
      · have : IsEmpty B := maximalOrderType_eq_zero_iff.mp hB0
        simp
      · have hApos : 0 < maximalOrderType A := pos_iff_ne_zero.mpr hA0
        have hBpos : 0 < maximalOrderType B := pos_iff_ne_zero.mpr hB0
        have hsplit_left : ∀ (P Q : Type u) [PartialOrder P] [PartialOrder Q]
            [WellQuasiOrderedLE P] [WellQuasiOrderedLE Q],
            0 < maximalOrderType P → ¬ Ordinal.IsPrincipal (· + ·) (maximalOrderType P) →
            Ordinal.nadd (maximalOrderType P) (maximalOrderType Q) = γ →
            maximalOrderType (P × Q) ≤
              Ordinal.nmul (maximalOrderType P) (maximalOrderType Q) := by
          intro P Q _ _ _ _ hPpos hPnp hPQ
          obtain ⟨Lset, hL_low, hL_eq, hLc_eq, hP_nadd⟩ :=
            exists_isLowerSet_maximalOrderType_split P hPpos
          let d := Ordinal.log ω (maximalOrderType P)
          let δ := maximalOrderType P - ω ^ d
          have hd_lt : ω ^ d < maximalOrderType P :=
            lt_of_le_of_ne (Ordinal.opow_log_le_self ω hPpos.ne') fun hEq ↦
              hPnp (hEq ▸ Ordinal.isPrincipal_add_omega0_opow d)
          have hδ_lt : δ < maximalOrderType P := Ordinal.sub_omega0_opow_log_lt hPpos.ne'
          let S₁ : Set (P × Q) := {z | z.1 ∈ Lset}
          let S₂ : Set (P × Q) := {z | z.1 ∉ Lset}
          let isoPQ : P × Q ≃o (S₁ ∪ S₂ : Set (P × Q)) :=
            { toFun := fun z ↦ ⟨z, em (z.1 ∈ Lset)⟩
              invFun := Subtype.val
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ Subtype.ext rfl
              map_rel_iff' := Iff.rfl }
          let iso₁ : S₁ ≃o Lset × Q :=
            { toFun := fun z ↦ (⟨z.1.1, z.2⟩, z.1.2)
              invFun := fun w ↦ ⟨(w.1.1, w.2), w.1.2⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) rfl
              map_rel_iff' := Iff.rfl }
          let iso₂ : S₂ ≃o {x : P // x ∉ Lset} × Q :=
            { toFun := fun z ↦ (⟨z.1.1, z.2⟩, z.1.2)
              invFun := fun w ↦ ⟨(w.1.1, w.2), w.1.2⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) rfl
              map_rel_iff' := Iff.rfl }
          have hlt₁ : Ordinal.nadd (maximalOrderType Lset) (maximalOrderType Q) < γ :=
            hPQ ▸ Ordinal.nadd_lt_nadd_of_lt_of_le (hL_eq.trans_lt hd_lt) le_rfl
          have hlt₂ : Ordinal.nadd (maximalOrderType {x : P // x ∉ Lset})
              (maximalOrderType Q) < γ :=
            hPQ ▸ Ordinal.nadd_lt_nadd_of_lt_of_le (hLc_eq.trans_lt hδ_lt) le_rfl
          calc maximalOrderType (P × Q)
              = maximalOrderType (S₁ ∪ S₂ : Set (P × Q)) := maximalOrderType_congr isoPQ
            _ ≤ Ordinal.nadd (maximalOrderType S₁) (maximalOrderType S₂) :=
                maximalOrderType_union_le_nadd S₁ S₂
            _ = Ordinal.nadd (maximalOrderType (Lset × Q))
                  (maximalOrderType ({x : P // x ∉ Lset} × Q)) := by
                rw [maximalOrderType_congr iso₁, maximalOrderType_congr iso₂]
            _ ≤ Ordinal.nadd (Ordinal.nmul (maximalOrderType Lset) (maximalOrderType Q))
                  (Ordinal.nmul (maximalOrderType {x : P // x ∉ Lset}) (maximalOrderType Q)) :=
                Ordinal.nadd_le_nadd (ih _ hlt₁ _ _ rfl) (ih _ hlt₂ _ _ rfl)
            _ = Ordinal.nmul (Ordinal.nadd (maximalOrderType Lset)
                  (maximalOrderType {x : P // x ∉ Lset})) (maximalOrderType Q) :=
                (Ordinal.nadd_nmul _ _ _).symm
            _ = Ordinal.nmul (maximalOrderType P) (maximalOrderType Q) := by
                rw [hL_eq, hLc_eq, ← hP_nadd]
        by_cases hAprin : Ordinal.IsPrincipal (· + ·) (maximalOrderType A)
        · by_cases hBprin : Ordinal.IsPrincipal (· + ·) (maximalOrderType B)
          · let d := Ordinal.log ω (maximalOrderType A)
            let e := Ordinal.log ω (maximalOrderType B)
            have hA_eq : maximalOrderType A = ω ^ d := by
              have hle : ω ^ d ≤ maximalOrderType A := Ordinal.opow_log_le_self ω hA0
              rcases hle.eq_or_lt with heq | hlt
              · exact heq.symm
              · have h1 : ω ^ d + (maximalOrderType A - ω ^ d) < maximalOrderType A :=
                  hAprin hlt (Ordinal.sub_omega0_opow_log_lt hA0)
                rw [Ordinal.add_sub_cancel_of_le hle] at h1
                exact False.elim h1.false
            have hB_eq : maximalOrderType B = ω ^ e := by
              have hle : ω ^ e ≤ maximalOrderType B := Ordinal.opow_log_le_self ω hB0
              rcases hle.eq_or_lt with heq | hlt
              · exact heq.symm
              · have h1 : ω ^ e + (maximalOrderType B - ω ^ e) < maximalOrderType B :=
                  hBprin hlt (Ordinal.sub_omega0_opow_log_lt hB0)
                rw [Ordinal.add_sub_cancel_of_le hle] at h1
                exact False.elim h1.false
            have hnmul_eq : Ordinal.nmul (maximalOrderType A) (maximalOrderType B) =
                ω ^ Ordinal.nadd d e := by
              have h := Ordinal.nmul_omega0_opow_mul_natCast d e 1 1
              simpa [hA_eq, hB_eq] using h
            rw [maximalOrderType_eq_iSup_compl_Ici (A × B), hnmul_eq]
            refine Ordinal.iSup_le fun ⟨a, b⟩ ↦ Order.add_one_le_of_lt ?_
            let R₁ : Set (A × B) := {z | ¬ a ≤ z.1}
            let R₂ : Set (A × B) := {z | ¬ b ≤ z.2}
            let isoRes : {z : A × B // ¬ (a, b) ≤ z} ≃o (R₁ ∪ R₂ : Set (A × B)) :=
              { toFun := fun z ↦ ⟨z.1, by
                  have h : ¬ (a ≤ z.1.1 ∧ b ≤ z.1.2) := z.2
                  by_cases ha : a ≤ z.1.1
                  · exact Or.inr fun hb ↦ h ⟨ha, hb⟩
                  · exact Or.inl ha⟩
                invFun := fun z ↦ ⟨z.1, fun ⟨ha, hb⟩ ↦ z.2.elim (fun h ↦ h ha) (fun h ↦ h hb)⟩
                left_inv := fun _ ↦ Subtype.ext rfl
                right_inv := fun _ ↦ Subtype.ext rfl
                map_rel_iff' := Iff.rfl }
            let isoR₁ : R₁ ≃o {a' : A // ¬ a ≤ a'} × B :=
              { toFun := fun z ↦ (⟨z.1.1, z.2⟩, z.1.2)
                invFun := fun w ↦ ⟨(w.1.1, w.2), w.1.2⟩
                left_inv := fun _ ↦ Subtype.ext rfl
                right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) rfl
                map_rel_iff' := Iff.rfl }
            let isoR₂ : R₂ ≃o A × {b' : B // ¬ b ≤ b'} :=
              { toFun := fun z ↦ (z.1.1, ⟨z.1.2, z.2⟩)
                invFun := fun w ↦ ⟨(w.1, w.2.1), w.2.2⟩
                left_inv := fun _ ↦ Subtype.ext rfl
                right_inv := fun _ ↦ Prod.ext rfl (Subtype.ext rfl)
                map_rel_iff' := Iff.rfl }
            have hlt_a : maximalOrderType {a' : A // ¬ a ≤ a'} < maximalOrderType A :=
              maximalOrderType_compl_Ici_lt a
            have hlt_b : maximalOrderType {b' : B // ¬ b ≤ b'} < maximalOrderType B :=
              maximalOrderType_compl_Ici_lt b
            have hR₁_lt : maximalOrderType R₁ < ω ^ Ordinal.nadd d e :=
              calc maximalOrderType R₁
                  = maximalOrderType ({a' : A // ¬ a ≤ a'} × B) := maximalOrderType_congr isoR₁
                _ ≤ Ordinal.nmul (maximalOrderType {a' : A // ¬ a ≤ a'}) (maximalOrderType B) :=
                    ih _ (hγ ▸ Ordinal.nadd_lt_nadd_of_lt_of_le hlt_a le_rfl) _ _ rfl
                _ < Ordinal.nmul (maximalOrderType A) (maximalOrderType B) :=
                    Ordinal.nmul_lt_nmul_of_pos_right hBpos hlt_a
                _ = ω ^ Ordinal.nadd d e := hnmul_eq
            have hR₂_lt : maximalOrderType R₂ < ω ^ Ordinal.nadd d e :=
              calc maximalOrderType R₂
                  = maximalOrderType (A × {b' : B // ¬ b ≤ b'}) := maximalOrderType_congr isoR₂
                _ ≤ Ordinal.nmul (maximalOrderType A) (maximalOrderType {b' : B // ¬ b ≤ b'}) :=
                    ih _ (hγ ▸ Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl hlt_b) _ _ rfl
                _ < Ordinal.nmul (maximalOrderType A) (maximalOrderType B) :=
                    Ordinal.nmul_lt_nmul_of_pos_left hApos hlt_b
                _ = ω ^ Ordinal.nadd d e := hnmul_eq
            rw [maximalOrderType_congr isoRes]
            exact (maximalOrderType_union_le_nadd R₁ R₂).trans_lt
              (Ordinal.nadd_lt_omega0_opow hR₁_lt hR₂_lt)
          · rw [maximalOrderType_congr (OrderIso.prodComm (α := A) (β := B)), Ordinal.nmul_comm]
            exact hsplit_left B A hBpos hBprin ((Ordinal.nadd_comm _ _).trans hγ)
        · exact hsplit_left A B hApos hAprin hγ

private lemma toType_le_iff {α : Ordinal.{u}} (x y : α.ToType) :
    x ≤ y ↔ (Ordinal.ToType.toOrd x).1 ≤ (Ordinal.ToType.toOrd y).1 := by
  rw [← Ordinal.ToType.mk.symm.le_iff_le]
  exact Subtype.coe_le_coe.symm

private noncomputable def toTypeCongr {α β : Ordinal.{u}} (h : α = β) : α.ToType ≃o β.ToType := by
  cases h; exact OrderIso.refl _

private noncomputable def toTypeSubtypeOrderIso {α : Ordinal.{u}} (P : Ordinal.{u} → Prop) :
    {x : α.ToType // P (Ordinal.ToType.toOrd x).1} ≃o {u : Iio α // P u.1} :=
  { toFun := fun x ↦ ⟨Ordinal.ToType.mk.symm x.1, x.2⟩
    invFun := fun u ↦ ⟨Ordinal.ToType.mk u.1, by
      change P (Ordinal.ToType.mk.symm (Ordinal.ToType.mk u.1)).1
      rw [Ordinal.ToType.mk.symm_apply_apply]
      exact u.2⟩
    left_inv := fun x ↦ Subtype.ext (Ordinal.ToType.mk.apply_symm_apply x.1)
    right_inv := fun u ↦ Subtype.ext (Ordinal.ToType.mk.symm_apply_apply u.1)
    map_rel_iff' := fun {x₁ x₂} ↦ Ordinal.ToType.mk.symm.map_rel_iff }

private noncomputable def toTypeOrderEmbeddingOfLE {α β : Ordinal.{u}} (h : α ≤ β) :
    α.ToType ↪o β.ToType :=
  have embIio : Iio α ↪o Iio β :=
    { toFun := fun u ↦ ⟨u.1, mem_Iio.mpr ((mem_Iio.mp u.2).trans_le h)⟩
      inj' := fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)
      map_rel_iff' := Iff.rfl }
  Ordinal.ToType.mk.symm.toOrderEmbedding.trans
    (embIio.trans Ordinal.ToType.mk.toOrderEmbedding)

private noncomputable def toTypeIioOrderIso (a b : Ordinal.{u}) :
    {x : (a + b).ToType // (Ordinal.ToType.toOrd x).1 < a} ≃o a.ToType :=
  have iioIso : {u : Iio (a + b) // u.1 < a} ≃o Iio a :=
    { toFun := fun u ↦ ⟨u.1.1, mem_Iio.mpr u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, mem_Iio.mpr (lt_of_lt_of_le (mem_Iio.mp v.2) le_self_add)⟩,
        mem_Iio.mp v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  (toTypeSubtypeOrderIso (· < a)).trans (iioIso.trans Ordinal.ToType.mk)

private noncomputable def toTypeIciOrderIso (a b : Ordinal.{u}) :
    {x : (a + b).ToType // ¬ (Ordinal.ToType.toOrd x).1 < a} ≃o b.ToType :=
  have iciIso : {u : Iio (a + b) // ¬ u.1 < a} ≃o Iio b :=
    { toFun := fun u ↦ ⟨u.1.1 - a,
        mem_Iio.mpr ((Ordinal.sub_lt_of_le (not_lt.mp u.2)).mpr (mem_Iio.mp u.1.2))⟩
      invFun := fun v ↦ ⟨⟨a + v.1, mem_Iio.mpr ((add_lt_add_iff_left a).mpr (mem_Iio.mp v.2))⟩,
        not_lt.mpr le_self_add⟩
      left_inv := fun u ↦
        Subtype.ext (Subtype.ext (Ordinal.add_sub_cancel_of_le (not_lt.mp u.2)))
      right_inv := fun v ↦ Subtype.ext (Ordinal.add_sub_cancel a v.1)
      map_rel_iff' := fun {u₁ u₂} ↦ by
        change u₁.1.1 - a ≤ u₂.1.1 - a ↔ u₁.1.1 ≤ u₂.1.1
        rw [← add_le_add_iff_left a,
          Ordinal.add_sub_cancel_of_le (not_lt.mp u₁.2),
          Ordinal.add_sub_cancel_of_le (not_lt.mp u₂.2)] }
  (toTypeSubtypeOrderIso (¬ · < a)).trans (iciIso.trans Ordinal.ToType.mk)

private lemma opow_nadd_le_maximalOrderType_prod (d e : Ordinal.{u}) :
    ω ^ Ordinal.nadd d e ≤ maximalOrderType ((ω ^ d).ToType × (ω ^ e).ToType) := by
  suffices ∀ (γ d e : Ordinal.{u}), Ordinal.nadd d e = γ →
      ω ^ γ ≤ maximalOrderType ((ω ^ d).ToType × (ω ^ e).ToType) from this _ d e rfl
  intro γ
  refine Ordinal.limitRecOn γ ?_ ?_ ?_
  · intro d e _
    rw [Ordinal.opow_zero, Order.one_le_iff_pos, maximalOrderType_pos_iff]
    have hd : 0 < ω ^ d := Ordinal.opow_pos d Ordinal.omega0_pos
    have he : 0 < ω ^ e := Ordinal.opow_pos e Ordinal.omega0_pos
    exact ⟨(Ordinal.ToType.mk ⟨0, hd⟩, Ordinal.ToType.mk ⟨0, he⟩)⟩
  · intro ζ ih d e hγ
    have hcoeff0 : 1 ≤ Ordinal.cnfCoeff d 0 + Ordinal.cnfCoeff e 0 := by
      have h1 : Ordinal.cnfCoeff (Ordinal.nadd d e) 0 = Ordinal.cnfCoeff (Ordinal.nadd ζ 1) 0 := by
        rw [hγ, Ordinal.nadd_one]
      have hsingle0 : Ordinal.cnfCoeff (1 : Ordinal.{u}) 0 = 1 := by
        have h1' : Ordinal.cnfEval (Finsupp.single 0 1) = (1 : Ordinal.{u}) := by simp
        rw [← h1', Ordinal.cnfCoeff_cnfEval]; simp
      simp only [Ordinal.cnfCoeff_nadd, Finsupp.add_apply, hsingle0] at h1
      omega
    have hstep : ∀ {a b : Ordinal.{u}}, 1 ≤ Ordinal.cnfCoeff a 0 → Ordinal.nadd a b = ζ + 1 →
        ω ^ (ζ + 1) ≤ maximalOrderType ((ω ^ a).ToType × (ω ^ b).ToType) := by
      intro a b ha0 hab
      classical
      let g : Ordinal.{u} →₀ ℕ := (Ordinal.cnfCoeff a).update 0 (Ordinal.cnfCoeff a 0 - 1)
      have hsingle1 : Ordinal.cnfCoeff (1 : Ordinal.{u}) = Finsupp.single 0 1 := by
        have h1' : Ordinal.cnfEval (Finsupp.single 0 1) = (1 : Ordinal.{u}) := by simp
        rw [← h1', Ordinal.cnfCoeff_cnfEval]
      have hg_add : g + Finsupp.single 0 1 = Ordinal.cnfCoeff a := by
        ext x
        by_cases hx : x = 0
        · subst hx; simp [g]; omega
        · simp [g, hx]
      let a₀ : Ordinal.{u} := Ordinal.cnfEval g
      have ha_eq : a = a₀ + 1 := by
        rw [← Ordinal.nadd_one, Ordinal.nadd_def, Ordinal.cnfCoeff_cnfEval, hsingle1, hg_add,
          Ordinal.cnfEval_cnfCoeff]
      have ha₀b : Ordinal.nadd a₀ b = ζ := by
        have h1 : Ordinal.nadd (Ordinal.nadd a₀ b) 1 = Ordinal.nadd ζ 1 := by
          rw [Ordinal.nadd_one, Ordinal.nadd_one, ← hab, ha_eq, ← Ordinal.nadd_one a₀,
            Ordinal.nadd_right_comm, Ordinal.nadd_one]
        exact (Ordinal.nadd_inj_right 1).mp h1
      have hk_le : ∀ k : ℕ, ω ^ ζ * (k : Ordinal.{u}) ≤
          maximalOrderType ((ω ^ a₀ * (k : Ordinal.{u})).ToType × (ω ^ b).ToType) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          have hmul_succ : ω ^ a₀ * ((k + 1 : ℕ) : Ordinal.{u}) =
              ω ^ a₀ * (k : Ordinal.{u}) + ω ^ a₀ := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          let T := (ω ^ a₀ * (k : Ordinal.{u}) + ω ^ a₀).ToType
          let S : Set (T × (ω ^ b).ToType) :=
            {z | (Ordinal.ToType.toOrd z.1).1 < ω ^ a₀ * (k : Ordinal.{u})}
          have hS_low : IsLowerSet S := by
            intro u v huv (hu : (Ordinal.ToType.toOrd u.1).1 < ω ^ a₀ * (k : Ordinal.{u}))
            exact ((toType_le_iff v.1 u.1).mp huv.1).trans_lt hu
          let eIio := toTypeIioOrderIso (ω ^ a₀ * (k : Ordinal.{u})) (ω ^ a₀)
          let isoS : S ≃o (ω ^ a₀ * (k : Ordinal.{u})).ToType × (ω ^ b).ToType :=
            { toFun := fun z ↦ (eIio ⟨z.1.1, z.2⟩, z.1.2)
              invFun := fun w ↦ ⟨((eIio.symm w.1).1, w.2), (eIio.symm w.1).2⟩
              left_inv := fun z ↦ Subtype.ext (Prod.ext
                (congrArg Subtype.val (eIio.symm_apply_apply ⟨z.1.1, z.2⟩)) rfl)
              right_inv := fun w ↦ Prod.ext (eIio.apply_symm_apply w.1) rfl
              map_rel_iff' := fun {z₁ z₂} ↦ and_congr eIio.map_rel_iff Iff.rfl }
          let eIci := toTypeIciOrderIso (ω ^ a₀ * (k : Ordinal.{u})) (ω ^ a₀)
          let isoSc : {z : T × (ω ^ b).ToType // z ∉ S} ≃o (ω ^ a₀).ToType × (ω ^ b).ToType :=
            { toFun := fun z ↦ (eIci ⟨z.1.1, z.2⟩, z.1.2)
              invFun := fun w ↦ ⟨((eIci.symm w.1).1, w.2), (eIci.symm w.1).2⟩
              left_inv := fun z ↦ Subtype.ext (Prod.ext
                (congrArg Subtype.val (eIci.symm_apply_apply ⟨z.1.1, z.2⟩)) rfl)
              right_inv := fun w ↦ Prod.ext (eIci.apply_symm_apply w.1) rfl
              map_rel_iff' := fun {z₁ z₂} ↦ and_congr eIci.map_rel_iff Iff.rfl }
          have hsum_le : ω ^ ζ * ((k + 1 : ℕ) : Ordinal.{u}) ≤
              maximalOrderType (T × (ω ^ b).ToType) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            calc ω ^ ζ * (k : Ordinal.{u}) + ω ^ ζ
                ≤ maximalOrderType ((ω ^ a₀ * (k : Ordinal.{u})).ToType × (ω ^ b).ToType) +
                    maximalOrderType ((ω ^ a₀).ToType × (ω ^ b).ToType) :=
                  add_le_add ihk (ih a₀ b ha₀b)
              _ = maximalOrderType S + maximalOrderType {z : T × (ω ^ b).ToType // z ∉ S} := by
                  rw [maximalOrderType_congr isoS, maximalOrderType_congr isoSc]
              _ ≤ maximalOrderType (T × (ω ^ b).ToType) :=
                  add_maximalOrderType_compl_le_of_isLowerSet hS_low
          let hIsoCast : ((ω ^ a₀ * ((k + 1 : ℕ) : Ordinal.{u})).ToType × (ω ^ b).ToType) ≃o
              (T × (ω ^ b).ToType) :=
            let eL : (ω ^ a₀ * ((k + 1 : ℕ) : Ordinal.{u})).ToType ≃o T := toTypeCongr hmul_succ
            { toFun := fun p ↦ (eL p.1, p.2)
              invFun := fun p ↦ (eL.symm p.1, p.2)
              left_inv := fun p ↦ Prod.ext (eL.symm_apply_apply p.1) rfl
              right_inv := fun p ↦ Prod.ext (eL.apply_symm_apply p.1) rfl
              map_rel_iff' := and_congr eL.map_rel_iff Iff.rfl }
          exact hsum_le.trans_eq (maximalOrderType_congr hIsoCast).symm
      rw [Ordinal.opow_add, Ordinal.opow_one]
      refine not_lt.mp fun hlt ↦ ?_
      have hdiv : maximalOrderType ((ω ^ a).ToType × (ω ^ b).ToType) / ω ^ ζ < ω :=
        (Ordinal.lt_mul_iff_div_lt (Ordinal.opow_ne_zero ζ Ordinal.omega0_ne_zero)).mp hlt
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiv
      have hlt_k1 : maximalOrderType ((ω ^ a).ToType × (ω ^ b).ToType) <
          ω ^ ζ * ((k + 1 : ℕ) : Ordinal.{u}) := by
        rw [Ordinal.lt_mul_iff_div_lt (Ordinal.opow_ne_zero ζ Ordinal.omega0_ne_zero), hk,
          Nat.cast_add, Nat.cast_one]
        exact lt_add_one _
      have hemb_le : ω ^ a₀ * ((k + 1 : ℕ) : Ordinal.{u}) ≤ ω ^ a := by
        rw [ha_eq, Ordinal.opow_add, Ordinal.opow_one]
        exact mul_le_mul_right (Ordinal.natCast_lt_omega0 (k + 1)).le _
      let eL := toTypeOrderEmbeddingOfLE hemb_le
      let prodEmb : ((ω ^ a₀ * ((k + 1 : ℕ) : Ordinal.{u})).ToType × (ω ^ b).ToType) ↪o
          ((ω ^ a).ToType × (ω ^ b).ToType) :=
        ⟨⟨fun p ↦ (eL p.1, p.2), fun _ _ h ↦ Prod.ext (eL.injective (Prod.mk.inj h).1)
          (Prod.mk.inj h).2⟩, and_congr eL.map_rel_iff Iff.rfl⟩
      exact ((hk_le (k + 1)).trans (maximalOrderType_le_of_orderEmbedding prodEmb)).not_gt hlt_k1
    by_cases hd0 : 1 ≤ Ordinal.cnfCoeff d 0
    · exact hstep hd0 hγ
    · have he0 : 1 ≤ Ordinal.cnfCoeff e 0 := by omega
      rw [maximalOrderType_congr (OrderIso.prodComm (α := (ω ^ d).ToType) (β := (ω ^ e).ToType))]
      exact hstep he0 ((Ordinal.nadd_comm e d).trans hγ)
  · intro γ hlim ih d e hγ
    rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit hlim,
      Ordinal.iSup_le_iff]
    intro ⟨ξ, hξ⟩
    have hξ' : ξ < Ordinal.nadd d e := hγ ▸ hξ
    rcases Ordinal.lt_nadd_iff_exists hξ' with ⟨d', hd', hle⟩ | ⟨e', he', hle⟩
    · have hlt_γ : Ordinal.nadd d' e < γ := hγ ▸ Ordinal.nadd_lt_nadd_of_lt_of_le hd' le_rfl
      let eL := toTypeOrderEmbeddingOfLE (Ordinal.opow_le_opow_right Ordinal.omega0_pos hd'.le)
      let emb : ((ω ^ d').ToType × (ω ^ e).ToType) ↪o ((ω ^ d).ToType × (ω ^ e).ToType) :=
        ⟨⟨fun p ↦ (eL p.1, p.2), fun _ _ h ↦ Prod.ext (eL.injective (Prod.mk.inj h).1)
          (Prod.mk.inj h).2⟩, and_congr eL.map_rel_iff Iff.rfl⟩
      exact ((Ordinal.opow_le_opow_right Ordinal.omega0_pos hle).trans
        (ih _ hlt_γ d' e rfl)).trans (maximalOrderType_le_of_orderEmbedding emb)
    · have hlt_γ : Ordinal.nadd d e' < γ := hγ ▸ Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl he'
      let eR := toTypeOrderEmbeddingOfLE (Ordinal.opow_le_opow_right Ordinal.omega0_pos he'.le)
      let emb : ((ω ^ d).ToType × (ω ^ e').ToType) ↪o ((ω ^ d).ToType × (ω ^ e).ToType) :=
        ⟨⟨fun p ↦ (p.1, eR p.2), fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1
          (eR.injective (Prod.mk.inj h).2)⟩, and_congr Iff.rfl eR.map_rel_iff⟩
      exact ((Ordinal.opow_le_opow_right Ordinal.omega0_pos hle).trans
        (ih _ hlt_γ d e' rfl)).trans (maximalOrderType_le_of_orderEmbedding emb)

private lemma exists_cnf_toType_partition (α : Ordinal.{u}) :
    ∃ (k : ℕ) (d : Fin k → Ordinal.{u}) (φ : α.ToType → Fin k),
      Antitone d ∧
      Ordinal.cnfCoeff α = ∑ i : Fin k, Finsupp.single (d i) 1 ∧
      Monotone φ ∧
      ∀ i : Fin k, Nonempty ({x : α.ToType // φ x = i} ≃o (ω ^ d i).ToType) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases hα0 : α = 0
    · subst hα0
      refine ⟨0, finZeroElim, isEmptyElim, fun i ↦ Fin.elim0 i, by simp,
        fun x ↦ isEmptyElim x, fun i ↦ Fin.elim0 i⟩
    · let d₀ : Ordinal.{u} := Ordinal.log ω α
      let δ : Ordinal.{u} := α - ω ^ d₀
      have hd₀_le : ω ^ d₀ ≤ α := Ordinal.opow_log_le_self ω hα0
      have hα_add : ω ^ d₀ + δ = α := Ordinal.add_sub_cancel_of_le hd₀_le
      have hδ_lt : δ < α := Ordinal.sub_omega0_opow_log_lt hα0
      have hδ_lt_succ : δ < ω ^ (d₀ + 1) := by
        refine hδ_lt.le.trans_lt ?_
        rw [← Order.succ_eq_add_one]
        exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
      obtain ⟨k, d', φ', hd'_anti, hcoeff_δ, hφ'_mono, hfib'⟩ := ih δ hδ_lt
      have hd'_le : ∀ i : Fin k, d' i ≤ d₀ := fun i ↦ by
        have hpos : 0 < Ordinal.cnfCoeff δ (d' i) := by
          rw [hcoeff_δ]
          change 0 < (∑ j : Fin k, Finsupp.single (d' j) 1) (d' i)
          rw [Finset.sum_apply']
          have hmem : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
          have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
            (f := fun j : Fin k ↦ (Finsupp.single (d' j) 1 : Ordinal.{u} →₀ ℕ) (d' i))
            (fun _ _ ↦ Nat.zero_le _) hmem
          exact lt_of_lt_of_le (by simp) hle
        exact Order.lt_add_one_iff.mp (Ordinal.mem_support_cnfCoeff_lt_of_lt_opow hδ_lt_succ
          (Finsupp.mem_support_iff.mpr hpos.ne'))
      let d : Fin (k + 1) → Ordinal.{u} := Fin.cons d₀ d'
      have hd_anti : Antitone d := by
        intro i j hij
        refine Fin.cases (motive := fun j ↦ ∀ i ≤ j, d j ≤ d i) ?_ ?_ j i hij
        · intro i hi0
          have hi_eq : i = 0 := Fin.le_zero_iff.mp hi0
          subst hi_eq; exact le_rfl
        · intro j' i hij'
          refine Fin.cases (motive := fun i ↦ i ≤ j'.succ → d j'.succ ≤ d i) ?_ ?_ i hij'
          · intro _; exact hd'_le j'
          · intro i' hi'j'; exact hd'_anti (Fin.succ_le_succ_iff.mp hi'j')
      have hcoeff_α : Ordinal.cnfCoeff α = ∑ i : Fin (k + 1), Finsupp.single (d i) 1 := by
        have hnadd : α = Ordinal.nadd (ω ^ d₀) δ :=
          ((Ordinal.nadd_omega0_opow_eq_add hδ_lt_succ).trans hα_add).symm
        have hopow : Ordinal.cnfCoeff (ω ^ d₀) = Finsupp.single d₀ 1 := by
          have h1 : Ordinal.cnfEval (Finsupp.single d₀ 1) = ω ^ d₀ := by simp
          rw [← h1, Ordinal.cnfCoeff_cnfEval]
        rw [hnadd, Ordinal.cnfCoeff_nadd, hopow, hcoeff_δ, Fin.sum_univ_succ]; rfl
      let castIso : α.ToType ≃o (ω ^ d₀ + δ).ToType := hα_add ▸ OrderIso.refl _
      let eIio := toTypeIioOrderIso (ω ^ d₀) δ
      let eIci := toTypeIciOrderIso (ω ^ d₀) δ
      let φ (x : α.ToType) : Fin (k + 1) :=
        if h : (Ordinal.ToType.toOrd (castIso x)).1 < ω ^ d₀ then 0
        else (φ' (eIci ⟨castIso x, h⟩)).succ
      have hφ_mono : Monotone φ := by
        intro x₁ x₂ hle
        have hle' : castIso x₁ ≤ castIso x₂ := castIso.monotone hle
        have hord : (Ordinal.ToType.toOrd (castIso x₁)).1 ≤
            (Ordinal.ToType.toOrd (castIso x₂)).1 :=
          (toType_le_iff (castIso x₁) (castIso x₂)).mp hle'
        dsimp only [φ]
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact Fin.zero_le _
        · exact False.elim (h₁ (hord.trans_lt h₂))
        · exact Fin.succ_le_succ_iff.mpr (hφ'_mono (eIci.monotone hle'))
      refine ⟨k + 1, d, φ, hd_anti, hcoeff_α, hφ_mono, fun i ↦ ?_⟩
      refine Fin.cases ?_ ?_ i
      · let iso0 : {x : α.ToType // φ x = 0} ≃o (ω ^ d₀).ToType :=
          { toFun := fun x ↦ eIio ⟨castIso x.1, by
              by_contra hnot
              have h0 : φ x.1 = (φ' (eIci ⟨castIso x.1, hnot⟩)).succ := by
                simp only [φ, hnot, ↓reduceDIte]
              exact Fin.succ_ne_zero _ (h0.symm.trans x.2)⟩
            invFun := fun y ↦ ⟨castIso.symm (eIio.symm y).1, by
              have hlt := (eIio.symm y).2
              simp only [φ, castIso.apply_symm_apply, hlt, ↓reduceDIte]⟩
            left_inv := fun x ↦ Subtype.ext (by
              have hlt : (Ordinal.ToType.toOrd (castIso x.1)).1 < ω ^ d₀ := by
                by_contra hnot
                have h0 : φ x.1 = (φ' (eIci ⟨castIso x.1, hnot⟩)).succ := by
                  simp only [φ, hnot, ↓reduceDIte]
                exact Fin.succ_ne_zero _ (h0.symm.trans x.2)
              change castIso.symm (eIio.symm (eIio ⟨castIso x.1, hlt⟩)).1 = x.1
              have hli : (eIio.symm (eIio ⟨castIso x.1, hlt⟩)).1 = castIso x.1 :=
                congrArg Subtype.val (eIio.symm_apply_apply ⟨castIso x.1, hlt⟩)
              rw [hli, castIso.symm_apply_apply])
            right_inv := fun y ↦ by
              have hlt : (Ordinal.ToType.toOrd (castIso (castIso.symm
                  (eIio.symm y).1))).1 < ω ^ d₀ := by
                rw [castIso.apply_symm_apply]; exact (eIio.symm y).2
              have heq_sub : (⟨castIso (castIso.symm (eIio.symm y).1), hlt⟩ :
                  {x : (ω ^ d₀ + δ).ToType // (Ordinal.ToType.toOrd x).1 < ω ^ d₀}) =
                  eIio.symm y :=
                Subtype.ext (castIso.apply_symm_apply _)
              change eIio ⟨castIso (castIso.symm (eIio.symm y).1), _⟩ = y
              rw [heq_sub]
              exact eIio.apply_symm_apply y
            map_rel_iff' := fun {x₁ x₂} ↦ eIio.map_rel_iff.trans castIso.map_rel_iff }
        exact ⟨iso0⟩
      · intro j
        obtain ⟨iso_j⟩ := hfib' j
        let isoj : {x : α.ToType // φ x = j.succ} ≃o {y : δ.ToType // φ' y = j} :=
          { toFun := fun x ↦ ⟨eIci ⟨castIso x.1, fun hlt ↦ by
              have hφx : φ x.1 = 0 := by simp only [φ, hlt, ↓reduceDIte]
              exact Fin.succ_ne_zero j (x.2.symm.trans hφx)⟩, by
              have hnot : ¬ (Ordinal.ToType.toOrd (castIso x.1)).1 < ω ^ d₀ := fun hlt ↦ by
                have hφx : φ x.1 = 0 := by simp only [φ, hlt, ↓reduceDIte]
                exact Fin.succ_ne_zero j (x.2.symm.trans hφx)
              have hφx : φ x.1 = (φ' (eIci ⟨castIso x.1, hnot⟩)).succ := by
                simp only [φ, hnot, ↓reduceDIte]
              exact Fin.succ_inj.mp (hφx.symm.trans x.2)⟩
            invFun := fun y ↦ ⟨castIso.symm (eIci.symm y.1).1, by
              have hnot := (eIci.symm y.1).2
              simp only [φ, castIso.apply_symm_apply, hnot, ↓reduceDIte]
              have hsub : (⟨(eIci.symm y.1).1, hnot⟩ :
                  {x : (ω ^ d₀ + δ).ToType // ¬ (Ordinal.ToType.toOrd x).1 < ω ^ d₀}) =
                  eIci.symm y.1 := Subtype.ext rfl
              change (φ' (eIci ⟨(eIci.symm y.1).1, hnot⟩)).succ = j.succ
              rw [hsub, eIci.apply_symm_apply, y.2]⟩
            left_inv := fun x ↦ Subtype.ext (by
              have hnot : ¬ (Ordinal.ToType.toOrd (castIso x.1)).1 < ω ^ d₀ := fun hlt ↦ by
                have hφx : φ x.1 = 0 := by simp only [φ, hlt, ↓reduceDIte]
                exact Fin.succ_ne_zero j (x.2.symm.trans hφx)
              change castIso.symm (eIci.symm (eIci ⟨castIso x.1, hnot⟩)).1 = x.1
              have hli : (eIci.symm (eIci ⟨castIso x.1, hnot⟩)).1 = castIso x.1 :=
                congrArg Subtype.val (eIci.symm_apply_apply ⟨castIso x.1, hnot⟩)
              rw [hli, castIso.symm_apply_apply])
            right_inv := fun y ↦ Subtype.ext (by
              have hnot : ¬ (Ordinal.ToType.toOrd (castIso (castIso.symm
                  (eIci.symm y.1).1))).1 < ω ^ d₀ := by
                rw [castIso.apply_symm_apply]; exact (eIci.symm y.1).2
              have heq_sub : (⟨castIso (castIso.symm (eIci.symm y.1).1), hnot⟩ :
                  {x : (ω ^ d₀ + δ).ToType // ¬ (Ordinal.ToType.toOrd x).1 < ω ^ d₀}) =
                  eIci.symm y.1 :=
                Subtype.ext (castIso.apply_symm_apply _)
              change eIci ⟨castIso (castIso.symm (eIci.symm y.1).1), _⟩ = y.1
              rw [heq_sub]
              exact eIci.apply_symm_apply y.1)
            map_rel_iff' := fun {x₁ x₂} ↦ eIci.map_rel_iff.trans castIso.map_rel_iff }
        exact ⟨isoj.trans iso_j⟩

private lemma cnfEval_sum_lt_opow_succ {K : Type*} (t : Finset K) (c : K → Ordinal.{u})
    (d : Ordinal.{u}) (h : ∀ k ∈ t, c k ≤ d) :
    Ordinal.cnfEval (∑ k ∈ t, Finsupp.single (c k) 1) < ω ^ (d + 1) := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Ordinal.cnfEval_zero]
    exact Ordinal.opow_pos (d + 1) Ordinal.omega0_pos
  | insert k t hkt iht =>
    rw [Finset.sum_insert hkt, Ordinal.cnfEval_add_eq_nadd]
    have hk_le : c k ≤ d := h k (Finset.mem_insert_self k t)
    have hk_lt : Ordinal.cnfEval (Finsupp.single (c k) 1) < ω ^ (d + 1) := by
      have h1 : Ordinal.cnfEval (Finsupp.single (c k) 1) = ω ^ c k := by simp
      rw [h1]
      exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
        (Order.lt_add_one_iff.mpr hk_le)
    have ht_lt : Ordinal.cnfEval (∑ j ∈ t, Finsupp.single (c j) 1) < ω ^ (d + 1) :=
      iht fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    exact Ordinal.nadd_lt_omega0_opow hk_lt ht_lt

private lemma cnfEval_sum_le_maximalOrderType_of_antitone_fibers {Z : Type u} {K : Type*}
    [PartialOrder Z] [WellQuasiOrderedLE Z] [LinearOrder K] [Fintype K]
    {Φ : Z → K} (hΦ : Monotone Φ) {c : K → Ordinal.{u}} (hc : Antitone c)
    (hfib : ∀ k : K, ω ^ c k ≤ maximalOrderType {z : Z // Φ z = k}) :
    Ordinal.cnfEval (∑ k : K, Finsupp.single (c k) 1) ≤ maximalOrderType Z := by
  classical
  suffices ∀ (n : ℕ) (s : Finset K), s.card = n →
      Ordinal.cnfEval (∑ k ∈ s, Finsupp.single (c k) 1) ≤
        maximalOrderType {z : Z // Φ z ∈ s} by
    let univIso : {z : Z // Φ z ∈ (Finset.univ : Finset K)} ≃o Z :=
      ⟨⟨Subtype.val, fun z ↦ ⟨z, Finset.mem_univ _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact (this Finset.univ.card Finset.univ rfl).trans_eq (maximalOrderType_congr univIso)
  intro n
  induction n with
  | zero => intro s hs; rw [Finset.card_eq_zero.mp hs]; simp
  | succ n ih =>
    intro s hs
    have hs_ne : s.Nonempty := Finset.card_pos.mp (hs ▸ Nat.succ_pos n)
    let k₀ : K := s.min' hs_ne
    have hk₀_mem : k₀ ∈ s := s.min'_mem hs_ne
    let s' : Finset K := s.erase k₀
    have hs'_card : s'.card = n := by
      have hcard := Finset.card_erase_add_one hk₀_mem
      have hs'_eq : s'.card + 1 = n + 1 := hcard.trans hs
      exact Nat.succ.inj hs'_eq
    let S₀ : Set {z : Z // Φ z ∈ s} := {z | Φ z.1 = k₀}
    have hS₀_low : IsLowerSet S₀ := fun u v huv (hu : Φ u.1 = k₀) ↦
      le_antisymm ((hΦ huv).trans_eq hu) (s.min'_le (Φ v.1) v.2)
    let isoS₀ : S₀ ≃o {z : Z // Φ z = k₀} :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, by rw [z.2]; exact hk₀_mem⟩, z.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    let isoSc : {z : {z : Z // Φ z ∈ s} // z ∉ S₀} ≃o {z : Z // Φ z ∈ s'} :=
      { toFun := fun z ↦ ⟨z.1.1, Finset.mem_erase.mpr ⟨z.2, z.1.2⟩⟩
        invFun := fun z ↦ ⟨⟨z.1, Finset.mem_of_mem_erase z.2⟩, (Finset.mem_erase.mp z.2).1⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    have hsum_s : ∑ k ∈ s, Finsupp.single (c k) 1 =
        Finsupp.single (c k₀) 1 + ∑ k ∈ s', Finsupp.single (c k) 1 :=
      (Finset.add_sum_erase s (fun k ↦ Finsupp.single (c k) 1) hk₀_mem).symm
    have hlt_opow : Ordinal.cnfEval (∑ k ∈ s', Finsupp.single (c k) 1) < ω ^ (c k₀ + 1) :=
      cnfEval_sum_lt_opow_succ s' c (c k₀) fun k hk ↦ hc (s.min'_le k (Finset.mem_of_mem_erase hk))
    have heval_eq : Ordinal.cnfEval (∑ k ∈ s, Finsupp.single (c k) 1) =
        ω ^ c k₀ + Ordinal.cnfEval (∑ k ∈ s', Finsupp.single (c k) 1) := by
      rw [hsum_s]
      have h1 : Ordinal.cnfEval (Finsupp.single (c k₀) 1) = ω ^ c k₀ := by simp
      calc Ordinal.cnfEval (Finsupp.single (c k₀) 1 + ∑ k ∈ s', Finsupp.single (c k) 1)
          = Ordinal.nadd (Ordinal.cnfEval (Finsupp.single (c k₀) 1))
              (Ordinal.cnfEval (∑ k ∈ s', Finsupp.single (c k) 1)) :=
            Ordinal.cnfEval_add_eq_nadd _ _
        _ = Ordinal.nadd (ω ^ c k₀) (Ordinal.cnfEval (∑ k ∈ s', Finsupp.single (c k) 1)) := by
            rw [h1]
        _ = ω ^ c k₀ + Ordinal.cnfEval (∑ k ∈ s', Finsupp.single (c k) 1) :=
            Ordinal.nadd_omega0_opow_eq_add hlt_opow
    rw [heval_eq]
    calc ω ^ c k₀ + Ordinal.cnfEval (∑ k ∈ s', Finsupp.single (c k) 1)
        ≤ maximalOrderType {z : Z // Φ z = k₀} + maximalOrderType {z : Z // Φ z ∈ s'} :=
          add_le_add (hfib k₀) (ih s' hs'_card)
      _ = maximalOrderType S₀ + maximalOrderType {z : {z : Z // Φ z ∈ s} // z ∉ S₀} := by
          rw [maximalOrderType_congr isoS₀, maximalOrderType_congr isoSc]
      _ ≤ maximalOrderType {z : Z // Φ z ∈ s} :=
          add_maximalOrderType_compl_le_of_isLowerSet hS₀_low

/-- **De Jongh–Parikh Cartesian Product Theorem**: for any well-quasi-ordered partially ordered sets
`X` and `Y`, the maximal order type of `X × Y` equals the Hessenberg natural product
`nmul (maximalOrderType X) (maximalOrderType Y)`. -/
@[simp]
theorem maximalOrderType_prod (X Y : Type u) [PartialOrder X] [PartialOrder Y]
    [WellQuasiOrderedLE X] [WellQuasiOrderedLE Y] :
    maximalOrderType (X × Y) = Ordinal.nmul (maximalOrderType X) (maximalOrderType Y) := by
  refine le_antisymm (maximalOrderType_prod_le_nmul X Y) ?_
  let α := maximalOrderType X
  let β := maximalOrderType Y
  obtain ⟨LX, hLX, htpX⟩ := exists_isLinearExtension_typeLT_eq_maximalOrderType X
  obtain ⟨LY, hLY, htpY⟩ := exists_isLinearExtension_typeLT_eq_maximalOrderType Y
  let WX := withLinearOrder X LX
  let WY := withLinearOrder Y LY
  have : WellFoundedLT WX := @IsLinearExtension.wellFoundedLT X _ _ LX hLX
  have : WellFoundedLT WY := @IsLinearExtension.wellFoundedLT Y _ _ LY hLY
  have hWX_iso : Nonempty (α.ToType ≃o WX) := by
    have htp : typeLT WX = α := htpX
    let enumX : (· < · : Iio (typeLT WX) → Iio (typeLT WX) → Prop) ≃r (· < · : WX → WX → Prop) :=
      Ordinal.enum (α := WX) (· < ·)
    let eIio : Iio α ≃o Iio (typeLT WX) :=
      { toFun := fun x ↦ ⟨x.1, htp.symm ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, htp ▸ x.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    let enumIso : Iio (typeLT WX) ≃o WX :=
      { toEquiv := enumX.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          change enumX a ≤ enumX b ↔ a ≤ b
          rw [← not_lt, enumX.map_rel_iff, not_lt] }
    exact ⟨Ordinal.ToType.mk.symm.trans (eIio.trans enumIso)⟩
  have hWY_iso : Nonempty (β.ToType ≃o WY) := by
    have htp : typeLT WY = β := htpY
    let enumY : (· < · : Iio (typeLT WY) → Iio (typeLT WY) → Prop) ≃r (· < · : WY → WY → Prop) :=
      Ordinal.enum (α := WY) (· < ·)
    let eIio : Iio β ≃o Iio (typeLT WY) :=
      { toFun := fun x ↦ ⟨x.1, htp.symm ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, htp ▸ x.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    let enumIso : Iio (typeLT WY) ≃o WY :=
      { toEquiv := enumY.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          change enumY a ≤ enumY b ↔ a ≤ b
          rw [← not_lt, enumY.map_rel_iff, not_lt] }
    exact ⟨Ordinal.ToType.mk.symm.trans (eIio.trans enumIso)⟩
  obtain ⟨isoX⟩ := hWX_iso; obtain ⟨isoY⟩ := hWY_iso
  have hle_prod : maximalOrderType (α.ToType × β.ToType) ≤ maximalOrderType (X × Y) :=
    maximalOrderType_le_of_injective_le_imp
      (f := fun p : α.ToType × β.ToType ↦
        (withLinearOrderEquiv X LX (isoX p.1), withLinearOrderEquiv Y LY (isoY p.2)))
      (fun p₁ p₂ h ↦ Prod.ext (isoX.injective ((withLinearOrderEquiv X LX).injective
        (Prod.mk.inj h).1)) (isoY.injective ((withLinearOrderEquiv Y LY).injective
        (Prod.mk.inj h).2)))
      fun p₁ p₂ hle ↦ by
        have h1 : isoX p₁.1 ≤ isoX p₂.1 := @IsLinearExtension.le_of_le X _ LX hLX _ _
          ((Prod.mk_le_mk.mp hle).1)
        have h2 : isoY p₁.2 ≤ isoY p₂.2 := @IsLinearExtension.le_of_le Y _ LY hLY _ _
          ((Prod.mk_le_mk.mp hle).2)
        exact Prod.mk_le_mk.mpr ⟨isoX.le_iff_le.mp h1, isoY.le_iff_le.mp h2⟩
  refine le_trans ?_ hle_prod
  obtain ⟨k₁, d₁, φ₁, hd₁_anti, hcoeff_α, hφ₁_mono, hfib₁⟩ := exists_cnf_toType_partition α
  obtain ⟨k₂, d₂, φ₂, hd₂_anti, hcoeff_β, hφ₂_mono, hfib₂⟩ := exists_cnf_toType_partition β
  let key (p : Fin k₁ × Fin k₂) : (Ordinal.{u})ᵒᵈ ×ₗ (Fin k₁ ×ₗ Fin k₂) :=
    toLex (OrderDual.toDual (Ordinal.nadd (d₁ p.1) (d₂ p.2)), toLex p)
  have hkey_inj : Injective key := fun p₁ p₂ h ↦ ofLex.injective (Prod.mk.inj (ofLex.injective h)).2
  let LK : LinearOrder (Fin k₁ × Fin k₂) := LinearOrder.lift' key hkey_inj
  let K := withLinearOrder (Fin k₁ × Fin k₂) LK
  let eK : K ≃ Fin k₁ × Fin k₂ := withLinearOrderEquiv (Fin k₁ × Fin k₂) LK
  let _instK_fin : Fintype K := Fintype.ofEquiv (Fin k₁ × Fin k₂) eK.symm
  let Φ (z : α.ToType × β.ToType) : K := eK.symm (φ₁ z.1, φ₂ z.2)
  have hΦ_mono : Monotone Φ := by
    intro z₁ z₂ hle
    change key (φ₁ z₁.1, φ₂ z₁.2) ≤ key (φ₁ z₂.1, φ₂ z₂.2)
    have h₁ : φ₁ z₁.1 ≤ φ₁ z₂.1 := hφ₁_mono hle.1
    have h₂ : φ₂ z₁.2 ≤ φ₂ z₂.2 := hφ₂_mono hle.2
    have hnadd_ge : Ordinal.nadd (d₁ (φ₁ z₂.1)) (d₂ (φ₂ z₂.2)) ≤
        Ordinal.nadd (d₁ (φ₁ z₁.1)) (d₂ (φ₂ z₁.2)) :=
      Ordinal.nadd_le_nadd (hd₁_anti h₁) (hd₂_anti h₂)
    rcases hnadd_ge.lt_or_eq with hlt | heq
    · exact Prod.Lex.le_iff.mpr (Or.inl hlt)
    · refine Prod.Lex.le_iff.mpr (Or.inr ⟨OrderDual.toDual.injective heq.symm, ?_⟩)
      rcases h₁.lt_or_eq with hlt₁ | heq₁
      · exact Prod.Lex.le_iff.mpr (Or.inl hlt₁)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨heq₁, h₂⟩)
  let c (p : K) : Ordinal.{u} := Ordinal.nadd (d₁ (eK p).1) (d₂ (eK p).2)
  have hc_anti : Antitone c := fun p₁ p₂ (hle : key (eK p₁) ≤ key (eK p₂)) ↦
    (Prod.Lex.le_iff.mp hle).elim le_of_lt fun ⟨hEq, _⟩ ↦ (OrderDual.ofDual_inj.mp hEq).ge
  have hfib_K : ∀ p : K, ω ^ c p ≤ maximalOrderType {z : α.ToType × β.ToType // Φ z = p} := by
    intro p
    obtain ⟨iso₁⟩ := hfib₁ (eK p).1
    obtain ⟨iso₂⟩ := hfib₂ (eK p).2
    let isoRect : {z : α.ToType × β.ToType // Φ z = p} ≃o
        {x : α.ToType // φ₁ x = (eK p).1} × {y : β.ToType // φ₂ y = (eK p).2} :=
      { toFun := fun z ↦ (⟨z.1.1, (Prod.mk.inj (eK.symm.injective z.2)).1⟩,
          ⟨z.1.2, (Prod.mk.inj (eK.symm.injective z.2)).2⟩)
        invFun := fun w ↦ ⟨(w.1.1, w.2.1), congrArg eK.symm (Prod.ext w.1.2 w.2.2)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    let isoProd : ({x : α.ToType // φ₁ x = (eK p).1} × {y : β.ToType // φ₂ y = (eK p).2}) ≃o
        ((ω ^ d₁ (eK p).1).ToType × (ω ^ d₂ (eK p).2).ToType) :=
      ⟨⟨fun w ↦ (iso₁ w.1, iso₂ w.2), fun w ↦ (iso₁.symm w.1, iso₂.symm w.2),
        fun w ↦ Prod.ext (iso₁.left_inv w.1) (iso₂.left_inv w.2),
        fun w ↦ Prod.ext (iso₁.right_inv w.1) (iso₂.right_inv w.2)⟩,
        and_congr iso₁.map_rel_iff iso₂.map_rel_iff⟩
    rw [maximalOrderType_congr (isoRect.trans isoProd)]
    exact opow_nadd_le_maximalOrderType_prod _ _
  have hsum_eq : Ordinal.cnfEval (∑ p : K, Finsupp.single (c p) 1) = Ordinal.nmul α β := by
    classical
    have hmul : Ordinal.cnfMul (Ordinal.cnfCoeff α) (Ordinal.cnfCoeff β) =
        ∑ p : Fin k₁ × Fin k₂, Finsupp.single (Ordinal.nadd (d₁ p.1) (d₂ p.2)) 1 := by
      rw [hcoeff_α, hcoeff_β]
      have h1 : ∀ (s : Finset (Fin k₁)),
          Ordinal.cnfMul (∑ i ∈ s, Finsupp.single (d₁ i) 1)
            (∑ j : Fin k₂, Finsupp.single (d₂ j) 1) =
          ∑ i ∈ s, ∑ j : Fin k₂, Finsupp.single (Ordinal.nadd (d₁ i) (d₂ j)) 1 := by
        intro s
        induction s using Finset.induction with
        | empty => simp [Ordinal.zero_cnfMul]
        | insert i s hi ihs =>
          rw [Finset.sum_insert hi, Ordinal.add_cnfMul, ihs, Finset.sum_insert hi]
          congr 1
          have h2 : ∀ (t : Finset (Fin k₂)),
              Ordinal.cnfMul (Finsupp.single (d₁ i) 1) (∑ j ∈ t, Finsupp.single (d₂ j) 1) =
              ∑ j ∈ t, Finsupp.single (Ordinal.nadd (d₁ i) (d₂ j)) 1 := by
            intro t
            induction t using Finset.induction with
            | empty => simp [Ordinal.cnfMul_zero]
            | insert j t hj iht =>
              rw [Finset.sum_insert hj, Ordinal.cnfMul_add, iht, Finset.sum_insert hj,
                Ordinal.cnfMul_single_single, mul_one]
          exact h2 Finset.univ
      exact (h1 Finset.univ).trans (Fintype.sum_prod_type' _).symm
    have heqK : (∑ p : K, Finsupp.single (c p) 1) =
        ∑ p : Fin k₁ × Fin k₂, Finsupp.single (Ordinal.nadd (d₁ p.1) (d₂ p.2)) 1 :=
      Fintype.sum_equiv eK _ _ (fun _ ↦ rfl)
    rw [Ordinal.nmul_def, hmul, heqK]
  exact hsum_eq ▸ cnfEval_sum_le_maximalOrderType_of_antitone_fibers (K := K) hΦ_mono hc_anti hfib_K

/-- Finite indexed Cartesian product formula for `Order.maximalOrderType` over `Fin n`. -/
theorem maximalOrderType_pi_fin {n : ℕ} (X : Fin n → Type u)
    [∀ i, PartialOrder (X i)] [∀ i, WellQuasiOrderedLE (X i)] :
    maximalOrderType (∀ i : Fin n, X i) =
      (List.ofFn fun i : Fin n ↦ maximalOrderType (X i)).foldr Ordinal.nmul 1 := by
  induction n with
  | zero =>
    let iso0 : (∀ i : Fin 0, X i) ≃o PUnit.{u + 1} :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ i ↦ Fin.elim0 i
        left_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {f g} ↦
          ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ le_rfl⟩ }
    rw [maximalOrderType_congr iso0, maximalOrderType_of_linearOrder]
    simp
  | succ n ih =>
    let toF (f : ∀ i : Fin (n + 1), X i) : X 0 × (∀ i : Fin n, X i.succ) := (f 0, fun i ↦ f i.succ)
    let invF (p : X 0 × (∀ i : Fin n, X i.succ)) (i : Fin (n + 1)) : X i :=
      Fin.cases (motive := fun i ↦ X i) p.1 p.2 i
    let iso : (∀ i : Fin (n + 1), X i) ≃o X 0 × (∀ i : Fin n, X i.succ) :=
      { toFun := toF
        invFun := invF
        left_inv := fun f ↦ funext fun i ↦ by
          refine Fin.cases (motive := fun i ↦ invF (toF f) i = f i) rfl (fun _ ↦ rfl) i
        right_inv := fun _ ↦ Prod.ext rfl rfl
        map_rel_iff' := fun {f g} ↦ by
          change toF f ≤ toF g ↔ f ≤ g
          refine ⟨fun h i ↦ ?_, fun h ↦ Prod.mk_le_mk.mpr ⟨h 0, fun i ↦ h i.succ⟩⟩
          exact Fin.cases (motive := fun i ↦ f i ≤ g i) h.1 (fun j ↦ h.2 j) i }
    rw [maximalOrderType_congr iso, maximalOrderType_prod, ih (fun i ↦ X i.succ),
      List.ofFn_succ, List.foldr_cons]

end SumAndProd

end Order
