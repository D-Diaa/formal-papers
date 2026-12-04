module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.TameAKE

import PaperLib.RingTheory.Valuation.FundamentalInequality
import Mathlib.RingTheory.AdjoinRoot

/-!
# Partial Valued-Field Isomorphisms and Algebraic Residue Step for Equal-Characteristic-Zero AKE

This module defines the back-and-forth state `PartialIso`, the intermediate residue-extension state
`ResState`, subfield chain colimit and countability helpers, and the algebraic single-element
residue extension step (`exists_resState_extend_alg`), all under standard Lean axioms.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language IsLocalRing Polynomial ValuationSubring Cardinal

open FirstOrder.ValuedField PaperLib.ValuationSubring

namespace PaperLib.FirstOrder.ValuedField

/-! ### 1. Subfield Chains, Countability, and Coefficient-Field Helpers -/

section Helpers

private abbrev RStr (R : Type*) [_root_.CommRing R] : Language.ring.Structure R :=
  (FirstOrder.Ring.compatibleRingOfRing R).toStructure

/-- Every element of a simple field extension `E(a)` is a quotient of two polynomials over `E`
evaluated at `a` with nonzero denominator. -/
theorem exists_aeval_div_of_mem_adjoin_eq {K : Type u} [_root_.Field K] {E : Subfield K}
    {a z : K} (hz : z ∈ IntermediateField.adjoin E ({a} : Set K)) :
    ∃ P Q : E[X], Polynomial.aeval a Q ≠ 0 ∧ z = Polynomial.aeval a P / Polynomial.aeval a Q := by
  let S : IntermediateField E K :=
    { carrier := {w | ∃ P Q : E[X], Polynomial.aeval a Q ≠ 0 ∧ w = aeval a P / aeval a Q}
      mul_mem' := by rintro _ _ ⟨P₁, Q₁, h₁, rfl⟩ ⟨P₂, Q₂, h₂, rfl⟩
                     exact ⟨P₁ * P₂, Q₁ * Q₂, by simp [h₁, h₂], by simp [div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by rintro _ _ ⟨P₁, Q₁, h₁, rfl⟩ ⟨P₂, Q₂, h₂, rfl⟩
                     exact ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, by simp [h₁, h₂],
                       by rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h₁ h₂]⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      inv_mem' := by rintro _ ⟨P, Q, hQ, rfl⟩; by_cases hP : aeval a P = 0
                     · exact ⟨0, 1, by simp, by simp [hP]⟩
                     · exact ⟨Q, P, hP, by rw [inv_div]⟩
      algebraMap_mem' := fun c ↦ ⟨Polynomial.C c, 1, by simp, by simp⟩ }
  exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    ⟨Polynomial.X, 1, by simp, by simp⟩) : IntermediateField.adjoin E {a} ≤ S) hz

/-- A simple extension `E(a)` of a countable subfield `E` is countable. -/
theorem countable_adjoin_singleton {K : Type u} [_root_.Field K] (E : Subfield K)
    [Countable E] (a : K) : Countable (IntermediateField.adjoin E ({a} : Set K)) := by
  classical
  have _ : Countable E[X] := countable_poly
  let φ : E[X] × E[X] → K := fun pq ↦ aeval a pq.1 / aeval a pq.2
  have hmem : ∀ z : IntermediateField.adjoin E ({a} : Set K), ∃ pq : E[X] × E[X], φ pq = z.1 :=
    fun z ↦ by obtain ⟨P, Q, _, h⟩ := exists_aeval_div_of_mem_adjoin_eq z.2; exact ⟨(P, Q), h.symm⟩
  exact Function.Injective.countable (f := fun z ↦ Classical.choose (hmem z)) fun z₁ z₂ h ↦
    Subtype.ext <| by
      rw [← Classical.choose_spec (hmem z₁), ← Classical.choose_spec (hmem z₂)]
      exact congrArg φ h

private def elemSubEquivToSubfield {R : Type u} [_root_.Field R] (S : ElemSub R) :
    @Language.Equiv Language.ring S (elemSubToSubfield S)
      (@Substructure.inducedStructure Language.ring R (RStr R)
        (@Language.ElementarySubstructure.toSubstructure Language.ring R (RStr R) S))
      (RStr (elemSubToSubfield S)) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  let _ := FirstOrder.Ring.compatibleRingOfRing (elemSubToSubfield S)
  refine
    { toFun := fun x ↦ ⟨x.1, mem_elemSubToSubfield_iff.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, mem_elemSubToSubfield_iff.mp y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel' := fun r _ ↦ Empty.elim r
      map_fun' := fun {n} f x ↦ Subtype.ext ?_ }
  have h1 := S.subtype.toEmbedding.map_fun f x
  cases f with
  | add => simpa [FirstOrder.Ring.CompatibleRing.funMap_add] using h1
  | mul => simpa [FirstOrder.Ring.CompatibleRing.funMap_mul] using h1
  | neg => simpa [FirstOrder.Ring.CompatibleRing.funMap_neg] using h1
  | zero => simpa [FirstOrder.Ring.CompatibleRing.funMap_zero] using h1
  | one => simpa [FirstOrder.Ring.CompatibleRing.funMap_one] using h1

/-- A ring isomorphism between two elementary substructures `S₁ ⪯ R₁` and `S₂ ⪯ R₂` induces
elementary equivalence on matching tuples in `R₁` and `R₂`. -/
theorem ringTupleElemEquiv_of_elemSub_equiv
    {R₁ : Type u} {R₂ : Type v} [_root_.Field R₁] [_root_.Field R₂]
    (S₁ : ElemSub R₁) (S₂ : ElemSub R₂) (e : elemSubToSubfield S₁ ≃+* elemSubToSubfield S₂)
    {I : Type*} (r : I → S₁) :
    @Language.ElementarilyEquivalentOnTuples Language.ring R₁ R₂
      (FirstOrder.Ring.compatibleRingOfRing R₁).toStructure
      (FirstOrder.Ring.compatibleRingOfRing R₂).toStructure I
      (fun i ↦ (r i).1)
      (fun i ↦ (e ⟨(r i).1, mem_elemSubToSubfield_iff.mpr (r i).2⟩).1) := by
  let _ := RStr R₁; let _ := RStr R₂
  let _ := RStr (elemSubToSubfield S₁); let _ := RStr (elemSubToSubfield S₂)
  intro φ
  have h1 := S₁.subtype.map_formula φ r
  have h2 := (elemSubEquivToSubfield S₁).toElementaryEmbedding.map_formula φ r
  have h3 := (ringEquivToLEquiv e).toElementaryEmbedding.map_formula φ
    (fun i ↦ ⟨(r i).1, mem_elemSubToSubfield_iff.mpr (r i).2⟩)
  have h4 := (elemSubEquivToSubfield S₂).symm.toElementaryEmbedding.map_formula φ
    (fun i ↦ e ⟨(r i).1, mem_elemSubToSubfield_iff.mpr (r i).2⟩)
  have h5 := S₂.subtype.map_formula φ
    (fun i ↦ (elemSubEquivToSubfield S₂).symm (e ⟨(r i).1, mem_elemSubToSubfield_iff.mpr (r i).2⟩))
  exact h1.trans (h2.symm.trans (h3.symm.trans (h4.symm.trans h5.symm)))

private lemma ringEquiv_compat_le {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (E : ℕ → Subfield K) (F : ℕ → Subfield L) (hE : Monotone E) (g : ∀ n, E n ≃+* F n)
    (hcompat : ∀ n (x : E n), (g (n + 1) ⟨x.1, hE (Nat.le_succ n) x.2⟩ : L) = (g n x : L))
    {m n : ℕ} (hmn : m ≤ n) (x : E m) : (g n ⟨x.1, hE hmn x.2⟩ : L) = (g m x : L) := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih => exact (hcompat k ⟨x.1, hE hmk x.2⟩).trans ih

/-- Colimit ring isomorphism induced by a compatible sequence of ring isomorphisms along two
monotone `ℕ`-indexed chains of subfields. -/
noncomputable def subfieldRingEquivISupNat
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (E : ℕ → Subfield K) (F : ℕ → Subfield L) (hE : Monotone E) (hF : Monotone F)
    (g : ∀ n, E n ≃+* F n)
    (hcompat : ∀ n (x : E n), (g (n + 1) ⟨x.1, hE (Nat.le_succ n) x.2⟩ : L) = (g n x : L)) :
    (⨆ n, E n : Subfield K) ≃+* (⨆ n, F n : Subfield L) := by
  classical
  have hle := fun {m n} (hmn : m ≤ n) x ↦ ringEquiv_compat_le E F hE g hcompat hmn x
  have hsymm : ∀ {m n} (hmn : m ≤ n) (y : F m),
      ((g n).symm ⟨y.1, hF hmn y.2⟩ : K) = ((g m).symm y : K) := fun {m n} hmn y ↦ by
    have h2 : g n ⟨((g m).symm y : K), hE hmn ((g m).symm y).2⟩ = ⟨y.1, hF hmn y.2⟩ :=
      Subtype.ext (by simpa using hle hmn ((g m).symm y))
    simpa using (congrArg (fun z ↦ ((g n).symm z : K)) h2).symm
  have hmemE : ∀ x : (⨆ n, E n : Subfield K), ∃ n, (x : K) ∈ E n :=
    fun x ↦ (Subfield.mem_iSup_of_directed hE.directed_le).mp x.2
  have hmemF : ∀ y : (⨆ n, F n : Subfield L), ∃ n, (y : L) ∈ F n :=
    fun y ↦ (Subfield.mem_iSup_of_directed hF.directed_le).mp y.2
  let toF : (⨆ n, E n : Subfield K) → (⨆ n, F n : Subfield L) := fun x ↦
    ⟨(g (Classical.choose (hmemE x)) ⟨x.1, Classical.choose_spec (hmemE x)⟩ : L),
      (Subfield.mem_iSup_of_directed hF.directed_le).mpr ⟨_, (g _ _).2⟩⟩
  let invF : (⨆ n, F n : Subfield L) → (⨆ n, E n : Subfield K) := fun y ↦
    ⟨((g (Classical.choose (hmemF y))).symm ⟨y.1, Classical.choose_spec (hmemF y)⟩ : K),
      (Subfield.mem_iSup_of_directed hE.directed_le).mpr ⟨_, ((g _).symm _).2⟩⟩
  have hto : ∀ (n : ℕ) (x : E n),
      (toF ⟨x.1, (Subfield.mem_iSup_of_directed hE.directed_le).mpr ⟨n, x.2⟩⟩ : L) =
        (g n x : L) := fun n x ↦
    (hle (le_max_left _ n) ⟨x.1, Classical.choose_spec (hmemE _)⟩).symm.trans
      (hle (le_max_right _ n) x)
  have hinv : ∀ (n : ℕ) (y : F n),
      (invF ⟨y.1, (Subfield.mem_iSup_of_directed hF.directed_le).mpr ⟨n, y.2⟩⟩ : K) =
        ((g n).symm y : K) := fun n y ↦
    (hsymm (le_max_left _ n) ⟨y.1, Classical.choose_spec (hmemF _)⟩).symm.trans
      (hsymm (le_max_right _ n) y)
  refine
    { toFun := toF, invFun := invF
      left_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨n, hn⟩ := hmemE x
        rw [show toF x = ⟨(g n ⟨x.1, hn⟩ : L), (Subfield.mem_iSup_of_directed hF.directed_le).mpr
          ⟨n, (g n ⟨x.1, hn⟩).2⟩⟩ from Subtype.ext (hto n ⟨x.1, hn⟩), hinv n]; simp
      right_inv := fun y ↦ Subtype.ext <| by
        obtain ⟨n, hn⟩ := hmemF y
        rw [show invF y = ⟨((g n).symm ⟨y.1, hn⟩ : K), (Subfield.mem_iSup_of_directed
          hE.directed_le).mpr ⟨n, ((g n).symm ⟨y.1, hn⟩).2⟩⟩ from Subtype.ext (hinv n ⟨y.1, hn⟩),
          hto n]; simp
      map_mul' := fun x y ↦ Subtype.ext <| by
        obtain ⟨m, hm⟩ := hmemE x; obtain ⟨n, hn⟩ := hmemE y
        have hxN := hE (le_max_left m n) hm; have hyN := hE (le_max_right m n) hn
        change (toF ⟨((⟨x.1, hxN⟩ * ⟨y.1, hyN⟩ : E (max m n)) : K), _⟩ : L) = _
        rw [hto (max m n), map_mul]
        change (g (max m n) ⟨x.1, hxN⟩ : L) * (g (max m n) ⟨y.1, hyN⟩ : L) = _
        rw [← hto (max m n) ⟨x.1, hxN⟩, ← hto (max m n) ⟨y.1, hyN⟩]; rfl
      map_add' := fun x y ↦ Subtype.ext <| by
        obtain ⟨m, hm⟩ := hmemE x; obtain ⟨n, hn⟩ := hmemE y
        have hxN := hE (le_max_left m n) hm; have hyN := hE (le_max_right m n) hn
        change (toF ⟨((⟨x.1, hxN⟩ + ⟨y.1, hyN⟩ : E (max m n)) : K), _⟩ : L) = _
        rw [hto (max m n), map_add]
        change (g (max m n) ⟨x.1, hxN⟩ : L) + (g (max m n) ⟨y.1, hyN⟩ : L) = _
        rw [← hto (max m n) ⟨x.1, hxN⟩, ← hto (max m n) ⟨y.1, hyN⟩]; rfl }

/-- Evaluation of `subfieldRingEquivISupNat` on an element from stage `n`. -/
@[simp] theorem subfieldRingEquivISupNat_apply
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (E : ℕ → Subfield K) (F : ℕ → Subfield L) (hE : Monotone E) (hF : Monotone F)
    (g : ∀ n, E n ≃+* F n)
    (hcompat : ∀ n (x : E n), (g (n + 1) ⟨x.1, hE (Nat.le_succ n) x.2⟩ : L) = (g n x : L))
    (n : ℕ) (x : E n) :
    (subfieldRingEquivISupNat E F hE hF g hcompat
      ⟨x.1, (Subfield.mem_iSup_of_directed hE.directed_le).mpr ⟨n, x.2⟩⟩ : L) = (g n x : L) := by
  classical
  have hmemE : ∀ z : (⨆ k, E k : Subfield K), ∃ k, (z : K) ∈ E k :=
    fun z ↦ (Subfield.mem_iSup_of_directed hE.directed_le).mp z.2
  let z : (⨆ k, E k : Subfield K) :=
    ⟨x.1, (Subfield.mem_iSup_of_directed hE.directed_le).mpr ⟨n, x.2⟩⟩
  exact (ringEquiv_compat_le E F hE g hcompat (le_max_left (Classical.choose (hmemE z)) n)
    ⟨x.1, Classical.choose_spec (hmemE z)⟩).symm.trans
    (ringEquiv_compat_le E F hE g hcompat (le_max_right _ n) x)

/-- The union of a countable increasing chain of countable subfields is countable. -/
theorem countable_iSup_nat {K : Type u} [_root_.Field K] (E : ℕ → Subfield K)
    (hE : Monotone E) (hc : ∀ n, Countable (E n)) : Countable (⨆ n, E n : Subfield K) := by
  classical
  have hmem : ∀ x : (⨆ n, E n : Subfield K), ∃ n, (x : K) ∈ E n :=
    fun x ↦ (Subfield.mem_iSup_of_directed hE.directed_le).mp x.2
  exact Function.Injective.countable
    (f := fun x : (⨆ n, E n : Subfield K) ↦
      (⟨Classical.choose (hmem x), ⟨x.1, Classical.choose_spec (hmem x)⟩⟩ : Σ n, E n))
    fun _ _ h ↦ Subtype.ext (congrArg (fun p : Σ n, E n ↦ (p.2 : K)) h)

/-- Every nonzero element of a coefficient subfield `kA ⊆ A` has valuation `1`. -/
theorem valuation_eq_one_of_mem_coeffField {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} {kA : Subfield K} (hkA : (kA : Set K) ⊆ A)
    {c : K} (hc : c ∈ kA) (hc0 : c ≠ 0) : A.valuation c = 1 := by
  have h2 := (A.valuation_le_one_iff c⁻¹).mpr (hkA (kA.inv_mem hc))
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hc0))] at h2
  exact le_antisymm ((A.valuation_le_one_iff c).mpr (hkA hc)) h2

/-- A simple field adjunction `C(t)` is contained in any subfield `M` containing `C` and `t`. -/
theorem adjoin_subfield_le {R : Type*} [_root_.Field R] {C M : Subfield R} {t : R}
    (hCM : C ≤ M) (ht : t ∈ M) : (IntermediateField.adjoin C ({t} : Set R)).toSubfield ≤ M := by
  let M' : IntermediateField C R :=
    { carrier := M, mul_mem' := M.mul_mem', one_mem' := M.one_mem', add_mem' := M.add_mem'
      zero_mem' := M.zero_mem', inv_mem' := M.inv_mem', algebraMap_mem' := fun c ↦ hCM c.2 }
  exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ht) :
    IntermediateField.adjoin C {t} ≤ M')

/-- If two ring isomorphisms `f'` and `ek'` agree on `C` and on `t`, they agree on `C(t)`. -/
theorem extend_eq_on_coeff_adjoin {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {kA : Subfield K} {kB : Subfield L} {kE' : ElemSub kA} {kF' : ElemSub kB}
    (ek' : elemSubToSubfield kE' ≃+* elemSubToSubfield kF')
    {E' : Subfield K} {F' : Subfield L} (f' : E' ≃+* F')
    {C : Subfield kA} (hCk : C ≤ elemSubToSubfield kE') (hCE' : ∀ c : C, (c.1 : K) ∈ E')
    {t : elemSubToSubfield kE'} (htE' : (t.1 : K) ∈ E')
    (hC_eq : ∀ c : C, (f' ⟨c.1.1, hCE' c⟩ : L) = (ek' ⟨c.1, hCk c.2⟩).1.1)
    (ht_eq : (f' ⟨t.1.1, htE'⟩ : L) = (ek' t).1.1)
    {c : kA} (hc : c ∈ IntermediateField.adjoin C ({t.1} : Set kA))
    (hcE' : (c : K) ∈ E') (hck : c ∈ elemSubToSubfield kE') :
    (f' ⟨c.1, hcE'⟩ : L) = (ek' ⟨c, hck⟩).1.1 := by
  let S : IntermediateField C kA :=
    { carrier := {x | ∃ (hxE : (x : K) ∈ E') (hxk : x ∈ elemSubToSubfield kE'),
        (f' ⟨x.1, hxE⟩ : L) = (ek' ⟨x, hxk⟩).1.1}
      mul_mem' := fun {a b} ⟨haE, hak, ha⟩ ⟨hbE, hbk, hb⟩ ↦
        ⟨E'.mul_mem haE hbE, (elemSubToSubfield kE').mul_mem hak hbk, by
          change (f' (⟨a.1, haE⟩ * ⟨b.1, hbE⟩) : L) = _; rw [map_mul]
          change (f' ⟨a.1, haE⟩ : L) * (f' ⟨b.1, hbE⟩ : L) = _; rw [ha, hb]
          exact (congrArg (fun z : elemSubToSubfield kF' ↦ (z.1 : L))
            (map_mul ek' ⟨a, hak⟩ ⟨b, hbk⟩)).symm⟩
      one_mem' := ⟨E'.one_mem, (elemSubToSubfield kE').one_mem,
        by change (f' 1 : L) = (ek' 1).1.1; simp⟩
      add_mem' := fun {a b} ⟨haE, hak, ha⟩ ⟨hbE, hbk, hb⟩ ↦
        ⟨E'.add_mem haE hbE, (elemSubToSubfield kE').add_mem hak hbk, by
          change (f' (⟨a.1, haE⟩ + ⟨b.1, hbE⟩) : L) = _; rw [map_add]
          change (f' ⟨a.1, haE⟩ : L) + (f' ⟨b.1, hbE⟩ : L) = _; rw [ha, hb]
          exact (congrArg (fun z : elemSubToSubfield kF' ↦ (z.1 : L))
            (map_add ek' ⟨a, hak⟩ ⟨b, hbk⟩)).symm⟩
      zero_mem' := ⟨E'.zero_mem, (elemSubToSubfield kE').zero_mem,
        by change (f' 0 : L) = (ek' 0).1.1; simp⟩
      inv_mem' := fun {a} ⟨haE, hak, ha⟩ ↦
        ⟨E'.inv_mem haE, (elemSubToSubfield kE').inv_mem hak, by
          change (f' (⟨a.1, haE⟩⁻¹) : L) = _; rw [map_inv₀]
          change (f' ⟨a.1, haE⟩ : L)⁻¹ = _; rw [ha]
          exact (congrArg (fun z : elemSubToSubfield kF' ↦ (z.1 : L))
            (map_inv₀ ek' ⟨a, hak⟩)).symm⟩
      algebraMap_mem' := fun a ↦ ⟨hCE' a, hCk a.2, hC_eq a⟩ }
  obtain ⟨_, _, h⟩ := (IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr ⟨htE', t.2, ht_eq⟩) : IntermediateField.adjoin C {t.1} ≤ S) hc
  exact h

/-- Evaluating a polynomial over `C` at `t` lies in `C(t)`. -/
theorem aeval_mem_adjoin_single {R : Type*} [_root_.Field R] {C : Subfield R} {t : R}
    (P : C[X]) : aeval t P ∈ IntermediateField.adjoin C ({t} : Set R) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (IntermediateField.adjoin C {t}).add_mem hp hq
  | monomial n b =>
    rw [aeval_monomial]
    exact (IntermediateField.adjoin C {t}).mul_mem (IntermediateField.algebraMap_mem _ b)
      (pow_mem (IntermediateField.subset_adjoin C {t} (Set.mem_singleton t)) n)

end Helpers

/-! ### 2. Partial Isomorphism State and Algebraic Residue-Extension Step -/

section BackAndForthAlg

/-- A partial valued-field isomorphism between countable Henselian divisible subfields `E ⊆ K` and
`F ⊆ L`, compatible with elementary substructures `kE ⪯ kA` and `kF ⪯ kB` of chosen coefficient
fields mapping onto the residue fields of `A ∩ E` and `B ∩ F`. -/
structure PartialIso {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (A : ValuationSubring K) (B : ValuationSubring L)
    (kA : Subfield K) (kB : Subfield L) where
  /-- Source countable Henselian divisible subfield of `K`. -/
  E : Subfield K
  /-- Target countable Henselian divisible subfield of `L`. -/
  F : Subfield L
  /-- Valuation-preserving ring isomorphism between `E` and `F`. -/
  f : E ≃+* F
  /-- Countability of `E`. -/
  cnt : Countable E
  /-- Compatibility of `f` with the induced valuation subrings. -/
  val : (B.comap F.subtype).comap f.toRingHom = A.comap E.subtype
  /-- Henselianity of `A ∩ E`. -/
  hens : HenselianLocalRing (A.comap E.subtype)
  /-- Divisibility of the value group of `A ∩ E`. -/
  div : (A.comap E.subtype).IsDivisibleValueGroup
  /-- Elementary substructure of the coefficient field `kA`. -/
  kE : ElemSub kA
  /-- Elementary substructure of the coefficient field `kB`. -/
  kF : ElemSub kB
  /-- Containment of `kE` in `E`. -/
  hE : ∀ c : elemSubToSubfield kE, (c.1 : K) ∈ E
  /-- Containment of `kF` in `F`. -/
  hF : ∀ d : elemSubToSubfield kF, (d.1 : L) ∈ F
  /-- Ring isomorphism between `kE` and `kF`. -/
  ek : elemSubToSubfield kE ≃+* elemSubToSubfield kF
  /-- Agreement of `f` and `ek` on `kE`. -/
  hfe : ∀ c : elemSubToSubfield kE, (f ⟨c.1.1, hE c⟩ : L) = (ek c).1.1
  /-- Surjectivity of `kE` onto the residue field of `A ∩ E`. -/
  hres : ∀ z : E, (z : K) ∈ A → ∃ c : elemSubToSubfield kE, A.valuation ((z : K) - c.1.1) < 1

namespace PartialIso

variable {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
  {A : ValuationSubring K} {B : ValuationSubring L} {kA : Subfield K} {kB : Subfield L}

/-- Extension order on `PartialIso`: `t₂` extends `t₁` on both subfields,
elementary coefficient substructures, and the partial isomorphism. -/
def le (t₁ t₂ : PartialIso A B kA kB) : Prop :=
  ∃ (hE : t₁.E ≤ t₂.E), t₁.F ≤ t₂.F ∧ t₁.kE ≤ t₂.kE ∧ t₁.kF ≤ t₂.kF ∧
    ∀ x : t₁.E, (t₂.f ⟨x.1, hE x.2⟩ : L) = (t₁.f x : L)

/-- Characterization of `PartialIso.le`. -/
theorem le_iff {t₁ t₂ : PartialIso A B kA kB} :
    t₁.le t₂ ↔ ∃ (hE : t₁.E ≤ t₂.E), t₁.F ≤ t₂.F ∧ t₁.kE ≤ t₂.kE ∧ t₁.kF ≤ t₂.kF ∧
      ∀ x : t₁.E, (t₂.f ⟨x.1, hE x.2⟩ : L) = (t₁.f x : L) := Iff.rfl

end PartialIso

/-- Intermediate state during the countable residue-field enlargement step, tracking a subfield
`C ≤ kE'` that maps onto the residue field of `A ∩ E` while preserving the value group of `E₀`. -/
structure ResState {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (A : ValuationSubring K) (B : ValuationSubring L)
    (kA : Subfield K) (kB : Subfield L)
    (kE' : ElemSub kA) (kF' : ElemSub kB)
    (ek' : elemSubToSubfield kE' ≃+* elemSubToSubfield kF')
    (E₀ : Subfield K) where
  /-- Current countable Henselian subfield of `K`. -/
  E : Subfield K
  /-- Current countable Henselian subfield of `L`. -/
  F : Subfield L
  /-- Valuation-preserving ring isomorphism `E ≃+* F`. -/
  f : E ≃+* F
  /-- Current coefficient subfield `C ≤ kE'`. -/
  C : Subfield kA
  /-- Countability of `E`. -/
  cnt : Countable E
  /-- Compatibility of `f` with the induced valuation subrings. -/
  val : (B.comap F.subtype).comap f.toRingHom = A.comap E.subtype
  /-- Henselianity of `A ∩ E`. -/
  hens : HenselianLocalRing (A.comap E.subtype)
  /-- Value-group preservation relative to `E₀`. -/
  sameVal : ∀ z : E, ∃ x : E₀, A.valuation (z : K) = A.valuation (x : K)
  /-- Inclusion `C ≤ kE'`. -/
  hCk : C ≤ elemSubToSubfield kE'
  /-- Inclusion `C ⊆ E`. -/
  hCE : ∀ c : C, (c.1 : K) ∈ E
  /-- Agreement of `f` and `ek'` on `C`. -/
  hfe : ∀ c : C, (f ⟨c.1.1, hCE c⟩ : L) = (ek' ⟨c.1, hCk c.2⟩).1.1
  /-- Surjectivity of `C` onto the residue field of `A ∩ E`. -/
  hres : ∀ z : E, (z : K) ∈ A → ∃ c : C, A.valuation ((z : K) - c.1.1) < 1

/-- Ring isomorphism between a coefficient subfield `C ⊆ E ∩ kA` and `ResidueField (A ∩ E)`. -/
noncomputable def coeffSubfieldResEquiv {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} {kA : Subfield K} (hkA : (kA : Set K) ⊆ A)
    {E : Subfield K} {C : Subfield kA} (hCE : ∀ c : C, (c.1 : K) ∈ E)
    (hres : ∀ z : E, (z : K) ∈ A → ∃ c : C, A.valuation ((z : K) - c.1.1) < 1) :
    C ≃+* ResidueField (A.comap E.subtype) := by
  let A₀ : ValuationSubring E := A.comap E.subtype
  let inclA : C →+* A₀ :=
    { toFun := fun c ↦ ⟨⟨c.1.1, hCE c⟩, hkA c.1.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine RingEquiv.ofBijective ((residue A₀).comp inclA)
    ⟨((residue A₀).comp inclA).injective, fun r ↦ ?_⟩
  obtain ⟨z, rfl⟩ := residue_surjective r; obtain ⟨c, hc⟩ := hres z.1 z.2; refine ⟨c, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    ← coe_mem_nonunits_iff, A₀.mem_nonunits_iff]
  change (A.comap E.subtype).valuation (⟨c.1.1, hCE c⟩ - z.1) < 1
  simpa using (valuation_lt_iff_of_comap_eq (rfl : A.comap E.subtype = A.comap E.subtype)
    (x := ⟨c.1.1, hCE c⟩ - z.1) (y := 1)).mpr (by
      rw [map_sub, map_one, ← Valuation.map_neg, neg_sub]; exact hc)

/-- Evaluation formula for `coeffSubfieldResEquiv`. -/
@[simp] theorem coeffSubfieldResEquiv_apply {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} {kA : Subfield K} (hkA : (kA : Set K) ⊆ A)
    {E : Subfield K} {C : Subfield kA} (hCE : ∀ c : C, (c.1 : K) ∈ E)
    (hres : ∀ z : E, (z : K) ∈ A → ∃ c : C, A.valuation ((z : K) - c.1.1) < 1) (c : C) :
    coeffSubfieldResEquiv hkA hCE hres c =
      residue (A.comap E.subtype) ⟨⟨c.1.1, hCE c⟩, hkA c.1.2⟩ := by
  unfold coeffSubfieldResEquiv
  exact RingEquiv.ofBijective_apply _ _ c

private noncomputable def adjoinRootEquivOfRingEquiv
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {E : Subfield K} {F : Subfield L} (f : E ≃+* F)
    {P_E : E[X]} (hPE_irr : Irreducible P_E)
    {tK : K} {tL : L} (hPE_root : aeval tK P_E = 0)
    (hPF_root : aeval tL (P_E.map f.toRingHom) = 0) :
    { f' : (IntermediateField.adjoin E ({tK} : Set K)).toSubfield ≃+*
        (IntermediateField.adjoin F ({tL} : Set L)).toSubfield //
      (∀ x : E, (f' ⟨x.1, IntermediateField.algebraMap_mem _ x⟩ : L) = (f x : L)) ∧
      (f' ⟨tK, IntermediateField.subset_adjoin E {tK} (Set.mem_singleton tK)⟩ : L) = tL } := by
  classical
  let P_F : F[X] := P_E.map f.toRingHom
  let EK := IntermediateField.adjoin E ({tK} : Set K)
  let FL := IntermediateField.adjoin F ({tL} : Set L)
  have htK_mem : tK ∈ EK := IntermediateField.subset_adjoin E {tK} (Set.mem_singleton tK)
  have htL_mem : tL ∈ FL := IntermediateField.subset_adjoin F {tL} (Set.mem_singleton tL)
  have hPF_irr : Irreducible P_F :=
    (MulEquiv.irreducible_iff (f := (mapEquiv f).toMulEquiv)).mpr hPE_irr
  have _ : Fact (Irreducible P_E) := ⟨hPE_irr⟩; have _ : Fact (Irreducible P_F) := ⟨hPF_irr⟩
  have hPE_EK : P_E.eval₂ (Algebra.ofId E EK).toRingHom (⟨tK, htK_mem⟩ : EK) = 0 := by
    apply Subtype.ext
    change EK.val.toRingHom (P_E.eval₂ (Algebra.ofId E EK).toRingHom ⟨tK, htK_mem⟩) = 0
    rw [hom_eval₂]
    exact hPE_root
  have hPF_FL : P_F.eval₂ (Algebra.ofId F FL).toRingHom (⟨tL, htL_mem⟩ : FL) = 0 := by
    apply Subtype.ext
    change FL.val.toRingHom (P_F.eval₂ (Algebra.ofId F FL).toRingHom ⟨tL, htL_mem⟩) = 0
    rw [hom_eval₂]
    exact hPF_root
  let φK : AdjoinRoot P_E →ₐ[E] EK :=
    AdjoinRoot.liftAlgHom P_E (Algebra.ofId E EK) ⟨tK, htK_mem⟩ hPE_EK
  let φL : AdjoinRoot P_F →ₐ[F] FL :=
    AdjoinRoot.liftAlgHom P_F (Algebra.ofId F FL) ⟨tL, htL_mem⟩ hPF_FL
  let eK : AdjoinRoot P_E ≃ₐ[E] EK := AlgEquiv.ofBijective φK ⟨φK.injective, fun z ↦ by
    obtain ⟨_, ⟨a, ha⟩, hweq⟩ := (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      ⟨⟨tK, htK_mem⟩, ⟨AdjoinRoot.root P_E,
        AdjoinRoot.liftAlgHom_root P_E (Algebra.ofId E EK) ⟨tK, htK_mem⟩ hPE_EK⟩, rfl⟩) :
      EK ≤ φK.fieldRange.map EK.val) z.2
    exact ⟨a, Subtype.ext (ha.symm ▸ hweq)⟩⟩
  let eL : AdjoinRoot P_F ≃ₐ[F] FL := AlgEquiv.ofBijective φL ⟨φL.injective, fun z ↦ by
    obtain ⟨_, ⟨a, ha⟩, hweq⟩ := (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      ⟨⟨tL, htL_mem⟩, ⟨AdjoinRoot.root P_F,
        AdjoinRoot.liftAlgHom_root P_F (Algebra.ofId F FL) ⟨tL, htL_mem⟩ hPF_FL⟩, rfl⟩) :
      FL ≤ φL.fieldRange.map FL.val) z.2
    exact ⟨a, Subtype.ext (ha.symm ▸ hweq)⟩⟩
  let ψ1 : AdjoinRoot P_E →+* AdjoinRoot P_F :=
    AdjoinRoot.lift ((AdjoinRoot.of P_F).comp f.toRingHom) (AdjoinRoot.root P_F)
      (by rw [← eval₂_map]; exact AdjoinRoot.eval₂_root P_F)
  let ψ2 : AdjoinRoot P_F →+* AdjoinRoot P_E :=
    AdjoinRoot.lift ((AdjoinRoot.of P_E).comp f.symm.toRingHom) (AdjoinRoot.root P_E)
      (by rw [← eval₂_map, show P_F.map f.symm.toRingHom = P_E by rw [map_map]; simp]
          exact AdjoinRoot.eval₂_root P_E)
  let e12 : AdjoinRoot P_E ≃+* AdjoinRoot P_F :=
    { toFun := ψ1, invFun := ψ2, map_mul' := ψ1.map_mul, map_add' := ψ1.map_add
      left_inv := fun a ↦ by
        obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective a
        induction Q using Polynomial.induction_on' with
        | add _ _ hp hq => simp only [map_add, hp, hq]
        | monomial n c =>
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
          simp only [map_mul, map_pow, ψ1, ψ2, AdjoinRoot.lift_of, AdjoinRoot.lift_root,
            RingHom.comp_apply]
          congr 2; exact f.symm_apply_apply c
      right_inv := fun b ↦ by
        obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective b
        induction Q using Polynomial.induction_on' with
        | add _ _ hp hq => simp only [map_add, hp, hq]
        | monomial n c =>
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
          simp only [map_mul, map_pow, ψ1, ψ2, AdjoinRoot.lift_of, AdjoinRoot.lift_root,
            RingHom.comp_apply]
          congr 2; exact f.apply_symm_apply c }
  let f' : EK.toSubfield ≃+* FL.toSubfield := eK.symm.toRingEquiv.trans (e12.trans eL.toRingEquiv)
  refine ⟨f', fun x ↦ ?_, ?_⟩
  · have h1 : eK.symm ⟨x.1, IntermediateField.algebraMap_mem EK x⟩ = AdjoinRoot.of P_E x :=
      eK.injective (by rw [eK.apply_symm_apply]; exact (eK.commutes x).symm)
    change (eL (ψ1 (eK.symm ⟨x.1, IntermediateField.algebraMap_mem EK x⟩)) : L) = (f x : L)
    rw [h1]; simp only [ψ1, AdjoinRoot.lift_of, RingHom.comp_apply]
    exact congrArg Subtype.val (eL.commutes (f x))
  · have hKroot : eK (AdjoinRoot.root P_E) = ⟨tK, htK_mem⟩ :=
      AdjoinRoot.liftAlgHom_root P_E (Algebra.ofId E EK) ⟨tK, htK_mem⟩ hPE_EK
    have hLroot : eL (AdjoinRoot.root P_F) = ⟨tL, htL_mem⟩ :=
      AdjoinRoot.liftAlgHom_root P_F (Algebra.ofId F FL) ⟨tL, htL_mem⟩ hPF_FL
    have h1 : eK.symm ⟨tK, htK_mem⟩ = AdjoinRoot.root P_E :=
      eK.injective (by rw [eK.apply_symm_apply, hKroot])
    change (eL (ψ1 (eK.symm ⟨tK, htK_mem⟩)) : L) = tL
    rw [h1]; simp only [ψ1, AdjoinRoot.lift_root]; exact congrArg Subtype.val hLroot

private lemma finrank_ringEquiv_toAlgebra {F₁ F₂ V : Type*} [_root_.Field F₁] [_root_.Field F₂]
    [_root_.CommRing V] [Algebra F₁ V] [FiniteDimensional F₁ V] (e : F₁ ≃+* F₂) :
    let _ : Algebra F₂ V := ((algebraMap F₁ V).comp e.symm.toRingHom).toAlgebra
    Module.finrank F₂ V = Module.finrank F₁ V := by
  intro _
  let b := Module.finBasis F₁ V
  let b₂ : Module.Basis (Fin (Module.finrank F₁ V)) F₂ V := Module.Basis.ofRepr
    { toFun := fun v ↦ (b.repr v).mapRange e (map_zero e)
      invFun := fun f ↦ b.repr.symm (f.mapRange e.symm (map_zero e.symm))
      left_inv := fun v ↦ by
        dsimp only
        have h : ((b.repr v).mapRange e (map_zero e)).mapRange e.symm (map_zero e.symm) =
            b.repr v := by ext i; simp
        rw [h, b.repr.symm_apply_apply]
      right_inv := fun f ↦ by dsimp only; rw [b.repr.apply_symm_apply]; ext i; simp
      map_add' := fun x y ↦ by rw [map_add]; ext i; simp
      map_smul' := fun r x ↦ by
        ext i
        change e (b.repr (r • x) i) = r * e (b.repr x i)
        rw [Algebra.smul_def]
        change e (b.repr (algebraMap F₁ V (e.symm r) * x) i) = _
        rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          map_mul, e.apply_symm_apply] }
  rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin]

private lemma res_step_alg_residue_deg {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} {kA : Subfield K} (hkA : (kA : Set K) ⊆ A)
    {E : Subfield K} {C : Subfield kA} (hCE : ∀ c : C, (c.1 : K) ∈ E)
    (hres : ∀ z : E, (z : K) ∈ A → ∃ c : C, A.valuation ((z : K) - c.1.1) < 1)
    {t : kA} (ht_int : IsIntegral C t)
    [FiniteDimensional E (IntermediateField.adjoin E ({(t : K)} : Set K))]
    [(A.comap E.subtype).valuation.HasExtension
      (A.comap (IntermediateField.adjoin E ({(t : K)} : Set K)).val.toRingHom).valuation] :
    (minpoly C t).natDegree ≤
      (A.comap E.subtype).residueDegree
        (A.comap (IntermediateField.adjoin E ({(t : K)} : Set K)).val.toRingHom) ∧
    ((A.comap E.subtype).residueDegree
        (A.comap (IntermediateField.adjoin E ({(t : K)} : Set K)).val.toRingHom) =
        (minpoly C t).natDegree →
      ∀ z : (IntermediateField.adjoin E ({(t : K)} : Set K)).toSubfield, (z : K) ∈ A →
        ∃ c : (IntermediateField.adjoin C ({t} : Set kA)).toSubfield,
          A.valuation ((z : K) - c.1.1) < 1) := by
  classical
  let EK := IntermediateField.adjoin E ({(t : K)} : Set K)
  let KC := IntermediateField.adjoin C ({t} : Set kA)
  have htK_mem : (t : K) ∈ EK :=
    IntermediateField.subset_adjoin E ({(t : K)} : Set K) (Set.mem_singleton (t : K))
  have hEE' : E ≤ EK.toSubfield := fun x hx ↦ IntermediateField.algebraMap_mem EK ⟨x, hx⟩
  let A₀ : ValuationSubring E := A.comap E.subtype
  let A' : ValuationSubring EK := A.comap EK.val.toRingHom
  have hKC_E' : ∀ c : KC, (c.1 : K) ∈ EK.toSubfield := fun c ↦
    adjoin_subfield_le (M := EK.toSubfield.comap kA.subtype)
      (fun a ha ↦ hEE' (hCE ⟨a, ha⟩)) htK_mem c.2
  let eC : C ≃+* ResidueField A₀ := coeffSubfieldResEquiv hkA hCE hres
  let ιKC : KC →+* ResidueField A' :=
    { toFun := fun c ↦ residue A' ⟨⟨c.1.1, hKC_E' c⟩, hkA c.1.2⟩
      map_one' := map_one _, map_zero' := map_zero _
      map_mul' := fun a b ↦
        map_mul (residue A') ⟨⟨a.1.1, hKC_E' a⟩, hkA a.1.2⟩ ⟨⟨b.1.1, hKC_E' b⟩, hkA b.1.2⟩
      map_add' := fun a b ↦
        map_add (residue A') ⟨⟨a.1.1, hKC_E' a⟩, hkA a.1.2⟩ ⟨⟨b.1.1, hKC_E' b⟩, hkA b.1.2⟩ }
  let _ : Algebra (ResidueField A₀) KC := ((algebraMap C KC).comp eC.symm.toRingHom).toAlgebra
  have _ : FiniteDimensional C KC := IntermediateField.adjoin.finiteDimensional ht_int
  have hKC_fin : Module.finrank (ResidueField A₀) KC = (minpoly C t).natDegree :=
    (finrank_ringEquiv_toAlgebra (V := KC) eC).trans (IntermediateField.adjoin.finrank ht_int)
  have _ : FiniteDimensional (ResidueField A₀) KC :=
    Module.finite_of_finrank_pos (hKC_fin.symm ▸ minpoly.natDegree_pos ht_int)
  let ιLin : KC →ₗ[ResidueField A₀] ResidueField A' :=
    { toFun := ιKC, map_add' := ιKC.map_add
      map_smul' := fun r c ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul]; congr 1
        obtain ⟨a, rfl⟩ := eC.surjective r
        have heCa : eC a = residue A₀ ⟨⟨a.1.1, hCE a⟩, hkA a.1.2⟩ :=
          coeffSubfieldResEquiv_apply hkA hCE hres a
        have harg : (algebraMap (ResidueField A₀) KC) (eC a) = algebraMap C KC a := by
          change algebraMap C KC (eC.symm (eC a)) = _; rw [eC.symm_apply_apply]
        rw [harg, heCa]
        exact (ResidueField.algebraMap_residue (⟨⟨a.1.1, hCE a⟩, hkA a.1.2⟩ : A₀)).symm }
  have _ : FiniteDimensional (ResidueField A₀) (ResidueField A') :=
    A₀.finiteDimensional_residueField A'
  refine ⟨?_, fun hf_eq z hzA ↦ ?_⟩
  · rw [A₀.residueDegree_def, ← hKC_fin]
    exact LinearMap.finrank_le_finrank_of_injective (f := ιLin) ιKC.injective
  · have hι_surj : Function.Surjective ιLin :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hKC_fin.trans (hf_eq.symm.trans (A₀.residueDegree_def (B := A'))))).mp ιKC.injective
    obtain ⟨c, hc⟩ := hι_surj (residue A' ⟨⟨z.1, z.2⟩, hzA⟩); refine ⟨⟨c.1, c.2⟩, ?_⟩
    have hsub : (⟨⟨c.1.1, hKC_E' c⟩, hkA c.1.2⟩ - ⟨⟨z.1, z.2⟩, hzA⟩ : A') ∈ maximalIdeal A' := by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]; exact hc
    have hlt' : A'.valuation ((⟨c.1.1, hKC_E' c⟩ : EK) - ⟨z.1, z.2⟩) < A'.valuation 1 := by
      rw [map_one]
      exact (A'.mem_nonunits_iff).mp (coe_mem_nonunits_iff.mpr hsub)
    have hlt := (valuation_lt_iff_of_comap_eq (rfl : A.comap EK.val.toRingHom = A')
      (x := (⟨c.1.1, hKC_E' c⟩ : EK) - ⟨z.1, z.2⟩) (y := 1)).mp hlt'
    rw [map_sub, map_one, ← Valuation.map_neg, neg_sub] at hlt; exact hlt

private lemma res_step_alg_invariants {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} {kA : Subfield K} (hkA : (kA : Set K) ⊆ A)
    {E : Subfield K} {C : Subfield kA} (hCE : ∀ c : C, (c.1 : K) ∈ E)
    (hres : ∀ z : E, (z : K) ∈ A → ∃ c : C, A.valuation ((z : K) - c.1.1) < 1)
    {t : kA} (ht_int : IsIntegral C t) (inclE : C →+* E) (hincl : ∀ c : C, (inclE c : K) = c.1.1)
    [FiniteDimensional E (IntermediateField.adjoin E ({(t : K)} : Set K))]
    [(A.comap E.subtype).valuation.HasExtension
      (A.comap (IntermediateField.adjoin E ({(t : K)} : Set K)).val.toRingHom).valuation] :
    (A.comap E.subtype).ramificationIndex
      (A.comap (IntermediateField.adjoin E ({(t : K)} : Set K)).val.toRingHom) = 1 ∧
    (minpoly C t).map inclE = minpoly E (t : K) ∧
    ∀ z : (IntermediateField.adjoin E ({(t : K)} : Set K)).toSubfield, (z : K) ∈ A →
      ∃ c : (IntermediateField.adjoin C ({t} : Set kA)).toSubfield,
        A.valuation ((z : K) - c.1.1) < 1 := by
  classical
  let EK := IntermediateField.adjoin E ({(t : K)} : Set K)
  let P : C[X] := minpoly C t; have hPm : P.Monic := minpoly.monic ht_int
  let P_E : E[X] := P.map inclE
  have hPmE : P_E.Monic := hPm.map inclE
  have hcomp : (algebraMap E K).comp inclE = kA.subtype.comp (algebraMap C kA) := by
    ext c; exact hincl c
  have hPE_root : aeval (t : K) P_E = 0 := by
    rw [aeval_def, eval₂_map, hcomp, show (t : K) = kA.subtype t from rfl,
      ← hom_eval₂, ← aeval_def, minpoly.aeval C t, map_zero]
  have htK_int : IsIntegral E (t : K) := ⟨P_E, hPmE, hPE_root⟩
  have hfin_le : Module.finrank E EK ≤ P.natDegree := by
    rw [IntermediateField.adjoin.finrank htK_int]
    exact (natDegree_le_of_dvd (minpoly.dvd E (t : K) hPE_root)
      hPmE.ne_zero).trans_eq (natDegree_map_eq_of_injective inclE.injective P)
  let A₀ : ValuationSubring E := A.comap E.subtype
  let A' : ValuationSubring EK := A.comap EK.val.toRingHom
  obtain ⟨hres_ge, hres_of_eq⟩ := res_step_alg_residue_deg hkA hCE hres ht_int
  have hfund := A₀.ramificationIndex_mul_residueDegree_le_finrank (B := A')
  have he_ge : 1 ≤ A₀.ramificationIndex A' := A₀.one_le_ramificationIndex (B := A')
  have hPdeg_pos : 0 < P.natDegree := minpoly.natDegree_pos ht_int
  have hle : A₀.ramificationIndex A' * A₀.residueDegree A' ≤ P.natDegree := hfund.trans hfin_le
  have h1 : A₀.ramificationIndex A' * P.natDegree ≤ 1 * P.natDegree := by
    rw [one_mul]; exact (Nat.mul_le_mul_left _ hres_ge).trans hle
  have he_eq : A₀.ramificationIndex A' = 1 :=
    le_antisymm (Nat.le_of_mul_le_mul_right h1 hPdeg_pos) he_ge
  have hf_eq : A₀.residueDegree A' = P.natDegree :=
    le_antisymm (by rwa [he_eq, one_mul] at hle) hres_ge
  have hfin_eq : Module.finrank E EK = P.natDegree :=
    le_antisymm hfin_le (by rwa [he_eq, hf_eq, one_mul] at hfund)
  have hPE_eq : P_E = minpoly E (t : K) := by
    obtain ⟨Q, hQ⟩ := minpoly.dvd E (t : K) hPE_root
    have hQ0 : Q ≠ 0 := fun h0 ↦ hPmE.ne_zero (by rw [hQ, h0, mul_zero])
    have hdeg : (minpoly E (t : K)).natDegree = P_E.natDegree := by
      rw [← IntermediateField.adjoin.finrank htK_int, hfin_eq,
        natDegree_map_eq_of_injective inclE.injective]
    have hQd0 : Q.natDegree = 0 := by
      have h1 := congrArg natDegree hQ
      rw [natDegree_mul (minpoly.ne_zero htK_int) hQ0] at h1; omega
    have hQ1 : Q = 1 := by
      rw [eq_C_of_natDegree_eq_zero hQd0]
      have hlc := congrArg leadingCoeff hQ
      rw [hPmE.leadingCoeff, leadingCoeff_mul, (minpoly.monic htK_int).leadingCoeff,
        one_mul, eq_C_of_natDegree_eq_zero hQd0, leadingCoeff_C] at hlc
      rw [← hlc, map_one]
    rw [hQ, hQ1, mul_one]
  exact ⟨he_eq, hPE_eq, hres_of_eq hf_eq⟩

/-- Algebraic single-element residue extension step: adjoining an element `t ∈ kE'` integral over
`st.C` extends `st` to a new `ResState` preserving the value group and Henselianity. -/
theorem exists_resState_extend_alg {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    {kA : Subfield K} {kB : Subfield L} (hkA : (kA : Set K) ⊆ A)
    {kE' : ElemSub kA} {kF' : ElemSub kB}
    {ek' : elemSubToSubfield kE' ≃+* elemSubToSubfield kF'} {E₀ : Subfield K}
    (st : ResState A B kA kB kE' kF' ek' E₀) (t : elemSubToSubfield kE')
    (ht_int : IsIntegral st.C t.1) :
    ∃ (st' : ResState A B kA kB kE' kF' ek' E₀) (hEE' : st.E ≤ st'.E),
      st.F ≤ st'.F ∧ st.C ≤ st'.C ∧ t.1 ∈ st'.C ∧
      ∀ x : st.E, (st'.f ⟨x.1, hEE' x.2⟩ : L) = (st.f x : L) := by
  classical
  have _ : Countable st.E := st.cnt
  let tK : K := t.1.1; let tL : L := (ek' t).1.1
  let C' : Subfield kA := (IntermediateField.adjoin st.C ({t.1} : Set kA)).toSubfield
  have hCC' : st.C ≤ C' := fun c hc ↦
    IntermediateField.algebraMap_mem (IntermediateField.adjoin st.C {t.1}) (⟨c, hc⟩ : st.C)
  have htC' : t.1 ∈ C' := IntermediateField.subset_adjoin st.C {t.1} (Set.mem_singleton t.1)
  have hC'_le : C' ≤ elemSubToSubfield kE' := adjoin_subfield_le st.hCk t.2
  let P : st.C[X] := minpoly st.C t.1
  let inclE : st.C →+* st.E :=
    { toFun := fun c ↦ ⟨c.1.1, st.hCE c⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let P_E : st.E[X] := P.map inclE; let P_F : st.F[X] := P_E.map st.f.toRingHom
  have hPE_root : aeval tK P_E = 0 := by
    rw [aeval_def, eval₂_map, show (algebraMap st.E K).comp inclE =
      kA.subtype.comp (algebraMap st.C kA) from rfl, show tK = kA.subtype t.1 from rfl,
      ← hom_eval₂, ← aeval_def, minpoly.aeval st.C t.1, map_zero]
  have hPF_root : aeval tL P_F = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map]
    let inclkE : st.C →+* elemSubToSubfield kE' := Subfield.inclusion st.hCk
    have hcomp : ((algebraMap st.F L).comp st.f.toRingHom).comp inclE =
        kB.subtype.comp ((elemSubToSubfield kF').subtype.comp (ek'.toRingHom.comp inclkE)) := by
      ext c; exact st.hfe c
    have hPt : P.eval₂ inclkE t = 0 := Subtype.ext <| by
      change (elemSubToSubfield kE').subtype (P.eval₂ inclkE t) = 0
      rw [hom_eval₂]
      exact minpoly.aeval st.C t.1
    rw [hcomp, show tL = kB.subtype ((elemSubToSubfield kF').subtype (ek'.toRingHom t)) from rfl,
      ← hom_eval₂, ← hom_eval₂, ← hom_eval₂, hPt, map_zero, map_zero, map_zero]
  let EK := IntermediateField.adjoin st.E ({tK} : Set K)
  let FL := IntermediateField.adjoin st.F ({tL} : Set L)
  let E' : Subfield K := EK.toSubfield; let F' : Subfield L := FL.toSubfield
  have htK_mem : tK ∈ EK := IntermediateField.subset_adjoin st.E {tK} (Set.mem_singleton tK)
  have hEE' : st.E ≤ E' := fun x hx ↦ IntermediateField.algebraMap_mem EK ⟨x, hx⟩
  have hFF' : st.F ≤ F' := fun y hy ↦ IntermediateField.algebraMap_mem FL ⟨y, hy⟩
  have htK_int : IsIntegral st.E tK := ⟨P_E, (minpoly.monic ht_int).map inclE, hPE_root⟩
  have _ : FiniteDimensional st.E EK := IntermediateField.adjoin.finiteDimensional htK_int
  let A₀ : ValuationSubring st.E := A.comap st.E.subtype
  let A' : ValuationSubring EK := A.comap EK.val.toRingHom
  have _ : A₀.valuation.HasExtension A'.valuation := hasExtension_of_comap_eq rfl
  have hC'_E' : ∀ c : C', (c.1 : K) ∈ E' := fun c ↦
    adjoin_subfield_le (M := E'.comap kA.subtype) (fun a ha ↦ hEE' (st.hCE ⟨a, ha⟩)) htK_mem c.2
  obtain ⟨he_eq, hPE_eq, hres'⟩ :=
    res_step_alg_invariants hkA st.hCE st.hres ht_int inclE (fun _ ↦ rfl)
  have hPE_irr : Irreducible P_E :=
    (show P_E = minpoly st.E tK from hPE_eq) ▸ minpoly.irreducible htK_int
  obtain ⟨f', hf'_E, hf'_t⟩ := adjoinRootEquivOfRingEquiv st.f hPE_irr hPE_root hPF_root
  have _ : HenselianLocalRing A₀ := st.hens
  have _ : Algebra.IsAlgebraic st.E EK := Algebra.IsAlgebraic.of_finite st.E EK
  have hval' : (B.comap F'.subtype).comap f'.toRingHom = A.comap E'.subtype := by
    let B' : ValuationSubring EK := (B.comap F'.subtype).comap f'.toRingHom
    have hB' : B' = A' := by
      refine ValuationSubring.eq_of_comap_eq (O := A₀) ?_ rfl
      ext x; change (f' ⟨x.1, hEE' x.2⟩ : L) ∈ B ↔ (x : K) ∈ A
      rw [hf'_E x]; exact SetLike.ext_iff.mp st.val x
    exact hB'
  have hH' : HenselianLocalRing A' := ValuationSubring.henselianLocalRing_of_comap_eq (O := A₀) rfl
  have hC'_f' : ∀ c : C', (f' ⟨c.1.1, hC'_E' c⟩ : L) = (ek' ⟨c.1, hC'_le c.2⟩).1.1 := fun c ↦
    extend_eq_on_coeff_adjoin ek' f' st.hCk (fun a ↦ hEE' (st.hCE a)) htK_mem
      (fun a ↦ (hf'_E ⟨a.1.1, st.hCE a⟩).trans (st.hfe a)) hf'_t c.2 (hC'_E' c) (hC'_le c.2)
  refine ⟨{
    E := E', F := F', f := f', C := C', cnt := countable_adjoin_singleton st.E tK, val := hval'
    hens := hH'
    hCk := hC'_le, hCE := hC'_E', hfe := hC'_f'
    sameVal := fun z ↦ by
      by_cases hz0 : z = 0; · exact ⟨0, by simp [hz0]⟩
      have hmem : Units.mk0 (A'.valuation z) (A'.valuation.ne_zero_iff.mpr hz0) ∈
          A'.valueGroupSubgroup st.E := by
        rw [(A₀.ramificationIndex_eq_one_iff (B := A')).mp he_eq]; trivial
      obtain ⟨x, _, hx⟩ := (A'.mem_valueGroupSubgroup_iff).mp hmem
      obtain ⟨x₀, hx₀⟩ := st.sameVal x
      exact ⟨x₀, ((valuation_eq_iff_of_comap_eq (rfl : A.comap E'.subtype = A')).mp hx.symm).trans
        hx₀⟩
    hres := hres' },
    hEE', hFF', hCC', htC', hf'_E⟩

end BackAndForthAlg

end PaperLib.FirstOrder.ValuedField
