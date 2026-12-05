module

public import PaperLib.AlgebraicTopology.CellComplex.CombinatorialComplex
public import PaperLib.GroupTheory.Quotient.BlanchfieldLyndon
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Data.Fintype.Card

/-!
# Combinatorial Twisted $H_2$-Nonvanishing via Finite Towers

Application of the finite combinatorial tower theorem (`AlgebraicTopology.CombinatorialComplex`)
to presentation $2$-complexes via Cayley-tree quotients and Fox-matrix evaluation.

## Main declarations

* `AlgebraicTopology.charEvalRingHom`, `AlgebraicTopology.charEvalRingHom_def`,
  `AlgebraicTopology.charEvalRingHom_single`, `AlgebraicTopology.charEvalRingHom_of`,
  `AlgebraicTopology.presentationComb2Complex`, `AlgebraicTopology.charCocycle`.
* `AlgebraicTopology.exists_ne_zero_foxEval_kernel_of_isOfFinOrder`.
* `AlgebraicTopology.exists_foxEval_kernel_unit_sq_sign`,
  `AlgebraicTopology.foxEval_kernel_trivial_unit`.
-/

public section

namespace AlgebraicTopology

/-! ### 1. Presentation 2-Complexes and Twisted $H_2$-Nonvanishing -/

section Presentation2Complex

/-- Evaluation of `MonoidAlgebra ℤ (PresentedGroup R)` in `ℂ` induced by a character
`χ : PresentedGroup R →* ℂˣ`. -/
noncomputable def charEvalRingHom {S : Type*} (R : Set (FreeGroup S))
    (χ : PresentedGroup R →* ℂˣ) : MonoidAlgebra ℤ (PresentedGroup R) →+* ℂ :=
  (MonoidAlgebra.lift ℤ ℂ (PresentedGroup R) ((Units.coeHom ℂ).comp χ)).toRingHom

/-- Definitional unfolding of `AlgebraicTopology.charEvalRingHom`. -/
theorem charEvalRingHom_def {S : Type*} (R : Set (FreeGroup S)) (χ : PresentedGroup R →* ℂˣ) :
    charEvalRingHom R χ =
      (MonoidAlgebra.lift ℤ ℂ (PresentedGroup R) ((Units.coeHom ℂ).comp χ)).toRingHom := by
  rw [charEvalRingHom]

/-- Evaluation of `AlgebraicTopology.charEvalRingHom` on a group-ring monomial. -/
@[simp] theorem charEvalRingHom_single {S : Type*} (R : Set (FreeGroup S))
    (χ : PresentedGroup R →* ℂˣ) (g : PresentedGroup R) (a : ℤ) :
    charEvalRingHom R χ (MonoidAlgebra.single g a) = (a : ℂ) * (χ g : ℂ) := by
  simp [charEvalRingHom, MonoidAlgebra.lift_single, zsmul_eq_mul]

/-- Evaluation of `AlgebraicTopology.charEvalRingHom` on a group basis element. -/
theorem charEvalRingHom_of {S : Type*} (R : Set (FreeGroup S))
    (χ : PresentedGroup R →* ℂˣ) (g : PresentedGroup R) :
    charEvalRingHom R χ (MonoidAlgebra.of ℤ (PresentedGroup R) g) = (χ g : ℂ) := by
  rw [MonoidAlgebra.of_apply, charEvalRingHom_single, Int.cast_one, one_mul]

/-- Combinatorial $2$-complex associated with a presentation `(S, R)`: a single vertex `Unit`,
directed edges `S`, and $2$-cells `R` whose boundary walks are the reduced words `r.1.toWord`. -/
@[expose] noncomputable def presentationComb2Complex (S : Type*) (R : Set (FreeGroup S)) :
    Comb2Complex where
  V := Unit; E := S; F := R; src _ := (); tgt _ := (); startV _ := ()
  bdry r := by classical exact r.1.toWord
  bdry_closed r := by
    classical
    induction r.1.toWord with
    | nil => simp
    | cons p _ ih => rcases p with ⟨_, b⟩; exact (isWalkFromTo_cons ..).mpr ⟨by cases b <;> rfl, ih⟩

/-- Multiplicative $1$-cocycle on `presentationComb2Complex S R` induced by a character `χ`. -/
def charCocycle {S : Type*} (R : Set (FreeGroup S)) (χ : PresentedGroup R →* ℂˣ) : S → ℂˣ :=
  fun s ↦ χ (PresentedGroup.of s)

private theorem freeGroup_mk_cons {S : Type*} (s : S) (b : Bool) (L : List (S × Bool)) :
    FreeGroup.mk ((s, b) :: L) =
      (if b then FreeGroup.of s else (FreeGroup.of s)⁻¹) * FreeGroup.mk L := by
  rw [← List.singleton_append, ← FreeGroup.mul_mk]
  cases b
  · change FreeGroup.mk (FreeGroup.invRev [(s, true)]) * FreeGroup.mk L = _
    rw [← FreeGroup.inv_mk]; rfl
  · rfl

private theorem walkProd_charCocycle {S : Type*} (R : Set (FreeGroup S))
    (χ : PresentedGroup R →* ℂˣ) (L : List (S × Bool)) :
    walkProd (charCocycle R χ) L = χ (PresentedGroup.mk R (FreeGroup.mk L)) := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons p _ ih =>
    rcases p with ⟨_, b⟩; cases b <;> simp [ih, freeGroup_mk_cons, charCocycle, PresentedGroup.of]

private theorem walkFox_charCocycle {S : Type*} (R : Set (FreeGroup S))
    (χ : PresentedGroup R →* ℂˣ) (L : List (S × Bool)) (s : S) :
    walkFox (charCocycle R χ) L s =
      charEvalRingHom R χ (PresentedGroup.foxDerivVec R (FreeGroup.mk L) s) := by
  classical
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons p _ ih =>
    rcases p with ⟨s', b⟩; rw [freeGroup_mk_cons]
    cases b <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, walkFox_cons_false, walkFox_cons_true, ih,
        PresentedGroup.foxDerivVec_mul, PresentedGroup.foxDerivVec_inv, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, map_add, map_neg, map_mul, charEvalRingHom_single,
        Int.cast_one, one_mul, map_inv, charCocycle, PresentedGroup.of]
       by_cases hs : s' = s <;> [(subst hs; simp); simp [hs]])

private def conjElt {S : Type*} (h r : FreeGroup S) (b : Bool) : FreeGroup S :=
  if b then h * r * h⁻¹ else h * r⁻¹ * h⁻¹

private theorem list_prod_conjElt_inv {S : Type*} {R : Set (FreeGroup S)}
    (L : List (FreeGroup S × R × Bool)) :
    ((L.reverse.map (fun p ↦ (p.1, p.2.1, !p.2.2))).map
        (fun p ↦ conjElt p.1 p.2.1.1 p.2.2)).prod =
      ((L.map (fun p ↦ conjElt p.1 p.2.1.1 p.2.2)).prod)⁻¹ := by
  induction L with
  | nil => simp
  | cons p _ ih =>
    have hnot : conjElt p.1 p.2.1.1 (!p.2.2) = (conjElt p.1 p.2.1.1 p.2.2)⁻¹ := by
      cases p.2.2 <;> simp [conjElt, mul_assoc]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]; rw [ih, hnot]

private theorem mem_normalClosure_iff_list {S : Type*} {R : Set (FreeGroup S)}
    {x : FreeGroup S} (hx : x ∈ Subgroup.normalClosure R) :
    ∃ L : List (FreeGroup S × R × Bool), x = (L.map (fun p ↦ conjElt p.1 p.2.1.1 p.2.2)).prod := by
  induction hx using Subgroup.closure_induction with
  | mem _ hy =>
    obtain ⟨r, hr, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨h, rfl⟩ := isConj_iff.mp hc; exact ⟨[(h, ⟨r, hr⟩, true)], by simp [conjElt]⟩
  | one => exact ⟨[], by simp⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨L1, rfl⟩ := ih1; obtain ⟨L2, rfl⟩ := ih2; exact ⟨L1 ++ L2, by simp⟩
  | inv _ _ ih =>
    obtain ⟨L, rfl⟩ := ih
    exact ⟨L.reverse.map (fun p ↦ (p.1, p.2.1, !p.2.2)), (list_prod_conjElt_inv L).symm⟩

private abbrev cayleySrc {S : Type*} (e : FreeGroup S × S) : FreeGroup S := e.1

private abbrev cayleyTgt {S : Type*} (e : FreeGroup S × S) : FreeGroup S := e.1 * FreeGroup.of e.2

private abbrev cayleyStep {S : Type*} (g : FreeGroup S) (p : S × Bool) : FreeGroup S × S :=
  if p.2 then (g, p.1) else (g * (FreeGroup.of p.1)⁻¹, p.1)

private abbrev cayleyNext {S : Type*} (g : FreeGroup S) (p : S × Bool) : FreeGroup S :=
  if p.2 then g * FreeGroup.of p.1 else g * (FreeGroup.of p.1)⁻¹

private def cayleyWalk {S : Type*} (g : FreeGroup S) :
    List (S × Bool) → List ((FreeGroup S × S) × Bool)
  | [] => [] | p :: L => (cayleyStep g p, p.2) :: cayleyWalk (cayleyNext g p) L

private theorem cayleyWalk_append {S : Type*} (g : FreeGroup S) (A B : List (S × Bool)) :
    cayleyWalk g (A ++ B) = cayleyWalk g A ++ cayleyWalk (g * FreeGroup.mk A) B := by
  induction A generalizing g with
  | nil => simp [cayleyWalk, ← FreeGroup.one_eq_mk]
  | cons p _ ih =>
    rcases p with ⟨_, b⟩; rw [List.cons_append, freeGroup_mk_cons]
    cases b <;> simp [cayleyWalk, cayleyNext, ih, mul_assoc]

private theorem cayleyWalk_map_snd {S : Type*} (g : FreeGroup S) (L : List (S × Bool)) :
    (cayleyWalk g L).map (fun p ↦ (p.1.2, p.2)) = L := by
  induction L generalizing g with
  | nil => rfl | cons p _ ih => rcases p with ⟨_, b⟩; cases b <;> simp [cayleyWalk, cayleyStep, ih]

private theorem isWalkFromTo_cayleyWalk {S : Type*} (g : FreeGroup S) (L : List (S × Bool)) :
    IsWalkFromTo (cayleySrc (S := S)) cayleyTgt g (g * FreeGroup.mk L) (cayleyWalk g L) := by
  induction L generalizing g with
  | nil => simp [cayleyWalk, FreeGroup.one_eq_mk]
  | cons p _ ih =>
    rcases p with ⟨s, b⟩; rw [freeGroup_mk_cons]
    cases b <;> simp [cayleyWalk, cayleyStep, cayleyNext, cayleySrc, cayleyTgt]
    · simpa [mul_assoc] using ih (g * (FreeGroup.of s)⁻¹)
    · simpa [mul_assoc] using ih (g * FreeGroup.of s)

private def revWalk {E : Type*} (W : List (E × Bool)) : List (E × Bool) :=
  W.reverse.map (fun p ↦ (p.1, !p.2))

private theorem mem_revWalk_of_mem {E : Type*} {W : List (E × Bool)} {e : E} {b : Bool}
    (h : (e, b) ∈ W) : (e, !b) ∈ revWalk W :=
  List.mem_map.mpr ⟨(e, b), List.mem_reverse.mpr h, rfl⟩

private theorem isWalkFromTo_append {V E : Type*} {src tgt : E → V} {u v w : V}
    {W₁ W₂ : List (E × Bool)} (h1 : IsWalkFromTo src tgt u v W₁)
    (h2 : IsWalkFromTo src tgt v w W₂) : IsWalkFromTo src tgt u w (W₁ ++ W₂) := by
  induction W₁ generalizing u with
  | nil => rw [(isWalkFromTo_nil ..).mp h1]; exact h2
  | cons _ _ ih =>
    rcases (isWalkFromTo_cons ..).mp h1 with ⟨hu, hr⟩
    exact (isWalkFromTo_cons ..).mpr ⟨hu, ih hr⟩

private theorem isWalkFromTo_revWalk {V E : Type*} {src tgt : E → V} {u v : V}
    {W : List (E × Bool)} (hW : IsWalkFromTo src tgt u v W) :
    IsWalkFromTo src tgt v u (revWalk W) := by
  induction W generalizing u with
  | nil => rw [(isWalkFromTo_nil ..).mp hW]; simp [revWalk]
  | cons p _ ih =>
    rcases p with ⟨e, b⟩; rcases (isWalkFromTo_cons ..).mp hW with ⟨hu, hr⟩
    have hstep : IsWalkFromTo src tgt (stepTgt src tgt (e, b)) u [(e, !b)] := by
      cases b <;> exact (isWalkFromTo_cons ..).mpr ⟨rfl, (isWalkFromTo_nil ..).mpr hu⟩
    simpa [revWalk] using isWalkFromTo_append (ih hr) hstep

private theorem isWalkFromTo_finRange {V E : Type*} {src tgt : E → V} :
    ∀ {m : ℕ} (f : ℕ → V) (g : Fin m → List (E × Bool)),
      (∀ j : Fin m, IsWalkFromTo src tgt (f j) (f (j + 1)) (g j)) →
      IsWalkFromTo src tgt (f 0) (f m) ((List.finRange m).flatMap g)
  | 0, f, _, _ => by simp
  | m + 1, f, g, hg => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    exact isWalkFromTo_append (hg 0) (isWalkFromTo_finRange (fun k ↦ f (k + 1))
      (fun j ↦ g j.succ) fun j ↦ by simpa [add_assoc] using hg j.succ)

private theorem reach_of_mem_walk {M : Comb2Complex} {u v : M.V} {W : List (M.E × Bool)}
    (hW : IsWalkFromTo M.src M.tgt u v W) {e : M.E} (he : e ∈ W.map Prod.fst) :
    (∃ W₁, IsWalkFromTo M.src M.tgt u (M.src e) W₁) ∧
      (∃ W₂, IsWalkFromTo M.src M.tgt u (M.tgt e) W₂) := by
  induction W generalizing u with
  | nil => simp at he
  | cons p _ ih =>
    rcases p with ⟨e', b⟩; rcases (isWalkFromTo_cons ..).mp hW with ⟨hu, hr⟩
    rcases List.mem_cons.mp (by simpa only [List.map_cons] using he) with rfl | he'
    · cases b
      · exact ⟨⟨[(e, false)], by simp_all⟩, ⟨[], by simp_all⟩⟩
      · exact ⟨⟨[], by simp_all⟩, ⟨[(e, true)], by simp_all⟩⟩
    · obtain ⟨⟨W₁, h1⟩, ⟨W₂, h2⟩⟩ := ih hr he'
      exact ⟨⟨(e', b) :: W₁, (isWalkFromTo_cons ..).mpr ⟨hu, h1⟩⟩,
        ⟨(e', b) :: W₂, (isWalkFromTo_cons ..).mpr ⟨hu, h2⟩⟩⟩

private theorem walkSum_append {E A : Type*} [AddCommGroup A] (c : E → A)
    (W₁ W₂ : List (E × Bool)) : walkSum c (W₁ ++ W₂) = walkSum c W₁ + walkSum c W₂ := by
  induction W₁ with
  | nil => simp | cons p _ ih => rcases p with ⟨_, b⟩; cases b <;> simp [ih, add_assoc]

private theorem walkSum_cayleyWalk_red {S : Type*} (c : FreeGroup S × S → ℤ) (g : FreeGroup S)
    {L₁ L₂ : List (S × Bool)} (h : FreeGroup.Red L₁ L₂) :
    walkSum c (cayleyWalk g L₁) = walkSum c (cayleyWalk g L₂) := by
  have hstep : ∀ {X Y : List (S × Bool)}, FreeGroup.Red.Step X Y →
      walkSum c (cayleyWalk g X) = walkSum c (cayleyWalk g Y) := fun hs ↦ by
    cases hs with | not =>
      rename_i A B s b
      have hpair : walkSum c (cayleyWalk (g * FreeGroup.mk A) [(s, b), (s, !b)]) = 0 := by
        cases b <;> simp [cayleyWalk, cayleyStep, cayleyNext, mul_assoc]
      have hmk : FreeGroup.mk A * FreeGroup.mk [(s, b), (s, !b)] = FreeGroup.mk A := by
        rw [FreeGroup.mul_mk]; exact Quot.sound (by simpa using FreeGroup.Red.Step.not (L₂ := []))
      change walkSum c (cayleyWalk g (A ++ ([(s, b), (s, !b)] ++ B))) = _
      rw [cayleyWalk_append, cayleyWalk_append, walkSum_append, walkSum_append, hpair, zero_add,
        mul_assoc, hmk, cayleyWalk_append, walkSum_append]
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl | head hs _ ih => exact (hstep hs).trans ih

private noncomputable def freeGroupPotential {S : Type*} [DecidableEq S]
    (c : FreeGroup S × S → ℤ) (u : FreeGroup S) : ℤ := walkSum c (cayleyWalk 1 u.toWord)

private theorem freeGroupPotential_one {S : Type*} [DecidableEq S] (c : FreeGroup S × S → ℤ) :
    freeGroupPotential c 1 = 0 := by simp [freeGroupPotential, cayleyWalk]

private theorem freeGroupPotential_mul_of {S : Type*} [DecidableEq S] (c : FreeGroup S × S → ℤ)
    (u : FreeGroup S) (s : S) :
    freeGroupPotential c (u * FreeGroup.of s) = freeGroupPotential c u + c (u, s) := by
  have hmk : u * FreeGroup.of s = FreeGroup.mk (u.toWord ++ [(s, true)]) := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]; rfl
  have hred : walkSum c (cayleyWalk 1 (u * FreeGroup.of s).toWord) =
      walkSum c (cayleyWalk 1 (u.toWord ++ [(s, true)])) := by
    rw [hmk, FreeGroup.toWord_mk]; exact (walkSum_cayleyWalk_red c 1 FreeGroup.reduce.red).symm
  rw [freeGroupPotential, freeGroupPotential, hred, cayleyWalk_append, walkSum_append,
    one_mul, FreeGroup.mk_toWord]; simp [cayleyWalk, cayleyStep]

private theorem freeGroupPotential_step {S : Type*} [DecidableEq S] (c : FreeGroup S × S → ℤ)
    (g : FreeGroup S) (p : S × Bool) :
    freeGroupPotential c (cayleyNext g p) - freeGroupPotential c g =
      if p.2 then c (cayleyStep g p) else -c (cayleyStep g p) := by
  rcases p with ⟨s, b⟩; cases b
  · have h := freeGroupPotential_mul_of c (g * (FreeGroup.of s)⁻¹) s
    simp only [inv_mul_cancel_right] at h; simp [cayleyNext, cayleyStep]; omega
  · have h := freeGroupPotential_mul_of c g s; simp [cayleyNext, cayleyStep]; omega

private theorem walkSum_cayleyWalk {S : Type*} [DecidableEq S] (c : FreeGroup S × S → ℤ)
    (g : FreeGroup S) (L : List (S × Bool)) :
    walkSum c (cayleyWalk g L) =
      freeGroupPotential c (g * FreeGroup.mk L) - freeGroupPotential c g := by
  induction L generalizing g with
  | nil => simp [cayleyWalk, ← FreeGroup.one_eq_mk]
  | cons p _ ih =>
    rcases p with ⟨s, b⟩; rw [freeGroup_mk_cons]; have hs := freeGroupPotential_step c g (s, b)
    cases b <;> simp only [cayleyWalk, cayleyStep, cayleyNext, walkSum_cons_false,
      walkSum_cons_true, ih, Bool.false_eq_true, ↓reduceIte, ← mul_assoc] at hs ⊢ <;> omega

section CayleyQuotient

variable {S : Type*} {R : Set (FreeGroup S)} (w : FreeGroup S) (n : ℕ)
  (L : List (FreeGroup S × R × Bool))

private def cayleyPref (k : ℕ) : FreeGroup S :=
  w ^ n * ((L.take k).map (fun p ↦ conjElt p.1 p.2.1.1 p.2.2)).prod

private theorem cayleyPref_succ (k : ℕ) (hk : k < L.length) :
    cayleyPref w n L (k + 1) = cayleyPref w n L k * conjElt L[k].1 L[k].2.1.1 L[k].2.2 := by
  rw [cayleyPref, cayleyPref, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    mul_assoc]

private def cayleySegBase (j : Fin L.length) : FreeGroup S :=
  (if L[j.1].2.2 then cayleyPref w n L j.1 else cayleyPref w n L (j.1 + 1)) * L[j.1].1

private theorem cayleySegBase_mul (j : Fin L.length) :
    (if L[j.1].2.2 then cayleySegBase w n L j else cayleySegBase w n L j * L[j.1].2.1.1) =
      cayleyPref w n L j.1 * L[j.1].1 ∧
    (if L[j.1].2.2 then cayleySegBase w n L j * L[j.1].2.1.1 else cayleySegBase w n L j) =
      cayleyPref w n L (j.1 + 1) * L[j.1].1 := by
  simp only [cayleySegBase, cayleyPref_succ w n L j.1 j.isLt]
  cases hb : L[j.1].2.2 <;> simp [conjElt, mul_assoc]

variable [DecidableEq S]

private def cayleyRelV (u v : FreeGroup S) : Prop :=
  (∃ i : Fin n, ∃ A : List (S × Bool), A <+: w.toWord ∧
    u = w ^ i.1 * FreeGroup.mk A ∧ v = FreeGroup.mk A) ∨
  (∃ j : Fin L.length, ∃ A : List (S × Bool), A <+: L[j.1].1.toWord ∧
    u = cayleyPref w n L j.1 * FreeGroup.mk A ∧ v = cayleyPref w n L (j.1 + 1) * FreeGroup.mk A)

private abbrev cayleySetoidV : Setoid (FreeGroup S) :=
  ⟨Relation.EqvGen (cayleyRelV w n L), Relation.EqvGen.is_equivalence _⟩

private abbrev qV (u : FreeGroup S) : Quotient (cayleySetoidV w n L) :=
  Quotient.mk (cayleySetoidV w n L) u

private def cayleyEdgeKey (e : FreeGroup S × S) :
    S × Quotient (cayleySetoidV w n L) × Quotient (cayleySetoidV w n L) :=
  (e.2, qV w n L (cayleySrc e), qV w n L (cayleyTgt e))

private abbrev cayleySetoidE : Setoid (FreeGroup S × S) := Setoid.ker (cayleyEdgeKey w n L)

private abbrev qE (e : FreeGroup S × S) : Quotient (cayleySetoidE w n L) :=
  Quotient.mk (cayleySetoidE w n L) e

private def cayleyQSrc : Quotient (cayleySetoidE w n L) → Quotient (cayleySetoidV w n L) :=
  Quotient.lift (fun e ↦ (cayleyEdgeKey w n L e).2.1)
    fun _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1

private def cayleyQTgt : Quotient (cayleySetoidE w n L) → Quotient (cayleySetoidV w n L) :=
  Quotient.lift (fun e ↦ (cayleyEdgeKey w n L e).2.2)
    fun _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2

private def cayleySegWalk (j : Fin L.length) : List ((FreeGroup S × S) × Bool) :=
  cayleyWalk (cayleyPref w n L j.1) L[j.1].1.toWord ++
    (if L[j.1].2.2 then cayleyWalk (cayleySegBase w n L j) L[j.1].2.1.1.toWord
      else revWalk (cayleyWalk (cayleySegBase w n L j) L[j.1].2.1.1.toWord)) ++
    revWalk (cayleyWalk (cayleyPref w n L (j.1 + 1)) L[j.1].1.toWord)

private def cayleyUWalk : List ((FreeGroup S × S) × Bool) :=
  (List.finRange n).flatMap (fun i : Fin n ↦ cayleyWalk (w ^ i.1) w.toWord) ++
    (List.finRange L.length).flatMap (cayleySegWalk w n L)

private theorem isWalkFromTo_cayleySegWalk (j : Fin L.length) :
    IsWalkFromTo (cayleySrc (S := S)) cayleyTgt (cayleyPref w n L j.1)
      (cayleyPref w n L (j.1 + 1)) (cayleySegWalk w n L j) := by
  have h1 := isWalkFromTo_cayleyWalk (cayleyPref w n L j.1) L[j.1].1.toWord
  have h3 := isWalkFromTo_revWalk
    (isWalkFromTo_cayleyWalk (cayleyPref w n L (j.1 + 1)) L[j.1].1.toWord)
  have hr := isWalkFromTo_cayleyWalk (cayleySegBase w n L j) L[j.1].2.1.1.toWord
  rw [FreeGroup.mk_toWord] at h1 h3 hr; obtain ⟨ha, hb⟩ := cayleySegBase_mul w n L j
  refine isWalkFromTo_append (isWalkFromTo_append h1 ?_) h3
  cases hbd : L[j.1].2.2 <;>
    simp only [hbd, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
  · rw [← ha, ← hb]; exact isWalkFromTo_revWalk hr
  · rw [← ha, ← hb]; exact hr

private theorem isWalkFromTo_cayleyUWalk :
    IsWalkFromTo (cayleySrc (S := S)) cayleyTgt 1 (cayleyPref w n L L.length)
      (cayleyUWalk w n L) := by
  have hpow := isWalkFromTo_finRange (fun k ↦ w ^ k)
    (fun i : Fin n ↦ cayleyWalk (w ^ i.1) w.toWord) fun i ↦ by
      have h := isWalkFromTo_cayleyWalk (w ^ i.1) w.toWord
      rwa [FreeGroup.mk_toWord, ← pow_succ] at h
  rw [pow_zero] at hpow; rw [show w ^ n = cayleyPref w n L 0 by simp [cayleyPref]] at hpow
  exact isWalkFromTo_append hpow
    (isWalkFromTo_finRange (cayleyPref w n L) (cayleySegWalk w n L)
      (isWalkFromTo_cayleySegWalk w n L))

private def cayleyE : Set (Quotient (cayleySetoidE w n L)) :=
  (fun p : (FreeGroup S × S) × Bool ↦ qE w n L p.1) '' {p | p ∈ cayleyUWalk w n L}

private def cayleyV : Set (Quotient (cayleySetoidV w n L)) :=
  {qV w n L 1} ∪ cayleyQSrc w n L '' cayleyE w n L ∪ cayleyQTgt w n L '' cayleyE w n L

private abbrev cayleyVSub := {v : Quotient (cayleySetoidV w n L) // v ∈ cayleyV w n L}

private abbrev cayleyESub := {e : Quotient (cayleySetoidE w n L) // e ∈ cayleyE w n L}

private def qSrcSub (e : cayleyESub w n L) : cayleyVSub w n L :=
  ⟨cayleyQSrc w n L e.1, Or.inl (Or.inr ⟨e.1, e.2, rfl⟩)⟩

private def qTgtSub (e : cayleyESub w n L) : cayleyVSub w n L :=
  ⟨cayleyQTgt w n L e.1, Or.inr ⟨e.1, e.2, rfl⟩⟩

private theorem cayley_memE {p : (FreeGroup S × S) × Bool} (hp : p ∈ cayleyUWalk w n L) :
    qE w n L p.1 ∈ cayleyE w n L := ⟨p, hp, rfl⟩

private theorem cayley_seg_memE (j : Fin L.length) :
    (∀ p ∈ cayleyWalk (cayleyPref w n L j.1) L[j.1].1.toWord, qE w n L p.1 ∈ cayleyE w n L) ∧
    (∀ p ∈ cayleyWalk (cayleySegBase w n L j) L[j.1].2.1.1.toWord,
      qE w n L p.1 ∈ cayleyE w n L) ∧
    (∀ p ∈ cayleyWalk (cayleyPref w n L (j.1 + 1)) L[j.1].1.toWord,
      qE w n L p.1 ∈ cayleyE w n L) := by
  have hs {p} (hp : p ∈ cayleySegWalk w n L j) : qE w n L p.1 ∈ cayleyE w n L :=
    cayley_memE w n L (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hp⟩))
  refine ⟨fun _ hp ↦ hs (List.mem_append_left _ (List.mem_append_left _ hp)), fun ⟨e, b⟩ hp ↦ ?_,
    fun ⟨e, b⟩ hp ↦ hs (p := (e, !b)) (List.mem_append_right _ (mem_revWalk_of_mem hp))⟩
  cases hb : L[j.1].2.2
  · exact hs (p := (e, !b)) (List.mem_append_left _ (List.mem_append_right _
      (by simpa [hb] using mem_revWalk_of_mem hp)))
  · exact hs (List.mem_append_left _ (List.mem_append_right _ (by simpa [hb] using hp)))

private theorem memV_of_walk {u v : FreeGroup S} {W : List ((FreeGroup S × S) × Bool)}
    (hu : qV w n L u ∈ cayleyV w n L) (hW : IsWalkFromTo (cayleySrc (S := S)) cayleyTgt u v W)
    (hE : ∀ p ∈ W, qE w n L p.1 ∈ cayleyE w n L) : qV w n L v ∈ cayleyV w n L := by
  induction W generalizing u with
  | nil => rwa [← (isWalkFromTo_nil ..).mp hW]
  | cons p _ ih =>
    rcases p with ⟨e, b⟩; rcases (isWalkFromTo_cons ..).mp hW with ⟨_, hr⟩
    have he := hE (e, b) (by simp)
    have hV : qV w n L (stepTgt (cayleySrc (S := S)) cayleyTgt (e, b)) ∈ cayleyV w n L := by
      cases b
      · exact Or.inl (Or.inr ⟨qE w n L e, he, rfl⟩)
      · exact Or.inr ⟨qE w n L e, he, rfl⟩
    exact ih hV hr fun q hq ↦ hE q (by simp [hq])

private theorem cayleyPref_memV : ∀ k ≤ L.length, qV w n L (cayleyPref w n L k) ∈ cayleyV w n L
  | 0, _ => by
    have hpow := isWalkFromTo_finRange (fun k ↦ w ^ k)
      (fun i : Fin n ↦ cayleyWalk (w ^ i.1) w.toWord) fun i ↦ by
        have h := isWalkFromTo_cayleyWalk (w ^ i.1) w.toWord
        rwa [FreeGroup.mk_toWord, ← pow_succ] at h
    rw [pow_zero] at hpow; rw [show w ^ n = cayleyPref w n L 0 by simp [cayleyPref]] at hpow
    exact memV_of_walk w n L (Or.inl (Or.inl rfl)) hpow
      fun p hp ↦ cayley_memE w n L (List.mem_append_left _ hp)
  | k + 1, hk => memV_of_walk w n L (cayleyPref_memV k (Nat.le_of_lt hk))
      (isWalkFromTo_cayleySegWalk w n L ⟨k, hk⟩) fun p hp ↦
        cayley_memE w n L (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨⟨k, hk⟩, List.mem_finRange _, hp⟩))

private theorem cayleySegBase_memV (j : Fin L.length) :
    qV w n L (cayleySegBase w n L j) ∈ cayleyV w n L := by
  obtain ⟨ha, hb⟩ := cayleySegBase_mul w n L j
  cases hbd : L[j.1].2.2 <;> simp only [hbd, Bool.false_eq_true, ↓reduceIte] at ha hb
  · rw [hb]; exact memV_of_walk w n L (cayleyPref_memV w n L (j.1 + 1) j.isLt)
      (by simpa [FreeGroup.mk_toWord] using
        isWalkFromTo_cayleyWalk (cayleyPref w n L (j.1 + 1)) L[j.1].1.toWord)
      (cayley_seg_memE w n L j).2.2
  · rw [ha]; exact memV_of_walk w n L (cayleyPref_memV w n L j.1 j.isLt.le)
      (by simpa [FreeGroup.mk_toWord] using
        isWalkFromTo_cayleyWalk (cayleyPref w n L j.1) L[j.1].1.toWord)
      (cayley_seg_memE w n L j).1

private def liftQWalk : ∀ W : List ((FreeGroup S × S) × Bool),
    (∀ p ∈ W, qE w n L p.1 ∈ cayleyE w n L) → List (cayleyESub w n L × Bool)
  | [], _ => []
  | (e, b) :: W, hW =>
    (⟨qE w n L e, hW (e, b) (by simp)⟩, b) :: liftQWalk W fun p hp ↦ hW p (by simp [hp])

private theorem isWalkFromTo_liftQWalk {W : List ((FreeGroup S × S) × Bool)}
    (hW : ∀ p ∈ W, qE w n L p.1 ∈ cayleyE w n L) {u v : FreeGroup S}
    (hu : qV w n L u ∈ cayleyV w n L) (hv : qV w n L v ∈ cayleyV w n L)
    (hwalk : IsWalkFromTo (cayleySrc (S := S)) cayleyTgt u v W) :
    IsWalkFromTo (qSrcSub w n L) (qTgtSub w n L)
      ⟨qV w n L u, hu⟩ ⟨qV w n L v, hv⟩ (liftQWalk w n L W hW) := by
  induction W generalizing u with
  | nil => obtain rfl := (isWalkFromTo_nil ..).mp hwalk; rfl
  | cons p _ ih =>
    rcases p with ⟨e, b⟩; rcases (isWalkFromTo_cons ..).mp hwalk with ⟨hsrc, hrest⟩
    have he := hW (e, b) (by simp)
    have hst_mem : qV w n L (stepTgt (cayleySrc (S := S)) cayleyTgt (e, b)) ∈ cayleyV w n L := by
      cases b
      · exact Or.inl (Or.inr ⟨qE w n L e, he, rfl⟩)
      · exact Or.inr ⟨qE w n L e, he, rfl⟩
    refine ⟨Subtype.ext (by
      cases b <;> simp only [stepSrc_false, stepSrc_true] at hsrc ⊢ <;>
        rw [← hsrc] <;> rfl), ?_⟩
    have hih := ih (fun q hq ↦ hW q (List.mem_cons_of_mem _ hq)) hst_mem hrest
    convert hih using 2; cases b <;> rfl

private def cayleyQuotComplex : Comb2Complex where
  V := cayleyVSub w n L
  E := cayleyESub w n L
  F := Fin L.length
  src := qSrcSub w n L
  tgt := qTgtSub w n L
  startV j := ⟨qV w n L (cayleySegBase w n L j), cayleySegBase_memV w n L j⟩
  bdry j := liftQWalk w n L (cayleyWalk (cayleySegBase w n L j) L[j.1].2.1.1.toWord)
    (cayley_seg_memE w n L j).2.1
  bdry_closed j := by
    have hwalk := isWalkFromTo_cayleyWalk (cayleySegBase w n L j) L[j.1].2.1.1.toWord
    rw [FreeGroup.mk_toWord] at hwalk; obtain ⟨ha, hb⟩ := cayleySegBase_mul w n L j
    have hqeq : qV w n L (cayleyPref w n L j.1 * L[j.1].1) =
        qV w n L (cayleyPref w n L (j.1 + 1) * L[j.1].1) :=
      Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨j, L[j.1].1.toWord, List.prefix_rfl,
        by simp [FreeGroup.mk_toWord], by simp [FreeGroup.mk_toWord]⟩))
    have hbase : qV w n L (cayleySegBase w n L j * L[j.1].2.1.1) =
        qV w n L (cayleySegBase w n L j) := by
      cases hbd : L[j.1].2.2 <;> simp only [hbd, Bool.false_eq_true, ↓reduceIte] at ha hb
      · rw [ha, hqeq, ← hb]
      · rw [hb, ← hqeq, ← ha]
    have hend_mem : qV w n L (cayleySegBase w n L j * L[j.1].2.1.1) ∈ cayleyV w n L := by
      rw [hbase]; exact cayleySegBase_memV w n L j
    have hproj := isWalkFromTo_liftQWalk w n L (cayley_seg_memE w n L j).2.1
      (cayleySegBase_memV w n L j) hend_mem hwalk
    have hend : (⟨qV w n L (cayleySegBase w n L j * L[j.1].2.1.1), hend_mem⟩ : cayleyVSub w n L) =
        ⟨qV w n L (cayleySegBase w n L j), cayleySegBase_memV w n L j⟩ := Subtype.ext hbase
    rwa [hend] at hproj

private theorem isConnected_cayleyQuotComplex : (cayleyQuotComplex w n L).IsConnected := by
  let v₀ : (cayleyQuotComplex w n L).V := ⟨qV w n L 1, Or.inl (Or.inl rfl)⟩
  have hU := isWalkFromTo_liftQWalk w n L (fun _ hp ↦ cayley_memE w n L hp)
    (Or.inl (Or.inl rfl)) (cayleyPref_memV w n L L.length le_rfl) (isWalkFromTo_cayleyUWalk w n L)
  have hmemU (e : (cayleyQuotComplex w n L).E) :
      e ∈ (liftQWalk w n L (cayleyUWalk w n L) (fun _ hp ↦ cayley_memE w n L hp)).map Prod.fst := by
    obtain ⟨p, hp, hpe⟩ := e.2
    have hlift : ∀ {W : List ((FreeGroup S × S) × Bool)}
        (hW : ∀ q ∈ W, qE w n L q.1 ∈ cayleyE w n L) {q} (hq : q ∈ W),
        (⟨qE w n L q.1, hW q hq⟩ : (cayleyQuotComplex w n L).E) ∈
          (liftQWalk w n L W hW).map Prod.fst := by
      intro W hW q hq; induction W with
      | nil => simp at hq
      | cons _ _ ih =>
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih _ hq')
    have hme : (⟨qE w n L p.1, cayley_memE w n L hp⟩ : (cayleyQuotComplex w n L).E) = e :=
      Subtype.ext hpe
    rw [← hme]; exact hlift (fun _ hp' ↦ cayley_memE w n L hp') hp
  have hfrom1 (v : (cayleyQuotComplex w n L).V) :
      ∃ W, IsWalkFromTo (cayleyQuotComplex w n L).src (cayleyQuotComplex w n L).tgt v₀ v W := by
    rcases v.2 with (hv | ⟨e, he, hve⟩) | ⟨e, he, hve⟩
    · have hv' : v = v₀ := Subtype.ext (Set.mem_singleton_iff.mp hv)
      exact ⟨[], by simp [hv']⟩
    · have hv' : v = (cayleyQuotComplex w n L).src ⟨e, he⟩ := Subtype.ext hve.symm
      rw [hv']
      exact (reach_of_mem_walk (M := cayleyQuotComplex w n L) hU (hmemU ⟨e, he⟩)).1
    · have hv' : v = (cayleyQuotComplex w n L).tgt ⟨e, he⟩ := Subtype.ext hve.symm
      rw [hv']
      exact (reach_of_mem_walk (M := cayleyQuotComplex w n L) hU (hmemU ⟨e, he⟩)).2
  refine ⟨⟨v₀⟩, fun u v ↦ ?_⟩
  obtain ⟨Wu, hWu⟩ := hfrom1 u; obtain ⟨Wv, hWv⟩ := hfrom1 v
  exact ⟨revWalk Wu ++ Wv, isWalkFromTo_append (isWalkFromTo_revWalk hWu) hWv⟩

private theorem cayleyNext_mul_mk {S : Type*} (g : FreeGroup S) (p : S × Bool)
    (A : List (S × Bool)) : g * FreeGroup.mk (p :: A) = cayleyNext g p * FreeGroup.mk A := by
  rw [freeGroup_mk_cons, ← mul_assoc]; rcases p with ⟨_, b⟩; cases b <;> rfl

private theorem cayleyWalk_eq_of_relV (cQ : Quotient (cayleySetoidE w n L) → ℤ)
    (W₀ : List (S × Bool)) (g₁ g₂ : FreeGroup S)
    (hrel : ∀ A : List (S × Bool), A <+: W₀ →
      qV w n L (g₁ * FreeGroup.mk A) = qV w n L (g₂ * FreeGroup.mk A)) :
    let cE := cQ ∘ qE w n L
    walkSum cE (cayleyWalk g₁ W₀) = walkSum cE (cayleyWalk g₂ W₀) ∧
      (freeGroupPotential cE g₁ = freeGroupPotential cE g₂ →
        ∀ A : List (S × Bool), A <+: W₀ →
          freeGroupPotential cE (g₁ * FreeGroup.mk A) =
            freeGroupPotential cE (g₂ * FreeGroup.mk A)) := by
  intro cE; induction W₀ generalizing g₁ g₂ with
  | nil =>
    exact ⟨rfl, fun hpot A hA ↦ by
      rw [List.prefix_nil.mp hA, ← FreeGroup.one_eq_mk, mul_one, mul_one, hpot]⟩
  | cons p W₀ ih =>
    rcases p with ⟨s, b⟩
    have hmk0 : qV w n L g₁ = qV w n L g₂ := by
      simpa [← FreeGroup.one_eq_mk] using hrel [] List.nil_prefix
    have hmk1 : qV w n L (cayleyNext g₁ (s, b)) = qV w n L (cayleyNext g₂ (s, b)) := by
      simpa [cayleyNext_mul_mk, ← FreeGroup.one_eq_mk] using
        hrel [(s, b)] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
    have hkey : cayleyEdgeKey w n L (cayleyStep g₁ (s, b)) =
        cayleyEdgeKey w n L (cayleyStep g₂ (s, b)) := by
      cases b <;> simp only [cayleyEdgeKey, cayleyStep, cayleySrc, cayleyTgt, cayleyNext,
        Bool.false_eq_true, ↓reduceIte] at hmk0 hmk1 ⊢
      · refine Prod.ext rfl (Prod.ext hmk1 ?_); simpa only [inv_mul_cancel_right] using hmk0
      · exact Prod.ext rfl (Prod.ext hmk0 hmk1)
    have hc_eq : cE (cayleyStep g₁ (s, b)) = cE (cayleyStep g₂ (s, b)) :=
      congrArg cQ (Quotient.sound hkey)
    have htail := ih (cayleyNext g₁ (s, b)) (cayleyNext g₂ (s, b)) fun A hA ↦ by
      simpa only [cayleyNext_mul_mk] using hrel ((s, b) :: A) (List.cons_prefix_cons.mpr ⟨rfl, hA⟩)
    refine ⟨?_, fun hpot A hA ↦ ?_⟩
    · cases b <;> simp only [cayleyWalk, walkSum_cons_false, walkSum_cons_true, hc_eq, htail.1]
    · have hnext_pot : freeGroupPotential cE (cayleyNext g₁ (s, b)) =
          freeGroupPotential cE (cayleyNext g₂ (s, b)) := by
        have hs1 := freeGroupPotential_step cE g₁ (s, b)
        have hs2 := freeGroupPotential_step cE g₂ (s, b)
        cases b <;> simp_all <;> omega
      rcases List.prefix_cons_iff.mp hA with rfl | ⟨A', rfl, hA'⟩
      · simpa [← FreeGroup.one_eq_mk] using hpot
      · simpa only [cayleyNext_mul_mk] using htail.2 hnext_pot A' hA'

private theorem isCohomologicallyTrivial_cayleyQuotComplex (hnpos : 0 < n)
    (hprod : cayleyPref w n L L.length = 1) :
    (cayleyQuotComplex w n L).IsCohomologicallyTrivial := by
  intro c hc
  classical
  let cQ : Quotient (cayleySetoidE w n L) → ℤ := fun q ↦
    if h : q ∈ cayleyE w n L then c ⟨q, h⟩ else 0
  let cE := cQ ∘ qE w n L
  have hwalkSum_proj (W : List ((FreeGroup S × S) × Bool))
      (hW : ∀ p ∈ W, qE w n L p.1 ∈ cayleyE w n L) :
      walkSum c (liftQWalk w n L W hW) = walkSum cE W := by
    induction W with
    | nil => rfl
    | cons p _ ih =>
      rcases p with ⟨e, b⟩; have he := hW (e, b) (by simp)
      rw [liftQWalk]; cases b
      · erw [walkSum_cons_false, walkSum_cons_false, ih (fun q hq ↦ hW q (by simp [hq]))]
        dsimp only [Function.comp_apply, cE, cQ]; split_ifs <;> [rfl; exact absurd he ‹_›]
      · erw [walkSum_cons_true, walkSum_cons_true, ih (fun q hq ↦ hW q (by simp [hq]))]
        dsimp only [Function.comp_apply, cE, cQ]; split_ifs <;> [rfl; exact absurd he ‹_›]
  have hcw (i : Fin n) := by
    simpa [one_mul] using cayleyWalk_eq_of_relV w n L cQ w.toWord (w ^ i.1) 1
      fun A hA ↦ Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨i, A, hA, rfl, one_mul _⟩))
  have hcconj (j : Fin L.length) :=
    cayleyWalk_eq_of_relV w n L cQ L[j.1].1.toWord
      (cayleyPref w n L j.1) (cayleyPref w n L (j.1 + 1))
      fun A hA ↦ Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨j, A, hA, rfl, rfl⟩))
  have hpot_pref_end (j : Fin L.length) :
      freeGroupPotential cE (cayleyPref w n L (j.1 + 1) * L[j.1].1) =
        freeGroupPotential cE (cayleyPref w n L j.1 * L[j.1].1) := by
    have hr0 := (hwalkSum_proj _ (cayley_seg_memE w n L j).2.1).symm.trans (hc j)
    rw [walkSum_cayleyWalk, FreeGroup.mk_toWord, sub_eq_zero] at hr0
    obtain ⟨ha, hb⟩ := cayleySegBase_mul w n L j
    cases hbd : L[j.1].2.2 <;> simp only [hbd, Bool.false_eq_true, ↓reduceIte] at ha hb
    · rw [ha, hb] at hr0; exact hr0.symm
    · rw [hb, ha] at hr0; exact hr0
  have hpot_pref_succ (j : Fin L.length) :
      freeGroupPotential cE (cayleyPref w n L (j.1 + 1)) =
        freeGroupPotential cE (cayleyPref w n L j.1) := by
    have hsum : freeGroupPotential cE (cayleyPref w n L j.1 * L[j.1].1) -
        freeGroupPotential cE (cayleyPref w n L j.1) =
        freeGroupPotential cE (cayleyPref w n L (j.1 + 1) * L[j.1].1) -
        freeGroupPotential cE (cayleyPref w n L (j.1 + 1)) := by
      simpa [cE, walkSum_cayleyWalk, FreeGroup.mk_toWord] using (hcconj j).1
    have hr := hpot_pref_end j
    omega
  have hpot_pref (k : ℕ) (hk : k ≤ L.length) :
      freeGroupPotential cE (cayleyPref w n L k) = freeGroupPotential cE (w ^ n) := by
    induction k with
    | zero => simp [cayleyPref] | succ k ih => rw [hpot_pref_succ ⟨k, hk⟩, ih (Nat.le_of_lt hk)]
  have hpot_wn : freeGroupPotential cE (w ^ n) = 0 := by
    have h := hpot_pref L.length le_rfl; rw [hprod, freeGroupPotential_one] at h; exact h.symm
  let Δ := freeGroupPotential cE w
  have hpot_w_pow (k : ℕ) (hk : k ≤ n) : freeGroupPotential cE (w ^ k) = (k : ℤ) * Δ := by
    induction k with
    | zero => simp [freeGroupPotential_one]
    | succ k ih =>
      have hsum := (hcw ⟨k, hk⟩).1
      rw [walkSum_cayleyWalk, walkSum_cayleyWalk, FreeGroup.mk_toWord, one_mul,
        freeGroupPotential_one, sub_zero, ← pow_succ] at hsum
      have ih' := ih (Nat.le_of_lt hk); push_cast; linarith
  have hpot_w_zero (i : Fin n) : freeGroupPotential cE (w ^ i.1) = 0 := by
    have hΔ0 : Δ = 0 :=
      (mul_eq_zero.mp ((hpot_w_pow n le_rfl).symm.trans hpot_wn)).resolve_left (by omega)
    rw [hpot_w_pow i.1 i.isLt.le, hΔ0, mul_zero]
  have hrelV_pot (u v : FreeGroup S) (hrel : cayleyRelV w n L u v) :
      freeGroupPotential cE u = freeGroupPotential cE v := by
    rcases hrel with ⟨i, A, hA, rfl, rfl⟩ | ⟨j, A, hA, rfl, rfl⟩
    · exact (hcw i).2 (by rw [hpot_w_zero i, freeGroupPotential_one]) A hA
    · exact (hcconj j).2 (hpot_pref_succ j).symm A hA
  refine ⟨fun v ↦ Quotient.lift (freeGroupPotential cE) (fun _ _ h ↦ by
      induction h with
      | rel _ _ hr => exact hrelV_pot _ _ hr
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2) v.1,
    fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun e₀ hq' ↦ by
      change c ⟨qE w n L e₀, hq'⟩ =
        freeGroupPotential cE (cayleyTgt e₀) - freeGroupPotential cE (cayleySrc e₀)
      rw [cayleyTgt, cayleySrc, freeGroupPotential_mul_of]
      dsimp only [Function.comp_apply, cE, cQ]; split_ifs
      · change c ⟨qE w n L e₀, hq'⟩ =
          freeGroupPotential (cQ ∘ qE w n L) e₀.1 + c ⟨qE w n L e₀, hq'⟩ -
            freeGroupPotential (cQ ∘ qE w n L) e₀.1
        ring
      · exact absurd hq' ‹_›) hq⟩

private def cayleyQuotOnE : (cayleyQuotComplex w n L).E → S :=
  fun e ↦ Quotient.lift (fun e₀ ↦ (cayleyEdgeKey w n L e₀).1)
    (fun _ _ h ↦ (Prod.ext_iff.mp h).1) e.1

private theorem cayleyQuotOnE_map_liftQWalk (W : List ((FreeGroup S × S) × Bool))
    (hW : ∀ p ∈ W, qE w n L p.1 ∈ cayleyE w n L) :
    (liftQWalk w n L W hW).map (fun p ↦ (cayleyQuotOnE w n L p.1, p.2)) =
      W.map (fun p ↦ (p.1.2, p.2)) := by
  induction W with
  | nil => rfl | cons p _ ih => rcases p with ⟨_, _⟩; exact congrArg₂ List.cons rfl (ih _)

private noncomputable def cayleyQuotHom :
    Comb2Complex.Hom (cayleyQuotComplex w n L) (presentationComb2Complex S R) where
  onV _ := (); onE := cayleyQuotOnE w n L; onF j := L[j.1].2.1
  map_src _ := rfl; map_tgt _ := rfl; map_startV _ := rfl
  map_bdry j := by
    have h := cayleyQuotOnE_map_liftQWalk w n L
      (cayleyWalk (cayleySegBase w n L j) L[j.1].2.1.1.toWord) (cayley_seg_memE w n L j).2.1
    rw [cayleyWalk_map_snd] at h
    change @FreeGroup.toWord S (Classical.decEq S) L[j.1].2.1.1 = _
    rw [Subsingleton.elim (Classical.decEq S) inferInstance]; exact h.symm

end CayleyQuotient

/-- **Combinatorial Twisted $H_2$-Nonvanishing for Finite Presentations**:
Let `S` be a finite generating type, `R : Set (FreeGroup S)` a finite set of relators, and
`χ : PresentedGroup R →* ℂˣ` a character taking a value `χ g ≠ 1` on some finite-order element
`g : PresentedGroup R`. Then there exists a nonzero vector `c : R → ℂ` in the kernel of the
`χ`-evaluated Fox matrix: for every `s : S`,
`∑ r : R, c r * charEvalRingHom R χ (PresentedGroup.foxDerivVec R r.1 s) = 0`. -/
theorem exists_ne_zero_foxEval_kernel_of_isOfFinOrder
    {S : Type*} [Finite S] (R : Set (FreeGroup S)) (hR : R.Finite)
    (χ : PresentedGroup R →* ℂˣ)
    {g : PresentedGroup R} (hfin : IsOfFinOrder g) (hne : χ g ≠ 1) :
    let _ : Fintype R := hR.fintype
    ∃ c : R → ℂ, c ≠ 0 ∧
      ∀ s : S, ∑ r : R, c r * charEvalRingHom R χ (PresentedGroup.foxDerivVec R r.1 s) = 0 := by
  classical
  let _ : Fintype R := hR.fintype
  have _ : Finite (presentationComb2Complex S R).V := by
    dsimp [presentationComb2Complex]; infer_instance
  have _ : Finite (presentationComb2Complex S R).E := by
    dsimp [presentationComb2Complex]; infer_instance
  let _ : Fintype (presentationComb2Complex S R).F := by
    dsimp [presentationComb2Complex]; exact hR.fintype
  obtain ⟨n, hnpos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective R g
  have hw_mem : w ^ n ∈ Subgroup.normalClosure R :=
    PresentedGroup.mk_eq_one_iff.mp (by rw [map_pow]; exact hgn)
  obtain ⟨Lpos, hLpos⟩ := mem_normalClosure_iff_list hw_mem
  let L : List (FreeGroup S × R × Bool) := Lpos.reverse.map (fun p ↦ (p.1, p.2.1, !p.2.2))
  have hprod : cayleyPref w n L L.length = 1 := by
    simp only [cayleyPref, List.take_length, L]; rw [list_prod_conjElt_inv, ← hLpos, mul_inv_cancel]
  have hfinE : (cayleyE w n L).Finite := (List.finite_toSet (cayleyUWalk w n L)).image _
  have _ : Finite (cayleyQuotComplex w n L).E := hfinE.to_subtype
  have _ : Finite (cayleyQuotComplex w n L).V :=
    (((Set.finite_singleton _).union (hfinE.image _)).union (hfinE.image _)).to_subtype
  have _ : Finite (cayleyQuotComplex w n L).F := inferInstanceAs (Finite (Fin L.length))
  have hw_edge0 : ∀ p ∈ cayleyWalk (1 : FreeGroup S) w.toWord,
      qE w n L p.1 ∈ cayleyE w n L := fun p hp ↦ cayley_memE w n L (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(⟨0, hnpos⟩ : Fin n), List.mem_finRange _, by simpa using hp⟩))
  let φ := cayleyQuotHom w n L; let W_M := liftQWalk w n L (cayleyWalk 1 w.toWord) hw_edge0
  have h1V : qV w n L 1 ∈ cayleyV w n L := Or.inl (Or.inl rfl)
  have hwV : qV w n L w ∈ cayleyV w n L := memV_of_walk w n L h1V (by
    simpa [FreeGroup.mk_toWord] using isWalkFromTo_cayleyWalk (1 : FreeGroup S) w.toWord) hw_edge0
  have hW_M : IsWalkFromTo (cayleyQuotComplex w n L).src (cayleyQuotComplex w n L).tgt
      ⟨qV w n L 1, h1V⟩ ⟨qV w n L 1, h1V⟩ W_M := by
    have hwalk := isWalkFromTo_cayleyWalk (1 : FreeGroup S) w.toWord
    rw [one_mul, FreeGroup.mk_toWord] at hwalk
    have hproj := isWalkFromTo_liftQWalk w n L hw_edge0 h1V hwV hwalk
    have hw_eq_1 : qV w n L w = qV w n L 1 :=
      Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨⟨1, by
        by_contra hlt; have hn1 : n = 1 := by omega
        rw [hn1, pow_one] at hgn; exact hne (by rw [hgn, map_one])⟩, [], List.nil_prefix,
        by simp [← FreeGroup.one_eq_mk], by simp [← FreeGroup.one_eq_mk]⟩))
    have hsub : (⟨qV w n L w, hwV⟩ : cayleyVSub w n L) = ⟨qV w n L 1, h1V⟩ :=
      Subtype.ext hw_eq_1
    exact hsub ▸ hproj
  let ρ : (presentationComb2Complex S R).E → ℂˣ := charCocycle R χ
  have hWne_M : walkProd (ρ ∘ φ.onE) W_M ≠ 1 := by
    change walkProd ((charCocycle R χ) ∘ cayleyQuotOnE w n L)
      (liftQWalk w n L (cayleyWalk 1 w.toWord) hw_edge0) ≠ 1
    erw [← walkProd_map (cayleyQuotOnE w n L) (charCocycle R χ), cayleyQuotOnE_map_liftQWalk]
    rw [cayleyWalk_map_snd, walkProd_charCocycle, FreeGroup.mk_toWord]
    exact hne
  have hcoc (r : (presentationComb2Complex S R).F) :
      walkProd ρ ((presentationComb2Complex S R).bdry r) = 1 := by
    change walkProd (charCocycle R χ) r.1.toWord = 1
    rw [walkProd_charCocycle, FreeGroup.mk_toWord, PresentedGroup.one_of_mem r.2, map_one]
  have hnot_inj : ¬ Function.Injective (twistedD2 (presentationComb2Complex S R) ρ) :=
    not_injective_twistedD2_of_tower φ (isConnected_cayleyQuotComplex w n L)
      (isCohomologicallyTrivial_cayleyQuotComplex w n L hnpos hprod) ρ hcoc hW_M hWne_M
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨c, hc0, hcne⟩ := hnot_inj; refine ⟨c, hcne, fun s ↦ ?_⟩
  let sE : (presentationComb2Complex S R).E := s
  have hs := congrFun hc0 sE; rw [twistedD2_apply, Pi.zero_apply] at hs
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hs
  change c r * charEvalRingHom R χ (PresentedGroup.foxDerivVec R r.1 s) =
    c r * walkFox (charCocycle R χ) r.1.toWord s
  rw [walkFox_charCocycle, FreeGroup.mk_toWord]

end Presentation2Complex

/-! ### 2. Separating One-Generator Witnesses -/

section Witnesses

/-- Positive witness on `S = Unit` and `R = {FreeGroup.of () ^ 2}` ($\mathbb{Z}/2\mathbb{Z}$):
for the sign character `χ` sending `FreeGroup.of ()` to `-1`, the generator has order `2`,
`χ g ≠ 1`, and the nonzero constant vector `fun _ ↦ 1` lies in the kernel of the `χ`-evaluated
Fox matrix. -/
theorem exists_foxEval_kernel_unit_sq_sign :
    let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}
    let _ : Fintype R := (Set.finite_singleton _).fintype
    ∃ χ : PresentedGroup R →* ℂˣ, ∃ g : PresentedGroup R,
      IsOfFinOrder g ∧ χ g ≠ 1 ∧ (fun _ : R ↦ (1 : ℂ)) ≠ 0 ∧
        ∀ s : Unit, ∑ r : R, (1 : ℂ) *
          charEvalRingHom R χ (PresentedGroup.foxDerivVec R r.1 s) = 0 := by
  intro R _; have hrel : ∀ r ∈ R, FreeGroup.lift (fun _ : Unit ↦ (-1 : ℂˣ)) r = 1 := fun r hr ↦ by
    rw [Set.mem_singleton_iff.mp hr, map_pow, FreeGroup.lift_apply_of]; norm_num
  let χ : PresentedGroup R →* ℂˣ := PresentedGroup.toGroup hrel
  let g : PresentedGroup R := PresentedGroup.of ()
  refine ⟨χ, g, isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, ?_⟩, ?_, ?_, fun s ↦ ?_⟩
  · change (PresentedGroup.mk R (FreeGroup.of ())) ^ 2 = 1
    rw [← map_pow]; exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  · change χ (PresentedGroup.of ()) ≠ 1; rw [PresentedGroup.toGroup.of]
    intro h; have := congrArg Units.val h; norm_num at this
  · intro h; have h1 := congrFun h ⟨FreeGroup.of () ^ 2, Set.mem_singleton _⟩; norm_num at h1
  · obtain rfl := Subsingleton.elim s ()
    have huniq (r : R) : r = ⟨FreeGroup.of () ^ 2, Set.mem_singleton _⟩ :=
      Subtype.ext (Set.mem_singleton_iff.mp r.2)
    rw [Finset.sum_eq_single ⟨FreeGroup.of () ^ 2, Set.mem_singleton _⟩
      (fun r _ hr ↦ absurd (huniq r) hr) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hfox : PresentedGroup.foxDerivVec R (FreeGroup.of () ^ 2) () =
        1 + MonoidAlgebra.single g (1 : ℤ) := by
      rw [pow_two, PresentedGroup.foxDerivVec_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        PresentedGroup.foxDerivVec_of_self, mul_one]; rfl
    have hχg : (χ g : ℂ) = -1 := by simp [χ, g, PresentedGroup.toGroup.of]
    rw [one_mul, hfox, map_add, map_one, charEvalRingHom_single, Int.cast_one, one_mul, hχg]; ring

/-- Sharpness witness on `S = Unit` and `R = {FreeGroup.of ()}` (trivial group): every
character `χ` is identically `1`, and the $1 \times 1$ evaluated Fox matrix is `(1)` with
trivial kernel `{0}`. -/
theorem foxEval_kernel_trivial_unit :
    let R : Set (FreeGroup Unit) := {FreeGroup.of ()}
    let _ : Fintype R := (Set.finite_singleton _).fintype
    ∀ χ : PresentedGroup R →* ℂˣ, (∀ g : PresentedGroup R, χ g = 1) ∧
      ∀ c : R → ℂ, (∀ s : Unit, ∑ r : R, c r *
        charEvalRingHom R χ (PresentedGroup.foxDerivVec R r.1 s) = 0) → c = 0 := by
  intro R _ χ
  have htriv (g : PresentedGroup R) : g = 1 := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective R g
    induction w using FreeGroup.induction_on with
    | one => exact map_one _
    | of x => obtain rfl := Subsingleton.elim x (); exact PresentedGroup.one_of_mem rfl
    | inv_of _ ih => rw [map_inv, ih, inv_one]
    | mul _ _ ihx ihy => rw [map_mul, ihx, ihy, mul_one]
  refine ⟨fun g ↦ by rw [htriv g, map_one], fun c hc ↦ ?_⟩
  have h0 := hc ()
  have huniq (r : R) : r = ⟨FreeGroup.of (), Set.mem_singleton _⟩ :=
    Subtype.ext (Set.mem_singleton_iff.mp r.2)
  rw [Finset.sum_eq_single ⟨FreeGroup.of (), Set.mem_singleton _⟩
    (fun r _ hr ↦ absurd (huniq r) hr) (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
  rw [PresentedGroup.foxDerivVec_of_self, map_one, mul_one] at h0
  funext r; rw [huniq r, h0]; rfl

end Witnesses

end AlgebraicTopology
