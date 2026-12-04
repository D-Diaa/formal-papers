module

public import PaperLib.GroupTheory.Artin.GarsideGreedyNormalForm.GarsideNormalForm
public import PaperLib.Computability.EffectiveAlgebra.Conjugacy

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Group-of-Fractions Word Problem and Elrifai--Morton Super-Summit-Set Conjugacy

Completes Garside algorithmic theory on `GarsideNormalForm` under standard Lean axioms:
1. **Fractions and Word Problem**: `leftGreedyNormalForm`, computable syntactic normal form
   `synthNormalForm` (`Computable (synthNormalForm tbl)`), Ore fractions,
   `Group.HasSolvableWordProblem`, and `garside_embedsIn_groupOfFractions_decidableWord`.
2. **Invariants and Duality**: `groupLeftDvd`, `garsideInf`, `garsideSup`, `garsideCanonLen`,
   inversion duality, and `garsideInf_le_garsideSup_of_isConj`.
3. **Super-Summit Conjugacy**: `cycling`, `decycling`, finite nonempty `SuperSummitSet`,
   `isConj_iff_superSummitSet_eq`, and witnesses (`TwistedNatProd`, `Multiplicative ℤ`).
-/

public section

universe u

namespace Dynamics.SoficSturmianGarside

open Monoid Semigroup
open Semigroup.EnvelopingGroup (ofMonoidHom)

section WordProblemAndInvariants
variable {M : Type u} [Monoid M]
/-- Canonical left-greedy normal form `(p, l) : ℤ × List M` of `g : EnvelopingGroup M`. -/
noncomputable def leftGreedyNormalForm (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : ℤ × List M := (garside_uniqueLeftGreedyNormalForm G g).choose
theorem leftGreedyNormalForm_def (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    leftGreedyNormalForm G g = (garside_uniqueLeftGreedyNormalForm G g).choose := by rfl
theorem isLeftGreedyNormalForm_leftGreedyNormalForm (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) :
    IsLeftGreedyNormalForm G (leftGreedyNormalForm G g).1 (leftGreedyNormalForm G g).2 g :=
  (garside_uniqueLeftGreedyNormalForm G g).choose_spec.1
theorem leftGreedyNormalForm_eq_of_isLeftGreedyNormalForm (G : GarsideMonoid M) [Nontrivial M]
    {p : ℤ} {l : List M} {g : EnvelopingGroup M} (h : IsLeftGreedyNormalForm G p l g) :
    leftGreedyNormalForm G g = (p, l) :=
  ((garside_uniqueLeftGreedyNormalForm G g).choose_spec.2 (p, l) h).symm
theorem eq_delta_zpow_mul_prod_leftGreedyNormalForm (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : g = (ofMonoidHom G.delta) ^ (leftGreedyNormalForm G g).1 *
      ofMonoidHom (leftGreedyNormalForm G g).2.prod :=
  ((isLeftGreedyNormalForm_iff G _ _ g).mp (isLeftGreedyNormalForm_leftGreedyNormalForm G g)).2
theorem leftGreedyNormalForm_injective (G : GarsideMonoid M) [Nontrivial M] :
    Function.Injective (leftGreedyNormalForm G) := fun g₁ g₂ h ↦ by
  rw [eq_delta_zpow_mul_prod_leftGreedyNormalForm G g₁,
    eq_delta_zpow_mul_prod_leftGreedyNormalForm G g₂, h]
theorem eq_iff_leftGreedyNormalForm_eq (G : GarsideMonoid M) [Nontrivial M]
    (g₁ g₂ : EnvelopingGroup M) :
    g₁ = g₂ ↔ leftGreedyNormalForm G g₁ = leftGreedyNormalForm G g₂ :=
  (leftGreedyNormalForm_injective G).eq_iff.symm
/-- Evaluation of a signed word over `M` in `EnvelopingGroup M`. -/
def evalSignedWord (w : List (M × Bool)) : EnvelopingGroup M :=
  (w.map fun sb ↦ if sb.2 then ofMonoidHom sb.1 else (ofMonoidHom sb.1)⁻¹).prod
theorem evalSignedWord_def (w : List (M × Bool)) : evalSignedWord w =
    (w.map fun sb ↦ if sb.2 then ofMonoidHom sb.1 else (ofMonoidHom sb.1)⁻¹).prod := by rfl
@[simp] theorem evalSignedWord_nil : evalSignedWord ([] : List (M × Bool)) = 1 := by rfl
@[simp] theorem evalSignedWord_append (w₁ w₂ : List (M × Bool)) :
    evalSignedWord (w₁ ++ w₂) = evalSignedWord w₁ * evalSignedWord w₂ := by
  simp [evalSignedWord]
/-- Evaluation of a signed word over indexed simple generators `e : Fin n ≃ leftDivisors Δ`. -/
def evalFinWord {G : GarsideMonoid M} {n : ℕ} (e : Fin n ≃ leftDivisors G.delta)
    (w : List (Fin n × Bool)) : EnvelopingGroup M :=
  evalSignedWord (w.map fun sb ↦ ((e sb.1).1, sb.2))
theorem evalFinWord_def {G : GarsideMonoid M} {n : ℕ} (e : Fin n ≃ leftDivisors G.delta)
    (w : List (Fin n × Bool)) :
    evalFinWord e w = evalSignedWord (w.map fun sb ↦ ((e sb.1).1, sb.2)) := by rfl
@[simp] theorem evalFinWord_nil {G : GarsideMonoid M} {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) : evalFinWord e [] = 1 := by rfl
@[simp] theorem evalFinWord_cons {G : GarsideMonoid M} {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (sb : Fin n × Bool) (w : List (Fin n × Bool)) :
    evalFinWord e (sb :: w) =
      (if sb.2 then ofMonoidHom (e sb.1).1 else (ofMonoidHom (e sb.1).1)⁻¹) *
        evalFinWord e w := by simp [evalFinWord, evalSignedWord]
@[simp] theorem evalFinWord_append {G : GarsideMonoid M} {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (w₁ w₂ : List (Fin n × Bool)) :
    evalFinWord e (w₁ ++ w₂) = evalFinWord e w₁ * evalFinWord e w₂ := by simp [evalFinWord]
/-- Evaluation of a syntactic normal form `(p, l) : ℤ × List (Fin n)` in `EnvelopingGroup M`. -/
def evalNormalForm {G : GarsideMonoid M} {n : ℕ} (e : Fin n ≃ leftDivisors G.delta)
    (nf : ℤ × List (Fin n)) : EnvelopingGroup M :=
  (ofMonoidHom G.delta) ^ nf.1 * ofMonoidHom (nf.2.map fun i ↦ (e i).1).prod
theorem evalNormalForm_def {G : GarsideMonoid M} {n : ℕ} (e : Fin n ≃ leftDivisors G.delta)
    (nf : ℤ × List (Fin n)) : evalNormalForm e nf =
      (ofMonoidHom G.delta) ^ nf.1 * ofMonoidHom (nf.2.map fun i ↦ (e i).1).prod := by rfl
/-- Left and right Ore fraction decompositions over `M`. -/
theorem exists_left_and_right_fraction (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : (∃ a b : M, g = (ofMonoidHom a)⁻¹ * ofMonoidHom b) ∧
      (∃ c d : M, g = ofMonoidHom c * (ofMonoidHom d)⁻¹) := by
  obtain ⟨⟨p, l⟩, hnf⟩ := (garside_uniqueLeftGreedyNormalForm G g).exists
  have hg := ((isLeftGreedyNormalForm_iff G p l g).mp hnf).2; by_cases hp : 0 ≤ p
  · have hpos : g = ofMonoidHom (G.delta ^ p.toNat * l.prod) := by
      rw [hg, map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hp]
    exact ⟨⟨1, G.delta ^ p.toNat * l.prod, by simp [hpos]⟩,
      ⟨G.delta ^ p.toNat * l.prod, 1, by simp [hpos]⟩⟩
  · have hneg : (ofMonoidHom G.delta ^ (-p).toNat)⁻¹ = ofMonoidHom G.delta ^ p := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    exact ⟨⟨G.delta ^ (-p).toNat, l.prod, by rw [hg, map_pow, hneg]⟩,
      ⟨garsideConjPow G p l.prod, G.delta ^ (-p).toNat,
        by rw [hg, delta_zpow_mul_ofMonoidHom G p l.prod, map_pow, hneg]⟩⟩
private theorem mul_delta_pow_eq (G : GarsideMonoid M) (k : ℕ) (x : M) :
    G.delta ^ k * x = garsideConjPow G (k : ℤ) x * G.delta ^ k :=
  envelopingGroup_ofMonoidHom_injective G <| by
    simpa [map_mul, map_pow, zpow_natCast] using delta_zpow_mul_ofMonoidHom G (k : ℤ) x
private theorem garsideConjPow_add (G : GarsideMonoid M) (a b : ℤ) (x : M) :
    garsideConjPow G (a + b) x = garsideConjPow G a (garsideConjPow G b x) :=
  envelopingGroup_ofMonoidHom_injective G <| by
    simp only [ofMonoidHom_garsideConjPow, zpow_add]; rfl
private theorem garsideConjPow_zero (G : GarsideMonoid M) (x : M) : garsideConjPow G 0 x = x :=
  envelopingGroup_ofMonoidHom_injective G <| by rw [ofMonoidHom_garsideConjPow, zpow_zero]; rfl
private theorem delta_zpow_mul_garsideConjPow_neg (G : GarsideMonoid M) (a : ℤ) (x : M) :
    (ofMonoidHom G.delta) ^ a * ofMonoidHom (garsideConjPow G (-a) x) =
      ofMonoidHom x * (ofMonoidHom G.delta) ^ a := by
  rw [delta_zpow_mul_ofMonoidHom G a, ← garsideConjPow_add, add_neg_cancel, garsideConjPow_zero]
private theorem garsideConjPow_one_eq (G : GarsideMonoid M) (x : M) :
    garsideConjPow G 1 x = garsideConjEquiv G x :=
  envelopingGroup_ofMonoidHom_injective G <| mul_right_cancel (b := ofMonoidHom G.delta) <| by
    have h1 := delta_zpow_mul_ofMonoidHom G 1 x; rw [zpow_one] at h1
    rw [← h1, ← map_mul, delta_mul_eq_garsideConjEquiv_mul_delta, map_mul]
private theorem garsideConjPow_neg_one_eq (G : GarsideMonoid M) (x : M) :
    garsideConjPow G (-1) x = (garsideConjEquiv G).symm x :=
  (garsideConjEquiv G).injective <| by rw [MulEquiv.apply_symm_apply, ← garsideConjPow_one_eq,
    ← garsideConjPow_add, add_neg_cancel, garsideConjPow_zero]
private theorem exists_simple_tail_of_simple_mul (G : GarsideMonoid M) {a b : M}
    (ha : a ∈ leftDivisors G.delta) (hb : b ∈ leftDivisors G.delta) :
    ∃ e : M, e ∈ leftDivisors G.delta ∧ a * b = leftGreedyHead G (a * b) * e := by
  have _ := G.isGaussian.isCancelMul
  rcases (leftGreedyHead_def G (a * b) ▸ (leftDvd_leftGcd_iff G a (a * b) G.delta).mpr
    ⟨⟨b, rfl⟩, mem_leftDivisors_iff.mp ha⟩) with ⟨c, hc⟩
  rcases leftGreedyHead_leftDvd G (a * b) with ⟨e, he⟩
  exact ⟨e, right_mem_leftDivisors_of_mul_mem G
    ((mul_left_cancel (a := a) (by rw [← mul_assoc, ← hc, ← he]) : b = c * e) ▸ hb), he⟩
/-- Finite syntactic rewrite table on `Fin n` encoding simple-element operations: identity
`oneIdx`, Garside element `deltaIdx`, conjugation `tau`/`tauInv`, right complement `rcomp`, and
left-weighted pair splitter `split`. -/
@[ext] structure GarsideSimpleTable (n : ℕ) where
  /-- Index of `1` in `[1, Δ]`. -/ oneIdx : Fin n
  /-- Index of `Δ` in `[1, Δ]`. -/ deltaIdx : Fin n
  /-- Conjugation table `τ(s)`. -/ tau : Fin n → Fin n
  /-- Inverse conjugation table `τ⁻¹(s)`. -/ tauInv : Fin n → Fin n
  /-- Right complement table `∂_R(s)`. -/ rcomp : Fin n → Fin n
  /-- Left-weighted pair splitter `(a, b) ↦ (a', b')`. -/ split : Fin n → Fin n → Fin n × Fin n

/-- Conjugation action `(τ/τ⁻¹)^|k|` on `Fin n` in `GarsideSimpleTable`. -/
@[expose] def synthTauPow {n : ℕ} (tbl : GarsideSimpleTable n) (k : ℤ) (i : Fin n) : Fin n :=
  if 0 ≤ k then (tbl.tau)^[k.natAbs] i else (tbl.tauInv)^[k.natAbs] i
/-- Lookup table inserting every simple `x : Fin n` on the left of a greedy tail. -/
@[expose] def insertTable {n : ℕ} (tbl : GarsideSimpleTable n) :
    List (Fin n) → List (ℕ × List (Fin n))
  | [] => (List.finRange n).map fun x ↦ if x = tbl.oneIdx then (0, []) else (0, [x])
  | y :: ys => (List.finRange n).map fun x ↦ if x = tbl.oneIdx then (0, y :: ys) else
      let ab := tbl.split x y; let kr := ((insertTable tbl ys)[ab.2.1]?).getD (0, [])
      if ab.1 = tbl.deltaIdx then (kr.1 + 1, kr.2) else (kr.1, ab.1 :: kr.2)
/-- Left-insertion of a simple element `x : Fin n` into a left-greedy simple list `r`. -/
@[expose] def synthInsertSimple {n : ℕ} (tbl : GarsideSimpleTable n) (x : Fin n)
    (r : List (Fin n)) : ℕ × List (Fin n) :=
  if x = tbl.oneIdx then (0, r) else if x = tbl.deltaIdx then (1, r)
  else ((insertTable tbl r)[x.1]?).getD (0, [])
/-- Prepending step of a signed generator `(x, b)` onto a syntactic normal form `(k, r)`. -/
@[expose] def synthConsSigned {n : ℕ} (tbl : GarsideSimpleTable n) (sb : Fin n × Bool)
    (nf : ℤ × List (Fin n)) : ℤ × List (Fin n) := let k' := if sb.2 then nf.1 else nf.1 - 1
  let res := synthInsertSimple tbl
    (synthTauPow tbl (-k') (if sb.2 then sb.1 else tbl.rcomp sb.1)) nf.2; (k' + res.1, res.2)
/-- Syntactic left-greedy normal-form algorithm on signed words over `Fin n` using `tbl`. -/
@[expose] def synthNormalForm {n : ℕ} (tbl : GarsideSimpleTable n)
    (w : List (Fin n × Bool)) : ℤ × List (Fin n) := w.foldr (synthConsSigned tbl) (0, [])
@[simp] theorem synthNormalForm_nil {n : ℕ} (tbl : GarsideSimpleTable n) :
    synthNormalForm tbl [] = (0, []) := by rfl
@[simp] theorem synthNormalForm_cons {n : ℕ} (tbl : GarsideSimpleTable n) (sb : Fin n × Bool)
    (w : List (Fin n × Bool)) :
    synthNormalForm tbl (sb :: w) = synthConsSigned tbl sb (synthNormalForm tbl w) := by rfl

section PrimrecHelpers
open Primrec (fst snd pair const cond succ)

private theorem primrec_finIterate {n : ℕ} (f : Fin n → Fin n) :
    Primrec₂ (fun (m : ℕ) (i : Fin n) ↦ f^[m] i) := Primrec₂.mk <| ((Primrec.nat_rec
  (Primrec.id (α := Fin n)) ((Primrec.dom_finite f).comp (snd.comp snd)).to₂).comp snd
  fst).of_eq fun ⟨m, _⟩ ↦ Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ← ih]) m
private theorem primrec_synthTauPow {n : ℕ} (tbl : GarsideSimpleTable n) :
    Primrec₂ (synthTauPow tbl) := Primrec₂.mk <| Primrec.ite
  (((Primrec.sumCasesOn Computability.primrec_intEquivNatSumNat (const true).to₂
    (const false).to₂).of_eq fun z ↦ by cases z <;> rfl).primrecPred.comp fst)
  ((primrec_finIterate tbl.tau).comp (Computability.primrec_int_natAbs.comp fst) snd)
  ((primrec_finIterate tbl.tauInv).comp (Computability.primrec_int_natAbs.comp fst) snd)
private theorem primrec_insertTable {n : ℕ} (tbl : GarsideSimpleTable n) :
    Primrec (insertTable tbl) := by
  let step : (Fin n × List (Fin n) × List (ℕ × List (Fin n))) → Fin n → ℕ × List (Fin n) :=
    fun q x ↦ if x = tbl.oneIdx then (0, q.1 :: q.2.1) else let ab := tbl.split x q.1
      let kr := (q.2.2[ab.2.1]?).getD (0, [])
      if ab.1 = tbl.deltaIdx then (kr.1 + 1, kr.2) else (kr.1, ab.1 :: kr.2)
  have hstep : Primrec₂ step :=
    have hab := (Primrec.dom_finite (Function.uncurry tbl.split)).comp (pair snd (fst.comp fst))
    have hkr := Primrec.option_getD.comp (Primrec.list_getElem?.comp
      (snd.comp (snd.comp fst)) (Primrec.fin_val.comp (snd.comp hab))) (const (0, []))
    Primrec₂.mk <| Primrec.ite (Primrec.eq.comp snd (const tbl.oneIdx))
      (pair (const 0) (Primrec.list_cons.comp (fst.comp fst) (fst.comp (snd.comp fst))))
      (Primrec.ite (Primrec.eq.comp (fst.comp hab) (const tbl.deltaIdx))
        (pair (succ.comp (fst.comp hkr)) (snd.comp hkr))
        (pair (fst.comp hkr) (Primrec.list_cons.comp (fst.comp hab) (snd.comp hkr))))
  refine (Primrec.list_rec Primrec.id (const (insertTable tbl [])) (Primrec.to₂
    ((Primrec.list_map (const (List.finRange n)) hstep).comp snd))).of_eq fun r ↦ ?_
  induction r with | nil => rfl | cons y ys ih =>
    change List.map (step (y, ys, List.recOn ys _ _)) (List.finRange n) = _
    rw [show (List.recOn ys (insertTable tbl []) fun b l IH ↦
      List.map (step (ys, b, l, IH).2) (List.finRange n)) = insertTable tbl ys from ih]; rfl
private theorem primrec_synthInsertSimple {n : ℕ} (tbl : GarsideSimpleTable n) :
    Primrec₂ (synthInsertSimple tbl) := Primrec₂.mk <| Primrec.ite
  (Primrec.eq.comp fst (const tbl.oneIdx)) (pair (const 0) snd)
  (Primrec.ite (Primrec.eq.comp fst (const tbl.deltaIdx)) (pair (const 1) snd)
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp
      ((primrec_insertTable tbl).comp snd) (Primrec.fin_val.comp fst)) (const (0, []))))
private theorem primrec_synthConsSigned {n : ℕ} (tbl : GarsideSimpleTable n) :
    Primrec₂ (synthConsSigned tbl) := by
  have hk' : Primrec (fun p : (Fin n × Bool) × (ℤ × List (Fin n)) ↦
      if p.1.2 then p.2.1 else p.2.1 - 1) := (cond (snd.comp fst) (fst.comp snd)
    (Computability.primrec_int_sub.comp (fst.comp snd) (const 1))).of_eq fun p ↦ by
    cases p.1.2 <;> rfl
  have hx0 : Primrec (fun p : (Fin n × Bool) × (ℤ × List (Fin n)) ↦
      if p.1.2 then p.1.1 else tbl.rcomp p.1.1) := (cond (snd.comp fst) (fst.comp fst)
    ((Primrec.dom_finite tbl.rcomp).comp (fst.comp fst))).of_eq fun p ↦ by cases p.1.2 <;> rfl
  have hres := (primrec_synthInsertSimple tbl).comp
    ((primrec_synthTauPow tbl).comp (Computability.primrec_int_neg.comp hk') hx0) (snd.comp snd)
  exact Primrec₂.mk <| pair (Computability.primrec_int_add.comp hk'
    (Computability.primrec_int_ofNat.comp (fst.comp hres))) (snd.comp hres)

end PrimrecHelpers

/-- `synthNormalForm tbl` is primitive recursive for every finite table `tbl`. -/
theorem primrec_synthNormalForm {n : ℕ} (tbl : GarsideSimpleTable n) :
    Primrec (synthNormalForm tbl) := Primrec.list_foldr Primrec.id (Primrec.const (0, []))
  (Primrec.to₂ ((primrec_synthConsSigned tbl).comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)))
/-- `synthNormalForm tbl` is computable for every finite table `tbl`. -/
theorem computable_synthNormalForm {n : ℕ} (tbl : GarsideSimpleTable n) :
    Computable (synthNormalForm tbl) := (primrec_synthNormalForm tbl).to_comp

/-- Canonical finite syntactic rewrite table for `G` and `e : Fin n ≃ leftDivisors Δ`. -/
noncomputable def garsideSimpleTable (G : GarsideMonoid M) {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) : GarsideSimpleTable n where
  oneIdx := e.symm ⟨1, one_mem_leftDivisors_delta G⟩
  deltaIdx := e.symm ⟨G.delta, delta_mem_leftDivisors_delta G⟩
  tau i := e.symm ⟨garsideConjEquiv G (e i).1,
    (garsideConjEquiv_mem_leftDivisors_iff G _).mpr (e i).2⟩
  tauInv i := e.symm ⟨(garsideConjEquiv G).symm (e i).1, by
    rw [← garsideConjEquiv_mem_leftDivisors_iff G, MulEquiv.apply_symm_apply]; exact (e i).2⟩
  rcomp i := e.symm ⟨rightComplement G (e i).1, rightComplement_mem_leftDivisors G (e i).2⟩
  split a b := let x := leftGreedyHead G ((e a).1 * (e b).1)
    let hy := exists_simple_tail_of_simple_mul G (e a).2 (e b).2
    (e.symm ⟨x, leftGreedyHead_mem_leftDivisors G _⟩, e.symm ⟨hy.choose, hy.choose_spec.1⟩)

theorem garsideSimpleTable_oneIdx (G : GarsideMonoid M) {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) : (e (garsideSimpleTable G e).oneIdx).1 = 1 :=
  congrArg Subtype.val (e.apply_symm_apply _)
theorem garsideSimpleTable_deltaIdx (G : GarsideMonoid M) {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) : (e (garsideSimpleTable G e).deltaIdx).1 = G.delta :=
  congrArg Subtype.val (e.apply_symm_apply _)
theorem garsideSimpleTable_tau (G : GarsideMonoid M) {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (i : Fin n) :
    (e ((garsideSimpleTable G e).tau i)).1 = garsideConjEquiv G (e i).1 :=
  congrArg Subtype.val (e.apply_symm_apply _)
theorem garsideSimpleTable_tauInv (G : GarsideMonoid M) {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (i : Fin n) :
    (e ((garsideSimpleTable G e).tauInv i)).1 = (garsideConjEquiv G).symm (e i).1 :=
  congrArg Subtype.val (e.apply_symm_apply _)
theorem garsideSimpleTable_rcomp (G : GarsideMonoid M) {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (i : Fin n) :
    (e ((garsideSimpleTable G e).rcomp i)).1 = rightComplement G (e i).1 :=
  congrArg Subtype.val (e.apply_symm_apply _)
theorem garsideSimpleTable_split (G : GarsideMonoid M) {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (a b : Fin n) :
    (e ((garsideSimpleTable G e).split a b).1).1 = leftGreedyHead G ((e a).1 * (e b).1) ∧
      (e a).1 * (e b).1 = (e ((garsideSimpleTable G e).split a b).1).1 *
        (e ((garsideSimpleTable G e).split a b).2).1 := by
  dsimp only [garsideSimpleTable]; rw [congrArg Subtype.val (e.apply_symm_apply _),
    congrArg Subtype.val (e.apply_symm_apply _)]
  exact ⟨rfl, (exists_simple_tail_of_simple_mul G (e a).2 (e b).2).choose_spec.2⟩
private theorem garsideSimpleTable_tauPow (G : GarsideMonoid M) {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (k : ℤ) (i : Fin n) :
    (e (synthTauPow (garsideSimpleTable G e) k i)).1 = garsideConjPow G k (e i).1 := by
  have hiter : ∀ (f : Fin n → Fin n) (c : ℤ), (∀ j, (e (f j)).1 = garsideConjPow G c (e j).1) →
      ∀ (m : ℕ) j, (e (f^[m] j)).1 = garsideConjPow G ((m : ℤ) * c) (e j).1 :=
    fun f c hf m j ↦ by induction m with
      | zero => simpa using (garsideConjPow_zero G (e j).1).symm
      | succ m ih => rw [Function.iterate_succ_apply', hf, ih, ← garsideConjPow_add,
          Nat.cast_succ, add_mul, one_mul, add_comm ((m : ℤ) * c) c]
  have htau := hiter (garsideSimpleTable G e).tau 1 fun j ↦
    (garsideSimpleTable_tau G e j).trans (garsideConjPow_one_eq G _).symm
  have htauInv := hiter (garsideSimpleTable G e).tauInv (-1) fun j ↦
    (garsideSimpleTable_tauInv G e j).trans (garsideConjPow_neg_one_eq G _).symm
  dsimp only [synthTauPow]; split_ifs with hk
  · rw [htau, mul_one, Int.ofNat_natAbs_of_nonneg hk]
  · rw [htauInv, mul_neg_one, ← Int.natAbs_neg, Int.ofNat_natAbs_of_nonneg (by omega), neg_neg]
private theorem insertTable_getD_step {n : ℕ} (tbl : GarsideSimpleTable n)
    (r : List (Fin n)) (x : Fin n) : ((insertTable tbl r)[x.1]?).getD (0, []) = match r with
      | [] => if x = tbl.oneIdx then (0, []) else (0, [x])
      | y :: ys => if x = tbl.oneIdx then (0, y :: ys) else
        let ab := tbl.split x y; let kr := ((insertTable tbl ys)[ab.2.1]?).getD (0, [])
        if ab.1 = tbl.deltaIdx then (kr.1 + 1, kr.2) else (kr.1, ab.1 :: kr.2) := by
  cases r <;> simp only [insertTable, List.getElem?_eq_getElem
    (by simp : x.1 < ((List.finRange n).map _).length), List.getElem_map,
    List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.getD_some]

private theorem insertTable_spec (G : GarsideMonoid M) {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) : ∀ (r : List (Fin n)) (x : Fin n),
      IsLeftGreedyChain G (r.map fun i ↦ (e i).1) → x ≠ (garsideSimpleTable G e).deltaIdx →
      let tbl := garsideSimpleTable G e; let kr := ((insertTable tbl r)[x.1]?).getD (0, [])
      IsLeftGreedyChain G (kr.2.map fun i ↦ (e i).1) ∧ (e x).1 * (r.map fun i ↦ (e i).1).prod =
        G.delta ^ kr.1 * (kr.2.map fun i ↦ (e i).1).prod := by
  set tbl := garsideSimpleTable G e
  have hs1 : (e tbl.oneIdx).1 = 1 := congrArg Subtype.val (e.apply_symm_apply _)
  have hsΔ : (e tbl.deltaIdx).1 = G.delta := congrArg Subtype.val (e.apply_symm_apply _)
  have hs_inj : Function.Injective (fun i : Fin n ↦ (e i).1) :=
    Subtype.val_injective.comp e.injective
  have hmul_eq : ∀ a b : Fin n, b ≠ tbl.deltaIdx → (tbl.split a b).2 ≠ tbl.deltaIdx := by
    intro a b hb heq; have hsp := garsideSimpleTable_split G e a b
    have hhead : (e (tbl.split a b).1).1 = G.delta := hsp.1.symm ▸ (leftGreedyHead_eq_delta_iff
      G).mpr ⟨_, by rw [hsp.2, heq, hsΔ, mul_delta_eq_delta_mul_garsideConjEquiv_symm]⟩
    rcases mem_leftDivisors_iff.mp (e a).2 with ⟨rc, hrc⟩; have _ := G.isGaussian.isCancelMul
    exact hb (hs_inj ((leftDvd_antisymm (hasNoNontrivialUnit G) (mem_leftDivisors_iff.mp
      (e b).2) ⟨(garsideConjEquiv G).symm rc, mul_left_cancel (a := (e a).1) (by rw [hsp.2,
        hhead, heq, hsΔ, ← mul_delta_eq_delta_mul_garsideConjEquiv_symm, ← mul_assoc,
        ← hrc])⟩).trans hsΔ.symm))
  intro r; induction r with
  | nil =>
    intro x _ hxΔ; dsimp only; rw [insertTable_getD_step]; by_cases hx1 : x = tbl.oneIdx
    · subst hx1; simp [hs1]
    · simp only [hx1, ↓reduceIte, List.map_nil, List.prod_nil, pow_zero, one_mul, List.map_cons,
        List.prod_singleton, isLeftGreedyChain_singleton, isProperSimple_iff]
      exact ⟨⟨(e x).2, fun h ↦ hx1 (hs_inj (h.trans hs1.symm)), fun h ↦ hxΔ (hs_inj
        (h.trans hsΔ.symm))⟩, mul_one _⟩
  | cons y ys ih =>
    intro x hr hxΔ; dsimp only; rw [insertTable_getD_step]; by_cases hx1 : x = tbl.oneIdx
    · subst hx1; simp only [↓reduceIte, pow_zero, one_mul]; exact ⟨hr, by simp [hs1]⟩
    · set a := (tbl.split x y).1; set b := (tbl.split x y).2
      set kr := ((insertTable tbl ys)[b.1]?).getD (0, [])
      have hsp := garsideSimpleTable_split G e x y
      obtain ⟨ih_ch, ih_eq⟩ := ih b (isLeftGreedyChain_tail hr) (hmul_eq x y fun h ↦
        ((isProperSimple_iff G _).mp (isProperSimple_of_mem_isLeftGreedyChain hr
          List.mem_cons_self)).2.2 (h ▸ hsΔ))
      have hhead : leftGreedyHead G ((e x).1 * ((y :: ys).map fun i ↦ (e i).1).prod) =
          (e a).1 := by rw [List.map_cons, List.prod_cons, leftGreedyHead_mul G (e x).1, (by
        simpa [List.map_cons] using leftGreedyHead_prod_of_isLeftGreedyChain G hr :
        leftGreedyHead G ((e y).1 * (ys.map fun i ↦ (e i).1).prod) = (e y).1), ← hsp.1]
      simp only [hx1, ↓reduceIte]; split_ifs with haΔ
      · exact ⟨ih_ch, by rw [List.map_cons, List.prod_cons, ← mul_assoc, hsp.2, haΔ, hsΔ,
          mul_assoc, ih_eq, ← mul_assoc, ← pow_succ']⟩
      · have hk0 : kr.1 = 0 := by_contra fun hkpos ↦ by
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
          exact haΔ (hs_inj (((leftGreedyHead_eq_delta_iff G).mpr ⟨(garsideConjEquiv G).symm
            (e a).1 * (G.delta ^ k' * (kr.2.map fun i ↦ (e i).1).prod), by rw [List.map_cons,
            List.prod_cons, ← mul_assoc, hsp.2, mul_assoc, ih_eq, hk', pow_succ', mul_assoc,
            ← mul_assoc (e a).1, mul_delta_eq_delta_mul_garsideConjEquiv_symm,
            mul_assoc]⟩).symm.trans hhead |>.symm.trans hsΔ.symm))
        have ha_prop : IsProperSimple G (e a).1 := (isProperSimple_iff G _).mpr ⟨(e a).2,
          fun ha1 ↦ hx1 (hs_inj (((leftDvd_one_iff (hasNoNontrivialUnit G) _).mp (ha1 ▸ hsp.1 ▸
            leftGreedyHead_def G _ ▸ (leftDvd_leftGcd_iff G _ _ _).mpr ⟨⟨(e y).1, rfl⟩,
            mem_leftDivisors_iff.mp (e x).2⟩)).trans hs1.symm)),
          fun h ↦ haΔ (hs_inj (h.trans hsΔ.symm))⟩
        refine ⟨?_, by dsimp only [a, b] at hsp ih_eq hk0 ⊢; rw [List.map_cons, List.prod_cons,
          ← mul_assoc, hsp.2, mul_assoc, ih_eq, List.map_cons, List.prod_cons, hk0, pow_zero,
          one_mul, one_mul]⟩
        rw [List.map_cons]; cases hr' : kr.2 with
        | nil => exact (isLeftGreedyChain_singleton G _).mpr ha_prop
        | cons c cs =>
          rw [hr', List.map_cons] at ih_ch; rw [List.map_cons, isLeftGreedyChain_cons_cons]
          exact ⟨ha_prop, by rwa [List.map_cons, List.prod_cons, ← mul_assoc, hsp.2, mul_assoc,
            ih_eq, hk0, pow_zero, one_mul, hr', List.map_cons,
            leftGreedyHead_mul_simple_eq_self_iff G (e a).2,
            leftGreedyHead_prod_of_isLeftGreedyChain G ih_ch] at hhead, ih_ch⟩

private theorem synthInsertSimple_spec (G : GarsideMonoid M) [Nontrivial M] {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (x : Fin n) (r : List (Fin n))
    (hr : IsLeftGreedyChain G (r.map fun i ↦ (e i).1)) :
    let res := synthInsertSimple (garsideSimpleTable G e) x r
    IsLeftGreedyChain G (res.2.map fun i ↦ (e i).1) ∧ (e x).1 * (r.map fun i ↦ (e i).1).prod =
        G.delta ^ res.1 * (res.2.map fun i ↦ (e i).1).prod := by
  set tbl := garsideSimpleTable G e
  have hs1 : (e tbl.oneIdx).1 = 1 := congrArg Subtype.val (e.apply_symm_apply _)
  have hsΔ : (e tbl.deltaIdx).1 = G.delta := congrArg Subtype.val (e.apply_symm_apply _)
  by_cases hx1 : x = tbl.oneIdx
  · simpa [synthInsertSimple, hx1, hs1] using hr
  · by_cases hxΔ : x = tbl.deltaIdx
    · simpa [synthInsertSimple, hxΔ, show tbl.deltaIdx ≠ tbl.oneIdx from fun h ↦
        (delta_ne_one_iff_nontrivial G).mpr inferInstance (by rw [← hsΔ, h, hs1]), hsΔ] using hr
    · simpa [synthInsertSimple, hx1, hxΔ] using insertTable_spec G e r x hr hxΔ

/-- Every syntactic normal form produced by `synthNormalForm (garsideSimpleTable G e) w` is a
valid canonical `IsLeftGreedyNormalForm` of `evalFinWord e w`. -/
theorem isLeftGreedyNormalForm_synthNormalForm (G : GarsideMonoid M) [Nontrivial M] {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (w : List (Fin n × Bool)) :
    IsLeftGreedyNormalForm G (synthNormalForm (garsideSimpleTable G e) w).1
      ((synthNormalForm (garsideSimpleTable G e) w).2.map fun i ↦ (e i).1)
      (evalFinWord e w) := by
  set tbl := garsideSimpleTable G e; induction w with
  | nil => simp [isLeftGreedyNormalForm_iff]
  | cons sb ws ih =>
    obtain ⟨ih_ch, ih_eq⟩ := (isLeftGreedyNormalForm_iff G _ _ _).mp ih
    rw [isLeftGreedyNormalForm_iff]; dsimp only [synthNormalForm, List.foldr, synthConsSigned]
    set k' := if sb.2 then (synthNormalForm tbl ws).1 else (synthNormalForm tbl ws).1 - 1
    set x0 := if sb.2 then sb.1 else tbl.rcomp sb.1
    have hsp := synthInsertSimple_spec G e (synthTauPow tbl (-k') x0)
      (synthNormalForm tbl ws).2 ih_ch
    have hstep : evalFinWord e (sb :: ws) = ofMonoidHom (e x0).1 * (ofMonoidHom G.delta) ^ k' *
        ofMonoidHom ((synthNormalForm tbl ws).2.map fun i ↦ (e i).1).prod := by
      rw [evalFinWord_cons, ih_eq]; cases hsb : sb.2
      · have hinv : (ofMonoidHom (e sb.1).1)⁻¹ = ofMonoidHom (e (tbl.rcomp sb.1)).1 *
            (ofMonoidHom G.delta)⁻¹ := mul_left_cancel (a := ofMonoidHom (e sb.1).1) (by
          rw [mul_inv_cancel, ← mul_assoc, ← map_mul, show (e (tbl.rcomp sb.1)).1 =
            rightComplement G (e sb.1).1 from congrArg Subtype.val (e.apply_symm_apply _),
            mul_rightComplement G (e sb.1).2, mul_inv_cancel])
        simp only [hsb, Bool.false_eq_true, ↓reduceIte, k', x0, hinv]
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one]; group
      · simp only [hsb, ↓reduceIte, k', x0]; group
    exact ⟨hsp.1, by rw [hstep, ← delta_zpow_mul_garsideConjPow_neg G k' (e x0).1,
      ← garsideSimpleTable_tauPow G e, mul_assoc ((ofMonoidHom G.delta) ^ k'), ← map_mul, hsp.2,
      map_mul, map_pow, ← zpow_natCast, ← mul_assoc, ← zpow_add]; rfl⟩

theorem evalNormalForm_synthNormalForm (G : GarsideMonoid M) [Nontrivial M] {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (w : List (Fin n × Bool)) :
    evalNormalForm e (synthNormalForm (garsideSimpleTable G e) w) = evalFinWord e w :=
  ((isLeftGreedyNormalForm_iff G _ _ _).mp
    (isLeftGreedyNormalForm_synthNormalForm G e w)).2.symm

theorem evalFinWord_eq_iff_synthNormalForm_eq (G : GarsideMonoid M) [Nontrivial M] {n : ℕ}
    (e : Fin n ≃ leftDivisors G.delta) (w₁ w₂ : List (Fin n × Bool)) :
    evalFinWord e w₁ = evalFinWord e w₂ ↔ synthNormalForm (garsideSimpleTable G e) w₁ =
      synthNormalForm (garsideSimpleTable G e) w₂ :=
  ⟨fun h ↦ let ⟨hp, hl⟩ := Prod.mk.inj ((h ▸ leftGreedyNormalForm_eq_of_isLeftGreedyNormalForm G
       (isLeftGreedyNormalForm_synthNormalForm G e w₁)).symm.trans
       (leftGreedyNormalForm_eq_of_isLeftGreedyNormalForm G
         (isLeftGreedyNormalForm_synthNormalForm G e w₂)))
     Prod.ext hp (List.map_injective_iff.mpr (Subtype.val_injective.comp e.injective) hl),
   fun h ↦ by
     rw [← evalNormalForm_synthNormalForm G e w₁, ← evalNormalForm_synthNormalForm G e w₂, h]⟩

/-- Every nontrivial Garside monoid's enveloping group has `Group.HasSolvableWordProblem`. -/
theorem garside_hasSolvableWordProblem (G : GarsideMonoid M) [Nontrivial M] :
    Group.HasSolvableWordProblem (EnvelopingGroup M) := by
  have _ := G.finite_leftDivisors_delta.to_subtype
  let e : Fin (Nat.card (leftDivisors G.delta)) ≃ leftDivisors G.delta :=
    (Finite.equivFin _).symm
  let φ : FreeGroup _ →* EnvelopingGroup M := FreeGroup.lift fun i ↦ ofMonoidHom (e i).1
  have hφ : Function.Surjective φ := by
    have hmem : ∀ m : M, ∃ w, φ w = ofMonoidHom m := fun m ↦
      Submonoid.closure_induction (motive := fun x _ ↦ ∃ w, φ w = ofMonoidHom x)
        (fun s hs ↦ ⟨FreeGroup.of (e.symm ⟨s, hs⟩), by
          rw [FreeGroup.of, FreeGroup.lift_mk]; simp only [List.map_singleton, Bool.cond_true,
            List.prod_singleton, Equiv.apply_symm_apply]⟩)
        ⟨1, (map_one φ).trans (map_one _).symm⟩
        (fun _ _ _ _ ⟨wx, hx⟩ ⟨wy, hy⟩ ↦ ⟨wx * wy, by rw [map_mul, hx, hy, ← map_mul]⟩)
        (by rw [G.closure_leftDivisors_delta]; trivial)
    intro g; obtain ⟨⟨a, b, rfl⟩, _⟩ := exists_left_and_right_fraction G g
    obtain ⟨wa, ha⟩ := hmem a; obtain ⟨wb, hb⟩ := hmem b
    exact ⟨wa⁻¹ * wb, by rw [map_mul, map_inv, ha, hb]⟩
  rw [Group.hasSolvableWordProblem_iff_of_surjective hφ]
  refine (((computable_synthNormalForm (garsideSimpleTable G e)).comp
    FreeGroup.computable_primToWord).computablePred_eq
      (Computable.const (synthNormalForm (garsideSimpleTable G e) []))).of_eq fun w ↦ ?_
  rw [show φ w = evalFinWord e w.primToWord by
      nth_rw 1 [← FreeGroup.mk_primToWord w, FreeGroup.lift_mk]
      simp only [evalFinWord, evalSignedWord, List.map_map]; congr 1
      exact List.map_congr_left fun p _ ↦ by
        dsimp only [Function.comp_apply]; cases p.2 <;> simp,
    ← evalFinWord_nil e, evalFinWord_eq_iff_synthNormalForm_eq G e]

/-- **Garside Group-of-Fractions Embedding and Computable Word Problem**. -/
theorem garside_embedsIn_groupOfFractions_decidableWord (G : GarsideMonoid M) [Nontrivial M] :
    Function.Injective (ofMonoidHom (M := M)) ∧
      (∀ g : EnvelopingGroup M, (∃ a b : M, g = (ofMonoidHom a)⁻¹ * ofMonoidHom b) ∧
        (∃ c d : M, g = ofMonoidHom c * (ofMonoidHom d)⁻¹)) ∧
      Group.HasSolvableWordProblem (EnvelopingGroup M) ∧
      ∃ (e : Fin (Nat.card (leftDivisors G.delta)) ≃ leftDivisors G.delta)
        (nf : List (Fin (Nat.card (leftDivisors G.delta)) × Bool) →
          ℤ × List (Fin (Nat.card (leftDivisors G.delta)))),
        Computable nf ∧ ∀ w₁ w₂ : List (Fin (Nat.card (leftDivisors G.delta)) × Bool),
          evalFinWord e w₁ = evalFinWord e w₂ ↔ nf w₁ = nf w₂ := by
  have _ := G.finite_leftDivisors_delta.to_subtype
  let e := (Finite.equivFin (leftDivisors G.delta)).symm
  exact ⟨envelopingGroup_ofMonoidHom_injective G, fun g ↦ exists_left_and_right_fraction G g,
    garside_hasSolvableWordProblem G, ⟨e, synthNormalForm (garsideSimpleTable G e),
      computable_synthNormalForm _, evalFinWord_eq_iff_synthNormalForm_eq G e⟩⟩

/-- Left-divisibility partial order `g ⪯_L h` in `EnvelopingGroup M`. -/
def groupLeftDvd (g h : EnvelopingGroup M) : Prop := ∃ m : M, g * ofMonoidHom m = h
theorem groupLeftDvd_def (g h : EnvelopingGroup M) :
    groupLeftDvd g h = (∃ m : M, g * ofMonoidHom m = h) := by rfl
@[simp] theorem groupLeftDvd_iff {g h : EnvelopingGroup M} :
    groupLeftDvd g h ↔ ∃ m : M, g * ofMonoidHom m = h := Iff.rfl
theorem groupLeftDvd_refl (g : EnvelopingGroup M) : groupLeftDvd g g := ⟨1, by simp⟩
theorem groupLeftDvd_trans {g h k : EnvelopingGroup M} (h₁ : groupLeftDvd g h)
    (h₂ : groupLeftDvd h k) : groupLeftDvd g k :=
  let ⟨m₁, h₁'⟩ := h₁; let ⟨m₂, h₂'⟩ := h₂; ⟨m₁ * m₂, by rw [map_mul, ← mul_assoc, h₁', h₂']⟩
theorem groupLeftDvd_antisymm (G : GarsideMonoid M) {g h : EnvelopingGroup M}
    (h₁ : groupLeftDvd g h) (h₂ : groupLeftDvd h g) : g = h := by
  rcases h₁ with ⟨m₁, rfl⟩; rcases h₂ with ⟨m₂, hm₂⟩
  have hm := envelopingGroup_ofMonoidHom_injective G <| mul_left_cancel (a := g)
    (by simpa [mul_assoc] using hm₂ : g * ofMonoidHom (m₁ * m₂) = g * ofMonoidHom (1 : M))
  simp [(leftDvd_one_iff (hasNoNontrivialUnit G) _).mp ⟨m₂, hm.symm⟩]
theorem groupLeftDvd_mul_left (z g h : EnvelopingGroup M) :
    groupLeftDvd (z * g) (z * h) ↔ groupLeftDvd g h :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, mul_left_cancel (a := z) (by simpa [mul_assoc] using hm)⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by rw [mul_assoc, hm]⟩⟩
theorem groupLeftDvd_ofMonoidHom_iff (G : GarsideMonoid M) (a b : M) :
    groupLeftDvd (ofMonoidHom a) (ofMonoidHom b) ↔ LeftDvd a b :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, (envelopingGroup_ofMonoidHom_injective G (by simpa using hm)).symm⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm, map_mul]⟩⟩
theorem groupLeftDvd_mul_delta_zpow_iff (G : GarsideMonoid M) (g h : EnvelopingGroup M)
    (k : ℤ) : groupLeftDvd (g * (ofMonoidHom G.delta) ^ k) (h * (ofMonoidHom G.delta) ^ k) ↔
      groupLeftDvd g h :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨garsideConjPow G k m, mul_right_cancel (b := (ofMonoidHom G.delta) ^ k)
      (by rw [mul_assoc, ← delta_zpow_mul_ofMonoidHom G k m, ← mul_assoc]; exact hm)⟩,
    fun ⟨m, hm⟩ ↦ ⟨garsideConjPow G (-k) m,
      by rw [mul_assoc, delta_zpow_mul_garsideConjPow_neg, ← mul_assoc, hm]⟩⟩
theorem delta_zpow_mem_monoid_iff (G : GarsideMonoid M) [Nontrivial M] (k : ℤ) :
    (∃ m : M, (ofMonoidHom G.delta) ^ k = ofMonoidHom m) ↔ 0 ≤ k := by
  refine ⟨fun ⟨m, hm⟩ ↦ by_contra fun hlt ↦ ?_, fun hk ↦ ⟨G.delta ^ k.toNat,
    by rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg hk]⟩⟩
  have h1 : G.delta ^ (-k).toNat = 1 := (leftDvd_one_iff (hasNoNontrivialUnit G) _).mp ⟨m,
    (envelopingGroup_ofMonoidHom_injective G <| by rw [map_mul, map_pow, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega), ← hm, ← zpow_add, neg_add_cancel, zpow_zero,
      map_one]).symm⟩
  exact (delta_ne_one_iff_nontrivial G).mpr inferInstance ((leftDvd_one_iff (hasNoNontrivialUnit
    G) _).mp ⟨G.delta ^ ((-k).toNat - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega), h1]⟩)
theorem delta_zpow_groupLeftDvd_delta_zpow_iff (G : GarsideMonoid M) [Nontrivial M] (a b : ℤ) :
    groupLeftDvd ((ofMonoidHom G.delta) ^ a) ((ofMonoidHom G.delta) ^ b) ↔ a ≤ b := by
  rw [show groupLeftDvd ((ofMonoidHom G.delta) ^ a) ((ofMonoidHom G.delta) ^ b) ↔
      ∃ m : M, (ofMonoidHom G.delta) ^ (b - a) = ofMonoidHom m from
    ⟨fun ⟨m, hm⟩ ↦ ⟨m, mul_left_cancel (a := (ofMonoidHom G.delta) ^ a)
      (by rw [← zpow_add, add_sub_cancel, hm])⟩, fun ⟨m, hm⟩ ↦ ⟨m, by
        rw [← hm, ← zpow_add, add_sub_cancel]⟩⟩, delta_zpow_mem_monoid_iff G]; omega
/-- Elrifai--Morton infimum `inf(g) : ℤ`. -/
noncomputable def garsideInf (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) : ℤ :=
  (leftGreedyNormalForm G g).1
theorem garsideInf_def (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    garsideInf G g = (leftGreedyNormalForm G g).1 := by rfl
/-- Elrifai--Morton canonical length `ℓ(g) : ℕ`. -/
noncomputable def garsideCanonLen (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : ℕ := (leftGreedyNormalForm G g).2.length
theorem garsideCanonLen_def (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    garsideCanonLen G g = (leftGreedyNormalForm G g).2.length := by rfl
/-- Elrifai--Morton supremum `sup(g) = inf(g) + ℓ(g) : ℤ`. -/
noncomputable def garsideSup (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) : ℤ :=
  garsideInf G g + (garsideCanonLen G g : ℤ)
theorem garsideSup_def (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    garsideSup G g = garsideInf G g + (garsideCanonLen G g : ℤ) := by rfl
theorem garsideInf_le_garsideSup (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    garsideInf G g ≤ garsideSup G g := by rw [garsideSup_def]; omega
/-- Exact characterization of `garsideInf`: `ι(Δ)^k ⪯_L g ↔ k ≤ garsideInf G g`. -/
theorem delta_zpow_groupLeftDvd_iff (G : GarsideMonoid M) [Nontrivial M] (k : ℤ)
    (g : EnvelopingGroup M) :
    groupLeftDvd ((ofMonoidHom G.delta) ^ k) g ↔ k ≤ garsideInf G g := by
  set p := (leftGreedyNormalForm G g).1; set l := (leftGreedyNormalForm G g).2
  obtain ⟨hl, hg⟩ :=
    (isLeftGreedyNormalForm_iff G p l g).mp (isLeftGreedyNormalForm_leftGreedyNormalForm G g)
  refine ⟨fun ⟨m, hm⟩ ↦ by_contra fun hgt ↦ ?_, fun hle ↦ ⟨G.delta ^ (p - k).toNat * l.prod, by
    rw [garsideInf_def] at hle; rw [hg, map_mul, map_pow, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega), ← mul_assoc, ← zpow_add, add_sub_cancel]⟩⟩
  rw [garsideInf_def] at hgt
  have h2 : G.delta ^ (k - p).toNat * m = l.prod := envelopingGroup_ofMonoidHom_injective G <|
    mul_left_cancel (a := (ofMonoidHom G.delta) ^ p) (by rw [map_mul, map_pow, ← mul_assoc,
      ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add, add_sub_cancel, hm, hg])
  exact not_leftDvd_delta_prod_of_isLeftGreedyChain G hl ⟨G.delta ^ ((k - p).toNat - 1) * m,
    by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), h2]⟩

private theorem leftDvd_delta_pow_of_mem_leftDivisors (G : GarsideMonoid M) :
    ∀ l : List M, (∀ s ∈ l, s ∈ leftDivisors G.delta) → LeftDvd l.prod (G.delta ^ l.length)
  | [], _ => by simp
  | s :: t, hs =>
    let ⟨y, hy⟩ := leftDvd_delta_pow_of_mem_leftDivisors G t fun x hx ↦
      hs x (List.mem_cons_of_mem s hx)
    ⟨y * garsideConjPow G (-(t.length : ℤ)) (rightComplement G s), by
      rw [List.prod_cons, List.length_cons, pow_succ', mul_assoc s, ← mul_assoc t.prod, ← hy,
        mul_delta_pow_eq, ← garsideConjPow_add, add_neg_cancel, garsideConjPow_zero,
        ← mul_assoc s, mul_rightComplement G (hs s List.mem_cons_self)]⟩
private theorem exists_simple_list_after_head (G : GarsideMonoid M) :
    ∀ (ds : List M) {t : M}, (∀ d ∈ ds, d ∈ leftDivisors G.delta) → t ∈ leftDivisors G.delta →
      ∃ rest : List M, rest.length = ds.length ∧ (∀ e ∈ rest, e ∈ leftDivisors G.delta) ∧
        ds.prod * t = leftGreedyHead G (ds.prod * t) * rest.prod
  | [], _, _, ht => ⟨[], rfl, by simp, by simp [(leftGreedyHead_eq_self_iff G).mpr ht]⟩
  | d :: ds, t, hds, ht => by
    obtain ⟨r₁, hr₁len, hr₁s, hr₁eq⟩ := exists_simple_list_after_head G ds
      (fun x hx ↦ hds x (List.mem_cons_of_mem d hx)) ht
    obtain ⟨e, he, hde⟩ := exists_simple_tail_of_simple_mul G (hds d List.mem_cons_self)
      (leftGreedyHead_mem_leftDivisors G (ds.prod * t))
    refine ⟨e :: r₁, by simp [hr₁len], fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ he)
      (hr₁s x), ?_⟩
    conv_lhs => rw [List.prod_cons, mul_assoc d, hr₁eq, ← mul_assoc d, hde, mul_assoc,
      ← leftGreedyHead_mul G d (ds.prod * t), ← List.prod_cons]
    conv_rhs => rw [List.prod_cons, mul_assoc d]
private theorem exists_simple_list_of_leftDvd_delta_pow (G : GarsideMonoid M) :
    ∀ (k : ℕ) {x : M}, LeftDvd x (G.delta ^ k) →
      ∃ ds : List M, ds.length = k ∧ (∀ d ∈ ds, d ∈ leftDivisors G.delta) ∧ ds.prod = x
  | 0, x, hx => ⟨[], rfl, by simp,
    ((leftDvd_one_iff (hasNoNontrivialUnit G) _).mp (pow_zero G.delta ▸ hx)).symm⟩
  | k + 1, x, hx => by
    have _ := G.isGaussian.isCancelMul
    obtain ⟨u, hu⟩ := leftDvd_rightLcm_right G x G.delta
    obtain ⟨v, hv⟩ := leftDvd_rightLcm_left G x G.delta
    have hu_le : LeftDvd u (G.delta ^ k) :=
      let ⟨w, hw⟩ := (rightLcm_leftDvd_iff G x G.delta _).mpr ⟨hx, ⟨G.delta ^ k, pow_succ' _ _⟩⟩
      ⟨w, mul_left_cancel (a := G.delta) (by rw [← mul_assoc, ← hu, ← hw, pow_succ'])⟩
    have hv_sim : v ∈ leftDivisors G.delta :=
      let ⟨w, hw⟩ := (rightLcm_leftDvd_iff G x G.delta _).mpr ⟨⟨G.delta, rfl⟩,
        ⟨(garsideConjEquiv G).symm x, mul_delta_eq_delta_mul_garsideConjEquiv_symm G x⟩⟩
      mem_leftDivisors_iff.mpr ⟨w, mul_left_cancel (a := x) (by rw [← mul_assoc, ← hv, ← hw])⟩
    obtain ⟨ds, hdslen, hds, hdsprod⟩ := exists_simple_list_of_leftDvd_delta_pow G k <|
      let ⟨w, hw⟩ := hu_le; ⟨garsideConjEquiv G w, by rw [← map_mul, ← hw, map_pow,
        garsideConjEquiv_delta G]⟩
    refine ⟨ds ++ [garsideConjEquiv G (rightComplement G v)], by simp [hdslen], fun d hd ↦
      (List.mem_append.mp hd).elim (hds d) fun h2 ↦ by
        rw [List.mem_singleton.mp h2, garsideConjEquiv_mem_leftDivisors_iff G]
        exact rightComplement_mem_leftDivisors G hv_sim, by
      rw [List.prod_append, List.prod_singleton, hdsprod]
      exact (garsideConjEquiv G).symm.injective <| mul_left_cancel (a := G.delta) <| by
        rw [← mul_delta_eq_delta_mul_garsideConjEquiv_symm G x]
        conv_rhs => rw [← mul_rightComplement G hv_sim, ← mul_assoc x v, ← hv, hu]
        simp [map_mul, mul_assoc]⟩
private theorem length_le_of_isLeftGreedyChain_leftDvd_delta_pow (G : GarsideMonoid M) :
    ∀ (k : ℕ) {l : List M}, IsLeftGreedyChain G l → LeftDvd l.prod (G.delta ^ k) → l.length ≤ k
  | _, [], _, _ => Nat.zero_le _
  | 0, s :: t, hl, hle => absurd ((leftDvd_one_iff (hasNoNontrivialUnit G) _).mp ⟨t.prod,
      ((leftDvd_one_iff (hasNoNontrivialUnit G) _).mp (pow_zero G.delta ▸ hle)).symm⟩)
    ((isProperSimple_iff G s).mp (isProperSimple_of_mem_isLeftGreedyChain hl
      List.mem_cons_self)).2.1
  | k + 1, s :: t, hl, hle => by
    have _ := G.isGaussian.isCancelMul
    obtain ⟨ds, hdslen, hds, hdsprod⟩ := exists_simple_list_of_leftDvd_delta_pow G (k + 1) hle
    have hne : ds ≠ [] := fun h ↦ by simp [h] at hdslen
    have hds_eq := (List.dropLast_append_getLast hne).symm
    obtain ⟨rest, hrestlen, hrests, hresteq⟩ := exists_simple_list_after_head G ds.dropLast
      (fun d hd ↦ hds d (hds_eq ▸ List.mem_append_left _ hd))
      (hds _ (hds_eq ▸ List.mem_append_right _ (List.mem_singleton_self _)))
    rw [show ds.dropLast.prod * ds.getLast hne = (s :: t).prod by
        rw [← hdsprod]; conv_rhs => rw [hds_eq, List.prod_append, List.prod_singleton],
      leftGreedyHead_prod_of_isLeftGreedyChain G hl, List.prod_cons] at hresteq
    have := length_le_of_isLeftGreedyChain_leftDvd_delta_pow G k (isLeftGreedyChain_tail hl) <|
      by
        rw [mul_left_cancel (a := s) hresteq,
          ← (by simp [List.length_dropLast, hdslen] : ds.dropLast.length = k), ← hrestlen]
        exact leftDvd_delta_pow_of_mem_leftDivisors G rest hrests
    simp; omega

/-- Exact characterization of `garsideSup`: `g ⪯_L ι(Δ)^q ↔ garsideSup G g ≤ q`. -/
theorem groupLeftDvd_delta_zpow_iff (G : GarsideMonoid M) [Nontrivial M] (q : ℤ)
    (g : EnvelopingGroup M) :
    groupLeftDvd g ((ofMonoidHom G.delta) ^ q) ↔ garsideSup G g ≤ q := by
  set p := (leftGreedyNormalForm G g).1; set l := (leftGreedyNormalForm G g).2
  obtain ⟨hl, hg⟩ :=
    (isLeftGreedyNormalForm_iff G p l g).mp (isLeftGreedyNormalForm_leftGreedyNormalForm G g)
  change groupLeftDvd g ((ofMonoidHom G.delta) ^ q) ↔ p + (l.length : ℤ) ≤ q
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hpq := (delta_zpow_groupLeftDvd_delta_zpow_iff G p q).mp
      (groupLeftDvd_trans ((delta_zpow_groupLeftDvd_iff G p g).mpr le_rfl) ⟨m, hm⟩)
    have := length_le_of_isLeftGreedyChain_leftDvd_delta_pow G (q - p).toNat hl
      ⟨m, envelopingGroup_ofMonoidHom_injective G <| mul_left_cancel (a := (ofMonoidHom G.delta)
        ^ p) (by rw [map_mul, ← mul_assoc, ← hg, hm, map_pow, ← zpow_natCast,
          Int.toNat_of_nonneg (by omega), ← zpow_add, add_sub_cancel])⟩; omega
  · rcases leftDvd_delta_pow_of_mem_leftDivisors G l (fun s hs ↦ ((isProperSimple_iff G s).mp
        (isProperSimple_of_mem_isLeftGreedyChain hl hs)).1) with ⟨y, hy⟩
    refine ⟨y * G.delta ^ (q - (p + (l.length : ℤ))).toNat, ?_⟩
    rw [hg, mul_assoc, map_mul, ← mul_assoc (ofMonoidHom l.prod), ← map_mul, ← hy, map_pow,
      map_pow, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← mul_assoc,
      ← zpow_add, ← zpow_add]; congr 1; omega

theorem groupLeftDvd_garsideGroupConjAut_iff (G : GarsideMonoid M) (k : ℤ)
    (g h : EnvelopingGroup M) : groupLeftDvd (((garsideGroupConjAut G) ^ k) g)
      (((garsideGroupConjAut G) ^ k) h) ↔ groupLeftDvd g h :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨garsideConjPow G (-k) m, ((garsideGroupConjAut G) ^ k).injective <| by
      rw [map_mul, ← ofMonoidHom_garsideConjPow G k, ← garsideConjPow_add, add_neg_cancel,
        garsideConjPow_zero]; exact hm⟩,
    fun ⟨m, hm⟩ ↦ ⟨garsideConjPow G k m, by rw [ofMonoidHom_garsideConjPow, ← map_mul, hm]⟩⟩
private theorem garsideGroupConjAut_zpow_delta (G : GarsideMonoid M) (k a : ℤ) :
    ((garsideGroupConjAut G) ^ k) ((ofMonoidHom G.delta) ^ a) = (ofMonoidHom G.delta) ^ a := by
  rw [map_zpow, show ((garsideGroupConjAut G) ^ k) (ofMonoidHom G.delta) =
    ofMonoidHom G.delta by rw [← ofMonoidHom_garsideConjPow G k G.delta, garsideConjPow_delta]]
theorem garsideInf_garsideGroupConjAut (G : GarsideMonoid M) [Nontrivial M] (k : ℤ)
    (g : EnvelopingGroup M) : garsideInf G (((garsideGroupConjAut G) ^ k) g) = garsideInf G g :=
  eq_of_forall_le_iff fun _ ↦ by rw [← delta_zpow_groupLeftDvd_iff G,
    ← garsideGroupConjAut_zpow_delta G k, groupLeftDvd_garsideGroupConjAut_iff G k,
    delta_zpow_groupLeftDvd_iff G]
theorem garsideSup_garsideGroupConjAut (G : GarsideMonoid M) [Nontrivial M] (k : ℤ)
    (g : EnvelopingGroup M) : garsideSup G (((garsideGroupConjAut G) ^ k) g) = garsideSup G g :=
  eq_of_forall_ge_iff fun _ ↦ by rw [← groupLeftDvd_delta_zpow_iff G,
    ← garsideGroupConjAut_zpow_delta G k, groupLeftDvd_garsideGroupConjAut_iff G k,
    groupLeftDvd_delta_zpow_iff G]
theorem delta_zpow_groupLeftDvd_inv_iff (G : GarsideMonoid M) (k : ℤ) (g : EnvelopingGroup M) :
    groupLeftDvd ((ofMonoidHom G.delta) ^ k) g⁻¹ ↔
      groupLeftDvd g ((ofMonoidHom G.delta) ^ (-k)) :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨garsideConjPow G k m, by
      have h1 : g * ofMonoidHom (garsideConjPow G k m) * (ofMonoidHom G.delta) ^ k = 1 := by
        rw [mul_assoc, ← delta_zpow_mul_ofMonoidHom G k m, hm, mul_inv_cancel]
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1⟩,
    fun ⟨m, hm⟩ ↦ ⟨garsideConjPow G (-k) m, by
      rw [delta_zpow_mul_garsideConjPow_neg]
      exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc, hm, ← zpow_add, neg_add_cancel,
        zpow_zero])⟩⟩
theorem garsideInf_inv (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    garsideInf G g⁻¹ = -garsideSup G g := eq_of_forall_le_iff fun _ ↦ by
  rw [← delta_zpow_groupLeftDvd_iff G, delta_zpow_groupLeftDvd_inv_iff G,
    groupLeftDvd_delta_zpow_iff G]; omega
theorem garsideSup_inv (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    garsideSup G g⁻¹ = -garsideInf G g := by
  have := garsideInf_inv G g⁻¹; rw [inv_inv] at this; omega
theorem garsideCanonLen_inv (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    garsideCanonLen G g⁻¹ = garsideCanonLen G g := by
  have h1 := garsideSup_def G g⁻¹; have h2 := garsideSup_def G g
  rw [garsideInf_inv G g, garsideSup_inv G g] at h1; omega

private theorem delta_zpow_groupLeftDvd_pow (G : GarsideMonoid M) {k : ℤ}
    {g : EnvelopingGroup M} (hg : groupLeftDvd ((ofMonoidHom G.delta) ^ k) g) :
    ∀ n : ℕ, groupLeftDvd ((ofMonoidHom G.delta) ^ ((n : ℤ) * k)) (g ^ n)
  | 0 => by simpa using groupLeftDvd_refl (1 : EnvelopingGroup M)
  | n + 1 => by
    rcases hg with ⟨m, hm⟩; rcases delta_zpow_groupLeftDvd_pow G ⟨m, hm⟩ n with ⟨w, hw⟩
    refine ⟨garsideConjPow G (-k) w * m, ?_⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, zpow_add, map_mul, mul_assoc,
      ← mul_assoc ((ofMonoidHom G.delta) ^ k), delta_zpow_mul_garsideConjPow_neg,
      ← mul_assoc, ← mul_assoc, hw, mul_assoc, hm, ← pow_succ]
private theorem groupLeftDvd_delta_zpow_pow (G : GarsideMonoid M) {q : ℤ}
    {g : EnvelopingGroup M} (hg : groupLeftDvd g ((ofMonoidHom G.delta) ^ q)) (n : ℕ) :
    groupLeftDvd (g ^ n) ((ofMonoidHom G.delta) ^ ((n : ℤ) * q)) := by
  have hpow := delta_zpow_groupLeftDvd_pow G
    ((delta_zpow_groupLeftDvd_inv_iff G (-q) g).mpr (by simpa using hg)) n
  rw [inv_pow] at hpow
  simpa [mul_neg] using (delta_zpow_groupLeftDvd_inv_iff G ((n : ℤ) * (-q)) (g ^ n)).mp hpow

/-- **Conjugacy bound**: `IsConj g h → garsideInf G h ≤ garsideSup G g`. -/
theorem garsideInf_le_garsideSup_of_isConj (G : GarsideMonoid M) [Nontrivial M]
    {g h : EnvelopingGroup M} (hconj : IsConj g h) : garsideInf G h ≤ garsideSup G g := by
  rcases hconj with ⟨c, hc⟩; set k := garsideInf G h; set q := garsideSup G g
  set a := garsideInf G c; set b := garsideSup G c
  rcases (delta_zpow_groupLeftDvd_iff G a c).mpr le_rfl with ⟨u, hu⟩
  rcases (groupLeftDvd_delta_zpow_iff G b c).mpr le_rfl with ⟨w, hw⟩
  have hbound : ∀ n : ℕ, (n : ℤ) * k + a ≤ b + (n : ℤ) * q := fun n ↦ by
    rcases delta_zpow_groupLeftDvd_pow G ((delta_zpow_groupLeftDvd_iff G k h).mpr le_rfl) n
      with ⟨x, hx⟩
    rcases groupLeftDvd_delta_zpow_pow G ((groupLeftDvd_delta_zpow_iff G q g).mpr le_rfl) n
      with ⟨y, hy⟩
    refine (delta_zpow_groupLeftDvd_delta_zpow_iff G _ _).mp
      ⟨garsideConjPow G (-a) x * u * y * garsideConjPow G (-((n : ℤ) * q)) w, ?_⟩
    simp only [zpow_add, map_mul, mul_assoc]
    rw [← mul_assoc ((ofMonoidHom G.delta) ^ a), delta_zpow_mul_garsideConjPow_neg, mul_assoc
      (ofMonoidHom x), ← mul_assoc ((ofMonoidHom G.delta) ^ a) (ofMonoidHom u), hu, ← mul_assoc
      ((ofMonoidHom G.delta) ^ ((n : ℤ) * k)) (ofMonoidHom x), hx, ← mul_assoc (h ^ n),
      ← (hc.pow_right n).eq, mul_assoc (c : EnvelopingGroup M), ← mul_assoc (g ^ n), hy,
      delta_zpow_mul_garsideConjPow_neg, ← mul_assoc, hw]
  by_contra hlt; have h1 := hbound ((b - a).toNat + 1)
  have h2 : b - a ≤ ((b - a).toNat : ℤ) := Int.self_le_toNat (b - a); push_cast at h1; nlinarith

end WordProblemAndInvariants
section ElrifaiMortonConjugacy
variable {M : Type u} [Monoid M]
/-- Elrifai--Morton **cycling** operation. -/
noncomputable def cycling (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : EnvelopingGroup M := match leftGreedyNormalForm G g with
  | (_, []) => g
  | (p, s :: _) =>
    (ofMonoidHom (garsideConjPow G p s))⁻¹ * g * ofMonoidHom (garsideConjPow G p s)
theorem cycling_def (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    cycling G g = match leftGreedyNormalForm G g with
      | (_, []) => g
      | (p, s :: _) => (ofMonoidHom (garsideConjPow G p s))⁻¹ * g *
          ofMonoidHom (garsideConjPow G p s) := by rfl
theorem cycling_eq_self_of_nil (G : GarsideMonoid M) [Nontrivial M] {g : EnvelopingGroup M}
    {p : ℤ} (h : leftGreedyNormalForm G g = (p, [])) : cycling G g = g := by rw [cycling_def, h]
theorem cycling_eq_conj_of_cons (G : GarsideMonoid M) [Nontrivial M] {g : EnvelopingGroup M}
    {p : ℤ} {s : M} {t : List M} (h : leftGreedyNormalForm G g = (p, s :: t)) : cycling G g =
      (ofMonoidHom (garsideConjPow G p s))⁻¹ * g * ofMonoidHom (garsideConjPow G p s) := by
  rw [cycling_def, h]
/-- Elrifai--Morton **decycling** operation: `decycling G g = τ(cycling G g⁻¹)⁻¹`. -/
noncomputable def decycling (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : EnvelopingGroup M := garsideGroupConjAut G (cycling G g⁻¹)⁻¹
theorem decycling_def (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    decycling G g = garsideGroupConjAut G (cycling G g⁻¹)⁻¹ := by rfl
private theorem garsideGroupConjAut_zpow_apply (G : GarsideMonoid M) (k : ℤ)
    (y : EnvelopingGroup M) : ((garsideGroupConjAut G) ^ k) y =
      (ofMonoidHom G.delta) ^ k * y * ((ofMonoidHom G.delta) ^ k)⁻¹ :=
  DFunLike.congr_fun (EnvelopingGroup.hom_ext fun a ↦ (ofMonoidHom_garsideConjPow G k
    a).symm.trans (eq_mul_inv_of_mul_eq (delta_zpow_mul_ofMonoidHom G k a).symm) :
    ((garsideGroupConjAut G) ^ k : EnvelopingGroup M →* _) =
      (MulAut.conj ((ofMonoidHom G.delta) ^ k)).toMonoidHom) y
private theorem isConj_garsideGroupConjAut (G : GarsideMonoid M) (k : ℤ)
    (g : EnvelopingGroup M) : IsConj g (((garsideGroupConjAut G) ^ k) g) := by
  rw [garsideGroupConjAut_zpow_apply]; exact isConj_iff.mpr ⟨(ofMonoidHom G.delta) ^ k, by group⟩
private theorem isConj_inv_of_isConj {α : Type*} [Group α] {a b : α} (h : IsConj a b) :
    IsConj a⁻¹ b⁻¹ := let ⟨c, hc⟩ := isConj_iff.mp h
  isConj_iff.mpr ⟨c, by have := congrArg Inv.inv hc; simpa [mul_assoc] using this⟩
private theorem iterate_isConj {α : Type*} [Monoid α] (f : α → α) (hf : ∀ x, IsConj x (f x)) :
    ∀ (k : ℕ) (x : α), IsConj x (f^[k] x)
  | 0, _ => IsConj.refl _
  | k + 1, x => (Function.iterate_succ_apply f k x) ▸ (hf x).trans (iterate_isConj f hf k _)
theorem isConj_cycling (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    IsConj g (cycling G g) := by
  cases h : leftGreedyNormalForm G g with | mk p l => cases l with
    | nil => rw [cycling_eq_self_of_nil G h]
    | cons s _ =>
      rw [cycling_eq_conj_of_cons G h]
      exact isConj_iff.mpr ⟨(ofMonoidHom (garsideConjPow G p s))⁻¹, by group⟩
theorem isConj_decycling (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    IsConj g (decycling G g) :=
  (by simpa [inv_inv] using isConj_inv_of_isConj (isConj_cycling G g⁻¹) : IsConj g
    (cycling G g⁻¹)⁻¹).trans <| by
    simpa [decycling_def] using isConj_garsideGroupConjAut G 1 (cycling G g⁻¹)⁻¹
theorem garsideInf_le_garsideInf_cycling (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : garsideInf G g ≤ garsideInf G (cycling G g) := by
  rw [← delta_zpow_groupLeftDvd_iff G]; have hnf := ((isLeftGreedyNormalForm_iff G _ _ g).mp
    (isLeftGreedyNormalForm_leftGreedyNormalForm G g)).2
  cases h : leftGreedyNormalForm G g with | mk p l =>
    have hi : garsideInf G g = p := by rw [garsideInf_def, h]
    rw [h] at hnf; cases l with
    | nil =>
      rw [cycling_eq_self_of_nil G h, hi]; exact (delta_zpow_groupLeftDvd_iff G p g).mpr hi.ge
    | cons s t =>
      rw [cycling_eq_conj_of_cons G h, hi]; refine ⟨t.prod * garsideConjPow G p s, ?_⟩
      rw [show g = (ofMonoidHom G.delta) ^ p * (ofMonoidHom s * ofMonoidHom t.prod) by
          simpa [List.prod_cons, map_mul] using hnf, ← mul_assoc ((ofMonoidHom G.delta) ^ p),
        delta_zpow_mul_ofMonoidHom G p s, map_mul]; group
theorem garsideSup_cycling_le_garsideSup (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : garsideSup G (cycling G g) ≤ garsideSup G g := by
  rw [← groupLeftDvd_delta_zpow_iff G]; have hnf := (isLeftGreedyNormalForm_iff G _ _ g).mp
    (isLeftGreedyNormalForm_leftGreedyNormalForm G g)
  cases h : leftGreedyNormalForm G g with | mk p l =>
    have hs_eq : garsideSup G g = p + (l.length : ℤ) := by
      rw [garsideSup_def, garsideInf_def, garsideCanonLen_def, h]
    rw [h] at hnf; cases l with
    | nil =>
      rw [cycling_eq_self_of_nil G h, hs_eq]
      exact (groupLeftDvd_delta_zpow_iff G _ g).mpr hs_eq.le
    | cons s t =>
      rw [cycling_eq_conj_of_cons G h, hs_eq]
      obtain ⟨y, hy⟩ := leftDvd_delta_pow_of_mem_leftDivisors G (t ++ [garsideConjPow G p s])
        fun x hx ↦ (List.mem_append.mp hx).elim (fun ht ↦ ((isProperSimple_iff G x).mp
          (isProperSimple_of_mem_isLeftGreedyChain hnf.1 (List.mem_cons_of_mem s ht))).1)
          fun hl ↦ List.mem_singleton.mp hl ▸ (garsideConjPow_mem_leftDivisors_iff G p s).mpr
            ((isProperSimple_iff G s).mp (isProperSimple_of_mem_isLeftGreedyChain hnf.1
              List.mem_cons_self)).1
      exact ⟨y, by rw [show (ofMonoidHom (garsideConjPow G p s))⁻¹ * g *
          ofMonoidHom (garsideConjPow G p s) = (ofMonoidHom G.delta) ^ p * ofMonoidHom
          (t ++ [garsideConjPow G p s]).prod by rw [hnf.2, List.prod_cons, map_mul,
            ← mul_assoc ((ofMonoidHom G.delta) ^ p), delta_zpow_mul_ofMonoidHom G p s,
            List.prod_append, List.prod_singleton, map_mul]; group, mul_assoc, ← map_mul, ← hy,
          map_pow, ← zpow_natCast, ← zpow_add]; congr 1; simp⟩

theorem garsideCanonLen_cycling_le (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : garsideCanonLen G (cycling G g) ≤ garsideCanonLen G g := by
  have := garsideInf_le_garsideInf_cycling G g; have := garsideSup_cycling_le_garsideSup G g
  rw [garsideSup_def, garsideSup_def] at *; omega
theorem garsideInf_le_garsideInf_decycling (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : garsideInf G g ≤ garsideInf G (decycling G g) := by
  rw [decycling_def, ← zpow_one (garsideGroupConjAut G), garsideInf_garsideGroupConjAut,
    garsideInf_inv]; have := garsideSup_cycling_le_garsideSup G g⁻¹; rw [garsideSup_inv] at this
  omega
theorem garsideSup_decycling_le_garsideSup (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : garsideSup G (decycling G g) ≤ garsideSup G g := by
  rw [decycling_def, ← zpow_one (garsideGroupConjAut G), garsideSup_garsideGroupConjAut,
    garsideSup_inv]; have := garsideInf_le_garsideInf_cycling G g⁻¹; rw [garsideInf_inv] at this
  omega
theorem garsideCanonLen_decycling_le (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : garsideCanonLen G (decycling G g) ≤ garsideCanonLen G g := by
  have := garsideInf_le_garsideInf_decycling G g; have := garsideSup_decycling_le_garsideSup G g
  rw [garsideSup_def, garsideSup_def] at *; omega

private theorem garsideConjPow_isProperSimple (G : GarsideMonoid M) (k : ℤ) {s : M}
    (hs : IsProperSimple G s) : IsProperSimple G (garsideConjPow G k s) :=
  let ⟨hm, h1, hΔ⟩ := (isProperSimple_iff G s).mp hs
  (isProperSimple_iff G _).mpr ⟨(garsideConjPow_mem_leftDivisors_iff G k s).mpr hm,
    fun h ↦ h1 ((garsideConjPow G k).injective (h.trans (map_one _).symm)),
    fun h ↦ hΔ ((garsideConjPow G k).injective (h.trans (garsideConjPow_delta G k).symm))⟩
private theorem garsideConjPow_isLeftGreedyChain (G : GarsideMonoid M) (k : ℤ) :
    ∀ l : List M, IsLeftGreedyChain G l → IsLeftGreedyChain G (l.map (garsideConjPow G k))
  | [], _ => by simp
  | [a], hl => by simpa [isLeftGreedyChain_singleton] using
      garsideConjPow_isProperSimple G k ((isLeftGreedyChain_singleton G a).mp hl)
  | a :: b :: rest, hl => by
    have _ := G.isGaussian.isCancelMul
    rcases (isLeftGreedyChain_cons_cons G a b rest).mp hl with ⟨ha, hwt, hrest⟩
    have hld : ∀ x y, LeftDvd (garsideConjPow G k x) (garsideConjPow G k y) ↔ LeftDvd x y :=
      fun _ _ ↦ ⟨fun ⟨z, hz⟩ ↦ ⟨(garsideConjPow G k).symm z, (garsideConjPow G k).injective
        (by simpa [map_mul] using hz)⟩, fun ⟨z, hz⟩ ↦ ⟨garsideConjPow G k z,
          by rw [← map_mul, hz]⟩⟩
    have hτ_gcd : garsideConjPow G k (leftGcd (rightComplement G a) b) =
        leftGcd (garsideConjPow G k (rightComplement G a)) (garsideConjPow G k b) :=
      leftDvd_antisymm (hasNoNontrivialUnit G)
        ((leftDvd_leftGcd_iff G _ _ _).mpr ⟨(hld _ _).mpr (leftDvd_leftGcd_left G _ _),
          (hld _ _).mpr (leftDvd_leftGcd_right G _ _)⟩)
        (by rw [← (garsideConjPow G k).apply_symm_apply (leftGcd _ _), hld,
              leftDvd_leftGcd_iff G]
            exact ⟨(hld _ _).mp ((garsideConjPow G k).apply_symm_apply _ ▸
                leftDvd_leftGcd_left G _ _), (hld _ _).mp
                ((garsideConjPow G k).apply_symm_apply _ ▸ leftDvd_leftGcd_right G _ _)⟩)
    have hτ_rc : garsideConjPow G k (rightComplement G a) =
        rightComplement G (garsideConjPow G k a) := (rightComplement_eq_of_mul_eq G <| by
      rw [← map_mul, mul_rightComplement G ((isProperSimple_iff G a).mp ha).1,
        garsideConjPow_delta]).symm
    rw [List.map_cons, List.map_cons, isLeftGreedyChain_cons_cons]
    exact ⟨garsideConjPow_isProperSimple G k ha, by rw [← hτ_rc, ← hτ_gcd, hwt, map_one],
      garsideConjPow_isLeftGreedyChain G k (b :: rest) hrest⟩
private theorem garsideGroupConjAut_cycling (G : GarsideMonoid M) [Nontrivial M] (k : ℤ)
    (g : EnvelopingGroup M) : ((garsideGroupConjAut G) ^ k) (cycling G g) =
      cycling G (((garsideGroupConjAut G) ^ k) g) := by
  obtain ⟨hl, hg⟩ := (isLeftGreedyNormalForm_iff G _ _ g).mp
    (isLeftGreedyNormalForm_leftGreedyNormalForm G g)
  cases hnf_g : leftGreedyNormalForm G g with | mk p l =>
    rw [hnf_g] at hl hg; have hnf_eq := leftGreedyNormalForm_eq_of_isLeftGreedyNormalForm G <|
      (isLeftGreedyNormalForm_iff G p (l.map (garsideConjPow G k))
        (((garsideGroupConjAut G) ^ k) g)).mpr ⟨garsideConjPow_isLeftGreedyChain G k l hl, by
          nth_rw 1 [hg]; rw [map_mul, garsideGroupConjAut_zpow_delta G k p,
            ← ofMonoidHom_garsideConjPow G k l.prod, map_list_prod]⟩
    cases l with
    | nil =>
      rw [cycling_eq_self_of_nil G hnf_g, cycling_eq_self_of_nil G (by simpa using hnf_eq)]
    | cons s t =>
      rw [cycling_eq_conj_of_cons G hnf_g, cycling_eq_conj_of_cons G (by simpa using hnf_eq)]
      simp only [map_mul, map_inv, ← ofMonoidHom_garsideConjPow G k]
      rw [← garsideConjPow_add G k p s, ← garsideConjPow_add G p k s, add_comm]
private theorem atomBound_garsideConjPow (G : GarsideMonoid M) (k : ℤ) (x : M) :
    G.isGaussian.isAtomic.atomBound (garsideConjPow G k x) =
      G.isGaussian.isAtomic.atomBound x := by
  have hle (m : ℤ) (y : M) : G.isGaussian.isAtomic.atomBound (garsideConjPow G m y) ≤
      G.isGaussian.isAtomic.atomBound y := by
    rw [IsAtomic.atomBound_def]
    refine @Nat.find_min' _ (Classical.decPred _) _ _ fun l hl hp ↦ ?_
    simpa using G.isGaussian.isAtomic.length_le_atomBound (x := y)
      (l := l.map (garsideConjPow G (-m))) (fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
        exact fun h ↦ hl b hb ((garsideConjPow G (-m)).injective (h.trans (map_one _).symm)))
      (by rw [← map_list_prod, hp, ← garsideConjPow_add G (-m) m y, neg_add_cancel,
        garsideConjPow_zero])
  exact le_antisymm (hle k x) (by
    have h := hle (-k) (garsideConjPow G k x)
    rwa [← garsideConjPow_add G (-k) k x, neg_add_cancel, garsideConjPow_zero] at h)

/-- **Elrifai--Morton Cycling Step Lemma**. -/
theorem exists_iterate_cycling_gt_inf (G : GarsideMonoid M) [Nontrivial M] :
    ∀ (N : ℕ) (x : EnvelopingGroup M) (c : M), G.isGaussian.isAtomic.atomBound c ≤ N →
      garsideInf G x < garsideInf G (ofMonoidHom c * x * (ofMonoidHom c)⁻¹) →
      ∃ n : ℕ, garsideInf G x < garsideInf G ((cycling G)^[n] x)
  | 0, x, c, _, hlt => by
    have : c = 1 := by_contra fun hne ↦ absurd (G.isGaussian.isAtomic.length_le_atomBound
      (x := c) (l := [c]) (by simp [hne]) (by simp)) (by simp; omega)
    subst this; simp at hlt
  | N + 1, x, c, hN, hlt => by
    by_cases h1 : garsideInf G x < garsideInf G (cycling G x)
    · exact ⟨1, by simpa using h1⟩
    · have _ := G.isGaussian.isCancelMul; set y := ofMonoidHom c * x * (ofMonoidHom c)⁻¹
      set p := (leftGreedyNormalForm G x).1; set l := (leftGreedyNormalForm G x).2
      obtain ⟨hl, hx⟩ := (isLeftGreedyNormalForm_iff G p l x).mp
        (isLeftGreedyNormalForm_leftGreedyNormalForm G x)
      cases hl_eq : l with
      | nil =>
        have hsup := garsideInf_le_garsideSup_of_isConj G
          (isConj_iff.mpr ⟨ofMonoidHom c, rfl⟩ : IsConj x y)
        change (leftGreedyNormalForm G x).2 = [] at hl_eq
        rw [garsideSup_def, garsideCanonLen_def, garsideInf_def, hl_eq] at hsup
        rw [garsideInf_def] at hsup; rw [garsideInf_def, garsideInf_def] at hlt
        simp at hsup; omega
      | cons s t =>
        rw [hl_eq] at hl hx; set u₁ := garsideConjPow G p s
        have hs_prop := (isProperSimple_iff G s).mp
          (isProperSimple_of_mem_isLeftGreedyChain hl List.mem_cons_self)
        have hu₁_sim := (garsideConjPow_mem_leftDivisors_iff G p s).mpr hs_prop.1
        obtain ⟨c₁, hc₁⟩ : LeftDvd G.delta (c * u₁) := by
          obtain ⟨y', hy'⟩ := (delta_zpow_groupLeftDvd_iff G (p + 1) y).mpr
            (by change p < garsideInf G y at hlt; omega)
          have hhead : leftGreedyHead G (garsideConjPow G (-p) c * s) = G.delta := by
            rw [← leftGreedyHead_prod_of_isLeftGreedyChain G hl, ← leftGreedyHead_mul G,
              leftGreedyHead_eq_delta_iff G]
            exact ⟨y' * c, envelopingGroup_ofMonoidHom_injective G <| mul_left_cancel
              (a := (ofMonoidHom G.delta) ^ p) (by
                rw [map_mul, ← mul_assoc, delta_zpow_mul_garsideConjPow_neg, mul_assoc, ← hx,
                  map_mul, map_mul, ← mul_assoc (ofMonoidHom G.delta ^ p), ← zpow_add_one,
                  ← mul_assoc, hy']; dsimp only [y]; group)⟩
          obtain ⟨w, hw⟩ := (leftGreedyHead_eq_delta_iff G).mp hhead
          exact ⟨garsideConjPow G p w, by
            have := congrArg (garsideConjPow G p) hw
            rwa [map_mul, map_mul, garsideConjPow_delta G p, ← garsideConjPow_add G p (-p) c,
              add_neg_cancel, garsideConjPow_zero G c] at this⟩
        have hinf_eq : garsideInf G (cycling G x) = garsideInf G x :=
          le_antisymm (not_lt.mp h1) (garsideInf_le_garsideInf_cycling G x)
        have hlt₁ : garsideInf G (cycling G x) <
            garsideInf G (ofMonoidHom c₁ * cycling G x * (ofMonoidHom c₁)⁻¹) := by
          have hc₁_g : ofMonoidHom c₁ = (ofMonoidHom G.delta)⁻¹ *
              (ofMonoidHom c * ofMonoidHom u₁) := mul_left_cancel (a := ofMonoidHom G.delta)
            (by rw [← map_mul, ← hc₁, map_mul]; group)
          rw [hinf_eq, show ofMonoidHom c₁ * cycling G x * (ofMonoidHom c₁)⁻¹ =
              ((garsideGroupConjAut G) ^ (-1 : ℤ)) y by
            rw [hc₁_g, cycling_eq_conj_of_cons G (show leftGreedyNormalForm G x = (p, s :: t)
              from hl_eq ▸ rfl), garsideGroupConjAut_zpow_apply G (-1) y, zpow_neg_one]
            dsimp only [u₁, y]; group, garsideInf_garsideGroupConjAut G (-1) y]; exact hlt
        have hbd₁ : G.isGaussian.isAtomic.atomBound c₁ ≤ N := by
          have hrel : c₁ * rightComplement G u₁ = garsideConjPow G (-1) c := mul_left_cancel
            (a := G.delta) <| by
              rw [← mul_assoc, ← hc₁, mul_assoc, mul_rightComplement G hu₁_sim]
              exact envelopingGroup_ofMonoidHom_injective G <| by
                simpa [map_mul, zpow_one] using (delta_zpow_mul_garsideConjPow_neg G 1 c).symm
          have hne : rightComplement G u₁ ≠ 1 := fun h1' ↦ hs_prop.2.2 ((garsideConjPow G
            p).injective (by have := mul_rightComplement G hu₁_sim; rw [h1', mul_one] at this
                             exact this.trans (garsideConjPow_delta G p).symm))
          have hrc := G.isGaussian.isAtomic.length_le_atomBound (x := rightComplement G u₁)
            (l := [rightComplement G u₁]) (by simp [hne]) (by simp)
          have hab := atomBound_add_le_mul G c₁ (rightComplement G u₁)
          rw [hrel, atomBound_garsideConjPow G (-1) c] at hab; simp at hrc; omega
        exact let ⟨n, hn⟩ := exists_iterate_cycling_gt_inf G N (cycling G x) c₁ hbd₁ hlt₁
          ⟨n + 1, by rw [Function.iterate_succ_apply, ← hinf_eq]; exact hn⟩
theorem exists_greatest_conjInf (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    ∃ k : ℤ, (∃ h, IsConj g h ∧ garsideInf G h = k) ∧
      ∀ k' : ℤ, (∃ h, IsConj g h ∧ garsideInf G h = k') → k' ≤ k :=
  Int.exists_greatest_of_bdd ⟨garsideSup G g, fun _ ⟨_, hc, hk⟩ ↦
    hk ▸ garsideInf_le_garsideSup_of_isConj G hc⟩ ⟨garsideInf G g, g, IsConj.refl g, rfl⟩
theorem exists_least_conjSup (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    ∃ q : ℤ, (∃ h, IsConj g h ∧ garsideSup G h = q) ∧
      ∀ q' : ℤ, (∃ h, IsConj g h ∧ garsideSup G h = q') → q ≤ q' :=
  Int.exists_least_of_bdd ⟨garsideInf G g, fun _ ⟨_, hc, hq⟩ ↦
    hq ▸ garsideInf_le_garsideSup_of_isConj G hc.symm⟩ ⟨garsideSup G g, g, IsConj.refl g, rfl⟩
/-- Maximum `garsideInf` across the conjugacy class of `g` (summit infimum). -/
noncomputable def summitInf (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) : ℤ :=
  (exists_greatest_conjInf G g).choose
theorem summitInf_def (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    summitInf G g = (exists_greatest_conjInf G g).choose := by rfl
/-- Minimum `garsideSup` across the conjugacy class of `g` (summit supremum). -/
noncomputable def summitSup (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) : ℤ :=
  (exists_least_conjSup G g).choose
theorem summitSup_def (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    summitSup G g = (exists_least_conjSup G g).choose := by rfl
theorem garsideInf_le_summitInf (G : GarsideMonoid M) [Nontrivial M]
    {g h : EnvelopingGroup M} (hconj : IsConj g h) : garsideInf G h ≤ summitInf G g :=
  (exists_greatest_conjInf G g).choose_spec.2 _ ⟨h, hconj, rfl⟩
theorem summitSup_le_garsideSup (G : GarsideMonoid M) [Nontrivial M]
    {g h : EnvelopingGroup M} (hconj : IsConj g h) : summitSup G g ≤ garsideSup G h :=
  (exists_least_conjSup G g).choose_spec.2 _ ⟨h, hconj, rfl⟩
theorem exists_eq_summitInf (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    ∃ h : EnvelopingGroup M, IsConj g h ∧ garsideInf G h = summitInf G g :=
  (exists_greatest_conjInf G g).choose_spec.1
theorem exists_eq_summitSup (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    ∃ h : EnvelopingGroup M, IsConj g h ∧ garsideSup G h = summitSup G g :=
  (exists_least_conjSup G g).choose_spec.1
theorem summitInf_of_isConj (G : GarsideMonoid M) [Nontrivial M] {g₁ g₂ : EnvelopingGroup M}
    (hconj : IsConj g₁ g₂) : summitInf G g₁ = summitInf G g₂ := le_antisymm
  (let ⟨_, h1, hh⟩ := exists_eq_summitInf G g₁; hh ▸ garsideInf_le_summitInf G
    (hconj.symm.trans h1))
  (let ⟨_, h2, hh⟩ := exists_eq_summitInf G g₂; hh ▸ garsideInf_le_summitInf G (hconj.trans h2))
theorem summitSup_of_isConj (G : GarsideMonoid M) [Nontrivial M] {g₁ g₂ : EnvelopingGroup M}
    (hconj : IsConj g₁ g₂) : summitSup G g₁ = summitSup G g₂ := le_antisymm
  (let ⟨_, h2, hh⟩ := exists_eq_summitSup G g₂; hh ▸ summitSup_le_garsideSup G (hconj.trans h2))
  (let ⟨_, h1, hh⟩ := exists_eq_summitSup G g₁; hh ▸ summitSup_le_garsideSup G
    (hconj.symm.trans h1))
theorem summitInf_inv (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    summitInf G g⁻¹ = -summitSup G g := le_antisymm
  (by obtain ⟨_, hc, _⟩ := exists_eq_summitInf G g⁻¹; have := summitSup_le_garsideSup G (by
        simpa [inv_inv] using isConj_inv_of_isConj hc); rw [garsideSup_inv G] at this; omega)
  (by obtain ⟨_, hc, _⟩ := exists_eq_summitSup G g; have := garsideInf_le_summitInf G
        (isConj_inv_of_isConj hc); rw [garsideInf_inv G] at this; omega)
/-- The **Elrifai--Morton super-summit set** of `g`. -/
def SuperSummitSet (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    Set (EnvelopingGroup M) :=
  { h | IsConj g h ∧ garsideInf G h = summitInf G g ∧ garsideSup G h = summitSup G g }
theorem superSummitSet_def (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    SuperSummitSet G g = { h | IsConj g h ∧ garsideInf G h = summitInf G g ∧
      garsideSup G h = summitSup G g } := by rfl
@[simp] theorem mem_superSummitSet_iff (G : GarsideMonoid M) [Nontrivial M]
    {g h : EnvelopingGroup M} : h ∈ SuperSummitSet G g ↔
      IsConj g h ∧ garsideInf G h = summitInf G g ∧ garsideSup G h = summitSup G g := by rfl
theorem exists_iterate_cycling_eq_summitInf (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) : ∃ n : ℕ, IsConj g ((cycling G)^[n] g) ∧
      garsideInf G ((cycling G)^[n] g) = summitInf G g := by
  suffices h : ∀ (d : ℕ) (x : EnvelopingGroup M), summitInf G x - garsideInf G x ≤ d →
        ∃ n : ℕ, garsideInf G ((cycling G)^[n] x) = summitInf G x from
    let ⟨n, hn⟩ := h (summitInf G g - garsideInf G g).toNat g (Int.self_le_toNat _)
    ⟨n, iterate_isConj (cycling G) (isConj_cycling G) n g, hn⟩
  intro d; induction d with
  | zero => intro x _; have := garsideInf_le_summitInf G (IsConj.refl x); exact ⟨0, by simp; omega⟩
  | succ d ih =>
    intro x hx; rcases eq_or_lt_of_le (garsideInf_le_summitInf G (IsConj.refl x)) with h0 | hlt
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨y, hxy, hy⟩ := exists_eq_summitInf G x; rcases isConj_iff.mp hxy with ⟨c₀, hc₀⟩
      set p₀ := garsideInf G c₀
      obtain ⟨c, hcm⟩ := (delta_zpow_groupLeftDvd_iff G p₀ c₀).mpr le_rfl
      obtain ⟨n₁, hn₁⟩ := exists_iterate_cycling_gt_inf G (G.isGaussian.isAtomic.atomBound c)
        x c le_rfl (by rw [show ofMonoidHom c * x * (ofMonoidHom c)⁻¹ =
          ((garsideGroupConjAut G) ^ (-p₀)) y by rw [show ofMonoidHom c = (ofMonoidHom G.delta)
            ^ (-p₀) * c₀ by rw [← hcm, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero,
              one_mul], garsideGroupConjAut_zpow_apply G (-p₀) y, ← hc₀]; group,
          garsideInf_garsideGroupConjAut G, hy]; exact hlt)
      have hs := summitInf_of_isConj G (iterate_isConj (cycling G) (isConj_cycling G) n₁ x)
      obtain ⟨n₂, hn₂⟩ := ih ((cycling G)^[n₁] x) (by omega)
      exact ⟨n₂ + n₁, by rw [Function.iterate_add_apply, hn₂, ← hs]⟩
private theorem decycling_iterate_eq (G : GarsideMonoid M) [Nontrivial M] :
    ∀ (n : ℕ) (g : EnvelopingGroup M),
      (decycling G)^[n] g = ((garsideGroupConjAut G) ^ (n : ℤ)) (((cycling G)^[n] g⁻¹)⁻¹)
  | 0, _ => by simp
  | n + 1, g => by
    rw [Function.iterate_succ_apply', decycling_iterate_eq G n g, decycling_def,
      ← map_inv ((garsideGroupConjAut G) ^ (n : ℤ)), inv_inv,
      ← garsideGroupConjAut_cycling G (n : ℤ), ← map_inv ((garsideGroupConjAut G) ^ (n : ℤ)),
      ← Function.iterate_succ_apply' (cycling G) n g⁻¹, Nat.cast_succ,
      add_comm (n : ℤ) 1, zpow_add, zpow_one]; rfl
theorem exists_cycling_decycling_mem_superSummitSet (G : GarsideMonoid M) [Nontrivial M]
    (g : EnvelopingGroup M) :
    ∃ n₁ n₂ : ℕ, (decycling G)^[n₂] ((cycling G)^[n₁] g) ∈ SuperSummitSet G g := by
  obtain ⟨n₁, hconj₁, hinf₁⟩ := exists_iterate_cycling_eq_summitInf G g
  set h := (cycling G)^[n₁] g
  obtain ⟨n₂, _, hinf₂⟩ := exists_iterate_cycling_eq_summitInf G h⁻¹
  have hdecyc_inf : ∀ (k : ℕ) (x : EnvelopingGroup M),
      garsideInf G x ≤ garsideInf G ((decycling G)^[k] x) := Nat.rec (fun _ ↦ le_rfl)
    fun _ ih x ↦ (garsideInf_le_garsideInf_decycling G x).trans
      (by rw [Function.iterate_succ_apply]; exact ih _)
  have hc := hconj₁.trans (iterate_isConj (decycling G) (isConj_decycling G) n₂ h)
  refine ⟨n₁, n₂, hc, le_antisymm (garsideInf_le_summitInf G hc) (hinf₁ ▸ hdecyc_inf n₂ h), ?_⟩
  rw [decycling_iterate_eq G n₂ h, garsideSup_garsideGroupConjAut G (n₂ : ℤ), garsideSup_inv G,
    hinf₂, summitInf_inv G h, neg_neg, summitSup_of_isConj G hconj₁.symm]
theorem superSummitSet_nonempty (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    (SuperSummitSet G g).Nonempty :=
  let ⟨_, _, hmem⟩ := exists_cycling_decycling_mem_superSummitSet G g; ⟨_, hmem⟩
theorem superSummitSet_finite (G : GarsideMonoid M) [Nontrivial M] (g : EnvelopingGroup M) :
    (SuperSummitSet G g).Finite := by
  set P := summitInf G g; set Q := summitSup G g; let S : Set M := leftDivisors G.delta
  have : Finite S := G.finite_leftDivisors_delta.to_subtype
  have hfin : ({l : List M | l.length = (Q - P).toNat ∧ ∀ s ∈ l, s ∈ S}).Finite :=
    (Set.finite_range fun f : Fin (Q - P).toNat → S ↦ List.ofFn fun i ↦ (f i).1).subset
      fun l ⟨hlen, hmem⟩ ↦ ⟨fun i ↦ ⟨l[i.1]'(hlen.symm ▸ i.2), hmem _ (List.getElem_mem _)⟩,
        List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp⟩
  refine Set.Finite.of_finite_image ((hfin.image fun l ↦ (P, l)).subset ?_)
    (leftGreedyNormalForm_injective G).injOn
  rintro _ ⟨h, hh, rfl⟩; rw [mem_superSummitSet_iff, garsideSup_def, garsideCanonLen_def,
    garsideInf_def] at hh
  obtain ⟨hl, _⟩ := (isLeftGreedyNormalForm_iff G _ _ h).mp
    (isLeftGreedyNormalForm_leftGreedyNormalForm G h)
  exact ⟨(leftGreedyNormalForm G h).2, ⟨by have := hh.2.1; have := hh.2.2; omega, fun s hs ↦
    ((isProperSimple_iff G s).mp (isProperSimple_of_mem_isLeftGreedyChain hl hs)).1⟩,
    Prod.ext hh.2.1.symm rfl⟩
theorem isConj_iff_superSummitSet_eq (G : GarsideMonoid M) [Nontrivial M]
    (g₁ g₂ : EnvelopingGroup M) : IsConj g₁ g₂ ↔ SuperSummitSet G g₁ = SuperSummitSet G g₂ :=
  ⟨fun hc ↦ Set.ext fun _ ↦ by simp only [mem_superSummitSet_iff, summitInf_of_isConj G hc,
      summitSup_of_isConj G hc]; exact and_congr_left fun _ ↦ ⟨hc.symm.trans, hc.trans⟩,
   fun heq ↦ let ⟨z, hz⟩ := superSummitSet_nonempty G g₁
     hz.1.trans (heq ▸ hz : z ∈ SuperSummitSet G g₂).1.symm⟩
theorem isConj_iff_superSummitSet_inter_nonempty (G : GarsideMonoid M) [Nontrivial M]
    (g₁ g₂ : EnvelopingGroup M) :
    IsConj g₁ g₂ ↔ (SuperSummitSet G g₁ ∩ SuperSummitSet G g₂).Nonempty :=
  ⟨fun h ↦ (isConj_iff_superSummitSet_eq G g₁ g₂).mp h ▸
      Set.inter_self _ ▸ superSummitSet_nonempty G g₁,
   fun ⟨_, hz₁, hz₂⟩ ↦ hz₁.1.trans hz₂.1.symm⟩
end ElrifaiMortonConjugacy

section Witnesses

/-- Non-abelian semidirect-product Garside monoid `ℕ² ⋊_σ ℕ` (`Δ = ⟨1, 1, 1⟩`). -/
@[ext] structure TwistedNatProd where
  /-- First planar coordinate. -/ x : ℕ
  /-- Second planar coordinate. -/ y : ℕ
  /-- Twist exponent. -/ k : ℕ
/-- Exposed decidable equality on `TwistedNatProd`. -/
instance instDecidableEqTwistedNatProd : DecidableEq TwistedNatProd := fun a b ↦
  if hx : a.x = b.x then if hy : a.y = b.y then if hk : a.k = b.k then
    isTrue (TwistedNatProd.ext hx hy hk) else isFalse fun h ↦ hk (congrArg TwistedNatProd.k h)
  else isFalse fun h ↦ hy (congrArg TwistedNatProd.y h)
  else isFalse fun h ↦ hx (congrArg TwistedNatProd.x h)
/-- Monoid instance on the semidirect product `TwistedNatProd`. -/
instance instMonoidTwistedNatProd : Monoid TwistedNatProd where
  one := ⟨0, 0, 0⟩
  mul a b := if a.k % 2 = 0 then ⟨a.x + b.x, a.y + b.y, a.k + b.k⟩
    else ⟨a.x + b.y, a.y + b.x, a.k + b.k⟩
  one_mul a := by change (if (0 : ℕ) % 2 = 0 then ⟨0 + a.x, 0 + a.y, 0 + a.k⟩ else _) = a; simp
  mul_one a := by
    change (if a.k % 2 = 0 then ⟨a.x + 0, a.y + 0, a.k + 0⟩ else _) = a; split_ifs <;> rfl
  mul_assoc a b c := by
    let f : TwistedNatProd → TwistedNatProd → TwistedNatProd := fun u v ↦ if u.k % 2 = 0 then
      ⟨u.x + v.x, u.y + v.y, u.k + v.k⟩ else ⟨u.x + v.y, u.y + v.x, u.k + v.k⟩
    change f (f a b) c = f a (f b c); rcases Nat.mod_two_eq_zero_or_one a.k with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b.k with hb | hb <;> simp [f, ha, hb, Nat.add_mod,
        Nat.add_assoc]
/-- `TwistedNatProd` is nontrivial. -/
instance instNontrivialTwistedNatProd : Nontrivial TwistedNatProd :=
  ⟨⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩, by decide⟩⟩
private theorem twistedNatProd_mul_eq (a b : TwistedNatProd) : a * b =
    if a.k % 2 = 0 then ⟨a.x + b.x, a.y + b.y, a.k + b.k⟩
    else ⟨a.x + b.y, a.y + b.x, a.k + b.k⟩ := rfl
private theorem twistedNatProd_mul_k (a b : TwistedNatProd) : (a * b).k = a.k + b.k := by
  by_cases h : a.k % 2 = 0 <;> simp [twistedNatProd_mul_eq, h]
private theorem twistedNatProd_one_eq : (1 : TwistedNatProd) = ⟨0, 0, 0⟩ := rfl
private def twistedRightCoord (a : TwistedNatProd) : ℕ × ℕ :=
  if a.k % 2 = 0 then (a.x, a.y) else (a.y, a.x)
private def twistedUntwist (p : ℕ × ℕ × ℕ) : TwistedNatProd :=
  if p.2.2 % 2 = 0 then ⟨p.1, p.2.1, p.2.2⟩ else ⟨p.2.1, p.1, p.2.2⟩
private theorem twistedRightCoord_untwist (p : ℕ × ℕ × ℕ) : let u := twistedUntwist p
    ((twistedRightCoord u).1, (twistedRightCoord u).2, u.k) = p := by
  by_cases h : p.2.2 % 2 = 0 <;> simp [twistedRightCoord, twistedUntwist, h]
private theorem twistedNatProd_leftDvd_iff (a b : TwistedNatProd) :
    LeftDvd a b ↔ a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.k ≤ b.k :=
  ⟨fun ⟨c, hc⟩ ↦ by subst hc; by_cases h : a.k % 2 = 0 <;> simp [twistedNatProd_mul_eq, h],
   fun ⟨hx, hy, hk⟩ ↦ ⟨if a.k % 2 = 0 then ⟨b.x - a.x, b.y - a.y, b.k - a.k⟩ else
      ⟨b.y - a.y, b.x - a.x, b.k - a.k⟩, by split_ifs with h <;> ext <;>
        simp only [twistedNatProd_mul_eq, h, ↓reduceIte] <;> omega⟩⟩
private theorem twistedNatProd_rightDvd_iff (b a : TwistedNatProd) :
    Monoid.RightDvd b a ↔ (twistedRightCoord a).1 ≤ (twistedRightCoord b).1 ∧
      (twistedRightCoord a).2 ≤ (twistedRightCoord b).2 ∧ a.k ≤ b.k :=
  ⟨fun ⟨c, hc⟩ ↦ by subst hc; rcases Nat.mod_two_eq_zero_or_one c.k with hc | hc <;>
      rcases Nat.mod_two_eq_zero_or_one a.k with ha | ha <;>
      simp [twistedRightCoord, twistedNatProd_mul_eq, hc, ha, Nat.add_mod],
   fun ⟨h1, h2, hk⟩ ↦ ⟨if (b.k - a.k) % 2 = 0 then ⟨b.x - a.x, b.y - a.y, b.k - a.k⟩ else
      ⟨b.x - a.y, b.y - a.x, b.k - a.k⟩, by split_ifs with hev <;> ext <;>
        simp only [twistedNatProd_mul_eq, hev, ↓reduceIte] <;>
        (rcases Nat.mod_two_eq_zero_or_one a.k with ha | ha <;> rcases
          Nat.mod_two_eq_zero_or_one b.k with hb | hb <;>
          simp [twistedRightCoord, ha, hb] at h1 h2 <;> omega)⟩⟩
private theorem twisted_coord_lcm_gcd {R : TwistedNatProd → TwistedNatProd → Prop}
    (f : TwistedNatProd → ℕ × ℕ × ℕ) (hf : ∀ a b, R a b ↔ (f a).1 ≤ (f b).1 ∧
      (f a).2.1 ≤ (f b).2.1 ∧ (f a).2.2 ≤ (f b).2.2)
    (g : ℕ × ℕ × ℕ → TwistedNatProd) (hg : ∀ t, f (g t) = t) (a b : TwistedNatProd) :
    (∃ m, R a m ∧ R b m ∧ ∀ z, R a z → R b z → R m z) ∧
      (∃ d, R d a ∧ R d b ∧ ∀ z, R z a → R z b → R z d) :=
  ⟨⟨g (max (f a).1 (f b).1, max (f a).2.1 (f b).2.1, max (f a).2.2 (f b).2.2), by
      simp only [hf, hg]; exact ⟨by omega, by omega, fun _ ha hb ↦ by omega⟩⟩,
   ⟨g (min (f a).1 (f b).1, min (f a).2.1 (f b).2.1, min (f a).2.2 (f b).2.2), by
      simp only [hf, hg]; exact ⟨by omega, by omega, fun _ ha hb ↦ by omega⟩⟩⟩
/-- Positive non-abelian Garside witness `TwistedNatProd = ℕ² ⋊_σ ℕ` (`Δ = ⟨1, 1, 1⟩`). -/
def twistedNatProdGarsideMonoid : GarsideMonoid TwistedNatProd where
  delta := ⟨1, 1, 1⟩
  isGaussian := by
    have hcancel : IsCancelMul TwistedNatProd :=
      { mul_left_cancel := fun a _ _ h ↦ by rw [TwistedNatProd.ext_iff] at h; by_cases hm :
          a.k % 2 = 0 <;> simp [twistedNatProd_mul_eq, hm] at h <;> ext <;> omega
        mul_right_cancel := fun _ b c h ↦ by
          rw [TwistedNatProd.ext_iff] at h
          have hk : b.k = c.k := by simp [twistedNatProd_mul_k] at h; omega
          by_cases hm : b.k % 2 = 0 <;> simp [twistedNatProd_mul_eq, hm,
            show (c.k % 2 = 0) ↔ (b.k % 2 = 0) by omega] at h <;>
            ext <;> first | exact hk | omega }
    have hatomic := isAtomic_of_length_function (fun m : TwistedNatProd ↦ m.x + m.y + m.k)
      (fun a b ↦ by by_cases h : a.k % 2 = 0 <;> simp [twistedNatProd_mul_eq, h] <;> omega)
      (fun m ↦ ⟨fun h ↦ by ext <;> simp [twistedNatProd_one_eq] <;> omega,
        fun h ↦ by subst h; simp [twistedNatProd_one_eq]⟩)
    have hL := twisted_coord_lcm_gcd (R := LeftDvd) (fun u ↦ (u.x, u.y, u.k))
      twistedNatProd_leftDvd_iff (fun p ↦ ⟨p.1, p.2.1, p.2.2⟩) (fun _ ↦ rfl)
    have hR := twisted_coord_lcm_gcd (R := fun x y ↦ Monoid.RightDvd y x)
      (fun u ↦ ((twistedRightCoord u).1, (twistedRightCoord u).2, u.k))
      (fun x y ↦ twistedNatProd_rightDvd_iff y x) twistedUntwist twistedRightCoord_untwist
    exact (isGaussianMonoid_iff _).mpr ⟨hatomic, hcancel, fun a b ↦
      ⟨(hL a b).1, (hR a b).1, (hL a b).2, (hR a b).2⟩⟩
  isBalanced_delta := by
    rw [isBalanced_iff]; ext m; rw [mem_leftDivisors_iff, mem_rightDivisors_iff,
      twistedNatProd_leftDvd_iff, twistedNatProd_rightDvd_iff]
    by_cases hm : m.k % 2 = 0 <;> simp [twistedRightCoord, hm]; tauto
  finite_leftDivisors_delta := (Set.finite_range fun p : Fin 2 × Fin 2 × Fin 2 ↦
    (⟨p.1.1, p.2.1.1, p.2.2.1⟩ : TwistedNatProd)).subset fun m hm ↦ by
      rcases (twistedNatProd_leftDvd_iff m ⟨1, 1, 1⟩).mp (mem_leftDivisors_iff.mp hm)
        with ⟨_, _, _⟩
      dsimp only at *; exact ⟨⟨⟨m.x, by omega⟩, ⟨m.y, by omega⟩, ⟨m.k, by omega⟩⟩, rfl⟩
  closure_leftDivisors_delta := by
    rw [eq_top_iff]; intro m _
    have hp : ∀ (e c : TwistedNatProd) (n : ℕ), e * c = ⟨1, 1, 1⟩ → e ^ n ∈
        Submonoid.closure (leftDivisors (⟨1, 1, 1⟩ : TwistedNatProd)) := fun _ c _ h ↦
      Submonoid.pow_mem _ (Submonoid.subset_closure (mem_leftDivisors_iff.mpr ⟨c, h.symm⟩)) _
    have hpow : ∀ n, (⟨1, 0, 0⟩ : TwistedNatProd) ^ n = ⟨n, 0, 0⟩ ∧
        (⟨0, 1, 0⟩ : TwistedNatProd) ^ n = ⟨0, n, 0⟩ ∧
        (⟨0, 0, 1⟩ : TwistedNatProd) ^ n = ⟨0, 0, n⟩ := Nat.rec ⟨rfl, rfl, rfl⟩ fun _ h ↦
      ⟨by rw [pow_succ, h.1]; rfl, by rw [pow_succ, h.2.1]; rfl,
        by rw [pow_succ, h.2.2]; ext <;> simp [twistedNatProd_mul_eq]⟩
    rw [show m = (⟨1, 0, 0⟩ : TwistedNatProd) ^ m.x * ⟨0, 1, 0⟩ ^ m.y * ⟨0, 0, 1⟩ ^ m.k by
      rw [(hpow m.x).1, (hpow m.y).2.1, (hpow m.k).2.2]; ext <;> simp [twistedNatProd_mul_eq]]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hp _ ⟨0, 1, 1⟩ m.x (by decide))
      (hp _ ⟨1, 0, 1⟩ m.y (by decide))) (hp _ ⟨1, 1, 0⟩ m.k (by decide))
/-- The chosen Garside element of `twistedNatProdGarsideMonoid` is `⟨1, 1, 1⟩`. -/
@[simp] theorem twistedNatProdGarsideMonoid_delta :
    twistedNatProdGarsideMonoid.delta = ⟨1, 1, 1⟩ := by rfl
private noncomputable def twistedWeightHom :
    EnvelopingGroup TwistedNatProd →* Multiplicative ℤ := EnvelopingGroup.lift {
  toFun := fun m ↦ Multiplicative.ofAdd ((m.x + m.y + m.k : ℕ) : ℤ)
  map_mul' := fun m₁ m₂ ↦ Multiplicative.toAdd.injective <| by
    by_cases h : m₁.k % 2 = 0 <;> simp [twistedNatProd_mul_eq, h] <;> omega }
private theorem twistedWeightHom_of (m : TwistedNatProd) :
    Multiplicative.toAdd (twistedWeightHom (ofMonoidHom m)) = (m.x + m.y + m.k : ℤ) :=
  congrArg Multiplicative.toAdd (EnvelopingGroup.lift_of _ m)
private theorem twistedNatProd_inf_sup_simple {s : TwistedNatProd}
    (hs : IsProperSimple twistedNatProdGarsideMonoid s) :
    garsideInf twistedNatProdGarsideMonoid (ofMonoidHom s) = 0 ∧
      garsideSup twistedNatProdGarsideMonoid (ofMonoidHom s) = 1 :=
  have h := leftGreedyNormalForm_eq_of_isLeftGreedyNormalForm twistedNatProdGarsideMonoid
    ((isLeftGreedyNormalForm_iff twistedNatProdGarsideMonoid 0 [s] (ofMonoidHom s)).mpr
      ⟨(isLeftGreedyChain_singleton _ s).mpr hs, by simp⟩)
  ⟨by rw [garsideInf_def, h], by rw [garsideSup_def, garsideCanonLen_def, garsideInf_def, h]; rfl⟩
private theorem twistedNatProd_summit_a : let G := twistedNatProdGarsideMonoid
    let a : TwistedNatProd := ⟨1, 0, 0⟩
    IsProperSimple G a → summitInf G (ofMonoidHom a) = 0 ∧ summitSup G (ofMonoidHom a) = 1 := by
  intro G a ha
  have hW : ∀ {g}, IsConj (ofMonoidHom a) g → Multiplicative.toAdd (twistedWeightHom g) = 1 :=
    fun ⟨_, hc⟩ ↦ by
      have h := congrArg (Multiplicative.toAdd ∘ twistedWeightHom) hc.eq
      simp only [Function.comp_apply, map_mul, toAdd_mul, twistedWeightHom_of] at h
      dsimp only [a] at h; omega
  obtain ⟨hi, hs⟩ := twistedNatProd_inf_sup_simple ha
  refine ⟨le_antisymm (by_contra fun hlt ↦ ?_) (hi ▸ garsideInf_le_summitInf G (IsConj.refl _)),
    le_antisymm (hs ▸ summitSup_le_garsideSup G (IsConj.refl _)) (by_contra fun hlt ↦ ?_)⟩
  · obtain ⟨h, hch, _⟩ := exists_eq_summitInf G (ofMonoidHom a)
    obtain ⟨m, hm⟩ := (delta_zpow_groupLeftDvd_iff G 1 h).mpr (by omega)
    have hw := hW hch; rw [← hm, zpow_one, map_mul, toAdd_mul, twistedWeightHom_of,
      twistedWeightHom_of] at hw; dsimp only [G, twistedNatProdGarsideMonoid] at hw; omega
  · obtain ⟨h, hch, _⟩ := exists_eq_summitSup G (ofMonoidHom a)
    obtain ⟨m, hm⟩ := (groupLeftDvd_delta_zpow_iff G 0 h).mpr (by omega)
    have hw := congrArg (Multiplicative.toAdd ∘ twistedWeightHom) hm; simp only [toAdd_one,
      Function.comp_apply, map_mul, zpow_zero, map_one, toAdd_mul, hW hch,
      twistedWeightHom_of] at hw; omega
/-- Positive non-degenerate, non-abelian Garside witness on `TwistedNatProd = ℕ² ⋊_σ ℕ`. -/
theorem garside_positive_witness_twistedNatProd :
    let G := twistedNatProdGarsideMonoid
    let a : TwistedNatProd := ⟨1, 0, 0⟩; let b : TwistedNatProd := ⟨0, 1, 0⟩
    let t : TwistedNatProd := ⟨0, 0, 1⟩; let v : TwistedNatProd := ⟨1, 0, 1⟩ * ⟨0, 1, 0⟩
    Nontrivial TwistedNatProd ∧ IsGarsideMonoid TwistedNatProd ∧
      (t * a = b * t ∧ t * a ≠ a * t) ∧ (garsideConjEquiv G a = b ∧ b ≠ a) ∧
      (leftGreedyNormalForm G (ofMonoidHom v) = (0, [⟨1, 0, 1⟩, b]) ∧
        garsideInf G (ofMonoidHom v) < garsideInf G (cycling G (ofMonoidHom v))) ∧
      (ofMonoidHom a ∈ SuperSummitSet G (ofMonoidHom a) ∧
        ofMonoidHom b ∈ SuperSummitSet G (ofMonoidHom a) ∧ ofMonoidHom a ≠ ofMonoidHom b) ∧
      ∃ (e : Fin (Nat.card (leftDivisors G.delta)) ≃ leftDivisors G.delta)
        (nf : List (Fin (Nat.card (leftDivisors G.delta)) × Bool) →
          ℤ × List (Fin (Nat.card (leftDivisors G.delta)))),
        Computable nf ∧ ∃ ia ib it, (e ia).1 = a ∧ (e ib).1 = b ∧ (e it).1 = t ∧
          nf [(it, true), (ia, true)] = nf [(ib, true), (it, true)] ∧
          nf [(ia, true)] ≠ nf [(ib, true)] := by
  dsimp only; set G := twistedNatProdGarsideMonoid
  let a : TwistedNatProd := ⟨1, 0, 0⟩; let b : TwistedNatProd := ⟨0, 1, 0⟩
  let t : TwistedNatProd := ⟨0, 0, 1⟩; let s₁ : TwistedNatProd := ⟨1, 0, 1⟩
  have hΔ : G.delta = ⟨1, 1, 1⟩ := rfl
  have hnonab : t * a = b * t ∧ t * a ≠ a * t := ⟨by decide, by decide⟩
  have htau : garsideConjEquiv G a = b ∧ b ≠ a := have _ :=
    G.isGaussian.isCancelMul.toIsRightCancelMul; ⟨mul_right_cancel (b := G.delta)
      (by rw [← delta_mul_eq_garsideConjEquiv_mul_delta G a, hΔ]; decide), by decide⟩
  have hpr : ∀ m c : TwistedNatProd, m * c = ⟨1, 1, 1⟩ → m ≠ 1 → m ≠ ⟨1, 1, 1⟩ →
      IsProperSimple G m := fun _ c hm h1 hΔ' ↦ (isProperSimple_iff G _).mpr
    ⟨mem_leftDivisors_iff.mpr ⟨c, hΔ ▸ hm.symm⟩, h1, hΔ ▸ hΔ'⟩
  have ha := hpr a ⟨0, 1, 1⟩ (by decide) (by decide) (by decide)
  have hb := hpr b ⟨1, 0, 1⟩ (by decide) (by decide) (by decide)
  have hgcd : leftGcd a b = 1 := (leftDvd_one_iff (hasNoNontrivialUnit G) _).mp <|
    (twistedNatProd_leftDvd_iff _ _).mpr <| by
      have := (twistedNatProd_leftDvd_iff _ a).mp (leftDvd_leftGcd_left G a b)
      have := (twistedNatProd_leftDvd_iff _ b).mp (leftDvd_leftGcd_right G a b)
      simp only [a, b, twistedNatProd_one_eq] at *; omega
  have hnf_v : leftGreedyNormalForm G (ofMonoidHom (s₁ * b)) = (0, [s₁, b]) :=
    leftGreedyNormalForm_eq_of_isLeftGreedyNormalForm G <| (isLeftGreedyNormalForm_iff G 0
      [s₁, b] (ofMonoidHom (s₁ * b))).mpr ⟨(isLeftGreedyChain_cons_cons G s₁ b []).mpr ⟨hpr s₁
        ⟨1, 0, 0⟩ (by decide) (by decide) (by decide), by rw [rightComplement_eq_of_mul_eq G
          (hΔ ▸ by decide : s₁ * a = G.delta), hgcd], (isLeftGreedyChain_singleton G b).mpr hb⟩,
        by simp⟩
  have hcyc_v : garsideInf G (ofMonoidHom (s₁ * b)) <
      garsideInf G (cycling G (ofMonoidHom (s₁ * b))) := by
    rw [garsideInf_def, garsideInf_def, hnf_v, show cycling G (ofMonoidHom (s₁ * b)) =
        ofMonoidHom G.delta by
          rw [cycling_eq_conj_of_cons G hnf_v, garsideConjPow_zero, map_mul,
            ← show b * s₁ = G.delta from hΔ ▸ by decide, map_mul]; group,
      leftGreedyNormalForm_eq_of_isLeftGreedyNormalForm G ((isLeftGreedyNormalForm_iff G 1 []
        (ofMonoidHom G.delta)).mpr ⟨isLeftGreedyChain_nil G, by simp⟩)]; decide
  obtain ⟨hs_inf, hs_sup⟩ := twistedNatProd_summit_a ha
  have _ := G.finite_leftDivisors_delta.to_subtype
  let e := (Finite.equivFin (leftDivisors G.delta)).symm; let tbl := garsideSimpleTable G e
  let ia := e.symm ⟨a, ((isProperSimple_iff G a).mp ha).1⟩
  let ib := e.symm ⟨b, ((isProperSimple_iff G b).mp hb).1⟩
  let it := e.symm ⟨t, mem_leftDivisors_iff.mpr ⟨⟨1, 1, 0⟩, hΔ ▸ by decide⟩⟩
  have hval : ∀ {x} hx, (e (e.symm ⟨x, hx⟩)).1 = x := fun _ ↦ by rw [e.apply_symm_apply]
  have hia := twistedNatProd_inf_sup_simple ha; have hib := twistedNatProd_inf_sup_simple hb
  refine ⟨inferInstance, G.toIsGarsideMonoid, hnonab, htau, ⟨hnf_v, hcyc_v⟩,
    ⟨⟨IsConj.refl _, hia.1.trans hs_inf.symm, hia.2.trans hs_sup.symm⟩,
     ⟨isConj_iff.mpr ⟨ofMonoidHom t, by rw [← map_mul, hnonab.1, map_mul]; group; rfl⟩,
       hib.1.trans hs_inf.symm, hib.2.trans hs_sup.symm⟩,
      fun h ↦ htau.2 (envelopingGroup_ofMonoidHom_injective G h).symm⟩, e, synthNormalForm tbl,
    computable_synthNormalForm tbl, ia, ib, it, hval _, hval _, hval _,
    (evalFinWord_eq_iff_synthNormalForm_eq G e _ _).mp (by simp only [ia, ib, it,
      evalFinWord_cons, evalFinWord_nil, ↓reduceIte, mul_one, hval, ← map_mul, hnonab.1]),
    fun hne ↦ htau.2 (envelopingGroup_ofMonoidHom_injective G (by simpa only [ia, ib,
      evalFinWord_cons, evalFinWord_nil, ↓reduceIte, mul_one, hval] using
      (evalFinWord_eq_iff_synthNormalForm_eq G e [(ia, true)] [(ib, true)]).mpr hne)).symm⟩
/-- Negative sharpness witness: `Multiplicative ℤ` has nontrivial units. -/
theorem garside_negative_witness_mulInt : ¬ IsGarsideMonoid (Multiplicative ℤ) := fun hG ↦ by
  obtain ⟨G⟩ := nonempty_of_isGarsideMonoid hG
  have h1 := (leftDvd_one_iff (hasNoNontrivialUnit G) (Multiplicative.ofAdd (1 : ℤ))).mp
    ⟨Multiplicative.ofAdd (-1 : ℤ), Multiplicative.toAdd.injective (by simp)⟩
  simpa using congrArg Multiplicative.toAdd h1
end Witnesses
end Dynamics.SoficSturmianGarside
