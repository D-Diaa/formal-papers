module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2KacPeterson
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Lusztig's Free Algebra, Twisted Coproduct, and Symmetric Bilinear Form on $G_2$ Words

This module constructs the combinatorial foundation of the positive/negative half of Lusztig's
quantum group $U_v(\mathfrak{g}_2)$ over an arbitrary field $F$ with parameter $v \in F^\times$:

- Root datum for $G_2$: short simple root $0$ ($d_0 = 1$, $\alpha_0 = (2, -1)$) and long simple
  root $1$ ($d_1 = 3$, $\alpha_1 = (-3, 2)$), with symmetrized Cartan pairing
  $0 \cdot 0 = 2$, $0 \cdot 1 = -3$, $1 \cdot 1 = 6$, matching `g2WeightForm3`.
- Finite graded word type `G2Word ν` of multidegree `ν : ℕ × ℕ`.
- Lusztig's twisted coproduct `coprodCoeff`, proven multiplicative (`coprodCoeff_append`) and
  coassociative (`coprodCoeff_coassoc`), together with skew-derivations `leftRCoeff` and
  `rightRCoeff`.
- Lusztig's symmetric bilinear form `pairWord` on words, proven bialgebra-compatible
  (`pairWord_append_left`), symmetric (`pairWord_symm`), and right-derivation adjoint
  (`pairWord_append_singleton`).
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

/-! ### 1. $G_2$ Root Datum -/

/-- Explicit integer formula for `g2WeightForm3`. -/
lemma g2WeightForm3_eq (u v : ℤ × ℤ) :
    g2WeightForm3 u v = 2 * u.1 * v.1 + 3 * u.1 * v.2 + 3 * u.2 * v.1 + 6 * u.2 * v.2 := by
  have h : ((g2WeightForm3 u v : ℤ) : ℝ) =
      ((2 * u.1 * v.1 + 3 * u.1 * v.2 + 3 * u.2 * v.1 + 6 * u.2 * v.2 : ℤ) : ℝ) := by
    have h1 := g2WeightForm_eq_div_three u v
    rw [g2WeightForm_def] at h1
    push_cast
    linarith
  exact_mod_cast h

/-- Simple root degrees $d_0 = 1$ (short root $\alpha_0$) and $d_1 = 3$ (long root $\alpha_1$). -/
def g2Deg (i : Fin 2) : ℕ := if i = 0 then 1 else 3

@[simp] lemma g2Deg_zero : g2Deg 0 = 1 := rfl

@[simp] lemma g2Deg_one : g2Deg 1 = 3 := rfl

/-- Unit multidegree $e_i \in \mathbb{N}^2$ for $i \in \mathrm{Fin}\,2$. -/
def g2UnitDeg (i : Fin 2) : ℕ × ℕ := if i = 0 then (1, 0) else (0, 1)

@[simp] lemma g2UnitDeg_zero : g2UnitDeg 0 = (1, 0) := rfl

@[simp] lemma g2UnitDeg_one : g2UnitDeg 1 = (0, 1) := rfl

/-- Symmetrized Cartan pairing $i \cdot j$ for $G_2$: $0 \cdot 0 = 2$, $0 \cdot 1 = -3$,
$1 \cdot 1 = 6$. -/
def g2CartanDot (i j : Fin 2) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 2
  | 0, 1 => -3
  | 1, 0 => -3
  | _, _ => 6

@[simp] lemma g2CartanDot_00 : g2CartanDot 0 0 = 2 := rfl

@[simp] lemma g2CartanDot_01 : g2CartanDot 0 1 = -3 := rfl

@[simp] lemma g2CartanDot_10 : g2CartanDot 1 0 = -3 := rfl

@[simp] lemma g2CartanDot_11 : g2CartanDot 1 1 = 6 := rfl

lemma g2CartanDot_symm (i j : Fin 2) : g2CartanDot i j = g2CartanDot j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Symmetrized root pairing on multidegrees $\mathbb{N}^2$. -/
def g2RootDot (a b : ℕ × ℕ) : ℤ :=
  2 * (a.1 : ℤ) * (b.1 : ℤ) - 3 * (a.1 : ℤ) * (b.2 : ℤ) -
    3 * (a.2 : ℤ) * (b.1 : ℤ) + 6 * (a.2 : ℤ) * (b.2 : ℤ)

@[simp] lemma g2RootDot_zero_left (b : ℕ × ℕ) : g2RootDot (0, 0) b = 0 := by
  simp [g2RootDot]

@[simp] lemma g2RootDot_zero_right (a : ℕ × ℕ) : g2RootDot a (0, 0) = 0 := by
  simp [g2RootDot]

lemma g2RootDot_symm (a b : ℕ × ℕ) : g2RootDot a b = g2RootDot b a := by
  simp only [g2RootDot]; ring

lemma g2RootDot_add_left (a b c : ℕ × ℕ) :
    g2RootDot (a + b) c = g2RootDot a c + g2RootDot b c := by
  simp only [g2RootDot, Prod.fst_add, Prod.snd_add, Nat.cast_add]; ring

lemma g2RootDot_add_right (a b c : ℕ × ℕ) :
    g2RootDot a (b + c) = g2RootDot a b + g2RootDot a c := by
  simp only [g2RootDot, Prod.fst_add, Prod.snd_add, Nat.cast_add]; ring

@[simp] lemma g2RootDot_unitDeg (i j : Fin 2) :
    g2RootDot (g2UnitDeg i) (g2UnitDeg j) = g2CartanDot i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Simple roots in fundamental weight coordinates $(\omega_1, \omega_2)$:
$\alpha_0 = (2, -1)$ and $\alpha_1 = (-3, 2)$. -/
def g2SimpleRoot (i : Fin 2) : ℤ × ℤ := if i = 0 then (2, -1) else (-3, 2)

@[simp] lemma g2SimpleRoot_zero : g2SimpleRoot 0 = (2, -1) := rfl

@[simp] lemma g2SimpleRoot_one : g2SimpleRoot 1 = (-3, 2) := rfl

/-- Embed a multidegree $\nu \in \mathbb{N}^2$ into the weight lattice as
$\nu_1 \alpha_0 + \nu_2 \alpha_1$. -/
def g2RootVec (ν : ℕ × ℕ) : ℤ × ℤ :=
  (2 * (ν.1 : ℤ) - 3 * (ν.2 : ℤ), -(ν.1 : ℤ) + 2 * (ν.2 : ℤ))

lemma g2RootVec_def (ν : ℕ × ℕ) :
    g2RootVec ν = (2 * (ν.1 : ℤ) - 3 * (ν.2 : ℤ), -(ν.1 : ℤ) + 2 * (ν.2 : ℤ)) := rfl

@[simp] lemma g2RootVec_zero : g2RootVec (0, 0) = (0, 0) := by
  simp [g2RootVec]

@[simp] lemma g2RootVec_unitDeg (i : Fin 2) : g2RootVec (g2UnitDeg i) = g2SimpleRoot i := by
  fin_cases i <;> decide

lemma g2RootVec_add (a b : ℕ × ℕ) : g2RootVec (a + b) = g2RootVec a + g2RootVec b := by
  ext <;> simp [g2RootVec] <;> ring

lemma g2WeightForm3_rootVec (a b : ℕ × ℕ) :
    g2WeightForm3 (g2RootVec a) (g2RootVec b) = g2RootDot a b := by
  simp only [g2WeightForm3_eq, g2RootVec, g2RootDot]; ring

lemma g2WeightForm3_simpleRoot (μ : ℤ × ℤ) (i : Fin 2) :
    g2WeightForm3 μ (g2SimpleRoot i) = if i = 0 then μ.1 else 3 * μ.2 := by
  fin_cases i <;> simp [g2WeightForm3_eq, g2SimpleRoot] <;> ring

lemma g2WeightForm3_simpleRoot_left (i : Fin 2) (μ : ℤ × ℤ) :
    g2WeightForm3 (g2SimpleRoot i) μ = if i = 0 then μ.1 else 3 * μ.2 := by
  fin_cases i <;> simp [g2WeightForm3_eq, g2SimpleRoot] <;> ring

/-- Whether multidegree `ν` contains at least one occurrence of letter `i`. -/
def g2HasLetter (i : Fin 2) (ν : ℕ × ℕ) : Bool :=
  if i = 0 then decide (0 < ν.1) else decide (0 < ν.2)

/-- Decrement the `i`-th entry of multidegree `ν`. -/
def g2PredDeg (i : Fin 2) (ν : ℕ × ℕ) : ℕ × ℕ :=
  if i = 0 then (ν.1 - 1, ν.2) else (ν.1, ν.2 - 1)

@[simp] lemma g2HasLetter_add (i : Fin 2) (μ : ℕ × ℕ) :
    g2HasLetter i (g2UnitDeg i + μ) = true := by
  fin_cases i <;> simp [g2HasLetter, g2UnitDeg]

@[simp] lemma g2PredDeg_add (i : Fin 2) (μ : ℕ × ℕ) :
    g2PredDeg i (g2UnitDeg i + μ) = μ := by
  fin_cases i <;> ext <;> simp [g2PredDeg, g2UnitDeg]

lemma g2UnitDeg_add_predDeg {i : Fin 2} {ν : ℕ × ℕ} (h : g2HasLetter i ν = true) :
    g2UnitDeg i + g2PredDeg i ν = ν := by
  fin_cases i <;> ext <;> simp [g2HasLetter, g2PredDeg, g2UnitDeg] at h ⊢ <;> omega

lemma g2HasLetter_of_eq_add {i : Fin 2} {ν μ : ℕ × ℕ} (h : g2UnitDeg i + μ = ν) :
    g2HasLetter i ν = true := by
  subst h; exact g2HasLetter_add i μ

lemma g2PredDeg_eq_of_add {i : Fin 2} {ν μ : ℕ × ℕ} (h : g2UnitDeg i + μ = ν) :
    g2PredDeg i ν = μ := by
  subst h; exact g2PredDeg_add i μ

lemma g2HasLetter_predDeg_add_unit {i j : Fin 2} {ν : ℕ × ℕ}
    (h1 : g2HasLetter i (g2UnitDeg j + ν) = true) :
    g2HasLetter j (g2PredDeg i (g2UnitDeg j + ν)) = g2HasLetter i ν := by
  fin_cases i <;> fin_cases j <;> simp [g2HasLetter, g2PredDeg, g2UnitDeg] at h1 ⊢ <;> omega

lemma g2PredDeg_predDeg_add_unit {i j : Fin 2} {ν : ℕ × ℕ} (h2 : g2HasLetter i ν = true) :
    g2PredDeg j (g2PredDeg i (g2UnitDeg j + ν)) = g2PredDeg i ν := by
  fin_cases i <;> fin_cases j <;> simp [g2HasLetter, g2PredDeg, g2UnitDeg] at h2 ⊢

lemma g2HasLetter_of_add_unit_false {i j : Fin 2} {ν : ℕ × ℕ}
    (h1 : g2HasLetter i (g2UnitDeg j + ν) = false) :
    g2HasLetter i ν = false := by
  fin_cases i <;> fin_cases j <;> simp [g2HasLetter, g2UnitDeg] at h1 ⊢ <;> omega

/-! ### 2. Words of Fixed Multidegree -/

/-- Multidegree `(count 0, count 1)` of a word in `List (Fin 2)`. -/
def wordDeg (w : List (Fin 2)) : ℕ × ℕ := (w.count 0, w.count 1)

@[simp] lemma wordDeg_nil : wordDeg [] = (0, 0) := rfl

lemma wordDeg_singleton (i : Fin 2) : wordDeg [i] = g2UnitDeg i := by
  fin_cases i <;> decide

@[simp] lemma wordDeg_cons (i : Fin 2) (w : List (Fin 2)) :
    wordDeg (i :: w) = g2UnitDeg i + wordDeg w := by
  fin_cases i <;> ext <;> simp [wordDeg, g2UnitDeg] <;> omega

@[simp] lemma wordDeg_append (w₁ w₂ : List (Fin 2)) :
    wordDeg (w₁ ++ w₂) = wordDeg w₁ + wordDeg w₂ := by
  ext <;> simp [wordDeg, List.count_append]

lemma wordDeg_length (w : List (Fin 2)) : w.length = (wordDeg w).1 + (wordDeg w).2 := by
  induction w with
  | nil => rfl
  | cons i _ ih =>
    fin_cases i <;> simp [wordDeg, ih] <;> omega

lemma eq_nil_of_wordDeg_zero {w : List (Fin 2)} (h : wordDeg w = (0, 0)) : w = [] := by
  have hl := wordDeg_length w
  rw [h] at hl
  exact List.eq_nil_of_length_eq_zero hl

/-- The finite type of words in `{0, 1}` of multidegree `ν : ℕ × ℕ`. -/
abbrev G2Word (ν : ℕ × ℕ) : Type := { w : List (Fin 2) // wordDeg w = ν }

/-- Equivalence between `G2Word ν` and length-`(ν.1 + ν.2)` functions `Fin (ν.1 + ν.2) → Fin 2`
of multidegree `ν`, providing `Fintype (G2Word ν)`. -/
def g2WordEquiv (ν : ℕ × ℕ) :
    G2Word ν ≃ { f : Fin (ν.1 + ν.2) → Fin 2 // wordDeg (List.ofFn f) = ν } where
  toFun w := ⟨fun k ↦ w.1.get (k.cast (wordDeg_length w.1 |>.trans (by rw [w.2])).symm), by
    have hlen : w.1.length = ν.1 + ν.2 := (wordDeg_length w.1).trans (by rw [w.2])
    have hof : List.ofFn (fun k : Fin (ν.1 + ν.2) ↦ w.1.get (k.cast hlen.symm)) = w.1 := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i _ _; simp
    rw [hof, w.2]⟩
  invFun f := ⟨List.ofFn f.1, f.2⟩
  left_inv w := by
    apply Subtype.ext
    have hlen : w.1.length = ν.1 + ν.2 := (wordDeg_length w.1).trans (by rw [w.2])
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ _; simp
  right_inv f := by
    apply Subtype.ext; funext k; simp

instance instG2U9 (ν : ℕ × ℕ) : Fintype (G2Word ν) :=
  Fintype.ofEquiv _ (g2WordEquiv ν).symm

/-- The empty word in `G2Word (0, 0)`. -/
def G2Word.nil : G2Word (0, 0) := ⟨[], rfl⟩

/-- Singleton word `[i]` in `G2Word (g2UnitDeg i)`. -/
def G2Word.single (i : Fin 2) : G2Word (g2UnitDeg i) := ⟨[i], wordDeg_singleton i⟩

/-- Concatenation of words. -/
def G2Word.append {ν₁ ν₂ : ℕ × ℕ} (w₁ : G2Word ν₁) (w₂ : G2Word ν₂) : G2Word (ν₁ + ν₂) :=
  ⟨w₁.1 ++ w₂.1, by rw [wordDeg_append, w₁.2, w₂.2]⟩

@[simp] lemma G2Word.nil_val : G2Word.nil.1 = [] := rfl

@[simp] lemma G2Word.single_val (i : Fin 2) : (G2Word.single i).1 = [i] := rfl

@[simp] lemma G2Word.append_val {ν₁ ν₂ : ℕ × ℕ} (w₁ : G2Word ν₁) (w₂ : G2Word ν₂) :
    (w₁.append w₂).1 = w₁.1 ++ w₂.1 := rfl

instance instG2U10 : Unique (G2Word (0, 0)) where
  default := G2Word.nil
  uniq w := Subtype.ext (eq_nil_of_wordDeg_zero w.2)

lemma g2Word_eq_single {i : Fin 2} (u : G2Word (g2UnitDeg i)) : u = G2Word.single i := by
  have hlen : u.1.length = 1 := by
    have h := wordDeg_length u.1
    rw [u.2] at h; fin_cases i <;> simpa [g2UnitDeg] using h
  cases hu : u.1 with
  | nil => simp [hu] at hlen
  | cons j r =>
    have hr : r = [] := List.eq_nil_of_length_eq_zero (by simpa [hu] using hlen)
    subst hr
    have hdeg := u.2; rw [hu, wordDeg_singleton] at hdeg
    have hji : j = i := by fin_cases i <;> fin_cases j <;> simp [g2UnitDeg] at hdeg ⊢
    exact Subtype.ext (by rw [hu, hji]; rfl)

/-- Summing a head-matching function over `G2Word ν` reduces to a sum over
`G2Word (g2PredDeg i ν)` when `g2HasLetter i ν = true`, and vanishes otherwise. -/
lemma sum_match_cons_g2Word {α : Type*} [AddCommMonoid α] (i : Fin 2) (ν : ℕ × ℕ)
    (g : List (Fin 2) → α) :
    (∑ u : G2Word ν, match u.1 with
      | j :: u' => if j = i then g u' else 0
      | [] => 0) =
    if g2HasLetter i ν then ∑ u' : G2Word (g2PredDeg i ν), g u'.1 else 0 := by
  by_cases hν : g2HasLetter i ν = true
  · simp only [hν, ↓reduceIte]
    have hμ : g2UnitDeg i + g2PredDeg i ν = ν := g2UnitDeg_add_predDeg hν
    let emb : G2Word (g2PredDeg i ν) → G2Word ν :=
      fun u' ↦ ⟨i :: u'.1, by rw [wordDeg_cons, u'.2, hμ]⟩
    have hemb_inj : Function.Injective emb := fun _ _ hxy ↦
      Subtype.ext (List.cons.inj (congrArg Subtype.val hxy)).2
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
      refine Finset.sum_congr rfl fun u' _ ↦ by simp [emb]
    · intro u _ hu
      cases h : u.1 with
      | nil => rfl
      | cons j u' =>
        by_cases hji : j = i
        · subst hji
          have hdu : wordDeg u' = g2PredDeg j ν := by
            have h1 := u.2; rw [h, wordDeg_cons] at h1
            exact add_left_cancel (h1.trans hμ.symm)
          exact (hu (Finset.mem_image.mpr ⟨⟨u', hdu⟩, Finset.mem_univ _,
            Subtype.ext h.symm⟩)).elim
        · simp [hji]
  · have hνf : g2HasLetter i ν = false := Bool.eq_false_iff.mpr hν
    simp only [hνf, Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    cases h : u.1 with
    | nil => rfl
    | cons j u' =>
      by_cases hji : j = i
      · subst hji
        have h1 := u.2; rw [h, wordDeg_cons] at h1
        exact (hν (g2HasLetter_of_eq_add h1)).elim
      · simp [hji]

/-! ### 3. Lusztig's Twisted Coproduct and Skew-Derivations -/

section FieldSetup

variable {F : Type*} [Field F]

/-- Scalar denominator $v^{d_i} - v^{-d_i}$ for $i \in \mathrm{Fin}\,2$. -/
def g2Denom (v : Fˣ) (i : Fin 2) : F :=
  (v : F) ^ (g2Deg i : ℤ) - (v : F) ^ (-(g2Deg i : ℤ))

/-- Hypothesis that $v^{d_i} - v^{-d_i} \neq 0$ for $i = 0, 1$. -/
structure ValidParam (v : Fˣ) : Prop where
  denom_ne_zero : ∀ i : Fin 2, g2Denom v i ≠ 0

/-- Coefficient of $u_1 \otimes u_2$ in Lusztig's twisted coproduct $r(w)$, defined by structural
recursion on `w` using the twisted multiplication
$(a \otimes b) \cdot_v (c \otimes d) = v^{-|b| \cdot |c|} (ac \otimes bd)$. -/
def coprodCoeff (v : Fˣ) : List (Fin 2) → List (Fin 2) → List (Fin 2) → F
  | [], [], [] => 1
  | [], _, _ => 0
  | i :: w, u₁, u₂ =>
      (match u₁ with
        | j :: u₁' => if j = i then coprodCoeff v w u₁' u₂ else 0
        | [] => 0) +
      (match u₂ with
        | j :: u₂' => if j = i then
            (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg u₁)) * coprodCoeff v w u₁ u₂'
          else 0
        | [] => 0)

lemma coprodCoeff_nil_eq (v : Fˣ) (u₁ u₂ : List (Fin 2)) :
    coprodCoeff v [] u₁ u₂ = if u₁ = [] ∧ u₂ = [] then 1 else 0 := by
  cases u₁ <;> cases u₂ <;> simp [coprodCoeff]

lemma coprodCoeff_cons (v : Fˣ) (i : Fin 2) (w u₁ u₂ : List (Fin 2)) :
    coprodCoeff v (i :: w) u₁ u₂ =
      (match u₁ with
        | j :: u₁' => if j = i then coprodCoeff v w u₁' u₂ else 0
        | [] => 0) +
      (match u₂ with
        | j :: u₂' => if j = i then
            (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg u₁)) * coprodCoeff v w u₁ u₂'
          else 0
        | [] => 0) := rfl

lemma coprodCoeff_deg_eq {v : Fˣ} {w u₁ u₂ : List (Fin 2)}
    (h : coprodCoeff v w u₁ u₂ ≠ 0) : wordDeg u₁ + wordDeg u₂ = wordDeg w := by
  induction w generalizing u₁ u₂ with
  | nil =>
    rw [coprodCoeff_nil_eq] at h
    split_ifs at h with h0
    · rw [h0.1, h0.2]; simp
    · exact (h rfl).elim
  | cons i w ih =>
    unfold coprodCoeff at h
    by_cases h1 : (match u₁ with
        | j :: u₁' => if j = i then coprodCoeff v w u₁' u₂ else 0
        | [] => 0) ≠ 0
    · cases u₁ with
      | nil => exact (h1 rfl).elim
      | cons j u₁' =>
        simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at h1
        rcases h1 with ⟨rfl, hc⟩
        have hdeg := ih hc
        rw [wordDeg_cons, wordDeg_cons, add_assoc, hdeg]
    · push Not at h1
      rw [h1, zero_add] at h
      cases u₂ with
      | nil => exact (h rfl).elim
      | cons j u₂' =>
        simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at h
        rcases h with ⟨rfl, hc⟩
        have hc' : coprodCoeff v w u₁ u₂' ≠ 0 := right_ne_zero_of_mul hc
        have hdeg := ih hc'
        rw [wordDeg_cons, wordDeg_cons, ← hdeg]
        abel

lemma coprodCoeff_eq_zero_of_deg_ne (v : Fˣ) {w u₁ u₂ : List (Fin 2)}
    (h : wordDeg u₁ + wordDeg u₂ ≠ wordDeg w) : coprodCoeff v w u₁ u₂ = 0 := by
  by_contra hne
  exact h (coprodCoeff_deg_eq hne)

@[simp] lemma coprodCoeff_nil_right (v : Fˣ) (w u : List (Fin 2)) :
    coprodCoeff v w u [] = if u = w then 1 else 0 := by
  induction w generalizing u with
  | nil => cases u <;> simp [coprodCoeff]
  | cons i w ih =>
    cases u with
    | nil => simp [coprodCoeff]
    | cons j u' =>
      simp only [coprodCoeff, add_zero]
      by_cases hji : j = i
      · subst hji; simp [ih]
      · simp [hji]

@[simp] lemma coprodCoeff_nil_left (v : Fˣ) (w u : List (Fin 2)) :
    coprodCoeff v w [] u = if u = w then 1 else 0 := by
  induction w generalizing u with
  | nil => cases u <;> simp [coprodCoeff]
  | cons i w ih =>
    cases u with
    | nil => simp [coprodCoeff]
    | cons j u' =>
      simp only [coprodCoeff, zero_add, wordDeg_nil, g2RootDot_zero_right, neg_zero, zpow_zero,
        one_mul]
      by_cases hji : j = i
      · subst hji; simp [ih]
      · simp [hji]

/-- Multiplicativity of `coprodCoeff` (twisted bialgebra homomorphism property):
$r(w_1 w_2) = r(w_1) \cdot_v r(w_2)$. -/
theorem coprodCoeff_append (v : Fˣ) (w₁ w₂ u₁ u₂ : List (Fin 2)) :
    coprodCoeff v (w₁ ++ w₂) u₁ u₂ =
      ∑ k₁ : Fin (u₁.length + 1), ∑ k₂ : Fin (u₂.length + 1),
        (v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (u₂.take k₂.1))) *
          coprodCoeff v w₁ (u₁.take k₁.1) (u₂.take k₂.1) *
          coprodCoeff v w₂ (u₁.drop k₁.1) (u₂.drop k₂.1) := by
  induction w₁ generalizing u₁ u₂ with
  | nil =>
    rw [List.nil_append]
    rw [Finset.sum_eq_single (0 : Fin (u₁.length + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (u₂.length + 1))]
      · simp
      · intro k₂ _ hk₂
        have hne : u₂.take k₂.1 ≠ [] := by
          intro h
          have hl : (u₂.take k₂.1).length = 0 := by rw [h]; rfl
          rw [List.length_take] at hl
          have hlt := k₂.isLt
          have hk0 : k₂.1 = 0 := by omega
          exact hk₂ (Fin.ext hk0)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k₁ _ hk₁
      refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
      have hne : u₁.take k₁.1 ≠ [] := by
        intro h
        have hl : (u₁.take k₁.1).length = 0 := by rw [h]; rfl
        rw [List.length_take] at hl
        have hlt := k₁.isLt
        have hk0 : k₁.1 = 0 := by omega
        exact hk₁ (Fin.ext hk0)
      simp [coprodCoeff_nil_eq, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | cons i w₁ ih =>
    have hR :
        (∑ k₁ : Fin (u₁.length + 1), ∑ k₂ : Fin (u₂.length + 1),
          (v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (u₂.take k₂.1))) *
            coprodCoeff v (i :: w₁) (u₁.take k₁.1) (u₂.take k₂.1) *
            coprodCoeff v w₂ (u₁.drop k₁.1) (u₂.drop k₂.1)) =
        (match u₁ with
          | j :: u₁' => if j = i then
              ∑ k₁ : Fin (u₁'.length + 1), ∑ k₂ : Fin (u₂.length + 1),
                (v : F) ^ (-g2RootDot (wordDeg (u₁'.drop k₁.1)) (wordDeg (u₂.take k₂.1))) *
                  coprodCoeff v w₁ (u₁'.take k₁.1) (u₂.take k₂.1) *
                  coprodCoeff v w₂ (u₁'.drop k₁.1) (u₂.drop k₂.1)
            else 0
          | [] => 0) +
        (match u₂ with
          | j :: u₂' => if j = i then
              (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg u₁)) *
                ∑ k₁ : Fin (u₁.length + 1), ∑ k₂ : Fin (u₂'.length + 1),
                  (v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (u₂'.take k₂.1))) *
                    coprodCoeff v w₁ (u₁.take k₁.1) (u₂'.take k₂.1) *
                    coprodCoeff v w₂ (u₁.drop k₁.1) (u₂'.drop k₂.1)
            else 0
          | [] => 0) := by
      have hsplit (k₁ : Fin (u₁.length + 1)) (k₂ : Fin (u₂.length + 1)) :
          (v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (u₂.take k₂.1))) *
            coprodCoeff v (i :: w₁) (u₁.take k₁.1) (u₂.take k₂.1) *
            coprodCoeff v w₂ (u₁.drop k₁.1) (u₂.drop k₂.1) =
          (v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (u₂.take k₂.1))) *
            (match u₁.take k₁.1 with
              | j :: a' => if j = i then coprodCoeff v w₁ a' (u₂.take k₂.1) else 0
              | [] => 0) * coprodCoeff v w₂ (u₁.drop k₁.1) (u₂.drop k₂.1) +
          (v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (u₂.take k₂.1))) *
            (match u₂.take k₂.1 with
              | j :: b' => if j = i then
                  (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg (u₁.take k₁.1))) *
                    coprodCoeff v w₁ (u₁.take k₁.1) b'
                else 0
              | [] => 0) * coprodCoeff v w₂ (u₁.drop k₁.1) (u₂.drop k₂.1) := by
        simp only [coprodCoeff]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · cases u₁ with
        | nil => simp
        | cons j u₁' =>
          rw [Fin.sum_univ_succ]
          simp only [List.length_cons, Fin.val_zero, List.take_zero, mul_zero, zero_mul,
            Finset.sum_const_zero, zero_add, Fin.val_succ, List.take_succ_cons, List.drop_succ_cons]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
      · cases u₂ with
        | nil => simp
        | cons j u₂' =>
          have hinner (k₁ : Fin (u₁.length + 1)) :
              (∑ k₂ : Fin ((j :: u₂').length + 1),
                (v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg ((j :: u₂').take k₂.1))) *
                  (match (j :: u₂').take k₂.1 with
                    | m :: b' => if m = i then
                        (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg (u₁.take k₁.1))) *
                          coprodCoeff v w₁ (u₁.take k₁.1) b'
                      else 0
                    | [] => 0) * coprodCoeff v w₂ (u₁.drop k₁.1) ((j :: u₂').drop k₂.1)) =
              ∑ k₂ : Fin (u₂'.length + 1),
                (v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (j :: u₂'.take k₂.1))) *
                  (if j = i then
                      (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg (u₁.take k₁.1))) *
                        coprodCoeff v w₁ (u₁.take k₁.1) (u₂'.take k₂.1)
                    else 0) * coprodCoeff v w₂ (u₁.drop k₁.1) (u₂'.drop k₂.1) := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, List.take_zero, mul_zero, zero_mul, zero_add, Fin.val_succ,
              List.take_succ_cons, List.drop_succ_cons]
            rfl
          simp_rw [hinner]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
            have hdeg_u1 : wordDeg (u₁.take k₁.1) + wordDeg (u₁.drop k₁.1) = wordDeg u₁ := by
              rw [← wordDeg_append, List.take_append_drop]
            have hexp :
                -g2RootDot (wordDeg (u₁.drop k₁.1)) (g2UnitDeg j + wordDeg (u₂'.take k₂.1)) +
                  -g2RootDot (g2UnitDeg j) (wordDeg (u₁.take k₁.1)) =
                -g2RootDot (g2UnitDeg j) (wordDeg u₁) +
                  -g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (u₂'.take k₂.1)) := by
              rw [← hdeg_u1, g2RootDot_add_right, g2RootDot_add_right,
                g2RootDot_symm (wordDeg (u₁.drop k₁.1)) (g2UnitDeg j)]
              ring
            rw [wordDeg_cons]
            calc (v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1))
                    (g2UnitDeg j + wordDeg (u₂'.take k₂.1))) *
                  ((v : F) ^ (-g2RootDot (g2UnitDeg j) (wordDeg (u₁.take k₁.1))) *
                    coprodCoeff v w₁ (u₁.take k₁.1) (u₂'.take k₂.1)) *
                  coprodCoeff v w₂ (u₁.drop k₁.1) (u₂'.drop k₂.1)
                = ((v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1))
                    (g2UnitDeg j + wordDeg (u₂'.take k₂.1))) *
                  (v : F) ^ (-g2RootDot (g2UnitDeg j) (wordDeg (u₁.take k₁.1)))) *
                  coprodCoeff v w₁ (u₁.take k₁.1) (u₂'.take k₂.1) *
                  coprodCoeff v w₂ (u₁.drop k₁.1) (u₂'.drop k₂.1) := by ring
              _ = (v : F) ^ (-g2RootDot (g2UnitDeg j) (wordDeg u₁) +
                    -g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (u₂'.take k₂.1))) *
                  coprodCoeff v w₁ (u₁.take k₁.1) (u₂'.take k₂.1) *
                  coprodCoeff v w₂ (u₁.drop k₁.1) (u₂'.drop k₂.1) := by
                  rw [← zpow_add₀ v.ne_zero, hexp]
              _ = (v : F) ^ (-g2RootDot (g2UnitDeg j) (wordDeg u₁)) *
                  ((v : F) ^ (-g2RootDot (wordDeg (u₁.drop k₁.1)) (wordDeg (u₂'.take k₂.1))) *
                    coprodCoeff v w₁ (u₁.take k₁.1) (u₂'.take k₂.1) *
                    coprodCoeff v w₂ (u₁.drop k₁.1) (u₂'.drop k₂.1)) := by
                  rw [zpow_add₀ v.ne_zero]; ring
          · simp [hji]
    rw [List.cons_append, hR]
    conv_lhs => unfold coprodCoeff
    congr 1
    · cases u₁ with
      | nil => rfl
      | cons j u₁' =>
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]; exact ih u₁' u₂
        · simp [hji]
    · cases u₂ with
      | nil => rfl
      | cons j u₂' =>
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]; congr 1; exact ih u₁ u₂'
        · simp [hji]

/-- Coassociativity of `coprodCoeff` on graded word types. -/
theorem coprodCoeff_coassoc (v : Fˣ) (ν₁ ν₂ ν₃ : ℕ × ℕ)
    (w : List (Fin 2)) (a : G2Word ν₁) (b : G2Word ν₂) (c : G2Word ν₃) :
    (∑ u : G2Word (ν₁ + ν₂), coprodCoeff v w u.1 c.1 * coprodCoeff v u.1 a.1 b.1) =
      ∑ u : G2Word (ν₂ + ν₃), coprodCoeff v w a.1 u.1 * coprodCoeff v u.1 b.1 c.1 := by
  induction w generalizing ν₁ ν₂ ν₃ a b c with
  | nil =>
    have hL : (∑ u : G2Word (ν₁ + ν₂), coprodCoeff v [] u.1 c.1 * coprodCoeff v u.1 a.1 b.1) =
        if a.1 = [] ∧ b.1 = [] ∧ c.1 = [] then 1 else 0 := by
      have hterm (u : G2Word (ν₁ + ν₂)) :
          coprodCoeff v [] u.1 c.1 * coprodCoeff v u.1 a.1 b.1 =
            if u.1 = [] ∧ c.1 = [] ∧ a.1 = [] ∧ b.1 = [] then 1 else 0 := by
        rw [coprodCoeff_nil_eq]
        split_ifs with h1 h2 h3
        · rcases h1 with ⟨hu, _⟩; rw [hu, coprodCoeff_nil_eq]; simp [h2.2.2]
        · rcases h1 with ⟨hu, hc⟩; rw [hu, coprodCoeff_nil_eq]
          split_ifs with hab
          · exact (h2 ⟨hu, hc, hab.1, hab.2⟩).elim
          · simp
        · exact (h1 ⟨h3.1, h3.2.1⟩).elim
        · simp
      simp_rw [hterm]
      by_cases h0 : a.1 = [] ∧ b.1 = [] ∧ c.1 = []
      · rcases h0 with ⟨ha, hb, hc⟩
        have hν1 : ν₁ = (0, 0) := by rw [← a.2, ha]; rfl
        have hν2 : ν₂ = (0, 0) := by rw [← b.2, hb]; rfl
        have hdeg : wordDeg [] = ν₁ + ν₂ := by rw [hν1, hν2]; rfl
        simp only [ha, hb, hc, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨[], hdeg⟩]
        · simp
        · intro u _ hu
          exact ite_eq_right_iff.mpr fun h ↦ (hu (Subtype.ext h.1)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)]
        exact Finset.sum_eq_zero fun u _ ↦
          ite_eq_right_iff.mpr fun h ↦ (h0 ⟨h.2.2.1, h.2.2.2, h.2.1⟩).elim
    have hR : (∑ u : G2Word (ν₂ + ν₃), coprodCoeff v [] a.1 u.1 * coprodCoeff v u.1 b.1 c.1) =
        if a.1 = [] ∧ b.1 = [] ∧ c.1 = [] then 1 else 0 := by
      have hterm (u : G2Word (ν₂ + ν₃)) :
          coprodCoeff v [] a.1 u.1 * coprodCoeff v u.1 b.1 c.1 =
            if u.1 = [] ∧ a.1 = [] ∧ b.1 = [] ∧ c.1 = [] then 1 else 0 := by
        rw [coprodCoeff_nil_eq]
        split_ifs with h1 h2 h3
        · rcases h1 with ⟨_, hu⟩; rw [hu, coprodCoeff_nil_eq]; simp [h2.2.2]
        · rcases h1 with ⟨ha, hu⟩; rw [hu, coprodCoeff_nil_eq]
          split_ifs with hbc
          · exact (h2 ⟨hu, ha, hbc.1, hbc.2⟩).elim
          · simp
        · exact (h1 ⟨h3.2.1, h3.1⟩).elim
        · simp
      simp_rw [hterm]
      by_cases h0 : a.1 = [] ∧ b.1 = [] ∧ c.1 = []
      · rcases h0 with ⟨ha, hb, hc⟩
        have hν2 : ν₂ = (0, 0) := by rw [← b.2, hb]; rfl
        have hν3 : ν₃ = (0, 0) := by rw [← c.2, hc]; rfl
        have hdeg : wordDeg [] = ν₂ + ν₃ := by rw [hν2, hν3]; rfl
        simp only [ha, hb, hc, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨[], hdeg⟩]
        · simp
        · intro u _ hu
          exact ite_eq_right_iff.mpr fun h ↦ (hu (Subtype.ext h.1)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)]
        exact Finset.sum_eq_zero fun u _ ↦
          ite_eq_right_iff.mpr fun h ↦ (h0 ⟨h.2.1, h.2.2.1, h.2.2.2⟩).elim
    rw [hL, hR]
  | cons i w ih =>
    have hL :
        (∑ u : G2Word (ν₁ + ν₂), coprodCoeff v (i :: w) u.1 c.1 * coprodCoeff v u.1 a.1 b.1) =
        (match a.1 with
          | j :: a' => if j = i then
              ∑ u' : G2Word (wordDeg a' + ν₂),
                coprodCoeff v w u'.1 c.1 * coprodCoeff v u'.1 a' b.1
            else 0
          | [] => 0) +
        (match b.1 with
          | j :: b' => if j = i then
              (v : F) ^ (-g2RootDot (g2UnitDeg i) ν₁) *
                ∑ u' : G2Word (ν₁ + wordDeg b'),
                  coprodCoeff v w u'.1 c.1 * coprodCoeff v u'.1 a.1 b'
            else 0
          | [] => 0) +
        (match c.1 with
          | j :: c' => if j = i then
              (v : F) ^ (-g2RootDot (g2UnitDeg i) (ν₁ + ν₂)) *
                ∑ u : G2Word (ν₁ + ν₂),
                  coprodCoeff v w u.1 c' * coprodCoeff v u.1 a.1 b.1
            else 0
          | [] => 0) := by
      have h1 (u : G2Word (ν₁ + ν₂)) :
          coprodCoeff v (i :: w) u.1 c.1 * coprodCoeff v u.1 a.1 b.1 =
          (match u.1 with
            | j :: u' => if j = i then coprodCoeff v w u' c.1 * coprodCoeff v (i :: u') a.1 b.1
              else 0
            | [] => 0) +
          (match c.1 with
            | j :: c' => if j = i then
                (v : F) ^ (-g2RootDot (g2UnitDeg i) (ν₁ + ν₂)) *
                  (coprodCoeff v w u.1 c' * coprodCoeff v u.1 a.1 b.1)
              else 0
            | [] => 0) := by
        rw [coprodCoeff_cons, add_mul, u.2]
        congr 1
        · cases u.1 with
          | nil => simp
          | cons j u' =>
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte]
            · simp [hji]
        · cases c.1 with
          | nil => simp
          | cons j c' =>
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte]; ring
            · simp [hji]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · rw [sum_match_cons_g2Word]
        have hstep (u' : List (Fin 2)) :
            coprodCoeff v w u' c.1 * coprodCoeff v (i :: u') a.1 b.1 =
            (match a.1 with
              | j :: a' => if j = i then coprodCoeff v w u' c.1 * coprodCoeff v u' a' b.1 else 0
              | [] => 0) +
            (match b.1 with
              | j :: b' => if j = i then
                  (v : F) ^ (-g2RootDot (g2UnitDeg i) ν₁) *
                    (coprodCoeff v w u' c.1 * coprodCoeff v u' a.1 b')
                else 0
              | [] => 0) := by
          rw [coprodCoeff_cons, mul_add, a.2]
          congr 1
          · cases a.1 with
            | nil => simp
            | cons j a' => by_cases hji : j = i <;> simp [hji]
          · cases b.1 with
            | nil => simp
            | cons j b' =>
              by_cases hji : j = i
              · subst hji; simp only [↓reduceIte]; ring
              · simp [hji]
        by_cases hν : g2HasLetter i (ν₁ + ν₂) = true
        · simp only [hν, ↓reduceIte]
          simp_rw [hstep, Finset.sum_add_distrib]
          congr 1
          · cases ha : a.1 with
            | nil => simp
            | cons j a' =>
              by_cases hji : j = i
              · subst hji
                simp only [↓reduceIte]
                have heq : g2PredDeg j (ν₁ + ν₂) = wordDeg a' + ν₂ := by
                  apply g2PredDeg_eq_of_add
                  have ha' := a.2; rw [ha, wordDeg_cons] at ha'
                  rw [← add_assoc, ha']
                rw [heq]
              · simp [hji]
          · cases hb : b.1 with
            | nil => simp
            | cons j b' =>
              by_cases hji : j = i
              · subst hji
                simp only [↓reduceIte, Finset.mul_sum]
                have heq : g2PredDeg j (ν₁ + ν₂) = ν₁ + wordDeg b' := by
                  apply g2PredDeg_eq_of_add
                  have hb' := b.2; rw [hb, wordDeg_cons] at hb'
                  rw [add_left_comm, hb']
                rw [heq]
              · simp [hji]
        · have hνf : g2HasLetter i (ν₁ + ν₂) = false := Bool.eq_false_iff.mpr hν
          simp only [hνf, Bool.false_eq_true, ↓reduceIte]
          have ha0 : (match a.1 with
              | j :: a' => if j = i then
                  ∑ u' : G2Word (wordDeg a' + ν₂),
                    coprodCoeff v w u'.1 c.1 * coprodCoeff v u'.1 a' b.1
                else 0
              | [] => 0) = 0 := by
            cases ha : a.1 with
            | nil => rfl
            | cons j a' =>
              by_cases hji : j = i
              · subst hji
                have ha' := a.2; rw [ha, wordDeg_cons] at ha'
                exact (hν (g2HasLetter_of_eq_add (by rw [← add_assoc, ha']))).elim
              · simp [hji]
          have hb0 : (match b.1 with
              | j :: b' => if j = i then
                  (v : F) ^ (-g2RootDot (g2UnitDeg i) ν₁) *
                    ∑ u' : G2Word (ν₁ + wordDeg b'),
                      coprodCoeff v w u'.1 c.1 * coprodCoeff v u'.1 a.1 b'
                else 0
              | [] => 0) = 0 := by
            cases hb : b.1 with
            | nil => rfl
            | cons j b' =>
              by_cases hji : j = i
              · subst hji
                have hb' := b.2; rw [hb, wordDeg_cons] at hb'
                exact (hν (g2HasLetter_of_eq_add (by rw [add_left_comm, hb']))).elim
              · simp [hji]
          rw [ha0, hb0, add_zero]
      · cases c.1 with
        | nil => simp
        | cons j c' =>
          by_cases hji : j = i
          · subst hji; simp [Finset.mul_sum]
          · simp [hji]
    have hR :
        (∑ u : G2Word (ν₂ + ν₃), coprodCoeff v (i :: w) a.1 u.1 * coprodCoeff v u.1 b.1 c.1) =
        (match a.1 with
          | j :: a' => if j = i then
              ∑ u : G2Word (ν₂ + ν₃), coprodCoeff v w a' u.1 * coprodCoeff v u.1 b.1 c.1
            else 0
          | [] => 0) +
        (match b.1 with
          | j :: b' => if j = i then
              (v : F) ^ (-g2RootDot (g2UnitDeg i) ν₁) *
                ∑ u' : G2Word (wordDeg b' + ν₃),
                  coprodCoeff v w a.1 u'.1 * coprodCoeff v u'.1 b' c.1
            else 0
          | [] => 0) +
        (match c.1 with
          | j :: c' => if j = i then
              (v : F) ^ (-g2RootDot (g2UnitDeg i) (ν₁ + ν₂)) *
                ∑ u' : G2Word (ν₂ + wordDeg c'),
                  coprodCoeff v w a.1 u'.1 * coprodCoeff v u'.1 b.1 c'
            else 0
          | [] => 0) := by
      have h1 (u : G2Word (ν₂ + ν₃)) :
          coprodCoeff v (i :: w) a.1 u.1 * coprodCoeff v u.1 b.1 c.1 =
          (match a.1 with
            | j :: a' => if j = i then coprodCoeff v w a' u.1 * coprodCoeff v u.1 b.1 c.1 else 0
            | [] => 0) +
          (match u.1 with
            | j :: u' => if j = i then
                (v : F) ^ (-g2RootDot (g2UnitDeg i) ν₁) *
                  (coprodCoeff v w a.1 u' * coprodCoeff v (i :: u') b.1 c.1)
              else 0
            | [] => 0) := by
        rw [coprodCoeff_cons, add_mul, a.2]
        congr 1
        · cases a.1 with
          | nil => simp
          | cons j a' => by_cases hji : j = i <;> simp [hji]
        · cases u.1 with
          | nil => simp
          | cons j u' =>
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte]; ring
            · simp [hji]
      simp_rw [h1, Finset.sum_add_distrib]
      rw [add_assoc]
      congr 1
      · cases a.1 with
        | nil => simp
        | cons j a' => by_cases hji : j = i <;> simp [hji]
      · rw [sum_match_cons_g2Word]
        have hstep (u' : List (Fin 2)) :
            (v : F) ^ (-g2RootDot (g2UnitDeg i) ν₁) *
              (coprodCoeff v w a.1 u' * coprodCoeff v (i :: u') b.1 c.1) =
            (match b.1 with
              | j :: b' => if j = i then
                  (v : F) ^ (-g2RootDot (g2UnitDeg i) ν₁) *
                    (coprodCoeff v w a.1 u' * coprodCoeff v u' b' c.1)
                else 0
              | [] => 0) +
            (match c.1 with
              | j :: c' => if j = i then
                  (v : F) ^ (-g2RootDot (g2UnitDeg i) (ν₁ + ν₂)) *
                    (coprodCoeff v w a.1 u' * coprodCoeff v u' b.1 c')
                else 0
              | [] => 0) := by
          rw [coprodCoeff_cons, mul_add, mul_add, b.2]
          congr 1
          · cases b.1 with
            | nil => simp
            | cons j b' => by_cases hji : j = i <;> simp [hji]
          · cases c.1 with
            | nil => simp
            | cons j c' =>
              by_cases hji : j = i
              · subst hji
                simp only [↓reduceIte, g2RootDot_add_right, neg_add, zpow_add₀ v.ne_zero]
                ring
              · simp [hji]
        by_cases hν : g2HasLetter i (ν₂ + ν₃) = true
        · simp only [hν, ↓reduceIte]
          simp_rw [hstep, Finset.sum_add_distrib]
          congr 1
          · cases hb : b.1 with
            | nil => simp
            | cons j b' =>
              by_cases hji : j = i
              · subst hji
                simp only [↓reduceIte, Finset.mul_sum]
                have heq : g2PredDeg j (ν₂ + ν₃) = wordDeg b' + ν₃ := by
                  apply g2PredDeg_eq_of_add
                  have hb' := b.2; rw [hb, wordDeg_cons] at hb'
                  rw [← add_assoc, hb']
                rw [heq]
              · simp [hji]
          · cases hc : c.1 with
            | nil => simp
            | cons j c' =>
              by_cases hji : j = i
              · subst hji
                simp only [↓reduceIte, Finset.mul_sum]
                have heq : g2PredDeg j (ν₂ + ν₃) = ν₂ + wordDeg c' := by
                  apply g2PredDeg_eq_of_add
                  have hc' := c.2; rw [hc, wordDeg_cons] at hc'
                  rw [add_left_comm, hc']
                rw [heq]
              · simp [hji]
        · have hνf : g2HasLetter i (ν₂ + ν₃) = false := Bool.eq_false_iff.mpr hν
          simp only [hνf, Bool.false_eq_true, ↓reduceIte]
          have hb0 : (match b.1 with
              | j :: b' => if j = i then
                  (v : F) ^ (-g2RootDot (g2UnitDeg i) ν₁) *
                    ∑ u' : G2Word (wordDeg b' + ν₃),
                      coprodCoeff v w a.1 u'.1 * coprodCoeff v u'.1 b' c.1
                else 0
              | [] => 0) = 0 := by
            cases hb : b.1 with
            | nil => rfl
            | cons j b' =>
              by_cases hji : j = i
              · subst hji
                have hb' := b.2; rw [hb, wordDeg_cons] at hb'
                exact (hν (g2HasLetter_of_eq_add (by rw [← add_assoc, hb']))).elim
              · simp [hji]
          have hc0 : (match c.1 with
              | j :: c' => if j = i then
                  (v : F) ^ (-g2RootDot (g2UnitDeg i) (ν₁ + ν₂)) *
                    ∑ u' : G2Word (ν₂ + wordDeg c'),
                      coprodCoeff v w a.1 u'.1 * coprodCoeff v u'.1 b.1 c'
                else 0
              | [] => 0) = 0 := by
            cases hc : c.1 with
            | nil => rfl
            | cons j c' =>
              by_cases hji : j = i
              · subst hji
                have hc' := c.2; rw [hc, wordDeg_cons] at hc'
                exact (hν (g2HasLetter_of_eq_add (by rw [add_left_comm, hc']))).elim
              · simp [hji]
          rw [hb0, hc0, add_zero]
    rw [hL, hR]
    congr 1
    · congr 1
      · cases ha : a.1 with
        | nil => rfl
        | cons j a' =>
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]
            exact ih (wordDeg a') ν₂ ν₃ ⟨a', rfl⟩ b c
          · simp [hji]
      · cases hb : b.1 with
        | nil => rfl
        | cons j b' =>
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]
            congr 1
            exact ih ν₁ (wordDeg b') ν₃ a ⟨b', rfl⟩ c
          · simp [hji]
    · cases hc : c.1 with
      | nil => rfl
      | cons j c' =>
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
          congr 1
          exact ih ν₁ ν₂ (wordDeg c') a b ⟨c', rfl⟩
        · simp [hji]

/-- Left skew-derivation coefficient ${}_i r(w)_u = r(w)_{[i], u}$. -/
def leftRCoeff (v : Fˣ) (i : Fin 2) (w u : List (Fin 2)) : F :=
  coprodCoeff v w [i] u

/-- Right skew-derivation coefficient $r_i(w)_u = r(w)_{u, [i]}$. -/
def rightRCoeff (v : Fˣ) (i : Fin 2) (w u : List (Fin 2)) : F :=
  coprodCoeff v w u [i]

lemma leftRCoeff_nil (v : Fˣ) (i : Fin 2) (u : List (Fin 2)) :
    leftRCoeff v i [] u = 0 := by
  simp [leftRCoeff, coprodCoeff_nil_eq]

lemma leftRCoeff_cons (v : Fˣ) (i j : Fin 2) (w u : List (Fin 2)) :
    leftRCoeff v i (j :: w) u =
      (if j = i ∧ u = w then 1 else 0) +
      (match u with
        | k :: u' => if k = j then
            (v : F) ^ (-g2CartanDot i j) * leftRCoeff v i w u'
          else 0
        | [] => 0) := by
  unfold leftRCoeff
  simp only [coprodCoeff, coprodCoeff_nil_left, wordDeg_singleton, g2RootDot_unitDeg,
    g2CartanDot_symm j i]
  congr 1
  by_cases hji : j = i
  · subst hji; by_cases huw : u = w <;> simp [huw]
  · have hij : i ≠ j := Ne.symm hji
    simp [hij, hji]

lemma rightRCoeff_nil (v : Fˣ) (i : Fin 2) (u : List (Fin 2)) :
    rightRCoeff v i [] u = 0 := by
  simp [rightRCoeff, coprodCoeff_nil_eq]

lemma rightRCoeff_cons (v : Fˣ) (i j : Fin 2) (w u : List (Fin 2)) :
    rightRCoeff v i (j :: w) u =
      (match u with
        | k :: u' => if k = j then rightRCoeff v i w u' else 0
        | [] => 0) +
      (if j = i ∧ u = w then (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg w)) else 0) := by
  unfold rightRCoeff
  simp only [coprodCoeff, coprodCoeff_nil_right]
  congr 1
  by_cases hji : j = i
  · subst hji; by_cases huw : u = w <;> simp [huw]
  · have hij : i ≠ j := Ne.symm hji
    simp [hij, hji]

/-! ### 4. Lusztig's Symmetric Bilinear Form on Words -/

/-- Lusztig's bilinear pairing on words, normalized so $\langle [i], [i] \rangle =
(v^{d_i} - v^{-d_i})^{-1}$ and $\Theta_\nu = \sum b^- \otimes (b^*)^+$ carries coefficient $+1$. -/
def pairWord (v : Fˣ) : List (Fin 2) → List (Fin 2) → F
  | [], w => if w = [] then 1 else 0
  | i :: u, w =>
      (g2Denom v i)⁻¹ *
        if g2HasLetter i (wordDeg w) then
          ∑ u' : G2Word (g2PredDeg i (wordDeg w)), leftRCoeff v i w u'.1 * pairWord v u u'.1
        else 0

lemma pairWord_eq_zero_of_deg_ne (v : Fˣ) {w₁ w₂ : List (Fin 2)}
    (h : wordDeg w₁ ≠ wordDeg w₂) : pairWord v w₁ w₂ = 0 := by
  induction w₁ generalizing w₂ with
  | nil =>
    simp only [pairWord, ite_eq_right_iff]
    intro hw; exact (h (by rw [hw])).elim
  | cons i u ih =>
    simp only [pairWord]
    split_ifs with hex
    · rw [Finset.sum_eq_zero, mul_zero]
      intro u' _
      have hne : wordDeg u ≠ wordDeg u'.1 := by
        intro heq
        apply h
        rw [wordDeg_cons, heq, u'.2, g2UnitDeg_add_predDeg hex]
      rw [ih hne, mul_zero]
    · simp

@[simp] lemma pairWord_nil_left (v : Fˣ) (w : List (Fin 2)) :
    pairWord v [] w = if w = [] then 1 else 0 := rfl

lemma pairWord_cons (v : Fˣ) (i : Fin 2) {ν : ℕ × ℕ} (u : G2Word ν) (w : List (Fin 2))
    (hw : wordDeg w = g2UnitDeg i + ν) :
    pairWord v (i :: u.1) w =
      (g2Denom v i)⁻¹ * ∑ u' : G2Word ν, leftRCoeff v i w u'.1 * pairWord v u.1 u'.1 := by
  conv_lhs => unfold pairWord
  rw [hw, g2HasLetter_add]
  simp only [↓reduceIte]
  rw [g2PredDeg_add]

lemma pairWord_single_self (v : Fˣ) (i : Fin 2) :
    pairWord v [i] [i] = (g2Denom v i)⁻¹ := by
  have h := pairWord_cons v i G2Word.nil [i] (by simp)
  rw [Fintype.sum_unique] at h
  have hdef : (default : G2Word (0, 0)) = G2Word.nil := rfl
  rw [hdef] at h
  simpa [G2Word.nil, leftRCoeff, coprodCoeff] using h

/-- Fundamental bialgebra-pairing compatibility:
$\langle w_1 w_2, y \rangle = \sum_{u_1, u_2} \langle w_1, u_1 \rangle \langle w_2, u_2 \rangle
r(y)_{u_1, u_2}$. -/
theorem pairWord_append_left (v : Fˣ) {ν₁ ν₂ : ℕ × ℕ}
    (w₁ : G2Word ν₁) (w₂ : G2Word ν₂) (y : List (Fin 2)) :
    pairWord v (w₁.1 ++ w₂.1) y =
      ∑ u₁ : G2Word ν₁, ∑ u₂ : G2Word ν₂,
        coprodCoeff v y u₁.1 u₂.1 * pairWord v w₁.1 u₁.1 * pairWord v w₂.1 u₂.1 := by
  by_cases hy : wordDeg y = ν₁ + ν₂
  · generalize hlen : w₁.1.length = n
    induction n generalizing ν₁ w₁ y with
    | zero =>
      have hw1 : w₁.1 = [] := List.eq_nil_of_length_eq_zero hlen
      have hν1 : ν₁ = (0, 0) := by rw [← w₁.2, hw1]; rfl
      subst hν1
      have hnil : w₁ = G2Word.nil := Subtype.ext hw1
      subst hnil
      rw [Finset.sum_eq_single G2Word.nil]
      · simp only [G2Word.nil, List.nil_append, coprodCoeff_nil_left, pairWord_nil_left,
          ↓reduceIte, mul_one]
        have hy2 : wordDeg y = ν₂ := by ext <;> simp [hy]
        rw [Finset.sum_eq_single ⟨y, hy2⟩]
        · simp
        · intro u₂ _ hu₂
          have hne : u₂.1 ≠ y := fun h ↦ hu₂ (Subtype.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hu; exact (hu (Unique.eq_default u)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ n ih =>
      cases hw1 : w₁.1 with
      | nil => simp [hw1] at hlen
      | cons i u₁ =>
        have hlen' : u₁.length = n := by simpa [hw1] using hlen
        have hν1 : ν₁ = g2UnitDeg i + wordDeg u₁ := by rw [← w₁.2, hw1, wordDeg_cons]
        let u₁W : G2Word (wordDeg u₁) := ⟨u₁, rfl⟩
        have hhy : wordDeg y = g2UnitDeg i + (wordDeg u₁ + ν₂) := by
          rw [hy, hν1, add_assoc]
        have hcons := pairWord_cons v i (u₁W.append w₂) y hhy
        dsimp only [G2Word.append, u₁W] at hcons
        rw [List.cons_append, hcons]
        have hsub :
            (∑ z : G2Word (wordDeg u₁ + ν₂), leftRCoeff v i y z.1 *
              pairWord v (u₁ ++ w₂.1) z.1) =
            ∑ z : G2Word (wordDeg u₁ + ν₂), leftRCoeff v i y z.1 *
              ∑ a : G2Word (wordDeg u₁), ∑ b : G2Word ν₂,
                coprodCoeff v z.1 a.1 b.1 * pairWord v u₁ a.1 * pairWord v w₂.1 b.1 :=
          Finset.sum_congr rfl fun z _ ↦ by rw [ih u₁W z.1 z.2 hlen']
        rw [hsub]
        have hco (a : G2Word (wordDeg u₁)) (b : G2Word ν₂) :
            (∑ z : G2Word (wordDeg u₁ + ν₂),
              coprodCoeff v y [i] z.1 * coprodCoeff v z.1 a.1 b.1) =
            ∑ z : G2Word (g2UnitDeg i + wordDeg u₁),
              coprodCoeff v y z.1 b.1 * coprodCoeff v z.1 [i] a.1 :=
          (coprodCoeff_coassoc v (g2UnitDeg i) (wordDeg u₁) ν₂ y (G2Word.single i) a b).symm
        calc (g2Denom v i)⁻¹ * ∑ z : G2Word (wordDeg u₁ + ν₂),
                leftRCoeff v i y z.1 * ∑ a : G2Word (wordDeg u₁), ∑ b : G2Word ν₂,
                  coprodCoeff v z.1 a.1 b.1 * pairWord v u₁ a.1 * pairWord v w₂.1 b.1
            = (g2Denom v i)⁻¹ * ∑ a : G2Word (wordDeg u₁), ∑ b : G2Word ν₂,
                (∑ z : G2Word (wordDeg u₁ + ν₂),
                  coprodCoeff v y [i] z.1 * coprodCoeff v z.1 a.1 b.1) *
                pairWord v u₁ a.1 * pairWord v w₂.1 b.1 := by
              congr 1
              simp_rw [leftRCoeff, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ ↦ by ring
          _ = (g2Denom v i)⁻¹ * ∑ a : G2Word (wordDeg u₁), ∑ b : G2Word ν₂,
                (∑ z : G2Word (g2UnitDeg i + wordDeg u₁),
                  coprodCoeff v y z.1 b.1 * coprodCoeff v z.1 [i] a.1) *
                pairWord v u₁ a.1 * pairWord v w₂.1 b.1 := by
              congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              rw [hco a b]
          _ = ∑ z : G2Word (g2UnitDeg i + wordDeg u₁), ∑ b : G2Word ν₂,
                coprodCoeff v y z.1 b.1 *
                  ((g2Denom v i)⁻¹ * ∑ a : G2Word (wordDeg u₁),
                    leftRCoeff v i z.1 a.1 * pairWord v u₁ a.1) *
                  pairWord v w₂.1 b.1 := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext b
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_mul]
              simp only [leftRCoeff]
              refine Finset.sum_congr rfl fun a _ ↦ by ring
          _ = ∑ z : G2Word ν₁, ∑ b : G2Word ν₂,
                coprodCoeff v y z.1 b.1 * pairWord v (i :: u₁) z.1 * pairWord v w₂.1 b.1 := by
              subst hν1
              refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              rw [pairWord_cons v i u₁W z.1 z.2]
  · rw [pairWord_eq_zero_of_deg_ne v (by rw [wordDeg_append, w₁.2, w₂.2]; exact Ne.symm hy)]
    symm
    refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ ?_
    rw [coprodCoeff_eq_zero_of_deg_ne v (by rw [u₁.2, u₂.2]; exact Ne.symm hy), zero_mul, zero_mul]

/-- Symmetry of Lusztig's bilinear form on words: $\langle w_1, w_2 \rangle =
\langle w_2, w_1 \rangle$. -/
theorem pairWord_symm (v : Fˣ) (w₁ w₂ : List (Fin 2)) :
    pairWord v w₁ w₂ = pairWord v w₂ w₁ := by
  generalize hlen : w₁.length = n
  induction n using Nat.strong_induction_on generalizing w₁ w₂ with
  | ind n ih =>
    cases n with
    | zero =>
      have hw1 : w₁ = [] := List.eq_nil_of_length_eq_zero hlen
      subst hw1
      cases w₂ with
      | nil => simp [pairWord]
      | cons j u => fin_cases j <;> simp [pairWord, g2HasLetter]
    | succ m =>
      by_cases hdeg : wordDeg w₁ = wordDeg w₂
      · cases w₂ with
        | nil =>
          have hw1 := eq_nil_of_wordDeg_zero hdeg
          simp [hw1] at hlen
        | cons j u₂ =>
          have hlen2 : u₂.length = m := by
            have hl1 := wordDeg_length w₁
            have hl2 := wordDeg_length (j :: u₂)
            rw [hdeg] at hl1; simp [hlen] at hl1 hl2; omega
          have hR : pairWord v (j :: u₂) w₁ =
              (g2Denom v j)⁻¹ * ∑ a : G2Word (wordDeg u₂),
                leftRCoeff v j w₁ a.1 * pairWord v u₂ a.1 :=
            pairWord_cons v j ⟨u₂, rfl⟩ w₁ (hdeg.trans (wordDeg_cons j u₂))
          cases hw1 : w₁ with
          | nil => simp [hw1] at hlen
          | cons i u₁ =>
            rw [hw1] at hR
            have hlen1 : u₁.length = m := by simpa [hw1] using hlen
            have hdeg' : g2UnitDeg i + wordDeg u₁ = g2UnitDeg j + wordDeg u₂ := by
              rw [← wordDeg_cons, ← hw1, hdeg, wordDeg_cons]
            have hL : pairWord v (i :: u₁) (j :: u₂) =
                (g2Denom v i)⁻¹ * ∑ b : G2Word (wordDeg u₁),
                  leftRCoeff v i (j :: u₂) b.1 * pairWord v u₁ b.1 :=
              pairWord_cons v i ⟨u₁, rfl⟩ (j :: u₂) (by rw [wordDeg_cons, ← hdeg'])
            rw [hL, hR]
            have hL_exp :
                (∑ b : G2Word (wordDeg u₁), leftRCoeff v i (j :: u₂) b.1 * pairWord v u₁ b.1) =
                (if j = i then pairWord v u₁ u₂ else 0) +
                (v : F) ^ (-g2CartanDot i j) *
                  if g2HasLetter j (wordDeg u₁) then
                    ∑ b' : G2Word (g2PredDeg j (wordDeg u₁)),
                      leftRCoeff v i u₂ b'.1 * pairWord v u₁ (j :: b'.1)
                  else 0 := by
              simp_rw [leftRCoeff_cons, add_mul, Finset.sum_add_distrib]
              congr 1
              · by_cases hji : j = i
                · subst hji
                  have hdu : wordDeg u₂ = wordDeg u₁ := add_left_cancel hdeg'.symm
                  simp only [↓reduceIte]
                  rw [Finset.sum_eq_single ⟨u₂, hdu⟩]
                  · simp
                  · intro b _ hb
                    have hne : b.1 ≠ u₂ := fun h ↦ hb (Subtype.ext h)
                    simp [hne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · simp [hji]
              · have hrew (b : G2Word (wordDeg u₁)) :
                    (match b.1 with
                      | k :: b' => if k = j then (v : F) ^ (-g2CartanDot i j) * leftRCoeff v i u₂ b'
                        else 0
                      | [] => 0) * pairWord v u₁ b.1 =
                    match b.1 with
                    | k :: b' => if k = j then
                        (v : F) ^ (-g2CartanDot i j) *
                          (leftRCoeff v i u₂ b' * pairWord v u₁ (j :: b'))
                      else 0
                    | [] => 0 := by
                  cases b.1 with
                  | nil => simp
                  | cons k b' =>
                    by_cases hkj : k = j
                    · subst hkj; simp; ring
                    · simp [hkj]
                simp_rw [hrew]
                rw [sum_match_cons_g2Word]
                split_ifs <;> simp [Finset.mul_sum]
            have hR_exp :
                (∑ a : G2Word (wordDeg u₂), leftRCoeff v j (i :: u₁) a.1 * pairWord v u₂ a.1) =
                (if i = j then pairWord v u₂ u₁ else 0) +
                (v : F) ^ (-g2CartanDot j i) *
                  if g2HasLetter i (wordDeg u₂) then
                    ∑ a' : G2Word (g2PredDeg i (wordDeg u₂)),
                      leftRCoeff v j u₁ a'.1 * pairWord v u₂ (i :: a'.1)
                  else 0 := by
              simp_rw [leftRCoeff_cons, add_mul, Finset.sum_add_distrib]
              congr 1
              · by_cases hij : i = j
                · subst hij
                  have hdu : wordDeg u₁ = wordDeg u₂ := add_left_cancel hdeg'
                  simp only [↓reduceIte]
                  rw [Finset.sum_eq_single ⟨u₁, hdu⟩]
                  · simp
                  · intro a _ ha
                    have hne : a.1 ≠ u₁ := fun h ↦ ha (Subtype.ext h)
                    simp [hne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · simp [hij]
              · have hrew (a : G2Word (wordDeg u₂)) :
                    (match a.1 with
                      | k :: a' => if k = i then (v : F) ^ (-g2CartanDot j i) * leftRCoeff v j u₁ a'
                        else 0
                      | [] => 0) * pairWord v u₂ a.1 =
                    match a.1 with
                    | k :: a' => if k = i then
                        (v : F) ^ (-g2CartanDot j i) *
                          (leftRCoeff v j u₁ a' * pairWord v u₂ (i :: a'))
                      else 0
                    | [] => 0 := by
                  cases a.1 with
                  | nil => simp
                  | cons k a' =>
                    by_cases hki : k = i
                    · subst hki; simp; ring
                    · simp [hki]
                simp_rw [hrew]
                rw [sum_match_cons_g2Word]
                split_ifs <;> simp [Finset.mul_sum]
            rw [hL_exp, hR_exp, mul_add, mul_add]
            congr 1
            · by_cases hji : j = i
              · subst hji; simp [ih m (Nat.lt_succ_self m) u₁ u₂ hlen1]
              · have hij : i ≠ j := Ne.symm hji
                simp [hji, hij]
            · have hex_eq : g2HasLetter j (wordDeg u₁) = g2HasLetter i (wordDeg u₂) := by
                fin_cases i <;> fin_cases j <;>
                  simp [g2HasLetter, g2UnitDeg, Prod.ext_iff] at hdeg' ⊢ <;> omega
              by_cases hex1 : g2HasLetter j (wordDeg u₁) = true
              · have hex2 : g2HasLetter i (wordDeg u₂) = true := hex_eq.symm.trans hex1
                simp only [hex1, hex2, ↓reduceIte]
                have hμ_eq : g2PredDeg j (wordDeg u₁) = g2PredDeg i (wordDeg u₂) := by
                  apply add_left_cancel (a := g2UnitDeg i + g2UnitDeg j)
                  calc g2UnitDeg i + g2UnitDeg j + g2PredDeg j (wordDeg u₁)
                      = g2UnitDeg i + (g2UnitDeg j + g2PredDeg j (wordDeg u₁)) := add_assoc _ _ _
                    _ = g2UnitDeg i + wordDeg u₁ := by rw [g2UnitDeg_add_predDeg hex1]
                    _ = g2UnitDeg j + wordDeg u₂ := hdeg'
                    _ = g2UnitDeg j + (g2UnitDeg i + g2PredDeg i (wordDeg u₂)) := by
                        rw [g2UnitDeg_add_predDeg hex2]
                    _ = g2UnitDeg i + g2UnitDeg j + g2PredDeg i (wordDeg u₂) := by
                        rw [← add_assoc, add_comm (g2UnitDeg j)]
                let μ := g2PredDeg j (wordDeg u₁)
                have hμ1 : g2UnitDeg j + μ = wordDeg u₁ := g2UnitDeg_add_predDeg hex1
                have hμ2 : g2UnitDeg i + μ = wordDeg u₂ := by
                  dsimp only [μ]; rw [hμ_eq]; exact g2UnitDeg_add_predDeg hex2
                have hL2 :
                    (∑ b' : G2Word (g2PredDeg j (wordDeg u₁)),
                      leftRCoeff v i u₂ b'.1 * pairWord v u₁ (j :: b'.1)) =
                    (g2Denom v j)⁻¹ * ∑ b' : G2Word μ, ∑ a' : G2Word μ,
                      leftRCoeff v i u₂ b'.1 * leftRCoeff v j u₁ a'.1 * pairWord v a'.1 b'.1 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b' _ ↦ ?_
                  rw [ih m (Nat.lt_succ_self m) u₁ (j :: b'.1) hlen1,
                    pairWord_cons v j b' u₁ hμ1.symm]
                  simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a' _ ↦ ?_
                  have hlb_lt : b'.1.length < m + 1 := by
                    have hlu1 := wordDeg_length u₁
                    have hlb := wordDeg_length b'.1
                    rw [← hμ1] at hlu1
                    have hb2 : wordDeg b'.1 = μ := b'.2
                    rw [hb2] at hlb
                    fin_cases j <;> simp [g2UnitDeg] at hlu1 <;> omega
                  rw [ih b'.1.length hlb_lt b'.1 a'.1 rfl]
                  ring
                have hR2 :
                    (∑ a' : G2Word (g2PredDeg i (wordDeg u₂)),
                      leftRCoeff v j u₁ a'.1 * pairWord v u₂ (i :: a'.1)) =
                    (g2Denom v i)⁻¹ * ∑ a' : G2Word μ, ∑ b' : G2Word μ,
                      leftRCoeff v j u₁ a'.1 * leftRCoeff v i u₂ b'.1 * pairWord v a'.1 b'.1 := by
                  rw [← hμ_eq, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a' _ ↦ ?_
                  rw [ih m (Nat.lt_succ_self m) u₂ (i :: a'.1) hlen2,
                    pairWord_cons v i a' u₂ hμ2.symm]
                  simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b' _ ↦ by ring
                rw [hL2, hR2, g2CartanDot_symm j i]
                conv_lhs => rw [Finset.sum_comm]
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
              · have hex2 : g2HasLetter i (wordDeg u₂) ≠ true := fun h ↦ hex1 (hex_eq.trans h)
                simp [hex1, hex2]
      · rw [pairWord_eq_zero_of_deg_ne v hdeg, pairWord_eq_zero_of_deg_ne v (Ne.symm hdeg)]

/-- Right skew-derivation adjointness:
$\langle u \cdot [i], w \rangle =
(v^{d_i} - v^{-d_i})^{-1} \sum_{u'} r_i(w)_{u'} \langle u, u' \rangle$. -/
theorem pairWord_append_singleton (v : Fˣ) (i : Fin 2) {ν : ℕ × ℕ} (u : G2Word ν)
    (w : List (Fin 2)) :
    pairWord v (u.1 ++ [i]) w =
      (g2Denom v i)⁻¹ * ∑ u' : G2Word ν, rightRCoeff v i w u'.1 * pairWord v u.1 u'.1 := by
  have happ := pairWord_append_left v u (G2Word.single i) w
  dsimp only [G2Word.single] at happ
  rw [happ]
  simp only [rightRCoeff]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  rw [Finset.sum_eq_single (G2Word.single i)]
  · dsimp only [G2Word.single]
    rw [pairWord_single_self]; ring
  · intro u₂ _ hu₂; exact (hu₂ (g2Word_eq_single u₂)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

end FieldSetup

end G2Quantum

end CategoryTheory
