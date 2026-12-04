module

public import PaperLib.ModelTheory.Buchi.Decidability
public import PaperLib.ModelTheory.SequentialTheory.TarskiRosser

import Mathlib.Tactic.FinCases

/-!
# Undecidability of Büchi Exponent Arithmetic

Formalizes the undecidability of the first-order theory of
$\langle \mathbb{N}, 0, S, +, v_b \rangle$ over `FirstOrder.Language.buchi` for every integer
base $b \ge 2$, where the base-$b$ power valuation $V_b(n) = b^{v_b(n)}$ (`Nat.powVal`) is
replaced by the **exponent** function $v_b(n) = \max\{i : b^i \mid n\}$ (with $v_b(0) = 1$, and
showing that the choice of value at $0$ is irrelevant):
1. **Base-$b$ exponent valuation (`buchiExp`)**: recursive definition, divisibility
   characterization `buchiExp_eq_iff`, power evaluation `buchiExp_pow`, and `Nat.powVal` link.
2. **First-order definability in `buchiExpStructure b`**: explicit `Language.buchi` formulas
   defining exponentiation $p = b^i$ (`powFormula`), base-$b$ digit $1$ (`bit1Formula`),
   divisibility $a \mid n$ (`dvdFormula`), least common multiple (`lcmFormula`), squaring
   $z = x^2$ (`sqFormula`), and multiplication $z = x \cdot y$ (`mulFormula`), proved invariantly
   under any convention for $v_b(0)$.
3. **Interpretation of $\mathsf{R}$ and undecidability**: `buchiExpInterpretation` interprets
   `FirstOrder.Arithmetic.theoryR` in `Language.completeTheory ℕ (buchiExpStructure b)`, yielding
   `isUndecidable_buchiExpTheory` via Tarski–Rosser incompleteness (`TarskiRosser`) and
   invariance under changing $v_b(0)$ (`buchiExp_zero_convention_irrelevant`).

All theorems in this module hold under standard Lean axioms.

## Main declarations

* `FirstOrder.Buchi.buchiExp`, `FirstOrder.Buchi.buchiExp_def`,
  `FirstOrder.Buchi.buchiExp_zero`, `FirstOrder.Buchi.buchiExp_of_lt_two`,
  `FirstOrder.Buchi.buchiExp_of_pos`, `FirstOrder.Buchi.buchiExp_one`,
  `FirstOrder.Buchi.powVal_eq_pow_buchiExp`, `FirstOrder.Buchi.pow_buchiExp_dvd`,
  `FirstOrder.Buchi.not_pow_succ_buchiExp_dvd`, `FirstOrder.Buchi.buchiExp_eq_iff`,
  `FirstOrder.Buchi.buchiExp_pow`, `FirstOrder.Buchi.pow_le_of_buchiExp_eq`.
* `FirstOrder.Buchi.buchiExpStructure`, `FirstOrder.Buchi.powFormula`,
  `FirstOrder.Buchi.bit1Formula`, `FirstOrder.Buchi.dvdFormula`,
  `FirstOrder.Buchi.lcmFormula`, `FirstOrder.Buchi.sqFormula`,
  `FirstOrder.Buchi.mulFormula`, and their realization theorems.
* `FirstOrder.Buchi.buchiExpInterpretation`,
  `FirstOrder.Buchi.interprets_buchiExpStructure`,
  `FirstOrder.Buchi.completeTheory_buchiExpStructure_interpretsVia_theoryR`,
  `FirstOrder.Buchi.completeTheory_buchiExpStructure_interprets_theoryR`,
  `FirstOrder.Buchi.isUndecidable_buchiExpTheory`,
  `FirstOrder.Buchi.buchiExp_zero_convention_irrelevant`.
-/

public section

namespace FirstOrder.Buchi

open FirstOrder FirstOrder.Language

/-! ### 1. Base-`b` Exponent Valuation `buchiExp` -/

/-- Base-`b` exponent valuation $v_b(n)$: $v_b(0) = 1$, $v_b(n) = 0$ if $b < 2$ and $n \ge 1$, and
for $b \ge 2$ and $n \ge 1$ the largest exponent $i$ such that $b^i \mid n$. -/
def buchiExp (b n : ℕ) : ℕ :=
  if _h : 2 ≤ b ∧ 1 ≤ n then
    if n % b = 0 then 1 + buchiExp b (n / b) else 0
  else if n = 0 then 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 _h.1

/-- Unfolding equation for `buchiExp`. -/
theorem buchiExp_def (b n : ℕ) :
    buchiExp b n =
      if 2 ≤ b ∧ 1 ≤ n then (if n % b = 0 then 1 + buchiExp b (n / b) else 0)
      else if n = 0 then 1 else 0 := by
  rw [buchiExp]; rfl

/-- `buchiExp b 0 = 1`. -/
@[simp, grind =]
theorem buchiExp_zero (b : ℕ) : buchiExp b 0 = 1 := by
  rw [buchiExp_def]; simp

/-- For `b < 2` and `1 ≤ n`, `buchiExp b n = 0`. -/
theorem buchiExp_of_lt_two {b : ℕ} (hb : b < 2) {n : ℕ} (hn : 1 ≤ n) : buchiExp b n = 0 := by
  rw [buchiExp_def]; simp [Nat.not_le.mpr hb, Nat.pos_iff_ne_zero.mp hn]

/-- Recursive step of `buchiExp b n` for `2 ≤ b` and `1 ≤ n`. -/
theorem buchiExp_of_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    buchiExp b n = if n % b = 0 then 1 + buchiExp b (n / b) else 0 := by
  rw [buchiExp_def]; simp [hb, hn]

/-- `buchiExp b 1 = 0`. -/
@[simp, grind =]
theorem buchiExp_one (b : ℕ) : buchiExp b 1 = 0 := by
  by_cases hb : 2 ≤ b
  · rw [buchiExp_of_pos hb le_rfl, Nat.mod_eq_of_lt hb]; simp
  · exact buchiExp_of_lt_two (Nat.lt_of_not_ge hb) le_rfl

/-- Connection between `Nat.powVal` and `buchiExp` for `2 ≤ b` and `1 ≤ n`. -/
theorem powVal_eq_pow_buchiExp {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    Nat.powVal b n = b ^ buchiExp b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.powVal_def, buchiExp_of_pos hb hn]
    by_cases hmod : n % b = 0
    · have hdvd : b ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 1 ≤ n / b := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb, hn, hdvd⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hmod h,
        ih (n / b) (Nat.div_lt_self hn hb) hdiv_pos, pow_add, pow_one, mul_comm]
    · have hndvd : ¬ b ∣ n := mt Nat.dvd_iff_mod_eq_zero.mp hmod
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hndvd,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hn),
        ite_eq_right_iff.mpr fun h ↦ absurd h hmod, pow_zero]

/-- `b ^ buchiExp b n` divides `n` for all `b` and `n`. -/
theorem pow_buchiExp_dvd (b n : ℕ) : b ^ buchiExp b n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · by_cases hb : 2 ≤ b
    · rw [← powVal_eq_pow_buchiExp hb (Nat.pos_of_ne_zero hn)]
      exact Nat.powVal_dvd b n
    · rw [buchiExp_of_lt_two (Nat.lt_of_not_ge hb) (Nat.pos_of_ne_zero hn), pow_zero]
      exact one_dvd n

/-- For `2 ≤ b` and `n ≠ 0`, `b ^ (buchiExp b n + 1)` does not divide `n`. -/
theorem not_pow_succ_buchiExp_dvd {b n : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) :
    ¬ (b ^ (buchiExp b n + 1) ∣ n) :=
  ((Nat.powVal_eq_pow_iff hb n (buchiExp b n)).mp
    (powVal_eq_pow_buchiExp hb (Nat.pos_of_ne_zero hn))).2

/-- Divisibility characterization of `buchiExp b n = i` for `2 ≤ b` and `n ≠ 0`. -/
theorem buchiExp_eq_iff {b n i : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) :
    buchiExp b n = i ↔ b ^ i ∣ n ∧ ¬ b ^ (i + 1) ∣ n := by
  refine ⟨fun h ↦ ⟨h ▸ pow_buchiExp_dvd b n, h ▸ not_pow_succ_buchiExp_dvd hb hn⟩, ?_⟩
  rintro ⟨hd, hnd⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact not_pow_succ_buchiExp_dvd hb hn ((Nat.pow_dvd_pow b h).trans hd)
  · exact hnd ((Nat.pow_dvd_pow b h).trans (pow_buchiExp_dvd b n))

/-- For `2 ≤ b`, `buchiExp b (b ^ i) = i`. -/
@[simp, grind =]
theorem buchiExp_pow {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : buchiExp b (b ^ i) = i := by
  have hpos : 0 < b ^ i := Nat.pow_pos (by omega)
  refine (buchiExp_eq_iff hb hpos.ne').mpr ⟨dvd_rfl, fun h ↦ ?_⟩
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self i))
    (Nat.le_of_dvd hpos h)

/-- For `2 ≤ b` and `1 ≤ n`, `buchiExp b n = i` implies `b ^ i ≤ n`. -/
theorem pow_le_of_buchiExp_eq {b n i : ℕ} (_hb : 2 ≤ b) (hn : 1 ≤ n)
    (h : buchiExp b n = i) : b ^ i ≤ n :=
  Nat.le_of_dvd hn (h ▸ pow_buchiExp_dvd b n)

private lemma le_buchiExp_of_pow_dvd {b u k : ℕ} (hb : 2 ≤ b) (hu : u ≠ 0)
    (hd : b ^ k ∣ u) : k ≤ buchiExp b u := by
  by_contra hlt
  have hle : buchiExp b u + 1 ≤ k := Nat.not_le.mp hlt
  exact not_pow_succ_buchiExp_dvd hb hu ((Nat.pow_dvd_pow b hle).trans hd)

/-! ### 2. Structure `buchiExpStructure` and First-Order Definability -/

/-- Base-`b` Büchi exponent structure $\langle \mathbb{N}, 0, S, +, v_b \rangle$ on `ℕ`. -/
@[expose, instance_reducible]
def buchiExpStructure (b : ℕ) : Language.buchi.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, x => x 0 + 1
    | .add, x => x 0 + x 1
    | .vp, x => buchiExp b (x 0)
  RelMap {_} r _ := r.elim

/-- `buchiZero` in `buchiExpStructure b` is `0`. -/
@[simp] theorem buchiZero_buchiExpStructure (b : ℕ) :
    @buchiZero ℕ (buchiExpStructure b) = 0 := rfl

/-- `buchiSucc` in `buchiExpStructure b` is `(· + 1)`. -/
@[simp] theorem buchiSucc_buchiExpStructure (b x : ℕ) :
    @buchiSucc ℕ (buchiExpStructure b) x = x + 1 := rfl

/-- `buchiAdd` in `buchiExpStructure b` is `(· + ·)`. -/
@[simp] theorem buchiAdd_buchiExpStructure (b x y : ℕ) :
    @buchiAdd ℕ (buchiExpStructure b) x y = x + y := rfl

/-- `buchiVp` in `buchiExpStructure b` is `buchiExp b`. -/
@[simp] theorem buchiVp_buchiExpStructure (b x : ℕ) :
    @buchiVp ℕ (buchiExpStructure b) x = buchiExp b x := rfl

private structure ExpLike (b : ℕ) (S : Language.buchi.Structure ℕ) : Prop where
  zero_eq : S.funMap zeroFunc ![] = 0
  succ_eq : ∀ x : ℕ, S.funMap succFunc ![x] = x + 1
  add_eq : ∀ x y : ℕ, S.funMap addFunc ![x, y] = x + y
  vp_eq_pos : ∀ n : ℕ, 1 ≤ n → S.funMap vpFunc ![n] = buchiExp b n

private lemma expLike_buchiExpStructure (b : ℕ) : ExpLike b (buchiExpStructure b) where
  zero_eq := rfl
  succ_eq _ := rfl
  add_eq _ _ := rfl
  vp_eq_pos _ _ := rfl

section ExpLikeHelpers

private lemma fin_snoc_two (a b c : ℕ) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_three (a b c d : ℕ) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_four (a b c d e : ℕ) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_five (a b c d e f : ℕ) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by
  ext i; fin_cases i <;> rfl

private lemma realize_zero_of {b : ℕ} {S : Language.buchi.Structure ℕ} (hS : ExpLike b S)
    {α : Type*} (v : α → ℕ) :
    @Term.realize Language.buchi ℕ S α v (0 : Language.buchi.Term α) = 0 := by
  let _ : Language.buchi.Structure ℕ := S
  rw [realize_zero, buchiZero_def]
  exact hS.zero_eq

private lemma realize_one_of {b : ℕ} {S : Language.buchi.Structure ℕ} (hS : ExpLike b S)
    {α : Type*} (v : α → ℕ) :
    @Term.realize Language.buchi ℕ S α v (1 : Language.buchi.Term α) = 1 := by
  let _ : Language.buchi.Structure ℕ := S
  rw [realize_one, buchiSucc_def, buchiZero_def, hS.zero_eq, hS.succ_eq 0]

private lemma realize_add_of {b : ℕ} {S : Language.buchi.Structure ℕ} (hS : ExpLike b S)
    {α : Type*} (v : α → ℕ) (t₁ t₂ : Language.buchi.Term α) :
    @Term.realize Language.buchi ℕ S α v (t₁ + t₂) =
      @Term.realize Language.buchi ℕ S α v t₁ +
        @Term.realize Language.buchi ℕ S α v t₂ := by
  let _ : Language.buchi.Structure ℕ := S
  rw [realize_add, buchiAdd_def]
  exact hS.add_eq _ _

private lemma realize_vpTerm_of {S : Language.buchi.Structure ℕ}
    {α : Type*} (v : α → ℕ) (t : Language.buchi.Term α) :
    @Term.realize Language.buchi ℕ S α v (vpTerm t) =
      S.funMap vpFunc ![@Term.realize Language.buchi ℕ S α v t] := by
  let _ : Language.buchi.Structure ℕ := S
  rw [realize_vpTerm, buchiVp_def]

private lemma realize_leFormula_of {b : ℕ} {S : Language.buchi.Structure ℕ} (hS : ExpLike b S)
    {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ)
    (t₁ t₂ : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ S α k (leFormula t₁ t₂) v xs ↔
      @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t₁ ≤
        @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t₂ := by
  let _ : Language.buchi.Structure ℕ := S
  rw [realize_leFormula]
  simp only [buchiAdd_def, hS.add_eq, le_iff_exists_add]
  exact exists_congr fun _ ↦ eq_comm

private def ltOrdFormula {α : Type*} {k : ℕ}
    (t₁ t₂ : Language.buchi.Term (α ⊕ Fin k)) : Language.buchi.BoundedFormula α k :=
  leFormula (t₁ + 1) t₂

private lemma realize_ltOrdFormula_of {b : ℕ} {S : Language.buchi.Structure ℕ} (hS : ExpLike b S)
    {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ)
    (t₁ t₂ : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ S α k (ltOrdFormula t₁ t₂) v xs ↔
      @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t₁ <
        @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t₂ := by
  rw [ltOrdFormula, realize_leFormula_of hS, realize_add_of hS, realize_one_of hS,
    Nat.add_one_le_iff]

private lemma realize_substEmpty2 {S : Language.buchi.Structure ℕ} {α : Type*} {k : ℕ}
    (φ : Language.buchi.BoundedFormula Empty 2)
    (t₁ t₂ : Language.buchi.Term (α ⊕ Fin k)) (v : α → ℕ) (xs : Fin k → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ S α k
        ((φ.relabel Empty.elim).substBound ![t₁, t₂]) v xs ↔
      @BoundedFormula.Realize Language.buchi ℕ S Empty 2 φ Empty.elim
        ![@Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t₁,
          @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t₂] := by
  let _ : Language.buchi.Structure ℕ := S
  rw [BoundedFormula.realize_substBound, BoundedFormula.realize_relabel]
  refine iff_of_eq (congrArg₂ φ.Realize (Subsingleton.elim _ Empty.elim) ?_)
  ext i; fin_cases i <;> rfl

private lemma realize_substEmpty3 {S : Language.buchi.Structure ℕ} {α : Type*} {k : ℕ}
    (φ : Language.buchi.BoundedFormula Empty 3)
    (t₁ t₂ t₃ : Language.buchi.Term (α ⊕ Fin k)) (v : α → ℕ) (xs : Fin k → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ S α k
        ((φ.relabel Empty.elim).substBound ![t₁, t₂, t₃]) v xs ↔
      @BoundedFormula.Realize Language.buchi ℕ S Empty 3 φ Empty.elim
        ![@Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t₁,
          @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t₂,
          @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t₃] := by
  let _ : Language.buchi.Structure ℕ := S
  rw [BoundedFormula.realize_substBound, BoundedFormula.realize_relabel]
  refine iff_of_eq (congrArg₂ φ.Realize (Subsingleton.elim _ Empty.elim) ?_)
  ext i; fin_cases i <;> rfl

end ExpLikeHelpers

/-- First-order formula `powFormula t_p t_i` expressing `t_p = b ^ t_i` in
`buchiExpStructure b` (`2 ≤ b`). -/
def powFormula {α : Type*} {k : ℕ} (t_p t_i : Language.buchi.Term (α ⊕ Fin k)) :
    Language.buchi.BoundedFormula α k :=
  ((leFormula 1 &0 ⊓ (vpTerm &0 =' &1) ⊓
      ∀' ((leFormula 1 &2 ⊓ (vpTerm &2 =' &1)) ⟹ leFormula &0 &2) :
    Language.buchi.BoundedFormula Empty 2).relabel Empty.elim).substBound ![t_p, t_i]

/-- Definitional unfolding of `powFormula`. -/
theorem powFormula_def {α : Type*} {k : ℕ} (t_p t_i : Language.buchi.Term (α ⊕ Fin k)) :
    powFormula t_p t_i =
      ((leFormula 1 &0 ⊓ (vpTerm &0 =' &1) ⊓
          ∀' ((leFormula 1 &2 ⊓ (vpTerm &2 =' &1)) ⟹ leFormula &0 &2) :
        Language.buchi.BoundedFormula Empty 2).relabel Empty.elim).substBound ![t_p, t_i] := by
  rfl

private lemma realize_powFormula_of {b : ℕ} (hb : 2 ≤ b) {S : Language.buchi.Structure ℕ}
    (hS : ExpLike b S) {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ)
    (t_p t_i : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ S α k (powFormula t_p t_i) v xs ↔
      @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_p =
        b ^ @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_i := by
  let _ : Language.buchi.Structure ℕ := S
  rw [powFormula_def, realize_substEmpty2]
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_p = p
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_i = i
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_leFormula_of hS,
    realize_one_of hS, realize_vpTerm_of, fin_snoc_two, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨⟨hp1, hpv⟩, hmin⟩
    rw [hS.vp_eq_pos p hp1] at hpv
    have hle1 : b ^ i ≤ p := pow_le_of_buchiExp_eq hb hp1 hpv
    have hpow1 : 1 ≤ b ^ i := Nat.one_le_pow i b (by omega)
    have hpowv : S.funMap vpFunc ![b ^ i] = i := by
      rw [hS.vp_eq_pos (b ^ i) hpow1, buchiExp_pow hb i]
    exact Nat.le_antisymm (hmin (b ^ i) ⟨hpow1, hpowv⟩) hle1
  · rintro rfl
    have hpow1 : 1 ≤ b ^ i := Nat.one_le_pow i b (by omega)
    refine ⟨⟨hpow1, ?_⟩, fun q ⟨hq1, hqv⟩ ↦ ?_⟩
    · rw [hS.vp_eq_pos (b ^ i) hpow1, buchiExp_pow hb i]
    · rw [hS.vp_eq_pos q hq1] at hqv
      exact pow_le_of_buchiExp_eq hb hq1 hqv

/-- First-order definability of `b ^ i` (`powFormula`) in `buchiExpStructure b` (`2 ≤ b`). -/
theorem realize_powFormula {b : ℕ} (hb : 2 ≤ b) {α : Type*} {k : ℕ} (v : α → ℕ)
    (xs : Fin k → ℕ) (t_p t_i : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiExpStructure b) α k
        (powFormula t_p t_i) v xs ↔
      @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_p =
        b ^ @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_i :=
  realize_powFormula_of hb (expLike_buchiExpStructure b) v xs t_p t_i

/-- First-order formula `bit1Formula t_M t_i` expressing `(t_M / b ^ t_i) % b = 1` in
`buchiExpStructure b` (`2 ≤ b`). -/
def bit1Formula {α : Type*} {k : ℕ} (t_M t_i : Language.buchi.Term (α ⊕ Fin k)) :
    Language.buchi.BoundedFormula α k :=
  ((∃' (powFormula &2 &1 ⊓
      ∃' (∃' ((&0 =' ((&3 + &2) + &4)) ⊓ ltOrdFormula &4 &2 ⊓
        ((&3 =' 0) ⊔ leFormula (&1 + 1) (vpTerm &3))))) :
    Language.buchi.BoundedFormula Empty 2).relabel Empty.elim).substBound ![t_M, t_i]

/-- Definitional unfolding of `bit1Formula`. -/
theorem bit1Formula_def {α : Type*} {k : ℕ} (t_M t_i : Language.buchi.Term (α ⊕ Fin k)) :
    bit1Formula t_M t_i =
      ((∃' (powFormula &2 &1 ⊓
          ∃' (∃' ((&0 =' ((&3 + &2) + &4)) ⊓ leFormula (&4 + 1) &2 ⊓
            ((&3 =' 0) ⊔ leFormula (&1 + 1) (vpTerm &3))))) :
        Language.buchi.BoundedFormula Empty 2).relabel Empty.elim).substBound ![t_M, t_i] := by
  rfl

private lemma realize_bit1Formula_of {b : ℕ} (hb : 2 ≤ b) {S : Language.buchi.Structure ℕ}
    (hS : ExpLike b S) {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ)
    (t_M t_i : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ S α k (bit1Formula t_M t_i) v xs ↔
      (@Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_M /
        b ^ @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_i) % b = 1 := by
  let _ : Language.buchi.Structure ℕ := S
  rw [bit1Formula, realize_substEmpty2]
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_M = M
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_i = i
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_powFormula_of hb hS,
    realize_ltOrdFormula_of hS, realize_leFormula_of hS, realize_add_of hS,
    realize_zero_of hS, realize_one_of hS, realize_vpTerm_of,
    fin_snoc_two, fin_snoc_three, fin_snoc_four, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  have hpi_pos : 0 < b ^ i := Nat.pow_pos (by omega)
  constructor
  · rintro ⟨p, rfl, u, r, ⟨hM, hr⟩, hu⟩
    have hdiv : ∃ k : ℕ, u = b ^ (i + 1) * k := by
      rcases hu with rfl | hle
      · exact ⟨0, by simp⟩
      · by_cases hu0 : u = 0
        · exact ⟨0, by simp [hu0]⟩
        · have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
          rw [hS.vp_eq_pos u hu1] at hle
          exact (Nat.pow_dvd_pow b hle).trans (pow_buchiExp_dvd b u)
    obtain ⟨k, rfl⟩ := hdiv
    have hM' : M = r + b ^ i * (b * k + 1) := by
      rw [hM, pow_succ']; ring
    rw [hM', Nat.add_mul_div_left _ _ hpi_pos, Nat.div_eq_of_lt hr, zero_add, mul_comm b k,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  · intro hmod
    have h1 : M / b ^ i = b * ((M / b ^ i) / b) + 1 := by
      have := Nat.div_add_mod (M / b ^ i) b
      rw [hmod] at this
      exact this.symm
    have h2 : M = b ^ i * (M / b ^ i) + M % b ^ i := (Nat.div_add_mod M (b ^ i)).symm
    have hMeq : M = b ^ (i + 1) * ((M / b ^ i) / b) + b ^ i + M % b ^ i := by
      conv_lhs => rw [h2, h1]
      rw [pow_succ']
      ring
    refine ⟨b ^ i, rfl, b ^ (i + 1) * ((M / b ^ i) / b), M % b ^ i, ⟨hMeq, ?_⟩, ?_⟩
    · exact Nat.mod_lt M hpi_pos
    · by_cases hq : (M / b ^ i) / b = 0
      · exact Or.inl (by simp [hq])
      · right
        have hu1 : 1 ≤ b ^ (i + 1) * ((M / b ^ i) / b) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pos_of_ne_zero hq)
        rw [hS.vp_eq_pos _ hu1]
        exact le_buchiExp_of_pow_dvd hb (Nat.ne_of_gt hu1) ⟨_, rfl⟩

/-- First-order definability of the base-$b$ digit condition `(M / b ^ i) % b = 1`
(`bit1Formula`) in `buchiExpStructure b` (`2 ≤ b`). -/
theorem realize_bit1Formula {b : ℕ} (hb : 2 ≤ b) {α : Type*} {k : ℕ} (v : α → ℕ)
    (xs : Fin k → ℕ) (t_M t_i : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiExpStructure b) α k
        (bit1Formula t_M t_i) v xs ↔
      (@Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_M /
        b ^ @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_i) % b = 1 :=
  realize_bit1Formula_of hb (expLike_buchiExpStructure b) v xs t_M t_i

private lemma sum_pow_range_lt {b : ℕ} (hb : 2 ≤ b) (t : ℕ) :
    ∑ e ∈ Finset.range t, b ^ e < b ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hpow : b ^ t + b ^ t ≤ b ^ (t + 1) := by
      rw [pow_succ', ← two_mul]
      exact Nat.mul_le_mul_right (b ^ t) hb
    omega

private lemma div_pow_mod_sum_eq_one_iff {b a k t : ℕ} (hb : 2 ≤ b) (ha : 1 ≤ a) :
    ((∑ j ∈ Finset.range (k + 1), b ^ (j * a)) / b ^ t) % b = 1 ↔ ∃ j ≤ k, t = j * a := by
  classical
  let s := Finset.range (k + 1)
  let sLow := s.filter fun j ↦ j * a < t
  let sMid := s.filter fun j ↦ j * a = t
  let sHigh := s.filter fun j ↦ t < j * a
  have hsplit₁ : ∑ j ∈ s, b ^ (j * a) =
      (∑ j ∈ sLow, b ^ (j * a)) + ∑ j ∈ s.filter (fun j ↦ ¬ j * a < t), b ^ (j * a) := by
    simpa [sLow] using (Finset.sum_filter_add_sum_filter_not s (fun j ↦ j * a < t) _).symm
  have hsplit₂ : ∑ j ∈ s.filter (fun j ↦ ¬ j * a < t), b ^ (j * a) =
      (∑ j ∈ sMid, b ^ (j * a)) + ∑ j ∈ sHigh, b ^ (j * a) := by
    have h := (Finset.sum_filter_add_sum_filter_not (s.filter fun j ↦ ¬ j * a < t)
      (fun j ↦ j * a = t) (fun j ↦ b ^ (j * a))).symm
    have hsM : (s.filter fun j ↦ ¬ j * a < t).filter (fun j ↦ j * a = t) = sMid := by
      ext j
      simp only [Finset.mem_filter, sMid]
      exact ⟨fun ⟨⟨hj, _⟩, heq⟩ ↦ ⟨hj, heq⟩, fun ⟨hj, heq⟩ ↦ ⟨⟨hj, by omega⟩, heq⟩⟩
    have hsH : (s.filter fun j ↦ ¬ j * a < t).filter (fun j ↦ ¬ j * a = t) = sHigh := by
      ext j
      simp only [Finset.mem_filter, sHigh]
      exact ⟨fun ⟨⟨hj, h1⟩, h2⟩ ↦ ⟨hj, by omega⟩,
        fun ⟨hj, hlt⟩ ↦ ⟨⟨hj, by omega⟩, by omega⟩⟩
    rwa [hsM, hsH] at h
  have hlow_lt : ∑ j ∈ sLow, b ^ (j * a) < b ^ t := by
    have hinj : Set.InjOn (fun j : ℕ ↦ j * a) sLow := fun x _ y _ hxy ↦
      mul_right_cancel₀ (by omega : a ≠ 0) hxy
    have himg : (∑ j ∈ sLow, b ^ (j * a)) = ∑ e ∈ sLow.image (· * a), b ^ e :=
      (Finset.sum_image hinj).symm
    have hsub : sLow.image (· * a) ⊆ Finset.range t := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨j, hj, rfl⟩ := he
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr hj.2
    have hle : ∑ e ∈ sLow.image (· * a), b ^ e ≤ ∑ e ∈ Finset.range t, b ^ e :=
      Finset.sum_le_sum_of_subset hsub
    exact lt_of_le_of_lt (himg ▸ hle) (sum_pow_range_lt hb t)
  have hhigh_dvd : b ^ (t + 1) ∣ ∑ j ∈ sHigh, b ^ (j * a) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    exact Nat.pow_dvd_pow b hj.2
  obtain ⟨q, hq⟩ := hhigh_dvd
  have hbt_pos : 0 < b ^ t := Nat.pow_pos (by omega)
  have hM : ∑ j ∈ s, b ^ (j * a) =
      (∑ j ∈ sLow, b ^ (j * a)) + (∑ j ∈ sMid, b ^ (j * a)) + b ^ t * (b * q) := by
    rw [hsplit₁, hsplit₂, hq, pow_succ']
    ring
  by_cases hex : ∃ j ≤ k, t = j * a
  · obtain ⟨j₀, hj₀, hjt⟩ := hex
    have hsMid_eq : sMid = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, s, sMid]
      constructor
      · rintro ⟨_, hja⟩
        exact mul_right_cancel₀ (by omega : a ≠ 0) (hja.trans hjt)
      · rintro rfl
        exact ⟨Nat.lt_succ_of_le hj₀, hjt.symm⟩
    have hmid_eq : ∑ j ∈ sMid, b ^ (j * a) = b ^ t := by
      rw [hsMid_eq, Finset.sum_singleton, hjt]
    rw [hM, hmid_eq, show (∑ j ∈ sLow, b ^ (j * a)) + b ^ t + b ^ t * (b * q) =
        (∑ j ∈ sLow, b ^ (j * a)) + b ^ t * (1 + b * q) by ring,
      Nat.add_mul_div_left _ _ hbt_pos, Nat.div_eq_of_lt hlow_lt, zero_add,
      mul_comm b q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    exact ⟨fun _ ↦ ⟨j₀, hj₀, hjt⟩, fun _ ↦ rfl⟩
  · have hsMid_eq : sMid = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, s, sMid] at hj
      exact hex ⟨j, Nat.lt_succ_iff.mp hj.1, hj.2.symm⟩
    have hmid_eq : ∑ j ∈ sMid, b ^ (j * a) = 0 := by rw [hsMid_eq, Finset.sum_empty]
    rw [hM, hmid_eq, add_zero, Nat.add_mul_div_left _ _ hbt_pos, Nat.div_eq_of_lt hlow_lt,
      zero_add, Nat.mul_mod_right]
    exact ⟨fun h ↦ absurd h.symm (by decide), fun h ↦ absurd h hex⟩

/-- First-order formula `dvdFormula t_a t_n` expressing `t_a ∣ t_n` in
`buchiExpStructure b` (`2 ≤ b`). -/
def dvdFormula {α : Type*} {k : ℕ} (t_a t_n : Language.buchi.Term (α ⊕ Fin k)) :
    Language.buchi.BoundedFormula α k :=
  ((((&0 =' 0) ⊓ (&1 =' 0)) ⊔
      (leFormula 1 &0 ⊓ ∃' (bit1Formula &2 0 ⊓ bit1Formula &2 &1 ⊓
        ∀' (ltOrdFormula &3 &1 ⟹ (bit1Formula &2 &3 ⇔ bit1Formula &2 (&3 + &0))) ⊓
        ∀' ((ltOrdFormula 0 &3 ⊓ ltOrdFormula &3 &0) ⟹ ∼(bit1Formula &2 &3)))) :
    Language.buchi.BoundedFormula Empty 2).relabel Empty.elim).substBound ![t_a, t_n]

/-- Definitional unfolding of `dvdFormula`. -/
theorem dvdFormula_def {α : Type*} {k : ℕ} (t_a t_n : Language.buchi.Term (α ⊕ Fin k)) :
    dvdFormula t_a t_n =
      ((((&0 =' 0) ⊓ (&1 =' 0)) ⊔
          (leFormula 1 &0 ⊓ ∃' (bit1Formula &2 0 ⊓ bit1Formula &2 &1 ⊓
            ∀' (leFormula (&3 + 1) &1 ⟹ (bit1Formula &2 &3 ⇔ bit1Formula &2 (&3 + &0))) ⊓
            ∀' ((leFormula (0 + 1) &3 ⊓ leFormula (&3 + 1) &0) ⟹ ∼(bit1Formula &2 &3)))) :
        Language.buchi.BoundedFormula Empty 2).relabel Empty.elim).substBound ![t_a, t_n] := by
  rfl

private lemma realize_dvdFormula_of {b : ℕ} (hb : 2 ≤ b) {S : Language.buchi.Structure ℕ}
    (hS : ExpLike b S) {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ)
    (t_a t_n : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ S α k (dvdFormula t_a t_n) v xs ↔
      @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_a ∣
        @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_n := by
  let _ : Language.buchi.Structure ℕ := S
  rw [dvdFormula, realize_substEmpty2]
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_a = a
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_n = n
  simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_leFormula_of hS, realize_ltOrdFormula_of hS, realize_bit1Formula_of hb hS,
    realize_add_of hS, realize_zero_of hS, realize_one_of hS,
    fin_snoc_two, fin_snoc_three, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨ha, M, ⟨⟨h0, hn⟩, hstep⟩, hgap⟩)
    · exact dvd_zero 0
    · have hmain : ∀ t : ℕ, t ≤ n → ((M / b ^ t) % b = 1 ↔ a ∣ t) := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro htn
          by_cases hta : t < a
          · rcases eq_or_ne t 0 with rfl | ht0
            · exact ⟨fun _ ↦ dvd_zero a, fun _ ↦ h0⟩
            · have hnotd : ¬ a ∣ t := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) hta
              have hnotb : ¬ (M / b ^ t) % b = 1 := hgap t ⟨Nat.pos_of_ne_zero ht0, hta⟩
              exact ⟨fun h ↦ absurd h hnotb, fun h ↦ absurd h hnotd⟩
          · have hat : a ≤ t := Nat.le_of_not_lt hta
            have hlt_t : t - a < t := Nat.sub_lt (by omega) ha
            have hlt_n : t - a < n := lt_of_lt_of_le hlt_t htn
            have hiff := hstep (t - a) hlt_n
            rw [Nat.sub_add_cancel hat] at hiff
            have hdvd_iff : a ∣ t - a ↔ a ∣ t :=
              ⟨fun h ↦ by simpa [Nat.sub_add_cancel hat] using dvd_add h (dvd_refl a),
               fun h ↦ Nat.dvd_sub h (dvd_refl a)⟩
            exact hiff.symm.trans ((ih (t - a) hlt_t (le_trans hlt_t.le htn)).trans hdvd_iff)
      exact (hmain n le_rfl).mp hn
  · rintro ⟨k, rfl⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact Or.inl ⟨rfl, zero_mul k⟩
    · have ha : 1 ≤ a := Nat.pos_of_ne_zero ha0
      right
      refine ⟨ha, ∑ j ∈ Finset.range (k + 1), b ^ (j * a), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [div_pow_mod_sum_eq_one_iff hb ha]
        exact ⟨0, Nat.zero_le k, (zero_mul a).symm⟩
      · rw [div_pow_mod_sum_eq_one_iff hb ha]
        exact ⟨k, le_rfl, mul_comm a k⟩
      · intro i hin
        rw [div_pow_mod_sum_eq_one_iff hb ha, div_pow_mod_sum_eq_one_iff hb ha]
        constructor
        · rintro ⟨j, _, rfl⟩
          have hj_lt : j < k := by nlinarith
          exact ⟨j + 1, hj_lt, by ring⟩
        · rintro ⟨j, hjk, hij⟩
          rcases eq_or_ne j 0 with rfl | hj0
          · simp only [zero_mul] at hij
            omega
          · refine ⟨j - 1, by omega, ?_⟩
            have h1 : (j - 1) * a + a = j * a := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
            omega
      · intro i ⟨hi0, hia⟩
        rw [div_pow_mod_sum_eq_one_iff hb ha]
        rintro ⟨j, _, rfl⟩
        rcases eq_or_ne j 0 with rfl | hj0
        · simp at hi0
        · have := Nat.le_mul_of_pos_left a (Nat.pos_of_ne_zero hj0)
          omega

/-- First-order definability of divisibility `t_a ∣ t_n` (`dvdFormula`) in
`buchiExpStructure b` (`2 ≤ b`). -/
theorem realize_dvdFormula {b : ℕ} (hb : 2 ≤ b) {α : Type*} {k : ℕ} (v : α → ℕ)
    (xs : Fin k → ℕ) (t_a t_n : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiExpStructure b) α k
        (dvdFormula t_a t_n) v xs ↔
      @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_a ∣
        @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_n :=
  realize_dvdFormula_of hb (expLike_buchiExpStructure b) v xs t_a t_n

/-- First-order formula `lcmFormula t_a t_c t_m` expressing `t_m = Nat.lcm t_a t_c` for positive
inputs `1 ≤ t_a, 1 ≤ t_c` in `buchiExpStructure b` (`2 ≤ b`). -/
def lcmFormula {α : Type*} {k : ℕ} (t_a t_c t_m : Language.buchi.Term (α ⊕ Fin k)) :
    Language.buchi.BoundedFormula α k :=
  ((leFormula 1 &2 ⊓ dvdFormula &0 &2 ⊓ dvdFormula &1 &2 ⊓
      ∀' ((leFormula 1 &3 ⊓ dvdFormula &0 &3 ⊓ dvdFormula &1 &3) ⟹ leFormula &2 &3) :
    Language.buchi.BoundedFormula Empty 3).relabel Empty.elim).substBound ![t_a, t_c, t_m]

/-- Definitional unfolding of `lcmFormula`. -/
theorem lcmFormula_def {α : Type*} {k : ℕ} (t_a t_c t_m : Language.buchi.Term (α ⊕ Fin k)) :
    lcmFormula t_a t_c t_m =
      ((leFormula 1 &2 ⊓ dvdFormula &0 &2 ⊓ dvdFormula &1 &2 ⊓
          ∀' ((leFormula 1 &3 ⊓ dvdFormula &0 &3 ⊓ dvdFormula &1 &3) ⟹ leFormula &2 &3) :
        Language.buchi.BoundedFormula Empty 3).relabel Empty.elim).substBound
          ![t_a, t_c, t_m] := by rfl

private lemma realize_lcmFormula_of {b : ℕ} (hb : 2 ≤ b) {S : Language.buchi.Structure ℕ}
    (hS : ExpLike b S) {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ)
    (t_a t_c t_m : Language.buchi.Term (α ⊕ Fin k))
    (ha : 1 ≤ @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_a)
    (hc : 1 ≤ @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_c) :
    @BoundedFormula.Realize Language.buchi ℕ S α k (lcmFormula t_a t_c t_m) v xs ↔
      @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_m =
        Nat.lcm (@Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_a)
          (@Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_c) := by
  let _ : Language.buchi.Structure ℕ := S
  rw [lcmFormula_def, realize_substEmpty3]
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_a = a at ha ⊢
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_c = c at hc ⊢
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_m = m
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_leFormula_of hS, realize_dvdFormula_of hb hS,
    realize_one_of hS, fin_snoc_three, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have hlcm_pos : 1 ≤ Nat.lcm a c := Nat.lcm_pos (by omega) (by omega)
  constructor
  · rintro ⟨⟨⟨hm, ham⟩, hcm⟩, hmin⟩
    have hdvd : Nat.lcm a c ∣ m := Nat.lcm_dvd ham hcm
    exact Nat.le_antisymm
      (hmin (Nat.lcm a c) ⟨⟨hlcm_pos, Nat.dvd_lcm_left a c⟩, Nat.dvd_lcm_right a c⟩)
      (Nat.le_of_dvd hm hdvd)
  · rintro rfl
    exact ⟨⟨⟨hlcm_pos, Nat.dvd_lcm_left a c⟩, Nat.dvd_lcm_right a c⟩,
      fun z ⟨⟨hz, haz⟩, hcz⟩ ↦ Nat.le_of_dvd hz (Nat.lcm_dvd haz hcz)⟩

/-- First-order definability of least common multiple (`lcmFormula`) for positive operands in
`buchiExpStructure b` (`2 ≤ b`). -/
theorem realize_lcmFormula {b : ℕ} (hb : 2 ≤ b) {α : Type*} {k : ℕ} (v : α → ℕ)
    (xs : Fin k → ℕ) (t_a t_c t_m : Language.buchi.Term (α ⊕ Fin k))
    (ha : 1 ≤ @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_a)
    (hc : 1 ≤ @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_c) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiExpStructure b) α k
        (lcmFormula t_a t_c t_m) v xs ↔
      @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_m =
        Nat.lcm (@Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_a)
          (@Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_c) :=
  realize_lcmFormula_of hb (expLike_buchiExpStructure b) v xs t_a t_c t_m ha hc

/-- First-order formula `sqFormula t_x t_z` expressing `t_z = t_x ^ 2` in
`buchiExpStructure b` (`2 ≤ b`). -/
def sqFormula {α : Type*} {k : ℕ} (t_x t_z : Language.buchi.Term (α ⊕ Fin k)) :
    Language.buchi.BoundedFormula α k :=
  ((((&0 =' 0) ⊓ (&1 =' 0)) ⊔
      (leFormula 1 &0 ⊓ lcmFormula &0 (&0 + 1) (&1 + &0)) :
    Language.buchi.BoundedFormula Empty 2).relabel Empty.elim).substBound ![t_x, t_z]

/-- Definitional unfolding of `sqFormula`. -/
theorem sqFormula_def {α : Type*} {k : ℕ} (t_x t_z : Language.buchi.Term (α ⊕ Fin k)) :
    sqFormula t_x t_z =
      ((((&0 =' 0) ⊓ (&1 =' 0)) ⊔
          (leFormula 1 &0 ⊓ lcmFormula &0 (&0 + 1) (&1 + &0)) :
        Language.buchi.BoundedFormula Empty 2).relabel Empty.elim).substBound ![t_x, t_z] := by
  rfl

private lemma realize_sqFormula_of {b : ℕ} (hb : 2 ≤ b) {S : Language.buchi.Structure ℕ}
    (hS : ExpLike b S) {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ)
    (t_x t_z : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ S α k (sqFormula t_x t_z) v xs ↔
      @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_z =
        (@Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_x) ^ 2 := by
  let _ : Language.buchi.Structure ℕ := S
  rw [sqFormula_def, realize_substEmpty2]
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_x = x
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_z = z
  rw [BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual, realize_leFormula_of hS,
    realize_zero_of hS, realize_one_of hS]
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hx : x = 0
  · subst hx; simp
  · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
    have hadd1 : 1 ≤ @Term.realize Language.buchi ℕ S _ (Sum.elim Empty.elim ![x, z])
        ((Term.var (Sum.inr 0) : Language.buchi.Term _) + 1) := by
      rw [realize_add_of hS, realize_one_of hS, Term.realize_var]
      change 1 ≤ x + 1
      omega
    have hx_term : 1 ≤ @Term.realize Language.buchi ℕ S _ (Sum.elim Empty.elim ![x, z])
        (Term.var (Sum.inr 0)) := hx1
    rw [realize_lcmFormula_of hb hS _ _ _ _ _ hx_term hadd1,
      realize_add_of hS, realize_add_of hS, realize_one_of hS]
    simp only [Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcop : Nat.Coprime x (x + 1) := by
      rw [Nat.coprime_comm, add_comm, Nat.coprime_add_self_left]
      exact Nat.coprime_one_left x
    rw [hcop.lcm_eq_mul]
    simp only [hx, false_and, false_or, hx1, true_and]
    rw [show x * (x + 1) = x ^ 2 + x by ring]
    exact Nat.add_right_cancel_iff

/-- First-order definability of squaring `t_z = t_x ^ 2` (`sqFormula`) in
`buchiExpStructure b` (`2 ≤ b`). -/
theorem realize_sqFormula {b : ℕ} (hb : 2 ≤ b) {α : Type*} {k : ℕ} (v : α → ℕ)
    (xs : Fin k → ℕ) (t_x t_z : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiExpStructure b) α k
        (sqFormula t_x t_z) v xs ↔
      @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_z =
        (@Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_x) ^ 2 :=
  realize_sqFormula_of hb (expLike_buchiExpStructure b) v xs t_x t_z

/-- First-order formula `mulFormula t_x t_y t_z` expressing `t_z = t_x * t_y` in
`buchiExpStructure b` (`2 ≤ b`). -/
def mulFormula {α : Type*} {k : ℕ} (t_x t_y t_z : Language.buchi.Term (α ⊕ Fin k)) :
    Language.buchi.BoundedFormula α k :=
  ((∃' (∃' (∃' (sqFormula &0 &3 ⊓ sqFormula &1 &4 ⊓ sqFormula (&0 + &1) &5 ⊓
      (((&2 : Language.buchi.Term (Empty ⊕ Fin 6)) + &2 + &3 + &4) =' &5)))) :
    Language.buchi.BoundedFormula Empty 3).relabel Empty.elim).substBound ![t_x, t_y, t_z]

/-- Definitional unfolding of `mulFormula`. -/
theorem mulFormula_def {α : Type*} {k : ℕ} (t_x t_y t_z : Language.buchi.Term (α ⊕ Fin k)) :
    mulFormula t_x t_y t_z =
      ((∃' (∃' (∃' (sqFormula &0 &3 ⊓ sqFormula &1 &4 ⊓ sqFormula (&0 + &1) &5 ⊓
          (((&2 : Language.buchi.Term (Empty ⊕ Fin 6)) + &2 + &3 + &4) =' &5)))) :
        Language.buchi.BoundedFormula Empty 3).relabel Empty.elim).substBound
          ![t_x, t_y, t_z] := by rfl

private lemma realize_mulFormula_of {b : ℕ} (hb : 2 ≤ b) {S : Language.buchi.Structure ℕ}
    (hS : ExpLike b S) {α : Type*} {k : ℕ} (v : α → ℕ) (xs : Fin k → ℕ)
    (t_x t_y t_z : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ S α k (mulFormula t_x t_y t_z) v xs ↔
      @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_x *
          @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_y =
        @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_z := by
  let _ : Language.buchi.Structure ℕ := S
  rw [mulFormula_def, realize_substEmpty3]
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_x = x
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_y = y
  generalize @Term.realize Language.buchi ℕ S _ (Sum.elim v xs) t_z = z
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_sqFormula_of hb hS, realize_add_of hS,
    fin_snoc_three, fin_snoc_four, fin_snoc_five, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  have h5 (a b c d e g : ℕ) : ![a, b, c, d, e, g] 5 = g := rfl
  constructor
  · rintro ⟨sx, sy, sxy, ⟨⟨rfl, rfl⟩, rfl⟩, heq⟩
    rw [h5] at heq
    nlinarith
  · rintro rfl
    refine ⟨x ^ 2, y ^ 2, (x + y) ^ 2, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
    rw [h5]
    ring

/-- First-order definability of multiplication `t_x * t_y = t_z` (`mulFormula`) in
`buchiExpStructure b` (`2 ≤ b`). -/
theorem realize_mulFormula {b : ℕ} (hb : 2 ≤ b) {α : Type*} {k : ℕ} (v : α → ℕ)
    (xs : Fin k → ℕ) (t_x t_y t_z : Language.buchi.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiExpStructure b) α k
        (mulFormula t_x t_y t_z) v xs ↔
      @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_x *
          @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_y =
        @Term.realize Language.buchi ℕ (buchiExpStructure b) _ (Sum.elim v xs) t_z :=
  realize_mulFormula_of hb (expLike_buchiExpStructure b) v xs t_x t_y t_z

/-! ### 3. Syntactic Interpretation of `theoryR` and Undecidability -/

/-- One-dimensional syntactic interpretation of `Language.arithmetic` inside `Language.buchi`
using `⊤` domain, syntactic equality, direct interpretations of `0, S(0), +`, `mulFormula` for
`*`, and `leFormula` for `≤`. -/
def buchiExpInterpretation : Language.buchi.SyntacticInterpretation Language.arithmetic where
  domFormula := ⊤
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula {m} f := match m, f with
    | 0, .inl .zero => (0 : Language.buchi.Term _) =' Term.var (Sum.inl (Sum.inr 0))
    | 0, .inl .one => (1 : Language.buchi.Term _) =' Term.var (Sum.inl (Sum.inr 0))
    | 2, .inl .add =>
      (Term.var (Sum.inl (Sum.inl 0)) + Term.var (Sum.inl (Sum.inl 1))) ='
        Term.var (Sum.inl (Sum.inr 0))
    | 2, .inl .mul =>
      mulFormula (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1)))
        (Term.var (Sum.inl (Sum.inr 0)))
    | _, .inr f => f.elim
  relFormula {m} R := match m, R with
    | _, .inl r => r.elim
    | 2, .inr .le => leFormula (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))

/-- Definitional unfolding of `buchiExpInterpretation`. -/
theorem buchiExpInterpretation_def :
    buchiExpInterpretation =
      { domFormula := ⊤
        eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
        funFormula := fun {m} f ↦ match m, f with
          | 0, .inl .zero => (0 : Language.buchi.Term _) =' Term.var (Sum.inl (Sum.inr 0))
          | 0, .inl .one => (1 : Language.buchi.Term _) =' Term.var (Sum.inl (Sum.inr 0))
          | 2, .inl .add =>
            (Term.var (Sum.inl (Sum.inl 0)) + Term.var (Sum.inl (Sum.inl 1))) ='
              Term.var (Sum.inl (Sum.inr 0))
          | 2, .inl .mul =>
            mulFormula (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1)))
              (Term.var (Sum.inl (Sum.inr 0)))
          | _, .inr f => f.elim
        relFormula := fun {m} R ↦ match m, R with
          | _, .inl r => r.elim
          | 2, .inr .le => leFormula (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) } := by
  rfl

/-- The domain formula of `buchiExpInterpretation` is `⊤`. -/
@[simp, grind =]
theorem buchiExpInterpretation_domFormula : buchiExpInterpretation.domFormula = ⊤ := by rfl

/-- The equality formula of `buchiExpInterpretation` is syntactic equality. -/
@[simp, grind =]
theorem buchiExpInterpretation_eqFormula :
    buchiExpInterpretation.eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) := by rfl

/-- The function formula of `buchiExpInterpretation` for `0`. -/
@[simp, grind =]
theorem buchiExpInterpretation_funFormula_zero :
    buchiExpInterpretation.funFormula FirstOrder.Arithmetic.zeroFunc =
      ((0 : Language.buchi.Term _) =' Term.var (Sum.inl (Sum.inr 0))) := by rfl

/-- The function formula of `buchiExpInterpretation` for `1`. -/
@[simp, grind =]
theorem buchiExpInterpretation_funFormula_one :
    buchiExpInterpretation.funFormula FirstOrder.Arithmetic.oneFunc =
      ((1 : Language.buchi.Term _) =' Term.var (Sum.inl (Sum.inr 0))) := by rfl

/-- The function formula of `buchiExpInterpretation` for `+`. -/
@[simp, grind =]
theorem buchiExpInterpretation_funFormula_add :
    buchiExpInterpretation.funFormula FirstOrder.Arithmetic.addFunc =
      ((Term.var (Sum.inl (Sum.inl 0)) + Term.var (Sum.inl (Sum.inl 1))) ='
        Term.var (Sum.inl (Sum.inr 0))) := by rfl

/-- The function formula of `buchiExpInterpretation` for `*`. -/
@[simp, grind =]
theorem buchiExpInterpretation_funFormula_mul :
    buchiExpInterpretation.funFormula FirstOrder.Arithmetic.mulFunc =
      mulFormula (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1)))
        (Term.var (Sum.inl (Sum.inr 0))) := by rfl

/-- The relation formula of `buchiExpInterpretation` for `≤`. -/
@[simp, grind =]
theorem buchiExpInterpretation_relFormula_le :
    buchiExpInterpretation.relFormula
        (Language.IsOrdered.leSymb : Language.arithmetic.Relations 2) =
      leFormula (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) := by rfl

private lemma interprets_buchiExp_of_expLike {b : ℕ} (hb : 2 ≤ b)
    {S : Language.buchi.Structure ℕ} (hS : ExpLike b S) :
    @SyntacticInterpretation.Interprets Language.buchi Language.arithmetic
      buchiExpInterpretation ℕ S ℕ inferInstance id := by
  let _ : Language.buchi.Structure ℕ := S
  refine ⟨fun n ↦ ⟨n, by simp, rfl⟩, fun {a₁ a₂} _ _ ↦ ?_, fun {m} f zs y _ _ ↦ ?_,
    fun {m} R zs _ ↦ ?_⟩
  · simp only [buchiExpInterpretation_eqFormula, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inl, Fin.cases_zero]
    rfl
  · rcases f with f | f
    · cases f with
      | zero =>
        simp only [show (Sum.inl semiringFunc.zero : Language.arithmetic.Functions 0) =
            FirstOrder.Arithmetic.zeroFunc from rfl,
          buchiExpInterpretation_funFormula_zero, BoundedFormula.realize_bdEqual,
          realize_zero_of hS, Term.realize_var, FirstOrder.Arithmetic.funMap_zero]
        rfl
      | one =>
        simp only [show (Sum.inl semiringFunc.one : Language.arithmetic.Functions 0) =
            FirstOrder.Arithmetic.oneFunc from rfl,
          buchiExpInterpretation_funFormula_one, BoundedFormula.realize_bdEqual,
          realize_one_of hS, Term.realize_var, FirstOrder.Arithmetic.funMap_one]
        rfl
      | add =>
        simp only [show (Sum.inl semiringFunc.add : Language.arithmetic.Functions 2) =
            FirstOrder.Arithmetic.addFunc from rfl,
          buchiExpInterpretation_funFormula_add, BoundedFormula.realize_bdEqual,
          realize_add_of hS, Term.realize_var, FirstOrder.Arithmetic.funMap_add]
        rfl
      | mul =>
        simp only [show (Sum.inl semiringFunc.mul : Language.arithmetic.Functions 2) =
            FirstOrder.Arithmetic.mulFunc from rfl,
          buchiExpInterpretation_funFormula_mul, realize_mulFormula_of hb hS, Term.realize_var,
          FirstOrder.Arithmetic.funMap_mul]
        rfl
    · exact f.elim
  · rcases R with R | R
    · exact R.elim
    · cases R
      change (buchiExpInterpretation.relFormula
          (Language.IsOrdered.leSymb : Language.arithmetic.Relations 2)).Realize zs _ ↔
        Structure.RelMap (Language.IsOrdered.leSymb : Language.arithmetic.Relations 2) (id ∘ zs)
      rw [buchiExpInterpretation_relFormula_le, realize_leFormula_of hS, Term.realize_var,
        Term.realize_var, FirstOrder.Arithmetic.relMap_le]
      rfl

/-- For every `b ≥ 2`, `buchiExpInterpretation` interprets standard arithmetic `ℕ` inside
`buchiExpStructure b` along `id`. -/
theorem interprets_buchiExpStructure {b : ℕ} (hb : 2 ≤ b) :
    @SyntacticInterpretation.Interprets Language.buchi Language.arithmetic
      buchiExpInterpretation ℕ (buchiExpStructure b) ℕ inferInstance id :=
  interprets_buchiExp_of_expLike hb (expLike_buchiExpStructure b)

private lemma completeTheory_interpretsVia_theoryR_of_interprets
    {S : Language.buchi.Structure ℕ}
    (J : @SyntacticInterpretation.Interprets Language.buchi Language.arithmetic
      buchiExpInterpretation ℕ S ℕ inferInstance id) :
    (@Language.completeTheory Language.buchi ℕ S).InterpretsVia
      FirstOrder.Arithmetic.theoryR buchiExpInterpretation := by
  let _ : Language.buchi.Structure ℕ := S
  refine ⟨fun σ hσ ↦ Theory.models_sentence_of_mem (Language.mem_completeTheory.mpr ?_),
    fun σ hσ ↦ Theory.models_sentence_of_mem (Language.mem_completeTheory.mpr ?_)⟩
  · exact ((SyntacticInterpretation.models_validityTheory_iff buchiExpInterpretation ℕ).mpr
      J.validIn).realize_of_mem σ hσ
  · rw [buchiExpInterpretation.realize_translateSentence_iff J σ]
    exact @Theory.realize_sentence_of_mem _ _ _ FirstOrder.Arithmetic.theoryR
      Nat.models_theoryR σ hσ

/-- For every `b ≥ 2`, the complete theory of `buchiExpStructure b` interprets
`FirstOrder.Arithmetic.theoryR` via `buchiExpInterpretation`. -/
theorem completeTheory_buchiExpStructure_interpretsVia_theoryR {b : ℕ} (hb : 2 ≤ b) :
    (@Language.completeTheory Language.buchi ℕ (buchiExpStructure b)).InterpretsVia
      FirstOrder.Arithmetic.theoryR buchiExpInterpretation :=
  completeTheory_interpretsVia_theoryR_of_interprets (interprets_buchiExpStructure hb)

/-- For every `b ≥ 2`, the complete theory of `buchiExpStructure b` interprets
`FirstOrder.Arithmetic.theoryR`. -/
theorem completeTheory_buchiExpStructure_interprets_theoryR {b : ℕ} (hb : 2 ≤ b) :
    (@Language.completeTheory Language.buchi ℕ (buchiExpStructure b)).Interprets
      FirstOrder.Arithmetic.theoryR :=
  ⟨buchiExpInterpretation, completeTheory_buchiExpStructure_interpretsVia_theoryR hb⟩

private lemma isUndecidable_completeTheory_of_interprets_theoryR
    (S : Language.buchi.Structure ℕ)
    (hI : (@Language.completeTheory Language.buchi ℕ S).Interprets
      FirstOrder.Arithmetic.theoryR) :
    (@Language.completeTheory Language.buchi ℕ S).IsUndecidable := by
  let _ : Language.buchi.Structure ℕ := S
  intro hdec
  have hre : (@Language.completeTheory Language.buchi ℕ S).IsRE :=
    hdec.isRE_of_isDeductivelyClosed (Theory.completeTheory_isDeductivelyClosed ℕ)
  exact Theory.not_isComplete_of_isRE_of_interprets_theoryR hre hI
    (@Language.completeTheory.isComplete Language.buchi ℕ S _)

/-- **Undecidability of Büchi Exponent Arithmetic**: for every base `b ≥ 2`, the complete
first-order theory $\mathrm{Th}(\langle \mathbb{N}, 0, S, +, v_b \rangle)$ is undecidable. -/
theorem isUndecidable_buchiExpTheory {b : ℕ} (hb : 2 ≤ b) :
    (@Language.completeTheory Language.buchi ℕ (buchiExpStructure b)).IsUndecidable :=
  isUndecidable_completeTheory_of_interprets_theoryR (buchiExpStructure b)
    (completeTheory_buchiExpStructure_interprets_theoryR hb)

/-- **Zero-convention irrelevance**: for any base `b ≥ 2` and any `S : Language.buchi.Structure ℕ`
interpreting `(0, S, +)` standardly and agreeing with `buchiExp b` on all positive arguments
`1 ≤ n` (regardless of the value chosen for $v_b(0)$, in particular $v_b(0) = 0$ or $v_b(0) = 1$),
`buchiExpInterpretation` interprets `ℕ` in `S`, and `Language.completeTheory ℕ S` is
undecidable. -/
theorem buchiExp_zero_convention_irrelevant {b : ℕ} (hb : 2 ≤ b)
    (S : Language.buchi.Structure ℕ)
    (h0 : S.funMap zeroFunc ![] = 0)
    (hsucc : ∀ x : ℕ, S.funMap succFunc ![x] = x + 1)
    (hadd : ∀ x y : ℕ, S.funMap addFunc ![x, y] = x + y)
    (hvp : ∀ n : ℕ, 1 ≤ n → S.funMap vpFunc ![n] = buchiExp b n) :
    @SyntacticInterpretation.Interprets Language.buchi Language.arithmetic
        buchiExpInterpretation ℕ S ℕ inferInstance id ∧
      (@Language.completeTheory Language.buchi ℕ S).IsUndecidable := by
  have hS : ExpLike b S := ⟨h0, hsucc, hadd, hvp⟩
  have J := interprets_buchiExp_of_expLike hb hS
  exact ⟨J, isUndecidable_completeTheory_of_interprets_theoryR S
    ⟨buchiExpInterpretation, completeTheory_interpretsVia_theoryR_of_interprets J⟩⟩

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Witness value `buchiExp 2 12 = 2`. -/
theorem buchiExp_two_twelve : buchiExp 2 12 = 2 := by
  rw [buchiExp_of_pos (by decide) (by decide)]; norm_num
  rw [buchiExp_of_pos (by decide) (by decide)]; norm_num
  rw [buchiExp_of_pos (by decide) (by decide)]; norm_num

/-- Witness value `buchiExp 2 0 = 1`. -/
theorem buchiExp_two_zero : buchiExp 2 0 = 1 := buchiExp_zero 2

/-- Concrete undecidability witness for base `b = 2`. -/
theorem isUndecidable_buchiExpTheory_two :
    (@Language.completeTheory Language.buchi ℕ (buchiExpStructure 2)).IsUndecidable :=
  isUndecidable_buchiExpTheory (b := 2) (by decide)

/-- Concrete undecidability witness for base `b = 2` under the $v_2(0) = 0$ convention. -/
theorem isUndecidable_buchiExpTheory_two_zero_convention :
    (@Language.completeTheory Language.buchi ℕ
      { funMap := fun {n} f xs ↦ match n, f with
          | 0, .zero => 0
          | 1, .succ => xs 0 + 1
          | 2, .add => xs 0 + xs 1
          | 1, .vp => if xs 0 = 0 then 0 else buchiExp 2 (xs 0)
        RelMap := fun {_} r _ ↦ r.elim }).IsUndecidable :=
  (buchiExp_zero_convention_irrelevant (b := 2) (by decide) _ rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    fun n hn ↦ by simp [Nat.pos_iff_ne_zero.mp hn]).2

end FirstOrder.Buchi
