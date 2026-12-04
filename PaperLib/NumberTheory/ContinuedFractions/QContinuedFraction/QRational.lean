module

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.ContinuedFractions.ReducedMatrix
public import PaperLib.NumberTheory.ContinuedFractions.QContinuedFraction.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Canonical $q$-Rational Power Series and Exact Pole-Radius Characterization

Constructs the canonical even-length regular continued fraction `PaperLib.GenContFract.regCFList
r`, the
canonical $q$-rational formal power series `PaperLib.QAnalogue.qRatSeries r : ℤ⟦X⟧`,
and its complex radius
of convergence `PaperLib.QAnalogue.qRatRadius r : ℝ≥0∞` for every rational number $r \ge 1$,
establishing
parity uniqueness, expansion-independence across all regular and negative continued fraction
representations, analytic agreement with `[a₁, \ldots, a_{2m}]_q$ on the disc of convergence, and
the exact pole-radius characterization identifying `qRatRadius r` with the minimum modulus among
complex zeros of the continuant denominator polynomial `PaperLib.GenContFract.qNegCFDen`.

## Main declarations

- `PaperLib.GenContFract.regCFList`, `PaperLib.GenContFract.regCFList_def`,
  `PaperLib.GenContFract.regCFList_one`,
  `PaperLib.GenContFract.regCFList_ne_nil`, `PaperLib.GenContFract.one_le_of_mem_regCFList`,
  `PaperLib.GenContFract.regCFVal_regCFList`, `PaperLib.GenContFract.regCFList_even`,
  `PaperLib.GenContFract.regCFVal_injective_of_same_parity`,
  `PaperLib.GenContFract.regCFList_unique`,
  `PaperLib.GenContFract.regCFList_eq_iff`: canonical even-length regular continued fraction of $r
  \ge 1$
  and parity uniqueness.
- `PaperLib.QAnalogue.qRatSeries`, `PaperLib.QAnalogue.qRatSeries_def`,
  `PaperLib.QAnalogue.qRatSeries_one`,
  `PaperLib.QAnalogue.isUnit_coe_qNegCFDen`, `PaperLib.QAnalogue.qRatSeries_mul_qNegCFDen`,
  `PaperLib.QAnalogue.qRatSeries_eq_div_of_regCF`,
  `PaperLib.QAnalogue.qRatSeries_eq_div_of_negCF`: canonical
  $q$-rational power series in `ℤ⟦X⟧` and well-definedness across regular and negative expansions.
- `PaperLib.QAnalogue.qRatRadius`, `PaperLib.QAnalogue.qRatRadius_def`,
  `PaperLib.QAnalogue.qRatRadius_one`,
  `PaperLib.QAnalogue.qRatRadius_pos`: complex radius of convergence and strict positivity for $r
  \ge 1$.
- `PaperLib.QAnalogue.qRatRadius_le_of_aeval_eq_zero`,
  `PaperLib.QAnalogue.qRatSeries_evalAt_eq_div`,
  `PaperLib.QAnalogue.qRatSeries_evalAt_real_nonneg_eq_qRegCFVal`,
  `PaperLib.QAnalogue.qRatSeries_evalAt_eq_qRegCFVal`,
  `PaperLib.QAnalogue.le_qRatRadius_of_aeval_ne_zero`,
  `PaperLib.QAnalogue.qRatRadius_eq_iInf_roots`: upper/lower pole bounds,
  analytic evaluation identities,
  and exact root-modulus infimum characterization.
-/

public section

open QAnalogue GenContFract

namespace PaperLib.GenContFract

/-! ### 1. Canonical even-length regular continued fraction of a rational `r ≥ 1` -/

section RegCFList

/-- Canonical regular continued-fraction list of `r : ℚ`: `[1]` at `r = 1`, the unique even-length
positive list for `1 < r`, and `[]` otherwise. -/
@[expose] def regCFList (r : ℚ) : List ℕ :=
  if 1 < r then normalizeEven ((oddRegularCF r).map Int.toNat)
  else if r = 1 then [1]
  else []

/-- Defining equation for `PaperLib.GenContFract.regCFList`. -/
lemma regCFList_def (r : ℚ) :
    regCFList r =
      if 1 < r then normalizeEven ((oddRegularCF r).map Int.toNat)
      else if r = 1 then [1]
      else [] := rfl

@[simp, grind =] lemma regCFList_one : regCFList 1 = [1] := by simp [regCFList_def]

private lemma oddRegularCF_pos_of_one_lt {r : ℚ} (hr : 1 < r) :
    ∀ x ∈ oddRegularCF r, 1 ≤ x := by
  have hodd := isOddRegularCF_oddRegularCF r
  have heval := evalCF_oddRegularCF r
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have hne_odd : oddRegularCF r ≠ [] := fun h0 ↦ by
      obtain ⟨k, hk⟩ := hodd.1; rw [h0, List.length_nil] at hk; omega
    rcases List.exists_cons_of_ne_nil hne_odd with ⟨a₀, tl, hl⟩
    have h0 : (oddRegularCF r)[0]'hi = a₀ := by simp [hl]
    rw [h0]
    cases tl with
    | nil =>
      rw [hl] at heval
      simp only [List.map_cons, List.map_nil, evalCF_singleton] at heval
      have : (1 : ℚ) < a₀ := heval ▸ hr
      exact_mod_cast (by exact_mod_cast this : (1 : ℤ) < a₀).le
    | cons b₀ rest =>
      cases rest with
      | nil =>
        obtain ⟨k, hk⟩ := hodd.1; rw [hl] at hk
        simp only [List.length_cons, List.length_nil] at hk; omega
      | cons c₀ tl' =>
        have hpos_tl : ∀ y ∈ b₀ :: c₀ :: tl', 0 < y := fun y hy ↦ by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          have := hodd.2 (j + 1) (by rw [hl]; simp at hj ⊢; omega) (by omega)
          simpa [hl] using this
        have hc₀ : 0 < evalCF ((c₀ :: tl').map (Int.cast : ℤ → ℚ)) :=
          evalCF_pos_of_pos (by simp) fun y hy ↦ hpos_tl y (List.mem_cons_of_mem b₀ hy)
        have hb₀ : (1 : ℚ) ≤ b₀ := by exact_mod_cast hpos_tl b₀ List.mem_cons_self
        simp only [List.map_cons] at hc₀
        have hb_gt : (1 : ℚ) < evalCF ((b₀ :: c₀ :: tl').map (Int.cast : ℤ → ℚ)) := by
          simp only [List.map_cons, evalCF_cons_cons]; linarith [inv_pos.mpr hc₀]
        rw [hl] at heval
        simp only [List.map_cons, evalCF_cons_cons] at heval hb_gt
        have hlt : r < (a₀ : ℚ) + 1 := by
          rw [← heval]; linarith [(inv_lt_one₀ (by linarith)).mpr hb_gt]
        have : (0 : ℤ) < a₀ := by exact_mod_cast (by linarith : (0 : ℚ) < a₀)
        omega
  · exact hodd.2 i hi hi0

private lemma oddRegularCF_toNat_cast {r : ℚ} (hr : 1 < r) :
    ((oddRegularCF r).map Int.toNat).map (Nat.cast : ℕ → ℚ) =
      (oddRegularCF r).map (Int.cast : ℤ → ℚ) := by
  rw [List.map_map]
  refine List.map_congr_left fun x hx ↦ ?_
  have hx1 : 1 ≤ x := oddRegularCF_pos_of_one_lt hr x hx
  simp only [Function.comp_def]
  exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ x)

/-- `PaperLib.GenContFract.regCFList r` is nonempty for every `r ≥ 1`. -/
lemma regCFList_ne_nil {r : ℚ} (hr : 1 ≤ r) : regCFList r ≠ [] := by
  rw [regCFList_def]
  by_cases hlt : 1 < r
  · rw [ite_eq_left hlt]
    refine normalizeEven_ne_nil ?_
    have hodd := isOddRegularCF_oddRegularCF r
    intro h0; have hlen := congrArg List.length h0; rcases hodd.1 with ⟨k, hk⟩; simp [hk] at hlen
  · have hr1 : r = 1 := by linarith
    subst hr1; simp

/-- Every entry of `PaperLib.GenContFract.regCFList r` is at least `1` when `r ≥ 1`. -/
lemma one_le_of_mem_regCFList {r : ℚ} (hr : 1 ≤ r) : ∀ x ∈ regCFList r, 1 ≤ x := by
  rw [regCFList_def]
  by_cases hlt : 1 < r
  · rw [ite_eq_left hlt]
    refine one_le_of_mem_normalizeEven fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have := oddRegularCF_pos_of_one_lt hlt y hy; omega
  · have hr1 : r = 1 := by linarith
    subst hr1; simp

/-- `PaperLib.GenContFract.regCFList r` evaluates to `r` for every `r ≥ 1`. -/
lemma regCFVal_regCFList {r : ℚ} (hr : 1 ≤ r) : regCFVal (regCFList r) = r := by
  rw [regCFList_def]
  by_cases hlt : 1 < r
  · rw [ite_eq_left hlt]
    have hpos : ∀ x ∈ (oddRegularCF r).map Int.toNat, 1 ≤ x := fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have := oddRegularCF_pos_of_one_lt hlt y hy; omega
    have hq := qRegCFValAux_normalizeEven (1 : ℚ) 1 hpos
    have hr1 : qRegCFValAux (1 : ℚ) 1 ((oddRegularCF r).map Int.toNat) =
        regCFVal ((oddRegularCF r).map Int.toNat) := by
      simpa [qRegCFVal_def] using qRegCFVal_one_rat ((oddRegularCF r).map Int.toNat)
    have hr2 : qRegCFValAux (1 : ℚ) 1 (normalizeEven ((oddRegularCF r).map Int.toNat)) =
        regCFVal (normalizeEven ((oddRegularCF r).map Int.toNat)) := by
      simpa [qRegCFVal_def] using qRegCFVal_one_rat (normalizeEven ((oddRegularCF r).map Int.toNat))
    rw [← hr2, hq, hr1, regCFVal_eq_evalCF, oddRegularCF_toNat_cast hlt, evalCF_oddRegularCF]
  · have hr1 : r = 1 := by linarith
    subst hr1; simp

/-- `PaperLib.GenContFract.regCFList r` has even length for every `r > 1`. -/
lemma regCFList_even {r : ℚ} (hr : 1 < r) : Even (regCFList r).length := by
  rw [regCFList_def, ite_eq_left hr]
  have hne : (oddRegularCF r).map Int.toNat ≠ [] := by
    have hodd := isOddRegularCF_oddRegularCF r
    intro h0; have hlen := congrArg List.length h0; rcases hodd.1 with ⟨k, hk⟩; simp [hk] at hlen
  have hne1 : (oddRegularCF r).map Int.toNat ≠ [1] := fun h0 ↦ by
    have hev := evalCF_oddRegularCF r
    rw [← oddRegularCF_toNat_cast hr, h0] at hev
    simp at hev; linarith
  exact even_length_normalizeEven hne hne1

private lemma regCFVal_floor_cases :
    ∀ {a : List ℕ}, a ≠ [] → (∀ x ∈ a, 1 ≤ x) →
      (∃ x, a = [x] ∧ regCFVal a = x) ∨
      (∃ x y, a = [x, y] ∧ y = 1 ∧ regCFVal a = (x + 1 : ℕ)) ∨
      (∃ x rest, a = x :: rest ∧ rest ≠ [] ∧ (x : ℚ) < regCFVal a ∧ regCFVal a < x + 1)
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => Or.inl ⟨x, rfl, by simp⟩
  | [x, y], _, hpos => by
    have hy : 1 ≤ y := hpos y (by simp)
    rcases eq_or_lt_of_le hy with rfl | hy2
    · exact Or.inr (Or.inl ⟨x, 1, rfl, rfl, by simp⟩)
    · refine Or.inr (Or.inr ⟨x, [y], rfl, by simp, ?_⟩)
      have hyq : (2 : ℚ) ≤ y := by exact_mod_cast hy2
      rw [regCFVal_cons_cons, regCFVal_singleton]
      exact ⟨by linarith [inv_pos.mpr (by linarith : (0 : ℚ) < y)],
        by linarith [(inv_lt_one₀ (by linarith)).mpr (by linarith : (1 : ℚ) < y)]⟩
  | x :: y :: z :: rest, _, hpos => by
    have hpos_yz : ∀ t ∈ y :: z :: rest, 1 ≤ t := fun t ht ↦ hpos t (List.mem_cons_of_mem x ht)
    have hz1 : (1 : ℚ) ≤ regCFVal (z :: rest) := by
      rcases regCFVal_floor_cases (List.cons_ne_nil z rest)
          (fun t ht ↦ hpos_yz t (List.mem_cons_of_mem y ht)) with
        ⟨u, h0, hu⟩ | ⟨u, v, _h0, _, hu⟩ | ⟨u, tl, h0, _, hlo, _⟩
      · rw [hu]
        have hu1 : 1 ≤ u := by rw [h0] at hpos_yz; exact hpos_yz u (by simp)
        exact_mod_cast hu1
      · rw [hu]; exact_mod_cast (by omega : 1 ≤ u + 1)
      · have hu1 : 1 ≤ u := by rw [h0] at hpos_yz; exact hpos_yz u (by simp)
        linarith [(by exact_mod_cast hu1 : (1 : ℚ) ≤ u)]
    have hy : (1 : ℚ) ≤ y := by exact_mod_cast hpos_yz y List.mem_cons_self
    have hyz : 1 < regCFVal (y :: z :: rest) := by
      rw [regCFVal_cons_cons]
      linarith [inv_pos.mpr (by linarith : (0 : ℚ) < regCFVal (z :: rest))]
    refine Or.inr (Or.inr ⟨x, y :: z :: rest, rfl, by simp, ?_⟩)
    rw [regCFVal_cons_cons]
    exact ⟨by linarith [inv_pos.mpr (by linarith : (0 : ℚ) < regCFVal (y :: z :: rest))],
      by linarith [(inv_lt_one₀ (by linarith)).mpr hyz]⟩

/-- **Uniqueness of positive regular continued fractions of fixed parity** (including all
even-length lists). -/
theorem regCFVal_injective_of_same_parity (a₁ a₂ : List ℕ) (h1 : a₁ ≠ []) (h2 : a₂ ≠ [])
    (hpar : Even a₁.length ↔ Even a₂.length) (hp1 : ∀ x ∈ a₁, 1 ≤ x) (hp2 : ∀ x ∈ a₂, 1 ≤ x)
    (heq : regCFVal a₁ = regCFVal a₂) : a₁ = a₂ := by
  induction hn : a₁.length using Nat.strong_induction_on generalizing a₁ a₂ with
  | ind n ih =>
    rcases regCFVal_floor_cases h1 hp1 with ⟨x₁, rfl, hv1⟩ | ⟨x₁, y₁, rfl, rfl, hv1⟩ |
        ⟨x₁, r₁, rfl, hr1, hlo1, hhi1⟩
    · rcases regCFVal_floor_cases h2 hp2 with ⟨x₂, rfl, hv2⟩ | ⟨x₂, y₂, rfl, rfl, _hv2⟩ |
          ⟨x₂, r₂, rfl, _, hlo2, hhi2⟩
      · have : x₁ = x₂ := by exact_mod_cast hv1.symm.trans (heq.trans hv2)
        rw [this]
      · simp at hpar
      · have h1' : (x₂ : ℤ) < x₁ := by exact_mod_cast (hv1 ▸ heq ▸ hlo2)
        have h2' : (x₁ : ℤ) < x₂ + 1 := by exact_mod_cast (hv1 ▸ heq ▸ hhi2)
        omega
    · rcases regCFVal_floor_cases h2 hp2 with ⟨x₂, rfl, _⟩ | ⟨x₂, y₂, rfl, rfl, hv2⟩ |
          ⟨x₂, r₂, rfl, _, hlo2, hhi2⟩
      · simp at hpar
      · have : x₁ + 1 = x₂ + 1 := by exact_mod_cast hv1.symm.trans (heq.trans hv2)
        rw [show x₁ = x₂ by omega]
      · have h1' : (x₂ : ℤ) < x₁ + 1 := by exact_mod_cast (hv1 ▸ heq ▸ hlo2)
        have h2' : (x₁ + 1 : ℤ) < x₂ + 1 := by exact_mod_cast (hv1 ▸ heq ▸ hhi2)
        omega
    · rcases regCFVal_floor_cases h2 hp2 with ⟨x₂, rfl, hv2⟩ | ⟨x₂, y₂, rfl, rfl, hv2⟩ |
          ⟨x₂, r₂, rfl, hr2, hlo2, hhi2⟩
      · have h1' : (x₁ : ℤ) < x₂ := by exact_mod_cast (hv2 ▸ heq.symm ▸ hlo1)
        have h2' : (x₂ : ℤ) < x₁ + 1 := by exact_mod_cast (hv2 ▸ heq.symm ▸ hhi1)
        omega
      · have h1' : (x₁ : ℤ) < x₂ + 1 := by exact_mod_cast (hv2 ▸ heq.symm ▸ hlo1)
        have h2' : (x₂ + 1 : ℤ) < x₁ + 1 := by exact_mod_cast (hv2 ▸ heq.symm ▸ hhi1)
        omega
      · have hx : x₁ = x₂ := by
          have h1' : (x₁ : ℤ) < x₂ + 1 := by exact_mod_cast hlo1.trans (heq ▸ hhi2)
          have h2' : (x₂ : ℤ) < x₁ + 1 := by exact_mod_cast hlo2.trans (heq.symm ▸ hhi1)
          omega
        subst hx
        rcases List.exists_cons_of_ne_nil hr1 with ⟨y₁, tl₁, rfl⟩
        rcases List.exists_cons_of_ne_nil hr2 with ⟨y₂, tl₂, rfl⟩
        rw [regCFVal_cons_cons, regCFVal_cons_cons] at heq
        have htail : regCFVal (y₁ :: tl₁) = regCFVal (y₂ :: tl₂) := inv_injective (by linarith)
        rw [show (x₁ :: y₁ :: tl₁).length = (y₁ :: tl₁).length + 1 from rfl,
          show (x₁ :: y₂ :: tl₂).length = (y₂ :: tl₂).length + 1 from rfl,
          Nat.even_add_one, Nat.even_add_one, not_iff_not] at hpar
        rw [ih (y₁ :: tl₁).length (by simp [← hn]) (y₁ :: tl₁) (y₂ :: tl₂) hr1 hr2 hpar
          (fun t ht ↦ hp1 t (List.mem_cons_of_mem x₁ ht))
          (fun t ht ↦ hp2 t (List.mem_cons_of_mem x₁ ht)) htail rfl]

/-- **Uniqueness of the even-length regular continued fraction**: any nonempty even-length list
`a` of positive integers equals `regCFList (regCFVal a)`. -/
theorem regCFList_unique {a : List ℕ} (hev : Even a.length) (hne : a ≠ [])
    (hpos : ∀ x ∈ a, 1 ≤ x) : a = regCFList (regCFVal a) := by
  have hr : 1 < regCFVal a := one_lt_regCFVal_of_even_pos hev hne hpos
  exact regCFVal_injective_of_same_parity a (regCFList (regCFVal a)) hne
    (regCFList_ne_nil hr.le) (iff_of_true hev (regCFList_even hr)) hpos
    (one_le_of_mem_regCFList hr.le) (regCFVal_regCFList hr.le).symm

/-- Characterization of `PaperLib.GenContFract.regCFList r = a` for `1 < r`. -/
theorem regCFList_eq_iff {r : ℚ} (hr : 1 < r) {a : List ℕ} :
    regCFList r = a ↔ Even a.length ∧ a ≠ [] ∧ (∀ x ∈ a, 1 ≤ x) ∧ regCFVal a = r :=
  ⟨fun h ↦ h ▸ ⟨regCFList_even hr, regCFList_ne_nil hr.le, one_le_of_mem_regCFList hr.le,
      regCFVal_regCFList hr.le⟩,
    fun ⟨hev, hne, hpos, hval⟩ ↦ hval ▸ (regCFList_unique hev hne hpos).symm⟩

end RegCFList

end PaperLib.GenContFract

namespace PaperLib.QAnalogue

/-! ### 2. Canonical $q$-rational power series and exact pole-radius characterization -/

section QRatSeries

open scoped Polynomial PowerSeries ENNReal NNReal

/-- Canonical $q$-rational formal power series `[r]_q ∈ ℤ⟦X⟧` for a rational number `r ≥ 1`
(defined as `1` at `r = 1`, and `N / D` from `regToNeg (regCFList r)` for `r > 1`). -/
@[expose] noncomputable def qRatSeries (r : ℚ) : ℤ⟦X⟧ :=
  if r = 1 then 1
  else
    let c := GenContFract.regToNeg (GenContFract.regCFList r)
    (GenContFract.qNegCFNum c : ℤ⟦X⟧) * Ring.inverse (GenContFract.qNegCFDen c : ℤ⟦X⟧)

/-- Defining equation for `PaperLib.QAnalogue.qRatSeries`. -/
lemma qRatSeries_def (r : ℚ) :
    qRatSeries r =
      if r = 1 then 1
      else
        let c := GenContFract.regToNeg (GenContFract.regCFList r)
        (GenContFract.qNegCFNum c : ℤ⟦X⟧) * Ring.inverse (GenContFract.qNegCFDen c : ℤ⟦X⟧) :=
  rfl

@[simp, grind =] lemma qRatSeries_one : qRatSeries 1 = 1 := by simp [qRatSeries_def]

private lemma regToNeg_regCFList_spec {r : ℚ} (hr : 1 < r) :
    GenContFract.regToNeg (GenContFract.regCFList r) ≠ [] ∧
      ∀ x ∈ GenContFract.regToNeg (GenContFract.regCFList r), 2 ≤ x := by
  have hne := GenContFract.regCFList_ne_nil hr.le
  have hpos := GenContFract.one_le_of_mem_regCFList hr.le
  have hne1 : GenContFract.regCFList r ≠ [1] := fun h ↦ by
    have hval := GenContFract.regCFVal_regCFList hr.le
    rw [h] at hval; simp only [GenContFract.regCFVal_singleton, Nat.cast_one] at hval; linarith
  exact ⟨GenContFract.regToNeg_ne_nil hne hpos, GenContFract.two_le_of_mem_regToNeg hne hne1 hpos⟩

/-- Invertibility of `(qNegCFDen c : ℤ⟦X⟧)` in `ℤ⟦X⟧` whenever `c = [1]` or `∀ x ∈ c, 2 ≤ x`. -/
lemma isUnit_coe_qNegCFDen {c : List ℕ} (hc : c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) :
    IsUnit (GenContFract.qNegCFDen c : ℤ⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    GenContFract.qNegCFDen_coeff_zero hc]
  exact isUnit_one

/-- Denominator-cleared identity `qRatSeries r * D = N` in `ℤ⟦X⟧` for `1 < r`. -/
theorem qRatSeries_mul_qNegCFDen {r : ℚ} (hr : 1 < r) :
    qRatSeries r * (GenContFract.qNegCFDen (GenContFract.regToNeg (GenContFract.regCFList r)) :
      ℤ⟦X⟧) =
      (GenContFract.qNegCFNum (GenContFract.regToNeg (GenContFract.regCFList r)) : ℤ⟦X⟧) := by
  rw [qRatSeries_def, ite_eq_right hr.ne']
  dsimp only
  have hu := isUnit_coe_qNegCFDen (Or.inr (regToNeg_regCFList_spec hr))
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

/-- Expression of `PaperLib.QAnalogue.qRatSeries r` from any positive regular continued fraction
`a` of
`r`. -/
theorem qRatSeries_eq_div_of_regCF {r : ℚ} {a : List ℕ} (ha : a ≠ []) (hpos : ∀ x ∈ a, 1 ≤ x)
    (hval : GenContFract.regCFVal a = r) :
    qRatSeries r =
      (GenContFract.qNegCFNum (GenContFract.regToNeg a) : ℤ⟦X⟧) *
        Ring.inverse (GenContFract.qNegCFDen (GenContFract.regToNeg a) : ℤ⟦X⟧) := by
  by_cases h1 : a = [1]
  · subst h1
    have hr1 : r = 1 := by simpa using hval.symm
    subst hr1; simp
  · have ha_ev : Even (GenContFract.normalizeEven a).length :=
      GenContFract.even_length_normalizeEven ha h1
    have ha_ne : GenContFract.normalizeEven a ≠ [] := GenContFract.normalizeEven_ne_nil ha
    have ha_pos : ∀ x ∈ GenContFract.normalizeEven a, 1 ≤ x :=
      GenContFract.one_le_of_mem_normalizeEven hpos
    have ha_val : GenContFract.regCFVal (GenContFract.normalizeEven a) = r := by
      have hq := GenContFract.qRegCFValAux_normalizeEven (1 : ℚ) 1 hpos
      have hr1 : GenContFract.qRegCFValAux (1 : ℚ) 1 a = GenContFract.regCFVal a := by
        simpa [GenContFract.qRegCFVal_def] using GenContFract.qRegCFVal_one_rat a
      have hr2 : GenContFract.qRegCFValAux (1 : ℚ) 1 (GenContFract.normalizeEven a) =
          GenContFract.regCFVal (GenContFract.normalizeEven a) := by
        simpa [GenContFract.qRegCFVal_def] using
          GenContFract.qRegCFVal_one_rat (GenContFract.normalizeEven a)
      rw [← hr2, hq, hr1, hval]
    have huniq := GenContFract.regCFList_unique ha_ev ha_ne ha_pos
    rw [ha_val] at huniq
    have hr1 : 1 < r := ha_val ▸ GenContFract.one_lt_regCFVal_of_even_pos ha_ev ha_ne ha_pos
    rw [qRatSeries_def, ite_eq_right hr1.ne']
    dsimp only
    rw [GenContFract.regToNeg_def, ← huniq, GenContFract.regToNeg_def,
      GenContFract.normalizeEven_eq_self_of_even ha_ev]

/-- Expression of `PaperLib.QAnalogue.qRatSeries r` from any negative continued fraction `c` of `r`
with
`c = [1]` or all entries `≥ 2`. -/
theorem qRatSeries_eq_div_of_negCF {r : ℚ} {c : List ℕ}
    (hc : c = [1] ∨ (c ≠ [] ∧ ∀ x ∈ c, 2 ≤ x)) (hval : GenContFract.negCFVal c = r) :
    qRatSeries r =
      (GenContFract.qNegCFNum c : ℤ⟦X⟧) * Ring.inverse (GenContFract.qNegCFDen c : ℤ⟦X⟧) := by
  rcases hc with rfl | ⟨hne, hge⟩
  · have hr1 : r = 1 := by simpa using hval.symm
    subst hr1; simp
  · have hreal : 1 < GenContFract.negCFVal c := by
      have h := GenContFract.real_nonneg_aeval_qNegCFDen_le_qNegCFNum (q := (1 : ℝ)) zero_le_one
        hne hge
      have hq := GenContFract.qNegCFVal_eq_aeval_div (1 : ℝ) hne fun t ht hs ↦
        (GenContFract.real_nonneg_aeval_qNegCFDen_le_qNegCFNum zero_le_one ht
          fun x hx ↦ hge x (hs.mem hx)).1.ne'
      rw [GenContFract.qNegCFVal_one] at hq
      have hlt : 1 < (GenContFract.negCFVal c : ℝ) := by
        rw [hq, one_lt_div h.1]; exact h.2.2 zero_lt_one
      exact_mod_cast hlt
    have hr1 : 1 < r := hval ▸ hreal
    have huniq := GenContFract.eq_regToNeg_of_regCFVal_eq_negCFVal (GenContFract.regCFList_even hr1)
      (GenContFract.one_le_of_mem_regCFList hr1.le) hge
      ((GenContFract.regCFVal_regCFList hr1.le).trans hval.symm)
    rw [qRatSeries_def, ite_eq_right hr1.ne']
    dsimp only; rw [← huniq]

/-- Radius of convergence of the complex power series `(qRatSeries r).map (Int.castRingHom ℂ)`. -/
@[expose] noncomputable def qRatRadius (r : ℚ) : ℝ≥0∞ :=
  ((qRatSeries r).map (Int.castRingHom ℂ)).radius

/-- Defining equation for `PaperLib.QAnalogue.qRatRadius`. -/
lemma qRatRadius_def (r : ℚ) :
    qRatRadius r = ((qRatSeries r).map (Int.castRingHom ℂ)).radius := rfl

@[simp, grind =] lemma qRatRadius_one : qRatRadius 1 = ⊤ := by
  simp [qRatRadius_def]

private lemma map_qRatSeries_complex_eq {r : ℚ} (hr : 1 < r) :
    let c := GenContFract.regToNeg (GenContFract.regCFList r)
    let Dℂ := (GenContFract.qNegCFDen c).map (Int.castRingHom ℂ)
    let Nℂ := (GenContFract.qNegCFNum c).map (Int.castRingHom ℂ)
    ((qRatSeries r).map (Int.castRingHom ℂ)) =
      (Nℂ : ℂ⟦X⟧) * PowerSeries.invOfUnit (Dℂ : ℂ⟦X⟧) 1 := by
  intro c Dℂ Nℂ
  have hc := regToNeg_regCFList_spec hr
  have hunit := isUnit_coe_qNegCFDen (Or.inr hc)
  have hmul : (GenContFract.qNegCFDen c : ℤ⟦X⟧) *
      Ring.inverse (GenContFract.qNegCFDen c : ℤ⟦X⟧) = 1 := Ring.mul_inverse_cancel _ hunit
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hmul
  rw [map_mul, map_one, ← Polynomial.polynomial_map_coe] at hmap
  have hconst : PowerSeries.constantCoeff (Dℂ : ℂ⟦X⟧) = ((1 : ℂˣ) : ℂ) := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_map,
      GenContFract.qNegCFDen_coeff_zero (Or.inr hc), map_one, Units.val_one]
  have hinv_eq : (Ring.inverse (GenContFract.qNegCFDen c : ℤ⟦X⟧)).map (Int.castRingHom ℂ) =
      PowerSeries.invOfUnit (Dℂ : ℂ⟦X⟧) 1 := by
    calc
      (Ring.inverse (GenContFract.qNegCFDen c : ℤ⟦X⟧)).map (Int.castRingHom ℂ)
          = (PowerSeries.invOfUnit (Dℂ : ℂ⟦X⟧) 1 * (Dℂ : ℂ⟦X⟧)) *
              (Ring.inverse (GenContFract.qNegCFDen c : ℤ⟦X⟧)).map (Int.castRingHom ℂ) := by
            rw [PowerSeries.invOfUnit_mul _ _ hconst, one_mul]
      _ = PowerSeries.invOfUnit (Dℂ : ℂ⟦X⟧) 1 := by rw [mul_assoc, hmap, mul_one]
  rw [qRatSeries_def, ite_eq_right hr.ne']
  dsimp only
  rw [map_mul, ← Polynomial.polynomial_map_coe, hinv_eq]

private lemma qRatSeries_map_complex_onOpenDisc_pos {r : ℚ} (hr : 1 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ((qRatSeries r).map (Int.castRingHom ℂ)).OnOpenDisc δ := by
  set c := GenContFract.regToNeg (GenContFract.regCFList r)
  set Dℂ := (GenContFract.qNegCFDen c).map (Int.castRingHom ℂ)
  set Nℂ := (GenContFract.qNegCFNum c).map (Int.castRingHom ℂ)
  set C : ℝ := 1 + ∑ i ∈ Dℂ.support, ‖Dℂ.coeff i‖
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C⁻¹, inv_pos.mpr hCpos, ?_⟩
  rw [map_qRatSeries_complex_eq hr]
  refine (PowerSeries.onOpenDisc_coe Nℂ).mul ?_
  refine PowerSeries.HasGaussNorm.onOpenDisc ⟨1, fun x hx ↦ ?_⟩
  rcases hx with ⟨k, rfl⟩
  have hle : ‖PowerSeries.coeff k (PowerSeries.invOfUnit (Dℂ : ℂ⟦X⟧) 1)‖ ≤ C ^ k := by
    simpa [C] using PowerSeries.norm_coeff_invOfUnit_coe_le Dℂ 1 k
  calc
    ‖PowerSeries.coeff k (PowerSeries.invOfUnit (Dℂ : ℂ⟦X⟧) 1)‖ * (C⁻¹) ^ k
        ≤ C ^ k * (C⁻¹) ^ k := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (C * C⁻¹) ^ k := (mul_pow C C⁻¹ k).symm
    _ = 1 := by rw [mul_inv_cancel₀ hCpos.ne', one_pow]

/-- Positivity of `PaperLib.QAnalogue.qRatRadius r` for all `r ≥ 1`. -/
theorem qRatRadius_pos {r : ℚ} (hr : 1 ≤ r) : 0 < qRatRadius r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · obtain ⟨δ, hδpos, hdisc⟩ := qRatSeries_map_complex_onOpenDisc_pos hlt
    have hres : ((qRatSeries r).map (Int.castRingHom ℂ)).IsRestricted (δ / 2) :=
      hdisc.isRestricted (by rw [abs_of_pos (half_pos hδpos)]; exact half_lt_self hδpos)
    exact lt_of_lt_of_le (eNorm_pos.mpr (half_pos hδpos).ne')
      (PowerSeries.le_radius_of_isRestricted hres)

private lemma aeval_complex_map_intCast (p : ℤ[X]) (z : ℂ) :
    (p.map (Int.castRingHom ℂ)).eval z = Polynomial.aeval z p := by
  rw [Polynomial.eval_map, Polynomial.aeval_def, RingHom.eq_intCast' (algebraMap ℤ ℂ)]

private lemma qRatSeries_evalAt_mul_aeval_eq {r : ℚ} (hr : 1 < r) {z : ℂ}
    (hz : ‖z‖ₑ < qRatRadius r) :
    (qRatSeries r).evalAt z *
        Polynomial.aeval z
          (GenContFract.qNegCFDen (GenContFract.regToNeg (GenContFract.regCFList r))) =
      Polynomial.aeval z
        (GenContFract.qNegCFNum (GenContFract.regToNeg (GenContFract.regCFList r))) := by
  set c := GenContFract.regToNeg (GenContFract.regCFList r)
  set fℂ : ℂ⟦X⟧ := (qRatSeries r).map (Int.castRingHom ℂ)
  obtain ⟨s, hzs, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hz
  have hf_disc : fℂ.OnOpenDisc (s : ℝ) :=
    PowerSeries.onOpenDisc_iff.mpr fun t ht hts ↦
      PowerSeries.isRestricted_of_lt_radius <| by
        have ht_nn : ‖t‖₊ < s := by
          rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos ht]
          exact hts
        rw [eNorm_eq_nnNorm]
        exact (ENNReal.coe_lt_coe.mpr ht_nn).trans hs
  have hz_lt : ‖z‖ < (s : ℝ) := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hzs
    simpa using hzs
  have hmulℂ := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (qRatSeries_mul_qNegCFDen hr)
  rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at hmulℂ
  have hev := hf_disc.evalAt_mul
    (PowerSeries.onOpenDisc_coe ((GenContFract.qNegCFDen c).map (Int.castRingHom ℂ))) hz_lt
  rw [hmulℂ, PowerSeries.evalAt_coe, PowerSeries.evalAt_coe] at hev
  have heval_map : fℂ.evalAt z = (qRatSeries r).evalAt z := by
    simpa [fℂ] using PowerSeries.evalAt_map_algebraMap (R := ℤ) (S := ℂ) (qRatSeries r) z
  rw [heval_map] at hev
  simpa [Polynomial.coe_aeval_eq_eval, aeval_complex_map_intCast] using hev.symm

/-- Upper pole bound: any complex root `z₀` of the continuant denominator `D` satisfies
`qRatRadius r ≤ ‖z₀‖ₑ`. -/
theorem qRatRadius_le_of_aeval_eq_zero {r : ℚ} (hr : 1 < r) {z₀ : ℂ}
    (hD : Polynomial.aeval z₀
      (GenContFract.qNegCFDen (GenContFract.regToNeg (GenContFract.regCFList r))) = 0) :
    qRatRadius r ≤ ‖z₀‖ₑ := by
  by_contra hlt
  rw [not_le] at hlt
  have hmul := qRatSeries_evalAt_mul_aeval_eq hr hlt
  rw [hD, mul_zero] at hmul
  exact GenContFract.not_aeval_qNegCFNum_and_qNegCFDen_eq_zero
    (Or.inr (regToNeg_regCFList_spec hr)) z₀ hmul.symm hD

/-- Inside the disc of convergence `‖q‖ₑ < qRatRadius r`, the denominator does not vanish and
`(qRatSeries r).evalAt q = N(q) / D(q)`. -/
theorem qRatSeries_evalAt_eq_div {r : ℚ} (hr : 1 < r) {q : ℂ} (hq : ‖q‖ₑ < qRatRadius r) :
    Polynomial.aeval q
        (GenContFract.qNegCFDen (GenContFract.regToNeg (GenContFract.regCFList r))) ≠ 0 ∧
      (qRatSeries r).evalAt q =
        Polynomial.aeval q
            (GenContFract.qNegCFNum (GenContFract.regToNeg (GenContFract.regCFList r))) /
          Polynomial.aeval q
            (GenContFract.qNegCFDen (GenContFract.regToNeg (GenContFract.regCFList r))) := by
  have hD : Polynomial.aeval q
      (GenContFract.qNegCFDen (GenContFract.regToNeg (GenContFract.regCFList r))) ≠ 0 :=
    fun h0 ↦ (qRatRadius_le_of_aeval_eq_zero hr h0).not_gt hq
  exact ⟨hD, eq_div_of_mul_eq hD (qRatSeries_evalAt_mul_aeval_eq hr hq)⟩

/-- Agreement of `(qRatSeries r).evalAt q` with `PaperLib.GenContFract.qRegCFVal q (regCFList r)`
on the
nonnegative real interval inside the radius of convergence. -/
theorem qRatSeries_evalAt_real_nonneg_eq_qRegCFVal {r : ℚ} (hr : 1 < r) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ‖(q : ℂ)‖ₑ < qRatRadius r) :
    (qRatSeries r).evalAt (q : ℂ) =
      (GenContFract.qRegCFVal q (GenContFract.regCFList r) : ℂ) := by
  have hdiv := (qRatSeries_evalAt_eq_div hr hq).2
  have hreal := GenContFract.qRegCFVal_real_nonneg_eq_qNegCFVal hq0
    (GenContFract.regCFList_ne_nil hr.le) (GenContFract.one_le_of_mem_regCFList hr.le)
  have hc := regToNeg_regCFList_spec hr
  have hqneg := GenContFract.qNegCFVal_eq_aeval_div q hc.1 fun t ht hsuff ↦
    (GenContFract.real_nonneg_aeval_qNegCFDen_le_qNegCFNum hq0 ht
      fun x hx ↦ hc.2 x (hsuff.mem hx)).1.ne'
  rw [hdiv]
  have hcast := GenContFract.map_qRegCFVal (Complex.ofRealHom) q (GenContFract.regCFList r)
  simp only [Complex.ofRealHom_eq_coe] at hcast
  rw [← hcast, hreal, hqneg, Complex.ofReal_div]
  congr 1 <;> exact Polynomial.aeval_algebraMap_apply ℂ q _

/-- Agreement of `(qRatSeries r).evalAt q` with `PaperLib.GenContFract.qRegCFVal q (regCFList r)` at
complex `q` inside `qRatRadius r` away from intermediate continuant roots. -/
theorem qRatSeries_evalAt_eq_qRegCFVal {r : ℚ} (hr : 1 < r) {q : ℂ}
    (hq : ‖q‖ₑ < qRatRadius r)
    (hden : ∀ t : List ℕ, t ≠ [] → t <:+ GenContFract.regToNeg (GenContFract.regCFList r) →
      Polynomial.aeval q (GenContFract.qNegCFDen t) ≠ 0)
    (heven : ∀ e : List ℕ, Even e.length → e ≠ [] → e <:+ GenContFract.regCFList r →
      Polynomial.aeval q (GenContFract.qNegCFNum (GenContFract.toNegEven e)) ≠ 0) :
    (qRatSeries r).evalAt q = GenContFract.qRegCFVal q (GenContFract.regCFList r) := by
  have hc := regToNeg_regCFList_spec hr
  have hdiv := (qRatSeries_evalAt_eq_div hr hq).2
  have hneg := GenContFract.qNegCFVal_eq_aeval_div q hc.1 hden
  have h21 := GenContFract.qRegCFVal_eq_qNegCFVal_regToNeg q (GenContFract.regCFList_ne_nil hr.le)
    (GenContFract.one_le_of_mem_regCFList hr.le)
    (fun t ht hs ↦ by simpa [Polynomial.aeval_def, RingHom.eq_intCast'] using hden t ht hs)
    (fun e he hne hs ↦ by
      rw [GenContFract.normalizeEven_eq_self_of_even (GenContFract.regCFList_even hr)] at hs
      simpa [Polynomial.aeval_def, RingHom.eq_intCast'] using heven e he hne hs)
  rw [hdiv, ← hneg, ← h21]

/-- Lower pole bound: if `D(z) ≠ 0` on the open disc `‖z‖ < R₀`, then
`ENNReal.ofReal R₀ ≤ qRatRadius r`. -/
theorem le_qRatRadius_of_aeval_ne_zero {r : ℚ} (hr : 1 < r) {R₀ : ℝ}
    (hD : ∀ z : ℂ, ‖z‖ < R₀ →
      Polynomial.aeval z
        (GenContFract.qNegCFDen (GenContFract.regToNeg (GenContFract.regCFList r))) ≠ 0) :
    ENNReal.ofReal R₀ ≤ qRatRadius r := by
  by_cases hR0 : R₀ ≤ 0
  · simp [ENNReal.ofReal_eq_zero.mpr hR0]
  rw [not_le] at hR0
  refine ENNReal.le_of_forall_nnreal_lt fun R₁ hR₁ ↦ ?_
  by_cases hR₁0 : R₁ = 0
  · simp [hR₁0]
  have hR₁_pos : 0 < R₁ := pos_iff_ne_zero.mpr hR₁0
  have hR₁_lt : (R₁ : ℝ) < R₀ := by rwa [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top] at hR₁
  set c := GenContFract.regToNeg (GenContFract.regCFList r)
  set N := GenContFract.qNegCFNum c
  set D := GenContFract.qNegCFDen c
  set fℂ : ℂ⟦X⟧ := (qRatSeries r).map (Int.castRingHom ℂ)
  set g : ℂ → ℂ := fun z ↦ Polynomial.aeval z N / Polynomial.aeval z D
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) R₁) := by
    refine (DifferentiableOn.div
      ((N.map (Int.castRingHom ℂ)).differentiableOn_aeval)
      ((D.map (Int.castRingHom ℂ)).differentiableOn_aeval) ?_).congr ?_
    · intro z hz
      have hzb : ‖z‖ < R₀ := lt_of_le_of_lt (by simpa using hz) hR₁_lt
      simpa [Polynomial.coe_aeval_eq_eval, aeval_complex_map_intCast] using hD z hzb
    · intro z _
      simp [g, Polynomial.coe_aeval_eq_eval, aeval_complex_map_intCast]
  have hg_fps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R₁) 0 R₁ :=
    hg_diff.hasFPowerSeriesOnBall hR₁_pos
  obtain ⟨δ, hδpos, hdisc⟩ := qRatSeries_map_complex_onOpenDisc_pos hr
  set η : ℝ := min δ R₀
  have hη_pos : 0 < η := lt_min hδpos hR0
  have hf_on_η : fℂ.OnOpenDisc η := hdisc.mono (min_le_left δ R₀)
  have hf_fps : HasFPowerSeriesOnBall g
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n fℂ) 0
      (ENNReal.ofReal η) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hη_pos, fun {y} hy ↦ ?_⟩
    · rw [← PowerSeries.radius_eq_radius_ofScalars ℂ fℂ]
      refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
      have hs_lt : (s : ℝ) < η := by
        rwa [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top] at hs
      by_cases hs0 : s = 0
      · simp [hs0]
      have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
      have hres := PowerSeries.le_radius_of_isRestricted
        (hf_on_η.isRestricted (by rwa [abs_of_pos hs_pos]))
      simpa using hres
    · have hy_lt : ‖y‖ < η := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
          ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top] at hy
        simpa using hy
      have hy_δ : ‖y‖ < δ := hy_lt.trans_le (min_le_left δ R₀)
      have hy_R0 : ‖y‖ < R₀ := hy_lt.trans_le (min_le_right δ R₀)
      have hsum := hdisc.hasSum_evalAt hy_δ
      have heval_map : fℂ.evalAt y = (qRatSeries r).evalAt y := by
        simpa [fℂ] using PowerSeries.evalAt_map_algebraMap (R := ℤ) (S := ℂ) (qRatSeries r) y
      have hmul : (qRatSeries r).evalAt y * Polynomial.aeval y D = Polynomial.aeval y N := by
        have hmulℂ := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (qRatSeries_mul_qNegCFDen hr)
        rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at hmulℂ
        have hev := hdisc.evalAt_mul (PowerSeries.onOpenDisc_coe (D.map (Int.castRingHom ℂ))) hy_δ
        rw [hmulℂ, PowerSeries.evalAt_coe, PowerSeries.evalAt_coe, heval_map] at hev
        simpa [Polynomial.coe_aeval_eq_eval, aeval_complex_map_intCast] using hev.symm
      have hfy : fℂ.evalAt y = g (0 + y) := by
        rw [zero_add, heval_map]; exact eq_div_of_mul_eq (hD y hy_R0) hmul
      rw [hfy] at hsum
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum
  have hser_eq := hf_fps.hasFPowerSeriesAt.eq_formalMultilinearSeries hg_fps.hasFPowerSeriesAt
  calc
    (R₁ : ℝ≥0∞) ≤ (cauchyPowerSeries g 0 R₁).radius := hg_fps.r_le
    _ = (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n fℂ).radius := by
      rw [hser_eq]
    _ = qRatRadius r := (PowerSeries.radius_eq_radius_ofScalars ℂ fℂ).symm

/-- **Exact pole-radius characterization**: for any rational `r > 1`, `qRatRadius r` equals the
infimum of `‖z‖ₑ` over all complex roots of the continuant denominator polynomial `D`. -/
theorem qRatRadius_eq_iInf_roots {r : ℚ} (hr : 1 < r) :
    qRatRadius r =
      ⨅ (z : ℂ) (_ : Polynomial.aeval z
        (GenContFract.qNegCFDen (GenContFract.regToNeg (GenContFract.regCFList r))) = 0),
        ‖z‖ₑ := by
  refine le_antisymm (le_iInf₂ fun z hz ↦ qRatRadius_le_of_aeval_eq_zero hr hz) ?_
  set D := GenContFract.qNegCFDen (GenContFract.regToNeg (GenContFract.regCFList r))
  set I : ℝ≥0∞ := ⨅ (z : ℂ) (_ : Polynomial.aeval z D = 0), ‖z‖ₑ
  refine ENNReal.le_of_forall_nnreal_lt fun R₀ hR₀ ↦ ?_
  have hlt_all : ∀ z : ℂ, Polynomial.aeval z D = 0 → (R₀ : ℝ≥0∞) < ‖z‖ₑ :=
    fun z hz ↦ hR₀.trans_le (iInf₂_le z hz)
  have hD : ∀ z : ℂ, ‖z‖ < (R₀ : ℝ) → Polynomial.aeval z D ≠ 0 := fun z hz h0 ↦ by
    have h1 : (R₀ : ℝ≥0∞) < ‖z‖ₑ := hlt_all z h0
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at h1
    exact h1.not_gt hz
  simpa [ENNReal.ofReal_coe_nnreal] using le_qRatRadius_of_aeval_ne_zero hr hD

end QRatSeries

/-! ### 3. Domain-authentic witnesses -/

section Witnesses

open scoped Polynomial PowerSeries ENNReal NNReal

/-- Base witness at `r = 1`: `regCFList 1 = [1]`, `qRatSeries 1 = 1`, and `qRatRadius 1 = ⊤`. -/
private theorem qRatSeries_one_witness :
    GenContFract.regCFList 1 = [1] ∧ GenContFract.regToNeg [1] = [1] ∧
      qRatSeries 1 = 1 ∧ qRatRadius 1 = ⊤ :=
  ⟨GenContFract.regCFList_one, GenContFract.regToNeg_singleton_one, qRatSeries_one, qRatRadius_one⟩

/-- Concrete non-vacuity witness at `r = 3 / 2`: `regCFList (3 / 2) = [1, 2]`,
`regToNeg [1, 2] = [2, 2]`, `qNegCFDen [2, 2] = 1 + X`, and `qRatRadius (3 / 2) = 1`. -/
private theorem qRatRadius_three_halves_witness :
    GenContFract.regCFList (3 / 2 : ℚ) = [1, 2] ∧
      GenContFract.regToNeg [1, 2] = [2, 2] ∧
      GenContFract.qNegCFDen [2, 2] = 1 + Polynomial.X ∧
      qRatRadius (3 / 2 : ℚ) = 1 := by
  have hr : (1 : ℚ) < 3 / 2 := by norm_num
  have hlist : GenContFract.regCFList (3 / 2 : ℚ) = [1, 2] :=
    (GenContFract.regCFList_eq_iff hr).mpr ⟨by decide, by simp, by decide, by norm_num⟩
  have hneg : GenContFract.regToNeg [1, 2] = [2, 2] := rfl
  have hden : GenContFract.qNegCFDen [2, 2] = 1 + Polynomial.X := by
    simp [polyQInt_def, qInt_succ']
  refine ⟨hlist, hneg, hden, ?_⟩
  rw [qRatRadius_eq_iInf_roots hr, hlist, hneg, hden]
  refine le_antisymm ?_ (le_iInf₂ fun z hz ↦ ?_)
  · refine (iInf₂_le (-1 : ℂ) ?_).trans (by simp)
    simp
  · have hz1 : z = -1 := by
      simp only [map_add, map_one, Polynomial.aeval_X] at hz
      linear_combination hz
    subst hz1; simp

/-- Sharp non-monotonicity witness for intermediate negative-continued-fraction continuants:
for `c = [2, 2, 3, 2]` (corresponding to `[1, 2, 1, 2] = 11 / 8`), the tail continuant
`qNegCFNum [3, 2] = 1 + 2 X + X^2 + X^3` vanishes at a real point `q₀ ∈ (-3 / 5, -1 / 2)` inside the
open unit disc, whereas the top-level denominator
`qNegCFDen [2, 2, 3, 2] = 1 + 2 X + 2 X^2 + 2 X^3 + X^4 = (1 + X) (1 + X + X^2 + X^3)` has no roots
strictly inside the unit disc (`qRatRadius (11 / 8) = 1`). -/
private theorem qNegCFDen_tail_root_strictly_inside_qRatRadius_witness :
    ∃ r : ℚ, 1 < r ∧ qRatRadius r = 1 ∧
      ∃ t : List ℕ, t ≠ [] ∧
        t <:+ GenContFract.regToNeg (GenContFract.regCFList r) ∧
        ∃ z₀ : ℂ, ‖z₀‖ₑ < qRatRadius r ∧ Polynomial.aeval z₀ (GenContFract.qNegCFNum t) = 0 := by
  have hr : (1 : ℚ) < 11 / 8 := by norm_num
  have hlist : GenContFract.regCFList (11 / 8 : ℚ) = [1, 2, 1, 2] :=
    (GenContFract.regCFList_eq_iff hr).mpr ⟨by decide, by simp, by decide, by norm_num⟩
  have hneg : GenContFract.regToNeg [1, 2, 1, 2] = [2, 2, 3, 2] := rfl
  have hD : GenContFract.qNegCFDen [2, 2, 3, 2] =
      (1 + Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) := by
    simp only [GenContFract.qNegCFDen_cons_cons, GenContFract.qNegCFNum_cons_cons,
      GenContFract.qNegCFNum_singleton, GenContFract.qNegCFDen_singleton,
      polyQInt_def, qInt_succ', qInt_zero]
    ring
  have hrad : qRatRadius (11 / 8 : ℚ) = 1 := by
    rw [qRatRadius_eq_iInf_roots hr, hlist, hneg, hD]
    refine le_antisymm ((iInf₂_le (-1 : ℂ) (by simp)).trans (by simp)) (le_iInf₂ fun z hz ↦ ?_)
    simp only [map_mul, map_add, map_one, map_pow, Polynomial.aeval_X, mul_eq_zero] at hz
    have hnorm1 : (1 : ℝ) ≤ ‖z‖ := by
      rcases hz with h1 | h2
      · have hz1 : z = -1 := by linear_combination h1
        subst hz1; simp
      · have hz4 : z ^ 4 = 1 := by
          have hprod : (1 - z) * (1 + z + z ^ 2 + z ^ 3) = 0 := by rw [h2, mul_zero]
          have : 1 - z ^ 4 = 0 := by linear_combination hprod
          linear_combination -this
        by_contra hlt
        rw [not_le] at hlt
        have hp : ‖z ^ 4‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hlt (by omega)
        rw [hz4, norm_one] at hp; exact lt_irrefl 1 hp
    rw [eNorm_eq_nnNorm]
    exact_mod_cast hnorm1
  refine ⟨11 / 8, hr, hrad, [3, 2], by simp, ?_, ?_⟩
  · rw [hlist, hneg]
    exact ⟨[2, 2], rfl⟩
  · have hN_tail : GenContFract.qNegCFNum [3, 2] =
        1 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
      simp only [GenContFract.qNegCFNum_cons_cons, GenContFract.qNegCFNum_singleton,
        GenContFract.qNegCFDen_singleton, polyQInt_def, qInt_succ',
        qInt_zero]
      ring
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 + 2 * x + x ^ 2 + x ^ 3)
        (Set.Icc (-3 / 5 : ℝ) (-1 / 2)) := by fun_prop
    have hlo : 1 + 2 * (-3 / 5 : ℝ) + (-3 / 5 : ℝ) ^ 2 + (-3 / 5 : ℝ) ^ 3 ≤ 0 := by norm_num
    have hhi : 0 ≤ 1 + 2 * (-1 / 2 : ℝ) + (-1 / 2 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 3 := by norm_num
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc (by norm_num : (-3 / 5 : ℝ) ≤ -1 / 2)
      hcont ⟨hlo, hhi⟩
    refine ⟨(x₀ : ℂ), ?_, ?_⟩
    · rw [hrad, eNorm_eq_nnNorm]
      have hx_abs : |x₀| < 1 := abs_lt.mpr ⟨by linarith [hx₀_mem.1], by linarith [hx₀_mem.2]⟩
      have hnorm_lt : ‖(x₀ : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx_abs
      exact ENNReal.coe_lt_one_iff.mpr (by exact_mod_cast hnorm_lt)
    · rw [hN_tail]
      simp only [map_add, map_one, map_mul, map_ofNat, map_pow, Polynomial.aeval_X]
      exact_mod_cast hx₀_eq

end Witnesses

end PaperLib.QAnalogue
