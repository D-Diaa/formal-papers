module
public import PaperLib.RepresentationTheory.RealReductive.KostantPartitionSum
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Hecht-Schmid Proof of Blattner's Multiplicity Formula for Discrete Series of `U(p, q)`

Compact Weyl group `W(K, T) ≅ S_p × S_q`, doubled half-sum parity guards, Blattner's alternating
multiplicity formula, minimal `K`-type multiplicity one, cone support, regular-torus character
identity, and Bott-Borel-Weil resolutions (Hecht-Schmid 1975, p. 130, and Knapp 1986, Thm. 12.1).
-/
@[expose] public section
namespace RepresentationTheory.RealReductive.BlattnerAlternatingSum
open Finset RepresentationTheory.RealReductive.KostantPartitionSum
/-! ### 1. Compact Weyl Group `W(K, T)` and Doubled Half-Sum Parity -/
/-- Block-preservation predicate characterizing permutations stabilizing `{i | i.val < p}`. -/
def IsBlockPerm (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) : Prop :=
  ∀ i : Fin (p + q), (w i).val < p ↔ i.val < p
/-- Decidability of `IsBlockPerm`. -/
scoped instance instDecBlockPerm (p q : ℕ) : DecidablePred (IsBlockPerm p q) :=
  inferInstanceAs (DecidablePred fun w : Equiv.Perm (Fin (p + q)) => ∀ i, (w i).val < p ↔ i.val < p)
/-- Compact Weyl subgroup `W(K, T) ≤ S_{p + q}` stabilizing the `U(p) × U(q)` blocks. -/
def compactWeylSub (p q : ℕ) : Subgroup (Equiv.Perm (Fin (p + q))) :=
  ⟨⟨⟨{w | IsBlockPerm p q w}, fun {w₁ w₂} h₁ h₂ i => (h₁ (w₂ i)).trans (h₂ i)⟩, fun _ => Iff.rfl⟩,
    fun {w} hw i => by simpa [w.apply_symm_apply] using (hw (w.symm i)).symm⟩
/-- Membership in `compactWeylSub` coincides with `IsBlockPerm`. -/
@[scoped simp] theorem mem_compactWeylSub (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) :
    w ∈ compactWeylSub p q ↔ IsBlockPerm p q w := Iff.rfl
/-- Compact Weyl group `W(K, T)` of `G = U(p, q)` with `K = U(p) × U(q)`. -/
def CompactWeylGroup (p q : ℕ) : Type := ↥(compactWeylSub p q)
/-- Group structure on `CompactWeylGroup p q`. -/
scoped instance instGroupCompactWeyl (p q : ℕ) : Group (CompactWeylGroup p q) := Subgroup.toGroup _
/-- Decidable equality on `CompactWeylGroup p q`. -/
scoped instance instDecEqCompactWeyl (p q : ℕ) : DecidableEq (CompactWeylGroup p q) :=
  inferInstanceAs (DecidableEq ↥(compactWeylSub p q))
/-- Explicit `Fintype` structure on `CompactWeylGroup p q`. -/
scoped instance instFintypeCompactWeyl (p q : ℕ) : Fintype (CompactWeylGroup p q) :=
  Subtype.fintype (IsBlockPerm p q)
/-- Explicit `Finite` structure on `CompactWeylGroup p q`. -/
scoped instance instFiniteCompactWeyl (p q : ℕ) : Finite (CompactWeylGroup p q) :=
  Finite.of_fintype (CompactWeylGroup p q)
/-- Exact order `|W(K, T)| = p! * q! > 0` of the compact Weyl group of `G = U(p, q)`. -/
theorem card_compactWeylGroup (p q : ℕ) :
    Nat.card (CompactWeylGroup p q) = p.factorial * q.factorial ∧
    0 < Nat.card (CompactWeylGroup p q) := by
  let P : Fin (p + q) → Prop := fun i => i.val < p
  have hPaste : ∀ (f : Equiv.Perm {i // P i}) (g : Equiv.Perm {i // ¬ P i}) (i : Fin (p + q)),
      (if h : P (if h0 : P i then (f ⟨i, h0⟩).1 else (g ⟨i, h0⟩).1) then
        (f.symm ⟨_, h⟩).1 else (g.symm ⟨_, h⟩).1) = i := fun f g i => by
    by_cases h0 : P i
    · rw [dite_eq_left h0, dite_eq_left (f ⟨i, h0⟩).2]
      exact congrArg Subtype.val (f.symm_apply_apply ⟨i, h0⟩)
    · rw [dite_eq_right h0, dite_eq_right (g ⟨i, h0⟩).2]
      exact congrArg Subtype.val (g.symm_apply_apply ⟨i, h0⟩)
  let eSub : CompactWeylGroup p q ≃ Equiv.Perm {i // P i} × Equiv.Perm {i // ¬ P i} :=
    { toFun := fun w => (w.1.subtypeEquiv fun i => (w.2 i).symm,
        w.1.subtypeEquiv fun i => not_congr (w.2 i).symm)
      invFun := fun fg => ⟨⟨fun i => if h : P i then (fg.1 ⟨i, h⟩).1 else (fg.2 ⟨i, h⟩).1,
        fun i => if h : P i then (fg.1.symm ⟨i, h⟩).1 else (fg.2.symm ⟨i, h⟩).1,
        hPaste fg.1 fg.2, hPaste fg.1.symm fg.2.symm⟩, fun i => by
          change P (if h : P i then (fg.1 ⟨i, h⟩).1 else (fg.2 ⟨i, h⟩).1) ↔ P i
          by_cases h : P i
          · simp [h, (fg.1 ⟨i, h⟩).2]
          · simp [h, (fg.2 ⟨i, h⟩).2]⟩
      left_inv := fun w => Subtype.ext <| Equiv.ext fun i =>
        if h : P i then dite_eq_left h else dite_eq_right h
      right_inv := fun ⟨f, g⟩ => Prod.ext (Equiv.ext fun x => Subtype.ext <| dite_eq_left x.2)
        (Equiv.ext fun x => Subtype.ext <| dite_eq_right x.2) }
  let eqvUp : {i : Fin (p + q) // P i} ≃ Fin p :=
    ⟨fun i => ⟨i.1.val, i.2⟩, fun a => ⟨⟨a.val, Nat.lt_add_right q a.isLt⟩, a.isLt⟩,
      fun _ => rfl, fun _ => rfl⟩
  let eqvLo : {i : Fin (p + q) // ¬ P i} ≃ Fin q :=
    ⟨fun i => ⟨i.1.val - p, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt i.2) i.1.isLt⟩,
      fun b => ⟨⟨p + b.val, Nat.add_lt_add_left b.isLt p⟩, Nat.not_lt.mpr (Nat.le_add_right p _)⟩,
      fun i => Subtype.ext <| Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt i.2)),
      fun b => Fin.ext (Nat.add_sub_cancel_left p b.val)⟩
  have hCard : Nat.card (CompactWeylGroup p q) = p.factorial * q.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr eSub, Fintype.card_prod,
      Fintype.card_congr (Equiv.permCongr eqvUp), Fintype.card_congr (Equiv.permCongr eqvLo),
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  exact ⟨hCard, hCard ▸ Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)⟩
/-- Compact Weyl sign character `ε(w) ∈ {±1}` in `ℤ`. -/
def compactSign {p q : ℕ} (w : CompactWeylGroup p q) : ℤ := (Equiv.Perm.sign w.1 : ℤ)
/-- The identity compact Weyl element has sign `1`. -/
@[scoped simp] theorem compactSign_one (p q : ℕ) : compactSign (1 : CompactWeylGroup p q) = 1 := by
  change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (p + q))) : ℤˣ) : ℤ) = 1
  simp
private theorem compactSign_mul {p q : ℕ} (w₁ w₂ : CompactWeylGroup p q) :
    compactSign (w₁ * w₂) = compactSign w₁ * compactSign w₂ := by
  change ((Equiv.Perm.sign (w₁.1 * w₂.1) : ℤˣ) : ℤ) = _
  rw [map_mul, Units.val_mul]
  rfl
private theorem compactSign_dichotomy {p q : ℕ} (w : CompactWeylGroup p q) :
    compactSign w = 1 ∨ compactSign w = -1 :=
  (Int.units_eq_one_or (Equiv.Perm.sign w.1)).imp (congrArg Units.val) (congrArg Units.val)
/-- Left linear action `(w • ξ)_i = ξ_{w⁻¹(i)}` of `W(K, T)` on the Cartan weight lattice. -/
def compactAct {p q : ℕ} (w : CompactWeylGroup p q) (ξ : Fin (p + q) → ℤ) : Fin (p + q) → ℤ :=
  fun i => ξ (w.1.symm i)
/-- Identity action law `1 • ξ = ξ`. -/
@[scoped simp] theorem compactAct_one {p q : ℕ} (ξ : Fin (p + q) → ℤ) :
    compactAct (1 : CompactWeylGroup p q) ξ = ξ := rfl
private theorem compactAct_mul {p q : ℕ} (w₁ w₂ : CompactWeylGroup p q) (ξ : Fin (p + q) → ℤ) :
    compactAct (w₁ * w₂) ξ = compactAct w₁ (compactAct w₂ ξ) := rfl
private theorem rootVec_apply (n : ℕ) (a b k : Fin n) :
    rootVec n a b k = (if a = k then 1 else 0) - (if b = k then 1 else 0) := by
  let δ : Fin n → ℤ := fun x => if x = k then 1 else 0
  have hDot := dotWeight_rootVec δ a b
  have hVal : dotWeight δ (rootVec n a b) = rootVec n a b k := by
    change ∑ x : Fin n, (if x = k then (1 : ℤ) else 0) * rootVec n a b x = _
    simp
  exact hVal.symm.trans hDot
/-- Doubled half-sum `2ρ_c` of positive compact roots of `K = U(p) × U(q)`. -/
def twoRhoCompact (p q : ℕ) : Fin (p + q) → ℤ := fun i =>
  if i.val < p then (p : ℤ) - 1 - 2 * (i.val : ℤ) else (q : ℤ) - 1 - 2 * ((i.val : ℤ) - (p : ℤ))
/-- Doubled half-sum `2ρ_n = ∑_{β ∈ Δ⁺(𝔭_ℂ)} β` of positive noncompact roots. -/
def twoRhoNoncomp (p q : ℕ) (Λ : Fin (p + q) → ℤ) : Fin (p + q) → ℤ :=
  subsetVecSum (p + q) (noncompactPairs p q Λ)
/-- Doubled total half-sum `2ρ = 2ρ_c + 2ρ_n` for the chamber determined by `Λ`. -/
def twoRhoTotal (p q : ℕ) (Λ : Fin (p + q) → ℤ) : Fin (p + q) → ℤ :=
  twoRhoCompact p q + twoRhoNoncomp p q Λ
/-- Pointwise evaluation of `twoRhoTotal`. -/
@[scoped simp] theorem twoRhoTotal_apply (p q : ℕ) (Λ : Fin (p + q) → ℤ) (i : Fin (p + q)) :
    twoRhoTotal p q Λ i = twoRhoCompact p q i + twoRhoNoncomp p q Λ i := rfl
/-- Compact-chamber dominance of `Λ` (strictly decreasing on each diagonal block). -/
def IsDominantParam (p q : ℕ) (Λ : Fin (p + q) → ℤ) : Prop := ∀ i j : Fin (p + q),
  ((i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val)) → i.val < j.val → Λ j < Λ i
/-- Harish-Chandra integrality condition `2λ ≡ 2ρ (mod 2)` (`λ ∈ X*(T) + ρ`). -/
def IsIntegralParam (p q : ℕ) (Λ : Fin (p + q) → ℤ) : Prop := ∀ i, Even (Λ i - twoRhoTotal p q Λ i)
/-- `K = U(p) × U(q)`-dominance of an integral highest weight `μ ∈ X*(T)`. -/
def IsDominantWeight (p q : ℕ) (μ : Fin (p + q) → ℤ) : Prop := ∀ i j : Fin (p + q),
  ((i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val)) → i.val ≤ j.val → μ j ≤ μ i
private theorem twoRhoCompact_sub_same {p q : ℕ} {i j : Fin (p + q)}
    (hSame : (i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val)) :
    twoRhoCompact p q i - twoRhoCompact p q j = 2 * ((j.val : ℤ) - (i.val : ℤ)) := by
  unfold twoRhoCompact
  rcases hSame with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · simp only [hi, hj, ↓reduceIte]
    ring
  · simp only [Nat.not_lt.mpr hi, Nat.not_lt.mpr hj, ↓reduceIte]
    ring
/-- Under `IsIntegralParam`, `Λ + 2ρ_n - 2ρ_c` is coordinatewise even. -/
theorem even_anchor_num {p q : ℕ} {Λ : Fin (p + q) → ℤ} (hInt : IsIntegralParam p q Λ)
    (i : Fin (p + q)) : Even (Λ i + twoRhoNoncomp p q Λ i - twoRhoCompact p q i) :=
  (hInt i).elim fun m hm => ⟨m + twoRhoNoncomp p q Λ i, by linarith [twoRhoTotal_apply p q Λ i]⟩
/-- Under `IsIntegralParam`, every `w(2μ + 2ρ_c) - (Λ + 2ρ_n)` is coordinatewise even. -/
theorem even_shift_num {p q : ℕ} {Λ : Fin (p + q) → ℤ} (hInt : IsIntegralParam p q Λ)
    (w : CompactWeylGroup p q) (μ : Fin (p + q) → ℤ) (i : Fin (p + q)) :
    Even (compactAct w ((2 : ℤ) • μ + twoRhoCompact p q) i - (Λ i + twoRhoNoncomp p q Λ i)) := by
  let j : Fin (p + q) := w.1.symm i
  have hSub := twoRhoCompact_sub_same (i := j) (j := i) (if hi : i.val < p then
    Or.inl ⟨(w⁻¹.2 i).mpr hi, hi⟩
    else Or.inr ⟨Nat.le_of_not_lt (mt (w⁻¹.2 i).mp hi), Nat.le_of_not_lt hi⟩)
  rcases hInt i with ⟨m, hm⟩
  refine ⟨μ j + ((i.val : ℤ) - (j.val : ℤ)) - m - twoRhoNoncomp p q Λ i, ?_⟩
  change 2 * μ j + twoRhoCompact p q j - (Λ i + twoRhoNoncomp p q Λ i) = _
  linarith [twoRhoTotal_apply p q Λ i]
/-! ### 2. Blattner Multiplicity Formula, Minimal `K`-Type Anchor, and Cone Support -/
/-- Blattner minimal `K`-type highest weight `μ₀ = (Λ + 2ρ_n - 2ρ_c) / 2` with `Even` guard. -/
def blattnerAnchor (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (hEven : ∀ i : Fin (p + q), Even (Λ i + twoRhoNoncomp p q Λ i - twoRhoCompact p q i)) :
    Fin (p + q) → ℤ := fun i =>
  if h : Even (Λ i + twoRhoNoncomp p q Λ i - twoRhoCompact p q i) then
    (Λ i + twoRhoNoncomp p q Λ i - twoRhoCompact p q i) / 2 else False.elim (h (hEven i))
private theorem blattnerAnchor_eq (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (hEven : ∀ i : Fin (p + q), Even (Λ i + twoRhoNoncomp p q Λ i - twoRhoCompact p q i)) :
    blattnerAnchor p q Λ hEven = fun i => (Λ i + twoRhoNoncomp p q Λ i - twoRhoCompact p q i) / 2 :=
  funext fun i => dite_eq_left (hEven i)
private theorem two_mul_anchor (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (hEven : ∀ i : Fin (p + q), Even (Λ i + twoRhoNoncomp p q Λ i - twoRhoCompact p q i))
    (i : Fin (p + q)) :
    2 * blattnerAnchor p q Λ hEven i = Λ i + twoRhoNoncomp p q Λ i - twoRhoCompact p q i :=
  (congrArg (2 * ·) (dite_eq_left (hEven i))).trans (Int.two_mul_ediv_two_of_even (hEven i))
/-- Compact Weyl-shifted Blattner root argument `(w(2μ + 2ρ_c) - (Λ + 2ρ_n)) / 2`. -/
def blattnerShift (p q : ℕ) (Λ : Fin (p + q) → ℤ) (w : CompactWeylGroup p q)
    (μ : Fin (p + q) → ℤ) (hEven : ∀ i : Fin (p + q),
      Even (compactAct w ((2 : ℤ) • μ + twoRhoCompact p q) i - (Λ i + twoRhoNoncomp p q Λ i))) :
    Fin (p + q) → ℤ := fun i =>
  if h : Even (compactAct w ((2 : ℤ) • μ + twoRhoCompact p q) i -
      (Λ i + twoRhoNoncomp p q Λ i)) then
    (compactAct w ((2 : ℤ) • μ + twoRhoCompact p q) i - (Λ i + twoRhoNoncomp p q Λ i)) / 2
  else False.elim (h (hEven i))
private theorem blattnerShift_eq (p q : ℕ) (Λ : Fin (p + q) → ℤ) (w : CompactWeylGroup p q)
    (μ : Fin (p + q) → ℤ) (hEven : ∀ i : Fin (p + q),
      Even (compactAct w ((2 : ℤ) • μ + twoRhoCompact p q) i - (Λ i + twoRhoNoncomp p q Λ i))) :
    blattnerShift p q Λ w μ hEven = fun i => (2 * μ (w.1.symm i) +
      twoRhoCompact p q (w.1.symm i) - (Λ i + twoRhoNoncomp p q Λ i)) / 2 :=
  funext fun i => dite_eq_left (hEven i)
private theorem two_mul_shift (p q : ℕ) (Λ : Fin (p + q) → ℤ) (w : CompactWeylGroup p q)
    (μ : Fin (p + q) → ℤ) (hEven : ∀ i : Fin (p + q),
      Even (compactAct w ((2 : ℤ) • μ + twoRhoCompact p q) i - (Λ i + twoRhoNoncomp p q Λ i)))
    (i : Fin (p + q)) : 2 * blattnerShift p q Λ w μ hEven i =
      2 * μ (w.1.symm i) + twoRhoCompact p q (w.1.symm i) - (Λ i + twoRhoNoncomp p q Λ i) :=
  (congrArg (2 * ·) (dite_eq_left (hEven i))).trans (Int.two_mul_ediv_two_of_even (hEven i))
/-- At `w = 1` and `μ = blattnerAnchor`, `blattnerShift` vanishes identically. -/
@[scoped simp] theorem blattnerShift_anchor (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (hInt : IsIntegralParam p q Λ) :
    blattnerShift p q Λ 1 (blattnerAnchor p q Λ (even_anchor_num hInt))
      (even_shift_num hInt 1 (blattnerAnchor p q Λ (even_anchor_num hInt))) = 0 :=
  funext fun i => by
    have h1 := two_mul_shift p q Λ 1 (blattnerAnchor p q Λ (even_anchor_num hInt))
      (even_shift_num hInt 1 (blattnerAnchor p q Λ (even_anchor_num hInt))) i
    have h2 := two_mul_anchor p q Λ (even_anchor_num hInt) i
    change 2 * blattnerShift p q Λ 1 _ _ i = 2 * blattnerAnchor p q Λ (even_anchor_num hInt) i +
      twoRhoCompact p q i - (Λ i + twoRhoNoncomp p q Λ i) at h1
    change blattnerShift p q Λ 1 _ _ i = 0
    omega
/-- Blattner alternating sum `∑_{w ∈ W(K, T)} ε(w) Q_{p, q}(w(μ + ρ_c) - (λ + ρ_n))`. -/
noncomputable def blattnerMult (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (hInt : IsIntegralParam p q Λ) (μ : Fin (p + q) → ℤ) : ℤ := ∑ w : CompactWeylGroup p q,
  compactSign w * (kostantCount p q Λ (blattnerShift p q Λ w μ (even_shift_num hInt w μ)) : ℤ)
private def oppBlock (p q : ℕ) (k : Fin (p + q)) : Finset (Fin (p + q)) :=
  univ.filter (fun b : Fin (p + q) => (k.val < p ∧ p ≤ b.val) ∨ (p ≤ k.val ∧ b.val < p))
private theorem oppBlock_eq_of_same {p q : ℕ} {i j : Fin (p + q)}
    (hSame : (i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val)) :
    oppBlock p q i = oppBlock p q j := ext fun b => by
  simp only [oppBlock, mem_filter, mem_univ, true_and]
  omega
private theorem twoRhoNoncomp_eq_diff (p q : ℕ) (Λ : Fin (p + q) → ℤ) (k : Fin (p + q)) :
    twoRhoNoncomp p q Λ k = (((oppBlock p q k).filter (fun b => Λ b < Λ k)).card : ℤ) -
      (((oppBlock p q k).filter (fun b => Λ k < Λ b)).card : ℤ) := by
  have hVal : twoRhoNoncomp p q Λ k = ∑ uv ∈ noncompactPairs p q Λ,
      ((if uv.1 = k then (1 : ℤ) else 0) - (if uv.2 = k then (1 : ℤ) else 0)) := by
    change (∑ uv ∈ noncompactPairs p q Λ, rootVec (p + q) uv.1 uv.2) k = _
    rw [Finset.sum_apply]
    exact sum_congr rfl fun uv _ => rootVec_apply (p + q) uv.1 uv.2 k
  have hProj : ∀ f : Fin (p + q) × Fin (p + q) → Fin (p + q),
      ∑ uv ∈ noncompactPairs p q Λ, (if f uv = k then (1 : ℤ) else 0) =
        (((noncompactPairs p q Λ).filter (fun uv => f uv = k)).card : ℤ) := fun f => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hVal, sum_sub_distrib, hProj Prod.fst, hProj Prod.snd]
  have hPos : ((noncompactPairs p q Λ).filter (fun uv => uv.1 = k)).card =
      ((oppBlock p q k).filter (fun b => Λ b < Λ k)).card :=
    Finset.card_bij (fun uv _ => uv.2)
      (fun uv huv => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp (mem_filter.mp (mem_filter.mp huv).1).1).2.elim
          (fun h => Or.inl ⟨(mem_filter.mp huv).2 ▸ h.1, h.2⟩)
          (fun h => Or.inr ⟨(mem_filter.mp huv).2 ▸ h.1, h.2⟩)⟩,
        (mem_filter.mp huv).2 ▸ (mem_filter.mp (mem_filter.mp huv).1).2⟩)
      (fun u hu v hv hEq => Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) hEq)
      (fun b hb => ⟨(k, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp (mem_filter.mp hb).1).2⟩, (mem_filter.mp hb).2⟩, rfl⟩, rfl⟩)
  have hNeg : ((noncompactPairs p q Λ).filter (fun uv => uv.2 = k)).card =
      ((oppBlock p q k).filter (fun b => Λ k < Λ b)).card :=
    Finset.card_bij (fun uv _ => uv.1)
      (fun uv huv => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp (mem_filter.mp (mem_filter.mp huv).1).1).2.elim
          (fun h => Or.inr ⟨(mem_filter.mp huv).2 ▸ h.2, h.1⟩)
          (fun h => Or.inl ⟨(mem_filter.mp huv).2 ▸ h.2, h.1⟩)⟩,
        (mem_filter.mp huv).2 ▸ (mem_filter.mp (mem_filter.mp huv).1).2⟩)
      (fun u hu v hv hEq => Prod.ext hEq ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
      (fun b hb => ⟨(b, k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp (mem_filter.mp hb).1).2.elim (fun h => Or.inr ⟨h.2, h.1⟩)
          (fun h => Or.inl ⟨h.2, h.1⟩)⟩, (mem_filter.mp hb).2⟩, rfl⟩, rfl⟩)
  rw [hPos, hNeg]
private theorem twoRhoNoncomp_props {p q : ℕ} {Λ : Fin (p + q) → ℤ} (hReg : IsRegularChamber p q Λ)
    {i j : Fin (p + q)} (hSame : (i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val))
    (hLt : Λ j < Λ i) : twoRhoNoncomp p q Λ j ≤ twoRhoNoncomp p q Λ i ∧
    Even (twoRhoNoncomp p q Λ i - twoRhoNoncomp p q Λ j) ∧
    ((∀ b ∈ oppBlock p q i, ¬ (Λ j < Λ b ∧ Λ b < Λ i)) →
      twoRhoNoncomp p q Λ i = twoRhoNoncomp p q Λ j) := by
  have hOpp := oppBlock_eq_of_same hSame
  rw [twoRhoNoncomp_eq_diff, twoRhoNoncomp_eq_diff, ← hOpp]
  set S := oppBlock p q i
  have hSub1 : S.filter (fun b => Λ b < Λ j) ⊆ S.filter (fun b => Λ b < Λ i) :=
    fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, lt_trans (mem_filter.mp hb).2 hLt⟩
  have hLe1 := card_le_card hSub1
  have hPart : ∀ k : Fin (p + q), oppBlock p q k = S →
      (S.filter (fun b => Λ b < Λ k)).card + (S.filter (fun b => Λ k < Λ b)).card = S.card :=
    fun k hk => by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 =>
        lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2)]
      refine congrArg Finset.card (ext fun b => ?_)
      simp only [mem_union, mem_filter]
      refine ⟨fun h => h.elim And.left And.left, fun hb => ?_⟩
      have hbOpp := (mem_filter.mp (hk.symm ▸ hb : b ∈ oppBlock p q k)).2
      exact (lt_or_gt_of_ne (hReg b k (fun rfl => by omega))).elim
        (fun h1 => Or.inl ⟨hb, h1⟩) (fun h2 => Or.inr ⟨hb, h2⟩)
  have hPi := hPart i rfl
  have hPj := hPart j hOpp.symm
  refine ⟨by omega, ⟨((S.filter (fun b => Λ b < Λ i)).card : ℤ) -
      ((S.filter (fun b => Λ b < Λ j)).card : ℤ), by omega⟩, fun hNoMid => ?_⟩
  have hEq1 : S.filter (fun b => Λ b < Λ i) = S.filter (fun b => Λ b < Λ j) :=
    Subset.antisymm (fun b hb => by
      rcases mem_filter.mp hb with ⟨hbS, hbi⟩
      have hbOppJ := (mem_filter.mp (hOpp ▸ hbS : b ∈ oppBlock p q j)).2
      exact (lt_or_gt_of_ne (hReg b j (fun rfl => by omega))).elim
        (fun hbj => mem_filter.mpr ⟨hbS, hbj⟩)
        (fun hjb => False.elim (hNoMid b hbS ⟨hjb, hbi⟩))) hSub1
  rw [hEq1] at hPi ⊢
  omega
/-- For every regular, compact-dominant, integral `Λ`, `blattnerAnchor` is `K`-dominant. -/
theorem anchor_dominant (p q : ℕ) (Λ : Fin (p + q) → ℤ) (hReg : IsRegularChamber p q Λ)
    (hDom : IsDominantParam p q Λ) (hInt : IsIntegralParam p q Λ) :
    IsDominantWeight p q (blattnerAnchor p q Λ (even_anchor_num hInt)) := by
  have hStep2 : ∀ a b : Fin (p + q),
      ((a.val < p ∧ b.val < p) ∨ (p ≤ a.val ∧ p ≤ b.val)) → a.val < b.val → 2 ≤ Λ a - Λ b :=
    fun a b hS hL => by
      rcases hInt a with ⟨ma, hma⟩
      rcases hInt b with ⟨mb, hmb⟩
      rw [twoRhoTotal_apply] at hma hmb
      have hC := twoRhoCompact_sub_same hS
      have hLam := hDom a b hS hL
      rcases (twoRhoNoncomp_props hReg hS hLam).2.1 with ⟨mn, hmn⟩
      omega
  intro i j hSame hLe
  rcases eq_or_lt_of_le hLe with hEq | hLt
  · rw [Fin.ext hEq]
  · have hInd : ∀ m ≥ i.val, (hm : m < p + q) → ((i.val < p ∧ m < p) ∨ (p ≤ i.val ∧ p ≤ m)) →
        2 * ((m : ℤ) - (i.val : ℤ)) ≤ Λ i - Λ ⟨m, hm⟩ :=
      Nat.le_induction (fun _ _ => by simp) fun m hge ih hm1 hSm => by
        have hm0 := Nat.lt_of_succ_lt hm1
        have h1 := ih hm0 (hSm.elim (fun h => Or.inl ⟨h.1, Nat.lt_of_succ_lt h.2⟩)
          (fun h => Or.inr ⟨h.1, le_trans h.1 hge⟩))
        have h2 := hStep2 ⟨m, hm0⟩ ⟨m + 1, hm1⟩ (hSm.elim
          (fun h => Or.inl ⟨Nat.lt_of_succ_lt h.2, h.2⟩)
          (fun h => Or.inr ⟨le_trans h.1 hge, h.2⟩)) (Nat.lt_succ_self m)
        push_cast
        linarith
    have hLamDiff := hInd j.val (Nat.le_of_lt hLt) j.isLt hSame
    change 2 * ((j.val : ℤ) - (i.val : ℤ)) ≤ Λ i - Λ j at hLamDiff
    have hRN := (twoRhoNoncomp_props hReg hSame (hDom i j hSame hLt)).1
    have hTwoC := twoRhoCompact_sub_same hSame
    have hi := two_mul_anchor p q Λ (even_anchor_num hInt) i
    have hj := two_mul_anchor p q Λ (even_anchor_num hInt) j
    change blattnerAnchor p q Λ _ j ≤ blattnerAnchor p q Λ _ i
    linarith
private theorem swap_blockPerm {p q : ℕ} {i j : Fin (p + q)}
    (hSame : (i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val)) :
    Equiv.swap i j ∈ compactWeylSub p q := fun x => by
  by_cases hx1 : x = i
  · rw [hx1, Equiv.swap_apply_left]
    omega
  · by_cases hx2 : x = j
    · rw [hx2, Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
private theorem exists_adj_compact_inv {p q : ℕ} {w : CompactWeylGroup p q} (hwNe : w ≠ 1) :
    ∃ i j : Fin (p + q), ((i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val)) ∧
      j.val = i.val + 1 ∧ (w.1.symm j).val < (w.1.symm i).val := by
  let M := univ.filter (fun i : Fin (p + q) => w.1.symm i ≠ i)
  have hMne : M.Nonempty := nonempty_iff_ne_empty.mpr fun hEmpty => hwNe <| Subtype.ext <|
    Equiv.ext fun i => by
      have hiNot : i ∉ M := hEmpty ▸ notMem_empty i
      simp only [M, mem_filter, mem_univ, true_and, not_not] at hiNot
      change w.1 i = i
      exact (congrArg w.1 hiNot).symm.trans (w.1.apply_symm_apply i)
  let i₀ := M.min' hMne
  let a := w.1.symm i₀
  let b := w.1 i₀
  have haNe : a ≠ i₀ := (mem_filter.mp (min'_mem M hMne)).2
  have hbNe : b ≠ i₀ := fun hEq => haNe (by simpa [a, b] using congrArg w.1.symm hEq.symm)
  have hi₀LtA : i₀.val < a.val :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne haNe)).resolve_left fun hlt => by
      have haFix : w.1.symm a = a := by
        simpa [M] using fun haM => Nat.not_le_of_lt hlt (min'_le M a haM)
      exact haNe (w.1.symm.injective haFix)
  have hi₀LtB : i₀.val < b.val :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hbNe)).resolve_left fun hlt => by
      have hbNot : w.1.symm b = b := by
        simpa [M] using fun hbM => Nat.not_le_of_lt hlt (min'_le M b hbM)
      exact hbNe (hbNot.symm.trans (w.1.symm_apply_apply i₀))
  have hSameB : (i₀.val < p ∧ b.val < p) ∨ (p ≤ i₀.val ∧ p ≤ b.val) :=
    if h : i₀.val < p then Or.inl ⟨h, (w.2 i₀).mpr h⟩
    else Or.inr ⟨Nat.le_of_not_lt h, Nat.le_of_not_lt (mt (w.2 i₀).mp h)⟩
  have hInv : (w.1.symm b).val < (w.1.symm i₀).val := (w.1.symm_apply_apply i₀).symm ▸ hi₀LtA
  by_contra hNoAdj
  push Not at hNoAdj
  have hMono : ∀ m ≥ i₀.val, (hm : m < p + q) →
      ((i₀.val < p ∧ m < p) ∨ (p ≤ i₀.val ∧ p ≤ m)) →
      (w.1.symm i₀).val ≤ (w.1.symm ⟨m, hm⟩).val :=
    Nat.le_induction (fun _ _ => le_rfl) fun m hge ih hm1 hSm =>
      le_trans (ih (Nat.lt_of_succ_lt hm1)
        (hSm.elim (fun h => Or.inl ⟨h.1, Nat.lt_of_succ_lt h.2⟩)
          (fun h => Or.inr ⟨h.1, le_trans h.1 hge⟩)))
        (hNoAdj ⟨m, Nat.lt_of_succ_lt hm1⟩ ⟨m + 1, hm1⟩
          (hSm.elim (fun h => Or.inl ⟨Nat.lt_of_succ_lt h.2, h.2⟩)
            (fun h => Or.inr ⟨le_trans h.1 hge, h.2⟩)) rfl)
  exact Nat.not_le_of_lt hInv (hMono b.val (Nat.le_of_lt hi₀LtB) b.isLt hSameB)
private def stdEnergy (p q : ℕ) (w : CompactWeylGroup p q) : ℤ :=
  dotWeight (fun k => -(k.val : ℤ)) (compactAct w (fun k => -(k.val : ℤ)))
private def weylEnergy (p q : ℕ) (w : CompactWeylGroup p q) : ℕ :=
  Int.natAbs (univ.sup' univ_nonempty (stdEnergy p q) - stdEnergy p q w)
private theorem compactAct_adj_step {p q : ℕ} (w : CompactWeylGroup p q) {i j : Fin (p + q)}
    (hSame : (i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val))
    (hNeIJ : i ≠ j) (ξ : Fin (p + q) → ℤ) :
    (((w.1.symm j).val < p ∧ (w.1.symm i).val < p) ∨
      (p ≤ (w.1.symm j).val ∧ p ≤ (w.1.symm i).val)) ∧
    compactAct (⟨Equiv.swap i j, swap_blockPerm hSame⟩ * w) ξ - compactAct w ξ =
      (compactAct w ξ j - compactAct w ξ i) • rootVec (p + q) i j := by
  refine ⟨hSame.elim (fun h => Or.inl ⟨(w⁻¹.2 j).mpr h.2, (w⁻¹.2 i).mpr h.1⟩) (fun h =>
      Or.inr ⟨Nat.le_of_not_lt (mt (w⁻¹.2 j).mp (Nat.not_lt.mpr h.2)),
        Nat.le_of_not_lt (mt (w⁻¹.2 i).mp (Nat.not_lt.mpr h.1))⟩), funext fun x => ?_⟩
  change compactAct w ξ ((Equiv.swap i j).symm x) - compactAct w ξ x =
    (compactAct w ξ j - compactAct w ξ i) * rootVec (p + q) i j x
  rw [rootVec_apply, Equiv.symm_swap]
  by_cases hx1 : x = i
  · subst hx1
    rw [Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_right hNeIJ.symm]
    ring
  · by_cases hx2 : x = j
    · subst hx2
      rw [Equiv.swap_apply_right, ite_eq_right hNeIJ, ite_eq_left rfl]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, ite_eq_right (Ne.symm hx1),
        ite_eq_right (Ne.symm hx2)]
      ring
private theorem weylEnergy_lt_adj_step {p q : ℕ} (w : CompactWeylGroup p q) {i j : Fin (p + q)}
    (hSame : (i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val))
    (hLtIJ : i.val < j.val) (hInv : (w.1.symm j).val < (w.1.symm i).val) :
    weylEnergy p q (⟨Equiv.swap i j, swap_blockPerm hSame⟩ * w) < weylEnergy p q w := by
  set w' : CompactWeylGroup p q := ⟨Equiv.swap i j, swap_blockPerm hSame⟩ * w
  let σ : Fin (p + q) → ℤ := fun k => -(k.val : ℤ)
  have hDom : IsDominantParam p q σ := fun _ _ _ hlt => Int.neg_lt_neg (Nat.cast_lt.mpr hlt)
  have hStep := compactAct_adj_step w hSame (Fin.ne_of_val_ne (by omega)) σ
  have hDot := dotWeight_sub_right σ (compactAct w' σ) (compactAct w σ)
  rw [hStep.2, dotWeight_zsmul_right, dotWeight_rootVec] at hDot
  have hProd := mul_pos (sub_pos.mpr (hDom _ _ hStep.1 hInv)) (sub_pos.mpr (hDom i j hSame hLtIJ))
  change _ = stdEnergy p q w' - stdEnergy p q w at hDot
  dsimp only [compactAct] at hDot
  have hDiff : stdEnergy p q w < stdEnergy p q w' := by linarith
  have hLeW := le_sup' (stdEnergy p q) (mem_univ w)
  have hLeW' := le_sup' (stdEnergy p q) (mem_univ w')
  unfold weylEnergy
  omega
private theorem strict_rearrange_compact {p q : ℕ} {ℓ ξ : Fin (p + q) → ℤ}
    (hℓ : IsDominantParam p q ℓ) (hξ : IsDominantParam p q ξ) :
    ∀ E : ℕ, ∀ w : CompactWeylGroup p q,
      weylEnergy p q w = E → w ≠ 1 → dotWeight ℓ (compactAct w ξ) < dotWeight ℓ ξ := by
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro w hE hwNe
    obtain ⟨i, j, hSame, hAdj, hInv⟩ := exists_adj_compact_inv hwNe
    let w' : CompactWeylGroup p q := ⟨Equiv.swap i j, swap_blockPerm hSame⟩ * w
    have hStep := compactAct_adj_step w hSame (Fin.ne_of_val_ne (by omega)) ξ
    have hDot := dotWeight_sub_right ℓ (compactAct w' ξ) (compactAct w ξ)
    rw [hStep.2, dotWeight_zsmul_right, dotWeight_rootVec] at hDot
    dsimp only [compactAct] at hDot
    have hJump : dotWeight ℓ (compactAct w ξ) < dotWeight ℓ (compactAct w' ξ) := by
      linarith [mul_pos (sub_pos.mpr (hξ _ _ hStep.1 hInv)) (sub_pos.mpr (hℓ i j hSame (by omega)))]
    by_cases hw'1 : w' = 1
    · rw [hw'1, compactAct_one] at hJump
      exact hJump
    · exact lt_trans hJump (ih _ (hE ▸ weylEnergy_lt_adj_step w hSame (by omega) hInv) w' rfl hw'1)
/-- At the minimal `K`-type `blattnerAnchor`, the Blattner alternating sum equals `1`. -/
theorem blattnerMult_anchor (p q : ℕ) (Λ : Fin (p + q) → ℤ) (hReg : IsRegularChamber p q Λ)
    (hDom : IsDominantParam p q Λ) (hInt : IsIntegralParam p q Λ) :
    blattnerMult p q Λ hInt (blattnerAnchor p q Λ (even_anchor_num hInt)) = 1 := by
  let μ₀ := blattnerAnchor p q Λ (even_anchor_num hInt)
  unfold blattnerMult
  rw [← add_sum_erase univ _ (mem_univ (1 : CompactWeylGroup p q)),
    compactSign_one, one_mul, blattnerShift_anchor p q Λ hInt, kostantCount_zero, Nat.cast_one]
  suffices hRest : ∑ w ∈ univ.erase (1 : CompactWeylGroup p q), compactSign w *
      (kostantCount p q Λ (blattnerShift p q Λ w μ₀ (even_shift_num hInt w μ₀)) : ℤ) = 0 by
    rw [hRest, add_zero]
  refine sum_eq_zero fun w hw => ?_
  suffices hZero : kostantCount p q Λ (blattnerShift p q Λ w μ₀ (even_shift_num hInt w μ₀)) = 0 by
    rw [hZero, Nat.cast_zero, mul_zero]
  apply kostantCount_outside_half
  let ξ₀ := Λ + twoRhoNoncomp p q Λ
  have hξDom : IsDominantParam p q ξ₀ := fun i j hSame hLt => by
    have hL := hDom i j hSame hLt
    have hR := (twoRhoNoncomp_props hReg hSame hL).1
    simp only [ξ₀, Pi.add_apply]
    linarith
  have hEqShift : (2 : ℤ) • blattnerShift p q Λ w μ₀ (even_shift_num hInt w μ₀) =
      compactAct w ξ₀ - ξ₀ := funext fun i => by
    have h1 := two_mul_shift p q Λ w μ₀ (even_shift_num hInt w μ₀) i
    have h2 := two_mul_anchor p q Λ (even_anchor_num hInt) (w.1.symm i)
    change (2 : ℤ) • blattnerShift p q Λ w μ₀ _ i =
      (Λ (w.1.symm i) + twoRhoNoncomp p q Λ (w.1.symm i)) - (Λ i + twoRhoNoncomp p q Λ i)
    rw [two_zsmul]
    linarith
  have hPair := dotWeight_zsmul_right Λ 2 (blattnerShift p q Λ w μ₀ (even_shift_num hInt w μ₀))
  rw [hEqShift, dotWeight_sub_right] at hPair
  linarith [strict_rearrange_compact hDom hξDom _ w rfl (ne_of_mem_erase hw)]
private def singlePair {n : ℕ} (ab : Fin n × Fin n) (m : ℕ) : (Fin n × Fin n) → ℕ :=
  fun xy => if xy = ab then m else 0
private theorem subsetRootSum_add_fn {n : ℕ} (R : Finset (Fin n × Fin n))
    (c₁ c₂ : (Fin n × Fin n) → ℕ) :
    subsetRootSum n R (c₁ + c₂) = subsetRootSum n R c₁ + subsetRootSum n R c₂ := funext fun k => by
  rw [Pi.add_apply, subsetRootSum_apply, subsetRootSum_apply, subsetRootSum_apply,
    ← sum_add_distrib]
  refine sum_congr rfl fun xy _ => ?_
  simp only [Pi.add_apply, Nat.cast_add]
  ring
private theorem subsetRootSum_single {n : ℕ} {R : Finset (Fin n × Fin n)}
    {ab : Fin n × Fin n} (hab : ab ∈ R) (m : ℕ) :
    subsetRootSum n R (singlePair ab m) = (m : ℤ) • rootVec n ab.1 ab.2 := funext fun k => by
  rw [subsetRootSum_apply, Pi.smul_apply, smul_eq_mul, ← add_sum_erase R _ hab]
  simp only [singlePair, ↓reduceIte]
  rw [sum_eq_zero fun x hx => by simp [ne_of_mem_erase hx], add_zero]
private theorem noncompact_not_both {p q : ℕ} {i j : Fin (p + q)}
    (hSame : (i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val))
    {uv : Fin (p + q) × Fin (p + q)} (hNC : IsNoncompactPair p q uv) :
    ¬ (uv.1 ∈ ({i, j} : Finset _) ∧ uv.2 ∈ ({i, j} : Finset _)) := by
  rintro ⟨hA, hB⟩
  simp only [mem_insert, mem_singleton] at hA hB
  rcases hNC with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals rcases hA with eA | eA
  all_goals rcases hB with eB | eB
  all_goals rw [eA] at h1
  all_goals rw [eB] at h2
  all_goals omega
private theorem cone_step_adj {p q : ℕ} {Λ : Fin (p + q) → ℤ} {i j : Fin (p + q)}
    (hSame : (i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val))
    (hNeIJ : i ≠ j) (hLamLt : Λ j < Λ i) (D : ℕ) : ∀ c : (Fin (p + q) × Fin (p + q)) → ℕ,
      (∀ uv, uv ∉ noncompactPairs p q Λ → c uv = 0) →
      D ≤ ∑ uv ∈ (noncompactPairs p q Λ).filter (fun uv => uv.1 = j ∨ uv.2 = i), c uv →
      (subsetRootSum (p + q) (noncompactPairs p q Λ) c + (D : ℤ) • rootVec (p + q) i j) ∈
        noncompactCone p q Λ := by
  induction D with
  | zero =>
    intro c hcSupp _
    rw [Nat.cast_zero, zero_smul, add_zero]
    exact ⟨⟨c, hcSupp, rfl⟩⟩
  | succ D ih =>
    intro c hcSupp hSumLe
    set avail := (noncompactPairs p q Λ).filter (fun uv => uv.1 = j ∨ uv.2 = i)
    obtain ⟨uv, huvMem, huvNz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x ∈ avail, c x ≠ 0 by omega)
    have huvPos : 1 ≤ c uv := Nat.one_le_iff_ne_zero.mpr huvNz
    rcases mem_filter.mp huvMem with ⟨huvNC, hEnd⟩
    have huvNB := noncompact_not_both hSame (mem_filter.mp (mem_filter.mp huvNC).1).2
    let uv' : Fin (p + q) × Fin (p + q) := if uv.1 = j then (i, uv.2) else (uv.1, j)
    have huvProp : uv' ∈ noncompactPairs p q Λ ∧ uv' ∉ avail ∧
        rootVec (p + q) uv'.1 uv'.2 - rootVec (p + q) uv.1 uv.2 = rootVec (p + q) i j := by
      have hNC0 := (mem_filter.mp (mem_filter.mp huvNC).1).2
      have hLt0 := (mem_filter.mp huvNC).2
      by_cases e1 : uv.1 = j
      · have u2neI : uv.2 ≠ i := fun h => huvNB ⟨by simp [e1], by simp [h]⟩
        have hEq' : uv' = (i, uv.2) := ite_eq_left e1
        refine ⟨hEq' ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            show (i.val < p ∧ p ≤ uv.2.val) ∨ (p ≤ i.val ∧ uv.2.val < p) by
              rcases hNC0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              all_goals rw [e1] at h1
              · exact Or.inl ⟨by omega, h2⟩
              · exact Or.inr ⟨by omega, h2⟩⟩,
          lt_trans (e1 ▸ hLt0) hLamLt⟩, hEq' ▸ fun hIn => (mem_filter.mp hIn).2.elim hNeIJ u2neI,
          funext fun k => ?_⟩
        rw [hEq', show uv = (j, uv.2) from Prod.ext e1 rfl]
        simp only [Pi.sub_apply, rootVec_apply]
        ring
      · have e2 : uv.2 = i := hEnd.resolve_left e1
        have hEq' : uv' = (uv.1, j) := ite_eq_right e1
        refine ⟨hEq' ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            show (uv.1.val < p ∧ p ≤ j.val) ∨ (p ≤ uv.1.val ∧ j.val < p) by
              rcases hNC0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              all_goals rw [e2] at h2
              · exact Or.inl ⟨h1, by omega⟩
              · exact Or.inr ⟨h1, by omega⟩⟩,
          lt_trans hLamLt (e2 ▸ hLt0)⟩,
          hEq' ▸ fun hIn => (mem_filter.mp hIn).2.elim e1 (fun h => hNeIJ h.symm),
          funext fun k => ?_⟩
        rw [hEq', show uv = (uv.1, i) from Prod.ext rfl e2]
        simp only [Pi.sub_apply, rootVec_apply]
        ring
    let c₀ : (Fin (p + q) × Fin (p + q)) → ℕ := fun xy => c xy - singlePair uv 1 xy
    have hcEq : c₀ + singlePair uv 1 = c := funext fun xy => by
      by_cases hxy : xy = uv
      · subst hxy
        simp only [c₀, singlePair, Pi.add_apply, ↓reduceIte]
        omega
      · simp [c₀, singlePair, hxy]
    let c' := c₀ + singlePair uv' 1
    have hc'Supp : ∀ xy, xy ∉ noncompactPairs p q Λ → c' xy = 0 := fun xy hxy => by
      simp [c', c₀, singlePair, show xy ≠ uv' from fun h => hxy (h ▸ huvProp.1), hcSupp xy hxy]
    have hAvailSum : ∑ xy ∈ avail, c' xy + 1 = ∑ xy ∈ avail, c xy := by
      rw [sum_congr rfl fun xy hxy => show c' xy = c₀ xy by
          simp [c', singlePair, show xy ≠ uv' from fun h => huvProp.2.1 (h ▸ hxy)], ← hcEq]
      simp only [Pi.add_apply, sum_add_distrib]
      rw [← add_sum_erase avail (singlePair uv 1) huvMem]
      simp only [singlePair, ↓reduceIte]
      rw [sum_eq_zero (s := avail.erase uv) fun x hx => ite_eq_right (ne_of_mem_erase hx), add_zero]
    have h1 := subsetRootSum_add_fn (noncompactPairs p q Λ) c₀ (singlePair uv 1)
    have h2 := subsetRootSum_add_fn (noncompactPairs p q Λ) c₀ (singlePair uv' 1)
    rw [hcEq, subsetRootSum_single huvNC] at h1
    rw [subsetRootSum_single huvProp.1] at h2
    have hGoalEq : subsetRootSum (p + q) (noncompactPairs p q Λ) c +
        ((D + 1 : ℕ) : ℤ) • rootVec (p + q) i j =
        subsetRootSum (p + q) (noncompactPairs p q Λ) c' + (D : ℤ) • rootVec (p + q) i j := by
      dsimp only [c']
      rw [h2, h1, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, ← huvProp.2.2]
      abel
    rw [hGoalEq]
    exact ih c' hc'Supp (by omega)
private theorem shift_cone_to_anchor {p q : ℕ} {Λ μ : Fin (p + q) → ℤ}
    (hReg : IsRegularChamber p q Λ) (hDom : IsDominantParam p q Λ)
    (hInt : IsIntegralParam p q Λ) (hMu : IsDominantWeight p q μ) (E : ℕ) :
    ∀ w : CompactWeylGroup p q, weylEnergy p q w = E →
      blattnerShift p q Λ w μ (even_shift_num hInt w μ) ∈ noncompactCone p q Λ →
      (μ - blattnerAnchor p q Λ (even_anchor_num hInt)) ∈ noncompactCone p q Λ := by
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro w hE hInCone
    by_cases hw1 : w = 1
    · subst hw1
      have hEq : blattnerShift p q Λ 1 μ (even_shift_num hInt 1 μ) =
          μ - blattnerAnchor p q Λ (even_anchor_num hInt) := funext fun x => by
        have hx1 := two_mul_shift p q Λ 1 μ (even_shift_num hInt 1 μ) x
        have hx2 := two_mul_anchor p q Λ (even_anchor_num hInt) x
        change 2 * blattnerShift p q Λ 1 μ _ x =
          2 * μ x + twoRhoCompact p q x - (Λ x + twoRhoNoncomp p q Λ x) at hx1
        change blattnerShift p q Λ 1 μ _ x = μ x - blattnerAnchor p q Λ _ x
        omega
      rwa [← hEq]
    · obtain ⟨i, j, hSame, hAdj, hInv⟩ := exists_adj_compact_inv hw1
      have hNeIJ : i ≠ j := Fin.ne_of_val_ne (by omega)
      have hLamLt : Λ j < Λ i := hDom i j hSame (by omega)
      let w' : CompactWeylGroup p q := ⟨Equiv.swap i j, swap_blockPerm hSame⟩ * w
      have hELt : weylEnergy p q w' < E := hE ▸ weylEnergy_lt_adj_step w hSame (by omega) hInv
      let ξ := (2 : ℤ) • μ + twoRhoCompact p q
      have hStep := compactAct_adj_step w hSame hNeIJ ξ
      have hMuLe := hMu _ _ hStep.1 (Nat.le_of_lt hInv)
      have hRho := twoRhoCompact_sub_same hStep.1
      have hξJ : compactAct w ξ j = 2 * μ (w.1.symm j) + twoRhoCompact p q (w.1.symm j) := rfl
      have hξI : compactAct w ξ i = 2 * μ (w.1.symm i) + twoRhoCompact p q (w.1.symm i) := rfl
      have hξJumpPos : 0 < compactAct w ξ j - compactAct w ξ i := by
        rw [hξJ, hξI]
        omega
      rcases (⟨μ (w.1.symm j) - μ (w.1.symm i) + (((w.1.symm i).val : ℤ) - ((w.1.symm j).val : ℤ)),
        by linarith [hξJ, hξI]⟩ : Even (compactAct w ξ j - compactAct w ξ i)) with ⟨dInt, hdInt⟩
      let D : ℕ := Int.natAbs dInt
      have hD : (D : ℤ) = dInt := Int.natAbs_of_nonneg (by omega)
      let ν := blattnerShift p q Λ w μ (even_shift_num hInt w μ)
      let ν' := blattnerShift p q Λ w' μ (even_shift_num hInt w' μ)
      have hShiftStep : ν' = ν + (D : ℤ) • rootVec (p + q) i j := funext fun x => by
        have hx1 := two_mul_shift p q Λ w μ (even_shift_num hInt w μ) x
        have hx2 := two_mul_shift p q Λ w' μ (even_shift_num hInt w' μ) x
        have hxS := congrFun hStep.2 x
        change 2 * ν x = compactAct w ξ x - (Λ x + twoRhoNoncomp p q Λ x) at hx1
        change 2 * ν' x = compactAct w' ξ x - (Λ x + twoRhoNoncomp p q Λ x) at hx2
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hxS
        change compactAct w' ξ x - compactAct w ξ x = _ at hxS
        rw [hdInt, add_mul] at hxS
        change ν' x = (ν + (D : ℤ) • rootVec (p + q) i j) x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hD]
        linarith
      refine ih _ hELt w' rfl ?_
      change ν' ∈ noncompactCone p q Λ
      rw [hShiftStep]
      rcases hInCone with ⟨⟨c, hcSupp, hcSum⟩⟩
      change subsetRootSum (p + q) (noncompactPairs p q Λ) c = ν at hcSum
      by_cases hMid : ∃ b ∈ oppBlock p q i, Λ j < Λ b ∧ Λ b < Λ i
      · rcases hMid with ⟨b, hbOppI, hjb, hbi⟩
        have hbOppJ : b ∈ oppBlock p q j := oppBlock_eq_of_same hSame ▸ hbOppI
        have hibNC : (i, b) ∈ noncompactPairs p q Λ :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hbOppI).2⟩, hbi⟩
        have hbjNC : (b, j) ∈ noncompactPairs p q Λ := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hbOppJ).2.elim (fun h => Or.inr ⟨h.2, h.1⟩)
            (fun h => Or.inl ⟨h.2, h.1⟩)⟩, hjb⟩
        refine ⟨⟨c + singlePair (i, b) D + singlePair (b, j) D, ⟨fun xy hxy => ?_, ?_⟩⟩⟩
        · simp [singlePair, show xy ≠ (b, j) from fun h => hxy (h ▸ hbjNC),
            show xy ≠ (i, b) from fun h => hxy (h ▸ hibNC), hcSupp xy hxy]
        · rw [← hcSum, subsetRootSum_add_fn, subsetRootSum_add_fn,
            subsetRootSum_single hibNC, subsetRootSum_single hbjNC, add_assoc, ← smul_add,
            show rootVec (p + q) i b + rootVec (p + q) b j = rootVec (p + q) i j from
              funext fun x => by
                simp only [Pi.add_apply, rootVec_apply]
                ring]
      · push Not at hMid
        have hRN := (twoRhoNoncomp_props hReg hSame hLamLt).2.2
          (fun b hb ⟨h1, h2⟩ => not_le_of_gt h2 (hMid b hb h1))
        have hiD := two_mul_shift p q Λ w μ (even_shift_num hInt w μ) i
        have hjD := two_mul_shift p q Λ w μ (even_shift_num hInt w μ) j
        change 2 * ν i = compactAct w ξ i - (Λ i + twoRhoNoncomp p q Λ i) at hiD
        change 2 * ν j = compactAct w ξ j - (Λ j + twoRhoNoncomp p q Λ j) at hjD
        have hDleDiff : (D : ℤ) ≤ ν j - ν i := by omega
        have hDiffLeAvail : ν j - ν i ≤ ((∑ uv ∈ (noncompactPairs p q Λ).filter
            (fun uv => uv.1 = j ∨ uv.2 = i), c uv : ℕ) : ℤ) := by
          rw [← hcSum, subsetRootSum_apply, subsetRootSum_apply, ← sum_sub_distrib, Nat.cast_sum,
            sum_filter]
          refine sum_le_sum fun uv huv => ?_
          have hNB := noncompact_not_both hSame (mem_filter.mp (mem_filter.mp huv).1).2
          have hcNN : (0 : ℤ) ≤ (c uv : ℤ) := Nat.cast_nonneg _
          by_cases hAv : uv.1 = j ∨ uv.2 = i
          · rw [ite_eq_left hAv]
            have hBnd : rootVec (p + q) uv.1 uv.2 j - rootVec (p + q) uv.1 uv.2 i ≤ 1 := by
              rw [rootVec_apply, rootVec_apply]
              by_cases h1 : uv.1 = j
              · have h2 : uv.2 ≠ i := fun h => hNB ⟨by simp [h1], by simp [h]⟩
                rw [ite_eq_left h1, show (if uv.2 = i then (1 : ℤ) else 0) = 0 from ite_eq_right h2]
                split_ifs
                all_goals omega
              · rw [ite_eq_right h1]
                split_ifs
                all_goals omega
            nlinarith
          · rw [ite_eq_right hAv]
            push Not at hAv
            have hBnd : rootVec (p + q) uv.1 uv.2 j - rootVec (p + q) uv.1 uv.2 i ≤ 0 := by
              rw [rootVec_apply, rootVec_apply, ite_eq_right hAv.1, ite_eq_right hAv.2]
              split_ifs
              all_goals omega
            nlinarith
        rw [← hcSum]
        exact cone_step_adj hSame hNeIJ hLamLt D c hcSupp
          (Nat.cast_le.mp (le_trans hDleDiff hDiffLeAvail))
/-- Vanishing of `blattnerMult` on `K`-dominant weights outside `μ₀ + C(Δ⁺(𝔭_ℂ))`. -/
theorem blattnerMult_outside (p q : ℕ) (Λ μ : Fin (p + q) → ℤ) (hReg : IsRegularChamber p q Λ)
    (hDom : IsDominantParam p q Λ) (hInt : IsIntegralParam p q Λ) (hMu : IsDominantWeight p q μ)
    (hOut : (μ - blattnerAnchor p q Λ (even_anchor_num hInt)) ∉ noncompactCone p q Λ) :
    blattnerMult p q Λ hInt μ = 0 :=
  sum_eq_zero fun w _ => by
    have hZero : kostantCount p q Λ (blattnerShift p q Λ w μ (even_shift_num hInt w μ)) = 0 :=
      (kostantCount_eq_zero_iff p q Λ _).mpr fun hIn =>
        hOut (shift_cone_to_anchor hReg hDom hInt hMu _ w rfl hIn)
    rw [hZero, Nat.cast_zero, mul_zero]

/-! ### 3. Weyl Denominators, Regular Torus Guard, and Character Formula -/
/-- Positive compact root index pairs `Δ⁺(𝔨_ℂ)` within the `U(p)` and `U(q)` diagonal blocks. -/
def compactPosPairs (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := univ.filter (fun ij =>
  ((ij.1.val < p ∧ ij.2.val < p) ∨ (p ≤ ij.1.val ∧ p ≤ ij.2.val)) ∧ ij.1.val < ij.2.val)
/-- Exact count identity `2 * |Δ⁺(𝔨_ℂ)| + (p + q) = p² + q²` for compact positive roots. -/
theorem card_compactPosPairs (p q : ℕ) :
    2 * (compactPosPairs p q).card + (p + q) = p * p + q * q := by
  let sameSet := univ \ allNoncompactPairs p q
  let negPairs : Finset (Fin (p + q) × Fin (p + q)) := univ.filter (fun ij =>
    ((ij.1.val < p ∧ ij.2.val < p) ∨ (p ≤ ij.1.val ∧ p ≤ ij.2.val)) ∧ ij.2.val < ij.1.val)
  let diagPairs : Finset (Fin (p + q) × Fin (p + q)) := univ.filter (fun ij => ij.1 = ij.2)
  have hSwap : negPairs.card = (compactPosPairs p q).card :=
    Finset.card_bij (fun ij _ => ij.swap)
      (fun ij hij => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hij).2.1.elim
        (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩), (mem_filter.mp hij).2.2⟩)
      (fun _ _ _ _ hEq => Prod.swap_injective hEq)
      (fun ij hij => ⟨ij.swap, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hij).2.1.elim
        (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩), (mem_filter.mp hij).2.2⟩,
        Prod.swap_swap ij⟩)
  have hDiag : diagPairs.card = p + q := (Finset.card_bij (fun ij _ => ij.1) (fun _ _ => mem_univ _)
    (fun u hu v hv hEq => Prod.ext hEq (((mem_filter.mp hu).2.symm.trans hEq).trans
      (mem_filter.mp hv).2))
    (fun i _ => ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)).trans (by simp)
  have hDisj1 : Disjoint (compactPosPairs p q) negPairs :=
    disjoint_left.mpr fun _ h1 h2 => lt_asymm (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
  have hDisj2 : Disjoint (compactPosPairs p q ∪ negPairs) diagPairs :=
    disjoint_left.mpr fun _ h12 hd => (mem_union.mp h12).elim
      (fun h => lt_irrefl _ ((mem_filter.mp hd).2 ▸ (mem_filter.mp h).2.2))
      (fun h => lt_irrefl _ ((mem_filter.mp hd).2 ▸ (mem_filter.mp h).2.2))
  have hUnionSame : (compactPosPairs p q ∪ negPairs) ∪ diagPairs = sameSet := ext fun ij => by
    change ij ∈ (compactPosPairs p q ∪ negPairs) ∪ diagPairs ↔
      ij ∈ univ \ univ.filter (fun xy : Fin (p + q) × Fin (p + q) =>
        (xy.1.val < p ∧ p ≤ xy.2.val) ∨ (p ≤ xy.1.val ∧ xy.2.val < p))
    simp only [compactPosPairs, negPairs, diagPairs,
      mem_union, mem_sdiff, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  dsimp only [sameSet] at hUnionSame
  have hTot := card_sdiff_add_card_eq_card (subset_univ (allNoncompactPairs p q))
  rw [← hUnionSame, card_union_of_disjoint hDisj2, card_union_of_disjoint hDisj1,
    hSwap, hDiag, card_allNoncompactPairs, card_univ, Fintype.card_prod, Fintype.card_fin] at hTot
  linarith
/-- Compact Weyl denominator `Δ_K(u) = ∏_{(i, j) ∈ Δ⁺(𝔨_ℂ)} (u_i u_j⁻¹ - u_i⁻¹ u_j)`. -/
noncomputable def weylDenomComp (p q : ℕ) (u : Fin (p + q) → ℂ) : ℂ :=
  ∏ ij ∈ compactPosPairs p q, (u ij.1 * (u ij.2)⁻¹ - (u ij.1)⁻¹ * u ij.2)
/-- Noncompact Weyl denominator `Δ_n(u) = ∏_{(i, j) ∈ Δ⁺(𝔭_ℂ)} (u_i u_j⁻¹ - u_i⁻¹ u_j)`. -/
noncomputable def weylDenomNonc (p q : ℕ) (Λ : Fin (p + q) → ℤ) (u : Fin (p + q) → ℂ) : ℂ :=
  ∏ ij ∈ noncompactPairs p q Λ, (u ij.1 * (u ij.2)⁻¹ - (u ij.1)⁻¹ * u ij.2)
/-- Regular double-cover torus guard `∀ i, u i ≠ 0`, `Δ_K(u) ≠ 0`, and `Δ_n(u) ≠ 0`. -/
def IsRegularTorus (p q : ℕ) (Λ : Fin (p + q) → ℤ) (u : Fin (p + q) → ℂ) : Prop :=
  (∀ i : Fin (p + q), u i ≠ 0) ∧ weylDenomComp p q u ≠ 0 ∧ weylDenomNonc p q Λ u ≠ 0
/-- `W(K, T)`-invariance `Δ_n(u ∘ w) = Δ_n(u)` of the noncompact Weyl denominator. -/
theorem weylDenomNonc_act (p q : ℕ) (Λ : Fin (p + q) → ℤ) (hReg : IsRegularChamber p q Λ)
    (w : CompactWeylGroup p q) (u : Fin (p + q) → ℂ) :
    weylDenomNonc p q Λ (fun i => u (w.1 i)) = weylDenomNonc p q Λ u := by
  let upperLower : Finset (Fin (p + q) × Fin (p + q)) :=
    univ.filter (fun ij => ij.1.val < p ∧ p ≤ ij.2.val)
  let flipSet := upperLower.filter (fun ij => Λ ij.1 < Λ ij.2)
  have hDecomp : ∀ v : Fin (p + q) → ℂ, weylDenomNonc p q Λ v = (-1 : ℂ) ^ flipSet.card *
      ∏ ij ∈ upperLower, (v ij.1 * (v ij.2)⁻¹ - (v ij.1)⁻¹ * v ij.2) := fun v => by
    let keepSet := upperLower.filter (fun ij => Λ ij.2 < Λ ij.1)
    have hNC : noncompactPairs p q Λ = keepSet ∪ flipSet.image Prod.swap := ext fun ij => by
      simp only [keepSet, flipSet, upperLower, mem_union, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun hij => (mem_filter.mp (mem_filter.mp hij).1).2.elim
        (fun h => Or.inl ⟨h, (mem_filter.mp hij).2⟩)
        (fun h => Or.inr ⟨ij.swap, ⟨⟨h.2, h.1⟩, (mem_filter.mp hij).2⟩, Prod.swap_swap ij⟩), ?_⟩
      rintro (⟨h, hlt⟩ | ⟨ab, ⟨h, hlt⟩, rfl⟩)
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inl h⟩, hlt⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h.2, h.1⟩⟩, hlt⟩
    have hDisjNC : Disjoint keepSet (flipSet.image Prod.swap) := disjoint_left.mpr fun _ h1 h2 => by
      rcases mem_image.mp h2 with ⟨ab, hab, rfl⟩
      have ha := (mem_filter.mp (mem_filter.mp h1).1).2.1
      have hb := (mem_filter.mp (mem_filter.mp hab).1).2.2
      dsimp only [Prod.swap] at ha
      omega
    have hPartUL : keepSet ∪ flipSet = upperLower := ext fun ij => by
      simp only [keepSet, flipSet, mem_union, mem_filter]
      refine ⟨fun h => h.elim And.left And.left, fun hUL => ?_⟩
      have hB := (mem_filter.mp hUL).2
      exact (lt_or_gt_of_ne (hReg ij.1 ij.2 (Fin.ne_of_val_ne (by omega)))).elim
        (fun hlt => Or.inr ⟨hUL, hlt⟩) (fun hgt => Or.inl ⟨hUL, hgt⟩)
    have hDisjUL : Disjoint keepSet flipSet :=
      disjoint_left.mpr fun _ h1 h2 => lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    unfold weylDenomNonc
    rw [hNC, prod_union hDisjNC, prod_image (fun _ _ _ _ h => Prod.swap_injective h),
      show ∏ x ∈ flipSet, (v x.swap.1 * (v x.swap.2)⁻¹ - (v x.swap.1)⁻¹ * v x.swap.2) =
        (-1 : ℂ) ^ flipSet.card * ∏ x ∈ flipSet, (v x.1 * (v x.2)⁻¹ - (v x.1)⁻¹ * v x.2) by
        rw [← prod_const (-1 : ℂ), ← prod_mul_distrib]
        refine prod_congr rfl fun x _ => ?_
        dsimp [Prod.swap]
        ring,
      ← mul_assoc, mul_comm (∏ ij ∈ keepSet, _) ((-1 : ℂ) ^ flipSet.card),
      mul_assoc, ← prod_union hDisjUL, hPartUL]
  rw [hDecomp, hDecomp]
  exact congrArg ((-1 : ℂ) ^ flipSet.card * ·) <| Finset.prod_bij (fun ij _ => (w.1 ij.1, w.1 ij.2))
    (fun ij hij => mem_filter.mpr ⟨mem_univ _, (w.2 ij.1).mpr (mem_filter.mp hij).2.1,
      Nat.le_of_not_lt (mt (w.2 ij.2).mp (Nat.not_lt.mpr (mem_filter.mp hij).2.2))⟩)
    (fun _ _ _ _ hEq => Prod.ext (w.1.injective (Prod.mk.inj hEq).1)
      (w.1.injective (Prod.mk.inj hEq).2))
    (fun ij hij => ⟨(w.1.symm ij.1, w.1.symm ij.2),
      mem_filter.mpr ⟨mem_univ _, (w⁻¹.2 ij.1).mpr (mem_filter.mp hij).2.1,
        Nat.le_of_not_lt (mt (w⁻¹.2 ij.2).mp (Nat.not_lt.mpr (mem_filter.mp hij).2.2))⟩,
      Prod.ext (w.1.apply_symm_apply ij.1) (w.1.apply_symm_apply ij.2)⟩) (fun _ _ => rfl)
/-- Harish-Chandra character value on `T ∩ K` (double-cover torus `u`). -/
noncomputable def hcCharVal (p q : ℕ) (Λ : Fin (p + q) → ℤ) (u : Fin (p + q) → ℂ) : ℂ :=
  (∑ w : CompactWeylGroup p q, compactSign w * charMonomial u (compactAct w Λ)) /
    (weylDenomComp p q u * weylDenomNonc p q Λ u)
private theorem charMonomial_compactAct {p q : ℕ} (u : Fin (p + q) → ℂ)
    (w : CompactWeylGroup p q) (ξ : Fin (p + q) → ℤ) :
    charMonomial u (compactAct w ξ) = charMonomial (fun i => u (w.1 i)) ξ :=
  (Equiv.prod_comp w.1 (fun k => (u k) ^ (compactAct w ξ k))).symm.trans <|
    prod_congr rfl fun i _ => by
      change (u (w.1 i)) ^ (ξ (w.1.symm (w.1 i))) = (u (w.1 i)) ^ (ξ i)
      rw [w.1.symm_apply_apply]
/-- Hecht-Schmid / Knapp regular-torus `K`-character expansion under `IsRegularTorus p q Λ u`. -/
theorem hc_char_formula (p q : ℕ) (Λ : Fin (p + q) → ℤ) (u : Fin (p + q) → ℂ)
    (hReg : IsRegularChamber p q Λ) (hTor : IsRegularTorus p q Λ u) :
    (∀ w : CompactWeylGroup p q, ∀ ij ∈ noncompactPairs p q Λ,
      1 - charMonomial u ((-2 : ℤ) • compactAct w (rootVec (p + q) ij.1 ij.2)) ≠ 0) ∧
    hcCharVal p q Λ u * weylDenomComp p q u = ∑ w : CompactWeylGroup p q,
      (compactSign w : ℂ) * charMonomial u (compactAct w (Λ - twoRhoNoncomp p q Λ)) *
        ∏ ij ∈ noncompactPairs p q Λ,
          (1 - charMonomial u ((-2 : ℤ) • compactAct w (rootVec (p + q) ij.1 ij.2)))⁻¹ := by
  rcases hTor with ⟨huNz, hCompNz, hNoncNz⟩
  have hFactorId : ∀ w : CompactWeylGroup p q, weylDenomNonc p q Λ u =
      charMonomial u (compactAct w (twoRhoNoncomp p q Λ)) * ∏ ij ∈ noncompactPairs p q Λ,
        (1 - charMonomial u ((-2 : ℤ) • compactAct w (rootVec (p + q) ij.1 ij.2))) := fun w => by
    rw [← weylDenomNonc_act p q Λ hReg w u]
    have hvNz : ∀ i : Fin (p + q), u (w.1 i) ≠ 0 := fun i => huNz (w.1 i)
    have hVecProd : charMonomial (fun i => u (w.1 i)) (twoRhoNoncomp p q Λ) =
        ∏ ij ∈ noncompactPairs p q Λ,
          charMonomial (fun i => u (w.1 i)) (rootVec (p + q) ij.1 ij.2) := by
      change charMonomial (fun i => u (w.1 i))
        (∑ ij ∈ noncompactPairs p q Λ, rootVec (p + q) ij.1 ij.2) = _
      induction (noncompactPairs p q Λ) using Finset.cons_induction with
      | empty => exact charMonomial_zero _
      | cons a s _ ih => rw [sum_cons, charMonomial_add hvNz, ih, prod_cons]
    rw [charMonomial_compactAct, hVecProd, ← prod_mul_distrib]
    unfold weylDenomNonc
    refine prod_congr rfl fun ij hij => ?_
    have hNeIJ : ij.1 ≠ ij.2 := ne_of_isNoncompactPair (mem_filter.mp (mem_filter.mp hij).1).2
    have hActEq : (-2 : ℤ) • compactAct w (rootVec (p + q) ij.1 ij.2) =
        compactAct w (rootVec (p + q) ij.2 ij.1 + rootVec (p + q) ij.2 ij.1) := funext fun k => by
      simp only [compactAct, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hSwap := congrFun (rootVec_swap (p + q) ij.1 ij.2) (w.1.symm k)
      simp only [Pi.neg_apply] at hSwap
      linarith
    rw [hActEq, charMonomial_compactAct, charMonomial_add hvNz]
    have hMono : ∀ a b : Fin (p + q), a ≠ b →
        charMonomial (fun i => u (w.1 i)) (rootVec (p + q) a b) =
          u (w.1 a) * (u (w.1 b))⁻¹ := fun a b hab => by
      change ∏ x : Fin (p + q), (u (w.1 x)) ^ (rootVec (p + q) a b x) = _
      rw [← prod_sdiff (subset_univ ({a, b} : Finset _)), prod_eq_one fun x hx => by
          have hxs := (mem_sdiff.mp hx).2
          rw [rootVec_apply, ite_eq_right (fun h => hxs (by simp [h])),
            ite_eq_right (fun h => hxs (by simp [h])), sub_self, zpow_zero],
        one_mul, prod_pair hab, rootVec_apply, ite_eq_left rfl, ite_eq_right hab.symm,
        rootVec_apply, ite_eq_right hab, ite_eq_left rfl, sub_zero, zero_sub,
        zpow_one, zpow_neg_one]
    rw [hMono ij.1 ij.2 hNeIJ, hMono ij.2 ij.1 hNeIJ.symm]
    field_simp [hvNz ij.1, hvNz ij.2]
  refine ⟨fun w ij hij hZ => hNoncNz (by rw [hFactorId w, prod_eq_zero hij hZ, mul_zero]), ?_⟩
  unfold hcCharVal
  rw [div_mul_eq_mul_div, mul_comm, mul_div_mul_left _ _ hCompNz, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun w _ => ?_
  have hAdd := charMonomial_add huNz (compactAct w (Λ - twoRhoNoncomp p q Λ))
    (compactAct w (twoRhoNoncomp p q Λ))
  rw [show compactAct w (Λ - twoRhoNoncomp p q Λ) + compactAct w (twoRhoNoncomp p q Λ) =
    compactAct w Λ from funext fun k => by simp [compactAct]] at hAdd
  have hRhoNz : charMonomial u (compactAct w (twoRhoNoncomp p q Λ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (huNz i)
  rw [← div_eq_mul_inv, hAdd, hFactorId w, ← mul_assoc, ← div_div,
    mul_div_cancel_right₀ _ hRhoNz, div_eq_mul_inv, Finset.prod_inv_distrib]
/-- Singular-wall vanishing of the Harish-Chandra numerator and `hcCharVal` when `Λ i = Λ j`. -/
theorem singular_wall_vanish (p q : ℕ) (Λ : Fin (p + q) → ℤ) (u : Fin (p + q) → ℂ)
    {i j : Fin (p + q)} (hNe : i ≠ j)
    (hSame : (i.val < p ∧ j.val < p) ∨ (p ≤ i.val ∧ p ≤ j.val)) (hWall : Λ i = Λ j) :
    (∑ w : CompactWeylGroup p q, (compactSign w : ℂ) * charMonomial u (compactAct w Λ)) = 0 ∧
    hcCharVal p q Λ u = 0 := by
  let s : CompactWeylGroup p q := ⟨Equiv.swap i j, swap_blockPerm hSame⟩
  have hsSign : compactSign s = -1 := congrArg Units.val (Equiv.Perm.sign_swap hNe)
  have hsAct : compactAct s Λ = Λ := funext fun x => by
    change Λ ((Equiv.swap i j).symm x) = Λ x
    rw [Equiv.symm_swap]
    by_cases hx1 : x = i
    · rw [hx1, Equiv.swap_apply_left, hWall]
    · by_cases hx2 : x = j
      · rw [hx2, Equiv.swap_apply_right, hWall]
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  let S := ∑ w : CompactWeylGroup p q, (compactSign w : ℂ) * charMonomial u (compactAct w Λ)
  have hNeg : S = -S := by
    dsimp only [S]
    nth_rw 1 [← Equiv.sum_comp (Equiv.mulRight s)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    change (compactSign (w * s) : ℂ) * charMonomial u (compactAct (w * s) Λ) = _
    rw [compactSign_mul, hsSign, compactAct_mul, hsAct]
    push_cast
    ring
  have hZero := (mul_eq_zero.mp (by linear_combination hNeg : (2 : ℂ) * S = 0)).resolve_left
    two_ne_zero
  exact ⟨hZero, by simp [hcCharVal, S, hZero]⟩
/-! ### 4. Bott-Borel-Weil Equivariant Resolutions and Main Blattner Theorem -/
/-- Signed Bott-Borel-Weil index fiber over `(Λ, μ)` with `compactSign w = s` (`s ∈ {1, -1}`). -/
def SignedBottTerm (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (hInt : IsIntegralParam p q Λ) (μ : Fin (p + q) → ℤ) (s : ℤ) : Type :=
  {x : Σ w : CompactWeylGroup p q,
    KostantDecomp p q Λ (blattnerShift p q Λ w μ (even_shift_num hInt w μ)) // compactSign x.1 = s}
/-- Explicit `Fintype` structure on `SignedBottTerm`. -/
noncomputable scoped instance instFintypeSignedBott (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (hInt : IsIntegralParam p q Λ) (μ : Fin (p + q) → ℤ) (s : ℤ) :
    Fintype (SignedBottTerm p q Λ hInt μ s) := Subtype.fintype _
/-- Explicit `Finite` structure on `SignedBottTerm`. -/
scoped instance instFiniteSignedBott (p q : ℕ) (Λ : Fin (p + q) → ℤ)
    (hInt : IsIntegralParam p q Λ) (μ : Fin (p + q) → ℤ) (s : ℤ) :
    Finite (SignedBottTerm p q Λ hInt μ s) := Finite.of_fintype _
/-- Cardinality of `SignedBottTerm` equals the sum of `Q_{p, q}` over `w` with `ε(w) = s`. -/
theorem card_signedBottTerm (p q : ℕ) (Λ : Fin (p + q) → ℤ) (hInt : IsIntegralParam p q Λ)
    (μ : Fin (p + q) → ℤ) (s : ℤ) : Nat.card (SignedBottTerm p q Λ hInt μ s) =
      ∑ w ∈ univ.filter (fun w : CompactWeylGroup p q => compactSign w = s),
        kostantCount p q Λ (blattnerShift p q Λ w μ (even_shift_num hInt w μ)) := by
  let e : SignedBottTerm p q Λ hInt μ s ≃ Σ w : {w : CompactWeylGroup p q // compactSign w = s},
        KostantDecomp p q Λ (blattnerShift p q Λ w.1 μ (even_shift_num hInt w.1 μ)) :=
    ⟨fun ⟨⟨w, d⟩, hw⟩ => ⟨⟨w, hw⟩, d⟩, fun ⟨⟨w, hw⟩, d⟩ => ⟨⟨w, d⟩, hw⟩,
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    sum_congr rfl fun (i : {w : CompactWeylGroup p q // compactSign w = s}) _ =>
      (Nat.card_eq_fintype_card (α := KostantDecomp p q Λ
        (blattnerShift p q Λ i.1 μ (even_shift_num hInt i.1 μ)))).symm]
  exact (Finset.sum_subtype _ (fun _ => by simp)
    (fun w => kostantCount p q Λ (blattnerShift p q Λ w μ (even_shift_num hInt w μ)))).symm
/-- Euler characteristic of `SignedBottTerm` (`s = 1` minus `s = -1`) equals `blattnerMult`. -/
theorem bott_euler_eq_blattner (p q : ℕ) (Λ : Fin (p + q) → ℤ) (hInt : IsIntegralParam p q Λ)
    (μ : Fin (p + q) → ℤ) : (Nat.card (SignedBottTerm p q Λ hInt μ 1) : ℤ) -
      (Nat.card (SignedBottTerm p q Λ hInt μ (-1)) : ℤ) = blattnerMult p q Λ hInt μ := by
  rw [card_signedBottTerm, card_signedBottTerm, Nat.cast_sum, Nat.cast_sum]
  unfold blattnerMult
  rw [← sum_filter_add_sum_filter_not univ (fun w : CompactWeylGroup p q => compactSign w = 1),
    show univ.filter (fun w : CompactWeylGroup p q => ¬ compactSign w = 1) =
      univ.filter (fun w : CompactWeylGroup p q => compactSign w = -1) from ext fun w => by
      simp only [mem_filter, mem_univ, true_and]
      exact (compactSign_dichotomy w).elim (fun h => by simp [h]) (fun h => by simp [h]),
    sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg₂ (· + ·) (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, one_mul])
    (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, neg_one_mul])
/-- Subspace `Hom_K(V, W)` of `K`-intertwining `ℂ`-linear maps between `actV` and `actW`. -/
def intertwinerMod {κ V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (actV : κ → (V →ₗ[ℂ] V)) (actW : κ → (W →ₗ[ℂ] W)) : Submodule ℂ (V →ₗ[ℂ] W) :=
  ⟨⟨⟨{f : V →ₗ[ℂ] W | ∀ x : κ, f.comp (actV x) = (actW x).comp f},
      fun {f g} hf hg x => by rw [LinearMap.add_comp, hf x, hg x, LinearMap.comp_add]⟩,
    fun _ => by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩,
    fun c {f} hf x => by rw [LinearMap.smul_comp, hf x, LinearMap.comp_smul]⟩
/-- Schur irreducibility condition `dim_ℂ End_K(V) = 1` on a complex `K`-module `V`. -/
def IsSchurIrred {κ V : Type*} [AddCommGroup V] [Module ℂ V]
    (actV : κ → (V →ₗ[ℂ] V)) : Prop := Module.finrank ℂ (intertwinerMod actV actV) = 1
/-- Coordinatewise diagonal `K`-action on `ι → V`. -/
def diagRep (ι : Type*) {κ V : Type*} [AddCommGroup V] [Module ℂ V]
    (actV : κ → (V →ₗ[ℂ] V)) : κ → ((ι → V) →ₗ[ℂ] (ι → V)) :=
  fun x => LinearMap.pi fun i => (actV x).comp (LinearMap.proj i)
/-- Pointwise evaluation of `diagRep`. -/
@[scoped simp] theorem diagRep_apply (ι : Type*) {κ V : Type*} [AddCommGroup V] [Module ℂ V]
    (actV : κ → (V →ₗ[ℂ] V)) (x : κ) (g : ι → V) (i : ι) :
    diagRep ι actV x g i = actV x (g i) := rfl
/-- Schur branching formula `dim_ℂ Hom_K(V, ι → V) = Nat.card ι` under `IsSchurIrred`. -/
theorem finrank_hom_diagRep (ι : Type*) [Finite ι] {κ V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (actV : κ → (V →ₗ[ℂ] V)) (hSchur : IsSchurIrred actV) :
    Module.finrank ℂ (intertwinerMod actV (diagRep ι actV)) = Nat.card ι := by
  cases nonempty_fintype ι
  let iso : intertwinerMod actV (diagRep ι actV) ≃ₗ[ℂ] (ι → intertwinerMod actV actV) :=
    { toFun := fun f i => ⟨(LinearMap.proj i).comp f.1, fun x =>
        LinearMap.ext fun v => congrFun (LinearMap.congr_fun (f.2 x) v) i⟩,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      invFun := fun g => ⟨LinearMap.pi fun i => (g i).1, fun x =>
        LinearMap.ext fun v => funext fun i => LinearMap.congr_fun ((g i).2 x) v⟩,
      left_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => rfl),
      right_inv := fun _ => funext fun _ => Subtype.ext (LinearMap.ext fun _ => rfl) }
  unfold IsSchurIrred at hSchur
  rw [LinearEquiv.finrank_eq iso, Module.finrank_pi_fintype]
  simp [hSchur, Nat.card_eq_fintype_card]
/-- Covariant pushforward `f ↦ T ∘ f` on `intertwinerMod` induced by an equivariant map `T`. -/
def homPush {κ V W₁ W₂ : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (actV : κ → (V →ₗ[ℂ] V)) {actW₁ : κ → (W₁ →ₗ[ℂ] W₁)} {actW₂ : κ → (W₂ →ₗ[ℂ] W₂)}
    (T : W₁ →ₗ[ℂ] W₂) (hEqv : ∀ x : κ, T.comp (actW₁ x) = (actW₂ x).comp T) :
    intertwinerMod actV actW₁ →ₗ[ℂ] intertwinerMod actV actW₂ where
  toFun f := ⟨T.comp f.1, fun x => by
    rw [LinearMap.comp_assoc, f.2 x, ← LinearMap.comp_assoc, hEqv x, LinearMap.comp_assoc]⟩
  map_add' f g := Subtype.ext (LinearMap.ext fun v => map_add T (f.1 v) (g.1 v))
  map_smul' c f := Subtype.ext (LinearMap.ext fun v => map_smul T c (f.1 v))
/-- Underlying linear map of `homPush` is `T.comp f.1`. -/
@[scoped simp] theorem homPush_coe {κ V W₁ W₂ : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (actV : κ → (V →ₗ[ℂ] V)) {actW₁ : κ → (W₁ →ₗ[ℂ] W₁)} {actW₂ : κ → (W₂ →ₗ[ℂ] W₂)}
    (T : W₁ →ₗ[ℂ] W₂) (hEqv : ∀ x : κ, T.comp (actW₁ x) = (actW₂ x).comp T)
    (f : intertwinerMod actV actW₁) : (homPush actV T hEqv f).1 = T.comp f.1 := rfl
/-- Pure-data Hecht-Schmid Bott-Borel-Weil resolution of a `K`-isotypic subspace `H` at `(Λ, μ)`. -/
structure SchmidResolution (p q : ℕ) (κ ιMinus ιPlus V H : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H] where
  /-- Doubled Harish-Chandra parameter `Λ = 2λ` of the discrete series `π_λ`. -/
  hcParam : Fin (p + q) → ℤ
  /-- Probed `K = U(p) × U(q)`-dominant highest weight `μ`. -/
  probeWeight : Fin (p + q) → ℤ
  /-- Irreducible `K`-action on the probe `K`-type `V_μ`. -/
  probeAct : κ → (V →ₗ[ℂ] V)
  /-- `K`-action on the target discrete-series `K`-isotypic subspace `H`. -/
  isoAct : κ → (H →ₗ[ℂ] H)
  /-- Odd-to-even Bott differential `d : (ιMinus → V) →ₗ[ℂ] (ιPlus → V)`. -/
  diffMap : (ιMinus → V) →ₗ[ℂ] (ιPlus → V)
  /-- Augmentation quotient map `q : (ιPlus → V) →ₗ[ℂ] H`. -/
  quotMap : (ιPlus → V) →ₗ[ℂ] H
  /-- Compact-group Maschke/Haar equivariant section `s : H →ₗ[ℂ] (ιPlus → V)`. -/
  sectMap : H →ₗ[ℂ] (ιPlus → V)
/-- Extensionality for `SchmidResolution`. -/
@[scoped ext] theorem SchmidResolution.ext {p q : ℕ} {κ ιMinus ιPlus V H : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
    {A B : SchmidResolution p q κ ιMinus ιPlus V H} (h1 : A.hcParam = B.hcParam)
    (h2 : A.probeWeight = B.probeWeight) (h3 : A.probeAct = B.probeAct)
    (h4 : A.isoAct = B.isoAct) (h5 : A.diffMap = B.diffMap) (h6 : A.quotMap = B.quotMap)
    (h7 : A.sectMap = B.sectMap) : A = B := by
  cases A
  cases B
  congr
/-- `K`-equivariance of `diffMap`, `quotMap`, and `sectMap`. -/
def IsEquivRes {p q : ℕ} {κ ιMinus ιPlus V H : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
    (S : SchmidResolution p q κ ιMinus ιPlus V H) : Prop :=
  (∀ x : κ, S.diffMap.comp (diagRep ιMinus S.probeAct x) =
    (diagRep ιPlus S.probeAct x).comp S.diffMap) ∧
  (∀ x : κ, S.quotMap.comp (diagRep ιPlus S.probeAct x) = (S.isoAct x).comp S.quotMap) ∧
  (∀ x : κ, S.sectMap.comp (S.isoAct x) = (diagRep ιPlus S.probeAct x).comp S.sectMap)
/-- Short-exactness and equivariant right-splitting of `0 → (ιMinus → V) → (ιPlus → V) → H → 0`. -/
def IsExactSplit {p q : ℕ} {κ ιMinus ιPlus V H : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
    (S : SchmidResolution p q κ ιMinus ιPlus V H) : Prop :=
  Function.Injective S.diffMap ∧ S.quotMap.comp S.sectMap = LinearMap.id ∧
    LinearMap.range S.diffMap = LinearMap.ker S.quotMap
/-- Bott-Borel-Weil index matching between `(ιPlus, ιMinus)` and `SignedBottTerm` (`1`, `-1`). -/
def IsBottCards (p q : ℕ) {κ ιMinus ιPlus V H : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
    (S : SchmidResolution p q κ ιMinus ιPlus V H) (hInt : IsIntegralParam p q S.hcParam) : Prop :=
  IsSchurIrred S.probeAct ∧
  Nat.card ιPlus = Nat.card (SignedBottTerm p q S.hcParam hInt S.probeWeight 1) ∧
  Nat.card ιMinus = Nat.card (SignedBottTerm p q S.hcParam hInt S.probeWeight (-1))
/-- Exactness of `0 → Hom_K(V, ιMinus → V) → Hom_K(V, ιPlus → V) → Hom_K(V, H) → 0`. -/
theorem hom_short_exact {p q : ℕ} {κ ιMinus ιPlus V H : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] (S : SchmidResolution p q κ ιMinus ιPlus V H)
    (hEqv : IsEquivRes S) (hEx : IsExactSplit S) :
    Function.Injective (homPush S.probeAct S.diffMap hEqv.1) ∧
    Function.Surjective (homPush S.probeAct S.quotMap hEqv.2.1) ∧
    LinearMap.range (homPush S.probeAct S.diffMap hEqv.1) =
      LinearMap.ker (homPush S.probeAct S.quotMap hEqv.2.1) := by
  refine ⟨fun f₁ f₂ hEq => Subtype.ext <| LinearMap.ext fun v =>
      hEx.1 (LinearMap.congr_fun (congrArg Subtype.val hEq) v :
        (S.diffMap.comp f₁.1) v = (S.diffMap.comp f₂.1) v),
    fun g => ⟨homPush S.probeAct S.sectMap hEqv.2.2 g, Subtype.ext <| by
      rw [homPush_coe, homPush_coe, ← LinearMap.comp_assoc, hEx.2.1, LinearMap.id_comp]⟩,
    le_antisymm ?_ ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact LinearMap.mem_ker.mpr <| Subtype.ext <| LinearMap.ext fun v =>
      show S.quotMap (S.diffMap (f.1 v)) = 0 from
        LinearMap.mem_ker.mp (hEx.2.2 ▸ LinearMap.mem_range_self S.diffMap (f.1 v))
  · intro ψ hψKer
    have hInRange : ∀ v : V, ψ.1 v ∈ LinearMap.range S.diffMap := fun v => hEx.2.2.symm ▸
      LinearMap.mem_ker.mpr
        (LinearMap.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hψKer)) v)
    let e := LinearEquiv.ofInjective S.diffMap hEx.1
    let φ : V →ₗ[ℂ] (ιMinus → V) := e.symm.toLinearMap.comp (ψ.1.codRestrict _ hInRange)
    have hdφ : S.diffMap.comp φ = ψ.1 := LinearMap.ext fun v =>
      congrArg Subtype.val (e.apply_symm_apply ⟨ψ.1 v, hInRange v⟩)
    exact ⟨⟨φ, fun x => LinearMap.ext fun v => hEx.1 <|
      (LinearMap.congr_fun hdφ (S.probeAct x v)).trans ((LinearMap.congr_fun (ψ.2 x) v).trans
        ((congrArg (diagRep ιPlus S.probeAct x) (LinearMap.congr_fun hdφ v)).symm.trans
          (LinearMap.congr_fun (hEqv.1 x) (φ v)).symm))⟩, Subtype.ext hdφ⟩
/-- **Hecht-Schmid / Blattner `K`-Type Multiplicity Theorem** (Hecht-Schmid 1975 and Knapp 1986). -/
theorem hecht_schmid_blattner (p q : ℕ) {κ ιMinus ιPlus V H : Type*}
    [Finite ιMinus] [Finite ιPlus] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (S : SchmidResolution p q κ ιMinus ιPlus V H)
    (hReg : IsRegularChamber p q S.hcParam) (hDom : IsDominantParam p q S.hcParam)
    (hInt : IsIntegralParam p q S.hcParam) (hMu : IsDominantWeight p q S.probeWeight)
    (hEqv : IsEquivRes S) (hEx : IsExactSplit S) (hBott : IsBottCards p q S hInt) :
    (Module.finrank ℂ (intertwinerMod S.probeAct S.isoAct) : ℤ) =
      blattnerMult p q S.hcParam hInt S.probeWeight ∧
    ((S.probeWeight - blattnerAnchor p q S.hcParam (even_anchor_num hInt)) ∉
        noncompactCone p q S.hcParam →
      Module.finrank ℂ (intertwinerMod S.probeAct S.isoAct) = 0) ∧
    (S.probeWeight = blattnerAnchor p q S.hcParam (even_anchor_num hInt) →
      Module.finrank ℂ (intertwinerMod S.probeAct S.isoAct) = 1) := by
  obtain ⟨hInj, _, hMid⟩ := hom_short_exact S hEqv hEx
  let dMap := homPush S.probeAct S.diffMap hEqv.1
  let qMap := homPush S.probeAct S.quotMap hEqv.2.1
  let sMap := homPush S.probeAct S.sectMap hEqv.2.2
  have hqs : ∀ c, qMap (sMap c) = c := fun c =>
    Subtype.ext (LinearMap.ext fun v => LinearMap.congr_fun hEx.2.1 (c.1 v))
  have hqd : ∀ a, qMap (dMap a) = 0 := fun a =>
    LinearMap.mem_ker.mp (hMid ▸ LinearMap.mem_range_self dMap a)
  have hqAdd : ∀ a c, qMap (dMap a + sMap c) = c := fun a c =>
    (map_add qMap (dMap a) (sMap c)).trans
      ((congrArg₂ (· + ·) (hqd a) (hqs c)).trans (zero_add c))
  let eInj := LinearEquiv.ofInjective (R := ℂ) (R₂ := ℂ) dMap hInj
  have hInR : ∀ b, b - sMap (qMap b) ∈ LinearMap.range dMap := fun b =>
    hMid.symm ▸ LinearMap.mem_ker.mpr ((map_sub qMap b (sMap (qMap b))).trans
      ((congrArg (qMap b - ·) (hqs (qMap b))).trans (sub_self (qMap b))))
  let A := intertwinerMod S.probeAct (diagRep ιMinus S.probeAct)
  let C := intertwinerMod S.probeAct S.isoAct
  let iso : (A × C) ≃ₗ[ℂ] intertwinerMod S.probeAct (diagRep ιPlus S.probeAct) :=
    { toFun := fun ac => dMap ac.1 + sMap ac.2,
      map_add' := fun x y => by
        rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
        abel,
      map_smul' := fun r x => by
        rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, RingHom.id_apply, smul_add],
      invFun := fun b => (eInj.symm ⟨b - sMap (qMap b), hInR b⟩, qMap b),
      left_inv := fun ⟨a, c⟩ => Prod.ext (hInj <| (congrArg Subtype.val
        (eInj.apply_symm_apply _)).trans ((congrArg (dMap a + sMap c - sMap ·)
          (hqAdd a c)).trans (add_sub_cancel_right (dMap a) (sMap c)))) (hqAdd a c),
      right_inv := fun b => (congrArg (· + sMap (qMap b))
        (congrArg Subtype.val (eInj.apply_symm_apply _))).trans (sub_add_cancel b (sMap (qMap b))) }
  let fA := @Module.Free.of_divisionRing ℂ ↥A _ (Submodule.addCommGroup (R := ℂ) (M := _) A) _
  let fC := @Module.Free.of_divisionRing ℂ ↥C _ (Submodule.addCommGroup (R := ℂ) (M := _) C) _
  have hRN := (@Module.finrank_prod ℂ ↥A ↥C _ _ _ _ _ _ fA fC _ _).symm.trans
    (LinearEquiv.finrank_eq (R := ℂ) iso)
  rw [finrank_hom_diagRep ιMinus S.probeAct hBott.1,
    finrank_hom_diagRep ιPlus S.probeAct hBott.1, hBott.2.1, hBott.2.2] at hRN
  have hMain : (Module.finrank ℂ C : ℤ) = blattnerMult p q S.hcParam hInt S.probeWeight := by
    linarith [bott_euler_eq_blattner p q S.hcParam hInt S.probeWeight]
  exact ⟨hMain, fun hOut => Nat.cast_eq_zero.mp
      (hMain.trans (blattnerMult_outside p q S.hcParam S.probeWeight hReg hDom hInt hMu hOut)),
    fun hEqAnc => (Nat.cast_inj (R := ℤ)).mp
      (hMain.trans (hEqAnc ▸ blattnerMult_anchor p q S.hcParam hReg hDom hInt))⟩
/-! ### 5. Low-Rank Discrete Series Realizations, Ground Producers, and Sharpness -/
/-- Standard `2`-dimensional representation of two compact generators on `Fin 2 → ℂ`. -/
def gl2StdAct : Fin 2 → ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
  | ⟨0, _⟩ => LinearMap.pi ![LinearMap.proj 0, (2 : ℂ) • LinearMap.proj 1]
  | ⟨1, _⟩ => LinearMap.pi ![LinearMap.proj 1, LinearMap.proj 0]
/-- Anisotropic `2`-dimensional representation on `Fin 2 → ℂ` distinct from `gl2StdAct`. -/
def gl2AltAct : Fin 2 → ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
  | ⟨0, _⟩ => LinearMap.pi ![(2 : ℂ) • LinearMap.proj 0, (5 : ℂ) • LinearMap.proj 1]
  | ⟨1, _⟩ => LinearMap.pi ![LinearMap.proj 1, LinearMap.proj 0]
private def mkGl2Act (a b : ℂ) : Fin 2 → ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
  | ⟨0, _⟩ => LinearMap.pi ![a • LinearMap.proj 0, b • LinearMap.proj 1]
  | ⟨1, _⟩ => LinearMap.pi ![LinearMap.proj 1, LinearMap.proj 0]
/-- Schur irreducibility `dim_ℂ End(Fin 2 → ℂ) = 1` of `gl2StdAct` and `gl2AltAct`. -/
theorem gl2Std_schurIrred :
    IsSchurIrred gl2StdAct ∧ IsSchurIrred gl2AltAct ∧ gl2StdAct ≠ gl2AltAct := by
  have hProof : ∀ (a b : ℂ), a ≠ b → IsSchurIrred (mkGl2Act a b) := fun a b hab => by
    unfold IsSchurIrred
    let e0 : Fin 2 → ℂ := ![1, 0]
    let e1 : Fin 2 → ℂ := ![0, 1]
    let scale2 (c : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      LinearMap.pi ![c • LinearMap.proj 0, c • LinearMap.proj 1]
    let iso : intertwinerMod (mkGl2Act a b) (mkGl2Act a b) ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => f.1 e0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        invFun := fun c => ⟨scale2 c, fun x => LinearMap.ext fun v => funext fun i => by
          fin_cases x
          all_goals fin_cases i
          all_goals simp [scale2, mkGl2Act]
          all_goals ring⟩,
        left_inv := fun f => Subtype.ext <| LinearMap.ext fun v => funext fun i => by
          have hv : v = v 0 • e0 + v 1 • e1 :=
            funext <| Fin.forall_fin_two.mpr ⟨by simp [e0, e1], by simp [e0, e1]⟩
          have hfv : f.1 v = v 0 • f.1 e0 + v 1 • f.1 e1 := by
            rw [← map_smul, ← map_smul, ← map_add, ← hv]
          have h0 := LinearMap.congr_fun (f.2 0) e0
          have h1 := LinearMap.congr_fun (f.2 1) e0
          have he0Eq : mkGl2Act a b 0 e0 = a • e0 :=
            funext <| Fin.forall_fin_two.mpr ⟨by simp [mkGl2Act, e0], by simp [mkGl2Act, e0]⟩
          have he1Eq : mkGl2Act a b 1 e0 = e1 := funext <|
            Fin.forall_fin_two.mpr ⟨by simp [mkGl2Act, e0, e1], by simp [mkGl2Act, e0, e1]⟩
          simp only [LinearMap.comp_apply, he0Eq, he1Eq, map_smul] at h0 h1
          have he01 : f.1 e0 1 = 0 := by
            have hAt1 := congrFun h0 1
            simp only [mkGl2Act, Pi.smul_apply, smul_eq_mul, LinearMap.pi_apply,
              Matrix.cons_val_one, Matrix.cons_val_zero, LinearMap.smul_apply,
              LinearMap.proj_apply] at hAt1
            exact (mul_eq_zero.mp (show (a - b) * f.1 e0 1 = 0 by linear_combination hAt1)
              ).resolve_left (sub_ne_zero.mpr hab)
          rw [hfv, h1]
          fin_cases i
          all_goals simp [scale2, mkGl2Act, he01]
          all_goals ring,
        right_inv := fun c => by simp [scale2, e0] }
    rw [LinearEquiv.finrank_eq iso, Module.finrank_self]
  have hStdEq : gl2StdAct = mkGl2Act 1 2 := funext <| Fin.forall_fin_two.mpr
    ⟨LinearMap.ext fun _ => funext <| Fin.forall_fin_two.mpr
      ⟨by simp [gl2StdAct, mkGl2Act], by simp [gl2StdAct, mkGl2Act]⟩, LinearMap.ext fun _ => rfl⟩
  refine ⟨hStdEq ▸ hProof 1 2 (by norm_num), hProof 2 5 (by norm_num), fun hEq => ?_⟩
  have hApp := congrFun (LinearMap.congr_fun (congrFun hEq 0) ![1, 0]) 0
  norm_num [gl2StdAct, gl2AltAct] at hApp
/-- Unipotent upper-triangular shear `(v₀, v₁) ↦ (v₀ + c v₁, v₁)` on `Fin 2 → ℂ`. -/
def unipShear (c : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi ![LinearMap.proj 0 + c • LinearMap.proj 1, LinearMap.proj 1]
/-- Pointwise inversion `unipShear (-c) (unipShear c v) = v` on `Fin 2 → ℂ`. -/
@[scoped simp] theorem unipShear_neg_apply (c : ℂ) (v : Fin 2 → ℂ) :
    unipShear (-c) (unipShear c v) = v :=
  funext <| Fin.forall_fin_two.mpr ⟨by simp [unipShear], by simp [unipShear]⟩
private theorem unipShear_pos_apply (c : ℂ) (v : Fin 2 → ℂ) : unipShear c (unipShear (-c) v) = v :=
  by simpa using unipShear_neg_apply (-c) v
/-- Holomorphic discrete-series parameter `Λ = ![3, -1]` for `G = U(1, 1)`. -/
def u11HoloParam : Fin (1 + 1) → ℤ := ![3, -1]
/-- Antiholomorphic discrete-series parameter `Λ = ![-1, 3]` for `G = U(1, 1)`. -/
def u11AntiParam : Fin (1 + 1) → ℤ := ![-1, 3]
/-- Closed ground verification for `u11HoloParam` on `U(1, 1)`. -/
theorem u11Holo_ground :
    IsBlockPerm 1 1 1 ∧ IsDominantParam 1 1 u11HoloParam ∧ IsIntegralParam 1 1 u11HoloParam ∧
    (∃ hInt : IsIntegralParam 1 1 u11HoloParam,
      blattnerAnchor 1 1 u11HoloParam (even_anchor_num hInt) = ![2, -1] ∧
      blattnerMult 1 1 u11HoloParam hInt ![2, -1] = 1 ∧
      blattnerMult 1 1 u11HoloParam hInt ![3, -2] = 1) := by
  have hDom : IsDominantParam 1 1 u11HoloParam := show ∀ i j : Fin 2, _ → _ → _ < _ by decide
  have hInt : IsIntegralParam 1 1 u11HoloParam := show ∀ i : Fin 2, Even (_ - _) by decide
  have hReg : IsRegularChamber 1 1 u11HoloParam := show ∀ i j : Fin 2, i ≠ j → _ ≠ _ by decide
  have hAnc : blattnerAnchor 1 1 u11HoloParam (even_anchor_num hInt) = ![2, -1] :=
    (blattnerAnchor_eq 1 1 u11HoloParam _).trans (by decide)
  refine ⟨by decide, hDom, hInt, hInt, hAnc,
    hAnc ▸ blattnerMult_anchor 1 1 u11HoloParam hReg hDom hInt, ?_⟩
  unfold blattnerMult
  rw [show (univ : Finset (CompactWeylGroup 1 1)) = {1} by decide, sum_singleton,
    compactSign_one, one_mul, blattnerShift_eq, kostantCount_u11_holo]
  all_goals decide
/-- Closed ground verification for `u11AntiParam` on `U(1, 1)`. -/
theorem u11Anti_ground :
    IsRegularChamber 1 1 u11AntiParam ∧ IsDominantParam 1 1 u11AntiParam ∧
    IsIntegralParam 1 1 u11AntiParam ∧
    (∃ hInt : IsIntegralParam 1 1 u11AntiParam,
      blattnerAnchor 1 1 u11AntiParam (even_anchor_num hInt) = ![-1, 2] ∧
      blattnerMult 1 1 u11AntiParam hInt ![-1, 2] = 1) := by
  have hReg : IsRegularChamber 1 1 u11AntiParam := show ∀ i j : Fin 2, i ≠ j → _ ≠ _ by decide
  have hDom : IsDominantParam 1 1 u11AntiParam := show ∀ i j : Fin 2, _ → _ → _ < _ by decide
  have hInt : IsIntegralParam 1 1 u11AntiParam := show ∀ i : Fin 2, Even (_ - _) by decide
  have hAnc : blattnerAnchor 1 1 u11AntiParam (even_anchor_num hInt) = ![-1, 2] :=
    (blattnerAnchor_eq 1 1 u11AntiParam _).trans (by decide)
  exact ⟨hReg, hDom, hInt, hInt, hAnc, hAnc ▸ blattnerMult_anchor 1 1 u11AntiParam hReg hDom hInt⟩
/-- Holomorphic discrete-series parameter `Λ = ![6, 2, -2]` for `G = U(2, 1)`. -/
def u21HoloParam : Fin (2 + 1) → ℤ := ![6, 2, -2]
/-- `K`-dominant weight `![5, 4, -6]` for `U(2, 1)` exhibiting `1 - 1 = 0` Weyl cancellation. -/
def u21CancelWt : Fin (2 + 1) → ℤ := ![5, 4, -6]
/-- Regular sample torus element `![2, 3, 5]` on `U(2, 1)`. -/
def u21SampleTorus : Fin (2 + 1) → ℂ := ![2, 3, 5]
/-- Non-holomorphic middle-chamber parameter `Λ = ![4, -4, 0]` for `G = U(2, 1)`. -/
def u21MidParam : Fin (2 + 1) → ℤ := ![4, -4, 0]
/-- Excited `K`-dominant weight `![3, -3, 0]` in the middle chamber of `U(2, 1)`. -/
def u21MidWt : Fin (2 + 1) → ℤ := ![3, -3, 0]
private def swap01U21 : CompactWeylGroup 2 1 := ⟨Equiv.swap 0 1, show IsBlockPerm 2 1 _ by decide⟩
private theorem blattnerMult_u21_eval (Λ : Fin 3 → ℤ) (hI : IsIntegralParam 2 1 Λ) (μ : Fin 3 → ℤ) :
    blattnerMult 2 1 Λ hI μ =
      (kostantCount 2 1 Λ (blattnerShift 2 1 Λ 1 μ (even_shift_num hI 1 μ)) : ℤ) -
      (kostantCount 2 1 Λ (blattnerShift 2 1 Λ swap01U21 μ
        (even_shift_num hI swap01U21 μ)) : ℤ) := by
  unfold blattnerMult
  rw [show (univ : Finset (CompactWeylGroup 2 1)) = {1, swap01U21} by decide,
    sum_pair (by decide), compactSign_one, show compactSign swap01U21 = -1 by decide]
  ring
/-- Harish-Chandra integrality of `u21HoloParam`. -/
theorem u21Holo_integral : IsIntegralParam 2 1 u21HoloParam := show ∀ i, Even (_ - _) by decide
/-- Regular-torus verification for `u21SampleTorus` on `U(2, 1)` at `u21HoloParam`. -/
theorem u21SampleTorus_regular : IsRegularTorus 2 1 u21HoloParam u21SampleTorus := ⟨fun i => by
    fin_cases i
    all_goals norm_num [u21SampleTorus],
  by rw [weylDenomComp, show compactPosPairs 2 1 = {(0, 1)} by decide, prod_singleton]
     norm_num [u21SampleTorus],
  by rw [weylDenomNonc, show noncompactPairs 2 1 u21HoloParam = {(0, 2), (1, 2)} by decide,
       prod_pair (by decide)]
     norm_num [u21SampleTorus]⟩
/-- Ground `1 - 1 = 0` compact-Weyl cancellation verification on `U(2, 1)`. -/
theorem u21Holo_ground : IsDominantWeight 2 1 u21CancelWt ∧
    kostantCount 2 1 u21HoloParam (blattnerShift 2 1 u21HoloParam 1 u21CancelWt
      (even_shift_num u21Holo_integral 1 u21CancelWt)) = 1 ∧
    blattnerMult 2 1 u21HoloParam u21Holo_integral u21CancelWt = 0 := by
  have hQ1 : kostantCount 2 1 u21HoloParam (blattnerShift 2 1 u21HoloParam 1 u21CancelWt
      (even_shift_num u21Holo_integral 1 u21CancelWt)) = 1 := by
    rw [blattnerShift_eq, kostantCount_u21_holo]
    all_goals decide
  have hQs : kostantCount 2 1 u21HoloParam (blattnerShift 2 1 u21HoloParam swap01U21 u21CancelWt
      (even_shift_num u21Holo_integral swap01U21 u21CancelWt)) = 1 := by
    rw [blattnerShift_eq, kostantCount_u21_holo]
    all_goals decide
  refine ⟨show ∀ i j : Fin 3, _ → _ → u21CancelWt j ≤ u21CancelWt i by decide, hQ1, ?_⟩
  simp [blattnerMult_u21_eval, hQ1, hQs]
/-- Sharpness of `K`-dominance: at non-dominant `![1, 4, -2]`, the raw Blattner sum is `-1 < 0`. -/
theorem u21_nondom_neg : ¬ IsDominantWeight 2 1 ![1, 4, -2] ∧
    blattnerMult 2 1 u21HoloParam u21Holo_integral ![1, 4, -2] = -1 := by
  refine ⟨fun hD => by
    have h01 := hD 0 1 (Or.inl ⟨by decide, by decide⟩) (by decide)
    norm_num at h01, ?_⟩
  rw [blattnerMult_u21_eval, blattnerShift_eq, blattnerShift_eq,
    kostantCount_u21_holo, kostantCount_u21_holo]
  all_goals decide
/-- Non-holomorphic middle-chamber `U(2, 1)` verification at `u21MidParam` and `u21MidWt`. -/
theorem u21Mid_ground : ∃ hInt : IsIntegralParam 2 1 u21MidParam,
    blattnerAnchor 2 1 u21MidParam (even_anchor_num hInt) = ![2, -2, 0] ∧
    blattnerMult 2 1 u21MidParam hInt ![2, -2, 0] = 1 ∧
    blattnerMult 2 1 u21MidParam hInt u21MidWt = 1 := by
  have hInt : IsIntegralParam 2 1 u21MidParam := show ∀ i : Fin 3, Even (_ - _) by decide
  have hAnc : blattnerAnchor 2 1 u21MidParam (even_anchor_num hInt) = ![2, -2, 0] :=
    (blattnerAnchor_eq 2 1 u21MidParam _).trans (by decide)
  refine ⟨hInt, hAnc, hAnc ▸ blattnerMult_anchor 2 1 u21MidParam
    (show ∀ i j, i ≠ j → _ ≠ _ by decide) (show ∀ i j, _ → _ → _ < _ by decide) hInt, ?_⟩
  rw [blattnerMult_u21_eval, blattnerShift_eq, blattnerShift_eq,
    kostantCount_u21_mid, kostantCount_u21_mid]
  all_goals decide
/-- First closed Bott-Borel-Weil ground resolution on `U(2, 2)` (`|Pos| = 4`, `|Neg| = 2`). -/
def u22HoloRes :
    SchmidResolution 2 2 (Fin 2) (Fin 2) (Fin 4) (Fin 2 → ℂ) (Fin 2 → (Fin 2 → ℂ)) where
  hcParam := ![9, 5, 1, -3]
  probeWeight := ![7, 6, -3, -4]
  probeAct := gl2StdAct
  isoAct := fun x => LinearMap.pi fun r =>
    ((unipShear 1).comp ((gl2StdAct x).comp (unipShear (-1)))).comp (LinearMap.proj r)
  diffMap := LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, 0, 0]
  quotMap := LinearMap.pi ![(unipShear 1).comp (LinearMap.proj 2),
    (unipShear 1).comp (LinearMap.proj 3)]
  sectMap := LinearMap.pi ![0, 0, (unipShear (-1)).comp (LinearMap.proj 0),
    (unipShear (-1)).comp (LinearMap.proj 1)]
/-- Second closed Bott-Borel-Weil ground resolution on `U(2, 2)` (`|Pos| = 4`, `|Neg| = 3`). -/
def u22DeepRes :
    SchmidResolution 2 2 (Fin 2) (Fin 3) (Fin 4) (Fin 2 → ℂ) (Fin 2 → ℂ) where
  hcParam := ![11, 7, 3, -5]
  probeWeight := ![9, 8, -4, -5]
  probeAct := gl2AltAct
  isoAct := fun x => (unipShear 2).comp ((gl2AltAct x).comp (unipShear (-2)))
  diffMap := LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, 0]
  quotMap := (unipShear 2).comp (LinearMap.proj 3)
  sectMap := LinearMap.pi ![0, 0, 0, unipShear (-2)]
/-- Harish-Chandra integrality of `u22HoloRes.hcParam`. -/
theorem u22Holo_integral : IsIntegralParam 2 2 u22HoloRes.hcParam :=
  show ∀ i, Even (_ - _) by decide
/-- Harish-Chandra integrality of `u22DeepRes.hcParam`. -/
theorem u22Deep_integral : IsIntegralParam 2 2 u22DeepRes.hcParam :=
  show ∀ i, Even (_ - _) by decide
private def w10U22 : CompactWeylGroup 2 2 := ⟨Equiv.swap 0 1, show IsBlockPerm 2 2 _ by decide⟩
private def w01U22 : CompactWeylGroup 2 2 := ⟨Equiv.swap 2 3, show IsBlockPerm 2 2 _ by decide⟩
private def w11U22 : CompactWeylGroup 2 2 := w10U22 * w01U22
private def u22Term (Λ μ : Fin 4 → ℤ) (w : CompactWeylGroup 2 2) : ℤ :=
  let ν : Fin 4 → ℤ := fun i =>
    (2 * μ (w.1.symm i) + twoRhoCompact 2 2 (w.1.symm i) - (Λ i + twoRhoNoncomp 2 2 Λ i)) / 2
  if (0 ≤ ν 0 ∧ 0 ≤ ν 1) ∧ (ν 2 ≤ 0 ∧ ν 3 ≤ 0) ∧ ν 0 + ν 1 + ν 2 + ν 3 = 0 then
    min (ν 0) (-ν 2) - max 0 (ν 0 + ν 3) + 1 else 0
private theorem u22_eval_half (Λ μ : Fin 4 → ℤ) (hInt : IsIntegralParam 2 2 Λ)
    (h32 : Λ 3 < Λ 2) (h21 : Λ 2 < Λ 1) (h10 : Λ 1 < Λ 0) (s : ℤ)
    (wA wB : CompactWeylGroup 2 2) (hNe : wA ≠ wB)
    (hSet : univ.filter (fun w : CompactWeylGroup 2 2 => compactSign w = s) = {wA, wB})
    (c : ℕ) (hVal : u22Term Λ μ wA + u22Term Λ μ wB = (c : ℤ)) :
    Nat.card (SignedBottTerm 2 2 Λ hInt μ s) = c := (Nat.cast_inj (R := ℤ)).mp <| by
  rw [card_signedBottTerm, hSet, sum_pair hNe, Nat.cast_add, blattnerShift_eq, blattnerShift_eq,
    kostantCount_u22_holo _ _ h32 h21 h10, kostantCount_u22_holo _ _ h32 h21 h10]
  exact hVal
/-- Closed ground theorem verifying `u22HoloRes` (`dim_ℂ Hom_K(V, H) = 2 = 4 - 2`). -/
theorem u22HoloRes_ground : IsEquivRes u22HoloRes ∧ IsExactSplit u22HoloRes ∧
    IsBottCards 2 2 u22HoloRes u22Holo_integral ∧
    Module.finrank ℂ (intertwinerMod u22HoloRes.probeAct u22HoloRes.isoAct) = 2 := by
  have hEqv : IsEquivRes u22HoloRes := ⟨fun _ => LinearMap.ext fun _ => funext fun k =>
      funext fun _ => by
        fin_cases k
        all_goals simp [u22HoloRes, diagRep],
    fun _ => LinearMap.ext fun _ => funext <| Fin.forall_fin_two.mpr
      ⟨funext fun _ => by simp [u22HoloRes, diagRep],
       funext fun _ => by simp [u22HoloRes, diagRep]⟩,
    fun _ => LinearMap.ext fun _ => funext fun k => funext fun _ => by
      fin_cases k
      all_goals simp [u22HoloRes, diagRep]⟩
  have hEx : IsExactSplit u22HoloRes := ⟨fun _ _ hEq => funext <| Fin.forall_fin_two.mpr
      ⟨funext fun i => congrFun (congrFun hEq 0) i, funext fun i => congrFun (congrFun hEq 1) i⟩,
    LinearMap.ext fun _ => funext <| Fin.forall_fin_two.mpr
      ⟨funext fun _ => by simp [u22HoloRes, unipShear_pos_apply],
       funext fun _ => by simp [u22HoloRes, unipShear_pos_apply]⟩,
    le_antisymm (by
      rintro _ ⟨_, rfl⟩
      exact LinearMap.mem_ker.mpr <| funext <| Fin.forall_fin_two.mpr
        ⟨funext fun _ => by simp [u22HoloRes, unipShear],
         funext fun _ => by simp [u22HoloRes, unipShear]⟩) (fun b hb => by
      rw [LinearMap.mem_ker] at hb
      have hb2 : b 2 = 0 := by simpa [u22HoloRes] using congrArg (unipShear (-1)) (congrFun hb 0)
      have hb3 : b 3 = 0 := by simpa [u22HoloRes] using congrArg (unipShear (-1)) (congrFun hb 1)
      refine ⟨![b 0, b 1], funext fun k => funext fun _ => ?_⟩
      fin_cases k
      all_goals simp [u22HoloRes, hb2, hb3])⟩
  have hPosVal := u22_eval_half u22HoloRes.hcParam u22HoloRes.probeWeight u22Holo_integral
    (by decide) (by decide) (by decide) 1 1 w11U22 (by decide) (by decide) 4 (by decide)
  have hNegVal := u22_eval_half u22HoloRes.hcParam u22HoloRes.probeWeight u22Holo_integral
    (by decide) (by decide) (by decide) (-1) w10U22 w01U22 (by decide) (by decide) 2 (by decide)
  have hBott : IsBottCards 2 2 u22HoloRes u22Holo_integral :=
    ⟨gl2Std_schurIrred.1, (Nat.card_fin 4).trans hPosVal.symm, (Nat.card_fin 2).trans hNegVal.symm⟩
  have hMain := (hecht_schmid_blattner 2 2 u22HoloRes
    (show ∀ i j : Fin 4, i ≠ j → _ ≠ _ by decide) (show ∀ i j : Fin 4, _ → _ → _ < _ by decide)
    u22Holo_integral (show ∀ i j : Fin 4, _ → _ → _ ≤ _ by decide) hEqv hEx hBott).1
  rw [← bott_euler_eq_blattner, hPosVal, hNegVal] at hMain
  exact ⟨hEqv, hEx, hBott, by omega⟩
/-- Closed ground theorem verifying `u22DeepRes` (`dim_ℂ Hom_K(V, H) = 1 = 4 - 3`). -/
theorem u22DeepRes_ground :
    IsEquivRes u22DeepRes ∧ IsExactSplit u22DeepRes ∧ u22DeepRes.isoAct ≠ u22DeepRes.probeAct ∧
    (IsBottCards 2 2 u22DeepRes u22Deep_integral ∧
      blattnerMult 2 2 u22DeepRes.hcParam u22Deep_integral u22DeepRes.probeWeight = 1) := by
  have hEqv : IsEquivRes u22DeepRes := ⟨fun _ => LinearMap.ext fun _ => funext fun k =>
      funext fun _ => by
        fin_cases k
        all_goals simp [u22DeepRes, diagRep],
    fun _ => LinearMap.ext fun _ => funext fun _ => by simp [u22DeepRes, diagRep],
    fun _ => LinearMap.ext fun _ => funext fun k => funext fun _ => by
      fin_cases k
      all_goals simp [u22DeepRes, diagRep]⟩
  have hEx : IsExactSplit u22DeepRes := ⟨fun _ _ hEq => funext <| Fin.forall_fin_succ.mpr
      ⟨funext fun i => congrFun (congrFun hEq 0) i, Fin.forall_fin_two.mpr
        ⟨funext fun i => congrFun (congrFun hEq 1) i,
         funext fun i => congrFun (congrFun hEq 2) i⟩⟩,
    LinearMap.ext fun _ => funext fun _ => by simp [u22DeepRes, unipShear_pos_apply],
    le_antisymm (by
      rintro _ ⟨_, rfl⟩
      exact LinearMap.mem_ker.mpr <| funext fun _ => by simp [u22DeepRes, unipShear])
      (fun b hb => by
        rw [LinearMap.mem_ker] at hb
        have hb3 : b 3 = 0 := by simpa [u22DeepRes] using congrArg (unipShear (-2)) hb
        refine ⟨![b 0, b 1, b 2], funext fun k => funext fun _ => ?_⟩
        fin_cases k
        all_goals simp [u22DeepRes, hb3])⟩
  have hIsoNe : u22DeepRes.isoAct ≠ u22DeepRes.probeAct := fun hEq => by
    have hApp := congrFun (LinearMap.congr_fun (congrFun hEq 0) ![0, 1]) 0
    norm_num [u22DeepRes, gl2AltAct, unipShear] at hApp
  have hPosVal := u22_eval_half u22DeepRes.hcParam u22DeepRes.probeWeight u22Deep_integral
    (by decide) (by decide) (by decide) 1 1 w11U22 (by decide) (by decide) 4 (by decide)
  have hNegVal := u22_eval_half u22DeepRes.hcParam u22DeepRes.probeWeight u22Deep_integral
    (by decide) (by decide) (by decide) (-1) w10U22 w01U22 (by decide) (by decide) 3 (by decide)
  refine ⟨hEqv, hEx, hIsoNe, ⟨gl2Std_schurIrred.2.1,
    (Nat.card_fin 4).trans hPosVal.symm, (Nat.card_fin 3).trans hNegVal.symm⟩,
    (bott_euler_eq_blattner 2 2 _ _ _).symm.trans
      (congrArg₂ (· - ·) (congrArg (Nat.cast (R := ℤ)) hPosVal)
        (congrArg (Nat.cast (R := ℤ)) hNegVal))⟩
end RepresentationTheory.RealReductive.BlattnerAlternatingSum
