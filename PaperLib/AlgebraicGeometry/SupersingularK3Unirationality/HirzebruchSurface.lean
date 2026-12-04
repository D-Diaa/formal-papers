module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
public import PaperLib.AlgebraicGeometry.SupersingularK3Unirationality.AffineAtlas

import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Hirzebruch Surfaces `𝔽_d` Over Any Commutative Ring

This module constructs the Hirzebruch surface `𝔽_d` (`hirzebruchSurface k d`) for every `d : ℕ`
over any commutative ring `k` as an instance of `AffineAtlas4 k` inside the two-variable Laurent
polynomial ring `Laurent2 k := AddMonoidAlgebra k (ℤ × ℤ)`, characterizes the chart and overlap
rings via integer support cones (`hirzebruchCone`, `hirzebruchOvCone`), and constructs a uniform
closed immersion `hirzebruchEmbedding k d : 𝔽_d ↪ ℙ¹_k ×_k ℙ²_k` valid for all `d : ℕ`
(including `d = 0`).

From this closed immersion we deduce projectivity (`instIsProjectiveOverHirzebruchSurface`),
existence of an ample line bundle (`exists_isAmple_hirzebruchSurface`), and integrality over any
domain (`instIsIntegralHirzebruchSurface`).
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open HomogeneousLocalization TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

universe u

namespace AlgebraicGeometry.SupersingularK3

/-! ### 1. Two-Variable Laurent Ring `Laurent2` and Hirzebruch Atlas `hirzebruchAtlas` -/

/-- Two-variable Laurent polynomial ring `k[t^{±1}, x^{±1}] = AddMonoidAlgebra k (ℤ × ℤ)`. -/
abbrev Laurent2 (k : Type u) [CommRing k] : Type u :=
  AddMonoidAlgebra k (ℤ × ℤ)

/-- The monomial `t^m x^n` in `Laurent2 k`. -/
noncomputable def laurent2Monom (k : Type u) [CommRing k] (m n : ℤ) : Laurent2 k :=
  AddMonoidAlgebra.single (m, n) 1

lemma laurent2Monom_zero (k : Type u) [CommRing k] : laurent2Monom k 0 0 = 1 := rfl

lemma laurent2Monom_mul (k : Type u) [CommRing k] (m₁ n₁ m₂ n₂ : ℤ) :
    laurent2Monom k m₁ n₁ * laurent2Monom k m₂ n₂ = laurent2Monom k (m₁ + m₂) (n₁ + n₂) := by
  simp [laurent2Monom, AddMonoidAlgebra.single_mul_single]

lemma laurent2Monom_pow (k : Type u) [CommRing k] (m n : ℤ) (r : ℕ) :
    laurent2Monom k m n ^ r = laurent2Monom k (r * m) (r * n) := by
  induction r with
  | zero => simp [laurent2Monom_zero]
  | succ r ih =>
    rw [pow_succ, ih, laurent2Monom_mul]
    congr 1 <;> push_cast <;> ring

lemma isUnit_laurent2Monom (k : Type u) [CommRing k] (m n : ℤ) :
    IsUnit (laurent2Monom k m n) :=
  isUnit_iff_exists_inv.mpr ⟨laurent2Monom k (-m) (-n), by
    rw [laurent2Monom_mul]; simp [laurent2Monom_zero]⟩

lemma laurent2Monom_mul_apply (k : Type u) [CommRing k] (m₀ n₀ : ℤ) (f : Laurent2 k)
    (q : ℤ × ℤ) :
    (laurent2Monom k m₀ n₀ * f).coeff q = f.coeff (q.1 - m₀, q.2 - n₀) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hsingle : ∀ p ∈ f.coeff.support,
      (laurent2Monom k m₀ n₀ * AddMonoidAlgebra.single p (f.coeff p)).coeff q =
        if p = (q.1 - m₀, q.2 - n₀) then f.coeff (q.1 - m₀, q.2 - n₀) else 0 := fun p _ ↦ by
    rw [laurent2Monom, AddMonoidAlgebra.single_mul_single, one_mul,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff : ((m₀, n₀) + p = q) ↔ (p = (q.1 - m₀, q.2 - n₀)) := by
      constructor <;> intro h <;> ext <;>
        [have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h;
         have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h] <;>
        dsimp at * <;> omega
    by_cases hp : p = (q.1 - m₀, q.2 - n₀)
    · rw [show (m₀, n₀) + p = q from hiff.mpr hp]; simp only [hp, ↓reduceIte]
    · simp only [hp, mt hiff.mp hp, ↓reduceIte]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
  by_cases hq : (q.1 - m₀, q.2 - n₀) ∈ f.coeff.support
  · simp [hq]
  · simp [hq, (Finsupp.notMem_support_iff.mp hq).symm]

lemma mem_support_laurent2Monom_mul_iff (k : Type u) [CommRing k] (m₀ n₀ : ℤ) (f : Laurent2 k)
    (q : ℤ × ℤ) :
    q ∈ (laurent2Monom k m₀ n₀ * f).coeff.support ↔
      (q.1 - m₀, q.2 - n₀) ∈ f.coeff.support := by
  simp [Finsupp.mem_support_iff, laurent2Monom_mul_apply]

/-- The four chart embeddings `k[X₀, X₁] →ₐ[k] Laurent2 k` for the Hirzebruch surface `𝔽_d`:
- `(false, false)`: `(t, x)`
- `(false, true)`: `(t, x⁻¹)`
- `(true, false)`: `(t⁻¹, t^{-d} x)`
- `(true, true)`: `(t⁻¹, t^d x⁻¹)`. -/
noncomputable def hirzebruchEmb (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool) :
    MvPolynomial (Fin 2) k →ₐ[k] Laurent2 k :=
  match i with
  | (false, false) => MvPolynomial.aeval ![laurent2Monom k 1 0, laurent2Monom k 0 1]
  | (false, true) => MvPolynomial.aeval ![laurent2Monom k 1 0, laurent2Monom k 0 (-1)]
  | (true, false) => MvPolynomial.aeval ![laurent2Monom k (-1) 0, laurent2Monom k (-(d : ℤ)) 1]
  | (true, true) => MvPolynomial.aeval ![laurent2Monom k (-1) 0, laurent2Monom k (d : ℤ) (-1)]

@[simp] lemma hirzebruchEmb_00_X0 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchEmb k d (false, false) (MvPolynomial.X 0) = laurent2Monom k 1 0 :=
  MvPolynomial.aeval_X _ 0
@[simp] lemma hirzebruchEmb_00_X1 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchEmb k d (false, false) (MvPolynomial.X 1) = laurent2Monom k 0 1 :=
  MvPolynomial.aeval_X _ 1
@[simp] lemma hirzebruchEmb_01_X0 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchEmb k d (false, true) (MvPolynomial.X 0) = laurent2Monom k 1 0 :=
  MvPolynomial.aeval_X _ 0
@[simp] lemma hirzebruchEmb_01_X1 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchEmb k d (false, true) (MvPolynomial.X 1) = laurent2Monom k 0 (-1) :=
  MvPolynomial.aeval_X _ 1
@[simp] lemma hirzebruchEmb_10_X0 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchEmb k d (true, false) (MvPolynomial.X 0) = laurent2Monom k (-1) 0 :=
  MvPolynomial.aeval_X _ 0
@[simp] lemma hirzebruchEmb_10_X1 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchEmb k d (true, false) (MvPolynomial.X 1) = laurent2Monom k (-(d : ℤ)) 1 :=
  MvPolynomial.aeval_X _ 1
@[simp] lemma hirzebruchEmb_11_X0 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchEmb k d (true, true) (MvPolynomial.X 0) = laurent2Monom k (-1) 0 :=
  MvPolynomial.aeval_X _ 0
@[simp] lemma hirzebruchEmb_11_X1 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchEmb k d (true, true) (MvPolynomial.X 1) = laurent2Monom k (d : ℤ) (-1) :=
  MvPolynomial.aeval_X _ 1

/-- Exponent-pair image of `(a, b) ∈ ℕ × ℕ` under chart `i` of `𝔽_d`. -/
def hirzebruchExp (d : ℕ) (i : Bool × Bool) (a b : ℕ) : ℤ × ℤ :=
  match i with
  | (false, false) => (a, b)
  | (false, true) => (a, -(b : ℤ))
  | (true, false) => (-(a : ℤ) - d * b, b)
  | (true, true) => (-(a : ℤ) + d * b, -(b : ℤ))

/-- Support predicate characterizing `(hirzebruchEmb k d i).range` inside `Laurent2 k`. -/
def hirzebruchCone (d : ℕ) (i : Bool × Bool) (p : ℤ × ℤ) : Prop :=
  match i with
  | (false, false) => 0 ≤ p.1 ∧ 0 ≤ p.2
  | (false, true) => 0 ≤ p.1 ∧ p.2 ≤ 0
  | (true, false) => 0 ≤ p.2 ∧ p.1 + d * p.2 ≤ 0
  | (true, true) => p.2 ≤ 0 ∧ p.1 + d * p.2 ≤ 0

/-- Support predicate characterizing the overlap ring `((hirzebruchAtlas k d).embOv i j).range`. -/
def hirzebruchOvCone (d : ℕ) (i j : Bool × Bool) (p : ℤ × ℤ) : Prop :=
  if i.1 = j.1 then
    if i.2 = j.2 then hirzebruchCone d i p
    else if i.1 = false then 0 ≤ p.1 else p.1 + d * p.2 ≤ 0
  else
    if i.2 = j.2 then (if i.2 = false then 0 ≤ p.2 else p.2 ≤ 0)
    else True

theorem hirzebruchCone_def (d : ℕ) (i : Bool × Bool) (p : ℤ × ℤ) :
    hirzebruchCone d i p = match i with
      | (false, false) => 0 ≤ p.1 ∧ 0 ≤ p.2 | (false, true) => 0 ≤ p.1 ∧ p.2 ≤ 0
      | (true, false) => 0 ≤ p.2 ∧ p.1 + d * p.2 ≤ 0
      | (true, true) => p.2 ≤ 0 ∧ p.1 + d * p.2 ≤ 0 := rfl

theorem hirzebruchOvCone_def (d : ℕ) (i j : Bool × Bool) (p : ℤ × ℤ) :
    hirzebruchOvCone d i j p = if i.1 = j.1 then
      if i.2 = j.2 then hirzebruchCone d i p
      else if i.1 = false then 0 ≤ p.1 else p.1 + d * p.2 ≤ 0
    else if i.2 = j.2 then (if i.2 = false then 0 ≤ p.2 else p.2 ≤ 0) else True := rfl

/-- Exponent shift of the `(i, j)` overlap denominator in chart `i` of `𝔽_d`. -/
def hirzebruchOvShift (d : ℕ) (i j : Bool × Bool) : ℤ × ℤ :=
  match i, j with
  | (false, false), (false, false) => (0, 0)
  | (false, false), (false, true) => (0, 1)
  | (false, false), (true, false) => (1, 0)
  | (false, false), (true, true) => (1, 1)
  | (false, true), (false, false) => (0, -1)
  | (false, true), (false, true) => (0, 0)
  | (false, true), (true, false) => (1, -1)
  | (false, true), (true, true) => (1, 0)
  | (true, false), (false, false) => (-1, 0)
  | (true, false), (false, true) => (-(d : ℤ) - 1, 1)
  | (true, false), (true, false) => (0, 0)
  | (true, false), (true, true) => (-(d : ℤ), 1)
  | (true, true), (false, false) => ((d : ℤ) - 1, -1)
  | (true, true), (false, true) => (-1, 0)
  | (true, true), (true, false) => ((d : ℤ), -1)
  | (true, true), (true, true) => (0, 0)

lemma hirzebruchExp_injective (d : ℕ) (i : Bool × Bool) :
    Function.Injective (fun ab : ℕ × ℕ ↦ hirzebruchExp d i ab.1 ab.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  cases i with
  | mk c₁ c₂ =>
    cases c₁ <;> cases c₂ <;> simp only [hirzebruchExp, Prod.mk.injEq] at h
    · exact Prod.ext (by omega) (by omega)
    · exact Prod.ext (by omega) (by omega)
    · have hb : b₁ = b₂ := by omega
      subst hb
      exact Prod.ext (by omega) rfl
    · have hb : b₁ = b₂ := by omega
      subst hb
      exact Prod.ext (by omega) rfl

lemma hirzebruchExp_mem_cone (d : ℕ) (i : Bool × Bool) (a b : ℕ) :
    hirzebruchCone d i (hirzebruchExp d i a b) := by
  cases i with
  | mk b₁ b₂ =>
    cases b₁ <;> cases b₂ <;> simp [hirzebruchExp, hirzebruchCone]

lemma exists_hirzebruchExp_of_cone (d : ℕ) (i : Bool × Bool) {p : ℤ × ℤ}
    (hp : hirzebruchCone d i p) : ∃ a b : ℕ, hirzebruchExp d i a b = p := by
  rcases p with ⟨m, n⟩
  cases i with
  | mk b₁ b₂ =>
    cases b₁ <;> cases b₂ <;> simp only [hirzebruchCone, hirzebruchExp] at hp ⊢
    · exact ⟨m.toNat, n.toNat, Prod.ext (by omega) (by omega)⟩
    · exact ⟨m.toNat, (-n).toNat, Prod.ext (by omega) (by omega)⟩
    · have hn : (n.toNat : ℤ) = n := by omega
      refine ⟨(-(m + d * n)).toNat, n.toNat, Prod.ext ?_ hn⟩
      rw [hn]; omega
    · have hn : ((-n).toNat : ℤ) = -n := by omega
      refine ⟨(-(m + d * n)).toNat, (-n).toNat, Prod.ext ?_ (by omega)⟩
      rw [hn]
      have hmul : (d : ℤ) * -n = -((d : ℤ) * n) := by ring
      omega

lemma hirzebruchCone_add (d : ℕ) (i : Bool × Bool) {p q : ℤ × ℤ}
    (hp : hirzebruchCone d i p) (hq : hirzebruchCone d i q) :
    hirzebruchCone d i (p.1 + q.1, p.2 + q.2) := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases i with
  | mk a₁ a₂ =>
    cases a₁ <;> cases a₂ <;> simp only [hirzebruchCone] at hp hq ⊢ <;> try omega
    · refine ⟨by omega, ?_⟩
      have : p1 + q1 + d * (p2 + q2) = (p1 + d * p2) + (q1 + d * q2) := by ring
      omega
    · refine ⟨by omega, ?_⟩
      have : p1 + q1 + d * (p2 + q2) = (p1 + d * p2) + (q1 + d * q2) := by ring
      omega

lemma hirzebruchCone_zero (d : ℕ) (i : Bool × Bool) : hirzebruchCone d i (0, 0) := by
  cases i with | mk a₁ a₂ => cases a₁ <;> cases a₂ <;> simp [hirzebruchCone]

lemma hirzebruchCone_ovShift (d : ℕ) (i j : Bool × Bool) :
    hirzebruchCone d i (hirzebruchOvShift d i j) := by
  cases i with | mk a₁ a₂ => cases j with | mk b₁ b₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp only [hirzebruchOvShift, hirzebruchCone] <;> omega

lemma hirzebruchCone_nsmul_ovShift (d : ℕ) (i j : Bool × Bool) (r : ℕ) :
    hirzebruchCone d i (r * (hirzebruchOvShift d i j).1, r * (hirzebruchOvShift d i j).2) := by
  induction r with
  | zero => simpa using hirzebruchCone_zero d i
  | succ r ih =>
    have h1 := hirzebruchCone_add d i ih (hirzebruchCone_ovShift d i j)
    have heq : (↑r * (hirzebruchOvShift d i j).1 + (hirzebruchOvShift d i j).1,
        ↑r * (hirzebruchOvShift d i j).2 + (hirzebruchOvShift d i j).2) =
        (↑(r + 1) * (hirzebruchOvShift d i j).1, ↑(r + 1) * (hirzebruchOvShift d i j).2) := by
      ext <;> push_cast <;> ring
    exact heq ▸ h1

lemma hirzebruchEmb_ovElem (k : Type u) [CommRing k] (d : ℕ) (i j : Bool × Bool) :
    hirzebruchEmb k d i ((if i.1 = j.1 then 1 else MvPolynomial.X 0) *
        (if i.2 = j.2 then 1 else MvPolynomial.X 1)) =
      laurent2Monom k (hirzebruchOvShift d i j).1 (hirzebruchOvShift d i j).2 := by
  cases i with | mk a₁ a₂ => cases j with | mk b₁ b₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp only [hirzebruchOvShift, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, map_mul,
        map_one, hirzebruchEmb_00_X0, hirzebruchEmb_00_X1, hirzebruchEmb_01_X0,
        hirzebruchEmb_01_X1, hirzebruchEmb_10_X0, hirzebruchEmb_10_X1, hirzebruchEmb_11_X0,
        hirzebruchEmb_11_X1, laurent2Monom_mul, laurent2Monom_zero, mul_one, one_mul, add_zero,
        zero_add]
    all_goals congr 1
    ring

lemma exists_shift_hirzebruchCone_iff (d : ℕ) (i j : Bool × Bool) (p : ℤ × ℤ) :
    (∃ N : ℕ, hirzebruchCone d i
      (p.1 + N * (hirzebruchOvShift d i j).1, p.2 + N * (hirzebruchOvShift d i j).2)) ↔
      hirzebruchOvCone d i j p := by
  rcases p with ⟨m, n⟩
  cases i with | mk a₁ a₂ => cases j with | mk b₁ b₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp only [hirzebruchOvShift, hirzebruchCone, hirzebruchOvCone,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · exact ⟨fun ⟨N, h⟩ ↦ by simpa using h, fun h ↦ ⟨0, by simpa using h⟩⟩
    · exact ⟨fun ⟨N, h⟩ ↦ by omega, fun h ↦ ⟨(-n).toNat, by omega⟩⟩
    · exact ⟨fun ⟨N, h⟩ ↦ by omega, fun h ↦ ⟨(-m).toNat, by omega⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨max (-m).toNat (-n).toNat, by omega⟩⟩
    · exact ⟨fun ⟨N, h⟩ ↦ by omega, fun h ↦ ⟨n.toNat, by omega⟩⟩
    · exact ⟨fun ⟨N, h⟩ ↦ by simpa using h, fun h ↦ ⟨0, by simpa using h⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨max (-m).toNat n.toNat, by omega⟩⟩
    · exact ⟨fun ⟨N, h⟩ ↦ by omega, fun h ↦ ⟨(-m).toNat, by omega⟩⟩
    · exact ⟨fun ⟨N, h⟩ ↦ by omega, fun h ↦ ⟨(m + d * n).toNat, by
        simp only [mul_zero, add_zero]; omega⟩⟩
    · refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      set M : ℕ := max (-n).toNat (m + d * n).toNat
      have hM1 : -n ≤ (M : ℤ) := by omega
      have hM2 : m + d * n ≤ (M : ℤ) := by omega
      refine ⟨M, by omega, ?_⟩
      have hlin : m + (M : ℤ) * (-(d : ℤ) - 1) + d * (n + (M : ℤ) * 1) =
          (m + d * n) - (M : ℤ) := by ring
      omega
    · exact ⟨fun ⟨N, h⟩ ↦ by simpa using h, fun h ↦ ⟨0, by simpa using h⟩⟩
    · refine ⟨fun ⟨N, _, h⟩ ↦ ?_, fun h ↦ ⟨(-n).toNat, by omega, ?_⟩⟩
      · have : m + ↑N * -(d : ℤ) + d * (n + ↑N * 1) = m + d * n := by ring
        omega
      · have : m + (-n).toNat * -(d : ℤ) + d * (n + (-n).toNat * 1) = m + d * n := by ring
        omega
    · refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      set M : ℕ := max n.toNat (m + d * n).toNat
      have hM1 : n ≤ (M : ℤ) := by omega
      have hM2 : m + d * n ≤ (M : ℤ) := by omega
      refine ⟨M, by omega, ?_⟩
      have hlin : m + (M : ℤ) * ((d : ℤ) - 1) + d * (n + (M : ℤ) * -1) =
          (m + d * n) - (M : ℤ) := by ring
      omega
    · exact ⟨fun ⟨N, h⟩ ↦ by omega, fun h ↦ ⟨(m + d * n).toNat, by
        simp only [mul_zero, add_zero]; omega⟩⟩
    · refine ⟨fun ⟨N, _, h⟩ ↦ ?_, fun h ↦ ⟨n.toNat, by omega, ?_⟩⟩
      · have : m + ↑N * (d : ℤ) + d * (n + ↑N * -1) = m + d * n := by ring
        omega
      · have : m + n.toNat * (d : ℤ) + d * (n + n.toNat * -1) = m + d * n := by ring
        omega
    · exact ⟨fun ⟨N, h⟩ ↦ by simpa using h, fun h ↦ ⟨0, by simpa using h⟩⟩

lemma hirzebruchCone_imp_ovCone (d : ℕ) (i j : Bool × Bool) {p : ℤ × ℤ}
    (hp : hirzebruchCone d j p) : hirzebruchOvCone d i j p := by
  cases i with | mk a₁ a₂ => cases j with | mk b₁ b₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp only [hirzebruchCone, hirzebruchOvCone, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false] at hp ⊢ <;>
      tauto

lemma hirzebruchEmb_monomial (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool)
    (e : Fin 2 →₀ ℕ) (c : k) :
    hirzebruchEmb k d i (MvPolynomial.monomial e c) =
      AddMonoidAlgebra.single (hirzebruchExp d i (e 0) (e 1)) c := by
  rw [MvPolynomial.monomial_eq, map_mul,
    show hirzebruchEmb k d i (MvPolynomial.C c) = algebraMap k (Laurent2 k) c from
      (hirzebruchEmb k d i).commutes c,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, map_pow, map_pow]
  cases i with
  | mk b₁ b₂ =>
    cases b₁ <;> cases b₂ <;>
      (simp only [hirzebruchEmb_00_X0, hirzebruchEmb_00_X1, hirzebruchEmb_01_X0,
        hirzebruchEmb_01_X1, hirzebruchEmb_10_X0, hirzebruchEmb_10_X1, hirzebruchEmb_11_X0,
        hirzebruchEmb_11_X1, laurent2Monom_pow, laurent2Monom_mul, hirzebruchExp]
       rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
         AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, laurent2Monom,
         AddMonoidAlgebra.single_mul_single, zero_add]
       congr 1
       · ext <;> ring
       · exact mul_one c)

lemma hirzebruchEmb_apply_exp (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool)
    (P : MvPolynomial (Fin 2) k) (e : Fin 2 →₀ ℕ) :
    (hirzebruchEmb k d i P).coeff (hirzebruchExp d i (e 0) (e 1)) = P.coeff e := by
  rw [P.as_sum, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hsingle : ∀ e' ∈ P.support,
      (hirzebruchEmb k d i (MvPolynomial.monomial e' (P.coeff e'))).coeff
        (hirzebruchExp d i (e 0) (e 1)) =
        if e' = e then P.coeff e else 0 := fun e' _ ↦ by
    rw [hirzebruchEmb_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exfalso; apply h2
      have hinj := hirzebruchExp_injective d i (a₁ := (e' 0, e' 1)) (a₂ := (e 0, e 1)) h1
      ext r; fin_cases r
      · exact congrArg Prod.fst hinj
      · exact congrArg Prod.snd hinj
    · subst h2; exact absurd rfl h1
    · rfl
  rw [Finset.sum_congr rfl hsingle]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_ite_eq' P.support e]; simp [he]
  · rw [Finset.sum_ite_eq' P.support e]; simp [he, (MvPolynomial.notMem_support_iff.mp he).symm]

lemma hirzebruchEmb_injective (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool) :
    Function.Injective (hirzebruchEmb k d i) := by
  intro P Q h
  ext e
  rw [← hirzebruchEmb_apply_exp k d i P e, ← hirzebruchEmb_apply_exp k d i Q e, h]

/-- Exact range characterization of `hirzebruchEmb k d i` via support inequalities. -/
theorem mem_range_hirzebruchEmb_iff (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool)
    (f : Laurent2 k) :
    f ∈ (hirzebruchEmb k d i).range ↔ ∀ p ∈ f.coeff.support, hirzebruchCone d i p := by
  constructor
  · rintro ⟨P, rfl⟩ p hp
    rw [P.as_sum, map_sum, AddMonoidAlgebra.coeff_sum] at hp
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
    change p ∈ (hirzebruchEmb k d i (MvPolynomial.monomial e (P.coeff e))).coeff.support at he
    rw [hirzebruchEmb_monomial, AddMonoidAlgebra.coeff_single] at he
    have hp_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
    rw [hp_eq]
    exact hirzebruchExp_mem_cone d i (e 0) (e 1)
  · intro hf
    classical
    let toFinsupp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
    have h0 (a b : ℕ) : toFinsupp a b 0 = a := by simp [toFinsupp]
    have h1 (a b : ℕ) : toFinsupp a b 1 = b := by simp [toFinsupp]
    let term (p : ℤ × ℤ) : MvPolynomial (Fin 2) k :=
      if hp : hirzebruchCone d i p then
        let a := Classical.choose (exists_hirzebruchExp_of_cone d i hp)
        let b := Classical.choose (Classical.choose_spec (exists_hirzebruchExp_of_cone d i hp))
        MvPolynomial.monomial (toFinsupp a b) (f.coeff p)
      else 0
    refine ⟨∑ p ∈ f.coeff.support, term p, ?_⟩
    change hirzebruchEmb k d i (∑ p ∈ f.coeff.support, term p) = f
    rw [map_sum]
    have hterm : ∀ p ∈ f.coeff.support,
        hirzebruchEmb k d i (term p) = AddMonoidAlgebra.single p (f.coeff p) := by
      intro p hp
      have hcone := hf p hp
      simp only [term, hcone, ↓reduceDIte, hirzebruchEmb_monomial, h0, h1]
      rw [Classical.choose_spec (Classical.choose_spec (exists_hirzebruchExp_of_cone d i hcone))]
    rw [Finset.sum_congr rfl hterm]
    exact AddMonoidAlgebra.sum_coeff_single f

private lemma exists_pow_ovShift_mul_mem_range (k : Type u) [CommRing k] (d : ℕ)
    (i j : Bool × Bool) (f : Laurent2 k)
    (hf : ∀ p ∈ f.coeff.support, hirzebruchOvCone d i j p) :
    ∃ N : ℕ, laurent2Monom k (hirzebruchOvShift d i j).1 (hirzebruchOvShift d i j).2 ^ N * f ∈
      (hirzebruchEmb k d i).range := by
  classical
  let s := hirzebruchOvShift d i j
  let pickN (p : ℤ × ℤ) : ℕ :=
    if hp : hirzebruchOvCone d i j p then
      Classical.choose ((exists_shift_hirzebruchCone_iff d i j p).mpr hp)
    else 0
  let N : ℕ := f.coeff.support.sup pickN
  refine ⟨N, (mem_range_hirzebruchEmb_iff k d i _).mpr fun q hq ↦ ?_⟩
  rw [laurent2Monom_pow, mem_support_laurent2Monom_mul_iff] at hq
  set p : ℤ × ℤ := (q.1 - ↑N * s.1, q.2 - ↑N * s.2)
  have hjp : hirzebruchOvCone d i j p := hf p hq
  have hNge : pickN p ≤ N := Finset.le_sup (f := pickN) hq
  have hbase : hirzebruchCone d i (p.1 + (pickN p : ℤ) * s.1, p.2 + (pickN p : ℤ) * s.2) := by
    simpa [pickN, hjp, s] using
      Classical.choose_spec ((exists_shift_hirzebruchCone_iff d i j p).mpr hjp)
  have hcomb := hirzebruchCone_add d i hbase (hirzebruchCone_nsmul_ovShift d i j (N - pickN p))
  have hsub : (pickN p : ℤ) + ↑(N - pickN p) = (N : ℤ) := by omega
  have hqeq : (p.1 + (pickN p : ℤ) * s.1 + ↑(N - pickN p) * s.1,
      p.2 + (pickN p : ℤ) * s.2 + ↑(N - pickN p) * s.2) = q := by
    ext
    · calc
        (q.1 - ↑N * s.1) + (pickN p : ℤ) * s.1 + ↑(N - pickN p) * s.1
            = q.1 - ↑N * s.1 + ((pickN p : ℤ) + ↑(N - pickN p)) * s.1 := by ring
        _ = q.1 := by rw [hsub]; ring
    · calc
        (q.2 - ↑N * s.2) + (pickN p : ℤ) * s.2 + ↑(N - pickN p) * s.2
            = q.2 - ↑N * s.2 + ((pickN p : ℤ) + ↑(N - pickN p)) * s.2 := by ring
        _ = q.2 := by rw [hsub]; ring
  exact hqeq ▸ hcomb

/-- The four-chart affine atlas `hirzebruchAtlas k d` defining the Hirzebruch surface `𝔽_d`. -/
noncomputable def hirzebruchAtlas (k : Type u) [CommRing k] (d : ℕ) : AffineAtlas4 k where
  ring _ := MvPolynomial (Fin 2) k
  u₁ _ := MvPolynomial.X 0
  u₂ _ := MvPolynomial.X 1
  ambient := Laurent2 k
  emb := hirzebruchEmb k d
  emb_injective := hirzebruchEmb_injective k d
  isUnit_emb_u₁ i := by
    cases i with | mk b₁ b₂ => cases b₁ <;> cases b₂ <;> simp [isUnit_laurent2Monom]
  isUnit_emb_u₂ i := by
    cases i with | mk b₁ b₂ => cases b₁ <;> cases b₂ <;> simp [isUnit_laurent2Monom]
  mem_overlap i j x := by
    have hxcone : ∀ p ∈ (hirzebruchEmb k d j x).coeff.support, hirzebruchOvCone d i j p :=
      fun p hp ↦
        hirzebruchCone_imp_ovCone d i j
          ((mem_range_hirzebruchEmb_iff k d j _).mp ⟨x, rfl⟩ p hp)
    obtain ⟨N, a, ha⟩ := exists_pow_ovShift_mul_mem_range k d i j (hirzebruchEmb k d j x) hxcone
    refine ⟨N, a, ?_⟩
    rw [hirzebruchEmb_ovElem]
    exact ha.symm
  u₁_mul_u₁ i j h := by
    cases i with | mk a₁ a₂ => cases j with | mk b₁ b₂ =>
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
        simp_all [laurent2Monom_mul, laurent2Monom_zero]
  u₂_mul_u₂_same i j h1 h2 := by
    cases i with | mk a₁ a₂ => cases j with | mk b₁ b₂ =>
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
        simp_all [laurent2Monom_mul, laurent2Monom_zero]
  u₂_mul_u₂_diff i j h1 h2 := by
    cases i with | mk a₁ a₂ => cases j with | mk b₁ b₂ =>
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
      all_goals first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact ⟨d, by simp [laurent2Monom_mul, laurent2Monom_pow]⟩

/-- Exact range characterization of the overlap ring embedding `embOv i j` for `𝔽_d`. -/
theorem mem_range_hirzebruchEmbOv_iff (k : Type u) [CommRing k] (d : ℕ) (i j : Bool × Bool)
    (f : Laurent2 k) :
    f ∈ ((hirzebruchAtlas k d).embOv i j).range ↔
      ∀ p ∈ f.coeff.support, hirzebruchOvCone d i j p := by
  let A := hirzebruchAtlas k d
  let ov : MvPolynomial (Fin 2) k :=
    (if i.1 = j.1 then 1 else MvPolynomial.X 0) * (if i.2 = j.2 then 1 else MvPolynomial.X 1)
  constructor
  · rintro ⟨z, rfl⟩ p hp
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (A.ovElem i j)) z
    obtain ⟨N, hN⟩ := s.2
    let zL : Laurent2 k := A.embOv i j z
    have hmul : laurent2Monom k (hirzebruchOvShift d i j).1 (hirzebruchOvShift d i j).2 ^ N * zL =
        hirzebruchEmb k d i a := by
      have h1 := congrArg (A.embOv i j) hz
      rw [map_mul, A.embOv_algebraMap, A.embOv_algebraMap, ← hN, mul_comm] at h1
      change hirzebruchEmb k d i (ov ^ N) * zL = hirzebruchEmb k d i a at h1
      rw [map_pow, hirzebruchEmb_ovElem] at h1
      exact h1
    have hq : (p.1 + ↑N * (hirzebruchOvShift d i j).1,
        p.2 + ↑N * (hirzebruchOvShift d i j).2) ∈
        (laurent2Monom k (hirzebruchOvShift d i j).1 (hirzebruchOvShift d i j).2 ^ N *
          zL).coeff.support := by
      rw [laurent2Monom_pow, mem_support_laurent2Monom_mul_iff]
      simpa [add_sub_cancel_right] using hp
    rw [hmul] at hq
    exact (exists_shift_hirzebruchCone_iff d i j p).mp
      ⟨N, (mem_range_hirzebruchEmb_iff k d i _).mp ⟨a, rfl⟩ _ hq⟩
  · intro hf
    obtain ⟨N, a, ha⟩ := exists_pow_ovShift_mul_mem_range k d i j f hf
    let a' : A.ring i := a
    let fA : A.ambient := f
    refine ⟨IsLocalization.mk' (A.Overlap i j) a'
      ⟨A.ovElem i j ^ N, Submonoid.pow_mem _ (Submonoid.mem_powers _) N⟩, ?_⟩
    have hu : IsUnit (A.emb i (A.ovElem i j) ^ N) := (A.isUnit_emb_ovElem i j).pow N
    apply hu.mul_left_cancel
    have hpow : A.emb i (A.ovElem i j) ^ N * fA = A.emb i a' := by
      change hirzebruchEmb k d i ov ^ N * f = hirzebruchEmb k d i a
      rw [hirzebruchEmb_ovElem]
      exact ha.symm
    change A.emb i (A.ovElem i j) ^ N * A.embOv i j _ = A.emb i (A.ovElem i j) ^ N * fA
    rw [hpow, ← map_pow, ← A.embOv_algebraMap i j (A.ovElem i j ^ N), ← map_mul]
    exact (congrArg (A.embOv i j)
      (IsLocalization.mk'_spec' (A.Overlap i j) a'
        ⟨A.ovElem i j ^ N, Submonoid.pow_mem _ (Submonoid.mem_powers _) N⟩)).trans
      (A.embOv_algebraMap i j a')

/-- The Hirzebruch surface `𝔽_d` over `k`. -/
noncomputable abbrev hirzebruchSurface (k : Type u) [CommRing k] (d : ℕ) : Scheme.{u} :=
  (hirzebruchAtlas k d).scheme

/-- Structure morphism `𝔽_d ↘ Spec k`. -/
@[instance_reducible]
noncomputable instance instOverHirzebruchSurface (k : Type u) [CommRing k] (d : ℕ) :
    (hirzebruchSurface k d).Over (Spec (.of k)) :=
  (hirzebruchAtlas k d).overSpec

/-- Over any integral domain `k`, the Hirzebruch surface `𝔽_d` is an integral scheme. -/
instance instIsIntegralHirzebruchSurface (k : Type u) [CommRing k] [IsDomain k] (d : ℕ) :
    IsIntegral (hirzebruchSurface k d) := by
  have : IsDomain (hirzebruchAtlas k d).ambient := by
    change IsDomain (AddMonoidAlgebra k (ℤ × ℤ))
    exact NoZeroDivisors.to_isDomain _
  exact (hirzebruchAtlas k d).isIntegral

/-! ### 2. Projective Morphisms from Homogeneous Coordinates -/

/-- The `k`-algebra homomorphism `k[Z₀, …, Zₙ] / ⊥ →ₐ[k] R` evaluating `Zₐ ↦ v a`. -/
noncomputable def projHomOfCoords (k : Type u) [CommRing k] (n : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (v : Fin (n + 1) → R) :
    (MvPolynomial (Fin (n + 1)) k ⧸ (botHomIdeal k n).toIdeal) →ₐ[k] R :=
  (MvPolynomial.aeval v).comp (AlgEquiv.quotientBot k (MvPolynomial (Fin (n + 1)) k)).toAlgHom

lemma projHomOfCoords_mk (k : Type u) [CommRing k] (n : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (v : Fin (n + 1) → R)
    (P : MvPolynomial (Fin (n + 1)) k) :
    projHomOfCoords k n v (Ideal.Quotient.mk (botHomIdeal k n).toIdeal P) =
      MvPolynomial.aeval v P := by
  change MvPolynomial.aeval v (AlgEquiv.quotientBot k _ (Ideal.Quotient.mk ⊥ P)) = _
  rw [AlgEquiv.quotientBot_mk]

private lemma projHomOfCoords_mk_X (k : Type u) [CommRing k] (n : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (v : Fin (n + 1) → R) (a : Fin (n + 1)) :
    (projHomOfCoords k n v).toRingHom
        (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X a)) = v a := by
  change projHomOfCoords k n v (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X a)) = _
  rw [projHomOfCoords_mk, MvPolynomial.aeval_X]

private lemma map_irrelevant_projHomOfCoords_eq_top (k : Type u) [CommRing k] (n : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (v : Fin (n + 1) → R)
    (hv : ∃ a : Fin (n + 1), IsUnit (v a)) :
    (HomogeneousIdeal.irrelevant (botHomIdeal k n).quotientGrading).toIdeal.map
      ((projHomOfCoords k n v).toRingHom) = ⊤ := by
  obtain ⟨a, ha⟩ := hv
  refine Ideal.eq_top_of_isUnit_mem _
    (x := (projHomOfCoords k n v).toRingHom
      (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X a)))
    ?_ (by rw [projHomOfCoords_mk_X]; exact ha)
  refine Ideal.mem_map_of_mem (projHomOfCoords k n v).toRingHom ?_
  change _ ∈ HomogeneousIdeal.irrelevant (botHomIdeal k n).quotientGrading
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  have h1 := (botHomIdeal k n).mk_X_mem_quotientGrading a
  exact DirectSum.decompose_of_mem_ne _ h1 Nat.one_ne_zero

/-- Morphism `Spec R ⟶ ℙⁿ_k` defined by homogeneous coordinates `v : Fin (n + 1) → R` with at
least one unit entry. -/
noncomputable def projMorphOfCoords (k : Type u) [CommRing k] (n : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (v : Fin (n + 1) → R)
    (hv : ∃ a : Fin (n + 1), IsUnit (v a)) :
    Spec (.of R) ⟶ projectiveSpace k n :=
  Proj.fromOfGlobalSections (botHomIdeal k n).quotientGrading
    ((Scheme.ΓSpecIso (.of R)).inv.hom.comp (projHomOfCoords k n v).toRingHom)
    (by
      rw [← Ideal.map_map, map_irrelevant_projHomOfCoords_eq_top k n v hv, Ideal.map_top])

lemma projMorphOfCoords_eq_awayLift (k : Type u) [CommRing k] (n : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (v : Fin (n + 1) → R)
    (hv : ∃ a : Fin (n + 1), IsUnit (v a)) (a : Fin (n + 1)) (hu : IsUnit (v a)) :
    projMorphOfCoords k n v hv =
      Spec.map (CommRingCat.ofHom (Away.lift (botHomIdeal k n).quotientGrading
        (projHomOfCoords k n v).toRingHom
        (by rw [projHomOfCoords_mk_X]; exact hu))) ≫
        Proj.awayι (botHomIdeal k n).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X a))
          ((botHomIdeal k n).mk_X_mem_quotientGrading a) one_pos :=
  Proj.fromOfGlobalSections_Spec_eq_awayLift (projHomOfCoords k n v).toRingHom
    (map_irrelevant_projHomOfCoords_eq_top k n v hv) one_pos
    ((botHomIdeal k n).mk_X_mem_quotientGrading a) (by rw [projHomOfCoords_mk_X]; exact hu)

lemma projMorphOfCoords_over (k : Type u) [CommRing k] (n : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (v : Fin (n + 1) → R)
    (hv : ∃ a : Fin (n + 1), IsUnit (v a)) :
    projMorphOfCoords k n v hv ≫ (projectiveSpace k n ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  obtain ⟨a, ha⟩ := hv
  let fX := Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X a)
  have hu' : IsUnit ((projHomOfCoords k n v).toRingHom fX) := by
    rw [projHomOfCoords_mk_X]; exact ha
  let ψ := Away.lift (botHomIdeal k n).quotientGrading (projHomOfCoords k n v).toRingHom hu'
  have hlift : (projMorphOfCoords k n v ⟨a, ha⟩ : Spec (.of R) ⟶
        Proj (botHomIdeal k n).quotientGrading) =
      Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (botHomIdeal k n).quotientGrading fX
          ((botHomIdeal k n).mk_X_mem_quotientGrading a) one_pos :=
    projMorphOfCoords_eq_awayLift k n v ⟨a, ha⟩ a ha
  rw [over_projectiveSpace]
  refine (congrArg (· ≫ Proj.toSpecCoeff (botHomIdeal k n).quotientGrading) hlift).trans ?_
  rw [Category.assoc, Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext r
  simp only [CommRingCat.hom_ofHom, RingHom.comp_apply]
  refine (Away.lift_algebraMap (projHomOfCoords k n v).toRingHom hu'
    (algebraMap k ((botHomIdeal k n).quotientGrading 0) r)).trans ?_
  rw [SetLike.GradeZero.coe_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    (projHomOfCoords k n v).commutes r]

lemma projMorphOfCoords_preimage_basicOpen (k : Type u) [CommRing k] (n : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (v : Fin (n + 1) → R)
    (hv : ∃ a : Fin (n + 1), IsUnit (v a)) (a : Fin (n + 1)) :
    projMorphOfCoords k n v hv ⁻¹ᵁ projectiveSpaceBasicOpen k n a =
      PrimeSpectrum.basicOpen (v a) := by
  change Proj.fromOfGlobalSections (botHomIdeal k n).quotientGrading
        ((Scheme.ΓSpecIso (.of R)).inv.hom.comp (projHomOfCoords k n v).toRingHom) _ ⁻¹ᵁ
      Proj.basicOpen (botHomIdeal k n).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X a)) = _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
      ((botHomIdeal k n).mk_X_mem_quotientGrading a)]
  have heval : ((Scheme.ΓSpecIso (.of R)).inv.hom.comp (projHomOfCoords k n v).toRingHom)
      (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X a)) =
      (Scheme.ΓSpecIso (.of R)).inv (v a) := by
    rw [RingHom.comp_apply, projHomOfCoords_mk_X]
  rw [heval]
  exact basicOpen_eq_of_affine (R := .of R) (v a)

private lemma aeval_homogeneous_scale (k : Type u) [CommRing k] (n : ℕ)
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (ψ : R →ₐ[k] S) (v : Fin (n + 1) → R) (w : Fin (n + 1) → S) (c : S)
    (hscale : ∀ a : Fin (n + 1), w a = c * ψ (v a))
    {m : ℕ} {P : MvPolynomial (Fin (n + 1)) k} (hP : P.IsHomogeneous m) :
    MvPolynomial.aeval w P = c ^ m * ψ (MvPolynomial.aeval v P) := by
  rw [P.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ i : Fin (n + 1), e i = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP (MvPolynomial.mem_support_iff.mp he)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_C, ψ.commutes, Finsupp.prod_fintype _ _ (by simp),
    map_prod, map_prod, map_prod]
  simp only [map_pow, MvPolynomial.aeval_X]
  have hprod : ∏ i : Fin (n + 1), (w i) ^ e i =
      c ^ (∑ i : Fin (n + 1), e i) * ∏ i : Fin (n + 1), ψ (v i) ^ e i := by
    rw [← Finset.prod_pow_eq_pow_sum (s := Finset.univ) (a := c), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hscale i, mul_pow]
  rw [hprod, hdeg]
  ring

lemma comp_projMorphOfCoords_eq_of_rescaling (k : Type u) [CommRing k] (n : ℕ)
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (ψ : R →ₐ[k] S) (v : Fin (n + 1) → R) (hv : ∃ a, IsUnit (v a))
    (w : Fin (n + 1) → S) (hw : ∃ a, IsUnit (w a)) (c : Sˣ)
    (hscale : ∀ a : Fin (n + 1), w a = (c : S) * ψ (v a)) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ projMorphOfCoords k n v hv =
      projMorphOfCoords k n w hw := by
  change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      Proj.fromOfGlobalSections (botHomIdeal k n).quotientGrading
        ((Scheme.ΓSpecIso (.of R)).inv.hom.comp (projHomOfCoords k n v).toRingHom) _ =
    Proj.fromOfGlobalSections (botHomIdeal k n).quotientGrading
      ((Scheme.ΓSpecIso (.of S)).inv.hom.comp (projHomOfCoords k n w).toRingHom) _
  rw [Proj.fromOfGlobalSections_naturality]
  let cΓ : Γ(Spec (.of S), ⊤)ˣ := Units.map (Scheme.ΓSpecIso (.of S)).inv.hom.toMonoidHom c
  have hres : ∀ m, ∀ x ∈ (botHomIdeal k n).quotientGrading m,
      ((Scheme.ΓSpecIso (.of S)).inv.hom.comp (projHomOfCoords k n w).toRingHom) x =
        (cΓ : Γ(Spec (.of S), ⊤)) ^ m *
          ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).appTop.hom.comp
            ((Scheme.ΓSpecIso (.of R)).inv.hom.comp (projHomOfCoords k n v).toRingHom)) x := by
    intro m x hx
    obtain ⟨P, hP, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    have hnat : (Spec.map (CommRingCat.ofHom ψ.toRingHom)).appTop
        ((Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.aeval v P)) =
        (Scheme.ΓSpecIso (.of S)).inv (ψ (MvPolynomial.aeval v P)) := by
      have h := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ.toRingHom)) (MvPolynomial.aeval v P)
      exact h.symm
    have hwP : (projHomOfCoords k n w).toRingHom
        (Ideal.Quotient.mk (botHomIdeal k n).toIdeal P) = MvPolynomial.aeval w P :=
      projHomOfCoords_mk k n w P
    have hvP : (projHomOfCoords k n v).toRingHom
        (Ideal.Quotient.mk (botHomIdeal k n).toIdeal P) = MvPolynomial.aeval v P :=
      projHomOfCoords_mk k n v P
    change (Scheme.ΓSpecIso (.of S)).inv ((projHomOfCoords k n w).toRingHom _) =
      ((Scheme.ΓSpecIso (.of S)).inv (c : S)) ^ m *
        (Spec.map (CommRingCat.ofHom ψ.toRingHom)).appTop
          ((Scheme.ΓSpecIso (.of R)).inv ((projHomOfCoords k n v).toRingHom _))
    rw [hwP, hvP, hnat, ← map_pow, ← map_mul]
    exact congrArg (Scheme.ΓSpecIso (.of S)).inv
      (aeval_homogeneous_scale k n ψ v w c hscale
        ((MvPolynomial.mem_homogeneousSubmodule m P).mp hP))
  exact (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
    (botHomIdeal k n).quotientGrading _ _ cΓ hres _).symm

/-- Generic identification of `Γ(Proj 𝒜, D₊(f))` with `Away 𝒜 f`. -/
noncomputable def projAwaySectionsIso {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) ≅ CommRingCat.of (Away 𝒜 f) :=
  let U := Proj.basicOpen 𝒜 f
  let e := Proj.basicOpenIsoSpec 𝒜 f hf hd
  (Proj 𝒜).presheaf.mapIso (eqToIso (U.ι.image_top_eq_opensRange.trans U.opensRange_ι)).op ≪≫
    U.ι.appIso ⊤ ≪≫ Scheme.Γ.mapIso e.symm.op ≪≫ Scheme.ΓSpecIso _

private lemma projAwayι_appLE_eq {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (hpre : (⊤ : (Spec (.of (Away 𝒜 f))).Opens) ≤
      (Proj.awayι 𝒜 f hf hd) ⁻¹ᵁ Proj.basicOpen 𝒜 f) :
    (Proj.awayι 𝒜 f hf hd).appLE (Proj.basicOpen 𝒜 f) ⊤ hpre ≫ (Scheme.ΓSpecIso _).hom =
      (projAwaySectionsIso 𝒜 hf hd).hom := by
  let U := Proj.basicOpen 𝒜 f
  let e := Proj.basicOpenIsoSpec 𝒜 f hf hd
  have hfac : e.inv ≫ U.ι = Proj.awayι 𝒜 f hf hd := Proj.basicOpenIsoSpec_inv_ι 𝒜 f hf hd
  have he_pre : (⊤ : (Spec (.of (Away 𝒜 f))).Opens) ≤ (e.inv ≫ U.ι) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, U.ι_preimage_self, Scheme.Hom.preimage_top]
  have happ_eq : ∀ {g₁ g₂ : Spec (.of (Away 𝒜 f)) ⟶ Proj 𝒜}, g₁ = g₂ →
      ∀ (h₁ : ⊤ ≤ g₁ ⁻¹ᵁ U) (h₂ : ⊤ ≤ g₂ ⁻¹ᵁ U), g₁.appLE U ⊤ h₁ = g₂.appLE U ⊤ h₂ := by
    rintro _ _ rfl _ _; rfl
  rw [← happ_eq hfac he_pre hpre]
  have hrhs : (projAwaySectionsIso 𝒜 hf hd).hom =
      (((Proj 𝒜).presheaf.map (eqToHom (U.ι.image_top_eq_opensRange.trans U.opensRange_ι)).op ≫
        (U.ι.appIso ⊤).hom) ≫ e.inv.appTop) ≫ (Scheme.ΓSpecIso _).hom := rfl
  rw [hrhs]
  congr 1
  rw [U.ι.appIso_hom',
    U.ι.map_appLE' (by rw [U.ι_preimage_self]) (U.ι.image_top_eq_opensRange.trans U.opensRange_ι)]
  have h1 : (e.inv ≫ U.ι).appLE U ⊤ he_pre =
      U.ι.appLE U ⊤ (by rw [U.ι_preimage_self]) ≫
        e.inv.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) :=
    (Scheme.Hom.appLE_comp_appLE e.inv U.ι U ⊤ ⊤ (by rw [U.ι_preimage_self])
      (by rw [Scheme.Hom.preimage_top])).symm
  have h2 : e.inv.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = e.inv.appTop := by
    change e.inv.appTop ≫ (Spec (.of (Away 𝒜 f))).presheaf.map (𝟙 (op ⊤)) = e.inv.appTop
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact h1.trans (congrArg _ h2)

/-- Canonical identification of `Γ(ℙⁿ_k, D₊(Zₐ))` with the homogeneous localization ring
`(k[Z₀, …, Zₙ] / ⊥)_{(Zₐ)}`. -/
noncomputable def projBasicOpenSectionsIso (k : Type u) [CommRing k] (n : ℕ) (a : Fin (n + 1)) :
    Γ(projectiveSpace k n, projectiveSpaceBasicOpen k n a) ≅
      CommRingCat.of (Away (botHomIdeal k n).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X a))) :=
  projAwaySectionsIso (botHomIdeal k n).quotientGrading
    ((botHomIdeal k n).mk_X_mem_quotientGrading a) one_pos

/-- The standard ratio section `Z_b / Z_a ∈ Γ(ℙⁿ_k, D₊(Zₐ))`. -/
noncomputable def projRatioSection (k : Type u) [CommRing k] (n : ℕ) (a b : Fin (n + 1)) :
    Γ(projectiveSpace k n, projectiveSpaceBasicOpen k n a) :=
  (projBasicOpenSectionsIso k n a).inv
    (Away.mk (botHomIdeal k n).quotientGrading
      ((botHomIdeal k n).mk_X_mem_quotientGrading a) 1
      (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X b))
      ((botHomIdeal k n).mk_X_mem_quotientGrading b))

lemma projMorphOfCoords_appLE_ratio (k : Type u) [CommRing k] (n : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (v : Fin (n + 1) → R)
    (hv : ∃ c : Fin (n + 1), IsUnit (v c)) (a b : Fin (n + 1)) (hu : IsUnit (v a))
    (hle : (⊤ : (Spec (.of R)).Opens) ≤
      projMorphOfCoords k n v hv ⁻¹ᵁ projectiveSpaceBasicOpen k n a) :
    (Scheme.ΓSpecIso (.of R)).hom
        ((projMorphOfCoords k n v hv).appLE (projectiveSpaceBasicOpen k n a) ⊤ hle
          (projRatioSection k n a b)) =
      v b * ↑(hu.unit⁻¹) := by
  let fX := Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X a)
  let U : (Proj (botHomIdeal k n).quotientGrading).Opens :=
    Proj.basicOpen (botHomIdeal k n).quotientGrading fX
  have hu' : IsUnit ((projHomOfCoords k n v).toRingHom fX) := by
    rw [projHomOfCoords_mk_X]; exact hu
  let ψ := Away.lift (botHomIdeal k n).quotientGrading (projHomOfCoords k n v).toRingHom hu'
  have haway_pre : (⊤ : (Spec (.of (Away (botHomIdeal k n).quotientGrading fX))).Opens) ≤
      (Proj.awayι (botHomIdeal k n).quotientGrading fX
        ((botHomIdeal k n).mk_X_mem_quotientGrading a) one_pos) ⁻¹ᵁ U := by
    rw [← Proj.basicOpenIsoSpec_inv_ι _ _ _ one_pos, Scheme.Hom.comp_preimage, U.ι_preimage_self,
      Scheme.Hom.preimage_top]
  have haway := projAwayι_appLE_eq (botHomIdeal k n).quotientGrading
    ((botHomIdeal k n).mk_X_mem_quotientGrading a) one_pos haway_pre
  have hcomp : (projMorphOfCoords k n v hv).appLE (projectiveSpaceBasicOpen k n a) ⊤ hle ≫
        (Scheme.ΓSpecIso (.of R)).hom =
      (projBasicOpenSectionsIso k n a).hom ≫ CommRingCat.ofHom ψ := by
    let g₁ : Spec (.of R) ⟶ Proj (botHomIdeal k n).quotientGrading :=
      projMorphOfCoords k n v hv
    have heq : g₁ = Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (botHomIdeal k n).quotientGrading fX
          ((botHomIdeal k n).mk_X_mem_quotientGrading a) one_pos :=
      projMorphOfCoords_eq_awayLift k n v hv a hu
    have happ_eq : ∀ {h₁ h₂ : Spec (.of R) ⟶ Proj (botHomIdeal k n).quotientGrading}, h₁ = h₂ →
        ∀ (p₁ : ⊤ ≤ h₁ ⁻¹ᵁ U) (p₂ : ⊤ ≤ h₂ ⁻¹ᵁ U), h₁.appLE U ⊤ p₁ = h₂.appLE U ⊤ p₂ := by
      rintro _ _ rfl _ _; rfl
    have hle' : (⊤ : (Spec (.of R)).Opens) ≤ g₁ ⁻¹ᵁ U := hle
    have hpre : (⊤ : (Spec (.of R)).Opens) ≤
        (Spec.map (CommRingCat.ofHom ψ) ≫
          Proj.awayι (botHomIdeal k n).quotientGrading fX
            ((botHomIdeal k n).mk_X_mem_quotientGrading a) one_pos) ⁻¹ᵁ U := by
      rw [← heq]; exact hle'
    change g₁.appLE U ⊤ hle' ≫ (Scheme.ΓSpecIso (.of R)).hom = _
    rw [happ_eq heq hle' hpre,
      ← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ψ))
        (Proj.awayι _ _ _ one_pos) U ⊤ ⊤ haway_pre le_top,
      Category.assoc]
    change (Proj.awayι _ _ _ one_pos).appLE U ⊤ _ ≫
      ((Spec.map (CommRingCat.ofHom ψ)).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) = _
    rw [Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ), ← Category.assoc, haway]
    rfl
  have hval := ConcreteCategory.congr_hom hcomp (projRatioSection k n a b)
  change (Scheme.ΓSpecIso (.of R)).hom ((projMorphOfCoords k n v hv).appLE
      (projectiveSpaceBasicOpen k n a) ⊤ hle (projRatioSection k n a b)) =
    ψ ((projBasicOpenSectionsIso k n a).hom ((projBasicOpenSectionsIso k n a).inv _)) at hval
  rw [hval]
  have hcancel : (projBasicOpenSectionsIso k n a).hom
      ((projBasicOpenSectionsIso k n a).inv
        (Away.mk (botHomIdeal k n).quotientGrading
          ((botHomIdeal k n).mk_X_mem_quotientGrading a) 1
          (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X b))
          ((botHomIdeal k n).mk_X_mem_quotientGrading b))) =
      Away.mk (botHomIdeal k n).quotientGrading
        ((botHomIdeal k n).mk_X_mem_quotientGrading a) 1
        (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X b))
        ((botHomIdeal k n).mk_X_mem_quotientGrading b) :=
    ConcreteCategory.congr_hom (projBasicOpenSectionsIso k n a).inv_hom_id _
  rw [hcancel]
  have hlift := Away.lift_mk (projHomOfCoords k n v).toRingHom hu'
    ((botHomIdeal k n).mk_X_mem_quotientGrading a) 1
    (Ideal.Quotient.mk (botHomIdeal k n).toIdeal (MvPolynomial.X b))
    ((botHomIdeal k n).mk_X_mem_quotientGrading b)
  have hunit_eq : (↑(hu'.unit⁻¹) : R) = ↑(hu.unit⁻¹) := by
    apply hu.mul_left_cancel
    change (hu.unit : R) * ↑(hu'.unit⁻¹) = (hu.unit : R) * ↑(hu.unit⁻¹)
    rw [Units.mul_inv]
    have h1 : (hu.unit : R) = (hu'.unit : R) := (projHomOfCoords_mk_X k n v a).symm
    rw [h1, Units.mul_inv]
  change ψ (Away.mk _ _ 1 _ _) = _
  rw [hlift, pow_one, projHomOfCoords_mk_X, hunit_eq]

/-! ### 3. Closed Immersion `𝔽_d ↪ ℙ¹_k ×_k ℙ²_k` and Projectivity -/

/-- Homogeneous coordinates of the ruling projection `𝔽_d → ℙ¹_k` on chart `i`. -/
noncomputable def hirzebruchP1Coords (k : Type u) [CommRing k] (i : Bool × Bool) :
    Fin 2 → MvPolynomial (Fin 2) k :=
  match i.1 with
  | false => ![1, MvPolynomial.X 0]
  | true => ![MvPolynomial.X 0, 1]

/-- Homogeneous coordinates of `𝔽_d → ℙ²_k` on chart `i`. -/
noncomputable def hirzebruchP2Coords (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool) :
    Fin 3 → MvPolynomial (Fin 2) k :=
  match i with
  | (false, false) => ![1, MvPolynomial.X 0 ^ d, MvPolynomial.X 1]
  | (false, true) => ![MvPolynomial.X 1, MvPolynomial.X 0 ^ d * MvPolynomial.X 1, 1]
  | (true, false) => ![MvPolynomial.X 0 ^ d, 1, MvPolynomial.X 1]
  | (true, true) => ![MvPolynomial.X 0 ^ d * MvPolynomial.X 1, MvPolynomial.X 1, 1]

lemma hirzebruchP1Coords_hasUnit (k : Type u) [CommRing k] (i : Bool × Bool) :
    ∃ a : Fin 2, IsUnit (hirzebruchP1Coords k i a) := by
  cases i with | mk b₁ b₂ =>
    cases b₁
    · exact ⟨0, by simp [hirzebruchP1Coords]⟩
    · exact ⟨1, by simp [hirzebruchP1Coords]⟩

lemma hirzebruchP2Coords_hasUnit (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool) :
    ∃ a : Fin 3, IsUnit (hirzebruchP2Coords k d i a) := by
  cases i with | mk b₁ b₂ =>
    cases b₁ <;> cases b₂
    · exact ⟨0, by simp [hirzebruchP2Coords]⟩
    · exact ⟨2, by simp [hirzebruchP2Coords]⟩
    · exact ⟨1, by simp [hirzebruchP2Coords]⟩
    · exact ⟨2, by simp [hirzebruchP2Coords]⟩

private lemma hirzebruch_spec_trans_comp (k : Type u) [CommRing k] (d : ℕ) (i j : Bool × Bool) :
    let A := hirzebruchAtlas k d
    Spec.map (CommRingCat.ofHom (A.trans i j).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (A.ring j) (A.Overlap j i))) =
      Spec.map (CommRingCat.ofHom (A.toOverlap i j).toRingHom) := by
  intro A
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ A.embOv_injective i j ?_))
  simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    A.embOv_trans, A.embOv_algebraMap, A.embOv_toOverlap]

lemma hirzebruch_proj_glue (k : Type u) [CommRing k] (d n : ℕ)
    (v : Bool × Bool → Fin (n + 1) → MvPolynomial (Fin 2) k)
    (hv : ∀ i, ∃ a, IsUnit (v i a))
    (w : Bool × Bool → ℤ × ℤ)
    (hw_cone : ∀ i j,
      hirzebruchOvCone d i j ((w j).1 - (w i).1, (w j).2 - (w i).2) ∧
        hirzebruchOvCone d i j ((w i).1 - (w j).1, (w i).2 - (w j).2))
    (hw_eq : ∀ i a,
      hirzebruchEmb k d i (v i a) =
        laurent2Monom k (w i).1 (w i).2 *
          hirzebruchEmb k d (false, false) (v (false, false) a))
    (i j : Bool × Bool) :
    let A := hirzebruchAtlas k d
    Spec.map (CommRingCat.ofHom (algebraMap (A.ring i) (A.Overlap i j))) ≫
        projMorphOfCoords k n (v i) (hv i) =
      Spec.map (CommRingCat.ofHom (A.trans i j).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (A.ring j) (A.Overlap j i))) ≫
          projMorphOfCoords k n (v j) (hv j) := by
  intro A
  rw [← Category.assoc, hirzebruch_spec_trans_comp k d i j]
  let m : ℤ := (w j).1 - (w i).1
  let r : ℤ := (w j).2 - (w i).2
  have hmem : ∀ a b : ℤ, hirzebruchOvCone d i j (a, b) →
      laurent2Monom k a b ∈ (A.embOv i j).range := fun a b hc ↦
    (mem_range_hirzebruchEmbOv_iff k d i j _).mpr fun p hp ↦ by
      rw [laurent2Monom, AddMonoidAlgebra.coeff_single] at hp
      exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hp)) ▸ hc
  obtain ⟨u, hu⟩ := hmem m r (hw_cone i j).1
  obtain ⟨u', hu'⟩ := hmem (-m) (-r) (by
    have hneg : (-m, -r) = ((w i).1 - (w j).1, (w i).2 - (w j).2) := by
      ext <;> dsimp only [m, r] <;> ring
    rw [hneg]; exact (hw_cone i j).2)
  have huu' : u * u' = 1 := A.embOv_injective i j (by
    rw [map_mul, map_one]
    change (A.embOv i j).toRingHom u * (A.embOv i j).toRingHom u' = 1
    rw [hu, hu']
    change (laurent2Monom k m r : Laurent2 k) * laurent2Monom k (-m) (-r) = 1
    rw [laurent2Monom_mul]; simp [laurent2Monom_zero])
  let c : (A.Overlap i j)ˣ := ⟨u, u', huu', mul_comm u u' ▸ huu'⟩
  let vi : Fin (n + 1) → A.ring i := v i
  let vj : Fin (n + 1) → A.ring j := v j
  have hscale : ∀ a : Fin (n + 1),
      A.toOverlap i j (vj a) =
        (c : A.Overlap i j) * IsScalarTower.toAlgHom k (A.ring i) (A.Overlap i j) (vi a) := by
    intro a
    apply A.embOv_injective i j
    rw [A.embOv_toOverlap, map_mul]
    change A.emb j (vj a) = (A.embOv i j).toRingHom u * A.embOv i j (algebraMap (A.ring i) _ (vi a))
    rw [A.embOv_algebraMap, hu]
    change hirzebruchEmb k d j (v j a) = laurent2Monom k m r * hirzebruchEmb k d i (v i a)
    rw [hw_eq j a, hw_eq i a, ← mul_assoc, laurent2Monom_mul]
    congr 1; congr 1 <;> dsimp only [m, r] <;> ring
  have hunit_j : ∃ a, IsUnit (A.toOverlap i j (vj a)) := by
    obtain ⟨a, ha⟩ := hv j
    exact ⟨a, ha.map (A.toOverlap i j)⟩
  have h1 := comp_projMorphOfCoords_eq_of_rescaling k n
    (IsScalarTower.toAlgHom k (A.ring i) (A.Overlap i j)) vi (hv i)
    (fun a ↦ A.toOverlap i j (vj a)) hunit_j c hscale
  have h2 := comp_projMorphOfCoords_eq_of_rescaling k n (A.toOverlap i j) vj (hv j)
    (fun a ↦ A.toOverlap i j (vj a)) hunit_j 1 (fun a ↦ by simp)
  exact h1.trans h2.symm

/-- The ruling projection `𝔽_d ⟶ ℙ¹_k`. -/
noncomputable def hirzebruchToP1 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchSurface k d ⟶ projectiveSpace k 1 :=
  (hirzebruchAtlas k d).desc
    (fun i ↦ projMorphOfCoords k 1 (hirzebruchP1Coords k i) (hirzebruchP1Coords_hasUnit k i))
    (hirzebruch_proj_glue k d 1 (hirzebruchP1Coords k) (hirzebruchP1Coords_hasUnit k)
      (fun i ↦ if i.1 = false then (0, 0) else (-1, 0))
      (fun i j ↦ by
        cases i with | mk a₁ a₂ => cases j with | mk b₁ b₂ =>
          cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
            simp [hirzebruchOvCone, hirzebruchCone])
      (fun i a ↦ by
        cases i with | mk a₁ a₂ =>
          cases a₁ <;> cases a₂ <;> fin_cases a <;>
            simp [hirzebruchP1Coords, laurent2Monom_mul, laurent2Monom_zero]))

/-- The second projective factor `𝔽_d ⟶ ℙ²_k`. -/
noncomputable def hirzebruchToP2 (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchSurface k d ⟶ projectiveSpace k 2 :=
  (hirzebruchAtlas k d).desc
    (fun i ↦ projMorphOfCoords k 2 (hirzebruchP2Coords k d i) (hirzebruchP2Coords_hasUnit k d i))
    (hirzebruch_proj_glue k d 2 (hirzebruchP2Coords k d) (hirzebruchP2Coords_hasUnit k d)
      (fun i ↦ match i with
        | (false, false) => (0, 0)
        | (false, true) => (0, -1)
        | (true, false) => (-(d : ℤ), 0)
        | (true, true) => (0, -1))
      (fun i j ↦ by
        cases i with | mk a₁ a₂ => cases j with | mk b₁ b₂ =>
          cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
            simp [hirzebruchOvCone, hirzebruchCone])
      (fun i a ↦ by
        cases i with | mk a₁ a₂ =>
          cases a₁ <;> cases a₂ <;> fin_cases a <;>
            simp [hirzebruchP2Coords, laurent2Monom_pow, laurent2Monom_mul, laurent2Monom_zero]))

@[reassoc]
lemma chartι_comp_hirzebruchToP1 (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool) :
    (hirzebruchAtlas k d).chartι i ≫ hirzebruchToP1 k d =
      projMorphOfCoords k 1 (hirzebruchP1Coords k i) (hirzebruchP1Coords_hasUnit k i) :=
  (hirzebruchAtlas k d).chartι_desc _ _ i

@[reassoc]
lemma chartι_comp_hirzebruchToP2 (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool) :
    (hirzebruchAtlas k d).chartι i ≫ hirzebruchToP2 k d =
      projMorphOfCoords k 2 (hirzebruchP2Coords k d i) (hirzebruchP2Coords_hasUnit k d i) :=
  (hirzebruchAtlas k d).chartι_desc _ _ i

lemma hirzebruchToP1_over (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchToP1 k d ≫ (projectiveSpace k 1 ↘ Spec (.of k)) =
      hirzebruchSurface k d ↘ Spec (.of k) :=
  (hirzebruchAtlas k d).hom_ext fun i ↦ by
    rw [← Category.assoc, chartι_comp_hirzebruchToP1]
    exact (projMorphOfCoords_over k 1 (hirzebruchP1Coords k i) _).trans
      ((hirzebruchAtlas k d).chartι_toSpec i).symm

lemma hirzebruchToP2_over (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchToP2 k d ≫ (projectiveSpace k 2 ↘ Spec (.of k)) =
      hirzebruchSurface k d ↘ Spec (.of k) :=
  (hirzebruchAtlas k d).hom_ext fun i ↦ by
    rw [← Category.assoc, chartι_comp_hirzebruchToP2]
    exact (projMorphOfCoords_over k 2 (hirzebruchP2Coords k d i) _).trans
      ((hirzebruchAtlas k d).chartι_toSpec i).symm

/-- The uniform closed immersion `𝔽_d ↪ ℙ¹_k ×_k ℙ²_k` valid for every `d : ℕ`. -/
noncomputable def hirzebruchEmbedding (k : Type u) [CommRing k] (d : ℕ) :
    hirzebruchSurface k d ⟶
      pullback (projectiveSpace k 1 ↘ Spec (.of k)) (projectiveSpace k 2 ↘ Spec (.of k)) :=
  pullback.lift (hirzebruchToP1 k d) (hirzebruchToP2 k d)
    ((hirzebruchToP1_over k d).trans (hirzebruchToP2_over k d).symm)

instance instIsOverHirzebruchEmbedding (k : Type u) [CommRing k] (d : ℕ) :
    (hirzebruchEmbedding k d).IsOver (Spec (.of k)) where
  comp_over := by
    change hirzebruchEmbedding k d ≫
      (pullback.snd (projectiveSpace k 1 ↘ Spec (.of k)) (projectiveSpace k 2 ↘ Spec (.of k)) ≫
        (projectiveSpace k 2 ↘ Spec (.of k))) = _
    rw [← Category.assoc, hirzebruchEmbedding, pullback.lift_snd, hirzebruchToP2_over]

private lemma isClosedImmersion_morphismRestrict_of_surjective
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V)
    {R : Type u} [CommRing R] (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
    (hrange : j.opensRange = f ⁻¹ᵁ V)
    (hle : (⊤ : (Spec (.of R)).Opens) ≤ (j ≫ f) ⁻¹ᵁ V)
    (hsurj : Function.Surjective
      ((j ≫ f).appLE V ⊤ hle ≫ (Scheme.ΓSpecIso (.of R)).hom)) :
    IsClosedImmersion (f ∣_ V) := by
  have hrange' : Set.range j.base = Set.range (f ⁻¹ᵁ V).ι.base := by
    simpa [Scheme.Hom.opensRange, Scheme.Opens.opensRange_ι] using congrArg SetLike.coe hrange
  let e : Spec (.of R) ≅ ((f ⁻¹ᵁ V : X.Opens) : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq j (f ⁻¹ᵁ V).ι hrange'
  let g : Spec (.of R) ⟶ (V : Scheme.{u}) := e.hom ≫ (f ∣_ V)
  have hgι : g ≫ V.ι = j ≫ f := by
    simp only [g, Category.assoc, morphismRestrict_ι, e, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
  have hcomp :
      V.ι.appLE V ⊤ (by rw [V.ι_preimage_self]) ≫ g.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom =
      (j ≫ f).appLE V ⊤ hle ≫ (Scheme.ΓSpecIso (.of R)).hom := by
    rw [← Category.assoc]
    congr 1
    have h1 := Scheme.Hom.appLE_comp_appLE g V.ι V ⊤ ⊤ (by rw [V.ι_preimage_self]) le_top
    change V.ι.appLE V ⊤ _ ≫ g.appLE ⊤ ⊤ le_top = _
    rw [h1]
    have happ_eq : ∀ {h₁ h₂ : Spec (.of R) ⟶ Y}, h₁ = h₂ →
        ∀ (p₁ : ⊤ ≤ h₁ ⁻¹ᵁ V) (p₂ : ⊤ ≤ h₂ ⁻¹ᵁ V), h₁.appLE V ⊤ p₁ = h₂.appLE V ⊤ p₂ := by
      rintro _ _ rfl _ _; rfl
    exact happ_eq hgι _ _
  have hsurj_comp :
      Function.Surjective (V.ι.appLE V ⊤ (by rw [V.ι_preimage_self]) ≫ g.appTop) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj ((Scheme.ΓSpecIso (.of R)).hom y)
    rw [← hcomp] at hx
    exact ⟨x, (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1 hx⟩
  have hsurj_g : Function.Surjective g.appTop :=
    Function.Surjective.of_comp (g := (V.ι.appLE V ⊤ (by rw [V.ι_preimage_self]))) hsurj_comp
  have : IsAffine (V : Scheme.{u}) := hV
  have : IsClosedImmersion g := IsClosedImmersion.of_surjective_of_isAffine g hsurj_g
  have hfv : f ∣_ V = e.inv ≫ g := by simp [g]
  rw [hfv]
  infer_instance

private lemma hirzebruchChart_preimage_chartOpen (k : Type u) [CommRing k] (d : ℕ)
    (i i₀ : Bool × Bool) :
    (hirzebruchAtlas k d).chartι i ⁻¹ᵁ (hirzebruchAtlas k d).chartOpen i₀ =
      PrimeSpectrum.basicOpen ((hirzebruchAtlas k d).ovElem i i₀) := by
  let A := hirzebruchAtlas k d
  set U : (Spec (.of (A.ring i))).Opens := PrimeSpectrum.basicOpen (A.ovElem i i₀)
  have hov : A.chartι i ''ᵁ U = A.chartOpen i ⊓ A.chartOpen i₀ := by
    have h := A.opensRange_overlap i i₀
    rw [Scheme.Hom.opensRange_comp,
      Scheme.Hom.opensRange_localizationAway (R := .of (A.ring i)) (A.ovElem i i₀)] at h
    exact h
  ext x
  have hiff : (A.chartι i).base x ∈ A.chartOpen i ⊓ A.chartOpen i₀ ↔
      (A.chartι i).base x ∈ A.chartι i ''ᵁ U := by rw [hov]
  rw [Opens.mem_inf, (A.chartι i).apply_mem_image_iff] at hiff
  exact ⟨fun hx ↦ hiff.mp ⟨⟨x, rfl⟩, hx⟩, fun hx ↦ (hiff.mpr hx).2⟩

private noncomputable def hirzebruchChartι (k : Type u) [CommRing k] (d : ℕ)
    (i : Bool × Bool) : Spec (.of (MvPolynomial (Fin 2) k)) ⟶ hirzebruchSurface k d :=
  (hirzebruchAtlas k d).chartι i

private instance (k : Type u) [CommRing k] (d : ℕ) (i : Bool × Bool) :
    IsOpenImmersion (hirzebruchChartι k d i) :=
  inferInstanceAs (IsOpenImmersion ((hirzebruchAtlas k d).chartι i))

private lemma hirzebruchChartι_comp_hirzebruchToP1 (k : Type u) [CommRing k] (d : ℕ)
    (i : Bool × Bool) :
    hirzebruchChartι k d i ≫ hirzebruchToP1 k d =
      projMorphOfCoords k 1 (hirzebruchP1Coords k i) (hirzebruchP1Coords_hasUnit k i) :=
  chartι_comp_hirzebruchToP1 k d i

private lemma hirzebruchChartι_comp_hirzebruchToP2 (k : Type u) [CommRing k] (d : ℕ)
    (i : Bool × Bool) :
    hirzebruchChartι k d i ≫ hirzebruchToP2 k d =
      projMorphOfCoords k 2 (hirzebruchP2Coords k d i) (hirzebruchP2Coords_hasUnit k d i) :=
  chartι_comp_hirzebruchToP2 k d i

private noncomputable def hirzebruchLocι (k : Type u) [CommRing k] (d : ℕ)
    (i₀ : Bool × Bool) (g : MvPolynomial (Fin 2) k) :
    Spec (.of (Localization.Away g)) ⟶ hirzebruchSurface k d :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away g))) ≫
    hirzebruchChartι k d i₀

private instance (k : Type u) [CommRing k] (d : ℕ) (i₀ : Bool × Bool)
    (g : MvPolynomial (Fin 2) k) : IsOpenImmersion (hirzebruchLocι k d i₀ g) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away g)))) :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization g
  unfold hirzebruchLocι
  infer_instance

private lemma opens_eq_image_of_chart_bound (k : Type u) [CommRing k] (d : ℕ)
    (W : (hirzebruchSurface k d).Opens) (i₀ : Bool × Bool) (g : MvPolynomial (Fin 2) k)
    (h0 : hirzebruchChartι k d i₀ ⁻¹ᵁ W = PrimeSpectrum.basicOpen g)
    (hsub : ∀ i : Bool × Bool,
      hirzebruchChartι k d i ⁻¹ᵁ W ≤
        PrimeSpectrum.basicOpen (((if i.1 = i₀.1 then 1 else MvPolynomial.X 0) *
          (if i.2 = i₀.2 then 1 else MvPolynomial.X 1) : MvPolynomial (Fin 2) k))) :
    (hirzebruchLocι k d i₀ g).opensRange = W := by
  let A := hirzebruchAtlas k d
  have hle : W ≤ (hirzebruchChartι k d i₀).opensRange := by
    intro x hx
    have hcov : x ∈ (⨆ i, A.chartOpen i : A.scheme.Opens) := by
      rw [A.iSup_chartOpen]; trivial
    obtain ⟨i, y, rfl⟩ := Opens.mem_iSup.mp hcov
    have hy' : y ∈ PrimeSpectrum.basicOpen (A.ovElem i i₀) := hsub i hx
    rw [← hirzebruchChart_preimage_chartOpen k d i i₀] at hy'
    exact hy'
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away g)))) :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization g
  unfold hirzebruchLocι
  rw [Scheme.Hom.opensRange_comp,
    Scheme.Hom.opensRange_localizationAway (R := .of (MvPolynomial (Fin 2) k)) g,
    ← h0, Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact inf_eq_right.mpr hle

private lemma basicOpen_hirzebruch_le_ovElem (k : Type u) [CommRing k] (d : ℕ)
    (a : Fin 2) (b : Fin 3) (i₀ i : Bool × Bool)
    (hmatch : (a = 0 ∧ b = 0 ∧ i₀ = (false, false)) ∨
      (a = 0 ∧ b = 1 ∧ i₀ = (false, false)) ∨
      (a = 0 ∧ b = 2 ∧ i₀ = (false, true)) ∨
      (a = 1 ∧ b = 0 ∧ i₀ = (true, false)) ∨
      (a = 1 ∧ b = 1 ∧ i₀ = (true, false)) ∨
      (a = 1 ∧ b = 2 ∧ i₀ = (true, true))) :
    PrimeSpectrum.basicOpen (hirzebruchP1Coords k i a) ⊓
        PrimeSpectrum.basicOpen (hirzebruchP2Coords k d i b) ≤
      PrimeSpectrum.basicOpen (((if i.1 = i₀.1 then 1 else MvPolynomial.X 0) *
        (if i.2 = i₀.2 then 1 else MvPolynomial.X 1) : MvPolynomial (Fin 2) k)) := by
  rcases hmatch with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · cases i with | mk c₁ c₂ =>
      cases c₁ <;> cases c₂ <;>
        simp only [hirzebruchP1Coords, hirzebruchP2Coords, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, one_mul, mul_one,
          PrimeSpectrum.basicOpen_one, PrimeSpectrum.basicOpen_mul, top_inf_eq, inf_top_eq]
      all_goals first
        | exact le_top
        | exact le_rfl
        | exact inf_le_left
        | exact inf_le_right
        | exact le_inf inf_le_left (inf_le_right.trans inf_le_right)

private lemma hirzebruchEmbedding_preimage_chart (k : Type u) [CommRing k] (d : ℕ)
    (a : Fin 2) (b : Fin 3) :
    let p₁ := projectiveSpace k 1 ↘ Spec (.of k)
    let p₂ := projectiveSpace k 2 ↘ Spec (.of k)
    let V : (pullback p₁ p₂).Opens :=
      pullback.fst p₁ p₂ ⁻¹ᵁ projectiveSpaceBasicOpen k 1 a ⊓
        pullback.snd p₁ p₂ ⁻¹ᵁ projectiveSpaceBasicOpen k 2 b
    ∃ (i₀ : Bool × Bool) (g : MvPolynomial (Fin 2) k),
      (hirzebruchLocι k d i₀ g).opensRange = hirzebruchEmbedding k d ⁻¹ᵁ V ∧
      IsUnit (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away g)
        (hirzebruchP1Coords k i₀ a)) ∧
      IsUnit (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away g)
        (hirzebruchP2Coords k d i₀ b)) ∧
      ((a = 0 ∧ b = 0 ∧ i₀ = (false, false) ∧ g = 1) ∨
       (a = 0 ∧ b = 1 ∧ i₀ = (false, false) ∧ g = MvPolynomial.X 0 ^ d) ∨
       (a = 0 ∧ b = 2 ∧ i₀ = (false, true) ∧ g = 1) ∨
       (a = 1 ∧ b = 0 ∧ i₀ = (true, false) ∧ g = MvPolynomial.X 0 ^ d) ∨
       (a = 1 ∧ b = 1 ∧ i₀ = (true, false) ∧ g = 1) ∨
       (a = 1 ∧ b = 2 ∧ i₀ = (true, true) ∧ g = 1)) := by
  intro p₁ p₂ V
  have hpre_i (i : Bool × Bool) :
      hirzebruchChartι k d i ⁻¹ᵁ (hirzebruchEmbedding k d ⁻¹ᵁ V) =
        PrimeSpectrum.basicOpen (hirzebruchP1Coords k i a) ⊓
          PrimeSpectrum.basicOpen (hirzebruchP2Coords k d i b) := by
    rw [← Scheme.Hom.comp_preimage]
    dsimp only [V]
    rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
      Category.assoc, Category.assoc, hirzebruchEmbedding, pullback.lift_fst, pullback.lift_snd,
      hirzebruchChartι_comp_hirzebruchToP1, hirzebruchChartι_comp_hirzebruchToP2,
      projMorphOfCoords_preimage_basicOpen, projMorphOfCoords_preimage_basicOpen]; rfl
  have hopen_eq (i₀ : Bool × Bool) (g : MvPolynomial (Fin 2) k)
      (h0 : PrimeSpectrum.basicOpen (hirzebruchP1Coords k i₀ a) ⊓
          PrimeSpectrum.basicOpen (hirzebruchP2Coords k d i₀ b) = PrimeSpectrum.basicOpen g)
      (hsub : ∀ i : Bool × Bool,
        PrimeSpectrum.basicOpen (hirzebruchP1Coords k i a) ⊓
            PrimeSpectrum.basicOpen (hirzebruchP2Coords k d i b) ≤
          PrimeSpectrum.basicOpen (((if i.1 = i₀.1 then 1 else MvPolynomial.X 0) *
            (if i.2 = i₀.2 then 1 else MvPolynomial.X 1) : MvPolynomial (Fin 2) k))) :
      (hirzebruchLocι k d i₀ g).opensRange = hirzebruchEmbedding k d ⁻¹ᵁ V :=
    opens_eq_image_of_chart_bound k d (hirzebruchEmbedding k d ⁻¹ᵁ V) i₀ g
      ((hpre_i i₀).trans h0) (fun i ↦ (hpre_i i).le.trans (hsub i))
  fin_cases a <;> fin_cases b
  · refine ⟨(false, false), 1, hopen_eq _ 1 (by simp [hirzebruchP1Coords, hirzebruchP2Coords])
      (basicOpen_hirzebruch_le_ovElem k d 0 0 _ · (by simp)),
      by simp [hirzebruchP1Coords], by simp [hirzebruchP2Coords], by simp⟩
  · refine ⟨(false, false), MvPolynomial.X 0 ^ d,
      hopen_eq _ _ (by simp [hirzebruchP1Coords, hirzebruchP2Coords])
        (basicOpen_hirzebruch_le_ovElem k d 0 1 _ · (by simp)), by simp [hirzebruchP1Coords],
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away _) (MvPolynomial.X 0 ^ d),
      by simp⟩
  · refine ⟨(false, true), 1, hopen_eq _ 1 (by simp [hirzebruchP1Coords, hirzebruchP2Coords])
      (basicOpen_hirzebruch_le_ovElem k d 0 2 _ · (by simp)),
      by simp [hirzebruchP1Coords], by simp [hirzebruchP2Coords], by simp⟩
  · refine ⟨(true, false), MvPolynomial.X 0 ^ d,
      hopen_eq _ _ (by simp [hirzebruchP1Coords, hirzebruchP2Coords])
        (basicOpen_hirzebruch_le_ovElem k d 1 0 _ · (by simp)), by simp [hirzebruchP1Coords],
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away _) (MvPolynomial.X 0 ^ d),
      by simp⟩
  · refine ⟨(true, false), 1, hopen_eq _ 1 (by simp [hirzebruchP1Coords, hirzebruchP2Coords])
      (basicOpen_hirzebruch_le_ovElem k d 1 1 _ · (by simp)),
      by simp [hirzebruchP1Coords], by simp [hirzebruchP2Coords], by simp⟩
  · refine ⟨(true, true), 1, hopen_eq _ 1 (by simp [hirzebruchP1Coords, hirzebruchP2Coords])
      (basicOpen_hirzebruch_le_ovElem k d 1 2 _ · (by simp)),
      by simp [hirzebruchP1Coords], by simp [hirzebruchP2Coords], by simp⟩

/-- **The morphism `hirzebruchEmbedding k d : 𝔽_d ⟶ ℙ¹_k ×_k ℙ²_k` is a closed immersion** for
every `d : ℕ` and every commutative ring `k`. -/
instance instIsClosedImmersionHirzebruchEmbedding (k : Type u) [CommRing k] (d : ℕ) :
    IsClosedImmersion (hirzebruchEmbedding k d) := by
  let p₁ := projectiveSpace k 1 ↘ Spec (.of k)
  let p₂ := projectiveSpace k 2 ↘ Spec (.of k)
  let P := pullback p₁ p₂
  let fst := pullback.fst p₁ p₂
  let snd := pullback.snd p₁ p₂
  let V : Fin 2 × Fin 3 → P.Opens := fun ab ↦
    fst ⁻¹ᵁ projectiveSpaceBasicOpen k 1 ab.1 ⊓ snd ⁻¹ᵁ projectiveSpaceBasicOpen k 2 ab.2
  have hcov : ⨆ ab : Fin 2 × Fin 3, V ab = ⊤ := by
    ext x
    simp only [Opens.mem_iSup, Opens.mem_top, iff_true, V, Opens.mem_inf,
      TopologicalSpace.Opens.mem_map, SetLike.mem_coe]
    have h1 : fst.base x ∈ ⨆ a : Fin 2, projectiveSpaceBasicOpen k 1 a :=
      (iSup_projectiveSpaceBasicOpen k 1).symm ▸ Opens.mem_top _
    have h2 : snd.base x ∈ ⨆ b : Fin 3, projectiveSpaceBasicOpen k 2 b :=
      (iSup_projectiveSpaceBasicOpen k 2).symm ▸ Opens.mem_top _
    rw [Opens.mem_iSup] at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨(a, b), ha, hb⟩
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) V hcov]
  rintro ⟨a, b⟩
  have hV_aff : IsAffineOpen (V (a, b)) := by
    have : IsAffine (⊤ : (Spec (.of k)).Opens) := isAffineOpen_top _
    have : IsAffine (projectiveSpaceBasicOpen k 1 a) := isAffineOpen_projectiveSpaceBasicOpen k 1 a
    have : IsAffine (projectiveSpaceBasicOpen k 2 b) := isAffineOpen_projectiveSpaceBasicOpen k 2 b
    exact IsAffine.of_isIso
      (Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback p₁ p₂) (US := ⊤)
        (UT := projectiveSpaceBasicOpen k 2 b) (UX := projectiveSpaceBasicOpen k 1 a)
        le_top le_top rfl).isoPullback.hom
  obtain ⟨i₀, g, hrange, hu1, hu2, hcase⟩ := hirzebruchEmbedding_preimage_chart k d a b
  let R := Localization.Away g
  let locMap : MvPolynomial (Fin 2) k →ₐ[k] R :=
    IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) R
  let j : Spec (.of R) ⟶ hirzebruchSurface k d := hirzebruchLocι k d i₀ g
  have hle : (⊤ : (Spec (.of R)).Opens) ≤ (j ≫ hirzebruchEmbedding k d) ⁻¹ᵁ V (a, b) := by
    rw [Scheme.Hom.comp_preimage, ← hrange]
    exact fun x _ ↦ ⟨x, rfl⟩
  refine isClosedImmersion_morphismRestrict_of_surjective (hirzebruchEmbedding k d)
    (V (a, b)) hV_aff j hrange hle ?_
  let φ : Γ(P, V (a, b)) →+* R :=
    ((j ≫ hirzebruchEmbedding k d).appLE (V (a, b)) ⊤ hle ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
  change Function.Surjective φ
  -- Scalars `k` lie in `φ.range`.
  have hC : ∀ c : k, algebraMap k R c ∈ φ.range := fun c ↦ by
    refine ⟨(P ↘ Spec (.of k)).appLE ⊤ (V (a, b)) le_top ((Scheme.ΓSpecIso (.of k)).inv c), ?_⟩
    change ((P ↘ Spec (.of k)).appLE ⊤ (V (a, b)) le_top ≫
      (j ≫ hirzebruchEmbedding k d).appLE (V (a, b)) ⊤ hle ≫
      (Scheme.ΓSpecIso (.of R)).hom) ((Scheme.ΓSpecIso (.of k)).inv c) = _
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE (j ≫ hirzebruchEmbedding k d)
      (P ↘ Spec (.of k)) ⊤ (V (a, b)) ⊤ le_top hle]
    have hover : (j ≫ hirzebruchEmbedding k d) ≫ (P ↘ Spec (.of k)) =
        Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
      rw [Category.assoc, comp_over (hirzebruchEmbedding k d) (Spec (.of k))]
      dsimp only [j, hirzebruchLocι]
      rw [Category.assoc]
      have hct : hirzebruchChartι k d i₀ ≫ (hirzebruchSurface k d ↘ Spec (.of k)) =
          Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))) :=
        (hirzebruchAtlas k d).chartι_toSpec i₀
      rw [hct, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have happ_eq : ∀ {h₁ h₂ : Spec (.of R) ⟶ Spec (.of k)}, h₁ = h₂ →
        h₁.appLE ⊤ ⊤ le_top = h₂.appTop := by
      rintro _ _ rfl; rfl
    rw [happ_eq hover, Scheme.ΓSpecIso_naturality]
    change algebraMap k R ((Scheme.ΓSpecIso (.of k)).hom ((Scheme.ΓSpecIso (.of k)).inv c)) = _
    rw [show (Scheme.ΓSpecIso (.of k)).hom ((Scheme.ΓSpecIso (.of k)).inv c) = c from
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).inv_hom_id c]
  -- Ratios `Z_{a'} / Z_a` from `ℙ¹` and `W_{b'} / W_b` from `ℙ²` lie in `φ.range`.
  have hP1 : ∀ a' : Fin 2, locMap (hirzebruchP1Coords k i₀ a') * ↑(hu1.unit⁻¹) ∈ φ.range := by
    intro a'
    refine ⟨fst.appLE (projectiveSpaceBasicOpen k 1 a) (V (a, b)) inf_le_left
      (projRatioSection k 1 a a'), ?_⟩
    change (fst.appLE (projectiveSpaceBasicOpen k 1 a) (V (a, b)) inf_le_left ≫
      (j ≫ hirzebruchEmbedding k d).appLE (V (a, b)) ⊤ hle ≫
      (Scheme.ΓSpecIso (.of R)).hom) (projRatioSection k 1 a a') = _
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE (j ≫ hirzebruchEmbedding k d) fst
      (projectiveSpaceBasicOpen k 1 a) (V (a, b)) ⊤ inf_le_left hle]
    have hfac : (j ≫ hirzebruchEmbedding k d) ≫ fst =
        projMorphOfCoords k 1 (fun r ↦ locMap (hirzebruchP1Coords k i₀ r)) ⟨a, hu1⟩ := by
      rw [Category.assoc, hirzebruchEmbedding, pullback.lift_fst]
      change (Spec.map (CommRingCat.ofHom locMap.toRingHom) ≫
        hirzebruchChartι k d i₀) ≫ hirzebruchToP1 k d = _
      rw [Category.assoc, hirzebruchChartι_comp_hirzebruchToP1]
      exact comp_projMorphOfCoords_eq_of_rescaling k 1 locMap (hirzebruchP1Coords k i₀) _ _ _ 1
        (fun _ ↦ by simp)
    have happ_eq : ∀ {h₁ h₂ : Spec (.of R) ⟶ projectiveSpace k 1}, h₁ = h₂ →
        ∀ (p₁ : ⊤ ≤ h₁ ⁻¹ᵁ projectiveSpaceBasicOpen k 1 a)
          (p₂ : ⊤ ≤ h₂ ⁻¹ᵁ projectiveSpaceBasicOpen k 1 a),
          h₁.appLE _ ⊤ p₁ = h₂.appLE _ ⊤ p₂ := by
      rintro _ _ rfl _ _; rfl
    have hle1 : (⊤ : (Spec (.of R)).Opens) ≤
        projMorphOfCoords k 1 (fun r ↦ locMap (hirzebruchP1Coords k i₀ r)) ⟨a, hu1⟩ ⁻¹ᵁ
          projectiveSpaceBasicOpen k 1 a := by
      rw [← hfac]; exact hle.trans (Scheme.Hom.preimage_mono _ inf_le_left)
    rw [happ_eq hfac _ hle1]
    exact projMorphOfCoords_appLE_ratio k 1 (fun r ↦ locMap (hirzebruchP1Coords k i₀ r))
      ⟨a, hu1⟩ a a' hu1 hle1
  have hP2 : ∀ b' : Fin 3, locMap (hirzebruchP2Coords k d i₀ b') * ↑(hu2.unit⁻¹) ∈ φ.range := by
    intro b'
    refine ⟨snd.appLE (projectiveSpaceBasicOpen k 2 b) (V (a, b)) inf_le_right
      (projRatioSection k 2 b b'), ?_⟩
    change (snd.appLE (projectiveSpaceBasicOpen k 2 b) (V (a, b)) inf_le_right ≫
      (j ≫ hirzebruchEmbedding k d).appLE (V (a, b)) ⊤ hle ≫
      (Scheme.ΓSpecIso (.of R)).hom) (projRatioSection k 2 b b') = _
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE (j ≫ hirzebruchEmbedding k d) snd
      (projectiveSpaceBasicOpen k 2 b) (V (a, b)) ⊤ inf_le_right hle]
    have hfac : (j ≫ hirzebruchEmbedding k d) ≫ snd =
        projMorphOfCoords k 2 (fun r ↦ locMap (hirzebruchP2Coords k d i₀ r)) ⟨b, hu2⟩ := by
      rw [Category.assoc, hirzebruchEmbedding, pullback.lift_snd]
      change (Spec.map (CommRingCat.ofHom locMap.toRingHom) ≫
        hirzebruchChartι k d i₀) ≫ hirzebruchToP2 k d = _
      rw [Category.assoc, hirzebruchChartι_comp_hirzebruchToP2]
      exact comp_projMorphOfCoords_eq_of_rescaling k 2 locMap (hirzebruchP2Coords k d i₀) _ _ _ 1
        (fun _ ↦ by simp)
    have happ_eq : ∀ {h₁ h₂ : Spec (.of R) ⟶ projectiveSpace k 2}, h₁ = h₂ →
        ∀ (p₁ : ⊤ ≤ h₁ ⁻¹ᵁ projectiveSpaceBasicOpen k 2 b)
          (p₂ : ⊤ ≤ h₂ ⁻¹ᵁ projectiveSpaceBasicOpen k 2 b),
          h₁.appLE _ ⊤ p₁ = h₂.appLE _ ⊤ p₂ := by
      rintro _ _ rfl _ _; rfl
    have hle2 : (⊤ : (Spec (.of R)).Opens) ≤
        projMorphOfCoords k 2 (fun r ↦ locMap (hirzebruchP2Coords k d i₀ r)) ⟨b, hu2⟩ ⁻¹ᵁ
          projectiveSpaceBasicOpen k 2 b := by
      rw [← hfac]; exact hle.trans (Scheme.Hom.preimage_mono _ inf_le_right)
    rw [happ_eq hfac _ hle2]
    exact projMorphOfCoords_appLE_ratio k 2 (fun r ↦ locMap (hirzebruchP2Coords k d i₀ r))
      ⟨b, hu2⟩ b b' hu2 hle2
  -- Surjectivity onto `Localization.Away g` reduces to hitting `X 0`, `X 1`, and `g⁻¹`.
  have hgen : locMap (MvPolynomial.X 0) ∈ φ.range → locMap (MvPolynomial.X 1) ∈ φ.range →
      (∃ u : R, u * locMap g = 1 ∧ u ∈ φ.range) → Function.Surjective φ := by
    intro hx0 hx1 ⟨u, hu_inv, hu_mem⟩
    have hpoly : ∀ P : MvPolynomial (Fin 2) k, locMap P ∈ φ.range := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C c => simpa [locMap] using hC c
      | add p q hp hq => rw [map_add]; exact φ.range.add_mem hp hq
      | mul_X p r hp =>
        rw [map_mul]
        fin_cases r
        · exact φ.range.mul_mem hp hx0
        · exact φ.range.mul_mem hp hx1
    intro z
    obtain ⟨⟨P, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers g) z
    obtain ⟨m, hm⟩ := s.2
    have hzm : z = locMap P * u ^ m := by
      have h1 : z * (locMap g ^ m * u ^ m) = locMap P * u ^ m := by
        rw [← mul_assoc]
        have hz' : z * locMap g ^ m = locMap P := by
          simpa [locMap, ← hm, map_pow] using hz
        rw [hz']
      rw [← mul_pow, mul_comm (locMap g) u, hu_inv, one_pow, mul_one] at h1
      exact h1
    rw [hzm]
    exact φ.range.mul_mem (hpoly P) (φ.range.pow_mem hu_mem m)
  have hunit_inv_one {x : R} (hx : x = 1) (hu : IsUnit x) : (↑(hu.unit⁻¹) : R) = 1 := by
    have h1 : (hu.unit : R) = 1 := hx
    have h2 : (hu.unit : R) * ↑(hu.unit⁻¹) = 1 := Units.mul_inv hu.unit
    rw [h1, one_mul] at h2
    exact h2
  have hgen_unit (hg : g = 1) (h1 : locMap (hirzebruchP1Coords k i₀ a) = 1)
      (h2 : locMap (hirzebruchP2Coords k d i₀ b) = 1)
      (a' : Fin 2) (ha' : hirzebruchP1Coords k i₀ a' = MvPolynomial.X 0)
      (b' : Fin 3) (hb' : hirzebruchP2Coords k d i₀ b' = MvPolynomial.X 1) :
      Function.Surjective φ := by
    have hx0 := hP1 a'; have hx1 := hP2 b'
    have h1' : (↑(hu1.unit⁻¹) : R) = 1 := hunit_inv_one h1 hu1
    have h2' : (↑(hu2.unit⁻¹) : R) = 1 := hunit_inv_one h2 hu2
    rw [ha', h1', mul_one] at hx0
    rw [hb', h2', mul_one] at hx1
    exact hgen hx0 hx1 ⟨1, by simp [hg], φ.range.one_mem⟩
  have hgen_pow (hg : g = MvPolynomial.X 0 ^ d) (h1 : locMap (hirzebruchP1Coords k i₀ a) = 1)
      (h2 : locMap (hirzebruchP2Coords k d i₀ b) = locMap (MvPolynomial.X 0 ^ d))
      (a' : Fin 2) (ha' : hirzebruchP1Coords k i₀ a' = MvPolynomial.X 0)
      (b0 : Fin 3) (hb0 : hirzebruchP2Coords k d i₀ b0 = 1)
      (b1 : Fin 3) (hb1 : hirzebruchP2Coords k d i₀ b1 = MvPolynomial.X 1) :
      Function.Surjective φ := by
    have hx0 := hP1 a'; have hinv := hP2 b0; have h22 := hP2 b1
    have h1' : (↑(hu1.unit⁻¹) : R) = 1 := hunit_inv_one h1 hu1
    rw [ha', h1', mul_one] at hx0
    rw [hb0, map_one, one_mul] at hinv
    rw [hb1] at h22
    have hmul_inv : (↑(hu2.unit⁻¹) : R) * locMap (MvPolynomial.X 0 ^ d) = 1 := by
      rw [← h2]; exact Units.inv_mul hu2.unit
    have hx1 : locMap (MvPolynomial.X 1) ∈ φ.range := by
      have hprod := φ.range.mul_mem h22 (φ.range.pow_mem hx0 d)
      have heq : locMap (MvPolynomial.X 1) * ↑(hu2.unit⁻¹) * locMap (MvPolynomial.X 0) ^ d =
          locMap (MvPolynomial.X 1) := by
        rw [mul_assoc, ← map_pow, hmul_inv, mul_one]
      rwa [heq] at hprod
    exact hgen hx0 hx1
      ⟨↑(hu2.unit⁻¹), (congrArg (↑(hu2.unit⁻¹) * locMap ·) hg).trans hmul_inv, hinv⟩
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine hgen_unit rfl ?_ ?_ 1 ?_ 2 ?_ <;> simp [hirzebruchP1Coords, hirzebruchP2Coords]
  · refine hgen_pow rfl ?_ ?_ 1 ?_ 0 ?_ 2 ?_ <;> simp [hirzebruchP1Coords, hirzebruchP2Coords]
  · refine hgen_unit rfl ?_ ?_ 1 ?_ 0 ?_ <;> simp [hirzebruchP1Coords, hirzebruchP2Coords]
  · refine hgen_pow rfl ?_ ?_ 0 ?_ 1 ?_ 2 ?_ <;> simp [hirzebruchP1Coords, hirzebruchP2Coords]
  · refine hgen_unit rfl ?_ ?_ 0 ?_ 2 ?_ <;> simp [hirzebruchP1Coords, hirzebruchP2Coords]
  · refine hgen_unit rfl ?_ ?_ 0 ?_ 1 ?_ <;> simp [hirzebruchP1Coords, hirzebruchP2Coords]

/-- Every Hirzebruch surface `𝔽_d` is projective over `k`. -/
instance instIsProjectiveOverHirzebruchSurface (k : Type u) [CommRing k] (d : ℕ) :
    (hirzebruchSurface k d).IsProjectiveOver k :=
  have := Scheme.instIsProjectiveOverPullback k
    (X := projectiveSpace k 1) (Y := projectiveSpace k 2)
  Scheme.IsProjectiveOver.of_isClosedImmersion k (hirzebruchEmbedding k d)

/-- Every Hirzebruch surface `𝔽_d` admits an ample line bundle class. -/
theorem exists_isAmple_hirzebruchSurface (k : Type u) [CommRing k] (d : ℕ) :
    ∃ L : LineBundleClass (hirzebruchSurface k d), L.IsAmple := by
  obtain ⟨M, _, _, _, ι, _, _⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := hirzebruchSurface k d)
  exact ⟨_, LineBundleClass.IsAmple.pullback_of_isClosedImmersion ι
    (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k M Nat.one_pos)⟩

end AlgebraicGeometry.SupersingularK3
