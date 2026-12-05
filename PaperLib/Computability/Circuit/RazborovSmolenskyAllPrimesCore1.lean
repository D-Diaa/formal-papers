module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Computability.Circuit.RazborovSmolenskyAllPrimes

/-!
# Razborov–Smolensky Mod-p Polynomial Approximation for Unbounded-Fan-In AC⁰[p]

This module develops the core constructions and bounds for the Razborov–Smolensky randomized
polynomial approximation of unbounded-fan-in `AC⁰[p]` formulas over an arbitrary field `K` of
prime characteristic `p` (including `ZMod p` and every finite field `𝔽_q` of characteristic `p`).

Specifically, it defines unbounded-fan-in `AC⁰[p]` formulas, gate-level polynomials (`OR`, `AND`,
and exact `MOD_p`) with exact counting bounds over `𝔽_p`, finite-support randomized polynomials
with prefix-telescoping error accounting across independent child lists, gate-level randomized
combinators (`randOrGate`, `randAndGate`, `randModPGate`) with per-gate `1 / p^ℓ` error bounds,
and the recursive formula approximation `approxFormula` together with its total degree bound
`(ℓ * (p - 1)) ^ φ.depth` (`approxFormula_degree_le`).
-/

/-! ## Section 1: Boolean Encoding and Fermat's Little Theorem in Characteristic `p` -/

/-- Canonical embedding of `Bool` into `{0, 1}` in a field `K`. -/
def boolToField (K : Type*) [Field K] : Bool → K
  | false => 0
  | true => 1

@[simp]
lemma boolToField_false (K : Type*) [Field K] : boolToField K false = 0 := rfl

@[simp]
lemma boolToField_true (K : Type*) [Field K] : boolToField K true = 1 := rfl

lemma boolToField_not (K : Type*) [Field K] (b : Bool) :
    boolToField K (!b) = 1 - boolToField K b := by
  cases b <;> simp

lemma boolToField_inj (K : Type*) [Field K] {a b : Bool} :
    boolToField K a = boolToField K b ↔ a = b := by
  cases a <;> cases b <;> simp

lemma boolToField_sq (K : Type*) [Field K] (b : Bool) :
    (boolToField K b) ^ 2 = boolToField K b := by
  cases b <;> simp

/-- Evaluate a multivariate polynomial over `K` on a Boolean assignment via `boolToField K`. -/
noncomputable def evalBool {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (v : Fin n → Bool) : K :=
  MvPolynomial.eval (fun i => boolToField K (v i)) P

lemma evalBool_C {K : Type*} [Field K] {n : ℕ} (c : K) (v : Fin n → Bool) :
    evalBool (MvPolynomial.C c) v = c := by
  simp [evalBool]

lemma evalBool_X {K : Type*} [Field K] {n : ℕ} (i : Fin n) (v : Fin n → Bool) :
    evalBool (MvPolynomial.X i) v = boolToField K (v i) := by
  simp [evalBool]

lemma evalBool_zero {K : Type*} [Field K] {n : ℕ} (v : Fin n → Bool) :
    evalBool (0 : MvPolynomial (Fin n) K) v = 0 := by
  simp [evalBool]

lemma evalBool_one {K : Type*} [Field K] {n : ℕ} (v : Fin n → Bool) :
    evalBool (1 : MvPolynomial (Fin n) K) v = 1 := by
  simp [evalBool]

lemma evalBool_add {K : Type*} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin n) K) (v : Fin n → Bool) :
    evalBool (P + Q) v = evalBool P v + evalBool Q v := by
  simp [evalBool]

lemma evalBool_sub {K : Type*} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin n) K) (v : Fin n → Bool) :
    evalBool (P - Q) v = evalBool P v - evalBool Q v := by
  simp [evalBool]

lemma evalBool_mul {K : Type*} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin n) K) (v : Fin n → Bool) :
    evalBool (P * Q) v = evalBool P v * evalBool Q v := by
  simp [evalBool]

lemma evalBool_pow {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (k : ℕ) (v : Fin n → Bool) :
    evalBool (P ^ k) v = (evalBool P v) ^ k := by
  simp [evalBool]

lemma evalBool_sum {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) (v : Fin n → Bool) :
    evalBool (∑ i ∈ s, f i) v = ∑ i ∈ s, evalBool (f i) v := by
  simp [evalBool]

lemma evalBool_prod {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) (v : Fin n → Bool) :
    evalBool (∏ i ∈ s, f i) v = ∏ i ∈ s, evalBool (f i) v := by
  simp [evalBool]

lemma evalBool_list_sum {K : Type*} [Field K] {n : ℕ}
    (Ps : List (MvPolynomial (Fin n) K)) (v : Fin n → Bool) :
    evalBool Ps.sum v = (Ps.map (fun P => evalBool P v)).sum := by
  induction Ps with
  | nil => simp [evalBool]
  | cons P Ps ih => simp [evalBool_add, ih]

/-- Fermat's Little Theorem in an arbitrary field `K` of prime characteristic `p`:
for every natural number `m`, `(m : K) ^ (p - 1)` is `0` if `p ∣ m` and `1` otherwise. -/
lemma natCast_pow_pred_eq_boolToField {K : Type*} [Field K] {p : ℕ}
    (hp : Nat.Prime p) [CharP K p] (m : ℕ) :
    ((m : K) ^ (p - 1)) = boolToField K (decide (¬ p ∣ m)) := by
  by_cases h : p ∣ m
  · have hm : (m : K) = 0 := (CharP.cast_eq_zero_iff K p m).mpr h
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
    simp [h, hm, zero_pow hp1]
  · have : Fact p.Prime := ⟨hp⟩
    have hm0 : (m : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hpow : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm0
    have hmap := congrArg (ZMod.castHom (dvd_refl p) K) hpow
    simp only [map_pow, map_natCast, map_one] at hmap
    simp [h, hmap]

/-- For any natural number `m` and prime `p`, `(m : K) ^ (p - 1) = 0 ↔ (m : K) = 0`. -/
lemma natCast_pow_pred_eq_zero_iff {K : Type*} [Field K] {p : ℕ}
    (hp : Nat.Prime p) (m : ℕ) :
    ((m : K) ^ (p - 1) = 0) ↔ (m : K) = 0 := by
  exact pow_eq_zero_iff (by have := hp.one_lt; omega)

/-- Sum of `boolToField K` over a list of Booleans equals the cast of `List.countP id`. -/
lemma list_map_boolToField_sum (K : Type*) [Field K] (bs : List Bool) :
    (bs.map (boolToField K)).sum = ((bs.countP id : ℕ) : K) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | false => simp [ih]
    | true => simp [ih]; ring

/-! ## Section 2: Unbounded-Fan-In `AC⁰[p]` Formulas -/

/-- Unbounded-fan-in `AC⁰[p]` formulas over `n` Boolean variables with `¬`, `∨`, `∧`,
and `MOD_p` gates (where `modP cs` evaluates to `true` iff `p` does not divide the number
of `true` children). -/
inductive AC0pFormula (p n : ℕ) : Type
  | var (i : Fin n)
  | const (b : Bool)
  | not (φ : AC0pFormula p n)
  | or (children : List (AC0pFormula p n))
  | and (children : List (AC0pFormula p n))
  | modP (children : List (AC0pFormula p n))

namespace AC0pFormula

/-- Boolean evaluation of an `AC⁰[p]` formula on an input `v : Fin n → Bool`. -/
def eval {p n : ℕ} : AC0pFormula p n → (Fin n → Bool) → Bool
  | var i, v => v i
  | const b, _ => b
  | not φ, v => !(eval φ v)
  | or cs, v => (cs.map (fun c => eval c v)).any id
  | and cs, v => (cs.map (fun c => eval c v)).all id
  | modP cs, v => decide (¬ p ∣ (cs.map (fun c => eval c v)).countP id)

/-- Total number of nodes (gates and leaves) in an `AC⁰[p]` formula. -/
def size {p n : ℕ} : AC0pFormula p n → ℕ
  | var _ => 1
  | const _ => 1
  | not φ => 1 + size φ
  | or cs => 1 + (cs.map size).sum
  | and cs => 1 + (cs.map size).sum
  | modP cs => 1 + (cs.map size).sum

/-- Number of `∨` and `∧` gates in an `AC⁰[p]` formula (the gates introducing approximation
error). -/
def errorGateCount {p n : ℕ} : AC0pFormula p n → ℕ
  | var _ => 0
  | const _ => 0
  | not φ => errorGateCount φ
  | or cs => 1 + (cs.map errorGateCount).sum
  | and cs => 1 + (cs.map errorGateCount).sum
  | modP cs => (cs.map errorGateCount).sum

/-- Gate depth of an `AC⁰[p]` formula, counting the maximum number of `∨`, `∧`, and `MOD_p`
gates along any root-to-leaf path (negations do not increase degree or depth). -/
def depth {p n : ℕ} : AC0pFormula p n → ℕ
  | var _ => 0
  | const _ => 0
  | not φ => depth φ
  | or cs => 1 + (cs.map depth).foldr max 0
  | and cs => 1 + (cs.map depth).foldr max 0
  | modP cs => 1 + (cs.map depth).foldr max 0

lemma one_le_size {p n : ℕ} (φ : AC0pFormula p n) : 1 ≤ φ.size := by
  cases φ <;> simp [size]

lemma errorGateCount_le_size {p n : ℕ} (φ : AC0pFormula p n) :
    φ.errorGateCount ≤ φ.size := by
  have aux : ∀ (l : List (AC0pFormula p n)),
      (∀ c ∈ l, c.errorGateCount ≤ c.size) →
      (l.map errorGateCount).sum ≤ (l.map size).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons c cs ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      have h1 := h c List.mem_cons_self
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
      omega
  match φ with
  | var _ => simp [errorGateCount, size]
  | const _ => simp [errorGateCount, size]
  | not ψ =>
    simp only [errorGateCount, size]
    have := errorGateCount_le_size ψ
    omega
  | or cs =>
    simp only [errorGateCount, size]
    have := aux cs (fun c _ => errorGateCount_le_size c)
    omega
  | and cs =>
    simp only [errorGateCount, size]
    have := aux cs (fun c _ => errorGateCount_le_size c)
    omega
  | modP cs =>
    simp only [errorGateCount, size]
    have := aux cs (fun c _ => errorGateCount_le_size c)
    omega

lemma depth_le_of_mem_children {p n : ℕ} {cs : List (AC0pFormula p n)}
    {c : AC0pFormula p n} (hc : c ∈ cs) :
    c.depth ≤ (cs.map depth).foldr max 0 := by
  induction cs with
  | nil => cases hc
  | cons a cs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

end AC0pFormula

/-! ## Section 3: Total Degree Helper Lemmas -/

lemma totalDegree_finset_sum_le {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) (D : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma totalDegree_list_sum_le {K : Type*} [Field K] {n : ℕ}
    (Ps : List (MvPolynomial (Fin n) K)) (D : ℕ)
    (hPs : ∀ P ∈ Ps, P.totalDegree ≤ D) :
    Ps.sum.totalDegree ≤ D := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    simp only [List.sum_cons]
    exact (MvPolynomial.totalDegree_add P Ps.sum).trans
      (max_le (hPs P (by simp)) (ih fun Q hQ => hPs Q (by simp [hQ])))

lemma totalDegree_finset_prod_le {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) (D : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card * D := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    calc (f a * ∏ x ∈ s, f x).totalDegree
        ≤ (f a).totalDegree + (∏ x ∈ s, f x).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ D + s.card * D := Nat.add_le_add (hf a (Finset.mem_cons_self a s))
          (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
      _ = (s.card + 1) * D := by ring

lemma totalDegree_one_sub_le {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (D : ℕ) (hP : P.totalDegree ≤ D) :
    (1 - P).totalDegree ≤ D := by
  calc
    (1 - P).totalDegree ≤ max (1 : MvPolynomial (Fin n) K).totalDegree P.totalDegree :=
      MvPolynomial.totalDegree_sub _ _
    _ = P.totalDegree := by simp
    _ ≤ D := hP

/-! ## Section 4: Gate-Level Polynomial Constructions and Degree Bounds -/

/-- Random linear combination `∑ j, (r j : K) * Ps[j]` of a list of polynomials. -/
noncomputable def linCombPoly {K : Type*} [Field K] {p n : ℕ}
    (Ps : List (MvPolynomial (Fin n) K)) (r : Fin Ps.length → Fin p) :
    MvPolynomial (Fin n) K :=
  ∑ j : Fin Ps.length, MvPolynomial.C ((r j : ℕ) : K) * Ps[j]

/-- Single-trial Razborov–Smolensky `OR` indicator `(∑ j, r_j * P_j)^(p - 1)`. -/
noncomputable def orTrialPoly {K : Type*} [Field K] {p n : ℕ}
    (Ps : List (MvPolynomial (Fin n) K)) (r : Fin Ps.length → Fin p) :
    MvPolynomial (Fin n) K :=
  (linCombPoly Ps r) ^ (p - 1)

/-- `ℓ`-trial Razborov–Smolensky `OR` gate polynomial
`1 - ∏ t, (1 - (∑ j, r_{t,j} * P_j)^(p - 1))`. -/
noncomputable def orGatePoly {K : Type*} [Field K] {p n : ℕ} (ℓ : ℕ)
    (Ps : List (MvPolynomial (Fin n) K)) (r : Fin ℓ → Fin Ps.length → Fin p) :
    MvPolynomial (Fin n) K :=
  1 - ∏ t : Fin ℓ, (1 - orTrialPoly Ps (r t))

/-- `ℓ`-trial Razborov–Smolensky `AND` gate polynomial obtained via De Morgan duality from
`orGatePoly` on negated children `1 - P_j`. -/
noncomputable def andGatePoly {K : Type*} [Field K] {p n : ℕ} (ℓ : ℕ)
    (Ps : List (MvPolynomial (Fin n) K)) (r : Fin ℓ → Fin Ps.length → Fin p) :
    MvPolynomial (Fin n) K :=
  1 - orGatePoly ℓ (Ps.map (fun P => 1 - P)) (fun t j => r t (j.cast (List.length_map _)))

/-- Exact `MOD_p` gate polynomial `(∑ P ∈ Ps, P)^(p - 1)` in characteristic `p`. -/
noncomputable def modPGatePoly {K : Type*} [Field K] (p : ℕ) {n : ℕ}
    (Ps : List (MvPolynomial (Fin n) K)) : MvPolynomial (Fin n) K :=
  Ps.sum ^ (p - 1)

lemma totalDegree_linCombPoly_le {K : Type*} [Field K] {p n : ℕ}
    (Ps : List (MvPolynomial (Fin n) K)) (r : Fin Ps.length → Fin p) (D : ℕ)
    (hPs : ∀ P ∈ Ps, P.totalDegree ≤ D) :
    (linCombPoly Ps r).totalDegree ≤ D := by
  refine totalDegree_finset_sum_le _ _ _ fun j _ => ?_
  calc
    (MvPolynomial.C ((r j : ℕ) : K) * Ps[j]).totalDegree
      ≤ (MvPolynomial.C ((r j : ℕ) : K)).totalDegree + Ps[j].totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = Ps[j].totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
    _ ≤ D := hPs _ (List.getElem_mem j.isLt)

lemma totalDegree_orTrialPoly_le {K : Type*} [Field K] {p n : ℕ}
    (Ps : List (MvPolynomial (Fin n) K)) (r : Fin Ps.length → Fin p) (D : ℕ)
    (hPs : ∀ P ∈ Ps, P.totalDegree ≤ D) :
    (orTrialPoly Ps r).totalDegree ≤ (p - 1) * D := by
  calc
    (orTrialPoly Ps r).totalDegree ≤ (p - 1) * (linCombPoly Ps r).totalDegree :=
      MvPolynomial.totalDegree_pow _ _
    _ ≤ (p - 1) * D := Nat.mul_le_mul_left _ (totalDegree_linCombPoly_le Ps r D hPs)

lemma totalDegree_orGatePoly_le {K : Type*} [Field K] {p n : ℕ} (ℓ : ℕ)
    (Ps : List (MvPolynomial (Fin n) K)) (r : Fin ℓ → Fin Ps.length → Fin p) (D : ℕ)
    (hPs : ∀ P ∈ Ps, P.totalDegree ≤ D) :
    (orGatePoly ℓ Ps r).totalDegree ≤ ℓ * (p - 1) * D := by
  unfold orGatePoly
  apply totalDegree_one_sub_le
  calc
    (∏ t : Fin ℓ, (1 - orTrialPoly Ps (r t))).totalDegree
      ≤ (Finset.univ : Finset (Fin ℓ)).card * ((p - 1) * D) := by
        apply totalDegree_finset_prod_le
        intro t _
        exact totalDegree_one_sub_le _ _ (totalDegree_orTrialPoly_le Ps (r t) D hPs)
    _ = ℓ * (p - 1) * D := by
        simp [mul_assoc]

lemma totalDegree_andGatePoly_le {K : Type*} [Field K] {p n : ℕ} (ℓ : ℕ)
    (Ps : List (MvPolynomial (Fin n) K)) (r : Fin ℓ → Fin Ps.length → Fin p) (D : ℕ)
    (hPs : ∀ P ∈ Ps, P.totalDegree ≤ D) :
    (andGatePoly ℓ Ps r).totalDegree ≤ ℓ * (p - 1) * D := by
  unfold andGatePoly
  apply totalDegree_one_sub_le
  apply totalDegree_orGatePoly_le
  intro Q hQ
  rcases List.mem_map.mp hQ with ⟨P, hP, rfl⟩
  exact totalDegree_one_sub_le P D (hPs P hP)

lemma totalDegree_modPGatePoly_le {K : Type*} [Field K] {p n : ℕ}
    (Ps : List (MvPolynomial (Fin n) K)) (D : ℕ)
    (hPs : ∀ P ∈ Ps, P.totalDegree ≤ D) :
    (modPGatePoly p Ps).totalDegree ≤ (p - 1) * D := by
  calc
    (modPGatePoly p Ps).totalDegree ≤ (p - 1) * Ps.sum.totalDegree :=
      MvPolynomial.totalDegree_pow _ _
    _ ≤ (p - 1) * D := Nat.mul_le_mul_left _ (totalDegree_list_sum_le Ps D hPs)

/-! ## Section 5: Exact Gate Counting Bounds over `𝔽_p` -/

/-- For any Boolean vector `ys : Fin m → Bool` containing at least one `true` entry,
exactly a `1 / p` fraction of coefficient vectors `r : Fin m → Fin p` satisfy
`∑ j, (r j : K) * boolToField K (ys j) = 0` in a field `K` of prime characteristic `p`. -/
lemma card_linComb_eq_zero_mul_p {K : Type*} [Field K] {p m : ℕ}
    (hp : Nat.Prime p) [CharP K p] (ys : Fin m → Bool) (hy : ∃ j₀ : Fin m, ys j₀ = true) :
    open Classical in
    ((Finset.univ : Finset (Fin m → Fin p)).filter
      (fun r => (∑ j : Fin m, ((r j : ℕ) : K) * boolToField K (ys j)) = 0)).card * p =
      p ^ m := by
  classical
  obtain ⟨j₀, hj₀⟩ := hy
  have hcast_inj : ∀ a b : Fin p, ((a : ℕ) : K) = ((b : ℕ) : K) → a = b := by
    intro a b hab
    rcases le_total a.1 b.1 with hle | hle
    · have hsub : ((b.1 - a.1 : ℕ) : K) = 0 := by
        rw [Nat.cast_sub hle, hab, sub_self]
      have hdvd : p ∣ b.1 - a.1 := (CharP.cast_eq_zero_iff K p _).mp hsub
      have hlt : b.1 - a.1 < p := lt_of_le_of_lt (Nat.sub_le _ _) b.2
      have hzero : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    · have hsub : ((a.1 - b.1 : ℕ) : K) = 0 := by
        rw [Nat.cast_sub hle, hab, sub_self]
      have hdvd : p ∣ a.1 - b.1 := (CharP.cast_eq_zero_iff K p _).mp hsub
      have hlt : a.1 - b.1 < p := lt_of_le_of_lt (Nat.sub_le _ _) a.2
      have hzero : a.1 - b.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
  have hcard :
      ((Finset.univ : Finset (Fin m → Fin p)).filter
        (fun r => (∑ j : Fin m, ((r j : ℕ) : K) * boolToField K (ys j)) = 0)).card =
      (Finset.univ : Finset ({j : Fin m // j ≠ j₀} → Fin p)).card := by
    refine Finset.card_bij (fun r _ => fun j => r j.1) ?_ ?_ ?_
    · intro r _
      exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ hEq
      have h1 : (∑ j : Fin m, ((r₁ j : ℕ) : K) * boolToField K (ys j)) = 0 :=
        (Finset.mem_filter.mp hr₁).2
      have h2 : (∑ j : Fin m, ((r₂ j : ℕ) : K) * boolToField K (ys j)) = 0 :=
        (Finset.mem_filter.mp hr₂).2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, boolToField_true, mul_one] at h1 h2
      have hsum_eq :
          (∑ j ∈ Finset.univ.erase j₀, ((r₁ j : ℕ) : K) * boolToField K (ys j)) =
          (∑ j ∈ Finset.univ.erase j₀, ((r₂ j : ℕ) : K) * boolToField K (ys j)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hval : r₁ j = r₂ j := congr_fun hEq ⟨j, hne⟩
        rw [hval]
      have hj₀_cast : ((r₁ j₀ : ℕ) : K) = ((r₂ j₀ : ℕ) : K) := by
        rw [hsum_eq] at h1
        exact add_right_cancel (h1.trans h2.symm)
      have hj₀_eq : r₁ j₀ = r₂ j₀ := hcast_inj _ _ hj₀_cast
      funext j
      by_cases hj : j = j₀
      · subst hj
        exact hj₀_eq
      · exact congr_fun hEq ⟨j, hj⟩
    · intro g _
      let sNat : ℕ := ∑ j ∈ Finset.univ.erase j₀,
        if h : j = j₀ then 0 else if ys j then (g ⟨j, h⟩ : ℕ) else 0
      let a₀ : Fin p := ⟨(p - sNat % p) % p, Nat.mod_lt _ hp.pos⟩
      let r : Fin m → Fin p := fun j => if h : j = j₀ then a₀ else g ⟨j, h⟩
      refine ⟨r, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, boolToField_true, mul_one]
        have hr0 : r j₀ = a₀ := dite_eq_left rfl
        rw [hr0]
        have hsum_cast :
            (∑ j ∈ Finset.univ.erase j₀, ((r j : ℕ) : K) * boolToField K (ys j)) = (sNat : K) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hrj : r j = g ⟨j, hne⟩ := dite_eq_right hne
          rw [hrj, dite_eq_right hne]
          cases ys j <;> simp
        rw [hsum_cast, ← Nat.cast_add]
        have hlt : sNat % p < p := Nat.mod_lt sNat hp.pos
        have hdvd : p ∣ (a₀ : ℕ) + sNat := by
          change p ∣ (p - sNat % p) % p + sNat
          rw [Nat.dvd_iff_mod_eq_zero]
          calc
            ((p - sNat % p) % p + sNat) % p = ((p - sNat % p) % p + sNat % p) % p := by
              rw [Nat.add_mod, Nat.mod_mod]
            _ = ((p - sNat % p) + sNat % p) % p := by
              symm
              rw [Nat.add_mod, Nat.mod_mod]
            _ = p % p := by rw [Nat.sub_add_cancel hlt.le]
            _ = 0 := Nat.mod_self p
        exact (CharP.cast_eq_zero_iff K p _).mpr hdvd
      · funext j
        exact dite_eq_right j.2
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, ← pow_succ]
  have hm : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) j₀.2)
  rw [Nat.sub_add_cancel hm]

/-- For `ℓ` independent trials `r : Fin ℓ → Fin m → Fin p`, the number of tuples `r` on which
the `ℓ`-trial `OR` indicator disagrees with `∃ j, ys j = true` is at most `(p^m)^ℓ / p^ℓ`. -/
lemma card_orGate_err_mul_pow_le {K : Type*} [Field K] {p m : ℕ}
    (hp : Nat.Prime p) [CharP K p] (ℓ : ℕ) (ys : Fin m → Bool) :
    open Classical in
    ((Finset.univ : Finset (Fin ℓ → Fin m → Fin p)).filter
      (fun r =>
        (1 - ∏ t : Fin ℓ,
          (1 - (∑ j : Fin m, ((r t j : ℕ) : K) * boolToField K (ys j)) ^ (p - 1))) ≠
          boolToField K (decide (∃ j : Fin m, ys j = true)))).card * p ^ ℓ ≤
      (p ^ m) ^ ℓ := by
  classical
  by_cases hy : ∃ j₀ : Fin m, ys j₀ = true
  · let S : Finset (Fin m → Fin p) :=
      Finset.univ.filter (fun r' => (∑ j : Fin m, ((r' j : ℕ) : K) * boolToField K (ys j)) = 0)
    have hsum_cast : ∀ r' : Fin m → Fin p,
        (∑ j : Fin m, ((r' j : ℕ) : K) * boolToField K (ys j)) =
          ((∑ j : Fin m, if ys j then (r' j : ℕ) else 0 : ℕ) : K) := by
      intro r'
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      cases ys j <;> simp
    have hfilt :
        (Finset.univ : Finset (Fin ℓ → Fin m → Fin p)).filter
          (fun r =>
            (1 - ∏ t : Fin ℓ,
              (1 - (∑ j : Fin m, ((r t j : ℕ) : K) * boolToField K (ys j)) ^ (p - 1))) ≠
              boolToField K (decide (∃ j : Fin m, ys j = true))) =
          Fintype.piFinset (fun _ : Fin ℓ => S) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S,
        decide_eq_true hy, boolToField_true]
      rw [ne_eq, sub_eq_self, ← ne_eq, Finset.prod_ne_zero_iff]
      simp only [Finset.mem_univ, true_implies]
      refine forall_congr' fun t => ?_
      rw [hsum_cast (r t), natCast_pow_pred_eq_boolToField hp]
      set N : ℕ := ∑ j : Fin m, if ys j then (r t j : ℕ) else 0
      by_cases hdiv : p ∣ N
      · simp [hdiv, (CharP.cast_eq_zero_iff K p N).mpr hdiv]
      · have hne : (N : K) ≠ 0 := by rwa [ne_eq, CharP.cast_eq_zero_iff K p N]
        simp [hdiv, hne]
    rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_pow, card_linComb_eq_zero_mul_p hp ys hy]
  · have hy_false : ∀ j : Fin m, ys j = false :=
      fun j => Bool.eq_false_iff.mpr fun h => hy ⟨j, h⟩
    have hp0 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
    have hempty :
        (Finset.univ : Finset (Fin ℓ → Fin m → Fin p)).filter
          (fun r =>
            (1 - ∏ t : Fin ℓ,
              (1 - (∑ j : Fin m, ((r t j : ℕ) : K) * boolToField K (ys j)) ^ (p - 1))) ≠
              boolToField K (decide (∃ j : Fin m, ys j = true))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      simp [hy_false, zero_pow hp0]
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-- Evaluation of `orGatePoly` on a list of polynomials agreeing with Boolean values `bs`. -/
lemma evalBool_orGatePoly_eq {K : Type*} [Field K] {p n : ℕ} (ℓ : ℕ)
    (Ps : List (MvPolynomial (Fin n) K)) (bs : List Bool)
    (hlen : Ps.length = bs.length) (v : Fin n → Bool)
    (hagree : ∀ j : Fin Ps.length, evalBool Ps[j] v = boolToField K (bs[j.cast hlen]))
    (r : Fin ℓ → Fin Ps.length → Fin p) :
    evalBool (orGatePoly ℓ Ps r) v =
      1 - ∏ t : Fin ℓ,
        (1 - (∑ j : Fin Ps.length,
          ((r t j : ℕ) : K) * boolToField K (bs[j.cast hlen])) ^ (p - 1)) := by
  simp only [orGatePoly, orTrialPoly, linCombPoly, evalBool_sub, evalBool_one,
    evalBool_prod, evalBool_pow, evalBool_sum, evalBool_mul, evalBool_C, hagree]

/-- Evaluation of `andGatePoly` on a list of polynomials agreeing with Boolean values `bs`. -/
lemma evalBool_andGatePoly_eq {K : Type*} [Field K] {p n : ℕ} (ℓ : ℕ)
    (Ps : List (MvPolynomial (Fin n) K)) (bs : List Bool)
    (hlen : Ps.length = bs.length) (v : Fin n → Bool)
    (hagree : ∀ j : Fin Ps.length, evalBool Ps[j] v = boolToField K (bs[j.cast hlen]))
    (r : Fin ℓ → Fin Ps.length → Fin p) :
    evalBool (andGatePoly ℓ Ps r) v =
      1 - (1 - ∏ t : Fin ℓ,
        (1 - (∑ j : Fin Ps.length,
          ((r t j : ℕ) : K) * boolToField K (!(bs[j.cast hlen]))) ^ (p - 1))) := by
  unfold andGatePoly
  rw [evalBool_sub, evalBool_one]
  have hlen' : (Ps.map (fun P => 1 - P)).length = (bs.map (!·)).length := by
    simp [hlen]
  have hagree' : ∀ j : Fin (Ps.map (fun P => 1 - P)).length,
      evalBool (Ps.map (fun P => 1 - P))[j] v =
        boolToField K ((bs.map (!·))[j.cast hlen']) := by
    intro j
    have hj := hagree (j.cast (List.length_map _))
    simp only [Fin.getElem_fin, List.getElem_map, Fin.val_cast, evalBool_sub, evalBool_one,
      boolToField_not] at hj ⊢
    rw [hj]
  rw [evalBool_orGatePoly_eq ℓ (Ps.map (fun P => 1 - P)) (bs.map (!·)) hlen' v hagree']
  congr 2
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 2
  refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun j => ?_
  simp

/-- Exactness of `modPGatePoly` when all child polynomials agree with their Boolean values. -/
lemma evalBool_modPGatePoly_eq {K : Type*} [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p]
    (Ps : List (MvPolynomial (Fin n) K)) (bs : List Bool) (v : Fin n → Bool)
    (hagree : List.Forall₂ (fun P b => evalBool P v = boolToField K b) Ps bs) :
    evalBool (modPGatePoly p Ps) v = boolToField K (decide (¬ p ∣ bs.countP id)) := by
  have hmap : Ps.map (fun P => evalBool P v) = bs.map (boolToField K) := by
    induction hagree with
    | nil => rfl
    | cons h _ ih => simp [h, ih]
  rw [modPGatePoly, evalBool_pow, evalBool_list_sum, hmap, list_map_boolToField_sum]
  exact natCast_pow_pred_eq_boolToField hp (bs.countP id)

/-! ## Section 6: Finite-Support Randomized Polynomials and Prefix-Telescoping Error Accounting -/

/-- A finite-support randomized polynomial over `K` in `n` variables, uniformly distributed
over a nonempty finite randomness space `Ω`. -/
structure RandPoly (K : Type*) [Field K] (n : ℕ) where
  /-- The finite randomness sample space. -/
  Ω : Type
  /-- Finiteness of the sample space `Ω`. -/
  [fintypeΩ : Fintype Ω]
  /-- Nonemptiness of the sample space `Ω`. -/
  [nonemptyΩ : Nonempty Ω]
  /-- The polynomial sampled at each outcome `ω : Ω`. -/
  poly : Ω → MvPolynomial (Fin n) K

/-- Independent product of a list of randomized polynomials of fixed length. -/
structure RandPolyList (K : Type*) [Field K] (n : ℕ) where
  /-- The finite randomness sample space. -/
  Ω : Type
  /-- Finiteness of the sample space `Ω`. -/
  [fintypeΩ : Fintype Ω]
  /-- Nonemptiness of the sample space `Ω`. -/
  [nonemptyΩ : Nonempty Ω]
  /-- The list of polynomials sampled at each outcome `ω : Ω`. -/
  polys : Ω → List (MvPolynomial (Fin n) K)
  /-- The fixed length of every sampled polynomial list. -/
  length : ℕ
  /-- Every sampled list has length `length`. -/
  length_eq : ∀ ω, (polys ω).length = length

namespace RandPoly

/-- Deterministic (constant) randomized polynomial. -/
def deterministic {K : Type*} [Field K] {n : ℕ} (P : MvPolynomial (Fin n) K) :
    RandPoly K n where
  Ω := PUnit
  poly := fun _ => P

/-- Post-composition of a randomized polynomial with a deterministic polynomial map. -/
def map {K : Type*} [Field K] {n : ℕ} (R : RandPoly K n)
    (F : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K) : RandPoly K n where
  Ω := R.Ω
  fintypeΩ := R.fintypeΩ
  nonemptyΩ := R.nonemptyΩ
  poly := fun ω => F (R.poly ω)

/-- Pointwise error probability of a randomized polynomial `R` against a Boolean function `f`
on input `v`. -/
noncomputable def errProb {K : Type*} [Field K] {n : ℕ}
    (R : RandPoly K n) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool) : ℝ :=
  letI := R.fintypeΩ
  open Classical in
  (((Finset.univ : Finset R.Ω).filter
      (fun ω => evalBool (R.poly ω) v ≠ boolToField K (f v))).card : ℝ) /
    (Fintype.card R.Ω : ℝ)

lemma errProb_nonneg {K : Type*} [Field K] {n : ℕ}
    (R : RandPoly K n) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool) :
    0 ≤ R.errProb f v := by
  let := R.fintypeΩ
  unfold errProb
  positivity

lemma errProb_deterministic_eq_zero {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool)
    (h : evalBool P v = boolToField K (f v)) :
    (deterministic P).errProb f v = 0 := by
  unfold errProb deterministic
  simp [h]

lemma errProb_not_eq {K : Type*} [Field K] {n : ℕ}
    (R : RandPoly K n) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool) :
    (R.map (fun P => 1 - P)).errProb (fun x => !(f x)) v = R.errProb f v := by
  classical
  unfold errProb map
  simp only [evalBool_sub, evalBool_one, boolToField_not, ne_eq, sub_right_inj]

end RandPoly

namespace RandPolyList

/-- Empty independent list of randomized polynomials. -/
def nil {K : Type*} [Field K] {n : ℕ} : RandPolyList K n where
  Ω := PUnit
  polys := fun _ => []
  length := 0
  length_eq := fun _ => rfl

/-- Independent cons of a randomized polynomial onto a `RandPolyList`. -/
def cons {K : Type*} [Field K] {n : ℕ} (R : RandPoly K n) (Rs : RandPolyList K n) :
    RandPolyList K n where
  Ω := R.Ω × Rs.Ω
  fintypeΩ := @instFintypeProd R.Ω Rs.Ω R.fintypeΩ Rs.fintypeΩ
  nonemptyΩ := @instNonemptyProd R.Ω Rs.Ω R.nonemptyΩ Rs.nonemptyΩ
  polys := fun ω => R.poly ω.1 :: Rs.polys ω.2
  length := Rs.length + 1
  length_eq := fun ω => by simp [Rs.length_eq ω.2]

/-- Independent product of a list of randomized polynomials. -/
def ofList {K : Type*} [Field K] {n : ℕ} : List (RandPoly K n) → RandPolyList K n
  | [] => nil
  | R :: Rs => cons R (ofList Rs)

lemma ofList_length {K : Type*} [Field K] {n : ℕ} (Rs : List (RandPoly K n)) :
    (ofList Rs).length = Rs.length := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih => simp [ofList, cons, ih]

/-- Predicate that every polynomial in a list agrees with its corresponding Boolean function
on input `v`. -/
def listAgree {K : Type*} [Field K] {n : ℕ}
    (Ps : List (MvPolynomial (Fin n) K)) (fs : List ((Fin n → Bool) → Bool))
    (v : Fin n → Bool) : Prop :=
  List.Forall₂ (fun P f => evalBool P v = boolToField K (f v)) Ps fs

/-- Failure probability that at least one child in `Rs` disagrees with its target function
on input `v`. -/
noncomputable def anyErrProb {K : Type*} [Field K] {n : ℕ}
    (Rs : RandPolyList K n) (fs : List ((Fin n → Bool) → Bool)) (v : Fin n → Bool) : ℝ :=
  letI := Rs.fintypeΩ
  open Classical in
  (((Finset.univ : Finset Rs.Ω).filter
      (fun ω => ¬ listAgree (Rs.polys ω) fs v)).card : ℝ) /
    (Fintype.card Rs.Ω : ℝ)

/-- Prefix-telescoping step: decomposing the failure event of `cons R Rs` into the disjoint
union of `{head fails}` and `{head succeeds ∧ tail fails}` yields the exact telescoping
identity and subadditive bound. -/
lemma anyErrProb_cons_le {K : Type*} [Field K] {n : ℕ}
    (R : RandPoly K n) (Rs : RandPolyList K n)
    (f : (Fin n → Bool) → Bool) (fs : List ((Fin n → Bool) → Bool)) (v : Fin n → Bool) :
    (cons R Rs).anyErrProb (f :: fs) v ≤ R.errProb f v + Rs.anyErrProb fs v := by
  let := R.fintypeΩ
  let := R.nonemptyΩ
  let := Rs.fintypeΩ
  let := Rs.nonemptyΩ
  classical
  unfold anyErrProb RandPoly.errProb cons
  dsimp only
  set A : Finset R.Ω :=
    (Finset.univ : Finset R.Ω).filter (fun ω₁ => evalBool (R.poly ω₁) v ≠ boolToField K (f v))
  set B : Finset Rs.Ω :=
    (Finset.univ : Finset Rs.Ω).filter (fun ω₂ => ¬ listAgree (Rs.polys ω₂) fs v)
  set S : Finset (R.Ω × Rs.Ω) :=
    (Finset.univ : Finset (R.Ω × Rs.Ω)).filter
      (fun ω => ¬ listAgree (R.poly ω.1 :: Rs.polys ω.2) (f :: fs) v)
  have hsub : S ⊆ (A ×ˢ (Finset.univ : Finset Rs.Ω)) ∪ ((Finset.univ : Finset R.Ω) ×ˢ B) := by
    intro ω hω
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, listAgree,
      List.forall₂_cons, not_and_or] at hω
    rcases hω with h1 | h2
    · exact Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
  have hcard : S.card ≤ A.card * Fintype.card Rs.Ω + Fintype.card R.Ω * B.card := by
    calc
      S.card ≤ ((A ×ˢ (Finset.univ : Finset Rs.Ω)) ∪ ((Finset.univ : Finset R.Ω) ×ˢ B)).card :=
        Finset.card_le_card hsub
      _ ≤ (A ×ˢ (Finset.univ : Finset Rs.Ω)).card + ((Finset.univ : Finset R.Ω) ×ˢ B).card :=
        Finset.card_union_le _ _
      _ = A.card * Fintype.card Rs.Ω + Fintype.card R.Ω * B.card := by
        simp [Finset.card_product]
  have hRpos : (0 : ℝ) < (Fintype.card R.Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hRspos : (0 : ℝ) < (Fintype.card Rs.Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardR : (S.card : ℝ) ≤
      (A.card : ℝ) * (Fintype.card Rs.Ω : ℝ) + (Fintype.card R.Ω : ℝ) * (B.card : ℝ) := by
    exact_mod_cast hcard
  rw [Fintype.card_prod, Nat.cast_mul]
  calc
    (S.card : ℝ) / ((Fintype.card R.Ω : ℝ) * (Fintype.card Rs.Ω : ℝ))
        ≤ ((A.card : ℝ) * (Fintype.card Rs.Ω : ℝ) + (Fintype.card R.Ω : ℝ) * (B.card : ℝ)) /
            ((Fintype.card R.Ω : ℝ) * (Fintype.card Rs.Ω : ℝ)) := by
          gcongr
    _ = (A.card : ℝ) / (Fintype.card R.Ω : ℝ) + (B.card : ℝ) / (Fintype.card Rs.Ω : ℝ) := by
          field_simp [hRpos.ne', hRspos.ne']

/-- Prefix-telescoping union bound across an arbitrary list of independent child
randomized polynomials. -/
lemma anyErrProb_ofList_le {K : Type*} [Field K] {n : ℕ}
    (Rs : List (RandPoly K n)) (fs : List ((Fin n → Bool) → Bool))
    (hlen : Rs.length = fs.length) (v : Fin n → Bool) :
    (ofList Rs).anyErrProb fs v ≤
      ((Rs.zip fs).map (fun p => p.1.errProb p.2 v)).sum := by
  induction Rs generalizing fs with
  | nil =>
    cases fs with
    | nil =>
      unfold ofList anyErrProb nil
      simp [listAgree]
    | cons f fs =>
      simp at hlen
  | cons R Rs ih =>
    cases fs with
    | nil =>
      simp at hlen
    | cons f fs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [ofList, List.zip_cons_cons, List.map_cons, List.sum_cons]
      calc
        (cons R (ofList Rs)).anyErrProb (f :: fs) v
            ≤ R.errProb f v + (ofList Rs).anyErrProb fs v :=
          anyErrProb_cons_le R (ofList Rs) f fs v
        _ ≤ R.errProb f v + ((Rs.zip fs).map (fun p => p.1.errProb p.2 v)).sum :=
          add_le_add le_rfl (ih fs hlen)

/-- Degree bound preserved across `RandPolyList.ofList`. -/
lemma totalDegree_ofList_le {K : Type*} [Field K] {n : ℕ}
    (Rs : List (RandPoly K n)) (D : ℕ)
    (hRs : ∀ R ∈ Rs, ∀ ω, (R.poly ω).totalDegree ≤ D) :
    ∀ ω, ∀ P ∈ (ofList Rs).polys ω, P.totalDegree ≤ D := by
  induction Rs with
  | nil =>
    intro ω P hP
    simp [ofList, nil] at hP
  | cons R Rs ih =>
    intro ω P hP
    simp only [ofList, cons, List.mem_cons] at hP
    rcases hP with rfl | hP
    · exact hRs R List.mem_cons_self ω.1
    · exact ih (fun R' hR' => hRs R' (List.mem_cons_of_mem R hR')) ω.2 P hP

end RandPolyList

/-! ## Section 7: Gate-Level Randomized Polynomial Combinators and Error Accounting -/

/-- Randomized `OR` gate combinator: combines independent child randomized polynomials `Rs`
with fresh `𝔽_p` linear-combination randomness `Fin ℓ → Fin Rs.length → Fin p`. -/
noncomputable def randOrGate {K : Type*} [Field K] {p n : ℕ} [NeZero p] (ℓ : ℕ)
    (Rs : RandPolyList K n) : RandPoly K n where
  Ω := (Fin ℓ → Fin Rs.length → Fin p) × Rs.Ω
  fintypeΩ := @instFintypeProd _ _ inferInstance Rs.fintypeΩ
  nonemptyΩ := @instNonemptyProd _ _ inferInstance Rs.nonemptyΩ
  poly := fun ⟨r, ω⟩ =>
    orGatePoly ℓ (Rs.polys ω) (fun t j => r t (j.cast (Rs.length_eq ω)))

/-- Randomized `AND` gate combinator via De Morgan duality. -/
noncomputable def randAndGate {K : Type*} [Field K] {p n : ℕ} [NeZero p] (ℓ : ℕ)
    (Rs : RandPolyList K n) : RandPoly K n where
  Ω := (Fin ℓ → Fin Rs.length → Fin p) × Rs.Ω
  fintypeΩ := @instFintypeProd _ _ inferInstance Rs.fintypeΩ
  nonemptyΩ := @instNonemptyProd _ _ inferInstance Rs.nonemptyΩ
  poly := fun ⟨r, ω⟩ =>
    andGatePoly ℓ (Rs.polys ω) (fun t j => r t (j.cast (Rs.length_eq ω)))

/-- Exact `MOD_p` gate combinator (introduces zero fresh randomness and zero error). -/
noncomputable def randModPGate {K : Type*} [Field K] (p : ℕ) {n : ℕ}
    (Rs : RandPolyList K n) : RandPoly K n where
  Ω := Rs.Ω
  fintypeΩ := Rs.fintypeΩ
  nonemptyΩ := Rs.nonemptyΩ
  poly := fun ω => modPGatePoly p (Rs.polys ω)

/-- Gate-level error accounting for `randOrGate`: conditioning on `listAgree` vs `¬ listAgree`
gives error at most `1 / p^ℓ + Rs.anyErrProb fs v`. -/
lemma errProb_randOrGate_le {K : Type*} [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p] [NeZero p] (ℓ : ℕ)
    (Rs : RandPolyList K n) (fs : List ((Fin n → Bool) → Bool))
    (hlen : Rs.length = fs.length) (v : Fin n → Bool) :
    (randOrGate (p := p) ℓ Rs).errProb (fun x => (fs.map (fun f => f x)).any id) v ≤
      1 / (p : ℝ) ^ ℓ + Rs.anyErrProb fs v := by
  classical
  let := Rs.fintypeΩ
  let := Rs.nonemptyΩ
  let R_Ω := Fin ℓ → Fin Rs.length → Fin p
  let bs : List Bool := fs.map (fun f => f v)
  have hbs_len : Rs.length = bs.length := by simp [bs, hlen]
  let ys : Fin Rs.length → Bool := fun j => bs[j.cast hbs_len]
  have hany : bs.any id = decide (∃ j : Fin Rs.length, ys j = true) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, id_eq, decide_eq_true_eq, List.mem_iff_getElem]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, htrue⟩
      exact ⟨⟨i, hbs_len ▸ hi⟩, htrue⟩
    · rintro ⟨j, hj⟩
      exact ⟨ys j, ⟨j.val, hbs_len ▸ j.isLt, rfl⟩, hj⟩
  have hcard_R : Fintype.card R_Ω = (p ^ Rs.length) ^ ℓ := by
    simp [R_Ω]
  have hcR_pos : (0 : ℝ) < (Fintype.card R_Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := R_Ω)
  have hcΩ_pos : (0 : ℝ) < (Fintype.card Rs.Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Rs.Ω)
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ ℓ := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  unfold RandPoly.errProb RandPolyList.anyErrProb randOrGate
  simp only [Fintype.card_prod, Nat.cast_mul]
  let P : R_Ω → Rs.Ω → Prop := fun r ω =>
    evalBool (orGatePoly ℓ (Rs.polys ω) (fun t j => r t (j.cast (Rs.length_eq ω)))) v ≠
      boolToField K (bs.any id)
  have hcard_prod :
      (((Finset.univ : Finset (R_Ω × Rs.Ω)).filter (fun x => P x.1 x.2)).card : ℝ) =
        ∑ ω : Rs.Ω, (((Finset.univ : Finset R_Ω).filter (fun r => P r ω)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  have hsum_le :
      ∑ ω : Rs.Ω, (((Finset.univ : Finset R_Ω).filter (fun r => P r ω)).card : ℝ) ≤
        (Fintype.card Rs.Ω : ℝ) * ((Fintype.card R_Ω : ℝ) / (p : ℝ) ^ ℓ) +
          (((Finset.univ : Finset Rs.Ω).filter
            (fun ω => ¬ RandPolyList.listAgree (Rs.polys ω) fs v)).card : ℝ) *
            (Fintype.card R_Ω : ℝ) := by
    calc
      ∑ ω : Rs.Ω, (((Finset.univ : Finset R_Ω).filter (fun r => P r ω)).card : ℝ)
        ≤ ∑ ω : Rs.Ω, ((Fintype.card R_Ω : ℝ) / (p : ℝ) ^ ℓ +
            if ¬ RandPolyList.listAgree (Rs.polys ω) fs v then (Fintype.card R_Ω : ℝ) else 0) := by
          refine Finset.sum_le_sum (fun ω _ => ?_)
          by_cases hω : RandPolyList.listAgree (Rs.polys ω) fs v
          · simp only [hω, not_true_eq_false, ↓reduceIte, add_zero]
            have hlenω : (Rs.polys ω).length = bs.length := by
              rw [Rs.length_eq ω, hbs_len]
            have hagree : ∀ j : Fin (Rs.polys ω).length,
                evalBool (Rs.polys ω)[j] v = boolToField K (bs[j.cast hlenω]) := by
              have hget : ∀ (l₁ : List (MvPolynomial (Fin n) K)) (l₂ : List ((Fin n → Bool)
                  → Bool)),
                  List.Forall₂ (fun P f => evalBool P v = boolToField K (f v)) l₁ l₂ →
                  ∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
                    evalBool l₁[i] v = boolToField K (l₂[i] v) := by
                intro l₁ l₂ h
                induction h with
                | nil => intro i h1; simp at h1
                | cons hab _ ih =>
                  intro i h1 h2
                  cases i with
                  | zero => exact hab
                  | succ k => exact ih k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
              intro j
              have hj_fs : j.val < fs.length := by
                have := hω.length_eq
                omega
              simpa [bs] using hget (Rs.polys ω) fs hω j.val j.isLt hj_fs
            have hfilter_eq :
                (Finset.univ : Finset R_Ω).filter (fun r => P r ω) =
                  (Finset.univ : Finset R_Ω).filter (fun r =>
                    (1 - ∏ t : Fin ℓ,
                      (1 - (∑ j : Fin Rs.length,
                        ((r t j : ℕ) : K) * boolToField K (ys j)) ^ (p - 1))) ≠
                      boolToField K (decide (∃ j : Fin Rs.length, ys j = true))) := by
              congr 1
              ext r
              dsimp only [P]
              rw [evalBool_orGatePoly_eq ℓ (Rs.polys ω) bs hlenω v hagree, hany]
              have hsum_eq : ∀ t : Fin ℓ,
                  (∑ j : Fin (Rs.polys ω).length,
                    ((r t (j.cast (Rs.length_eq ω)) : ℕ) : K) *
                      boolToField K (bs[j.cast hlenω])) =
                  ∑ j : Fin Rs.length, ((r t j : ℕ) : K) * boolToField K (ys j) := by
                intro t
                refine Fintype.sum_equiv (finCongr (Rs.length_eq ω)) _ _ (fun j => ?_)
                rfl
              simp_rw [hsum_eq]
            rw [hfilter_eq]
            have hnat := card_orGate_err_mul_pow_le (K := K) hp ℓ ys
            have hreal :
                (((Finset.univ : Finset R_Ω).filter (fun r =>
                  (1 - ∏ t : Fin ℓ,
                    (1 - (∑ j : Fin Rs.length,
                      ((r t j : ℕ) : K) * boolToField K (ys j)) ^ (p - 1))) ≠
                    boolToField K (decide (∃ j : Fin Rs.length, ys j = true)))).card : ℝ) *
                  (p : ℝ) ^ ℓ ≤ (Fintype.card R_Ω : ℝ) := by
              rw [hcard_R]
              exact_mod_cast hnat
            exact (le_div_iff₀ hp_pos).mpr hreal
          · simp only [hω, not_false_eq_true, ↓reduceIte]
            have hle : (((Finset.univ : Finset R_Ω).filter (fun r => P r ω)).card : ℝ) ≤
                (Fintype.card R_Ω : ℝ) := by
              exact_mod_cast Finset.card_filter_le _ _
            have hnonneg : (0 : ℝ) ≤ (Fintype.card R_Ω : ℝ) / (p : ℝ) ^ ℓ := by positivity
            linarith
      _ = (Fintype.card Rs.Ω : ℝ) * ((Fintype.card R_Ω : ℝ) / (p : ℝ) ^ ℓ) +
            (((Finset.univ : Finset Rs.Ω).filter
              (fun ω => ¬ RandPolyList.listAgree (Rs.polys ω) fs v)).card : ℝ) *
              (Fintype.card R_Ω : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (((Finset.univ : Finset (R_Ω × Rs.Ω)).filter (fun x => P x.1 x.2)).card : ℝ) /
      ((Fintype.card R_Ω : ℝ) * (Fintype.card Rs.Ω : ℝ)) ≤ _
  rw [hcard_prod]
  rw [div_le_iff₀ (mul_pos hcR_pos hcΩ_pos)]
  calc
    ∑ ω : Rs.Ω, (((Finset.univ : Finset R_Ω).filter (fun r => P r ω)).card : ℝ)
      ≤ (Fintype.card Rs.Ω : ℝ) * ((Fintype.card R_Ω : ℝ) / (p : ℝ) ^ ℓ) +
          (((Finset.univ : Finset Rs.Ω).filter
            (fun ω => ¬ RandPolyList.listAgree (Rs.polys ω) fs v)).card : ℝ) *
            (Fintype.card R_Ω : ℝ) := hsum_le
    _ = (1 / (p : ℝ) ^ ℓ +
          (((Finset.univ : Finset Rs.Ω).filter
            (fun ω => ¬ RandPolyList.listAgree (Rs.polys ω) fs v)).card : ℝ) /
            (Fintype.card Rs.Ω : ℝ)) *
          ((Fintype.card R_Ω : ℝ) * (Fintype.card Rs.Ω : ℝ)) := by
        field_simp [hcΩ_pos.ne', hp_pos.ne']

/-- Gate-level error accounting for `randAndGate`: conditioning on `listAgree` vs `¬ listAgree`
gives error at most `1 / p^ℓ + Rs.anyErrProb fs v`. -/
lemma errProb_randAndGate_le {K : Type*} [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p] [NeZero p] (ℓ : ℕ)
    (Rs : RandPolyList K n) (fs : List ((Fin n → Bool) → Bool))
    (hlen : Rs.length = fs.length) (v : Fin n → Bool) :
    (randAndGate (p := p) ℓ Rs).errProb (fun x => (fs.map (fun f => f x)).all id) v ≤
      1 / (p : ℝ) ^ ℓ + Rs.anyErrProb fs v := by
  let Rs' : RandPolyList K n :=
    { Ω := Rs.Ω
      fintypeΩ := Rs.fintypeΩ
      nonemptyΩ := Rs.nonemptyΩ
      polys := fun ω => (Rs.polys ω).map (fun P => 1 - P)
      length := Rs.length
      length_eq := fun ω => by simp [Rs.length_eq ω] }
  let fs' : List ((Fin n → Bool) → Bool) := fs.map (fun f x => !(f x))
  have hgate : randAndGate (p := p) ℓ Rs = (randOrGate (p := p) ℓ Rs').map (fun P => 1 - P) := rfl
  have hfn : (fun x => (fs.map (fun f => f x)).all id) =
      (fun x => !((fs'.map (fun f => f x)).any id)) := by
    funext x
    dsimp only [fs']
    clear hlen
    induction fs with
    | nil => simp
    | cons f rest ih =>
      simp only [List.map_cons, List.all_cons, List.any_cons, id_eq, Bool.not_or,
        Bool.not_not, ih]
  have herr : Rs'.anyErrProb fs' v = Rs.anyErrProb fs v := by
    let := Rs.fintypeΩ
    unfold RandPolyList.anyErrProb
    congr 3
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not]
    simp only [RandPolyList.listAgree, Rs', fs', List.forall₂_map_left_iff,
      List.forall₂_map_right_iff, evalBool_sub, evalBool_one, boolToField_not, sub_right_inj]
  rw [hgate, hfn, RandPoly.errProb_not_eq, ← herr]
  exact errProb_randOrGate_le hp ℓ Rs' fs' (by simp [Rs', fs', hlen]) v

/-- Gate-level error accounting for `randModPGate`: zero additional error beyond child errors. -/
lemma errProb_randModPGate_le {K : Type*} [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [CharP K p]
    (Rs : RandPolyList K n) (fs : List ((Fin n → Bool) → Bool))
    (v : Fin n → Bool) :
    (randModPGate p Rs).errProb
        (fun x => decide (¬ p ∣ (fs.map (fun f => f x)).countP id)) v ≤
      Rs.anyErrProb fs v := by
  let := Rs.fintypeΩ
  unfold RandPoly.errProb RandPolyList.anyErrProb randModPGate
  dsimp only
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    intro hagree
    have hagree' : List.Forall₂ (fun P b => evalBool P v = boolToField K b)
        (Rs.polys ω) (fs.map (fun f => f v)) := by
      rw [List.forall₂_map_right_iff]
      exact hagree
    exact hω (evalBool_modPGatePoly_eq hp (Rs.polys ω) (fs.map (fun f => f v)) v hagree'))

/-! ## Section 8: Structural Razborov–Smolensky Approximation for `AC⁰[p]` Formulas -/

/-- Recursive Razborov–Smolensky randomized polynomial construction for an unbounded-fan-in
`AC⁰[p]` formula with per-gate repetition parameter `ℓ`. -/
noncomputable def approxFormula (K : Type*) [Field K] {p n : ℕ} [NeZero p] (ℓ : ℕ) :
    AC0pFormula p n → RandPoly K n
  | .var i => RandPoly.deterministic (MvPolynomial.X i)
  | .const b => RandPoly.deterministic (MvPolynomial.C (boolToField K b))
  | .not φ => (approxFormula K ℓ φ).map (fun P => 1 - P)
  | .or cs => randOrGate (p := p) ℓ (RandPolyList.ofList (cs.map (approxFormula K ℓ)))
  | .and cs => randAndGate (p := p) ℓ (RandPolyList.ofList (cs.map (approxFormula K ℓ)))
  | .modP cs => randModPGate p (RandPolyList.ofList (cs.map (approxFormula K ℓ)))

/-- Degree bound for `approxFormula`: every polynomial in the support has total degree
at most `(ℓ * (p - 1)) ^ φ.depth`. -/
lemma approxFormula_degree_le (K : Type*) [Field K] {p n : ℕ}
    (hp : Nat.Prime p) [NeZero p] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (φ : AC0pFormula p n) (ω : (approxFormula K ℓ φ).Ω) :
    ((approxFormula K ℓ φ).poly ω).totalDegree ≤ (ℓ * (p - 1)) ^ φ.depth := by
  have hbase : 1 ≤ ℓ * (p - 1) := by
    have hp1 : 1 ≤ p - 1 := by
      have := hp.two_le
      omega
    exact Nat.mul_pos hℓ hp1
  suffices ∀ s (φ : AC0pFormula p n), φ.size ≤ s →
      ∀ (ω : (approxFormula K ℓ φ).Ω),
        ((approxFormula K ℓ φ).poly ω).totalDegree ≤ (ℓ * (p - 1)) ^ φ.depth from
    this φ.size φ le_rfl ω
  intro s
  induction s with
  | zero =>
    intro φ hφ
    have := φ.one_le_size
    omega
  | succ s ih =>
    intro φ hφ
    cases φ with
    | var i =>
      rw [approxFormula]
      intro ω
      simp [RandPoly.deterministic, AC0pFormula.depth]
    | const b =>
      rw [approxFormula]
      intro ω
      simp [RandPoly.deterministic, AC0pFormula.depth]
    | not ψ =>
      rw [approxFormula]
      intro ω
      simp only [RandPoly.map, AC0pFormula.depth]
      have hψ : ψ.size ≤ s := by
        simp [AC0pFormula.size] at hφ
        omega
      exact totalDegree_one_sub_le _ _ (ih ψ hψ ω)
    | or cs =>
      rw [approxFormula]
      rintro ⟨r, ω'⟩
      have hchildren : ∀ R ∈ cs.map (approxFormula K ℓ), ∀ ωc,
          (R.poly ωc).totalDegree ≤ (ℓ * (p - 1)) ^ ((cs.map AC0pFormula.depth).foldr max 0) := by
        intro R hR ωc
        rcases List.mem_map.mp hR with ⟨c, hc, rfl⟩
        have hc_sz : c.size ≤ s := by
          have hmem : c.size ∈ cs.map AC0pFormula.size := List.mem_map_of_mem hc
          have hle : c.size ≤ (cs.map AC0pFormula.size).sum := List.le_sum_of_mem hmem
          simp [AC0pFormula.size] at hφ
          omega
        exact (ih c hc_sz ωc).trans
          (Nat.pow_le_pow_right hbase (AC0pFormula.depth_le_of_mem_children hc))
      simp only [randOrGate, AC0pFormula.depth]
      calc
        (orGatePoly ℓ _ _).totalDegree
            ≤ ℓ * (p - 1) * (ℓ * (p - 1)) ^ ((cs.map AC0pFormula.depth).foldr max 0) := by
              apply totalDegree_orGatePoly_le
              exact RandPolyList.totalDegree_ofList_le _ _ hchildren ω'
        _ = (ℓ * (p - 1)) ^ (1 + (cs.map AC0pFormula.depth).foldr max 0) := by
              rw [pow_add, pow_one]
    | and cs =>
      rw [approxFormula]
      rintro ⟨r, ω'⟩
      have hchildren : ∀ R ∈ cs.map (approxFormula K ℓ), ∀ ωc,
          (R.poly ωc).totalDegree ≤ (ℓ * (p - 1)) ^ ((cs.map AC0pFormula.depth).foldr max 0) := by
        intro R hR ωc
        rcases List.mem_map.mp hR with ⟨c, hc, rfl⟩
        have hc_sz : c.size ≤ s := by
          have hmem : c.size ∈ cs.map AC0pFormula.size := List.mem_map_of_mem hc
          have hle : c.size ≤ (cs.map AC0pFormula.size).sum := List.le_sum_of_mem hmem
          simp [AC0pFormula.size] at hφ
          omega
        exact (ih c hc_sz ωc).trans
          (Nat.pow_le_pow_right hbase (AC0pFormula.depth_le_of_mem_children hc))
      simp only [randAndGate, AC0pFormula.depth]
      calc
        (andGatePoly ℓ _ _).totalDegree
            ≤ ℓ * (p - 1) * (ℓ * (p - 1)) ^ ((cs.map AC0pFormula.depth).foldr max 0) := by
              apply totalDegree_andGatePoly_le
              exact RandPolyList.totalDegree_ofList_le _ _ hchildren ω'
        _ = (ℓ * (p - 1)) ^ (1 + (cs.map AC0pFormula.depth).foldr max 0) := by
              rw [pow_add, pow_one]
    | modP cs =>
      rw [approxFormula]
      intro ω
      have hchildren : ∀ R ∈ cs.map (approxFormula K ℓ), ∀ ωc,
          (R.poly ωc).totalDegree ≤ (ℓ * (p - 1)) ^ ((cs.map AC0pFormula.depth).foldr max 0) := by
        intro R hR ωc
        rcases List.mem_map.mp hR with ⟨c, hc, rfl⟩
        have hc_sz : c.size ≤ s := by
          have hmem : c.size ∈ cs.map AC0pFormula.size := List.mem_map_of_mem hc
          have hle : c.size ≤ (cs.map AC0pFormula.size).sum := List.le_sum_of_mem hmem
          simp [AC0pFormula.size] at hφ
          omega
        exact (ih c hc_sz ωc).trans
          (Nat.pow_le_pow_right hbase (AC0pFormula.depth_le_of_mem_children hc))
      simp only [randModPGate, AC0pFormula.depth]
      calc
        (modPGatePoly p _).totalDegree
            ≤ (p - 1) * (ℓ * (p - 1)) ^ ((cs.map AC0pFormula.depth).foldr max 0) := by
              apply totalDegree_modPGatePoly_le
              exact RandPolyList.totalDegree_ofList_le _ _ hchildren ω
        _ ≤ ℓ * (p - 1) * (ℓ * (p - 1)) ^ ((cs.map AC0pFormula.depth).foldr max 0) := by
              exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hℓ)
        _ = (ℓ * (p - 1)) ^ (1 + (cs.map AC0pFormula.depth).foldr max 0) := by
              rw [pow_add, pow_one]

end PaperLib.Computability.Circuit.RazborovSmolenskyAllPrimes
