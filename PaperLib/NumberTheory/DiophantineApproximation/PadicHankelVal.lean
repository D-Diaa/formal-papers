module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.NumberTheory.Padics.PadicValRat
import TauCeti.NumberTheory.Transcendental.Baker.Delta
import TauCeti.RingTheory.Binomial

/-!
# $p$-Adic Mahler Binomial-Determinant and Perturbed Minor Valuation Theorem

Elementary rational $p$-adic valuation bound for Baker–Mahler interpolation determinants in
$\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$: (1) Pólya's theorem and $p$-adic integrality of
`binomPoly m`, (2) Mahler truncated-power congruence `u^w ≡ mahlerPow z w (x/c) n (mod p^n)` from
`u^c ≡ z^x (mod p^n)`, (3) perturbed minor valuation lower bound `v_p(det M) ≥ ν(choose(N,2) - ∑ k)`
whenever `n ≥ ν N` and `det M ≠ 0`.

## Main declarations

- `IsPadicInt`, `binomPoly`, `existsUnique_fin_binomPoly`, `isPadicInt_eval_binomPoly`.
- `PadicCongr`, `mahlerPow`, `padicCongr_of_pow_padicCongr`, `padicCongr_zpow_mahlerPow`.
- `interpMatrix`, `padicCongr_mahlerMinor_det`, `padicValRat_interp_det_ge`.
-/

@[expose] public section

open Polynomial Finset
open scoped Matrix

namespace NumberTheory.DiophantineApproximation.PadicHankelVal

/-! ### 1. $p$-Adic Integrality and the Mahler Binomial Basis -/

/-- A rational `t : ℚ` is $p$-integral (`t ∈ ℤ_(p)`) when `p` does not divide `t.den`. -/
def IsPadicInt (p : ℕ) (t : ℚ) : Prop := ¬ p ∣ t.den

/-- Definitional unfolding of `IsPadicInt`. -/
theorem isPadicInt_def (p : ℕ) (t : ℚ) : IsPadicInt p t ↔ ¬ p ∣ t.den := Iff.rfl

private theorem cast_ne_zero_of_not_dvd {p b : ℕ} (hb : ¬ p ∣ b) : (b : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr fun h0 ↦ hb (h0 ▸ dvd_zero p)

private theorem isPadicInt_iff_exists_div {p : ℕ} {t : ℚ} :
    IsPadicInt p t ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ t = (a : ℚ) / (b : ℚ) := by
  refine ⟨fun ht ↦ ⟨t.num, t.den, ht, (Rat.num_div_den t).symm⟩, fun ⟨a, b, hnb, hdiv⟩ ↦ ?_⟩
  have hmulQ := (div_eq_div_iff (Nat.cast_ne_zero.mpr t.den_nz)
    (cast_ne_zero_of_not_dvd hnb)).mp ((Rat.num_div_den t).trans hdiv)
  have hmulZ : t.num * (b : ℤ) = a * (t.den : ℤ) := by exact_mod_cast hmulQ
  have hna : t.num.natAbs * b = a.natAbs * t.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmulZ
  exact fun hp_den ↦ hnb (hp_den.trans (t.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith⟩))

/-- Zero is $p$-integral for every prime $p$. -/
@[scoped simp]
theorem isPadicInt_zero {p : ℕ} (hp : p.Prime) : IsPadicInt p 0 := hp.not_dvd_one

/-- One is $p$-integral for every prime $p$. -/
@[scoped simp]
theorem isPadicInt_one {p : ℕ} (hp : p.Prime) : IsPadicInt p 1 := hp.not_dvd_one

/-- Every integer cast to `ℚ` is $p$-integral for every prime $p$. -/
@[scoped simp]
theorem isPadicInt_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) : IsPadicInt p (z : ℚ) := hp.not_dvd_one

/-- Every natural number cast to `ℚ` is $p$-integral for every prime $p$. -/
@[scoped simp]
theorem isPadicInt_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPadicInt p (n : ℚ) := hp.not_dvd_one

/-- Negation preserves $p$-integrality. -/
theorem IsPadicInt.neg {p : ℕ} {t : ℚ} (ht : IsPadicInt p t) : IsPadicInt p (-t) := ht

/-- Addition preserves $p$-integrality for a prime $p$. -/
theorem IsPadicInt.add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPadicInt p x) (hy : IsPadicInt p y) : IsPadicInt p (x + y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := isPadicInt_iff_exists_div.mp hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := isPadicInt_iff_exists_div.mp hy
  refine isPadicInt_iff_exists_div.mpr ⟨a₁ * (b₂ : ℤ) + (b₁ : ℤ) * a₂, b₁ * b₂,
    fun hdvd ↦ (hp.dvd_mul.mp hdvd).elim hb₁ hb₂, ?_⟩
  simpa [Int.cast_add, Int.cast_mul, Nat.cast_mul] using
    div_add_div (a₁ : ℚ) (a₂ : ℚ) (cast_ne_zero_of_not_dvd hb₁) (cast_ne_zero_of_not_dvd hb₂)

/-- Subtraction preserves $p$-integrality for a prime $p$. -/
theorem IsPadicInt.sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPadicInt p x)
    (hy : IsPadicInt p y) : IsPadicInt p (x - y) := sub_eq_add_neg x y ▸ hx.add hp hy.neg

/-- Multiplication preserves $p$-integrality for a prime $p$. -/
theorem IsPadicInt.mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPadicInt p x) (hy : IsPadicInt p y) : IsPadicInt p (x * y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := isPadicInt_iff_exists_div.mp hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := isPadicInt_iff_exists_div.mp hy
  refine isPadicInt_iff_exists_div.mpr ⟨a₁ * a₂, b₁ * b₂,
    fun hdvd ↦ (hp.dvd_mul.mp hdvd).elim hb₁ hb₂, ?_⟩
  simpa [Int.cast_mul, Nat.cast_mul] using div_mul_div_comm (a₁ : ℚ) (b₁ : ℚ) (a₂ : ℚ) (b₂ : ℚ)

/-- Natural-number powers preserve $p$-integrality for a prime $p$. -/
theorem IsPadicInt.pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPadicInt p x) (k : ℕ) :
    IsPadicInt p (x ^ k) :=
  Nat.rec (isPadicInt_one hp) (fun k ih ↦ pow_succ x k ▸ ih.mul hp hx) k

private theorem isPadicInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPadicInt p (f i)) : IsPadicInt p (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isPadicInt_zero hp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add hp (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private theorem isPadicInt_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPadicInt p (f i)) : IsPadicInt p (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isPadicInt_one hp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul hp (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private theorem isPadicInt_matrix_det {n : Type*} [DecidableEq n] [Fintype n] {p : ℕ}
    (hp : p.Prime) (A : Matrix n n ℚ) (hA : ∀ i j, IsPadicInt p (A i j)) :
    IsPadicInt p A.det := by
  rw [Matrix.det_apply]
  refine isPadicInt_sum hp Finset.univ _ fun σ _ ↦ ?_
  simpa only [Units.smul_def, zsmul_eq_mul] using (isPadicInt_intCast hp _).mul hp
    (isPadicInt_prod hp Finset.univ _ fun i _ ↦ hA (σ i) i)

/-- A fraction `x / c` (`x : ℤ`, `Nat.Coprime p c`) is $p$-integral. -/
theorem isPadicInt_div_of_coprime {p c : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p c) (x : ℤ) :
    IsPadicInt p ((x : ℚ) / (c : ℚ)) :=
  isPadicInt_iff_exists_div.mpr ⟨x, c, hp.coprime_iff_not_dvd.mp hcop, rfl⟩

/-- Every $p$-integral rational number has nonnegative $p$-adic valuation. -/
theorem IsPadicInt.padicValRat_nonneg {p : ℕ} {t : ℚ} (ht : IsPadicInt p t) :
    0 ≤ padicValRat p t := by
  rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd ht, Nat.cast_zero, sub_zero]
  exact Nat.cast_nonneg _

private theorem eval_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Polynomial.eval_add, Finset.sum_cons, ih]

/-- The falling-factorial Mahler binomial polynomial $\binom{X}{m} \in \mathbb{Q}[X]$. -/
noncomputable def binomPoly (m : ℕ) : ℚ[X] := Ring.choose Polynomial.X m

/-- Definitional unfolding of `binomPoly`. -/
theorem binomPoly_def (m : ℕ) : binomPoly m = Ring.choose Polynomial.X m := rfl

/-- At degree `0`, `binomPoly 0 = 1`. -/
@[scoped simp]
theorem binomPoly_zero : binomPoly 0 = 1 := Ring.choose_zero_right Polynomial.X

/-- At degree `1`, `binomPoly 1 = X`. -/
@[scoped simp]
theorem binomPoly_one : binomPoly 1 = Polynomial.X := Ring.choose_one_right Polynomial.X

/-- Evaluating `binomPoly m` at `t : ℚ` computes `Ring.choose t m`. -/
@[scoped simp]
theorem eval_binomPoly_eq_choose (m : ℕ) (t : ℚ) : (binomPoly m).eval t = Ring.choose t m := by
  simpa [binomPoly] using Ring.map_choose (Polynomial.evalRingHom t) Polynomial.X m

/-- Evaluating `binomPoly m` at `(n : ℚ)` yields `(n.choose m : ℚ)`. -/
theorem eval_binomPoly_natCast (m n : ℕ) : (binomPoly m).eval (n : ℚ) = (n.choose m : ℚ) := by
  rw [eval_binomPoly_eq_choose, Ring.choose_natCast]

/-- Evaluating `binomPoly m` at any integer `(n : ℚ)` produces an integer cast. -/
theorem eval_binomPoly_intCast_mem_int (m : ℕ) (n : ℤ) :
    ∃ z : ℤ, (binomPoly m).eval (n : ℚ) = (z : ℚ) :=
  ⟨Ring.choose n m, by rw [eval_binomPoly_eq_choose, TauCeti.Ring.choose_intCast]⟩

/-- `Ring.multichoose (X + 1) k` equals `(binomPoly k).comp (X + k)`. -/
theorem multichoose_eq_binomPoly_comp (k : ℕ) :
    Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k =
      (binomPoly k).comp (Polynomial.X + (k : ℚ[X])) := by
  let φ : ℚ[X] →+* ℚ[X] := Polynomial.compRingHom (Polynomial.X + (k : ℚ[X]))
  have hcomp : (binomPoly k).comp (Polynomial.X + (k : ℚ[X])) =
      Ring.choose (Polynomial.X + (k : ℚ[X])) k := by
    simpa [binomPoly, φ] using Ring.map_choose φ (Polynomial.X : ℚ[X]) k
  rw [hcomp, Ring.multichoose_eq]
  congr 1
  ring

/-- Evaluating `Ring.multichoose (X + 1) k` at `(n : ℚ)` gives `((n + k).choose k : ℚ)`. -/
theorem eval_multichoose_natCast (k n : ℕ) :
    (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).eval (n : ℚ) = ((n + k).choose k : ℚ) := by
  rw [multichoose_eq_binomPoly_comp, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast, ← Nat.cast_add, eval_binomPoly_natCast]

/-- Evaluating `Ring.multichoose (X + 1) k` at `(n : ℚ)` (`n : ℤ`) gives `Int.multichoose`. -/
theorem eval_multichoose_intCast (k : ℕ) (n : ℤ) :
    (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).eval (n : ℚ) =
      (Int.multichoose (n + 1) k : ℚ) := by
  have h1 := Ring.map_multichoose (Polynomial.evalRingHom (n : ℚ)) (Polynomial.X + 1 : ℚ[X]) k
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one] at h1
  have h2 := Ring.map_multichoose (Int.castRingHom ℚ) (n + 1) k
  simp only [_root_.eq_intCast, Int.cast_add, Int.cast_one] at h2
  exact h1.trans h2.symm

/-- The natural degree of `binomPoly m` is `m`. -/
@[scoped simp]
theorem natDegree_binomPoly (m : ℕ) : (binomPoly m).natDegree = m := by
  have hdeg_mc : (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) m).natDegree = m :=
    TauCeti.natDegree_multichoose_X_add_one m
  have hdeg_lin : (Polynomial.X + (m : ℚ[X])).natDegree = 1 := by
    rw [← Polynomial.C_eq_natCast]
    exact Polynomial.natDegree_X_add_C (m : ℚ)
  rwa [multichoose_eq_binomPoly_comp, Polynomial.natDegree_comp, hdeg_lin, mul_one] at hdeg_mc

/-- Forward difference `(binomPoly (r + 1)).comp (X + 1) - binomPoly (r + 1) = binomPoly r`. -/
theorem sub_comp_add_one_binomPoly (r : ℕ) :
    (binomPoly (r + 1)).comp (Polynomial.X + 1) - binomPoly (r + 1) = binomPoly r := by
  let φ : ℚ[X] →+* ℚ[X] := Polynomial.compRingHom (Polynomial.X + 1 : ℚ[X])
  have hcomp : (binomPoly (r + 1)).comp (Polynomial.X + 1) =
      Ring.choose (Polynomial.X + 1 : ℚ[X]) (r + 1) := by
    simpa [binomPoly, φ] using Ring.map_choose φ (Polynomial.X : ℚ[X]) (r + 1)
  rw [hcomp, binomPoly, binomPoly, Ring.choose_succ_succ]
  abel

/-- **Pólya's Theorem (Existence)**: every degree-`≤ d` polynomial `P : ℚ[X]` taking integer values
on `ℕ` is a `ℤ`-linear combination of `binomPoly 0, …, binomPoly d`. -/
theorem exists_int_sum_binomPoly {d : ℕ} {P : ℚ[X]} (hdeg : P.natDegree ≤ d)
    (hval : ∀ n : ℕ, ∃ z : ℤ, P.eval (n : ℚ) = (z : ℚ)) :
    ∃ c : ℕ → ℤ, P = ∑ r ∈ Finset.range (d + 1), (c r : ℚ) • binomPoly r := by
  choose g hg using hval
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_sum_mul_choose_eq d g
  let Q : ℚ[X] := ∑ r ∈ Finset.range (d + 1), (c r : ℚ) • binomPoly r
  have hQ_deg : Q.natDegree ≤ d := (Polynomial.natDegree_sum_le _ _).trans
    (Finset.sup_le fun r hr ↦ (Polynomial.natDegree_smul_le _ _).trans
      ((natDegree_binomPoly r).le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))))
  have heval_zero : ∀ j : Fin (d + 1), (P - Q).eval ((j.1 : ℕ) : ℚ) = 0 := fun j ↦ by
    have hterms : Q.eval ((j.1 : ℕ) : ℚ) =
        ∑ r ∈ Finset.range (d + 1), (c r : ℚ) * ((j.1.choose r : ℕ) : ℚ) :=
      (eval_sum_finset _ _ _).trans (Finset.sum_congr rfl fun r _ ↦ by
        rw [Polynomial.eval_smul, smul_eq_mul, eval_binomPoly_natCast])
    rw [Polynomial.eval_sub, hg j.1, hterms, show ∑ r ∈ Finset.range (d + 1),
      (c r : ℚ) * ((j.1.choose r : ℕ) : ℚ) = (g j.1 : ℚ) by
      exact_mod_cast hc j.1 (Nat.lt_succ_iff.mp j.2), sub_self]
  have hdiff_deg : (P - Q).natDegree < Fintype.card (Fin (d + 1)) :=
    ((Polynomial.natDegree_sub_le P Q).trans (max_le hdeg hQ_deg)).trans_lt (by simp)
  exact ⟨c, sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)) heval_zero hdiff_deg)⟩

/-- **Linear Independence of the Mahler Binomial Basis** up to degree `d`. -/
theorem binomPoly_sum_eq_iff {d : ℕ} (a b : ℕ → ℚ) :
    ∑ r ∈ Finset.range (d + 1), a r • binomPoly r =
        ∑ r ∈ Finset.range (d + 1), b r • binomPoly r ↔ ∀ r ≤ d, a r = b r := by
  refine ⟨fun heq r hr ↦ ?_, fun h ↦ Finset.sum_congr rfl fun r hr ↦ by
    rw [h r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]⟩
  induction r using Nat.strong_induction_on with
  | ind j ih =>
    have heval := congrArg (Polynomial.eval (j : ℚ)) heq
    rw [eval_sum_finset, eval_sum_finset] at heval
    have hsplit : ∀ f : ℕ → ℚ, ∑ k ∈ Finset.range (d + 1), (f k • binomPoly k).eval (j : ℚ) =
        (∑ k ∈ Finset.range j, f k * (j.choose k : ℚ)) + f j := fun f ↦ by
      have h1 : ∑ k ∈ Finset.range (d + 1), (f k • binomPoly k).eval (j : ℚ) =
          ∑ k ∈ Finset.range (d + 1), f k * (j.choose k : ℚ) := Finset.sum_congr rfl fun k _ ↦ by
        rw [Polynomial.eval_smul, smul_eq_mul, eval_binomPoly_natCast]
      rw [h1, ← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ d + 1))]
      · rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
      · intro k _ hk_not
        rw [Nat.choose_eq_zero_of_lt (not_lt.mp (Finset.mem_range.not.mp hk_not)),
          Nat.cast_zero, mul_zero]
    rw [hsplit a, hsplit b] at heval
    have hprev : ∑ k ∈ Finset.range j, a k * (j.choose k : ℚ) =
        ∑ k ∈ Finset.range j, b k * (j.choose k : ℚ) := Finset.sum_congr rfl fun k hk ↦ by
      rw [ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).le.trans hr)]
    linarith

/-- **Pólya's Theorem (Existence and Uniqueness)** in the basis `binomPoly 0, …, binomPoly d`. -/
theorem existsUnique_fin_binomPoly {d : ℕ} {P : ℚ[X]} (hdeg : P.natDegree ≤ d)
    (hval : ∀ n : ℕ, ∃ z : ℤ, P.eval (n : ℚ) = (z : ℚ)) :
    ∃! c : Fin (d + 1) → ℤ, P = ∑ r : Fin (d + 1), (c r : ℚ) • binomPoly r.1 := by
  obtain ⟨c₀, hc₀⟩ := exists_int_sum_binomPoly hdeg hval
  refine ⟨fun r ↦ c₀ r.1,
    hc₀.trans (Fin.sum_univ_eq_sum_range (fun r ↦ (c₀ r : ℚ) • binomPoly r) (d + 1)).symm,
    fun c₁ hc₁ ↦ funext fun r ↦ ?_⟩
  let a : ℕ → ℚ := fun k ↦ if hk : k < d + 1 then (c₁ ⟨k, hk⟩ : ℚ) else 0
  have ha_sum : ∑ k ∈ Finset.range (d + 1), a k • binomPoly k =
      ∑ k : Fin (d + 1), (c₁ k : ℚ) • binomPoly k.1 :=
    (Fin.sum_univ_eq_sum_range _ (d + 1)).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by simp only [a, k.isLt, ↓reduceDIte])
  have hr_eq := (binomPoly_sum_eq_iff a (fun k ↦ (c₀ k : ℚ))).mp (by rw [ha_sum, ← hc₁, hc₀])
    r.1 (Nat.lt_succ_iff.mp r.2)
  simp only [a, r.isLt, ↓reduceDIte] at hr_eq
  exact Int.cast_injective hr_eq

private theorem eval_binomPoly_eq_prod_div_factorial (m : ℕ) (t : ℚ) :
    (binomPoly m).eval t = (∏ j ∈ Finset.range m, (t - (j : ℚ))) / (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Ring.choose_smul_choose (R := ℚ) t (n := m + 1) (k := m) (Nat.le_succ m)
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
      nsmul_eq_mul] at h
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [eval_binomPoly_eq_choose] at ih ⊢
    rw [(eq_div_iff hm1).mpr (by linarith : Ring.choose t (m + 1) * (m + 1 : ℕ) =
      (t - (m : ℚ)) * Ring.choose t m), ih, Finset.prod_range_succ, Nat.factorial_succ,
      Nat.cast_mul]
    field_simp [hm1, hmf]

private theorem prod_sub_eq_descFactorial (m n : ℕ) :
    ∏ j ∈ Finset.range m, ((n : ℤ) - (j : ℤ)) = (n.descFactorial m : ℤ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases hnk : n < k
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnk, mul_zero, Nat.cast_zero, zero_mul]
    · rw [Nat.cast_mul, Nat.cast_sub (Nat.not_lt.mp hnk), mul_comm]

private theorem dvd_prod_sub_prod {ι : Type*} (s : Finset ι) (M : ℤ) (f g : ι → ℤ)
    (hfg : ∀ i ∈ s, M ∣ f i - g i) : M ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, show f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
      (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) by ring]
    exact dvd_add ((hfg a (Finset.mem_cons_self a s)).mul_right _)
      ((ih fun b hb ↦ hfg b (Finset.mem_cons_of_mem hb)).mul_left _)

/-- **$p$-Adic Integrality of Falling Binomial Evaluations** on $\mathbb{Z}_{(p)}$. -/
theorem isPadicInt_eval_binomPoly {p : ℕ} (hp : p.Prime) (m : ℕ) {t : ℚ}
    (ht : IsPadicInt p t) : IsPadicInt p ((binomPoly m).eval t) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let K : ℕ := multiplicity p m.factorial
  let M : ℤ := (p : ℤ) ^ K
  have hM_pos : 0 < M := pow_pos (Int.natCast_pos.mpr hp.pos) K
  have hcop_b : Nat.Coprime t.den (p ^ K) := (hp.coprime_iff_not_dvd.mpr ht).symm.pow_right K
  let u : ℤ := Nat.gcdA t.den (p ^ K)
  let v : ℤ := Nat.gcdB t.den (p ^ K)
  have huv : (t.den : ℤ) * u + M * v = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab t.den (p ^ K)
    rwa [hcop_b.gcd_eq_one, Nat.cast_one, Nat.cast_pow, eq_comm] at hgcd
  let n : ℕ := ((t.num * u) % M).toNat
  have hnZ : (n : ℤ) = (t.num * u) % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hM_pos.ne')
  have hdvd_bn : M ∣ t.num - (t.den : ℤ) * (n : ℤ) := by
    have hq₁ : t.num * u - (n : ℤ) = M * ((t.num * u) / M) := by
      linarith [hnZ, Int.mul_ediv_add_emod (t.num * u) M]
    refine ⟨t.num * v + (t.den : ℤ) * ((t.num * u) / M), ?_⟩
    calc t.num - (t.den : ℤ) * (n : ℤ)
        = t.num * ((t.den : ℤ) * u + M * v) - (t.den : ℤ) * (n : ℤ) := by rw [huv, mul_one]
      _ = t.num * M * v + (t.den : ℤ) * (t.num * u - (n : ℤ)) := by ring
      _ = M * (t.num * v + (t.den : ℤ) * ((t.num * u) / M)) := by
          rw [hq₁]
          ring
  let Pt : ℤ := ∏ j ∈ Finset.range m, (t.num - (t.den : ℤ) * (j : ℤ))
  let Pn : ℤ := ∏ j ∈ Finset.range m, ((t.den : ℤ) * (n : ℤ) - (t.den : ℤ) * (j : ℤ))
  have hdvd_diff : M ∣ Pt - Pn := dvd_prod_sub_prod (Finset.range m) M _ _ fun j _ ↦ by
    simpa only [sub_sub_sub_cancel_right] using hdvd_bn
  have hPn_eq : Pn = (t.den : ℤ) ^ m * (n.descFactorial m : ℤ) := by
    have hfac : Pn = (∏ _j ∈ Finset.range m, (t.den : ℤ)) *
        ∏ j ∈ Finset.range m, ((n : ℤ) - (j : ℤ)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (mul_sub (t.den : ℤ) (n : ℤ) (j : ℤ)).symm
    rw [hfac, Finset.prod_const, Finset.card_range, prod_sub_eq_descFactorial]
  have hdvd_mf : p ^ K ∣ m.factorial := pow_multiplicity_dvd p m.factorial
  have hdvd_Pn : M ∣ Pn := by
    rw [hPn_eq, Nat.descFactorial_eq_factorial_mul_choose]
    exact ((by simpa [M] using Int.natCast_dvd_natCast.mpr hdvd_mf :
      M ∣ (m.factorial : ℤ)).mul_right (n.choose m : ℤ)).mul_left ((t.den : ℤ) ^ m)
  obtain ⟨z, hz⟩ : M ∣ Pt := sub_add_cancel Pt Pn ▸ dvd_add hdvd_diff hdvd_Pn
  let qf : ℕ := m.factorial / p ^ K
  have hmf_eq : p ^ K * qf = m.factorial := Nat.mul_div_cancel' hdvd_mf
  have hnqf : ¬ p ∣ qf := fun ⟨r, hr⟩ ↦ by
    have hdvd_succ : p ^ (K + 1) ∣ p ^ K * qf := ⟨r, by rw [hr, pow_succ, mul_assoc]⟩
    rw [hmf_eq] at hdvd_succ
    exact pow_succ_multiplicity_not_dvd (p := p) m.factorial_ne_zero hdvd_succ
  refine isPadicInt_iff_exists_div.mpr ⟨z, t.den ^ m * qf, fun hdvd_prod ↦
    (hp.dvd_mul.mp hdvd_prod).elim (fun hbm ↦ ht (hp.dvd_of_dvd_pow hbm)) hnqf, ?_⟩
  rw [eval_binomPoly_eq_prod_div_factorial]
  let a : ℤ := t.num
  let b : ℕ := t.den
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_pos.ne'
  have hpKQ : ((p : ℚ) ^ K) ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hqfQ : (qf : ℚ) ≠ 0 := fun h0 ↦
    m.factorial_ne_zero (by rw [← hmf_eq, Nat.cast_eq_zero.mp h0, mul_zero])
  have hterm : ∀ j : ℕ, t - (j : ℚ) = ((a - (b : ℤ) * (j : ℤ) : ℤ) : ℚ) / (b : ℚ) := fun j ↦ by
    rw [← Rat.num_div_den t]
    push_cast [a, b]
    field_simp [hbQ]
  simp_rw [hterm]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← Int.cast_prod,
    show (∏ x ∈ Finset.range m, (a - (b : ℤ) * (x : ℤ))) = Pt from rfl, div_div, hz, ← hmf_eq]
  push_cast [M, b]
  field_simp [hbQ, hpKQ, hqfQ]

/-- Integral Mahler expansion of `(Ring.multichoose (X + 1) k).comp (C c * X) * binomPoly m`. -/
theorem exists_int_multichoose_mul_binomPoly (c : ℤ) (k m : ℕ) :
    ∃ d : ℕ → ℤ, (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).comp
      (Polynomial.C (c : ℚ) * Polynomial.X) * binomPoly m =
        ∑ r ∈ Finset.range (k + m + 1), (d r : ℚ) • binomPoly r := by
  have hlin : (Polynomial.C (c : ℚ) * Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
  have hdeg : ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).comp
      (Polynomial.C (c : ℚ) * Polynomial.X) * binomPoly m).natDegree ≤ k + m := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_comp, natDegree_binomPoly, TauCeti.natDegree_multichoose_X_add_one]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left k hlin) m).trans_eq (by omega)
  refine exists_int_sum_binomPoly hdeg fun n ↦
    ⟨Int.multichoose (c * (n : ℤ) + 1) k * (n.choose m : ℤ), ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X,
    eval_binomPoly_natCast]
  rw [← Int.cast_natCast n, ← Int.cast_mul, eval_multichoose_intCast,
    ← Int.cast_natCast (n.choose m), ← Int.cast_mul]

/-! ### 2. Congruence Modulo $p^n$ in $\mathbb{Z}_{(p)}$ and Mahler Truncated Powers -/

/-- Congruence modulo $p^n$ on $\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$. -/
def PadicCongr (p n : ℕ) (x y : ℚ) : Prop :=
  IsPadicInt p (x - y) ∧ (x = y ∨ (n : ℤ) ≤ padicValRat p (x - y))

/-- Definitional unfolding of `PadicCongr`. -/
theorem padicCongr_def (p n : ℕ) (x y : ℚ) :
    PadicCongr p n x y ↔ IsPadicInt p (x - y) ∧ (x = y ∨ (n : ℤ) ≤ padicValRat p (x - y)) := Iff.rfl

private theorem padicCongr_iff_exists_div {p n : ℕ} (hp : p.Prime) {x y : ℚ} :
    PadicCongr p n x y ↔
      ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x - y = ((p : ℚ) ^ n * (a : ℚ)) / (b : ℚ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨hint, hdisj⟩
    by_cases hxy : x = y
    · exact ⟨0, 1, hp.not_dvd_one, by simp [hxy]⟩
    · let q : ℚ := x - y
      have hval_eq : padicValRat p q = (padicValInt p q.num : ℤ) := by
        rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hint, Nat.cast_zero, sub_zero]
      obtain ⟨a, ha⟩ := (padicValInt_dvd_iff n q.num).mpr
        (Or.inr (by exact_mod_cast (hval_eq ▸ hdisj.resolve_left hxy)))
      exact ⟨a, q.den, hint, by
        simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ha] using (Rat.num_div_den q).symm⟩
  · rintro ⟨a, b, hnb, hdiv⟩
    refine ⟨isPadicInt_iff_exists_div.mpr ⟨(p : ℤ) ^ n * a, b, hnb,
      by simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hdiv⟩, ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [Int.cast_zero, mul_zero, zero_div] at hdiv
      exact Or.inl (sub_eq_zero.mp hdiv)
    · right
      have hp0 : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero)
      have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
      rw [hdiv, padicValRat.div (mul_ne_zero hp0 haQ) (cast_ne_zero_of_not_dvd hnb),
        padicValRat.mul hp0 haQ, padicValRat.pow, padicValRat.self hp.one_lt, mul_one,
        padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnb, Nat.cast_zero, sub_zero,
        padicValRat.of_int]
      linarith [Nat.cast_nonneg (α := ℤ) (padicValInt p a)]

/-- Reflexivity of `PadicCongr` for any prime `p`. -/
theorem padicCongr_refl {p : ℕ} (hp : p.Prime) (n : ℕ) (x : ℚ) : PadicCongr p n x x :=
  ⟨sub_self x ▸ isPadicInt_zero hp, Or.inl rfl⟩

/-- Symmetry of `PadicCongr`. -/
theorem PadicCongr.symm {p n : ℕ} {x y : ℚ} (h : PadicCongr p n x y) : PadicCongr p n y x := by
  refine ⟨by simpa only [neg_sub] using h.1.neg, h.2.elim (fun hr ↦ Or.inl hr.symm) fun hval ↦ ?_⟩
  rw [← padicValRat.neg, neg_sub] at hval
  exact Or.inr hval

/-- Monotonicity of `PadicCongr` in the modulus exponent `m ≤ n`. -/
theorem PadicCongr.mono {p m n : ℕ} (hle : m ≤ n) {x y : ℚ} (h : PadicCongr p n x y) :
    PadicCongr p m x y :=
  ⟨h.1, h.2.elim Or.inl fun hval ↦ Or.inr (le_trans (by exact_mod_cast hle) hval)⟩

/-- Addition preserves `PadicCongr` for a prime `p`. -/
theorem PadicCongr.add {p n : ℕ} (hp : p.Prime) {x₁ y₁ x₂ y₂ : ℚ} (h₁ : PadicCongr p n x₁ y₁)
    (h₂ : PadicCongr p n x₂ y₂) : PadicCongr p n (x₁ + x₂) (y₁ + y₂) := by
  obtain ⟨a₁, b₁, hb₁, eq₁⟩ := (padicCongr_iff_exists_div hp).mp h₁
  obtain ⟨a₂, b₂, hb₂, eq₂⟩ := (padicCongr_iff_exists_div hp).mp h₂
  have hb₁0 := cast_ne_zero_of_not_dvd hb₁
  have hb₂0 := cast_ne_zero_of_not_dvd hb₂
  refine (padicCongr_iff_exists_div hp).mpr ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂,
    fun hdvd ↦ (hp.dvd_mul.mp hdvd).elim hb₁ hb₂, ?_⟩
  rw [show (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) by ring, eq₁, eq₂]
  push_cast
  field_simp [hb₁0, hb₂0]

/-- Negation preserves `PadicCongr` for a prime `p`. -/
theorem PadicCongr.neg {p n : ℕ} (hp : p.Prime) {x y : ℚ} (h : PadicCongr p n x y) :
    PadicCongr p n (-x) (-y) := by
  obtain ⟨a, b, hb, eq⟩ := (padicCongr_iff_exists_div hp).mp h
  refine (padicCongr_iff_exists_div hp).mpr ⟨-a, b, hb, ?_⟩
  rw [show -x - -y = -(x - y) by ring, eq, Int.cast_neg, mul_neg, neg_div]

/-- Subtraction preserves `PadicCongr` for a prime `p`. -/
theorem PadicCongr.sub {p n : ℕ} (hp : p.Prime) {x₁ y₁ x₂ y₂ : ℚ} (h₁ : PadicCongr p n x₁ y₁)
    (h₂ : PadicCongr p n x₂ y₂) : PadicCongr p n (x₁ - x₂) (y₁ - y₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hp (h₂.neg hp)

/-- Transitivity of `PadicCongr` for a prime `p`. -/
theorem PadicCongr.trans {p n : ℕ} (hp : p.Prime) {x y z : ℚ}
    (hxy : PadicCongr p n x y) (hyz : PadicCongr p n y z) : PadicCongr p n x z := by
  simpa using (hxy.add hp hyz).sub hp (padicCongr_refl hp n y)

private theorem padicCongr_isPadicInt_right {p n : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPadicInt p x) (h : PadicCongr p n x y) : IsPadicInt p y := by
  simpa only [sub_sub_cancel] using hx.sub hp h.1

private theorem padicCongr_mul_isPadicInt_left {p n : ℕ} (hp : p.Prime) {c x y : ℚ}
    (hc : IsPadicInt p c) (h : PadicCongr p n x y) : PadicCongr p n (c * x) (c * y) := by
  obtain ⟨c_num, c_den, hc_den, rfl⟩ := isPadicInt_iff_exists_div.mp hc
  obtain ⟨a, b, hb, eq⟩ := (padicCongr_iff_exists_div hp).mp h
  refine (padicCongr_iff_exists_div hp).mpr ⟨c_num * a, c_den * b,
    fun hdvd ↦ (hp.dvd_mul.mp hdvd).elim hc_den hb, ?_⟩
  rw [← mul_sub, eq, Int.cast_mul, Nat.cast_mul]
  ring

/-- Multiplication preserves `PadicCongr` on $p$-integral rationals. -/
theorem PadicCongr.mul {p n : ℕ} (hp : p.Prime) {x₁ y₁ x₂ y₂ : ℚ} (hx₁ : IsPadicInt p x₁)
    (hx₂ : IsPadicInt p x₂) (h₁ : PadicCongr p n x₁ y₁) (h₂ : PadicCongr p n x₂ y₂) :
    PadicCongr p n (x₁ * x₂) (y₁ * y₂) := by
  refine (padicCongr_mul_isPadicInt_left hp hx₁ h₂).trans hp ?_
  rw [mul_comm x₁ y₂, mul_comm y₁ y₂]
  exact padicCongr_mul_isPadicInt_left hp (padicCongr_isPadicInt_right hp hx₂ h₂) h₁

/-- Natural-number powers preserve `PadicCongr` on $p$-integral rationals. -/
theorem PadicCongr.pow {p n : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPadicInt p x)
    (h : PadicCongr p n x y) (k : ℕ) : PadicCongr p n (x ^ k) (y ^ k) :=
  Nat.rec (by simpa using padicCongr_refl hp n 1)
    (fun k ih ↦ pow_succ x k ▸ pow_succ y k ▸ ih.mul hp (hx.pow hp k) hx h) k

/-- Every integer multiple `(p : ℚ) ^ n * (a : ℚ)` is congruent to `0` modulo `p ^ n`. -/
theorem padicCongr_pow_prime_mul_intCast {p : ℕ} (hp : p.Prime) (n : ℕ) (a : ℤ) :
    PadicCongr p n ((p : ℚ) ^ n * (a : ℚ)) 0 :=
  (padicCongr_iff_exists_div hp).mpr ⟨a, 1, hp.not_dvd_one, by simp⟩

private theorem padicCongr_of_sub_eq_pow_mul {p n : ℕ} (hp : p.Prime) {x y : ℚ} (a : ℤ)
    (h : x - y = (p : ℚ) ^ n * (a : ℚ)) : PadicCongr p n x y :=
  (padicCongr_iff_exists_div hp).mpr ⟨a, 1, hp.not_dvd_one, by rw [h, Nat.cast_one, div_one]⟩

private theorem padicCongr_sum_zero {ι : Type*} {p n : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, PadicCongr p n (f i) 0) : PadicCongr p n (∑ i ∈ s, f i) 0 := by
  induction s using Finset.cons_induction with
  | empty => simpa using padicCongr_refl hp n 0
  | cons a s _ ih =>
    rw [Finset.sum_cons, ← add_zero (0 : ℚ)]
    exact (hf a (Finset.mem_cons_self a s)).add hp (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private theorem padicCongr_mul_zero {p m n : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : PadicCongr p m x 0) (hy : PadicCongr p n y 0) : PadicCongr p (m + n) (x * y) 0 := by
  obtain ⟨a₁, b₁, hb₁, eq₁⟩ := (padicCongr_iff_exists_div hp).mp hx
  obtain ⟨a₂, b₂, hb₂, eq₂⟩ := (padicCongr_iff_exists_div hp).mp hy
  rw [sub_zero] at eq₁ eq₂
  refine (padicCongr_iff_exists_div hp).mpr ⟨a₁ * a₂, b₁ * b₂,
    fun hdvd ↦ (hp.dvd_mul.mp hdvd).elim hb₁ hb₂, ?_⟩
  rw [sub_zero, eq₁, eq₂, pow_add, Int.cast_mul, Nat.cast_mul]
  ring

private theorem padicCongr_pow_zero {p m : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : PadicCongr p m x 0) (k : ℕ) : PadicCongr p (m * k) (x ^ k) 0 :=
  Nat.rec ((padicCongr_iff_exists_div hp).mpr ⟨1, 1, hp.not_dvd_one, by simp⟩)
    (fun k ih ↦ Nat.mul_succ m k ▸ pow_succ x k ▸ padicCongr_mul_zero hp ih hx) k

private theorem unit_inv_of_padicCongr_one {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {z : ℚ}
    (hz : PadicCongr p m z 1) : z ≠ 0 ∧ IsPadicInt p z⁻¹ ∧ PadicCongr p m z⁻¹ 1 := by
  obtain ⟨a, b, hnb, hdiv⟩ := (padicCongr_iff_exists_div hp).mp hz
  have hbQ := cast_ne_zero_of_not_dvd hnb
  let numZ : ℤ := (b : ℤ) + (p : ℤ) ^ m * a
  have hz_eq : z = (numZ : ℚ) / (b : ℚ) := by
    rw [show z = 1 + (z - 1) by ring, hdiv]
    push_cast [numZ]
    field_simp [hbQ]
  have hndvd_num : ¬ p ∣ numZ.natAbs := fun hdvd_na ↦ hnb (Int.ofNat_dvd.mp
    ((show (b : ℤ) = numZ - (p : ℤ) ^ m * a by simp [numZ]) ▸
      dvd_sub (Int.natCast_dvd.mpr hdvd_na)
        ((dvd_pow_self (p : ℤ) (by omega : m ≠ 0)).mul_right a)))
  have hnum0 : numZ ≠ 0 := fun h0 ↦ hndvd_num (by simp [h0])
  have hz_ne : z ≠ 0 := hz_eq ▸ div_ne_zero (Int.cast_ne_zero.mpr hnum0) hbQ
  have hinv_int : IsPadicInt p z⁻¹ := by
    rw [isPadicInt_iff_exists_div]
    rcases lt_or_gt_of_ne hnum0 with hneg | hpos
    · refine ⟨-(b : ℤ), numZ.natAbs, hndvd_num, ?_⟩
      rw [hz_eq, inv_div, show (numZ.natAbs : ℚ) = -(numZ : ℚ) by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg],
        Int.cast_neg, Int.cast_natCast, div_neg, neg_div, neg_neg]
    · refine ⟨(b : ℤ), numZ.natAbs, hndvd_num, ?_⟩
      rw [hz_eq, inv_div, show (numZ.natAbs : ℚ) = (numZ : ℚ) by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le], Int.cast_natCast]
  obtain ⟨a', b', hb', eq'⟩ :=
    (padicCongr_iff_exists_div hp).mp (padicCongr_mul_isPadicInt_left hp hinv_int.neg hz)
  refine ⟨hz_ne, hinv_int, (padicCongr_iff_exists_div hp).mpr ⟨a', b', hb', ?_⟩⟩
  rw [show z⁻¹ - 1 = (-z⁻¹) * z - (-z⁻¹) * 1 by
    rw [neg_mul, neg_mul, inv_mul_cancel₀ hz_ne, mul_one, sub_neg_eq_add, add_comm, sub_eq_add_neg],
    eq']

/-- Every `z ≡ 1 (mod p ^ m)` (`1 ≤ m`) has $p$-integral integer powers `z ^ w`. -/
theorem isPadicInt_zpow_of_padicCongr_one {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {z : ℚ}
    (hz : IsPadicInt p z) (hz1 : PadicCongr p m z 1) (w : ℤ) : IsPadicInt p (z ^ w) := by
  obtain ⟨_, hinv, _⟩ := unit_inv_of_padicCongr_one hp hm hz1
  cases w with
  | ofNat k => exact zpow_natCast z k ▸ hz.pow hp k
  | negSucc k => exact zpow_negSucc z k ▸ inv_pow z (k + 1) ▸ hinv.pow hp (k + 1)

/-- Raising `z ≡ 1 (mod p ^ m)` (`1 ≤ m`) to any `w : ℤ` preserves `z ^ w ≡ 1 (mod p ^ m)`. -/
theorem padicCongr_zpow_one {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {z : ℚ}
    (hz : IsPadicInt p z) (hz1 : PadicCongr p m z 1) (w : ℤ) : PadicCongr p m (z ^ w) 1 := by
  obtain ⟨_, hinv, hinv1⟩ := unit_inv_of_padicCongr_one hp hm hz1
  cases w with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast, one_pow] using hz1.pow hp hz k
  | negSucc k => simpa only [zpow_negSucc, ← inv_pow, one_pow] using hinv1.pow hp hinv (k + 1)

private theorem padicCongr_zpow_of_padicCongr {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {x y : ℚ}
    (hx : IsPadicInt p x) (hx1 : PadicCongr p m x 1) (hy1 : PadicCongr p m y 1)
    (hxy : PadicCongr p n x y) (w : ℤ) : PadicCongr p n (x ^ w) (y ^ w) := by
  obtain ⟨hx0, hxi, _⟩ := unit_inv_of_padicCongr_one hp hm hx1
  obtain ⟨hy0, hyi, _⟩ := unit_inv_of_padicCongr_one hp hm hy1
  cases w with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hxy.pow hp hx k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    obtain ⟨a, b, hb, eq⟩ := (padicCongr_iff_exists_div hp).mp
      (padicCongr_mul_isPadicInt_left hp (hxi.mul hp hyi).neg hxy)
    have hid : x⁻¹ - y⁻¹ = -(x⁻¹ * y⁻¹) * x - -(x⁻¹ * y⁻¹) * y := by
      field_simp [hx0, hy0]
      ring
    exact ((padicCongr_iff_exists_div hp).mpr ⟨a, b, hb, hid.trans eq⟩).pow hp hxi (k + 1)

/-- Degree-$(n - 1)$ Mahler binomial truncation $\sum_{m=0}^{n-1} \binom{t}{m}(z^w - 1)^m$. -/
noncomputable def mahlerPow (z : ℚ) (w : ℤ) (t : ℚ) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range n, (binomPoly m).eval t * (z ^ w - 1) ^ m

/-- Definitional unfolding of `mahlerPow`. -/
theorem mahlerPow_def (z : ℚ) (w : ℤ) (t : ℚ) (n : ℕ) :
    mahlerPow z w t n = ∑ m ∈ Finset.range n, (binomPoly m).eval t * (z ^ w - 1) ^ m := rfl

/-- At truncation length `0`, `mahlerPow z w t 0 = 0`. -/
@[scoped simp]
theorem mahlerPow_zero (z : ℚ) (w : ℤ) (t : ℚ) : mahlerPow z w t 0 = 0 := by simp [mahlerPow]

/-- At truncation length `1`, `mahlerPow z w t 1 = 1`. -/
@[scoped simp]
theorem mahlerPow_one (z : ℚ) (w : ℤ) (t : ℚ) : mahlerPow z w t 1 = 1 := by simp [mahlerPow]

/-- When `z ≡ 1 (mod p ^ m)` (`1 ≤ m`) and `t ∈ ℤ_(p)`, `mahlerPow z w t n` is $p$-integral. -/
theorem isPadicInt_mahlerPow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {z t : ℚ}
    (hz : IsPadicInt p z) (hz1 : PadicCongr p m z 1) (ht : IsPadicInt p t) (w : ℤ) (n : ℕ) :
    IsPadicInt p (mahlerPow z w t n) := by
  have hzw := (isPadicInt_zpow_of_padicCongr_one hp hm hz hz1 w).sub hp (isPadicInt_one hp)
  exact isPadicInt_sum hp (Finset.range n) _ fun k _ ↦
    (isPadicInt_eval_binomPoly hp k ht).mul hp (hzw.pow hp k)

private theorem padicCongr_mahlerPow_one {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {z t : ℚ} (hz : IsPadicInt p z) (hz1 : PadicCongr p m z 1) (ht : IsPadicInt p t) (w : ℤ) :
    PadicCongr p m (mahlerPow z w t n) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hy0 : PadicCongr p m (z ^ w - 1) 0 := by
    simpa using (padicCongr_zpow_one hp hm hz hz1 w).sub hp (padicCongr_refl hp m 1)
  have hy_int : IsPadicInt p (z ^ w - 1) := by simpa using hy0.1
  rw [mahlerPow, Finset.sum_range_succ', binomPoly_zero, Polynomial.eval_one, pow_zero, mul_one]
  have htail : PadicCongr p m
      (∑ j ∈ Finset.range k, (binomPoly (j + 1)).eval t * (z ^ w - 1) ^ (j + 1)) 0 :=
    padicCongr_sum_zero hp (Finset.range k) _ fun j _ ↦ by
      have hc_int := (isPadicInt_eval_binomPoly hp (j + 1) ht).mul hp (hy_int.pow hp j)
      simpa only [mul_zero, mul_assoc, ← pow_succ] using
        padicCongr_mul_isPadicInt_left hp hc_int hy0
  simpa only [zero_add] using htail.add hp (padicCongr_refl hp m 1)

private noncomputable def truncBinomPoly (u : ℚ) (n : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range n, Polynomial.C ((binomPoly m).eval u) * Polynomial.X ^ m

private theorem eval_truncBinomPoly (z : ℚ) (w : ℤ) (u : ℚ) (n : ℕ) :
    (truncBinomPoly u n).eval (z ^ w - 1) = mahlerPow z w u n :=
  (eval_sum_finset _ _ _).trans (Finset.sum_congr rfl fun m _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X])

private theorem isPadicInt_coeff_truncBinomPoly {p : ℕ} (hp : p.Prime) {u : ℚ}
    (hu : IsPadicInt p u) (n k : ℕ) : IsPadicInt p ((truncBinomPoly u n).coeff k) := by
  simp only [truncBinomPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine isPadicInt_sum hp (Finset.range n) _ fun m _ ↦ ?_
  split_ifs
  · simpa only [mul_one] using isPadicInt_eval_binomPoly hp m hu
  · simpa only [mul_zero] using isPadicInt_zero hp

private theorem coeff_truncBinomPoly_lt {u : ℚ} {n k : ℕ} (hk : k < n) :
    (truncBinomPoly u n).coeff k = Ring.choose u k := by
  simp only [truncBinomPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Ne.symm hmk])
    (fun hk_not ↦ absurd (Finset.mem_range.mpr hk) hk_not)]
  simp [eval_binomPoly_eq_choose]

private theorem padicCongr_mahlerPow_add {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {z u₁ u₂ : ℚ}
    (hz : IsPadicInt p z) (hz1 : PadicCongr p m z 1) (hu₁ : IsPadicInt p u₁)
    (hu₂ : IsPadicInt p u₂) (w : ℤ) :
    PadicCongr p n (mahlerPow z w u₁ n * mahlerPow z w u₂ n) (mahlerPow z w (u₁ + u₂) n) := by
  let Y : ℚ := z ^ w - 1
  have hY1 : PadicCongr p 1 Y 0 :=
    (by simpa [Y] using (padicCongr_zpow_one hp hm hz hz1 w).sub hp (padicCongr_refl hp m 1) :
      PadicCongr p m Y 0).mono hm
  let P : ℚ[X] := truncBinomPoly u₁ n * truncBinomPoly u₂ n - truncBinomPoly (u₁ + u₂) n
  have hP_eval : P.eval Y =
      mahlerPow z w u₁ n * mahlerPow z w u₂ n - mahlerPow z w (u₁ + u₂) n := by
    simp only [P, eval_sub, eval_mul, eval_truncBinomPoly, Y]
  have hP_coeff_int : ∀ k : ℕ, IsPadicInt p (P.coeff k) := fun k ↦ by
    rw [coeff_sub, coeff_mul]
    exact (isPadicInt_sum hp (antidiagonal k) _ fun ij _ ↦ (isPadicInt_coeff_truncBinomPoly hp hu₁ n
      ij.1).mul hp (isPadicInt_coeff_truncBinomPoly hp hu₂ n ij.2)).sub hp
      (isPadicInt_coeff_truncBinomPoly hp (hu₁.add hp hu₂) n k)
  have hP_coeff_zero : ∀ k < n, P.coeff k = 0 := fun k hk ↦ by
    rw [coeff_sub, coeff_mul, coeff_truncBinomPoly_lt hk, Ring.add_choose_eq k (Commute.all u₁ u₂)]
    have hsum_eq : ∑ ij ∈ antidiagonal k, (truncBinomPoly u₁ n).coeff ij.1 *
        (truncBinomPoly u₂ n).coeff ij.2 = ∑ ij ∈ antidiagonal k,
          Ring.choose u₁ ij.1 * Ring.choose u₂ ij.2 := Finset.sum_congr rfl fun ij hij ↦ by
      have hij_sum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      rw [coeff_truncBinomPoly_lt (by omega), coeff_truncBinomPoly_lt (by omega)]
    rw [hsum_eq, sub_self]
  have hP_congr : PadicCongr p n (P.eval Y) 0 := by
    rw [Polynomial.eval_eq_sum_range]
    refine padicCongr_sum_zero hp (Finset.range (P.natDegree + 1)) _ fun k _ ↦ ?_
    by_cases hkn : k < n
    · exact (hP_coeff_zero k hkn).symm ▸ (zero_mul (Y ^ k)).symm ▸ padicCongr_refl hp n 0
    · have h1 := padicCongr_pow_zero hp hY1 k
      rw [one_mul] at h1
      simpa only [mul_zero] using
        padicCongr_mul_isPadicInt_left hp (hP_coeff_int k) (h1.mono (Nat.not_lt.mp hkn))
  obtain ⟨a, b, hb, eq⟩ := (padicCongr_iff_exists_div hp).mp hP_congr
  exact (padicCongr_iff_exists_div hp).mpr ⟨a, b, hb, by rwa [sub_zero, hP_eval] at eq⟩

private theorem mahlerPow_zero_arg {z : ℚ} {n : ℕ} (hn : 1 ≤ n) (w : ℤ) :
    mahlerPow z w 0 n = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [mahlerPow, Finset.sum_range_succ', binomPoly_zero, Polynomial.eval_one, pow_zero, mul_one,
    Finset.sum_eq_zero fun j _ ↦ by simp [eval_binomPoly_eq_choose], zero_add]

private theorem padicCongr_mahlerPow_nsmul {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {z u : ℚ} (hz : IsPadicInt p z) (hz1 : PadicCongr p m z 1) (hu : IsPadicInt p u)
    (w : ℤ) (k : ℕ) : PadicCongr p n ((mahlerPow z w u n) ^ k) (mahlerPow z w ((k : ℚ) * u) n) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, mahlerPow_zero_arg hn w]
    exact padicCongr_refl hp n 1
  | succ k ih =>
    rw [pow_succ, show ((k + 1 : ℕ) : ℚ) * u = (k : ℚ) * u + u by
      rw [Nat.cast_add, Nat.cast_one, add_one_mul]]
    have hm_int := isPadicInt_mahlerPow hp hm hz hz1 hu w n
    exact (ih.mul hp (hm_int.pow hp k) hm_int (padicCongr_refl hp n _)).trans hp
      (padicCongr_mahlerPow_add hp hm hz hz1 ((isPadicInt_natCast hp k).mul hp hu) hu w)

private theorem padicCongr_mahlerPow_one_arg {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {z : ℚ} (hz : IsPadicInt p z) (hz1 : PadicCongr p m z 1) (w : ℤ) :
    PadicCongr p n (mahlerPow z w 1 n) (z ^ w) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [mahlerPow_one]
    exact ((padicCongr_zpow_one hp hm hz hz1 w).mono hm).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn2)
    have hval : mahlerPow z w 1 (k + 2) = z ^ w := by
      rw [mahlerPow, Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ j ∈ Finset.range k,
          (binomPoly (j + 2)).eval 1 * (z ^ w - 1) ^ (j + 2) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hc1 := eval_binomPoly_natCast (j + 2) 1
          rw [Nat.cast_one, Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2), Nat.cast_zero] at hc1
          rw [hc1, zero_mul]
      rw [binomPoly_zero, Polynomial.eval_one, pow_zero, mul_one, binomPoly_one,
        Polynomial.eval_X, pow_one, one_mul, hrest, zero_add]
      ring
    exact hval ▸ padicCongr_refl hp (k + 2) (z ^ w)

private theorem padicCongr_mahlerPow_intCast {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {z : ℚ} (hz : IsPadicInt p z) (hz1 : PadicCongr p m z 1) (w x : ℤ) :
    PadicCongr p n (mahlerPow z w (x : ℚ) n) ((z ^ w) ^ x) := by
  have he1 := padicCongr_mahlerPow_one_arg hp hm hn hz hz1 w
  have he1_int := isPadicInt_mahlerPow hp hm hz hz1 (isPadicInt_one hp) w n
  have hnat : ∀ k : ℕ, PadicCongr p n (mahlerPow z w (k : ℚ) n) ((z ^ w) ^ k) := fun k ↦ by
    have hns := padicCongr_mahlerPow_nsmul hp hm hn hz hz1 (isPadicInt_one hp) w k
    rw [mul_one] at hns
    exact hns.symm.trans hp (he1.pow hp he1_int k)
  cases x with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast] using hnat k
  | negSucc k =>
    let K : ℕ := k + 1
    change PadicCongr p n (mahlerPow z w ((-(K : ℤ) : ℤ) : ℚ) n) ((z ^ w) ^ (-(K : ℤ)))
    rw [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast]
    obtain ⟨hzw_ne, hzw_inv_int, _⟩ := unit_inv_of_padicCongr_one hp hm
      (padicCongr_zpow_one hp hm hz hz1 w)
    have hinvK_int : IsPadicInt p (((z ^ w) ^ K)⁻¹) := inv_pow (z ^ w) K ▸ hzw_inv_int.pow hp K
    have hpos_int := isPadicInt_mahlerPow hp hm hz hz1 (isPadicInt_natCast hp K) w n
    have hneg_int := isPadicInt_mahlerPow hp hm hz hz1 (isPadicInt_natCast hp K).neg w n
    have hprod1 : PadicCongr p n (mahlerPow z w (K : ℚ) n * mahlerPow z w (-(K : ℚ)) n) 1 := by
      simpa only [add_neg_cancel, mahlerPow_zero_arg hn w] using padicCongr_mahlerPow_add hp hm hz
        hz1 (isPadicInt_natCast hp K) (isPadicInt_natCast hp K).neg w (n := n)
    have hleft := padicCongr_mul_isPadicInt_left hp hinvK_int hprod1
    rw [mul_one, ← mul_assoc] at hleft
    have hcancel_pos : PadicCongr p n (((z ^ w) ^ K)⁻¹ * mahlerPow z w (K : ℚ) n) 1 := by
      simpa only [inv_mul_cancel₀ (pow_ne_zero K hzw_ne)] using
        padicCongr_mul_isPadicInt_left hp hinvK_int (hnat K)
    have hcancel_neg := hcancel_pos.mul hp (hinvK_int.mul hp hpos_int) hneg_int
      (padicCongr_refl hp n (mahlerPow z w (-(K : ℚ)) n))
    rw [one_mul] at hcancel_neg
    exact hcancel_neg.symm.trans hp hleft

private theorem padicCongr_succ_of_pow_one {p r c : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hcop : Nat.Coprime p c) {δ : ℚ} (hδ : PadicCongr p r δ 0)
    (hpow : PadicCongr p (r + 1) ((1 + δ) ^ c) 1) : PadicCongr p (r + 1) δ 0 := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  have hexp : (1 + δ) ^ (c' + 1) - 1 = ((c' + 1 : ℕ) : ℚ) * δ +
      ∑ i ∈ Finset.range c', ((c' + 1).choose (i + 2) : ℚ) * δ ^ (i + 2) := by
    rw [add_comm (1 : ℚ) δ, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    have ht0 : δ ^ 0 * (1 : ℚ) ^ (c' + 1 - 0) * ((c' + 1).choose 0 : ℚ) = 1 := by simp
    have ht1 : δ ^ 1 * (1 : ℚ) ^ (c' + 1 - 1) * ((c' + 1).choose 1 : ℚ) = ((c' + 1 : ℕ) : ℚ) * δ :=
      by rw [pow_one, one_pow, mul_one, Nat.choose_one_right, mul_comm]
    have htail : ∑ i ∈ range c', δ ^ (i + 1 + 1) * (1 : ℚ) ^ (c' + 1 - (i + 1 + 1)) *
        ((c' + 1).choose (i + 1 + 1) : ℚ) = ∑ i ∈ range c', ((c' + 1).choose (i + 2) : ℚ) *
          δ ^ (i + 2) := Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one, mul_comm]
    rw [ht0, ht1, htail]
    ring
  have htail_congr : PadicCongr p (r + 1)
      (∑ i ∈ Finset.range c', ((c' + 1).choose (i + 2) : ℚ) * δ ^ (i + 2)) 0 :=
    padicCongr_sum_zero hp (Finset.range c') _ fun i _ ↦ by
      have hr_le : r + 1 ≤ r * (i + 2) := (Nat.add_le_add_left hr r).trans
        ((Nat.mul_two r).symm ▸ Nat.mul_le_mul_left r (by omega))
      simpa only [mul_zero] using padicCongr_mul_isPadicInt_left hp (isPadicInt_natCast hp _)
        ((padicCongr_pow_zero hp hδ (i + 2)).mono hr_le)
  have hsub := (by simpa using hpow.sub hp (padicCongr_refl hp (r + 1) 1) :
    PadicCongr p (r + 1) ((1 + δ) ^ (c' + 1) - 1) 0).sub hp htail_congr
  rw [hexp, add_sub_cancel_right, sub_zero] at hsub
  have hc_ne : ((c' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c')
  have hres := padicCongr_mul_isPadicInt_left hp (isPadicInt_div_of_coprime hp hcop 1) hsub
  rwa [mul_zero, Int.cast_one, div_mul_eq_mul_div, one_mul, mul_div_cancel_left₀ δ hc_ne] at hres

/-- **Uniqueness of Prime-to-$p$ Roots in $1 + p^m \mathbb{Z}_{(p)}$** (`1 ≤ m`, `Coprime p c`). -/
theorem padicCongr_of_pow_padicCongr {p m c n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hc : 1 ≤ c)
    (hcop : Nat.Coprime p c) {A B : ℚ} (hA : IsPadicInt p A) (hB : IsPadicInt p B)
    (hA1 : PadicCongr p m A 1) (hB1 : PadicCongr p m B 1)
    (hpow : PadicCongr p n (A ^ c) (B ^ c)) : PadicCongr p n A B := by
  obtain ⟨hB_ne, hB_inv_int, hB_inv1⟩ := unit_inv_of_padicCongr_one hp hm hB1
  let δ : ℚ := A * B⁻¹ - 1
  have hAB1 : PadicCongr p 1 (A * B⁻¹) 1 := by
    simpa only [mul_one] using (hA1.mono hm).mul hp hA hB_inv_int (hB_inv1.mono hm)
  have hδ1 : PadicCongr p 1 δ 0 := by simpa [δ] using hAB1.sub hp (padicCongr_refl hp 1 1)
  have hpow1 : PadicCongr p n ((1 + δ) ^ c) 1 := by
    rw [show 1 + δ = A * B⁻¹ by simp [δ], mul_pow]
    have hmul := hpow.mul hp (hA.pow hp c) (hB_inv_int.pow hp c) (padicCongr_refl hp n ((B⁻¹) ^ c))
    rwa [← mul_pow B B⁻¹, mul_inv_cancel₀ hB_ne, one_pow] at hmul
  have hind : ∀ l ≤ n, PadicCongr p l δ 0 := fun l ↦ by
    induction l with
    | zero => exact fun _ ↦ hδ1.mono (Nat.zero_le 1)
    | succ l ih =>
      intro hl
      rcases eq_or_ne l 0 with rfl | hl0
      · exact hδ1
      · exact padicCongr_succ_of_pow_one hp (Nat.one_le_iff_ne_zero.mpr hl0) hc hcop
          (ih (by omega)) (hpow1.mono hl)
  have hmulB := padicCongr_mul_isPadicInt_left hp hB (hind n le_rfl)
  rw [mul_zero, show B * δ = A - B by
    dsimp only [δ]
    field_simp [hB_ne]] at hmulB
  obtain ⟨a, b, hb, eq⟩ := (padicCongr_iff_exists_div hp).mp hmulB
  exact (padicCongr_iff_exists_div hp).mpr ⟨a, b, hb, by rwa [sub_zero] at eq⟩

private theorem one_le_padicOrder (p : ℕ) : 1 ≤ (if p = 2 then 2 else 1) :=
  if h : p = 2 then by simp [h] else by simp [h]

private theorem padicCongr_zpow_mahlerPow_of_one_le {p ν c n : ℕ} (hp : p.Prime) (hν : 1 ≤ ν)
    (hc : 1 ≤ c) (hcop : Nat.Coprime p c) (hn : 1 ≤ n) {z u : ℚ} (hz : IsPadicInt p z)
    (hz1 : PadicCongr p ν z 1) (hu : IsPadicInt p u) (hu1 : PadicCongr p ν u 1)
    (x : ℤ) (hpow : PadicCongr p n (u ^ c) (z ^ x)) (w : ℤ) :
    PadicCongr p n (u ^ w) (mahlerPow z w ((x : ℚ) / (c : ℚ)) n) := by
  let t : ℚ := (x : ℚ) / (c : ℚ)
  have ht := isPadicInt_div_of_coprime hp hcop x
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmah_c : PadicCongr p n ((mahlerPow z w t n) ^ c) ((z ^ w) ^ x) := by
    have hns := padicCongr_mahlerPow_nsmul hp hν hn hz hz1 ht w c
    rw [mul_div_cancel₀ (x : ℚ) hc_ne] at hns
    exact hns.trans hp (padicCongr_mahlerPow_intCast hp hν hn hz hz1 w x)
  have huc1 : PadicCongr p ν (u ^ c) 1 := by simpa only [one_pow] using hu1.pow hp hu c
  have huw_zxw := padicCongr_zpow_of_padicCongr hp hν (hu.pow hp c) huc1
    (padicCongr_zpow_one hp hν hz hz1 x) hpow w
  rw [show (u ^ c) ^ w = (u ^ w) ^ c by
      rw [← zpow_natCast u c, ← zpow_mul, mul_comm (c : ℤ) w, zpow_mul, zpow_natCast],
    show (z ^ x) ^ w = (z ^ w) ^ x by rw [← zpow_mul, mul_comm x w, zpow_mul]] at huw_zxw
  exact padicCongr_of_pow_padicCongr hp hν hc hcop
    (isPadicInt_zpow_of_padicCongr_one hp hν hu hu1 w) (isPadicInt_mahlerPow hp hν hz hz1 ht w n)
    (padicCongr_zpow_one hp hν hu hu1 w) (padicCongr_mahlerPow_one hp hν hn hz hz1 ht w)
    (huw_zxw.trans hp hmah_c.symm)

/-- **Exact Mahler Truncated-Power Congruence** `u ^ w ≡ mahlerPow z w (x / c) n (mod p ^ n)`. -/
theorem padicCongr_zpow_mahlerPow {p c n : ℕ} (hp : p.Prime) (hc : 1 ≤ c) (hcop : Nat.Coprime p c)
    (hn : 1 ≤ n) {z u : ℚ} (hz : IsPadicInt p z) (hz1 : PadicCongr p (if p = 2 then 2 else 1) z 1)
    (hu : IsPadicInt p u) (hu1 : PadicCongr p (if p = 2 then 2 else 1) u 1) (x : ℤ)
    (hpow : PadicCongr p n (u ^ c) (z ^ x)) (w : ℤ) :
    PadicCongr p n (u ^ w) (mahlerPow z w ((x : ℚ) / (c : ℚ)) n) :=
  padicCongr_zpow_mahlerPow_of_one_le hp (one_le_padicOrder p) hc hcop hn hz hz1 hu hu1 x hpow w

/-! ### 3. Perturbed Minor Divisibility and the Main Interpolation Determinant Bound -/

/-- Baker-binomial rational interpolation matrix $M_{i, j} = \Delta(x_j, k_i) u_j^{w_i}$. -/
noncomputable def interpMatrix {N : ℕ} (k : Fin N → ℕ) (w : Fin N → ℤ) (x : Fin N → ℤ)
    (u : Fin N → ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j ↦
    (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) * (u j) ^ (w i)

/-- Entrywise formula for `interpMatrix`. -/
@[scoped simp]
theorem interpMatrix_apply {N : ℕ} (k : Fin N → ℕ) (w : Fin N → ℤ) (x : Fin N → ℤ)
    (u : Fin N → ℚ) (i j : Fin N) : interpMatrix k w x u i j =
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) * (u j) ^ (w i) := rfl

private theorem even_mul_pred (s : ℕ) : 2 ∣ s * (s - 1) := by
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k - 1), by rw [← two_mul, mul_assoc]⟩
  · rw [Nat.add_sub_cancel]
    exact ⟨(2 * k + 1) * k, by ring⟩

private theorem card_choose_two_le_sum (T : Finset ℕ) :
    T.card * (T.card - 1) / 2 ≤ ∑ x ∈ T, x := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, T.card = s := ⟨T.card, rfl⟩
  induction s generalizing T with
  | zero => exact hs ▸ Nat.zero_le _
  | succ s ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := T.max' hne
    have hm : m ∈ T := Finset.max'_mem T hne
    have hcard' : (T.erase m).card = s := by
      rw [Finset.card_erase_of_mem hm, hs, Nat.add_sub_cancel]
    have hs_le_m : s ≤ m := by
      have hc := Finset.card_le_card (show T.erase m ⊆ Finset.range m from fun x hx ↦
        Finset.mem_range.mpr (lt_of_le_of_ne
          (Finset.le_max' T x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)))
      rwa [hcard', Finset.card_range] at hc
    obtain ⟨q, hq⟩ := even_mul_pred s
    have hsum2 : (s + 1) * s = 2 * (q + s) := by
      rcases s with _ | s₀
      · omega
      · rw [Nat.add_sub_cancel] at hq
        linarith
    rw [hs, Nat.add_sub_cancel, hsum2, Nat.mul_div_right _ Nat.zero_lt_two,
      ← Finset.add_sum_erase T (fun x ↦ x) hm]
    have hih := ih (T.erase m) hcard'
    rw [hcard', hq, Nat.mul_div_right _ Nat.zero_lt_two] at hih
    omega

private theorem sum_injOn_ge_choose_two {N : ℕ} (V : Finset (Fin N)) (f : Fin N → ℕ)
    (hinj : Set.InjOn f (V : Set (Fin N))) : V.card * (V.card - 1) / 2 ≤ ∑ i ∈ V, f i := by
  have hle := card_choose_two_le_sum (V.image f)
  rwa [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at hle

private theorem minor_quad_ineq (q s : ℕ) :
    (q + s) * (q + s - 1) / 2 ≤ q * (q + s) + s * (s - 1) / 2 := by
  obtain ⟨a, ha⟩ := even_mul_pred s
  rw [ha, Nat.mul_div_right a Nat.zero_lt_two]
  refine Nat.div_le_of_le_mul ?_
  rcases s with _ | s₀
  · rcases q with _ | q₀
    · omega
    · rw [Nat.add_zero, Nat.add_sub_cancel]
      nlinarith
  · rw [Nat.add_sub_cancel] at ha
    have hqs : (q + (s₀ + 1)) * (q + (s₀ + 1) - 1) = (q + s₀ + 1) * (q + s₀) := rfl
    rw [hqs]
    nlinarith

private theorem det_updateRow_finset_sum {N : ℕ} {α : Type*} (M : Matrix (Fin N) (Fin N) ℚ)
    (i₀ : Fin N) (s : Finset α) (v : α → Fin N → ℚ) :
    (M.updateRow i₀ (∑ a ∈ s, v a)).det = ∑ a ∈ s, (M.updateRow i₀ (v a)).det := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      show (0 : Fin N → ℚ) = (0 : ℚ) • (0 : Fin N → ℚ) by simp, Matrix.det_updateRow_smul, zero_mul]
  | cons a s _ ih => rw [Finset.sum_cons, Matrix.det_updateRow_add, ih, Finset.sum_cons]

private theorem det_rowMix_add {N : ℕ} (U : Finset (Fin N)) (A B C : Matrix (Fin N) (Fin N) ℚ) :
    (Matrix.of fun i j ↦ if i ∈ U then A i j + B i j else C i j).det =
      ∑ S ∈ U.powerset,
        (Matrix.of fun i j ↦ if i ∈ S then B i j else if i ∈ U then A i j else C i j).det := by
  induction U using Finset.cons_induction generalizing C with
  | empty => simp
  | cons i₀ U₀ hi₀ ih =>
    let M₀ : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ if i ∈ U₀ then A i j + B i j else C i j
    let C_sub : Matrix (Fin N) (Fin N) ℚ → Matrix (Fin N) (Fin N) ℚ :=
      fun X ↦ Matrix.of fun i j ↦ if i = i₀ then X i j else C i j
    have hupdate : (Matrix.of fun i j ↦ if i ∈ cons i₀ U₀ hi₀ then A i j + B i j else C i j) =
        M₀.updateRow i₀ (A i₀ + B i₀) := Matrix.ext fun i j ↦ by
      rcases eq_or_ne i i₀ with rfl | hne
      · simp [M₀]
      · simp [M₀, hne]
    have hupd : ∀ X : Matrix (Fin N) (Fin N) ℚ, M₀.updateRow i₀ (X i₀) =
        Matrix.of fun i j ↦ if i ∈ U₀ then A i j + B i j else C_sub X i j :=
      fun X ↦ Matrix.ext fun i j ↦ by
        rcases eq_or_ne i i₀ with rfl | hne
        · simp [M₀, C_sub, hi₀]
        · simp [M₀, C_sub, hne]
    have hdisj_img : Disjoint U₀.powerset (U₀.powerset.image (insert i₀)) :=
      Finset.disjoint_left.mpr fun S hS hmem ↦ by
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hmem
        exact hi₀ (Finset.mem_powerset.mp hS (Finset.mem_insert_self i₀ T))
    have hinj_ins : Set.InjOn (insert i₀) (U₀.powerset : Set (Finset (Fin N))) :=
      fun S₁ hS₁ S₂ hS₂ heq ↦ by
        have hn₁ : i₀ ∉ S₁ := fun hm ↦ hi₀ (Finset.mem_powerset.mp hS₁ hm)
        have hn₂ : i₀ ∉ S₂ := fun hm ↦ hi₀ (Finset.mem_powerset.mp hS₂ hm)
        simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using
          congrArg (fun S : Finset (Fin N) ↦ S.erase i₀) heq
    rw [hupdate, Matrix.det_updateRow_add, hupd A, hupd B, ih (C_sub A), ih (C_sub B),
      show (cons i₀ U₀ hi₀).powerset = (insert i₀ U₀).powerset by rw [Finset.cons_eq_insert],
      Finset.powerset_insert, Finset.sum_union hdisj_img, Finset.sum_image hinj_ins]
    congr 1
    · refine Finset.sum_congr rfl fun S hS ↦ congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
      have hi₀S : i₀ ∉ S := fun hmem ↦ hi₀ (Finset.mem_powerset.mp hS hmem)
      rcases eq_or_ne i i₀ with rfl | hne
      · simp [C_sub, hi₀S, hi₀]
      · simp [C_sub, hne]
    · refine Finset.sum_congr rfl fun S _ ↦ congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
      rcases eq_or_ne i i₀ with rfl | hne
      · simp [C_sub, hi₀]
      · simp [C_sub, hne]

private theorem padicCongr_det_rowExpansion {p N L : ℕ} (hp : p.Prime)
    (E' : Matrix (Fin N) (Fin N) ℚ) (hE' : ∀ i j, IsPadicInt p (E' i j))
    (basisVal : ℕ → Fin N → ℚ) (hbasis : ∀ r j, IsPadicInt p (basisVal r j))
    (coeffRow : Fin N → ℕ → ℚ) (wRow : Fin N → ℕ → ℕ)
    (hwRow : ∀ i r, PadicCongr p (wRow i r) (coeffRow i r) 0) (U W : Finset (Fin N))
    (hdisj : Disjoint U W) (chosen : Fin N → ℕ) (B : ℕ)
    (hB : ∀ f : Fin N → ℕ, (∀ i ∈ W, f i = chosen i) →
      Set.InjOn f ((U ∪ W : Finset (Fin N)) : Set (Fin N)) → B ≤ ∑ i ∈ U, wRow i (f i)) :
    PadicCongr p B (Matrix.of fun i j ↦
      if i ∈ U then ∑ r ∈ Finset.range L, coeffRow i r * basisVal r j
      else if i ∈ W then basisVal (chosen i) j else E' i j).det 0 := by
  induction U using Finset.cons_induction generalizing W chosen B with
  | empty =>
    let M_emp : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
      if i ∈ (∅ : Finset (Fin N)) then ∑ r ∈ Finset.range L, coeffRow i r * basisVal r j
      else if i ∈ W then basisVal (chosen i) j else E' i j
    change PadicCongr p B M_emp.det 0
    by_cases hinj : Set.InjOn chosen (W : Set (Fin N))
    · have hB0 : B = 0 := by simpa using hB chosen (fun _ _ ↦ rfl) (by simpa using hinj)
      rw [hB0]
      have hint_det := isPadicInt_matrix_det hp M_emp fun i j ↦ by
        simp only [M_emp, Matrix.of_apply, Finset.notMem_empty, ↓reduceIte]
        split_ifs
        · exact hbasis (chosen i) j
        · exact hE' i j
      obtain ⟨a, b, hb, eq⟩ := isPadicInt_iff_exists_div.mp hint_det
      exact (padicCongr_iff_exists_div hp).mpr ⟨a, b, hb, by simpa using eq⟩
    · rw [Set.InjOn] at hinj
      push Not at hinj
      obtain ⟨i₁, hi₁, i₂, hi₂, hch_eq, hne⟩ := hinj
      have hdet0 : M_emp.det = 0 := Matrix.det_zero_of_row_eq hne (funext fun j ↦ by
        have hi₁W : i₁ ∈ W := hi₁
        have hi₂W : i₂ ∈ W := hi₂
        simp [M_emp, hi₁W, hi₂W, hch_eq])
      exact hdet0 ▸ padicCongr_refl hp B 0
  | cons i₀ U₀ hi₀ ih =>
    have hi₀W : i₀ ∉ W := Finset.disjoint_left.mp hdisj (Finset.mem_cons_self i₀ U₀)
    have hdisj₀ : Disjoint U₀ W := Finset.disjoint_of_subset_left (Finset.subset_cons hi₀) hdisj
    let M_base : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
      if i ∈ U₀ then ∑ r ∈ Finset.range L, coeffRow i r * basisVal r j
      else if i ∈ W then basisVal (chosen i) j else E' i j
    have hmat_eq : (Matrix.of fun i j ↦ if i ∈ cons i₀ U₀ hi₀ then
        ∑ r ∈ Finset.range L, coeffRow i r * basisVal r j
        else if i ∈ W then basisVal (chosen i) j else E' i j) =
        M_base.updateRow i₀ (∑ r ∈ Finset.range L, coeffRow i₀ r • basisVal r) :=
      Matrix.ext fun i j ↦ by
        rcases eq_or_ne i i₀ with rfl | hne
        · simp [M_base, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        · simp [M_base, hne]
    rw [hmat_eq, det_updateRow_finset_sum]
    refine padicCongr_sum_zero hp (Finset.range L) _ fun r₀ _ ↦ ?_
    rw [Matrix.det_updateRow_smul]
    let W' : Finset (Fin N) := insert i₀ W
    let chosen' : Fin N → ℕ := Function.update chosen i₀ r₀
    have hupd_eq : M_base.updateRow i₀ (basisVal r₀) = Matrix.of fun i j ↦
        if i ∈ U₀ then ∑ r ∈ Finset.range L, coeffRow i r * basisVal r j
        else if i ∈ W' then basisVal (chosen' i) j else E' i j := Matrix.ext fun i j ↦ by
      rcases eq_or_ne i i₀ with rfl | hne
      · simp [M_base, W', chosen', hi₀]
      · simp [M_base, W', chosen', hne]
    rw [hupd_eq]
    let B' : ℕ := B - wRow i₀ r₀
    have hih := ih W' (Finset.disjoint_insert_right.mpr ⟨hi₀, hdisj₀⟩) chosen' B'
      fun f hfW' hfinj ↦ by
        have hfW : ∀ i ∈ W, f i = chosen i := fun i hi ↦ by
          simpa [chosen', show i ≠ i₀ from fun h ↦ hi₀W (h ▸ hi)] using
            hfW' i (Finset.mem_insert_of_mem hi)
        have hfi₀ : f i₀ = r₀ := by simpa [chosen'] using hfW' i₀ (Finset.mem_insert_self i₀ W)
        have hunion_eq : (U₀ ∪ W' : Finset (Fin N)) = cons i₀ U₀ hi₀ ∪ W := Finset.ext fun x ↦ by
          by_cases hx : x = i₀
          · simp [W', hx]
          · simp [W', hx]
        rw [hunion_eq] at hfinj
        have htot := hB f hfW hfinj
        rw [Finset.sum_cons, hfi₀] at htot
        omega
    exact (padicCongr_mul_zero hp (hwRow i₀ r₀) hih).mono (by omega : B ≤ wRow i₀ r₀ + B')

private theorem exists_mahlerRow_decomp {p M_sz ν c n : ℕ} (hp : p.Prime) (hν : 1 ≤ ν)
    (hc : 1 ≤ c) (hcop : Nat.Coprime p c) (k : Fin M_sz → ℕ) (w : Fin M_sz → ℤ) (x : Fin M_sz → ℤ)
    (z : ℚ) (hz : IsPadicInt p z) (hz1 : PadicCongr p ν z 1) :
    ∃ (L : ℕ) (coeffRow : Fin M_sz → ℕ → ℚ) (basisVal : ℕ → Fin M_sz → ℚ),
      (∀ r j, IsPadicInt p (basisVal r j)) ∧
      (∀ i r, PadicCongr p (ν * (r - k i)) (coeffRow i r) 0) ∧
      (∀ i j, (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) *
        mahlerPow z (w i) ((x j : ℚ) / (c : ℚ)) n =
          ∑ r ∈ Finset.range L, coeffRow i r * basisVal r j) := by
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let t : Fin M_sz → ℚ := fun j ↦ (x j : ℚ) / (c : ℚ)
  let L : ℕ := Finset.univ.sup k + n + 1
  choose dCoeff hdCoeff using fun (i : Fin M_sz) (m : ℕ) ↦
    exists_int_multichoose_mul_binomPoly (c : ℤ) (k i) m
  let coeffRow : Fin M_sz → ℕ → ℚ := fun i r ↦
    ∑ m ∈ (Finset.range n).filter (fun m ↦ r ≤ k i + m), (dCoeff i m r : ℚ) * (z ^ (w i) - 1) ^ m
  let basisVal : ℕ → Fin M_sz → ℚ := fun r j ↦ (binomPoly r).eval (t j)
  refine ⟨L, coeffRow, basisVal,
    fun r j ↦ isPadicInt_eval_binomPoly hp r (isPadicInt_div_of_coprime hp hcop (x j)), ?_, ?_⟩
  · intro i r
    have hzw0 : PadicCongr p ν (z ^ (w i) - 1) 0 := by
      simpa using (padicCongr_zpow_one hp hν hz hz1 (w i)).sub hp (padicCongr_refl hp ν 1)
    refine padicCongr_sum_zero hp _ _ fun m hm ↦ ?_
    have hrm : r ≤ k i + m := (Finset.mem_filter.mp hm).2
    simpa only [mul_zero] using padicCongr_mul_isPadicInt_left hp (isPadicInt_intCast hp _)
      ((padicCongr_pow_zero hp hzw0 m).mono (Nat.mul_le_mul_left ν (by omega)))
  · intro i j
    simp only [mahlerPow, Finset.mul_sum]
    have hterm : ∀ m ∈ Finset.range n,
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) *
            ((binomPoly m).eval (t j) * (z ^ (w i) - 1) ^ m) =
          ∑ r ∈ Finset.range L,
            (if r ≤ k i + m then (dCoeff i m r : ℚ) * (z ^ (w i) - 1) ^ m else 0) *
              basisVal r j := fun m hm ↦ by
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hk_le : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
      have heval_poly := congrArg (Polynomial.eval (t j)) (hdCoeff i m)
      simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
        Polynomial.eval_X, Int.cast_natCast] at heval_poly
      rw [mul_div_cancel₀ (x j : ℚ) hc_ne, eval_sum_finset] at heval_poly
      rw [← mul_assoc, heval_poly, Finset.sum_mul,
        ← Finset.sum_subset (Finset.range_mono (by omega : k i + m + 1 ≤ L))]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ k i + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Polynomial.eval_smul, smul_eq_mul]
        simp only [hr_le, ↓reduceIte, basisVal]
        ring
      · intro r _ hr_not
        simp [show ¬ (r ≤ k i + m) from fun h ↦ hr_not (Finset.mem_range.mpr (by omega))]
    change ∑ m ∈ Finset.range n,
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) *
          ((binomPoly m).eval (t j) * (z ^ (w i) - 1) ^ m) = _
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [coeffRow, Finset.sum_mul, Finset.sum_filter]

private theorem padicCongr_det_scale_rows {p N n : ℕ} (hp : p.Prime) (S : Finset (Fin N))
    (E : Matrix (Fin N) (Fin N) ℚ) (hE : ∀ i ∈ S, ∀ j, PadicCongr p n (E i j) 0)
    (M₀ : Matrix (Fin N) (Fin N) ℚ) :
    ∃ E' : Matrix (Fin N) (Fin N) ℚ, (∀ i j, IsPadicInt p (E' i j)) ∧
      (Matrix.of fun i j ↦ if i ∈ S then E i j else M₀ i j).det =
        ((p : ℚ) ^ (S.card * n)) * (Matrix.of fun i j ↦ if i ∈ S then E' i j else M₀ i j).det := by
  have hp_ne : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero)
  let q : ℚ := (p : ℚ) ^ n
  let E' : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ if i ∈ S then E i j / q else 0
  have hE'_int : ∀ i j, IsPadicInt p (E' i j) := fun i j ↦ by
    dsimp only [E', Matrix.of_apply]
    split_ifs with hi
    · obtain ⟨a, b, hb, eq⟩ := (padicCongr_iff_exists_div hp).mp (hE i hi j)
      rw [sub_zero] at eq
      refine isPadicInt_iff_exists_div.mpr ⟨a, b, hb, ?_⟩
      dsimp only [q]
      rw [eq]
      field_simp [hp_ne, cast_ne_zero_of_not_dvd hb]
    · exact isPadicInt_zero hp
  refine ⟨E', hE'_int, ?_⟩
  rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum, pow_mul', ← show q = (p : ℚ) ^ n from rfl]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsplit : (∏ i : Fin N, if σ i ∈ S then E (σ i) i else M₀ (σ i) i) =
      (∏ i : Fin N, if σ i ∈ S then q else 1) *
        ∏ i : Fin N, if σ i ∈ S then E' (σ i) i else M₀ (σ i) i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hmem : σ i ∈ S
    · simp [E', hmem, q, mul_div_cancel₀ _ hp_ne]
    · simp [hmem]
  have hcard_prod : (∏ i : Fin N, if σ i ∈ S then q else 1) = q ^ S.card := by
    rw [Equiv.prod_comp σ (fun k : Fin N ↦ if k ∈ S then q else 1),
      Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [hsplit, hcard_prod]
  ring

/-- **Unperturbed Mahler Minor Divisibility**: any `s × s` minor of the unperturbed Mahler matrix
is congruent to `0` modulo `p ^ (ν * (s * (s - 1) / 2 - ∑ a, k (rowEmb a)))`. -/
theorem padicCongr_mahlerMinor_det {p N s ν c n : ℕ} (hp : p.Prime) (hν : 1 ≤ ν) (hc : 1 ≤ c)
    (hcop : Nat.Coprime p c) (k : Fin N → ℕ) (w : Fin N → ℤ) (x : Fin N → ℤ) (z : ℚ)
    (hz : IsPadicInt p z) (hz1 : PadicCongr p ν z 1) (rowEmb colEmb : Fin s ↪ Fin N) :
    let M₀ : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) *
        mahlerPow z (w i) ((x j : ℚ) / (c : ℚ)) n
    PadicCongr p (ν * (s * (s - 1) / 2 - ∑ a : Fin s, k (rowEmb a)))
      (M₀.submatrix rowEmb colEmb).det 0 := by
  intro M₀
  obtain ⟨L, coeffRow, basisVal, hbasis_int, hwRow_congr, hentry⟩ :=
    exists_mahlerRow_decomp (n := n) hp hν hc hcop (fun a ↦ k (rowEmb a)) (fun a ↦ w (rowEmb a))
      (fun b ↦ x (colEmb b)) z hz hz1
  have hsub_eq : M₀.submatrix rowEmb colEmb = Matrix.of fun a b ↦
      if a ∈ (Finset.univ : Finset (Fin s)) then ∑ r ∈ Finset.range L, coeffRow a r * basisVal r b
      else if a ∈ (∅ : Finset (Fin s)) then basisVal 0 b else 0 :=
    Matrix.ext fun a b ↦ by simpa [M₀] using hentry a b
  rw [hsub_eq]
  refine padicCongr_det_rowExpansion (L := L) hp 0 (fun _ _ ↦ isPadicInt_zero hp) basisVal
    hbasis_int coeffRow (fun a r ↦ ν * (r - k (rowEmb a))) hwRow_congr Finset.univ ∅
    (Finset.disjoint_empty_right _) (fun _ ↦ 0) _ fun f _ hfinj ↦ ?_
  rw [Finset.union_empty] at hfinj
  have hsum_f : s * (s - 1) / 2 ≤ ∑ a : Fin s, f a := by
    simpa using sum_injOn_ge_choose_two (Finset.univ : Finset (Fin s)) f hfinj
  have hadd : ∑ a : Fin s, f a ≤ ∑ a : Fin s, (f a - k (rowEmb a)) + ∑ a : Fin s, k (rowEmb a) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ le_tsub_add
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left ν (by omega)

/-- **General $p$-Adic Mahler Interpolation Determinant Valuation Lower Bound (`1 ≤ ν`)**. -/
theorem padicValRat_interp_det_ge_of_one_le {p N ν c n : ℕ} (hp : p.Prime) (hν : 1 ≤ ν)
    (hc : 1 ≤ c) (hcop : Nat.Coprime p c) (k : Fin N → ℕ) (w : Fin N → ℤ) (x : Fin N → ℤ)
    (z : ℚ) (u : Fin N → ℚ) (hz : IsPadicInt p z) (hz1 : PadicCongr p ν z 1)
    (hu : ∀ j : Fin N, IsPadicInt p (u j) ∧ PadicCongr p ν (u j) 1)
    (hpow : ∀ j : Fin N, PadicCongr p n ((u j) ^ c) (z ^ (x j))) (hn : ν * N ≤ n) :
    let M : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) * (u j) ^ (w i)
    IsPadicInt p M.det ∧ (M.det ≠ 0 →
      (ν : ℤ) * (((N * (N - 1) / 2 : ℕ) : ℤ) - ∑ i : Fin N, (k i : ℤ)) ≤ padicValRat p M.det) := by
  intro M
  rcases eq_or_ne N 0 with rfl | hN_ne
  · rw [show M.det = 1 from Matrix.det_fin_zero]
    exact ⟨isPadicInt_one hp, fun _ ↦ by simp⟩
  have hn1 : 1 ≤ n :=
    (Nat.succ_le_of_lt (Nat.mul_pos hν (Nat.one_le_iff_ne_zero.mpr hN_ne))).trans hn
  let M₀ : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
    (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) *
      mahlerPow z (w i) ((x j : ℚ) / (c : ℚ)) n
  let E : Matrix (Fin N) (Fin N) ℚ := M - M₀
  have hM_decomp : M = M₀ + E := by simp [E]
  have hE_congr : ∀ (i j : Fin N), PadicCongr p n (E i j) 0 := fun i j ↦ by
    have hu_mah := padicCongr_zpow_mahlerPow_of_one_le hp hν hc hcop hn1 hz hz1
      (hu j).1 (hu j).2 (x j) (hpow j) (w i)
    have hmc_int : IsPadicInt p
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ)) :=
      eval_multichoose_intCast (k i) (x j) ▸ isPadicInt_intCast hp _
    simpa only [E, M, M₀, Matrix.sub_apply, Matrix.of_apply, sub_self] using
      (padicCongr_mul_isPadicInt_left hp hmc_int hu_mah).sub hp (padicCongr_refl hp n (M₀ i j))
  obtain ⟨L, coeffRow, basisVal, hbasis_int, hwRow_congr, hM₀_entry⟩ :=
    exists_mahlerRow_decomp (n := n) hp hν hc hcop k w x z hz hz1
  let K_nat : ℕ := ν * (N * (N - 1) / 2 - ∑ i : Fin N, k i)
  have hdet_congr : PadicCongr p K_nat M.det 0 := by
    have hM_eq_mix : M = Matrix.of fun i j ↦
        if i ∈ (Finset.univ : Finset (Fin N)) then M₀ i j + E i j else M₀ i j :=
      Matrix.ext fun i j ↦ by simp [hM_decomp]
    rw [hM_eq_mix, det_rowMix_add (Finset.univ : Finset (Fin N)) M₀ E M₀]
    refine padicCongr_sum_zero hp (Finset.univ : Finset (Fin N)).powerset _ fun S _ ↦ ?_
    have hS_mat : (Matrix.of fun i j ↦
        if i ∈ S then E i j else if i ∈ (Finset.univ : Finset (Fin N)) then M₀ i j else M₀ i j) =
        (Matrix.of fun i j ↦ if i ∈ S then E i j else M₀ i j) := Matrix.ext fun i j ↦ by simp
    rw [hS_mat]
    obtain ⟨E', hE'_int, hscale_eq⟩ :=
      padicCongr_det_scale_rows hp S E (fun i _ j ↦ hE_congr i j) M₀
    rw [hscale_eq]
    let B_S : ℕ := ν * ((Sᶜ.card * (Sᶜ.card - 1) / 2) - ∑ i : Fin N, k i)
    have hcompl_eq : (Matrix.of fun i j ↦ if i ∈ S then E' i j else M₀ i j) =
        (Matrix.of fun i j ↦ if i ∈ Sᶜ then ∑ r ∈ Finset.range L, coeffRow i r * basisVal r j
          else if i ∈ (∅ : Finset (Fin N)) then basisVal 0 j else E' i j) :=
      Matrix.ext fun i j ↦ by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [M₀, hi, hM₀_entry i j]
    rw [hcompl_eq]
    have hdet_Sc := padicCongr_det_rowExpansion (L := L) hp E' hE'_int basisVal hbasis_int coeffRow
      (fun i r ↦ ν * (r - k i)) hwRow_congr Sᶜ ∅ (Finset.disjoint_empty_right _)
      (fun _ ↦ 0) B_S fun f _ hfinj ↦ by
        rw [Finset.union_empty] at hfinj
        have hsum_f := sum_injOn_ge_choose_two Sᶜ f hfinj
        have hk_sub : ∑ i ∈ Sᶜ, k i ≤ ∑ i : Fin N, k i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        have hadd : ∑ i ∈ Sᶜ, f i ≤ ∑ i ∈ Sᶜ, (f i - k i) + ∑ i ∈ Sᶜ, k i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ le_tsub_add
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left ν (by omega)
    have hp_factor : PadicCongr p (S.card * n) ((p : ℚ) ^ (S.card * n)) 0 := by
      simpa using padicCongr_pow_prime_mul_intCast hp (S.card * n) 1
    have hprod_S := padicCongr_mul_zero hp hp_factor hdet_Sc
    have hquad : N * (N - 1) / 2 ≤ S.card * N + Sᶜ.card * (Sᶜ.card - 1) / 2 := by
      have hq := minor_quad_ineq S.card Sᶜ.card
      rwa [show S.card + Sᶜ.card = N by simp] at hq
    have hexp_le : K_nat ≤ S.card * n + B_S := by
      have hSn : S.card * (ν * N) ≤ S.card * n := Nat.mul_le_mul_left S.card hn
      have h1 : N * (N - 1) / 2 - ∑ i : Fin N, k i ≤
          S.card * N + (Sᶜ.card * (Sᶜ.card - 1) / 2 - ∑ i : Fin N, k i) := by omega
      have h2 : K_nat ≤ ν * S.card * N + B_S := by
        dsimp only [K_nat, B_S]
        linarith [Nat.mul_le_mul_left ν h1]
      have h3 : ν * S.card * N = S.card * (ν * N) := by ring
      omega
    exact hprod_S.mono hexp_le
  refine ⟨by simpa using hdet_congr.1, fun hne ↦ ?_⟩
  rcases hdet_congr.2 with h0 | hval
  · exact absurd h0 hne
  · rw [sub_zero] at hval
    refine le_trans ?_ hval
    dsimp only [K_nat]
    rw [Nat.cast_mul]
    by_cases hk_le : ∑ i : Fin N, k i ≤ N * (N - 1) / 2
    · rw [Nat.cast_sub hk_le, Nat.cast_sum]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hk_le), Nat.cast_zero, mul_zero]
      have hsumZ : ((N * (N - 1) / 2 : ℕ) : ℤ) ≤ ∑ i : Fin N, (k i : ℤ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast (Nat.le_of_not_le hk_le)
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ν) (sub_nonpos.mpr hsumZ)

/-- **Main $p$-Adic Mahler Interpolation Determinant Valuation Lower Bound**. -/
theorem padicValRat_interp_det_ge {p N c n : ℕ} (hp : p.Prime) (hc : 1 ≤ c) (hcop : Nat.Coprime p c)
    (k : Fin N → ℕ) (w : Fin N → ℤ) (x : Fin N → ℤ) (z : ℚ) (u : Fin N → ℚ) (hz : IsPadicInt p z)
    (hz1 : PadicCongr p (if p = 2 then 2 else 1) z 1)
    (hu : ∀ j : Fin N, IsPadicInt p (u j) ∧ PadicCongr p (if p = 2 then 2 else 1) (u j) 1)
    (hpow : ∀ j : Fin N, PadicCongr p n ((u j) ^ c) (z ^ (x j)))
    (hn : (if p = 2 then 2 else 1) * N ≤ n) :
    let M : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k i)).eval (x j : ℚ) * (u j) ^ (w i)
    IsPadicInt p M.det ∧ (M.det ≠ 0 →
      ((if p = 2 then 2 else 1 : ℕ) : ℤ) * (((N * (N - 1) / 2 : ℕ) : ℤ) - ∑ i : Fin N, (k i : ℤ)) ≤
        padicValRat p M.det) :=
  padicValRat_interp_det_ge_of_one_le hp (one_le_padicOrder p) hc hcop k w x z u hz hz1 hu hpow hn

/-- Variant of `padicValRat_interp_det_ge` stated directly on `interpMatrix k w x u`. -/
theorem padicValRat_interpMatrix_det_ge {p N c n : ℕ} (hp : p.Prime) (hc : 1 ≤ c)
    (hcop : Nat.Coprime p c) (k : Fin N → ℕ) (w : Fin N → ℤ) (x : Fin N → ℤ) (z : ℚ)
    (u : Fin N → ℚ) (hz : IsPadicInt p z) (hz1 : PadicCongr p (if p = 2 then 2 else 1) z 1)
    (hu : ∀ j : Fin N, IsPadicInt p (u j) ∧ PadicCongr p (if p = 2 then 2 else 1) (u j) 1)
    (hpow : ∀ j : Fin N, PadicCongr p n ((u j) ^ c) (z ^ (x j)))
    (hn : (if p = 2 then 2 else 1) * N ≤ n) :
    IsPadicInt p (interpMatrix k w x u).det ∧ ((interpMatrix k w x u).det ≠ 0 →
      ((if p = 2 then 2 else 1 : ℕ) : ℤ) * (((N * (N - 1) / 2 : ℕ) : ℤ) - ∑ i : Fin N, (k i : ℤ)) ≤
        padicValRat p (interpMatrix k w x u).det) :=
  padicValRat_interp_det_ge hp hc hcop k w x z u hz hz1 hu hpow hn

/-! ### 4. Concrete Attainment Ground Producers and Hypothesis-Sharpness Counterexamples -/

/-- **Exact Attainment at an Odd Prime ($p = 3$, $N = 2$)**: $\det M = 3$ and $v_3(\det M) = 1$. -/
theorem padicValRat_interp_det_eq_three :
    let M := interpMatrix (![0, 0] : Fin 2 → ℕ) (![0, 1] : Fin 2 → ℤ)
      (![0, 1] : Fin 2 → ℤ) (![1, 4] : Fin 2 → ℚ)
    PadicCongr 3 1 4 1 ∧ M.det = 3 ∧ padicValRat 3 M.det = 1 := by
  intro M
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hdet : M.det = 3 := by
    simp [Matrix.det_fin_two, M, interpMatrix]
    norm_num
  refine ⟨padicCongr_of_sub_eq_pow_mul hp3 1 (by norm_num), hdet, ?_⟩
  rw [hdet, show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl]
  exact padicValRat.self (by norm_num : 1 < 3)

/-- **Exact Attainment at $p = 2, N = 2$**: $\det M = 4$ and $v_2(\det M) = 2$. -/
theorem padicValRat_interp_det_eq_two :
    let M := interpMatrix (![0, 0] : Fin 2 → ℕ) (![0, 1] : Fin 2 → ℤ)
      (![0, 1] : Fin 2 → ℤ) (![1, 5] : Fin 2 → ℚ)
    PadicCongr 2 2 5 1 ∧ M.det = 4 ∧ padicValRat 2 M.det = 2 := by
  intro M
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdet : M.det = 4 := by
    simp [Matrix.det_fin_two, M, interpMatrix]
    norm_num
  refine ⟨padicCongr_of_sub_eq_pow_mul Nat.prime_two 1 (by norm_num), hdet, ?_⟩
  rw [hdet, show (4 : ℚ) = ((2 : ℕ) : ℚ) ^ 2 by norm_num, padicValRat.pow,
    padicValRat.self Nat.one_lt_two]
  norm_num

/-- **Sharpness of $z \equiv 1 \pmod 4$ at $p = 2$**: $z = 3$ gives $v_2(\det M) = 1 < 2$. -/
theorem padicValRat_lt_two_adic_order_one :
    let M := interpMatrix (![0, 0] : Fin 2 → ℕ) (![0, 1] : Fin 2 → ℤ)
      (![0, 1] : Fin 2 → ℤ) (![1, 3] : Fin 2 → ℚ)
    PadicCongr 2 1 3 1 ∧ M.det ≠ 0 ∧ padicValRat 2 M.det < 2 := by
  intro M
  have hdet : M.det = 2 := by
    simp [Matrix.det_fin_two, M, interpMatrix]
    norm_num
  refine ⟨padicCongr_of_sub_eq_pow_mul Nat.prime_two 1 (by norm_num), by simp [hdet], ?_⟩
  rw [hdet, show (2 : ℚ) = ((2 : ℕ) : ℚ) from rfl, padicValRat.self Nat.one_lt_two]
  norm_num

/-- **Sharpness of $\nu N \le n$**: at $p = 3, N = 3, n = 1 < 3$, $v_3(\det M) = 1 < 2$. -/
theorem padicValRat_lt_of_perturbation_lt :
    let k : Fin 3 → ℕ := ![0, 1, 0]
    let M := interpMatrix k (![0, 0, 1] : Fin 3 → ℤ) (![0, 1, 0] : Fin 3 → ℤ)
      (![1, 1, 4] : Fin 3 → ℚ)
    (∀ j : Fin 3, PadicCongr 3 1 (((![1, 1, 4] : Fin 3 → ℚ) j) ^ 1)
      ((1 : ℚ) ^ ((![0, 1, 0] : Fin 3 → ℤ) j))) ∧ M.det ≠ 0 ∧
      padicValRat 3 M.det < (((3 * 2 / 2 : ℕ) : ℤ) - ∑ i : Fin 3, (k i : ℤ)) := by
  intro k M
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hdet : M.det = 3 := by
    simp [Matrix.det_fin_three, M, interpMatrix, k]
    norm_num
  refine ⟨fun j ↦ ?_, by simp [hdet], ?_⟩
  · fin_cases j
    · simpa using padicCongr_refl hp3 1 1
    · simpa using padicCongr_refl hp3 1 1
    · change PadicCongr 3 1 ((4 : ℚ) ^ 1) ((1 : ℚ) ^ (0 : ℤ))
      exact padicCongr_of_sub_eq_pow_mul hp3 1 (by norm_num)
  · have hsum : ∑ i : Fin 3, (k i : ℤ) = 1 := by simp [Fin.sum_univ_three, k]
    rw [hdet, hsum, show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl, padicValRat.self (by norm_num : 1 < 3)]
    norm_num

/-- **Sharpness of $\gcd(p, c) = 1$ in `padicCongr_zpow_mahlerPow`** at $p = 3, c = 3, n = 2$. -/
theorem not_padicCongr_mahlerPow_of_dvd_exp :
    PadicCongr 3 1 4 1 ∧ PadicCongr 3 2 ((4 : ℚ) ^ 3) ((1 : ℚ) ^ (0 : ℤ)) ∧
      ¬ PadicCongr 3 2 ((4 : ℚ) ^ (1 : ℤ)) (mahlerPow 1 1 ((0 : ℚ) / (3 : ℚ)) 2) := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  refine ⟨padicCongr_of_sub_eq_pow_mul hp3 1 (by norm_num),
    padicCongr_of_sub_eq_pow_mul hp3 7 (by norm_num), fun hbad ↦ ?_⟩
  have hmah : mahlerPow 1 1 ((0 : ℚ) / (3 : ℚ)) 2 = 1 := by
    simp [mahlerPow_zero_arg]
  rw [hmah, zpow_one, padicCongr_def, show (4 : ℚ) - 1 = ((3 : ℕ) : ℚ) by norm_num,
    padicValRat.self (by norm_num : 1 < 3)] at hbad
  rcases hbad.2 with heq | hle
  · norm_num at heq
  · norm_num at hle

end NumberTheory.DiophantineApproximation.PadicHankelVal
