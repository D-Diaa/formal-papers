module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurveCohomologyAlgebra
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even Subalgebra, Diagonal Pullback, and Diagonal Integrals on `C^n`

This module develops the commutative even subalgebra `EvenCohom g n` of `CurveCohomAlg g n`,
nilpotent exponentials `expNilp`, the Todd class `todd`, the diagonal pullback ring homomorphism
`diagPullback` (`eDiagPullback`), and the diagonal intersection integral `diagIntegral` satisfying
the exact base case and divisor-restriction recursion on `C^n`.

## Main declarations

* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom`: commutative `ℚ`-subalgebra of even classes.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.expNilp`: truncated exponential for deg `≥ 2`.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.todd`: Todd class `∏_a (1 + (1 - g) pt_a)`.
* `AlgebraicGeometry.BrillNoetherFormula.CurveCohomAlg.diagPullback`: diagonal pullback hom.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.eDiagPullback`: even diagonal pullback ring hom.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.diagIntegral`: `∫_{C^n} exp(D) * Todd(C^n)`.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherFormula

/-! ### 1. The Commutative Even Subalgebra `EvenCohom g n` -/

/-- The commutative `ℚ`-subalgebra of even-degree classes in `CurveCohomAlg g n`. -/
structure EvenCohom (g n : ℕ) : Type where
  /-- Underlying element of `CurveCohomAlg g n`. -/
  val : CurveCohomAlg g n
  /-- Proof that `val` is supported on basis tuples with evenly many odd entries. -/
  isEven : val.IsEven

namespace EvenCohom

variable {g n : ℕ}

@[ext]
lemma ext {x y : EvenCohom g n} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

instance : Zero (EvenCohom g n) := ⟨⟨0, CurveCohomAlg.IsEven.zero⟩⟩
instance : One (EvenCohom g n) := ⟨⟨1, CurveCohomAlg.IsEven.one⟩⟩
instance : Add (EvenCohom g n) := ⟨fun x y => ⟨x.val + y.val, x.isEven.add y.isEven⟩⟩
instance : Neg (EvenCohom g n) := ⟨fun x => ⟨-x.val, x.isEven.neg⟩⟩
instance : Sub (EvenCohom g n) := ⟨fun x y => ⟨x.val - y.val, x.isEven.sub y.isEven⟩⟩
instance : Mul (EvenCohom g n) := ⟨fun x y => ⟨x.val * y.val, x.isEven.mul y.isEven⟩⟩
instance : SMul ℚ (EvenCohom g n) := ⟨fun c x => ⟨c • x.val, x.isEven.smul c⟩⟩
instance : SMul ℕ (EvenCohom g n) := ⟨fun k x => ⟨k • x.val, by
  rw [← Nat.cast_smul_eq_nsmul ℚ]; exact x.isEven.smul _⟩⟩
instance : SMul ℤ (EvenCohom g n) := ⟨fun k x => ⟨k • x.val, by
  rw [← Int.cast_smul_eq_zsmul ℚ]; exact x.isEven.smul _⟩⟩
instance : NatCast (EvenCohom g n) := ⟨fun k => ⟨(k : CurveCohomAlg g n), by
  rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul ℚ]; exact CurveCohomAlg.IsEven.one.smul _⟩⟩
instance : IntCast (EvenCohom g n) := ⟨fun k => ⟨(k : CurveCohomAlg g n), by
  rw [← zsmul_one, ← Int.cast_smul_eq_zsmul ℚ]; exact CurveCohomAlg.IsEven.one.smul _⟩⟩
instance : Pow (EvenCohom g n) ℕ := ⟨fun x k => ⟨x.val ^ k, x.isEven.pow k⟩⟩

@[simp] lemma zero_val : (0 : EvenCohom g n).val = 0 := rfl
@[simp] lemma one_val : (1 : EvenCohom g n).val = 1 := rfl
@[simp] lemma add_val (x y : EvenCohom g n) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : EvenCohom g n) : (-x).val = -x.val := rfl
@[simp] lemma sub_val (x y : EvenCohom g n) : (x - y).val = x.val - y.val := rfl
@[simp] lemma mul_val (x y : EvenCohom g n) : (x * y).val = x.val * y.val := rfl
@[simp] lemma smul_val (c : ℚ) (x : EvenCohom g n) : (c • x).val = c • x.val := rfl
@[simp] lemma pow_val (x : EvenCohom g n) (k : ℕ) : (x ^ k).val = x.val ^ k := rfl

instance : CommRing (EvenCohom g n) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul k a := k • a
  nsmul_zero a := ext (zero_smul ℕ a.val)
  nsmul_succ k a := ext (succ_nsmul a.val k)
  zsmul k a := k • a
  zsmul_zero' a := ext (zero_smul ℤ a.val)
  zsmul_succ' k a := ext (by
    change ((k.succ : ℤ) • a.val) = (k : ℤ) • a.val + a.val
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ]
    ext u; simp; ring)
  zsmul_neg' k a := ext (by
    change ((Int.negSucc k : ℤ) • a.val) = -(((k + 1 : ℕ) : ℤ) • a.val)
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ]
    ext u; simp [Int.negSucc_eq]; ring)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)
  left_distrib a b c := ext (left_distrib a.val b.val c.val)
  right_distrib a b c := ext (right_distrib a.val b.val c.val)
  zero_mul a := ext (zero_mul a.val)
  mul_zero a := ext (mul_zero a.val)
  mul_assoc a b c := ext (mul_assoc a.val b.val c.val)
  one_mul a := ext (one_mul a.val)
  mul_one a := ext (mul_one a.val)
  natCast_zero := ext Nat.cast_zero
  natCast_succ k := ext (Nat.cast_succ k)
  intCast_ofNat k := ext (Int.cast_natCast k)
  intCast_negSucc k := ext (Int.cast_negSucc k)
  npow k a := a ^ k
  npow_zero a := ext (pow_zero a.val)
  npow_succ k a := ext (pow_succ a.val k)
  mul_comm a b := ext (a.isEven.mul_comm b.val)

instance : Algebra ℚ (EvenCohom g n) where
  algebraMap :=
    { toFun := fun c => c • (1 : EvenCohom g n)
      map_one' := ext (one_smul ℚ (1 : CurveCohomAlg g n))
      map_mul' := fun a b => ext (by
        change (a * b) • (1 : CurveCohomAlg g n) = (a • 1) * (b • 1)
        rw [smul_mul_smul_comm, mul_one])
      map_zero' := ext (zero_smul ℚ (1 : CurveCohomAlg g n))
      map_add' := fun a b => ext (add_smul a b (1 : CurveCohomAlg g n)) }
  commutes' c x := mul_comm _ _
  smul_def' c x := ext (by change c • x.val = (c • (1 : CurveCohomAlg g n)) * x.val
                           rw [smul_mul_assoc, one_mul])

lemma sum_val {ι : Type*} (s : Finset ι) (f : ι → EvenCohom g n) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma prod_val_comm {ι : Type*} (s : Finset ι) (f : ι → EvenCohom g n) :
    (∏ i ∈ s, f i).val = s.noncommProd (fun i => (f i).val)
      (show (s : Set ι).Pairwise (Function.onFun Commute fun i => (f i).val) from
        fun a _ b _ _ => (f a).isEven.mul_comm (f b).val) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Finset.noncommProd_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_val, ih]

/-- Top-degree integral on `EvenCohom g n`. -/
def integral (x : EvenCohom g n) : ℚ := x.val.integral

@[simp] lemma integral_zero : integral (0 : EvenCohom g n) = 0 := rfl
@[simp] lemma integral_add (x y : EvenCohom g n) :
    integral (x + y) = integral x + integral y := rfl
@[simp] lemma integral_sub (x y : EvenCohom g n) :
    integral (x - y) = integral x - integral y := rfl
@[simp] lemma integral_neg (x : EvenCohom g n) :
    integral (-x) = -integral x := rfl
@[simp] lemma integral_smul (c : ℚ) (x : EvenCohom g n) :
    integral (c • x) = c * integral x := rfl

lemma integral_sum {ι : Type*} (s : Finset ι) (f : ι → EvenCohom g n) :
    integral (∑ i ∈ s, f i) = ∑ i ∈ s, integral (f i) := by
  unfold integral; rw [sum_val, CurveCohomAlg.integral_sum]

/-- Point class `pt_a` in `EvenCohom g n`. -/
def ePt (a : Fin n) : EvenCohom g n := ⟨CurveCohomAlg.pt a, CurveCohomAlg.isEven_pt a⟩

/-- Off-diagonal Künneth class `γ_{a, b}` in `EvenCohom g n`. -/
def eGamma (a b : Fin n) : EvenCohom g n :=
  ⟨CurveCohomAlg.gamma a b, CurveCohomAlg.isEven_gamma a b⟩

/-- Diagonal class `Δ_{a, b}` in `EvenCohom g n`. -/
def eDelta (a b : Fin n) : EvenCohom g n :=
  ⟨CurveCohomAlg.delta a b, CurveCohomAlg.isEven_delta a b⟩

/-- Symmetric point sum `X = ∑_a pt_a` in `EvenCohom g n`. -/
def eSumPt (g n : ℕ) : EvenCohom g n := ⟨CurveCohomAlg.sumPt g n, CurveCohomAlg.isEven_sumPt⟩

/-- Individual theta component `θ_i` in `EvenCohom g n`. -/
def eThetaComp (i : Fin g) : EvenCohom g n :=
  ⟨CurveCohomAlg.thetaComp i, CurveCohomAlg.isEven_thetaComp i⟩

/-- Theta class `θ` in `EvenCohom g n`. -/
def eTheta (g n : ℕ) : EvenCohom g n := ⟨CurveCohomAlg.theta g n, CurveCohomAlg.isEven_theta⟩

@[simp] lemma ePt_val (a : Fin n) : (ePt (g := g) a).val = CurveCohomAlg.pt a := rfl
@[simp] lemma eGamma_val (a b : Fin n) : (eGamma (g := g) a b).val = CurveCohomAlg.gamma a b := rfl
@[simp] lemma eDelta_val (a b : Fin n) : (eDelta (g := g) a b).val = CurveCohomAlg.delta a b := rfl
@[simp] lemma eSumPt_val : (eSumPt g n).val = CurveCohomAlg.sumPt g n := rfl
@[simp] lemma eThetaComp_val (i : Fin g) :
    (eThetaComp (n := n) i).val = CurveCohomAlg.thetaComp i := rfl
@[simp] lemma eTheta_val : (eTheta g n).val = CurveCohomAlg.theta g n := rfl

lemma eDelta_eq (a b : Fin n) : eDelta (g := g) a b = ePt a + ePt b + eGamma a b := rfl
lemma eSumPt_eq : eSumPt g n = ∑ a : Fin n, ePt a :=
  ext (by rw [eSumPt_val, sum_val, CurveCohomAlg.sumPt_eq]; rfl)
lemma eTheta_eq : eTheta g n = ∑ i : Fin g, eThetaComp i :=
  ext (by rw [eTheta_val, sum_val, CurveCohomAlg.theta_eq]; rfl)

lemma ePt_sq (a : Fin n) : ePt (g := g) a * ePt a = 0 := ext (CurveCohomAlg.pt_mul_pt_self a)
lemma eGamma_symm {a b : Fin n} (hab : a ≠ b) : eGamma (g := g) a b = eGamma b a :=
  ext (CurveCohomAlg.gamma_symm hab)
lemma eDelta_symm {a b : Fin n} (hab : a ≠ b) : eDelta (g := g) a b = eDelta b a :=
  ext (CurveCohomAlg.delta_symm hab)
lemma eGamma_mul_ePt_left (a b : Fin n) : eGamma (g := g) a b * ePt a = 0 :=
  ext (CurveCohomAlg.gamma_mul_pt_left a b)
lemma eGamma_mul_ePt_right {a b : Fin n} (hab : a ≠ b) : eGamma (g := g) a b * ePt b = 0 :=
  ext (CurveCohomAlg.gamma_mul_pt_right hab)
lemma eDelta_mul_ePt_left (a b : Fin n) : eDelta (g := g) a b * ePt a = ePt a * ePt b :=
  ext CurveCohomAlg.delta_mul_pt_left
lemma eDelta_mul_ePt_right {a b : Fin n} (hab : a ≠ b) :
    eDelta (g := g) a b * ePt b = ePt a * ePt b :=
  ext (CurveCohomAlg.delta_mul_pt_right hab)
lemma eGamma_sq {a b : Fin n} (hab : a ≠ b) :
    eGamma (g := g) a b * eGamma a b = (-2 * (g : ℚ)) • (ePt a * ePt b) :=
  ext (CurveCohomAlg.gamma_mul_gamma_self hab)
lemma eDelta_sq {a b : Fin n} (hab : a ≠ b) :
    eDelta (g := g) a b * eDelta a b = (2 - 2 * (g : ℚ)) • (ePt a * ePt b) :=
  ext (CurveCohomAlg.delta_mul_delta_self hab)
lemma eGamma_mul_eGamma_chain (a b c : Fin n) :
    eGamma (g := g) a b * eGamma b c = ePt b * eGamma a c :=
  ext (CurveCohomAlg.gamma_mul_gamma_chain a b c)
lemma eTheta_eq_eSumPt_sub_eGamma :
    eTheta g n = (g : ℚ) • eSumPt g n -
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), eGamma p.1 p.2 :=
  ext (by simpa [sum_val] using CurveCohomAlg.theta_eq_sumPt_sub_gamma (g := g) (n := n))
lemma eThetaComp_sq (i : Fin g) : eThetaComp (n := n) i * eThetaComp i = 0 :=
  ext (CurveCohomAlg.thetaComp_sq i)

/-- Minimum cohomological degree predicate on `EvenCohom g n`. -/
def HasMinDeg (d : ℕ) (x : EvenCohom g n) : Prop := x.val.HasMinDeg d

lemma HasMinDeg.zero (d : ℕ) : (0 : EvenCohom g n).HasMinDeg d := CurveCohomAlg.HasMinDeg.zero d
lemma HasMinDeg.add {d : ℕ} {x y : EvenCohom g n}
    (hx : x.HasMinDeg d) (hy : y.HasMinDeg d) : (x + y).HasMinDeg d :=
  CurveCohomAlg.HasMinDeg.add hx hy
lemma HasMinDeg.neg {d : ℕ} {x : EvenCohom g n} (hx : x.HasMinDeg d) : (-x).HasMinDeg d :=
  CurveCohomAlg.HasMinDeg.neg hx
lemma HasMinDeg.sub {d : ℕ} {x y : EvenCohom g n}
    (hx : x.HasMinDeg d) (hy : y.HasMinDeg d) : (x - y).HasMinDeg d :=
  CurveCohomAlg.HasMinDeg.sub hx hy
lemma HasMinDeg.smul {d : ℕ} (c : ℚ) {x : EvenCohom g n} (hx : x.HasMinDeg d) :
    (c • x).HasMinDeg d := CurveCohomAlg.HasMinDeg.smul c hx
lemma HasMinDeg.mul {d₁ d₂ : ℕ} {x y : EvenCohom g n}
    (hx : x.HasMinDeg d₁) (hy : y.HasMinDeg d₂) : (x * y).HasMinDeg (d₁ + d₂) :=
  CurveCohomAlg.HasMinDeg.mul hx hy
lemma HasMinDeg.pow {d : ℕ} {x : EvenCohom g n} (hx : x.HasMinDeg d) (k : ℕ) :
    (x ^ k).HasMinDeg (k * d) := CurveCohomAlg.HasMinDeg.pow hx k

lemma HasMinDeg.sum {ι : Type*} {d : ℕ} {s : Finset ι} {f : ι → EvenCohom g n}
    (hf : ∀ i ∈ s, (f i).HasMinDeg d) : (∑ i ∈ s, f i).HasMinDeg d := by
  unfold HasMinDeg; rw [sum_val]
  exact CurveCohomAlg.HasMinDeg.sum fun i hi => hf i hi

lemma eq_zero_of_hasMinDeg_gt {x : EvenCohom g n} {d : ℕ} (hd : 2 * n < d)
    (hx : x.HasMinDeg d) : x = 0 :=
  ext (CurveCohomAlg.eq_zero_of_hasMinDeg_gt hd hx)

lemma pow_eq_zero_of_hasMinDeg_two {x : EvenCohom g n} (hx : x.HasMinDeg 2) {k : ℕ} (hk : n < k) :
    x ^ k = 0 :=
  eq_zero_of_hasMinDeg_gt (by omega) (hx.pow k)

lemma hasMinDeg_ePt (a : Fin n) : (ePt (g := g) a).HasMinDeg 2 := CurveCohomAlg.hasMinDeg_pt a
lemma hasMinDeg_eGamma (a b : Fin n) : (eGamma (g := g) a b).HasMinDeg 2 :=
  CurveCohomAlg.hasMinDeg_gamma a b
lemma hasMinDeg_eDelta (a b : Fin n) : (eDelta (g := g) a b).HasMinDeg 2 :=
  CurveCohomAlg.hasMinDeg_delta a b
lemma hasMinDeg_eSumPt : (eSumPt g n).HasMinDeg 2 := CurveCohomAlg.hasMinDeg_sumPt
lemma hasMinDeg_eThetaComp (i : Fin g) : (eThetaComp (n := n) i).HasMinDeg 2 :=
  CurveCohomAlg.hasMinDeg_thetaComp i
lemma hasMinDeg_eTheta : (eTheta g n).HasMinDeg 2 := CurveCohomAlg.hasMinDeg_theta

/-! ### 2. Nilpotent Exponential and Todd Class -/

/-- Truncated exponential `∑_{k=0}^n x^k / k!` in `EvenCohom g n`. -/
def expNilp (x : EvenCohom g n) : EvenCohom g n :=
  ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℚ)⁻¹) • (x ^ k)

lemma expNilp_zero : expNilp (0 : EvenCohom g n) = 1 := by
  unfold expNilp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

lemma expNilp_add {x y : EvenCohom g n} (hx : x.HasMinDeg 2) (hy : y.HasMinDeg 2) :
    expNilp (x + y) = expNilp x * expNilp y := by
  unfold expNilp
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((k.factorial : ℚ)⁻¹) • (x + y) ^ k =
      ∑ i ∈ Finset.range (k + 1),
        (((i.factorial : ℚ)⁻¹) • x ^ i) *
          ((((k - i).factorial : ℚ)⁻¹) • y ^ (k - i)) := by
    intro k _
    rw [add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    have hch := Nat.choose_mul_factorial_mul_factorial hik
    have hchq : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
        (k.factorial : ℚ) := by exact_mod_cast hch
    have hf1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hf2 : ((k - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    have hf3 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
    linarith
  rw [Finset.sum_congr rfl hterm]
  -- Reindex `∑_{k ≤ n} ∑_{i ≤ k}` to `∑_{i ≤ n} ∑_{j ≤ n}` via nilpotency (`i + j > n`).
  have hzero : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), n < i + j →
      (((i.factorial : ℚ)⁻¹) • x ^ i) * (((j.factorial : ℚ)⁻¹) • y ^ j) = 0 := by
    intro i _ j _ hij
    rw [smul_mul_smul_comm]
    have hdeg : (x ^ i * y ^ j).HasMinDeg (2 * (i + j)) := by
      have h1 : 2 * (i + j) = i * 2 + j * 2 := by ring
      rw [h1]
      exact (hx.pow i).mul (hy.pow j)
    rw [eq_zero_of_hasMinDeg_gt (by omega) hdeg, smul_zero]
  have hrhs : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (((i.factorial : ℚ)⁻¹) • x ^ i) * (((j.factorial : ℚ)⁻¹) • y ^ j) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        (((p.1.factorial : ℚ)⁻¹) • x ^ p.1) *
          (((p.2.factorial : ℚ)⁻¹) • y ^ p.2) := by
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    simp only [Finset.mem_product, Finset.mem_filter, not_and, not_le] at hp hnot
    exact hzero p.1 hp.1 p.2 hp.2 (hnot hp)
  rw [hrhs]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Prod.fst h
    have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd h
    have h1' : p₁.1 = p₂.1 := by omega
    cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at *; exact ⟨h1', h2⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · ext <;> simp
  · intro p _; rfl

lemma expNilp_sum {ι : Type*} (s : Finset ι) (f : ι → EvenCohom g n)
    (hf : ∀ i ∈ s, (f i).HasMinDeg 2) :
    expNilp (∑ i ∈ s, f i) = ∏ i ∈ s, expNilp (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [expNilp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      expNilp_add (hf a (Finset.mem_insert_self a s))
        (HasMinDeg.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma expNilp_of_sq_eq_zero {x : EvenCohom g n} (hsq : x * x = 0) (hn : 1 ≤ n) :
    expNilp x = 1 + x := by
  unfold expNilp
  have hpow : ∀ k, 2 ≤ k → x ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, pow_two, hsq, zero_mul]
  have hsplit : Finset.range (n + 1) = {0, 1} ∪ (Finset.range (n + 1)).filter (2 ≤ ·) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter]; omega
  rw [hsplit, Finset.sum_union]
  · have htail : ∑ k ∈ (Finset.range (n + 1)).filter (2 ≤ ·),
        ((k.factorial : ℚ)⁻¹) • x ^ k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      rw [hpow k (Finset.mem_filter.mp hk).2, smul_zero]
    rw [htail, add_zero, Finset.sum_pair (by omega)]
    simp
  · rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    have := (Finset.mem_filter.mp hk2).2; omega

lemma expNilp_smul_ePt (c : ℚ) (a : Fin n) :
    expNilp (c • ePt (g := g) a) = 1 + c • ePt a := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos a).ne'
  refine expNilp_of_sq_eq_zero ?_ hn
  rw [smul_mul_smul_comm, ePt_sq, smul_zero]

lemma expNilp_smul_eDelta (c : ℚ) {a b : Fin n} (hab : a ≠ b) :
    expNilp (c • eDelta (g := g) a b) =
      1 + c • eDelta a b + (c ^ 2 * (1 - (g : ℚ))) • (ePt a * ePt b) := by
  have hn : 2 ≤ n := by
    by_contra hlt
    have hle : n ≤ 1 := by omega
    exact hab (Fin.ext (by omega))
  have h3 : (c • eDelta (g := g) a b) ^ 3 = 0 := by
    rw [pow_succ, pow_two, smul_mul_smul_comm, smul_mul_smul_comm, eDelta_sq hab,
      smul_mul_assoc, mul_assoc (ePt a) (ePt b) (eDelta a b), mul_comm (ePt b) (eDelta a b),
      eDelta_mul_ePt_right hab, ← mul_assoc (ePt a) (ePt a), ePt_sq, zero_mul, smul_zero,
      smul_zero]
  have hge3 : ∀ k, 3 ≤ k → (c • eDelta (g := g) a b) ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, h3, zero_mul]
  unfold expNilp
  have hsplit : Finset.range (n + 1) = {0, 1, 2} ∪ (Finset.range (n + 1)).filter (3 ≤ ·) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter]; omega
  rw [hsplit, Finset.sum_union]
  · have htail : ∑ k ∈ (Finset.range (n + 1)).filter (3 ≤ ·),
        ((k.factorial : ℚ)⁻¹) • (c • eDelta (g := g) a b) ^ k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      rw [hge3 k (Finset.mem_filter.mp hk).2, smul_zero]
    rw [htail, add_zero, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h2 : (c • eDelta (g := g) a b) ^ 2 =
        (c ^ 2 * (2 - 2 * (g : ℚ))) • (ePt a * ePt b) := by
      rw [pow_two, smul_mul_smul_comm, eDelta_sq hab, smul_smul, pow_two]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
      pow_one, Nat.factorial_two, Nat.cast_ofNat, h2, smul_smul, ← add_assoc]
    have hc : (2 : ℚ)⁻¹ * (c ^ 2 * (2 - 2 * (g : ℚ))) = c ^ 2 * (1 - (g : ℚ)) := by ring
    rw [hc, one_mul]
  · rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    have := (Finset.mem_filter.mp hk2).2; omega

/-- Todd class `∏_{a : Fin n} (1 + (1 - g) pt_a)` of `C^n`. -/
def todd (g n : ℕ) : EvenCohom g n :=
  ∏ a : Fin n, (1 + (1 - (g : ℚ)) • ePt a)

lemma prod_ePt_val (S : Finset (Fin n)) :
    (∏ a ∈ S, ePt (g := g) a).val =
      CurveCohomAlg.basis (fun a : Fin n => if a ∈ S then .pt else .one) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, one_val, Finset.notMem_empty, ↓reduceIte]
    ext u; simp [CurveCohomAlg.one_coeff, CurveCohomAlg.basis_coeff]; rfl
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, mul_val, ih, ePt_val, CurveCohomAlg.pt_eq, CurveCohomAlg.single_eq,
      CurveCohomAlg.basis_mul_basis]
    have hks : koszulSign (CurveCohomAlg.insTuple a (CurveBasis.pt (g := g)))
        (fun c : Fin n => if c ∈ S then (CurveBasis.pt (g := g)) else .one) = 1 := by
      rw [koszulSign_eq]
      have hempty : (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ (CurveCohomAlg.insTuple a (CurveBasis.pt (g := g)) p.2).isOdd ∧
            (if p.1 ∈ S then (CurveBasis.pt (g := g)) else .one).isOdd) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ h
        split_ifs at h <;> simp at h
      rw [hempty, Finset.card_empty, pow_zero]
    have hmc : mulTupleCoeff (CurveCohomAlg.insTuple a (CurveBasis.pt (g := g)))
        (fun c : Fin n => if c ∈ S then (CurveBasis.pt (g := g)) else .one) = 1 := by
      rw [mulTupleCoeff_eq, hks, one_mul]
      apply Finset.prod_eq_one; intro c _
      by_cases hca : c = a
      · subst hca; simp [CurveCohomAlg.insTuple_eq, ha]
      · simp only [CurveCohomAlg.insTuple_eq, Function.update_of_ne hca, oneTuple_apply]
        split_ifs <;> rfl
    have ht : mulTupleTarget (CurveCohomAlg.insTuple a (CurveBasis.pt (g := g)))
        (fun c : Fin n => if c ∈ S then (CurveBasis.pt (g := g)) else .one) =
        (fun c : Fin n => if c ∈ insert a S then (CurveBasis.pt (g := g)) else .one) := by
      funext c
      by_cases hca : c = a
      · subst hca; simp [CurveCohomAlg.insTuple_eq, ha]
      · simp only [mulTupleTarget_apply, CurveCohomAlg.insTuple_eq, Function.update_of_ne hca,
          oneTuple_apply, Finset.mem_insert, hca, false_or]
        split_ifs <;> rfl
    rw [hmc, one_smul, ht]

private lemma prod_smul_eq {ι : Type*} (s : Finset ι) (c : ι → ℚ)
    (f : ι → EvenCohom g n) :
    ∏ i ∈ s, c i • f i = (∏ i ∈ s, c i) • ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
      smul_mul_smul_comm]

lemma integral_prod_one_add_ePt (c : Fin n → ℚ) :
    integral (∏ a : Fin n, (1 + c a • ePt (g := g) a)) = ∏ a : Fin n, c a := by
  classical
  have hexp : ∏ a : Fin n, (1 + c a • ePt (g := g) a) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ a ∈ S, c a) • ∏ a ∈ S, ePt (g := g) a := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => prod_smul_eq S c _
  rw [hexp, integral_sum, Finset.sum_eq_single Finset.univ]
  · rw [integral_smul]
    have h1 : integral (∏ a : Fin n, ePt (g := g) a) = 1 := by
      unfold integral
      rw [CurveCohomAlg.integral_eq, prod_ePt_val, CurveCohomAlg.basis_coeff]
      have hpt : (fun a : Fin n => if a ∈ (Finset.univ : Finset (Fin n)) then
          (CurveBasis.pt (g := g)) else .one) = ptTuple g n := by
        funext a; simp
      rw [hpt]; simp
    rw [h1, mul_one]
  · intro S _ hS
    rw [integral_smul]
    have h0 : integral (∏ a ∈ S, ePt (g := g) a) = 0 := by
      unfold integral
      rw [CurveCohomAlg.integral_eq, prod_ePt_val, CurveCohomAlg.basis_coeff]
      have hne : (fun a : Fin n => if a ∈ S then (CurveBasis.pt (g := g)) else .one) ≠
          ptTuple g n := by
        intro heq
        apply hS
        ext a
        simp only [Finset.mem_univ, iff_true]
        have ha := congrFun heq a
        by_contra hnot
        simp [hnot] at ha
      simp [hne.symm]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim

lemma integral_eq (x : EvenCohom g n) : integral x = x.val.integral := rfl
lemma expNilp_eq (x : EvenCohom g n) :
    expNilp x = ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℚ)⁻¹) • x ^ k := rfl
lemma todd_eq (g n : ℕ) : todd g n = ∏ a : Fin n, (1 + (1 - (g : ℚ)) • ePt a) := rfl

end EvenCohom

/-! ### 3. Diagonal Pullback Homomorphism `diagPullback` -/

namespace CurveCohomAlg

open scoped BigOperators

variable {g n : ℕ}

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h]
  simp [pow_add, pow_mul]

private lemma mulOne_interchange (x y z w : CurveBasis g) :
    (CurveBasis.mulOne x z).1 * (CurveBasis.mulOne y w).1 *
      (CurveBasis.mulOne (CurveBasis.mulOne x z).2 (CurveBasis.mulOne y w).2).1 =
    (if y.isOdd && z.isOdd then (-1 : ℚ) else 1) *
      ((CurveBasis.mulOne x y).1 * (CurveBasis.mulOne z w).1 *
        (CurveBasis.mulOne (CurveBasis.mulOne x y).2 (CurveBasis.mulOne z w).2).1) ∧
    ((CurveBasis.mulOne x z).1 * (CurveBasis.mulOne y w).1 *
      (CurveBasis.mulOne (CurveBasis.mulOne x z).2 (CurveBasis.mulOne y w).2).1 ≠ 0 →
      (CurveBasis.mulOne (CurveBasis.mulOne x z).2 (CurveBasis.mulOne y w).2).2 =
        (CurveBasis.mulOne (CurveBasis.mulOne x y).2 (CurveBasis.mulOne z w).2).2) := by
  -- `(x*z)*(y*w) = x*(z*(y*w)) = x*((z*y)*w) = ± x*((y*z)*w) = ± x*(y*(z*w)) = ± (x*y)*(z*w)`.
  obtain ⟨h1c, h1t⟩ := CurveBasis.mulOne_assoc x z (CurveBasis.mulOne y w).2
  obtain ⟨h2c, h2t⟩ := CurveBasis.mulOne_assoc z y w
  obtain ⟨h3c, h3t⟩ := CurveBasis.mulOne_comm z y
  obtain ⟨h4c, h4t⟩ := CurveBasis.mulOne_assoc y z w
  obtain ⟨h5c, h5t⟩ := CurveBasis.mulOne_assoc x y (CurveBasis.mulOne z w).2
  have hcomm_bool : (z.isOdd && y.isOdd) = (y.isOdd && z.isOdd) := Bool.and_comm _ _
  rw [hcomm_bool] at h3c
  constructor
  · have hL : (CurveBasis.mulOne x z).1 * (CurveBasis.mulOne y w).1 *
        (CurveBasis.mulOne (CurveBasis.mulOne x z).2 (CurveBasis.mulOne y w).2).1 =
        (CurveBasis.mulOne y w).1 *
          ((CurveBasis.mulOne z (CurveBasis.mulOne y w).2).1 *
            (CurveBasis.mulOne x (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).2).1) := by
      calc
        _ = (CurveBasis.mulOne y w).1 *
            ((CurveBasis.mulOne x z).1 *
              (CurveBasis.mulOne (CurveBasis.mulOne x z).2 (CurveBasis.mulOne y w).2).1) := by ring
        _ = _ := by rw [h1c]
    have hR : (CurveBasis.mulOne x y).1 * (CurveBasis.mulOne z w).1 *
        (CurveBasis.mulOne (CurveBasis.mulOne x y).2 (CurveBasis.mulOne z w).2).1 =
        (CurveBasis.mulOne z w).1 *
          ((CurveBasis.mulOne y (CurveBasis.mulOne z w).2).1 *
            (CurveBasis.mulOne x (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).2).1) := by
      calc
        _ = (CurveBasis.mulOne z w).1 *
            ((CurveBasis.mulOne x y).1 *
              (CurveBasis.mulOne (CurveBasis.mulOne x y).2 (CurveBasis.mulOne z w).2).1) := by ring
        _ = _ := by rw [h5c]
    rw [hL, hR]
    by_cases hzy : (CurveBasis.mulOne z y).1 = 0
    · have hyz : (CurveBasis.mulOne y z).1 = 0 := by
        rw [h3c] at hzy
        have hs : (if y.isOdd && z.isOdd then (-1 : ℚ) else 1) ≠ 0 := by split_ifs <;> norm_num
        exact (mul_eq_zero.mp hzy).resolve_left hs
      have hLHS0 : (CurveBasis.mulOne y w).1 *
          (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).1 = 0 := by
        rw [← h2c, hzy, zero_mul]
      have hRHS0 : (CurveBasis.mulOne z w).1 *
          (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).1 = 0 := by
        rw [← h4c, hyz, zero_mul]
      have hR0 : (CurveBasis.mulOne z w).1 *
          ((CurveBasis.mulOne y (CurveBasis.mulOne z w).2).1 *
            (CurveBasis.mulOne x (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).2).1) = 0 := by
        rw [← mul_assoc, hRHS0, zero_mul]
      rw [← mul_assoc, hLHS0, zero_mul, hR0, mul_zero]
    · have hmid : (CurveBasis.mulOne z y).2 = (CurveBasis.mulOne y z).2 := h3t hzy
      have hzy_w : (CurveBasis.mulOne y w).1 * (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).1 =
          (if y.isOdd && z.isOdd then (-1 : ℚ) else 1) *
            ((CurveBasis.mulOne z w).1 * (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).1) := by
        rw [← h2c, ← h4c, h3c, hmid]; ring
      by_cases hw0 : (CurveBasis.mulOne y w).1 *
          (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).1 = 0
      · have hw0' : (CurveBasis.mulOne z w).1 *
            (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).1 = 0 := by
          rw [hzy_w] at hw0
          have hs : (if y.isOdd && z.isOdd then (-1 : ℚ) else 1) ≠ 0 := by
            split_ifs <;> norm_num
          exact (mul_eq_zero.mp hw0).resolve_left hs
        have hR0 : (CurveBasis.mulOne z w).1 *
            ((CurveBasis.mulOne y (CurveBasis.mulOne z w).2).1 *
              (CurveBasis.mulOne x (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).2).1) = 0 := by
          rw [← mul_assoc, hw0', zero_mul]
        rw [← mul_assoc, hw0, zero_mul, hR0, mul_zero]
      · have hw0' : (CurveBasis.mulOne z w).1 *
            (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).1 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hzy_w; exact hw0 hzy_w
        have ht2 : (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).2 =
            (CurveBasis.mulOne (CurveBasis.mulOne z y).2 w).2 := (h2t (h2c.symm ▸ hw0)).symm
        have ht4 : (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).2 =
            (CurveBasis.mulOne (CurveBasis.mulOne y z).2 w).2 := (h4t (h4c.symm ▸ hw0')).symm
        have hteq : (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).2 =
            (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).2 := by
          rw [ht2, ht4, hmid]
        rw [hteq, ← mul_assoc, hzy_w]; ring
  · intro hne
    have h1ne : (CurveBasis.mulOne x z).1 *
        (CurveBasis.mulOne (CurveBasis.mulOne x z).2 (CurveBasis.mulOne y w).2).1 ≠ 0 := by
      intro h0
      apply hne
      calc
        _ = (CurveBasis.mulOne y w).1 *
            ((CurveBasis.mulOne x z).1 *
              (CurveBasis.mulOne (CurveBasis.mulOne x z).2 (CurveBasis.mulOne y w).2).1) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hL1 := h1t h1ne
    have h2ne : (CurveBasis.mulOne z y).1 *
        (CurveBasis.mulOne (CurveBasis.mulOne z y).2 w).1 ≠ 0 := by
      rw [h2c]
      intro h0
      apply hne
      calc
        _ = (CurveBasis.mulOne y w).1 *
            ((CurveBasis.mulOne x z).1 *
              (CurveBasis.mulOne (CurveBasis.mulOne x z).2 (CurveBasis.mulOne y w).2).1) := by ring
        _ = ((CurveBasis.mulOne y w).1 * (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).1) *
            (CurveBasis.mulOne x (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).2).1 := by
          rw [h1c, ← mul_assoc]
        _ = 0 := by rw [h0, zero_mul]
    have hzy : (CurveBasis.mulOne z y).1 ≠ 0 := left_ne_zero_of_mul h2ne
    have hmid : (CurveBasis.mulOne z y).2 = (CurveBasis.mulOne y z).2 := h3t hzy
    have h4ne : (CurveBasis.mulOne y z).1 *
        (CurveBasis.mulOne (CurveBasis.mulOne y z).2 w).1 ≠ 0 := by
      intro h0
      apply h2ne
      rw [h3c, hmid, mul_assoc, h0, mul_zero]
    have hteq : (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).2 =
        (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).2 := by
      rw [← h2t h2ne, hmid, h4t h4ne]
    have h5ne : (CurveBasis.mulOne x y).1 *
        (CurveBasis.mulOne (CurveBasis.mulOne x y).2 (CurveBasis.mulOne z w).2).1 ≠ 0 := by
      rw [h5c, ← hteq]
      intro h0
      have hxne :
          (CurveBasis.mulOne x (CurveBasis.mulOne z (CurveBasis.mulOne y w).2).2).1 ≠ 0 := by
        intro hx0; apply h1ne; rw [h1c, hx0, mul_zero]
      have hyne : (CurveBasis.mulOne y (CurveBasis.mulOne z w).2).1 ≠ 0 := by
        rw [h4c] at h4ne; exact right_ne_zero_of_mul h4ne
      exact mul_ne_zero hyne hxne h0
    rw [hL1, hteq, ← h5t h5ne]

/-- Koszul sign produced when moving factor `a` left past factors `c` with `b < c < a` to fuse
with factor `b` under the diagonal pullback `Δ_{b, a} : C^n ↪ C^{n+1}`. -/
def pullSign (b a : Fin (n + 1)) (u : BasisTuple g (n + 1)) : ℚ :=
  (-1 : ℚ) ^ (Finset.univ.filter fun c : Fin (n + 1) =>
    b < c ∧ c < a ∧ (u c).isOdd ∧ (u a).isOdd).card

/-- Scalar coefficient of the diagonal pullback of a basis tuple `u` along `Δ_{b, a}`. -/
def pullCoeff (b a : Fin (n + 1)) (u : BasisTuple g (n + 1)) : ℚ :=
  pullSign b a u * (CurveBasis.mulOne (u b) (u a)).1

/-- Target basis tuple in `BasisTuple g n` of the diagonal pullback of `u` along `Δ_{b, a}`. -/
def pullTarget (b a : Fin (n + 1)) (hba : b < a) (u : BasisTuple g (n + 1)) : BasisTuple g n :=
  Function.update (u ∘ a.succAbove) ⟨b.1, by omega⟩ (CurveBasis.mulOne (u b) (u a)).2

/-- Diagonal pullback `ι_{b, a}^* : CurveCohomAlg g (n + 1) → CurveCohomAlg g n` for `b < a`. -/
def diagPullback (b a : Fin (n + 1)) (hba : b < a) (f : CurveCohomAlg g (n + 1)) :
    CurveCohomAlg g n :=
  ∑ u : BasisTuple g (n + 1), (f.coeff u * pullCoeff b a u) • basis (pullTarget b a hba u)

lemma diagPullback_basis (b a : Fin (n + 1)) (hba : b < a) (u : BasisTuple g (n + 1)) :
    diagPullback b a hba (basis u) = pullCoeff b a u • basis (pullTarget b a hba u) := by
  unfold diagPullback
  rw [Finset.sum_eq_single u]
  · simp [basis_coeff]
  · intro v _ hvu; simp [basis_coeff, hvu]
  · intro h; exact (h (Finset.mem_univ u)).elim

lemma diagPullback_zero (b a : Fin (n + 1)) (hba : b < a) :
    diagPullback (g := g) b a hba 0 = 0 := by
  unfold diagPullback; simp

lemma diagPullback_add (b a : Fin (n + 1)) (hba : b < a) (f h : CurveCohomAlg g (n + 1)) :
    diagPullback b a hba (f + h) = diagPullback b a hba f + diagPullback b a hba h := by
  unfold diagPullback
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [add_coeff, add_mul, add_smul]

lemma diagPullback_smul (b a : Fin (n + 1)) (hba : b < a) (c : ℚ) (f : CurveCohomAlg g (n + 1)) :
    diagPullback b a hba (c • f) = c • diagPullback b a hba f := by
  unfold diagPullback
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [smul_coeff, mul_assoc, smul_smul]

lemma diagPullback_neg (b a : Fin (n + 1)) (hba : b < a) (f : CurveCohomAlg g (n + 1)) :
    diagPullback b a hba (-f) = -diagPullback b a hba f := by
  have h1 : -f = (-1 : ℚ) • f := by ext u; simp
  have h2 : -diagPullback b a hba f = (-1 : ℚ) • diagPullback b a hba f := by ext u; simp
  rw [h1, h2, diagPullback_smul]

lemma diagPullback_sub (b a : Fin (n + 1)) (hba : b < a) (f h : CurveCohomAlg g (n + 1)) :
    diagPullback b a hba (f - h) = diagPullback b a hba f - diagPullback b a hba h := by
  rw [sub_eq_add_neg, diagPullback_add, diagPullback_neg, ← sub_eq_add_neg]

lemma diagPullback_sum {ι : Type*} (b a : Fin (n + 1)) (hba : b < a)
    (s : Finset ι) (f : ι → CurveCohomAlg g (n + 1)) :
    diagPullback b a hba (∑ i ∈ s, f i) = ∑ i ∈ s, diagPullback b a hba (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [diagPullback_zero]
  | insert i s hi ih => simp [Finset.sum_insert hi, diagPullback_add, ih]

lemma diagPullback_one (b a : Fin (n + 1)) (hba : b < a) :
    diagPullback (g := g) b a hba 1 = 1 := by
  have h1 : (1 : CurveCohomAlg g (n + 1)) = basis (oneTuple g (n + 1)) := by
    ext u; simp [one_coeff, basis_coeff]
  have h2 : (1 : CurveCohomAlg g n) = basis (oneTuple g n) := by
    ext u; simp [one_coeff, basis_coeff]
  rw [h1, h2, diagPullback_basis]
  have hc : pullCoeff b a (oneTuple g (n + 1)) = 1 := by
    simp [pullCoeff, pullSign]
  have ht : pullTarget b a hba (oneTuple g (n + 1)) = oneTuple g n := by
    funext k
    by_cases hk : k = ⟨b.1, by omega⟩
    · subst hk; simp [pullTarget]
    · simp [pullTarget, Function.update_of_ne hk]
  rw [hc, one_smul, ht]

private lemma succAbove_b_eq {b a : Fin (n + 1)} (hba : b < a) :
    a.succAbove ⟨b.1, by omega⟩ = b := by
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · exact hba

private lemma pullSign_mul_parity (b a : Fin (n + 1)) (hba : b < a)
    (U V : Fin (n + 1) → Bool) :
    let b' : Fin n := ⟨b.1, by omega⟩
    let U' : Fin n → Bool := Function.update (U ∘ a.succAbove) b' (xor (U b) (U a))
    let V' : Fin n → Bool := Function.update (V ∘ a.succAbove) b' (xor (V b) (V a))
    ((Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
        p.1 < p.2 ∧ U p.2 ∧ V p.1).card +
      (Finset.univ.filter fun c : Fin (n + 1) =>
        b < c ∧ c < a ∧ xor (U c) (V c) ∧ xor (U a) (V a)).card) % 2 =
    ((Finset.univ.filter fun c : Fin (n + 1) => b < c ∧ c < a ∧ U c ∧ U a).card +
      (Finset.univ.filter fun c : Fin (n + 1) => b < c ∧ c < a ∧ V c ∧ V a).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ U' p.2 ∧ V' p.1).card +
      (if U a && V b then 1 else 0)) % 2 := by
  intro b' U' V'
  have hsucc_lt : ∀ k₁ k₂ : Fin n, a.succAbove k₁ < a.succAbove k₂ ↔ k₁ < k₂ :=
    fun k₁ k₂ => a.succAbove_lt_succAbove_iff
  have hb' : a.succAbove b' = b := succAbove_b_eq hba
  have hb_lt_succ : ∀ k : Fin n, b < a.succAbove k ↔ b' < k := by
    intro k; rw [← hb']; exact a.succAbove_lt_succAbove_iff
  have hsucc_lt_b : ∀ k : Fin n, a.succAbove k < b ↔ k < b' := by
    intro k; rw [← hb']; exact a.succAbove_lt_succAbove_iff
  let ind : Bool → ℕ := fun x => if x then 1 else 0
  have hterm_and : ∀ p q : Bool, ind (p && q) = ind p * ind q := by
    intro p q; cases p <;> cases q <;> simp [ind]
  have hL1 : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
      p.1 < p.2 ∧ U p.2 ∧ V p.1).card =
      ∑ p : Fin (n + 1) × Fin (n + 1), if p.1 < p.2 then ind (U p.2) * ind (V p.1) else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 < p.2
    · cases U p.2 <;> cases V p.1 <;> simp [h, ind]
    · simp [h]
  have hL2 : (Finset.univ.filter fun c : Fin (n + 1) =>
      b < c ∧ c < a ∧ xor (U c) (V c) ∧ xor (U a) (V a)).card % 2 =
      (∑ c : Fin (n + 1), if b < c ∧ c < a then
        (ind (U c) + ind (V c)) * (ind (U a) + ind (V a)) else 0) % 2 := by
    rw [Finset.card_filter]
    have hstep : ∀ s : Finset (Fin (n + 1)),
        (∑ c ∈ s,
          if b < c ∧ c < a ∧ xor (U c) (V c) ∧ xor (U a) (V a) then 1 else 0) % 2 =
        (∑ c ∈ s, if b < c ∧ c < a then
          (ind (U c) + ind (V c)) * (ind (U a) + ind (V a)) else 0) % 2 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons c s _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have hc :
            (if b < c ∧ c < a ∧ xor (U c) (V c) ∧ xor (U a) (V a) then 1 else 0) % 2 =
            (if b < c ∧ c < a then
              (ind (U c) + ind (V c)) * (ind (U a) + ind (V a)) else 0) % 2 := by
          by_cases h : b < c ∧ c < a
          · cases U c <;> cases V c <;> cases U a <;> cases V a <;> simp [h, ind]
          · have h' : ¬ (b < c ∧ c < a ∧ xor (U c) (V c) ∧ xor (U a) (V a)) :=
              fun hx => h ⟨hx.1, hx.2.1⟩
            rw [ite_eq_right_iff.mpr fun hx => (h' hx).elim,
              ite_eq_right_iff.mpr fun hx => (h hx).elim]
        omega
    exact hstep Finset.univ
  have hR1 : (Finset.univ.filter fun c : Fin (n + 1) => b < c ∧ c < a ∧ U c ∧ U a).card =
      ∑ c : Fin (n + 1), if b < c ∧ c < a then ind (U c) * ind (U a) else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : b < c ∧ c < a
    · cases U c <;> cases U a <;> simp [h, ind]
    · have h' : ¬ (b < c ∧ c < a ∧ U c ∧ U a) := fun hx => h ⟨hx.1, hx.2.1⟩
      simp [h, h']
  have hR2 : (Finset.univ.filter fun c : Fin (n + 1) => b < c ∧ c < a ∧ V c ∧ V a).card =
      ∑ c : Fin (n + 1), if b < c ∧ c < a then ind (V c) * ind (V a) else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : b < c ∧ c < a
    · cases V c <;> cases V a <;> simp [h, ind]
    · have h' : ¬ (b < c ∧ c < a ∧ V c ∧ V a) := fun hx => h ⟨hx.1, hx.2.1⟩
      simp [h, h']
  have hR3 :
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ U' p.2 ∧ V' p.1).card % 2 =
      ((∑ p : Fin n × Fin n, if p.1 < p.2 then
          ind (U (a.succAbove p.2)) * ind (V (a.succAbove p.1)) else 0) +
       (∑ k : Fin n, if b' < k then ind (U (a.succAbove k)) * ind (V a) else 0) +
       (∑ k : Fin n, if k < b' then ind (U a) * ind (V (a.succAbove k)) else 0)) % 2 := by
    rw [Finset.card_filter]
    have hsplit : (∑ p : Fin n × Fin n, if p.1 < p.2 ∧ U' p.2 ∧ V' p.1 then 1 else 0) % 2 =
        (∑ p : Fin n × Fin n, if p.1 < p.2 then
          (ind (U (a.succAbove p.2)) + if p.2 = b' then ind (U a) else 0) *
          (ind (V (a.succAbove p.1)) + if p.1 = b' then ind (V a) else 0) else 0) % 2 := by
      have hstep : ∀ s : Finset (Fin n × Fin n),
          (∑ p ∈ s, if p.1 < p.2 ∧ U' p.2 ∧ V' p.1 then 1 else 0) % 2 =
          (∑ p ∈ s, if p.1 < p.2 then
            (ind (U (a.succAbove p.2)) + if p.2 = b' then ind (U a) else 0) *
            (ind (V (a.succAbove p.1)) + if p.1 = b' then ind (V a) else 0) else 0) % 2 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons p s _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          have hp : (if p.1 < p.2 ∧ U' p.2 ∧ V' p.1 then 1 else 0) % 2 =
              (if p.1 < p.2 then
                (ind (U (a.succAbove p.2)) + if p.2 = b' then ind (U a) else 0) *
                (ind (V (a.succAbove p.1)) + if p.1 = b' then ind (V a) else 0) else 0) % 2 := by
            rcases p with ⟨p1, p2⟩
            by_cases hlt : p1 < p2
            · by_cases h1 : p1 = b' <;> by_cases h2 : p2 = b'
              · exact (ne_of_lt hlt (h1.trans h2.symm)).elim
              · subst h1
                simp only [hlt, h2, ↓reduceIte, U', V', Function.update_self,
                  Function.update_of_ne h2, Function.comp_apply, hb']
                cases U (a.succAbove p2) <;> cases V b <;> cases V a <;> simp [ind]
              · subst h2
                simp only [hlt, h1, ↓reduceIte, U', V', Function.update_self,
                  Function.update_of_ne h1, Function.comp_apply, hb']
                cases U b <;> cases U a <;> cases V (a.succAbove p1) <;> simp [ind]
              · simp only [hlt, h1, h2, ↓reduceIte, U', V', Function.update_of_ne h1,
                  Function.update_of_ne h2, Function.comp_apply]
                cases U (a.succAbove p2) <;> cases V (a.succAbove p1) <;> simp [ind]
            · simp [hlt]
          omega
      exact hstep Finset.univ
    rw [hsplit]
    have hexpand : ∀ p : Fin n × Fin n,
        (if p.1 < p.2 then
          (ind (U (a.succAbove p.2)) + if p.2 = b' then ind (U a) else 0) *
          (ind (V (a.succAbove p.1)) + if p.1 = b' then ind (V a) else 0) else 0) =
        (if p.1 < p.2 then ind (U (a.succAbove p.2)) * ind (V (a.succAbove p.1)) else 0) +
        (if p.1 = b' ∧ b' < p.2 then ind (U (a.succAbove p.2)) * ind (V a) else 0) +
        (if p.2 = b' ∧ p.1 < b' then ind (U a) * ind (V (a.succAbove p.1)) else 0) := by
      rintro ⟨p1, p2⟩
      by_cases hlt : p1 < p2
      · by_cases h1 : p1 = b' <;> by_cases h2 : p2 = b'
        · exact (ne_of_lt hlt (h1.trans h2.symm)).elim
        · subst h1; simp [hlt, h2, mul_add]
        · subst h2; simp [hlt, h1, add_mul]
        · simp [hlt, h1, h2]
      · have h1 : ¬ (p1 = b' ∧ b' < p2) := fun ⟨e, h⟩ => hlt (e ▸ h)
        have h2 : ¬ (p2 = b' ∧ p1 < b') := fun ⟨e, h⟩ => hlt (e ▸ h)
        simp [hlt, h1, h2]
    simp_rw [hexpand, Finset.sum_add_distrib]
    have hs1 : (∑ p : Fin n × Fin n,
        if p.1 = b' ∧ b' < p.2 then ind (U (a.succAbove p.2)) * ind (V a) else 0) =
        ∑ k : Fin n, if b' < k then ind (U (a.succAbove k)) * ind (V a) else 0 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b']
      · simp
      · intro k _ hk; apply Finset.sum_eq_zero; intro j _; simp [hk]
      · intro h; exact (h (Finset.mem_univ b')).elim
    have hs2 : (∑ p : Fin n × Fin n,
        if p.2 = b' ∧ p.1 < b' then ind (U a) * ind (V (a.succAbove p.1)) else 0) =
        ∑ k : Fin n, if k < b' then ind (U a) * ind (V (a.succAbove k)) else 0 := by
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single b']
      · simp
      · intro k _ hk; apply Finset.sum_eq_zero; intro j _; simp [hk]
      · intro h; exact (h (Finset.mem_univ b')).elim
    rw [hs1, hs2]
  have hL1_split : (∑ p : Fin (n + 1) × Fin (n + 1),
      if p.1 < p.2 then ind (U p.2) * ind (V p.1) else 0) =
      (∑ p : Fin n × Fin n, if p.1 < p.2 then
        ind (U (a.succAbove p.2)) * ind (V (a.succAbove p.1)) else 0) +
      (∑ c : Fin (n + 1), if c < a then ind (U a) * ind (V c) else 0) +
      (∑ c : Fin (n + 1), if a < c then ind (U c) * ind (V a) else 0) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_succAbove _ a]
    have hinner : ∀ k : Fin n,
        (∑ c : Fin (n + 1),
          if a.succAbove k < c then ind (U c) * ind (V (a.succAbove k)) else 0) =
        (if a.succAbove k < a then ind (U a) * ind (V (a.succAbove k)) else 0) +
        (∑ j : Fin n,
          if k < j then ind (U (a.succAbove j)) * ind (V (a.succAbove k)) else 0) := by
      intro k
      rw [Fin.sum_univ_succAbove _ a]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hsucc_lt]
    simp_rw [hinner, Finset.sum_add_distrib]
    have h1 : (∑ c : Fin (n + 1), if c < a then ind (U a) * ind (V c) else 0) =
        ∑ k : Fin n, if a.succAbove k < a then ind (U a) * ind (V (a.succAbove k)) else 0 := by
      rw [Fin.sum_univ_succAbove _ a]; simp
    have h2 : (∑ p : Fin n × Fin n, if p.1 < p.2 then
        ind (U (a.succAbove p.2)) * ind (V (a.succAbove p.1)) else 0) =
        ∑ k : Fin n, ∑ j : Fin n, if k < j then
          ind (U (a.succAbove j)) * ind (V (a.succAbove k)) else 0 := Fintype.sum_prod_type _
    rw [h1, h2]; ring
  have hgt_b' : (∑ k : Fin n, if b' < k then ind (U (a.succAbove k)) * ind (V a) else 0) =
      (∑ c : Fin (n + 1), if b < c ∧ c < a then ind (U c) * ind (V a) else 0) +
      (∑ c : Fin (n + 1), if a < c then ind (U c) * ind (V a) else 0) := by
    have h1 : (∑ c : Fin (n + 1), if b < c ∧ c ≠ a then ind (U c) * ind (V a) else 0) =
        ∑ k : Fin n, if b' < k then ind (U (a.succAbove k)) * ind (V a) else 0 := by
      rw [Fin.sum_univ_succAbove _ a]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hb_lt_succ, Fin.succAbove_ne]
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hlt : b < c
    · by_cases hca : c < a
      · have hne : c ≠ a := ne_of_lt hca
        have hnot : ¬ a < c := not_lt.mpr (le_of_lt hca)
        simp [hlt, hca, hne, hnot]
      · by_cases heq : c = a
        · subst heq; simp
        · have hac : a < c := lt_of_le_of_ne (not_lt.mp hca) (Ne.symm heq)
          simp [hlt, hca, heq, hac]
    · have hnot2 : ¬ a < c := fun h => hlt (lt_trans hba h)
      simp [hlt, hnot2]
  have hlt_b' : (∑ k : Fin n, if k < b' then ind (U a) * ind (V (a.succAbove k)) else 0) =
      ∑ c : Fin (n + 1), if c < b then ind (U a) * ind (V c) else 0 := by
    rw [Fin.sum_univ_succAbove _ a]
    have hna : ¬ a < b := not_lt.mpr (le_of_lt hba)
    simp only [hna, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hsucc_lt_b]
  have hlt_a : (∑ c : Fin (n + 1), if c < a then ind (U a) * ind (V c) else 0) =
      (∑ c : Fin (n + 1), if c < b then ind (U a) * ind (V c) else 0) +
      ind (U a) * ind (V b) +
      (∑ c : Fin (n + 1), if b < c ∧ c < a then ind (U a) * ind (V c) else 0) := by
    have hb_term : ind (U a) * ind (V b) =
        ∑ c : Fin (n + 1), if c = b then ind (U a) * ind (V c) else 0 := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ b)).elim
    rw [hb_term, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy c b with hcb | rfl | hbc
    · have hca : c < a := lt_trans hcb hba
      have hne : c ≠ b := ne_of_lt hcb
      have hnb : ¬ b < c := not_lt.mpr (le_of_lt hcb)
      simp [hca, hcb, hne, hnb]
    · simp [hba]
    · by_cases hca : c < a
      · have hnot1 : ¬ c < b := not_lt.mpr (le_of_lt hbc)
        have hne : c ≠ b := ne_of_gt hbc
        simp [hca, hnot1, hne, hbc]
      · have hnot1 : ¬ c < b := not_lt.mpr (le_of_lt hbc)
        have hne : c ≠ b := ne_of_gt hbc
        simp [hca, hnot1, hne]
  have hL2_exp : (∑ c : Fin (n + 1), if b < c ∧ c < a then
        (ind (U c) + ind (V c)) * (ind (U a) + ind (V a)) else 0) =
      (∑ c : Fin (n + 1), if b < c ∧ c < a then ind (U c) * ind (U a) else 0) +
      (∑ c : Fin (n + 1), if b < c ∧ c < a then ind (V c) * ind (V a) else 0) +
      (∑ c : Fin (n + 1), if b < c ∧ c < a then ind (U c) * ind (V a) else 0) +
      (∑ c : Fin (n + 1), if b < c ∧ c < a then ind (U a) * ind (V c) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  have hind_ab : (if U a && V b then 1 else 0) = ind (U a) * ind (V b) := hterm_and (U a) (V b)
  rw [Nat.add_mod, hL1, hL2, hL1_split, hlt_a, hL2_exp]
  rw [Nat.add_mod _ (if U a && V b then 1 else 0), Nat.add_mod _ (Finset.card _),
    hR1, hR2, hR3, hgt_b', hlt_b', hind_ab]
  omega

lemma diagPullback_basis_mul (b a : Fin (n + 1)) (hba : b < a)
    (u v : BasisTuple g (n + 1)) :
    diagPullback b a hba (basis u * basis v) =
      diagPullback b a hba (basis u) * diagPullback b a hba (basis v) := by
  rw [basis_mul_basis, diagPullback_smul, diagPullback_basis, diagPullback_basis,
    diagPullback_basis, smul_mul_smul_comm, basis_mul_basis, smul_smul, smul_smul]
  set b' : Fin n := ⟨b.1, by omega⟩
  have hb' : a.succAbove b' = b := succAbove_b_eq hba
  -- Compare the coordinatewise `mulOne` product factors (splitting off `a` and `b` vs others).
  have hprod_L : ∏ c : Fin (n + 1), (CurveBasis.mulOne (u c) (v c)).1 =
      (CurveBasis.mulOne (u b) (v b)).1 * (CurveBasis.mulOne (u a) (v a)).1 *
      ∏ k ∈ Finset.univ.erase b',
        (CurveBasis.mulOne (u (a.succAbove k)) (v (a.succAbove k))).1 := by
    rw [Fin.prod_univ_succAbove _ a, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b'),
      hb']
    ring
  have hprod_R : ∏ k : Fin n,
      (CurveBasis.mulOne (pullTarget b a hba u k) (pullTarget b a hba v k)).1 =
      (CurveBasis.mulOne (CurveBasis.mulOne (u b) (u a)).2
        (CurveBasis.mulOne (v b) (v a)).2).1 *
      ∏ k ∈ Finset.univ.erase b',
        (CurveBasis.mulOne (u (a.succAbove k)) (v (a.succAbove k))).1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b')]
    congr 1
    · simp [pullTarget, b']
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ b' := Finset.ne_of_mem_erase hk
      simp [pullTarget, b', Function.update_of_ne hne]
  obtain ⟨hint_c, hint_t⟩ := mulOne_interchange (u b) (u a) (v b) (v a)
  set P_other : ℚ := ∏ k ∈ Finset.univ.erase b',
    (CurveBasis.mulOne (u (a.succAbove k)) (v (a.succAbove k))).1
  set P_Lba : ℚ := (CurveBasis.mulOne (u b) (v b)).1 * (CurveBasis.mulOne (u a) (v a)).1 *
    (CurveBasis.mulOne (CurveBasis.mulOne (u b) (v b)).2 (CurveBasis.mulOne (u a) (v a)).2).1
  set P_Rba : ℚ := (CurveBasis.mulOne (u b) (u a)).1 * (CurveBasis.mulOne (v b) (v a)).1 *
    (CurveBasis.mulOne (CurveBasis.mulOne (u b) (u a)).2 (CurveBasis.mulOne (v b) (v a)).2).1
  have hcoeff_L : mulTupleCoeff u v * pullCoeff b a (mulTupleTarget u v) =
      (koszulSign u v * pullSign b a (mulTupleTarget u v)) * P_Lba * P_other := by
    unfold pullCoeff
    rw [mulTupleCoeff_eq, hprod_L]; simp only [mulTupleTarget_apply]; ring
  have hcoeff_R : pullCoeff b a u * pullCoeff b a v *
      mulTupleCoeff (pullTarget b a hba u) (pullTarget b a hba v) =
      (pullSign b a u * pullSign b a v *
        koszulSign (pullTarget b a hba u) (pullTarget b a hba v)) * P_Rba * P_other := by
    unfold pullCoeff
    rw [mulTupleCoeff_eq, hprod_R]; ring
  rw [hcoeff_L, hcoeff_R]
  by_cases h0 : P_Lba * P_other = 0
  · have h0R : P_Rba * P_other = 0 := by
      have hs : (if (u a).isOdd && (v b).isOdd then (-1 : ℚ) else 1) ≠ 0 := by
        split_ifs <;> norm_num
      have hmul :
          (if (u a).isOdd && (v b).isOdd then (-1 : ℚ) else 1) * (P_Rba * P_other) = 0 := by
        rw [← mul_assoc, ← hint_c, h0]
      exact (mul_eq_zero.mp hmul).resolve_left hs
    rw [mul_assoc, h0, mul_zero, zero_smul, mul_assoc, h0R, mul_zero, zero_smul]
  · have hPL : P_Lba ≠ 0 := left_ne_zero_of_mul h0
    have hPo : P_other ≠ 0 := right_ne_zero_of_mul h0
    have hPR : P_Rba ≠ 0 := by
      intro h; apply hPL; rw [hint_c, h, mul_zero]
    -- Nonzero `mulOne` at every coordinate gives exact oddness and target equality.
    have hmul_nz : ∀ c : Fin (n + 1), (CurveBasis.mulOne (u c) (v c)).1 ≠ 0 := by
      intro c
      by_cases hca : c = a
      · subst hca; exact right_ne_zero_of_mul (left_ne_zero_of_mul hPL)
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hca
        by_cases hkb : k = b'
        · subst hkb; rw [hb']; exact left_ne_zero_of_mul (left_ne_zero_of_mul hPL)
        · exact (Finset.prod_ne_zero_iff.mp hPo) k
            (Finset.mem_erase.mpr ⟨hkb, Finset.mem_univ k⟩)
    have hua_nz : (CurveBasis.mulOne (u b) (u a)).1 ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hPR)
    have hva_nz : (CurveBasis.mulOne (v b) (v a)).1 ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hPR)
    have ht_eq : pullTarget b a hba (mulTupleTarget u v) =
        mulTupleTarget (pullTarget b a hba u) (pullTarget b a hba v) := by
      funext k
      by_cases hkb : k = b'
      · subst hkb
        simp only [pullTarget, mulTupleTarget_apply, b', Function.update_self]
        exact hint_t hPL
      · simp only [pullTarget, mulTupleTarget_apply, b', Function.update_of_ne hkb,
          Function.comp_apply]
    have hsign : koszulSign u v * pullSign b a (mulTupleTarget u v) *
        (if (u a).isOdd && (v b).isOdd then (-1 : ℚ) else 1) =
        pullSign b a u * pullSign b a v *
          koszulSign (pullTarget b a hba u) (pullTarget b a hba v) := by
      unfold pullSign
      rw [koszulSign_eq, koszulSign_eq]
      have hsgn_if : (if (u a).isOdd && (v b).isOdd then (-1 : ℚ) else 1) =
          (-1 : ℚ) ^ (if (u a).isOdd && (v b).isOdd then 1 else 0) := by
        split_ifs <;> simp
      have hmt_odd : ∀ c : Fin (n + 1),
          (mulTupleTarget u v c).isOdd = xor (u c).isOdd (v c).isOdd :=
        fun c => CurveBasis.mulOne_isOdd (u c) (v c) (hmul_nz c)
      have hpu_odd : ∀ k : Fin n,
          (pullTarget b a hba u k).isOdd =
            Function.update ((fun c => (u c).isOdd) ∘ a.succAbove) b'
              (xor (u b).isOdd (u a).isOdd) k := by
        intro k
        by_cases hkb : k = b'
        · subst hkb
          simp only [pullTarget, b', Function.update_self]
          exact CurveBasis.mulOne_isOdd (u b) (u a) hua_nz
        · simp [pullTarget, b', Function.update_of_ne hkb]
      have hpv_odd : ∀ k : Fin n,
          (pullTarget b a hba v k).isOdd =
            Function.update ((fun c => (v c).isOdd) ∘ a.succAbove) b'
              (xor (v b).isOdd (v a).isOdd) k := by
        intro k
        by_cases hkb : k = b'
        · subst hkb
          simp only [pullTarget, b', Function.update_self]
          exact CurveBasis.mulOne_isOdd (v b) (v a) hva_nz
        · simp [pullTarget, b', Function.update_of_ne hkb]
      simp_rw [hmt_odd, hpu_odd, hpv_odd]
      rw [hsgn_if, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      have hpar := pullSign_mul_parity b a hba (fun c => (u c).isOdd) (fun c => (v c).isOdd)
      dsimp only at hpar
      change (-1 : ℚ) ^ (_ + _ + _) = (-1 : ℚ) ^ (_ + _ + _)
      have hpar' : ((Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
            p.1 < p.2 ∧ (u p.2).isOdd ∧ (v p.1).isOdd).card +
          (Finset.univ.filter fun c : Fin (n + 1) =>
            b < c ∧ c < a ∧ xor (u c).isOdd (v c).isOdd ∧
              xor (u a).isOdd (v a).isOdd).card) % 2 =
        ((Finset.univ.filter fun c : Fin (n + 1) =>
            b < c ∧ c < a ∧ (u c).isOdd ∧ (u a).isOdd).card +
          (Finset.univ.filter fun c : Fin (n + 1) =>
            b < c ∧ c < a ∧ (v c).isOdd ∧ (v a).isOdd).card +
          (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 < p.2 ∧
              Function.update ((fun c => (u c).isOdd) ∘ a.succAbove) b'
                (xor (u b).isOdd (u a).isOdd) p.2 ∧
              Function.update ((fun c => (v c).isOdd) ∘ a.succAbove) b'
                (xor (v b).isOdd (v a).isOdd) p.1).card +
          (if (u a).isOdd && (v b).isOdd then 1 else 0)) % 2 := hpar
      apply neg_one_pow_eq_of_mod_two
      omega
    rw [ht_eq, hint_c]
    congr 1
    calc
      (koszulSign u v * pullSign b a (mulTupleTarget u v)) *
          ((if (u a).isOdd && (v b).isOdd then (-1 : ℚ) else 1) * P_Rba) * P_other =
        (koszulSign u v * pullSign b a (mulTupleTarget u v) *
          (if (u a).isOdd && (v b).isOdd then (-1 : ℚ) else 1)) * P_Rba * P_other := by ring
      _ = _ := by rw [hsign]

lemma diagPullback_mul (b a : Fin (n + 1)) (hba : b < a) (f h : CurveCohomAlg g (n + 1)) :
    diagPullback b a hba (f * h) = diagPullback b a hba f * diagPullback b a hba h := by
  have hf : f = ∑ u : BasisTuple g (n + 1), f.coeff u • basis u := by
    ext w
    rw [sum_coeff, Finset.sum_eq_single w]
    · simp [smul_coeff, basis_coeff]
    · intro u _ hu; simp [smul_coeff, basis_coeff, hu.symm]
    · intro hm; exact (hm (Finset.mem_univ w)).elim
  have hh : h = ∑ v : BasisTuple g (n + 1), h.coeff v • basis v := by
    ext w
    rw [sum_coeff, Finset.sum_eq_single w]
    · simp [smul_coeff, basis_coeff]
    · intro v _ hv; simp [smul_coeff, basis_coeff, hv.symm]
    · intro hm; exact (hm (Finset.mem_univ w)).elim
  conv_lhs => rw [hf, hh]
  conv_rhs => rw [hf, hh]
  rw [Finset.sum_mul, diagPullback_sum, diagPullback_sum, diagPullback_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, diagPullback_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_mul_smul_comm, diagPullback_smul, diagPullback_smul, diagPullback_smul,
    smul_mul_smul_comm, diagPullback_basis_mul]

lemma diagPullback_isEven (b a : Fin (n + 1)) (hba : b < a) {f : CurveCohomAlg g (n + 1)}
    (hf : f.IsEven) : (diagPullback b a hba f).IsEven := by
  unfold diagPullback
  refine IsEven.sum fun u _ => ?_
  by_cases h0 : f.coeff u * pullCoeff b a u = 0
  · rw [h0, zero_smul]; exact IsEven.zero
  · have hfu : f.coeff u ≠ 0 := left_ne_zero_of_mul h0
    have hpc : pullCoeff b a u ≠ 0 := right_ne_zero_of_mul h0
    have hba_nz : (CurveBasis.mulOne (u b) (u a)).1 ≠ 0 := right_ne_zero_of_mul hpc
    refine IsEven.smul _ ?_
    intro w hw
    have hwu : w = pullTarget b a hba u := by
      by_contra hne; exact hw (by simp [basis_coeff, hne])
    subst hwu
    set b' : Fin n := ⟨b.1, by omega⟩
    have hb' : a.succAbove b' = b := succAbove_b_eq hba
    have hodd_ba : (CurveBasis.mulOne (u b) (u a)).2.isOdd = xor (u b).isOdd (u a).isOdd :=
      CurveBasis.mulOne_isOdd (u b) (u a) hba_nz
    have hpar : oddCount (pullTarget b a hba u) % 2 = oddCount u % 2 := by
      rw [oddCount_eq, oddCount_eq]
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ a,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b'),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b')]
      have hrest :
          ∑ k ∈ Finset.univ.erase b', (if (pullTarget b a hba u k).isOdd then 1 else 0) =
          ∑ k ∈ Finset.univ.erase b', (if (u (a.succAbove k)).isOdd then 1 else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [pullTarget, b', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest, hb']
      simp only [pullTarget, b', Function.update_self, hodd_ba]
      have hx : (if xor (u b).isOdd (u a).isOdd then 1 else 0) % 2 =
          ((if (u a).isOdd then 1 else 0) + (if (u b).isOdd then 1 else 0)) % 2 := by
        cases (u b).isOdd <;> cases (u a).isOdd <;> decide
      omega
    obtain ⟨k, hk⟩ := hf u hfu
    exact Nat.even_iff.mpr (by omega)

lemma diagPullback_hasMinDeg (b a : Fin (n + 1)) (hba : b < a) {d : ℕ}
    {f : CurveCohomAlg g (n + 1)} (hf : f.HasMinDeg d) :
    (diagPullback b a hba f).HasMinDeg d := by
  unfold diagPullback
  refine HasMinDeg.sum fun u _ => ?_
  by_cases h0 : f.coeff u * pullCoeff b a u = 0
  · rw [h0, zero_smul]; exact HasMinDeg.zero d
  · have hfu : f.coeff u ≠ 0 := left_ne_zero_of_mul h0
    have hba_nz : (CurveBasis.mulOne (u b) (u a)).1 ≠ 0 :=
      right_ne_zero_of_mul (right_ne_zero_of_mul h0)
    refine HasMinDeg.smul _ ?_
    intro w hw
    have hwu : w = pullTarget b a hba u := by
      by_contra hne; exact hw (by simp [basis_coeff, hne])
    subst hwu
    set b' : Fin n := ⟨b.1, by omega⟩
    have hb' : a.succAbove b' = b := succAbove_b_eq hba
    have hdeg_eq : tupleDeg (pullTarget b a hba u) = tupleDeg u := by
      rw [tupleDeg_eq, tupleDeg_eq]
      rw [Fin.sum_univ_succAbove _ a, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b'),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b')]
      have hrest : ∑ k ∈ Finset.univ.erase b', (pullTarget b a hba u k).deg =
          ∑ k ∈ Finset.univ.erase b', (u (a.succAbove k)).deg := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [pullTarget, b', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest, hb']
      simp only [pullTarget, b', Function.update_self, CurveBasis.mulOne_deg (u b) (u a) hba_nz]
      ring
    rw [hdeg_eq]
    exact hf u hfu

lemma pullSign_eq (b a : Fin (n + 1)) (u : BasisTuple g (n + 1)) :
    pullSign b a u = (-1 : ℚ) ^ (Finset.univ.filter fun c : Fin (n + 1) =>
      b < c ∧ c < a ∧ (u c).isOdd ∧ (u a).isOdd).card := rfl

lemma pullCoeff_eq (b a : Fin (n + 1)) (u : BasisTuple g (n + 1)) :
    pullCoeff b a u = pullSign b a u * (CurveBasis.mulOne (u b) (u a)).1 := rfl

lemma pullTarget_eq (b a : Fin (n + 1)) (hba : b < a) (u : BasisTuple g (n + 1)) :
    pullTarget b a hba u =
      Function.update (u ∘ a.succAbove) ⟨b.1, by omega⟩ (CurveBasis.mulOne (u b) (u a)).2 := rfl

end CurveCohomAlg

end AlgebraicGeometry.BrillNoetherFormula
