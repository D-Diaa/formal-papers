module

public import PaperLib.Algebra.ClusterScattering.OperatorBimodule
public import PaperLib.Algebra.ClusterScattering.FormalSeriesBch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated Scattering Group, Hamiltonian Lie Algebra, BCH Subgroups, and Degree Filtration

This module constructs:
1. The truncated scattering group `ScatteringGroup B₀ d L` of unipotent Poisson algebra
   automorphisms with an unconditional `Group` instance.
2. The graded Lie algebra `ScatteringLie I L` with faithful Hamiltonian derivation representation
   `lieOp B₀ d L` and bijection `expMap` / `logMap` for skew-symmetrizable unimodular `(B₀, d)`.
3. BCH Lie subgroups via `truncOp1_bch_mem`, including `lieSubalgebraSubgroup`, `supportSubgroup`,
   `raySubgroup`, `kernelSubgroup`, `orthSubgroup`, and `offOrthSubgroup`.
4. The degree truncation homomorphism `truncHom`, canonical section `liftSection`, and the
   central degree-`L + 1` kernel `degElem`.
5. Nontriviality witnesses for `ScatteringLie I L` and `ScatteringGroup B₀ d L` whenever
   `Nonempty I` and `1 ≤ L`.

## Main declarations

- `TauCeti.ScatteringGroup`, `TauCeti.ScatteringGroup.instGroup`, `TauCeti.ScatteringGroup.map_add`,
  `TauCeti.ScatteringGroup.map_poisson`: truncated group of unipotent Poisson algebra automorphisms.
- `TauCeti.ScatteringLie`, `TauCeti.ScatteringLie.instModule`, `TauCeti.lieOp`,
  `TauCeti.lieOp_injective`, `TauCeti.lieBracket`, `TauCeti.lieOp_bracket`,
  `TauCeti.expMap`, `TauCeti.logMap`, `TauCeti.expMap_logMap`, `TauCeti.logMap_expMap`:
  graded rational scattering Lie algebra, faithful Hamiltonian derivation representation, and
  exponential/logarithm bijection.
- `TauCeti.bch_lie_closure`, `TauCeti.lieSubalgebraSubgroup`, `TauCeti.supportSubmodule`,
  `TauCeti.supportSubgroup`, `TauCeti.raySubgroup`, `TauCeti.kernelSubgroup`,
  `TauCeti.orthSubgroup`, `TauCeti.offOrthSubgroup`, `TauCeti.raySubgroup_commute_orthSubgroup`,
  `TauCeti.raySubgroup_mul_logMap`, `TauCeti.raySubgroup_eq_of_offOrth_conj`: BCH Lie subgroups and
  ray/orthogonal direct-product decomposition.
- `TauCeti.truncOpAlgHom`, `TauCeti.truncLie`, `TauCeti.truncHom`, `TauCeti.logMap_truncHom`,
  `TauCeti.liftLie`, `TauCeti.liftSection`, `TauCeti.degLie`, `TauCeti.degElem`,
  `TauCeti.degElem_mul_comm`, `TauCeti.eq_degElem_of_truncHom_eq_one`, `TauCeti.eq_one_of_deg_zero`:
  degree truncation, canonical section, and central top-degree kernel.
- `TauCeti.ScatteringLie.nontrivial_of_nonempty`, `TauCeti.exists_ne_zero_scatteringLie`,
  `TauCeti.ScatteringGroup.nontrivial_of_nonempty`, `TauCeti.exists_ne_one_scatteringGroup`:
  non-vacuity witnesses for `ScatteringLie` and `ScatteringGroup`.
-/

@[expose] public section

namespace TauCeti

section ScatteringGroupSection

/-! ### 1. The Truncated Scattering Group -/

/-- Negation preserves the bimodule derivation identity for any bilinear form `Φ`. -/
theorem isDeriv_neg {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {Φ : TruncOp12 B₀ L} {D : TruncOp1 B₀ L}
    (hD : postComp D Φ = preComp Φ (leftOp D + rightOp D)) :
    postComp (-D) Φ = preComp Φ (leftOp (-D) + rightOp (-D)) := by
  have h2 : leftOp (-D) + rightOp (-D) = 0 - (leftOp D + rightOp D) := by
    rw [map_neg, map_neg]; abel
  calc
    postComp (-D) Φ = postComp (0 - D) Φ := by rw [zero_sub]
    _ = 0 - postComp D Φ := by rw [postComp_sub, postComp_zero]
    _ = preComp Φ (0 - (leftOp D + rightOp D)) := by rw [preComp_sub, preComp_zero, hD]
    _ = preComp Φ (leftOp (-D) + rightOp (-D)) := by rw [h2]

/-- The truncated scattering group `G^{\le L}` of unipotent algebra and Poisson automorphisms
in `TruncOp1 B₀ L`. -/
@[ext]
structure ScatteringGroup {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (d : I → ℤ) (L : ℕ) where
  /-- Underlying truncated formal operator in `TruncOp1 B₀ L`. -/
  op : TruncOp1 B₀ L
  /-- Unipotency normalization: the degree-`0` coefficient equals `1` on every character `m`. -/
  map_zero : ∀ m, op.toFun 0 m = 1
  /-- Algebra automorphism law: `op` intertwines `mulForm B₀ L` with `leftOp op * rightOp op`. -/
  isAuto_mul : postComp op (mulForm B₀ L) = preComp (mulForm B₀ L) (leftOp op * rightOp op)
  /-- Poisson automorphism law: `op` intertwines `poissonForm B₀ d L` with
  `leftOp op * rightOp op`. -/
  isAuto_poisson : postComp op (poissonForm B₀ d L) =
    preComp (poissonForm B₀ d L) (leftOp op * rightOp op)

namespace ScatteringGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}

/-- Identity automorphism in `ScatteringGroup B₀ d L`. -/
instance instOne : One (ScatteringGroup B₀ d L) :=
  ⟨⟨1, fun _ ↦ by simp, by simp [map_one], by simp [map_one]⟩⟩

/-- Composition of unipotent Poisson automorphisms in `ScatteringGroup B₀ d L`. -/
instance instMul : Mul (ScatteringGroup B₀ d L) :=
  ⟨fun g h ↦ ⟨g.op * h.op,
    fun m ↦ by simp [g.map_zero, h.map_zero],
    TauCeti.isAuto_mul g.isAuto_mul h.isAuto_mul,
    TauCeti.isAuto_mul g.isAuto_poisson h.isAuto_poisson⟩⟩

/-- Inverse automorphism in `ScatteringGroup B₀ d L`, defined via `exp (-log g.op)`. -/
noncomputable instance instInv : Inv (ScatteringGroup B₀ d L) :=
  ⟨fun g ↦ ⟨TruncOp1.exp (-TruncOp1.log g.op),
    TruncOp1.exp_apply_zero (fun m ↦ by simp [TruncOp1.log_apply_zero g.map_zero]),
    isAuto_exp (fun m ↦ by simp [TruncOp1.log_apply_zero g.map_zero])
      (isDeriv_neg (isDeriv_log g.map_zero g.isAuto_mul)),
    isAuto_exp (fun m ↦ by simp [TruncOp1.log_apply_zero g.map_zero])
      (isDeriv_neg (isDeriv_log g.map_zero g.isAuto_poisson))⟩⟩

@[simp] theorem one_op : (1 : ScatteringGroup B₀ d L).op = 1 := rfl

@[simp] theorem mul_op (g h : ScatteringGroup B₀ d L) : (g * h).op = g.op * h.op := rfl

@[simp] theorem inv_op (g : ScatteringGroup B₀ d L) :
    g⁻¹.op = TruncOp1.exp (-TruncOp1.log g.op) := rfl

/-- Unconditional group structure on `ScatteringGroup B₀ d L`. -/
noncomputable instance instGroup : Group (ScatteringGroup B₀ d L) where
  mul_assoc g h k := by ext : 1; exact mul_assoc g.op h.op k.op
  one_mul g := by ext : 1; exact one_mul g.op
  mul_one g := by ext : 1; exact mul_one g.op
  inv_mul_cancel g := by
    ext : 1
    simp only [mul_op, inv_op, one_op]
    set D := TruncOp1.log g.op
    have hD0 : ∀ m, D.toFun 0 m = 0 := TruncOp1.log_apply_zero g.map_zero
    have hneg0 : ∀ m, (-D).toFun 0 m = 0 := fun m ↦ by simp [hD0 m]
    have hcomm : Commute (-D) D := (Commute.refl D).neg_left
    calc
      TruncOp1.exp (-D) * g.op = TruncOp1.exp (-D) * TruncOp1.exp D := by
        rw [TruncOp1.exp_log g.map_zero]
      _ = TruncOp1.exp (-D + D) := (TruncOp1.exp_add_of_commute hneg0 hD0 hcomm).symm
      _ = 1 := by simp

/-- Right-inverse identity `g.op * g⁻¹.op = 1` on underlying operators. -/
theorem op_mul_inv (g : ScatteringGroup B₀ d L) : g.op * g⁻¹.op = 1 :=
  congrArg ScatteringGroup.op (mul_inv_cancel g)

/-- Left-inverse identity `g⁻¹.op * g.op = 1` on underlying operators. -/
theorem op_inv_mul (g : ScatteringGroup B₀ d L) : g⁻¹.op * g.op = 1 :=
  congrArg ScatteringGroup.op (inv_mul_cancel g)

/-- Explicit multiplicativity identity for `g.op` evaluated at a character sum `m₁ + m₂`. -/
theorem map_add (g : ScatteringGroup B₀ d L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    g.op.toFun n (m₁ + m₂) =
      if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, g.op.toFun a m₁ * g.op.toFun (n - a) m₂
      else 0 := by
  have h := congrArg (fun Φ ↦ Φ.toFun n m₁ m₂) g.isAuto_mul
  rwa [postComp_mulForm_apply, preComp_mulForm_mul_apply] at h

/-- Explicit Poisson-bracket preservation identity for `g.op`. -/
theorem map_poisson (g : ScatteringGroup B₀ d L) (n : I → ℕ) (m₁ m₂ : I → ℤ) :
    (poissonPairing B₀ d m₁ m₂ : ℚ) * g.op.toFun n (m₁ + m₂) =
      if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, g.op.toFun a m₁ * g.op.toFun (n - a) m₂ *
          (poissonPairing B₀ d (m₁ + pStar B₀ (toIntVec a))
            (m₂ + pStar B₀ (toIntVec (n - a))) : ℚ)
      else 0 := by
  have h := congrArg (fun Φ ↦ Φ.toFun n m₁ m₂) g.isAuto_poisson
  rwa [postComp_poissonForm_apply, preComp_poissonForm_mul_apply] at h

end ScatteringGroup

/-! ### 2. The Graded Lie Algebra and Exponential/Logarithm Bijection -/

/-- The graded rational Lie algebra `𝔤^{\le L}` of degree-`≤ L` formal scattering exponents. -/
@[ext]
structure ScatteringLie (I : Type*) [Fintype I] (L : ℕ) where
  /-- Coefficient `X(n) ∈ ℚ` of the basis element `e_n`. -/
  coeff : (I → ℕ) → ℚ
  /-- The degree-`0` coefficient vanishes (`X(0) = 0`). -/
  coeff_zero : coeff 0 = 0
  /-- Coefficients vanish whenever `expDeg n` exceeds the truncation degree `L`. -/
  zero_of_gt : ∀ n, L < expDeg n → coeff n = 0

namespace ScatteringLie

variable {I : Type*} [Fintype I] {L : ℕ}

/-- Zero element of `ScatteringLie I L`. -/
instance instZero : Zero (ScatteringLie I L) :=
  ⟨⟨fun _ ↦ 0, rfl, fun _ _ ↦ rfl⟩⟩

/-- Pointwise addition on `ScatteringLie I L`. -/
instance instAdd : Add (ScatteringLie I L) :=
  ⟨fun X Y ↦ ⟨fun n ↦ X.coeff n + Y.coeff n,
    by rw [X.coeff_zero, Y.coeff_zero, add_zero],
    fun n h ↦ by rw [X.zero_of_gt n h, Y.zero_of_gt n h, add_zero]⟩⟩

/-- Pointwise negation on `ScatteringLie I L`. -/
instance instNeg : Neg (ScatteringLie I L) :=
  ⟨fun X ↦ ⟨fun n ↦ -X.coeff n,
    by rw [X.coeff_zero, neg_zero],
    fun n h ↦ by rw [X.zero_of_gt n h, neg_zero]⟩⟩

/-- Pointwise subtraction on `ScatteringLie I L`. -/
instance instSub : Sub (ScatteringLie I L) :=
  ⟨fun X Y ↦ ⟨fun n ↦ X.coeff n - Y.coeff n,
    by rw [X.coeff_zero, Y.coeff_zero, sub_zero],
    fun n h ↦ by rw [X.zero_of_gt n h, Y.zero_of_gt n h, sub_zero]⟩⟩

/-- Rational scalar multiplication on `ScatteringLie I L`. -/
instance instSMul : SMul ℚ (ScatteringLie I L) :=
  ⟨fun q X ↦ ⟨fun n ↦ q * X.coeff n,
    by rw [X.coeff_zero, mul_zero],
    fun n h ↦ by rw [X.zero_of_gt n h, mul_zero]⟩⟩

@[simp] theorem zero_coeff (n : I → ℕ) : (0 : ScatteringLie I L).coeff n = 0 := rfl

@[simp] theorem add_coeff (X Y : ScatteringLie I L) (n : I → ℕ) :
    (X + Y).coeff n = X.coeff n + Y.coeff n := rfl

@[simp] theorem neg_coeff (X : ScatteringLie I L) (n : I → ℕ) :
    (-X).coeff n = -X.coeff n := rfl

@[simp] theorem sub_coeff (X Y : ScatteringLie I L) (n : I → ℕ) :
    (X - Y).coeff n = X.coeff n - Y.coeff n := rfl

@[simp] theorem smul_coeff (q : ℚ) (X : ScatteringLie I L) (n : I → ℕ) :
    (q • X).coeff n = q * X.coeff n := rfl

/-- Additive commutative group structure on `ScatteringLie I L`. -/
instance instAddCommGroup : AddCommGroup (ScatteringLie I L) where
  add_assoc X Y Z := by ext n; exact add_assoc _ _ _
  zero_add X := by ext n; exact zero_add _
  add_zero X := by ext n; exact add_zero _
  add_comm X Y := by ext n; exact add_comm _ _
  neg_add_cancel X := by ext n; exact neg_add_cancel _
  sub_eq_add_neg X Y := by ext n; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `ℚ`-vector space structure on `ScatteringLie I L`. -/
instance instModule : Module ℚ (ScatteringLie I L) where
  one_smul X := by ext n; exact one_mul _
  mul_smul a b X := by ext n; exact mul_assoc _ _ _
  smul_zero a := by ext n; exact mul_zero _
  smul_add a X Y := by ext n; exact mul_add _ _ _
  add_smul a b X := by ext n; exact add_mul _ _ _
  zero_smul X := by ext n; exact zero_mul _

/-- Finite sums in `ScatteringLie I L` evaluate coefficientwise. -/
theorem sum_coeff {α : Type*} (s : Finset α) (f : α → ScatteringLie I L) (n : I → ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end ScatteringLie

/-- Positivity of `⟨n, 1⟩_d` for nonzero `n : I → ℕ` when `∀ i, 0 < d i`. -/
theorem weightedDot_toIntVec_ones_pos {I : Type*} [Fintype I] {d : I → ℤ}
    (hd : ∀ i, 0 < d i) {n : I → ℕ} (hn : n ≠ 0) :
    0 < weightedDot d (toIntVec n) (fun _ ↦ 1) := by
  have hex : ∃ k : I, n k ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  obtain ⟨k, hk⟩ := hex
  rw [weightedDot_def]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · simp only [toIntVec_apply, mul_one]
    exact mul_nonneg (le_of_lt (hd i)) (Int.natCast_nonneg (n i))
  · simp only [toIntVec_apply, mul_one]
    exact mul_pos (hd k) (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hk))

/-- Hamiltonian derivation representation `lieOp B₀ d L X : TruncOp1 B₀ L` sending
`z^m ↦ ∑_n X(n) ⟨n, m⟩_d z^{m + p*(n)} t^n`. -/
def lieOp {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (d : I → ℤ) (L : ℕ)
    (X : ScatteringLie I L) : TruncOp1 B₀ L where
  toFun n m := X.coeff n * (weightedDot d (toIntVec n) m : ℚ)
  zero_of_gt n _ h := by rw [X.zero_of_gt n h, zero_mul]

@[simp] theorem lieOp_apply {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (X : ScatteringLie I L) (n : I → ℕ) (m : I → ℤ) :
    (lieOp B₀ d L X).toFun n m = X.coeff n * (weightedDot d (toIntVec n) m : ℚ) := rfl

/-- Every Hamiltonian derivation `lieOp B₀ d L X` vanishes at exponent `0`. -/
theorem lieOp_apply_zero {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (X : ScatteringLie I L) (m : I → ℤ) :
    (lieOp B₀ d L X).toFun 0 m = 0 := by
  simp [X.coeff_zero]

@[simp] theorem lieOp_zero {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} :
    lieOp B₀ d L (0 : ScatteringLie I L) = 0 := by
  ext n m; simp

@[simp] theorem lieOp_add {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (X Y : ScatteringLie I L) :
    lieOp B₀ d L (X + Y) = lieOp B₀ d L X + lieOp B₀ d L Y := by
  ext n m; simp [add_mul]

@[simp] theorem lieOp_neg {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (X : ScatteringLie I L) :
    lieOp B₀ d L (-X) = -lieOp B₀ d L X := by
  ext n m; simp

@[simp] theorem lieOp_sub {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (X Y : ScatteringLie I L) :
    lieOp B₀ d L (X - Y) = lieOp B₀ d L X - lieOp B₀ d L Y := by
  ext n m; simp [sub_mul]

@[simp] theorem lieOp_smul {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (q : ℚ) (X : ScatteringLie I L) :
    lieOp B₀ d L (q • X) = q • lieOp B₀ d L X := by
  ext n m; simp [mul_assoc]

/-- Faithfulness of `lieOp B₀ d L` whenever the symmetrizer `d` is strictly positive. -/
theorem lieOp_injective {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hd : ∀ i, 0 < d i) : Function.Injective (lieOp B₀ d L) := by
  intro X Y h
  ext n
  by_cases hn : n = 0
  · subst hn; rw [X.coeff_zero, Y.coeff_zero]
  · have hpos : (weightedDot d (toIntVec n) (fun _ ↦ 1) : ℚ) ≠ 0 := by
      exact_mod_cast (weightedDot_toIntVec_ones_pos hd hn).ne'
    have hev := congrArg (fun A ↦ A.toFun n (fun _ ↦ 1)) h
    simp only [lieOp_apply] at hev
    exact mul_right_cancel₀ hpos hev

/-- Lie bracket `[X, Y]` on `ScatteringLie I L`:
`[X, Y](n) = ∑_{a ≤ n} X(a) Y(n - a) ω_{B₀, d}(n - a, a)`. -/
def lieBracket {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (d : I → ℤ) {L : ℕ}
    (X Y : ScatteringLie I L) : ScatteringLie I L where
  coeff n := if expDeg n ≤ L then
      ∑ a ∈ boxFinset n, X.coeff a * Y.coeff (n - a) *
        (scSkewForm B₀ d (toIntVec (n - a)) (toIntVec a) : ℚ)
    else 0
  coeff_zero := by simp [X.coeff_zero]
  zero_of_gt n h := by simp [not_le.mpr h]

/-- Coefficient formula for `lieBracket B₀ d X Y`. -/
theorem lieBracket_coeff {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (d : I → ℤ) {L : ℕ} (X Y : ScatteringLie I L) (n : I → ℕ) :
    (lieBracket B₀ d X Y).coeff n = if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, X.coeff a * Y.coeff (n - a) *
          (scSkewForm B₀ d (toIntVec (n - a)) (toIntVec a) : ℚ)
      else 0 := rfl

/-- `lieOp B₀ d L` intertwines the commutator in `TruncOp1 B₀ L` with `lieBracket B₀ d`. -/
theorem lieOp_bracket {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (X Y : ScatteringLie I L) :
    lieOp B₀ d L X * lieOp B₀ d L Y - lieOp B₀ d L Y * lieOp B₀ d L X =
      lieOp B₀ d L (lieBracket B₀ d X Y) := by
  ext n m
  by_cases hL : expDeg n ≤ L
  · simp only [TruncOp1.sub_apply, TruncOp1.mul_apply, lieOp_apply, lieBracket_coeff, hL,
      ↓reduceIte, Finset.sum_mul]
    rw [sum_boxFinset_symm n (fun b c ↦
      (Y.coeff b * (weightedDot d (toIntVec b) m : ℚ)) *
        (X.coeff c * (weightedDot d (toIntVec c) (m + pStar B₀ (toIntVec b)) : ℚ)))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have han : a ≤ n := mem_boxFinset.mp ha
    have h1 : weightedDot d (toIntVec a) (pStar B₀ (toIntVec (n - a))) =
        scSkewForm B₀ d (toIntVec (n - a)) (toIntVec a) :=
      weightedDot_pStar_eq_scSkewForm hB₀ _ _
    have h2 : weightedDot d (toIntVec (n - a)) (pStar B₀ (toIntVec a)) =
        -scSkewForm B₀ d (toIntVec (n - a)) (toIntVec a) := by
      rw [weightedDot_pStar_eq_scSkewForm hB₀, scSkewForm_skew hB₀]
    have hadd : toIntVec a + toIntVec (n - a) = toIntVec n := by
      rw [← toIntVec_add, natVec_add_sub_cancel han]
    have hdot : weightedDot d (toIntVec a) m + weightedDot d (toIntVec (n - a)) m =
        weightedDot d (toIntVec n) m := by
      rw [← weightedDot_add_left, hadd]
    have hdotQ : (weightedDot d (toIntVec a) m : ℚ) + (weightedDot d (toIntVec (n - a)) m : ℚ) =
        (weightedDot d (toIntVec n) m : ℚ) := by exact_mod_cast hdot
    have h1Q : (weightedDot d (toIntVec a) (pStar B₀ (toIntVec (n - a))) : ℚ) =
        (scSkewForm B₀ d (toIntVec (n - a)) (toIntVec a) : ℚ) := by exact_mod_cast h1
    have h2Q : (weightedDot d (toIntVec (n - a)) (pStar B₀ (toIntVec a)) : ℚ) =
        -(scSkewForm B₀ d (toIntVec (n - a)) (toIntVec a) : ℚ) := by exact_mod_cast h2
    simp only [weightedDot_add_right, Int.cast_add, h1Q, h2Q]
    rw [← hdotQ]
    ring
  · simp [hL, lieBracket_coeff]

/-- Every Hamiltonian operator `lieOp B₀ d L X` is a derivation of `mulForm B₀ L`. -/
theorem lieOp_isDeriv_mul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (X : ScatteringLie I L) :
    postComp (lieOp B₀ d L X) (mulForm B₀ L) =
      preComp (mulForm B₀ L) (leftOp (lieOp B₀ d L X) + rightOp (lieOp B₀ d L X)) := by
  ext n m₁ m₂
  rw [postComp_mulForm_apply, preComp_mulForm_add_apply]
  simp only [lieOp_apply, weightedDot_add_right, Int.cast_add]
  ring

/-- For unimodular skew-symmetrizable `(B₀, d)`, every `lieOp B₀ d L X` is a derivation of
`poissonForm B₀ d L`. -/
theorem lieOp_isDeriv_poisson {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (X : ScatteringLie I L) :
    postComp (lieOp B₀ d L X) (poissonForm B₀ d L) =
      preComp (poissonForm B₀ d L) (leftOp (lieOp B₀ d L X) + rightOp (lieOp B₀ d L X)) := by
  ext n m₁ m₂
  rw [postComp_poissonForm_apply, preComp_poissonForm_add_apply]
  have h1 : poissonPairing B₀ d (pStar B₀ (toIntVec n)) m₂ = weightedDot d (toIntVec n) m₂ :=
    poissonPairing_pStar_left hU d _ _
  have h2 : poissonPairing B₀ d m₁ (pStar B₀ (toIntVec n)) = -weightedDot d (toIntVec n) m₁ := by
    rw [poissonPairing_skew hB₀ hU, poissonPairing_pStar_left hU]
  simp only [lieOp_apply, weightedDot_add_right, poissonPairing_add_left,
    poissonPairing_add_right, h1, h2, Int.cast_add, Int.cast_neg]
  ring

/-- Exponential map `expMap : ScatteringLie I L → ScatteringGroup B₀ d L`. -/
noncomputable def expMap {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (X : ScatteringLie I L) : ScatteringGroup B₀ d L where
  op := TruncOp1.exp (lieOp B₀ d L X)
  map_zero := TruncOp1.exp_apply_zero (lieOp_apply_zero X)
  isAuto_mul := isAuto_exp (lieOp_apply_zero X) (lieOp_isDeriv_mul X)
  isAuto_poisson := isAuto_exp (lieOp_apply_zero X) (lieOp_isDeriv_poisson hB₀ hU X)

/-- Underlying operator formula for `expMap hB₀ hU X`. -/
theorem expMap_op {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (X : ScatteringLie I L) :
    (expMap hB₀ hU X).op = TruncOp1.exp (lieOp B₀ d L X) := rfl

/-- Logarithm map `logMap : ScatteringGroup B₀ d L → ScatteringLie I L`. -/
noncomputable def logMap {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (g : ScatteringGroup B₀ d L) : ScatteringLie I L where
  coeff n := if n = 0 then 0 else
    (TruncOp1.log g.op).toFun n (fun _ ↦ 1) / (weightedDot d (toIntVec n) (fun _ ↦ 1) : ℚ)
  coeff_zero := by simp
  zero_of_gt n h := by
    have hn : n ≠ 0 := expDeg_pos_iff.mp (by omega)
    simp [hn, (TruncOp1.log g.op).zero_of_gt n (fun _ ↦ 1) h]

/-- For unimodular skew-symmetrizable `(B₀, d)`, the operator logarithm `TruncOp1.log g.op` of
any `g : ScatteringGroup B₀ d L` is the Hamiltonian derivation `lieOp B₀ d L (logMap g)`. -/
theorem lieOp_logMap {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (g : ScatteringGroup B₀ d L) :
    lieOp B₀ d L (logMap g) = TruncOp1.log g.op := by
  set D := TruncOp1.log g.op
  have hD0 : ∀ m, D.toFun 0 m = 0 := TruncOp1.log_apply_zero g.map_zero
  have hM := isDeriv_log g.map_zero g.isAuto_mul
  have hP := isDeriv_log g.map_zero g.isAuto_poisson
  have hprop : ∀ n m₁ m₂,
      D.toFun n m₁ * (weightedDot d (toIntVec n) m₂ : ℚ) =
        D.toFun n m₂ * (weightedDot d (toIntVec n) m₁ : ℚ) := by
    intro n m₁ m₂
    have hm := congrArg (fun Φ ↦ Φ.toFun n m₁ m₂) hM
    rw [postComp_mulForm_apply, preComp_mulForm_add_apply] at hm
    have hp := congrArg (fun Φ ↦ Φ.toFun n m₁ m₂) hP
    rw [postComp_poissonForm_apply, preComp_poissonForm_add_apply] at hp
    have h1 : poissonPairing B₀ d (pStar B₀ (toIntVec n)) m₂ = weightedDot d (toIntVec n) m₂ :=
      poissonPairing_pStar_left hU d _ _
    have h2 : poissonPairing B₀ d m₁ (pStar B₀ (toIntVec n)) = -weightedDot d (toIntVec n) m₁ := by
      rw [poissonPairing_skew hB₀ hU, poissonPairing_pStar_left hU]
    simp only [hm, poissonPairing_add_left, poissonPairing_add_right, h1, h2,
      Int.cast_add, Int.cast_neg] at hp
    linarith
  ext n m
  by_cases hn : n = 0
  · subst hn; simp [hD0 m]
  · have hpos : (weightedDot d (toIntVec n) (fun _ ↦ 1) : ℚ) ≠ 0 := by
      exact_mod_cast (weightedDot_toIntVec_ones_pos hB₀.pos hn).ne'
    have hp := hprop n m (fun _ ↦ 1)
    simp only [lieOp_apply, logMap, hn, ↓reduceIte]
    rw [div_mul_eq_mul_div, ← hp, mul_div_cancel_right₀ _ hpos]

/-- Left-inverse identity `expMap (logMap g) = g` for unimodular skew-symmetrizable `(B₀, d)`. -/
theorem expMap_logMap {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (g : ScatteringGroup B₀ d L) :
    expMap hB₀ hU (logMap g) = g := by
  ext : 1
  rw [expMap_op, lieOp_logMap hB₀ hU g, TruncOp1.exp_log g.map_zero]

/-- Right-inverse identity `logMap (expMap X) = X` for unimodular skew-symmetrizable `(B₀, d)`. -/
theorem logMap_expMap {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (X : ScatteringLie I L) :
    logMap (expMap hB₀ hU X) = X := by
  apply lieOp_injective (B₀ := B₀) (L := L) hB₀.pos
  rw [lieOp_logMap hB₀ hU, expMap_op, TruncOp1.log_exp (lieOp_apply_zero X)]

/-- `expMap` sends `0 : ScatteringLie I L` to `1 : ScatteringGroup B₀ d L`. -/
theorem expMap_zero {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) :
    expMap hB₀ hU (0 : ScatteringLie I L) = 1 := by
  ext : 1; simp [expMap_op]

/-- `logMap` sends `1 : ScatteringGroup B₀ d L` to `0 : ScatteringLie I L`. -/
theorem logMap_one {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) :
    logMap (1 : ScatteringGroup B₀ d L) = 0 := by
  rw [← expMap_zero hB₀ hU, logMap_expMap]

/-- `expMap` sends `-X` to `(expMap X)⁻¹`. -/
theorem expMap_neg {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (X : ScatteringLie I L) :
    expMap hB₀ hU (-X) = (expMap hB₀ hU X)⁻¹ := by
  ext : 1
  rw [expMap_op, ScatteringGroup.inv_op, expMap_op, TruncOp1.log_exp (lieOp_apply_zero X),
    lieOp_neg]

/-- `logMap` sends `g⁻¹` to `-logMap g`. -/
theorem logMap_inv {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (g : ScatteringGroup B₀ d L) :
    logMap g⁻¹ = -logMap g := by
  apply lieOp_injective (B₀ := B₀) (L := L) hB₀.pos
  rw [lieOp_logMap hB₀ hU, ScatteringGroup.inv_op,
    TruncOp1.log_exp (fun m ↦ by simp [TruncOp1.log_apply_zero g.map_zero]),
    lieOp_neg, lieOp_logMap hB₀ hU]

/-- Additivity of `expMap` on commuting Lie elements (`lieBracket B₀ d X Y = 0`). -/
theorem expMap_add_of_bracket_zero {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    {X Y : ScatteringLie I L} (hbr : lieBracket B₀ d X Y = 0) :
    expMap hB₀ hU (X + Y) = expMap hB₀ hU X * expMap hB₀ hU Y := by
  have hcomm : Commute (lieOp B₀ d L X) (lieOp B₀ d L Y) := by
    have h := lieOp_bracket hB₀ X Y
    rw [hbr, lieOp_zero] at h
    exact sub_eq_zero.mp h
  ext : 1
  rw [expMap_op, ScatteringGroup.mul_op, expMap_op, expMap_op, lieOp_add,
    TruncOp1.exp_add_of_commute (lieOp_apply_zero X) (lieOp_apply_zero Y) hcomm]

/-- Elements of `ScatteringLie I L` with vanishing Lie bracket exponentiate to commuting elements
of `ScatteringGroup B₀ d L`. -/
theorem commute_expMap_of_bracket_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hU : IsUnit B₀.det) {X Y : ScatteringLie I L} (hbr : lieBracket B₀ d X Y = 0) :
    Commute (expMap hB₀ hU X) (expMap hB₀ hU Y) := by
  have hbr' : lieBracket B₀ d Y X = 0 := by
    apply lieOp_injective (B₀ := B₀) (L := L) hB₀.pos
    have h1 := lieOp_bracket hB₀ X Y
    have h2 := lieOp_bracket hB₀ Y X
    rw [hbr, lieOp_zero] at h1
    rw [lieOp_zero, ← h2]
    exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
  change expMap hB₀ hU X * expMap hB₀ hU Y = expMap hB₀ hU Y * expMap hB₀ hU X
  rw [← expMap_add_of_bracket_zero hB₀ hU hbr, ← expMap_add_of_bracket_zero hB₀ hU hbr', add_comm]

/-- Additivity of `logMap` on group elements whose logarithms have vanishing Lie bracket. -/
theorem logMap_mul_of_bracket_zero {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    {g h : ScatteringGroup B₀ d L}
    (hbr : lieBracket B₀ d (logMap g) (logMap h) = 0) :
    logMap (g * h) = logMap g + logMap h := by
  have hmul : g * h = expMap hB₀ hU (logMap g + logMap h) := by
    rw [expMap_add_of_bracket_zero hB₀ hU hbr, expMap_logMap, expMap_logMap]
  rw [hmul, logMap_expMap hB₀ hU]

/-! ### 3. BCH Lie Subgroups -/

/-- Baker–Campbell–Hausdorff closure in `ScatteringLie I L`: any `ℚ`-submodule closed under
`lieBracket B₀ d` is closed under `logMap (expMap X * expMap Y)`. -/
theorem bch_lie_closure {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (𝔏 : Submodule ℚ (ScatteringLie I L))
    (hbr : ∀ X ∈ 𝔏, ∀ Y ∈ 𝔏, lieBracket B₀ d X Y ∈ 𝔏)
    {X Y : ScatteringLie I L} (hX : X ∈ 𝔏) (hY : Y ∈ 𝔏) :
    logMap (expMap hB₀ hU X * expMap hB₀ hU Y) ∈ 𝔏 := by
  let f : ScatteringLie I L →ₗ[ℚ] TruncOp1 B₀ L :=
    { toFun := lieOp B₀ d L
      map_add' := lieOp_add
      map_smul' := fun q Z ↦ by simp [lieOp_smul] }
  set imgL : Submodule ℚ (TruncOp1 B₀ L) := 𝔏.map f
  have himg_br : ∀ U ∈ imgL, ∀ V ∈ imgL, U * V - V * U ∈ imgL := by
    rintro _ ⟨X₁, hX₁, rfl⟩ _ ⟨Y₁, hY₁, rfl⟩
    exact ⟨lieBracket B₀ d X₁ Y₁, hbr X₁ hX₁ Y₁ hY₁, (lieOp_bracket hB₀ X₁ Y₁).symm⟩
  have hmem := truncOp1_bch_mem imgL himg_br (lieOp_apply_zero X) (lieOp_apply_zero Y)
    ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
  rcases hmem with ⟨W, hW, hWeq⟩
  have hWlog : logMap (expMap hB₀ hU X * expMap hB₀ hU Y) = W := by
    apply lieOp_injective (B₀ := B₀) (L := L) hB₀.pos
    rw [lieOp_logMap hB₀ hU, ScatteringGroup.mul_op, expMap_op, expMap_op, ← hWeq]
    rfl
  rwa [hWlog]

/-- Any `ℚ`-Lie subalgebra `𝔏 ⊂ ScatteringLie I L` exponentiates to a subgroup
`lieSubalgebraSubgroup` of `ScatteringGroup B₀ d L`. -/
noncomputable def lieSubalgebraSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (𝔏 : Submodule ℚ (ScatteringLie I L))
    (hbr : ∀ X ∈ 𝔏, ∀ Y ∈ 𝔏, lieBracket B₀ d X Y ∈ 𝔏) :
    Subgroup (ScatteringGroup B₀ d L) where
  carrier := {g | logMap g ∈ 𝔏}
  one_mem' := by simp [logMap_one hB₀ hU]
  mul_mem' {g h} hg hh := by
    have heq : g * h = expMap hB₀ hU (logMap g) * expMap hB₀ hU (logMap h) := by
      rw [expMap_logMap, expMap_logMap]
    change logMap (g * h) ∈ 𝔏
    rw [heq]
    exact bch_lie_closure hB₀ hU 𝔏 hbr hg hh
  inv_mem' {g} hg := by
    change logMap g⁻¹ ∈ 𝔏
    rw [logMap_inv hB₀ hU]
    exact 𝔏.neg_mem hg

@[simp] theorem mem_lieSubalgebraSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (𝔏 : Submodule ℚ (ScatteringLie I L))
    (hbr : ∀ X ∈ 𝔏, ∀ Y ∈ 𝔏, lieBracket B₀ d X Y ∈ 𝔏)
    (g : ScatteringGroup B₀ d L) :
    g ∈ lieSubalgebraSubgroup hB₀ hU 𝔏 hbr ↔ logMap g ∈ 𝔏 := Iff.rfl

/-- Submodule of `ScatteringLie I L` supported on a predicate `P : (I → ℕ) → Prop`. -/
def supportSubmodule {I : Type*} [Fintype I] (L : ℕ) (P : (I → ℕ) → Prop) :
    Submodule ℚ (ScatteringLie I L) where
  carrier := {X | ∀ n, X.coeff n ≠ 0 → P n}
  add_mem' {X Y} hX hY n hne := by
    by_cases h1 : X.coeff n = 0
    · apply hY n; simpa [h1] using hne
    · exact hX n h1
  zero_mem' n hne := absurd rfl hne
  smul_mem' q X hX n hne := hX n (right_ne_zero_of_mul hne)

@[simp] theorem mem_supportSubmodule {I : Type*} [Fintype I] {L : ℕ} {P : (I → ℕ) → Prop}
    {X : ScatteringLie I L} :
    X ∈ supportSubmodule L P ↔ ∀ n, X.coeff n ≠ 0 → P n := Iff.rfl

/-- Support subgroup attached to a predicate `P : (I → ℕ) → Prop` closed under nonzero sums
with nonzero skew pairing. -/
noncomputable def supportSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (P : (I → ℕ) → Prop)
    (hP : ∀ a b : I → ℕ, P a → P b → scSkewForm B₀ d (toIntVec b) (toIntVec a) ≠ 0 → P (a + b)) :
    Subgroup (ScatteringGroup B₀ d L) :=
  lieSubalgebraSubgroup hB₀ hU (supportSubmodule L P) fun X hX Y hY n hne ↦ by
    rw [lieBracket_coeff] at hne
    split_ifs at hne with hL
    · obtain ⟨a, ha, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 : X.coeff a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hterm)
      have h2 : Y.coeff (n - a) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hterm)
      have h3 : scSkewForm B₀ d (toIntVec (n - a)) (toIntVec a) ≠ 0 := by
        exact_mod_cast right_ne_zero_of_mul hterm
      have hadd : a + (n - a) = n := natVec_add_sub_cancel (mem_boxFinset.mp ha)
      rw [← hadd]
      exact hP a (n - a) (hX a h1) (hY (n - a) h2) h3
    · exact absurd rfl hne

@[simp] theorem mem_supportSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    {P : (I → ℕ) → Prop}
    (hP : ∀ a b : I → ℕ, P a → P b → scSkewForm B₀ d (toIntVec b) (toIntVec a) ≠ 0 → P (a + b))
    (g : ScatteringGroup B₀ d L) :
    g ∈ supportSubgroup hB₀ hU P hP ↔ ∀ n, (logMap g).coeff n ≠ 0 → P n := Iff.rfl

/-- Ray subgroup `G_{a₀}^{\le L}` supported on positive multiples `r • a₀` of `a₀`. -/
noncomputable def raySubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (a₀ : I → ℕ) :
    Subgroup (ScatteringGroup B₀ d L) :=
  supportSubgroup hB₀ hU (fun n ↦ ∃ r : ℕ, n = r • a₀) fun a b ha hb _ ↦ by
    rcases ha with ⟨r₁, rfl⟩
    rcases hb with ⟨r₂, rfl⟩
    exact ⟨r₁ + r₂, (add_smul r₁ r₂ a₀).symm⟩

/-- Membership characterization for `raySubgroup`. -/
theorem mem_raySubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (a₀ : I → ℕ)
    (g : ScatteringGroup B₀ d L) :
    g ∈ raySubgroup hB₀ hU a₀ ↔ ∀ n, (logMap g).coeff n ≠ 0 → ∃ r : ℕ, n = r • a₀ :=
  Iff.rfl

/-- Subgroup of `ScatteringGroup B₀ d L` supported on `{n | ⟨n, v⟩_d = 0}`. -/
noncomputable def kernelSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (v : I → ℚ) :
    Subgroup (ScatteringGroup B₀ d L) :=
  supportSubgroup hB₀ hU (fun n ↦ weightedDotQ d (fun i ↦ (n i : ℚ)) v = 0)
    fun a b ha hb _ ↦ by
      have hadd : (fun i ↦ ((a + b) i : ℚ)) = (fun i ↦ (a i : ℚ)) + (fun i ↦ (b i : ℚ)) := by
        ext i; simp
      rw [hadd, weightedDotQ_add_left, ha, hb, add_zero]

/-- Membership characterization for `kernelSubgroup`. -/
theorem mem_kernelSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (v : I → ℚ)
    (g : ScatteringGroup B₀ d L) :
    g ∈ kernelSubgroup hB₀ hU v ↔
      ∀ n, (logMap g).coeff n ≠ 0 → weightedDotQ d (fun i ↦ (n i : ℚ)) v = 0 :=
  Iff.rfl

/-- Orthogonal subgroup `G_{p*(a₀)^⊥}^{\le L}` supported on `{n | ω(a₀, n) = 0}`. -/
noncomputable def orthSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (a₀ : I → ℕ) :
    Subgroup (ScatteringGroup B₀ d L) :=
  supportSubgroup hB₀ hU (fun n ↦ scSkewForm B₀ d (toIntVec a₀) (toIntVec n) = 0)
    fun a b ha hb _ ↦ by rw [toIntVec_add, scSkewForm_add_right, ha, hb, add_zero]

/-- Membership characterization for `orthSubgroup`. -/
theorem mem_orthSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (a₀ : I → ℕ)
    (g : ScatteringGroup B₀ d L) :
    g ∈ orthSubgroup hB₀ hU a₀ ↔
      ∀ n, (logMap g).coeff n ≠ 0 → scSkewForm B₀ d (toIntVec a₀) (toIntVec n) = 0 :=
  Iff.rfl

/-- Off-ray orthogonal subgroup `G_{p*(a₀)^⊥ \ ℕ a₀}^{\le L}`: closed under multiplication
because any `a + b = r • a₀` with `a, b ∈ orth` satisfies `ω(b, a) = 0`. -/
noncomputable def offOrthSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (a₀ : I → ℕ) :
    Subgroup (ScatteringGroup B₀ d L) :=
  supportSubgroup hB₀ hU
    (fun n ↦ scSkewForm B₀ d (toIntVec a₀) (toIntVec n) = 0 ∧ ∀ r : ℕ, n ≠ r • a₀)
    fun a b ha hb hskew ↦ by
      refine ⟨by rw [toIntVec_add, scSkewForm_add_right, ha.1, hb.1, add_zero], fun r hr ↦ ?_⟩
      apply hskew
      have hbv : toIntVec b = (r : ℤ) • toIntVec a₀ - toIntVec a := by
        ext i
        have hi := congr_fun hr i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        simp only [toIntVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        omega
      rw [hbv, sub_eq_add_neg, scSkewForm_add_left, scSkewForm_smul_left, scSkewForm_neg_left,
        ha.1, scSkewForm_self hB₀, mul_zero, neg_zero, add_zero]

/-- Membership characterization for `offOrthSubgroup`. -/
theorem mem_offOrthSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (a₀ : I → ℕ)
    (g : ScatteringGroup B₀ d L) :
    g ∈ offOrthSubgroup hB₀ hU a₀ ↔
      ∀ n, (logMap g).coeff n ≠ 0 →
        scSkewForm B₀ d (toIntVec a₀) (toIntVec n) = 0 ∧ ∀ r : ℕ, n ≠ r • a₀ :=
  Iff.rfl

/-- Every element of `raySubgroup a₀` commutes with every element of `orthSubgroup a₀`. -/
theorem raySubgroup_commute_orthSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (a₀ : I → ℕ)
    {g h : ScatteringGroup B₀ d L}
    (hg : g ∈ raySubgroup hB₀ hU a₀) (hh : h ∈ orthSubgroup hB₀ hU a₀) :
    Commute g h := by
  have hbr : lieBracket B₀ d (logMap g) (logMap h) = 0 := by
    ext n
    rw [lieBracket_coeff, ScatteringLie.zero_coeff]
    split_ifs with hL
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases h1 : (logMap g).coeff a = 0
      · simp [h1]
      · by_cases h2 : (logMap h).coeff (n - a) = 0
        · simp [h2]
        · obtain ⟨r, rfl⟩ := hg a h1
          have horth := hh (n - r • a₀) h2
          have hvec : toIntVec (r • a₀) = (r : ℤ) • toIntVec a₀ := by
            ext i; simp [toIntVec_apply]
          have hzero : scSkewForm B₀ d (toIntVec (n - r • a₀)) (toIntVec (r • a₀)) = 0 := by
            rw [hvec, scSkewForm_smul_right, scSkewForm_skew hB₀, horth, neg_zero, mul_zero]
          rw [hzero, Int.cast_zero, mul_zero]
    · rfl
  have hc := commute_expMap_of_bracket_zero hB₀ hU hbr
  rwa [expMap_logMap, expMap_logMap] at hc

/-- On the abelian subgroup `raySubgroup a₀`, `logMap` converts products to sums. -/
theorem raySubgroup_mul_logMap {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (a₀ : I → ℕ)
    {g h : ScatteringGroup B₀ d L}
    (hg : g ∈ raySubgroup hB₀ hU a₀) (hh : h ∈ raySubgroup hB₀ hU a₀) :
    logMap (g * h) = logMap g + logMap h := by
  refine logMap_mul_of_bracket_zero hB₀ hU ?_
  ext n
  rw [lieBracket_coeff, ScatteringLie.zero_coeff]
  split_ifs with hL
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases h1 : (logMap g).coeff a = 0
    · simp [h1]
    · by_cases h2 : (logMap h).coeff (n - a) = 0
      · simp [h2]
      · obtain ⟨r₁, hr1⟩ := hg a h1
        obtain ⟨r₂, hr2⟩ := hh (n - a) h2
        have hv1 : toIntVec a = (r₁ : ℤ) • toIntVec a₀ := by
          ext i; simp [hr1, toIntVec_apply]
        have hv2 : toIntVec (n - a) = (r₂ : ℤ) • toIntVec a₀ := by
          ext i; simp [hr2, toIntVec_apply]
        rw [hv1, hv2, scSkewForm_smul_left, scSkewForm_smul_right, scSkewForm_self hB₀]
        simp
  · rfl

/-- Direct-product uniqueness in `orthSubgroup = raySubgroup × offOrthSubgroup`:
if `g₁ * h₁ = h₂ * g₂` with `g₁, g₂ ∈ raySubgroup a₀` and `h₁, h₂ ∈ offOrthSubgroup a₀`,
then `g₁ = g₂` (and `h₁ = h₂`). -/
theorem raySubgroup_eq_of_offOrth_conj {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (a₀ : I → ℕ)
    {g₁ g₂ h₁ h₂ : ScatteringGroup B₀ d L}
    (hg₁ : g₁ ∈ raySubgroup hB₀ hU a₀) (hg₂ : g₂ ∈ raySubgroup hB₀ hU a₀)
    (hh₁ : h₁ ∈ offOrthSubgroup hB₀ hU a₀) (hh₂ : h₂ ∈ offOrthSubgroup hB₀ hU a₀)
    (heq : g₁ * h₁ = h₂ * g₂) :
    g₁ = g₂ := by
  have hh₂_orth : h₂ ∈ orthSubgroup hB₀ hU a₀ := fun n hn ↦ (hh₂ n hn).1
  have hcomm : g₂ * h₂ = h₂ * g₂ := (raySubgroup_commute_orthSubgroup hB₀ hU a₀ hg₂ hh₂_orth).eq
  have hrel : g₂⁻¹ * g₁ = h₂ * h₁⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hcomm, ← heq, mul_inv_cancel_right]
  have hray : g₂⁻¹ * g₁ ∈ raySubgroup hB₀ hU a₀ :=
    (raySubgroup hB₀ hU a₀).mul_mem ((raySubgroup hB₀ hU a₀).inv_mem hg₂) hg₁
  have hoff : g₂⁻¹ * g₁ ∈ offOrthSubgroup hB₀ hU a₀ := by
    rw [hrel]
    exact (offOrthSubgroup hB₀ hU a₀).mul_mem hh₂ ((offOrthSubgroup hB₀ hU a₀).inv_mem hh₁)
  have hlog0 : logMap (g₂⁻¹ * g₁) = 0 := by
    ext n
    by_contra hne
    obtain ⟨r, hr⟩ := hray n hne
    exact (hoff n hne).2 r hr
  have h1 : g₂⁻¹ * g₁ = 1 := by
    rw [← expMap_logMap hB₀ hU (g₂⁻¹ * g₁), hlog0, expMap_zero]
  exact (inv_mul_eq_one.mp h1).symm

/-! ### 4. Degree Truncation, Canonical Section, and Central Top-Degree Kernel -/

/-- Algebra homomorphism truncating `TruncOp1 B₀ (L + 1)` down to `TruncOp1 B₀ L`. -/
def truncOpAlgHom {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) (L : ℕ) :
    TruncOp1 B₀ (L + 1) →ₐ[ℚ] TruncOp1 B₀ L where
  toFun A := ⟨fun n m ↦ if expDeg n ≤ L then A.toFun n m else 0,
    fun n _ h ↦ by simp [not_le.mpr h]⟩
  map_one' := by
    ext n m
    by_cases hn : n = 0
    · subst hn; simp
    · by_cases hL : expDeg n ≤ L <;> simp [hn, hL]
  map_mul' A B := by
    ext n m
    by_cases hL : expDeg n ≤ L
    · have hL1 : expDeg n ≤ L + 1 := by omega
      simp only [TruncOp1.mul_apply, hL, hL1, ↓reduceIte]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have han : a ≤ n := mem_boxFinset.mp ha
      have haL : expDeg a ≤ L := le_trans (expDeg_le_of_le han) hL
      have hnaL : expDeg (n - a) ≤ L := by have := expDeg_add_sub han; omega
      simp [haL, hnaL]
    · simp [hL]
  map_zero' := by ext n m; simp
  map_add' A B := by ext n m; by_cases hL : expDeg n ≤ L <;> simp [hL]
  commutes' q := by
    ext n m
    change (if expDeg n ≤ L then (q • (1 : TruncOp1 B₀ (L + 1))).toFun n m else 0) =
      (q • (1 : TruncOp1 B₀ L)).toFun n m
    by_cases hn : n = 0
    · subst hn; simp
    · by_cases hL : expDeg n ≤ L <;> simp [hn, hL]

@[simp] theorem truncOpAlgHom_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} (A : TruncOp1 B₀ (L + 1)) (n : I → ℕ) (m : I → ℤ) :
    (truncOpAlgHom B₀ L A).toFun n m = if expDeg n ≤ L then A.toFun n m else 0 := rfl

/-- Degree truncation commutes with `TruncOp1.log` on unipotent operators. -/
theorem truncOpAlgHom_log {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {A : TruncOp1 B₀ (L + 1)} (h1 : ∀ m, A.toFun 0 m = 1) :
    truncOpAlgHom B₀ L (TruncOp1.log A) = TruncOp1.log (truncOpAlgHom B₀ L A) := by
  have hN0 : ∀ m, (truncOpAlgHom B₀ L A - 1).toFun 0 m = 0 := fun m ↦ by simp [h1 m]
  rw [TruncOp1.log_def, TruncOp1.log_def, ← Polynomial.aeval_algHom_apply, map_sub, map_one]
  refine aeval_eq_of_polyModEq (TruncOp1.pow_succ_eq_zero hN0) ?_
  intro r hr
  rw [coeff_logPoly, coeff_logPoly]
  have hr1 : r ≤ L + 1 := by omega
  simp [hr, hr1]

/-- Truncation map `truncLie : ScatteringLie I (L + 1) → ScatteringLie I L`. -/
def truncLie {I : Type*} [Fintype I] {L : ℕ} (X : ScatteringLie I (L + 1)) : ScatteringLie I L where
  coeff n := if expDeg n ≤ L then X.coeff n else 0
  coeff_zero := by simp [X.coeff_zero]
  zero_of_gt n h := by simp [not_le.mpr h]

@[simp] theorem truncLie_coeff {I : Type*} [Fintype I] {L : ℕ} (X : ScatteringLie I (L + 1))
    (n : I → ℕ) :
    (truncLie X).coeff n = if expDeg n ≤ L then X.coeff n else 0 := rfl

/-- Degree truncation intertwines `lieOp` with `truncLie`. -/
theorem truncOpAlgHom_lieOp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (X : ScatteringLie I (L + 1)) :
    truncOpAlgHom B₀ L (lieOp B₀ d (L + 1) X) = lieOp B₀ d L (truncLie X) := by
  ext n m
  by_cases hL : expDeg n ≤ L <;> simp [hL]

/-- Group homomorphism truncating `ScatteringGroup B₀ d (L + 1)` to `ScatteringGroup B₀ d L`. -/
def truncHom {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) (d : I → ℤ) (L : ℕ) :
    ScatteringGroup B₀ d (L + 1) →* ScatteringGroup B₀ d L where
  toFun g :=
    { op := truncOpAlgHom B₀ L g.op
      map_zero := fun m ↦ by simp [g.map_zero m]
      isAuto_mul := by
        ext n m₁ m₂
        rw [postComp_mulForm_apply, preComp_mulForm_mul_apply, truncOpAlgHom_apply]
        by_cases hL : expDeg n ≤ L
        · have hL1 : expDeg n ≤ L + 1 := by omega
          simp only [hL, ↓reduceIte]
          rw [g.map_add]
          simp only [hL1, ↓reduceIte]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have han : a ≤ n := mem_boxFinset.mp ha
          have haL : expDeg a ≤ L := le_trans (expDeg_le_of_le han) hL
          have hnaL : expDeg (n - a) ≤ L := by have := expDeg_add_sub han; omega
          simp [haL, hnaL]
        · simp [hL]
      isAuto_poisson := by
        ext n m₁ m₂
        rw [postComp_poissonForm_apply, preComp_poissonForm_mul_apply, truncOpAlgHom_apply]
        by_cases hL : expDeg n ≤ L
        · have hL1 : expDeg n ≤ L + 1 := by omega
          simp only [hL, ↓reduceIte]
          rw [g.map_poisson]
          simp only [hL1, ↓reduceIte]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have han : a ≤ n := mem_boxFinset.mp ha
          have haL : expDeg a ≤ L := le_trans (expDeg_le_of_le han) hL
          have hnaL : expDeg (n - a) ≤ L := by have := expDeg_add_sub han; omega
          simp [haL, hnaL]
        · simp [hL] }
  map_one' := by ext : 1; exact map_one (truncOpAlgHom B₀ L)
  map_mul' g h := by ext : 1; exact map_mul (truncOpAlgHom B₀ L) g.op h.op

@[simp] theorem truncHom_op {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (g : ScatteringGroup B₀ d (L + 1)) :
    (truncHom B₀ d L g).op = truncOpAlgHom B₀ L g.op := rfl

/-- `logMap` intertwines `truncHom` with `truncLie`. -/
theorem logMap_truncHom {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (g : ScatteringGroup B₀ d (L + 1)) :
    logMap (truncHom B₀ d L g) = truncLie (logMap g) := by
  apply lieOp_injective (B₀ := B₀) (L := L) hB₀.pos
  rw [lieOp_logMap hB₀ hU, truncHom_op, ← truncOpAlgHom_log g.map_zero,
    ← lieOp_logMap hB₀ hU g, truncOpAlgHom_lieOp]

/-- Canonical embedding `liftLie : ScatteringLie I L → ScatteringLie I (L + 1)` with zero
degree-`L + 1` component. -/
def liftLie {I : Type*} [Fintype I] {L : ℕ} (X : ScatteringLie I L) : ScatteringLie I (L + 1) where
  coeff n := X.coeff n
  coeff_zero := X.coeff_zero
  zero_of_gt n h := X.zero_of_gt n (by omega)

@[simp] theorem liftLie_coeff {I : Type*} [Fintype I] {L : ℕ} (X : ScatteringLie I L)
    (n : I → ℕ) : (liftLie X).coeff n = X.coeff n := rfl

@[simp] theorem truncLie_liftLie {I : Type*} [Fintype I] {L : ℕ} (X : ScatteringLie I L) :
    truncLie (liftLie X) = X := by
  ext n
  by_cases hL : expDeg n ≤ L
  · simp [hL]
  · simp [hL, X.zero_of_gt n (by omega)]

/-- Canonical set-theoretic section `liftSection : G^{\le L} → G^{\le L + 1}` of `truncHom`. -/
noncomputable def liftSection {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (g : ScatteringGroup B₀ d L) : ScatteringGroup B₀ d (L + 1) :=
  expMap hB₀ hU (liftLie (logMap g))

@[simp] theorem logMap_liftSection {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (g : ScatteringGroup B₀ d L) :
    logMap (liftSection hB₀ hU g) = liftLie (logMap g) :=
  logMap_expMap hB₀ hU _

@[simp] theorem truncHom_liftSection {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (g : ScatteringGroup B₀ d L) :
    truncHom B₀ d L (liftSection hB₀ hU g) = g := by
  rw [← expMap_logMap hB₀ hU (truncHom B₀ d L (liftSection hB₀ hU g)),
    logMap_truncHom hB₀ hU, logMap_liftSection, truncLie_liftLie, expMap_logMap]

@[simp] theorem liftSection_one {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) :
    liftSection hB₀ hU (1 : ScatteringGroup B₀ d L) = 1 := by
  have h0 : liftLie (logMap (1 : ScatteringGroup B₀ d L)) = 0 := by
    ext n; simp [logMap_one hB₀ hU]
  simp [liftSection, h0, expMap_zero]

/-- Homogeneous degree-`L + 1` Lie element `degLie L f ∈ ScatteringLie I (L + 1)`. -/
def degLie {I : Type*} [Fintype I] (L : ℕ) (f : (I → ℕ) → ℚ) : ScatteringLie I (L + 1) where
  coeff n := if expDeg n = L + 1 then f n else 0
  coeff_zero := by simp
  zero_of_gt n h := by
    have hne : expDeg n ≠ L + 1 := by omega
    simp [hne]

@[simp] theorem degLie_coeff {I : Type*} [Fintype I] {L : ℕ} (f : (I → ℕ) → ℚ) (n : I → ℕ) :
    (degLie L f).coeff n = if expDeg n = L + 1 then f n else 0 := rfl

/-- Homogeneous degree-`L + 1` elements are left-central in `ScatteringLie I (L + 1)`. -/
theorem lieBracket_degLie_left {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (f : (I → ℕ) → ℚ) (Y : ScatteringLie I (L + 1)) :
    lieBracket B₀ d (degLie L f) Y = 0 := by
  ext n
  rw [lieBracket_coeff, ScatteringLie.zero_coeff]
  split_ifs with hL
  · refine Finset.sum_eq_zero fun a ha ↦ ?_
    by_cases heq : expDeg a = L + 1
    · have h0 : expDeg (n - a) = 0 := by
        have := expDeg_add_sub (mem_boxFinset.mp ha); omega
      have hna0 : n - a = 0 := expDeg_eq_zero_iff.mp h0
      simp [hna0, Y.coeff_zero]
    · simp [heq]
  · rfl

/-- Homogeneous degree-`L + 1` elements are right-central in `ScatteringLie I (L + 1)`. -/
theorem lieBracket_degLie_right {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (X : ScatteringLie I (L + 1)) (f : (I → ℕ) → ℚ) :
    lieBracket B₀ d X (degLie L f) = 0 := by
  ext n
  rw [lieBracket_coeff, ScatteringLie.zero_coeff]
  split_ifs with hL
  · refine Finset.sum_eq_zero fun a ha ↦ ?_
    by_cases heq : expDeg (n - a) = L + 1
    · have h0 : expDeg a = 0 := by
        have := expDeg_add_sub (mem_boxFinset.mp ha); omega
      have ha0 : a = 0 := expDeg_eq_zero_iff.mp h0
      simp [ha0, X.coeff_zero]
    · simp [heq]
  · rfl

/-- Central degree-`L + 1` scattering group element `degElem hB₀ hU L f ∈ G^{\le L + 1}`. -/
noncomputable def degElem {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (L : ℕ) (f : (I → ℕ) → ℚ) : ScatteringGroup B₀ d (L + 1) :=
  expMap hB₀ hU (degLie L f)

/-- Definitional unfolding of `degElem hB₀ hU L f`. -/
theorem degElem_def {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (L : ℕ) (f : (I → ℕ) → ℚ) :
    degElem hB₀ hU L f = expMap hB₀ hU (degLie L f) := by rfl

@[simp] theorem logMap_degElem {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (f : (I → ℕ) → ℚ) :
    logMap (degElem hB₀ hU L f) = degLie L f :=
  logMap_expMap hB₀ hU _

/-- Every degree-`L + 1` element `degElem hB₀ hU L f` is central in
`ScatteringGroup B₀ d (L + 1)`. -/
theorem degElem_mul_comm {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (f : (I → ℕ) → ℚ) (g : ScatteringGroup B₀ d (L + 1)) :
    degElem hB₀ hU L f * g = g * degElem hB₀ hU L f := by
  have hc := commute_expMap_of_bracket_zero hB₀ hU (lieBracket_degLie_left f (logMap g))
  simpa [degElem, expMap_logMap] using hc.eq

/-- Left multiplication by `degElem hB₀ hU L f` adds `degLie L f` to `logMap g`. -/
theorem logMap_degElem_mul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (f : (I → ℕ) → ℚ) (g : ScatteringGroup B₀ d (L + 1)) :
    logMap (degElem hB₀ hU L f * g) = degLie L f + logMap g := by
  have h := logMap_mul_of_bracket_zero hB₀ hU (g := degElem hB₀ hU L f) (h := g)
    (by rw [logMap_degElem]; exact lieBracket_degLie_left f _)
  rwa [logMap_degElem] at h

/-- Right multiplication by `degElem hB₀ hU L f` adds `degLie L f` to `logMap g`. -/
theorem logMap_mul_degElem {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (g : ScatteringGroup B₀ d (L + 1)) (f : (I → ℕ) → ℚ) :
    logMap (g * degElem hB₀ hU L f) = logMap g + degLie L f := by
  rw [← degElem_mul_comm, logMap_degElem_mul]
  exact add_comm _ _

/-- `degElem hB₀ hU L` converts pointwise addition of coefficient functions to group products. -/
theorem degElem_add {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (f₁ f₂ : (I → ℕ) → ℚ) :
    degElem hB₀ hU L (f₁ + f₂) = degElem hB₀ hU L f₁ * degElem hB₀ hU L f₂ := by
  have h : degLie L (f₁ + f₂) = degLie L f₁ + degLie L f₂ := by
    ext n; by_cases heq : expDeg n = L + 1 <;> simp [heq]
  rw [degElem, h, expMap_add_of_bracket_zero hB₀ hU (lieBracket_degLie_left f₁ _)]
  rfl

/-- `degElem hB₀ hU L` converts negation of coefficient functions to group inverses. -/
theorem degElem_neg {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (f : (I → ℕ) → ℚ) :
    degElem hB₀ hU L (-f) = (degElem hB₀ hU L f)⁻¹ := by
  have h : degLie L (-f) = -degLie L f := by
    ext n; by_cases heq : expDeg n = L + 1 <;> simp [heq]
  rw [degElem, h, expMap_neg]; rfl

/-- Every degree-`L + 1` element `degElem hB₀ hU L f` lies in the kernel of `truncHom B₀ d L`. -/
theorem truncHom_degElem {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (f : (I → ℕ) → ℚ) :
    truncHom B₀ d L (degElem hB₀ hU L f) = 1 := by
  have h0 : logMap (truncHom B₀ d L (degElem hB₀ hU L f)) = 0 := by
    rw [logMap_truncHom hB₀ hU, logMap_degElem]
    ext n
    by_cases hL : expDeg n ≤ L
    · have hne : expDeg n ≠ L + 1 := by omega
      simp [hL, hne]
    · simp [hL]
  rw [← expMap_logMap hB₀ hU (truncHom B₀ d L (degElem hB₀ hU L f)), h0, expMap_zero]

/-- Characterization of `ker (truncHom B₀ d L)`: every element truncating to `1` equals
`degElem hB₀ hU L (logMap g).coeff`. -/
theorem eq_degElem_of_truncHom_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hU : IsUnit B₀.det) {g : ScatteringGroup B₀ d (L + 1)} (h : truncHom B₀ d L g = 1) :
    g = degElem hB₀ hU L (logMap g).coeff := by
  have hlog : logMap g = degLie L (logMap g).coeff := by
    have htr : truncLie (logMap g) = 0 := by
      rw [← logMap_truncHom hB₀ hU g, h, logMap_one hB₀ hU]
    ext n
    by_cases hL : expDeg n ≤ L
    · have hne : expDeg n ≠ L + 1 := by omega
      have h0 := congrArg (fun X ↦ X.coeff n) htr
      simp only [truncLie_coeff, hL, ↓reduceIte, ScatteringLie.zero_coeff] at h0
      simp [hne, h0]
    · by_cases hL1 : expDeg n = L + 1
      · simp [hL1]
      · have hgt : L + 1 < expDeg n := by omega
        simp [hL1, (logMap g).zero_of_gt n hgt]
  conv_lhs => rw [← expMap_logMap hB₀ hU g, hlog]
  rfl

/-- An element of `ScatteringGroup B₀ d (L + 1)` truncating to `1` whose logarithm vanishes in
degree `L + 1` is equal to `1`. -/
theorem eq_one_of_truncHom_eq_one_of_deg_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hU : IsUnit B₀.det) {g : ScatteringGroup B₀ d (L + 1)} (h : truncHom B₀ d L g = 1)
    (hdeg : ∀ n, expDeg n = L + 1 → (logMap g).coeff n = 0) :
    g = 1 := by
  rw [eq_degElem_of_truncHom_eq_one hB₀ hU h]
  have h0 : degLie L (logMap g).coeff = 0 := by
    ext n
    by_cases heq : expDeg n = L + 1
    · simp [heq, hdeg n heq]
    · simp [heq]
  rw [degElem, h0, expMap_zero]

/-- Degree-0 scattering group is trivial (`G^{\le 0} = {1}`). -/
theorem eq_one_of_deg_zero {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (g : ScatteringGroup B₀ d 0) : g = 1 := by
  ext n m
  by_cases hn : n = 0
  · subst hn; simp [g.map_zero m]
  · have hpos : 0 < expDeg n := expDeg_pos_iff.mpr hn
    simp [hn, g.op.zero_of_gt n m hpos]

/-! ### 5. Nontriviality Witnesses -/

/-- `ScatteringLie I L` is nontrivial whenever `I` is nonempty and `1 ≤ L`. -/
theorem ScatteringLie.nontrivial_of_nonempty {I : Type*} [Fintype I] [Nonempty I] {L : ℕ}
    (hL : 1 ≤ L) : Nontrivial (ScatteringLie I L) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let e : I → ℕ := Pi.single i₀ 1
  have hdeg : expDeg e = 1 := expDeg_single i₀ 1
  let X : ScatteringLie I L :=
    ⟨fun n ↦ if n = e then 1 else 0,
      by
        have hne : (0 : I → ℕ) ≠ e := by
          intro h0
          have h1 := congrArg expDeg h0
          simp [hdeg] at h1
        simp [hne],
      fun n hgt ↦ by
        have hne : n ≠ e := by
          intro heq
          subst heq
          omega
        simp [hne]⟩
  refine ⟨⟨X, 0, fun hX ↦ ?_⟩⟩
  have h1 := congrArg (fun Y : ScatteringLie I L ↦ Y.coeff e) hX
  simp [X] at h1

/-- Non-vacuity witness: whenever `I` is nonempty and `1 ≤ L`, there exists a nonzero element of
`ScatteringLie I L`. -/
theorem exists_ne_zero_scatteringLie {I : Type*} [Fintype I] [Nonempty I] {L : ℕ}
    (hL : 1 ≤ L) : ∃ X : ScatteringLie I L, X ≠ 0 := by
  have := ScatteringLie.nontrivial_of_nonempty (I := I) hL
  exact exists_ne 0

/-- `ScatteringGroup B₀ d L` is nontrivial whenever `(B₀, d)` is unimodular skew-symmetrizable,
`I` is nonempty, and `1 ≤ L`. -/
theorem ScatteringGroup.nontrivial_of_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (hL : 1 ≤ L) :
    Nontrivial (ScatteringGroup B₀ d L) := by
  obtain ⟨X, hX⟩ := exists_ne_zero_scatteringLie (I := I) hL
  refine ⟨⟨expMap hB₀ hU X, 1, fun h1 ↦ hX ?_⟩⟩
  have hlog := congrArg logMap h1
  rwa [logMap_expMap hB₀ hU, logMap_one hB₀ hU] at hlog

/-- Non-vacuity witness: whenever `(B₀, d)` is unimodular skew-symmetrizable, `I` is nonempty,
and `1 ≤ L`, there exists a non-identity element of `ScatteringGroup B₀ d L`. -/
theorem exists_ne_one_scatteringGroup {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (hL : 1 ≤ L) :
    ∃ g : ScatteringGroup B₀ d L, g ≠ 1 := by
  have := ScatteringGroup.nontrivial_of_nonempty hB₀ hU hL
  exact exists_ne 1

end ScatteringGroupSection

end TauCeti
