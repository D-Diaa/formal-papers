module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Discrete `p`-Adic Decoupling Constants

This module sets up the discrete `p`-adic decoupling framework on the finite abelian group
`G_{k, N} = Fin k → ZMod (p ^ (k * N))`, used to prove the Bourgain–Demeter–Guth Vinogradov
mean value theorem via the bilinear decoupling and nested congruencing iteration.

## Main declarations

- `MeasureTheory.zmodChar`, `MeasureTheory.sum_zmodChar_mul`: additive character
  `x ↦ exp(2πi x.val / Q)` on `ZMod Q` and its orthogonality relation.
- `MeasureTheory.avgLpNorm`, `MeasureTheory.avg_minkowski_le`, `MeasureTheory.avg_holder_le`:
  normalized finite-sum `L^r` averages and finite Minkowski and Hölder inequalities.
- `MeasureTheory.padicExt`, `MeasureTheory.padicRestrict`,
  `MeasureTheory.padicRestrict_partition`, `MeasureTheory.padicRestrict_subdivide`: discrete
  `p`-adic moment-curve extension operator and residue-class restrictions modulo `p ^ a`.
- `MeasureTheory.padicClassL2Norm`, `MeasureTheory.padicFullL2Norm`,
  `MeasureTheory.padicClassL2Norm_partition`, `MeasureTheory.padicFullL2Norm_restrict_eq`:
  class and full `l^2 L^{k(k+1)}` packet norms and their partition identities.
- `MeasureTheory.padicDecouplingConst`, `MeasureTheory.avgLpNorm_padicExt_le`,
  `MeasureTheory.one_le_padicDecouplingConst`, `MeasureTheory.padicDecouplingConst_le_pow_half`,
  `MeasureTheory.padicDecouplingConst_deg_one`: discrete `p`-adic decoupling constant `D_k(p, N)`,
  attainment, elementary bounds, and the degree-1 Plancherel bound.
- `MeasureTheory.padicBilinearConst`, `MeasureTheory.padicBilinear_le_padicBilinearConst`,
  `MeasureTheory.one_le_padicBilinearConst`: bilinear decoupling constant `B_r(p, k, N; a, b)`
  with exponents `(r(r+1), k(k+1) - r(r+1))` on `p`-separated residue classes, its attainment,
  and its unit lower bound.
-/

public section

namespace MeasureTheory

/-! ### Section 1: Additive Characters on `ZMod Q` -/

/-- The standard additive character `x ↦ exp(2πi · x.val / Q)` on `ZMod Q`. -/
@[expose]
noncomputable def zmodChar (Q : ℕ) (x : ZMod Q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (Q : ℂ)))

/-- The additive character `zmodChar Q` evaluates to `1` at `0`. -/
@[simp]
theorem zmodChar_zero (Q : ℕ) : zmodChar Q 0 = 1 := by
  simp [zmodChar]

/-- The additive character `zmodChar Q` has unit complex modulus everywhere. -/
@[simp]
theorem norm_zmodChar (Q : ℕ) (x : ZMod Q) : ‖zmodChar Q x‖ = 1 := by
  rw [zmodChar]
  have hre : (2 * Real.pi * Complex.I * ((x.val : ℂ) / (Q : ℂ))).re = 0 := by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- For a nonzero modulus `Q`, `zmodChar Q` evaluated at a natural cast `n` equals
`exp(2πi · n / Q)`. -/
theorem zmodChar_natCast (Q : ℕ) [NeZero Q] (n : ℕ) :
    zmodChar Q (n : ZMod Q) = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) / (Q : ℂ))) := by
  rw [zmodChar, ZMod.val_natCast]
  have hQ : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hdiv : ((n : ℕ) : ℂ) = ((n % Q : ℕ) : ℂ) + (Q : ℂ) * ((n / Q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n Q).symm
  have harg :
      2 * Real.pi * Complex.I * (((n : ℕ) : ℂ) / (Q : ℂ)) =
        2 * Real.pi * Complex.I * (((n % Q : ℕ) : ℂ) / (Q : ℂ)) +
          ((n / Q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv, add_div, mul_div_cancel_left₀ _ hQ]
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Homomorphism property of `zmodChar Q` on addition for nonzero modulus `Q`. -/
theorem zmodChar_add (Q : ℕ) [NeZero Q] (x y : ZMod Q) :
    zmodChar Q (x + y) = zmodChar Q x * zmodChar Q y := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod Q) := by
    simp
  rw [hxy, zmodChar_natCast, zmodChar, zmodChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `zmodChar Q` maps finite sums in `ZMod Q` to finite products in `ℂ` for nonzero `Q`. -/
theorem zmodChar_sum {ι : Type*} (Q : ℕ) [NeZero Q] (s : Finset ι) (f : ι → ZMod Q) :
    zmodChar Q (∑ i ∈ s, f i) = ∏ i ∈ s, zmodChar Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, zmodChar_add, ih, Finset.prod_insert ha]

/-- Negating the argument of `zmodChar Q` conjugates the value for nonzero modulus `Q`. -/
theorem zmodChar_neg (Q : ℕ) [NeZero Q] (x : ZMod Q) :
    zmodChar Q (-x) = starRingEnd ℂ (zmodChar Q x) := by
  have h1 : zmodChar Q x * zmodChar Q (-x) = 1 := by
    rw [← zmodChar_add, add_neg_cancel, zmodChar_zero]
  have h2 : zmodChar Q x * starRingEnd ℂ (zmodChar Q x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zmodChar]
    simp
  have hne : zmodChar Q x ≠ 0 := by
    intro h0
    have := norm_zmodChar Q x
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- For nonzero `Q`, `zmodChar Q (x - y)` equals `zmodChar Q x` times the complex conjugate of
`zmodChar Q y`. -/
theorem zmodChar_sub (Q : ℕ) [NeZero Q] (x y : ZMod Q) :
    zmodChar Q (x - y) = zmodChar Q x * starRingEnd ℂ (zmodChar Q y) := by
  rw [sub_eq_add_neg, zmodChar_add, zmodChar_neg]

/-- For nonzero moduli `Q₁` and `Q₂`, scaling both the modulus and argument by `Q₁` leaves
`zmodChar` unchanged. -/
theorem zmodChar_mul_scale {Q₁ Q₂ : ℕ} [NeZero Q₁] [NeZero Q₂] (x : ℕ) :
    zmodChar (Q₁ * Q₂) ((Q₁ * x : ℕ) : ZMod (Q₁ * Q₂)) = zmodChar Q₂ (x : ZMod Q₂) := by
  rw [zmodChar_natCast, zmodChar_natCast]
  have hQ₁ : (Q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q₁)
  congr 1
  push_cast
  rw [mul_div_mul_left _ _ hQ₁]

/-- Orthogonality of `zmodChar Q`: `∑ x : ZMod Q, zmodChar Q (a * x)` equals `Q` if `a = 0`
and `0` otherwise. -/
theorem sum_zmodChar_mul (Q : ℕ) [NeZero Q] (a : ZMod Q) :
    ∑ x : ZMod Q, zmodChar Q (a * x) = if a = 0 then (Q : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, ZMod.card]
  · simp only [ha, ↓reduceIte]
    have h1 : zmodChar Q a ≠ 1 := by
      rw [zmodChar]
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨m, hm⟩ := heq
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((a.val : ℂ) / (Q : ℂ)) = (m : ℂ) := by
        apply mul_left_cancel₀ h2pi
        rw [hm]; ring
      have hdivR : (a.val : ℝ) / (Q : ℝ) = (m : ℝ) := by
        apply Complex.ofReal_injective
        push_cast
        exact hdiv
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
      have haval_lt : (a.val : ℝ) < (Q : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt a)
      have haval_pos : (0 : ℝ) < (a.val : ℝ) := by
        apply Nat.cast_pos.mpr
        exact Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by rw [← hdivR]; exact div_pos haval_pos hQpos
      have hm_lt : (m : ℝ) < 1 := by rw [← hdivR, div_lt_one hQpos]; exact haval_lt
      have hm1 : (1 : ℤ) ≤ m := by
        have : (0 : ℤ) < m := by exact_mod_cast hm_pos
        omega
      have hm0 : m < 1 := by exact_mod_cast hm_lt
      omega
    have hshift :
        zmodChar Q a * ∑ x : ZMod Q, zmodChar Q (a * x) =
          ∑ x : ZMod Q, zmodChar Q (a * x) := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod Q, zmodChar Q a * zmodChar Q (a * x)
            = ∑ x : ZMod Q, zmodChar Q (a * (x + 1)) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← zmodChar_add, mul_add, mul_one, add_comm]
        _ = ∑ x : ZMod Q, zmodChar Q (a * x) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod Q)) _ _ (fun _ ↦ rfl)
    have hsub : (zmodChar Q a - 1) * ∑ x : ZMod Q, zmodChar Q (a * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1)

/-! ### Section 2: Finite-Sum `L^p` Averages, Hölder, and Minkowski -/

/-- Normalized `L^r` average `( (1 / |ι|) ∑ x, ‖g x‖ ^ r ) ^ (1 / r)` on a finite type `ι`. -/
@[expose]
noncomputable def avgLpNorm {ι : Type*} [Fintype ι] (r : ℝ) (g : ι → ℂ) : ℝ :=
  ((∑ x : ι, ‖g x‖ ^ r) / (Fintype.card ι : ℝ)) ^ (1 / r)

/-- The normalized average `L^r` norm `avgLpNorm r g` is always nonnegative. -/
theorem avgLpNorm_nonneg {ι : Type*} [Fintype ι] (r : ℝ) (g : ι → ℂ) :
    0 ≤ avgLpNorm r g := by
  unfold avgLpNorm
  exact Real.rpow_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Nat.cast_nonneg _)) _

/-- Raising `avgLpNorm r g` to the positive real power `r` recovers the average of `‖g x‖ ^ r`. -/
theorem avgLpNorm_rpow {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) (g : ι → ℂ) :
    avgLpNorm r g ^ r = (∑ x : ι, ‖g x‖ ^ r) / (Fintype.card ι : ℝ) := by
  unfold avgLpNorm
  rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Nat.cast_nonneg _)), one_div_mul_cancel hr.ne', Real.rpow_one]

/-- Raising `avgLpNorm q g` to the positive natural power `q` recovers the average of
`‖g x‖ ^ q`. -/
theorem avgLpNorm_pow_nat {ι : Type*} [Fintype ι] {q : ℕ} (hq : 0 < q) (g : ι → ℂ) :
    avgLpNorm (q : ℝ) g ^ q = (∑ x : ι, ‖g x‖ ^ q) / (Fintype.card ι : ℝ) := by
  rw [← Real.rpow_natCast, avgLpNorm_rpow (Nat.cast_pos.mpr hq)]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Real.rpow_natCast _ _

/-- On a nonempty finite type, the normalized `L^r` average (`r > 0`) of a constant function `z`
equals `‖z‖`. -/
theorem avgLpNorm_const {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℝ} (hr : 0 < r) (z : ℂ) :
    avgLpNorm r (fun _ : ι ↦ z) = ‖z‖ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold avgLpNorm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Finite-sum Minkowski inequality for a family of nonnegative real functions. -/
theorem finset_minkowski_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) {p : ℝ} (hp : 1 ≤ p)
    (F : ι → κ → ℝ) (hF : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ F i j) :
    (∑ j ∈ t, (∑ i ∈ s, F i j) ^ p) ^ (1 / p) ≤
      ∑ i ∈ s, (∑ j ∈ t, F i j ^ p) ^ (1 / p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp0 : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0, Real.zero_rpow (inv_ne_zero hp0)]
  | insert a s ha ih =>
    have hFa : ∀ j ∈ t, 0 ≤ F a j := fun j hj ↦ hF a (Finset.mem_insert_self a s) j hj
    have hFs : ∀ j ∈ t, 0 ≤ ∑ i ∈ s, F i j := fun j hj ↦
      Finset.sum_nonneg fun i hi ↦ hF i (Finset.mem_insert_of_mem hi) j hj
    calc
      (∑ j ∈ t, (∑ i ∈ insert a s, F i j) ^ p) ^ (1 / p)
          = (∑ j ∈ t, (F a j + ∑ i ∈ s, F i j) ^ p) ^ (1 / p) := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_insert ha]
      _ ≤ (∑ j ∈ t, F a j ^ p) ^ (1 / p) + (∑ j ∈ t, (∑ i ∈ s, F i j) ^ p) ^ (1 / p) :=
            Real.Lp_add_le_of_nonneg t hp hFa hFs
      _ ≤ (∑ j ∈ t, F a j ^ p) ^ (1 / p) + ∑ i ∈ s, (∑ j ∈ t, F i j ^ p) ^ (1 / p) := by
            gcongr
            exact ih fun i hi j hj ↦ hF i (Finset.mem_insert_of_mem hi) j hj
      _ = ∑ i ∈ insert a s, (∑ j ∈ t, F i j ^ p) ^ (1 / p) :=
            (Finset.sum_insert (f := fun i ↦ (∑ j ∈ t, F i j ^ p) ^ (1 / p)) ha).symm

/-- Normalized-average Minkowski inequality on a finite type `κ`. -/
theorem avg_minkowski_le {ι κ : Type*} [Fintype κ] [Nonempty κ] (s : Finset ι) {p : ℝ}
    (hp : 1 ≤ p) (F : ι → κ → ℝ) (hF : ∀ i ∈ s, ∀ x : κ, 0 ≤ F i x) :
    ((∑ x : κ, (∑ i ∈ s, F i x) ^ p) / (Fintype.card κ : ℝ)) ^ (1 / p) ≤
      ∑ i ∈ s, ((∑ x : κ, F i x ^ p) / (Fintype.card κ : ℝ)) ^ (1 / p) := by
  have hcard : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc0 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) ^ (1 / p) := Real.rpow_nonneg hcard.le _
  have h1 := finset_minkowski_le s Finset.univ hp F (fun i hi x _ ↦ hF i hi x)
  calc
    ((∑ x : κ, (∑ i ∈ s, F i x) ^ p) / (Fintype.card κ : ℝ)) ^ (1 / p)
        = (∑ x : κ, (∑ i ∈ s, F i x) ^ p) ^ (1 / p) / (Fintype.card κ : ℝ) ^ (1 / p) :=
          Real.div_rpow (Finset.sum_nonneg fun x _ ↦
            Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ hF i hi x) _) hcard.le _
    _ ≤ (∑ i ∈ s, (∑ x : κ, F i x ^ p) ^ (1 / p)) / (Fintype.card κ : ℝ) ^ (1 / p) :=
          div_le_div_of_nonneg_right h1 hc0
    _ = ∑ i ∈ s, ((∑ x : κ, F i x ^ p) / (Fintype.card κ : ℝ)) ^ (1 / p) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Real.div_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hF i hi x) _) hcard.le]

/-- Power-mean / Jensen bound `(∑ i ∈ s, a i) ^ m ≤ s.card ^ (m - 1) * ∑ i ∈ s, a i ^ m`
for nonnegative reals and `1 ≤ m`. -/
theorem finset_sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) {m : ℕ} (hm : 1 ≤ m)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ m ≤ (s.card : ℝ) ^ (m - 1) * ∑ i ∈ s, a i ^ m := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  have hmr : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hq : (m : ℝ).HolderConjugate ((m : ℝ) / ((m : ℝ) - 1)) :=
    Real.holderConjugate_iff.mpr ⟨hmr, by
      have hmne : (m : ℝ) ≠ 0 := by linarith
      have hm1ne : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hmne, hm1ne]; ring⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg s hq ha (fun _ _ ↦ zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hhold
  have hpow := Real.rpow_le_rpow (Finset.sum_nonneg ha) hhold (by positivity : (0 : ℝ) ≤ (m : ℝ))
  rw [Real.rpow_natCast, Real.mul_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _),
    one_div_mul_cancel (by linarith : (m : ℝ) ≠ 0), Real.rpow_one,
    ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
  have hexp : 1 / ((m : ℝ) / ((m : ℝ) - 1)) * (m : ℝ) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    have hmne : (m : ℝ) ≠ 0 := by linarith
    field_simp [hmne]
  rw [hexp, Real.rpow_natCast, mul_comm] at hpow
  refine hpow.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Real.rpow_natCast _ _

/-- Superadditivity of integer powers `m ≥ 1` on nonnegative reals:
`∑ i ∈ s, a i ^ m ≤ (∑ i ∈ s, a i) ^ m`. -/
theorem finset_sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) {m : ℕ} (hm : 1 ≤ m)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ m ≤ (∑ i ∈ s, a i) ^ m := by
  have h1 : ∑ i ∈ s, a i ^ m ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) ^ (m - 1) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hle : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum ha hi
    have hai : 0 ≤ a i := ha i hi
    calc
      a i ^ m = a i * a i ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ m' => simp [pow_succ']
      _ ≤ a i * (∑ j ∈ s, a j) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hai hle _) hai
  rw [← Finset.sum_mul] at h1
  refine h1.trans_eq ?_
  cases m with
  | zero => omega
  | succ m' => simp [pow_succ']

/-- Normalized-average Hölder inequality on a finite type `ι` with exponents `1/θ` and `1/(1-θ)`. -/
theorem avg_holder_le {ι : Type*} [Fintype ι] [Nonempty ι] {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a b : ι → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    (∑ x : ι, a x ^ θ * b x ^ (1 - θ)) / (Fintype.card ι : ℝ) ≤
      ((∑ x : ι, a x) / (Fintype.card ι : ℝ)) ^ θ *
        ((∑ x : ι, b x) / (Fintype.card ι : ℝ)) ^ (1 - θ) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) :=
    Real.holderConjugate_iff.mpr ⟨one_lt_one_div hθ0 hθ1, by
      simp only [one_div, inv_inv]; ring⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj
    (fun x _ ↦ Real.rpow_nonneg (ha x) θ) (fun x _ ↦ Real.rpow_nonneg (hb x) (1 - θ))
  simp only [one_div, inv_inv] at hhold
  have hA : ∑ x : ι, (a x ^ θ) ^ θ⁻¹ = ∑ x : ι, a x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (ha x), mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  have hB : ∑ x : ι, (b x ^ (1 - θ)) ^ (1 - θ)⁻¹ = ∑ x : ι, b x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (hb x), mul_inv_cancel₀ (sub_pos.mpr hθ1).ne', Real.rpow_one]
  rw [hA, hB] at hhold
  rw [Real.div_rpow (Finset.sum_nonneg fun x _ ↦ ha x) hcard.le,
    Real.div_rpow (Finset.sum_nonneg fun x _ ↦ hb x) hcard.le,
    div_mul_div_comm, ← Real.rpow_add hcard, add_sub_cancel, Real.rpow_one]
  exact div_le_div_of_nonneg_right hhold hcard.le

/-! ### Section 3: Discrete `p`-Adic Extension Operator and Decoupling Constants -/

/-- Discrete `p`-adic moment-curve extension operator on `G_{k, N} = Fin k → ZMod (p ^ (k * N))`. -/
@[expose]
noncomputable def padicExt (p k N : ℕ) [NeZero p] (f : ZMod (p ^ (k * N)) → ℂ)
    (c : Fin k → ZMod (p ^ (k * N))) : ℂ :=
  ∑ n : ZMod (p ^ (k * N)),
    f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ ((j : ℕ) + 1))

/-- Restriction of `f : ZMod (p ^ (k * N)) → ℂ` to the residue class `n ≡ ξ (mod p ^ a)`. -/
@[expose]
def padicRestrict (p k N a : ℕ) (ξ : ZMod (p ^ a)) (f : ZMod (p ^ (k * N)) → ℂ)
    (n : ZMod (p ^ (k * N))) : ℂ :=
  if n.val % p ^ a = ξ.val % p ^ a then f n else 0

/-- The discrete `p`-adic extension operator `padicExt` sends the zero function to `0`. -/
@[simp]
theorem padicExt_zero (p k N : ℕ) [NeZero p] (c : Fin k → ZMod (p ^ (k * N))) :
    padicExt p k N 0 c = 0 := by
  simp [padicExt]

/-- Restricting the zero function to any residue class modulo `p ^ a` yields `0`. -/
@[simp]
theorem padicRestrict_zero (p k N a : ℕ) (ξ : ZMod (p ^ a)) :
    padicRestrict p k N a ξ 0 = 0 := by
  ext n; simp [padicRestrict]

/-- Additivity of `padicExt p k N` in the input function. -/
theorem padicExt_add (p k N : ℕ) [NeZero p] (f g : ZMod (p ^ (k * N)) → ℂ)
    (c : Fin k → ZMod (p ^ (k * N))) :
    padicExt p k N (f + g) c = padicExt p k N f c + padicExt p k N g c := by
  simp only [padicExt, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `padicExt p k N` commutes with finite pointwise sums of input functions. -/
theorem padicExt_sum {ι : Type*} (p k N : ℕ) [NeZero p] (s : Finset ι)
    (F : ι → ZMod (p ^ (k * N)) → ℂ) (c : Fin k → ZMod (p ^ (k * N))) :
    padicExt p k N (fun n ↦ ∑ i ∈ s, F i n) c = ∑ i ∈ s, padicExt p k N (F i) c := by
  simp only [padicExt, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Summing `padicRestrict p k N a ξ f` over all residue classes `ξ : ZMod (p ^ a)` recovers
`f`. -/
theorem padicRestrict_partition (p k N a : ℕ) [NeZero p]
    (f : ZMod (p ^ (k * N)) → ℂ) (n : ZMod (p ^ (k * N))) :
    ∑ ξ : ZMod (p ^ a), padicRestrict p k N a ξ f n = f n := by
  let ξ₀ : ZMod (p ^ a) := (n.val : ZMod (p ^ a))
  have hξ₀ : ξ₀.val = n.val % p ^ a := ZMod.val_natCast (n := p ^ a) n.val
  rw [Finset.sum_eq_single ξ₀]
  · have hmod : n.val % p ^ a = ξ₀.val % p ^ a := by rw [hξ₀, Nat.mod_mod]
    simp only [padicRestrict, hmod, ↓reduceIte]
  · intro ξ _ hne
    simp only [padicRestrict, ite_eq_right_iff]
    intro hmod
    exfalso; apply hne
    have hξ : ξ.val % p ^ a = ξ.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ)
    rw [hξ] at hmod
    exact ZMod.val_injective (p ^ a) (by omega)
  · intro h; exact absurd (Finset.mem_univ ξ₀) h

/-- For `a ≤ a'`, summing finer restrictions modulo `p ^ a'` over classes congruent to `ξ`
modulo `p ^ a` recovers the restriction to `ξ mod p ^ a`. -/
theorem padicRestrict_subdivide (p k N a a' : ℕ) [NeZero p] (haa' : a ≤ a')
    (ξ : ZMod (p ^ a)) (f : ZMod (p ^ (k * N)) → ℂ) (n : ZMod (p ^ (k * N))) :
    ∑ ξ' ∈ Finset.univ.filter (fun ξ' : ZMod (p ^ a') ↦ ξ'.val % p ^ a = ξ.val % p ^ a),
      padicRestrict p k N a' ξ' f n = padicRestrict p k N a ξ f n := by
  have hdiv : p ^ a ∣ p ^ a' := pow_dvd_pow p haa'
  by_cases hn : n.val % p ^ a = ξ.val % p ^ a
  · simp only [padicRestrict, hn, ↓reduceIte]
    let ξ₀' : ZMod (p ^ a') := (n.val : ZMod (p ^ a'))
    have hξ₀' : ξ₀'.val = n.val % p ^ a' := ZMod.val_natCast (n := p ^ a') n.val
    have hmem : ξ₀' ∈ Finset.univ.filter
        (fun ξ' : ZMod (p ^ a') ↦ ξ'.val % p ^ a = ξ.val % p ^ a) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hξ₀', Nat.mod_mod_of_dvd _ hdiv]
      exact hn
    rw [Finset.sum_eq_single ξ₀']
    · have hmod : n.val % p ^ a' = ξ₀'.val % p ^ a' := by rw [hξ₀', Nat.mod_mod]
      simp only [hmod, ↓reduceIte]
    · intro ξ' _ hne
      simp only [ite_eq_right_iff]
      intro hmod
      exfalso; apply hne
      have hξ' : ξ'.val % p ^ a' = ξ'.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ')
      rw [hξ'] at hmod
      exact ZMod.val_injective (p ^ a') (by omega)
    · intro h; exact absurd hmem h
  · simp only [padicRestrict, hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun ξ' hξ' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ'
    simp only [ite_eq_right_iff]
    intro hmod
    exfalso; apply hn
    have := congrArg (· % p ^ a) hmod
    simp only [Nat.mod_mod_of_dvd _ hdiv] at this
    exact this.trans hξ'

/-- The `l^2 L^{k(k+1)}` norm of the depth-`N` components of `f` restricted to `ξ mod p^a`. -/
@[expose]
noncomputable def padicClassL2Norm (p k N a : ℕ) [NeZero p] (ξ : ZMod (p ^ a))
    (f : ZMod (p ^ (k * N)) → ℂ) : ℝ :=
  (∑ u ∈ Finset.univ.filter (fun u : ZMod (p ^ N) ↦ u.val % p ^ a = ξ.val % p ^ a),
    avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N (padicRestrict p k N N u f)) ^ 2) ^
      ((1 : ℝ) / 2)

/-- The full `l^2 L^{k(k+1)}` norm over all `u : ZMod (p ^ N)`. -/
@[expose]
noncomputable def padicFullL2Norm (p k N : ℕ) [NeZero p] (f : ZMod (p ^ (k * N)) → ℂ) : ℝ :=
  (∑ u : ZMod (p ^ N),
    avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N (padicRestrict p k N N u f)) ^ 2) ^
      ((1 : ℝ) / 2)

/-- The class `l^2 L^{k(k+1)}` packet norm `padicClassL2Norm` is nonnegative. -/
theorem padicClassL2Norm_nonneg (p k N a : ℕ) [NeZero p] (ξ : ZMod (p ^ a))
    (f : ZMod (p ^ (k * N)) → ℂ) : 0 ≤ padicClassL2Norm p k N a ξ f := by
  unfold padicClassL2Norm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

/-- The full `l^2 L^{k(k+1)}` packet norm `padicFullL2Norm` is nonnegative. -/
theorem padicFullL2Norm_nonneg (p k N : ℕ) [NeZero p] (f : ZMod (p ^ (k * N)) → ℂ) :
    0 ≤ padicFullL2Norm p k N f := by
  unfold padicFullL2Norm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

/-- The class packet norm `padicClassL2Norm` is bounded above by `padicFullL2Norm`. -/
theorem padicClassL2Norm_le_full (p k N a : ℕ) [NeZero p] (ξ : ZMod (p ^ a))
    (f : ZMod (p ^ (k * N)) → ℂ) :
    padicClassL2Norm p k N a ξ f ≤ padicFullL2Norm p k N f := by
  unfold padicClassL2Norm padicFullL2Norm
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (by norm_num)

/-- For `a ≤ a'`, restricting to `u mod p ^ a'` after restricting to `ξ mod p ^ a` gives the
restriction to `u mod p ^ a'` if `u ≡ ξ (mod p ^ a)` and `0` otherwise. -/
theorem padicRestrict_idemp_finer (p k N a a' : ℕ) (haa' : a ≤ a')
    (ξ : ZMod (p ^ a)) (u : ZMod (p ^ a')) (f : ZMod (p ^ (k * N)) → ℂ) :
    padicRestrict p k N a' u (padicRestrict p k N a ξ f) =
      if u.val % p ^ a = ξ.val % p ^ a then padicRestrict p k N a' u f else 0 := by
  have hdiv : p ^ a ∣ p ^ a' := pow_dvd_pow p haa'
  ext n
  by_cases hu : u.val % p ^ a = ξ.val % p ^ a
  · simp only [hu, ↓reduceIte, padicRestrict]
    by_cases hn : n.val % p ^ a' = u.val % p ^ a'
    · have hn' : n.val % p ^ a = ξ.val % p ^ a := by
        have := congrArg (· % p ^ a) hn
        simp only [Nat.mod_mod_of_dvd _ hdiv] at this
        exact this.trans hu
      simp [hn, hn']
    · simp [hn]
  · simp only [hu, ↓reduceIte, Pi.zero_apply, padicRestrict]
    by_cases hn : n.val % p ^ a' = u.val % p ^ a'
    · have hn' : n.val % p ^ a ≠ ξ.val % p ^ a := by
        intro h
        apply hu
        have := congrArg (· % p ^ a) hn
        simp only [Nat.mod_mod_of_dvd _ hdiv] at this
        exact this.symm.trans h
      simp [hn, hn']
    · simp [hn]

/-- For `1 ≤ k` and `a ≤ N`, the full packet norm of `padicRestrict p k N a ξ f` equals the class
packet norm of `f` on `ξ mod p ^ a`. -/
theorem padicFullL2Norm_restrict_eq (p k N a : ℕ) [NeZero p] (hk : 1 ≤ k) (ha : a ≤ N)
    (ξ : ZMod (p ^ a)) (f : ZMod (p ^ (k * N)) → ℂ) :
    padicFullL2Norm p k N (padicRestrict p k N a ξ f) = padicClassL2Norm p k N a ξ f := by
  have hqpos : (0 : ℝ) < ((k * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hk (Nat.succ_pos k)
  unfold padicFullL2Norm padicClassL2Norm
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [padicRestrict_idemp_finer p k N a N ha ξ u f]
  split_ifs with h
  · rfl
  · have hzero : padicExt p k N 0 = fun _ ↦ 0 := funext (padicExt_zero p k N)
    rw [hzero, avgLpNorm_const hqpos, norm_zero, zero_pow (by decide)]

/-- The discrete `p`-adic decoupling constant `D_k(p, N)` in `L^{k(k+1)}`. -/
@[expose]
noncomputable def padicDecouplingConst (p k N : ℕ) [NeZero p] : ℝ :=
  sInf { C : ℝ | 0 ≤ C ∧ ∀ f : ZMod (p ^ (k * N)) → ℂ,
    avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N f) ≤ C * padicFullL2Norm p k N f }

/-- The discrete `p`-adic bilinear decoupling constant `B_r(p, k, N; a, b)` with exponents
`e_r = r(r+1)` and `q - e_r = k(k+1) - r(r+1)` on residue classes distinct modulo `p`. -/
@[expose]
noncomputable def padicBilinearConst (p k r N a b : ℕ) [NeZero p] : ℝ :=
  sInf { C : ℝ | 0 ≤ C ∧ ∀ (f : ZMod (p ^ (k * N)) → ℂ)
    (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b)),
    ξ.val % p ≠ η.val % p →
    ((∑ c : Fin k → ZMod (p ^ (k * N)),
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (r * (r + 1)) *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (k * (k + 1) - r * (r + 1))) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
        ((1 : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤
      C *
        padicClassL2Norm p k N a ξ f ^ (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
        padicClassL2Norm p k N b η f ^
          (((k * (k + 1) - r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) }

/-! ### Section 4: Basic Bounds, Achievement of `sInf`, and Degree-1 Base Case -/

private theorem padicExt_trivial_decoupling (p k N : ℕ) [NeZero p] (hk : 1 ≤ k)
    (f : ZMod (p ^ (k * N)) → ℂ) :
    avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N f) ≤
      (p : ℝ) ^ ((N : ℝ) / 2) * padicFullL2Norm p k N f := by
  set q : ℕ := k * (k + 1)
  have hqpos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
  have hsplit : ∀ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N f c‖ ≤
        ∑ u : ZMod (p ^ N), ‖padicExt p k N (padicRestrict p k N N u f) c‖ := by
    intro c
    have hfun : f = fun n ↦ ∑ u : ZMod (p ^ N), padicRestrict p k N N u f n := by
      ext n; exact (padicRestrict_partition p k N N f n).symm
    conv_lhs => rw [hfun, padicExt_sum]
    exact norm_sum_le _ _
  have h1 : avgLpNorm (q : ℝ) (padicExt p k N f) ≤
      ∑ u : ZMod (p ^ N), avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N N u f)) := by
    calc
      avgLpNorm (q : ℝ) (padicExt p k N f)
          ≤ ((∑ c : Fin k → ZMod (p ^ (k * N)),
              (∑ u : ZMod (p ^ N),
                ‖padicExt p k N (padicRestrict p k N N u f) c‖) ^ (q : ℝ)) /
              (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^ (1 / (q : ℝ)) := by
            unfold avgLpNorm
            exact Real.rpow_le_rpow
              (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (Nat.cast_nonneg _))
              (div_le_div_of_nonneg_right
                (Finset.sum_le_sum fun c _ ↦
                  Real.rpow_le_rpow (norm_nonneg _) (hsplit c) (by positivity))
                (Nat.cast_nonneg _))
              (by positivity)
      _ ≤ ∑ u : ZMod (p ^ N),
            avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N N u f)) :=
            avg_minkowski_le Finset.univ hq1 _ (fun _ _ _ ↦ norm_nonneg _)
  have hcs := finset_sum_pow_le_card_pow_mul_sum_pow Finset.univ (m := 2) (by decide)
    (fun u : ZMod (p ^ N) ↦ avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N N u f)))
    (fun _ _ ↦ avgLpNorm_nonneg _ _)
  simp only [Finset.card_univ, ZMod.card, show 2 - 1 = 1 from rfl, pow_one] at hcs
  have hcs_rpow := Real.rpow_le_rpow (sq_nonneg _) hcs (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ avgLpNorm_nonneg _ _),
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hcs_rpow
  have hcard : ((p ^ N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = (p : ℝ) ^ ((N : ℝ) / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1; ring
  rw [hcard] at hcs_rpow
  exact h1.trans hcs_rpow

/-- The discrete `p`-adic decoupling constant `padicDecouplingConst p k N` is nonnegative. -/
theorem padicDecouplingConst_nonneg (p k N : ℕ) [NeZero p] :
    0 ≤ padicDecouplingConst p k N :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Trivial Minkowski and Cauchy–Schwarz upper bound `D_k(p, N) ≤ p ^ (N / 2)` for `1 ≤ k`. -/
theorem padicDecouplingConst_le_pow_half (p k N : ℕ) [NeZero p] (hk : 1 ≤ k) :
    padicDecouplingConst p k N ≤ (p : ℝ) ^ ((N : ℝ) / 2) :=
  csInf_le ⟨0, fun _ hC ↦ hC.1⟩ ⟨Real.rpow_nonneg (Nat.cast_nonneg p) _,
    fun f ↦ padicExt_trivial_decoupling p k N hk f⟩

/-- Attainment of `padicDecouplingConst`: for `1 ≤ k`, every `f` satisfies the defining
`l^2 L^{k(k+1)}` decoupling inequality with constant `D_k(p, N)`. -/
theorem avgLpNorm_padicExt_le (p k N : ℕ) [NeZero p] (hk : 1 ≤ k)
    (f : ZMod (p ^ (k * N)) → ℂ) :
    avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N f) ≤
      padicDecouplingConst p k N * padicFullL2Norm p k N f := by
  have hne : { C : ℝ | 0 ≤ C ∧ ∀ g : ZMod (p ^ (k * N)) → ℂ,
      avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N g) ≤
        C * padicFullL2Norm p k N g }.Nonempty :=
    ⟨(p : ℝ) ^ ((N : ℝ) / 2), Real.rpow_nonneg (Nat.cast_nonneg p) _,
      fun g ↦ padicExt_trivial_decoupling p k N hk g⟩
  by_cases h0 : padicFullL2Norm p k N f = 0
  · have hC := padicExt_trivial_decoupling p k N hk f
    rw [h0, mul_zero] at hC
    rw [h0, mul_zero]; exact hC
  · have hpos : 0 < padicFullL2Norm p k N f :=
      lt_of_le_of_ne (padicFullL2Norm_nonneg p k N f) (Ne.symm h0)
    rw [← div_le_iff₀ hpos]
    exact le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).mpr (hC.2 f)

/-- Characterization of upper bounds on `padicDecouplingConst`: any nonnegative `C` valid for all
`f` bounds `D_k(p, N)` from above. -/
theorem padicDecouplingConst_le_of_forall (p k N : ℕ) [NeZero p] {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ f : ZMod (p ^ (k * N)) → ℂ,
      avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N f) ≤ C * padicFullL2Norm p k N f) :
    padicDecouplingConst p k N ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC0, hC⟩

/-- Lower bound `1 ≤ D_k(p, N)` for `1 ≤ k`, obtained by testing the indicator of `0`. -/
theorem one_le_padicDecouplingConst (p k N : ℕ) [NeZero p] (hk : 1 ≤ k) :
    1 ≤ padicDecouplingConst p k N := by
  let f : ZMod (p ^ (k * N)) → ℂ := fun n ↦ if n = 0 then 1 else 0
  have hqpos : (0 : ℝ) < ((k * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hk (Nat.succ_pos k)
  have hEf : ∀ c, padicExt p k N f c = 1 := by
    intro c
    simp [padicExt, f, zero_pow (Nat.succ_ne_zero _)]
  have hLHS : avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N f) = 1 := by
    have heq : padicExt p k N f = fun _ ↦ (1 : ℂ) := funext hEf
    rw [heq, avgLpNorm_const hqpos, norm_one]
  have hRHS : padicFullL2Norm p k N f = 1 := by
    unfold padicFullL2Norm
    rw [Finset.sum_eq_single (0 : ZMod (p ^ N))]
    · have hr0 : padicRestrict p k N N 0 f = f := by
        ext n; by_cases hn : n = 0 <;> simp [padicRestrict, f, hn]
      rw [hr0, hLHS]; norm_num
    · intro u _ hu
      have hru : padicRestrict p k N N u f = 0 := by
        ext n
        by_cases hn : n = 0
        · subst hn
          have hu0 : u.val % p ^ N ≠ 0 := by
            rw [Nat.mod_eq_of_lt (ZMod.val_lt u)]
            intro hv; exact hu ((ZMod.val_eq_zero u).mp hv)
          simp [padicRestrict, f, hu0.symm]
        · simp [padicRestrict, f, hn]
      rw [hru]
      have : padicExt p k N 0 = fun _ ↦ 0 := funext (padicExt_zero p k N)
      rw [this, avgLpNorm_const hqpos, norm_zero, zero_pow (by decide)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h := avgLpNorm_padicExt_le p k N hk f
  rw [hLHS, hRHS, mul_one] at h
  exact h

/-- Exact Plancherel identity at degree `k = 1`: `D_1(p, N) ≤ 1`. -/
theorem padicDecouplingConst_deg_one (p N : ℕ) [NeZero p] :
    padicDecouplingConst p 1 N ≤ 1 := by
  apply padicDecouplingConst_le_of_forall p 1 N zero_le_one
  intro f
  rw [one_mul (padicFullL2Norm p 1 N f)]
  have h1N : 1 * N = N := one_mul N
  have hsq : avgLpNorm ((1 * (1 + 1) : ℕ) : ℝ) (padicExt p 1 N f) ^ 2 =
      padicFullL2Norm p 1 N f ^ 2 := by
    rw [avgLpNorm_pow_nat (by decide)]
    have hfull : padicFullL2Norm p 1 N f ^ 2 =
        ∑ u : ZMod (p ^ N),
          avgLpNorm ((1 * (1 + 1) : ℕ) : ℝ) (padicExt p 1 N (padicRestrict p 1 N N u f)) ^ 2 := by
      unfold padicFullL2Norm
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [hfull]
    have hterm : ∀ u : ZMod (p ^ N),
        avgLpNorm ((1 * (1 + 1) : ℕ) : ℝ) (padicExt p 1 N (padicRestrict p 1 N N u f)) ^ 2 =
          ‖f (u.val : ZMod (p ^ (1 * N)))‖ ^ 2 := by
      intro u
      have hu_eq : ∀ c : Fin 1 → ZMod (p ^ (1 * N)),
          ‖padicExt p 1 N (padicRestrict p 1 N N u f) c‖ = ‖f (u.val : ZMod (p ^ (1 * N)))‖ := by
        intro c
        have hsum : padicExt p 1 N (padicRestrict p 1 N N u f) c =
            f (u.val : ZMod (p ^ (1 * N))) *
              zmodChar (p ^ (1 * N)) (c 0 * (u.val : ZMod (p ^ (1 * N)))) := by
          unfold padicExt
          rw [Finset.sum_eq_single (u.val : ZMod (p ^ (1 * N)))]
          · have hval : ((u.val : ZMod (p ^ (1 * N))).val) = u.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
              simpa [h1N] using ZMod.val_lt u
            simp only [padicRestrict, hval, ↓reduceIte]
            simp
          · intro n _ hne
            simp only [padicRestrict, ite_mul, zero_mul, ite_eq_right_iff]
            intro hmod
            exfalso; apply hne
            have hlt1 : n.val < p ^ N := by simpa [h1N] using ZMod.val_lt n
            have hlt2 : u.val < p ^ N := ZMod.val_lt u
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
            apply ZMod.val_injective (p ^ (1 * N))
            rw [hmod, ZMod.val_natCast, Nat.mod_eq_of_lt]
            simpa [h1N] using hlt2
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, norm_mul, norm_zmodChar, mul_one]
      rw [avgLpNorm_pow_nat (by decide)]
      simp only [hu_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (Fin 1 → ZMod (p ^ (1 * N))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact mul_div_cancel_left₀ _ hcard
    simp_rw [hterm]
    -- Parseval on ZMod (p ^ (1 * N))
    have hparseval :
        (∑ c : Fin 1 → ZMod (p ^ (1 * N)), (‖padicExt p 1 N f c‖ ^ 2 : ℂ)) =
          (p ^ (1 * N) : ℂ) * ∑ n : ZMod (p ^ (1 * N)), (‖f n‖ ^ 2 : ℂ) := by
      have hexp : ∀ c : Fin 1 → ZMod (p ^ (1 * N)),
          (‖padicExt p 1 N f c‖ ^ 2 : ℂ) =
            ∑ n : ZMod (p ^ (1 * N)), ∑ m : ZMod (p ^ (1 * N)),
              f n * starRingEnd ℂ (f m) * zmodChar (p ^ (1 * N)) ((n - m) * c 0) := by
        intro c
        rw [← Complex.mul_conj', padicExt, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, map_mul,
          ← zmodChar_neg]
        calc
          f n * zmodChar (p ^ (1 * N)) (c 0 * n) *
              (starRingEnd ℂ (f m) * zmodChar (p ^ (1 * N)) (-(c 0 * m)))
              = f n * starRingEnd ℂ (f m) *
                  (zmodChar (p ^ (1 * N)) (c 0 * n) * zmodChar (p ^ (1 * N)) (-(c 0 * m))) := by
                ring
          _ = f n * starRingEnd ℂ (f m) * zmodChar (p ^ (1 * N)) (c 0 * n + -(c 0 * m)) := by
                rw [← zmodChar_add]
          _ = f n * starRingEnd ℂ (f m) * zmodChar (p ^ (1 * N)) ((n - m) * c 0) := by
                congr 2; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc
        ∑ n : ZMod (p ^ (1 * N)), ∑ c : Fin 1 → ZMod (p ^ (1 * N)),
            ∑ m : ZMod (p ^ (1 * N)),
              f n * starRingEnd ℂ (f m) * zmodChar (p ^ (1 * N)) ((n - m) * c 0)
            = ∑ n : ZMod (p ^ (1 * N)), ∑ m : ZMod (p ^ (1 * N)),
                f n * starRingEnd ℂ (f m) *
                  ∑ c : Fin 1 → ZMod (p ^ (1 * N)), zmodChar (p ^ (1 * N)) ((n - m) * c 0) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [← Finset.mul_sum]
        _ = ∑ n : ZMod (p ^ (1 * N)), ∑ m : ZMod (p ^ (1 * N)),
              f n * starRingEnd ℂ (f m) *
                (if n - m = 0 then ((p ^ (1 * N) : ℕ) : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
              congr 1
              have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod (p ^ (1 * N))))
                (fun c : Fin 1 → ZMod (p ^ (1 * N)) ↦ zmodChar (p ^ (1 * N)) ((n - m) * c 0))
                (fun x : ZMod (p ^ (1 * N)) ↦ zmodChar (p ^ (1 * N)) ((n - m) * x))
                (fun _ ↦ rfl)
              rw [heq, sum_zmodChar_mul]
        _ = (p ^ (1 * N) : ℂ) * ∑ n : ZMod (p ^ (1 * N)), (‖f n‖ ^ 2 : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.sum_eq_single n]
              · simp [Complex.mul_conj', mul_comm]
              · intro m _ hmn
                have : n - m ≠ 0 := sub_ne_zero.mpr hmn.symm
                simp [this]
              · intro h; exact absurd (Finset.mem_univ n) h
    have hparsevalR :
        ∑ c : Fin 1 → ZMod (p ^ (1 * N)), ‖padicExt p 1 N f c‖ ^ 2 =
          (p ^ (1 * N) : ℝ) * ∑ n : ZMod (p ^ (1 * N)), ‖f n‖ ^ 2 := by
      exact Complex.ofReal_injective (by simpa using hparseval)
    rw [hparsevalR]
    have hcard : (Fintype.card (Fin 1 → ZMod (p ^ (1 * N))) : ℝ) = (p ^ (1 * N) : ℝ) := by
      simp [ZMod.card]
    have hpne : (p ^ (1 * N) : ℝ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))
    rw [hcard, mul_div_cancel_left₀ _ hpne]
    let e : ZMod (p ^ (1 * N)) ≃ ZMod (p ^ N) :=
      { toFun := fun n ↦ (n.val : ZMod (p ^ N))
        invFun := fun u ↦ (u.val : ZMod (p ^ (1 * N)))
        left_inv := fun n ↦ by
          apply ZMod.val_injective (p ^ (1 * N))
          have hlt : n.val < p ^ N := by simpa [h1N] using ZMod.val_lt n
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (ZMod.val_lt n)]
        right_inv := fun u ↦ by
          apply ZMod.val_injective (p ^ N)
          have hlt : u.val < p ^ (1 * N) := by simpa [h1N] using ZMod.val_lt u
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (ZMod.val_lt u)] }
    refine Fintype.sum_equiv e _ _ fun n ↦ ?_
    exact congrArg (fun x ↦ ‖f x‖ ^ 2) (e.left_inv n).symm
  nlinarith [avgLpNorm_nonneg ((1 * (1 + 1) : ℕ) : ℝ) (padicExt p 1 N f),
    padicFullL2Norm_nonneg p 1 N f]

private theorem padicBilinear_trivial_bound (p k r N a b : ℕ) [NeZero p]
    (hr1 : 1 ≤ r) (hrk : r < k) (ha : a ≤ N) (hb : b ≤ N)
    (f : ZMod (p ^ (k * N)) → ℂ) (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b)) :
    ((∑ c : Fin k → ZMod (p ^ (k * N)),
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (r * (r + 1)) *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (k * (k + 1) - r * (r + 1))) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
        ((1 : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤
      padicDecouplingConst p k N *
        padicClassL2Norm p k N a ξ f ^ (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
        padicClassL2Norm p k N b η f ^
          (((k * (k + 1) - r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) := by
  set q : ℕ := k * (k + 1)
  set er : ℕ := r * (r + 1)
  have hk : 1 ≤ k := by omega
  have hqpos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have her_pos : 0 < er := Nat.mul_pos hr1 (Nat.succ_pos r)
  have her_lt : er < q := by
    have : r + 1 ≤ k + 1 := Nat.add_le_add_right (Nat.le_of_lt hrk) 1
    exact Nat.mul_lt_mul_of_lt_of_le hrk this (Nat.succ_pos k)
  set θ : ℝ := (er : ℝ) / (q : ℝ)
  have hθ0 : 0 < θ := div_pos (Nat.cast_pos.mpr her_pos) (Nat.cast_pos.mpr hqpos)
  have hθ1 : θ < 1 := (div_lt_one (Nat.cast_pos.mpr hqpos)).mpr (Nat.cast_lt.mpr her_lt)
  have h1θ : 1 - θ = ((q - er : ℕ) : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub her_lt.le, sub_div, div_self (Nat.cast_ne_zero.mpr hqpos.ne')]
  have hterm : ∀ c : Fin k → ZMod (p ^ (k * N)),
      ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ er *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (q - er) =
      (‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ q) ^ θ *
        (‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ q) ^ (1 - θ) := by
    intro c
    rw [← Real.rpow_natCast _ q, ← Real.rpow_natCast _ q,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      h1θ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hqpos.ne'),
      Real.rpow_natCast, Real.rpow_natCast]
  simp_rw [hterm]
  have hhold := avg_holder_le hθ0 hθ1
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ q)
    (fun c ↦ ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ q)
    (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)
        (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)) (Nat.cast_nonneg _))
    hhold (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  have havgA0 : 0 ≤ (∑ x, ‖padicExt p k N (padicRestrict p k N a ξ f) x‖ ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  have havgB0 : 0 ≤ (∑ x, ‖padicExt p k N (padicRestrict p k N b η f) x‖ ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  rw [Real.mul_rpow (Real.rpow_nonneg havgA0 _) (Real.rpow_nonneg havgB0 _),
    ← Real.rpow_mul havgA0, ← Real.rpow_mul havgB0,
    mul_comm θ, mul_comm (1 - θ),
    Real.rpow_mul havgA0, Real.rpow_mul havgB0] at hpow
  have hA : ((∑ c, ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^ (1 / (q : ℝ)) =
      avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) := by
    unfold avgLpNorm; congr 2; refine Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  have hB : ((∑ c, ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ q) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^ (1 / (q : ℝ)) =
      avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N b η f)) := by
    unfold avgLpNorm; congr 2; refine Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  rw [hA, hB] at hpow
  have hDa := avgLpNorm_padicExt_le p k N hk (padicRestrict p k N a ξ f)
  have hDb := avgLpNorm_padicExt_le p k N hk (padicRestrict p k N b η f)
  rw [padicFullL2Norm_restrict_eq p k N a hk ha ξ f] at hDa
  rw [padicFullL2Norm_restrict_eq p k N b hk hb η f] at hDb
  have h2 : avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N a ξ f)) ^ θ *
      avgLpNorm (q : ℝ) (padicExt p k N (padicRestrict p k N b η f)) ^ (1 - θ) ≤
      (padicDecouplingConst p k N * padicClassL2Norm p k N a ξ f) ^ θ *
      (padicDecouplingConst p k N * padicClassL2Norm p k N b η f) ^ (1 - θ) :=
    mul_le_mul
      (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hDa hθ0.le)
      (Real.rpow_le_rpow (avgLpNorm_nonneg _ _) hDb (sub_nonneg.mpr hθ1.le))
      (Real.rpow_nonneg (avgLpNorm_nonneg _ _) _)
      (Real.rpow_nonneg (mul_nonneg (padicDecouplingConst_nonneg _ _ _)
        (padicClassL2Norm_nonneg _ _ _ _ _ _)) _)
  rw [Real.mul_rpow (padicDecouplingConst_nonneg p k N) (padicClassL2Norm_nonneg _ _ _ _ _ _),
    Real.mul_rpow (padicDecouplingConst_nonneg p k N) (padicClassL2Norm_nonneg _ _ _ _ _ _)] at h2
  have hDpow : padicDecouplingConst p k N ^ θ * padicDecouplingConst p k N ^ (1 - θ) =
      padicDecouplingConst p k N := by
    have hDpos : 0 < padicDecouplingConst p k N :=
      lt_of_lt_of_le zero_lt_one (one_le_padicDecouplingConst p k N hk)
    rw [← Real.rpow_add hDpos, add_sub_cancel, Real.rpow_one]
  calc
    _ ≤ _ := hpow.trans h2
    _ = (padicDecouplingConst p k N ^ θ * padicDecouplingConst p k N ^ (1 - θ)) *
        padicClassL2Norm p k N a ξ f ^ θ *
        padicClassL2Norm p k N b η f ^ (1 - θ) := by ring
    _ = padicDecouplingConst p k N *
        padicClassL2Norm p k N a ξ f ^ θ *
        padicClassL2Norm p k N b η f ^ (1 - θ) := by rw [hDpow]
    _ = _ := by rw [h1θ]

/-- The bilinear decoupling constant `padicBilinearConst p k r N a b` is nonnegative. -/
theorem padicBilinearConst_nonneg (p k r N a b : ℕ) [NeZero p] :
    0 ≤ padicBilinearConst p k r N a b :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Characterization of upper bounds on `padicBilinearConst`: any nonnegative `C` satisfying the
bilinear decoupling inequality for all `f` and `p`-separated `(ξ, η)` bounds `B_r(p, k, N; a, b)`
from above. -/
theorem padicBilinearConst_le_of_forall (p k r N a b : ℕ) [NeZero p] {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (f : ZMod (p ^ (k * N)) → ℂ) (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b)),
      ξ.val % p ≠ η.val % p →
      ((∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (r * (r + 1)) *
          ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (k * (k + 1) - r * (r + 1))) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
          ((1 : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤
        C *
          padicClassL2Norm p k N a ξ f ^ (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
          padicClassL2Norm p k N b η f ^
            (((k * (k + 1) - r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ))) :
    padicBilinearConst p k r N a b ≤ C :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC0, hC⟩

/-- Attainment of `padicBilinearConst`: for `1 ≤ r < k` and `a, b ≤ N`, the bilinear decoupling
inequality holds with constant `B_r(p, k, N; a, b)` for all `f` and `p`-separated `(ξ, η)`. -/
theorem padicBilinear_le_padicBilinearConst (p k r N a b : ℕ) [NeZero p]
    (hr1 : 1 ≤ r) (hrk : r < k) (ha : a ≤ N) (hb : b ≤ N)
    (f : ZMod (p ^ (k * N)) → ℂ) (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b))
    (hsep : ξ.val % p ≠ η.val % p) :
    ((∑ c : Fin k → ZMod (p ^ (k * N)),
        ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ ^ (r * (r + 1)) *
        ‖padicExt p k N (padicRestrict p k N b η f) c‖ ^ (k * (k + 1) - r * (r + 1))) /
      (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
        ((1 : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤
      padicBilinearConst p k r N a b *
        padicClassL2Norm p k N a ξ f ^ (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
        padicClassL2Norm p k N b η f ^
          (((k * (k + 1) - r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) := by
  have hne : { C : ℝ | 0 ≤ C ∧ ∀ (g : ZMod (p ^ (k * N)) → ℂ)
      (ξ' : ZMod (p ^ a)) (η' : ZMod (p ^ b)),
      ξ'.val % p ≠ η'.val % p →
      ((∑ c : Fin k → ZMod (p ^ (k * N)),
          ‖padicExt p k N (padicRestrict p k N a ξ' g) c‖ ^ (r * (r + 1)) *
          ‖padicExt p k N (padicRestrict p k N b η' g) c‖ ^ (k * (k + 1) - r * (r + 1))) /
        (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ)) ^
          ((1 : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) ≤
        C *
          padicClassL2Norm p k N a ξ' g ^ (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
          padicClassL2Norm p k N b η' g ^
            (((k * (k + 1) - r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) }.Nonempty :=
    ⟨padicDecouplingConst p k N, padicDecouplingConst_nonneg p k N,
      fun g ξ' η' _ ↦ padicBilinear_trivial_bound p k r N a b hr1 hrk ha hb g ξ' η'⟩
  let R : ℝ := padicClassL2Norm p k N a ξ f ^ (((r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ)) *
    padicClassL2Norm p k N b η f ^
      (((k * (k + 1) - r * (r + 1) : ℕ) : ℝ) / ((k * (k + 1) : ℕ) : ℝ))
  have hR0 : 0 ≤ R := mul_nonneg (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
    (Real.rpow_nonneg (padicClassL2Norm_nonneg _ _ _ _ _ _) _)
  rw [mul_assoc]
  change _ ≤ padicBilinearConst p k r N a b * R
  by_cases h0 : R = 0
  · have htriv := padicBilinear_trivial_bound p k r N a b hr1 hrk ha hb f ξ η
    rw [mul_assoc] at htriv
    change _ ≤ padicDecouplingConst p k N * R at htriv
    rw [h0, mul_zero] at htriv ⊢; exact htriv
  · have hpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm h0)
    rw [← div_le_iff₀ hpos]
    exact le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).mpr (by
      have h := hC.2 f ξ η hsep
      rw [mul_assoc] at h
      exact h)

/-- Lower bound `1 ≤ B_r(p, k, N; a, b)` for `2 ≤ p`, `1 ≤ r < k`, and `1 ≤ a, b ≤ N`, obtained
by testing the indicator of `{0, 1}` on the separated classes `0` and `1`. -/
theorem one_le_padicBilinearConst (p k r N a b : ℕ) [NeZero p] (hp : 2 ≤ p)
    (hr1 : 1 ≤ r) (hrk : r < k) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : a ≤ N) (hb : b ≤ N) :
    1 ≤ padicBilinearConst p k r N a b := by
  have hk : 1 ≤ k := by omega
  have hqpos : (0 : ℝ) < ((k * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hk (Nat.succ_pos k)
  let ξ : ZMod (p ^ a) := 0
  let η : ZMod (p ^ b) := 1
  have h1lt_b : 1 < p ^ b := one_lt_pow₀ (by omega : 1 < p) (by omega)
  have h1lt_kN : 1 < p ^ (k * N) := one_lt_pow₀ (by omega : 1 < p) (by nlinarith)
  have h1lt_N : 1 < p ^ N := one_lt_pow₀ (by omega : 1 < p) (by omega)
  have hξv : ξ.val = 0 := ZMod.val_zero
  have hηv : η.val = 1 := by
    have : (1 : ZMod (p ^ b)) = ((1 : ℕ) : ZMod (p ^ b)) := Nat.cast_one.symm
    rw [show η = ((1 : ℕ) : ZMod (p ^ b)) from this, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt_b]
  have hsep : ξ.val % p ≠ η.val % p := by
    rw [hξv, hηv, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]; omega
  let f : ZMod (p ^ (k * N)) → ℂ := fun n ↦ if n = 0 ∨ n = 1 then 1 else 0
  have hval1 : (1 : ZMod (p ^ (k * N))).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt_kN]
  have h1lt_a : 1 < p ^ a := one_lt_pow₀ (by omega : 1 < p) (by omega)
  have hEξ : ∀ c, ‖padicExt p k N (padicRestrict p k N a ξ f) c‖ = 1 := by
    intro c
    have hsum : padicExt p k N (padicRestrict p k N a ξ f) c = 1 := by
      unfold padicExt
      rw [Finset.sum_eq_single (0 : ZMod (p ^ (k * N)))]
      · simp [padicRestrict, f, hξv, zero_pow (Nat.succ_ne_zero _)]
      · intro n _ hn0
        by_cases hn1 : n = 1
        · subst hn1
          have hne : (1 : ZMod (p ^ (k * N))).val % p ^ a ≠ ξ.val % p ^ a := by
            rw [hval1, hξv, Nat.zero_mod, Nat.mod_eq_of_lt h1lt_a]; omega
          simp [padicRestrict, hne]
        · simp [padicRestrict, f, hn0, hn1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, norm_one]
  have hEη : ∀ c, ‖padicExt p k N (padicRestrict p k N b η f) c‖ = 1 := by
    intro c
    have hsum : padicExt p k N (padicRestrict p k N b η f) c =
        zmodChar (p ^ (k * N)) (∑ j : Fin k, c j) := by
      unfold padicExt
      rw [Finset.sum_eq_single (1 : ZMod (p ^ (k * N)))]
      · simp [padicRestrict, f, hval1, hηv]
      · intro n _ hn1
        by_cases hn0 : n = 0
        · subst hn0
          have hne : 0 ≠ η.val % p ^ b := by
            rw [hηv, Nat.mod_eq_of_lt h1lt_b]; omega
          simp [padicRestrict, hne]
        · simp [padicRestrict, f, hn0, hn1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, norm_zmodChar]
  have hL2ξ : padicClassL2Norm p k N a ξ f = 1 := by
    unfold padicClassL2Norm
    rw [Finset.sum_eq_single (0 : ZMod (p ^ N))]
    · have hr : ∀ c, ‖padicExt p k N (padicRestrict p k N N 0 f) c‖ = 1 := by
        intro c
        have hs : padicExt p k N (padicRestrict p k N N 0 f) c = 1 := by
          unfold padicExt
          rw [Finset.sum_eq_single (0 : ZMod (p ^ (k * N)))]
          · simp [padicRestrict, f, zero_pow (Nat.succ_ne_zero _)]
          · intro n _ hn0
            by_cases hn1 : n = 1
            · subst hn1
              have hne : (1 : ZMod (p ^ (k * N))).val % p ^ N ≠ 0 := by
                rw [hval1, Nat.mod_eq_of_lt h1lt_N]; omega
              simp [padicRestrict, hne]
            · simp [padicRestrict, f, hn0, hn1]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs, norm_one]
      have hnorm : avgLpNorm ((k * (k + 1) : ℕ) : ℝ)
          (padicExt p k N (padicRestrict p k N N 0 f)) = 1 := by
        unfold avgLpNorm
        simp only [hr, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.one_rpow]
      rw [hnorm]; norm_num
    · intro u hu hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hξv, Nat.zero_mod] at hu
      have hru : padicRestrict p k N N u f = 0 := by
        ext n
        by_cases hn0 : n = 0
        · subst hn0
          have hu0 : u.val % p ^ N ≠ 0 := by
            rw [Nat.mod_eq_of_lt (ZMod.val_lt u)]
            intro hv; exact hne ((ZMod.val_eq_zero u).mp hv)
          simp [padicRestrict, f, hu0.symm]
        · by_cases hn1 : n = 1
          · subst hn1
            have hu1 : u.val % p ^ N ≠ 1 := by
              intro h1
              rw [Nat.mod_eq_of_lt (ZMod.val_lt u)] at h1
              rw [h1, Nat.mod_eq_of_lt h1lt_a] at hu; omega
            have : (1 : ZMod (p ^ (k * N))).val % p ^ N ≠ u.val % p ^ N := by
              rw [hval1, Nat.mod_eq_of_lt h1lt_N]; exact hu1.symm
            simp [padicRestrict, f, this]
          · simp [padicRestrict, f, hn0, hn1]
      rw [hru]
      have : padicExt p k N 0 = fun _ ↦ 0 := funext (padicExt_zero p k N)
      rw [this, avgLpNorm_const hqpos, norm_zero, zero_pow (by decide)]
    · intro h
      exfalso; apply h
      simp [hξv]
  have hL2η : padicClassL2Norm p k N b η f = 1 := by
    unfold padicClassL2Norm
    have h1valN : (1 : ZMod (p ^ N)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt_N]
    rw [Finset.sum_eq_single (1 : ZMod (p ^ N))]
    · have hr : ∀ c, ‖padicExt p k N (padicRestrict p k N N 1 f) c‖ = 1 := by
        intro c
        have hs : padicExt p k N (padicRestrict p k N N 1 f) c =
            zmodChar (p ^ (k * N)) (∑ j : Fin k, c j) := by
          unfold padicExt
          rw [Finset.sum_eq_single (1 : ZMod (p ^ (k * N)))]
          · simp [padicRestrict, f, hval1, h1valN]
          · intro n _ hn1
            by_cases hn0 : n = 0
            · subst hn0
              have hne : 0 ≠ (1 : ZMod (p ^ N)).val % p ^ N := by
                rw [h1valN, Nat.mod_eq_of_lt h1lt_N]; omega
              simp [padicRestrict, hne]
            · simp [padicRestrict, f, hn0, hn1]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs, norm_zmodChar]
      have hnorm : avgLpNorm ((k * (k + 1) : ℕ) : ℝ)
          (padicExt p k N (padicRestrict p k N N 1 f)) = 1 := by
        unfold avgLpNorm
        simp only [hr, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.one_rpow]
      rw [hnorm]; norm_num
    · intro u hu hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hηv] at hu
      have hru : padicRestrict p k N N u f = 0 := by
        ext n
        by_cases hn0 : n = 0
        · subst hn0
          have hu0 : u.val % p ^ N ≠ 0 := by
            intro h0
            rw [Nat.mod_eq_of_lt (ZMod.val_lt u)] at h0
            rw [h0, Nat.zero_mod, Nat.mod_eq_of_lt h1lt_b] at hu; omega
          simp [padicRestrict, f, hu0.symm]
        · by_cases hn1 : n = 1
          · subst hn1
            have hu1 : u.val % p ^ N ≠ 1 := by
              rw [Nat.mod_eq_of_lt (ZMod.val_lt u)]
              intro h1
              exact hne (ZMod.val_injective (p ^ N) (by rw [h1, h1valN]))
            have : (1 : ZMod (p ^ (k * N))).val % p ^ N ≠ u.val % p ^ N := by
              rw [hval1, Nat.mod_eq_of_lt h1lt_N]; exact hu1.symm
            simp [padicRestrict, f, this]
          · simp [padicRestrict, f, hn0, hn1]
      rw [hru]
      have : padicExt p k N 0 = fun _ ↦ 0 := funext (padicExt_zero p k N)
      rw [this, avgLpNorm_const hqpos, norm_zero, zero_pow (by decide)]
    · intro h
      exfalso; apply h
      simp [h1valN, hηv]
  have hmain := padicBilinear_le_padicBilinearConst p k r N a b hr1 hrk ha hb f ξ η hsep
  have hcard : (Fintype.card (Fin k → ZMod (p ^ (k * N))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hEξ, hEη, one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_self hcard, Real.one_rpow, hL2ξ, hL2η] at hmain
  linarith

/-! ### Section 5: Public API Lemmas and Class Partitions -/

/-- Definitional unfolding equation for `avgLpNorm`. -/
theorem avgLpNorm_eq {α : Type*} [Fintype α] (q : ℝ) (g : α → ℂ) :
    avgLpNorm q g = ((∑ x : α, ‖g x‖ ^ q) / (Fintype.card α : ℝ)) ^ (1 / q) :=
  rfl

/-- Two functions with equal pointwise norms have the same `avgLpNorm`. -/
theorem avgLpNorm_congr_norm {α : Type*} [Fintype α] (q : ℝ) {g h : α → ℂ}
    (hgh : ∀ x, ‖g x‖ = ‖h x‖) : avgLpNorm q g = avgLpNorm q h := by
  unfold avgLpNorm
  congr 2
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hgh x]

/-- Pointwise evaluation formula for `padicExt p k N f c`. -/
theorem padicExt_apply (p k N : ℕ) [NeZero p] (f : ZMod (p ^ (k * N)) → ℂ)
    (c : Fin k → ZMod (p ^ (k * N))) :
    padicExt p k N f c =
      ∑ n : ZMod (p ^ (k * N)),
        f n * zmodChar (p ^ (k * N)) (∑ j : Fin k, c j * n ^ (j.val + 1)) :=
  rfl

/-- Pointwise evaluation formula for `padicRestrict p k N a ξ f n`. -/
theorem padicRestrict_apply (p k N a : ℕ) (ξ : ZMod (p ^ a))
    (f : ZMod (p ^ (k * N)) → ℂ) (n : ZMod (p ^ (k * N))) :
    padicRestrict p k N a ξ f n =
      if n.val % p ^ a = ξ.val % p ^ a then f n else 0 :=
  rfl

/-- The square of `padicClassL2Norm p k N a ξ f` equals the sum of squared `L^{k(k+1)}` averages
over depth-`N` classes congruent to `ξ` modulo `p ^ a`. -/
theorem padicClassL2Norm_sq (p k N a : ℕ) [NeZero p] (ξ : ZMod (p ^ a))
    (f : ZMod (p ^ (k * N)) → ℂ) :
    padicClassL2Norm p k N a ξ f ^ 2 =
      ∑ u ∈ Finset.univ.filter (fun u : ZMod (p ^ N) ↦ u.val % p ^ a = ξ.val % p ^ a),
        avgLpNorm ((k * (k + 1) : ℕ) : ℝ)
          (padicExt p k N (padicRestrict p k N N u f)) ^ 2 := by
  unfold padicClassL2Norm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- The square of `padicFullL2Norm p k N f` equals the sum of squared `L^{k(k+1)}` averages over
all depth-`N` residue classes `u : ZMod (p ^ N)`. -/
theorem padicFullL2Norm_sq (p k N : ℕ) [NeZero p] (f : ZMod (p ^ (k * N)) → ℂ) :
    padicFullL2Norm p k N f ^ 2 =
      ∑ u : ZMod (p ^ N),
        avgLpNorm ((k * (k + 1) : ℕ) : ℝ)
          (padicExt p k N (padicRestrict p k N N u f)) ^ 2 := by
  unfold padicFullL2Norm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- For nonzero `p` and `a₀ ≤ a`, exactly `p ^ (a - a₀)` residue classes in `ZMod (p ^ a)` are
congruent to a fixed `ξ : ZMod (p ^ a₀)` modulo `p ^ a₀`. -/
theorem card_filter_zmod_mod (p a₀ a : ℕ) [NeZero p] (ha : a₀ ≤ a) (ξ : ZMod (p ^ a₀)) :
    (Finset.univ.filter (fun ξ' : ZMod (p ^ a) ↦ ξ'.val % p ^ a₀ = ξ.val % p ^ a₀)).card =
      p ^ (a - a₀) := by
  have hppos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpa0 : 0 < p ^ a₀ := pow_pos hppos a₀
  have hpow : p ^ a₀ * p ^ (a - a₀) = p ^ a := by rw [← pow_add, Nat.add_sub_cancel' ha]
  have hcard : p ^ (a - a₀) = (Finset.univ : Finset (ZMod (p ^ (a - a₀)))).card := by
    simp [ZMod.card]
  rw [hcard]
  symm
  refine Finset.card_bij (fun (v : ZMod (p ^ (a - a₀))) _ ↦
      ((ξ.val + p ^ a₀ * v.val : ℕ) : ZMod (p ^ a))) ?_ ?_ ?_
  · intro v _
    have hlt : ξ.val + p ^ a₀ * v.val < p ^ a := by
      have h1 : ξ.val < p ^ a₀ := ZMod.val_lt ξ
      have h2 : v.val + 1 ≤ p ^ (a - a₀) := ZMod.val_lt v
      calc ξ.val + p ^ a₀ * v.val
          < p ^ a₀ + p ^ a₀ * v.val := Nat.add_lt_add_right h1 _
        _ = p ^ a₀ * (v.val + 1) := by ring
        _ ≤ p ^ a₀ * p ^ (a - a₀) := Nat.mul_le_mul_left _ h2
        _ = p ^ a := hpow
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left]
  · intro v₁ _ v₂ _ heq
    have hlt1 : ξ.val + p ^ a₀ * v₁.val < p ^ a := by
      calc ξ.val + p ^ a₀ * v₁.val
          < p ^ a₀ + p ^ a₀ * v₁.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
        _ = p ^ a₀ * (v₁.val + 1) := by ring
        _ ≤ p ^ a₀ * p ^ (a - a₀) := Nat.mul_le_mul_left _ (ZMod.val_lt v₁)
        _ = p ^ a := hpow
    have hlt2 : ξ.val + p ^ a₀ * v₂.val < p ^ a := by
      calc ξ.val + p ^ a₀ * v₂.val
          < p ^ a₀ + p ^ a₀ * v₂.val := Nat.add_lt_add_right (ZMod.val_lt ξ) _
        _ = p ^ a₀ * (v₂.val + 1) := by ring
        _ ≤ p ^ a₀ * p ^ (a - a₀) := Nat.mul_le_mul_left _ (ZMod.val_lt v₂)
        _ = p ^ a := hpow
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hmul : p ^ a₀ * v₁.val = p ^ a₀ * v₂.val := Nat.add_left_cancel hv
    exact ZMod.val_injective (p ^ (a - a₀)) (Nat.eq_of_mul_eq_mul_left hpa0 hmul)
  · intro ξ' hξ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ'
    have hdiv_lt : ξ'.val / p ^ a₀ < p ^ (a - a₀) := by
      rw [Nat.div_lt_iff_lt_mul hpa0, mul_comm, hpow]
      exact ZMod.val_lt ξ'
    refine ⟨((ξ'.val / p ^ a₀ : ℕ) : ZMod (p ^ (a - a₀))), Finset.mem_univ _, ?_⟩
    apply ZMod.val_injective (p ^ a)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    have hξmod : ξ.val % p ^ a₀ = ξ.val := Nat.mod_eq_of_lt (ZMod.val_lt ξ)
    have hrecon : ξ.val + p ^ a₀ * (ξ'.val / p ^ a₀) = ξ'.val := by
      rw [← hξmod, ← hξ', add_comm]
      exact Nat.div_add_mod ξ'.val (p ^ a₀)
    rw [hrecon, Nat.mod_eq_of_lt (ZMod.val_lt ξ')]

/-- For `a₀ ≤ a`, the squared class packet norm on `ξ mod p ^ a₀` partitions as the sum of squared
class packet norms over all sub-classes `ξ' mod p ^ a` congruent to `ξ` modulo `p ^ a₀`. -/
theorem padicClassL2Norm_partition (p k N a₀ a : ℕ) [NeZero p] (ha₀a : a₀ ≤ a)
    (ξ : ZMod (p ^ a₀)) (f : ZMod (p ^ (k * N)) → ℂ) :
    ∑ ξ' ∈ Finset.univ.filter (fun ξ' : ZMod (p ^ a) ↦ ξ'.val % p ^ a₀ = ξ.val % p ^ a₀),
        padicClassL2Norm p k N a ξ' f ^ 2 =
      padicClassL2Norm p k N a₀ ξ f ^ 2 := by
  have hdiv : p ^ a₀ ∣ p ^ a := pow_dvd_pow p ha₀a
  simp_rw [padicClassL2Norm_sq]
  have hinner : ∀ ξ' : ZMod (p ^ a),
      ∑ u ∈ Finset.univ.filter (fun u : ZMod (p ^ N) ↦ u.val % p ^ a = ξ'.val % p ^ a),
        avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N (padicRestrict p k N N u f)) ^ 2 =
      ∑ u : ZMod (p ^ N),
        if u.val % p ^ a = ξ'.val % p ^ a then
          avgLpNorm ((k * (k + 1) : ℕ) : ℝ) (padicExt p k N (padicRestrict p k N N u f)) ^ 2
        else 0 := fun _ ↦ Finset.sum_filter _ _
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u.val % p ^ a₀ = ξ.val % p ^ a₀
  · simp only [hu, ↓reduceIte]
    let ξ₀ : ZMod (p ^ a) := (u.val : ZMod (p ^ a))
    have hξ₀_val : ξ₀.val = u.val % p ^ a := ZMod.val_natCast (n := p ^ a) u.val
    rw [Finset.sum_eq_single ξ₀]
    · have hmod : u.val % p ^ a = ξ₀.val % p ^ a := by rw [hξ₀_val, Nat.mod_mod]
      simp only [hmod, ↓reduceIte]
    · intro ξ' _ hne
      rw [ite_eq_right_iff]
      intro hmod
      exfalso; apply hne
      apply ZMod.val_injective (p ^ a)
      rw [hξ₀_val, ← Nat.mod_eq_of_lt (ZMod.val_lt ξ'), ← hmod]
    · intro hnot
      exfalso; apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hξ₀_val,
        Nat.mod_mod_of_dvd _ hdiv, hu]
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun ξ' hξ' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ'
    rw [ite_eq_right_iff]
    intro hmod
    exfalso; apply hu
    have := congrArg (· % p ^ a₀) hmod
    simp only [Nat.mod_mod_of_dvd _ hdiv] at this
    exact this.trans hξ'

end MeasureTheory
