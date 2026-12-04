module

public import PaperLib.Dynamics.Circle.PoincareSemiconjugacy
public import PaperLib.Dynamics.Hamiltonian.StandardMapTorus
public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Discrete Variational Action, Aubry Crossing, and Mather's Lipschitz Lemma

This module develops the discrete variational foundation for Aubry–Mather theory of exact
area-preserving monotone twist maps `F : ℝ × ℝ → ℝ × ℝ` with generating function
`twistGeneratingFunction F S : ℝ → ℝ → ℝ`. It establishes `2π`-periodicity laws, finite-segment
and `(p, q)`-periodic variational actions, the discrete Euler–Lagrange correspondence between
stationary configurations and bi-infinite orbits of `F`, descent of `F` to the cylinder
`UnitAddCircle × ℝ`, Aubry's crossing and swap inequalities, and Mather's `C¹` Lipschitz
momentum estimate for ordered stationary configurations. All results are proved using standard
Lean axioms.

## Main declarations

- `Dynamics.IsExactMonotoneTwistMap.fst_add_int_mul_two_pi`,
  `Dynamics.IsExactMonotoneTwistMap.snd_add_int_mul_two_pi`,
  `Dynamics.IsExactMonotoneTwistMap.potential_add_int_mul_two_pi`,
  `Dynamics.IsExactMonotoneTwistMap.twistFiberInv_add_int_mul_two_pi`,
  `Dynamics.IsExactMonotoneTwistMap.twistGeneratingFunction_add_int_mul_two_pi`,
  `Dynamics.IsExactMonotoneTwistMap.strictMono_twistFiberInv_snd`: integer-periodicity laws and
  fiberwise strict monotonicity.
- `Dynamics.twistSegmentAction`, `Dynamics.twistPeriodicLift`, `Dynamics.twistPeriodicAction`,
  `Dynamics.twistOrbitMomentum`: finite-segment discrete variational action, `(p, q)`-periodic
  lifts and action functional, and canonical orbit momenta.
- `Dynamics.IsTwistActionMinimizer`, `Dynamics.IsTwistStationaryConfig`,
  `Dynamics.IsTwistActionMinimizer.isTwistStationaryConfig`,
  `Dynamics.IsExactMonotoneTwistMap.isTwistStationaryConfig_iff_orbit`: action-minimizing and
  stationary configurations and their discrete Euler–Lagrange equivalence with `F`-orbits.
- `Dynamics.twistCylinderMap`, `Dynamics.IsExactMonotoneTwistMap.twistCylinderMap_coe`,
  `Dynamics.IsExactMonotoneTwistMap.continuous_twistCylinderMap`,
  `Dynamics.twistCylinderMap_chirikovStandardMap_eq_standardMapTorus`: continuous descent of an
  exact monotone twist map to `UnitAddCircle × ℝ` and compatibility with `standardMapTorus`.
- `Dynamics.IsExactMonotoneTwistMap.aubryCrossing_inequality`,
  `Dynamics.IsExactMonotoneTwistMap.aubrySwap_step_le`,
  `Dynamics.IsExactMonotoneTwistMap.aubrySwap_step_lt`,
  `Dynamics.IsExactMonotoneTwistMap.aubrySwap_action_le`,
  `Dynamics.IsExactMonotoneTwistMap.aubrySwap_action_lt`,
  `Dynamics.IsExactMonotoneTwistMap.deriv_snd_twistGeneratingFunction_antitone_fst`,
  `Dynamics.IsExactMonotoneTwistMap.abs_sub_twistOrbitMomentum_le_of_le`: Aubry's crossing
  inequality, swap monotonicity, mixed-partial antitonicity, and Mather's `C¹` Lipschitz graph
  lemma.
-/

public section

namespace Dynamics

open Filter Function Set Topology

noncomputable section

/-! ### Periodicity and Fundamental-Domain Helpers -/

private lemma add_int_mul_step {f : ℝ → ℝ} (s c : ℝ) (hstep : ∀ x : ℝ, f (x + s) = f x + c)
    (x : ℝ) (m : ℤ) : f (x + s * (m : ℝ)) = f x + c * (m : ℝ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := hstep (x + s * ((k : ℤ) : ℝ))
    rw [show x + s * (((k : ℤ) + 1 : ℤ) : ℝ) = x + s * ((k : ℤ) : ℝ) + s by push_cast; ring,
      this, ih]
    push_cast; ring
  | pred k ih =>
    have := hstep (x + s * ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [show x + s * ((-(k : ℤ) - 1 : ℤ) : ℝ) + s = x + s * ((-(k : ℤ) : ℤ) : ℝ) by
      push_cast; ring, ih] at this
    push_cast at this ⊢; linarith

private lemma int_periodic_add_mul {f : ℤ → ℝ} {q : ℕ} {c : ℝ}
    (hper : ∀ n : ℤ, f (n + (q : ℤ)) = f n + c) (n m : ℤ) :
    f (n + m * (q : ℤ)) = f n + c * (m : ℝ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show n + ((k : ℤ) + 1) * (q : ℤ) = (n + (k : ℤ) * (q : ℤ)) + (q : ℤ) by ring, hper, ih]
    push_cast; ring
  | pred k ih =>
    have := hper (n + (-(k : ℤ) - 1) * (q : ℤ))
    rw [show n + (-(k : ℤ) - 1) * (q : ℤ) + (q : ℤ) = n + (-(k : ℤ)) * (q : ℤ) by ring,
      ih] at this
    push_cast at this ⊢; linarith

private lemma exists_shift_mem_Icc_two_pi (a : ℝ) :
    ∃ m : ℤ, a + 2 * Real.pi * (m : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨-⌊a / (2 * Real.pi)⌋, ?_, ?_⟩ <;> simp only [Int.cast_neg]
  · have h := mul_le_mul_of_nonneg_left (Int.floor_le (a / (2 * Real.pi))) h2pi.le
    rw [mul_div_cancel₀ _ h2pi.ne'] at h; linarith
  · have h := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (a / (2 * Real.pi))).le h2pi.le
    rw [mul_div_cancel₀ _ h2pi.ne'] at h; linarith

/-- Equivariance of the first coordinate of an exact monotone twist map under `2π m` shifts. -/
theorem IsExactMonotoneTwistMap.fst_add_int_mul_two_pi
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) (m : ℤ) :
    (F (x + 2 * Real.pi * (m : ℝ), y)).1 = (F (x, y)).1 + 2 * Real.pi * (m : ℝ) :=
  add_int_mul_step (f := fun u ↦ (F (u, y)).1) (2 * Real.pi) (2 * Real.pi)
    (fun u ↦ h.fst_add_two_pi u y) x m

/-- Invariance of the second coordinate of an exact monotone twist map under `2π m` shifts. -/
theorem IsExactMonotoneTwistMap.snd_add_int_mul_two_pi
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) (m : ℤ) :
    (F (x + 2 * Real.pi * (m : ℝ), y)).2 = (F (x, y)).2 := by
  simpa using add_int_mul_step (f := fun u ↦ (F (u, y)).2) (2 * Real.pi) 0
    (fun u ↦ by simpa using h.snd_add_two_pi u y) x m

/-- Invariance of the exactness potential `S` under `2π m` shifts in the first coordinate. -/
theorem IsExactMonotoneTwistMap.potential_add_int_mul_two_pi
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) (m : ℤ) :
    S (x + 2 * Real.pi * (m : ℝ), y) = S (x, y) := by
  simpa using add_int_mul_step (f := fun u ↦ S (u, y)) (2 * Real.pi) 0
    (fun u ↦ by simpa using h.potential_add_two_pi u y) x m

/-- Diagonal `2π m`-periodicity of `twistFiberInv F`. -/
theorem IsExactMonotoneTwistMap.twistFiberInv_add_int_mul_two_pi
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x x' : ℝ) (m : ℤ) :
    twistFiberInv F (x + 2 * Real.pi * (m : ℝ)) (x' + 2 * Real.pi * (m : ℝ)) =
      twistFiberInv F x x' := by
  symm; rw [← h.fst_eq_iff_eq_twistFiberInv, h.fst_add_int_mul_two_pi, h.fst_twistFiberInv]

/-- Diagonal `2π m`-periodicity of `twistGeneratingFunction F S`. -/
theorem IsExactMonotoneTwistMap.twistGeneratingFunction_add_int_mul_two_pi
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x x' : ℝ) (m : ℤ) :
    twistGeneratingFunction F S (x + 2 * Real.pi * (m : ℝ)) (x' + 2 * Real.pi * (m : ℝ)) =
      twistGeneratingFunction F S x x' := by
  rw [twistGeneratingFunction_apply, h.twistFiberInv_add_int_mul_two_pi,
    h.potential_add_int_mul_two_pi, twistGeneratingFunction_apply]

/-- Strict monotonicity of `x' ↦ twistFiberInv F x x'` for every fixed `x : ℝ`. -/
theorem IsExactMonotoneTwistMap.strictMono_twistFiberInv_snd
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x : ℝ) :
    StrictMono (fun x' ↦ twistFiberInv F x x') := fun _ _ hab ↦ by
  by_contra hle; push Not at hle
  have h1 := (h.strictMono_fst x).monotone hle
  rw [h.fst_twistFiberInv, h.fst_twistFiberInv] at h1; linarith

/-! ### Discrete Variational Action, Periodic Lifts, and Euler–Lagrange Correspondence -/

/-- The finite-segment discrete variational action of `x : ℤ → ℝ` over `[a, b)`. -/
def twistSegmentAction (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x : ℤ → ℝ) (a b : ℤ) : ℝ :=
  ∑ k ∈ Finset.Ico a b, twistGeneratingFunction F S (x k) (x (k + 1))

/-- Definitional equality for `Dynamics.twistSegmentAction`. -/
theorem twistSegmentAction_def (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) :
    twistSegmentAction F S =
      fun x a b ↦ ∑ k ∈ Finset.Ico a b, twistGeneratingFunction F S (x k) (x (k + 1)) := by rfl

/-- Pointwise evaluation of `Dynamics.twistSegmentAction`. -/
@[simp, grind =]
theorem twistSegmentAction_apply (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x : ℤ → ℝ) (a b : ℤ) :
    twistSegmentAction F S x a b =
      ∑ k ∈ Finset.Ico a b, twistGeneratingFunction F S (x k) (x (k + 1)) := by rfl

/-- Additivity of `Dynamics.twistSegmentAction` across contiguous integer intervals. -/
theorem twistSegmentAction_add (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x : ℤ → ℝ)
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    twistSegmentAction F S x a b + twistSegmentAction F S x b c =
      twistSegmentAction F S x a c := by
  simp only [twistSegmentAction_apply]
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico hab hbc]

/-- Time-shift equivariance of `Dynamics.twistSegmentAction`. -/
theorem twistSegmentAction_shift (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x : ℤ → ℝ) (a b s : ℤ) :
    twistSegmentAction F S (fun n ↦ x (n + s)) a b =
      twistSegmentAction F S x (a + s) (b + s) := by
  simp only [twistSegmentAction_apply]
  refine Finset.sum_bij (fun k _ ↦ k + s) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - s, ?_, by omega⟩) (fun k _ ↦ by rw [add_right_comm])
  · simp only [Finset.mem_Ico] at hk ⊢; omega
  · simp only [Finset.mem_Ico] at hk ⊢; omega

/-- Invariance of `Dynamics.twistSegmentAction` under adding an integer multiple of `2π`. -/
theorem IsExactMonotoneTwistMap.twistSegmentAction_add_int_mul_two_pi
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x : ℤ → ℝ) (a b m : ℤ) :
    twistSegmentAction F S (fun n ↦ x n + 2 * Real.pi * (m : ℝ)) a b =
      twistSegmentAction F S x a b := by
  simp only [twistSegmentAction_apply]
  exact Finset.sum_congr rfl fun k _ ↦
    h.twistGeneratingFunction_add_int_mul_two_pi (x k) (x (k + 1)) m

/-- Invariance of `Dynamics.twistSegmentAction` under shifting a configuration by `2π`. -/
theorem IsExactMonotoneTwistMap.twistSegmentAction_add_two_pi
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x : ℤ → ℝ) (a b : ℤ) :
    twistSegmentAction F S (fun n ↦ x n + 2 * Real.pi) a b =
      twistSegmentAction F S x a b := by
  simpa using h.twistSegmentAction_add_int_mul_two_pi x a b 1

/-- The `(p, q)`-periodic lift `ℤ → ℝ` generated by `v : Fin q → ℝ` when `0 < q` (and `0` when
`q = 0`), satisfying `x (n + q) = x n + 2π p`. -/
def twistPeriodicLift (p : ℤ) (q : ℕ) (v : Fin q → ℝ) (n : ℤ) : ℝ :=
  if hq : 0 < q then
    v ⟨Int.toNat (n % (q : ℤ)),
        (Int.toNat_lt (Int.emod_nonneg n (Int.natCast_pos.mpr hq).ne')).mpr
          (Int.emod_lt_of_pos n (Int.natCast_pos.mpr hq))⟩ +
      2 * Real.pi * (p : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ)
  else 0

/-- Definitional equality for `Dynamics.twistPeriodicLift`. -/
theorem twistPeriodicLift_def (p : ℤ) (q : ℕ) (v : Fin q → ℝ) :
    twistPeriodicLift p q v = fun n : ℤ ↦
      if hq : 0 < q then
        v ⟨Int.toNat (n % (q : ℤ)),
            (Int.toNat_lt (Int.emod_nonneg n (Int.natCast_pos.mpr hq).ne')).mpr
              (Int.emod_lt_of_pos n (Int.natCast_pos.mpr hq))⟩ +
          2 * Real.pi * (p : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ)
      else 0 := by rfl

/-- Pointwise evaluation of `Dynamics.twistPeriodicLift` when `0 < q`. -/
theorem twistPeriodicLift_apply (p : ℤ) {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) (n : ℤ) :
    twistPeriodicLift p q v n =
      v ⟨Int.toNat (n % (q : ℤ)),
          (Int.toNat_lt (Int.emod_nonneg n (Int.natCast_pos.mpr hq).ne')).mpr
            (Int.emod_lt_of_pos n (Int.natCast_pos.mpr hq))⟩ +
        2 * Real.pi * (p : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ) := by
  simp [twistPeriodicLift, hq]

/-- Evaluation of `Dynamics.twistPeriodicLift` on fundamental indices `i : Fin q`. -/
@[simp, grind =]
theorem twistPeriodicLift_coe_fin (p : ℤ) {q : ℕ} (v : Fin q → ℝ) (i : Fin q) :
    twistPeriodicLift p q v (i : ℤ) = v i := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le i.1) i.2
  rw [twistPeriodicLift_apply p hq v (i : ℤ)]
  have hmod : ((i : ℤ) % (q : ℤ)) = (i : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)
  have hdiv : ((i : ℤ) / (q : ℤ)) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.2)
  have hfin : (⟨Int.toNat ((i : ℤ) % (q : ℤ)),
      (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_pos.mpr hq).ne')).mpr
        (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq))⟩ : Fin q) = i := by ext; simp [hmod]
  rw [hfin, hdiv]; simp

/-- Periodicity law `twistPeriodicLift p q v (n + q) = twistPeriodicLift p q v n + 2π p`. -/
theorem twistPeriodicLift_add_q (p : ℤ) {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) (n : ℤ) :
    twistPeriodicLift p q v (n + (q : ℤ)) = twistPeriodicLift p q v n + 2 * Real.pi * (p : ℝ) := by
  rw [twistPeriodicLift_apply p hq v (n + (q : ℤ)), twistPeriodicLift_apply p hq v n]
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmod : (n + (q : ℤ)) % (q : ℤ) = n % (q : ℤ) := Int.add_emod_right n (q : ℤ)
  have hdiv : (n + (q : ℤ)) / (q : ℤ) = n / (q : ℤ) + 1 := by
    simpa using Int.add_mul_ediv_right n 1 hq'
  have hfin : (⟨Int.toNat ((n + (q : ℤ)) % (q : ℤ)),
      (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_pos.mpr hq).ne')).mpr
        (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq))⟩ : Fin q) =
      ⟨Int.toNat (n % (q : ℤ)),
        (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_pos.mpr hq).ne')).mpr
          (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq))⟩ := by ext; simp [hmod]
  rw [hfin, hdiv]; push_cast; ring

/-- Adding a constant `c` to every coordinate of `v` shifts `twistPeriodicLift p q v` by `c`. -/
theorem twistPeriodicLift_add_const (p : ℤ) {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) (c : ℝ) (n : ℤ) :
    twistPeriodicLift p q (fun i ↦ v i + c) n = twistPeriodicLift p q v n + c := by
  rw [twistPeriodicLift_apply p hq, twistPeriodicLift_apply p hq]; ring

/-- Adding `2π` to every coordinate of `v` shifts `twistPeriodicLift p q v` by `2π`. -/
theorem twistPeriodicLift_add_two_pi (p : ℤ) {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) (n : ℤ) :
    twistPeriodicLift p q (fun i ↦ v i + 2 * Real.pi) n =
      twistPeriodicLift p q v n + 2 * Real.pi :=
  twistPeriodicLift_add_const p hq v (2 * Real.pi) n

/-- Reconstruction of any `(p, q)`-periodic configuration from its fundamental-domain values. -/
theorem twistPeriodicLift_eq_of_add_q {p : ℤ} {q : ℕ} (hq : 0 < q) {x : ℤ → ℝ}
    (hper : ∀ n : ℤ, x (n + (q : ℤ)) = x n + 2 * Real.pi * (p : ℝ)) (n : ℤ) :
    twistPeriodicLift p q (fun i : Fin q ↦ x (i : ℤ)) n = x n := by
  rw [twistPeriodicLift_apply p hq]
  have hqpos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hdivmod : n = n % (q : ℤ) + (n / (q : ℤ)) * (q : ℤ) := by
    have := Int.mul_ediv_add_emod n (q : ℤ); linarith
  have hcast : ((Int.toNat (n % (q : ℤ)) : ℕ) : ℤ) = n % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n hqpos.ne')
  conv_rhs => rw [hdivmod]
  rw [int_periodic_add_mul hper (n % (q : ℤ)) (n / (q : ℤ)), hcast]

/-- The `(p, q)`-periodic variational action functional on `Fin q → ℝ`. -/
def twistPeriodicAction (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (p : ℤ) (q : ℕ)
    (v : Fin q → ℝ) : ℝ :=
  twistSegmentAction F S (twistPeriodicLift p q v) 0 (q : ℤ)

/-- Definitional equality for `Dynamics.twistPeriodicAction`. -/
theorem twistPeriodicAction_def (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (p : ℤ) (q : ℕ) :
    twistPeriodicAction F S p q =
      fun v ↦ twistSegmentAction F S (twistPeriodicLift p q v) 0 (q : ℤ) := by rfl

/-- Pointwise evaluation of `Dynamics.twistPeriodicAction`. -/
@[simp, grind =]
theorem twistPeriodicAction_apply (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (p : ℤ) (q : ℕ)
    (v : Fin q → ℝ) :
    twistPeriodicAction F S p q v =
      twistSegmentAction F S (twistPeriodicLift p q v) 0 (q : ℤ) := by rfl

/-- Invariance of `Dynamics.twistPeriodicAction` under shifting all coordinates by `2π m`. -/
theorem IsExactMonotoneTwistMap.twistPeriodicAction_add_int_mul_two_pi
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (p : ℤ) {q : ℕ} (hq : 0 < q)
    (v : Fin q → ℝ) (m : ℤ) :
    twistPeriodicAction F S p q (fun i ↦ v i + 2 * Real.pi * (m : ℝ)) =
      twistPeriodicAction F S p q v := by
  simp only [twistPeriodicAction_apply]
  have hlift : twistPeriodicLift p q (fun i ↦ v i + 2 * Real.pi * (m : ℝ)) =
      fun n ↦ twistPeriodicLift p q v n + 2 * Real.pi * (m : ℝ) :=
    funext fun n ↦ twistPeriodicLift_add_const p hq v (2 * Real.pi * (m : ℝ)) n
  rw [hlift]; exact h.twistSegmentAction_add_int_mul_two_pi (twistPeriodicLift p q v) 0 (q : ℤ) m

/-- Invariance of `Dynamics.twistPeriodicAction` under shifting all coordinates by `2π`. -/
theorem IsExactMonotoneTwistMap.twistPeriodicAction_add_two_pi
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (p : ℤ) {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) :
    twistPeriodicAction F S p q (fun i ↦ v i + 2 * Real.pi) =
      twistPeriodicAction F S p q v := by
  simpa using h.twistPeriodicAction_add_int_mul_two_pi p hq v 1

/-- Window-shift invariance of `twistSegmentAction` over one period `[a, a + q)` of any
`(p, q)`-periodic configuration. -/
theorem IsExactMonotoneTwistMap.twistSegmentAction_periodic_window
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) {p : ℤ} {q : ℕ} (hq : 0 < q)
    {x : ℤ → ℝ} (hper : ∀ n : ℤ, x (n + (q : ℤ)) = x n + 2 * Real.pi * (p : ℝ)) (a : ℤ) :
    twistSegmentAction F S x a (a + (q : ℤ)) = twistSegmentAction F S x 0 (q : ℤ) := by
  have hunit : ∀ b : ℤ, twistSegmentAction F S x b (b + 1) =
      twistGeneratingFunction F S (x b) (x (b + 1)) := fun b ↦ by
    have hI : Finset.Ico b (b + 1) = {b} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [twistSegmentAction_apply, hI, Finset.sum_singleton]
  have hstep : ∀ b : ℤ, twistSegmentAction F S x (b + 1) (b + 1 + (q : ℤ)) =
      twistSegmentAction F S x b (b + (q : ℤ)) := fun b ↦ by
    have h1 := twistSegmentAction_add F S x (by omega : b ≤ b + 1) (by omega : b + 1 ≤ b + 1 + q)
    have h2 := twistSegmentAction_add F S x (by omega : b ≤ b + q) (by omega : b + q ≤ b + 1 + q)
    have hlast : twistSegmentAction F S x (b + (q : ℤ)) (b + 1 + (q : ℤ)) =
        twistGeneratingFunction F S (x b) (x (b + 1)) := by
      rw [show b + 1 + (q : ℤ) = (b + (q : ℤ)) + 1 by ring, hunit, hper b,
        show b + (q : ℤ) + 1 = (b + 1) + (q : ℤ) by ring, hper (b + 1),
        h.twistGeneratingFunction_add_int_mul_two_pi]
    linarith [hunit b]
  induction a using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep (k : ℤ), ih]
  | pred k ih =>
    have := hstep (-(k : ℤ) - 1); rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at this
    exact this.symm

/-- The canonical momentum `y_n = twistFiberInv F (x n) (x (n + 1))` of a configuration `x`. -/
def twistOrbitMomentum (F : ℝ × ℝ → ℝ × ℝ) (x : ℤ → ℝ) (n : ℤ) : ℝ :=
  twistFiberInv F (x n) (x (n + 1))

/-- Definitional equality for `Dynamics.twistOrbitMomentum`. -/
theorem twistOrbitMomentum_def (F : ℝ × ℝ → ℝ × ℝ) (x : ℤ → ℝ) :
    twistOrbitMomentum F x = fun n : ℤ ↦ twistFiberInv F (x n) (x (n + 1)) := by rfl

/-- Pointwise evaluation of `Dynamics.twistOrbitMomentum`. -/
@[simp, grind =]
theorem twistOrbitMomentum_apply (F : ℝ × ℝ → ℝ × ℝ) (x : ℤ → ℝ) (n : ℤ) :
    twistOrbitMomentum F x n = twistFiberInv F (x n) (x (n + 1)) := by rfl

/-- A configuration `x : ℤ → ℝ` is a *twist action minimizer* if every finite-endpoint perturbation
`y` agreeing with `x` at `a` and `b` (`a ≤ b`) has action at least that of `x` on `[a, b)`. -/
def IsTwistActionMinimizer (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x : ℤ → ℝ) : Prop :=
  ∀ a b : ℤ, a ≤ b → ∀ y : ℤ → ℝ, y a = x a → y b = x b →
    twistSegmentAction F S x a b ≤ twistSegmentAction F S y a b

/-- Definitional equality for `Dynamics.IsTwistActionMinimizer`. -/
theorem isTwistActionMinimizer_def (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x : ℤ → ℝ) :
    IsTwistActionMinimizer F S x =
      (∀ a b : ℤ, a ≤ b → ∀ y : ℤ → ℝ, y a = x a → y b = x b →
        twistSegmentAction F S x a b ≤ twistSegmentAction F S y a b) := by rfl

/-- Unfolding characterization of `Dynamics.IsTwistActionMinimizer`. -/
@[simp, grind =]
theorem isTwistActionMinimizer_iff {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {x : ℤ → ℝ} :
    IsTwistActionMinimizer F S x ↔
      ∀ a b : ℤ, a ≤ b → ∀ y : ℤ → ℝ, y a = x a → y b = x b →
        twistSegmentAction F S x a b ≤ twistSegmentAction F S y a b := by exact Iff.rfl

/-- A configuration `x : ℤ → ℝ` is *stationary* for the twist generating function if it satisfies
the discrete Euler–Lagrange equation `∂₂ h(x_{n-1}, x_n) + ∂₁ h(x_n, x_{n+1}) = 0` for all `n`. -/
def IsTwistStationaryConfig (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x : ℤ → ℝ) : Prop :=
  ∀ n : ℤ,
    deriv (fun u ↦ twistGeneratingFunction F S (x (n - 1)) u) (x n) +
      deriv (fun u ↦ twistGeneratingFunction F S u (x (n + 1))) (x n) = 0

/-- Definitional equality for `Dynamics.IsTwistStationaryConfig`. -/
theorem isTwistStationaryConfig_def (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x : ℤ → ℝ) :
    IsTwistStationaryConfig F S x =
      (∀ n : ℤ,
        deriv (fun u ↦ twistGeneratingFunction F S (x (n - 1)) u) (x n) +
          deriv (fun u ↦ twistGeneratingFunction F S u (x (n + 1))) (x n) = 0) := by rfl

/-- Unfolding characterization of `Dynamics.IsTwistStationaryConfig`. -/
@[simp, grind =]
theorem isTwistStationaryConfig_iff {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {x : ℤ → ℝ} :
    IsTwistStationaryConfig F S x ↔
      ∀ n : ℤ,
        deriv (fun u ↦ twistGeneratingFunction F S (x (n - 1)) u) (x n) +
          deriv (fun u ↦ twistGeneratingFunction F S u (x (n + 1))) (x n) = 0 := by exact Iff.rfl

/-- Every action minimizer of an exact monotone twist map satisfies the discrete Euler–Lagrange
equation at every index `n : ℤ`. -/
theorem IsTwistActionMinimizer.isTwistStationaryConfig
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) {x : ℤ → ℝ}
    (hx : IsTwistActionMinimizer F S x) :
    IsTwistStationaryConfig F S x := by
  intro n
  let g : ℝ → ℝ := fun u ↦
    twistGeneratingFunction F S (x (n - 1)) u + twistGeneratingFunction F S u (x (n + 1))
  have hmin : IsMinOn g Set.univ (x n) := fun u _ ↦ by
    have hact := hx (n - 1) (n + 1) (by omega) (Function.update x n u)
      (by simp [Function.update, show n - 1 ≠ n by omega])
      (by simp [Function.update, show n + 1 ≠ n by omega])
    have hIco : Finset.Ico (n - 1) (n + 1) = {n - 1, n} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    have hne : n - 1 ≠ n := by omega
    simp only [twistSegmentAction_apply, hIco, Finset.sum_pair hne, sub_add_cancel] at hact
    simpa [g, Function.update, hne, show n + 1 ≠ n by omega] using hact
  have hd1 := h.hasDerivAt_snd_twistGeneratingFunction (x (n - 1)) (x n)
  have hd2 := h.hasDerivAt_fst_twistGeneratingFunction (x n) (x (n + 1))
  have hdg : HasDerivAt g _ (x n) := hd1.add hd2
  have hzero := (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
  rw [hdg.deriv] at hzero; rw [hd1.deriv, hd2.deriv]; exact hzero

/-- **Discrete Euler–Lagrange correspondence.** A configuration `x : ℤ → ℝ` is stationary for an
exact monotone twist map `F` if and only if `(x n, twistOrbitMomentum F x n)` is a bi-infinite
orbit of `F`. -/
theorem IsExactMonotoneTwistMap.isTwistStationaryConfig_iff_orbit
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x : ℤ → ℝ) :
    IsTwistStationaryConfig F S x ↔
      ∀ n : ℤ, F (x n, twistOrbitMomentum F x n) =
        (x (n + 1), twistOrbitMomentum F x (n + 1)) := by
  constructor
  · intro hstat n
    refine Prod.ext (h.fst_twistFiberInv (x n) (x (n + 1))) ?_
    have hn := hstat (n + 1)
    rw [add_sub_cancel_right, h.deriv_snd_twistGeneratingFunction] at hn
    have hneg := h.neg_deriv_fst_twistGeneratingFunction (x (n + 1)) (x (n + 1 + 1))
    simp only [twistOrbitMomentum_apply]; linarith
  · intro horb n
    rw [h.deriv_snd_twistGeneratingFunction]
    have hneg := h.neg_deriv_fst_twistGeneratingFunction (x n) (x (n + 1))
    have h2 : (F (x (n - 1), twistOrbitMomentum F x (n - 1))).2 = twistOrbitMomentum F x n := by
      simpa [sub_add_cancel] using congrArg Prod.snd (horb (n - 1))
    simp only [twistOrbitMomentum_apply, sub_add_cancel] at h2; linarith

/-- Descent of a lifted cylinder map `F : ℝ × ℝ → ℝ × ℝ` to `UnitAddCircle × ℝ` via
`unitCoord`. -/
def twistCylinderMap (F : ℝ × ℝ → ℝ × ℝ) (z : UnitAddCircle × ℝ) : UnitAddCircle × ℝ :=
  ((((F (2 * Real.pi * unitCoord z.1, z.2)).1 / (2 * Real.pi) : ℝ) : UnitAddCircle),
    (F (2 * Real.pi * unitCoord z.1, z.2)).2)

/-- Definitional equality for `Dynamics.twistCylinderMap`. -/
theorem twistCylinderMap_def (F : ℝ × ℝ → ℝ × ℝ) :
    twistCylinderMap F = fun z : UnitAddCircle × ℝ ↦
      ((((F (2 * Real.pi * unitCoord z.1, z.2)).1 / (2 * Real.pi) : ℝ) : UnitAddCircle),
        (F (2 * Real.pi * unitCoord z.1, z.2)).2) := by rfl

/-- Pointwise evaluation of `Dynamics.twistCylinderMap`. -/
@[simp, grind =]
theorem twistCylinderMap_apply (F : ℝ × ℝ → ℝ × ℝ) (z : UnitAddCircle × ℝ) :
    twistCylinderMap F z =
      ((((F (2 * Real.pi * unitCoord z.1, z.2)).1 / (2 * Real.pi) : ℝ) : UnitAddCircle),
        (F (2 * Real.pi * unitCoord z.1, z.2)).2) := by rfl

private lemma exists_int_sub_of_coe_eq_unitAddCircle {a b : ℝ}
    (h : (a : UnitAddCircle) = (b : UnitAddCircle)) : ∃ m : ℤ, a = b + (m : ℝ) := by
  obtain ⟨m, hm⟩ := QuotientAddGroup.eq.mp h
  refine ⟨-m, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hm ⊢; linarith

/-- Semiconjugacy between an exact monotone twist map `F` on `ℝ × ℝ` and its cylinder descent
`twistCylinderMap F` on `UnitAddCircle × ℝ`. -/
theorem IsExactMonotoneTwistMap.twistCylinderMap_coe
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) :
    twistCylinderMap F (((x / (2 * Real.pi) : ℝ) : UnitAddCircle), y) =
      ((((F (x, y)).1 / (2 * Real.pi) : ℝ) : UnitAddCircle), (F (x, y)).2) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨m, hm⟩ := exists_int_sub_of_coe_eq_unitAddCircle
    (coe_unitCoord ((x / (2 * Real.pi) : ℝ) : UnitAddCircle))
  have harg : 2 * Real.pi * unitCoord ((x / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      x + 2 * Real.pi * (m : ℝ) := by rw [hm]; field_simp [h2pi]
  simp only [twistCylinderMap_apply, harg, h.fst_add_int_mul_two_pi, h.snd_add_int_mul_two_pi]
  refine Prod.ext ?_ rfl
  rw [show ((F (x, y)).1 + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi) =
      (F (x, y)).1 / (2 * Real.pi) + (m : ℝ) by field_simp [h2pi], QuotientAddGroup.mk_add]
  have hm0 : ((m : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) :=
    QuotientAddGroup.eq.mpr ⟨-m, by simp⟩
  rw [hm0]; simp

/-- Continuity of `twistCylinderMap F` on `UnitAddCircle × ℝ` for an exact monotone twist map. -/
theorem IsExactMonotoneTwistMap.continuous_twistCylinderMap
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) :
    Continuous (twistCylinderMap F) := by
  have hq : IsQuotientMap (Prod.map (QuotientAddGroup.mk : ℝ → UnitAddCircle) (id : ℝ → ℝ)) :=
    ((QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
      IsOpenQuotientMap.id).isQuotientMap
  rw [hq.continuous_iff]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcomp : twistCylinderMap F ∘
      Prod.map (QuotientAddGroup.mk : ℝ → UnitAddCircle) (id : ℝ → ℝ) =
      fun z : ℝ × ℝ ↦
        ((((F (2 * Real.pi * z.1, z.2)).1 / (2 * Real.pi) : ℝ) : UnitAddCircle),
          (F (2 * Real.pi * z.1, z.2)).2) := by
    funext ⟨t, y⟩
    have ht : t = (2 * Real.pi * t) / (2 * Real.pi) := by field_simp [h2pi]
    simpa [Function.comp_apply, Prod.map_apply, ← ht] using
      h.twistCylinderMap_coe (2 * Real.pi * t) y
  rw [hcomp]
  have hscale : Continuous (fun z : ℝ × ℝ ↦ F (2 * Real.pi * z.1, z.2)) :=
    h.contDiff_map.continuous.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  exact ((AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_fst.comp hscale).div_const (2 * Real.pi))).prodMk
    (continuous_snd.comp hscale)

/-- Compatibility between `twistCylinderMap (chirikovStandardMap K)` on `UnitAddCircle × ℝ` and
`standardMapTorus K` on `UnitAddCircle × UnitAddCircle`. -/
theorem twistCylinderMap_chirikovStandardMap_eq_standardMapTorus (K : ℝ) (q : UnitAddCircle)
    (p : ℝ) :
    ((twistCylinderMap (chirikovStandardMap K) (q, 2 * Real.pi * p)).1,
      (((twistCylinderMap (chirikovStandardMap K) (q, 2 * Real.pi * p)).2 /
        (2 * Real.pi) : ℝ) : UnitAddCircle)) =
      standardMapTorus K (q, (p : UnitAddCircle)) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hq : q = ((2 * Real.pi * unitCoord q / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
    rw [mul_div_cancel_left₀ _ h2pi, coe_unitCoord]
  conv_lhs => rw [hq]
  rw [(isExactMonotoneTwistMap_chirikovStandardMap K).twistCylinderMap_coe]
  conv_rhs => rw [← coe_unitCoord q]
  rw [standardMapTorus_coe_eq_chirikovStandardMap]

/-! ### Aubry's Crossing Inequality and Mather's `C¹` Lipschitz Graph Lemma -/

/-- **Aubry's crossing inequality.** Uncrossing a strictly crossing pair of segments
`(x₀, x₁')` and `(x₁, x₀')` (`x₀ < x₁`, `x₀' < x₁'`) strictly decreases the total action. -/
theorem IsExactMonotoneTwistMap.aubryCrossing_inequality
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) {x₀ x₁ x₀' x₁' : ℝ}
    (hx : x₀ < x₁) (hx' : x₀' < x₁') :
    twistGeneratingFunction F S x₀ x₀' + twistGeneratingFunction F S x₁ x₁' <
      twistGeneratingFunction F S x₀ x₁' + twistGeneratingFunction F S x₁ x₀' := by
  let φ : ℝ → ℝ := fun u ↦
    twistGeneratingFunction F S u x₁' - twistGeneratingFunction F S u x₀'
  have hderiv : ∀ u : ℝ, deriv φ u < 0 := fun u ↦ by
    have hd : HasDerivAt φ _ u := (h.hasDerivAt_fst_twistGeneratingFunction u x₁').sub
      (h.hasDerivAt_fst_twistGeneratingFunction u x₀')
    rw [hd.deriv]; linarith [h.strictMono_twistFiberInv_snd u hx']
  have hlt : φ x₁ < φ x₀ := strictAnti_of_deriv_neg hderiv hx
  dsimp only [φ] at hlt; linarith

/-- One-step Aubry swap inequality: `(min, max)` never increases the sum of one-step actions. -/
theorem IsExactMonotoneTwistMap.aubrySwap_step_le
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x₀ y₀ x₁ y₁ : ℝ) :
    twistGeneratingFunction F S (min x₀ y₀) (min x₁ y₁) +
        twistGeneratingFunction F S (max x₀ y₀) (max x₁ y₁) ≤
      twistGeneratingFunction F S x₀ x₁ + twistGeneratingFunction F S y₀ y₁ := by
  rcases le_total x₀ y₀ with h0 | h0 <;> rcases le_total x₁ y₁ with h1 | h1
  · simp [min_eq_left h0, max_eq_right h0, min_eq_left h1, max_eq_right h1]
  · rcases eq_or_lt_of_le h0 with rfl | h0'
    · simp [min_eq_right h1, max_eq_left h1, add_comm]
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · simp [min_eq_left h0, max_eq_right h0]
      · simp only [min_eq_left h0, max_eq_right h0, min_eq_right h1, max_eq_left h1]
        exact (h.aubryCrossing_inequality h0' h1').le
  · rcases eq_or_lt_of_le h0 with rfl | h0'
    · simp [min_eq_left h1, max_eq_right h1]
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · simp [min_eq_right h0, max_eq_left h0, add_comm]
      · simp only [min_eq_right h0, max_eq_left h0, min_eq_left h1, max_eq_right h1]
        linarith [h.aubryCrossing_inequality h0' h1']
  · simp [min_eq_right h0, max_eq_left h0, min_eq_right h1, max_eq_left h1, add_comm]

/-- Strict one-step Aubry swap inequality under strict crossing. -/
theorem IsExactMonotoneTwistMap.aubrySwap_step_lt
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) {x₀ y₀ x₁ y₁ : ℝ}
    (hcross : (x₀ < y₀ ∧ y₁ < x₁) ∨ (y₀ < x₀ ∧ x₁ < y₁)) :
    twistGeneratingFunction F S (min x₀ y₀) (min x₁ y₁) +
        twistGeneratingFunction F S (max x₀ y₀) (max x₁ y₁) <
      twistGeneratingFunction F S x₀ x₁ + twistGeneratingFunction F S y₀ y₁ := by
  rcases hcross with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [min_eq_left h0.le, max_eq_right h0.le, min_eq_right h1.le, max_eq_left h1.le]
    exact h.aubryCrossing_inequality h0 h1
  · simp only [min_eq_right h0.le, max_eq_left h0.le, min_eq_left h1.le, max_eq_right h1.le]
    linarith [h.aubryCrossing_inequality h0 h1]

/-- Multi-step Aubry swap inequality on any integer interval `[a, b)`. -/
theorem IsExactMonotoneTwistMap.aubrySwap_action_le
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℤ → ℝ) (a b : ℤ) :
    twistSegmentAction F S (fun n ↦ min (x n) (y n)) a b +
        twistSegmentAction F S (fun n ↦ max (x n) (y n)) a b ≤
      twistSegmentAction F S x a b + twistSegmentAction F S y a b := by
  simp only [twistSegmentAction_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ h.aubrySwap_step_le (x k) (y k) (x (k + 1)) (y (k + 1))

/-- Strict multi-step Aubry swap inequality on `[a, b)` when `x` and `y` cross at
`k ∈ [a, b)`. -/
theorem IsExactMonotoneTwistMap.aubrySwap_action_lt
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) {x y : ℤ → ℝ} {a b k : ℤ}
    (hk : k ∈ Finset.Ico a b)
    (hcross : (x k < y k ∧ y (k + 1) < x (k + 1)) ∨ (y k < x k ∧ x (k + 1) < y (k + 1))) :
    twistSegmentAction F S (fun n ↦ min (x n) (y n)) a b +
        twistSegmentAction F S (fun n ↦ max (x n) (y n)) a b <
      twistSegmentAction F S x a b + twistSegmentAction F S y a b := by
  simp only [twistSegmentAction_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum
    (fun i _ ↦ h.aubrySwap_step_le (x i) (y i) (x (i + 1)) (y (i + 1)))
    ⟨k, hk, h.aubrySwap_step_lt hcross⟩

/-- Antitonicity of `∂₂ h(x, x')` in `x`, derived from `C¹` regularity and Aubry's crossing
inequality. -/
theorem IsExactMonotoneTwistMap.deriv_snd_twistGeneratingFunction_antitone_fst
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x' : ℝ) :
    Antitone (fun x ↦ deriv (fun u' ↦ twistGeneratingFunction F S x u') x') := by
  intro x₀ x₁ hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · dsimp only
    rw [(h.hasDerivAt_snd_twistGeneratingFunction x₀ x').deriv,
      (h.hasDerivAt_snd_twistGeneratingFunction x₁ x').deriv]
    refine le_of_tendsto_of_tendsto
      (h.hasDerivAt_snd_twistGeneratingFunction x₁ x').tendsto_slope_zero_right
      (h.hasDerivAt_snd_twistGeneratingFunction x₀ x').tendsto_slope_zero_right
      (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have htpos : 0 < t := ht
    have hcross := h.aubryCrossing_inequality hlt (lt_add_of_pos_right x' htpos)
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr htpos.le)

private lemma abs_sub_le_mul_of_deriv_bound {f : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hf : Differentiable ℝ f) (hL : ∀ c ∈ Set.Ioo a b, |deriv f c| ≤ L) :
    |f b - f a| ≤ L * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope f hlt hf.continuous.continuousOn hf.differentiableOn
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hbd := hL c hc
    rw [hslope, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hbd
    exact hbd

/-- **Mather's `C¹` Lipschitz Graph Lemma.** For an exact monotone twist map `F` and any step bound
`M : ℝ`, there is a constant `K ≥ 0` depending only on `F`, `S`, and `M` such that any two ordered
stationary configurations `u ≤ v` with `|u (n + 1) - u n| ≤ M` and `|v (n + 1) - v n| ≤ M` satisfy
`|twistOrbitMomentum F u n - twistOrbitMomentum F v n| ≤ K * (v n - u n)` for all `n : ℤ`. -/
theorem IsExactMonotoneTwistMap.abs_sub_twistOrbitMomentum_le_of_le
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {u v : ℤ → ℝ},
        IsTwistStationaryConfig F S u →
        IsTwistStationaryConfig F S v →
        (∀ n : ℤ, u n ≤ v n) →
        (∀ n : ℤ, |u (n + 1) - u n| ≤ M) →
        (∀ n : ℤ, |v (n + 1) - v n| ≤ M) →
        ∀ n : ℤ, |twistOrbitMomentum F u n - twistOrbitMomentum F v n| ≤ K * (v n - u n) := by
  let Y : ℝ × ℝ → ℝ := Function.uncurry (twistFiberInv F)
  let G : ℝ × ℝ → ℝ := fun z ↦ (F (z.1, Y z)).2
  have hY1 : ContDiff ℝ 1 Y := h.contDiff_uncurry_twistFiberInv
  have hG1 : ContDiff ℝ 1 G := contDiff_snd.comp (h.contDiff_map.comp (contDiff_fst.prodMk hY1))
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_Icc (a := -M) (b := 2 * Real.pi + M))).exists_bound_of_continuousOn
    hY1.continuous.continuousOn
  obtain ⟨L₁, hL₁⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi + 1)).prod
      (isCompact_Icc (a := -M) (b := 2 * Real.pi + M))).exists_bound_of_continuousOn
    ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      (hY1.continuous_fderiv one_ne_zero)).continuousOn
  obtain ⟨L₂, hL₂⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_Icc (a := -M) (b := 2 * Real.pi + M + 1))).exists_bound_of_continuousOn
    ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
      (hG1.continuous_fderiv one_ne_zero)).continuousOn
  set K : ℝ := max 0 (max (max L₁ L₂) (2 * max B 0))
  refine ⟨K, le_max_left _ _, fun {u v} hu hv huv huM hvM n ↦ ?_⟩
  have hY_bd : ∀ a b : ℝ, |b - a| ≤ M → |Y (a, b)| ≤ max B 0 := fun a b hab ↦ by
    obtain ⟨m, hm⟩ := exists_shift_mem_Icc_two_pi a; rw [abs_le] at hab
    have hbd := Real.norm_eq_abs _ ▸ hB (a + 2 * Real.pi * (m : ℝ), b + 2 * Real.pi * (m : ℝ))
      ⟨hm, ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
    dsimp only [Y, Function.uncurry_apply_pair] at hbd ⊢
    rw [h.twistFiberInv_add_int_mul_two_pi a b m] at hbd
    exact hbd.trans (le_max_left _ _)
  by_cases hgap : 1 ≤ v n - u n
  · have h1 := abs_le.mp (hY_bd (u n) (u (n + 1)) (huM n))
    have h2 := abs_le.mp (hY_bd (v n) (v (n + 1)) (hvM n))
    have hK2B : 2 * max B 0 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have hBnn : 0 ≤ max B 0 := le_max_right _ _
    simp only [twistOrbitMomentum_apply]
    change |Y (u n, u (n + 1)) - Y (v n, v (n + 1))| ≤ K * (v n - u n)
    rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩
  · push Not at hgap
    have hunvn : u n ≤ v n := huv n
    have hstat_G : ∀ w : ℤ → ℝ, IsTwistStationaryConfig F S w →
        twistOrbitMomentum F w n = G (w (n - 1), w n) := fun w hw ↦ by
      have hs := hw n
      rw [h.deriv_snd_twistGeneratingFunction,
        (h.hasDerivAt_fst_twistGeneratingFunction (w n) (w (n + 1))).deriv] at hs
      simp only [twistOrbitMomentum_apply, G, Y, Function.uncurry_apply_pair]; linarith
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have hanti : G (v (n - 1), v n) ≤ G (u (n - 1), v n) := by
        have ha := h.deriv_snd_twistGeneratingFunction_antitone_fst (v n) (huv (n - 1))
        dsimp only at ha
        rwa [h.deriv_snd_twistGeneratingFunction, h.deriv_snd_twistGeneratingFunction] at ha
      obtain ⟨m, hm⟩ := exists_shift_mem_Icc_two_pi (u (n - 1))
      set a' : ℝ := u (n - 1) + 2 * Real.pi * (m : ℝ)
      have hGper : ∀ w : ℝ, G (u (n - 1), w) = G (a', w + 2 * Real.pi * (m : ℝ)) := fun w ↦ by
        simp only [G, Y, Function.uncurry_apply_pair, a']
        rw [h.twistFiberInv_add_int_mul_two_pi, h.snd_add_int_mul_two_pi]
      have hstep_u := abs_le.mp (by simpa [sub_add_cancel] using huM (n - 1))
      have hlip := abs_sub_le_mul_of_deriv_bound (f := fun t ↦ G (a', t)) (L := L₂)
        (by linarith : u n + 2 * Real.pi * (m : ℝ) ≤ v n + 2 * Real.pi * (m : ℝ))
        (fun t ↦ (TauCeti.hasDerivAt_slice_right
          ((hG1.differentiable one_ne_zero) (a', t))).differentiableAt)
        fun c hc ↦ by
          rw [(TauCeti.hasDerivAt_slice_right ((hG1.differentiable one_ne_zero) (a', c))).deriv]
          exact Real.norm_eq_abs _ ▸ hL₂ (a', c)
            ⟨hm, ⟨by linarith [hc.1, hm.1], by linarith [hc.2, hm.2]⟩⟩
      rw [← hGper (v n), ← hGper (u n), add_sub_add_right_eq_sub, abs_le] at hlip
      have hKL₂ : L₂ ≤ K :=
        ((le_max_right L₁ L₂).trans (le_max_left _ _)).trans (le_max_right _ _)
      rw [hstat_G u hu, hstat_G v hv]; nlinarith
    · have hmono : Y (v n, u (n + 1)) ≤ Y (v n, v (n + 1)) :=
        (h.strictMono_twistFiberInv_snd (v n)).monotone (huv (n + 1))
      obtain ⟨m, hm⟩ := exists_shift_mem_Icc_two_pi (u n)
      set b' : ℝ := u (n + 1) + 2 * Real.pi * (m : ℝ)
      have hYper : ∀ w : ℝ, Y (w, u (n + 1)) = Y (w + 2 * Real.pi * (m : ℝ), b') := fun w ↦
        (h.twistFiberInv_add_int_mul_two_pi w (u (n + 1)) m).symm
      have hstep_u := abs_le.mp (huM n)
      have hlip := abs_sub_le_mul_of_deriv_bound (f := fun t ↦ Y (t, b')) (L := L₁)
        (by linarith : u n + 2 * Real.pi * (m : ℝ) ≤ v n + 2 * Real.pi * (m : ℝ))
        (fun t ↦ (TauCeti.hasDerivAt_slice_left
          ((hY1.differentiable one_ne_zero) (t, b'))).differentiableAt)
        fun c hc ↦ by
          rw [(TauCeti.hasDerivAt_slice_left ((hY1.differentiable one_ne_zero) (c, b'))).deriv]
          exact Real.norm_eq_abs _ ▸ hL₁ (c, b')
            ⟨⟨by linarith [hc.1, hm.1], by linarith [hc.2, hm.2]⟩,
              ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
      rw [← hYper (v n), ← hYper (u n), add_sub_add_right_eq_sub, abs_le] at hlip
      have hKL₁ : L₁ ≤ K :=
        ((le_max_left L₁ L₂).trans (le_max_left _ _)).trans (le_max_right _ _)
      simp only [twistOrbitMomentum_apply]
      change Y (u n, u (n + 1)) - Y (v n, v (n + 1)) ≤ K * (v n - u n); nlinarith

end

end Dynamics
