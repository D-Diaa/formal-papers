module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.SharpLittlewoodPaley

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Multi-Dimensional Discrete Multipliers and Mixed Forward Differences

Provides the discrete Fourier multiplier operator on `Fin d → ZMod N`, coordinatewise
$2L$-periodicity bridges between `Fin d → ℤ` and `Fin d → ZMod (2 * L)`, and the exact
multi-dimensional mixed forward difference operator
$\Delta_1^{\alpha_1} \cdots \Delta_d^{\alpha_d}$ (`ZMod.mixedFwdDiff`):

1. **Discrete Fourier multipliers and $2L$-periodicity**:
   `ZMod.IsPeriodic2L`, `ZMod.aMod`, `ZMod.liftPeriodic`, `ZMod.piMultiplier`,
   `ZMod.piDFT_piMultiplier`, linearity, and the sharp $L^2$ Plancherel bound
   `ZMod.piMultiplier_p2_bound`.
2. **Exact mixed forward differences**:
   `ZMod.coordFwdDiff` and `ZMod.mixedFwdDiff`, defined symmetrically via the inclusion-exclusion
   sum over subsets of $\{i \in \mathrm{Fin}\, d : \alpha_i = \mathrm{true}\}$, with
   `ZMod.mixedFwdDiff_cons_false`, `ZMod.mixedFwdDiff_cons_true`, and multiplicative factorization
   `ZMod.mixedFwdDiff_prod` on separable tensor-product symbols.

## Main declarations

* `ZMod.IsPeriodic2L`, `ZMod.isPeriodic2L_eq_of_cast_eq`, `ZMod.aMod`, `ZMod.liftPeriodic`,
  `ZMod.piMultiplier`, `ZMod.piDFT_piMultiplier`, `ZMod.piMultiplier_p2_bound`.
* `ZMod.coordFwdDiff`, `ZMod.mixedFwdDiff`, `ZMod.mixedFwdDiff_false`, `ZMod.mixedFwdDiff_zero`,
  `ZMod.mixedFwdDiff_congr`, `ZMod.mixedFwdDiff_cons_false`, `ZMod.mixedFwdDiff_cons_true`,
  `ZMod.mixedFwdDiff_sub`, `ZMod.mixedFwdDiff_smul`, `ZMod.mixedFwdDiff_prod`.
-/

public section

open scoped BigOperators ComplexConjugate ZMod

namespace ZMod

/-! ### 1. Multi-Dimensional Discrete Multipliers and `2 * L`-Periodicity -/

section MultiplierOp

/-- Predicate expressing coordinatewise $2L$-periodicity of a function `(Fin d → ℤ) → α`. -/
def IsPeriodic2L (L : ℕ) {d : ℕ} {α : Type*} (a : (Fin d → ℤ) → α) : Prop :=
  ∀ (ν : Fin d → ℤ) (i : Fin d), a (Function.update ν i (ν i + (2 * L : ℤ))) = a ν

/-- Definitional formula for `ZMod.IsPeriodic2L`. -/
theorem isPeriodic2L_def (L : ℕ) {d : ℕ} {α : Type*} (a : (Fin d → ℤ) → α) :
    IsPeriodic2L L a ↔
      ∀ (ν : Fin d → ℤ) (i : Fin d), a (Function.update ν i (ν i + (2 * L : ℤ))) = a ν := by rfl

private lemma isPeriodic2L_update_sub {L d : ℕ} {α : Type*} {a : (Fin d → ℤ) → α}
    (ha : IsPeriodic2L L a) (ν : Fin d → ℤ) (i : Fin d) :
    a (Function.update ν i (ν i - (2 * L : ℤ))) = a ν := by
  have h := ha (Function.update ν i (ν i - (2 * L : ℤ))) i
  have hupd : Function.update (Function.update ν i (ν i - (2 * L : ℤ))) i
      (Function.update ν i (ν i - (2 * L : ℤ)) i + (2 * L : ℤ)) = ν := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hupd] at h; exact h.symm

private lemma isPeriodic2L_update_zmul {L d : ℕ} {α : Type*} {a : (Fin d → ℤ) → α}
    (ha : IsPeriodic2L L a) (ν : Fin d → ℤ) (i : Fin d) (q : ℤ) :
    a (Function.update ν i (ν i + q * (2 * L : ℤ))) = a ν := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : ν i + ((k : ℤ) + 1) * (2 * L : ℤ) =
        (ν i + (k : ℤ) * (2 * L : ℤ)) + (2 * L : ℤ) := by ring
    rw [h1]
    have hstep := ha (Function.update ν i (ν i + (k : ℤ) * (2 * L : ℤ))) i
    have hupd : Function.update (Function.update ν i (ν i + (k : ℤ) * (2 * L : ℤ))) i
        (Function.update ν i (ν i + (k : ℤ) * (2 * L : ℤ)) i + (2 * L : ℤ)) =
        Function.update ν i (ν i + (k : ℤ) * (2 * L : ℤ) + (2 * L : ℤ)) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hupd] at hstep
    exact hstep.trans ih
  | pred k ih =>
    have h1 : ν i + (-(k : ℤ) - 1) * (2 * L : ℤ) =
        (ν i + (-(k : ℤ)) * (2 * L : ℤ)) - (2 * L : ℤ) := by ring
    rw [h1]
    have hstep := isPeriodic2L_update_sub ha
      (Function.update ν i (ν i + (-(k : ℤ)) * (2 * L : ℤ))) i
    have hupd : Function.update (Function.update ν i (ν i + (-(k : ℤ)) * (2 * L : ℤ))) i
        (Function.update ν i (ν i + (-(k : ℤ)) * (2 * L : ℤ)) i - (2 * L : ℤ)) =
        Function.update ν i (ν i + (-(k : ℤ)) * (2 * L : ℤ) - (2 * L : ℤ)) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hupd] at hstep
    exact hstep.trans ih

theorem isPeriodic2L_eq_of_cast_eq {L d : ℕ} {α : Type*} {a : (Fin d → ℤ) → α}
    (ha : IsPeriodic2L L a) {ν μ : Fin d → ℤ}
    (h : ∀ i : Fin d, (ν i : ZMod (2 * L)) = (μ i : ZMod (2 * L))) : a ν = a μ := by
  have hstep : ∀ (s : Finset (Fin d)) (μ' : Fin d → ℤ),
      (∀ i ∉ s, ν i = μ' i) →
      (∀ i : Fin d, (ν i : ZMod (2 * L)) = (μ' i : ZMod (2 * L))) →
      a ν = a μ' := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro μ' heq _; congr 1; ext i; exact heq i (Finset.notMem_empty i)
    | insert j t hj ih =>
      intro μ' heq hmod
      have hdvd : ((2 * L : ℕ) : ℤ) ∣ μ' j - ν j := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod j, sub_self]
      rcases hdvd with ⟨q, hq⟩
      have hq' : μ' j = ν j + q * (2 * L : ℤ) := by push_cast at hq; linarith
      let μ'' : Fin d → ℤ := Function.update μ' j (ν j)
      have h1 : a ν = a μ'' := ih μ'' (fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simp [μ'']
          · simp only [μ'', Function.update_of_ne hij]
            exact heq i (by simp [Finset.mem_insert, hij, hi]))
        (fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp [μ'']
          · simp [μ'', hij, hmod i])
      have h2 : a μ' = a μ'' := by
        have hupd : Function.update μ'' j (μ'' j + q * (2 * L : ℤ)) = μ' := by
          ext i; by_cases hij : i = j
          · subst hij; simp [μ'', hq']
          · simp [μ'', hij]
        rw [← hupd]
        exact isPeriodic2L_update_zmul ha μ'' j q
      exact h1.trans h2.symm
  exact hstep Finset.univ μ (fun i hi ↦ (hi (Finset.mem_univ i)).elim) h

/-- Restriction of a symbol `a : (Fin d → ℤ) → α` to `Fin d → ZMod (2 * L)` via canonical symmetric
representatives `symmRep L`. -/
def aMod (L : ℕ) {d : ℕ} {α : Type*} (a : (Fin d → ℤ) → α)
    (m : Fin d → ZMod (2 * L)) : α :=
  a (fun i ↦ symmRep L (m i))

theorem aMod_def (L : ℕ) {d : ℕ} {α : Type*} (a : (Fin d → ℤ) → α) :
    aMod L a = fun m ↦ a (fun i ↦ symmRep L (m i)) := by rfl

@[simp, grind =]
theorem aMod_apply (L : ℕ) {d : ℕ} {α : Type*} (a : (Fin d → ℤ) → α)
    (m : Fin d → ZMod (2 * L)) :
    aMod L a m = a (fun i ↦ symmRep L (m i)) := by rfl

theorem aMod_intCast_of_mem_symmInterval {L d : ℕ} {α : Type*} (a : (Fin d → ℤ) → α)
    {ν : Fin d → ℤ} (hν : ∀ i : Fin d, ν i ∈ symmInterval L) :
    aMod L a (fun i ↦ (ν i : ZMod (2 * L))) = a ν := by
  rw [aMod_apply]; congr 1; ext i; exact symmRep_intCast (hν i)

theorem aMod_intCast_of_isPeriodic2L {L d : ℕ} (hL : 1 ≤ L) {α : Type*}
    {a : (Fin d → ℤ) → α} (ha : IsPeriodic2L L a) (ν : Fin d → ℤ) :
    aMod L a (fun i ↦ (ν i : ZMod (2 * L))) = a ν := by
  have : NeZero (2 * L) := ⟨by omega⟩
  rw [aMod_apply]
  exact isPeriodic2L_eq_of_cast_eq ha fun i ↦ intCast_symmRep L (ν i : ZMod (2 * L))

/-- Lift a `ZMod (2 * L)`-valued torus symbol to a $2L$-periodic function on `Fin d → ℤ`. -/
def liftPeriodic (L : ℕ) {d : ℕ} {α : Type*} (m : (Fin d → ZMod (2 * L)) → α)
    (ν : Fin d → ℤ) : α :=
  m (fun i ↦ (ν i : ZMod (2 * L)))

theorem liftPeriodic_def (L : ℕ) {d : ℕ} {α : Type*} (m : (Fin d → ZMod (2 * L)) → α) :
    liftPeriodic L m = fun ν ↦ m (fun i ↦ (ν i : ZMod (2 * L))) := by rfl

@[simp, grind =]
theorem liftPeriodic_apply (L : ℕ) {d : ℕ} {α : Type*} (m : (Fin d → ZMod (2 * L)) → α)
    (ν : Fin d → ℤ) :
    liftPeriodic L m ν = m (fun i ↦ (ν i : ZMod (2 * L))) := by rfl

theorem isPeriodic2L_liftPeriodic (L : ℕ) {d : ℕ} {α : Type*}
    (m : (Fin d → ZMod (2 * L)) → α) : IsPeriodic2L L (liftPeriodic L m) := by
  intro ν i
  rw [liftPeriodic_apply, liftPeriodic_apply]
  congr 1; ext j
  by_cases hij : j = i
  · subst hij
    have h2 : ((2 * L : ℤ) : ZMod (2 * L)) = 0 := by
      rw [show (2 * L : ℤ) = ((2 * L : ℕ) : ℤ) by push_cast; ring, Int.cast_natCast,
        ZMod.natCast_self]
    simp [h2]
  · simp [hij]

@[simp]
theorem aMod_liftPeriodic (L : ℕ) [NeZero (2 * L)] {d : ℕ} {α : Type*}
    (m : (Fin d → ZMod (2 * L)) → α) :
    aMod L (liftPeriodic L m) = m := by
  ext k; simp [aMod_apply, liftPeriodic_apply]

/-- Multi-dimensional discrete Fourier multiplier operator on `Fin d → ZMod N`:
`piMultiplier N m u = piIDFT (fun k ↦ m k * piDFT u k)`. -/
noncomputable def piMultiplier (N : ℕ) [NeZero N] {d : ℕ}
    (m u : (Fin d → ZMod N) → ℂ) : (Fin d → ZMod N) → ℂ :=
  piIDFT (fun k ↦ m k * piDFT u k)

theorem piMultiplier_def (N : ℕ) [NeZero N] {d : ℕ} (m u : (Fin d → ZMod N) → ℂ) :
    piMultiplier N m u = piIDFT (fun k ↦ m k * piDFT u k) := by rfl

@[grind =]
theorem piDFT_piMultiplier {N d : ℕ} [NeZero N] (m u : (Fin d → ZMod N) → ℂ)
    (k : Fin d → ZMod N) :
    piDFT (piMultiplier N m u) k = m k * piDFT u k := by
  rw [piMultiplier_def]
  exact congrFun (piDFT_piIDFT (fun k ↦ m k * piDFT u k)) k

theorem piMultiplier_zero_right {N d : ℕ} [NeZero N] (m : (Fin d → ZMod N) → ℂ) :
    piMultiplier N m 0 = 0 := by
  rw [piMultiplier_def]
  have : (fun k ↦ m k * piDFT (0 : (Fin d → ZMod N) → ℂ) k) = 0 := by ext k; simp
  rw [this, piIDFT_zero]

theorem piMultiplier_add_right {N d : ℕ} [NeZero N] (m u v : (Fin d → ZMod N) → ℂ) :
    piMultiplier N m (u + v) = piMultiplier N m u + piMultiplier N m v := by
  rw [piMultiplier_def, piMultiplier_def, piMultiplier_def, ← piIDFT_add]
  congr 1; ext k; rw [piDFT_add, Pi.add_apply, mul_add]; rfl

theorem piMultiplier_smul_right {N d : ℕ} [NeZero N] (m : (Fin d → ZMod N) → ℂ) (c : ℂ)
    (u : (Fin d → ZMod N) → ℂ) :
    piMultiplier N m (c • u) = c • piMultiplier N m u := by
  rw [piMultiplier_def, piMultiplier_def, ← piIDFT_smul]
  congr 1; ext k
  rw [piDFT_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact $L^2$ Plancherel bound for `piMultiplier`: if `‖m k‖ ≤ M` for all `k`, then
`(∑ x, ‖piMultiplier N m u x‖ ^ 2) ^ (1 / 2) ≤ M * (∑ x, ‖u x‖ ^ 2) ^ (1 / 2)`. -/
theorem piMultiplier_p2_bound {N d : ℕ} [NeZero N] {M : ℝ} (hM : 0 ≤ M)
    (m u : (Fin d → ZMod N) → ℂ) (hm : ∀ k : Fin d → ZMod N, ‖m k‖ ≤ M) :
    (∑ x : Fin d → ZMod N, ‖piMultiplier N m u x‖ ^ 2) ^ (1 / (2 : ℝ)) ≤
      M * (∑ x : Fin d → ZMod N, ‖u x‖ ^ 2) ^ (1 / (2 : ℝ)) := by
  have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  have hL := sum_norm_piDFT_sq_eq (WithLp.toLp 2 (piMultiplier N m u))
  have hR := sum_norm_piDFT_sq_eq (WithLp.toLp 2 u)
  simp only [Fintype.card_fin, EuclideanSpace.norm_sq_eq] at hL hR
  have hcardL : ∑ x : Fin d → ZMod N, ‖(WithLp.toLp 2 (piMultiplier N m u) :
      EuclideanSpace ℂ (Fin d → ZMod N)) x‖ ^ 2 =
      ∑ x : Fin d → ZMod N, ‖piMultiplier N m u x‖ ^ 2 := rfl
  have hcardR : ∑ x : Fin d → ZMod N, ‖(WithLp.toLp 2 u :
      EuclideanSpace ℂ (Fin d → ZMod N)) x‖ ^ 2 =
      ∑ x : Fin d → ZMod N, ‖u x‖ ^ 2 := rfl
  rw [hcardL] at hL; rw [hcardR] at hR
  have hsq : (N : ℝ) ^ d * ∑ x : Fin d → ZMod N, ‖piMultiplier N m u x‖ ^ 2 ≤
      M ^ 2 * ((N : ℝ) ^ d * ∑ x : Fin d → ZMod N, ‖u x‖ ^ 2) := by
    rw [← hL, ← hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [piDFT_piMultiplier, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (m k)]) (hm k))
      (sq_nonneg _)
  have hsq' : ∑ x : Fin d → ZMod N, ‖piMultiplier N m u x‖ ^ 2 ≤
      M ^ 2 * ∑ x : Fin d → ZMod N, ‖u x‖ ^ 2 := by
    have hmul : (N : ℝ) ^ d * ∑ x : Fin d → ZMod N, ‖piMultiplier N m u x‖ ^ 2 ≤
        (N : ℝ) ^ d * (M ^ 2 * ∑ x : Fin d → ZMod N, ‖u x‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul hNd_pos
  have hnn1 : 0 ≤ ∑ x : Fin d → ZMod N, ‖piMultiplier N m u x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ x : Fin d → ZMod N, ‖u x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt hnn1, mul_pow, Real.sq_sqrt hnn2]; exact hsq')
    (mul_nonneg hM (Real.sqrt_nonneg _))

end MultiplierOp

/-! ### 2. Exact Mixed Forward Differences -/

section MixedDiff

/-- Single-coordinate forward difference operator $\Delta_i^b$:
returns $a(\nu + e_i) - a(\nu)$ if $b = \mathrm{true}$, and $a(\nu)$ if $b = \mathrm{false}$. -/
def coordFwdDiff {d : ℕ} (i : Fin d) (b : Bool) (a : (Fin d → ℤ) → ℂ)
    (ν : Fin d → ℤ) : ℂ :=
  if b then a (Function.update ν i (ν i + 1)) - a ν else a ν

theorem coordFwdDiff_def {d : ℕ} (i : Fin d) (b : Bool) (a : (Fin d → ℤ) → ℂ)
    (ν : Fin d → ℤ) :
    coordFwdDiff i b a ν =
      if b then a (Function.update ν i (ν i + 1)) - a ν else a ν := by rfl

/-- Multi-dimensional mixed forward difference operator
$\Delta_1^{\alpha_1} \cdots \Delta_d^{\alpha_d} a$, defined symmetrically via the
inclusion-exclusion sum over subsets of $\{i \in \mathrm{Fin}\, d : \alpha_i = \mathrm{true}\}$. -/
def mixedFwdDiff {d : ℕ} (α : Fin d → Bool) (a : (Fin d → ℤ) → ℂ)
    (ν : Fin d → ℤ) : ℂ :=
  let S₀ := Finset.univ.filter fun i : Fin d ↦ α i = true
  ∑ S ∈ S₀.powerset, ((-1 : ℂ) ^ (S₀ \ S).card) * a (fun i ↦ ν i + if i ∈ S then 1 else 0)

theorem mixedFwdDiff_def {d : ℕ} (α : Fin d → Bool) (a : (Fin d → ℤ) → ℂ)
    (ν : Fin d → ℤ) :
    mixedFwdDiff α a ν =
      ∑ S ∈ (Finset.univ.filter fun i : Fin d ↦ α i = true).powerset,
        ((-1 : ℂ) ^ ((Finset.univ.filter fun i : Fin d ↦ α i = true) \ S).card) *
          a (fun i ↦ ν i + if i ∈ S then 1 else 0) := by rfl

@[simp]
theorem mixedFwdDiff_false {d : ℕ} (a : (Fin d → ℤ) → ℂ) (ν : Fin d → ℤ) :
    mixedFwdDiff (fun _ ↦ false) a ν = a ν := by
  have hemp : (Finset.univ.filter fun _ : Fin d ↦ (false : Bool) = true) = ∅ := by
    ext i; simp
  rw [mixedFwdDiff_def, hemp]; simp

theorem mixedFwdDiff_zero (α : Fin 0 → Bool) (a : (Fin 0 → ℤ) → ℂ) (ν : Fin 0 → ℤ) :
    mixedFwdDiff α a ν = a ν := by
  have hemp : (Finset.univ.filter fun i : Fin 0 ↦ α i = true) = ∅ := by
    ext i; exact i.elim0
  rw [mixedFwdDiff_def, hemp]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty, Finset.card_empty,
    pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte, add_zero]

theorem mixedFwdDiff_congr {d : ℕ} (α : Fin d → Bool) {f g : (Fin d → ℤ) → ℂ} {ν : Fin d → ℤ}
    (h : ∀ μ : Fin d → ℤ, (∀ i : Fin d, μ i = ν i ∨ (α i = true ∧ μ i = ν i + 1)) →
      f μ = g μ) :
    mixedFwdDiff α f ν = mixedFwdDiff α g ν := by
  rw [mixedFwdDiff_def, mixedFwdDiff_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  congr 1; apply h; intro i
  by_cases hi : i ∈ S
  · right; exact ⟨(Finset.mem_filter.mp (hS hi)).2, by simp [hi]⟩
  · left; simp [hi]

private lemma card_sdiff_image_succ {d : ℕ} {T₀ T : Finset (Fin d)} (hT : T ⊆ T₀) :
    (T₀.image Fin.succ \ T.image Fin.succ).card = (T₀ \ T).card := by
  rw [Finset.card_sdiff_of_subset (Finset.image_subset_image hT),
    Finset.card_sdiff_of_subset hT,
    Finset.card_image_of_injective _ (Fin.succ_injective d),
    Finset.card_image_of_injective _ (Fin.succ_injective d)]

theorem mixedFwdDiff_cons_false {d : ℕ} (α : Fin (d + 1) → Bool) (h0 : α 0 = false)
    (a : (Fin (d + 1) → ℤ) → ℂ) (ν₀ : ℤ) (ν' : Fin d → ℤ) :
    mixedFwdDiff α a (Fin.cons ν₀ ν') =
      mixedFwdDiff (fun i ↦ α i.succ) (fun y' ↦ a (Fin.cons ν₀ y')) ν' := by
  rw [mixedFwdDiff_def, mixedFwdDiff_def]
  set S₀ := Finset.univ.filter fun i : Fin (d + 1) ↦ α i = true
  set T₀ := Finset.univ.filter fun i : Fin d ↦ α i.succ = true
  have hS₀ : S₀ = T₀.image Fin.succ := by
    ext i; refine Fin.cases (by simp [S₀, T₀, h0]) (fun j ↦ by simp [S₀, T₀]) i
  symm
  refine Finset.sum_bij (fun T _ ↦ T.image Fin.succ) ?_ ?_ ?_ ?_
  · intro T hT; rw [Finset.mem_powerset] at hT ⊢; rw [hS₀]; exact Finset.image_subset_image hT
  · intro T₁ _ T₂ _ heq; ext j
    have := congrArg (fun X ↦ j.succ ∈ X) heq; simpa [Fin.succ_inj] using this
  · intro S hS
    rw [Finset.mem_powerset, hS₀] at hS
    refine ⟨S.preimage Fin.succ (Fin.succ_injective d).injOn, ?_, ?_⟩
    · rw [Finset.mem_powerset]; intro j hj
      rcases Finset.mem_image.mp (hS (Finset.mem_preimage.mp hj)) with ⟨k, hk, hkj⟩
      rwa [Fin.succ_injective d hkj] at hk
    · ext i; refine Fin.cases ?_ (fun j ↦ by simp [Fin.succ_inj]) i
      simp only [Finset.mem_image, Finset.mem_preimage, false_iff, Fin.succ_ne_zero, and_false,
        exists_false]
      intro hmem; rcases Finset.mem_image.mp (hS hmem) with ⟨k, _, hk⟩
      exact Fin.succ_ne_zero k hk
  · intro T hT
    rw [Finset.mem_powerset] at hT
    rw [hS₀, card_sdiff_image_succ hT]
    congr 2; ext i; refine Fin.cases (by simp) (fun j ↦ by simp [Fin.succ_inj]) i

theorem mixedFwdDiff_cons_true {d : ℕ} (α : Fin (d + 1) → Bool) (h0 : α 0 = true)
    (a : (Fin (d + 1) → ℤ) → ℂ) (ν₀ : ℤ) (ν' : Fin d → ℤ) :
    mixedFwdDiff α a (Fin.cons ν₀ ν') =
      mixedFwdDiff (fun i ↦ α i.succ)
        (fun y' ↦ a (Fin.cons (ν₀ + 1) y') - a (Fin.cons ν₀ y')) ν' := by
  rw [mixedFwdDiff_def, mixedFwdDiff_def]
  set S₀ := Finset.univ.filter fun i : Fin (d + 1) ↦ α i = true
  set T₀ := Finset.univ.filter fun i : Fin d ↦ α i.succ = true
  have hS₀ : S₀ = insert 0 (T₀.image Fin.succ) := by
    ext i; refine Fin.cases (by simp [S₀, T₀, h0]) (fun j ↦ by simp [S₀, T₀]) i
  have h0not : (0 : Fin (d + 1)) ∉ T₀.image Fin.succ := by simp
  have hpow : S₀.powerset = (T₀.image Fin.succ).powerset ∪
      (T₀.image Fin.succ).powerset.image (insert 0) := by
    rw [hS₀, Finset.powerset_insert]
  have hdisj : Disjoint (T₀.image Fin.succ).powerset
      ((T₀.image Fin.succ).powerset.image (insert 0)) := by
    refine Finset.disjoint_left.mpr fun S hS1 hS2 ↦ ?_
    rw [Finset.mem_powerset] at hS1
    rcases Finset.mem_image.mp hS2 with ⟨U, _, rfl⟩
    exact h0not (hS1 (Finset.mem_insert_self 0 U))
  rw [hpow, Finset.sum_union hdisj]
  have hsum1 : ∑ S ∈ (T₀.image Fin.succ).powerset,
        ((-1 : ℂ) ^ (S₀ \ S).card) *
          a (fun i ↦ (Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i + if i ∈ S then 1 else 0) =
      ∑ T ∈ T₀.powerset,
        -((-1 : ℂ) ^ (T₀ \ T).card) *
          a (Fin.cons ν₀ fun j ↦ ν' j + if j ∈ T then 1 else 0) := by
    symm
    refine Finset.sum_bij (fun T _ ↦ T.image Fin.succ) ?_ ?_ ?_ ?_
    · intro T hT; rw [Finset.mem_powerset] at hT ⊢; exact Finset.image_subset_image hT
    · intro T₁ _ T₂ _ heq; ext j
      have := congrArg (fun X ↦ j.succ ∈ X) heq; simpa [Fin.succ_inj] using this
    · intro S hS
      rw [Finset.mem_powerset] at hS
      refine ⟨S.preimage Fin.succ (Fin.succ_injective d).injOn, ?_, ?_⟩
      · rw [Finset.mem_powerset]; intro j hj
        rcases Finset.mem_image.mp (hS (Finset.mem_preimage.mp hj)) with ⟨k, hk, hkj⟩
        rwa [Fin.succ_injective d hkj] at hk
      · ext i; refine Fin.cases ?_ (fun j ↦ by simp [Fin.succ_inj]) i
        simp only [Finset.mem_image, Finset.mem_preimage, false_iff, Fin.succ_ne_zero,
          and_false, exists_false]
        intro hmem; rcases Finset.mem_image.mp (hS hmem) with ⟨k, _, hk⟩
        exact Fin.succ_ne_zero k hk
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hcard : (S₀ \ T.image Fin.succ).card = (T₀ \ T).card + 1 := by
        rw [hS₀, Finset.insert_sdiff_of_notMem _ (by simp),
          Finset.card_insert_of_notMem (by simp), card_sdiff_image_succ hT]
      rw [hcard, pow_succ]
      simp only [mul_neg, mul_one]
      have harg : (fun i ↦ (Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i +
            if i ∈ T.image Fin.succ then 1 else 0) =
          Fin.cons ν₀ (fun j ↦ ν' j + if j ∈ T then 1 else 0) := by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp [Fin.succ_inj]) i
      rw [harg]
  have hsum2 : ∑ S ∈ (T₀.image Fin.succ).powerset.image (insert 0),
        ((-1 : ℂ) ^ (S₀ \ S).card) *
          a (fun i ↦ (Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i + if i ∈ S then 1 else 0) =
      ∑ T ∈ T₀.powerset,
        ((-1 : ℂ) ^ (T₀ \ T).card) *
          a (Fin.cons (ν₀ + 1) fun j ↦ ν' j + if j ∈ T then 1 else 0) := by
    symm
    refine Finset.sum_bij (fun T _ ↦ insert 0 (T.image Fin.succ)) ?_ ?_ ?_ ?_
    · intro T hT
      exact Finset.mem_image.mpr ⟨T.image Fin.succ,
        Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hT)), rfl⟩
    · intro T₁ _ T₂ _ heq; ext j
      have := congrArg (fun X ↦ j.succ ∈ X) heq; simpa [Fin.succ_inj] using this
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨U, hU, rfl⟩
      rw [Finset.mem_powerset] at hU
      refine ⟨U.preimage Fin.succ (Fin.succ_injective d).injOn, ?_, ?_⟩
      · rw [Finset.mem_powerset]; intro j hj
        rcases Finset.mem_image.mp (hU (Finset.mem_preimage.mp hj)) with ⟨k, hk, hkj⟩
        rwa [Fin.succ_injective d hkj] at hk
      · congr 1; ext i; refine Fin.cases ?_ (fun j ↦ by simp [Fin.succ_inj]) i
        simp only [Finset.mem_image, Finset.mem_preimage, false_iff, Fin.succ_ne_zero,
          and_false, exists_false]
        intro hmem; rcases Finset.mem_image.mp (hU hmem) with ⟨k, _, hk⟩
        exact Fin.succ_ne_zero k hk
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hsdiff : S₀ \ insert 0 (T.image Fin.succ) = T₀.image Fin.succ \ T.image Fin.succ := by
        ext i; rw [hS₀]; refine Fin.cases (by simp) (fun j ↦ by simp [Fin.succ_inj]) i
      rw [hsdiff, card_sdiff_image_succ hT]
      congr 2; ext i; refine Fin.cases (by simp) (fun j ↦ by simp [Fin.succ_inj]) i
  rw [hsum1, hsum2, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ by ring

theorem mixedFwdDiff_sub {d : ℕ} (α : Fin d → Bool) (f g : (Fin d → ℤ) → ℂ) (ν : Fin d → ℤ) :
    mixedFwdDiff α (fun y ↦ f y - g y) ν = mixedFwdDiff α f ν - mixedFwdDiff α g ν := by
  simp only [mixedFwdDiff_def, mul_sub, Finset.sum_sub_distrib]

theorem mixedFwdDiff_smul {d : ℕ} (α : Fin d → Bool) (c : ℂ) (f : (Fin d → ℤ) → ℂ)
    (ν : Fin d → ℤ) :
    mixedFwdDiff α (fun y ↦ c * f y) ν = c * mixedFwdDiff α f ν := by
  simp only [mixedFwdDiff_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multiplicative factorization of `mixedFwdDiff` on separable tensor-product symbols
$a(\nu) = \prod_i f_i(\nu_i)$. -/
theorem mixedFwdDiff_prod {d : ℕ} (α : Fin d → Bool) (f : Fin d → ℤ → ℂ) (ν : Fin d → ℤ) :
    mixedFwdDiff α (fun y ↦ ∏ i : Fin d, f i (y i)) ν =
      ∏ i : Fin d, if α i then f i (ν i + 1) - f i (ν i) else f i (ν i) := by
  induction d with
  | zero => simp [mixedFwdDiff_zero]
  | succ d ih =>
    have hν : ν = Fin.cons (ν 0) (Fin.tail ν) := (Fin.cons_self_tail ν).symm
    conv_lhs => rw [hν]
    rw [Fin.prod_univ_succ]
    cases h0 : α 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mixedFwdDiff_cons_false α h0]
      have hfn : (fun y' : Fin d → ℤ ↦
            ∏ i : Fin (d + 1), f i ((Fin.cons (ν 0) y' : Fin (d + 1) → ℤ) i)) =
          fun y' ↦ f 0 (ν 0) * ∏ i : Fin d, f i.succ (y' i) := by
        ext y'; exact Fin.prod_univ_succ _
      rw [hfn, mixedFwdDiff_smul, ih (fun i ↦ α i.succ) (fun i ↦ f i.succ) (Fin.tail ν)]
      rfl
    · simp only [↓reduceIte]
      rw [mixedFwdDiff_cons_true α h0]
      have hfn : (fun y' : Fin d → ℤ ↦
            (∏ i : Fin (d + 1), f i ((Fin.cons (ν 0 + 1) y' : Fin (d + 1) → ℤ) i)) -
              (∏ i : Fin (d + 1), f i ((Fin.cons (ν 0) y' : Fin (d + 1) → ℤ) i))) =
          fun y' ↦ (f 0 (ν 0 + 1) - f 0 (ν 0)) * ∏ i : Fin d, f i.succ (y' i) := by
        ext y'; simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
      rw [hfn, mixedFwdDiff_smul, ih (fun i ↦ α i.succ) (fun i ↦ f i.succ) (Fin.tail ν)]
      rfl

end MixedDiff

end ZMod
