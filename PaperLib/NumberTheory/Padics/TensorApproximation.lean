/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.NumberTheory.Padics.VanDerPut.LocallyConstant

/-!
# Multivariate van der Put Basis and Tensor Approximation on `ℤ_p^r`

This module develops the multivariate van der Put expansion on the `r`-fold product `Fin r → ℤ_[p]`
with values in ultrametric normed groups and rings, together with sharp positive and negative
results on approximation by elementary tensor products:

1. **Multivariate van der Put terms and index boxes**:
   for `n : Fin r → ℕ`, `PadicInt.mvVanDerPutTerm a n : C(Fin r → ℤ_[p], E)` equals `a` on the
   coset box `{z | ∀ i, (z i).appr (p.digits (n i)).length = n i}` and `0` outside it, factoring
   over commutative rings as the pointwise product of one-dimensional van der Put indicators.
2. **Multivariate van der Put coefficients for arbitrary functions**:
   `PadicInt.mvVanDerPutCoeff f n` is defined for all functions `f : (Fin r → ℤ_[p]) → E` by
   iterated coordinatewise differences, satisfies the signed hypercube difference formula over
   subsets of `{i | n i ≠ 0}`, factors multiplicatively on elementary tensors, is biorthogonal to
   `PadicInt.mvVanDerPutTerm`, and satisfies the exact square telescoping identity
   `∑ n ∈ natBox r (p ^ k), mvVanDerPutTerm (mvVanDerPutCoeff f n) n z = f (fun i ↦ (z i).appr k)`.
3. **Multivariate van der Put theorem and `C₀` isometric isomorphism**:
   over any ultrametric normed group `E`, every `f : C(Fin r → ℤ_[p], E)` is the unconditionally
   uniformly convergent sum of `mvVanDerPutTerm (mvVanDerPutCoeff f n) n`; when `E` is complete,
   `PadicInt.mvVanDerPutEquiv S E : C(Fin r → ℤ_[p], E) ≃ₗᵢ[S] C₀(Fin r → ℕ, E)` is a linear
   isometric isomorphism.
4. **Elementary continuous tensor density vs. bounded tensor non-density**:
   finite linear combinations of elementary continuous products `z ↦ ∏ i, φ i (z i)` are dense in
   `C(Fin r → ℤ_[p], R)`, whereas over any infinite set `X` (such as `ℤ_[p]` or `PrueferDual p`) and
   any ultrametric normed field `K`, the diagonal indicator `(x, y) ↦ if x = y then 1 else 0` has
   sup-norm distance `1` from every finite sum of elementary bounded products `∑ m, φ m x * ψ m y`.

## Main declarations

* `PadicInt.leadingTrunc`, `PadicInt.natBox`, `PadicInt.mvVanDerPutTerm`,
  `PadicInt.mvVanDerPutTerm_one_eq_prod`, `PadicInt.norm_mvVanDerPutTerm`.
* `PadicInt.mvVanDerPutCoeff`, `PadicInt.mvVanDerPutCoeff_eq_alternating_sum`,
  `PadicInt.mvVanDerPutCoeff_prod`, `PadicInt.mvVanDerPutCoeff_mvVanDerPutTerm`,
  `PadicInt.sum_natBox_mvVanDerPutTerm_mvVanDerPutCoeff_apply`.
* `PadicInt.norm_mvVanDerPutCoeff_le`, `PadicInt.tendsto_mvVanDerPutCoeff_cofinite`,
  `PadicInt.mvVanDerPutSeries`, `PadicInt.hasSum_mvVanDerPut`, `PadicInt.mvVanDerPutEquiv`.
* `PadicInt.elementaryContinuousSubmodule`, `PadicInt.dense_elementaryContinuousSubmodule`,
  `PadicInt.exists_norm_diagIndicator_sub_sum_mul_ge_one`.
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators ZeroAtInfty

namespace PadicInt

section VanDerPut

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### 1. Leading-Digit Truncation, Finite Boxes, and Multivariate van der Put Terms -/

/-- Deletion `n % p ^ Nat.log p n` of the leading base-`p` digit of `n : ℕ` (`0` at `n = 0`). -/
def leadingTrunc (p n : ℕ) : ℕ :=
  n % p ^ Nat.log p n

@[simp]
theorem leadingTrunc_zero (p : ℕ) : leadingTrunc p 0 = 0 := by
  simp [leadingTrunc]

theorem vanDerPutCoeff_eq_sub_leadingTrunc {E : Type*} [Sub E] (f : ℤ_[p] → E) {n : ℕ}
    (hn : n ≠ 0) :
    vanDerPutCoeff f n = f n - f (leadingTrunc p n : ℕ) :=
  vanDerPutCoeff_of_ne_zero f hn

/-- Finite hypercube `{n : Fin r → ℕ | ∀ i, n i < M}` of multi-indices bounded by `M`. -/
def natBox (r M : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun _ : Fin r ↦ Finset.range M

theorem mem_natBox_iff {r M : ℕ} {n : Fin r → ℕ} :
    n ∈ natBox r M ↔ ∀ i : Fin r, n i < M := by
  simp [natBox, Fintype.mem_piFinset]

@[simp]
theorem card_natBox (r M : ℕ) : (natBox r M).card = M ^ r := by
  simp [natBox]

theorem natBox_zero_dim (M : ℕ) : natBox 0 M = {0} := by
  ext n
  simp [mem_natBox_iff, Subsingleton.elim n 0]

theorem sum_natBox_succ {r M : ℕ} {β : Type*} [AddCommMonoid β] (g : (Fin (r + 1) → ℕ) → β) :
    ∑ n ∈ natBox (r + 1) M, g n =
      ∑ n₀ ∈ Finset.range M, ∑ n' ∈ natBox r M, g (Fin.cons n₀ n') := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun n _ ↦ (n 0, Fin.tail n))
    (fun n hn ↦ ?_)
    (fun a _ b _ hab ↦ ?_)
    (fun q hq ↦ ⟨Fin.cons q.1 q.2, ?_, by simp⟩)
    (fun n _ ↦ by simp)
  · rw [Finset.mem_product, Finset.mem_range, mem_natBox_iff]
    rw [mem_natBox_iff] at hn
    exact ⟨hn 0, fun i ↦ hn i.succ⟩
  · rcases Prod.mk.inj hab with ⟨h0, htail⟩
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h0, htail]
  · rw [Finset.mem_product, Finset.mem_range, mem_natBox_iff] at hq
    rw [mem_natBox_iff]
    intro i
    refine Fin.cases hq.1 (fun j ↦ hq.2 j) i

theorem tendsto_natBox_pow_atTop (r : ℕ) :
    Tendsto (fun k : ℕ ↦ natBox r (p ^ k)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro F
  refine ⟨F.sup fun n ↦ Finset.univ.sup n, fun k hk n hn ↦ mem_natBox_iff.mpr fun i ↦ ?_⟩
  have hi : n i ≤ F.sup fun m ↦ Finset.univ.sup m :=
    le_trans (Finset.le_sup (Finset.mem_univ i)) (Finset.le_sup (f := fun m ↦ Finset.univ.sup m) hn)
  exact lt_of_le_of_lt (hi.trans hk) (Nat.lt_pow_self hp.out.one_lt)

section Term

variable {E : Type*} [TopologicalSpace E] [Zero E]

/-- Multivariate van der Put basis term supported on `{z | ∀ i, (z i).appr ℓ_i = n i}` where
`ℓ_i = (p.digits (n i)).length`, taking value `a` on that clopen box and `0` outside it. -/
noncomputable def mvVanDerPutTerm {r : ℕ} (a : E) (n : Fin r → ℕ) : C(Fin r → ℤ_[p], E) where
  toFun z := if ∀ i : Fin r, (z i).appr (p.digits (n i)).length = n i then a else 0
  continuous_toFun := by
    have hproj : Continuous (fun z : Fin r → ℤ_[p] ↦
        fun i : Fin r ↦ (z i).appr (p.digits (n i)).length) :=
      continuous_pi fun i ↦ (continuous_appr _).comp (continuous_apply i)
    have hdisc : Continuous (fun m : Fin r → ℕ ↦
        if ∀ i : Fin r, m i = n i then a else 0) :=
      continuous_of_discreteTopology
    exact (hdisc.comp hproj).congr fun z ↦ rfl

theorem mvVanDerPutTerm_apply {r : ℕ} (a : E) (n : Fin r → ℕ) (z : Fin r → ℤ_[p]) :
    mvVanDerPutTerm (p := p) a n z =
      if ∀ i : Fin r, (z i).appr (p.digits (n i)).length = n i then a else 0 := by
  rfl

@[simp]
theorem mvVanDerPutTerm_zero_right {r : ℕ} (a : E) :
    mvVanDerPutTerm (p := p) a (0 : Fin r → ℕ) = ContinuousMap.const (Fin r → ℤ_[p]) a := by
  ext z
  simp [mvVanDerPutTerm_apply]

@[simp]
theorem mvVanDerPutTerm_zero_left {r : ℕ} (n : Fin r → ℕ) :
    mvVanDerPutTerm (p := p) (0 : E) n = 0 := by
  ext z
  simp [mvVanDerPutTerm_apply]

@[simp]
theorem mvVanDerPutTerm_natCast_self {r : ℕ} (a : E) (n : Fin r → ℕ) :
    mvVanDerPutTerm (p := p) a n (fun i ↦ (n i : ℤ_[p])) = a := by
  rw [mvVanDerPutTerm_apply, ite_eq_left]
  intro i
  rw [appr_natCast, Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits hp.out.one_lt)]

theorem mvVanDerPutTerm_cons_apply {r : ℕ} (a : E) (n₀ : ℕ) (n' : Fin r → ℕ)
    (z : Fin (r + 1) → ℤ_[p]) :
    mvVanDerPutTerm (p := p) a (Fin.cons n₀ n') z =
      if ∀ i : Fin r, (z i.succ).appr (p.digits (n' i)).length = n' i then
        vanDerPutTerm (p := p) a n₀ (z 0)
      else 0 := by
  rw [mvVanDerPutTerm_apply, vanDerPutTerm_apply]
  have hiff : (∀ i : Fin (r + 1),
      (z i).appr (p.digits (Fin.cons (α := fun _ ↦ ℕ) n₀ n' i)).length =
        Fin.cons (α := fun _ ↦ ℕ) n₀ n' i) ↔
      (z 0).appr (p.digits n₀).length = n₀ ∧
        ∀ i : Fin r, (z i.succ).appr (p.digits (n' i)).length = n' i := by
    simpa only [Fin.cons_zero, Fin.cons_succ] using
      (Fin.forall_fin_succ (P := fun i : Fin (r + 1) ↦
        (z i).appr (p.digits (Fin.cons (α := fun _ ↦ ℕ) n₀ n' i)).length =
          Fin.cons (α := fun _ ↦ ℕ) n₀ n' i))
  by_cases htail : ∀ i : Fin r, (z i.succ).appr (p.digits (n' i)).length = n' i
  · rw [ite_eq_left htail]
    exact if_congr (by simp [hiff, htail]) rfl rfl
  · rw [ite_eq_right htail, ite_eq_right]
    rw [hiff]
    exact fun h ↦ htail h.2

end Term

section TermAlgebra

variable {E : Type*} [TopologicalSpace E]

@[simp]
theorem mvVanDerPutTerm_add {r : ℕ} [AddZeroClass E] [ContinuousAdd E] (a b : E) (n : Fin r → ℕ) :
    mvVanDerPutTerm (p := p) (a + b) n =
      mvVanDerPutTerm (p := p) a n + mvVanDerPutTerm (p := p) b n := by
  ext z
  simp only [mvVanDerPutTerm_apply, ContinuousMap.add_apply]
  split_ifs <;> simp

@[simp]
theorem mvVanDerPutTerm_neg {r : ℕ} [NegZeroClass E] [ContinuousNeg E] (a : E) (n : Fin r → ℕ) :
    mvVanDerPutTerm (p := p) (-a) n = -mvVanDerPutTerm (p := p) a n := by
  ext z
  simp only [mvVanDerPutTerm_apply, ContinuousMap.neg_apply]
  split_ifs <;> simp

@[simp]
theorem mvVanDerPutTerm_smul {S : Type*} {r : ℕ} [Zero E] [SMulZeroClass S E]
    [ContinuousConstSMul S E] (c : S) (a : E) (n : Fin r → ℕ) :
    mvVanDerPutTerm (p := p) (c • a) n = c • mvVanDerPutTerm (p := p) a n := by
  ext z
  simp only [mvVanDerPutTerm_apply, ContinuousMap.smul_apply]
  split_ifs <;> simp

/-- Over any topological commutative semiring `R`, the unit multivariate van der Put term `e_n` is
the pointwise product of the one-dimensional van der Put terms `e_{n_i}(z_i)`. -/
theorem mvVanDerPutTerm_one_eq_prod {R : Type*} [CommSemiring R] [TopologicalSpace R] {r : ℕ}
    (n : Fin r → ℕ) (z : Fin r → ℤ_[p]) :
    mvVanDerPutTerm (p := p) (1 : R) n z =
      ∏ i : Fin r, vanDerPutTerm (p := p) (1 : R) (n i) (z i) := by
  rw [mvVanDerPutTerm_apply]
  by_cases h : ∀ i : Fin r, (z i).appr (p.digits (n i)).length = n i
  · rw [ite_eq_left h]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [vanDerPutTerm_apply, ite_eq_left (h i)]
  · rw [ite_eq_right h]
    push Not at h
    rcases h with ⟨i₀, hi₀⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [vanDerPutTerm_apply, ite_eq_right hi₀]

end TermAlgebra

@[simp]
theorem norm_mvVanDerPutTerm {E : Type*} [SeminormedAddCommGroup E] {r : ℕ}
    (a : E) (n : Fin r → ℕ) :
    ‖mvVanDerPutTerm (p := p) a n‖ = ‖a‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg a)).mpr fun z ↦ ?_) ?_
  · rw [mvVanDerPutTerm_apply]
    split_ifs <;> simp
  · simpa using (mvVanDerPutTerm (p := p) a n).norm_coe_le_norm (fun i ↦ (n i : ℤ_[p]))

/-! ### 2. Multivariate van der Put Coefficients, Hypercube Formula, and Telescoping -/

section Coeff

variable {E : Type*} [AddCommGroup E]

/-- Multivariate van der Put coefficient `c_n(f)` of an arbitrary function
`f : (Fin r → ℤ_[p]) → E`, defined recursively across coordinates by `PadicInt.vanDerPutCoeff`. -/
noncomputable def mvVanDerPutCoeff :
    {r : ℕ} → ((Fin r → ℤ_[p]) → E) → (Fin r → ℕ) → E
  | 0, f, _ => f 0
  | r + 1, f, n =>
      vanDerPutCoeff (p := p)
        (fun x₀ : ℤ_[p] ↦
          mvVanDerPutCoeff (fun x' : Fin r → ℤ_[p] ↦ f (Fin.cons x₀ x')) (Fin.tail n))
        (n 0)

@[simp]
theorem mvVanDerPutCoeff_zero_dim (f : (Fin 0 → ℤ_[p]) → E) (n : Fin 0 → ℕ) :
    mvVanDerPutCoeff (p := p) f n = f 0 := by
  rfl

theorem mvVanDerPutCoeff_succ_dim {r : ℕ} (f : (Fin (r + 1) → ℤ_[p]) → E)
    (n : Fin (r + 1) → ℕ) :
    mvVanDerPutCoeff (p := p) f n =
      vanDerPutCoeff (p := p)
        (fun x₀ : ℤ_[p] ↦
          mvVanDerPutCoeff (p := p) (fun x' : Fin r → ℤ_[p] ↦ f (Fin.cons x₀ x')) (Fin.tail n))
        (n 0) := by
  rfl

@[simp]
theorem mvVanDerPutCoeff_zero_fun {r : ℕ} (n : Fin r → ℕ) :
    mvVanDerPutCoeff (p := p) (0 : (Fin r → ℤ_[p]) → E) n = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [mvVanDerPutCoeff_succ_dim]
    have hfun : (fun x₀ : ℤ_[p] ↦
        mvVanDerPutCoeff (p := p)
          (fun x' : Fin r → ℤ_[p] ↦ (0 : (Fin (r + 1) → ℤ_[p]) → E) (Fin.cons x₀ x'))
          (Fin.tail n)) = 0 :=
      funext fun _ ↦ ih (Fin.tail n)
    rw [hfun]
    rcases eq_or_ne (n 0) 0 with h0 | h0
    · simp [h0]
    · simp [vanDerPutCoeff_of_ne_zero _ h0]

@[simp]
theorem mvVanDerPutCoeff_at_zero {r : ℕ} (f : (Fin r → ℤ_[p]) → E) :
    mvVanDerPutCoeff (p := p) f 0 = f 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [mvVanDerPutCoeff_succ_dim]
    change vanDerPutCoeff (p := p) _ 0 = f 0
    rw [vanDerPutCoeff_zero]
    have htail : Fin.tail (0 : Fin (r + 1) → ℕ) = 0 := rfl
    rw [htail, ih]
    congr 1
    ext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

@[simp]
theorem mvVanDerPutCoeff_add {r : ℕ} (f g : (Fin r → ℤ_[p]) → E) (n : Fin r → ℕ) :
    mvVanDerPutCoeff (p := p) (f + g) n =
      mvVanDerPutCoeff (p := p) f n + mvVanDerPutCoeff (p := p) g n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [mvVanDerPutCoeff_succ_dim, mvVanDerPutCoeff_succ_dim, mvVanDerPutCoeff_succ_dim]
    have hfun : (fun x₀ : ℤ_[p] ↦
        mvVanDerPutCoeff (p := p) (fun x' : Fin r → ℤ_[p] ↦ (f + g) (Fin.cons x₀ x'))
          (Fin.tail n)) =
        (fun x₀ : ℤ_[p] ↦ mvVanDerPutCoeff (p := p) (fun x' ↦ f (Fin.cons x₀ x')) (Fin.tail n)) +
        (fun x₀ : ℤ_[p] ↦ mvVanDerPutCoeff (p := p) (fun x' ↦ g (Fin.cons x₀ x')) (Fin.tail n)) :=
      funext fun x₀ ↦ ih (fun x' ↦ f (Fin.cons x₀ x')) (fun x' ↦ g (Fin.cons x₀ x')) (Fin.tail n)
    rw [hfun, vanDerPutCoeff_add]

@[simp]
theorem mvVanDerPutCoeff_neg {r : ℕ} (f : (Fin r → ℤ_[p]) → E) (n : Fin r → ℕ) :
    mvVanDerPutCoeff (p := p) (-f) n = -mvVanDerPutCoeff (p := p) f n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [mvVanDerPutCoeff_succ_dim, mvVanDerPutCoeff_succ_dim]
    have hfun : (fun x₀ : ℤ_[p] ↦
        mvVanDerPutCoeff (p := p) (fun x' : Fin r → ℤ_[p] ↦ (-f) (Fin.cons x₀ x')) (Fin.tail n)) =
        -(fun x₀ : ℤ_[p] ↦ mvVanDerPutCoeff (p := p) (fun x' ↦ f (Fin.cons x₀ x')) (Fin.tail n)) :=
      funext fun x₀ ↦ ih (fun x' ↦ f (Fin.cons x₀ x')) (Fin.tail n)
    rw [hfun, vanDerPutCoeff_neg]

@[simp]
theorem mvVanDerPutCoeff_sub {r : ℕ} (f g : (Fin r → ℤ_[p]) → E) (n : Fin r → ℕ) :
    mvVanDerPutCoeff (p := p) (f - g) n =
      mvVanDerPutCoeff (p := p) f n - mvVanDerPutCoeff (p := p) g n := by
  rw [sub_eq_add_neg, mvVanDerPutCoeff_add, mvVanDerPutCoeff_neg, sub_eq_add_neg]

@[simp]
theorem mvVanDerPutCoeff_smul {S : Type*} [DistribSMul S E] {r : ℕ} (c : S)
    (f : (Fin r → ℤ_[p]) → E) (n : Fin r → ℕ) :
    mvVanDerPutCoeff (p := p) (c • f) n = c • mvVanDerPutCoeff (p := p) f n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [mvVanDerPutCoeff_succ_dim, mvVanDerPutCoeff_succ_dim]
    have hfun : (fun x₀ : ℤ_[p] ↦
        mvVanDerPutCoeff (p := p) (fun x' : Fin r → ℤ_[p] ↦ (c • f) (Fin.cons x₀ x'))
          (Fin.tail n)) =
        c • (fun x₀ : ℤ_[p] ↦
          mvVanDerPutCoeff (p := p) (fun x' ↦ f (Fin.cons x₀ x')) (Fin.tail n)) :=
      funext fun x₀ ↦ ih (fun x' ↦ f (Fin.cons x₀ x')) (Fin.tail n)
    rw [hfun, vanDerPutCoeff_smul]

/-- Signed hypercube difference formula for `mvVanDerPutCoeff`: summing over all subsets `S` of
active coordinates `{i | n i ≠ 0}`, replacing `n i` by `leadingTrunc p (n i)` on `S` with sign
`(-1) ^ S.card`. -/
theorem mvVanDerPutCoeff_eq_alternating_sum {r : ℕ} (f : (Fin r → ℤ_[p]) → E) (n : Fin r → ℕ) :
    mvVanDerPutCoeff (p := p) f n =
      ∑ S ∈ (Finset.univ.filter fun i : Fin r ↦ n i ≠ 0).powerset,
        (-1 : ℤ) ^ S.card •
          f (fun i ↦ if i ∈ S then (leadingTrunc p (n i) : ℤ_[p]) else (n i : ℤ_[p])) := by
  induction r with
  | zero =>
    have hempty : (Finset.univ.filter fun i : Fin 0 ↦ n i ≠ 0) = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hempty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_zsmul,
      mvVanDerPutCoeff_zero_dim]
    exact congrArg f (Subsingleton.elim _ _)
  | succ r ih =>
    rw [mvVanDerPutCoeff_succ_dim]
    set A' : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ n i.succ ≠ 0
    set B : Finset (Fin (r + 1)) := A'.map ⟨Fin.succ, Fin.succ_injective r⟩
    have h0B : (0 : Fin (r + 1)) ∉ B := by
      simp [B]
    have hB_pow : ∀ x₀ : ℤ_[p],
        ∑ S' ∈ A'.powerset, (-1 : ℤ) ^ S'.card •
            f (Fin.cons x₀ fun i : Fin r ↦
              if i ∈ S' then (leadingTrunc p (n i.succ) : ℤ_[p]) else (n i.succ : ℤ_[p])) =
        ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card •
            f (Fin.cons x₀ fun i : Fin r ↦
              if i.succ ∈ S then (leadingTrunc p (n i.succ) : ℤ_[p]) else (n i.succ : ℤ_[p])) := by
      intro x₀
      refine Finset.sum_bij (fun S' _ ↦ S'.map ⟨Fin.succ, Fin.succ_injective r⟩)
        (fun S' hS' ↦ Finset.mem_powerset.mpr
          (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hS')))
        (fun S₁ _ S₂ _ heq ↦ Finset.map_injective ⟨Fin.succ, Fin.succ_injective r⟩ heq)
        (fun S hS ↦ ?_)
        (fun S' _ ↦ ?_)
      · refine ⟨S.preimage Fin.succ (Fin.succ_injective r).injOn, ?_, ?_⟩
        · rw [Finset.mem_powerset]
          intro i hi
          have hiS : i.succ ∈ S := Finset.mem_preimage.mp hi
          have hiB : i.succ ∈ B := Finset.mem_powerset.mp hS hiS
          simpa [B] using hiB
        · ext j
          simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact hi
          · intro hj
            rcases Finset.mem_map.mp (Finset.mem_powerset.mp hS hj) with ⟨i, _, rfl⟩
            exact ⟨i, hj, rfl⟩
      · rw [Finset.card_map]
        congr 2
        ext j
        refine Fin.cases rfl (fun i ↦ ?_) j
        simp
    by_cases hn0 : n 0 = 0
    · have hA_eq : (Finset.univ.filter fun i : Fin (r + 1) ↦ n i ≠ 0) = B := by
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp [hn0, h0B]
        · simp [B, A']
      rw [hn0, vanDerPutCoeff_zero, ih, hA_eq]
      change ∑ S' ∈ A'.powerset, (-1 : ℤ) ^ S'.card •
          f (Fin.cons 0 fun i : Fin r ↦
            if i ∈ S' then (leadingTrunc p (n i.succ) : ℤ_[p]) else (n i.succ : ℤ_[p])) = _
      rw [hB_pow 0]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      congr 2
      ext j
      refine Fin.cases ?_ (fun _ ↦ rfl) j
      have h0S : (0 : Fin (r + 1)) ∉ S := fun h0 ↦ h0B (Finset.mem_powerset.mp hS h0)
      simp [h0S, hn0]
    · have hA_eq : (Finset.univ.filter fun i : Fin (r + 1) ↦ n i ≠ 0) = insert 0 B := by
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp [hn0]
        · simp [B, A']
      rw [vanDerPutCoeff_eq_sub_leadingTrunc _ hn0, ih, ih, hA_eq, Finset.powerset_insert]
      have hdisj : Disjoint B.powerset (B.powerset.image (insert 0)) := by
        rw [Finset.disjoint_left]
        intro S hS hmem
        rcases Finset.mem_image.mp hmem with ⟨T, _, rfl⟩
        exact h0B (Finset.mem_powerset.mp hS (Finset.mem_insert_self 0 T))
      have hinj : Set.InjOn (insert (0 : Fin (r + 1)))
          (B.powerset : Set (Finset (Fin (r + 1)))) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have h1 : (0 : Fin (r + 1)) ∉ S₁ :=
          fun h0 ↦ h0B (Finset.mem_powerset.mp hS₁ h0)
        have h2 : (0 : Fin (r + 1)) ∉ S₂ :=
          fun h0 ↦ h0B (Finset.mem_powerset.mp hS₂ h0)
        have herase := congrArg (fun U : Finset (Fin (r + 1)) ↦ U.erase 0) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using herase
      rw [Finset.sum_union hdisj, Finset.sum_image hinj]
      change (∑ S' ∈ A'.powerset, (-1 : ℤ) ^ S'.card •
          f (Fin.cons (n 0 : ℤ_[p]) fun i : Fin r ↦
            if i ∈ S' then (leadingTrunc p (n i.succ) : ℤ_[p]) else (n i.succ : ℤ_[p]))) -
        (∑ S' ∈ A'.powerset, (-1 : ℤ) ^ S'.card •
          f (Fin.cons (leadingTrunc p (n 0) : ℤ_[p]) fun i : Fin r ↦
            if i ∈ S' then (leadingTrunc p (n i.succ) : ℤ_[p]) else (n i.succ : ℤ_[p]))) = _
      rw [hB_pow (n 0 : ℤ_[p]), hB_pow (leadingTrunc p (n 0) : ℤ_[p]), sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have h0S : (0 : Fin (r + 1)) ∉ S := fun h0 ↦ h0B (Finset.mem_powerset.mp hS h0)
        congr 2
        ext j
        refine Fin.cases ?_ (fun _ ↦ rfl) j
        simp [h0S]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have h0S : (0 : Fin (r + 1)) ∉ S := fun h0 ↦ h0B (Finset.mem_powerset.mp hS h0)
        rw [Finset.card_insert_of_notMem h0S, pow_succ, mul_neg, mul_one, neg_zsmul]
        congr 3
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp
        · simp [Fin.succ_ne_zero]

/-- Multiplicativity of `mvVanDerPutCoeff` on elementary product functions `z ↦ ∏ i, φ i (z i)`. -/
theorem mvVanDerPutCoeff_prod {R : Type*} [CommRing R] {r : ℕ}
    (φ : Fin r → ℤ_[p] → R) (n : Fin r → ℕ) :
    mvVanDerPutCoeff (p := p) (fun z : Fin r → ℤ_[p] ↦ ∏ i : Fin r, φ i (z i)) n =
      ∏ i : Fin r, vanDerPutCoeff (p := p) (φ i) (n i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [mvVanDerPutCoeff_succ_dim, Fin.prod_univ_succ]
    have hinner : ∀ x₀ : ℤ_[p],
        mvVanDerPutCoeff (p := p)
          (fun x' : Fin r → ℤ_[p] ↦
            ∏ i : Fin (r + 1), φ i (Fin.cons (α := fun _ ↦ ℤ_[p]) x₀ x' i))
          (Fin.tail n) =
        φ 0 x₀ * ∏ i : Fin r, vanDerPutCoeff (p := p) (φ i.succ) (n i.succ) := by
      intro x₀
      have hprod : (fun x' : Fin r → ℤ_[p] ↦
          ∏ i : Fin (r + 1), φ i (Fin.cons (α := fun _ ↦ ℤ_[p]) x₀ x' i)) =
          φ 0 x₀ • (fun x' : Fin r → ℤ_[p] ↦ ∏ i : Fin r, φ i.succ (x' i)) := by
        ext x'
        rw [Pi.smul_apply, smul_eq_mul, Fin.prod_univ_succ]
        rfl
      rw [hprod, mvVanDerPutCoeff_smul, smul_eq_mul, ih (fun i ↦ φ i.succ) (Fin.tail n)]
      rfl
    have houter : (fun x₀ : ℤ_[p] ↦
        mvVanDerPutCoeff (p := p)
          (fun x' : Fin r → ℤ_[p] ↦
            ∏ i : Fin (r + 1), φ i (Fin.cons (α := fun _ ↦ ℤ_[p]) x₀ x' i))
          (Fin.tail n)) =
        (∏ i : Fin r, vanDerPutCoeff (p := p) (φ i.succ) (n i.succ)) • φ 0 := by
      ext x₀
      rw [hinner x₀, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [houter, vanDerPutCoeff_smul, smul_eq_mul, mul_comm]

/-- Biorthogonality between multivariate van der Put coefficients and terms. -/
@[simp]
theorem mvVanDerPutCoeff_mvVanDerPutTerm [TopologicalSpace E] {r : ℕ}
    (a : E) (m n : Fin r → ℕ) :
    mvVanDerPutCoeff (p := p) (mvVanDerPutTerm (p := p) a m) n = if n = m then a else 0 := by
  induction r with
  | zero =>
    rw [mvVanDerPutCoeff_zero_dim, mvVanDerPutTerm_apply]
    simp [Subsingleton.elim n m]
  | succ r ih =>
    rw [mvVanDerPutCoeff_succ_dim]
    have hinner : ∀ x₀ : ℤ_[p],
        mvVanDerPutCoeff (p := p)
          (fun x' : Fin r → ℤ_[p] ↦ mvVanDerPutTerm (p := p) a m (Fin.cons x₀ x')) (Fin.tail n) =
        vanDerPutTerm (p := p) (if Fin.tail n = Fin.tail m then a else 0) (m 0) x₀ := by
      intro x₀
      rw [vanDerPutTerm_apply]
      by_cases hx0 : x₀.appr (p.digits (m 0)).length = m 0
      · rw [ite_eq_left hx0]
        have hfun : (fun x' : Fin r → ℤ_[p] ↦ mvVanDerPutTerm (p := p) a m (Fin.cons x₀ x')) =
            ⇑(mvVanDerPutTerm (p := p) a (Fin.tail m)) := by
          ext x'
          rw [← Fin.cons_self_tail m, mvVanDerPutTerm_cons_apply, vanDerPutTerm_apply]
          simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, ite_eq_left hx0]
          exact (mvVanDerPutTerm_apply a (Fin.tail m) x').symm
        rw [hfun]
        exact ih (Fin.tail m) (Fin.tail n)
      · rw [ite_eq_right hx0]
        have hfun0 : (fun x' : Fin r → ℤ_[p] ↦ mvVanDerPutTerm (p := p) a m (Fin.cons x₀ x')) =
            (0 : (Fin r → ℤ_[p]) → E) := by
          ext x'
          rw [← Fin.cons_self_tail m, mvVanDerPutTerm_cons_apply, vanDerPutTerm_apply]
          simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_right hx0, ite_self, Pi.zero_apply]
        rw [hfun0]
        exact mvVanDerPutCoeff_zero_fun (Fin.tail n)
    have hfun_eq : (fun x₀ : ℤ_[p] ↦
        mvVanDerPutCoeff (p := p)
          (fun x' : Fin r → ℤ_[p] ↦ mvVanDerPutTerm (p := p) a m (Fin.cons x₀ x')) (Fin.tail n)) =
        ⇑(vanDerPutTerm (p := p) (if Fin.tail n = Fin.tail m then a else 0) (m 0)) :=
      funext hinner
    rw [hfun_eq, vanDerPutCoeff_vanDerPutTerm]
    by_cases h0 : n 0 = m 0
    · rw [ite_eq_left h0]
      by_cases htail : Fin.tail n = Fin.tail m
      · rw [ite_eq_left htail, ite_eq_left]
        rw [← Fin.cons_self_tail n, ← Fin.cons_self_tail m, h0, htail]
      · rw [ite_eq_right htail, ite_eq_right]
        exact fun hnm ↦ htail (congrArg Fin.tail hnm)
    · rw [ite_eq_right h0, ite_eq_right]
      exact fun hnm ↦ h0 (congrArg (fun v ↦ v 0) hnm)

/-- **Multivariate telescoping identity**: for every function `f : (Fin r → ℤ_[p]) → E` and every
`k : ℕ`, summing `mvVanDerPutTerm (mvVanDerPutCoeff f n) n z` over `n ∈ natBox r (p ^ k)` recovers
`f` evaluated at the level-`k` coordinatewise truncations `(z i).appr k`. -/
theorem sum_natBox_mvVanDerPutTerm_mvVanDerPutCoeff_apply [TopologicalSpace E] {r : ℕ}
    (f : (Fin r → ℤ_[p]) → E) (z : Fin r → ℤ_[p]) (k : ℕ) :
    ∑ n ∈ natBox r (p ^ k), mvVanDerPutTerm (p := p) (mvVanDerPutCoeff (p := p) f n) n z =
      f (fun i ↦ ((z i).appr k : ℤ_[p])) := by
  induction r with
  | zero =>
    rw [natBox_zero_dim (p ^ k), Finset.sum_singleton, mvVanDerPutCoeff_zero_dim,
      mvVanDerPutTerm_zero_right, ContinuousMap.const_apply]
    exact congrArg f (Subsingleton.elim _ _)
  | succ r ih =>
    rw [sum_natBox_succ, Finset.sum_comm]
    have hinner : ∀ n' ∈ natBox r (p ^ k),
        (∑ n₀ ∈ Finset.range (p ^ k),
          mvVanDerPutTerm (p := p) (mvVanDerPutCoeff (p := p) f (Fin.cons n₀ n'))
            (Fin.cons n₀ n') z) =
        mvVanDerPutTerm (p := p)
          (mvVanDerPutCoeff (p := p)
            (fun x' : Fin r → ℤ_[p] ↦ f (Fin.cons ((z 0).appr k : ℤ_[p]) x')) n')
          n' (Fin.tail z) := by
      intro n' _
      simp_rw [mvVanDerPutTerm_cons_apply]
      by_cases htail : ∀ i : Fin r, (z i.succ).appr (p.digits (n' i)).length = n' i
      · have htail' : ∀ i : Fin r, (Fin.tail z i).appr (p.digits (n' i)).length = n' i := htail
        simp_rw [ite_eq_left htail]
        have hcoeff : ∀ n₀ : ℕ,
            mvVanDerPutCoeff (p := p) f (Fin.cons n₀ n') =
              vanDerPutCoeff (p := p)
                (fun x₀ : ℤ_[p] ↦
                  mvVanDerPutCoeff (p := p) (fun x' ↦ f (Fin.cons x₀ x')) n') n₀ := by
          intro n₀
          rw [mvVanDerPutCoeff_succ_dim, Fin.cons_zero, Fin.tail_cons]
        simp_rw [hcoeff]
        rw [sum_vanDerPutTerm_vanDerPutCoeff_apply, mvVanDerPutTerm_apply, ite_eq_left htail']
      · have htail' : ¬ ∀ i : Fin r, (Fin.tail z i).appr (p.digits (n' i)).length = n' i := htail
        simp_rw [ite_eq_right htail]
        rw [Finset.sum_const_zero, mvVanDerPutTerm_apply, ite_eq_right htail']
    rw [Finset.sum_congr rfl hinner, ih]
    congr 1
    ext j
    exact Fin.cases rfl (fun _ ↦ rfl) j

end Coeff

/-! ### 3. Multivariate van der Put Theorem and `C₀(Fin r → ℕ, E)` Isometric Isomorphism -/

section Normed

/-- Ultrametric finite-sum norm bound: if every term in `s` has norm at most `B ≥ 0`, then the
sum has norm at most `B`. -/
theorem ultra_norm_sum_le {ι E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset ι) (g : ι → E) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, g i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

/-- Strict ultrametric finite-sum norm bound: if every term in `s` has norm strictly less than
`B > 0`, then the sum has norm strictly less than `B`. -/
theorem ultra_norm_sum_lt {ι E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset ι) (g : ι → E) {B : ℝ} (hB : 0 < B) (hg : ∀ i ∈ s, ‖g i‖ < B) :
    ‖∑ i ∈ s, g i‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

/-- Ultrametric sup-norm bound `‖mvVanDerPutCoeff f n‖ ≤ ‖f‖` for continuous `f`. -/
theorem norm_mvVanDerPutCoeff_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {r : ℕ} (f : C(Fin r → ℤ_[p], E)) (n : Fin r → ℕ) :
    ‖mvVanDerPutCoeff (p := p) f n‖ ≤ ‖f‖ := by
  rw [mvVanDerPutCoeff_eq_alternating_sum]
  refine ultra_norm_sum_le _ _ (norm_nonneg f) fun S _ ↦ ?_
  rcases neg_one_pow_eq_or ℤ S.card with hsign | hsign
  · rw [hsign, one_zsmul]
    exact f.norm_coe_le_norm _
  · rw [hsign, neg_one_zsmul, norm_neg]
    exact f.norm_coe_le_norm _

/-- The multivariate van der Put coefficients of a continuous function vanish along `cofinite`. -/
theorem tendsto_mvVanDerPutCoeff_cofinite {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {r : ℕ} (f : C(Fin r → ℤ_[p], E)) :
    Tendsto (mvVanDerPutCoeff (p := p) f) cofinite (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p hδ
  refine (natBox r (p ^ k)).finite_toSet.subset fun n hn ↦ ?_
  by_contra hn_box
  rw [Finset.mem_coe, mem_natBox_iff] at hn_box
  push Not at hn_box
  rcases hn_box with ⟨i₀, hi₀⟩
  have hni₀ : n i₀ ≠ 0 := (pow_pos hp.out.pos k).trans_le hi₀ |>.ne'
  set A : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ n i ≠ 0
  have hi₀A : i₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hni₀⟩
  set B : Finset (Fin r) := A.erase i₀
  have hi₀B : i₀ ∉ B := Finset.notMem_erase i₀ A
  have hAB : insert i₀ B = A := Finset.insert_erase hi₀A
  have hdisj : Disjoint B.powerset (B.powerset.image (insert i₀)) := by
    rw [Finset.disjoint_left]
    intro S hS hmem
    rcases Finset.mem_image.mp hmem with ⟨T, _, rfl⟩
    exact hi₀B (Finset.mem_powerset.mp hS (Finset.mem_insert_self i₀ T))
  have hinj : Set.InjOn (insert i₀) (B.powerset : Set (Finset (Fin r))) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : i₀ ∉ S₁ := fun h0 ↦ hi₀B (Finset.mem_powerset.mp hS₁ h0)
    have h2 : i₀ ∉ S₂ := fun h0 ↦ hi₀B (Finset.mem_powerset.mp hS₂ h0)
    have herase := congrArg (fun U : Finset (Fin r) ↦ U.erase i₀) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using herase
  have hpair : mvVanDerPutCoeff (p := p) f n =
      ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card •
        (f (fun i ↦ if i ∈ S then (leadingTrunc p (n i) : ℤ_[p]) else (n i : ℤ_[p])) -
          f (fun i ↦
            if i ∈ insert i₀ S then (leadingTrunc p (n i) : ℤ_[p]) else (n i : ℤ_[p]))) := by
    rw [mvVanDerPutCoeff_eq_alternating_sum]
    change ∑ S ∈ A.powerset, _ = _
    rw [← hAB, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hi₀S : i₀ ∉ S := fun h0 ↦ hi₀B (Finset.mem_powerset.mp hS h0)
    rw [Finset.card_insert_of_notMem hi₀S, pow_succ, mul_neg, mul_one, neg_zsmul, zsmul_sub,
      sub_eq_add_neg]
  apply hn
  rw [hpair]
  refine ultra_norm_sum_lt B.powerset _ hε fun S hS ↦ ?_
  have hi₀S : i₀ ∉ S := fun h0 ↦ hi₀B (Finset.mem_powerset.mp hS h0)
  have hnorm_eq :
      ‖(-1 : ℤ) ^ S.card •
        (f (fun i ↦ if i ∈ S then (leadingTrunc p (n i) : ℤ_[p]) else (n i : ℤ_[p])) -
          f (fun i ↦ if i ∈ insert i₀ S then (leadingTrunc p (n i) : ℤ_[p])
            else (n i : ℤ_[p])))‖ =
      dist (f (fun i ↦ if i ∈ S then (leadingTrunc p (n i) : ℤ_[p]) else (n i : ℤ_[p])))
        (f (fun i ↦ if i ∈ insert i₀ S then (leadingTrunc p (n i) : ℤ_[p])
          else (n i : ℤ_[p]))) := by
    rcases neg_one_pow_eq_or ℤ S.card with hsign | hsign
    · rw [hsign, one_zsmul, dist_eq_norm]
    · rw [hsign, neg_one_zsmul, norm_neg, dist_eq_norm]
  rw [hnorm_eq]
  refine hf (lt_of_le_of_lt
    ((dist_pi_le_iff (r := (p : ℝ) ^ (-k : ℤ)) (by positivity)).mpr fun i ↦ ?_) hk)
  by_cases hi : i = i₀
  · subst hi
    simp only [hi₀S, ↓reduceIte, Finset.mem_insert_self, dist_eq_norm]
    have hlog : k ≤ Nat.log p (n i) := (Nat.le_log_iff_pow_le hp.out.one_lt hni₀).mpr hi₀
    have happr : ((n i : ℤ_[p]) - (leadingTrunc p (n i) : ℤ_[p])).appr k = 0 := by
      rw [← val_toZModPow_eq_appr, map_sub, toZModPow_eq_natCast_appr, toZModPow_eq_natCast_appr,
        appr_natCast, appr_natCast, leadingTrunc,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow p hlog), sub_self, ZMod.val_zero]
    have hlt1 : 0 < p ^ k := pow_pos hp.out.pos k
    simpa using (appr_eq_iff_norm_sub_le _ hlt1).mp happr
  · simp [Finset.mem_insert, hi]

variable {S E : Type*} [NormedAddCommGroup E]

/-- Multivariate van der Put series `z ↦ ∑' n, mvVanDerPutTerm (a n) n z` associated to a
multi-indexed family `a : (Fin r → ℕ) → E`. -/
noncomputable def mvVanDerPutSeries {r : ℕ} (a : (Fin r → ℕ) → E) : C(Fin r → ℤ_[p], E) :=
  ∑' n : Fin r → ℕ, mvVanDerPutTerm (p := p) (a n) n

variable [IsUltrametricDist E]

/-- **Multivariate van der Put Theorem**: every continuous function `f : C(Fin r → ℤ_[p], E)` into
an ultrametric normed group is the unconditionally uniformly convergent sum of its multivariate van
der Put terms, without requiring completeness of `E`. -/
theorem hasSum_mvVanDerPut {r : ℕ} (f : C(Fin r → ℤ_[p], E)) :
    HasSum (fun n : Fin r → ℕ ↦ mvVanDerPutTerm (p := p) (mvVanDerPutCoeff (p := p) f n) n) f := by
  have hC := NonarchimedeanAddGroup.cauchySeq_sum_of_tendsto_cofinite_zero
    (f := fun n : Fin r → ℕ ↦ mvVanDerPutTerm (p := p) (mvVanDerPutCoeff (p := p) f n) n) (by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_mvVanDerPutTerm] using
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_mvVanDerPutCoeff_cofinite f))
  refine tendsto_nhds_of_cauchySeq_of_subseq hC (tendsto_natBox_pow_atTop (p := p) r) ?_
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  have hid : TendstoUniformly
      (fun k (z : Fin r → ℤ_[p]) ↦ fun i : Fin r ↦ ((z i).appr k : ℤ_[p])) id atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_pow_neg_lt p hε
    filter_upwards [eventually_ge_atTop k] with n hn z
    refine lt_of_le_of_lt
      ((dist_pi_le_iff (r := (p : ℝ) ^ (-k : ℤ)) (by positivity)).mpr fun i ↦ ?_) hk
    change dist (z i) ((z i).appr n : ℤ_[p]) ≤ (p : ℝ) ^ (-k : ℤ)
    rw [dist_eq_norm]
    exact norm_sub_appr_le_of_le (z i) hn
  convert (CompactSpace.uniformContinuous_of_continuous f.continuous).comp_tendstoUniformly hid
    using 1
  · ext k z
    simp only [Function.comp_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      sum_natBox_mvVanDerPutTerm_mvVanDerPutCoeff_apply]
  · rfl

theorem mvVanDerPutSeries_mvVanDerPutCoeff {r : ℕ} (f : C(Fin r → ℤ_[p], E)) :
    mvVanDerPutSeries (p := p) (mvVanDerPutCoeff (p := p) f) = f :=
  (hasSum_mvVanDerPut f).tsum_eq

variable [CompleteSpace E]

theorem hasSum_mvVanDerPutSeries {r : ℕ} {a : (Fin r → ℕ) → E}
    (ha : Tendsto a cofinite (𝓝 0)) :
    HasSum (fun n : Fin r → ℕ ↦ mvVanDerPutTerm (p := p) (a n) n)
      (mvVanDerPutSeries (p := p) a) := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum
  rw [tendsto_zero_iff_norm_tendsto_zero] at ha ⊢
  simpa only [norm_mvVanDerPutTerm] using ha

theorem mvVanDerPutSeries_apply {r : ℕ} {a : (Fin r → ℕ) → E}
    (ha : Tendsto a cofinite (𝓝 0)) (z : Fin r → ℤ_[p]) :
    mvVanDerPutSeries (p := p) a z = ∑' n : Fin r → ℕ, mvVanDerPutTerm (p := p) (a n) n z :=
  (ContinuousMap.hasSum_apply (hasSum_mvVanDerPutSeries ha) z).tsum_eq.symm

theorem mvVanDerPutCoeff_mvVanDerPutSeries {r : ℕ} {a : (Fin r → ℕ) → E}
    (ha : Tendsto a cofinite (𝓝 0)) (n : Fin r → ℕ) :
    mvVanDerPutCoeff (p := p) (mvVanDerPutSeries (p := p) a) n = a n := by
  have hz (z : Fin r → ℤ_[p]) :
      HasSum (fun m : Fin r → ℕ ↦ mvVanDerPutTerm (p := p) (a m) m z)
        (mvVanDerPutSeries (p := p) a z) :=
    ContinuousMap.hasSum_apply (hasSum_mvVanDerPutSeries ha) z
  have hsum : HasSum
      (fun m : Fin r → ℕ ↦ mvVanDerPutCoeff (p := p) (mvVanDerPutTerm (p := p) (a m) m) n)
      (mvVanDerPutCoeff (p := p) (mvVanDerPutSeries (p := p) a) n) := by
    have heq : (fun m : Fin r → ℕ ↦
        mvVanDerPutCoeff (p := p) (mvVanDerPutTerm (p := p) (a m) m) n) =
        fun m : Fin r → ℕ ↦
          ∑ S ∈ (Finset.univ.filter fun i : Fin r ↦ n i ≠ 0).powerset,
            (-1 : ℤ) ^ S.card • mvVanDerPutTerm (p := p) (a m) m
              (fun i ↦ if i ∈ S then (leadingTrunc p (n i) : ℤ_[p]) else (n i : ℤ_[p])) :=
      funext fun m ↦ mvVanDerPutCoeff_eq_alternating_sum _ n
    rw [heq, mvVanDerPutCoeff_eq_alternating_sum]
    refine hasSum_sum fun S _ ↦ ?_
    rcases neg_one_pow_eq_or ℤ S.card with hsign | hsign
    · simpa only [hsign, one_zsmul] using
        hz (fun i ↦ if i ∈ S then (leadingTrunc p (n i) : ℤ_[p]) else (n i : ℤ_[p]))
    · simpa only [hsign, neg_one_zsmul] using
        (hz (fun i ↦ if i ∈ S then (leadingTrunc p (n i) : ℤ_[p]) else (n i : ℤ_[p]))).neg
  simp_rw [mvVanDerPutCoeff_mvVanDerPutTerm] at hsum
  refine hsum.unique ?_
  convert hasSum_ite_eq n (a n) using 2 with m
  rcases eq_or_ne m n with rfl | hm
  · simp
  · simp [hm, hm.symm]

variable (S E) in
/-- **Multivariate van der Put Isometric Isomorphism**: `C(Fin r → ℤ_[p], E)` is linearly
isometric to the discrete model space `C₀(Fin r → ℕ, E)` via `mvVanDerPutCoeff`. -/
noncomputable def mvVanDerPutEquiv [Semiring S] [Module S E] [ContinuousConstSMul S E] {r : ℕ} :
    C(Fin r → ℤ_[p], E) ≃ₗᵢ[S] C₀(Fin r → ℕ, E) where
  toFun f := ZeroAtInftyContinuousMap.mkOfDiscrete (mvVanDerPutCoeff (p := p) f)
    (tendsto_mvVanDerPutCoeff_cofinite f)
  invFun a := mvVanDerPutSeries (p := p) a
  map_add' f g := by ext n; simp
  map_smul' c f := by ext n; simp
  left_inv f := by simpa using mvVanDerPutSeries_mvVanDerPutCoeff f
  right_inv a := ZeroAtInftyContinuousMap.ext fun n ↦ by
    simpa using mvVanDerPutCoeff_mvVanDerPutSeries a.tendsto_cofinite n
  norm_map' f := by
    simp only [LinearEquiv.coe_mk, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine le_antisymm (BoundedContinuousFunction.norm_le (norm_nonneg f) |>.mpr fun n ↦ ?_) ?_
    · simpa using norm_mvVanDerPutCoeff_le f n
    conv_lhs => rw [← mvVanDerPutSeries_mvVanDerPutCoeff f]
    refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun n ↦ ?_)
    rw [norm_mvVanDerPutTerm]
    refine le_trans (le_of_eq ?_) (BoundedContinuousFunction.norm_coe_le_norm _ n)
    simp

variable [Semiring S] [Module S E] [ContinuousConstSMul S E]

@[simp]
theorem mvVanDerPutEquiv_apply {r : ℕ} (f : C(Fin r → ℤ_[p], E)) (n : Fin r → ℕ) :
    mvVanDerPutEquiv (p := p) S E f n = mvVanDerPutCoeff (p := p) f n :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n

theorem mvVanDerPutEquiv_symm_apply {r : ℕ} (a : C₀(Fin r → ℕ, E)) :
    (mvVanDerPutEquiv (p := p) S E).symm a = mvVanDerPutSeries (p := p) a := by
  rfl

@[simp]
theorem mvVanDerPutEquiv_symm_single {r : ℕ} (n : Fin r → ℕ) (a : E) :
    (mvVanDerPutEquiv (p := p) S E).symm (ZeroAtInftyContinuousMap.single n a) =
      mvVanDerPutTerm (p := p) a n := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext m
  rw [mvVanDerPutEquiv_apply, mvVanDerPutCoeff_mvVanDerPutTerm,
    ZeroAtInftyContinuousMap.single_apply]

end Normed

end VanDerPut

/-! ### 4. Density of Continuous Elementary Tensors vs. Bounded Tensor Non-Density -/

/-- Elementary continuous product `(z_0, ..., z_{r-1}) ↦ ∏ i, φ i (z i)` in
`C(Fin r → ℤ_[p], R)`. -/
def elementaryContinuousProd {p : ℕ} [Fact p.Prime] {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [ContinuousMul R] {r : ℕ} (φ : Fin r → C(ℤ_[p], R)) :
    C(Fin r → ℤ_[p], R) where
  toFun z := ∏ i : Fin r, φ i (z i)
  continuous_toFun := by
    have hprod : Continuous (∏ i ∈ (Finset.univ : Finset (Fin r)),
        fun z : Fin r → ℤ_[p] ↦ φ i (z i)) :=
      Finset.prod_induction (fun i : Fin r ↦ fun z : Fin r → ℤ_[p] ↦ φ i (z i))
        (fun g : (Fin r → ℤ_[p]) → R ↦ Continuous g)
        (fun _ _ hf hg ↦ hf.mul hg) continuous_const fun i _ ↦
          (φ i).continuous.comp (continuous_apply i)
    exact hprod.congr fun z ↦ Finset.prod_apply z Finset.univ fun i ↦ fun w ↦ φ i (w i)

@[simp]
theorem elementaryContinuousProd_apply {p : ℕ} [Fact p.Prime] {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [ContinuousMul R] {r : ℕ} (φ : Fin r → C(ℤ_[p], R)) (z : Fin r → ℤ_[p]) :
    elementaryContinuousProd φ z = ∏ i : Fin r, φ i (z i) := by
  rfl

/-- `R`-submodule of `C(Fin r → ℤ_[p], R)` spanned by elementary continuous products. -/
noncomputable def elementaryContinuousSubmodule (p r : ℕ) [Fact p.Prime] (R : Type*)
    [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] :
    Submodule R C(Fin r → ℤ_[p], R) :=
  Submodule.span R (Set.range (elementaryContinuousProd (p := p) (R := R) (r := r)))

/-- Finite `R`-linear combinations of elementary continuous products are dense in
`C(Fin r → ℤ_[p], R)` for every ultrametric normed commutative ring `R`. -/
theorem dense_elementaryContinuousSubmodule {p : ℕ} [Fact p.Prime] (r : ℕ) (R : Type*)
    [NormedCommRing R] [IsUltrametricDist R] :
    Dense (elementaryContinuousSubmodule p r R : Set C(Fin r → ℤ_[p], R)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hconv := (hasSum_mvVanDerPut f).comp (tendsto_natBox_pow_atTop (p := p) r)
  rcases (Metric.tendsto_atTop.mp hconv) ε hε with ⟨k, hk⟩
  refine ⟨∑ n ∈ natBox r (p ^ k),
    mvVanDerPutTerm (p := p) (mvVanDerPutCoeff (p := p) f n) n, ?_, ?_⟩
  · rw [Metric.mem_ball]
    exact hk k le_rfl
  · refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hsmul : mvVanDerPutTerm (p := p) (mvVanDerPutCoeff (p := p) f n) n =
        mvVanDerPutCoeff (p := p) f n • mvVanDerPutTerm (p := p) (1 : R) n := by
      rw [← mvVanDerPutTerm_smul, smul_eq_mul, mul_one]
    rw [hsmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨fun i ↦ vanDerPutTerm (p := p) (1 : R) (n i), ?_⟩
    ext z
    exact (mvVanDerPutTerm_one_eq_prod n z).symm

/-- **Failure of Elementary Bounded Tensor Density**: over any infinite set `X` with decidable
equality (in particular `ℤ_[p]` or `Padic.PrueferDual p`) and any ultrametric normed field `K`, the
diagonal indicator `(x, y) ↦ if x = y then 1 else 0` has supremum distance at least `1` from every
finite sum `∑ m : Fin N, φ m x * ψ m y` of elementary functions. -/
theorem exists_norm_diagIndicator_sub_sum_mul_ge_one {X K : Type*} [Infinite X] [DecidableEq X]
    [NormedField K] [IsUltrametricDist K] {N : ℕ} (φ ψ : Fin N → X → K) :
    ∃ x y : X, 1 ≤ ‖(if x = y then (1 : K) else 0) - ∑ m : Fin N, φ m x * ψ m y‖ := by
  by_contra hlt
  push Not at hlt
  let emb : Fin (N + 1) ↪ X := (Fin.valEmbedding.trans (Infinite.natEmbedding X))
  let P : Matrix (Fin (N + 1)) (Fin N) K := fun i m ↦ φ m (emb i)
  let Q : Matrix (Fin N) (Fin (N + 1)) K := fun m j ↦ ψ m (emb j)
  have hrank : ¬ Function.Injective (Matrix.mulVecLin Q) := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  have hex_ker : ∃ v : Fin (N + 1) → K, v ≠ 0 ∧ Q.mulVec v = 0 := by
    by_contra hall
    push Not at hall
    refine hrank ((LinearMap.ker_eq_bot).mp (Submodule.eq_bot_iff _ |>.mpr fun v hv ↦ ?_))
    by_contra hv0
    exact hall v hv0 hv
  rcases hex_ker with ⟨v, hv_ne, hQv⟩
  rcases Finset.exists_max_image Finset.univ (fun j : Fin (N + 1) ↦ ‖v j‖) Finset.univ_nonempty
    with ⟨i₀, _, hi₀_max⟩
  have hv_pos : 0 < ‖v i₀‖ := by
    rcases Function.ne_iff.mp hv_ne with ⟨j, hj⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hj) (hi₀_max j (Finset.mem_univ j))
  have hPQv : (P * Q).mulVec v i₀ = 0 := by
    rw [← Matrix.mulVec_mulVec, hQv, Matrix.mulVec_zero, Pi.zero_apply]
  have hvi₀ : v i₀ =
      ∑ j : Fin (N + 1),
        ((if emb i₀ = emb j then (1 : K) else 0) - ∑ m : Fin N, φ m (emb i₀) * ψ m (emb j)) *
          v j := by
    have hid : ∑ j : Fin (N + 1), (if emb i₀ = emb j then (1 : K) else 0) * v j = v i₀ := by
      simp
    have hmul : ∑ j : Fin (N + 1), (∑ m : Fin N, φ m (emb i₀) * ψ m (emb j)) * v j =
        (P * Q).mulVec v i₀ := by
      rfl
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hid, hmul, hPQv, sub_zero]
  have hlt_vi₀ :
      ‖∑ j : Fin (N + 1),
        ((if emb i₀ = emb j then (1 : K) else 0) -
          ∑ m : Fin N, φ m (emb i₀) * ψ m (emb j)) * v j‖ < ‖v i₀‖ := by
    refine ultra_norm_sum_lt Finset.univ _ hv_pos fun j _ ↦ ?_
    rw [norm_mul]
    by_cases hvj : v j = 0
    · rw [hvj, norm_zero, mul_zero]
      exact hv_pos
    · have hvj_pos : 0 < ‖v j‖ := norm_pos_iff.mpr hvj
      calc
        ‖(if emb i₀ = emb j then (1 : K) else 0) -
            ∑ m : Fin N, φ m (emb i₀) * ψ m (emb j)‖ * ‖v j‖
          < 1 * ‖v j‖ := mul_lt_mul_of_pos_right (hlt (emb i₀) (emb j)) hvj_pos
        _ = ‖v j‖ := one_mul _
        _ ≤ ‖v i₀‖ := hi₀_max j (Finset.mem_univ j)
  rw [← hvi₀] at hlt_vi₀
  exact lt_irrefl _ hlt_vi₀

end PadicInt
