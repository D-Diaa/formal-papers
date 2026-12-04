module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.InductiveSystem
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.FormalGroup.AddInv
public import TauCeti.RingTheory.FormalGroup.NSMul.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Truncated Hopf Algebras of 1-Dimensional Formal Group Laws

This module constructs the finite free commutative cocommutative Hopf algebra
`PaperLib.BarsottiTate.FormalGroupTrunc F p k` with underlying algebra `R[X] / (X ^ (p ^ k))`
induced by a
1-dimensional formal group law `F` over a commutative ring `R` of prime characteristic `p`.

## Main Definitions & Theorems

- `PaperLib.BarsottiTate.evalPS`, `PaperLib.BarsottiTate.evalFG`: discrete-topology evaluation of
  univariate power
  series and 2-variable formal group laws at nilpotent elements of an `R`-algebra.
- `PaperLib.BarsottiTate.FormalGroupTrunc F p k`: the truncated coordinate algebra `R[X] / (X ^ (p
  ^ k))`,
  equipped with `HopfAlgebra R` and `Coalgebra.IsCocomm R` instances induced by `F`.
- `PaperLib.BarsottiTate.FormalGroupTrunc.convPow_id_gen`: the `m`-th convolution power of the
  identity
  sends the canonical generator `x` to the truncated `m`-series `[m]_F(x)`.
- `PaperLib.BarsottiTate.FormalGroupTrunc.ker_counit_eq_span_gen`: the augmentation ideal is `(x)`.
- `PaperLib.BarsottiTate.FormalGroupTrunc.hopfObj`: `FormalGroupTrunc F p k` as an object of
  `FiniteLocallyFreeBicommutativeHopfAlgCat`.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open TauCeti
open scoped Polynomial TensorProduct

universe u

public section

namespace PaperLib.BarsottiTate

/-! ### Section 1: Nilpotent power-series evaluation -/

section NilpotentEval

private lemma discreteIsLinearTopology (A : Type*) [CommRing A] :
    @IsLinearTopology A A _ _ _ ⊥ := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  refine ⟨Filter.hasBasis_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, fun ⟨_, hN, hNs⟩ ↦
    Filter.mem_of_superset hN hNs⟩⟩
  refine ⟨(⊥ : Ideal A), ?_, fun x hx ↦ ?_⟩
  · rw [nhds_discrete, Filter.mem_pure]; exact Submodule.zero_mem _
  · rw [SetLike.mem_coe, Ideal.mem_bot] at hx; rw [hx]; exact mem_of_mem_nhds hs

private lemma discreteHasEval_of_pow_eq_zero {A : Type*} [CommRing A] {a : A} {N : ℕ}
    (ha : a ^ N = 0) : @PowerSeries.HasEval A _ ⊥ a := by
  let : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
  rw [PowerSeries.hasEval_def, IsTopologicallyNilpotent, nhds_discrete, Filter.tendsto_pure]
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [pow_add, ha, zero_mul]

private lemma discreteMvHasEval_fin {m : ℕ} {A : Type*} [CommRing A] {v : Fin m → A} {N : ℕ}
    (hv : ∀ i, v i ^ N = 0) : @MvPowerSeries.HasEval (Fin m) A _ ⊥ v := by
  let : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
  refine ⟨fun s ↦ (PowerSeries.hasEval_def (v s)).mp (discreteHasEval_of_pow_eq_zero (hv s)), ?_⟩
  rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot

private lemma withDiscreteEval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {P : Prop}
    (h : @DiscreteUniformity R ⊥ → @DiscreteUniformity A ⊥ →
      @DiscreteTopology R ⊥ → @DiscreteTopology A ⊥ →
      @ContinuousSMul R A _ ⊥ ⊥ → @IsLinearTopology A A _ _ _ ⊥ → P) : P := by
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  have : DiscreteTopology R := ⟨rfl⟩; have : DiscreteTopology A := ⟨rfl⟩
  exact h ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨continuous_of_discreteTopology⟩ (discreteIsLinearTopology A)

/-- Evaluation of a univariate power series over `R` at a nilpotent element `a` of an `R`-algebra
`A` via the discrete topology. -/
noncomputable def evalPS {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (a : A) (f : PowerSeries R) : A :=
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  PowerSeries.eval₂ (algebraMap R A) a f

/-- Evaluation of a 1-dimensional formal group law `F` over `R` at a pair of nilpotent elements
`a, b` of an `R`-algebra `A` via the discrete topology. -/
noncomputable def evalFG {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) (a b : A) : A :=
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  MvPowerSeries.eval₂ (algebraMap R A) ![a, b] F.toPowerSeries

/-- Finite-sum formula for `evalPS a f` when `a ^ N = 0`. -/
theorem evalPS_eq_sum {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a : A} {N : ℕ} (ha : a ^ N = 0) (f : PowerSeries R) :
    evalPS a f = ∑ i ∈ Finset.range N, (PowerSeries.coeff i f) • a ^ i := by
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  refine withDiscreteEval (R := R) (A := A) fun _ _ _ _ _ _ ↦ ?_
  have hEval : PowerSeries.HasEval a := discreteHasEval_of_pow_eq_zero ha
  change PowerSeries.eval₂ (algebraMap R A) a f = _
  rw [← PowerSeries.coe_aeval hEval, PowerSeries.aeval_eq_sum hEval, tsum_eq_sum]
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [pow_add, ha, zero_mul, smul_zero]

/-- Finite-sum formula for `evalFG F a b` when `a ^ N = 0` and `b ^ N = 0`. -/
theorem evalFG_eq_sum {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) {a b : A} {N : ℕ} (ha : a ^ N = 0) (hb : b ^ N = 0) :
    evalFG F a b = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) F.toPowerSeries •
        (a ^ i * b ^ j) := by
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  refine withDiscreteEval (R := R) (A := A) fun _ _ _ _ _ _ ↦ ?_
  have hEval : MvPowerSeries.HasEval ![a, b] :=
    discreteMvHasEval_fin (N := N) fun i ↦ by fin_cases i <;> assumption
  change MvPowerSeries.eval₂ (algebraMap R A) ![a, b] F.toPowerSeries = _
  rw [← MvPowerSeries.coe_aeval hEval, MvPowerSeries.aeval_eq_sum hEval]
  let S : Finset (Fin 2 →₀ ℕ) := (Finset.range N ×ˢ Finset.range N).image fun p ↦
    Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_image]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; simp
    · intro p₁ _ p₂ _ h
      have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
      have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
        Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, Nat.reduceEqDiff, add_zero, zero_add] at h0 h1
      exact Prod.ext h0 h1
  · intro d hd
    have hnot : ¬ (d 0 < N ∧ d 1 < N) := fun ⟨h0, h1⟩ ↦ hd <|
      Finset.mem_image.mpr ⟨(d 0, d 1), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr h0, Finset.mem_range.mpr h1⟩, by ext s; fin_cases s <;> simp⟩
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : d 0 < N
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt fun h ↦ hnot ⟨h0, h⟩)
      rw [hk, pow_add, hb, zero_mul, mul_zero, smul_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h0)
      rw [hk, pow_add, ha, zero_mul, zero_mul, smul_zero]

/-- Compatibility of `evalPS` with `R`-algebra homomorphisms. -/
theorem evalPS_map {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) {a : A} {N : ℕ} (ha : a ^ N = 0)
    (f : PowerSeries R) : φ (evalPS a f) = evalPS (φ a) f := by
  have hφa : (φ a) ^ N = 0 := by rw [← map_pow, ha, map_zero]
  rw [evalPS_eq_sum ha, evalPS_eq_sum hφa, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_pow]

/-- Compatibility of `evalFG` with `R`-algebra homomorphisms. -/
theorem evalFG_map {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (F : FormalGroup R) {a b : A} {N : ℕ}
    (ha : a ^ N = 0) (hb : b ^ N = 0) : φ (evalFG F a b) = evalFG F (φ a) (φ b) := by
  have hφa : (φ a) ^ N = 0 := by rw [← map_pow, ha, map_zero]
  have hφb : (φ b) ^ N = 0 := by rw [← map_pow, hb, map_zero]
  rw [evalFG_eq_sum F ha hb, evalFG_eq_sum F hφa hφb, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_mul, map_pow, map_pow]

/-- Evaluating a power series at `0` recovers its constant coefficient. -/
theorem evalPS_zero_arg {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : PowerSeries R) : evalPS (0 : A) f = algebraMap R A f.constantCoeff := by
  rw [evalPS_eq_sum (N := 1) (pow_one 0), Finset.sum_range_one, pow_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, Algebra.smul_def, mul_one]

private lemma evalPS_X {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a : A} {N : ℕ} (ha : a ^ N = 0) : evalPS a (PowerSeries.X : PowerSeries R) = a := by
  rcases N with _ | _ | N
  · have h1 : (1 : A) = 0 := by simpa using ha
    exact (subsingleton_of_zero_eq_one h1.symm).elim _ _
  · rw [pow_one] at ha; subst ha; rw [evalPS_zero_arg]; simp
  · rw [evalPS_eq_sum ha, Finset.sum_eq_single 1 (fun _ _ hi ↦ by simp [PowerSeries.coeff_X, hi])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp

private lemma evalPS_one {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a : A} {N : ℕ} (ha : a ^ N = 0) : evalPS a (1 : PowerSeries R) = 1 := by
  rcases N with _ | N
  · have h1 : (1 : A) = 0 := by simpa using ha
    exact (subsingleton_of_zero_eq_one h1.symm).elim _ _
  · rw [evalPS_eq_sum ha, Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [PowerSeries.coeff_one, hi])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h)]; simp

/-- Multiplicativity of `evalPS` at a nilpotent element. -/
theorem evalPS_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a : A} {N : ℕ} (ha : a ^ N = 0) (f g : PowerSeries R) :
    evalPS a (f * g) = evalPS a f * evalPS a g := by
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  refine withDiscreteEval (R := R) (A := A) fun _ _ _ _ _ _ ↦ ?_
  have hEval : PowerSeries.HasEval a := discreteHasEval_of_pow_eq_zero ha
  change PowerSeries.eval₂ (algebraMap R A) a (f * g) =
    PowerSeries.eval₂ (algebraMap R A) a f * PowerSeries.eval₂ (algebraMap R A) a g
  rw [← PowerSeries.coe_aeval hEval]; exact map_mul (PowerSeries.aeval hEval) f g

private lemma evalPS_add {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a : A} {N : ℕ} (ha : a ^ N = 0) (f g : PowerSeries R) :
    evalPS a (f + g) = evalPS a f + evalPS a g := by
  rw [evalPS_eq_sum ha, evalPS_eq_sum ha, evalPS_eq_sum ha, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, add_smul]

private lemma evalPS_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a : A} {N : ℕ} (ha : a ^ N = 0) (f : PowerSeries R) (k : ℕ) :
    evalPS a (f ^ k) = evalPS a f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, evalPS_one ha]
  | succ k ih => rw [pow_succ, pow_succ, evalPS_mul ha, ih]

private lemma evalPS_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a : A} {N : ℕ} (ha : a ^ N = 0) : evalPS a (0 : PowerSeries R) = 0 := by
  rw [evalPS_eq_sum ha]; simp

/-- Evaluating `X ^ k` at a nilpotent element `a` yields `a ^ k`. -/
theorem evalPS_X_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a : A} {N : ℕ} (ha : a ^ N = 0) (k : ℕ) :
    evalPS a (PowerSeries.X ^ k : PowerSeries R) = a ^ k := by
  rw [evalPS_pow ha, evalPS_X ha]

private lemma evalPS_subst_finTwo {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) {a : A} {N : ℕ} (ha : a ^ N = 0) {f g : PowerSeries R}
    (hf : PowerSeries.HasSubst f) (hg : PowerSeries.HasSubst g) :
    evalPS a (F.toPowerSeries.subst ![f, g]) = evalFG F (evalPS a f) (evalPS a g) := by
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  refine withDiscreteEval (R := R) (A := A) fun _ _ _ _ _ _ ↦ ?_
  exact MvPowerSeries.eval₂_subst_finTwo (σ := Unit) hf hg
    (PowerSeries.hasEval (discreteHasEval_of_pow_eq_zero ha)) F.toPowerSeries

private lemma evalFG_zero_right {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) {a : A} {N : ℕ} (ha : a ^ N = 0) : evalFG F a 0 = a := by
  have hX : PowerSeries.HasSubst (PowerSeries.X : PowerSeries R) := PowerSeries.HasSubst.X ()
  rw [← evalPS_X (R := R) ha, ← evalPS_zero (R := R) ha,
    ← evalPS_subst_finTwo F ha hX PowerSeries.HasSubst.zero,
    F.add_zero hX, evalPS_X ha]

private lemma evalFG_zero_left {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) {a : A} {N : ℕ} (ha : a ^ N = 0) : evalFG F 0 a = a := by
  have hX : PowerSeries.HasSubst (PowerSeries.X : PowerSeries R) := PowerSeries.HasSubst.X ()
  rw [← evalPS_X (R := R) ha, ← evalPS_zero (R := R) ha,
    ← evalPS_subst_finTwo F ha PowerSeries.HasSubst.zero hX,
    F.zero_add hX, evalPS_X ha]

private lemma evalFG_addInv_left {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) {a : A} {N : ℕ} (ha : a ^ N = 0) :
    evalFG F (evalPS a F.addInvX) a = 0 := by
  have hX : PowerSeries.HasSubst (PowerSeries.X : PowerSeries R) := PowerSeries.HasSubst.X ()
  have hsub := evalPS_subst_finTwo F ha F.hasSubst_addInvX hX
  rw [evalPS_X ha, F.subst_addInvX_X_eq_zero, evalPS_zero ha] at hsub
  exact hsub.symm

private lemma evalFG_addInv_right {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) {a : A} {N : ℕ} (ha : a ^ N = 0) :
    evalFG F a (evalPS a F.addInvX) = 0 := by
  have hX : PowerSeries.HasSubst (PowerSeries.X : PowerSeries R) := PowerSeries.HasSubst.X ()
  have hsub := evalPS_subst_finTwo F ha hX F.hasSubst_addInvX
  rw [evalPS_X ha, F.subst_X_addInvX_eq_zero, evalPS_zero ha] at hsub
  exact hsub.symm

private lemma evalPS_nsmulSeries_succ {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) {a : A} {N : ℕ} (ha : a ^ N = 0) (n : ℕ) :
    evalPS a (F.nsmulSeries (n + 1)) = evalFG F (evalPS a (F.nsmulSeries n)) a := by
  have hX : PowerSeries.HasSubst (PowerSeries.X : PowerSeries R) := PowerSeries.HasSubst.X ()
  rw [F.nsmulSeries_succ]
  have hsub := evalPS_subst_finTwo F ha
    (PowerSeries.HasSubst.of_constantCoeff_zero (F.constantCoeff_nsmulSeries n)) hX
  rw [evalPS_X ha] at hsub
  exact hsub

private lemma evalFG_assoc {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) {a b c : A} {N : ℕ} (ha : a ^ N = 0) (hb : b ^ N = 0) (hc : c ^ N = 0) :
    evalFG F (evalFG F a b) c = evalFG F a (evalFG F b c) := by
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  refine withDiscreteEval (R := R) (A := A) fun _ _ _ _ _ _ ↦ ?_
  have hEval : MvPowerSeries.HasEval ![a, b, c] :=
    discreteMvHasEval_fin (N := N) fun i ↦ by fin_cases i <;> assumption
  have hev := congrArg (MvPowerSeries.eval₂ (algebraMap R A) ![a, b, c])
    (F.assoc' (σ := Fin 3) (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1)
      (PowerSeries.HasSubst.X 2))
  have hL1 := MvPowerSeries.eval₂_subst_finTwo
    (F.hasSubst_subst_pair (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1))
    (PowerSeries.HasSubst.X 2) hEval F.toPowerSeries
  have hL2 := MvPowerSeries.eval₂_subst_finTwo
    (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1) hEval F.toPowerSeries
  have hR1 := MvPowerSeries.eval₂_subst_finTwo (PowerSeries.HasSubst.X 0)
    (F.hasSubst_subst_pair (PowerSeries.HasSubst.X 1) (PowerSeries.HasSubst.X 2))
    hEval F.toPowerSeries
  have hR2 := MvPowerSeries.eval₂_subst_finTwo
    (PowerSeries.HasSubst.X 1) (PowerSeries.HasSubst.X 2) hEval F.toPowerSeries
  rw [MvPowerSeries.eval₂_X, MvPowerSeries.eval₂_X] at hL2 hR2
  rw [hL2, MvPowerSeries.eval₂_X] at hL1; rw [hR2, MvPowerSeries.eval₂_X] at hR1
  exact hL1.symm.trans (hev.trans hR1)

private lemma evalFG_comm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) [F.IsComm] {a b : A} {N : ℕ} (ha : a ^ N = 0) (hb : b ^ N = 0) :
    evalFG F a b = evalFG F b a := by
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  refine withDiscreteEval (R := R) (A := A) fun _ _ _ _ _ _ ↦ ?_
  have hEval : MvPowerSeries.HasEval ![a, b] :=
    discreteMvHasEval_fin (N := N) fun i ↦ by fin_cases i <;> assumption
  have hev := congrArg (MvPowerSeries.eval₂ (algebraMap R A) ![a, b])
    (F.comm' (σ := Fin 2) (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1))
  have hL := MvPowerSeries.eval₂_subst_finTwo
    (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 1) hEval F.toPowerSeries
  have hR := MvPowerSeries.eval₂_subst_finTwo
    (PowerSeries.HasSubst.X 1) (PowerSeries.HasSubst.X 0) hEval F.toPowerSeries
  rw [MvPowerSeries.eval₂_X, MvPowerSeries.eval₂_X] at hL hR
  exact hL.symm.trans (hev.trans hR)

/-- Endomorphism compatibility of `F.nsmulSeries n` with `evalFG` at nilpotent elements. -/
theorem evalPS_subst_evalFG {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (F : FormalGroup R) [F.IsComm] {a b : A} {N : ℕ} (ha : a ^ N = 0) (hb : b ^ N = 0)
    (hFG : evalFG F a b ^ N = 0) (n : ℕ) :
    evalPS (evalFG F a b) (F.nsmulSeries n) =
      evalFG F (evalPS a (F.nsmulSeries n)) (evalPS b (F.nsmulSeries n)) := by
  let : UniformSpace R := ⊥; let : UniformSpace A := ⊥
  refine withDiscreteEval (R := R) (A := A) fun _ _ _ _ _ _ ↦ ?_
  have hEval : MvPowerSeries.HasEval ![a, b] :=
    discreteMvHasEval_fin (N := N) fun i ↦ by fin_cases i <;> assumption
  have hEvalFG : PowerSeries.HasEval (evalFG F a b) := discreteHasEval_of_pow_eq_zero hFG
  have hev := congrArg (MvPowerSeries.eval₂ (algebraMap R A) ![a, b])
    (F.subst_toPowerSeries_nsmulSeries n)
  have hL : MvPowerSeries.eval₂ (algebraMap R A) ![a, b]
      (PowerSeries.subst F.toPowerSeries (F.nsmulSeries n)) =
      evalPS (evalFG F a b) (F.nsmulSeries n) := by
    have hEq : (MvPowerSeries.aeval (R := R) hEval) F.toPowerSeries = evalFG F a b :=
      congrFun (MvPowerSeries.coe_aeval hEval) F.toPowerSeries
    have h := PowerSeries.aeval_subst
      (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff)
      (MvPowerSeries.continuous_aeval hEval) (hEq ▸ hEvalFG) (F.nsmulSeries n)
    have h1 : MvPowerSeries.eval₂ (algebraMap R A) ![a, b]
        (PowerSeries.subst F.toPowerSeries (F.nsmulSeries n)) =
        (MvPowerSeries.aeval (R := R) hEval)
          (PowerSeries.subst F.toPowerSeries (F.nsmulSeries n)) :=
      (congrFun (MvPowerSeries.coe_aeval hEval) _).symm
    have h2 : (PowerSeries.aeval (R := R) (hEq ▸ hEvalFG)) (F.nsmulSeries n) =
        evalPS (evalFG F a b) (F.nsmulSeries n) := by
      refine (congrFun (PowerSeries.coe_aeval (hEq ▸ hEvalFG)) (F.nsmulSeries n)).trans ?_
      rw [hEq]; rfl
    exact h1.trans (h.trans h2)
  have hR : MvPowerSeries.eval₂ (algebraMap R A) ![a, b]
      (MvPowerSeries.subst (fun i ↦ (F.nsmulSeries n).toMvPowerSeries i) F.toPowerSeries) =
      evalFG F (evalPS a (F.nsmulSeries n)) (evalPS b (F.nsmulSeries n)) := by
    have hSubst : MvPowerSeries.HasSubst (fun i : Fin 2 ↦ (F.nsmulSeries n).toMvPowerSeries i) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        rw [PowerSeries.toMvPowerSeries_eq_subst]
        exact (MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (PowerSeries.HasSubst.X i).const (fun _ ↦ MvPowerSeries.constantCoeff_X i) _).trans
          (F.constantCoeff_nsmulSeries n)
    rw [MvPowerSeries.eval₂_subst hSubst hEval]
    change MvPowerSeries.eval₂ (algebraMap R A) _ F.toPowerSeries =
      MvPowerSeries.eval₂ (algebraMap R A)
        ![PowerSeries.eval₂ (algebraMap R A) a (F.nsmulSeries n),
          PowerSeries.eval₂ (algebraMap R A) b (F.nsmulSeries n)] F.toPowerSeries
    congr 1; funext i; fin_cases i
    · exact PowerSeries.eval₂_toMvPowerSeries hEval (0 : Fin 2) (F.nsmulSeries n)
    · exact PowerSeries.eval₂_toMvPowerSeries hEval (1 : Fin 2) (F.nsmulSeries n)
  exact hL.symm.trans (hev.trans hR)

private lemma algebra_charP_or_subsingleton {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] [CharP R p] : Subsingleton A ∨ CharP A p := by
  by_cases h : Nontrivial A
  · right
    have hp0 : (p : A) = 0 := by
      rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero R p, map_zero]
    refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩⟩
    by_contra hndvd
    have hbez := Nat.gcd_eq_gcd_ab n p
    rw [(((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).symm).gcd_eq_one] at hbez
    have h1 : (1 : A) = 0 := by
      have := congrArg (Int.cast : ℤ → A) hbez; simp [hn, hp0] at this
    exact zero_ne_one h1.symm
  · exact Or.inl (not_nontrivial_iff_subsingleton.mp h)

/-- In characteristic `p`, `evalFG F a b` satisfies `(evalFG F a b) ^ (p ^ k) = 0` whenever
`a ^ (p ^ k) = 0` and `b ^ (p ^ k) = 0`. -/
theorem evalFG_pow_char_pow_eq_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] [CharP R p] (k : ℕ) (F : FormalGroup R) {a b : A}
    (ha : a ^ p ^ k = 0) (hb : b ^ p ^ k = 0) : evalFG F a b ^ p ^ k = 0 := by
  rcases algebra_charP_or_subsingleton (R := R) (A := A) p with hsub | hchar
  · exact Subsingleton.elim _ _
  · have : ExpChar A p := expChar_prime A p
    rw [evalFG_eq_sum F ha hb, sum_pow_char_pow p k]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [sum_pow_char_pow p k]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · have h0 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 0)
            F.toPowerSeries = 0 := by
          simpa [Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using
            F.zero_constantCoeff
        rw [h0, zero_smul, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)]
      · rw [pow_zero, one_mul, smul_pow, ← pow_mul, mul_comm j, pow_mul, hb, zero_pow hj.ne',
          smul_zero]
    · rw [smul_pow, mul_pow, ← pow_mul, mul_comm i, pow_mul, ha, zero_pow hi.ne',
        zero_mul, smul_zero]

private lemma evalPS_pow_char_pow_eq_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] [CharP R p] (k : ℕ) {f : PowerSeries R} (hf : f.constantCoeff = 0)
    {a : A} (ha : a ^ p ^ k = 0) : evalPS a f ^ p ^ k = 0 := by
  rcases algebra_charP_or_subsingleton (R := R) (A := A) p with hsub | hchar
  · exact Subsingleton.elim _ _
  · have : ExpChar A p := expChar_prime A p
    rw [evalPS_eq_sum ha, sum_pow_char_pow p k]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, zero_smul,
        zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)]
    · rw [smul_pow, ← pow_mul, mul_comm i, pow_mul, ha, zero_pow hi.ne', smul_zero]

/-- Evaluating a power series with constant coefficient `1` at a nilpotent element `a` produces
`1 + a * w` for some `w`. -/
theorem evalPS_of_constantCoeff_one_eq_one_add {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {a : A} {N : ℕ} (ha : a ^ N = 0) {u : PowerSeries R}
    (hu : u.constantCoeff = 1) : ∃ w : A, evalPS a u = 1 + a * w := by
  obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr (show (u - 1).constantCoeff = 0 by simp [hu])
  exact ⟨evalPS a v, by rw [eq_add_of_sub_eq' hv, evalPS_add ha, evalPS_one ha, evalPS_mul ha,
    evalPS_X ha]⟩

/-- Evaluating a power series with constant coefficient `1` at a nilpotent element yields a unit. -/
theorem isUnit_evalPS_of_constantCoeff_one {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {a : A} {N : ℕ} (ha : a ^ N = 0) {u : PowerSeries R}
    (hu : u.constantCoeff = 1) : IsUnit (evalPS a u) := by
  obtain ⟨w, hw⟩ := evalPS_of_constantCoeff_one_eq_one_add ha hu
  rw [hw]; exact IsNilpotent.isUnit_one_add ⟨N, by rw [mul_pow, ha, zero_mul]⟩

end NilpotentEval

/-! ### Section 2: Truncated Hopf algebra of a 1-dimensional formal group law -/

/-- The truncated coordinate algebra `R[X] / (X ^ (p ^ k))` equipped with the Hopf algebra
structure induced by a 1-dimensional formal group law `F` over a characteristic-`p` ring `R`. -/
@[expose] def FormalGroupTrunc {R : Type u} [CommRing R] (_F : FormalGroup R) (p k : ℕ) : Type u :=
  AdjoinRoot (Polynomial.X ^ p ^ k : R[X])

namespace FormalGroupTrunc

variable {R : Type u} [CommRing R] (F : FormalGroup R) (p k : ℕ)

noncomputable instance instCommRing : CommRing (FormalGroupTrunc F p k) :=
  inferInstanceAs (CommRing (AdjoinRoot (Polynomial.X ^ p ^ k : R[X])))

noncomputable instance instAlgebra : Algebra R (FormalGroupTrunc F p k) :=
  inferInstanceAs (Algebra R (AdjoinRoot (Polynomial.X ^ p ^ k : R[X])))

instance instModuleFinite : Module.Finite R (FormalGroupTrunc F p k) :=
  (Polynomial.monic_X_pow (p ^ k)).finite_adjoinRoot

instance instModuleFree : Module.Free R (FormalGroupTrunc F p k) :=
  (Polynomial.monic_X_pow (p ^ k)).free_adjoinRoot

instance instModuleProjective : Module.Projective R (FormalGroupTrunc F p k) :=
  Module.Projective.of_free

/-- Canonical `R`-algebra equivalence identifying `FormalGroupTrunc F p k` with
`AdjoinRoot (Polynomial.X ^ (p ^ k))`. -/
@[expose] noncomputable def toAdjoinRootEquiv :
    FormalGroupTrunc F p k ≃ₐ[R] AdjoinRoot (Polynomial.X ^ p ^ k : R[X]) :=
  AlgEquiv.refl

/-- The canonical nilpotent generator `x = root (X ^ (p ^ k))` of `FormalGroupTrunc F p k`. -/
@[expose] noncomputable def gen : FormalGroupTrunc F p k :=
  AdjoinRoot.root (Polynomial.X ^ p ^ k : R[X])

@[simp] theorem toAdjoinRootEquiv_gen :
    toAdjoinRootEquiv F p k (gen F p k) = AdjoinRoot.root (Polynomial.X ^ p ^ k : R[X]) := rfl

@[simp] theorem gen_pow_eq_zero : gen F p k ^ p ^ k = 0 := by
  change AdjoinRoot.root (Polynomial.X ^ p ^ k : R[X]) ^ p ^ k = 0
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ p ^ k : R[X])
  simpa [Polynomial.eval₂_pow, Polynomial.eval₂_X] using h

theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {g₁ g₂ : FormalGroupTrunc F p k →ₐ[R] A} (h : g₁ (gen F p k) = g₂ (gen F p k)) : g₁ = g₂ :=
  AdjoinRoot.algHom_ext h

/-- Lift an `R`-algebra homomorphism out of `FormalGroupTrunc F p k` by specifying the image of
`gen F p k` with `a ^ (p ^ k) = 0`. -/
@[expose] noncomputable def liftAlgHom {A : Type*} [CommRing A] [Algebra R A] (a : A)
    (ha : a ^ p ^ k = 0) : FormalGroupTrunc F p k →ₐ[R] A :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ p ^ k : R[X]) (Algebra.ofId R A) a
    (by simp [Polynomial.eval₂_pow, Polynomial.eval₂_X, ha])

@[simp] theorem liftAlgHom_gen {A : Type*} [CommRing A] [Algebra R A] (a : A)
    (ha : a ^ p ^ k = 0) : liftAlgHom F p k a ha (gen F p k) = a :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem liftAlgHom_mk {A : Type*} [CommRing A] [Algebra R A] (a : A)
    (ha : a ^ p ^ k = 0) (q : R[X]) :
    liftAlgHom F p k a ha (AdjoinRoot.mk (Polynomial.X ^ p ^ k : R[X]) q) =
      Polynomial.aeval a q := by
  change AdjoinRoot.liftAlgHom (Polynomial.X ^ p ^ k : R[X]) (Algebra.ofId R A) a _
    (AdjoinRoot.mk (Polynomial.X ^ p ^ k : R[X]) q) = _
  rw [AdjoinRoot.liftAlgHom_mk, Polynomial.aeval_def]; rfl

/-- Standard power basis `{1, x, ..., x ^ (p ^ k - 1)}` of `FormalGroupTrunc F p k` over `R`. -/
noncomputable def basis [Nontrivial R] : Module.Basis (Fin (p ^ k)) R (FormalGroupTrunc F p k) :=
  (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow (p ^ k) (R := R))).reindex
    (finCongr (Polynomial.natDegree_X_pow (p ^ k)))

theorem finrank_eq [Nontrivial R] : Module.finrank R (FormalGroupTrunc F p k) = p ^ k := by
  rw [Module.finrank_eq_card_basis (basis F p k), Fintype.card_fin]

/-- The `i`-th element of the standard power basis is `gen F p k ^ i`. -/
@[simp] theorem basis_apply [Nontrivial R] (i : Fin (p ^ k)) :
    basis F p k i = gen F p k ^ (i : ℕ) := by
  change ((AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow (p ^ k) (R := R))).reindex
    (finCongr (Polynomial.natDegree_X_pow (p ^ k)))) i =
    AdjoinRoot.root (Polynomial.X ^ p ^ k : R[X]) ^ (i : ℕ)
  rw [Module.Basis.reindex_apply, AdjoinRoot.powerBasisAux', Module.Basis.coe_ofEquivFun]
  simp only [LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single ((finCongr (Polynomial.natDegree_X_pow (p ^ k))).symm i)
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, Polynomial.monomial_zero_right])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Pi.single_eq_same, ← Polynomial.X_pow_eq_monomial, map_pow, AdjoinRoot.mk_X]
  simp

/-- Nilpotence of `gen F p k ⊗ₜ 1` in the tensor square. -/
theorem gen_tmul_one_pow :
    (gen F p k ⊗ₜ[R] (1 : FormalGroupTrunc F p k)) ^ p ^ k = 0 := by
  rw [Algebra.TensorProduct.tmul_pow, one_pow, gen_pow_eq_zero, TensorProduct.zero_tmul]

/-- Nilpotence of `1 ⊗ₜ gen F p k` in the tensor square. -/
theorem one_tmul_gen_pow :
    ((1 : FormalGroupTrunc F p k) ⊗ₜ[R] gen F p k) ^ p ^ k = 0 := by
  rw [Algebra.TensorProduct.tmul_pow, one_pow, gen_pow_eq_zero, TensorProduct.tmul_zero]

section HopfStructure

variable [Fact p.Prime] [CharP R p]

omit [Fact p.Prime] [CharP R p] in
private lemma comulExpr_eq_evalFG :
    (∑ i ∈ Finset.range (p ^ k), ∑ j ∈ Finset.range (p ^ k),
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) F.toPowerSeries •
        ((gen F p k ^ i) ⊗ₜ[R] (gen F p k ^ j))) =
      evalFG F (gen F p k ⊗ₜ[R] 1) (1 ⊗ₜ[R] gen F p k) := by
  rw [evalFG_eq_sum F (gen_tmul_one_pow F p k) (one_tmul_gen_pow F p k)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Explicit comultiplication algebra homomorphism on `FormalGroupTrunc F p k`. -/
noncomputable def comulAlgHom :
    FormalGroupTrunc F p k →ₐ[R] FormalGroupTrunc F p k ⊗[R] FormalGroupTrunc F p k :=
  liftAlgHom F p k
    (∑ i ∈ Finset.range (p ^ k), ∑ j ∈ Finset.range (p ^ k),
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) F.toPowerSeries •
        ((gen F p k ^ i) ⊗ₜ[R] (gen F p k ^ j)))
    (by
      rw [comulExpr_eq_evalFG]
      exact evalFG_pow_char_pow_eq_zero p k F (gen_tmul_one_pow F p k) (one_tmul_gen_pow F p k))

/-- Explicit counit algebra homomorphism on `FormalGroupTrunc F p k`. -/
noncomputable def counitAlgHom : FormalGroupTrunc F p k →ₐ[R] R :=
  liftAlgHom F p k 0 (zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero))

/-- Explicit antipode algebra homomorphism on `FormalGroupTrunc F p k`. -/
noncomputable def antipodeAlgHom :
    FormalGroupTrunc F p k →ₐ[R] FormalGroupTrunc F p k :=
  liftAlgHom F p k
    (∑ i ∈ Finset.range (p ^ k), PowerSeries.coeff i F.addInvX • gen F p k ^ i)
    (by
      rw [← evalPS_eq_sum (gen_pow_eq_zero F p k) F.addInvX]
      exact evalPS_pow_char_pow_eq_zero p k F.constantCoeff_addInvX (gen_pow_eq_zero F p k))

private lemma comulAlgHom_gen_evalFG :
    comulAlgHom F p k (gen F p k) = evalFG F (gen F p k ⊗ₜ[R] 1) (1 ⊗ₜ[R] gen F p k) := by
  unfold comulAlgHom
  rw [liftAlgHom_gen, comulExpr_eq_evalFG]

private lemma antipodeAlgHom_gen_evalPS :
    antipodeAlgHom F p k (gen F p k) = evalPS (gen F p k) F.addInvX := by
  unfold antipodeAlgHom
  rw [liftAlgHom_gen, ← evalPS_eq_sum (gen_pow_eq_zero F p k) F.addInvX]

omit [CharP R p] in
private lemma counitAlgHom_gen : counitAlgHom F p k (gen F p k) = 0 := by
  unfold counitAlgHom; exact liftAlgHom_gen F p k 0 _

/-- Coassociativity of `comulAlgHom F p k`. -/
theorem comulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc R R R (FormalGroupTrunc F p k) (FormalGroupTrunc F p k)
      (FormalGroupTrunc F p k)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comulAlgHom F p k) (AlgHom.id R _)).comp
          (comulAlgHom F p k)) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (comulAlgHom F p k)).comp
        (comulAlgHom F p k) := by
  apply algHom_ext
  let T := FormalGroupTrunc F p k
  let x : T := gen F p k
  let α := (Algebra.TensorProduct.assoc R R R T T T).toAlgHom
  have hx : (x ⊗ₜ[R] (1 : T)) ^ p ^ k = 0 := gen_tmul_one_pow F p k
  have hy : ((1 : T) ⊗ₜ[R] x) ^ p ^ k = 0 := one_tmul_gen_pow F p k
  have hcx : comulAlgHom F p k x = evalFG F (x ⊗ₜ[R] (1 : T)) ((1 : T) ⊗ₜ[R] x) :=
    comulAlgHom_gen_evalFG F p k
  change α ((Algebra.TensorProduct.map (comulAlgHom F p k) (AlgHom.id R T))
      (comulAlgHom F p k x)) =
    (Algebra.TensorProduct.map (AlgHom.id R T) (comulAlgHom F p k)) (comulAlgHom F p k x)
  rw [hcx, evalFG_map (Algebra.TensorProduct.map (comulAlgHom F p k) (AlgHom.id R T)) F hx hy]
  simp only [Algebra.TensorProduct.map_tmul, hcx, map_one, AlgHom.id_apply]
  have hA : (evalFG F (x ⊗ₜ[R] (1 : T)) ((1 : T) ⊗ₜ[R] x) ⊗ₜ[R] (1 : T)) ^ p ^ k = 0 := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow,
      evalFG_pow_char_pow_eq_zero p k F hx hy, TensorProduct.zero_tmul]
  have hB : ((1 : T ⊗[R] T) ⊗ₜ[R] x) ^ p ^ k = 0 := by
    rw [Algebra.TensorProduct.tmul_pow, gen_pow_eq_zero, TensorProduct.tmul_zero]
  rw [evalFG_map α F hA hB]
  have hmapL : α (evalFG F (x ⊗ₜ[R] (1 : T)) ((1 : T) ⊗ₜ[R] x) ⊗ₜ[R] (1 : T)) =
      evalFG F (x ⊗ₜ[R] ((1 : T) ⊗ₜ[R] (1 : T))) ((1 : T) ⊗ₜ[R] (x ⊗ₜ[R] (1 : T))) := by
    let φ : (T ⊗[R] T) →ₐ[R] (T ⊗[R] (T ⊗[R] T)) := α.comp Algebra.TensorProduct.includeLeft
    change φ (evalFG F (x ⊗ₜ[R] (1 : T)) ((1 : T) ⊗ₜ[R] x)) = _
    rw [evalFG_map φ F hx hy]
    have hφ1 : φ (x ⊗ₜ[R] (1 : T)) = x ⊗ₜ[R] ((1 : T) ⊗ₜ[R] (1 : T)) := by
      simp [φ, α, Algebra.TensorProduct.assoc_tmul]
    have hφ2 : φ ((1 : T) ⊗ₜ[R] x) = (1 : T) ⊗ₜ[R] (x ⊗ₜ[R] (1 : T)) := by
      simp [φ, α, Algebra.TensorProduct.assoc_tmul]
    rw [hφ1, hφ2]
  have hmapR : (1 : T) ⊗ₜ[R] evalFG F (x ⊗ₜ[R] (1 : T)) ((1 : T) ⊗ₜ[R] x) =
      evalFG F ((1 : T) ⊗ₜ[R] (x ⊗ₜ[R] (1 : T))) ((1 : T) ⊗ₜ[R] ((1 : T) ⊗ₜ[R] x)) := by
    let ιR : (T ⊗[R] T) →ₐ[R] (T ⊗[R] (T ⊗[R] T)) := Algebra.TensorProduct.includeRight
    change ιR (evalFG F (x ⊗ₜ[R] (1 : T)) ((1 : T) ⊗ₜ[R] x)) = _
    rw [evalFG_map ιR F hx hy]; rfl
  have hR : (Algebra.TensorProduct.map (AlgHom.id R T) (comulAlgHom F p k))
      (evalFG F (x ⊗ₜ[R] (1 : T)) ((1 : T) ⊗ₜ[R] x)) =
      evalFG F (x ⊗ₜ[R] ((1 : T) ⊗ₜ[R] (1 : T)))
        ((1 : T) ⊗ₜ[R] evalFG F (x ⊗ₜ[R] (1 : T)) ((1 : T) ⊗ₜ[R] x)) := by
    rw [evalFG_map (Algebra.TensorProduct.map (AlgHom.id R T) (comulAlgHom F p k)) F hx hy]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, hcx,
      Algebra.TensorProduct.one_def]
  have hBmap : α ((1 : T ⊗[R] T) ⊗ₜ[R] x) = (1 : T) ⊗ₜ[R] ((1 : T) ⊗ₜ[R] x) := by
    rw [Algebra.TensorProduct.one_def]
    simp [α, Algebra.TensorProduct.assoc_tmul]
  rw [hmapL, hBmap, hR, hmapR]
  have hX : (x ⊗ₜ[R] ((1 : T) ⊗ₜ[R] (1 : T))) ^ p ^ k = 0 := by
    rw [Algebra.TensorProduct.tmul_pow, gen_pow_eq_zero, TensorProduct.zero_tmul]
  have hY : ((1 : T) ⊗ₜ[R] (x ⊗ₜ[R] (1 : T))) ^ p ^ k = 0 := by
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, gen_pow_eq_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  have hZ : ((1 : T) ⊗ₜ[R] ((1 : T) ⊗ₜ[R] x)) ^ p ^ k = 0 := by
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, gen_pow_eq_zero,
      TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  exact evalFG_assoc F hX hY hZ

/-- Left counit axiom for `comulAlgHom F p k` and `counitAlgHom F p k`. -/
theorem comulAlgHom_rTensor_counit :
    (Algebra.TensorProduct.map (counitAlgHom F p k) (AlgHom.id R _)).comp (comulAlgHom F p k) =
      (Algebra.TensorProduct.lid R (FormalGroupTrunc F p k)).symm.toAlgHom := by
  apply algHom_ext
  simp only [AlgHom.comp_apply, comulAlgHom_gen_evalFG]
  rw [evalFG_map _ F (gen_tmul_one_pow F p k) (one_tmul_gen_pow F p k)]
  simp only [Algebra.TensorProduct.map_tmul, counitAlgHom_gen, map_one,
    AlgHom.id_apply, TensorProduct.zero_tmul, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.lid_symm_apply]
  exact evalFG_zero_left F (by
    rw [Algebra.TensorProduct.tmul_pow, gen_pow_eq_zero, TensorProduct.tmul_zero])

/-- Right counit axiom for `comulAlgHom F p k` and `counitAlgHom F p k`. -/
theorem comulAlgHom_lTensor_counit :
    (Algebra.TensorProduct.map (AlgHom.id R _) (counitAlgHom F p k)).comp (comulAlgHom F p k) =
      (Algebra.TensorProduct.rid R R (FormalGroupTrunc F p k)).symm.toAlgHom := by
  apply algHom_ext
  simp only [AlgHom.comp_apply, comulAlgHom_gen_evalFG]
  rw [evalFG_map _ F (gen_tmul_one_pow F p k) (one_tmul_gen_pow F p k)]
  simp only [Algebra.TensorProduct.map_tmul, counitAlgHom_gen, map_one,
    AlgHom.id_apply, TensorProduct.tmul_zero, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.rid_symm_apply]
  exact evalFG_zero_right F (by
    rw [Algebra.TensorProduct.tmul_pow, gen_pow_eq_zero, TensorProduct.zero_tmul])

/-- Bialgebra structure on `FormalGroupTrunc F p k` induced by `F`. -/
noncomputable instance instBialgebra : Bialgebra R (FormalGroupTrunc F p k) :=
  Bialgebra.ofAlgHom (comulAlgHom F p k) (counitAlgHom F p k)
    (comulAlgHom_coassoc F p k) (comulAlgHom_rTensor_counit F p k)
    (comulAlgHom_lTensor_counit F p k)

/-- Left antipode axiom on `FormalGroupTrunc F p k`. -/
theorem antipodeAlgHom_mul_left :
    (Algebra.TensorProduct.lift (antipodeAlgHom F p k) (AlgHom.id R _) fun _ ↦ Commute.all _).comp
        (Bialgebra.comulAlgHom R (FormalGroupTrunc F p k)) =
      (Algebra.ofId R (FormalGroupTrunc F p k)).comp
        (Bialgebra.counitAlgHom R (FormalGroupTrunc F p k)) := by
  apply algHom_ext
  let μL := Algebra.TensorProduct.lift (antipodeAlgHom F p k)
    (AlgHom.id R (FormalGroupTrunc F p k)) fun _ _ ↦ Commute.all _ _
  have hL : (μL.comp (Bialgebra.comulAlgHom R (FormalGroupTrunc F p k))) (gen F p k) =
      μL (comulAlgHom F p k (gen F p k)) := rfl
  have hR : ((Algebra.ofId R (FormalGroupTrunc F p k)).comp
      (Bialgebra.counitAlgHom R (FormalGroupTrunc F p k))) (gen F p k) =
      algebraMap R (FormalGroupTrunc F p k) (counitAlgHom F p k (gen F p k)) := rfl
  rw [hL, hR, counitAlgHom_gen, map_zero, comulAlgHom_gen_evalFG,
    evalFG_map μL F (gen_tmul_one_pow F p k) (one_tmul_gen_pow F p k)]
  have h1 : μL (gen F p k ⊗ₜ[R] (1 : FormalGroupTrunc F p k)) = evalPS (gen F p k) F.addInvX := by
    rw [Algebra.TensorProduct.lift_tmul, antipodeAlgHom_gen_evalPS, AlgHom.id_apply, mul_one]
  have h2 : μL ((1 : FormalGroupTrunc F p k) ⊗ₜ[R] gen F p k) = gen F p k := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, AlgHom.id_apply, one_mul]
  rw [h1, h2]
  exact evalFG_addInv_left F (gen_pow_eq_zero F p k)

/-- Right antipode axiom on `FormalGroupTrunc F p k`. -/
theorem antipodeAlgHom_mul_right :
    (Algebra.TensorProduct.lift (AlgHom.id R _) (antipodeAlgHom F p k)
      fun _ _ ↦ Commute.all _ _).comp (Bialgebra.comulAlgHom R (FormalGroupTrunc F p k)) =
      (Algebra.ofId R (FormalGroupTrunc F p k)).comp
        (Bialgebra.counitAlgHom R (FormalGroupTrunc F p k)) := by
  apply algHom_ext
  let μR := Algebra.TensorProduct.lift (AlgHom.id R (FormalGroupTrunc F p k))
    (antipodeAlgHom F p k) fun _ _ ↦ Commute.all _ _
  have hL : (μR.comp (Bialgebra.comulAlgHom R (FormalGroupTrunc F p k))) (gen F p k) =
      μR (comulAlgHom F p k (gen F p k)) := rfl
  have hR : ((Algebra.ofId R (FormalGroupTrunc F p k)).comp
      (Bialgebra.counitAlgHom R (FormalGroupTrunc F p k))) (gen F p k) =
      algebraMap R (FormalGroupTrunc F p k) (counitAlgHom F p k (gen F p k)) := rfl
  rw [hL, hR, counitAlgHom_gen, map_zero, comulAlgHom_gen_evalFG,
    evalFG_map μR F (gen_tmul_one_pow F p k) (one_tmul_gen_pow F p k)]
  have h1 : μR (gen F p k ⊗ₜ[R] (1 : FormalGroupTrunc F p k)) = gen F p k := by
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one]
  have h2 : μR ((1 : FormalGroupTrunc F p k) ⊗ₜ[R] gen F p k) = evalPS (gen F p k) F.addInvX := by
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, antipodeAlgHom_gen_evalPS, one_mul]
  rw [h1, h2]
  exact evalFG_addInv_right F (gen_pow_eq_zero F p k)

/-- Hopf algebra structure on `FormalGroupTrunc F p k` induced by `F` and its formal inverse
`F.addInvX`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (FormalGroupTrunc F p k) :=
  HopfAlgebra.ofAlgHom (antipodeAlgHom F p k) (antipodeAlgHom_mul_left F p k)
    (antipodeAlgHom_mul_right F p k)

/-- Cocommutativity of `FormalGroupTrunc F p k` when `F` is a commutative formal group law. -/
instance instIsCocomm [F.IsComm] : Coalgebra.IsCocomm R (FormalGroupTrunc F p k) := by
  refine ⟨?_⟩
  have hAlg : (Algebra.TensorProduct.comm R (FormalGroupTrunc F p k)
      (FormalGroupTrunc F p k)).toAlgHom.comp (Bialgebra.comulAlgHom R (FormalGroupTrunc F p k)) =
      Bialgebra.comulAlgHom R (FormalGroupTrunc F p k) := by
    apply algHom_ext
    let τ := (Algebra.TensorProduct.comm R (FormalGroupTrunc F p k)
      (FormalGroupTrunc F p k)).toAlgHom
    have hL : (τ.comp (Bialgebra.comulAlgHom R (FormalGroupTrunc F p k))) (gen F p k) =
        τ (comulAlgHom F p k (gen F p k)) := rfl
    have hR : (Bialgebra.comulAlgHom R (FormalGroupTrunc F p k)) (gen F p k) =
        comulAlgHom F p k (gen F p k) := rfl
    rw [hL, hR, comulAlgHom_gen_evalFG,
      evalFG_map τ F (gen_tmul_one_pow F p k) (one_tmul_gen_pow F p k)]
    have h1 : τ (gen F p k ⊗ₜ[R] (1 : FormalGroupTrunc F p k)) = 1 ⊗ₜ[R] gen F p k :=
      Algebra.TensorProduct.comm_tmul R _ _
    have h2 : τ ((1 : FormalGroupTrunc F p k) ⊗ₜ[R] gen F p k) = gen F p k ⊗ₜ[R] 1 :=
      Algebra.TensorProduct.comm_tmul R _ _
    rw [h1, h2]
    exact evalFG_comm F (one_tmul_gen_pow F p k) (gen_tmul_one_pow F p k)
  exact congrArg AlgHom.toLinearMap hAlg

@[simp] theorem counit_gen : Coalgebra.counit (R := R) (gen F p k) = 0 :=
  counitAlgHom_gen F p k

/-- Formula for `Coalgebra.comul (gen F p k)` in terms of `evalFG`. -/
theorem comul_gen_evalFG :
    Coalgebra.comul (R := R) (gen F p k) = evalFG F (gen F p k ⊗ₜ[R] 1) (1 ⊗ₜ[R] gen F p k) :=
  comulAlgHom_gen_evalFG F p k

@[simp] theorem comul_gen :
    Coalgebra.comul (R := R) (gen F p k) =
      ∑ i ∈ Finset.range (p ^ k), ∑ j ∈ Finset.range (p ^ k),
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) F.toPowerSeries •
          ((gen F p k ^ i) ⊗ₜ[R] (gen F p k ^ j)) := by
  change comulAlgHom F p k (gen F p k) = _
  unfold comulAlgHom
  exact liftAlgHom_gen F p k _ _

@[simp] theorem antipode_gen :
    HopfAlgebra.antipode R (gen F p k) =
      ∑ i ∈ Finset.range (p ^ k), PowerSeries.coeff i F.addInvX • gen F p k ^ i := by
  change antipodeAlgHom F p k (gen F p k) = _
  unfold antipodeAlgHom
  exact liftAlgHom_gen F p k _ _

/-- The `m`-th convolution power of the identity on `FormalGroupTrunc F p k` sends `gen F p k` to
`evalPS (gen F p k) (F.nsmulSeries m)`. -/
theorem convPow_id_gen_evalPS (m : ℕ) :
    ((WithConv.toConv (AlgHom.id R (FormalGroupTrunc F p k))) ^ m).ofConv (gen F p k) =
      evalPS (gen F p k) (F.nsmulSeries m) := by
  induction m with
  | zero =>
    rw [pow_zero, AlgHom.convOne_def, WithConv.ofConv_toConv, AlgHom.comp_apply,
      Bialgebra.counitAlgHom_apply, counit_gen, map_zero, F.nsmulSeries_zero,
      evalPS_zero (gen_pow_eq_zero F p k)]
  | succ m ih =>
    rw [pow_succ, AlgHom.convMul_apply, comul_gen_evalFG,
      evalFG_map _ F (gen_tmul_one_pow F p k) (one_tmul_gen_pow F p k)]
    simp only [Algebra.TensorProduct.lift_tmul, map_one, AlgHom.id_apply, mul_one, one_mul, ih]
    exact (evalPS_nsmulSeries_succ F (gen_pow_eq_zero F p k) m).symm

/-- The `m`-th convolution power of the identity on `FormalGroupTrunc F p k` sends `gen F p k` to
the truncated `m`-series `[m]_F(x)`. -/
theorem convPow_id_gen (m : ℕ) :
    ((WithConv.toConv (AlgHom.id R (FormalGroupTrunc F p k))) ^ m).ofConv (gen F p k) =
      ∑ i ∈ Finset.range (p ^ k), PowerSeries.coeff i (F.nsmulSeries m) • gen F p k ^ i := by
  rw [convPow_id_gen_evalPS, evalPS_eq_sum (gen_pow_eq_zero F p k)]

/-- The augmentation ideal of `FormalGroupTrunc F p k` is the principal ideal `(x)`. -/
theorem ker_counit_eq_span_gen :
    RingHom.ker (Bialgebra.counitAlgHom R (FormalGroupTrunc F p k)).toRingHom =
      Ideal.span {gen F p k} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective (g := (Polynomial.X ^ p ^ k : R[X])) y
    have hc0 : q.coeff 0 = 0 := by
      have h1 : counitAlgHom F p k (AdjoinRoot.mk (Polynomial.X ^ p ^ k : R[X]) q) = 0 := hy
      rw [counitAlgHom, liftAlgHom_mk, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at h1
      exact h1
    obtain ⟨r, rfl⟩ := Polynomial.X_dvd_iff.mpr hc0
    rw [map_mul, AdjoinRoot.mk_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact counit_gen F p k

/-- `FormalGroupTrunc F p k` bundled as an object of `FiniteLocallyFreeBicommutativeHopfAlgCat`. -/
noncomputable abbrev hopfObj [F.IsComm] : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
  FiniteLocallyFreeBicommutativeHopfAlgCat.of R (FormalGroupTrunc F p k)

end HopfStructure

end FormalGroupTrunc

end PaperLib.BarsottiTate
