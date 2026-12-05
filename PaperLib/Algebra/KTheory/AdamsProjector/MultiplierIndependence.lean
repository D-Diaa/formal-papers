module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplier Independence of Adams Weight Spaces and Filtered Splitting

This module develops Kratzer's simultaneous Adams weight eigenspace theory on filtered modules
and Soulé's polynomial expansion characterization of Adams weight decompositions over general
commutative rings, following C. Kratzer (*Opérations d'Adams et représentations de groupes*,
Comment. Math. Helv. 55 (1980), 233–254, Proposition 4.3 and Theorem 5.1) and C. Soulé
(*Opérations en $K$-théorie algébrique*, Canad. J. Math. 37 (1985), 488–550, Section 1.4).

## Main declarations

* `AdamsSemigroupAction`, `simultaneousWeightSpace`, `singleMultiplierEigenspace`
* `FilteredAdamsModule`, `PairwiseUnitWeightDiff`
* `singleEigenspace_le_filt`, `singleEigenspace_inf_filt_succ_eq_bot`
* `singleMultiplierEigenspace_eq_simultaneousWeightSpace`,
  `singleMultiplierEigenspace_eq_of_two_multipliers`
* `IsWeightProjectorFamily`, `weightProjector_unique`, `adamsMultiplierProjector`,
  `adamsMultiplierProjector_eq_of_two_multipliers`, `gradedWeightEquiv`
* `weightDecomposition_iff_polynomialExpansion_of_pairwiseUnit`,
  `weightDecomposition_iff_polynomialExpansion_of_isUnit_factorial`
* `upperShearModule`, `twistedPrimeAction`, `modTwoFilteredModule`
-/

public section

namespace PaperLib.KTheory.AdamsProjector.MultiplierIndependence

open scoped BigOperators Polynomial

/-! ### 1. Adams Semigroup Module Actions and Weight Eigenspaces -/

/-- A multiplicative semigroup action of positive Adams operations `ψᵏ` (`k ≥ 1`) by `R`-linear
endomorphisms on an `R`-module `M`, normalized by `ψ¹ = id` and `ψᵏ ∘ ψᵐ = ψᵏᵐ` (`k, m ≥ 1`). -/
structure AdamsSemigroupAction (R : Type*) (M : Type*)
    [CommRing R] [AddCommGroup M] [Module R M] where
  /-- Family of `R`-linear Adams endomorphisms indexed by natural-number multipliers `k : ℕ`. -/
  psi : ℕ → (M →ₗ[R] M)
  /-- Normalization of the first Adams operation as the identity map. -/
  psi_one : psi 1 = LinearMap.id
  /-- Multiplicativity of Adams operations across positive multipliers `k, m ≥ 1`. -/
  psi_mul : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → (psi k).comp (psi m) = psi (k * m)

/-- Pure scalar Adams action of weight `j`, under which `ψᵏ` acts as multiplication by `kʲ`. -/
def pureWeightAction (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (j : ℕ) : AdamsSemigroupAction R M where
  psi k := ((k ^ j : ℕ) : R) • LinearMap.id
  psi_one := by simp
  psi_mul _ _ _ _ := LinearMap.ext fun _ ↦ by simp [mul_pow, smul_smul]

section SemigroupFoundations

variable {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Two Adams semigroup actions coincide whenever their underlying endomorphism families agree. -/
@[ext]
theorem AdamsSemigroupAction.ext {act₁ act₂ : AdamsSemigroupAction R M}
    (h : ∀ k : ℕ, act₁.psi k = act₂.psi k) : act₁ = act₂ := by
  cases act₁
  cases act₂
  simpa using funext h

@[simp]
theorem psi_one_apply (act : AdamsSemigroupAction R M) (x : M) : act.psi 1 x = x :=
  DFunLike.congr_fun act.psi_one x

/-- Pointwise multiplicativity `ψᵏ(ψᵐ(x)) = ψᵏᵐ(x)` for positive multipliers `k, m ≥ 1`. -/
theorem psi_mul_apply (act : AdamsSemigroupAction R M) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (x : M) :
    act.psi k (act.psi m x) = act.psi (k * m) x :=
  DFunLike.congr_fun (act.psi_mul k m hk hm) x

/-- Any two positive Adams operations commute as `R`-linear maps. -/
theorem psi_comp_comm (act : AdamsSemigroupAction R M) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (act.psi k).comp (act.psi m) = (act.psi m).comp (act.psi k) := by
  rw [act.psi_mul k m hk hm, act.psi_mul m k hm hk, Nat.mul_comm]

/-- Pointwise commutativity `ψᵏ(ψᵐ(x)) = ψᵐ(ψᵏ(x))` for positive multipliers `k, m ≥ 1`. -/
theorem psi_comm_apply (act : AdamsSemigroupAction R M) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (x : M) :
    act.psi k (act.psi m x) = act.psi m (act.psi k x) :=
  DFunLike.congr_fun (psi_comp_comm act hk hm) x

/-- The `n`-th iterate power `(ψᵏ)ⁿ` in `Module.End R M` equals `ψ^{kⁿ}` for `k ≥ 1`. -/
theorem psi_pow (act : AdamsSemigroupAction R M) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (act.psi k) ^ n = act.psi (k ^ n) := by
  induction n with
  | zero => exact act.psi_one.symm
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    exact act.psi_mul (k ^ n) k (Nat.one_le_pow n k hk) hk

@[simp]
theorem pureWeightAction_psi_apply (j k : ℕ) (x : M) :
    (pureWeightAction R M j).psi k x = ((k ^ j : ℕ) : R) • x := by rfl

/-- Simultaneous `j`-th Adams weight eigenspace `{x ∈ M | ∀ k ≥ 1, ψᵏ(x) = kʲ • x}`. -/
def simultaneousWeightSpace (act : AdamsSemigroupAction R M) (j : ℕ) : Submodule R M where
  carrier := {x : M | ∀ k : ℕ, 1 ≤ k → act.psi k x = ((k ^ j : ℕ) : R) • x}
  add_mem' {_ _} hx hy k hk := by rw [map_add, hx k hk, hy k hk, smul_add]
  zero_mem' _ _ := by rw [map_zero, smul_zero]
  smul_mem' c {_} hx k hk := by rw [map_smul, hx k hk, smul_comm]

/-- Membership characterization for `simultaneousWeightSpace`. -/
theorem mem_simultaneousWeightSpace_iff (act : AdamsSemigroupAction R M) (j : ℕ) {x : M} :
    x ∈ simultaneousWeightSpace act j ↔
      ∀ k : ℕ, 1 ≤ k → act.psi k x = ((k ^ j : ℕ) : R) • x := by exact Iff.rfl

/-- Single-multiplier weight-`j` eigenspace `ker (ψ^{k₀} - k₀ʲ • id)` attached to `k₀ : ℕ`. -/
def singleMultiplierEigenspace (act : AdamsSemigroupAction R M) (k₀ j : ℕ) : Submodule R M :=
  LinearMap.ker (act.psi k₀ - ((k₀ ^ j : ℕ) : R) • LinearMap.id)

@[simp]
theorem mem_singleMultiplierEigenspace_iff (act : AdamsSemigroupAction R M)
    (k₀ j : ℕ) {x : M} :
    x ∈ singleMultiplierEigenspace act k₀ j ↔ act.psi k₀ x = ((k₀ ^ j : ℕ) : R) • x := by
  simp [singleMultiplierEigenspace, sub_eq_zero]

theorem singleMultiplierEigenspace_one (act : AdamsSemigroupAction R M) (j : ℕ) :
    singleMultiplierEigenspace act 1 j = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ by simp [mem_singleMultiplierEigenspace_iff]

/-- `simultaneousWeightSpace act j ≤ singleMultiplierEigenspace act k₀ j` for every `k₀ ≥ 1`. -/
theorem simultaneousWeightSpace_le_singleMultiplierEigenspace
    (act : AdamsSemigroupAction R M) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (j : ℕ) :
    simultaneousWeightSpace act j ≤ singleMultiplierEigenspace act k₀ j :=
  fun _ hx ↦ (mem_singleMultiplierEigenspace_iff act k₀ j).mpr (hx k₀ hk₀)

/-- Every `ψᵐ` (`m ≥ 1`) preserves `singleMultiplierEigenspace act k₀ j` when `k₀ ≥ 1`. -/
theorem psi_mem_singleMultiplierEigenspace (act : AdamsSemigroupAction R M)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) {j : ℕ} {x : M}
    (hx : x ∈ singleMultiplierEigenspace act k₀ j) :
    act.psi m x ∈ singleMultiplierEigenspace act k₀ j := by
  rw [mem_singleMultiplierEigenspace_iff] at hx ⊢
  rw [psi_comm_apply act hk₀ hm x, hx, map_smul]

/-- Submodule-map formulation of `ψᵐ`-invariance of `singleMultiplierEigenspace act k₀ j`. -/
theorem map_psi_singleMultiplierEigenspace_le (act : AdamsSemigroupAction R M)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) (j : ℕ) :
    (singleMultiplierEigenspace act k₀ j).map (act.psi m) ≤
      singleMultiplierEigenspace act k₀ j := by
  rintro _ ⟨_, hx, rfl⟩
  exact psi_mem_singleMultiplierEigenspace act hk₀ hm hx

/-- Every shifted operator `ψᵐ - c • id` (`m ≥ 1`) preserves `singleMultiplierEigenspace`
when `k₀ ≥ 1`. -/
theorem psi_sub_smul_mem_singleMultiplierEigenspace (act : AdamsSemigroupAction R M)
    {k₀ m : ℕ} (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m) {j : ℕ} (c : R) {x : M}
    (hx : x ∈ singleMultiplierEigenspace act k₀ j) :
    act.psi m x - c • x ∈ singleMultiplierEigenspace act k₀ j :=
  Submodule.sub_mem _
    (psi_mem_singleMultiplierEigenspace act hk₀ hm hx) (Submodule.smul_mem _ c hx)

private lemma psi_pow_apply_of_mem_singleEigenspace (act : AdamsSemigroupAction R M)
    {k₀ j : ℕ} {x : M} (hx : x ∈ singleMultiplierEigenspace act k₀ j) (r : ℕ) :
    ((act.psi k₀) ^ r) x = (((k₀ ^ j : ℕ) : R) ^ r) • x := by
  rw [mem_singleMultiplierEigenspace_iff] at hx
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, one_smul]
    rfl
  | succ r ih =>
    rw [pow_succ', pow_succ]
    change act.psi k₀ (((act.psi k₀) ^ r) x) = (((k₀ ^ j : ℕ) : R) ^ r * ((k₀ ^ j : ℕ) : R)) • x
    rw [ih, map_smul, hx, smul_smul]

/-- Evaluating `p ∈ R[X]` at `ψ^{k₀}` on `singleMultiplierEigenspace` scales by `p(k₀ʲ)`. -/
theorem aeval_psi_eq_eval_smul_of_mem_singleMultiplierEigenspace
    (act : AdamsSemigroupAction R M) {k₀ j : ℕ} {x : M}
    (hx : x ∈ singleMultiplierEigenspace act k₀ j) (p : Polynomial R) :
    (Polynomial.aeval (act.psi k₀) p) x = (p.eval ((k₀ ^ j : ℕ) : R)) • x := by
  induction p using Polynomial.induction_on' with
  | add _ _ ihp ihq => rw [map_add, LinearMap.add_apply, ihp, ihq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
    change c • (((act.psi k₀) ^ n) x) = (c * ((k₀ ^ j : ℕ) : R) ^ n) • x
    rw [psi_pow_apply_of_mem_singleEigenspace act hx n, smul_smul]

/-- Distinct single-multiplier eigenspaces are disjoint whenever `k₀ʲ - k₀ⁱ` is a unit in `R`. -/
theorem disjoint_singleMultiplierEigenspace_of_isUnit_sub
    (act : AdamsSemigroupAction R M) {k₀ i j : ℕ}
    (hu : IsUnit (((k₀ ^ j : ℕ) : R) - ((k₀ ^ i : ℕ) : R))) :
    Disjoint (singleMultiplierEigenspace act k₀ i) (singleMultiplierEigenspace act k₀ j) := by
  rw [Submodule.disjoint_def]
  intro x hxi hxj
  rw [mem_singleMultiplierEigenspace_iff] at hxi hxj
  rcases hu with ⟨u, hu_eq⟩
  have hdiff : (u : R) • x = 0 := by rw [hu_eq, sub_smul, ← hxj, ← hxi, sub_self]
  simpa [smul_smul] using congrArg (fun z : M ↦ (↑u⁻¹ : R) • z) hdiff

end SemigroupFoundations

section ProdAction

variable {R : Type*} {M₁ : Type*} {M₂ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- Direct product of two Adams semigroup actions on `M₁ × M₂`. -/
def prodAction (act₁ : AdamsSemigroupAction R M₁) (act₂ : AdamsSemigroupAction R M₂) :
    AdamsSemigroupAction R (M₁ × M₂) where
  psi k := LinearMap.prodMap (act₁.psi k) (act₂.psi k)
  psi_one := LinearMap.ext fun p ↦ Prod.ext (psi_one_apply act₁ p.1) (psi_one_apply act₂ p.2)
  psi_mul _k _m hk hm :=
    LinearMap.ext fun p ↦ Prod.ext (psi_mul_apply act₁ hk hm p.1) (psi_mul_apply act₂ hk hm p.2)

@[simp]
theorem prodAction_psi_apply
    (act₁ : AdamsSemigroupAction R M₁) (act₂ : AdamsSemigroupAction R M₂)
    (k : ℕ) (p : M₁ × M₂) :
    (prodAction act₁ act₂).psi k p = (act₁.psi k p.1, act₂.psi k p.2) := by rfl

end ProdAction

/-! ### 2. Kratzer's Filtered Simultaneous Eigenspace Theorem -/

/-- A filtered Adams `R`-module of length `N + 1`: an `AdamsSemigroupAction R M` equipped with a
descending `R`-submodule filtration `F⁰ = ⊤ ⊇ F¹ ⊇ ⋯ ⊇ F^{N+1} = ⊥` satisfying
`(ψᵏ - kʲ • id)(Fʲ) ⊆ F^{j+1}` for every `k ≥ 1` and `0 ≤ j ≤ N`. -/
structure FilteredAdamsModule (R : Type*) (M : Type*) (N : ℕ)
    [CommRing R] [AddCommGroup M] [Module R M] extends AdamsSemigroupAction R M where
  /-- Descending filtration of `M` by `R`-submodules. -/
  filt : ℕ → Submodule R M
  /-- Exhaustiveness at degree zero: `F⁰ = ⊤`. -/
  filt_zero : filt 0 = ⊤
  /-- Descending inclusion `F^{j+1} ≤ Fʲ` for every `j : ℕ`. -/
  filt_succ_le : ∀ j : ℕ, filt (j + 1) ≤ filt j
  /-- Vanishing in degree `N + 1`: `F^{N+1} = ⊥`. -/
  filt_top_vanish : filt (N + 1) = ⊥
  /-- Associated-graded eigenvalue condition `(ψᵏ - kʲ • id)(Fʲ) ⊆ F^{j+1}` for `0 ≤ j ≤ N`. -/
  psi_sub_pow_mem_filt_succ :
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, j ≤ N → ∀ x ∈ filt j,
      psi k x - ((k ^ j : ℕ) : R) • x ∈ filt (j + 1)

/-- Pairwise unit condition on the weight differences `k₀ʲ - k₀ⁱ` in `R` (`0 ≤ i ≠ j ≤ N`). -/
def PairwiseUnitWeightDiff (R : Type*) [CommRing R] (N k₀ : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ N → ∀ j : ℕ, j ≤ N → i ≠ j → IsUnit (((k₀ ^ j : ℕ) : R) - ((k₀ ^ i : ℕ) : R))

section FilteredTheory

variable {R : Type*} {M : Type*} {N : ℕ} [CommRing R] [AddCommGroup M] [Module R M]

/-- The filtration of a `FilteredAdamsModule` is antitone (`i ≤ j → Fʲ ≤ Fⁱ`). -/
theorem FilteredAdamsModule.filt_antitone (F : FilteredAdamsModule R M N) : Antitone F.filt :=
  antitone_nat_of_succ_le F.filt_succ_le

/-- Every filtration step beyond `N` vanishes (`Fʲ = ⊥` for `N < j`). -/
theorem FilteredAdamsModule.filt_eq_bot_of_gt (F : FilteredAdamsModule R M N)
    {j : ℕ} (hj : N < j) : F.filt j = ⊥ :=
  eq_bot_iff.mpr (F.filt_top_vanish ▸ F.filt_antitone (Nat.succ_le_of_lt hj))

/-- Every filtration step `Fʲ` is preserved by all positive Adams operations `ψᵏ` (`k ≥ 1`). -/
theorem FilteredAdamsModule.psi_mem_filt (F : FilteredAdamsModule R M N)
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {x : M} (hx : x ∈ F.filt j) : F.psi k x ∈ F.filt j := by
  by_cases hj : j ≤ N
  · have hsub := F.filt_succ_le j (F.psi_sub_pow_mem_filt_succ k hk j hj x hx)
    simpa [sub_add_cancel] using
      Submodule.add_mem _ hsub (Submodule.smul_mem _ ((k ^ j : ℕ) : R) hx)
  · rw [F.filt_eq_bot_of_gt (Nat.lt_of_not_ge hj), Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

/-- Evaluating any polynomial `p ∈ R[X]` at `ψᵏ` (`k ≥ 1`) preserves every filtration step `Fʲ`. -/
theorem FilteredAdamsModule.aeval_psi_mem_filt (F : FilteredAdamsModule R M N)
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (p : Polynomial R) {x : M} (hx : x ∈ F.filt j) :
    (Polynomial.aeval (F.psi k) p) x ∈ F.filt j := by
  induction p using Polynomial.induction_on' with
  | add _ _ ihp ihq =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ihp ihq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    change c • (((F.psi k) ^ n) x) ∈ F.filt j
    refine Submodule.smul_mem _ c ?_
    induction n with
    | zero => exact hx
    | succ _ ihn => exact pow_succ' (F.psi k) _ ▸ F.psi_mem_filt hk j ihn

private lemma aeval_prod_sub_pow_mem_filt (F : FilteredAdamsModule R M N)
    {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ N + 1) (x : M) :
    (Polynomial.aeval (F.psi k)
      (∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C ((k ^ r : ℕ) : R)))) x ∈ F.filt m := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero, map_one, F.filt_zero]
    exact Submodule.mem_top
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_comm, map_mul]
    have heval : Polynomial.aeval (F.psi k) (Polynomial.X - Polynomial.C ((k ^ m : ℕ) : R)) =
        F.psi k - ((k ^ m : ℕ) : R) • LinearMap.id := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rfl
    change (Polynomial.aeval (F.psi k) (Polynomial.X - Polynomial.C ((k ^ m : ℕ) : R))) _ ∈ _
    rw [heval, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact F.psi_sub_pow_mem_filt_succ k hk m (Nat.le_of_succ_le_succ hm) _
      (ih (Nat.le_of_succ_le hm))

/-- Kratzer's univariate eigenvalue annihilation identity `∏_{r=0}^N (ψᵏ - kʳ • id) = 0`. -/
theorem FilteredAdamsModule.aeval_prod_fin_sub_pow_eq_zero (F : FilteredAdamsModule R M N)
    {k : ℕ} (hk : 1 ≤ k) :
    Polynomial.aeval (F.psi k)
      (∏ r : Fin (N + 1), (Polynomial.X - Polynomial.C ((k ^ r.val : ℕ) : R))) = 0 := by
  rw [Fin.prod_univ_eq_prod_range
    (fun r : ℕ ↦ Polynomial.X - Polynomial.C ((k ^ r : ℕ) : R)) (N + 1)]
  refine LinearMap.ext fun x ↦ ?_
  have hmem := aeval_prod_sub_pow_mem_filt F hk (le_refl (N + 1)) x
  rwa [F.filt_top_vanish, Submodule.mem_bot] at hmem

theorem pairwiseUnitWeightDiff_iff {k₀ : ℕ} :
    PairwiseUnitWeightDiff R N k₀ ↔
      ∀ i : ℕ, i ≤ N → ∀ j : ℕ, j ≤ N → i ≠ j →
        IsUnit (((k₀ ^ j : ℕ) : R) - ((k₀ ^ i : ℕ) : R)) := by exact Iff.rfl

/-- Over any characteristic-zero field, every `k₀ ≥ 2` satisfies `PairwiseUnitWeightDiff K N k₀`. -/
theorem pairwiseUnitWeightDiff_of_charZero_field {K : Type*} [Field K] [CharZero K]
    (N : ℕ) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) : PairwiseUnitWeightDiff K N k₀ :=
  fun _ _ _ _ hij ↦ isUnit_iff_ne_zero.mpr <| sub_ne_zero.mpr fun heq ↦
    hij ((Nat.pow_right_injective hk₀) (Nat.cast_injective heq)).symm

/-- Core filtration-shift step: if `x ∈ singleMultiplierEigenspace ... k₀ j ∩ Fʳ` (`r ≤ N`) and
`k₀ʲ - k₀ʳ` is a unit in `R` (`k₀ ≥ 1`), then `x ∈ F^{r+1}`. -/
theorem FilteredAdamsModule.mem_filt_succ_of_singleEigenspace
    (F : FilteredAdamsModule R M N) {k₀ j r : ℕ} (hk₀ : 1 ≤ k₀) (hr : r ≤ N)
    (hu : IsUnit (((k₀ ^ j : ℕ) : R) - ((k₀ ^ r : ℕ) : R)))
    {x : M} (hx_eig : x ∈ singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ j)
    (hx_filt : x ∈ F.filt r) : x ∈ F.filt (r + 1) := by
  rw [mem_singleMultiplierEigenspace_iff] at hx_eig
  rcases hu with ⟨u, hu_eq⟩
  have hdiff_mem : (u : R) • x ∈ F.filt (r + 1) := by
    rw [hu_eq, sub_smul, ← hx_eig]
    exact F.psi_sub_pow_mem_filt_succ k₀ hk₀ r hr x hx_filt
  simpa [smul_smul] using Submodule.smul_mem (F.filt (r + 1)) (↑u⁻¹ : R) hdiff_mem

/-- Inductive downward filtration containment across all steps `r ≤ j` (`j ≤ N`). -/
theorem singleEigenspace_le_filt_of_le (F : FilteredAdamsModule R M N)
    {k₀ j r : ℕ} (hk₀ : 1 ≤ k₀) (hj : j ≤ N) (hr : r ≤ j)
    (hunit : PairwiseUnitWeightDiff R N k₀) :
    singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ j ≤ F.filt r := by
  induction r with
  | zero => exact F.filt_zero.symm ▸ le_top
  | succ r ih =>
    intro x hx
    have hr_lt_j : r < j := Nat.lt_of_succ_le hr
    have hr_le_N : r ≤ N := le_trans (Nat.le_of_lt hr_lt_j) hj
    exact F.mem_filt_succ_of_singleEigenspace hk₀ hr_le_N
      (hunit r hr_le_N j hj (Nat.ne_of_lt hr_lt_j)) hx (ih (Nat.le_of_lt hr_lt_j) hx)

/-- **Downward Filtration Containment (Kratzer 1980, Prop. 4.3, Step 1)**: for `j ≤ N` and `k₀ ≥ 1`
satisfying `PairwiseUnitWeightDiff R N k₀`, `singleMultiplierEigenspace ... k₀ j ≤ F.filt j`. -/
theorem singleEigenspace_le_filt (F : FilteredAdamsModule R M N)
    {k₀ j : ℕ} (hk₀ : 1 ≤ k₀) (hj : j ≤ N) (hunit : PairwiseUnitWeightDiff R N k₀) :
    singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ j ≤ F.filt j :=
  singleEigenspace_le_filt_of_le F hk₀ hj (le_refl j) hunit

/-- Simultaneous weight space containment `simultaneousWeightSpace ... j ≤ F.filt j` (`j ≤ N`). -/
theorem simultaneousWeightSpace_le_filt (F : FilteredAdamsModule R M N)
    {k₀ j : ℕ} (hk₀ : 1 ≤ k₀) (hj : j ≤ N) (hunit : PairwiseUnitWeightDiff R N k₀) :
    simultaneousWeightSpace F.toAdamsSemigroupAction j ≤ F.filt j :=
  le_trans (simultaneousWeightSpace_le_singleMultiplierEigenspace F.toAdamsSemigroupAction hk₀ j)
    (singleEigenspace_le_filt F hk₀ hj hunit)

/-- **Filtration Transversality (Kratzer 1980, Prop. 4.3, Step 2)**: for `j ≤ N` and `k₀ ≥ 1`
satisfying `PairwiseUnitWeightDiff R N k₀`, `singleEigenspace k₀ j ⊓ F.filt (j + 1) = ⊥`. -/
theorem singleEigenspace_inf_filt_succ_eq_bot (F : FilteredAdamsModule R M N)
    {k₀ j : ℕ} (hk₀ : 1 ≤ k₀) (hj : j ≤ N) (hunit : PairwiseUnitWeightDiff R N k₀) :
    singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ j ⊓ F.filt (j + 1) = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨hy_eig, hy_filt⟩
  have hpush : ∀ d : ℕ, j + 1 + d ≤ N + 1 → y ∈ F.filt (j + 1 + d) := by
    intro d
    induction d with
    | zero => exact fun _ ↦ by simpa using hy_filt
    | succ d ih =>
      intro hd_le
      have hs_le_N : j + 1 + d ≤ N := by omega
      have hy_next := F.mem_filt_succ_of_singleEigenspace hk₀ hs_le_N
        (hunit (j + 1 + d) hs_le_N j hj (by omega)) hy_eig (ih (by omega))
      simpa [Nat.add_assoc] using hy_next
  have htop : j + 1 + (N - j) = N + 1 := by omega
  have hy_top : y ∈ F.filt (N + 1) := htop ▸ hpush (N - j) (le_of_eq htop)
  rwa [F.filt_top_vanish] at hy_top

/-- **Kratzer's Simultaneous Eigenvalue and Multiplier-Independence Theorem (Kratzer 1980,
Prop. 4.3)**: on `FilteredAdamsModule R M N`, if `k₀ ≥ 1` satisfies `PairwiseUnitWeightDiff R N k₀`,
then `singleMultiplierEigenspace ... k₀ j = simultaneousWeightSpace ... j` for every `j ≤ N`. -/
theorem singleMultiplierEigenspace_eq_simultaneousWeightSpace
    (F : FilteredAdamsModule R M N) {k₀ j : ℕ} (hk₀ : 1 ≤ k₀) (hj : j ≤ N)
    (hunit : PairwiseUnitWeightDiff R N k₀) :
    singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ j =
      simultaneousWeightSpace F.toAdamsSemigroupAction j := by
  refine le_antisymm (fun x hx ↦ (mem_simultaneousWeightSpace_iff _ j).mpr fun m hm ↦ ?_)
    (simultaneousWeightSpace_le_singleMultiplierEigenspace F.toAdamsSemigroupAction hk₀ j)
  have hy_inf : F.psi m x - ((m ^ j : ℕ) : R) • x ∈
      singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ j ⊓ F.filt (j + 1) :=
    ⟨psi_sub_smul_mem_singleMultiplierEigenspace F.toAdamsSemigroupAction hk₀ hm _ hx,
      F.psi_sub_pow_mem_filt_succ m hm j hj x (singleEigenspace_le_filt F hk₀ hj hunit hx)⟩
  rw [singleEigenspace_inf_filt_succ_eq_bot F hk₀ hj hunit, Submodule.mem_bot] at hy_inf
  exact sub_eq_zero.mp hy_inf

/-- **Multiplier Independence Corollary**: for any two admissible multipliers `k₀, k₁ ≥ 1`
satisfying `PairwiseUnitWeightDiff R N`, their weight-`j` eigenspaces (`j ≤ N`) coincide. -/
theorem singleMultiplierEigenspace_eq_of_two_multipliers
    (F : FilteredAdamsModule R M N) {k₀ k₁ j : ℕ} (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hj : j ≤ N)
    (hunit₀ : PairwiseUnitWeightDiff R N k₀) (hunit₁ : PairwiseUnitWeightDiff R N k₁) :
    singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ j =
      singleMultiplierEigenspace F.toAdamsSemigroupAction k₁ j := by
  rw [singleMultiplierEigenspace_eq_simultaneousWeightSpace F hk₀ hj hunit₀,
    singleMultiplierEigenspace_eq_simultaneousWeightSpace F hk₁ hj hunit₁]

end FilteredTheory

/-! ### 3. Lagrange Projectors over Commutative Rings and Associated Graded Splitting -/

section NodalLagrange

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Multiplicative inverse `(a_j - a_i)⁻¹` off the diagonal (`1` on the diagonal). -/
noncomputable def nodalDiffInv (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i)) (j i : Fin (N + 1)) : R :=
  if h : i ≠ j then ↑((ha i j h).unit⁻¹) else 1

private lemma nodalDiffInv_mul_sub (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i)) {i j : Fin (N + 1)} (hij : i ≠ j) :
    nodalDiffInv a ha j i * (a j - a i) = 1 := by
  unfold nodalDiffInv
  rw [dite_eq_left_of_eq_true (eq_true hij)]
  exact (congrArg (fun r : R ↦ (↑((ha i j hij).unit⁻¹) : R) * r)
    (IsUnit.unit_spec (ha i j hij)).symm).trans (Units.inv_mul (ha i j hij).unit)

/-- Nodal Lagrange basis polynomial `∏_{i ≠ j} (a_j - a_i)⁻¹ (X - a_i)` in `R[X]`. -/
noncomputable def unitLagrangeBasis (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i)) (j : Fin (N + 1)) : Polynomial R :=
  ∏ i ∈ Finset.univ.erase j,
    Polynomial.C (nodalDiffInv a ha j i) * (Polynomial.X - Polynomial.C (a i))

@[simp]
theorem eval_unitLagrangeBasis_self (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i)) (j : Fin (N + 1)) :
    (unitLagrangeBasis a ha j).eval (a j) = 1 := by
  unfold unitLagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  exact nodalDiffInv_mul_sub a ha (Finset.ne_of_mem_erase hi)

theorem eval_unitLagrangeBasis_of_ne (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i))
    {i j : Fin (N + 1)} (hij : i ≠ j) : (unitLagrangeBasis a ha j).eval (a i) = 0 := by
  unfold unitLagrangeBasis
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase_of_ne_of_mem hij (Finset.mem_univ i)) (by simp)

private lemma degree_prod_le_card {ι : Type*} (s : Finset ι) (f : ι → Polynomial R)
    (hf : ∀ i ∈ s, (f i).degree ≤ 1) : (∏ i ∈ s, f i).degree ≤ (s.card : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    calc
      (f a * ∏ i ∈ s, f i).degree ≤ (f a).degree + (∏ i ∈ s, f i).degree :=
        Polynomial.degree_mul_le _ _
      _ ≤ (1 : WithBot ℕ) + (s.card : WithBot ℕ) := add_le_add (hf a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      _ = ((s.card + 1 : ℕ) : WithBot ℕ) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

private lemma degree_unitLagrangeBasis_le (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i)) (j : Fin (N + 1)) :
    (unitLagrangeBasis a ha j).degree ≤ (N : WithBot ℕ) := by
  unfold unitLagrangeBasis
  have hcard : (Finset.univ.erase j).card = N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel]
  refine le_trans (degree_prod_le_card _ _ fun i _ ↦ ?_) (le_of_eq (by rw [hcard]))
  rw [show Polynomial.C (nodalDiffInv a ha j i) * (Polynomial.X - Polynomial.C (a i)) =
    Polynomial.C (nodalDiffInv a ha j i) * Polynomial.X -
      Polynomial.C (nodalDiffInv a ha j i * a i) by rw [mul_sub, ← Polynomial.C_mul]]
  exact le_trans (Polynomial.degree_sub_le _ _)
    (max_le (Polynomial.degree_C_mul_X_le _) (le_trans Polynomial.degree_C_le (by decide)))

private lemma prod_X_sub_C_dvd_of_forall_eval_eq_zero (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i))
    {p : Polynomial R} (hp : ∀ i : Fin (N + 1), p.eval (a i) = 0) :
    (∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (a i))) ∣ p := by
  suffices hsub : ∀ s : Finset (Fin (N + 1)), (∀ i ∈ s, p.eval (a i) = 0) →
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))) ∣ p from hsub Finset.univ fun i _ ↦ hp i
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ by simp
  | @insert b s hbs ih =>
    intro hs
    rcases ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)) with ⟨q, rfl⟩
    have heval0 := hs b (Finset.mem_insert_self b s)
    rw [Polynomial.eval_mul, Polynomial.eval_prod] at heval0
    have hunit : IsUnit (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)).eval (a b)) := by
      refine Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ ↦ h₁.mul h₂) isUnit_one fun i hi ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact ha i b fun heq ↦ hbs (heq ▸ hi)
    rcases hunit with ⟨u, hu_eq⟩
    rw [← hu_eq] at heval0
    have hq_root : q.eval (a b) = 0 := by
      simpa [← mul_assoc] using congrArg (fun r : R ↦ (↑u⁻¹ : R) * r) heval0
    rcases Polynomial.dvd_iff_isRoot.mpr hq_root with ⟨q', rfl⟩
    refine ⟨q', ?_⟩
    rw [Finset.prod_insert hbs]
    ring

private lemma eq_zero_of_degree_le_of_forall_eval_eq_zero (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i))
    {p : Polynomial R} (hdeg : p.degree ≤ (N : WithBot ℕ))
    (hp : ∀ i : Fin (N + 1), p.eval (a i) = 0) : p = 0 := by
  by_cases hR : Nontrivial R
  · rcases prod_X_sub_C_dvd_of_forall_eval_eq_zero a ha hp with ⟨q, rfl⟩
    by_contra hmul_ne
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul hmul_ne
    let P : Polynomial R := ∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (a i))
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦ Polynomial.monic_X_sub_C (a i)
    have hP_deg : P.degree = ((N + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_prod_of_monic Finset.univ _ (fun i _ ↦ Polynomial.monic_X_sub_C (a i))]
      simp [Polynomial.degree_X_sub_C]
    have hlead : P.leadingCoeff * q.leadingCoeff ≠ 0 := by
      rw [hP_monic.leadingCoeff, one_mul]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hge : ((N + 1 : ℕ) : WithBot ℕ) ≤ (P * q).degree := by
      rw [Polynomial.degree_mul' hlead, hP_deg]
      exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hq_ne)
    exact absurd (Nat.cast_le.mp (le_trans hge hdeg)) (by omega)
  · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact Subsingleton.elim p 0

/-- **Lagrange Interpolation over Commutative Rings**: every polynomial `q ∈ R[X]` of `degree ≤ N`
equals `∑ i, C (q.eval (a i)) * unitLagrangeBasis a ha i`. -/
theorem eq_sum_eval_mul_unitLagrangeBasis (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i))
    {q : Polynomial R} (hq : q.degree ≤ (N : WithBot ℕ)) :
    q = ∑ i : Fin (N + 1), Polynomial.C (q.eval (a i)) * unitLagrangeBasis a ha i := by
  rw [← sub_eq_zero]
  refine eq_zero_of_degree_le_of_forall_eval_eq_zero a ha ?_ fun r ↦ ?_
  · refine le_trans (Polynomial.degree_sub_le _ _)
      (max_le hq (le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun i _ ↦ ?_)))
    simpa using le_trans (Polynomial.degree_mul_le _ _)
      (add_le_add Polynomial.degree_C_le (degree_unitLagrangeBasis_le a ha i))
  · rw [Polynomial.eval_sub,
      show (∑ i : Fin (N + 1), Polynomial.C (q.eval (a i)) * unitLagrangeBasis a ha i).eval (a r) =
        ∑ i : Fin (N + 1), (Polynomial.C (q.eval (a i)) * unitLagrangeBasis a ha i).eval (a r) from
        map_sum (Polynomial.evalRingHom (a r)) _ _, Finset.sum_eq_single r]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, eval_unitLagrangeBasis_self, mul_one, sub_self]
    · intro i _ hir
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_unitLagrangeBasis_of_ne a ha hir.symm,
        mul_zero]
    · exact fun hr_not ↦ absurd (Finset.mem_univ r) hr_not

/-- **Lagrange Partition of Unity** in `R[X]`: `∑ j, unitLagrangeBasis a ha j = 1`. -/
theorem sum_unitLagrangeBasis_eq_one (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i)) :
    (∑ j : Fin (N + 1), unitLagrangeBasis a ha j) = 1 :=
  have h1deg : (1 : Polynomial R).degree ≤ (N : WithBot ℕ) :=
    le_trans Polynomial.degree_one_le (Nat.cast_le.mpr (Nat.zero_le N))
  by simpa using (eq_sum_eval_mul_unitLagrangeBasis a ha h1deg).symm

/-- **Vandermonde Coefficient Orthogonality**: the coefficients of `unitLagrangeBasis` invert the
Vandermonde power matrix `(a i) ^ r` over any commutative ring `R`. -/
theorem sum_pow_mul_coeff_unitLagrangeBasis (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i)) (r s : Fin (N + 1)) :
    (∑ i : Fin (N + 1), (a i) ^ r.val * (unitLagrangeBasis a ha i).coeff s.val) =
      if r = s then 1 else 0 := by
  have hdeg : ((Polynomial.X : Polynomial R) ^ r.val).degree ≤ (N : WithBot ℕ) :=
    le_trans (Polynomial.degree_X_pow_le r.val) (Nat.cast_le.mpr (Nat.le_of_lt_succ r.isLt))
  have hcoeff := congrArg (Polynomial.lcoeff R s.val) (eq_sum_eval_mul_unitLagrangeBasis a ha hdeg)
  rw [map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.coeff_C_mul] at hcoeff
  rw [← hcoeff]
  have hiff : (s.val = r.val) ↔ (r = s) := by rw [eq_comm, Fin.ext_iff]
  simp only [hiff]

private lemma prod_X_sub_C_dvd_X_sub_C_mul_basis (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i)) (j : Fin (N + 1)) :
    (∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (a i))) ∣
      (Polynomial.X - Polynomial.C (a j)) * unitLagrangeBasis a ha j := by
  refine prod_X_sub_C_dvd_of_forall_eval_eq_zero a ha fun i ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rcases eq_or_ne i j with rfl | hij
  · rw [sub_self, zero_mul]
  · rw [eval_unitLagrangeBasis_of_ne a ha hij, mul_zero]

private lemma prod_X_sub_C_dvd_mul_basis_of_ne (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i))
    {i j : Fin (N + 1)} (hij : i ≠ j) :
    (∏ r : Fin (N + 1), (Polynomial.X - Polynomial.C (a r))) ∣
      unitLagrangeBasis a ha i * unitLagrangeBasis a ha j := by
  refine prod_X_sub_C_dvd_of_forall_eval_eq_zero a ha fun r ↦ ?_
  rw [Polynomial.eval_mul]
  rcases eq_or_ne r i with rfl | hri
  · rw [eval_unitLagrangeBasis_of_ne a ha hij, mul_zero]
  · rw [eval_unitLagrangeBasis_of_ne a ha hri, zero_mul]

end NodalLagrange

section ProjectorsAndGradedIso

variable {R : Type*} {M : Type*} {N : ℕ} [CommRing R] [AddCommGroup M] [Module R M]

/-- Predicate asserting that `P : Fin (N + 1) → (M →ₗ[R] M)` is a complete family of mutually
orthogonal `R`-linear idempotent projectors onto `simultaneousWeightSpace act j.val`. -/
structure IsWeightProjectorFamily (act : AdamsSemigroupAction R M) (N : ℕ)
    (P : Fin (N + 1) → (M →ₗ[R] M)) : Prop where
  /-- Partition of unity: `∑_{j=0}^N P_j = id_M`. -/
  sum_eq_id : (∑ j : Fin (N + 1), P j) = LinearMap.id
  /-- Idempotence of each projector `P_j ∘ P_j = P_j`. -/
  isIdempotent : ∀ j : Fin (N + 1), (P j).comp (P j) = P j
  /-- Pairwise orthogonality `P_i ∘ P_j = 0` for `i ≠ j`. -/
  orthogonal : ∀ ⦃i j : Fin (N + 1)⦄, i ≠ j → (P i).comp (P j) = 0
  /-- Exact image characterization `range (P_j) = simultaneousWeightSpace act j`. -/
  range_eq : ∀ j : Fin (N + 1), LinearMap.range (P j) = simultaneousWeightSpace act j.val

theorem IsWeightProjectorFamily.apply_eq_self_of_mem {act : AdamsSemigroupAction R M}
    {P : Fin (N + 1) → (M →ₗ[R] M)} (hP : IsWeightProjectorFamily act N P)
    (j : Fin (N + 1)) {x : M} (hx : x ∈ simultaneousWeightSpace act j.val) : P j x = x := by
  rcases (hP.range_eq j).symm ▸ hx with ⟨u, rfl⟩
  exact DFunLike.congr_fun (hP.isIdempotent j) u

theorem IsWeightProjectorFamily.apply_eq_zero_of_mem_of_ne {act : AdamsSemigroupAction R M}
    {P : Fin (N + 1) → (M →ₗ[R] M)} (hP : IsWeightProjectorFamily act N P)
    {i j : Fin (N + 1)} (hij : i ≠ j) {x : M}
    (hx : x ∈ simultaneousWeightSpace act j.val) : P i x = 0 := by
  rcases (hP.range_eq j).symm ▸ hx with ⟨u, rfl⟩
  exact DFunLike.congr_fun (hP.orthogonal hij) u

/-- **Projector Multiplier-Independence Theorem**: any two complete orthogonal families `P` and `Q`
of idempotent projectors onto `simultaneousWeightSpace act j` (`0 ≤ j ≤ N`) satisfy `P j = Q j`. -/
theorem weightProjector_unique {act : AdamsSemigroupAction R M}
    {P Q : Fin (N + 1) → (M →ₗ[R] M)}
    (hP : IsWeightProjectorFamily act N P) (hQ : IsWeightProjectorFamily act N Q)
    (j : Fin (N + 1)) : P j = Q j := by
  ext x
  have hx_decomp : (∑ k : Fin (N + 1), Q k x) = x := by
    simpa [LinearMap.sum_apply] using DFunLike.congr_fun hQ.sum_eq_id x
  nth_rw 1 [← hx_decomp]
  rw [map_sum, Finset.sum_eq_single j]
  · exact hP.apply_eq_self_of_mem j ((hQ.range_eq j) ▸ LinearMap.mem_range_self (Q j) x)
  · exact fun k _ hkj ↦
      hP.apply_eq_zero_of_mem_of_ne hkj.symm ((hQ.range_eq k) ▸ LinearMap.mem_range_self (Q k) x)
  · exact fun hj_not ↦ absurd (Finset.mem_univ j) hj_not

theorem finWeightNodes_unit {k₀ : ℕ} (hunit : PairwiseUnitWeightDiff R N k₀) :
    ∀ i l : Fin (N + 1), i ≠ l → IsUnit (((k₀ ^ l.val : ℕ) : R) - ((k₀ ^ i.val : ℕ) : R)) :=
  fun i l hil ↦ hunit i.val (Nat.le_of_lt_succ i.isLt) l.val
    (Nat.le_of_lt_succ l.isLt) (fun heq ↦ hil (Fin.ext heq))

/-- Explicit Kratzer Lagrange Adams projector attached to an admissible multiplier `k₀`, defined by
evaluating `unitLagrangeBasis` at `ψ^{k₀}` on the weight nodes `i ↦ k₀ⁱ`. -/
noncomputable def adamsMultiplierProjector (F : FilteredAdamsModule R M N)
    (k₀ : ℕ) (hunit : PairwiseUnitWeightDiff R N k₀) (j : Fin (N + 1)) : M →ₗ[R] M :=
  Polynomial.aeval (F.psi k₀)
    (unitLagrangeBasis (fun i : Fin (N + 1) ↦ ((k₀ ^ i.val : ℕ) : R)) (finWeightNodes_unit hunit) j)

/-- `adamsMultiplierProjector F k₀ hunit` is a complete orthogonal family of idempotent projectors
onto `simultaneousWeightSpace F.toAdamsSemigroupAction`. -/
theorem isWeightProjectorFamily_adamsMultiplierProjector (F : FilteredAdamsModule R M N)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hunit : PairwiseUnitWeightDiff R N k₀) :
    IsWeightProjectorFamily F.toAdamsSemigroupAction N
      (adamsMultiplierProjector F k₀ hunit) := by
  let a : Fin (N + 1) → R := fun i ↦ ((k₀ ^ i.val : ℕ) : R)
  have ha := finWeightNodes_unit hunit
  have hann := F.aeval_prod_fin_sub_pow_eq_zero hk₀
  have hsum : (∑ j : Fin (N + 1), adamsMultiplierProjector F k₀ hunit j) = LinearMap.id := by
    change (∑ j : Fin (N + 1), Polynomial.aeval (F.psi k₀) (unitLagrangeBasis a ha j)) = _
    rw [← map_sum, sum_unitLagrangeBasis_eq_one a ha, map_one]
    rfl
  have horth : ∀ ⦃i j : Fin (N + 1)⦄, i ≠ j →
      (adamsMultiplierProjector F k₀ hunit i).comp (adamsMultiplierProjector F k₀ hunit j) = 0 := by
    intro i j hij
    change (Polynomial.aeval (F.psi k₀) (unitLagrangeBasis a ha i)) *
        (Polynomial.aeval (F.psi k₀) (unitLagrangeBasis a ha j)) = 0
    rw [← map_mul]
    rcases prod_X_sub_C_dvd_mul_basis_of_ne a ha hij with ⟨q, hq⟩
    rw [hq, map_mul, hann, zero_mul]
  have hidem : ∀ j : Fin (N + 1),
      (adamsMultiplierProjector F k₀ hunit j).comp (adamsMultiplierProjector F k₀ hunit j) =
        adamsMultiplierProjector F k₀ hunit j := fun j ↦ LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply]
    have hx_id : (∑ k : Fin (N + 1), adamsMultiplierProjector F k₀ hunit k x) = x := by
      simpa [LinearMap.sum_apply] using DFunLike.congr_fun hsum x
    nth_rw 2 [← hx_id]
    rw [map_sum, Finset.sum_eq_single j]
    · exact fun k _ hkj ↦ DFunLike.congr_fun (horth hkj.symm) x
    · exact fun hj_not ↦ absurd (Finset.mem_univ j) hj_not
  refine ⟨hsum, hidem, horth, fun j ↦ ?_⟩
  rw [← singleMultiplierEigenspace_eq_simultaneousWeightSpace F hk₀
    (Nat.le_of_lt_succ j.isLt) hunit]
  refine le_antisymm ?_ fun x hx ↦ ⟨x, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [mem_singleMultiplierEigenspace_iff]
    let shift : M →ₗ[R] M := F.psi k₀ - ((k₀ ^ j.val : ℕ) : R) • LinearMap.id
    have hshift : shift = Polynomial.aeval (F.psi k₀) (Polynomial.X - Polynomial.C (a j)) := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rfl
    have hcomp0 : shift.comp (adamsMultiplierProjector F k₀ hunit j) = 0 := by
      change shift * Polynomial.aeval (F.psi k₀) (unitLagrangeBasis a ha j) = 0
      rw [hshift, ← map_mul]
      rcases prod_X_sub_C_dvd_X_sub_C_mul_basis a ha j with ⟨q, hq⟩
      rw [hq, map_mul, hann, zero_mul]
    simpa [LinearMap.comp_apply, shift, sub_eq_zero] using DFunLike.congr_fun hcomp0 x
  · change (Polynomial.aeval (F.psi k₀) (unitLagrangeBasis a ha j)) x = x
    rw [aeval_psi_eq_eval_smul_of_mem_singleMultiplierEigenspace
      F.toAdamsSemigroupAction hx, eval_unitLagrangeBasis_self a ha j, one_smul]

/-- **Kratzer's Lagrange Projector Multiplier-Independence Theorem**: for any two admissible
multipliers `k₀, k₁ ≥ 1`, their Lagrange Adams projectors coincide identically. -/
theorem adamsMultiplierProjector_eq_of_two_multipliers
    (F : FilteredAdamsModule R M N) {k₀ k₁ : ℕ} (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁)
    (hunit₀ : PairwiseUnitWeightDiff R N k₀) (hunit₁ : PairwiseUnitWeightDiff R N k₁)
    (j : Fin (N + 1)) :
    adamsMultiplierProjector F k₀ hunit₀ j = adamsMultiplierProjector F k₁ hunit₁ j :=
  weightProjector_unique
    (isWeightProjectorFamily_adamsMultiplierProjector F hk₀ hunit₀)
    (isWeightProjectorFamily_adamsMultiplierProjector F hk₁ hunit₁) j

/-- Lower-weight Lagrange Adams projectors vanish on higher filtration steps (`i.val < j`). -/
theorem adamsMultiplierProjector_eq_zero_of_lt (F : FilteredAdamsModule R M N)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hunit : PairwiseUnitWeightDiff R N k₀)
    {i : Fin (N + 1)} {j : ℕ} (hij : i.val < j) {z : M} (hz : z ∈ F.filt j) :
    adamsMultiplierProjector F k₀ hunit i z = 0 := by
  have hproj_eig : adamsMultiplierProjector F k₀ hunit i z ∈
      singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ i.val := by
    rw [singleMultiplierEigenspace_eq_simultaneousWeightSpace F hk₀
      (Nat.le_of_lt_succ i.isLt) hunit,
      ← (isWeightProjectorFamily_adamsMultiplierProjector F hk₀ hunit).range_eq i]
    exact LinearMap.mem_range_self _ z
  have hinf : adamsMultiplierProjector F k₀ hunit i z ∈
      singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ i.val ⊓ F.filt (i.val + 1) :=
    ⟨hproj_eig, F.filt_antitone (Nat.succ_le_of_lt hij) (F.aeval_psi_mem_filt hk₀ j _ hz)⟩
  rwa [singleEigenspace_inf_filt_succ_eq_bot F hk₀ (Nat.le_of_lt_succ i.isLt) hunit,
    Submodule.mem_bot] at hinf

/-- Pullback of `F.filt (j + 1)` inside `F.filt j` (`Submodule.comap (F.filt j).subtype ...`). -/
def filtSuccInFilt (F : FilteredAdamsModule R M N) (j : ℕ) : Submodule R (F.filt j) :=
  Submodule.comap (F.filt j).subtype (F.filt (j + 1))

@[simp]
theorem mem_filtSuccInFilt_iff (F : FilteredAdamsModule R M N) (j : ℕ) (x : F.filt j) :
    x ∈ filtSuccInFilt F j ↔ (x : M) ∈ F.filt (j + 1) := by exact Iff.rfl

/-- Canonical `R`-linear composite `simultaneousWeightSpace ... j →ₗ[R] F.filt j ⧸ F.filt (j + 1)`.
-/
def gradedWeightMap (F : FilteredAdamsModule R M N) {j : ℕ}
    (hle : simultaneousWeightSpace F.toAdamsSemigroupAction j ≤ F.filt j) :
    simultaneousWeightSpace F.toAdamsSemigroupAction j →ₗ[R] (F.filt j ⧸ filtSuccInFilt F j) :=
  (Submodule.mkQ (filtSuccInFilt F j)).comp (Submodule.inclusion hle)

@[simp]
theorem gradedWeightMap_apply (F : FilteredAdamsModule R M N) {j : ℕ}
    (hle : simultaneousWeightSpace F.toAdamsSemigroupAction j ≤ F.filt j)
    (x : simultaneousWeightSpace F.toAdamsSemigroupAction j) :
    gradedWeightMap F hle x = Submodule.Quotient.mk ⟨(x : M), hle x.2⟩ := by rfl

/-- **Associated Graded Splitting Isomorphism (Kratzer 1980, Prop. 4.3)**: when `k₀ ≥ 1` satisfies
`PairwiseUnitWeightDiff R N k₀`, the natural composite
`simultaneousWeightSpace F.toAdamsSemigroupAction j →ₗ[R] F.filt j ⧸ F.filt (j + 1)` is an
`R`-linear isomorphism (`LinearEquiv`) for every `j ≤ N`. -/
noncomputable def gradedWeightEquiv (F : FilteredAdamsModule R M N)
    {k₀ j : ℕ} (hk₀ : 1 ≤ k₀) (hj : j ≤ N) (hunit : PairwiseUnitWeightDiff R N k₀) :
    simultaneousWeightSpace F.toAdamsSemigroupAction j ≃ₗ[R]
      (F.filt j ⧸ filtSuccInFilt F j) := by
  refine LinearEquiv.ofBijective
    (gradedWeightMap F (simultaneousWeightSpace_le_filt F hk₀ hj hunit)) ⟨?_, fun q ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, gradedWeightMap_apply, Submodule.Quotient.mk_eq_zero,
      mem_filtSuccInFilt_iff] at hx
    have hx_inf : (x : M) ∈ singleMultiplierEigenspace F.toAdamsSemigroupAction k₀ j ⊓
        F.filt (j + 1) :=
      ⟨simultaneousWeightSpace_le_singleMultiplierEigenspace _ hk₀ j x.2, hx⟩
    rw [singleEigenspace_inf_filt_succ_eq_bot F hk₀ hj hunit, Submodule.mem_bot] at hx_inf
    exact Subtype.ext hx_inf
  · rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
    let jFin : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let hP := isWeightProjectorFamily_adamsMultiplierProjector F hk₀ hunit
    let w : M := adamsMultiplierProjector F k₀ hunit jFin z
    have hw_mem : w ∈ simultaneousWeightSpace F.toAdamsSemigroupAction j :=
      (hP.range_eq jFin) ▸ LinearMap.mem_range_self _ z
    refine ⟨⟨w, hw_mem⟩, ?_⟩
    rw [gradedWeightMap_apply, Submodule.Quotient.eq, mem_filtSuccInFilt_iff]
    change w - z ∈ F.filt (j + 1)
    rw [← neg_sub]
    refine Submodule.neg_mem _ ?_
    have hz_sum : (∑ i : Fin (N + 1), adamsMultiplierProjector F k₀ hunit i z) = z := by
      simpa [LinearMap.sum_apply] using DFunLike.congr_fun hP.sum_eq_id z
    have hdiff_eq : z - w = ∑ i ∈ Finset.univ.erase jFin, adamsMultiplierProjector F k₀ hunit i z :=
      by
        nth_rw 1 [← hz_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jFin)]
        change (w + ∑ i ∈ Finset.univ.erase jFin, adamsMultiplierProjector F k₀ hunit i z) - w = _
        abel
    rw [hdiff_eq]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)) with hlt | hgt
    · rw [adamsMultiplierProjector_eq_zero_of_lt F hk₀ hunit hlt hz]
      exact Submodule.zero_mem _
    · exact F.filt_antitone (Nat.succ_le_of_lt hgt)
        (simultaneousWeightSpace_le_filt F hk₀ (Nat.le_of_lt_succ i.isLt) hunit
          ((hP.range_eq i) ▸ LinearMap.mem_range_self _ z))

theorem gradedWeightEquiv_apply (F : FilteredAdamsModule R M N)
    {k₀ j : ℕ} (hk₀ : 1 ≤ k₀) (hj : j ≤ N) (hunit : PairwiseUnitWeightDiff R N k₀)
    (x : simultaneousWeightSpace F.toAdamsSemigroupAction j) :
    gradedWeightEquiv F hk₀ hj hunit x =
      Submodule.Quotient.mk ⟨(x : M), simultaneousWeightSpace_le_filt F hk₀ hj hunit x.2⟩ := by rfl

end ProjectorsAndGradedIso

/-! ### 4. Soulé's Polynomial Expansion Characterization and Component Uniqueness -/

section SoulePolynomialCriterion

variable {R : Type*} {M : Type*} {N : ℕ} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Master Vandermonde Module Lemma**: if `a : Fin (N + 1) → R` has pairwise unit differences
and `∑ j, (a i)^j • y j = 0` at every node `i`, then `y = 0`. -/
theorem eq_zero_of_sum_pow_smul_eq_zero (a : Fin (N + 1) → R)
    (ha : ∀ i j : Fin (N + 1), i ≠ j → IsUnit (a j - a i)) {y : Fin (N + 1) → M}
    (hy : ∀ i : Fin (N + 1), (∑ j : Fin (N + 1), ((a i) ^ j.val) • y j) = 0) :
    ∀ r : Fin (N + 1), y r = 0 := fun r ↦ by
  have hcomb : (∑ i : Fin (N + 1),
      ((unitLagrangeBasis a ha i).coeff r.val) • (∑ j : Fin (N + 1), ((a i) ^ j.val) • y j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hy i, smul_zero]
  have hexpand : (∑ i : Fin (N + 1), ((unitLagrangeBasis a ha i).coeff r.val) •
      (∑ j : Fin (N + 1), ((a i) ^ j.val) • y j)) = y r := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (N + 1),
        (∑ i : Fin (N + 1), ((unitLagrangeBasis a ha i).coeff r.val * (a i) ^ j.val) • y j) =
          (if j = r then (1 : R) else 0) • y j := fun j ↦ by
      rw [← Finset.sum_smul, Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
        sum_pow_mul_coeff_unitLagrangeBasis a ha j r]
    simp_rw [hinner]
    rw [Finset.sum_eq_single r]
    · simp
    · exact fun j _ hjr ↦ by simp [hjr]
    · exact fun hr_not ↦ absurd (Finset.mem_univ r) hr_not
  rwa [hexpand] at hcomb

private lemma isUnit_nat_sub_of_lt_of_isUnit_factorial
    (hfac : IsUnit ((N.factorial : ℕ) : R)) {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
    IsUnit (((b + 1 : ℕ) : R) - ((a + 1 : ℕ) : R)) := by
  rcases Nat.dvd_factorial (Nat.sub_pos_of_lt hab) (by omega : b - a ≤ N) with ⟨c, hc⟩
  have hdvd_R : ((b - a : ℕ) : R) ∣ ((N.factorial : ℕ) : R) :=
    ⟨(c : R), (congrArg (Nat.cast (R := R)) hc).trans (Nat.cast_mul _ _)⟩
  have hcast : ((a + 1 : ℕ) : R) + ((b - a : ℕ) : R) = ((b + 1 : ℕ) : R) := by
    rw [← Nat.cast_add, show (a + 1) + (b - a) = b + 1 by omega]
  rw [show (((b + 1 : ℕ) : R) - ((a + 1 : ℕ) : R)) = ((b - a : ℕ) : R) by
    rw [← hcast, add_sub_cancel_left]]
  exact isUnit_of_dvd_unit hdvd_R hfac

/-- If `(N.factorial : R)` is a unit in `R`, then the consecutive positive integer nodes
`i ↦ (i + 1 : R)` (`i : Fin (N + 1)`) have pairwise unit differences in `R`. -/
theorem pairwise_isUnit_succ_sub_of_isUnit_factorial (hfac : IsUnit ((N.factorial : ℕ) : R)) :
    ∀ i j : Fin (N + 1), i ≠ j → IsUnit (((j.val + 1 : ℕ) : R) - ((i.val + 1 : ℕ) : R)) := by
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact isUnit_nat_sub_of_lt_of_isUnit_factorial hfac hlt (Nat.le_of_lt_succ j.isLt)
  · rw [show (((j.val + 1 : ℕ) : R) - ((i.val + 1 : ℕ) : R)) =
      -(((i.val + 1 : ℕ) : R) - ((j.val + 1 : ℕ) : R)) by ring]
    exact (isUnit_nat_sub_of_lt_of_isUnit_factorial hfac hgt (Nat.le_of_lt_succ i.isLt)).neg

/-- Unconditional forward direction: if `x = ∑ j, c j` with `c j ∈ simultaneousWeightSpace act j`,
then `ψᵏ(x) = ∑ j, kʲ • c j` for every `k ≥ 1`. -/
theorem psi_eq_sum_pow_smul_of_mem_simultaneousWeightSpace
    (act : AdamsSemigroupAction R M) {x : M} {c : Fin (N + 1) → M}
    (hx : x = ∑ j : Fin (N + 1), c j)
    (hc : ∀ j : Fin (N + 1), c j ∈ simultaneousWeightSpace act j.val)
    {k : ℕ} (hk : 1 ≤ k) :
    act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c j := by
  rw [hx, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hc j k hk

private lemma sum_pow_smul_psi_sub_eq_zero_of_polyExp
    (act : AdamsSemigroupAction R M) {x : M} {c : Fin (N + 1) → M}
    (hexp : ∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c j)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (∑ j : Fin (N + 1),
        ((k ^ j.val : ℕ) : R) • (act.psi m (c j) - ((m ^ j.val : ℕ) : R) • c j)) = 0 := by
  have h1 : act.psi m (act.psi k x) =
      ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • act.psi m (c j) := by
    rw [hexp k hk, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ map_smul (act.psi m) _ _
  have h2 : act.psi m (act.psi k x) =
      ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • (((m ^ j.val : ℕ) : R) • c j) := by
    rw [← psi_comm_apply act hk hm x, psi_mul_apply act hk hm x,
      hexp (k * m) (Nat.mul_le_mul hk hm)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Nat.cast_mul, smul_smul]
  have hdiff := sub_eq_zero.mpr (h1.symm.trans h2)
  rw [← Finset.sum_sub_distrib] at hdiff
  rw [← hdiff]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_sub _ _ _

private lemma weightDecomp_of_nodes (act : AdamsSemigroupAction R M)
    (n : Fin (N + 1) → ℕ) (hn : ∀ i : Fin (N + 1), 1 ≤ n i)
    (ha : ∀ i l : Fin (N + 1), i ≠ l → IsUnit (((n l : R)) - ((n i : R))))
    {x : M} {c : Fin (N + 1) → M}
    (hexp : ∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c j) :
    x = (∑ j : Fin (N + 1), c j) ∧
      ∀ j : Fin (N + 1), c j ∈ simultaneousWeightSpace act j.val := by
  refine ⟨by simpa using hexp 1 (le_refl 1), fun j ↦ (mem_simultaneousWeightSpace_iff _ _).mpr
    fun m hm ↦ ?_⟩
  let a : Fin (N + 1) → R := fun i ↦ (n i : R)
  have hvan : ∀ i : Fin (N + 1),
      (∑ r : Fin (N + 1), ((a i) ^ r.val) • (act.psi m (c r) - ((m ^ r.val : ℕ) : R) • c r)) = 0 :=
    fun i ↦ by
      simp_rw [show ∀ r : Fin (N + 1), (a i) ^ r.val = (((n i) ^ r.val : ℕ) : R) from
        fun _ ↦ by simp [a, Nat.cast_pow]]
      exact sum_pow_smul_psi_sub_eq_zero_of_polyExp act hexp hm (hn i)
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_smul_eq_zero a ha hvan j)

private lemma weightUnique_of_nodes (act : AdamsSemigroupAction R M)
    (n : Fin (N + 1) → ℕ) (hn : ∀ i : Fin (N + 1), 1 ≤ n i)
    (ha : ∀ i l : Fin (N + 1), i ≠ l → IsUnit (((n l : R)) - ((n i : R))))
    {x : M} {c c' : Fin (N + 1) → M}
    (hc : ∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c j)
    (hc' : ∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c' j) :
    c = c' := funext fun r ↦ by
  let a : Fin (N + 1) → R := fun i ↦ (n i : R)
  have hvan : ∀ i : Fin (N + 1), (∑ j : Fin (N + 1), ((a i) ^ j.val) • (c j - c' j)) = 0 :=
    fun i ↦ by
      have hsub := sub_eq_zero.mpr ((hc (n i) (hn i)).symm.trans (hc' (n i) (hn i)))
      rw [← Finset.sum_sub_distrib] at hsub
      exact (Finset.sum_congr rfl fun _ _ ↦ by simp [a, Nat.cast_pow, smul_sub]).trans hsub
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_smul_eq_zero a ha hvan r)

/-- **Soulé's Polynomial Expansion Equivalence (Pairwise Unit Multiplier Form)**: under
`PairwiseUnitWeightDiff R N k₀` (`k₀ ≥ 1`), `x = ∑ j, c j` with `c j` in the `j`-th simultaneous
weight space **if and only if** `ψᵏ(x) = ∑ j, kʲ • c j` for every `k ≥ 1`. -/
theorem weightDecomposition_iff_polynomialExpansion_of_pairwiseUnit
    (act : AdamsSemigroupAction R M) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hunit : PairwiseUnitWeightDiff R N k₀) (x : M) (c : Fin (N + 1) → M) :
    (x = (∑ j : Fin (N + 1), c j) ∧
        ∀ j : Fin (N + 1), c j ∈ simultaneousWeightSpace act j.val) ↔
      (∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c j) :=
  ⟨fun ⟨hx, hc⟩ _ hk ↦ psi_eq_sum_pow_smul_of_mem_simultaneousWeightSpace act hx hc hk,
    weightDecomp_of_nodes act (fun i ↦ k₀ ^ i.val) (fun i ↦ Nat.one_le_pow i.val k₀ hk₀)
      (finWeightNodes_unit hunit)⟩

/-- **Uniqueness of Polynomial Weight Components (Pairwise Unit Multiplier Form)**. -/
theorem weightDecomposition_unique_of_pairwiseUnit
    (act : AdamsSemigroupAction R M) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hunit : PairwiseUnitWeightDiff R N k₀) {x : M} {c c' : Fin (N + 1) → M}
    (hc : ∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c j)
    (hc' : ∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c' j) :
    c = c' :=
  weightUnique_of_nodes act (fun i ↦ k₀ ^ i.val) (fun i ↦ Nat.one_le_pow i.val k₀ hk₀)
    (finWeightNodes_unit hunit) hc hc'

/-- **Soulé's Polynomial Expansion Equivalence (`IsUnit (N! : R)` Form, Soulé 1985, §1.4)**: when
`(N.factorial : R)` is a unit in `R`, `x = ∑ j, c j` with `c j ∈ simultaneousWeightSpace act j`
**if and only if** `ψᵏ(x) = ∑ j, kʲ • c j` for every `k ≥ 1`. -/
theorem weightDecomposition_iff_polynomialExpansion_of_isUnit_factorial
    (act : AdamsSemigroupAction R M) (hfac : IsUnit ((N.factorial : ℕ) : R))
    (x : M) (c : Fin (N + 1) → M) :
    (x = (∑ j : Fin (N + 1), c j) ∧
        ∀ j : Fin (N + 1), c j ∈ simultaneousWeightSpace act j.val) ↔
      (∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c j) :=
  ⟨fun ⟨hx, hc⟩ _ hk ↦ psi_eq_sum_pow_smul_of_mem_simultaneousWeightSpace act hx hc hk,
    weightDecomp_of_nodes act (fun i ↦ i.val + 1) (fun _ ↦ Nat.succ_le_succ (Nat.zero_le _))
      (pairwise_isUnit_succ_sub_of_isUnit_factorial hfac)⟩

/-- **Uniqueness of Simultaneous Weight Components under `IsUnit (N! : R)` (Soulé 1985, §1.4)**. -/
theorem weightDecomposition_unique_of_isUnit_factorial
    (act : AdamsSemigroupAction R M) (hfac : IsUnit ((N.factorial : ℕ) : R))
    {x : M} {c c' : Fin (N + 1) → M}
    (hc : ∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c j)
    (hc' : ∀ k : ℕ, 1 ≤ k → act.psi k x = ∑ j : Fin (N + 1), ((k ^ j.val : ℕ) : R) • c' j) :
    c = c' :=
  weightUnique_of_nodes act (fun i ↦ i.val + 1) (fun _ ↦ Nat.succ_le_succ (Nat.zero_le _))
    (pairwise_isUnit_succ_sub_of_isUnit_factorial hfac) hc hc'

end SoulePolynomialCriterion

/-! ### 5. Concrete Upper-Triangular Filtered Witness with Off-Diagonal Shear `(k² - k) / 2` -/

section UpperTriangularWitness

theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- Coordinate formula for the `3 × 3` upper-triangular Adams shear operator on `Fin 3 → ℚ`. -/
def upperShearFun (k : ℕ) (v : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  if i = 0 then
    (k : ℚ) ^ 2 * v 0 + (((k : ℚ) ^ 2 - (k : ℚ)) / 2) * v 1 +
      ((2 * (k : ℚ) ^ 2 - (k : ℚ) - 1) / 2) * v 2
  else if i = 1 then
    (k : ℚ) * v 1 + ((k : ℚ) - 1) * v 2
  else v 2

theorem upperShearFun_zero (k : ℕ) (v : Fin 3 → ℚ) :
    upperShearFun k v 0 = (k : ℚ) ^ 2 * v 0 + (((k : ℚ) ^ 2 - (k : ℚ)) / 2) * v 1 +
      ((2 * (k : ℚ) ^ 2 - (k : ℚ) - 1) / 2) * v 2 := by rfl

theorem upperShearFun_one (k : ℕ) (v : Fin 3 → ℚ) :
    upperShearFun k v 1 = (k : ℚ) * v 1 + ((k : ℚ) - 1) * v 2 := by rfl

theorem upperShearFun_two (k : ℕ) (v : Fin 3 → ℚ) :
    upperShearFun k v 2 = v 2 := by rfl

/-- Explicit `3 × 3` upper-triangular Adams linear action on `Fin 3 → ℚ` with diagonal `(k², k, 1)`
and strictly upper-triangular entries `(k² - k) / 2`, `(2k² - k - 1) / 2`, and `k - 1`. -/
def upperShearEndo (k : ℕ) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun := upperShearFun k
  map_add' u v := funext <| fin3_cases
    (by
      simp only [upperShearFun_zero, Pi.add_apply]
      ring)
    (by
      simp only [upperShearFun_one, Pi.add_apply]
      ring)
    (by simp only [upperShearFun_two, Pi.add_apply])
  map_smul' c v := funext <| fin3_cases
    (by
      simp only [upperShearFun_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring)
    (by
      simp only [upperShearFun_one, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring)
    (by simp only [upperShearFun_two, Pi.smul_apply, RingHom.id_apply])

/-- Standard coordinate descending flag on `Fin 3 → ℚ`: `F⁰ = ⊤`, `F¹ = {v | v 2 = 0}`,
`F² = {v | v 1 = 0 ∧ v 2 = 0}`, and `Fʲ = ⊥` for `j ≥ 3`. -/
def upperShearFilt : ℕ → Submodule ℚ (Fin 3 → ℚ)
  | 0 => ⊤
  | 1 => LinearMap.ker (LinearMap.proj (2 : Fin 3))
  | 2 => LinearMap.ker (LinearMap.proj (1 : Fin 3)) ⊓ LinearMap.ker (LinearMap.proj (2 : Fin 3))
  | _ + 3 => ⊥

/-- Concrete non-diagonal `FilteredAdamsModule ℚ (Fin 3 → ℚ) 2` carrying off-diagonal shear
`(k² - k) / 2` on the standard flag `upperShearFilt`. -/
def upperShearModule : FilteredAdamsModule ℚ (Fin 3 → ℚ) 2 where
  psi := upperShearEndo
  psi_one := LinearMap.ext fun v ↦ funext <| fin3_cases
    (by
      simp only [upperShearEndo, LinearMap.coe_mk, AddHom.coe_mk, upperShearFun_zero,
        LinearMap.id_apply, Nat.cast_one]
      ring)
    (by
      simp only [upperShearEndo, LinearMap.coe_mk, AddHom.coe_mk, upperShearFun_one,
        LinearMap.id_apply, Nat.cast_one]
      ring)
    rfl
  psi_mul k m _hk _hm := LinearMap.ext fun v ↦ funext <| fin3_cases
    (by
      simp only [LinearMap.comp_apply, upperShearEndo, LinearMap.coe_mk, AddHom.coe_mk,
        upperShearFun_zero, upperShearFun_one, upperShearFun_two, Nat.cast_mul]
      ring)
    (by
      simp only [LinearMap.comp_apply, upperShearEndo, LinearMap.coe_mk, AddHom.coe_mk,
        upperShearFun_one, upperShearFun_two, Nat.cast_mul]
      ring)
    rfl
  filt := upperShearFilt
  filt_zero := rfl
  filt_succ_le
    | 0 => le_top
    | 1 => inf_le_right
    | 2 => bot_le
    | _ + 3 => le_refl ⊥
  filt_top_vanish := rfl
  psi_sub_pow_mem_filt_succ k _hk j hj v hv := by
    match j with
    | 0 =>
      simp only [upperShearFilt, LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, upperShearEndo, LinearMap.coe_mk, AddHom.coe_mk,
        upperShearFun_two, pow_zero, Nat.cast_one, one_mul, sub_self]
    | 1 =>
      have hv2 : v 2 = 0 := hv
      simp only [upperShearFilt, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, upperShearEndo, LinearMap.coe_mk, AddHom.coe_mk,
        upperShearFun_one, upperShearFun_two, hv2, pow_one]
      exact ⟨by ring, by ring⟩
    | 2 =>
      have hv1 : v 1 = 0 := hv.1
      have hv2 : v 2 = 0 := hv.2
      rw [upperShearFilt, Submodule.mem_bot]
      exact funext <| fin3_cases
        (by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, upperShearEndo,
            LinearMap.coe_mk, AddHom.coe_mk, upperShearFun_zero, hv1, hv2, Nat.cast_pow]
          ring)
        (by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, upperShearEndo,
            LinearMap.coe_mk, AddHom.coe_mk, upperShearFun_one, hv1, hv2]
          ring)
        (by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, upperShearEndo,
            LinearMap.coe_mk, AddHom.coe_mk, upperShearFun_two, hv2]
          ring)
    | _ + 3 => omega

/-- Standard middle flag vector `e₁ = (0, 1, 0)` on `Fin 3 → ℚ`. -/
def upperShearFlagVec₁ (i : Fin 3) : ℚ :=
  if i = 1 then 1 else 0

/-- `upperShearModule.psi k` has `(0, 1)` off-diagonal shear `(k² - k) / 2 ≠ 0` for `k ≥ 2`, so
`upperShearFlagVec₁ ∈ F¹` is not a weight-`1` eigenvector. -/
theorem upperShearModule_offDiag_shear {k : ℕ} (hk : 2 ≤ k) :
    upperShearModule.psi k upperShearFlagVec₁ 0 = ((k : ℚ) ^ 2 - (k : ℚ)) / 2 ∧
      upperShearModule.psi k upperShearFlagVec₁ 0 ≠ 0 ∧
      upperShearFlagVec₁ ∉ simultaneousWeightSpace upperShearModule.toAdamsSemigroupAction 1 := by
  have heq : upperShearModule.psi k upperShearFlagVec₁ 0 = ((k : ℚ) ^ 2 - (k : ℚ)) / 2 := by
    change upperShearFun k upperShearFlagVec₁ 0 = _
    rw [upperShearFun_zero]
    change (k : ℚ) ^ 2 * 0 + (((k : ℚ) ^ 2 - (k : ℚ)) / 2) * 1 +
      ((2 * (k : ℚ) ^ 2 - (k : ℚ) - 1) / 2) * 0 = _
    ring
  have hk_rat : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hpos : (0 : ℚ) < ((k : ℚ) ^ 2 - (k : ℚ)) / 2 := by nlinarith
  refine ⟨heq, ne_of_gt (heq.symm ▸ hpos), fun hmem ↦ ?_⟩
  have hpsi := congrFun (hmem k (le_trans (by decide : 1 ≤ 2) hk)) 0
  change upperShearModule.psi k upperShearFlagVec₁ 0 = ((k ^ 1 : ℕ) : ℚ) * 0 at hpsi
  rw [mul_zero] at hpsi
  exact (ne_of_gt (heq.symm ▸ hpos)) hpsi

/-- Explicit weight-`1` simultaneous eigenvector `(-1/2, 1, 0)` of `upperShearModule`. -/
def upperShearWeightVec₁ (i : Fin 3) : ℚ :=
  if i = 0 then -1 / 2 else if i = 1 then 1 else 0

@[simp] private lemma upperShearWeightVec₁_zero : upperShearWeightVec₁ 0 = -1 / 2 := by rfl

@[simp] private lemma upperShearWeightVec₁_one : upperShearWeightVec₁ 1 = 1 := by rfl

@[simp] private lemma upperShearWeightVec₁_two : upperShearWeightVec₁ 2 = 0 := by rfl

/-- Simultaneous weight-`1` membership of `upperShearWeightVec₁` and agreement of Kratzer's
Lagrange projectors across base multipliers `k₀ = 2` and `k₁ = 3`. -/
theorem upperShearModule_diagonalization_and_projector_independence :
    upperShearWeightVec₁ ∈ simultaneousWeightSpace upperShearModule.toAdamsSemigroupAction 1 ∧
      ∀ j : Fin 3,
        adamsMultiplierProjector upperShearModule 2
            (pairwiseUnitWeightDiff_of_charZero_field 2 (by decide)) j =
          adamsMultiplierProjector upperShearModule 3
            (pairwiseUnitWeightDiff_of_charZero_field 2 (by decide)) j := by
  refine ⟨(mem_simultaneousWeightSpace_iff _ 1).mpr fun k _ ↦ funext <| fin3_cases ?_ ?_ ?_,
    fun j ↦ adamsMultiplierProjector_eq_of_two_multipliers upperShearModule
      (by decide) (by decide) _ _ j⟩
  · simp only [upperShearModule, upperShearEndo, LinearMap.coe_mk, AddHom.coe_mk,
      upperShearFun_zero, upperShearWeightVec₁_zero, upperShearWeightVec₁_one,
      upperShearWeightVec₁_two, Pi.smul_apply, smul_eq_mul, pow_one]
    ring
  · simp only [upperShearModule, upperShearEndo, LinearMap.coe_mk, AddHom.coe_mk,
      upperShearFun_one, upperShearWeightVec₁_one, upperShearWeightVec₁_two, Pi.smul_apply,
      smul_eq_mul, pow_one]
    ring
  · simp only [upperShearModule, upperShearEndo, LinearMap.coe_mk, AddHom.coe_mk,
      upperShearFun_two, upperShearWeightVec₁_two, Pi.smul_apply, smul_eq_mul]
    ring

end UpperTriangularWitness

/-! ### 6. Sharpness Counterexamples: Unfiltered Prime Twisting and Non-Unit Weight Differences -/

section SharpnessCounterexamples

private lemma factorizationProdPow_mul (g : ℕ → ℚ) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (k * m).factorization.prod (fun p e ↦ (g p) ^ e) =
      k.factorization.prod (fun p e ↦ (g p) ^ e) *
        m.factorization.prod (fun p e ↦ (g p) ^ e) := by
  rw [Nat.factorization_mul (Nat.ne_of_gt hk) (Nat.ne_of_gt hm)]
  exact Finsupp.prod_add_index' (fun _p ↦ pow_zero _) (fun _p _e₁ _e₂ ↦ pow_add _ _ _)

/-- First prime-factorization multiplicative character `k ↦ 2^{v₂(k)} ∏_{p ≠ 2} p^{2 v_p(k)}`. -/
noncomputable def twistedFactor₁ (k : ℕ) : ℚ :=
  k.factorization.prod fun p e ↦ (if p = 2 then (2 : ℚ) else (p : ℚ) ^ 2) ^ e

/-- Second prime-factorization multiplicative character `k ↦ 4^{v₂(k)} ∏_{p ≠ 2} p^{v_p(k)}`. -/
noncomputable def twistedFactor₂ (k : ℕ) : ℚ :=
  k.factorization.prod fun p e ↦ (if p = 2 then (4 : ℚ) else (p : ℚ)) ^ e

theorem twistedFactor₁_prime {p : ℕ} (hp : Nat.Prime p) :
    twistedFactor₁ p = if p = 2 then 2 else (p : ℚ) ^ 2 := by
  unfold twistedFactor₁
  rw [hp.factorization, Finsupp.prod_single_index]
  · exact pow_one _
  · exact pow_zero _

theorem twistedFactor₂_prime {p : ℕ} (hp : Nat.Prime p) :
    twistedFactor₂ p = if p = 2 then 4 else (p : ℚ) := by
  unfold twistedFactor₂
  rw [hp.factorization, Finsupp.prod_single_index]
  · exact pow_one _
  · exact pow_zero _

/-- Genuine unfiltered `AdamsSemigroupAction ℚ (ℚ × ℚ)` swapping weights `1` and `2` between the
prime `p = 2` and odd primes `p ≠ 2`. -/
noncomputable def twistedPrimeAction : AdamsSemigroupAction ℚ (ℚ × ℚ) where
  psi k := LinearMap.prodMap (twistedFactor₁ k • LinearMap.id) (twistedFactor₂ k • LinearMap.id)
  psi_one := by
    have h1 : twistedFactor₁ 1 = 1 := by simp [twistedFactor₁]
    have h2 : twistedFactor₂ 1 = 1 := by simp [twistedFactor₂]
    exact LinearMap.ext fun _ ↦ Prod.ext (by simp [h1]) (by simp [h2])
  psi_mul k m hk hm := by
    have h1 := factorizationProdPow_mul (fun p ↦ if p = 2 then (2 : ℚ) else (p : ℚ) ^ 2) hk hm
    have h2 := factorizationProdPow_mul (fun p ↦ if p = 2 then (4 : ℚ) else (p : ℚ)) hk hm
    refine LinearMap.ext fun _ ↦ Prod.ext ?_ ?_
    · simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, twistedFactor₁]
      rw [h1, mul_assoc]
    · simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, twistedFactor₂]
      rw [h2, mul_assoc]

/-- **Sharpness Counterexample 1 (Unfiltered Prime Twisting)**: `twistedPrimeAction` satisfies
`(ψᵖ - p • id) ∘ (ψᵖ - p² • id) = 0` for every prime `p`, yet `singleEigenspace 2 1 = range inl`
and `singleEigenspace 3 1 = range inr`, so multiplier independence fails and no compatible
`FilteredAdamsModule ℚ (ℚ × ℚ) 2` structure exists. -/
theorem twistedPrimeAction_sharpness :
    (∀ p : ℕ, Nat.Prime p →
      (twistedPrimeAction.psi p - (p : ℚ) • LinearMap.id).comp
        (twistedPrimeAction.psi p - ((p ^ 2 : ℕ) : ℚ) • LinearMap.id) = 0) ∧
      singleMultiplierEigenspace twistedPrimeAction 2 1 = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) ∧
      singleMultiplierEigenspace twistedPrimeAction 3 1 = LinearMap.range (LinearMap.inr ℚ ℚ ℚ) ∧
      singleMultiplierEigenspace twistedPrimeAction 2 1 ≠
        singleMultiplierEigenspace twistedPrimeAction 3 1 ∧
      ∀ F : FilteredAdamsModule ℚ (ℚ × ℚ) 2, F.toAdamsSemigroupAction ≠ twistedPrimeAction := by
  have hann : ∀ p : ℕ, Nat.Prime p →
      (twistedPrimeAction.psi p - (p : ℚ) • LinearMap.id).comp
        (twistedPrimeAction.psi p - ((p ^ 2 : ℕ) : ℚ) • LinearMap.id) = 0 := by
    intro p hp
    refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_
    · change twistedFactor₁ p * (twistedFactor₁ p * x.1 - ((p ^ 2 : ℕ) : ℚ) * x.1) -
        (p : ℚ) * (twistedFactor₁ p * x.1 - ((p ^ 2 : ℕ) : ℚ) * x.1) = 0
      rw [twistedFactor₁_prime hp, Nat.cast_pow]
      by_cases hp2 : p = 2
      · subst hp2
        norm_num
      · simp only [hp2, ↓reduceIte]
        ring
    · change twistedFactor₂ p * (twistedFactor₂ p * x.2 - ((p ^ 2 : ℕ) : ℚ) * x.2) -
        (p : ℚ) * (twistedFactor₂ p * x.2 - ((p ^ 2 : ℕ) : ℚ) * x.2) = 0
      rw [twistedFactor₂_prime hp, Nat.cast_pow]
      by_cases hp2 : p = 2
      · subst hp2
        norm_num
      · simp only [hp2, ↓reduceIte]
        ring
  have heig2 : singleMultiplierEigenspace twistedPrimeAction 2 1 =
      LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by
    ext ⟨a, b⟩
    rw [mem_singleMultiplierEigenspace_iff, LinearMap.mem_range]
    change (twistedFactor₁ 2 * a, twistedFactor₂ 2 * b) =
        (((2 ^ 1 : ℕ) : ℚ) * a, ((2 ^ 1 : ℕ) : ℚ) * b) ↔
      ∃ u : ℚ, (u, (0 : ℚ)) = (a, b)
    rw [twistedFactor₁_prime Nat.prime_two, twistedFactor₂_prime Nat.prime_two]
    simp only [↓reduceIte, Prod.mk.injEq]
    refine ⟨fun ⟨_, hb⟩ ↦ ⟨a, rfl, ?_⟩, ?_⟩
    · norm_num at hb
      linarith
    · rintro ⟨_, rfl, hb⟩
      rw [← hb]
      norm_num
  have heig3 : singleMultiplierEigenspace twistedPrimeAction 3 1 =
      LinearMap.range (LinearMap.inr ℚ ℚ ℚ) := by
    ext ⟨a, b⟩
    rw [mem_singleMultiplierEigenspace_iff, LinearMap.mem_range]
    change (twistedFactor₁ 3 * a, twistedFactor₂ 3 * b) =
        (((3 ^ 1 : ℕ) : ℚ) * a, ((3 ^ 1 : ℕ) : ℚ) * b) ↔
      ∃ v : ℚ, ((0 : ℚ), v) = (a, b)
    have h32 : (3 : ℕ) ≠ 2 := by decide
    rw [twistedFactor₁_prime Nat.prime_three, twistedFactor₂_prime Nat.prime_three]
    simp only [h32, ↓reduceIte, Prod.mk.injEq]
    refine ⟨fun ⟨ha, _⟩ ↦ ⟨b, ?_, rfl⟩, ?_⟩
    · norm_num at ha
      linarith
    · rintro ⟨_, ha, rfl⟩
      rw [← ha]
      norm_num
  have hne : singleMultiplierEigenspace twistedPrimeAction 2 1 ≠
      singleMultiplierEigenspace twistedPrimeAction 3 1 := by
    intro heq
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := ⟨1, rfl⟩
    rw [← heig2, heq, heig3, LinearMap.mem_range] at hmem
    rcases hmem with ⟨_, hv⟩
    exact one_ne_zero (congrArg Prod.fst hv).symm
  refine ⟨hann, heig2, heig3, hne, fun F hF ↦ ?_⟩
  have heq := singleMultiplierEigenspace_eq_of_two_multipliers F (k₀ := 2) (k₁ := 3) (j := 1)
    (by decide) (by decide) (by decide)
    (pairwiseUnitWeightDiff_of_charZero_field 2 (by decide))
    (pairwiseUnitWeightDiff_of_charZero_field 2 (by decide))
  rw [hF] at heq
  exact hne heq

/-- Descending filtration on `ZMod 2 × ZMod 2` for `N = 1`: `F⁰ = ⊤`, `F¹ = ker fst`, `F^{≥2} = ⊥`.
-/
def modTwoFilt : ℕ → Submodule (ZMod 2) (ZMod 2 × ZMod 2)
  | 0 => ⊤
  | 1 => LinearMap.ker (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
  | _ + 2 => ⊥

/-- Genuine `FilteredAdamsModule (ZMod 2) (ZMod 2 × ZMod 2) 1` with diagonal weights `0` and `1`. -/
def modTwoFilteredModule : FilteredAdamsModule (ZMod 2) (ZMod 2 × ZMod 2) 1 where
  toAdamsSemigroupAction :=
    prodAction (pureWeightAction (ZMod 2) (ZMod 2) 0) (pureWeightAction (ZMod 2) (ZMod 2) 1)
  filt := modTwoFilt
  filt_zero := rfl
  filt_succ_le
    | 0 => le_top
    | 1 => bot_le
    | _ + 2 => le_refl ⊥
  filt_top_vanish := rfl
  psi_sub_pow_mem_filt_succ k _hk j hj p hp := by
    match j with
    | 0 => simp [modTwoFilt]
    | 1 =>
      have hp1 : p.1 = 0 := hp
      rw [modTwoFilt, Submodule.mem_bot]
      exact Prod.ext (by simp [hp1]) (by simp)
    | _ + 2 => omega

/-- **Sharpness Counterexample 2 (Non-Unit Weight Difference at `k₀ = 3` over `ZMod 2`)**: on
`modTwoFilteredModule`, `3¹ - 3⁰ = 0` is not a unit in `ZMod 2`, and at `k₀ = 3` all conclusions
of Kratzer's theorem fail simultaneously. -/
theorem modTwoFilteredModule_sharpness :
    ¬ IsUnit (((3 ^ 1 : ℕ) : ZMod 2) - ((3 ^ 0 : ℕ) : ZMod 2)) ∧
      singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 0 = ⊤ ∧
      singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 1 = ⊤ ∧
      ¬ (singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 1 ≤
          modTwoFilteredModule.filt 1) ∧
      singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 0 ⊓
          modTwoFilteredModule.filt 1 ≠ ⊥ ∧
      singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 0 ≠
        simultaneousWeightSpace modTwoFilteredModule.toAdamsSemigroupAction 0 := by
  have hnot_unit : ¬ IsUnit (((3 ^ 1 : ℕ) : ZMod 2) - ((3 ^ 0 : ℕ) : ZMod 2)) := by
    rw [show (((3 ^ 1 : ℕ) : ZMod 2) - ((3 ^ 0 : ℕ) : ZMod 2)) = 0 by decide]
    exact not_isUnit_zero
  have h3 : (3 : ZMod 2) = 1 := by decide
  have heig0 : singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 0 = ⊤ :=
    eq_top_iff.mpr fun ⟨_, _⟩ _ ↦ (mem_singleMultiplierEigenspace_iff _ _ _).mpr <|
      Prod.ext (by simp [modTwoFilteredModule]) (by simp [modTwoFilteredModule, h3])
  have heig1 : singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 1 = ⊤ :=
    eq_top_iff.mpr fun ⟨_, _⟩ _ ↦ (mem_singleMultiplierEigenspace_iff _ _ _).mpr <|
      Prod.ext (by simp [modTwoFilteredModule, h3]) (by simp [modTwoFilteredModule, h3])
  have hnot_le : ¬ (singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 1 ≤
      modTwoFilteredModule.filt 1) := fun hle ↦ by
    have hmem : ((1 : ZMod 2), (0 : ZMod 2)) ∈
        singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 1 :=
      heig1.symm ▸ Submodule.mem_top
    exact one_ne_zero (hle hmem : ((1 : ZMod 2), (0 : ZMod 2)).1 = 0)
  have hinf_ne : singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 0 ⊓
      modTwoFilteredModule.filt 1 ≠ ⊥ := fun hbot ↦ by
    have hmem : ((0 : ZMod 2), (1 : ZMod 2)) ∈
        singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 0 ⊓
          modTwoFilteredModule.filt 1 := ⟨heig0.symm ▸ Submodule.mem_top, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.snd hmem)
  have hne_sim : singleMultiplierEigenspace modTwoFilteredModule.toAdamsSemigroupAction 3 0 ≠
      simultaneousWeightSpace modTwoFilteredModule.toAdamsSemigroupAction 0 := fun heq ↦ by
    have hmem : ((0 : ZMod 2), (1 : ZMod 2)) ∈
        simultaneousWeightSpace modTwoFilteredModule.toAdamsSemigroupAction 0 :=
      heq ▸ heig0.symm ▸ Submodule.mem_top
    have h2 := congrArg Prod.snd (hmem 2 (by decide))
    have h2_zero : ((2 : ℕ) : ZMod 2) = 0 := by decide
    simp only [modTwoFilteredModule, prodAction_psi_apply, pureWeightAction_psi_apply, pow_one,
      pow_zero, Nat.cast_one, Prod.smul_mk, smul_eq_mul, mul_one, one_mul, h2_zero] at h2
    exact one_ne_zero h2.symm
  exact ⟨hnot_unit, heig0, heig1, hnot_le, hinf_ne, hne_sim⟩

end SharpnessCounterexamples

end PaperLib.KTheory.AdamsProjector.MultiplierIndependence
