module

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
public import Mathlib

/-!
# Algebraic Foundations for Borel-Serre Parabolic Corner Complexes in `SL_n`

Algebraic and combinatorial foundations inspired by A. Borel and J.-P. Serre
(*Comment. Math. Helv.* 48, 1973, Theorems 7.8, 8.6, and 9.3) and K. S. Brown
(*Cohomology of Groups*, GTM 87, Ch. VIII, Sections 9-11): archimedean symmetric domain
dimensions for `SL_n` over a number field `F`, subspace-flag parabolic stabilizers and
Bruhat-Levi dimensions, principal and Dedekind congruence subgroups of `SL_n`, algebraic
collar retraction models, class-number cusp-orbit bounds, and finite free integral
cellular chain complexes with Euler-Poincare and Shapiro transfer identities.
-/

@[expose] public section

namespace Algebra.ArithmeticGroups.ParabolicCornerComplex

open scoped Matrix

/-!
## Archimedean Place Signatures and Symmetric Manifold Dimension
-/

/-- Dimension `n * (n + 1) / 2 - 1` of the real symmetric factor `SL_n(R) / SO(n)` at a real
infinite place of a number field for matrix rank `n`. -/
def realSymFactorDim (n : ℕ) : ℕ := n * (n + 1) / 2 - 1

/-- Dimension `n ^ 2 - 1` of the complex symmetric factor `SL_n(C) / SU(n)` at a conjugate pair
of complex infinite places of a number field for matrix rank `n`. -/
def complexSymFactorDim (n : ℕ) : ℕ := n ^ 2 - 1

/-- Exact archimedean symmetric manifold dimension for `SL_n` at infinite place signature
`(r₁, r₂)`, combining `r₁` real symmetric factors and `r₂` complex symmetric factors. -/
def symDomainDim (r₁ r₂ n : ℕ) : ℕ :=
  r₁ * (n * (n + 1) / 2 - 1) + r₂ * (n ^ 2 - 1)

/-- Symmetric manifold dimension associated directly to a concrete number field `F` of degree
`[F : Q] = r₁ + 2 * r₂` and special linear rank `n`. -/
noncomputable def numberFieldSymDim (F : Type*) [Field F] [NumberField F] (n : ℕ) : ℕ :=
  symDomainDim (NumberField.InfinitePlace.nrRealPlaces F)
    (NumberField.InfinitePlace.nrComplexPlaces F) n

/-- Parity of `n * (n + 1)` and explicit positivity guards preventing truncated subtraction in the
real and complex symmetric factor formulas for `1 ≤ n`. -/
theorem even_mul_succ_and_factor_guards {n : ℕ} (hn : 1 ≤ n) :
    Even (n * (n + 1)) ∧ 1 ≤ n * (n + 1) / 2 ∧ 1 ≤ n ^ 2 := by
  have hmul : 2 ≤ n * (n + 1) := by nlinarith
  exact ⟨Nat.even_mul_succ_self n, by omega, by nlinarith⟩

/-- Decomposition of `symDomainDim` into real and complex single-place factor dimensions. -/
@[scoped simp]
theorem symDomainDim_eq_factor_sum (r₁ r₂ n : ℕ) :
    symDomainDim r₁ r₂ n = r₁ * realSymFactorDim n + r₂ * complexSymFactorDim n := rfl

/-- For any number field `F`, the signature `(nrRealPlaces F, nrComplexPlaces F)` satisfies
`r₁ + 2 * r₂ = finrank Q F` with strictly positive rational degree `1 ≤ finrank Q F`. -/
theorem numberField_places_eq_finrank_pos (F : Type*) [Field F] [NumberField F] :
    NumberField.InfinitePlace.nrRealPlaces F +
        2 * NumberField.InfinitePlace.nrComplexPlaces F = Module.finrank ℚ F ∧
      1 ≤ Module.finrank ℚ F :=
  ⟨NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F, Module.finrank_pos⟩

/-- At degenerate rank `n = 1`, both `SL_1(R) / SO(1)` and `SL_1(C) / SU(1)` are points, so the
archimedean symmetric domain has dimension zero for every place signature `(r₁, r₂)`. -/
@[scoped simp]
theorem symDomainDim_rank_one (r₁ r₂ : ℕ) : symDomainDim r₁ r₂ 1 = 0 := by
  simp [symDomainDim]

/-- Whenever `1 ≤ r₁ + 2 * r₂` and `2 ≤ n`, the rational split torus rank `n - 1` never exceeds
the archimedean symmetric manifold dimension `symDomainDim r₁ r₂ n`. -/
theorem splitRank_le_symDomainDim {r₁ r₂ n : ℕ} (hsig : 1 ≤ r₁ + 2 * r₂) (hn : 2 ≤ n) :
    n - 1 ≤ symDomainDim r₁ r₂ n := by
  unfold symDomainDim
  have hreal : n - 1 ≤ n * (n + 1) / 2 - 1 := by
    have hprod : 2 * n ≤ n * (n + 1) := by nlinarith
    omega
  have hcomp : n - 1 ≤ n ^ 2 - 1 := by
    have hsq : n ≤ n ^ 2 := by nlinarith
    omega
  by_cases hr₁ : 1 ≤ r₁
  · have hterm : 1 * (n - 1) ≤ r₁ * (n * (n + 1) / 2 - 1) :=
      Nat.mul_le_mul hr₁ hreal
    omega
  · have hr₂ : 1 ≤ r₂ := by omega
    have hterm : 1 * (n - 1) ≤ r₂ * (n ^ 2 - 1) :=
      Nat.mul_le_mul hr₂ hcomp
    omega

/-- Strict positivity of the symmetric manifold dimension whenever `1 ≤ r₁ + 2 * r₂` and
`2 ≤ n`. -/
theorem symDomainDim_pos {r₁ r₂ n : ℕ} (hsig : 1 ≤ r₁ + 2 * r₂) (hn : 2 ≤ n) :
    0 < symDomainDim r₁ r₂ n := by
  have hle := splitRank_le_symDomainDim hsig hn
  omega

/-- Monotonicity of `symDomainDim r₁ r₂` in the matrix rank parameter `1 ≤ m ≤ n`. -/
theorem symDomainDim_mono_rank {r₁ r₂ m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    symDomainDim r₁ r₂ m ≤ symDomainDim r₁ r₂ n := by
  unfold symDomainDim
  have hprod : m * (m + 1) ≤ n * (n + 1) := Nat.mul_le_mul hmn (by omega)
  have hdiv : m * (m + 1) / 2 - 1 ≤ n * (n + 1) / 2 - 1 := by omega
  have hsq : m ^ 2 - 1 ≤ n ^ 2 - 1 := by
    have hpow : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hmn 2
    have hm1 : 1 ≤ m ^ 2 := by nlinarith
    omega
  exact Nat.add_le_add (Nat.mul_le_mul_left r₁ hdiv) (Nat.mul_le_mul_left r₂ hsq)

/-- Strict monotonicity of `symDomainDim r₁ r₂` in matrix rank `1 ≤ m < n` for any non-trivial
place signature `1 ≤ r₁ + 2 * r₂`. -/
theorem symDomainDim_strictMono_rank {r₁ r₂ m n : ℕ}
    (hsig : 1 ≤ r₁ + 2 * r₂) (hm : 1 ≤ m) (hmn : m < n) :
    symDomainDim r₁ r₂ m < symDomainDim r₁ r₂ n := by
  unfold symDomainDim
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hreal_lt : m * (m + 1) / 2 - 1 < (m + k + 1) * (m + k + 1 + 1) / 2 - 1 := by
    have hstep : m * (m + 1) + 4 ≤ (m + k + 1) * (m + k + 1 + 1) := by nlinarith
    have hm2 : 2 ≤ m * (m + 1) := by nlinarith
    omega
  have hcomp_lt : m ^ 2 - 1 < (m + k + 1) ^ 2 - 1 := by
    have hstep : m ^ 2 + 3 ≤ (m + k + 1) ^ 2 := by nlinarith
    have hm1 : 1 ≤ m ^ 2 := by nlinarith
    omega
  by_cases hr₁ : 1 ≤ r₁
  · have hleft : r₁ * (m * (m + 1) / 2 - 1) <
        r₁ * ((m + k + 1) * (m + k + 1 + 1) / 2 - 1) :=
      Nat.mul_lt_mul_of_pos_left hreal_lt (by omega)
    have hright : r₂ * (m ^ 2 - 1) ≤ r₂ * ((m + k + 1) ^ 2 - 1) :=
      Nat.mul_le_mul_left r₂ (Nat.le_of_lt hcomp_lt)
    omega
  · have hr₂ : 1 ≤ r₂ := by omega
    have hleft : r₁ * (m * (m + 1) / 2 - 1) ≤
        r₁ * ((m + k + 1) * (m + k + 1 + 1) / 2 - 1) :=
      Nat.mul_le_mul_left r₁ (Nat.le_of_lt hreal_lt)
    have hright : r₂ * (m ^ 2 - 1) < r₂ * ((m + k + 1) ^ 2 - 1) :=
      Nat.mul_lt_mul_of_pos_left hcomp_lt hr₂
    omega

/-- Additivity of `symDomainDim` under disjoint union of real and complex infinite places. -/
@[scoped simp]
theorem symDomainDim_add_signature (a₁ b₁ a₂ b₂ n : ℕ) :
    symDomainDim (a₁ + b₁) (a₂ + b₂) n =
      symDomainDim a₁ a₂ n + symDomainDim b₁ b₂ n := by
  unfold symDomainDim
  ring

/-- Monotonicity of `symDomainDim` with respect to both real and complex place counts. -/
theorem symDomainDim_mono_signature {a₁ b₁ a₂ b₂ n : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    symDomainDim a₁ a₂ n ≤ symDomainDim b₁ b₂ n := by
  unfold symDomainDim
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_right _ h₂)

/-- Over `Q`, there is a unique real infinite place and zero complex infinite places, so
`numberFieldSymDim Q n = n * (n + 1) / 2 - 1`. -/
theorem numberFieldSymDim_rat (n : ℕ) :
    numberFieldSymDim ℚ n = n * (n + 1) / 2 - 1 := by
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hr₁ : NumberField.InfinitePlace.nrRealPlaces ℚ = 1 :=
    NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hfin
  have hr₂ : NumberField.InfinitePlace.nrComplexPlaces ℚ = 0 :=
    NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hfin
  simp [numberFieldSymDim, symDomainDim, hr₁, hr₂]

/-- Exact archimedean symmetric dimensions for `SL_n` over `Q` (`r₁ = 1, r₂ = 0`) at ranks
`n = 2, 3, 4, 7`. -/
theorem symDomainDim_rat_table :
    symDomainDim 1 0 2 = 2 ∧ symDomainDim 1 0 3 = 5 ∧
      symDomainDim 1 0 4 = 9 ∧ symDomainDim 1 0 7 = 27 := by
  decide

/-- Exact archimedean symmetric dimensions for `SL_n` over an imaginary quadratic field
(`r₁ = 0, r₂ = 1`) across ranks `n = 2, 3, 4, 7`. -/
theorem symDomainDim_imag_quad_table :
    symDomainDim 0 1 2 = 3 ∧ symDomainDim 0 1 3 = 8 ∧
      symDomainDim 0 1 4 = 15 ∧ symDomainDim 0 1 7 = 48 := by
  decide

/-- Exact archimedean symmetric dimensions for `SL_n` over real quadratic (`r₁ = 2, r₂ = 0`) and
mixed cubic (`r₁ = 1, r₂ = 1`) signatures at ranks `n = 2, 3, 4, 7`. -/
theorem symDomainDim_real_quad_cubic_table :
    symDomainDim 2 0 2 = 4 ∧ symDomainDim 2 0 3 = 10 ∧
      symDomainDim 1 1 4 = 24 ∧ symDomainDim 1 1 7 = 75 := by
  decide

/-!
## Proper Subspace Flags, Parabolic Subgroups, and Corner Codimension
-/

/-- Over a field `F`, any `g : SL_n(F)` acts as an `F`-linear automorphism of `Fin n → F`, so
mapping a subspace `W` into itself is equivalent to mapping `W` onto `W`. -/
theorem subspace_mulVecLin_le_iff_eq {n : ℕ} {F : Type*} [Field F]
    (g : Matrix.SpecialLinearGroup (Fin n) F) (W : Submodule F (Fin n → F)) :
    Submodule.map (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)) W ≤ W ↔
      Submodule.map (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)) W = W := by
  constructor
  · intro hle
    have heq_map :
        Submodule.map (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)) W =
          Submodule.map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap W := rfl
    have hfin :
        Module.finrank F (Submodule.map (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)) W) =
          Module.finrank F W := by
      rw [heq_map]
      exact LinearEquiv.finrank_map_eq (Matrix.SpecialLinearGroup.toLin' g) W
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  · intro heq
    exact le_of_eq heq

/-- Parabolic stabilizer subgroup in `SL_n(F)` of an `F`-linear subspace `W` of `Fin n → F`. -/
def subspaceParabolic {n : ℕ} {F : Type*} [Field F]
    (W : Submodule F (Fin n → F)) : Subgroup (Matrix.SpecialLinearGroup (Fin n) F) :=
  ⟨⟨⟨{ g | Submodule.map (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)) W ≤ W },
    fun {a b} ha hb => by
      rintro _ ⟨v, hv, rfl⟩
      have hbv : Matrix.mulVecLin (b : Matrix (Fin n) (Fin n) F) v ∈ W := hb ⟨v, hv, rfl⟩
      have habv :
          Matrix.mulVecLin (a : Matrix (Fin n) (Fin n) F)
            (Matrix.mulVecLin (b : Matrix (Fin n) (Fin n) F) v) ∈ W := ha ⟨_, hbv, rfl⟩
      change ((a * b : Matrix.SpecialLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ v ∈ W
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      exact habv⟩,
    by
      rintro _ ⟨v, hv, rfl⟩
      change (1 : Matrix (Fin n) (Fin n) F) *ᵥ v ∈ W
      simpa using hv⟩,
    fun {g} hg => by
      have hgeq : Submodule.map (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)) W = W :=
        (subspace_mulVecLin_le_iff_eq g W).mp hg
      rintro _ ⟨v, hv, rfl⟩
      rw [← hgeq] at hv
      rcases hv with ⟨u, hu, rfl⟩
      have hcancel :
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ
            ((g : Matrix (Fin n) (Fin n) F) *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
      change ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ
        ((g : Matrix (Fin n) (Fin n) F) *ᵥ u) ∈ W
      rw [hcancel]
      exact hu⟩

/-- Membership in `subspaceParabolic W` holds precisely when `Matrix.mulVecLin g` maps `W` into
`W`. -/
@[scoped simp]
theorem mem_subspaceParabolic_iff {n : ℕ} {F : Type*} [Field F]
    (W : Submodule F (Fin n → F)) (g : Matrix.SpecialLinearGroup (Fin n) F) :
    g ∈ subspaceParabolic W ↔
      Submodule.map (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)) W ≤ W :=
  Iff.rfl

/-- Concrete `k`-step flag representation in `F^n` recording the nested `F`-subspaces, the
`(k + 1)` staircase block dimensions, and the semisimple Levi split rank. -/
structure ParabolicFlag (F : Type*) [Field F] (n k : ℕ) where
  /-- Chain of `k` proper `F`-subspaces inside `Fin n → F`. -/
  subspace : Fin k → Submodule F (Fin n → F)
  /-- Block-staircase composition `(d_0, ..., d_k)` of ambient dimension `n`. -/
  stepDim : Fin (k + 1) → ℕ
  /-- Rational split rank of the semisimple Levi factor `∏ SL_{d_a}`. -/
  semisimpleLeviRank : ℕ

/-- Compatibility of nested subspaces in `ParabolicFlag F n k` with cumulative staircase block
dimensions `dim_F W_i = ∑_{j ≤ i} d_j`. -/
def HasStepCumulativeRank {F : Type*} [Field F] {n k : ℕ}
    (P : ParabolicFlag F n k) : Prop :=
  Monotone P.subspace ∧
    ∀ i : Fin k, Module.finrank F (P.subspace i) =
      ∑ j : Fin (k + 1), if j.1 ≤ i.1 then P.stepDim j else 0

/-- Structural admissibility predicate for a `k`-step parabolic flag in `F^n`: positive block
sizes summing to `n`, exact semisimple Levi split rank, and cumulative subspace dimensions.
A strictly proper parabolic subgroup (`flagParabolic P ≠ ⊤`) additionally requires `1 ≤ k`;
at `k = 0` this predicate admits the trivial empty flag with `flagParabolic P = ⊤`. -/
def ProperParabolicFlag {F : Type*} [Field F] {n k : ℕ}
    (P : ParabolicFlag F n k) : Prop :=
  P.semisimpleLeviRank = (∑ a : Fin (k + 1), (P.stepDim a - 1)) ∧
    (∑ a : Fin (k + 1), P.stepDim a = n) ∧
    (∀ a : Fin (k + 1), 1 ≤ P.stepDim a) ∧
    HasStepCumulativeRank P

/-- Dimension `∑_{a < b} d_a * d_b` of the unipotent radical `R_u(P)` of a block-staircase
parabolic subgroup `P` inside `SL_n`. -/
def unipotentDim {F : Type*} [Field F] {n k : ℕ} (P : ParabolicFlag F n k) : ℕ :=
  ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), if a < b then P.stepDim a * P.stepDim b else 0

/-- Dimension `(∑_a d_a^2) - 1` of the reductive Levi subgroup `L_P = S(∏ GL_{d_a})` in `SL_n`. -/
def leviDim {F : Type*} [Field F] {n k : ℕ} (P : ParabolicFlag F n k) : ℕ :=
  (∑ a : Fin (k + 1), P.stepDim a ^ 2) - 1

/-- Standard `F`-parabolic subgroup `P ≤ SL_n(F)` stabilizing every subspace of a flag `P`. -/
def flagParabolic {F : Type*} [Field F] {n k : ℕ}
    (P : ParabolicFlag F n k) : Subgroup (Matrix.SpecialLinearGroup (Fin n) F) :=
  ⨅ i : Fin k, subspaceParabolic (P.subspace i)

/-- Every `ProperParabolicFlag` has strictly increasing subspaces `W_0 < W_1 < ... < W_{k-1}`. -/
theorem properParabolicFlag_strictMono {F : Type*} [Field F] {n k : ℕ}
    {P : ParabolicFlag F n k} (hP : ProperParabolicFlag P) :
    StrictMono P.subspace := by
  rcases hP with ⟨_, _, hpos, hmono, hcum⟩
  intro i j hij
  have hle : P.subspace i ≤ P.subspace j := hmono (le_of_lt hij)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hfr : Module.finrank F (P.subspace i) = Module.finrank F (P.subspace j) := by
    rw [heq]
  rw [hcum i, hcum j] at hfr
  have hpoint :
      ∀ a : Fin (k + 1),
        (if a.1 ≤ i.1 then P.stepDim a else 0) ≤
          (if a.1 ≤ j.1 then P.stepDim a else 0) := by
    intro a
    by_cases hai : a.1 ≤ i.1
    · have haj : a.1 ≤ j.1 := le_trans hai (le_of_lt hij)
      simp [hai, haj]
    · simp [hai]
  have hlt_at_j :
      (if j.castSucc.1 ≤ i.1 then P.stepDim j.castSucc else 0) <
        (if j.castSucc.1 ≤ j.1 then P.stepDim j.castSucc else 0) := by
    have hnot : ¬ j.castSucc.1 ≤ i.1 := by
      rw [Fin.val_castSucc]
      exact Nat.not_le.mpr hij
    have hyes : j.castSucc.1 ≤ j.1 := by
      rw [Fin.val_castSucc]
    split_ifs
    exact hpos j.castSucc
  have hsum_lt :
      (∑ a : Fin (k + 1), if a.1 ≤ i.1 then P.stepDim a else 0) <
        ∑ a : Fin (k + 1), if a.1 ≤ j.1 then P.stepDim a else 0 :=
    Finset.sum_lt_sum (fun a _ => hpoint a) ⟨j.castSucc, Finset.mem_univ _, hlt_at_j⟩
  omega

/-- Every subspace `W_i` in a `ProperParabolicFlag` is strictly proper (`W_i ≠ ⊥` and `W_i ≠ ⊤`). -/
theorem properParabolicFlag_nontrivial_steps {F : Type*} [Field F] {n k : ℕ}
    {P : ParabolicFlag F n k} (hP : ProperParabolicFlag P) (i : Fin k) :
    P.subspace i ≠ ⊥ ∧ P.subspace i ≠ ⊤ := by
  rcases hP with ⟨_, hsum, hpos, _, hcum⟩
  have hfri := hcum i
  constructor
  · intro hbot
    rw [hbot, finrank_bot] at hfri
    have hle0 :
        (if (0 : Fin (k + 1)).1 ≤ i.1 then P.stepDim 0 else 0) ≤
          ∑ j : Fin (k + 1), if j.1 ≤ i.1 then P.stepDim j else 0 :=
      Finset.single_le_sum
        (f := fun j : Fin (k + 1) => if j.1 ≤ i.1 then P.stepDim j else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    have h0i : (0 : Fin (k + 1)).1 ≤ i.1 := Nat.zero_le _
    have hp0 : 1 ≤ P.stepDim 0 := hpos 0
    split_ifs at hle0
    omega
  · intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hfri
    have hpoint :
        ∀ j : Fin (k + 1),
          (if j.1 ≤ i.1 then P.stepDim j else 0) ≤ P.stepDim j := by
      intro j
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hlast_lt :
        (if (Fin.last k).1 ≤ i.1 then P.stepDim (Fin.last k) else 0) <
          P.stepDim (Fin.last k) := by
      have hnot : ¬ (Fin.last k).1 ≤ i.1 := by
        rw [Fin.val_last]
        exact Nat.not_le.mpr i.2
      split_ifs
      exact hpos (Fin.last k)
    have hlt_n :
        (∑ j : Fin (k + 1), if j.1 ≤ i.1 then P.stepDim j else 0) <
          ∑ j : Fin (k + 1), P.stepDim j :=
      Finset.sum_lt_sum (fun j _ => hpoint j) ⟨Fin.last k, Finset.mem_univ _, hlast_lt⟩
    omega

/-- Corner codimension bounds and Levi split-rank partition: for any proper `k`-step parabolic flag
with `1 ≤ k`, one has `2 ≤ n`, `k ≤ n - 1`, and `semisimpleLeviRank + k = n - 1`. -/
theorem properParabolicFlag_codim_bounds {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 ≤ k) {P : ParabolicFlag F n k} (hP : ProperParabolicFlag P) :
    2 ≤ n ∧ k ≤ n - 1 ∧ P.semisimpleLeviRank + k = n - 1 := by
  rcases hP with ⟨hlevi, hsum, hpos, _⟩
  have hcard : k + 1 ≤ ∑ a : Fin (k + 1), P.stepDim a := by
    calc
      k + 1 = ∑ _a : Fin (k + 1), 1 := by simp
      _ ≤ ∑ a : Fin (k + 1), P.stepDim a := Finset.sum_le_sum fun a _ => hpos a
  have hn2 : 2 ≤ n := by omega
  have hk_le : k ≤ n - 1 := by omega
  have hlevi_add :
      (∑ a : Fin (k + 1), (P.stepDim a - 1)) + (k + 1) = ∑ a : Fin (k + 1), P.stepDim a := by
    calc
      (∑ a : Fin (k + 1), (P.stepDim a - 1)) + (k + 1) =
          (∑ a : Fin (k + 1), (P.stepDim a - 1)) + ∑ _a : Fin (k + 1), 1 := by simp
      _ = ∑ a : Fin (k + 1), (P.stepDim a - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ a : Fin (k + 1), P.stepDim a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hpa := hpos a
          omega
  refine ⟨hn2, hk_le, ?_⟩
  omega

private theorem sq_sum_eq_sum_sq_add_two_upper :
    ∀ (m : ℕ) (d : Fin m → ℕ),
      (∑ a : Fin m, d a) ^ 2 =
        (∑ a : Fin m, d a ^ 2) +
          2 * ∑ a : Fin m, ∑ b : Fin m, if a < b then d a * d b else 0
  | 0, _ => by simp
  | m + 1, d => by
      have ih := sq_sum_eq_sum_sq_add_two_upper m (fun i => d i.castSucc)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlast_zero :
          (∑ b : Fin (m + 1), if Fin.last m < b then d (Fin.last m) * d b else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : ¬ Fin.last m < b := not_lt.mpr (Fin.le_last b)
        simp [hnot]
      have hinner :
          ∀ i : Fin m,
            (∑ b : Fin (m + 1), if i.castSucc < b then d i.castSucc * d b else 0) =
              (∑ j : Fin m, if i < j then d i.castSucc * d j.castSucc else 0) +
                d i.castSucc * d (Fin.last m) := by
        intro i
        rw [Fin.sum_univ_castSucc]
        have hlt : i.castSucc < Fin.last m := Fin.castSucc_lt_last i
        simp [hlt]
      simp_rw [hlast_zero, add_zero, hinner, Finset.sum_add_distrib, ← Finset.sum_mul]
      linarith

/-- Bruhat-Levi dimension decomposition for any proper parabolic flag in `SL_n`:
`dim L_P + 2 * dim R_u(P) = n ^ 2 - 1`. -/
theorem leviDim_add_two_mul_unipotentDim {F : Type*} [Field F] {n k : ℕ}
    (hn : 1 ≤ n) {P : ParabolicFlag F n k} (hP : ProperParabolicFlag P) :
    leviDim P + 2 * unipotentDim P = n ^ 2 - 1 := by
  rcases hP with ⟨_, hsum, hpos, _⟩
  unfold leviDim unipotentDim
  have hsq := sq_sum_eq_sum_sq_add_two_upper (k + 1) P.stepDim
  rw [hsum] at hsq
  have hsq_pos : 1 ≤ ∑ a : Fin (k + 1), P.stepDim a ^ 2 := by
    have h0 : 1 ≤ P.stepDim 0 ^ 2 := by
      have hp0 := hpos 0
      nlinarith
    have hle : P.stepDim 0 ^ 2 ≤ ∑ a : Fin (k + 1), P.stepDim a ^ 2 :=
      Finset.single_le_sum (f := fun a : Fin (k + 1) => P.stepDim a ^ 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
    omega
  have hn_sq : 1 ≤ n ^ 2 := by nlinarith
  omega

/-- Poset refinement `RefinesFlag Q P`: every subspace step of the coarser flag `P` appears as a
subspace step of the finer flag `Q`. -/
def RefinesFlag {F : Type*} [Field F] {n k m : ℕ}
    (Q : ParabolicFlag F n m) (P : ParabolicFlag F n k) : Prop :=
  ∀ i : Fin k, ∃ j : Fin m, P.subspace i = Q.subspace j

/-- Refining a subspace flag reverses inclusion of standard parabolic subgroups:
`RefinesFlag Q P` implies `flagParabolic Q ≤ flagParabolic P` inside `SL_n(F)`. -/
theorem flagParabolic_antitone_of_refines {F : Type*} [Field F] {n k m : ℕ}
    {Q : ParabolicFlag F n m} {P : ParabolicFlag F n k} (href : RefinesFlag Q P) :
    flagParabolic Q ≤ flagParabolic P := by
  intro g hg
  rw [flagParabolic, Subgroup.mem_iInf] at hg ⊢
  intro i
  obtain ⟨j, hj⟩ := href i
  rw [hj]
  exact hg j

/-- Corner codimension monotonicity under flag refinement: if `Q` refines `P` between proper
parabolic flags, the Euclidean corner codimension satisfies `k ≤ m`. -/
theorem cornerCodim_le_of_refines {F : Type*} [Field F] {n k m : ℕ}
    {P : ParabolicFlag F n k} {Q : ParabolicFlag F n m}
    (hP : ProperParabolicFlag P) (href : RefinesFlag Q P) :
    k ≤ m := by
  have hstrict : StrictMono P.subspace := properParabolicFlag_strictMono hP
  have hinj_sub : Function.Injective P.subspace := hstrict.injective
  choose idx hidx using href
  have hinj_idx : Function.Injective idx := by
    intro i₁ i₂ heq
    apply hinj_sub
    rw [hidx i₁, hidx i₂, heq]
  simpa using Fintype.card_le_of_injective idx hinj_idx

/-- Standard `r`-dimensional coordinate-prefix subspace `{ v : Fin n → F | ∀ j ≥ r, v j = 0 }`. -/
def coordPrefixSubspace (F : Type*) [Field F] (n r : ℕ) :
    Submodule F (Fin n → F) :=
  ⟨⟨⟨{ v | ∀ j : Fin n, r ≤ j.1 → v j = 0 },
    fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]⟩,
    fun _ _ => rfl⟩,
    fun c {v} hv j hj => by simp [hv j hj]⟩

private def coordPrefixEquiv (F : Type*) [Field F] {n r : ℕ} (hr : r ≤ n) :
    coordPrefixSubspace F n r ≃ₗ[F] (Fin r → F) where
  toFun v i := v.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u :=
    ⟨fun j => if hj : j.1 < r then u ⟨j.1, hj⟩ else 0,
      fun j hj => by simp [Nat.not_lt.mpr hj]⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    by_cases hj : j.1 < r
    · simp [hj]
    · simp only [hj, ↓reduceDIte]
      exact (v.2 j (Nat.le_of_not_lt hj)).symm
  right_inv u := by
    funext i
    simp [i.2]

/-- Exact `F`-dimension of `coordPrefixSubspace F n r` for `r ≤ n` and monotonicity in `r`. -/
theorem finrank_coordPrefixSubspace {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    (hr₁ : r₁ ≤ r₂) (hr₂ : r₂ ≤ n) :
    Module.finrank F (coordPrefixSubspace F n r₁) = r₁ ∧
      coordPrefixSubspace F n r₁ ≤ coordPrefixSubspace F n r₂ := by
  constructor
  · have hr₁n : r₁ ≤ n := le_trans hr₁ hr₂
    exact (coordPrefixEquiv F hr₁n).finrank_eq.trans (Module.finrank_fin_fun F)
  · intro v hv j hj
    exact hv j (le_trans hr₁ hj)

/-- Properness and unipotent radical witness for `subspaceParabolic (coordPrefixSubspace F n r)`
when `i.1 < r ≤ j.1`: upper-block transvections `I + b E_{i,j}` stabilize `W_r`, while the
opposite lower-block transvection `I + E_{j,i}` moves `e_i` outside `W_r`, proving
`subspaceParabolic W_r ≠ ⊤`. -/
theorem coordPrefixParabolic_ne_top {F : Type*} [Field F] {n r : ℕ}
    {i j : Fin n} (hi : i.1 < r) (hj : r ≤ j.1) (hij : i ≠ j) (b : F) :
    Matrix.SpecialLinearGroup.transvection hij b ∈
        subspaceParabolic (coordPrefixSubspace F n r) ∧
      subspaceParabolic (coordPrefixSubspace F n r) ≠ ⊤ := by
  constructor
  · rw [mem_subspaceParabolic_iff]
    rintro _ ⟨v, hv, rfl⟩ p hp
    have hip : i ≠ p := fun hpeq => by
      have hv_eq := congrArg Fin.val hpeq
      omega
    change ((1 + Matrix.single i j b) *ᵥ v) p = 0
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, hv p hp, zero_add]
    simp [Matrix.mulVec, dotProduct, hip]
  · intro htop
    have hlow : Matrix.SpecialLinearGroup.transvection hij.symm (1 : F) ∈
        subspaceParabolic (coordPrefixSubspace F n r) := by
      rw [htop]
      exact Subgroup.mem_top _
    rw [mem_subspaceParabolic_iff] at hlow
    let e_i : Fin n → F := Pi.single i 1
    have he_i : e_i ∈ coordPrefixSubspace F n r := fun q hq =>
      Pi.single_eq_of_ne (fun hqe => by
        have hv_eq := congrArg Fin.val hqe
        omega) 1
    have himg := hlow ⟨e_i, he_i, rfl⟩ j hj
    change ((1 + Matrix.single j i (1 : F)) *ᵥ e_i) j = 0 at himg
    have he_ij : e_i j = 0 := Pi.single_eq_of_ne hij.symm 1
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, he_ij, zero_add] at himg
    have hsingle : (Matrix.single j i (1 : F) *ᵥ e_i) j = 1 := by
      simp [e_i, Matrix.mulVec, dotProduct, Matrix.single_apply]
    exact one_ne_zero (hsingle ▸ himg)

/-- Alternating face-count identity on the Borel-Serre corner complex of `SL_n` (`2 ≤ n`): the
alternating sum of binomial face counts `choose (n - 1) k` across codimensions `0 ≤ k ≤ n - 1`
vanishes identically. -/
theorem parabolicCorner_alternating_faces {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (Nat.choose (n - 1) k : ℤ)) = 0 := by
  have hpow := add_pow (-1 : ℤ) (1 : ℤ) (n - 1)
  have hzero : ((-1 : ℤ) + 1) ^ (n - 1) = 0 := by
    rw [neg_add_cancel]
    exact zero_pow (by omega)
  have hlen : n - 1 + 1 = n := by omega
  rw [hzero, hlen] at hpow
  symm
  simpa using hpow

/-!
## Neat Principal Congruence Subgroups and Geodesic Corner Retractions
-/

/-- Reduction modulo `m` homomorphism `SL_n(Z) →* SL_n(ZMod m)`. -/
def intCongruenceHom (n m : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin n) (ZMod m) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m))

/-- Principal congruence subgroup `Γ(m) = ker(SL_n(Z) →* SL_n(ZMod m))` inside `SL_n(Z)`. -/
def principalCongruenceSubgroup (n m : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ) :=
  (intCongruenceHom n m).ker

/-- Dedekind-ring reduction homomorphism `SL_n(O_F) →* SL_n(O_F ⧸ I)` for an ideal `I` of the
ring of integers `RingOfIntegers F`. -/
def dedekindCongruenceHom {F : Type*} [Field F] (n : ℕ)
    (I : Ideal (NumberField.RingOfIntegers F)) :
    Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers F) →*
      Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers F ⧸ I) :=
  Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)

/-- Principal congruence subgroup `Γ(I) ≤ SL_n(O_F)` modulo an ideal `I` of `RingOfIntegers F`. -/
def dedekindCongruenceSubgroup {F : Type*} [Field F] (n : ℕ)
    (I : Ideal (NumberField.RingOfIntegers F)) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers F)) :=
  (dedekindCongruenceHom n I).ker

/-- Ideal-inclusion monotonicity for Dedekind congruence subgroups in `SL_n(O_F)`: whenever
`I ≤ J` are ideals of `RingOfIntegers F`, `Γ(I) ≤ Γ(J)`. -/
theorem dedekindCongruenceSubgroup_mono {F : Type*} [Field F] (n : ℕ)
    {I J : Ideal (NumberField.RingOfIntegers F)} (hIJ : I ≤ J) :
    dedekindCongruenceSubgroup n I ≤ dedekindCongruenceSubgroup n J := by
  intro g hg
  rw [dedekindCongruenceSubgroup, MonoidHom.mem_ker] at hg ⊢
  have hfac :
      dedekindCongruenceHom n J g =
        Matrix.SpecialLinearGroup.map (Ideal.Quotient.factor hIJ)
          (dedekindCongruenceHom n I g) := by
    apply Matrix.SpecialLinearGroup.ext
    intro a b
    rfl
  rw [hfac, hg, map_one]

/-- Tower compatibility of `intCongruenceHom` under integer divisibility `d ∣ m` and
`dedekindCongruenceHom` under ideal inclusion `I ≤ J` in `RingOfIntegers F`. -/
theorem congruenceHom_tower_comp {n d m : ℕ} (hdm : d ∣ m) {F : Type*} [Field F]
    {I J : Ideal (NumberField.RingOfIntegers F)} (hIJ : I ≤ J) :
    (Matrix.SpecialLinearGroup.map (ZMod.castHom hdm (ZMod d))).comp
        (intCongruenceHom n m) = intCongruenceHom n d ∧
      (Matrix.SpecialLinearGroup.map (Ideal.Quotient.factor hIJ)).comp
        (dedekindCongruenceHom n I) = dedekindCongruenceHom n J := by
  constructor
  · ext g a b
    simp [intCongruenceHom]
  · ext g a b
    rfl

/-- Every principal congruence subgroup `principalCongruenceSubgroup n m` at positive level
`[NeZero m]` has finite index in `SL_n(ℤ)`. -/
instance instFiniteIndexPrincipalCongruenceSubgroup (n m : ℕ) [NeZero m] :
    (principalCongruenceSubgroup n m).FiniteIndex := by
  unfold principalCongruenceSubgroup intCongruenceHom
  infer_instance

/-- Every principal congruence subgroup `principalCongruenceSubgroup n m` at positive level
`[NeZero m]` has finite index in `SL_n(ℤ)` with strictly positive index `0 < index`. -/
theorem principalCongruence_finiteIndex (n m : ℕ) [NeZero m] :
    (principalCongruenceSubgroup n m).FiniteIndex ∧
      0 < (principalCongruenceSubgroup n m).index :=
  ⟨inferInstance, Nat.pos_of_ne_zero Subgroup.index_ne_zero⟩

/-- Minkowski mod-`m` sign separation: for every level `3 ≤ m`, `-1 ≠ 1` inside `ZMod m`. -/
theorem neg_one_zmod_ne_one_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    (-1 : ZMod m) ≠ 1 := by
  intro heq
  have hadd : (-1 : ZMod m) + 1 = 1 + 1 := congrArg (· + 1) heq
  rw [neg_add_cancel, one_add_one_eq_two] at hadd
  have htwo : ((2 : ℕ) : ZMod m) = 0 := by simpa using hadd.symm
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp htwo
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem prod_diagInvolVec {n : ℕ} (hn : 2 ≤ n) :
    (∏ i : Fin n, (if i.1 = 0 ∨ i.1 = 1 then (-1 : ℤ) else 1)) = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
      decide
  | succ k hk ih =>
      rw [Fin.prod_univ_castSucc]
      have hcast :
          (∏ i : Fin k, (if i.castSucc.1 = 0 ∨ i.castSucc.1 = 1 then (-1 : ℤ) else 1)) =
            ∏ i : Fin k, (if i.1 = 0 ∨ i.1 = 1 then (-1 : ℤ) else 1) :=
        Finset.prod_congr rfl fun i _ => by simp only [Fin.val_castSucc]
      have hlast : ¬ ((Fin.last k).1 = 0 ∨ (Fin.last k).1 = 1) := by
        rw [Fin.val_last]
        omega
      rw [hcast, ih, one_mul]
      split_ifs
      rfl

/-- Explicit diagonal involution `diag(-1, -1, 1, ..., 1) ∈ SL_n(Z)` of order `2` for `2 ≤ n`. -/
def diagInvolSL (n : ℕ) (hn : 2 ≤ n) :
    Matrix.SpecialLinearGroup (Fin n) ℤ :=
  ⟨Matrix.diagonal (fun i => if i.1 = 0 ∨ i.1 = 1 then (-1 : ℤ) else 1), by
    rw [Matrix.det_diagonal]
    exact prod_diagInvolVec hn⟩

/-- For every `2 ≤ n` and every neat congruence level `3 ≤ m`, `diagInvolSL n hn` has exact
multiplicative order `2` in `SL_n(Z)` and is excluded from `principalCongruenceSubgroup n m`. -/
theorem diagInvolSL_order_two_and_excluded {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) :
    diagInvolSL n hn ^ 2 = 1 ∧
      diagInvolSL n hn ≠ 1 ∧
      diagInvolSL n hn ∉ principalCongruenceSubgroup n m := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    dsimp only [diagInvolSL]
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs
      · norm_num
      · norm_num
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · intro hone
    have hentry := congrArg (fun M : Matrix.SpecialLinearGroup (Fin n) ℤ =>
      M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) hone
    simp [diagInvolSL] at hentry
  · intro hmem
    rw [principalCongruenceSubgroup, MonoidHom.mem_ker] at hmem
    let i₀ : Fin n := ⟨0, by omega⟩
    have hentry := congrArg
      (fun M : Matrix.SpecialLinearGroup (Fin n) (ZMod m) => M.1 i₀ i₀) hmem
    change Int.castRingHom (ZMod m)
      ((Matrix.diagonal fun i : Fin n =>
        if i.1 = 0 ∨ i.1 = 1 then (-1 : ℤ) else 1) i₀ i₀) = 1 at hentry
    have hneg : (-1 : ZMod m) = 1 := by simpa [i₀] using hentry
    exact neg_one_zmod_ne_one_of_three_le hm hneg

/-- Central involution `-I_2` inside `SL_2(Z)`. -/
def negIdentitySL2 : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨-(1 : Matrix (Fin 2) (Fin 2) ℤ), by decide⟩

/-- Torsion-avoidance for `-I_2`: `negIdentitySL2` does not lie in `Γ(m) ≤ SL_2(Z)` whenever
`3 ≤ m`. -/
theorem negIdentitySL2_not_mem_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    negIdentitySL2 ∉ principalCongruenceSubgroup 2 m := by
  intro hmem
  rw [principalCongruenceSubgroup, MonoidHom.mem_ker] at hmem
  have hentry := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) => M.1 0 0) hmem
  change Int.castRingHom (ZMod m) ((-(1 : Matrix (Fin 2) (Fin 2) ℤ)) 0 0) = 1 at hentry
  have hneg : (-1 : ZMod m) = 1 := by simpa using hentry
  exact neg_one_zmod_ne_one_of_three_le hm hneg

/-- Iterated powers and congruence-level divisibility of elementary unipotent transvections in
`SL_n(Z)`. -/
theorem transvection_pow_and_congruence_mem {n m : ℕ} {i j : Fin n}
    (hij : i ≠ j) (c : ℤ) (k : ℕ) :
    Matrix.SpecialLinearGroup.transvection hij c ^ k =
        Matrix.SpecialLinearGroup.transvection hij ((k : ℤ) * c) ∧
      (Matrix.SpecialLinearGroup.transvection hij c ∈
        principalCongruenceSubgroup n m ↔ (m : ℤ) ∣ c) := by
  constructor
  · induction k with
    | zero =>
        rw [pow_zero]
        apply Matrix.SpecialLinearGroup.ext
        intro a b
        simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection]
    | succ r ih =>
        rw [pow_succ, ih]
        apply Matrix.SpecialLinearGroup.ext
        intro a b
        have hmul := congrArg (fun M => M a b)
          (Matrix.transvection_mul_transvection_same i j hij ((r : ℤ) * c) c)
        have hrhs : (r : ℤ) * c + c = ((r + 1 : ℕ) : ℤ) * c := by
          push_cast
          ring
        rwa [hrhs] at hmul
  · rw [principalCongruenceSubgroup, MonoidHom.mem_ker]
    refine ⟨fun hker => ?_, fun hdvd => ?_⟩
    · have hentry := congrArg (fun M : Matrix.SpecialLinearGroup (Fin n) (ZMod m) => M.1 i j) hker
      change Int.castRingHom (ZMod m) (((1 : Matrix (Fin n) (Fin n) ℤ) +
        Matrix.single i j c) i j) = (1 : Matrix (Fin n) (Fin n) (ZMod m)) i j at hentry
      have hzero : (c : ZMod m) = 0 := by simpa [Matrix.one_apply_ne hij] using hentry
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd c m).mp hzero
    · have hcast : (c : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c m).mpr hdvd
      apply Matrix.SpecialLinearGroup.ext
      intro a b
      change Int.castRingHom (ZMod m) ((1 + Matrix.single i j c) a b) =
        (1 : Matrix (Fin n) (Fin n) (ZMod m)) a b
      by_cases hab : a = b
      · subst hab
        simp [Matrix.single_apply, hcast]
      · simp [Matrix.single_apply, Matrix.one_apply_ne hab, hcast]

/-- Euclidean corner retraction chart on `[0, ∞)^k × e(P)` with ambient symmetric dimension,
positive Weyl root-scaling operator on `Q^k`, and horospherical fiber automorphism on `Q^q`. -/
structure CornerRetractChart (k q : ℕ) where
  /-- Ambient symmetric manifold dimension `d = k + q`. -/
  ambientDim : ℕ
  /-- Positive root-weight scaling endomorphism along the `k` geodesic corner coordinates. -/
  rootScale : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ)
  /-- Unipotent horospherical automorphism along the `q`-dimensional corner face `e(P)`. -/
  fiberShear : (Fin q → ℚ) →ₗ[ℚ] (Fin q → ℚ)

/-- Compatibility predicate for a Borel-Serre geodesic corner chart: codimension decomposition
`ambientDim = k + q`, injective root-scaling weights, and bijective horospherical fiber chart. -/
def AdmissibleCornerChart {k q : ℕ} (C : CornerRetractChart k q) : Prop :=
  C.ambientDim = k + q ∧ Function.Injective C.rootScale ∧ Function.Bijective C.fiberShear

/-- Geodesic collar deformation flow `H_t` (`t ∈ [0, 1]`) retracting the collared neighborhood
`(Fin k → Q) × (Fin q → Q)` onto the boundary corner `{0} × e(P)`. -/
def geodesicCollarFlow {k q : ℕ} (C : CornerRetractChart k q)
    (t : ℚ) (p : (Fin k → ℚ) × (Fin q → ℚ)) : (Fin k → ℚ) × (Fin q → ℚ) :=
  ((1 - t) • p.1 + (t * (1 - t)) • C.rootScale p.1, p.2 + (t * (1 - t)) • (C.fiberShear p.2 - p.2))

/-- Endpoint and idempotent retraction laws of `geodesicCollarFlow` (Borel-Serre geodesic collar
retraction onto `{0} × e(P)`). -/
theorem geodesicCollarFlow_endpoints_retract {k q : ℕ}
    (C : CornerRetractChart k q) (p : (Fin k → ℚ) × (Fin q → ℚ)) :
    geodesicCollarFlow C 0 p = p ∧ geodesicCollarFlow C 1 p = (0, p.2) ∧
      geodesicCollarFlow C 1 (geodesicCollarFlow C 1 p) = geodesicCollarFlow C 1 p := by
  simp [geodesicCollarFlow]

/-- Algebraic contraction homotopy of the collared corner model `(Fin k → ℚ) × (Fin q → ℚ)`
onto the origin `(0, 0)`, modeling the linear-coordinate contractibility of a Borel-Serre
corner face `e(P)`. -/
def cornerFaceHomotopy {k q : ℕ} (C : CornerRetractChart k q)
    (t : ℚ) (p : (Fin k → ℚ) × (Fin q → ℚ)) : (Fin k → ℚ) × (Fin q → ℚ) :=
  ((1 - t) • p.1 + (t * (1 - t)) • C.rootScale p.1,
    (1 - t) • p.2 + (t * (1 - t)) • C.fiberShear p.2)

/-- Contractibility endpoints of `cornerFaceHomotopy`: identity at `t = 0`, collapse
to `(0, 0)` at `t = 1`, and stationarity of the basepoint `(0, 0)` for all `t`. -/
theorem cornerFaceContraction_endpoints {k q : ℕ}
    (C : CornerRetractChart k q) (t : ℚ) (p : (Fin k → ℚ) × (Fin q → ℚ)) :
    cornerFaceHomotopy C 0 p = p ∧ cornerFaceHomotopy C 1 p = (0, 0) ∧
      cornerFaceHomotopy C t (0, 0) = (0, 0) := by
  simp [cornerFaceHomotopy]

/-!
## Cusp Class-Number Bounds, Compactness, and Integral Cellular Homology
-/

/-- Arithmetic cusp-orbit upper bound `idx * (2^(n - 1) - 1) * |Cl(O_F)|^(n - 1)` controlling the
number of `Γ`-conjugacy classes of proper `F`-parabolic boundary faces on `Γ \ X_n^{BS}` for a
subgroup `Γ ≤ SL_n(O_F)` of finite index `idx`. -/
noncomputable def cuspOrbitUpperBound (F : Type*) [Field F] [NumberField F] (n idx : ℕ) : ℕ :=
  idx * (2 ^ (n - 1) - 1) *
    (@Fintype.card (ClassGroup (NumberField.RingOfIntegers F)) (Fintype.ofFinite _)) ^ (n - 1)

/-- Strict positivity and finiteness of the class group `ClassGroup (RingOfIntegers F)` and the
induced parabolic cusp-orbit bound for `2 ≤ n` and `1 ≤ idx`. -/
theorem cuspOrbitUpperBound_pos (F : Type*) [Field F] [NumberField F]
    {n idx : ℕ} (hn : 2 ≤ n) (hidx : 1 ≤ idx) :
    0 < Nat.card (ClassGroup (NumberField.RingOfIntegers F)) ∧
      1 ≤ cuspOrbitUpperBound F n idx := by
  have hcl : 0 < Nat.card (ClassGroup (NumberField.RingOfIntegers F)) := Nat.card_pos
  refine ⟨hcl, ?_⟩
  unfold cuspOrbitUpperBound
  have hpow2 : 2 ≤ 2 ^ (n - 1) :=
    @Nat.pow_le_pow_right 2 (by decide) 1 (n - 1) (by omega)
  have hmid : 1 ≤ 2 ^ (n - 1) - 1 := by omega
  have hcl_fin : 1 ≤ @Fintype.card (ClassGroup (NumberField.RingOfIntegers F))
      (Fintype.ofFinite _) := @Fintype.card_pos _ (Fintype.ofFinite _) inferInstance
  have hcl_pow : 1 ≤ (@Fintype.card (ClassGroup (NumberField.RingOfIntegers F))
      (Fintype.ofFinite _)) ^ (n - 1) := Nat.one_le_pow (n - 1) _ hcl_fin
  have hleft : 1 ≤ idx * (2 ^ (n - 1) - 1) := by nlinarith
  nlinarith

/-- Finite free integral cellular chain complex representing a compact Borel-Serre quotient
`Γ \ X_n^{BS}` (Borel-Serre Theorem 9.3), equipped with top cellular dimension, boundary cusp
cell count, degreewise free `Z`-ranks, and cellular boundary operators `∂_{k+1} : C_{k+1} → C_k`. -/
structure CompactCornerChain where
  /-- Top cellular dimension of the finite CW structure on `Γ \ X_n^{BS}`. -/
  topDim : ℕ
  /-- Number of boundary corner cells lying on `∂(Γ \ X_n^{BS})`. -/
  cuspCells : ℕ
  /-- Number of `k`-cells generating `C_k(Γ \ X_n^{BS}, Z) = (Fin (cellRank k) → Z)`. -/
  cellRank : ℕ → ℕ
  /-- Integral cellular boundary matrices `∂_{k+1} : C_{k+1} →ₗ[Z] C_k`. -/
  bdry : ∀ k : ℕ, (Fin (cellRank (k + 1)) → ℤ) →ₗ[ℤ] (Fin (cellRank k) → ℤ)

/-- Admissibility predicate for a finite Borel-Serre cellular chain complex: positive cusp cell
budget bounded by `1`-cells, vanishing above `topDim`, non-trivial `1`-boundary, and `∂² = 0`. -/
def CellularBoundaryChain (C : CompactCornerChain) : Prop :=
  C.cuspCells ∈ Set.Icc 1 (C.cellRank 1) ∧ (∀ k : ℕ, C.topDim < k → C.cellRank k = 0) ∧
    C.bdry 0 ≠ 0 ∧ ∀ k : ℕ, (C.bdry k).comp (C.bdry (k + 1)) = 0

/-- Submodule of integral `k`-cycles `Z_k(C) ≤ (Fin (C.cellRank k) → Z)`: all `0`-chains in
degree `0`, and `ker (C.bdry m)` in degree `m + 1`. -/
def cyclesSubmodule (C : CompactCornerChain) :
    ∀ k : ℕ, Submodule ℤ (Fin (C.cellRank k) → ℤ)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (C.bdry m)

/-- Submodule of integral `k`-boundaries pulled back inside `cyclesSubmodule C k`. -/
def boundariesSubmodule (C : CompactCornerChain) (k : ℕ) :
    Submodule ℤ (cyclesSubmodule C k) :=
  Submodule.comap (cyclesSubmodule C k).subtype (LinearMap.range (C.bdry k))

/-- Simp characterization of `cyclesSubmodule` in positive degree `m + 1`. -/
@[scoped simp]
theorem cyclesSubmodule_succ (C : CompactCornerChain) (m : ℕ) :
    cyclesSubmodule C (m + 1) = LinearMap.ker (C.bdry m) :=
  rfl

/-- For any two composable finite-matrix `Z`-linear maps `dOut` and `dIn`, the homology subquotient
`ker dOut ⧸ comap (ker dOut).subtype (range dIn)` is a finitely generated `Z`-module. -/
theorem ker_quot_range_module_finite {a b c : ℕ}
    (dOut : (Fin b → ℤ) →ₗ[ℤ] (Fin a → ℤ))
    (dIn : (Fin c → ℤ) →ₗ[ℤ] (Fin b → ℤ)) :
    Module.Finite ℤ
      ((LinearMap.ker dOut) ⧸
        Submodule.comap (LinearMap.ker dOut).subtype (LinearMap.range dIn)) :=
  inferInstance

/-- Integral cellular homology `H_k(C, Z) = cyclesSubmodule C k ⧸ boundariesSubmodule C k` is a
finitely generated `Z`-module in every degree `k : ℕ` (Borel-Serre Theorem 9.3 finiteness). -/
theorem integralHomology_module_finite (C : CompactCornerChain) (k : ℕ) :
    Module.Finite ℤ (cyclesSubmodule C k ⧸ boundariesSubmodule C k) :=
  inferInstance

/-- Vanishing of integral cellular homology above `symDomainDim r₁ r₂ n`: whenever
`C.topDim ≤ symDomainDim r₁ r₂ n < k`, `H_k(C, Z)` is a subsingleton of `Z`-rank `0`. -/
theorem integralHomology_vanishes_above_dim {r₁ r₂ n k : ℕ}
    {C : CompactCornerChain} (hC : CellularBoundaryChain C)
    (hdim : C.topDim ≤ symDomainDim r₁ r₂ n) (hk : symDomainDim r₁ r₂ n < k) :
    Subsingleton (cyclesSubmodule C k ⧸ boundariesSubmodule C k) ∧
      Module.finrank ℤ (cyclesSubmodule C k ⧸ boundariesSubmodule C k) = 0 := by
  rcases hC with ⟨_, hvan, _, _⟩
  have hzero : C.cellRank k = 0 := hvan k (lt_of_le_of_lt hdim hk)
  have hempty : IsEmpty (Fin (C.cellRank k)) := by
    rw [hzero]
    infer_instance
  have hsub_ambient : Subsingleton (Fin (C.cellRank k) → ℤ) :=
    ⟨fun f g => funext fun i => hempty.elim i⟩
  have hsub_cycles : Subsingleton (cyclesSubmodule C k) :=
    ⟨fun x y => Subtype.ext (@Subsingleton.elim _ hsub_ambient x.1 y.1)⟩
  have hsub_quot : Subsingleton (cyclesSubmodule C k ⧸ boundariesSubmodule C k) :=
    ⟨fun x y => Quotient.inductionOn₂' x y fun a b =>
      congrArg Submodule.Quotient.mk (@Subsingleton.elim _ hsub_cycles a b)⟩
  exact ⟨hsub_quot, @Module.finrank_zero_of_subsingleton ℤ _ _ _ _ _ hsub_quot⟩

private theorem range_bdry_le_cycles {C : CompactCornerChain}
    (hC : CellularBoundaryChain C) (k : ℕ) :
    LinearMap.range (C.bdry k) ≤ cyclesSubmodule C k := by
  rcases hC with ⟨_, _, _, hnil⟩
  cases k with
  | zero =>
      exact le_top
  | succ m =>
      rintro _ ⟨x, rfl⟩
      rw [cyclesSubmodule_succ, LinearMap.mem_ker]
      have hcomp := LinearMap.congr_fun (hnil m) x
      simpa using hcomp

private theorem cyclesSubmodule_finite (C : CompactCornerChain) (k : ℕ) :
    Module.Finite ℤ (cyclesSubmodule C k) :=
  Module.Finite.of_fg
    ((isNoetherian_of_isNoetherianRing_of_finite ℤ
      (Fin (C.cellRank k) → ℤ)).noetherian (cyclesSubmodule C k))

private theorem partial_eulerPoincare_sum {C : CompactCornerChain}
    (hC : CellularBoundaryChain C) :
    ∀ D : ℕ,
      (∑ k ∈ Finset.range (D + 1), (-1 : ℤ) ^ k * (C.cellRank k : ℤ)) =
        (∑ k ∈ Finset.range (D + 1),
          (-1 : ℤ) ^ k *
            (Module.finrank ℤ (cyclesSubmodule C k ⧸ boundariesSubmodule C k) : ℤ)) +
          (-1 : ℤ) ^ D * (Module.finrank ℤ (LinearMap.range (C.bdry D)) : ℤ)
  | 0 => by
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
      have hfin0 : Module.Finite ℤ (cyclesSubmodule C 0) := cyclesSubmodule_finite C 0
      have hquot :=
        @Submodule.finrank_quotient_add_finrank ℤ (cyclesSubmodule C 0) _ _ _ _ _ hfin0
          (boundariesSubmodule C 0)
      have hb_eq :
          Module.finrank ℤ (boundariesSubmodule C 0) =
            Module.finrank ℤ (LinearMap.range (C.bdry 0)) :=
        (Submodule.comapSubtypeEquivOfLe (range_bdry_le_cycles hC 0)).finrank_eq
      have hz0 : Module.finrank ℤ (cyclesSubmodule C 0) = C.cellRank 0 := by
        change Module.finrank ℤ (⊤ : Submodule ℤ (Fin (C.cellRank 0) → ℤ)) = C.cellRank 0
        rw [finrank_top, Module.finrank_fin_fun ℤ]
      rw [hb_eq, hz0] at hquot
      omega
  | D + 1 => by
      simp_rw [Finset.sum_range_succ (n := D + 1)]
      rw [partial_eulerPoincare_sum hC D]
      have hrn := LinearMap.finrank_range_add_finrank_ker (C.bdry D)
      rw [Module.finrank_fin_fun ℤ] at hrn
      have hfinD : Module.Finite ℤ (cyclesSubmodule C (D + 1)) :=
        cyclesSubmodule_finite C (D + 1)
      have hquot :=
        @Submodule.finrank_quotient_add_finrank ℤ (cyclesSubmodule C (D + 1)) _ _ _ _ _ hfinD
          (boundariesSubmodule C (D + 1))
      have hb_eq :
          Module.finrank ℤ (boundariesSubmodule C (D + 1)) =
            Module.finrank ℤ (LinearMap.range (C.bdry (D + 1))) :=
        (Submodule.comapSubtypeEquivOfLe (range_bdry_le_cycles hC (D + 1))).finrank_eq
      change Module.finrank ℤ (cyclesSubmodule C (D + 1) ⧸ boundariesSubmodule C (D + 1)) +
        Module.finrank ℤ (boundariesSubmodule C (D + 1)) =
          Module.finrank ℤ (LinearMap.ker (C.bdry D)) at hquot
      rw [hb_eq] at hquot
      have hcell :
          (C.cellRank (D + 1) : ℤ) =
            (Module.finrank ℤ (LinearMap.range (C.bdry D)) : ℤ) +
              (Module.finrank ℤ
                (cyclesSubmodule C (D + 1) ⧸ boundariesSubmodule C (D + 1)) : ℤ) +
              (Module.finrank ℤ (LinearMap.range (C.bdry (D + 1))) : ℤ) := by
        omega
      rw [hcell, pow_succ (-1 : ℤ) D]
      ring

/-- Integral Euler-Poincare alternating rank identity on any `CellularBoundaryChain`: the
alternating sum of cellular generator counts equals the alternating sum of integral homology
`Z`-ranks. -/
theorem eulerPoincare_alternating_rank {C : CompactCornerChain}
    (hC : CellularBoundaryChain C) :
    (∑ k ∈ Finset.range (C.topDim + 1), (-1 : ℤ) ^ k * (C.cellRank k : ℤ)) =
      ∑ k ∈ Finset.range (C.topDim + 1),
        (-1 : ℤ) ^ k *
          (Module.finrank ℤ (cyclesSubmodule C k ⧸ boundariesSubmodule C k) : ℤ) := by
  have hpart := partial_eulerPoincare_sum hC C.topDim
  rcases hC with ⟨_, hvan, _, _⟩
  have htop_succ : C.cellRank (C.topDim + 1) = 0 := hvan (C.topDim + 1) (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (C.bdry C.topDim)
  rw [Module.finrank_fin_fun ℤ] at hrn
  have hbdry_zero : Module.finrank ℤ (LinearMap.range (C.bdry C.topDim)) = 0 := by omega
  rw [hbdry_zero] at hpart
  simpa using hpart

/-- Shapiro coinduced cellular chain complex across `d` cosets of a finite-index subgroup
`Γ ≤ SL_n(O_F)`, scaling cellular ranks by `d` with block-diagonal boundary operators. -/
def shapiroCoinducedChain (d : ℕ) (C : CompactCornerChain) : CompactCornerChain where
  topDim := C.topDim
  cuspCells := d * C.cuspCells
  cellRank := fun k => d * C.cellRank k
  bdry := fun k =>
    { toFun := fun v p =>
        C.bdry k (fun j => v (finProdFinEquiv ((finProdFinEquiv.symm p).1, j)))
          (finProdFinEquiv.symm p).2
      map_add' := fun u v => funext fun p => by
        have hsum : (fun j => (u + v) (finProdFinEquiv ((finProdFinEquiv.symm p).1, j))) =
            (fun j => u (finProdFinEquiv ((finProdFinEquiv.symm p).1, j))) +
              (fun j => v (finProdFinEquiv ((finProdFinEquiv.symm p).1, j))) := rfl
        change C.bdry k (fun j => (u + v) (finProdFinEquiv ((finProdFinEquiv.symm p).1, j)))
          (finProdFinEquiv.symm p).2 = _
        rw [hsum, LinearMap.map_add]
        rfl
      map_smul' := fun r v => funext fun p => by
        have hsmul : (fun j => (r • v) (finProdFinEquiv ((finProdFinEquiv.symm p).1, j))) =
            r • (fun j => v (finProdFinEquiv ((finProdFinEquiv.symm p).1, j))) := rfl
        change C.bdry k (fun j => (r • v) (finProdFinEquiv ((finProdFinEquiv.symm p).1, j)))
          (finProdFinEquiv.symm p).2 = _
        rw [hsmul, LinearMap.map_smul]
        rfl }

/-- Finite-index Shapiro transfer from a finite-index subgroup `Γ ≤ SL_n(O_F)` to `SL_n(O_F)`:
`Γ.index` is positive, the coinduced cellular complex preserves `CellularBoundaryChain`, its
integral homology is finitely generated in every degree, and its Euler-Poincare characteristic
scales by `[SL_n(O_F) : Γ]`. -/
theorem shapiroCoinduced_finite_and_euler {F : Type*} [Field F] {n : ℕ}
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin n) (NumberField.RingOfIntegers F)))
    [Γ.FiniteIndex] {C : CompactCornerChain} (hC : CellularBoundaryChain C) (k : ℕ) :
    0 < Γ.index ∧ CellularBoundaryChain (shapiroCoinducedChain Γ.index C) ∧
      Module.Finite ℤ (Fin Γ.index → (cyclesSubmodule C k ⧸ boundariesSubmodule C k)) ∧
      (∑ j ∈ Finset.range (C.topDim + 1), (-1 : ℤ) ^ j * (Module.finrank ℤ
          (cyclesSubmodule (shapiroCoinducedChain Γ.index C) j ⧸
            boundariesSubmodule (shapiroCoinducedChain Γ.index C) j) : ℤ)) =
        (Γ.index : ℤ) * ∑ j ∈ Finset.range (C.topDim + 1), (-1 : ℤ) ^ j *
          (Module.finrank ℤ (cyclesSubmodule C j ⧸ boundariesSubmodule C j) : ℤ) := by
  have hd : 0 < Γ.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero
  have hcoind : CellularBoundaryChain (shapiroCoinducedChain Γ.index C) := by
    rcases hC with ⟨⟨hc_lo, hc_hi⟩, hvan, hne, hnil⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact Nat.mul_le_mul_left Γ.index hc_hi
    · intro j hj
      simp [shapiroCoinducedChain, hvan j hj]
    · intro hzero
      apply hne
      apply LinearMap.ext
      intro w
      funext i
      have hval := LinearMap.congr_fun hzero (fun p =>
        if (finProdFinEquiv.symm p).1 = ⟨0, hd⟩ then w (finProdFinEquiv.symm p).2 else 0)
      have hp := congrFun hval (finProdFinEquiv (⟨0, hd⟩, i))
      change C.bdry 0 (fun j =>
        if (finProdFinEquiv.symm (finProdFinEquiv ((finProdFinEquiv.symm
            (finProdFinEquiv (⟨0, hd⟩, i))).1, j))).1 = ⟨0, hd⟩ then
          w (finProdFinEquiv.symm (finProdFinEquiv ((finProdFinEquiv.symm
            (finProdFinEquiv (⟨0, hd⟩, i))).1, j))).2 else 0)
        (finProdFinEquiv.symm (finProdFinEquiv (⟨0, hd⟩, i))).2 = 0 at hp
      simpa using hp
    · intro j
      apply LinearMap.ext
      intro v
      funext p
      let c := (finProdFinEquiv.symm p).1
      change C.bdry j (fun b => C.bdry (j + 1)
        (fun l => v (finProdFinEquiv ((finProdFinEquiv.symm
          (finProdFinEquiv (c, b))).1, l)))
        (finProdFinEquiv.symm (finProdFinEquiv (c, b))).2)
        (finProdFinEquiv.symm p).2 = 0
      have hinner : (fun b => C.bdry (j + 1)
          (fun l => v (finProdFinEquiv ((finProdFinEquiv.symm
            (finProdFinEquiv (c, b))).1, l)))
          (finProdFinEquiv.symm (finProdFinEquiv (c, b))).2) =
          C.bdry (j + 1) (fun l => v (finProdFinEquiv (c, l))) := by
        funext b
        simp
      rw [hinner]
      exact congrFun (LinearMap.congr_fun (hnil j)
        (fun l => v (finProdFinEquiv (c, l)))) (finProdFinEquiv.symm p).2
  refine ⟨hd, hcoind, inferInstance, ?_⟩
  have htop : C.topDim = (shapiroCoinducedChain Γ.index C).topDim := rfl
  rw [htop, ← eulerPoincare_alternating_rank hcoind, ← htop,
    ← eulerPoincare_alternating_rank hC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [shapiroCoinducedChain, Nat.cast_mul]
  ring

/-!
## Multi-Rank Closed Ground Realizations and Sharpness Counterexamples
-/

/-- Closed `2`-step parabolic flag in `SL_4(Q)` with non-uniform staircase composition `(1, 2, 1)`
and coordinate-prefix subspaces of dimensions `1` and `3`. -/
def ratStairFlagFour : ParabolicFlag ℚ 4 2 where
  subspace := ![coordPrefixSubspace ℚ 4 1, coordPrefixSubspace ℚ 4 3]
  stepDim := ![1, 2, 1]
  semisimpleLeviRank := 1

/-- Closed `2`-step parabolic flag in `SL_5(Q)` with staircase composition `(1, 2, 2)` and
coordinate-prefix subspaces of dimensions `1` and `3`. -/
def ratStairFlagFive : ParabolicFlag ℚ 5 2 where
  subspace := ![coordPrefixSubspace ℚ 5 1, coordPrefixSubspace ℚ 5 3]
  stepDim := ![1, 2, 2]
  semisimpleLeviRank := 2

/-- Closed `3`-step parabolic flag in `SL_5(Q)` with staircase composition `(1, 2, 1, 1)` refining
`ratStairFlagFive` via coordinate-prefix subspaces of dimensions `1`, `3`, and `4`. -/
def ratRefinedFlagFive : ParabolicFlag ℚ 5 3 where
  subspace :=
    ![coordPrefixSubspace ℚ 5 1, coordPrefixSubspace ℚ 5 3, coordPrefixSubspace ℚ 5 4]
  stepDim := ![1, 2, 1, 1]
  semisimpleLeviRank := 1

private theorem properParabolicFlag_of_coordPrefix {n k : ℕ}
    (r : Fin k → ℕ) (P : ParabolicFlag ℚ n k)
    (hsub : P.subspace = fun i => coordPrefixSubspace ℚ n (r i))
    (hlevi : P.semisimpleLeviRank = ∑ a : Fin (k + 1), (P.stepDim a - 1))
    (hsum : ∑ a : Fin (k + 1), P.stepDim a = n)
    (hpos : ∀ a : Fin (k + 1), 1 ≤ P.stepDim a)
    (hrmono : ∀ i j : Fin k, i ≤ j → r i ≤ r j)
    (hrle : ∀ i : Fin k, r i ≤ n)
    (hrcum : ∀ i : Fin k,
      r i = ∑ j : Fin (k + 1), if j.1 ≤ i.1 then P.stepDim j else 0) :
    ProperParabolicFlag P := by
  refine ⟨hlevi, hsum, hpos, ?_, ?_⟩
  · intro i j hij
    rw [hsub]
    exact (finrank_coordPrefixSubspace (F := ℚ) (hrmono i j hij) (hrle j)).2
  · intro i
    rw [hsub, (finrank_coordPrefixSubspace (F := ℚ) le_rfl (hrle i)).1, hrcum i]

/-- Verification of properness across `ratStairFlagFour`, `ratStairFlagFive`, and
`ratRefinedFlagFive`, together with `RefinesFlag ratRefinedFlagFive ratStairFlagFive`
in `SL_5(Q)`. -/
theorem proper_ratFlags_and_refinement :
    ProperParabolicFlag ratStairFlagFour ∧
      ProperParabolicFlag ratStairFlagFive ∧
      ProperParabolicFlag ratRefinedFlagFive ∧
      RefinesFlag ratRefinedFlagFive ratStairFlagFive := by
  have hFourSub : ratStairFlagFour.subspace = fun i => coordPrefixSubspace ℚ 4 (![1, 3] i) := by
    funext i
    fin_cases i
    · rfl
    · rfl
  have hFiveSub : ratStairFlagFive.subspace = fun i => coordPrefixSubspace ℚ 5 (![1, 3] i) := by
    funext i
    fin_cases i
    · rfl
    · rfl
  have hRefSub : ratRefinedFlagFive.subspace =
      fun i => coordPrefixSubspace ℚ 5 (![1, 3, 4] i) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  have hfour := properParabolicFlag_of_coordPrefix ![1, 3] ratStairFlagFour hFourSub
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfive := properParabolicFlag_of_coordPrefix ![1, 3] ratStairFlagFive hFiveSub
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have href5 := properParabolicFlag_of_coordPrefix ![1, 3, 4] ratRefinedFlagFive hRefSub
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have href_rel : RefinesFlag ratRefinedFlagFive ratStairFlagFive := by
    intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  exact ⟨hfour, hfive, href5, href_rel⟩

private theorem mulVecLin_diagonal_injective {k : ℕ} (w : Fin k → ℚ)
    (hw : ∀ i : Fin k, w i ≠ 0) :
    Function.Injective (Matrix.mulVecLin (Matrix.diagonal w)) := by
  intro u v huv
  funext i
  have hi : (Matrix.diagonal w *ᵥ u) i = (Matrix.diagonal w *ᵥ v) i := congrFun huv i
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at hi
  exact mul_left_cancel₀ (hw i) hi

private theorem mulVecLin_transvection_bijective {q : ℕ} {i j : Fin q}
    (hij : i ≠ j) (c : ℚ) :
    Function.Bijective (Matrix.mulVecLin (Matrix.transvection i j c)) := by
  have hMN : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
    rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
  have hNM : Matrix.transvection i j (-c) * Matrix.transvection i j c = 1 := by
    rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel, Matrix.transvection_zero]
  refine ⟨?_, ?_⟩
  · intro u v huv
    have hmul : Matrix.transvection i j (-c) *ᵥ (Matrix.transvection i j c *ᵥ u) =
        Matrix.transvection i j (-c) *ᵥ (Matrix.transvection i j c *ᵥ v) :=
      congrArg (fun x => Matrix.transvection i j (-c) *ᵥ x) huv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec,
      Matrix.one_mulVec] at hmul
    exact hmul
  · intro y
    refine ⟨Matrix.transvection i j (-c) *ᵥ y, ?_⟩
    change Matrix.transvection i j c *ᵥ (Matrix.transvection i j (-c) *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]

/-- Closed Borel corner chart for `SL_3(Q)` (`r₁ = 1, r₂ = 0, n = 3`, ambient dimension `5`,
corner codimension `2`, corner face dimension `3`). -/
def slThreeRatCornerChart : CornerRetractChart 2 3 where
  ambientDim := 5
  rootScale := Matrix.mulVecLin (Matrix.diagonal ![2, 3])
  fiberShear := Matrix.mulVecLin (Matrix.transvection (0 : Fin 3) 1 1)

/-- Closed Borel corner chart for `SL_4(Q)` (`r₁ = 1, r₂ = 0, n = 4`, ambient dimension `9`,
corner codimension `3`, corner face dimension `6`). -/
def slFourRatCornerChart : CornerRetractChart 3 6 where
  ambientDim := 9
  rootScale := Matrix.mulVecLin (Matrix.diagonal ![2, 3, 5])
  fiberShear := Matrix.mulVecLin (Matrix.transvection (0 : Fin 6) 1 2)

/-- Closed Borel corner chart for `SL_3` over an imaginary quadratic field (`r₁ = 0, r₂ = 1,
n = 3`, ambient dimension `8`, corner codimension `2`, corner face dimension `6`). -/
def imagQuadSlThreeChart : CornerRetractChart 2 6 where
  ambientDim := 8
  rootScale := Matrix.mulVecLin (Matrix.diagonal ![3, 4])
  fiberShear := Matrix.mulVecLin (Matrix.transvection (1 : Fin 6) 2 3)

/-- Cumulative staircase rank on `ratStairFlagFour` and admissibility of the closed Borel
corner charts at `(1, 0, 3)`, `(1, 0, 4)`, and `(0, 1, 3)`. -/
theorem admissible_ground_cornerCharts :
    HasStepCumulativeRank ratStairFlagFour ∧
      AdmissibleCornerChart slThreeRatCornerChart ∧
      AdmissibleCornerChart slFourRatCornerChart ∧
      AdmissibleCornerChart imagQuadSlThreeChart := by
  dsimp [AdmissibleCornerChart, slThreeRatCornerChart, slFourRatCornerChart, imagQuadSlThreeChart]
  exact ⟨proper_ratFlags_and_refinement.1.2.2.2,
    ⟨rfl, mulVecLin_diagonal_injective (![2, 3] : Fin 2 → ℚ) (by decide),
      mulVecLin_transvection_bijective (by decide) 1⟩,
    ⟨rfl, mulVecLin_diagonal_injective (![2, 3, 5] : Fin 3 → ℚ) (by decide),
      mulVecLin_transvection_bijective (by decide) 2⟩,
    ⟨rfl, mulVecLin_diagonal_injective (![3, 4] : Fin 2 → ℚ) (by decide),
      mulVecLin_transvection_bijective (by decide) 3⟩⟩

/-- Closed triangulated-square Borel-Serre cellular complex for `(F = Q, n = 2, m = 3)` of
dimension `topDim = 2 = symDomainDim 1 0 2` with `4` vertices, `5` edges (`4` boundary cusp cells),
and `2` triangles. -/
def modularSquareChain : CompactCornerChain where
  topDim := 2
  cuspCells := 4
  cellRank := fun k => if k = 0 then 4 else if k = 1 then 5 else if k = 2 then 2 else 0
  bdry := fun k => match k with
    | 0 => Matrix.mulVecLin (Matrix.of ![![-1, 0, 0, 1, -1], ![1, -1, 0, 0, 0],
        ![0, 1, -1, 0, 1], ![0, 0, 1, -1, 0]])
    | 1 => Matrix.mulVecLin (Matrix.of ![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![-1, 1]])
    | _ + 2 => 0

/-- Closed 3-dimensional Bianchi cellular chain complex (`r₁ = 0, r₂ = 1, n = 2`,
`topDim = 3 = symDomainDim 0 1 2`) with non-zero differentials in degrees `1, 2, 3`. -/
def bianchiPrismChain : CompactCornerChain where
  topDim := 3
  cuspCells := 2
  cellRank := fun k => if k = 0 then 3 else if k = 1 then 3 else if k = 2 then 3
    else if k = 3 then 2 else 0
  bdry := fun k => match k with
    | 0 => Matrix.mulVecLin (Matrix.of ![![1, -1, 0], ![0, 1, -1], ![-1, 0, 1]])
    | 1 => Matrix.mulVecLin (Matrix.of ![![1, -1, 0], ![1, -1, 0], ![1, -1, 0]])
    | 2 => Matrix.mulVecLin (Matrix.of ![![1, 1], ![1, 1], ![2, -1]])
    | _ + 3 => 0

/-- Closed 4-dimensional Hilbert-Blumenthal cellular chain complex (`r₁ = 2, r₂ = 0, n = 2`,
`topDim = 4 = symDomainDim 2 0 2`) with cell counts `(3, 3, 3, 2, 2)`. -/
def hilbertQuadChain : CompactCornerChain where
  topDim := 4
  cuspCells := 3
  cellRank := fun k => if k = 0 then 3 else if k = 1 then 3 else if k = 2 then 3
    else if k = 3 then 2 else if k = 4 then 2 else 0
  bdry := fun k => match k with
    | 0 => Matrix.mulVecLin (Matrix.of ![![1, -1, 0], ![0, 1, -1], ![-1, 0, 1]])
    | 1 => Matrix.mulVecLin (Matrix.of ![![1, -1, 0], ![1, -1, 0], ![1, -1, 0]])
    | 2 => Matrix.mulVecLin (Matrix.of ![![1, 1], ![1, 1], ![2, -1]])
    | _ + 3 => 0

private theorem mulVecLin_comp_eq_zero {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) (hAB : A * B = 0) :
    (Matrix.mulVecLin A).comp (Matrix.mulVecLin B) = 0 := by
  rw [← Matrix.mulVecLin_mul, hAB, Matrix.mulVecLin_zero]

/-- Verification of `CellularBoundaryChain` across the modular square `(Q, n = 2, m = 3)`, Bianchi
prism `(0, 1, n = 2)`, and Hilbert-Blumenthal `(2, 0, n = 2)` complexes, together with finite index
of `Γ(5) ≤ SL_3(Z)`. -/
theorem cellularBoundary_ground_chains :
    CellularBoundaryChain modularSquareChain ∧
      CellularBoundaryChain bianchiPrismChain ∧
      CellularBoundaryChain hilbertQuadChain ∧
      (principalCongruenceSubgroup 3 5).FiniteIndex := by
  have hsq_ne : Matrix.mulVecLin (Matrix.of ![![(-1 : ℤ), 0, 0, 1, -1], ![1, -1, 0, 0, 0],
      ![0, 1, -1, 0, 1], ![0, 0, 1, -1, 0]]) ≠ 0 := fun hz => by
    have hpt := congrFun (LinearMap.congr_fun hz ![1, 0, 0, 0, 0]) 1
    exact absurd hpt (by decide)
  have hcyc_ne : Matrix.mulVecLin
      (Matrix.of ![![(1 : ℤ), -1, 0], ![0, 1, -1], ![-1, 0, 1]]) ≠ 0 := fun hz => by
    have hpt := congrFun (LinearMap.congr_fun hz ![1, 0, 0]) 0
    exact absurd hpt (by decide)
  have hmod : CellularBoundaryChain modularSquareChain := by
    dsimp [CellularBoundaryChain, modularSquareChain]
    refine ⟨⟨by decide, by decide⟩, fun k hk => ?_, hsq_ne, fun k => ?_⟩
    · rcases k with _ | _ | _ | k
      · omega
      · omega
      · omega
      · rfl
    · match k with
      | 0 => exact mulVecLin_comp_eq_zero _ _ (by decide)
      | 1 => exact LinearMap.comp_zero _
      | _ + 2 => rfl
  have hbianchi : CellularBoundaryChain bianchiPrismChain := by
    dsimp [CellularBoundaryChain, bianchiPrismChain]
    refine ⟨⟨by decide, by decide⟩, fun k hk => ?_, hcyc_ne, fun k => ?_⟩
    · by_cases h4 : 4 ≤ k
      · rcases Nat.exists_eq_add_of_le h4 with ⟨m, rfl⟩
        rw [Nat.add_comm]
        rfl
      · omega
    · match k with
      | 0 => exact mulVecLin_comp_eq_zero _ _ (by decide)
      | 1 => exact mulVecLin_comp_eq_zero _ _ (by decide)
      | 2 => exact LinearMap.comp_zero _
      | _ + 3 => rfl
  have hhilb : CellularBoundaryChain hilbertQuadChain := by
    dsimp [CellularBoundaryChain, hilbertQuadChain]
    refine ⟨⟨by decide, by decide⟩, fun k hk => ?_, hcyc_ne, fun k => ?_⟩
    · by_cases h5 : 5 ≤ k
      · rcases Nat.exists_eq_add_of_le h5 with ⟨m, rfl⟩
        rw [Nat.add_comm]
        rfl
      · omega
    · match k with
      | 0 => exact mulVecLin_comp_eq_zero _ _ (by decide)
      | 1 => exact mulVecLin_comp_eq_zero _ _ (by decide)
      | 2 => exact LinearMap.comp_zero _
      | _ + 3 => rfl
  exact ⟨hmod, hbianchi, hhilb, (principalCongruence_finiteIndex 3 5).1⟩

/-- Sharpness of Minkowski level `3 ≤ m`: at level `m = 2`, the central involution `-I_2` lies in
`principalCongruenceSubgroup 2 2 ≤ SL_2(Z)` and has finite order `2`. -/
theorem level_two_torsion_sharpness :
    negIdentitySL2 ∈ principalCongruenceSubgroup 2 2 ∧
      negIdentitySL2 ^ 2 = 1 ∧ negIdentitySL2 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [principalCongruenceSubgroup, MonoidHom.mem_ker]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change Int.castRingHom (ZMod 2) ((-(1 : Matrix (Fin 2) (Fin 2) ℤ)) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.neg_apply, Matrix.one_apply_eq, map_neg, map_one]
      decide
    · simp [Matrix.one_apply_ne hij]
  · apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    simp [negIdentitySL2]
  · intro heq
    have hentry := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ => M.1 0 0) heq
    simp [negIdentitySL2] at hentry

/-- Uncompactified symmetric domain cusp-escape deficit: whenever `1 ≤ r₁ + 2 * r₂` and `2 ≤ n`,
the rational split-torus boundary codimension satisfies `1 ≤ n - 1` and
`n - 1 ≤ symDomainDim r₁ r₂ n`. -/
theorem uncompactified_cusp_deficit_pos {r₁ r₂ n : ℕ}
    (hsig : 1 ≤ r₁ + 2 * r₂) (hn : 2 ≤ n) :
    1 ≤ n - 1 ∧ n - 1 ≤ symDomainDim r₁ r₂ n :=
  ⟨by omega, splitRank_le_symDomainDim hsig hn⟩

/-- Degenerate rank-`1` sharpness: `symDomainDim r₁ r₂ 1 = 0` for all place signatures, and no
proper parabolic flag (`1 ≤ k`) exists in `SL_1(Q)`. -/
theorem rank_one_no_proper_parabolic :
    (∀ r₁ r₂ : ℕ, symDomainDim r₁ r₂ 1 = 0) ∧
      ¬ ∃ (k : ℕ) (P : ParabolicFlag ℚ 1 k), 1 ≤ k ∧ ProperParabolicFlag P := by
  refine ⟨symDomainDim_rank_one, ?_⟩
  rintro ⟨k, P, hk, hP⟩
  have hbounds := (properParabolicFlag_codim_bounds hk hP).1
  omega

end Algebra.ArithmeticGroups.ParabolicCornerComplex
