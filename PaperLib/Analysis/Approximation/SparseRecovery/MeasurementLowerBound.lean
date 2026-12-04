module

public import PaperLib.Statistics.HighDimensional.SparseRegression

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lower Bound on Measurements for the Finite-Dimensional Null Space Property

Finite-dimensional $\ell_1$ null space property (`PaperLib.Matrix.HasFiniteNullSpaceProperty`), the
classical measurement lower bound $m \ge c \, s \log(e n / s)$ of Foucart and Rauhut
(`PaperLib.Matrix.foucart_rauhut_nullspace_lower_bound`, Theorem 10.11, proved under standard Lean
axioms via finite-set packing and a Lebesgue volume argument on the image of the $\ell_1$ unit
ball), and base-case and sharpness results
(`PaperLib.Matrix.card_le_of_hasFiniteNullSpaceProperty`,
`PaperLib.Matrix.not_nullSpaceLowerBound_at_rho_one`,
`PaperLib.Matrix.not_nullSpaceLowerBound_uniform_in_rho`).

## Main definitions

* `PaperLib.Matrix.HasFiniteNullSpaceProperty`: finite-dimensional $\ell_1$ null space property of
  order `s` with constant `ρ` for a matrix `A : Matrix m n ℝ`.

## Main results

* `PaperLib.Matrix.hasFiniteNullSpaceProperty_def`,
  `PaperLib.Matrix.hasFiniteNullSpaceProperty_iff`,
  `PaperLib.Matrix.HasFiniteNullSpaceProperty.mono`: unfolding, complement-norm characterization,
  and sparsity-order monotonicity for `PaperLib.Matrix.HasFiniteNullSpaceProperty`.
* `PaperLib.Matrix.foucart_rauhut_nullspace_lower_bound`: Foucart–Rauhut Theorem 10.11 proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): for every upper bound
  `ρ₀ < 1`, there exists `c > 0` depending only on `ρ₀` such that any `m × n` real matrix
  satisfying `HasFiniteNullSpaceProperty s ρ` with `0 ≤ ρ ≤ ρ₀` and `1 ≤ s ≤ |n|` obeys
  `c * (s * Real.log (Real.exp 1 * |n| / s)) ≤ |m|`.
* `PaperLib.Matrix.card_le_of_hasFiniteNullSpaceProperty`: base case showing that when `|n| ≤ s`,
  the null space property implies injectivity of `A.mulVec` and hence `|n| ≤ |m|`.
* `PaperLib.Matrix.not_nullSpaceLowerBound_at_rho_one`: sharpness at `ρ = 1` using single-row
  all-ones matrices.
* `PaperLib.Matrix.not_nullSpaceLowerBound_uniform_in_rho`: sharpness of the `ρ ≤ ρ₀ < 1`
  uniformity hypothesis using `2 × n` trigonometric matrices
  `A_0j = cos(πj/n), A_1j = sin(πj/n)` satisfying NSP of order `1` with `ρ = cos(π/n) < 1`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser / Springer (2013), `doi:10.1007/978-0-8176-4948-7`.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018),
  `doi:10.1017/9781108231596`.
* A. Cohen, W. Dahmen, and R. DeVore, *Compressed sensing and best $k$-term approximation*,
  Journal of the American Mathematical Society **22** (2008), no. 1, 211–231,
  `doi:10.1090/s0894-0347-08-00610-3`.
* D. L. Donoho, *Compressed sensing*, IEEE Transactions on Information Theory **52** (2006),
  no. 4, 1289–1306, `doi:10.1109/tit.2006.871582`.
* R. A. DeVore, *Deterministic constructions of compressed sensing matrices*, Journal of Complexity
  **23** (2007), no. 4–6, 918–925, `doi:10.1016/j.jco.2007.04.002`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open MeasureTheory
open scoped ENNReal Pointwise

section Definitions

/-- A real matrix `A : Matrix m n ℝ` satisfies the finite-dimensional $\ell_1$ null space
property of order `s` with constant `ρ` if for every `v ∈ ker A` and every subset `S` of
cardinality at most `s`, `‖v_S‖₁ ≤ ρ ‖v_{Sᶜ}‖₁`. -/
@[expose] def HasFiniteNullSpaceProperty {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (s : ℕ) (ρ : ℝ) : Prop :=
  ∀ v : n → ℝ, A *ᵥ v = 0 → ∀ S : Finset n, S.card ≤ s →
    vecL1NormOn S v ≤ ρ * vecL1NormOn Sᶜ v

/-- Definitional unfolding of `PaperLib.Matrix.HasFiniteNullSpaceProperty`. -/
lemma hasFiniteNullSpaceProperty_def {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (s : ℕ) (ρ : ℝ) :
    HasFiniteNullSpaceProperty A s ρ =
      ∀ v : n → ℝ, A *ᵥ v = 0 → ∀ S : Finset n, S.card ≤ s →
        vecL1NormOn S v ≤ ρ * vecL1NormOn Sᶜ v :=
  rfl

/-- Characterization of `PaperLib.Matrix.HasFiniteNullSpaceProperty` in terms of
`Matrix.vecL1NormCompl`. -/
lemma hasFiniteNullSpaceProperty_iff {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {ρ : ℝ} :
    HasFiniteNullSpaceProperty A s ρ ↔
      ∀ v : n → ℝ, A *ᵥ v = 0 → ∀ S : Finset n, S.card ≤ s →
        vecL1NormOn S v ≤ ρ * vecL1NormCompl S v := by
  simp only [HasFiniteNullSpaceProperty, vecL1NormCompl_eq_vecL1NormOn_compl]

/-- Monotonicity of `PaperLib.Matrix.HasFiniteNullSpaceProperty` in the sparsity order `s`. -/
theorem HasFiniteNullSpaceProperty.mono {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {s₁ s₂ : ℕ} {ρ : ℝ} (hs : s₁ ≤ s₂)
    (hA : HasFiniteNullSpaceProperty A s₂ ρ) :
    HasFiniteNullSpaceProperty A s₁ ρ :=
  fun v hv S hS ↦ hA v hv S (hS.trans hs)

end Definitions

section CombinatorialPacking

private lemma pow_le_pow_mul_choose {N k : ℕ} (hkN : k ≤ N) :
    N ^ k ≤ k ^ k * N.choose k := by
  have hk_fact : 0 < Nat.factorial k := Nat.factorial_pos k
  have hprod : ∏ i ∈ Finset.range k, (N * (k - i)) ≤
      ∏ i ∈ Finset.range k, (k * (N - i)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    zify [hik.le, hik.le.trans hkN]
    nlinarith
  have hlhs : ∏ i ∈ Finset.range k, (N * (k - i)) = N ^ k * Nat.factorial k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hrhs : ∏ i ∈ Finset.range k, (k * (N - i)) =
      (k ^ k * N.choose k) * Nat.factorial k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hlhs, hrhs] at hprod
  exact Nat.le_of_mul_le_mul_right hprod hk_fact

private lemma choose_mul_choose_eq {N s k : ℕ} (hks : k ≤ s) (hsN : s ≤ N) :
    N.choose s * s.choose k = N.choose k * (N - k).choose (s - k) := by
  have hkN : k ≤ N := hks.trans hsN
  have hsk : s - k ≤ N - k := Nat.sub_le_sub_right hsN k
  have hden : 0 < Nat.factorial k * Nat.factorial (s - k) * Nat.factorial (N - s) := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hden
  have hlhs : (N.choose s * s.choose k) *
      (Nat.factorial k * Nat.factorial (s - k) * Nat.factorial (N - s)) = Nat.factorial N := by
    calc (N.choose s * s.choose k) *
          (Nat.factorial k * Nat.factorial (s - k) * Nat.factorial (N - s))
      _ = N.choose s * (s.choose k * Nat.factorial k * Nat.factorial (s - k)) *
            Nat.factorial (N - s) := by ring
      _ = N.choose s * Nat.factorial s * Nat.factorial (N - s) := by
            rw [Nat.choose_mul_factorial_mul_factorial hks]
      _ = Nat.factorial N := Nat.choose_mul_factorial_mul_factorial hsN
  have hsub : (N - k) - (s - k) = N - s := by omega
  have hrhs : (N.choose k * (N - k).choose (s - k)) *
      (Nat.factorial k * Nat.factorial (s - k) * Nat.factorial (N - s)) = Nat.factorial N := by
    calc (N.choose k * (N - k).choose (s - k)) *
          (Nat.factorial k * Nat.factorial (s - k) * Nat.factorial (N - s))
      _ = N.choose k * Nat.factorial k *
            ((N - k).choose (s - k) * Nat.factorial (s - k) *
              Nat.factorial ((N - k) - (s - k))) := by
          rw [hsub]; ring
      _ = N.choose k * Nat.factorial k * Nat.factorial (N - k) := by
          rw [Nat.choose_mul_factorial_mul_factorial hsk]
      _ = Nat.factorial N := Nat.choose_mul_factorial_mul_factorial hkN
  exact hlhs.trans hrhs.symm

private lemma exists_s_subset_packing {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    let k := s / 2 + 1
    ∃ F : Finset (Finset (Fin N)),
      (∀ S ∈ F, S.card = s) ∧
      (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → (S₁ ∩ S₂).card ≤ s / 2) ∧
      N.choose k ≤ F.card * (s.choose k) ^ 2 := by
  classical
  intro k
  have hks : k ≤ s := by dsimp [k]; omega
  let U : Finset (Fin N) := Finset.univ
  let Ps : Finset (Finset (Fin N)) := U.powersetCard s
  let GoodFamily : Finset (Finset (Finset (Fin N))) :=
    Ps.powerset.filter fun F ↦ ∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → (S₁ ∩ S₂).card ≤ s / 2
  have hemp_mem : (∅ : Finset (Finset (Fin N))) ∈ GoodFamily := by
    simp [GoodFamily]
  obtain ⟨F, hF_mem, hF_max⟩ := GoodFamily.exists_max_image Finset.card ⟨∅, hemp_mem⟩
  rcases Finset.mem_filter.mp hF_mem with ⟨hF_sub, hF_inter⟩
  have hF_card : ∀ S ∈ F, S.card = s := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hF_sub hS)).2
  have hcov : ∀ T ∈ Ps, ∃ S ∈ F, k ≤ (S ∩ T).card := by
    intro T hT
    by_contra hnone
    push Not at hnone
    have hT_not : T ∉ F := fun hTF ↦ by
      have hcard_T := (Finset.mem_powersetCard.mp hT).2
      have := hnone T hTF
      rw [Finset.inter_self, hcard_T] at this
      omega
    let F' := insert T F
    have hF'_mem : F' ∈ GoodFamily := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · exact Finset.insert_subset hT (Finset.mem_powerset.mp hF_sub)
      · intro S₁ h₁ S₂ h₂ hne
        rcases Finset.mem_insert.mp h₁ with rfl | h₁F <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂F
        · exact absurd rfl hne
        · have := hnone S₂ h₂F
          rw [Finset.inter_comm]
          dsimp [k] at this
          omega
        · have := hnone S₁ h₁F
          dsimp [k] at this
          omega
        · exact hF_inter S₁ h₁F S₂ h₂F hne
    have hle := hF_max F' hF'_mem
    rw [Finset.card_insert_of_notMem hT_not] at hle
    omega
  let coverSet (A : Finset (Fin N)) : Finset (Finset (Fin N)) :=
    ((U \ A).powersetCard (s - k)).image fun B ↦ A ∪ B
  have hPs_sub : Ps ⊆ F.biUnion fun S ↦ (S.powersetCard k).biUnion coverSet := by
    intro T hT
    obtain ⟨S, hSF, hST⟩ := hcov T hT
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hST
    refine Finset.mem_biUnion.mpr ⟨S, hSF, Finset.mem_biUnion.mpr ⟨A, ?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨hA_sub.trans Finset.inter_subset_left, hA_card⟩
    · refine Finset.mem_image.mpr ⟨T \ A, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.sdiff_subset_sdiff (Finset.subset_univ T) Finset.Subset.rfl
      · have hAT : A ⊆ T := hA_sub.trans Finset.inter_subset_right
        rw [Finset.card_sdiff_of_subset hAT, (Finset.mem_powersetCard.mp hT).2, hA_card]
      · exact Finset.union_sdiff_of_subset (hA_sub.trans Finset.inter_subset_right)
  have hcover_card : ∀ A : Finset (Fin N), A.card = k →
      (coverSet A).card ≤ (N - k).choose (s - k) := by
    intro A hA
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hA]
  have hcount : N.choose s ≤ F.card * (s.choose k * (N - k).choose (s - k)) := by
    have h1 : Ps.card ≤ ∑ S ∈ F, ((S.powersetCard k).biUnion coverSet).card :=
      (Finset.card_le_card hPs_sub).trans Finset.card_biUnion_le
    have h2 : ∀ S ∈ F, ((S.powersetCard k).biUnion coverSet).card ≤
        s.choose k * (N - k).choose (s - k) := by
      intro S hS
      refine Finset.card_biUnion_le.trans ?_
      have hterm : ∀ A ∈ S.powersetCard k, (coverSet A).card ≤ (N - k).choose (s - k) :=
        fun A hA ↦ hcover_card A (Finset.mem_powersetCard.mp hA).2
      calc ∑ A ∈ S.powersetCard k, (coverSet A).card
        _ ≤ ∑ _A ∈ S.powersetCard k, (N - k).choose (s - k) := Finset.sum_le_sum hterm
        _ = (S.powersetCard k).card * (N - k).choose (s - k) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = s.choose k * (N - k).choose (s - k) := by
            rw [Finset.card_powersetCard, hF_card S hS]
    have hPs_card : Ps.card = N.choose s := by
      simp [Ps, U, Finset.card_powersetCard]
    rw [hPs_card] at h1
    calc N.choose s
      _ ≤ ∑ _S ∈ F, (s.choose k * (N - k).choose (s - k)) := h1.trans (Finset.sum_le_sum h2)
      _ = F.card * (s.choose k * (N - k).choose (s - k)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hcomm := choose_mul_choose_eq hks hsN
  have hmul := Nat.mul_le_mul_right (s.choose k) hcount
  rw [hcomm] at hmul
  have hden_pos : 0 < (N - k).choose (s - k) :=
    Nat.choose_pos (Nat.sub_le_sub_right hsN k)
  have hfinal : N.choose k * (N - k).choose (s - k) ≤
      (F.card * (s.choose k) ^ 2) * (N - k).choose (s - k) := by
    calc N.choose k * (N - k).choose (s - k)
      _ ≤ F.card * (s.choose k * (N - k).choose (s - k)) * s.choose k := hmul
      _ = (F.card * (s.choose k) ^ 2) * (N - k).choose (s - k) := by ring
  exact ⟨F, hF_card, hF_inter, Nat.le_of_mul_le_mul_right hfinal hden_pos⟩

private lemma card_packing_ge_real {N s : ℕ} (hs1 : 1 ≤ s) (h32 : 32 * s ≤ N)
    {F : Finset (Finset (Fin N))}
    (hN : N.choose (s / 2 + 1) ≤ F.card * (s.choose (s / 2 + 1)) ^ 2) :
    ((N : ℝ) / (16 * (s : ℝ))) ^ (s / 2 + 1) ≤ (F.card : ℝ) := by
  let k := s / 2 + 1
  have hks : k ≤ s := by dsimp [k]; omega
  have hsN : s ≤ N := by omega
  have hkN : k ≤ N := hks.trans hsN
  have hs2k : s ≤ 2 * k := by dsimp [k]; omega
  have hNk : N ^ k ≤ s ^ k * N.choose k :=
    (pow_le_pow_mul_choose hkN).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hks k))
  have hsk : s.choose k ≤ 4 ^ k := by
    calc s.choose k ≤ 2 ^ s := Nat.choose_le_two_pow s k
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hs2k
      _ = (2 ^ 2) ^ k := by rw [pow_mul]
      _ = 4 ^ k := by norm_num
  have hsk2 : (s.choose k) ^ 2 ≤ 16 ^ k := by
    calc (s.choose k) ^ 2 ≤ (4 ^ k) ^ 2 := Nat.pow_le_pow_left hsk 2
      _ = (4 ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 16 ^ k := by norm_num
  have hnat : N ^ k ≤ F.card * (16 * s) ^ k := by
    calc N ^ k
      _ ≤ s ^ k * N.choose k := hNk
      _ ≤ s ^ k * (F.card * (s.choose k) ^ 2) := Nat.mul_le_mul_left _ hN
      _ ≤ s ^ k * (F.card * 16 ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsk2)
      _ = F.card * (16 * s) ^ k := by rw [mul_pow]; ring
  have hreal : (N : ℝ) ^ k ≤ (F.card : ℝ) * (16 * (s : ℝ)) ^ k := by exact_mod_cast hnat
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos (by positivity) k)).mpr hreal

end CombinatorialPacking

section VolumeBound

private lemma hasFiniteNullSpaceProperty_reindex {m n M N : Type*}
    [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N]
    (em : m ≃ M) (en : n ≃ N) {A : Matrix m n ℝ} {s : ℕ} {ρ : ℝ}
    (hA : HasFiniteNullSpaceProperty A s ρ) :
    HasFiniteNullSpaceProperty (Matrix.of fun i j ↦ A (em.symm i) (en.symm j)) s ρ := by
  intro w hw S hS
  let v : n → ℝ := fun j ↦ w (en j)
  have hv_ker : A *ᵥ v = 0 := by
    ext i
    have hi := congr_fun hw (em i)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, em.symm_apply_apply] at hi
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have heq : ∑ j : n, A i j * v j = ∑ k : N, A i (en.symm k) * w k :=
      Fintype.sum_equiv en (fun j ↦ A i j * v j) (fun k ↦ A i (en.symm k) * w k) fun j ↦ by
        simp [v]
    exact heq.trans hi
  have hS_map : (S.map en.symm.toEmbedding).card ≤ s := by simpa using hS
  have h1 := hA v hv_ker (S.map en.symm.toEmbedding) hS_map
  have hOn : vecL1NormOn (S.map en.symm.toEmbedding) v = vecL1NormOn S w := by
    simp [vecL1NormOn_def, v]
  have hCompl : vecL1NormOn (S.map en.symm.toEmbedding)ᶜ v = vecL1NormOn Sᶜ w := by
    rw [← vecL1NormCompl_eq_vecL1NormOn_compl, ← vecL1NormCompl_eq_vecL1NormOn_compl,
      vecL1NormCompl_def, vecL1NormCompl_def, hOn]
    congr 1
    rw [vecL1Norm_def, vecL1Norm_def]
    exact Fintype.sum_equiv en (fun j ↦ |v j|) (fun k ↦ |w k|) fun j ↦ by simp [v]
  rwa [hOn, hCompl] at h1

private lemma disjoint_translate_ell1Ball {M N r : ℕ} {B : Matrix (Fin M) (Fin N) ℝ}
    (T : (Fin N → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hker : ∀ v, T v = 0 → B *ᵥ v = 0)
    {s : ℕ} (hs1 : 1 ≤ s) {ρ ρ₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ₀ : ρ ≤ ρ₀) (hρ₀1 : ρ₀ < 1)
    (hNSP : HasFiniteNullSpaceProperty B s ρ)
    {S₁ S₂ : Finset (Fin N)} (hS₁ : S₁.card = s) (hS₂ : S₂.card = s)
    (hinter : (S₁ ∩ S₂).card ≤ s / 2) :
    let B₁ : Set (Fin N → ℝ) := {x | ∑ j : Fin N, |x j| ≤ 1}
    let K : Set (Fin r → ℝ) := T '' B₁
    let a : ℝ := (1 - ρ₀) / 8
    let xSet : Finset (Fin N) → (Fin N → ℝ) := fun S j ↦ if j ∈ S then 1 / (s : ℝ) else 0
    let U : Finset (Fin N) → Set (Fin r → ℝ) := fun S ↦ (fun y ↦ T (xSet S) + y) '' (a • K)
    Disjoint (U S₁) (U S₂) := by
  intro B₁ K a xSet U
  rw [Set.disjoint_left]
  rintro y ⟨_, ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩, hy₁⟩ ⟨_, ⟨_, ⟨u₂, hu₂, rfl⟩, rfl⟩, hy₂⟩
  have hT_eq : T (xSet S₁) + a • T u₁ = T (xSet S₂) + a • T u₂ := hy₁.trans hy₂.symm
  let v : Fin N → ℝ := (xSet S₁ - xSet S₂) + a • (u₁ - u₂)
  have hTv : T v = 0 := by
    dsimp [v]
    rw [map_add, map_sub, map_smul, map_sub]
    have hsub : T (xSet S₁) - T (xSet S₂) + a • (T u₁ - T u₂) =
        (T (xSet S₁) + a • T u₁) - (T (xSet S₂) + a • T u₂) := by
      ext i; simp; ring
    rw [hsub, hT_eq, sub_self]
  have hBv : B *ᵥ v = 0 := hker v hTv
  have hnsp_v := hNSP v hBv S₁ hS₁.le
  rw [← vecL1NormCompl_eq_vecL1NormOn_compl] at hnsp_v
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hdiff_on : vecL1NormOn S₁ (xSet S₁ - xSet S₂) = ((S₁ \ S₂).card : ℝ) / (s : ℝ) := by
    rw [vecL1NormOn_def]
    have hsplit : ∑ j ∈ S₁, |(xSet S₁ - xSet S₂) j| =
        (∑ j ∈ S₁ \ S₂, |(xSet S₁ - xSet S₂) j|) + ∑ j ∈ S₁ ∩ S₂, |(xSet S₁ - xSet S₂) j| := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S₁ S₂), Finset.sdiff_union_inter]
    have h1 : ∑ j ∈ S₁ \ S₂, |(xSet S₁ - xSet S₂) j| = ((S₁ \ S₂).card : ℝ) / (s : ℝ) := by
      have hterm : ∀ j ∈ S₁ \ S₂, |(xSet S₁ - xSet S₂) j| = 1 / (s : ℝ) := fun j hj ↦ by
        rcases Finset.mem_sdiff.mp hj with ⟨hj₁, hj₂⟩
        simp [xSet, hj₁, hj₂]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have h2 : ∑ j ∈ S₁ ∩ S₂, |(xSet S₁ - xSet S₂) j| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rcases Finset.mem_inter.mp hj with ⟨hj₁, hj₂⟩
        simp [xSet, hj₁, hj₂]
    linarith
  have hdiff_compl :
      vecL1NormCompl S₁ (xSet S₁ - xSet S₂) = ((S₂ \ S₁).card : ℝ) / (s : ℝ) := by
    rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn_def]
    have hterm :
        ∀ j ∈ S₁ᶜ, |(xSet S₁ - xSet S₂) j| = if j ∈ S₂ \ S₁ then 1 / (s : ℝ) else 0 := by
      intro j hj
      have hj₁ : j ∉ S₁ := Finset.mem_compl.mp hj
      by_cases hj₂ : j ∈ S₂
      · simp [xSet, hj₁, hj₂]
      · simp [xSet, hj₁, hj₂]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
      show S₁ᶜ ∩ (S₂ \ S₁) = S₂ \ S₁ by ext j; simp]
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hcard_eq : (S₁ \ S₂).card = (S₂ \ S₁).card := by
    have h1 := Finset.card_sdiff_add_card_inter S₁ S₂
    have h2 := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm S₂ S₁] at h2
    omega
  have hdiff_ge : (1 / 2 : ℝ) ≤ ((S₁ \ S₂).card : ℝ) / (s : ℝ) := by
    have hcard_ge : s ≤ 2 * (S₁ \ S₂).card := by
      have h1 := Finset.card_sdiff_add_card_inter S₁ S₂
      omega
    have hreal : (s : ℝ) ≤ 2 * ((S₁ \ S₂).card : ℝ) := by exact_mod_cast hcard_ge
    exact (le_div_iff₀ hs_pos).mpr (by linarith)
  let w : Fin N → ℝ := a • (u₁ - u₂)
  have hw_l1 : vecL1Norm w ≤ 2 * a := by
    have hu1_norm : vecL1Norm u₁ ≤ 1 := hu₁
    have hu2_norm : vecL1Norm u₂ ≤ 1 := hu₂
    calc vecL1Norm w
      _ = |a| * vecL1Norm (u₁ - u₂) := vecL1Norm_smul a (u₁ - u₂)
      _ = a * vecL1Norm (u₁ + (-u₂)) := by rw [abs_of_pos ha_pos, sub_eq_add_neg]
      _ ≤ a * (vecL1Norm u₁ + vecL1Norm (-u₂)) :=
          mul_le_mul_of_nonneg_left (vecL1Norm_add_le _ _) ha_pos.le
      _ = a * (vecL1Norm u₁ + vecL1Norm u₂) := by rw [vecL1Norm_neg]
      _ ≤ a * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hu1_norm hu2_norm) ha_pos.le
      _ = 2 * a := by ring
  have hS₁_lb : ((S₁ \ S₂).card : ℝ) / (s : ℝ) - vecL1NormOn S₁ w ≤ vecL1NormOn S₁ v := by
    have hsub := vecL1NormOn_sub_le S₁ (xSet S₁ - xSet S₂) (-w)
    have heq : (xSet S₁ - xSet S₂) - (-w) = v := by funext j; simp [v, w]
    rw [heq, vecL1NormOn_neg, hdiff_on] at hsub
    exact hsub
  have hcompl_ub : vecL1NormCompl S₁ v ≤
      ((S₁ \ S₂).card : ℝ) / (s : ℝ) + vecL1NormCompl S₁ w := by
    rw [hcard_eq, ← hdiff_compl]
    have hsub := vecL1NormOn_sub_le S₁ᶜ v (xSet S₁ - xSet S₂)
    have heq : v - (xSet S₁ - xSet S₂) = w := by funext j; simp [v, w]
    rw [heq] at hsub
    rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormCompl_eq_vecL1NormOn_compl,
      vecL1NormCompl_eq_vecL1NormOn_compl]
    linarith
  have hρ_le_one : ρ ≤ 1 := hρ₀.trans hρ₀1.le
  have h1mρ : (1 - ρ₀) * (((S₁ \ S₂).card : ℝ) / (s : ℝ)) ≤
      (1 - ρ) * (((S₁ \ S₂).card : ℝ) / (s : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Nat.cast_nonneg _) hs_pos.le)
  have hlow_half : (1 - ρ₀) / 2 ≤ (1 - ρ₀) * (((S₁ \ S₂).card : ℝ) / (s : ℝ)) := by
    nlinarith
  have hcomb : (1 - ρ) * (((S₁ \ S₂).card : ℝ) / (s : ℝ)) ≤
      vecL1NormOn S₁ w + ρ * vecL1NormCompl S₁ w := by
    have := mul_le_mul_of_nonneg_left hcompl_ub hρ0
    linarith
  have hw_split : vecL1NormOn S₁ w + ρ * vecL1NormCompl S₁ w ≤ vecL1Norm w := by
    have h1 := vecL1NormOn_add_vecL1NormCompl S₁ w
    have h2 : ρ * vecL1NormCompl S₁ w ≤ 1 * vecL1NormCompl S₁ w :=
      mul_le_mul_of_nonneg_right hρ_le_one (vecL1NormCompl_nonneg S₁ w)
    linarith
  have hfin : (1 - ρ₀) / 2 ≤ 2 * a :=
    hlow_half.trans (h1mρ.trans (hcomb.trans (hw_split.trans hw_l1)))
  dsimp [a] at hfin
  linarith

private lemma nullspace_volume_upper_bound {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ)
    {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) {ρ ρ₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ₀ : ρ ≤ ρ₀) (hρ₀1 : ρ₀ < 1)
    (hNSP : HasFiniteNullSpaceProperty B s ρ)
    {F : Finset (Finset (Fin N))} (hF_card : ∀ S ∈ F, S.card = s)
    (hF_inter : ∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → (S₁ ∩ S₂).card ≤ s / 2) :
    let a : ℝ := (1 - ρ₀) / 8
    1 ≤ M ∧ (F.card : ℝ) ≤ ((1 + a) / a) ^ M := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hn0 : 0 < N := lt_of_lt_of_le hs1 hsN
  let L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ) := B.mulVecLin
  let Rng := LinearMap.range L
  let r : ℕ := Module.finrank ℝ Rng
  have hr_le_M : r ≤ M := by
    have hle := Submodule.finrank_le Rng
    rwa [Module.finrank_fin_fun ℝ] at hle
  have hker_not_top : B.mulVecLin ≠ 0 := by
    intro h0
    have hBv : B *ᵥ (Pi.single ⟨0, hn0⟩ (1 : ℝ)) = 0 := by
      rw [← Matrix.mulVecLin_apply, h0, LinearMap.zero_apply]
    have h1 := hNSP _ hBv {⟨0, hn0⟩} (by simpa using hs1)
    have hOn : vecL1NormOn ({⟨0, hn0⟩} : Finset (Fin N)) (Pi.single ⟨0, hn0⟩ (1 : ℝ)) = 1 := by
      simp [vecL1NormOn_def]
    have hCompl : vecL1NormOn ({⟨0, hn0⟩} : Finset (Fin N))ᶜ
        (Pi.single ⟨0, hn0⟩ (1 : ℝ)) = 0 := by
      rw [← vecL1NormCompl_eq_vecL1NormOn_compl]
      refine vecL1NormCompl_eq_zero_of_support_subset fun j hj ↦ ?_
      have hne : j ≠ ⟨0, hn0⟩ := by simpa using hj
      simp [Pi.single_eq_of_ne hne]
    rw [hOn, hCompl, mul_zero] at h1
    linarith
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hbot : Rng = ⊥ := Submodule.finrank_eq_zero.mp hr0
    apply hker_not_top
    apply LinearMap.ext
    intro x
    have hx : L x ∈ Rng := LinearMap.mem_range_self L x
    rw [hbot, Submodule.mem_bot] at hx
    exact hx
  have hM1 : 1 ≤ M := hr_pos.trans hr_le_M
  let eRng : (Fin r → ℝ) ≃ₗ[ℝ] Rng :=
    LinearEquiv.ofFinrankEq (Fin r → ℝ) Rng (by simp [r])
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin r → ℝ) := eRng.symm.toLinearMap.comp L.rangeRestrict
  have hT_surj : Function.Surjective T := eRng.symm.surjective.comp L.surjective_rangeRestrict
  have hT_ker : ∀ v, T v = 0 → B *ᵥ v = 0 := fun v hv ↦ by
    have h1 : L.rangeRestrict v = 0 := eRng.symm.injective (by simpa [T] using hv)
    have h2 : L v = 0 := congrArg Subtype.val h1
    simpa [L, Matrix.mulVecLin_apply] using h2
  let B₁ : Set (Fin N → ℝ) := {x | ∑ j : Fin N, |x j| ≤ 1}
  let K : Set (Fin r → ℝ) := T '' B₁
  have hB₁_closed : IsClosed B₁ :=
    isClosed_le (continuous_finsetSum _ fun j _ ↦ continuous_abs.comp (continuous_apply j))
      continuous_const
  have hB₁_sub : B₁ ⊆ Metric.closedBall (0 : Fin N → ℝ) 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ j)).trans hx
  have hB₁_compact : IsCompact B₁ :=
    (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset hB₁_closed hB₁_sub
  have hT_cont : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have hK_compact : IsCompact K := hB₁_compact.image hT_cont
  have hK_lt_top : volume K < ⊤ := hK_compact.measure_lt_top
  have hK_pos : 0 < volume K := by
    let u : Fin r → (Fin N → ℝ) := fun i ↦ Classical.choose (hT_surj (Pi.single i 1))
    have hu_eq : ∀ i : Fin r, T (u i) = Pi.single i 1 := fun i ↦
      Classical.choose_spec (hT_surj (Pi.single i 1))
    let C : ℝ := 1 + ∑ i : Fin r, ∑ j : Fin N, |u i j|
    have hC_pos : 0 < C := by positivity
    have hball_sub : Metric.ball (0 : Fin r → ℝ) (1 / C) ⊆ K := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      let x : Fin N → ℝ := ∑ i : Fin r, y i • u i
      have hx_mem : x ∈ B₁ := by
        dsimp [B₁]
        calc ∑ j : Fin N, |x j|
          _ = ∑ j : Fin N, |∑ i : Fin r, y i * u i j| := by
              simp [x, Finset.sum_apply, smul_eq_mul]
          _ ≤ ∑ j : Fin N, ∑ i : Fin r, |y i * u i j| :=
              Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin N, ∑ i : Fin r, (1 / C) * |u i j| := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have hyi : |y i| ≤ 1 / C := (norm_le_pi_norm y i).trans hy.le
              exact mul_le_mul_of_nonneg_right hyi (abs_nonneg _)
          _ = (1 / C) * ∑ i : Fin r, ∑ j : Fin N, |u i j| := by
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
          _ ≤ (1 / C) * C := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 1 := one_div_mul_cancel hC_pos.ne'
      have hTx : T x = y := by
        simp only [x, map_sum, map_smul, hu_eq]
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      exact ⟨x, hx_mem, hTx⟩
    exact (Metric.measure_ball_pos volume (0 : Fin r → ℝ) (one_div_pos.mpr hC_pos)).trans_le
      (measure_mono hball_sub)
  let a : ℝ := (1 - ρ₀) / 8
  have ha_pos : 0 < a := by dsimp [a]; linarith
  let xSet (S : Finset (Fin N)) : Fin N → ℝ := fun j ↦ if j ∈ S then 1 / (s : ℝ) else 0
  let U (S : Finset (Fin N)) : Set (Fin r → ℝ) := (fun y ↦ T (xSet S) + y) '' (a • K)
  have hU_meas : ∀ S : Finset (Fin N), MeasurableSet (U S) := fun S ↦ by
    have hpre : U S = (fun y ↦ (-T (xSet S)) + y) ⁻¹' (a • K) := by
      ext y
      simp only [U, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, neg_add_cancel_left],
        fun hy ↦ ⟨(-T (xSet S)) + y, hy, by simp⟩⟩
    rw [hpre]
    have haK_closed : IsClosed (a • K) := (hK_compact.smul a).isClosed
    exact haK_closed.measurableSet.preimage (continuous_const.add continuous_id).measurable
  have hU_vol : ∀ S : Finset (Fin N), volume (U S) = ENNReal.ofReal (a ^ r) * volume K := fun S ↦ by
    have hpre : U S = (fun y ↦ (-T (xSet S)) + y) ⁻¹' (a • K) := by
      ext y
      simp only [U, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, neg_add_cancel_left],
        fun hy ↦ ⟨(-T (xSet S)) + y, hy, by simp⟩⟩
    rw [hpre, MeasureTheory.measure_preimage_add volume (-T (xSet S)) (a • K),
      MeasureTheory.Measure.addHaar_smul_of_nonneg volume ha_pos.le K,
      Module.finrank_fin_fun ℝ]
  have hU_sub : (⋃ S ∈ F, U S) ⊆ (1 + a) • K := by
    refine Set.iUnion₂_subset fun S hS y hy ↦ ?_
    rcases hy with ⟨z, ⟨w, hwK, rfl⟩, rfl⟩
    rcases hwK with ⟨u, huB₁, rfl⟩
    have hxS_B₁ : xSet S ∈ B₁ := by
      dsimp [B₁, xSet]
      have hterm : ∀ j : Fin N, |if j ∈ S then 1 / (s : ℝ) else 0| =
          if j ∈ S then 1 / (s : ℝ) else 0 := fun j ↦ by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, hF_card S hS, mul_one_div_cancel hs_pos.ne']
    let c := 1 + a
    have hc_pos : 0 < c := by positivity
    let z' : Fin N → ℝ := c⁻¹ • (xSet S + a • u)
    have hz'_B₁ : z' ∈ B₁ := by
      dsimp [B₁, z']
      calc ∑ j : Fin N, |c⁻¹ * (xSet S j + a * u j)|
        _ = c⁻¹ * ∑ j : Fin N, |xSet S j + a * u j| := by
            simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos), ← Finset.mul_sum]
        _ ≤ c⁻¹ * ∑ j : Fin N, (|xSet S j| + a * |u j|) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr hc_pos.le)
            simpa [abs_mul, abs_of_pos ha_pos] using abs_add_le (xSet S j) (a * u j)
        _ = c⁻¹ * ((∑ j : Fin N, |xSet S j|) + a * ∑ j : Fin N, |u j|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ c⁻¹ * (1 + a * 1) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hxS_B₁ ?_) (inv_nonneg.mpr hc_pos.le)
            exact mul_le_mul_of_nonneg_left huB₁ ha_pos.le
        _ = 1 := by rw [mul_one]; dsimp only [c]; exact inv_mul_cancel₀ hc_pos.ne'
    refine ⟨T z', ⟨z', hz'_B₁, rfl⟩, ?_⟩
    dsimp only [z']
    rw [map_smul, map_add, map_smul, smul_smul]
    dsimp only [c]
    rw [mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hU_disj : Set.PairwiseDisjoint (↑F) U := fun S₁ h₁ S₂ h₂ hne ↦
    disjoint_translate_ell1Ball T hT_ker hs1 hρ0 hρ₀ hρ₀1 hNSP (hF_card S₁ h₁) (hF_card S₂ h₂)
      (hF_inter S₁ h₁ S₂ h₂ hne)
  have hvol_chain : (F.card : ℝ≥0∞) * ENNReal.ofReal (a ^ r) * volume K ≤
      ENNReal.ofReal ((1 + a) ^ r) * volume K := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal (a ^ r) * volume K
      _ = ∑ _S ∈ F, (ENNReal.ofReal (a ^ r) * volume K) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ S ∈ F, volume (U S) := Finset.sum_congr rfl fun S _ ↦ (hU_vol S).symm
      _ = volume (⋃ S ∈ F, U S) :=
          (MeasureTheory.measure_biUnion_finset hU_disj fun S _ ↦ hU_meas S).symm
      _ ≤ volume ((1 + a) • K) := measure_mono hU_sub
      _ = ENNReal.ofReal ((1 + a) ^ r) * volume K := by
          rw [MeasureTheory.Measure.addHaar_smul_of_nonneg volume (by positivity) K,
            Module.finrank_fin_fun ℝ]
  have hvol_le : (F.card : ℝ≥0∞) * ENNReal.ofReal (a ^ r) ≤ ENNReal.ofReal ((1 + a) ^ r) :=
    (ENNReal.mul_le_mul_iff_left hK_pos.ne' hK_lt_top.ne).mp hvol_chain
  have hvol_real : (F.card : ℝ) * a ^ r ≤ (1 + a) ^ r := by
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hr
  have hdiv_le : (F.card : ℝ) ≤ ((1 + a) / a) ^ r := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos ha_pos r)).mpr hvol_real
  have hratio_ge : (1 : ℝ) ≤ (1 + a) / a := (one_le_div ha_pos).mpr (by linarith)
  exact ⟨hM1, hdiv_le.trans (pow_le_pow_right₀ hratio_ge hr_le_M)⟩

private lemma finNSP_lower_bound_of_32 {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ)
    {s : ℕ} (hs1 : 1 ≤ s) (h32 : 32 * s ≤ N) {ρ ρ₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ₀ : ρ ≤ ρ₀)
    (hρ₀1 : ρ₀ < 1) (hNSP : HasFiniteNullSpaceProperty B s ρ) :
    let a : ℝ := (1 - ρ₀) / 8
    1 ≤ M ∧
      (1 / (16 * Real.log ((1 + a) / a))) *
          ((s : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ))) ≤ (M : ℝ) := by
  intro a
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hsN : s ≤ N := by omega
  obtain ⟨F, hF_card, hF_inter, hF_pack⟩ := exists_s_subset_packing hs1 hsN
  have hpack_real := card_packing_ge_real hs1 h32 hF_pack
  obtain ⟨hM1, hvol_real⟩ := nullspace_volume_upper_bound B hs1 hsN hρ0 hρ₀ hρ₀1 hNSP
    hF_card hF_inter
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hs1.trans hsN)
  let u : ℝ := (N : ℝ) / (s : ℝ)
  have hu32 : 32 ≤ u := (le_div_iff₀ hs_pos).mpr (by exact_mod_cast h32)
  have hu16_ge2 : 2 ≤ u / 16 := by linarith
  have hexp_lt3 : Real.exp 1 < 8 := Real.exp_one_lt_d9.trans (by norm_num)
  have hu_pow8 : Real.exp 1 * u ≤ (u / 16) ^ 8 := by
    have h7 : (128 : ℝ) ≤ (u / 16) ^ 7 := by
      calc (128 : ℝ) = 2 ^ 7 := by norm_num
        _ ≤ (u / 16) ^ 7 := pow_le_pow_left₀ (by norm_num) hu16_ge2 7
    have h8 : 8 * u ≤ (u / 16) ^ 7 * (u / 16) := by
      have hu0 : 0 ≤ u := by linarith
      calc 8 * u = 128 * (u / 16) := by ring
        _ ≤ (u / 16) ^ 7 * (u / 16) := mul_le_mul_of_nonneg_right h7 (by linarith)
    have hpow : (u / 16) ^ 7 * (u / 16) = (u / 16) ^ 8 := by ring
    have heu : Real.exp 1 * u ≤ 8 * u := mul_le_mul_of_nonneg_right hexp_lt3.le (by linarith)
    linarith [h8, hpow]
  have harg_eq : Real.exp 1 * (N : ℝ) / (s : ℝ) = Real.exp 1 * u := by
    dsimp [u]; ring
  have hpow_s : (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s ≤ (u / 16) ^ (8 * s) := by
    rw [harg_eq, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hu_pow8 s
  have h8s_le : 8 * s ≤ 16 * (s / 2 + 1) := by omega
  have hpow_k : (u / 16) ^ (8 * s) ≤ (u / 16) ^ (16 * (s / 2 + 1)) :=
    pow_le_pow_right₀ (by linarith) h8s_le
  have hF_bd : (u / 16) ^ (s / 2 + 1) ≤ (F.card : ℝ) := by
    simpa [u, show (N : ℝ) / (16 * (s : ℝ)) = ((N : ℝ) / (s : ℝ)) / 16 by ring] using hpack_real
  have hpow_16 : (u / 16) ^ (16 * (s / 2 + 1)) ≤ ((1 + a) / a) ^ (16 * M) := by
    rw [mul_comm 16 (s / 2 + 1), pow_mul, mul_comm 16 M, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hF_bd.trans hvol_real) 16
  have hchain : (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s ≤ ((1 + a) / a) ^ (16 * M) :=
    hpow_s.trans (hpow_k.trans hpow_16)
  have harg_pos : 0 < Real.exp 1 * (N : ℝ) / (s : ℝ) :=
    div_pos (mul_pos (Real.exp_pos 1) hN_pos) hs_pos
  have hpow_pos : 0 < (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s := pow_pos harg_pos s
  have hlog := Real.log_le_log hpow_pos hchain
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  have hratio_gt1 : 1 < (1 + a) / a := (one_lt_div ha_pos).mpr (by linarith)
  have hlog_a_pos : 0 < Real.log ((1 + a) / a) := Real.log_pos hratio_gt1
  refine ⟨hM1, ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

private lemma finNSP_lower_bound {M N : ℕ} (B : Matrix (Fin M) (Fin N) ℝ)
    {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N) {ρ ρ₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ₀ : ρ ≤ ρ₀)
    (hρ₀1 : ρ₀ < 1) (hNSP : HasFiniteNullSpaceProperty B s ρ) :
    let a : ℝ := (1 - ρ₀) / 8
    let c := min (1 / (1024 * Real.log ((1 + a) / a))) (1 / (64 * Real.log (32 * Real.exp 1)))
    c * ((s : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ))) ≤ (M : ℝ) := by
  intro a c
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hlog_a_pos : 0 < Real.log ((1 + a) / a) :=
    Real.log_pos ((one_lt_div ha_pos).mpr (by linarith))
  have hlog_32e_pos : 0 < Real.log (32 * Real.exp 1) := by
    refine Real.log_pos ?_
    nlinarith [Real.one_le_exp zero_le_one]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hs1.trans hsN)
  have hlog_en_nonneg : 0 ≤ Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ)) := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ (N : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr (by exact_mod_cast hsN)
    rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) h1
  have hterm_nonneg : 0 ≤ (s : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ)) :=
    mul_nonneg hs_pos.le hlog_en_nonneg
  by_cases h32 : 32 * s ≤ N
  · obtain ⟨_, hbound⟩ := finNSP_lower_bound_of_32 B hs1 h32 hρ0 hρ₀ hρ₀1 hNSP
    have hc_le : c ≤ 1 / (16 * Real.log ((1 + a) / a)) := by
      refine (min_le_left _ _).trans ?_
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hc_le hterm_nonneg).trans hbound
  · have hlt32 : N < 32 * s := Nat.lt_of_not_ge h32
    by_cases hs64 : s < 64
    · obtain ⟨hM1, _⟩ := nullspace_volume_upper_bound B hs1 hsN hρ0 hρ₀ hρ₀1 hNSP
        (F := ∅) (by simp) (by simp)
      have harg_le : Real.exp 1 * (N : ℝ) / (s : ℝ) ≤ 32 * Real.exp 1 := by
        have hlt_real : (N : ℝ) < 32 * (s : ℝ) := by exact_mod_cast hlt32
        rw [div_le_iff₀ hs_pos]
        nlinarith [Real.exp_pos 1]
      have hlog_le : Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ)) ≤ Real.log (32 * Real.exp 1) :=
        Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) hN_pos) hs_pos) harg_le
      have hs_le64 : (s : ℝ) ≤ 64 := by exact_mod_cast hs64.le
      have hc_le : c ≤ 1 / (64 * Real.log (32 * Real.exp 1)) := min_le_right _ _
      calc c * ((s : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ)))
        _ ≤ (1 / (64 * Real.log (32 * Real.exp 1))) * (64 * Real.log (32 * Real.exp 1)) :=
            mul_le_mul hc_le (mul_le_mul hs_le64 hlog_le hlog_en_nonneg (by norm_num))
              hterm_nonneg (by positivity)
        _ = 1 := one_div_mul_cancel (by positivity)
        _ ≤ (M : ℝ) := by exact_mod_cast hM1
    · have hs64_ge : 64 ≤ s := Nat.le_of_not_lt hs64
      let s' : ℕ := s / 32
      have hs'1 : 1 ≤ s' := by dsimp [s']; omega
      have hs'_le_s : s' ≤ s := Nat.div_le_self s 32
      have hs_le_64s' : s ≤ 64 * s' := by dsimp [s']; omega
      have h32s' : 32 * s' ≤ N := (Nat.mul_div_le s 32).trans hsN
      obtain ⟨_, hbound⟩ := finNSP_lower_bound_of_32 B hs'1 h32s' hρ0 hρ₀ hρ₀1
        (hNSP.mono hs'_le_s)
      have hs'_pos : (0 : ℝ) < (s' : ℝ) := Nat.cast_pos.mpr hs'1
      have hlog_le : Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ)) ≤
          Real.log (Real.exp 1 * (N : ℝ) / (s' : ℝ)) := by
        refine Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) hN_pos) hs_pos) ?_
        exact div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos 1).le hN_pos.le) hs'_pos
          (by exact_mod_cast hs'_le_s)
      have hs_real : (s : ℝ) ≤ 64 * (s' : ℝ) := by exact_mod_cast hs_le_64s'
      have hc_le : c ≤ 1 / (1024 * Real.log ((1 + a) / a)) := min_le_left _ _
      calc c * ((s : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (s : ℝ)))
        _ ≤ (1 / (1024 * Real.log ((1 + a) / a))) *
              ((64 * (s' : ℝ)) * Real.log (Real.exp 1 * (N : ℝ) / (s' : ℝ))) :=
            mul_le_mul hc_le (mul_le_mul hs_real hlog_le hlog_en_nonneg (by positivity))
              hterm_nonneg (by positivity)
        _ = (1 / (16 * Real.log ((1 + a) / a))) *
              ((s' : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / (s' : ℝ))) := by ring
        _ ≤ (M : ℝ) := hbound

end VolumeBound

section MainTheorems

/-- **Minimal Number of Measurements for the Null Space Property (Foucart–Rauhut,
Theorem 10.11)** under standard Lean axioms.

For every upper bound `ρ₀ < 1`, there exists `c > 0` depending only on `ρ₀` such that for any
finite index types `m : Type u`, `n : Type v`, sparsity `1 ≤ s ≤ |n|`, parameter `0 ≤ ρ ≤ ρ₀`, and
real matrix `A : Matrix m n ℝ` satisfying `PaperLib.Matrix.HasFiniteNullSpaceProperty s ρ`,
$$c \, s \log\!\left(\frac{e |n|}{s}\right) \le |m|.$$

Reference: S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*,
Applied and Numerical Harmonic Analysis, Birkhäuser / Springer, 2013, Theorem 10.11, p. 308. -/
theorem foucart_rauhut_nullspace_lower_bound.{u, v} {ρ₀ : ℝ} (hρ₀1 : ρ₀ < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n] [DecidableEq n]
        (A : Matrix m n ℝ) {s : ℕ} {ρ : ℝ},
        1 ≤ s → s ≤ Fintype.card n → 0 ≤ ρ → ρ ≤ ρ₀ →
        HasFiniteNullSpaceProperty A s ρ →
        c * ((s : ℝ) * Real.log (Real.exp 1 * (Fintype.card n : ℝ) / (s : ℝ))) ≤
          (Fintype.card m : ℝ) := by
  let a : ℝ := (1 - ρ₀) / 8
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hlog_a_pos : 0 < Real.log ((1 + a) / a) :=
    Real.log_pos ((one_lt_div ha_pos).mpr (by linarith))
  have hlog_32e_pos : 0 < Real.log (32 * Real.exp 1) :=
    Real.log_pos (by nlinarith [Real.one_le_exp zero_le_one])
  refine ⟨min (1 / (1024 * Real.log ((1 + a) / a))) (1 / (64 * Real.log (32 * Real.exp 1))),
    by positivity, ?_⟩
  intro m n _ _ _ A s ρ hs1 hsN hρ0 hρ₀ hnsp
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let B : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    Matrix.of fun i j ↦ A (em.symm i) (en.symm j)
  have hB : HasFiniteNullSpaceProperty B s ρ := hasFiniteNullSpaceProperty_reindex em en hnsp
  simpa using finNSP_lower_bound B hs1 hsN hρ0 hρ₀ hρ₀1 hB

/-- Base case under standard Lean axioms: when `|n| ≤ s`, any matrix `A : Matrix m n ℝ`
satisfying the $\ell_1$ null space property of order `s` with constant `ρ` has trivial kernel,
and hence `|n| ≤ |m|`. -/
theorem card_le_of_hasFiniteNullSpaceProperty {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {ρ : ℝ}
    (hns : Fintype.card n ≤ s)
    (hnsp : HasFiniteNullSpaceProperty A s ρ) :
    Fintype.card n ≤ Fintype.card m := by
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hcard : (Finset.univ : Finset n).card ≤ s := by simpa using hns
    have h1 := hnsp v hv Finset.univ hcard
    rw [Finset.compl_univ, vecL1NormOn_empty, mul_zero, vecL1NormOn_univ] at h1
    exact vecL1Norm_eq_zero_iff.mp (le_antisymm h1 (vecL1Norm_nonneg v))
  have hfr := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi] using hfr

/-- Sharpness witness under standard Lean axioms: when `ρ = 1` (violating `ρ < 1`), for every
`n ≥ 2` the single-row all-ones matrix `A : Matrix (Fin 1) (Fin n) ℝ` satisfies the $\ell_1$
null space property of order `1` with constant `ρ = 1`, refuting any `c * log(e n) ≤ m` lower
bound at `ρ = 1`. -/
theorem not_nullSpaceLowerBound_at_rho_one :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
        (A : Matrix m n ℝ) {s : ℕ} {ρ : ℝ},
        1 ≤ s → s ≤ Fintype.card n → 0 ≤ ρ → ρ ≤ 1 →
        HasFiniteNullSpaceProperty A s ρ →
        c * ((s : ℝ) * Real.log (Real.exp 1 * (Fintype.card n : ℝ) / (s : ℝ))) ≤
          (Fintype.card m : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (1 / c))
  let n := max N 2
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let A : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hnsp : HasFiniteNullSpaceProperty A 1 1 := by
    intro v hv S hS
    rw [one_mul]
    have hsum0 : ∑ j : Fin n, v j = 0 := by
      have h0 := congr_fun hv 0
      simpa [A, Matrix.mulVec, dotProduct] using h0
    rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨j₀, hj₀⟩
    have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ j₀)
    have hvj₀ : |v j₀| ≤ ∑ j ∈ Finset.univ.erase j₀, |v j| := by
      have heq : v j₀ = - ∑ j ∈ Finset.univ.erase j₀, v j := by linarith
      rw [heq, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hS_le : vecL1NormOn S v ≤ |v j₀| := by
      rw [vecL1NormOn_def]
      calc ∑ j ∈ S, |v j| ≤ ∑ j ∈ ({j₀} : Finset (Fin n)), |v j| :=
            Finset.sum_le_sum_of_subset_of_nonneg hj₀ fun _ _ _ ↦ abs_nonneg _
        _ = |v j₀| := Finset.sum_singleton (fun j ↦ |v j|) j₀
    have hcompl_eq : vecL1NormOn Sᶜ v =
        (∑ j : Fin n, |v j|) - vecL1NormOn S v := by
      rw [← vecL1NormCompl_eq_vecL1NormOn_compl]
      have h := vecL1NormOn_add_vecL1NormCompl S v
      rw [vecL1Norm_def] at h
      linarith
    have htot : ∑ j : Fin n, |v j| = |v j₀| + ∑ j ∈ Finset.univ.erase j₀, |v j| := by
      have h := Finset.add_sum_erase Finset.univ (fun j ↦ |v j|) (Finset.mem_univ j₀)
      linarith
    linarith
  have hres := hbound A (le_refl 1) (by simpa using hn1) zero_le_one (le_refl 1) hnsp
  simp only [Fintype.card_fin, Nat.cast_one, one_mul, div_one] at hres
  have hn_gt : Real.exp (1 / c) < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_max_left N 2))
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans hn_gt
  have hlog : 1 / c < Real.log (Real.exp 1 * (n : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (mul_pos (Real.exp_pos 1) hn_pos)]
    calc Real.exp (1 / c) < (n : ℝ) := hn_gt
      _ = 1 * (n : ℝ) := (one_mul _).symm
      _ ≤ Real.exp 1 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one) hn_pos.le
  have hmul : 1 < c * Real.log (Real.exp 1 * (n : ℝ)) := by
    have := mul_lt_mul_of_pos_left hlog hc
    rwa [mul_one_div_cancel hc.ne'] at this
  linarith

/-- Sharpness witness under standard Lean axioms showing why
`PaperLib.Matrix.foucart_rauhut_nullspace_lower_bound` requires an upper bound `ρ ≤ ρ₀ < 1` before
choosing `c`: with `m = 2`, for arbitrarily large `n` the `2 × n` matrix with columns
`(cos(πj/n), sin(πj/n))ᵀ` satisfies `PaperLib.Matrix.HasFiniteNullSpaceProperty 1 ρ` with
`ρ = cos(π/n) < 1`, refuting any lower bound `c * log(e n) ≤ m` with `c > 0` independent of
`ρ`. -/
theorem not_nullSpaceLowerBound_uniform_in_rho :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
        (A : Matrix m n ℝ) {s : ℕ} {ρ : ℝ},
        1 ≤ s → s ≤ Fintype.card n → 0 ≤ ρ → ρ < 1 →
        HasFiniteNullSpaceProperty A s ρ →
        c * ((s : ℝ) * Real.log (Real.exp 1 * (Fintype.card n : ℝ) / (s : ℝ))) ≤
          (Fintype.card m : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 / c))
  let n := max N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let A : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun i j ↦
    if i = 0 then Real.cos (Real.pi * (j : ℝ) / (n : ℝ))
    else Real.sin (Real.pi * (j : ℝ) / (n : ℝ))
  let ρ : ℝ := Real.cos (Real.pi / (n : ℝ))
  have hpin_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hpin_le_half : Real.pi / (n : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn2)
  have hρ_nonneg : 0 ≤ ρ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], hpin_le_half⟩
  have hρ_lt_one : ρ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hpin_pos.le, by linarith [Real.pi_pos]⟩ hpin_pos
  have hnsp : HasFiniteNullSpaceProperty A 1 ρ := by
    intro v hv S hS
    rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨j₀, hj₀⟩
    have h0 : ∑ j : Fin n, Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) * v j = 0 := by
      have hc0 := congr_fun hv 0
      simpa [A, Matrix.mulVec, dotProduct] using hc0
    have h1 : ∑ j : Fin n, Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) * v j = 0 := by
      have hs0 := congr_fun hv 1
      simpa [A, Matrix.mulVec, dotProduct] using hs0
    have hproj : ∑ j : Fin n, Real.cos (Real.pi * (j : ℝ) / (n : ℝ) -
        Real.pi * (j₀ : ℝ) / (n : ℝ)) * v j = 0 := by
      have hterm : ∀ j : Fin n,
          Real.cos (Real.pi * (j : ℝ) / (n : ℝ) - Real.pi * (j₀ : ℝ) / (n : ℝ)) * v j =
          Real.cos (Real.pi * (j₀ : ℝ) / (n : ℝ)) *
            (Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) * v j) +
          Real.sin (Real.pi * (j₀ : ℝ) / (n : ℝ)) *
            (Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) * v j) := fun j ↦ by
        rw [Real.cos_sub]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, h0, h1, mul_zero, mul_zero, add_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hproj
    have hj₀_term : Real.cos (Real.pi * (j₀ : ℝ) / (n : ℝ) -
        Real.pi * (j₀ : ℝ) / (n : ℝ)) * v j₀ = v j₀ := by
      rw [sub_self, Real.cos_zero, one_mul]
    rw [hj₀_term] at hproj
    have hvj₀ : |v j₀| ≤ ρ * ∑ j ∈ Finset.univ.erase j₀, |v j| := by
      have heq : v j₀ = -∑ j ∈ Finset.univ.erase j₀,
          Real.cos (Real.pi * (j : ℝ) / (n : ℝ) - Real.pi * (j₀ : ℝ) / (n : ℝ)) * v j := by
        linarith
      rw [heq, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hcos_abs : |Real.cos (Real.pi * ((j : ℝ) - (j₀ : ℝ)) / (n : ℝ))| ≤ ρ := by
        have hstep : ∀ a b : Fin n, a.1 < b.1 →
            |Real.cos (Real.pi * ((b : ℝ) - (a : ℝ)) / (n : ℝ))| ≤ ρ := fun a b hab ↦ by
          have hd1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
            have : a.1 + 1 ≤ b.1 := hab
            have hreal : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast this
            linarith
          have hd_le : (b : ℝ) - (a : ℝ) ≤ (n : ℝ) - 1 := by
            have hb_le : b.1 + 1 ≤ n := b.2
            have ha_ge : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
            have hreal : (b : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hb_le
            linarith
          have hlow : Real.pi / (n : ℝ) ≤ Real.pi * ((b : ℝ) - (a : ℝ)) / (n : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hn_pos.le
            nlinarith [Real.pi_pos]
          have hhigh : Real.pi * ((b : ℝ) - (a : ℝ)) / (n : ℝ) ≤ Real.pi - Real.pi / (n : ℝ) := by
            have heq' : Real.pi - Real.pi / (n : ℝ) = Real.pi * ((n : ℝ) - 1) / (n : ℝ) := by
              field_simp [hn_pos.ne']
            rw [heq']
            refine div_le_div_of_nonneg_right ?_ hn_pos.le
            exact mul_le_mul_of_nonneg_left hd_le Real.pi_pos.le
          have hub := Real.strictAntiOn_cos.antitoneOn
            ⟨hpin_pos.le, by linarith [Real.pi_pos]⟩
            ⟨hpin_pos.le.trans hlow, hhigh.trans (by linarith [hpin_pos])⟩ hlow
          have hlb := Real.strictAntiOn_cos.antitoneOn
            ⟨hpin_pos.le.trans hlow, hhigh.trans (by linarith [hpin_pos])⟩
            ⟨by linarith [Real.pi_pos, hpin_le_half], by linarith [hpin_pos]⟩ hhigh
          rw [Real.cos_pi_sub] at hlb
          exact abs_le.mpr ⟨hlb, hub⟩
        rcases Nat.lt_trichotomy j.1 j₀.1 with hlt | heq' | hgt
        · rw [show Real.pi * ((j : ℝ) - (j₀ : ℝ)) / (n : ℝ) =
              -(Real.pi * ((j₀ : ℝ) - (j : ℝ)) / (n : ℝ)) by ring, Real.cos_neg]
          exact hstep j j₀ hlt
        · exact absurd (Fin.ext heq') hj_ne
        · exact hstep j₀ j hgt
      rwa [show Real.pi * (j : ℝ) / (n : ℝ) - Real.pi * (j₀ : ℝ) / (n : ℝ) =
          Real.pi * ((j : ℝ) - (j₀ : ℝ)) / (n : ℝ) by ring]
    have hS_le : vecL1NormOn S v ≤ |v j₀| := by
      rw [vecL1NormOn_def]
      calc ∑ j ∈ S, |v j| ≤ ∑ j ∈ ({j₀} : Finset (Fin n)), |v j| :=
            Finset.sum_le_sum_of_subset_of_nonneg hj₀ fun _ _ _ ↦ abs_nonneg _
        _ = |v j₀| := Finset.sum_singleton (fun j ↦ |v j|) j₀
    have hcompl_ge : ∑ j ∈ Finset.univ.erase j₀, |v j| ≤ vecL1NormOn Sᶜ v := by
      rw [← vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormCompl_def, vecL1Norm_def]
      have htot := Finset.add_sum_erase Finset.univ (fun j ↦ |v j|) (Finset.mem_univ j₀)
      linarith
    exact hS_le.trans (hvj₀.trans (mul_le_mul_of_nonneg_left hcompl_ge hρ_nonneg))
  have hres := hbound A (le_refl 1) (by simpa using hn1) hρ_nonneg hρ_lt_one hnsp
  simp only [Fintype.card_fin, Nat.cast_one, one_mul, div_one, Nat.cast_ofNat] at hres
  have hn_gt : Real.exp (2 / c) < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_max_left N 2))
  have hlog : 2 / c < Real.log (Real.exp 1 * (n : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (mul_pos (Real.exp_pos 1) hn_pos)]
    calc Real.exp (2 / c) < (n : ℝ) := hn_gt
      _ = 1 * (n : ℝ) := (one_mul _).symm
      _ ≤ Real.exp 1 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one) hn_pos.le
  have hmul : 2 < c * Real.log (Real.exp 1 * (n : ℝ)) := by
    have := mul_lt_mul_of_pos_left hlog hc
    rwa [mul_div_cancel₀ 2 hc.ne'] at this
  nlinarith

end MainTheorems

end PaperLib.Matrix
