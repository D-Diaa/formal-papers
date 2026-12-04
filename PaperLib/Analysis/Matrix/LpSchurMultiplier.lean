module

public import PaperLib.Analysis.Matrix.IdempotentSchurMultiplier
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Infinite-Dimensional $\ell^2$ Schur Multipliers and Countable Blocky Characterizations

For arbitrary (possibly infinite) index types `m` and `n` and `[RCLike 𝕜]` (`ℝ` or `ℂ`), every
bounded linear operator `T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2` determines a unique
matrix `Matrix.lpToMatrix T : Matrix m n 𝕜` with entries
`lpToMatrix T i j = (T (lpBasisVec 𝕜 n j)) i = ⟪lpBasisVec 𝕜 m i, T (lpBasisVec 𝕜 n j)⟫_𝕜`.

This unconditional module develops the classical operator-algebraic theory of Schur multipliers on
$\mathcal{B}(\ell^2)$ without `[Fintype]` or `[Finite]` restrictions:
1. **General and countable disjoint-rectangle characterizations of `Matrix.IsBlocky`**:
   arbitrary-index equivalence (`Matrix.isBlocky_iff_exists_disjoint_set_rectangles`),
   countable-row-index equivalence (`Matrix.isBlocky_countable_iff_exists_nat_disjoint_rectangles`),
   and the `ℕ × ℕ` countable rectangle partition
   (`Matrix.isBlocky_nat_iff_exists_disjoint_rectangles`).
2. **Operator-matrix correspondence and Closed Graph upgrade**:
   injectivity and entrywise norm bound of `Matrix.lpToMatrix`, the multiplier predicate
   `Matrix.IsLpSchurMultiplier`, Closed Graph automatic continuity
   (`Matrix.IsLpSchurMultiplier.toCLM`), and the extended `[0, ∞]` norm
   `Matrix.lpSchurMultiplierENorm` satisfying
   `M.IsLpSchurMultiplier ↔ M.lpSchurMultiplierENorm < ⊤` and
   `(A ⊙ B).lpSchurMultiplierENorm ≤ A.lpSchurMultiplierENorm * B.lpSchurMultiplierENorm`.
3. **Injective submatrix compression and finite-dimensional agreement**:
   monotonicity `(M.submatrix f g).lpSchurMultiplierENorm ≤ M.lpSchurMultiplierENorm` along
   arbitrary embeddings `f : m' ↪ m`, `g : n' ↪ n`, and isometric agreement
   `M.lpSchurMultiplierENorm = ENNReal.ofReal M.schurMultiplierNorm` when `[Fintype m] [Fintype n]`.
4. **Livshits's contractive theorem on $\mathcal{B}(\ell^2)$ and infinite non-multipliers**:
   for arbitrary index types `m, n`, a `{0, 1}`-valued matrix `A : Matrix m n 𝕜` satisfies
   `A.IsBlocky ↔ A.lpSchurMultiplierENorm ≤ 1` (`Matrix.isBlocky_iff_lpSchurMultiplierENorm_le_one`
   and `Matrix.livshits_contractive_lp`), while on `ℕ × ℕ` there exist `{0, 1}`-valued matrices
   that fail to be $\ell^2$ Schur multipliers
   (`Matrix.exists_infinite_boolean_not_isLpSchurMultiplier`).

## Main declarations

- **General and countable blocky rectangle partitions**:
  `Matrix.isBlocky_iff_exists_disjoint_set_rectangles`,
  `Matrix.isBlocky_countable_iff_exists_nat_disjoint_rectangles`,
  `Matrix.isBlocky_nat_iff_exists_disjoint_rectangles`.
- **Operator-matrix correspondence and extended Schur multiplier norm**:
  `Matrix.lpBasisVec`, `Matrix.lpToMatrix`, `Matrix.lpToMatrix_def`, `Matrix.lpToMatrix_apply`,
  `Matrix.inner_lpBasisVec_lpToMatrix`, `Matrix.norm_lpToMatrix_apply_le`,
  `Matrix.lpToMatrix_injective`, `Matrix.matrixLpOpENorm`, `Matrix.lpSchurMultiplierENorm`,
  `Matrix.IsLpSchurMultiplier`, `Matrix.IsLpSchurMultiplier.toCLM`,
  `Matrix.isLpSchurMultiplier_iff_lpSchurMultiplierENorm_lt_top`,
  `Matrix.lpSchurMultiplierENorm_hadamard_le`, `Matrix.IsLpSchurMultiplier.norm_toCLM_hadamard_le`.
- **Submatrix compression and finite-dimensional agreement**:
  `Matrix.lpSchurMultiplierENorm_submatrix_embedding_le`,
  `Matrix.lpSchurMultiplierENorm_submatrix_of_injective`,
  `Matrix.isLpSchurMultiplier_of_finite`,
  `Matrix.norm_toCLM_eq_schurMultiplierNorm`,
  `Matrix.lpSchurMultiplierENorm_eq_ofReal_schurMultiplierNorm`.
- **Livshits's $\ell^2$ contractive theorem and infinite non-multiplier witness**:
  `Matrix.exists_lpToMatrix_hadamard_of_isBlocky`, `Matrix.isLpSchurMultiplier_of_isBlocky`,
  `Matrix.lpSchurMultiplierENorm_of_isBlocky_le_one`,
  `Matrix.lpSchurMultiplierENorm_of_isBlocky_eq_one`,
  `Matrix.isBlocky_of_lpSchurMultiplierENorm_le_one`,
  `Matrix.isBlocky_iff_lpSchurMultiplierENorm_le_one`, `Matrix.livshits_contractive_lp`,
  `Matrix.exists_infinite_boolean_not_isLpSchurMultiplier`.
-/

@[expose] public section

open Filter
open scoped Function NNReal ENNReal InnerProductSpace Topology Kronecker Matrix.Norms.L2Operator

namespace Matrix

noncomputable section

/-! ### 1. General and Countable Disjoint-Rectangle Characterizations of `IsBlocky` -/

section InfiniteBlocky

universe u v w

private lemma exists_quotient_rectangles_of_isBlocky {m : Type u} {n : Type v} {R : Type w}
    [Zero R] [One R] {B : Matrix m n R} (hB : B.IsBlocky) :
    ∃ (ι : Type u) (g : { i : m // ∃ j : n, B i j = 1 } → ι) (S : ι → Set m) (T : ι → Set n),
      Function.Surjective g ∧
      Pairwise (Disjoint on S) ∧
      Pairwise (Disjoint on T) ∧
      ∀ i j, B i j = 1 ↔ ∃ a : ι, i ∈ S a ∧ j ∈ T a := by
  let X₁ : Type u := { i : m // ∃ j : n, B i j = 1 }
  let rel : X₁ → X₁ → Prop := fun x y ↦ ∃ j : n, B x.1 j = 1 ∧ B y.1 j = 1
  have hrel_equiv : Equivalence rel := by
    refine ⟨fun ⟨_, j, hij⟩ ↦ ⟨j, hij, hij⟩, fun {_ _} ⟨j, h₁, h₂⟩ ↦ ⟨j, h₂, h₁⟩, ?_⟩
    rintro x y z ⟨j₁, hxj₁, hyj₁⟩ ⟨j₂, hyj₂, hzj₂⟩
    exact ⟨j₂, hB.corner hyj₁ hyj₂ hxj₁, hzj₂⟩
  let s : Setoid X₁ := ⟨rel, hrel_equiv⟩
  let ι : Type u := Quotient s
  let S : ι → Set m := fun a ↦ { i : m | ∃ hi : ∃ j : n, B i j = 1, Quotient.mk s ⟨i, hi⟩ = a }
  let T : ι → Set n := fun a ↦ { j : n | ∃ x : X₁, Quotient.mk s x = a ∧ B x.1 j = 1 }
  refine ⟨ι, Quotient.mk s, S, T, Quotient.mk_surjective, ?_, ?_, ?_⟩
  · intro a₁ a₂ hne
    refine Set.disjoint_left.mpr fun i ⟨_, ha₁⟩ ⟨_, ha₂⟩ ↦ hne (ha₁.symm.trans ha₂)
  · intro a₁ a₂ hne
    refine Set.disjoint_left.mpr fun j ⟨x₁, hx₁_eq, hx₁⟩ ⟨x₂, hx₂_eq, hx₂⟩ ↦ ?_
    have hq : Quotient.mk s x₁ = Quotient.mk s x₂ := Quotient.sound ⟨j, hx₁, hx₂⟩
    exact hne (hx₁_eq.symm.trans (hq.trans hx₂_eq))
  · intro i j
    constructor
    · intro hij
      exact ⟨Quotient.mk s ⟨i, j, hij⟩, ⟨⟨j, hij⟩, rfl⟩, ⟨⟨i, j, hij⟩, rfl, hij⟩⟩
    · rintro ⟨a, ⟨hi, rfl⟩, ⟨x, hx_eq, hxj⟩⟩
      obtain ⟨j₀, hij₀, hxj₀⟩ : rel ⟨i, hi⟩ x := Quotient.exact hx_eq.symm
      exact hB.corner hxj₀ hxj hij₀

/-- For arbitrary index types `m` and `n`, a matrix `B : Matrix m n R` is blocky if and only if
every entry lies in `{0, 1}` and its `1`-entries decompose into a family of combinatorial
rectangles `S a ×ˢ T a` with pairwise disjoint row sets and pairwise disjoint column sets. -/
theorem isBlocky_iff_exists_disjoint_set_rectangles {m : Type u} {n : Type v} {R : Type w}
    [Zero R] [One R] (B : Matrix m n R) :
    B.IsBlocky ↔
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
        ∃ (ι : Type u) (S : ι → Set m) (T : ι → Set n),
          Pairwise (Disjoint on S) ∧
          Pairwise (Disjoint on T) ∧
          ∀ i j, B i j = 1 ↔ ∃ a : ι, i ∈ S a ∧ j ∈ T a := by
  constructor
  · intro hB
    obtain ⟨ι, _, S, T, _, hS, hT, hiff⟩ := exists_quotient_rectangles_of_isBlocky hB
    exact ⟨hB.zero_or_one, ι, S, T, hS, hT, hiff⟩
  · rintro ⟨h01, ι, S, T, hS, hT, hiff⟩
    refine IsBlocky.of_eq_zero_or_one h01 fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ ?_
    obtain ⟨a₁, hi₁_a₁, hj₁_a₁⟩ := (hiff i₁ j₁).mp h₁₁
    obtain ⟨a₂, hi₁_a₂, hj₂_a₂⟩ := (hiff i₁ j₂).mp h₁₂
    obtain ⟨a₃, hi₂_a₃, hj₁_a₃⟩ := (hiff i₂ j₁).mp h₂₁
    have ha₁₂ : a₁ = a₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hS hne) hi₁_a₁ hi₁_a₂
    have ha₁₃ : a₁ = a₃ := by
      by_contra hne
      exact Set.disjoint_left.mp (hT hne) hj₁_a₁ hj₁_a₃
    exact (hiff i₂ j₂).mpr ⟨a₁, ha₁₃ ▸ hi₂_a₃, ha₁₂ ▸ hj₂_a₂⟩

/-- Countable disjoint-rectangle characterization: when `m` is countable, `B : Matrix m n R` is
blocky if and only if every entry lies in `{0, 1}` and its `1`-entries are the union of `ℕ`-indexed
rectangles `S k ×ˢ T k` with pairwise disjoint row sets and pairwise disjoint column sets. -/
theorem isBlocky_countable_iff_exists_nat_disjoint_rectangles {m : Type u} {n : Type v}
    {R : Type w} [Countable m] [Zero R] [One R] (B : Matrix m n R) :
    B.IsBlocky ↔
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
        ∃ (S : ℕ → Set m) (T : ℕ → Set n),
          Pairwise (Disjoint on S) ∧
          Pairwise (Disjoint on T) ∧
          ∀ i j, B i j = 1 ↔ ∃ k : ℕ, i ∈ S k ∧ j ∈ T k := by
  classical
  constructor
  · intro hB
    refine ⟨hB.zero_or_one, ?_⟩
    obtain ⟨ι, g, S₀, T₀, hg_surj, hS₀, hT₀, hiff₀⟩ := exists_quotient_rectangles_of_isBlocky hB
    have : Countable ι := hg_surj.countable
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · refine ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ _ _ ↦ disjoint_bot_left,
        fun _ _ _ ↦ disjoint_bot_left, fun i j ↦ ?_⟩
      rw [hiff₀ i j]
      exact ⟨fun ⟨a, _⟩ ↦ (hEmpty.false a).elim, fun ⟨_, hi, _⟩ ↦ hi.elim⟩
    · obtain ⟨f, hf⟩ := exists_surjective_nat ι
      let firstAt : ℕ → Prop := fun k ↦ ∀ l < k, f l ≠ f k
      let S : ℕ → Set m := fun k ↦ if firstAt k then S₀ (f k) else ∅
      let T : ℕ → Set n := fun k ↦ if firstAt k then T₀ (f k) else ∅
      have hfirst_inj {k₁ k₂ : ℕ} (hk₁ : firstAt k₁) (hk₂ : firstAt k₂)
          (hfk : f k₁ = f k₂) : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exact (hk₂ k₁ hlt hfk).elim
        · rfl
        · exact (hk₁ k₂ hgt hfk.symm).elim
      refine ⟨S, T, ?_, ?_, ?_⟩
      · intro k₁ k₂ hne
        refine Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
        dsimp only [S] at hi₁ hi₂
        split_ifs at hi₁ with hk₁
        swap; · exact hi₁
        split_ifs at hi₂ with hk₂
        swap; · exact hi₂
        have hfk_ne : f k₁ ≠ f k₂ := fun hfk ↦ hne (hfirst_inj hk₁ hk₂ hfk)
        exact Set.disjoint_left.mp (hS₀ hfk_ne) hi₁ hi₂
      · intro k₁ k₂ hne
        refine Set.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
        dsimp only [T] at hj₁ hj₂
        split_ifs at hj₁ with hk₁
        swap; · exact hj₁
        split_ifs at hj₂ with hk₂
        swap; · exact hj₂
        have hfk_ne : f k₁ ≠ f k₂ := fun hfk ↦ hne (hfirst_inj hk₁ hk₂ hfk)
        exact Set.disjoint_left.mp (hT₀ hfk_ne) hj₁ hj₂
      · intro i j
        rw [hiff₀ i j]
        constructor
        · rintro ⟨a, hi, hj⟩
          let k : ℕ := Nat.find (hf a)
          have hk_eq : f k = a := Nat.find_spec (hf a)
          have hk_first : firstAt k := fun l hl hfl ↦ Nat.find_min (hf a) hl (hfl.trans hk_eq)
          refine ⟨k, ?_, ?_⟩
          · simp [S, hk_first, hk_eq, hi]
          · simp [T, hk_first, hk_eq, hj]
        · rintro ⟨k, hi, hj⟩
          dsimp only [S, T] at hi hj
          split_ifs at hi hj with hk
          · exact ⟨f k, hi, hj⟩
          · exact hi.elim
  · rintro ⟨h01, S, T, hS, hT, hiff⟩
    exact (isBlocky_iff_exists_disjoint_set_rectangles B).mpr
      ⟨h01, ULift ℕ, fun k ↦ S k.down, fun k ↦ T k.down,
        fun k₁ k₂ hne ↦ hS (fun h ↦ hne (ULift.ext h)),
        fun k₁ k₂ hne ↦ hT (fun h ↦ hne (ULift.ext h)),
        fun i j ↦ (hiff i j).trans ⟨fun ⟨k, hk⟩ ↦ ⟨ULift.up k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k.down, hk⟩⟩⟩

/-- Countable rectangle characterization of infinite `ℕ × ℕ` blocky matrices:
`B : Matrix ℕ ℕ R` is blocky if and only if every entry lies in `{0, 1}` and there exist
pairwise disjoint families `S T : ℕ → Set ℕ` whose rectangles `S k ×ˢ T k` partition the
`1`-entries `{ p : ℕ × ℕ | B p.1 p.2 = 1 } = ⋃ k : ℕ, S k ×ˢ T k`. -/
theorem isBlocky_nat_iff_exists_disjoint_rectangles {R : Type*} [Zero R] [One R]
    (B : Matrix ℕ ℕ R) :
    B.IsBlocky ↔
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
        ∃ (S T : ℕ → Set ℕ),
          Pairwise (Disjoint on S) ∧
          Pairwise (Disjoint on T) ∧
          { p : ℕ × ℕ | B p.1 p.2 = 1 } = ⋃ k : ℕ, S k ×ˢ T k := by
  rw [isBlocky_countable_iff_exists_nat_disjoint_rectangles B]
  refine and_congr_right fun _ ↦ exists_congr fun S ↦ exists_congr fun T ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp [Set.ext_iff, Prod.forall]

end InfiniteBlocky

/-! ### 2. Operator-Matrix Correspondence and Closed Graph Continuity on $\ell^2$ -/

section LpOperatorMatrix

private lemma lp_two_norm_sq {𝕜 α : Type*} [RCLike 𝕜] (f : lp (fun _ : α ↦ 𝕜) 2) :
    ‖f‖ ^ 2 = ∑' i : α, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by simp) f
  simpa using h

private lemma lp_two_sum_sq_le {𝕜 α : Type*} [RCLike 𝕜] (f : lp (fun _ : α ↦ 𝕜) 2)
    (s : Finset α) : ∑ i ∈ s, ‖f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by simp) f s
  simpa using h

private lemma memℓp_two_of_forall_finset {𝕜 α : Type*} [RCLike 𝕜] {f : α → 𝕜} {C : ℝ}
    (hf : ∀ s : Finset α, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ C) : Memℓp f 2 := by
  refine memℓp_gen' (C := C) fun s ↦ ?_
  simpa using hf s

private lemma lp_two_norm_le_of_forall_finset {𝕜 α : Type*} [RCLike 𝕜]
    (f : lp (fun _ : α ↦ 𝕜) 2) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ s : Finset α, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ C ^ 2) : ‖f‖ ≤ C := by
  have hsq : ‖f‖ ^ 2 ≤ C ^ 2 := by
    rw [lp_two_norm_sq]
    have hsum : Summable fun i : α ↦ ‖f i‖ ^ 2 := by
      simpa using (lp.memℓp f).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    exact hsum.tsum_le_of_sum_le hf
  exact (sq_le_sq₀ (norm_nonneg f) hC).mp hsq

/-- The standard `j`-th unit basis vector in `lp (fun _ : n ↦ 𝕜) 2`, defined without requiring a
`[DecidableEq n]` typeclass argument. -/
def lpBasisVec (𝕜 n : Type*) [RCLike 𝕜] (j : n) : lp (fun _ : n ↦ 𝕜) 2 := by
  classical
  exact lp.single 2 j (1 : 𝕜)

/-- Agreement of `Matrix.lpBasisVec` with `lp.single 2 j 1` under any `[DecidableEq n]` instance. -/
theorem lpBasisVec_eq_single {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n] (j : n) :
    lpBasisVec 𝕜 n j = lp.single 2 j (1 : 𝕜) := by
  unfold lpBasisVec
  congr 1
  exact Subsingleton.elim _ _

/-- Norm of any standard unit vector `Matrix.lpBasisVec 𝕜 n j` equals `1`. -/
@[simp] theorem norm_lpBasisVec (𝕜 n : Type*) [RCLike 𝕜] (j : n) :
    ‖lpBasisVec 𝕜 n j‖ = 1 := by
  classical
  rw [lpBasisVec_eq_single, lp.norm_single (E := fun _ : n ↦ 𝕜) (by norm_num : (0 : ℝ≥0∞) < 2) j
    (1 : 𝕜), norm_one]

/-- The matrix `Matrix m n 𝕜` associated to a bounded linear operator
`T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2`, with `(i, j)`-entry `(T (e_j))_i`. -/
def lpToMatrix {𝕜 m n : Type*} [RCLike 𝕜]
    (T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ (T (lpBasisVec 𝕜 n j)) i

/-- Definitional expansion of `Matrix.lpToMatrix`. -/
theorem lpToMatrix_def {𝕜 m n : Type*} [RCLike 𝕜]
    (T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :
    lpToMatrix T = Matrix.of fun i j ↦ (T (lpBasisVec 𝕜 n j)) i :=
  rfl

/-- Entrywise evaluation of `Matrix.lpToMatrix`. -/
@[simp, grind =] theorem lpToMatrix_apply {𝕜 m n : Type*} [RCLike 𝕜]
    (T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) (i : m) (j : n) :
    lpToMatrix T i j = (T (lpBasisVec 𝕜 n j)) i :=
  rfl

/-- Inner-product representation of operator matrix entries:
`⟪lpBasisVec 𝕜 m i, T (lpBasisVec 𝕜 n j)⟫_𝕜 = lpToMatrix T i j`. -/
theorem inner_lpBasisVec_lpToMatrix {𝕜 m n : Type*} [RCLike 𝕜]
    (T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) (i : m) (j : n) :
    ⟪lpBasisVec 𝕜 m i, T (lpBasisVec 𝕜 n j)⟫_𝕜 = lpToMatrix T i j := by
  classical
  rw [lpBasisVec_eq_single (𝕜 := 𝕜) i, lp.inner_single_left]
  simp [lpToMatrix_apply]

@[simp] theorem lpToMatrix_zero {𝕜 m n : Type*} [RCLike 𝕜] :
    lpToMatrix (0 : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) = 0 := by
  ext i j; rfl

@[simp] theorem lpToMatrix_add {𝕜 m n : Type*} [RCLike 𝕜]
    (T₁ T₂ : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :
    lpToMatrix (T₁ + T₂) = lpToMatrix T₁ + lpToMatrix T₂ := by
  ext i j; rfl

@[simp] theorem lpToMatrix_smul {𝕜 m n : Type*} [RCLike 𝕜] (c : 𝕜)
    (T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :
    lpToMatrix (c • T) = c • lpToMatrix T := by
  ext i j; rfl

/-- Every entry of `lpToMatrix T` is bounded in norm by the operator norm `‖T‖`. -/
theorem norm_lpToMatrix_apply_le {𝕜 m n : Type*} [RCLike 𝕜]
    (T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) (i : m) (j : n) :
    ‖lpToMatrix T i j‖ ≤ ‖T‖ := by
  calc ‖(T (lpBasisVec 𝕜 n j)) i‖
      ≤ ‖T (lpBasisVec 𝕜 n j)‖ := lp.norm_apply_le_norm (by norm_num) _ i
    _ ≤ ‖T‖ * ‖lpBasisVec 𝕜 n j‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [norm_lpBasisVec, mul_one]

/-- Every bounded operator on `ℓ²` is uniquely determined by its matrix `Matrix.lpToMatrix`. -/
theorem lpToMatrix_injective {𝕜 m n : Type*} [RCLike 𝕜] :
    Function.Injective
      (lpToMatrix : (lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) → Matrix m n 𝕜) := by
  intro T₁ T₂ hmat
  classical
  refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun j ↦ ?_
  refine ContinuousLinearMap.ext_ring ?_
  ext i
  simpa [lpToMatrix_apply, lpBasisVec_eq_single] using congrFun (congrFun hmat i) j

/-- Rank-one basis operator `E_{i, j}(x) = (x j) • e_i` in
`lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2`. -/
private def lpRankOne (𝕜 m n : Type*) [RCLike 𝕜] (i : m) (j : n) :
    lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (x j) • lpBasisVec 𝕜 m i
      map_add' := fun x y ↦ add_smul (x j) (y j) _
      map_smul' := fun c x ↦ by simp [mul_smul] }
    1
    (fun x ↦ by
      change ‖(x j) • lpBasisVec 𝕜 m i‖ ≤ 1 * ‖x‖
      rw [norm_smul, norm_lpBasisVec, mul_one, one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x j)

private lemma lpToMatrix_lpRankOne {𝕜 m n : Type*} [RCLike 𝕜] [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (r : m) (c : n) :
    lpToMatrix (lpRankOne 𝕜 m n i j) r c = if r = i ∧ c = j then 1 else 0 := by
  change (((lpBasisVec 𝕜 n c) j) • lpBasisVec 𝕜 m i) r = if r = i ∧ c = j then 1 else 0
  rw [lpBasisVec_eq_single, lpBasisVec_eq_single]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hcj : c = j
  · subst hcj
    by_cases hri : r = i
    · subst hri; simp
    · rw [lp.single_apply_ne _ _ _ hri]; simp [hri]
  · have hjc : j ≠ c := Ne.symm hcj
    rw [lp.single_apply_ne _ _ _ hjc]; simp [hcj]

private lemma norm_lpRankOne (𝕜 m n : Type*) [RCLike 𝕜] (i : m) (j : n) :
    ‖lpRankOne 𝕜 m n i j‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have hle := norm_lpToMatrix_apply_le (lpRankOne 𝕜 m n i j) i j
  have heval : lpToMatrix (lpRankOne 𝕜 m n i j) i j = 1 := by
    classical
    rw [lpToMatrix_lpRankOne, ite_eq_left ⟨rfl, rfl⟩]
  rw [heval, norm_one] at hle
  exact hle

/-- The extended `ℓ²` operator norm `‖N‖_op ∈ ℝ≥0∞` of a matrix `N : Matrix m n 𝕜`, equal to `‖B‖₊`
when `N = lpToMatrix B` for a bounded operator `B`, and `⊤` when no such bounded operator exists. -/
def matrixLpOpENorm {𝕜 m n : Type*} [RCLike 𝕜] (N : Matrix m n 𝕜) : ℝ≥0∞ :=
  ⨅ B : { B : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2 // lpToMatrix B = N },
    (‖B.1‖₊ : ℝ≥0∞)

/-- Definitional expansion of `Matrix.matrixLpOpENorm`. -/
theorem matrixLpOpENorm_def {𝕜 m n : Type*} [RCLike 𝕜] (N : Matrix m n 𝕜) :
    N.matrixLpOpENorm =
      ⨅ B : { B : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2 // lpToMatrix B = N },
        (‖B.1‖₊ : ℝ≥0∞) :=
  rfl

/-- On the matrix of a bounded operator `B`, `matrixLpOpENorm` recovers `(‖B‖₊ : ℝ≥0∞)`. -/
@[simp] theorem matrixLpOpENorm_lpToMatrix {𝕜 m n : Type*} [RCLike 𝕜]
    (B : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :
    matrixLpOpENorm (lpToMatrix B) = (‖B‖₊ : ℝ≥0∞) := by
  rw [matrixLpOpENorm_def]
  refine le_antisymm
    (iInf_le
      (fun x : { B' : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2 //
        lpToMatrix B' = lpToMatrix B } ↦ (‖x.1‖₊ : ℝ≥0∞))
      ⟨B, rfl⟩)
    (le_iInf fun ⟨B', hB'⟩ ↦ ?_)
  dsimp only
  rw [lpToMatrix_injective hB']

/-- When `N` is not the matrix of any bounded `ℓ²` operator, `N.matrixLpOpENorm = ⊤`. -/
theorem matrixLpOpENorm_eq_top_of_not_exists {𝕜 m n : Type*} [RCLike 𝕜] {N : Matrix m n 𝕜}
    (h : ¬ ∃ B : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2, lpToMatrix B = N) :
    N.matrixLpOpENorm = ⊤ := by
  have : IsEmpty { B : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2 // lpToMatrix B = N } :=
    ⟨fun ⟨B, hB⟩ ↦ h ⟨B, hB⟩⟩
  simp [matrixLpOpENorm]

/-- A matrix `M : Matrix m n 𝕜` is an *`ℓ²` Schur multiplier* if entrywise multiplication by `M`
maps `B(ℓ²(n, 𝕜), ℓ²(m, 𝕜))` into itself. -/
def IsLpSchurMultiplier {𝕜 m n : Type*} [RCLike 𝕜] (M : Matrix m n 𝕜) : Prop :=
  ∀ A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2,
    ∃ B : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2, lpToMatrix B = M ⊙ lpToMatrix A

/-- Definitional expansion of `Matrix.IsLpSchurMultiplier`. -/
theorem isLpSchurMultiplier_def {𝕜 m n : Type*} [RCLike 𝕜] (M : Matrix m n 𝕜) :
    M.IsLpSchurMultiplier ↔
      ∀ A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2,
        ∃ B : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2,
          lpToMatrix B = M ⊙ lpToMatrix A :=
  Iff.rfl

/-- The extended `ℓ²` Schur multiplier norm `‖M‖_m ∈ ℝ≥0∞`:
`⨆ (A ≠ 0), ‖M ⊙ lpToMatrix A‖_op / ‖A‖_op`. -/
def lpSchurMultiplierENorm {𝕜 m n : Type*} [RCLike 𝕜] (M : Matrix m n 𝕜) : ℝ≥0∞ :=
  ⨆ (A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) (_ : A ≠ 0),
    matrixLpOpENorm (M ⊙ lpToMatrix A) / (‖A‖₊ : ℝ≥0∞)

/-- Definitional expansion of `Matrix.lpSchurMultiplierENorm`. -/
theorem lpSchurMultiplierENorm_def {𝕜 m n : Type*} [RCLike 𝕜] (M : Matrix m n 𝕜) :
    M.lpSchurMultiplierENorm =
      ⨆ (A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) (_ : A ≠ 0),
        matrixLpOpENorm (M ⊙ lpToMatrix A) / (‖A‖₊ : ℝ≥0∞) :=
  rfl

/-- **Closed Graph Theorem upgrade for `ℓ²` Schur multipliers**: every `M : Matrix m n 𝕜` satisfying
`M.IsLpSchurMultiplier` induces a bounded linear operator `S_M` on
`lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2` uniquely determined by
`lpToMatrix (hM.toCLM A) = M ⊙ lpToMatrix A`. -/
def IsLpSchurMultiplier.toCLM {𝕜 m n : Type*} [RCLike 𝕜] {M : Matrix m n 𝕜}
    (hM : M.IsLpSchurMultiplier) :
    (lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) →L[𝕜]
      (lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) := by
  let gFun : (lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) →
      (lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :=
    fun A ↦ Classical.choose (hM A)
  have hg_spec (A) : lpToMatrix (gFun A) = M ⊙ lpToMatrix A := Classical.choose_spec (hM A)
  let gLin : (lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) →ₗ[𝕜]
      (lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :=
    { toFun := gFun
      map_add' := fun A₁ A₂ ↦ lpToMatrix_injective <| by
        rw [hg_spec, lpToMatrix_add, lpToMatrix_add, hg_spec, hg_spec, hadamard_add]
      map_smul' := fun c A ↦ lpToMatrix_injective <| by
        rw [hg_spec, lpToMatrix_smul, lpToMatrix_smul, hg_spec]
        ext i j
        simp [mul_left_comm] }
  refine ContinuousLinearMap.ofSeqClosedGraph (g := gLin) fun u x y hu hy ↦ ?_
  apply lpToMatrix_injective
  ext i j
  let evalEntry : (lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) →L[𝕜] 𝕜 :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ lpToMatrix T i j
        map_add' := fun T₁ T₂ ↦ rfl
        map_smul' := fun c T ↦ rfl }
      1
      (fun T ↦ by
        change ‖lpToMatrix T i j‖ ≤ 1 * ‖T‖
        rw [one_mul]
        exact norm_lpToMatrix_apply_le T i j)
  have hu_ij :
      Tendsto (fun k ↦ M i j * lpToMatrix (u k) i j) atTop (𝓝 (M i j * lpToMatrix x i j)) :=
    ((continuous_const.mul evalEntry.continuous).tendsto x).comp hu
  have hy_ij : Tendsto (fun k ↦ lpToMatrix (gLin (u k)) i j) atTop (𝓝 (lpToMatrix y i j)) :=
    (evalEntry.continuous.tendsto y).comp hy
  have hfun_eq : (fun k ↦ lpToMatrix (gLin (u k)) i j) = fun k ↦ M i j * lpToMatrix (u k) i j := by
    ext k
    exact congrFun (congrFun (hg_spec (u k)) i) j
  rw [hfun_eq] at hy_ij
  have hlim := tendsto_nhds_unique hy_ij hu_ij
  exact hlim.trans (congrFun (congrFun (hg_spec x) i) j).symm

/-- Defining matrix equation for `Matrix.IsLpSchurMultiplier.toCLM`. -/
@[simp] theorem IsLpSchurMultiplier.lpToMatrix_toCLM {𝕜 m n : Type*} [RCLike 𝕜]
    {M : Matrix m n 𝕜} (hM : M.IsLpSchurMultiplier)
    (A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :
    lpToMatrix (hM.toCLM A) = M ⊙ lpToMatrix A :=
  Classical.choose_spec (hM A)

/-- For any `ℓ²` Schur multiplier `hM : M.IsLpSchurMultiplier`, its extended multiplier norm equals
the operator norm `(‖hM.toCLM‖₊ : ℝ≥0∞)`. -/
theorem IsLpSchurMultiplier.lpSchurMultiplierENorm_eq {𝕜 m n : Type*} [RCLike 𝕜]
    {M : Matrix m n 𝕜} (hM : M.IsLpSchurMultiplier) :
    M.lpSchurMultiplierENorm = (‖hM.toCLM‖₊ : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun A hA ↦ ?_
    rw [← hM.lpToMatrix_toCLM A, matrixLpOpENorm_lpToMatrix]
    have hA_ne : (‖A‖₊ : ℝ≥0∞) ≠ 0 := by simp [hA]
    rw [ENNReal.div_le_iff_le_mul (Or.inl hA_ne) (Or.inl ENNReal.coe_ne_top)]
    exact_mod_cast hM.toCLM.le_opNNNorm A
  · by_cases hc : M.lpSchurMultiplierENorm = ⊤
    · simp [hc]
    · let c : ℝ≥0 := M.lpSchurMultiplierENorm.toNNReal
      have hc_eq : (c : ℝ≥0∞) = M.lpSchurMultiplierENorm := ENNReal.coe_toNNReal hc
      rw [← hc_eq]
      have hbound (A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :
          ‖hM.toCLM A‖ ≤ (c : ℝ) * ‖A‖ := by
        by_cases hA : A = 0
        · simp [hA]
        · have hdiv : (‖hM.toCLM A‖₊ : ℝ≥0∞) / (‖A‖₊ : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by
            have hle :
                matrixLpOpENorm (M ⊙ lpToMatrix A) / (‖A‖₊ : ℝ≥0∞) ≤ M.lpSchurMultiplierENorm :=
              le_iSup₂ (f := fun (A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2)
                (_ : A ≠ 0) ↦ matrixLpOpENorm (M ⊙ lpToMatrix A) / (‖A‖₊ : ℝ≥0∞)) A hA
            rw [← hM.lpToMatrix_toCLM A, matrixLpOpENorm_lpToMatrix, ← hc_eq] at hle
            exact hle
          have hA_ne : (‖A‖₊ : ℝ≥0∞) ≠ 0 := by simp [hA]
          have hmul : (‖hM.toCLM A‖₊ : ℝ≥0∞) ≤ (c : ℝ≥0∞) * (‖A‖₊ : ℝ≥0∞) :=
            (ENNReal.div_le_iff_le_mul (Or.inl hA_ne) (Or.inl ENNReal.coe_ne_top)).mp hdiv
          have hnn : ‖hM.toCLM A‖₊ ≤ c * ‖A‖₊ := by exact_mod_cast hmul
          exact_mod_cast hnn
      have hop : ‖hM.toCLM‖ ≤ (c : ℝ) := hM.toCLM.opNorm_le_bound c.coe_nonneg hbound
      have hnn : ‖hM.toCLM‖₊ ≤ c := hop
      exact_mod_cast hnn

/-- **Equivalence between `IsLpSchurMultiplier` and finiteness of `lpSchurMultiplierENorm`**:
`M.IsLpSchurMultiplier ↔ M.lpSchurMultiplierENorm < ⊤`. -/
theorem isLpSchurMultiplier_iff_lpSchurMultiplierENorm_lt_top {𝕜 m n : Type*} [RCLike 𝕜]
    (M : Matrix m n 𝕜) :
    M.IsLpSchurMultiplier ↔ M.lpSchurMultiplierENorm < ⊤ := by
  constructor
  · intro hM
    rw [hM.lpSchurMultiplierENorm_eq]
    exact ENNReal.coe_lt_top
  · intro hlt
    by_contra hnot
    simp only [IsLpSchurMultiplier, not_forall] at hnot
    obtain ⟨A₀, hA₀_no⟩ := hnot
    have hA₀_ne : A₀ ≠ 0 := by
      rintro rfl
      exact hA₀_no ⟨0, by ext i j; simp⟩
    have htop : matrixLpOpENorm (M ⊙ lpToMatrix A₀) = ⊤ :=
      matrixLpOpENorm_eq_top_of_not_exists hA₀_no
    have hdiv_le :
        matrixLpOpENorm (M ⊙ lpToMatrix A₀) / (‖A₀‖₊ : ℝ≥0∞) ≤ M.lpSchurMultiplierENorm :=
      le_iSup₂ (f := fun (A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2)
        (_ : A ≠ 0) ↦ matrixLpOpENorm (M ⊙ lpToMatrix A) / (‖A‖₊ : ℝ≥0∞)) A₀ hA₀_ne
    rw [htop] at hdiv_le
    have hA₀_n0 : (‖A₀‖₊ : ℝ≥0∞) ≠ 0 := by simp [hA₀_ne]
    have hmul : ⊤ ≤ M.lpSchurMultiplierENorm * (‖A₀‖₊ : ℝ≥0∞) :=
      (ENNReal.div_le_iff_le_mul (Or.inl hA₀_n0) (Or.inl ENNReal.coe_ne_top)).mp hdiv_le
    have hprod_lt : M.lpSchurMultiplierENorm * (‖A₀‖₊ : ℝ≥0∞) < ⊤ :=
      ENNReal.mul_lt_top hlt ENNReal.coe_lt_top
    exact (not_le_of_gt hprod_lt) hmul

/-- The zero matrix is an `ℓ²` Schur multiplier with extended norm `0`. -/
theorem isLpSchurMultiplier_zero {𝕜 m n : Type*} [RCLike 𝕜] :
    (0 : Matrix m n 𝕜).IsLpSchurMultiplier :=
  fun A ↦ ⟨0, by ext i j; simp⟩

@[simp] theorem lpSchurMultiplierENorm_zero {𝕜 m n : Type*} [RCLike 𝕜] :
    (0 : Matrix m n 𝕜).lpSchurMultiplierENorm = 0 := by
  rw [isLpSchurMultiplier_zero.lpSchurMultiplierENorm_eq]
  have h0 : isLpSchurMultiplier_zero.toCLM =
      (0 : (lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) →L[𝕜] _) := by
    ext A : 1
    apply lpToMatrix_injective
    simp [IsLpSchurMultiplier.lpToMatrix_toCLM]
  simp [h0]

/-- Entrywise lower bound `(‖M i j‖₊ : ℝ≥0∞) ≤ M.lpSchurMultiplierENorm` for every matrix `M`. -/
theorem enorm_entry_le_lpSchurMultiplierENorm {𝕜 m n : Type*} [RCLike 𝕜]
    (M : Matrix m n 𝕜) (i : m) (j : n) :
    (‖M i j‖₊ : ℝ≥0∞) ≤ M.lpSchurMultiplierENorm := by
  classical
  let E := lpRankOne 𝕜 m n i j
  have hE_norm : ‖E‖ = 1 := norm_lpRankOne 𝕜 m n i j
  have hE_nnnorm : (‖E‖₊ : ℝ≥0∞) = 1 := by
    have : ‖E‖₊ = 1 := Subtype.ext hE_norm
    simp [this]
  have hE_ne : E ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hE_norm
    norm_num at hE_norm
  have hME : M ⊙ lpToMatrix E = lpToMatrix (M i j • E) := by
    rw [lpToMatrix_smul]
    ext r c
    change M r c * lpToMatrix E r c = M i j * lpToMatrix E r c
    rw [lpToMatrix_lpRankOne]
    split_ifs with hrc
    · rw [hrc.1, hrc.2]
    · simp
  have hle : matrixLpOpENorm (M ⊙ lpToMatrix E) / (‖E‖₊ : ℝ≥0∞) ≤ M.lpSchurMultiplierENorm :=
    le_iSup₂ (f := fun (A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2)
      (_ : A ≠ 0) ↦ matrixLpOpENorm (M ⊙ lpToMatrix A) / (‖A‖₊ : ℝ≥0∞)) E hE_ne
  rw [hME, matrixLpOpENorm_lpToMatrix, hE_nnnorm, div_one, nnNorm_smul,
    show ‖E‖₊ = 1 from Subtype.ext hE_norm, mul_one] at hle
  exact hle

/-- Definite zero property: `M.lpSchurMultiplierENorm = 0 ↔ M = 0`. -/
@[simp] theorem lpSchurMultiplierENorm_eq_zero_iff {𝕜 m n : Type*} [RCLike 𝕜]
    (M : Matrix m n 𝕜) :
    M.lpSchurMultiplierENorm = 0 ↔ M = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hM ↦ hM ▸ lpSchurMultiplierENorm_zero⟩
  ext i j
  have hij : (‖M i j‖₊ : ℝ≥0∞) = 0 :=
    nonpos_iff_eq_zero.mp ((enorm_entry_le_lpSchurMultiplierENorm M i j).trans_eq h0)
  exact nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp hij)

/-- Closure of `ℓ²` Schur multipliers under addition. -/
theorem IsLpSchurMultiplier.add {𝕜 m n : Type*} [RCLike 𝕜] {A B : Matrix m n 𝕜}
    (hA : A.IsLpSchurMultiplier) (hB : B.IsLpSchurMultiplier) :
    (A + B).IsLpSchurMultiplier :=
  fun T ↦ ⟨hA.toCLM T + hB.toCLM T, by
    rw [lpToMatrix_add, hA.lpToMatrix_toCLM, hB.lpToMatrix_toCLM, add_hadamard]⟩

/-- Closure of `ℓ²` Schur multipliers under scalar multiplication. -/
theorem IsLpSchurMultiplier.smul {𝕜 m n : Type*} [RCLike 𝕜] {M : Matrix m n 𝕜}
    (c : 𝕜) (hM : M.IsLpSchurMultiplier) :
    (c • M).IsLpSchurMultiplier :=
  fun T ↦ ⟨c • hM.toCLM T, by
    rw [lpToMatrix_smul, hM.lpToMatrix_toCLM]
    ext i j
    simp [mul_assoc]⟩

/-- Closure of `ℓ²` Schur multipliers under the Hadamard (Schur) product. -/
theorem IsLpSchurMultiplier.hadamard {𝕜 m n : Type*} [RCLike 𝕜] {A B : Matrix m n 𝕜}
    (hA : A.IsLpSchurMultiplier) (hB : B.IsLpSchurMultiplier) :
    (A ⊙ B).IsLpSchurMultiplier :=
  fun T ↦ ⟨hA.toCLM (hB.toCLM T), by
    rw [hA.lpToMatrix_toCLM, hB.lpToMatrix_toCLM, hadamard_assoc]⟩

/-- Real operator-norm Hadamard submultiplicativity for `ℓ²` Schur multipliers:
`‖(hA.hadamard hB).toCLM‖ ≤ ‖hA.toCLM‖ * ‖hB.toCLM‖`. -/
theorem IsLpSchurMultiplier.norm_toCLM_hadamard_le {𝕜 m n : Type*} [RCLike 𝕜]
    {A B : Matrix m n 𝕜} (hA : A.IsLpSchurMultiplier) (hB : B.IsLpSchurMultiplier) :
    ‖(hA.hadamard hB).toCLM‖ ≤ ‖hA.toCLM‖ * ‖hB.toCLM‖ := by
  have heq : (hA.hadamard hB).toCLM = hA.toCLM.comp hB.toCLM := by
    ext T : 1
    apply lpToMatrix_injective
    rw [(hA.hadamard hB).lpToMatrix_toCLM, ContinuousLinearMap.comp_apply,
      hA.lpToMatrix_toCLM, hB.lpToMatrix_toCLM, hadamard_assoc]
  rw [heq]
  exact hA.toCLM.opNorm_comp_le hB.toCLM

/-- **Unconditional Hadamard submultiplicativity of the extended `ℓ²` Schur multiplier norm**:
for arbitrary index sets `m, n` and all matrices `A, B : Matrix m n 𝕜`,
`(A ⊙ B).lpSchurMultiplierENorm ≤ A.lpSchurMultiplierENorm * B.lpSchurMultiplierENorm`. -/
theorem lpSchurMultiplierENorm_hadamard_le {𝕜 m n : Type*} [RCLike 𝕜]
    (A B : Matrix m n 𝕜) :
    (A ⊙ B).lpSchurMultiplierENorm ≤ A.lpSchurMultiplierENorm * B.lpSchurMultiplierENorm := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  by_cases hB0 : B = 0
  · subst hB0; simp
  have hA_ne0 : A.lpSchurMultiplierENorm ≠ 0 :=
    mt (lpSchurMultiplierENorm_eq_zero_iff A).mp hA0
  have hB_ne0 : B.lpSchurMultiplierENorm ≠ 0 :=
    mt (lpSchurMultiplierENorm_eq_zero_iff B).mp hB0
  by_cases hA_top : A.lpSchurMultiplierENorm = ⊤
  · rw [hA_top, ENNReal.top_mul hB_ne0]
    exact le_top
  by_cases hB_top : B.lpSchurMultiplierENorm = ⊤
  · rw [hB_top, ENNReal.mul_top hA_ne0]
    exact le_top
  have hA : A.IsLpSchurMultiplier :=
    (isLpSchurMultiplier_iff_lpSchurMultiplierENorm_lt_top A).mpr (lt_top_iff_ne_top.mpr hA_top)
  have hB : B.IsLpSchurMultiplier :=
    (isLpSchurMultiplier_iff_lpSchurMultiplierENorm_lt_top B).mpr (lt_top_iff_ne_top.mpr hB_top)
  rw [(hA.hadamard hB).lpSchurMultiplierENorm_eq, hA.lpSchurMultiplierENorm_eq,
    hB.lpSchurMultiplierENorm_eq, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr (hA.norm_toCLM_hadamard_le hB)

end LpOperatorMatrix

/-! ### 3. Injective Submatrix Compression and Finite-Matrix Agreement -/

section SubmatrixAndFintype

private def projLp (𝕜 : Type*) [RCLike 𝕜] {α' α : Type*} (f : α' ↪ α) :
    lp (fun _ : α ↦ 𝕜) 2 →L[𝕜] lp (fun _ : α' ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun i' ↦ y (f i'), memℓp_two_of_forall_finset (C := ‖y‖ ^ 2) fun s' ↦ by
        rw [← Finset.sum_map s' f (fun i ↦ ‖y i‖ ^ 2)]
        exact lp_two_sum_sq_le y (s'.map f)⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1
    (fun y ↦ by
      rw [one_mul]
      refine lp_two_norm_le_of_forall_finset _ (norm_nonneg y) fun s' ↦ ?_
      change ∑ i' ∈ s', ‖y (f i')‖ ^ 2 ≤ ‖y‖ ^ 2
      rw [← Finset.sum_map s' f (fun i ↦ ‖y i‖ ^ 2)]
      exact lp_two_sum_sq_le y (s'.map f))

private def extLpFun (𝕜 : Type*) [RCLike 𝕜] {α' α : Type*} (g : α' ↪ α)
    (x : α' → 𝕜) (k : α) : 𝕜 := by
  classical
  exact if hk : ∃ j' : α', g j' = k then x (Classical.choose hk) else 0

private lemma extLpFun_sum_sq_le {𝕜 α' α : Type*} [RCLike 𝕜] (g : α' ↪ α)
    (x : lp (fun _ : α' ↦ 𝕜) 2) (s : Finset α) :
    ∑ k ∈ s, ‖extLpFun 𝕜 g x k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let s_hit : Finset α := s.filter fun k ↦ ∃ j' : α', g j' = k
  have hsum_eq : ∑ k ∈ s, ‖extLpFun 𝕜 g x k‖ ^ 2 = ∑ k ∈ s_hit, ‖extLpFun 𝕜 g x k‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ∃ j' : α', g j' = k <;> simp [extLpFun, hk]
  let embHit : { k : α // k ∈ s_hit } ↪ α' :=
    ⟨fun k ↦ Classical.choose (Finset.mem_filter.mp k.2).2, fun k₁ k₂ heq ↦ by
      have h1 := Classical.choose_spec (Finset.mem_filter.mp k₁.2).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp k₂.2).2
      exact Subtype.ext (h1.symm.trans ((congrArg g heq).trans h2))⟩
  have hattach :
      ∑ k ∈ s_hit, ‖extLpFun 𝕜 g x k‖ ^ 2 = ∑ j' ∈ Finset.univ.map embHit, ‖x j'‖ ^ 2 := by
    rw [← Finset.sum_attach s_hit, Finset.sum_map]
    refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
    have hex : ∃ j' : α', g j' = k := (Finset.mem_filter.mp hk).2
    change ‖extLpFun 𝕜 g x k‖ ^ 2 = ‖x (Classical.choose hex)‖ ^ 2
    simp [extLpFun, hex]
  rw [hsum_eq, hattach]
  exact lp_two_sum_sq_le x (Finset.univ.map embHit)

private def extLp (𝕜 : Type*) [RCLike 𝕜] {α' α : Type*} (g : α' ↪ α) :
    lp (fun _ : α' ↦ 𝕜) 2 →L[𝕜] lp (fun _ : α ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨extLpFun 𝕜 g x, memℓp_two_of_forall_finset (extLpFun_sum_sq_le g x)⟩
      map_add' := fun x y ↦ by
        classical
        ext k
        change extLpFun 𝕜 g (x + y) k = extLpFun 𝕜 g x k + extLpFun 𝕜 g y k
        simp only [Pi.add_apply, extLpFun]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        classical
        ext k
        change extLpFun 𝕜 g (c • x) k = c • extLpFun 𝕜 g x k
        simp only [Pi.smul_apply, extLpFun]
        split_ifs <;> simp }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp_two_norm_le_of_forall_finset _ (norm_nonneg x) (extLpFun_sum_sq_le g x))

private lemma norm_projLp_le {𝕜 α' α : Type*} [RCLike 𝕜] (f : α' ↪ α) :
    ‖projLp 𝕜 f‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_extLp_le {𝕜 α' α : Type*} [RCLike 𝕜] (g : α' ↪ α) :
    ‖extLp 𝕜 g‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma projLp_comp_extLp {𝕜 α' α : Type*} [RCLike 𝕜] (f : α' ↪ α)
    (x : lp (fun _ : α' ↦ 𝕜) 2) :
    projLp 𝕜 f (extLp 𝕜 f x) = x := by
  classical
  ext i'
  have hex : ∃ j' : α', f j' = f i' := ⟨i', rfl⟩
  change extLpFun 𝕜 f x (f i') = x i'
  simp only [extLpFun, hex, ↓reduceDIte]
  exact congrArg x (f.injective (Classical.choose_spec hex))

private lemma extLp_lpBasisVec {𝕜 α' α : Type*} [RCLike 𝕜] (g : α' ↪ α) (j' : α') :
    extLp 𝕜 g (lpBasisVec 𝕜 α' j') = lpBasisVec 𝕜 α (g j') := by
  classical
  ext k
  change extLpFun 𝕜 g (lpBasisVec 𝕜 α' j') k = (lpBasisVec 𝕜 α (g j')) k
  simp only [extLpFun]
  rw [lpBasisVec_eq_single, lpBasisVec_eq_single]
  by_cases hk : ∃ r' : α', g r' = k
  · simp only [hk, ↓reduceDIte]
    set r₀ : α' := Classical.choose hk
    have hspec : g r₀ = k := Classical.choose_spec hk
    by_cases hrj : r₀ = j'
    · rw [← hspec, hrj]
      simp only [lp.coeFn_single, Pi.single_eq_same]
    · have hkrj : k ≠ g j' := fun h ↦ hrj (g.injective (hspec.trans h))
      rw [lp.single_apply_ne _ _ _ hrj, lp.single_apply_ne _ _ _ hkrj]
  · simp only [hk, ↓reduceDIte]
    have hne : k ≠ g j' := fun h ↦ hk ⟨j', h.symm⟩
    rw [lp.single_apply_ne _ _ _ hne]

private lemma projLp_lpBasisVec_apply {𝕜 α' α : Type*} [RCLike 𝕜] (g : α' ↪ α) (j' : α') :
    projLp 𝕜 g (lpBasisVec 𝕜 α (g j')) = lpBasisVec 𝕜 α' j' := by
  rw [← extLp_lpBasisVec g j', projLp_comp_extLp]

/-- **Injective submatrix compression monotonicity**: for arbitrary embeddings `f : m' ↪ m` and
`g : n' ↪ n`, `(M.submatrix f g).lpSchurMultiplierENorm ≤ M.lpSchurMultiplierENorm`. -/
theorem lpSchurMultiplierENorm_submatrix_embedding_le {𝕜 m n m' n' : Type*} [RCLike 𝕜]
    (M : Matrix m n 𝕜) (f : m' ↪ m) (g : n' ↪ n) :
    (M.submatrix f g).lpSchurMultiplierENorm ≤ M.lpSchurMultiplierENorm := by
  refine iSup₂_le fun A' hA'_ne ↦ ?_
  let A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2 :=
    (extLp 𝕜 f).comp (A'.comp (projLp 𝕜 g))
  have hcomp_back : (projLp 𝕜 f).comp (A.comp (extLp 𝕜 g)) = A' := by
    ext x : 1
    simp [A, projLp_comp_extLp]
  have hnorm_le1 : ‖A‖ ≤ ‖A'‖ := by
    calc ‖A‖
        ≤ ‖extLp 𝕜 f‖ * ‖A'.comp (projLp 𝕜 g)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖A'‖ * ‖projLp 𝕜 g‖) :=
          mul_le_mul (norm_extLp_le f) (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖A'‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_projLp_le g) (norm_nonneg _)) zero_le_one
      _ = ‖A'‖ := by ring
  have hnorm_le2 : ‖A'‖ ≤ ‖A‖ := by
    rw [← hcomp_back]
    calc ‖(projLp 𝕜 f).comp (A.comp (extLp 𝕜 g))‖
        ≤ ‖projLp 𝕜 f‖ * ‖A.comp (extLp 𝕜 g)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖A‖ * ‖extLp 𝕜 g‖) :=
          mul_le_mul (norm_projLp_le f) (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖A‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_extLp_le g) (norm_nonneg _)) zero_le_one
      _ = ‖A‖ := by ring
  have hnorm_eq : ‖A‖₊ = ‖A'‖₊ := Subtype.ext (le_antisymm hnorm_le1 hnorm_le2)
  have hA_ne : A ≠ 0 := by
    intro h0
    apply hA'_ne
    rw [← hcomp_back, h0]
    simp
  have hop_le :
      matrixLpOpENorm ((M.submatrix f g) ⊙ lpToMatrix A') ≤
        matrixLpOpENorm (M ⊙ lpToMatrix A) := by
    rw [matrixLpOpENorm_def, matrixLpOpENorm_def]
    refine le_iInf fun ⟨B, hB⟩ ↦ ?_
    let B' : lp (fun _ : n' ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m' ↦ 𝕜) 2 :=
      (projLp 𝕜 f).comp (B.comp (extLp 𝕜 g))
    have hB'_mat : lpToMatrix B' = (M.submatrix f g) ⊙ lpToMatrix A' := by
      ext i' j'
      have hB_entry := congrFun (congrFun hB (f i')) (g j')
      have hA_entry : lpToMatrix A (f i') (g j') = lpToMatrix A' i' j' := by
        simp only [lpToMatrix_apply, A, ContinuousLinearMap.comp_apply,
          projLp_lpBasisVec_apply]
        have hproj := projLp_comp_extLp f (A' (lpBasisVec 𝕜 n' j'))
        exact congrFun (congrArg Subtype.val hproj) i'
      have hB'_entry : lpToMatrix B' i' j' = lpToMatrix B (f i') (g j') := by
        simp only [B', lpToMatrix_apply, ContinuousLinearMap.comp_apply, extLp_lpBasisVec]
        rfl
      rw [hB'_entry, hB_entry, hadamard_apply, hA_entry, hadamard_apply, submatrix_apply]
    have hB'_norm : ‖B'‖ ≤ ‖B‖ := by
      calc ‖B'‖
          ≤ ‖projLp 𝕜 f‖ * ‖B.comp (extLp 𝕜 g)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖B‖ * ‖extLp 𝕜 g‖) :=
            mul_le_mul (norm_projLp_le f) (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖B‖ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_extLp_le g) (norm_nonneg _)) zero_le_one
        _ = ‖B‖ := by ring
    exact
      (iInf_le
        (fun x : { S : lp (fun _ : n' ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m' ↦ 𝕜) 2 //
          lpToMatrix S = (M.submatrix f g) ⊙ lpToMatrix A' } ↦ (‖x.1‖₊ : ℝ≥0∞))
        ⟨B', hB'_mat⟩).trans (by exact_mod_cast hB'_norm)
  calc matrixLpOpENorm ((M.submatrix f g) ⊙ lpToMatrix A') / (‖A'‖₊ : ℝ≥0∞)
      ≤ matrixLpOpENorm (M ⊙ lpToMatrix A) / (‖A‖₊ : ℝ≥0∞) := by
        rw [hnorm_eq]
        exact ENNReal.div_le_div_right hop_le _
    _ ≤ M.lpSchurMultiplierENorm :=
        le_iSup₂ (f := fun (A : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2)
          (_ : A ≠ 0) ↦ matrixLpOpENorm (M ⊙ lpToMatrix A) / (‖A‖₊ : ℝ≥0∞)) A hA_ne

/-- **Injective submatrix compression monotonicity** for injective maps `f : m' → m` and
`g : n' → n`: `(M.submatrix f g).lpSchurMultiplierENorm ≤ M.lpSchurMultiplierENorm`. -/
theorem lpSchurMultiplierENorm_submatrix_of_injective {𝕜 m n m' n' : Type*} [RCLike 𝕜]
    (M : Matrix m n 𝕜) {f : m' → m} {g : n' → n} (hf : Function.Injective f)
    (hg : Function.Injective g) :
    (M.submatrix f g).lpSchurMultiplierENorm ≤ M.lpSchurMultiplierENorm :=
  lpSchurMultiplierENorm_submatrix_embedding_le M ⟨f, hf⟩ ⟨g, hg⟩

private def lpEquivEuclidean (𝕜 α : Type*) [RCLike 𝕜] [Fintype α] :
    lp (fun _ : α ↦ 𝕜) 2 ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 α where
  toFun x := WithLp.toLp 2 fun i ↦ x i
  invFun y := ⟨fun i ↦ y.ofLp i, Memℓp.all _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext; rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, lp_two_norm_sq, tsum_fintype]
    rfl

private def matrixToLpCLM {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (N : Matrix m n 𝕜) : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2 :=
  (lpEquivEuclidean 𝕜 m).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap N.toEuclideanLin).comp
      (lpEquivEuclidean 𝕜 n).toLinearIsometry.toContinuousLinearMap)

private lemma lpToMatrix_matrixToLpCLM {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (N : Matrix m n 𝕜) :
    lpToMatrix (matrixToLpCLM N) = N := by
  ext i j
  rw [lpToMatrix_apply, lpBasisVec_eq_single]
  change (N.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1))).ofLp i = N i j
  simp [toLpLin_apply, mulVec_single]

private lemma norm_matrixToLpCLM {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (N : Matrix m n 𝕜) :
    ‖matrixToLpCLM N‖ = ‖N‖ := by
  rw [l2_opNorm_def N]
  refine le_antisymm ?_ ?_
  · refine (matrixToLpCLM N).opNorm_le_bound
      (norm_nonneg (LinearMap.toContinuousLinearMap N.toEuclideanLin)) fun x ↦ ?_
    calc ‖matrixToLpCLM N x‖
        = ‖(LinearMap.toContinuousLinearMap N.toEuclideanLin) (lpEquivEuclidean 𝕜 n x)‖ := by
          simp [matrixToLpCLM]
      _ ≤ ‖LinearMap.toContinuousLinearMap N.toEuclideanLin‖ * ‖lpEquivEuclidean 𝕜 n x‖ :=
          (LinearMap.toContinuousLinearMap N.toEuclideanLin).le_opNorm _
      _ = ‖LinearMap.toContinuousLinearMap N.toEuclideanLin‖ * ‖x‖ := by
          rw [LinearIsometryEquiv.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (matrixToLpCLM N)) fun y ↦ ?_
    have heq : (LinearMap.toContinuousLinearMap N.toEuclideanLin) y =
        lpEquivEuclidean 𝕜 m (matrixToLpCLM N ((lpEquivEuclidean 𝕜 n).symm y)) := by
      simp [matrixToLpCLM]
    calc ‖(LinearMap.toContinuousLinearMap N.toEuclideanLin) y‖
        = ‖matrixToLpCLM N ((lpEquivEuclidean 𝕜 n).symm y)‖ := by
          rw [heq, LinearIsometryEquiv.norm_map]
      _ ≤ ‖matrixToLpCLM N‖ * ‖(lpEquivEuclidean 𝕜 n).symm y‖ := (matrixToLpCLM N).le_opNorm _
      _ = ‖matrixToLpCLM N‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Every matrix on finite index sets `[Finite m] [Finite n]` is an `ℓ²` Schur multiplier. -/
theorem isLpSchurMultiplier_of_finite {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    (M : Matrix m n 𝕜) :
    M.IsLpSchurMultiplier := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  classical
  exact fun A ↦ ⟨matrixToLpCLM (M ⊙ lpToMatrix A), lpToMatrix_matrixToLpCLM _⟩

/-- On finite index sets `[Fintype m] [Fintype n] [DecidableEq n]`, the operator norm of the `ℓ²`
Schur multiplier `hM.toCLM` equals `M.schurMultiplierNorm`. -/
theorem norm_toCLM_eq_schurMultiplierNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n 𝕜) (hM : M.IsLpSchurMultiplier) :
    ‖hM.toCLM‖ = M.schurMultiplierNorm := by
  have hT_eq (T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :
      T = matrixToLpCLM (lpToMatrix T) :=
    lpToMatrix_injective (lpToMatrix_matrixToLpCLM (lpToMatrix T)).symm
  refine le_antisymm ?_ ?_
  · refine hM.toCLM.opNorm_le_bound M.schurMultiplierNorm_nonneg fun A ↦ ?_
    have h1 : hM.toCLM A = matrixToLpCLM (M ⊙ lpToMatrix A) := by
      rw [hT_eq (hM.toCLM A), hM.lpToMatrix_toCLM]
    have h2 : ‖A‖ = ‖lpToMatrix A‖ := by
      conv_lhs => rw [hT_eq A, norm_matrixToLpCLM]
    rw [h1, norm_matrixToLpCLM, h2]
    exact l2_opNorm_hadamard_le_schurMultiplierNorm_mul M (lpToMatrix A)
  · refine (schurMultiplierNorm_le_iff_mul M (norm_nonneg hM.toCLM)).mpr fun B ↦ ?_
    have hMB : matrixToLpCLM (M ⊙ B) = hM.toCLM (matrixToLpCLM B) := by
      apply lpToMatrix_injective
      rw [lpToMatrix_matrixToLpCLM, hM.lpToMatrix_toCLM, lpToMatrix_matrixToLpCLM]
    rw [← norm_matrixToLpCLM (M ⊙ B), hMB, ← norm_matrixToLpCLM B]
    exact hM.toCLM.le_opNorm (matrixToLpCLM B)

/-- **Finite-matrix agreement**: on `[Fintype m] [Fintype n] [DecidableEq n]`, the extended `ℓ²`
Schur multiplier norm coincides with `ENNReal.ofReal M.schurMultiplierNorm`. -/
theorem lpSchurMultiplierENorm_eq_ofReal_schurMultiplierNorm {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) :
    M.lpSchurMultiplierENorm = ENNReal.ofReal M.schurMultiplierNorm := by
  have hM := isLpSchurMultiplier_of_finite M
  rw [hM.lpSchurMultiplierENorm_eq, ENNReal.coe_nnreal_eq, coe_nnNorm,
    norm_toCLM_eq_schurMultiplierNorm M hM]

end SubmatrixAndFintype

/-! ### 4. Livshits's Contractive Idempotent Characterization on $\mathcal{B}(\ell^2)$ -/

section LivshitsLp

private def lpRestrictSetFun (𝕜 : Type*) [RCLike 𝕜] {α : Type*} (U : Set α)
    (x : α → 𝕜) (k : α) : 𝕜 := by
  classical
  exact if k ∈ U then x k else 0

private def lpRestrictSet (𝕜 : Type*) [RCLike 𝕜] {α : Type*} (U : Set α) :
    lp (fun _ : α ↦ 𝕜) 2 →L[𝕜] lp (fun _ : α ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨lpRestrictSetFun 𝕜 U x,
        (lp.memℓp x).mono' fun k ↦ by
          classical
          change ‖lpRestrictSetFun 𝕜 U x k‖ ≤ ‖x k‖
          simp only [lpRestrictSetFun]
          split_ifs <;> simp⟩
      map_add' := fun x y ↦ by
        classical
        ext k
        change lpRestrictSetFun 𝕜 U (x + y) k = lpRestrictSetFun 𝕜 U x k + lpRestrictSetFun 𝕜 U y k
        simp only [Pi.add_apply, lpRestrictSetFun]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        classical
        ext k
        change lpRestrictSetFun 𝕜 U (c • x) k = c • lpRestrictSetFun 𝕜 U x k
        simp only [Pi.smul_apply, lpRestrictSetFun]
        split_ifs <;> simp }
    1
    (fun x ↦ by
      classical
      rw [one_mul]
      refine lp_two_norm_le_of_forall_finset _ (norm_nonneg x) fun s ↦ ?_
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (lp_two_sum_sq_le x s)
      change ‖lpRestrictSetFun 𝕜 U x k‖ ^ 2 ≤ ‖x k‖ ^ 2
      simp only [lpRestrictSetFun]
      split_ifs <;> simp)

private lemma sum_norm_sq_lpRestrictSet_le {𝕜 α ι : Type*} [RCLike 𝕜]
    {C : ι → Set α} (hC : Pairwise (Disjoint on C))
    (x : lp (fun _ : α ↦ 𝕜) 2) (F : Finset ι) :
    ∑ a ∈ F, ‖lpRestrictSet 𝕜 (C a) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have hterm (a : ι) :
      ‖lpRestrictSet 𝕜 (C a) x‖ ^ 2 = ∑' j : α, ‖lpRestrictSetFun 𝕜 (C a) x j‖ ^ 2 := by
    rw [lp_two_norm_sq]
    rfl
  have hsumm (a : ι) : Summable fun j : α ↦ ‖lpRestrictSetFun 𝕜 (C a) x j‖ ^ 2 := by
    have h := (lp.memℓp (lpRestrictSet 𝕜 (C a) x)).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    change Summable fun j : α ↦ ‖lpRestrictSetFun 𝕜 (C a) x j‖ ^ (2 : ℝ≥0∞).toReal at h
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hsumm_x : Summable fun j : α ↦ ‖x j‖ ^ 2 := by
    have h := (lp.memℓp x).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Summable.tsum_finsetSum fun a _ ↦ hsumm a,
    lp_two_norm_sq]
  refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_sum fun a _ ↦ hsumm a) hsumm_x
  by_cases hex : ∃ a ∈ F, j ∈ C a
  · obtain ⟨a₀, ha₀F, hj₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · simp [lpRestrictSetFun, hj₀]
    · intro a _ hne
      have hj_not : j ∉ C a := fun hja ↦ Set.disjoint_left.mp (hC hne.symm) hj₀ hja
      simp [lpRestrictSetFun, hj_not]
    · exact fun ha₀ ↦ (ha₀ ha₀F).elim
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · positivity
    · intro a haF
      simp [lpRestrictSetFun, hex a haF]

/-- Every blocky matrix `B : Matrix m n 𝕜` over arbitrary (possibly infinite) index sets `m, n` is a
contractive `ℓ²` Schur multiplier: for every `T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2`,
there exists `T_B` with `lpToMatrix T_B = B ⊙ lpToMatrix T` and `‖T_B‖ ≤ ‖T‖`. -/
theorem exists_lpToMatrix_hadamard_of_isBlocky {𝕜 m n : Type*} [RCLike 𝕜] {B : Matrix m n 𝕜}
    (hB : B.IsBlocky) (T : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2) :
    ∃ T_B : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2,
      lpToMatrix T_B = B ⊙ lpToMatrix T ∧ ‖T_B‖ ≤ ‖T‖ := by
  classical
  obtain ⟨h01, ι, S, C, hS, hC, hiff⟩ :=
    (isBlocky_iff_exists_disjoint_set_rectangles B).mp hB
  let yFun (x : lp (fun _ : n ↦ 𝕜) 2) (i : m) : 𝕜 :=
    if hi : ∃ a : ι, i ∈ S a then (T (lpRestrictSet 𝕜 (C (Classical.choose hi)) x)) i else 0
  have hy_bound (x : lp (fun _ : n ↦ 𝕜) 2) (K : Finset m) :
      ∑ i ∈ K, ‖yFun x i‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
    let K₁ : Finset m := K.filter fun i ↦ ∃ a : ι, i ∈ S a
    have hK_eq : ∑ i ∈ K, ‖yFun x i‖ ^ 2 = ∑ i ∈ K₁, ‖yFun x i‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : ∃ a : ι, i ∈ S a <;> simp [yFun, hi]
    let blkOf : { i : m // i ∈ K₁ } → ι :=
      fun i ↦ Classical.choose (Finset.mem_filter.mp i.2).2
    let F : Finset ι := Finset.univ.image blkOf
    have hattach : ∑ i ∈ K₁, ‖yFun x i‖ ^ 2 =
        ∑ p ∈ Finset.univ, ‖(T (lpRestrictSet 𝕜 (C (blkOf p)) x)) p.1‖ ^ 2 := by
      rw [← Finset.sum_attach K₁]
      refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      have hex : ∃ a : ι, i ∈ S a := (Finset.mem_filter.mp hi).2
      simp [yFun, hex, blkOf]
    have hfiber :
        ∑ p ∈ (Finset.univ : Finset { i : m // i ∈ K₁ }),
            ‖(T (lpRestrictSet 𝕜 (C (blkOf p)) x)) p.1‖ ^ 2 =
          ∑ a ∈ F, ∑ p ∈ Finset.univ with blkOf p = a,
            ‖(T (lpRestrictSet 𝕜 (C a) x)) p.1‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := blkOf) (t := F)
        (fun p _ ↦ Finset.mem_image_of_mem blkOf (Finset.mem_univ p))]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    have hfiber_le (a : ι) :
        (∑ p ∈ (Finset.univ : Finset { i : m // i ∈ K₁ }) with blkOf p = a,
            ‖(T (lpRestrictSet 𝕜 (C a) x)) p.1‖ ^ 2) ≤
          ‖T‖ ^ 2 * ‖lpRestrictSet 𝕜 (C a) x‖ ^ 2 := by
      let embSub : { i : m // i ∈ K₁ } ↪ m := ⟨Subtype.val, Subtype.val_injective⟩
      let Fa := (Finset.univ : Finset { i : m // i ∈ K₁ }).filter fun p ↦ blkOf p = a
      have hmap :
          (∑ p ∈ Fa, ‖(T (lpRestrictSet 𝕜 (C a) x)) p.1‖ ^ 2) =
            ∑ i ∈ Fa.map embSub, ‖(T (lpRestrictSet 𝕜 (C a) x)) i‖ ^ 2 :=
        (Finset.sum_map Fa embSub (fun i ↦ ‖(T (lpRestrictSet 𝕜 (C a) x)) i‖ ^ 2)).symm
      calc ∑ p ∈ Fa, ‖(T (lpRestrictSet 𝕜 (C a) x)) p.1‖ ^ 2
          = ∑ i ∈ Fa.map embSub, ‖(T (lpRestrictSet 𝕜 (C a) x)) i‖ ^ 2 := hmap
        _ ≤ ‖T (lpRestrictSet 𝕜 (C a) x)‖ ^ 2 :=
            lp_two_sum_sq_le (T (lpRestrictSet 𝕜 (C a) x)) _
        _ ≤ (‖T‖ * ‖lpRestrictSet 𝕜 (C a) x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
        _ = ‖T‖ ^ 2 * ‖lpRestrictSet 𝕜 (C a) x‖ ^ 2 := mul_pow _ _ 2
    rw [hK_eq, hattach, hfiber]
    calc ∑ a ∈ F, ∑ p ∈ Finset.univ with blkOf p = a,
            ‖(T (lpRestrictSet 𝕜 (C a) x)) p.1‖ ^ 2
        ≤ ∑ a ∈ F, ‖T‖ ^ 2 * ‖lpRestrictSet 𝕜 (C a) x‖ ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ hfiber_le a
      _ = ‖T‖ ^ 2 * ∑ a ∈ F, ‖lpRestrictSet 𝕜 (C a) x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_norm_sq_lpRestrictSet_le hC x F) (sq_nonneg _)
      _ = (‖T‖ * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm
  let T_B : lp (fun _ : n ↦ 𝕜) 2 →L[𝕜] lp (fun _ : m ↦ 𝕜) 2 :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨yFun x, memℓp_two_of_forall_finset (hy_bound x)⟩
        map_add' := fun x₁ x₂ ↦ by
          ext i
          change yFun (x₁ + x₂) i = yFun x₁ i + yFun x₂ i
          simp only [yFun]
          split_ifs <;> simp
        map_smul' := fun c x ↦ by
          ext i
          change yFun (c • x) i = c • yFun x i
          simp only [yFun]
          split_ifs <;> simp }
      ‖T‖
      (fun x ↦ lp_two_norm_le_of_forall_finset _ (mul_nonneg (norm_nonneg T) (norm_nonneg x))
        (hy_bound x))
  refine ⟨T_B, ?_, LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _⟩
  ext i j
  change yFun (lpBasisVec 𝕜 n j) i = B i j * (T (lpBasisVec 𝕜 n j)) i
  dsimp only [yFun]
  by_cases hi : ∃ a : ι, i ∈ S a
  · simp only [hi, ↓reduceDIte]
    set a₀ : ι := Classical.choose hi
    have hi_a₀ : i ∈ S a₀ := Classical.choose_spec hi
    by_cases hj : j ∈ C a₀
    · have hB1 : B i j = 1 := (hiff i j).mpr ⟨a₀, hi_a₀, hj⟩
      have hrest : lpRestrictSet 𝕜 (C a₀) (lpBasisVec 𝕜 n j) = lpBasisVec 𝕜 n j := by
        ext k
        change lpRestrictSetFun 𝕜 (C a₀) (lpBasisVec 𝕜 n j) k = (lpBasisVec 𝕜 n j) k
        rw [lpBasisVec_eq_single]
        simp only [lpRestrictSetFun]
        by_cases hkj : k = j
        · subst hkj; simp [hj]
        · rw [lp.single_apply_ne _ _ _ hkj]; simp
      rw [hB1, one_mul, hrest]
    · have hB0 : B i j = 0 := by
        rcases h01 i j with h0 | h1
        · exact h0
        · obtain ⟨a', hi_a', hj_a'⟩ := (hiff i j).mp h1
          have ha : a₀ = a' := by
            by_contra hne
            exact Set.disjoint_left.mp (hS hne) hi_a₀ hi_a'
          exact (hj (ha ▸ hj_a')).elim
      have hrest : lpRestrictSet 𝕜 (C a₀) (lpBasisVec 𝕜 n j) = 0 := by
        ext k
        change lpRestrictSetFun 𝕜 (C a₀) (lpBasisVec 𝕜 n j) k = 0
        rw [lpBasisVec_eq_single]
        simp only [lpRestrictSetFun]
        by_cases hkj : k = j
        · subst hkj; simp [hj]
        · rw [lp.single_apply_ne _ _ _ hkj]; simp
      rw [hB0, zero_mul, hrest, map_zero, lp.coeFn_zero, Pi.zero_apply]
  · simp only [hi, ↓reduceDIte]
    have hB0 : B i j = 0 := by
      rcases h01 i j with h0 | h1
      · exact h0
      · obtain ⟨a', hi_a', _⟩ := (hiff i j).mp h1
        exact (hi ⟨a', hi_a'⟩).elim
    rw [hB0, zero_mul]

/-- Every blocky matrix `B : Matrix m n 𝕜` over arbitrary index sets `m, n` is an `ℓ²` Schur
multiplier. -/
theorem isLpSchurMultiplier_of_isBlocky {𝕜 m n : Type*} [RCLike 𝕜] {B : Matrix m n 𝕜}
    (hB : B.IsBlocky) :
    B.IsLpSchurMultiplier :=
  fun T ↦ let ⟨T_B, hmat, _⟩ := exists_lpToMatrix_hadamard_of_isBlocky hB T; ⟨T_B, hmat⟩

/-- Every blocky matrix `B : Matrix m n 𝕜` over arbitrary index sets `m, n` has extended `ℓ²`
Schur multiplier norm `B.lpSchurMultiplierENorm ≤ 1`
(and `‖(isLpSchurMultiplier_of_isBlocky hB).toCLM‖ ≤ 1`). -/
theorem lpSchurMultiplierENorm_of_isBlocky_le_one {𝕜 m n : Type*} [RCLike 𝕜] {B : Matrix m n 𝕜}
    (hB : B.IsBlocky) :
    B.lpSchurMultiplierENorm ≤ 1 := by
  have hM := isLpSchurMultiplier_of_isBlocky hB
  rw [hM.lpSchurMultiplierENorm_eq]
  have hop : ‖hM.toCLM‖ ≤ 1 := by
    refine hM.toCLM.opNorm_le_bound zero_le_one fun T ↦ ?_
    obtain ⟨T_B, hmat, hnorm⟩ := exists_lpToMatrix_hadamard_of_isBlocky hB T
    have heq : hM.toCLM T = T_B := lpToMatrix_injective ((hM.lpToMatrix_toCLM T).trans hmat.symm)
    rw [heq, one_mul]
    exact hnorm
  exact_mod_cast hop

/-- Every nonzero blocky matrix `B : Matrix m n 𝕜` over arbitrary index sets `m, n` has extended
`ℓ²` Schur multiplier norm equal to `1`. -/
theorem lpSchurMultiplierENorm_of_isBlocky_eq_one {𝕜 m n : Type*} [RCLike 𝕜] {B : Matrix m n 𝕜}
    (hB : B.IsBlocky) (hne : B ≠ 0) :
    B.lpSchurMultiplierENorm = 1 := by
  refine le_antisymm (lpSchurMultiplierENorm_of_isBlocky_le_one hB) ?_
  have hex : ∃ i j, B i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have h1 : B i₀ j₀ = 1 := (hB.zero_or_one i₀ j₀).resolve_left hij₀
  simpa [h1] using enorm_entry_le_lpSchurMultiplierENorm B i₀ j₀

/-- **Converse of Livshits's theorem on `B(ℓ²)`**: for arbitrary (possibly infinite) index sets
`m, n`, if a `{0, 1}`-valued matrix `A : Matrix m n 𝕜` satisfies `A.lpSchurMultiplierENorm ≤ 1`,
then `A` is blocky. -/
theorem isBlocky_of_lpSchurMultiplierENorm_le_one {𝕜 m n : Type*} [RCLike 𝕜] {A : Matrix m n 𝕜}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hnorm : A.lpSchurMultiplierENorm ≤ 1) :
    A.IsBlocky := by
  rw [isBlocky_iff_not_exists_corner (one_ne_zero : (1 : 𝕜) ≠ 0)]
  refine ⟨h01, ?_⟩
  rintro ⟨i₁, i₂, j₁, j₂, h₁₁, h₁₂, h₂₁, h₂₂⟩
  have hi_ne : i₂ ≠ i₁ := by
    rintro rfl
    exact one_ne_zero (h₁₂.symm.trans h₂₂)
  have hj_ne : j₁ ≠ j₂ := by
    rintro rfl
    exact one_ne_zero (h₂₁.symm.trans h₂₂)
  let f : Fin 2 → m := ![i₂, i₁]
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f, hi_ne.symm]
  let g : Fin 2 → n := ![j₁, j₂]
  have hg : Function.Injective g := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [g, hj_ne.symm]
  have hsub_eq : A.submatrix f g = livshitsCornerMatrix 𝕜 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [f, g, h₁₁, h₁₂, h₂₁, h₂₂]
  have hle : (livshitsCornerMatrix 𝕜).lpSchurMultiplierENorm ≤ 1 := by
    rw [← hsub_eq]
    exact (lpSchurMultiplierENorm_submatrix_of_injective A hf hg).trans hnorm
  rw [lpSchurMultiplierENorm_eq_ofReal_schurMultiplierNorm] at hle
  have hgt : 1 < (livshitsCornerMatrix 𝕜).schurMultiplierNorm :=
    one_lt_schurMultiplierNorm_livshitsCornerMatrix
  have hle_real : (livshitsCornerMatrix 𝕜).schurMultiplierNorm ≤ 1 := by
    have h1 : ENNReal.ofReal (livshitsCornerMatrix 𝕜).schurMultiplierNorm ≤ ENNReal.ofReal 1 := by
      simpa using hle
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
  exact not_lt_of_ge hle_real hgt

/-- **Livshits's contractive idempotent equivalence on `B(ℓ²)`**: for arbitrary (possibly infinite)
index sets `m, n`, a `{0, 1}`-valued matrix `A : Matrix m n 𝕜` is blocky if and only if
`A.lpSchurMultiplierENorm ≤ 1`. -/
theorem isBlocky_iff_lpSchurMultiplierENorm_le_one {𝕜 m n : Type*} [RCLike 𝕜] {A : Matrix m n 𝕜}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    A.IsBlocky ↔ A.lpSchurMultiplierENorm ≤ 1 :=
  ⟨lpSchurMultiplierENorm_of_isBlocky_le_one, isBlocky_of_lpSchurMultiplierENorm_le_one h01⟩

/-- **Livshits's contractive idempotent theorem on `B(ℓ²)`**: for arbitrary (possibly infinite)
index sets `m, n`, if a boolean matrix `A : Matrix m n 𝕜` satisfies `A.lpSchurMultiplierENorm ≤ 1`,
then `A` is an `ℓ²` Schur multiplier, `A` is blocky, and either `A = 0` with
`A.lpSchurMultiplierENorm = 0` or `A ≠ 0` is blocky with `A.lpSchurMultiplierENorm = 1`. -/
theorem livshits_contractive_lp {𝕜 m n : Type*} [RCLike 𝕜] {A : Matrix m n 𝕜}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hnorm : A.lpSchurMultiplierENorm ≤ 1) :
    A.IsLpSchurMultiplier ∧ A.IsBlocky ∧
      ((A = 0 ∧ A.lpSchurMultiplierENorm = 0) ∨
        (A ≠ 0 ∧ A.IsBlocky ∧ A.lpSchurMultiplierENorm = 1)) := by
  have hB : A.IsBlocky := isBlocky_of_lpSchurMultiplierENorm_le_one h01 hnorm
  refine ⟨isLpSchurMultiplier_of_isBlocky hB, hB, ?_⟩
  by_cases hA : A = 0
  · exact Or.inl ⟨hA, by simp [hA]⟩
  · exact Or.inr ⟨hA, hB, lpSchurMultiplierENorm_of_isBlocky_eq_one hB hA⟩

end LivshitsLp

/-! ### 5. Infinite Non-Multiplier Boolean Matrix Witness -/

section InfiniteWitness

private lemma schurMultiplierNorm_mul_le_kronecker {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (A₁ : Matrix m₁ n₁ 𝕜) (A₂ : Matrix m₂ n₂ 𝕜) :
    A₁.schurMultiplierNorm * A₂.schurMultiplierNorm ≤ (A₁ ⊗ₖ A₂).schurMultiplierNorm := by
  obtain ⟨B₁, hB₁_le, hB₁_eq⟩ := exists_l2_opNorm_le_one_hadamard_eq_schurMultiplierNorm A₁
  obtain ⟨B₂, hB₂_le, hB₂_eq⟩ := exists_l2_opNorm_le_one_hadamard_eq_schurMultiplierNorm A₂
  have hB_kron : ‖B₁ ⊗ₖ B₂‖ ≤ 1 := by
    rw [l2_opNorm_kronecker]
    exact (mul_le_mul hB₁_le hB₂_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hhad_kron : (A₁ ⊗ₖ A₂) ⊙ (B₁ ⊗ₖ B₂) = (A₁ ⊙ B₁) ⊗ₖ (A₂ ⊙ B₂) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [kroneckerMap_apply]
    ring
  calc A₁.schurMultiplierNorm * A₂.schurMultiplierNorm
      = ‖A₁ ⊙ B₁‖ * ‖A₂ ⊙ B₂‖ := by rw [hB₁_eq, hB₂_eq]
    _ = ‖(A₁ ⊙ B₁) ⊗ₖ (A₂ ⊙ B₂)‖ := (l2_opNorm_kronecker _ _).symm
    _ = ‖(A₁ ⊗ₖ A₂) ⊙ (B₁ ⊗ₖ B₂)‖ := by rw [hhad_kron]
    _ ≤ (A₁ ⊗ₖ A₂).schurMultiplierNorm := l2_opNorm_hadamard_le_schurMultiplierNorm hB_kron

private def finTwoMulPowEquiv (k : ℕ) : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  (@finProdFinEquiv 2 (2 ^ k)).trans (finCongr (by rw [pow_succ']))

private def livshitsTensorPow (𝕜 : Type*) [RCLike 𝕜] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) 𝕜
  | 0 => Matrix.of fun _ _ ↦ 1
  | k + 1 =>
    (livshitsCornerMatrix 𝕜 ⊗ₖ livshitsTensorPow 𝕜 k).submatrix
      (finTwoMulPowEquiv k).symm (finTwoMulPowEquiv k).symm

private lemma livshitsTensorPow_zero_or_one (𝕜 : Type*) [RCLike 𝕜] :
    ∀ (k : ℕ) (i j : Fin (2 ^ k)),
      livshitsTensorPow 𝕜 k i j = 0 ∨ livshitsTensorPow 𝕜 k i j = 1
  | 0, _, _ => Or.inr rfl
  | k + 1, i, j => by
    unfold livshitsTensorPow
    rw [submatrix_apply, kroneckerMap_apply]
    set p := (finTwoMulPowEquiv k).symm i
    set q := (finTwoMulPowEquiv k).symm j
    have h1 : livshitsCornerMatrix 𝕜 p.1 q.1 = 0 ∨ livshitsCornerMatrix 𝕜 p.1 q.1 = 1 := by
      rcases p with ⟨a, _⟩
      rcases q with ⟨b, _⟩
      fin_cases a <;> fin_cases b <;> simp [livshitsCornerMatrix_apply]
    have h2 := livshitsTensorPow_zero_or_one 𝕜 k p.2 q.2
    rcases h1 with h10 | h11 <;> rcases h2 with h20 | h21
    · exact Or.inl (by rw [h10, zero_mul])
    · exact Or.inl (by rw [h10, zero_mul])
    · exact Or.inl (by rw [h11, h20, mul_zero])
    · exact Or.inr (by rw [h11, h21, one_mul])

private lemma pow_le_schurMultiplierNorm_livshitsTensorPow (𝕜 : Type*) [RCLike 𝕜] :
    ∀ k : ℕ, (2 / Real.sqrt 3) ^ k ≤ (livshitsTensorPow 𝕜 k).schurMultiplierNorm
  | 0 => by
    have h1 : (livshitsTensorPow 𝕜 0).schurMultiplierNorm = 1 :=
      schurMultiplierNorm_of_const_one (𝕜 := 𝕜) (m := Fin (2 ^ 0)) (n := Fin (2 ^ 0))
    simp [h1]
  | k + 1 => by
    unfold livshitsTensorPow
    rw [schurMultiplierNorm_submatrix_of_surjective _ (finTwoMulPowEquiv k).symm.surjective
      (finTwoMulPowEquiv k).symm.surjective, pow_succ']
    have hc : 2 / Real.sqrt 3 ≤ (livshitsCornerMatrix 𝕜).schurMultiplierNorm :=
      two_div_sqrt_three_le_schurMultiplierNorm_livshitsCornerMatrix
    have hk := pow_le_schurMultiplierNorm_livshitsTensorPow 𝕜 k
    exact (mul_le_mul hc hk (by positivity) (schurMultiplierNorm_nonneg _)).trans
      (schurMultiplierNorm_mul_le_kronecker _ _)

/-- **Existence of an infinite boolean matrix that is not an `ℓ²` Schur multiplier**: over any
`[RCLike 𝕜]`, there exists a `{0, 1}`-valued matrix `M : Matrix ℕ ℕ 𝕜` satisfying
`¬ M.IsLpSchurMultiplier` and `M.lpSchurMultiplierENorm = ⊤`. -/
theorem exists_infinite_boolean_not_isLpSchurMultiplier (𝕜 : Type*) [RCLike 𝕜] :
    ∃ M : Matrix ℕ ℕ 𝕜,
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      ¬ M.IsLpSchurMultiplier ∧
      M.lpSchurMultiplierENorm = ⊤ := by
  classical
  have hdyadic_unique {k₁ k₂ : ℕ} {u₁ : Fin (2 ^ k₁)} {u₂ : Fin (2 ^ k₂)}
      (heq : 2 ^ k₁ + u₁.1 = 2 ^ k₂ + u₂.1) : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have h1 : 2 ^ k₁ + u₁.1 < 2 ^ (k₁ + 1) := by
        rw [Nat.pow_succ']
        have := u₁.isLt
        omega
      have h2 : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
      omega
    · rfl
    · have h1 : 2 ^ k₂ + u₂.1 < 2 ^ (k₂ + 1) := by
        rw [Nat.pow_succ']
        have := u₂.isLt
        omega
      have h2 : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega) hgt
      omega
  have hblock_val {k₁ k₂ : ℕ} {u₁ v₁ : Fin (2 ^ k₁)} {u₂ v₂ : Fin (2 ^ k₂)}
      (hu : 2 ^ k₁ + u₁.1 = 2 ^ k₂ + u₂.1) (hv : 2 ^ k₁ + v₁.1 = 2 ^ k₂ + v₂.1) :
      livshitsTensorPow 𝕜 k₂ u₂ v₂ = livshitsTensorPow 𝕜 k₁ u₁ v₁ := by
    have hk : k₁ = k₂ := hdyadic_unique hu
    subst hk
    have hu' : u₁ = u₂ := Fin.ext (Nat.add_left_cancel hu)
    have hv' : v₁ = v₂ := Fin.ext (Nat.add_left_cancel hv)
    rw [hu', hv']
  let M : Matrix ℕ ℕ 𝕜 := Matrix.of fun i j ↦
    if h : ∃ (k : ℕ) (u v : Fin (2 ^ k)), i = 2 ^ k + u.1 ∧ j = 2 ^ k + v.1 then
      let k := Classical.choose h
      let uv := Classical.choose_spec h
      let u := Classical.choose uv
      let vspec := Classical.choose_spec uv
      let v := Classical.choose vspec
      livshitsTensorPow 𝕜 k u v
    else 0
  have hM01 (i j : ℕ) : M i j = 0 ∨ M i j = 1 := by
    dsimp only [M, of_apply]
    split_ifs with h
    · exact livshitsTensorPow_zero_or_one 𝕜 _ _ _
    · exact Or.inl rfl
  have hM_top : M.lpSchurMultiplierENorm = ⊤ := by
    by_contra hne_top
    let C : ℝ := M.lpSchurMultiplierENorm.toReal
    have hr_gt1 : 1 < 2 / Real.sqrt 3 := by
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hlt2 : Real.sqrt 3 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [one_lt_div hpos]
    set δ : ℝ := 2 / Real.sqrt 3 - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hr_gt1
    obtain ⟨k, hk⟩ := exists_nat_gt (C / δ)
    have hk_gt : C < (2 / Real.sqrt 3) ^ k := by
      have h1 : C < k * δ := (div_lt_iff₀ hδ_pos).mp hk
      have h2 : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := one_add_mul_le_pow (by linarith) k
      have h3 : 1 + δ = 2 / Real.sqrt 3 := by ring
      rw [h3] at h2
      linarith
    let emb : Fin (2 ^ k) → ℕ := fun u ↦ 2 ^ k + u.1
    have hemb : Function.Injective emb := fun u v huv ↦ Fin.ext (Nat.add_left_cancel huv)
    have hsub : M.submatrix emb emb = livshitsTensorPow 𝕜 k := by
      ext u v
      dsimp only [submatrix_apply, emb, M, of_apply]
      have hex : ∃ (k' : ℕ) (u' v' : Fin (2 ^ k')),
          2 ^ k + u.1 = 2 ^ k' + u'.1 ∧ 2 ^ k + v.1 = 2 ^ k' + v'.1 :=
        ⟨k, u, v, rfl, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact hblock_val
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).1
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2
    have hle_M : (livshitsTensorPow 𝕜 k).lpSchurMultiplierENorm ≤ M.lpSchurMultiplierENorm := by
      rw [← hsub]
      exact lpSchurMultiplierENorm_submatrix_of_injective M hemb hemb
    rw [lpSchurMultiplierENorm_eq_ofReal_schurMultiplierNorm] at hle_M
    have hpow_le : ENNReal.ofReal ((2 / Real.sqrt 3) ^ k) ≤ M.lpSchurMultiplierENorm :=
      (ENNReal.ofReal_le_ofReal (pow_le_schurMultiplierNorm_livshitsTensorPow 𝕜 k)).trans hle_M
    have hC_eq : ENNReal.ofReal C = M.lpSchurMultiplierENorm := ENNReal.ofReal_toReal hne_top
    rw [← hC_eq] at hpow_le
    have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
    have hpow_le_C : (2 / Real.sqrt 3) ^ k ≤ C :=
      (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hpow_le
    exact not_lt_of_ge hpow_le_C hk_gt
  refine ⟨M, hM01, ?_, hM_top⟩
  intro hM_mult
  have hlt := (isLpSchurMultiplier_iff_lpSchurMultiplierENorm_lt_top M).mp hM_mult
  rw [hM_top] at hlt
  exact lt_irrefl ⊤ hlt

end InfiniteWitness

end

end Matrix
