module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Casselman–Shalika Spherical Whittaker Formula and the Mirabolic Kirillov $L^2$-Bound

Algebraic and analytic foundations of the Casselman–Shalika spherical Whittaker formula on
$\mathrm{GL}_{n+1}(F_v)$, the mirabolic Iwasawa modular-weight cancellation, division-free
Gelfand–Tsetlin / Pieri branching Schur polynomials, single-row hook evaluations, and the local
unitary Kirillov $L^2$-bound (Casselman–Shalika 1980, Theorem 5.4, and Jacquet–Shalika 1981,
§2.3–§2.5):

* **Dominant and effective coweights, mirabolic torus embedding, and single-row hooks**:
  `AutomorphicForm.IsDominantCoweight`, `AutomorphicForm.IsEffectiveCoweight`,
  `AutomorphicForm.EffectiveCoweight`, `AutomorphicForm.mirabolicTorusEmbed`,
  `AutomorphicForm.hookCoweight`, `AutomorphicForm.hookEffectiveCoweight`, monotonicity equivalence
  `AutomorphicForm.antitone_mirabolicEmbed_iff`, and mirabolic hook realization
  `AutomorphicForm.hookCoweight_eq_mirabolicEmbed`.
* **Weyl vector pairing and exact mirabolic modular-weight cancellation**:
  `AutomorphicForm.coweightDeg`, `AutomorphicForm.twoRhoWeight`, the fundamental Weyl shift
  `AutomorphicForm.twoRhoWeight_mirabolicEmbed`, and the real modular Jacobian cancellation
  `AutomorphicForm.mirabolic_modular_cancellation`.
* **Gelfand–Tsetlin branching Schur polynomials**: `AutomorphicForm.Interlaces`,
  `AutomorphicForm.interlacingFinset`, division-free recursive `AutomorphicForm.coweightSchur`,
  unit normalization `AutomorphicForm.coweightSchur_zero_coweight`, single-row hook complete
  homogeneous recursion `AutomorphicForm.coweightSchur_hookCoweight_succ`, and polynomial
  pattern-count bound `AutomorphicForm.norm_coweightSchur_le`.
* **Casselman–Shalika spherical Whittaker function and mirabolic Kirillov $L^2$-space**:
  `AutomorphicForm.casselmanShalikaVal`, `AutomorphicForm.UnramifiedMirabolicKirillovSpace`,
  `AutomorphicForm.kirillovNormSq`, and the headline Bessel $L^2$-inequalities
  `AutomorphicForm.summable_hook_coweightSchur_of_kirillovSpace` and
  `AutomorphicForm.tsum_hook_coweightSchur_le_kirillovNormSq`.
* **Sub-$\sqrt{q}$ Kirillov producers, concrete witnesses, and $\mathrm{GL}_2$ sharpness**:
  `AutomorphicForm.mkMirabolicKirillovSpaceOfNormLtSqrt`, tempered Kirillov spaces on
  $\mathrm{GL}_2$ and $\mathrm{GL}_3$, non-tempered complementary-series space
  `AutomorphicForm.gl2ComplementarySeriesKirillovSpace`, and divergence at the trivial
  representation `AutomorphicForm.not_kirillov_l2_gl2_trivial_rep`.

## Main declarations

- `AutomorphicForm.IsDominantCoweight`, `AutomorphicForm.IsEffectiveCoweight`,
  `AutomorphicForm.EffectiveCoweight`, `AutomorphicForm.effectiveCoweightEquivSubtype`
- `AutomorphicForm.mirabolicTorusEmbed`, `AutomorphicForm.antitone_mirabolicEmbed_iff`,
  `AutomorphicForm.hookCoweight`, `AutomorphicForm.antitone_hookCoweight`,
  `AutomorphicForm.hookCoweight_succ_eq_mirabolicEmbed`,
  `AutomorphicForm.hookCoweight_eq_mirabolicEmbed`, `AutomorphicForm.hookEffectiveCoweight`
- `AutomorphicForm.coweightDeg`, `AutomorphicForm.twoRhoWeight`,
  `AutomorphicForm.twoRhoWeight_mirabolicEmbed`, `AutomorphicForm.mirabolic_modular_cancellation`
- `AutomorphicForm.Interlaces`, `AutomorphicForm.interlacingFinset`,
  `AutomorphicForm.coweightSchur`, `AutomorphicForm.coweightSchur_zero_coweight`,
  `AutomorphicForm.coweightSchur_hookCoweight_zero`,
  `AutomorphicForm.coweightSchur_hookCoweight_succ`, `AutomorphicForm.norm_coweightSchur_le`
- `AutomorphicForm.casselmanShalikaVal`, `AutomorphicForm.UnramifiedMirabolicKirillovSpace`,
  `AutomorphicForm.kirillovNormSq`,
  `AutomorphicForm.kirillovSummand_eq_norm_coweightSchur_sq_div`,
  `AutomorphicForm.summable_hook_coweightSchur_of_kirillovSpace`,
  `AutomorphicForm.tsum_hook_coweightSchur_le_kirillovNormSq`
- `AutomorphicForm.mkMirabolicKirillovSpaceOfNormLtSqrt`,
  `AutomorphicForm.mkTemperedMirabolicKirillovSpace`, `AutomorphicForm.gl2TemperedKirillovSpace`,
  `AutomorphicForm.gl3TemperedKirillovSpace`,
  `AutomorphicForm.gl2ComplementarySeriesKirillovSpace`,
  `AutomorphicForm.not_kirillov_l2_gl2_trivial_rep`,
  `AutomorphicForm.isEmpty_kirillovSpace_gl2_trivial_rep`
-/

@[expose] public section

open Finset

namespace AutomorphicForm

/-! ### 1. Dominant Coweights, Mirabolic Torus Embedding, and Single-Row Hooks -/

section CoweightsAndMirabolic

/-- Dominant coweight condition $\lambda_0 \ge \dots \ge \lambda_{n-1}$ on $\mathbb{Z}^n$. -/
def IsDominantCoweight (n : ℕ) (lam : Fin n → ℤ) : Prop :=
  Antitone lam

/-- Unfolding formula for `AutomorphicForm.IsDominantCoweight`. -/
lemma isDominantCoweight_def (n : ℕ) (lam : Fin n → ℤ) :
    IsDominantCoweight n lam = Antitone lam := rfl

/-- Characterization of `AutomorphicForm.IsDominantCoweight` by `Antitone`. -/
@[simp]
lemma isDominantCoweight_iff {n : ℕ} {lam : Fin n → ℤ} :
    IsDominantCoweight n lam ↔ Antitone lam := Iff.rfl

/-- Computable decidability of `AutomorphicForm.IsDominantCoweight`. -/
scoped instance instDecidableIsDominantCoweight (n : ℕ) (lam : Fin n → ℤ) :
    Decidable (IsDominantCoweight n lam) :=
  decidable_of_iff (∀ i j : Fin n, i ≤ j → lam j ≤ lam i)
    ⟨fun h _ _ hab ↦ h _ _ hab, fun h _i _j hij ↦ h hij⟩

/-- Effective dominant coweight condition $\lambda_0 \ge \dots \ge \lambda_{n-1} \ge 0$ on
$\mathbb{Z}^n$. -/
def IsEffectiveCoweight (n : ℕ) (lam : Fin n → ℤ) : Prop :=
  Antitone lam ∧ ∀ i : Fin n, 0 ≤ lam i

/-- Unfolding formula for `AutomorphicForm.IsEffectiveCoweight`. -/
lemma isEffectiveCoweight_def (n : ℕ) (lam : Fin n → ℤ) :
    IsEffectiveCoweight n lam = (Antitone lam ∧ ∀ i : Fin n, 0 ≤ lam i) := rfl

/-- Characterization of `AutomorphicForm.IsEffectiveCoweight`. -/
@[simp]
lemma isEffectiveCoweight_iff {n : ℕ} {lam : Fin n → ℤ} :
    IsEffectiveCoweight n lam ↔ Antitone lam ∧ ∀ i : Fin n, 0 ≤ lam i := Iff.rfl

/-- Computable decidability of `AutomorphicForm.IsEffectiveCoweight`. -/
scoped instance instDecidableIsEffectiveCoweight (n : ℕ) (lam : Fin n → ℤ) :
    Decidable (IsEffectiveCoweight n lam) :=
  decidable_of_iff (IsDominantCoweight n lam ∧ ∀ i : Fin n, 0 ≤ lam i) Iff.rfl

/-- Every effective coweight is a dominant coweight. -/
lemma IsEffectiveCoweight.isDominantCoweight {n : ℕ} {lam : Fin n → ℤ}
    (h : IsEffectiveCoweight n lam) : IsDominantCoweight n lam :=
  h.1

/-- Nonnegativity of coordinates for an effective coweight. -/
lemma IsEffectiveCoweight.nonneg {n : ℕ} {lam : Fin n → ℤ}
    (h : IsEffectiveCoweight n lam) (i : Fin n) : 0 ≤ lam i :=
  h.2 i

/-- An upward-cast tuple $\mu : \mathrm{Fin}\,n \to \mathbb{N}$ is an effective coweight if and only
if $\mu$ is antitone. -/
lemma isEffectiveCoweight_natCast_iff (n : ℕ) (μ : Fin n → ℕ) :
    IsEffectiveCoweight n (fun i ↦ (μ i : ℤ)) ↔ Antitone μ := by
  rw [isEffectiveCoweight_iff]
  refine ⟨fun h i j hij ↦ Int.ofNat_le.mp (h.1 hij), fun h ↦ ⟨?_, fun i ↦ Nat.cast_nonneg (μ i)⟩⟩
  intro i j hij
  exact Int.ofNat_le.mpr (h hij)

/-- Cone of effective dominant coweights $\Lambda_n^{\mathrm{eff}} =
\{\mu : \mathrm{Fin}\,n \to \mathbb{N} \mid \mathrm{Antitone}\,\mu\}$. -/
abbrev EffectiveCoweight (n : ℕ) : Type :=
  {lam : Fin n → ℕ // Antitone lam}

/-- Canonical equivalence identifying `AutomorphicForm.EffectiveCoweight` with the effective
dominant subcone of $\mathbb{Z}^n$. -/
def effectiveCoweightEquivSubtype (n : ℕ) :
    EffectiveCoweight n ≃ {lam : Fin n → ℤ // IsEffectiveCoweight n lam} where
  toFun μ := ⟨fun i ↦ (μ.1 i : ℤ), (isEffectiveCoweight_natCast_iff n μ.1).mpr μ.2⟩
  invFun lam := ⟨fun i ↦ (lam.1 i).natAbs, by
    intro i j hij
    have hi : ((lam.1 i).natAbs : ℤ) = lam.1 i := Int.natAbs_of_nonneg (lam.2.2 i)
    have hj : ((lam.1 j).natAbs : ℤ) = lam.1 j := Int.natAbs_of_nonneg (lam.2.2 j)
    have hle_z : ((lam.1 j).natAbs : ℤ) ≤ ((lam.1 i).natAbs : ℤ) := by
      rw [hj, hi]
      exact lam.2.1 hij
    exact Int.ofNat_le.mp hle_z⟩
  left_inv μ := by
    ext i
    exact Int.natAbs_natCast (μ.1 i)
  right_inv lam := by
    ext i
    exact Int.natAbs_of_nonneg (lam.2.2 i)

/-- Coercion evaluation of `AutomorphicForm.effectiveCoweightEquivSubtype`. -/
lemma effectiveCoweightEquivSubtype_apply_coe (n : ℕ) (μ : EffectiveCoweight n) (i : Fin n) :
    ((effectiveCoweightEquivSubtype n μ).1 i) = (μ.1 i : ℤ) := rfl

/-- Mirabolic torus embedding $\iota_n : \mathbb{N}^n \to \mathbb{N}^{n+1}$ appending $0$ at
`Fin.last n`, modeling $\mathrm{diag}(\varpi_v^{\mu_0}, \dots, \varpi_v^{\mu_{n-1}}, 1) \in
P_{n+1}(F_v) \subset \mathrm{GL}_{n+1}(F_v)$. -/
def mirabolicTorusEmbed (n : ℕ) (μ : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc μ 0

/-- Unfolding formula for `AutomorphicForm.mirabolicTorusEmbed`. -/
lemma mirabolicTorusEmbed_def (n : ℕ) (μ : Fin n → ℕ) :
    mirabolicTorusEmbed n μ = Fin.snoc μ 0 := rfl

/-- Evaluation of `AutomorphicForm.mirabolicTorusEmbed` on initial coordinates `Fin.castSucc i`. -/
@[simp]
lemma mirabolicTorusEmbed_castSucc (n : ℕ) (μ : Fin n → ℕ) (i : Fin n) :
    mirabolicTorusEmbed n μ (Fin.castSucc i) = μ i := by
  simp [mirabolicTorusEmbed]

/-- Evaluation of `AutomorphicForm.mirabolicTorusEmbed` at `Fin.last n`. -/
@[simp]
lemma mirabolicTorusEmbed_last (n : ℕ) (μ : Fin n → ℕ) :
    mirabolicTorusEmbed n μ (Fin.last n) = 0 := by
  simp [mirabolicTorusEmbed]

/-- The mirabolic embedding sends the zero coweight to the zero coweight. -/
@[simp]
lemma mirabolicTorusEmbed_zero (n : ℕ) :
    mirabolicTorusEmbed n 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Injectivity of `AutomorphicForm.mirabolicTorusEmbed`. -/
theorem mirabolicTorusEmbed_injective (n : ℕ) :
    Function.Injective (mirabolicTorusEmbed n) := by
  intro μ₁ μ₂ h
  ext i
  have hi := congr_fun h (Fin.castSucc i)
  simpa using hi

/-- The mirabolic torus embedding preserves and reflects the antitone coweight condition. -/
theorem antitone_mirabolicEmbed_iff (n : ℕ) (μ : Fin n → ℕ) :
    Antitone (mirabolicTorusEmbed n μ) ↔ Antitone μ := by
  refine ⟨fun h i j hij ↦ ?_, fun h a b ↦ ?_⟩
  · have hcs : Fin.castSucc i ≤ Fin.castSucc j := Fin.castSucc_le_castSucc_iff.mpr hij
    simpa using h hcs
  · refine Fin.lastCases ?_ ?_ b
    · intro _
      simp
    · intro j
      refine Fin.lastCases ?_ ?_ a
      · intro hlast
        exfalso
        exact absurd (Fin.le_iff_val_le_val.mp hlast) (Nat.not_le_of_lt j.isLt)
      · intro i hij
        simp only [mirabolicTorusEmbed_castSucc]
        exact h (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Single-row hook coweight $\omega_{n, k} = (k, 0, \dots, 0) : \mathrm{Fin}\,(n + 1) \to
\mathbb{N}$. -/
def hookCoweight (n : ℕ) (k : ℕ) : Fin (n + 1) → ℕ :=
  fun i ↦ if (i : ℕ) = 0 then k else 0

/-- Unfolding formula for `AutomorphicForm.hookCoweight`. -/
lemma hookCoweight_def (n k : ℕ) :
    hookCoweight n k = fun i : Fin (n + 1) ↦ if (i : ℕ) = 0 then k else 0 := rfl

/-- Evaluation of `AutomorphicForm.hookCoweight` at index `0`. -/
@[simp]
lemma hookCoweight_zero_idx (n k : ℕ) :
    hookCoweight n k 0 = k := by
  simp [hookCoweight]

/-- Evaluation of `AutomorphicForm.hookCoweight` at successor indices `Fin.succ i`. -/
@[simp]
lemma hookCoweight_succ_idx (n k : ℕ) (i : Fin n) :
    hookCoweight n k (Fin.succ i) = 0 := by
  simp [hookCoweight]

/-- At degree $k = 0$, `AutomorphicForm.hookCoweight` is the zero coweight. -/
@[simp]
lemma hookCoweight_zero_deg (n : ℕ) :
    hookCoweight n 0 = 0 := by
  ext i
  simp [hookCoweight]

/-- Injectivity of $k \mapsto \omega_{n, k}$. -/
theorem hookCoweight_injective (n : ℕ) :
    Function.Injective (hookCoweight n) := by
  intro k₁ k₂ h
  have h0 := congr_fun h 0
  simpa using h0

/-- Every single-row hook coweight $\omega_{n, k}$ is antitone. -/
theorem antitone_hookCoweight (n k : ℕ) :
    Antitone (hookCoweight n k) := by
  intro i j hij
  simp only [hookCoweight]
  by_cases hj : (j : ℕ) = 0
  · have hi : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (hj ▸ Fin.le_iff_val_le_val.mp hij)
    simp [hj, hi]
  · simp [hj]

/-- The zero coweight in $\mathbb{Z}^n$ is an effective dominant coweight. -/
theorem isEffectiveCoweight_zero (n : ℕ) :
    IsEffectiveCoweight n 0 :=
  ⟨antitone_const, fun _ ↦ le_rfl⟩

/-- Every upward-cast single-row hook coweight $\omega_{n, k}$ is an effective dominant coweight. -/
theorem isEffectiveCoweight_hookCoweight (n k : ℕ) :
    IsEffectiveCoweight (n + 1) (fun i ↦ (hookCoweight n k i : ℤ)) :=
  (isEffectiveCoweight_natCast_iff (n + 1) (hookCoweight n k)).mpr (antitone_hookCoweight n k)

/-- The zero coweight in $\mathbb{Z}^n$ is a dominant coweight. -/
theorem isDominantCoweight_zero (n : ℕ) :
    IsDominantCoweight n 0 :=
  antitone_const

/-- Every upward-cast single-row hook coweight $\omega_{n, k}$ is a dominant coweight. -/
theorem isDominantCoweight_hookCoweight (n k : ℕ) :
    IsDominantCoweight (n + 1) (fun i ↦ (hookCoweight n k i : ℤ)) :=
  (isEffectiveCoweight_hookCoweight n k).isDominantCoweight

/-- Successor-rank single-row hook coweights coincide with mirabolic embeddings of lower-rank hooks:
$\omega_{m+1, k} = \iota_{m+1}(\omega_{m, k})$. -/
theorem hookCoweight_succ_eq_mirabolicEmbed (m k : ℕ) :
    hookCoweight (m + 1) k = mirabolicTorusEmbed (m + 1) (hookCoweight m k) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [hookCoweight]
  · intro j
    simp [hookCoweight]

/-- Single-row effective coweight $\eta_{n, k} \in \Lambda_n^{\mathrm{eff}}$ with $\eta_{n, k}(0) =
k$ (for $n \ge 1$) and $0$ elsewhere. -/
def hookEffectiveCoweight (n k : ℕ) : EffectiveCoweight n :=
  ⟨fun i : Fin n ↦ if (i : ℕ) = 0 then k else 0, by
    intro i j hij
    by_cases hj : (j : ℕ) = 0
    · have hi : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (hj ▸ Fin.le_iff_val_le_val.mp hij)
      simp [hj, hi]
    · simp [hj]⟩

/-- For $n \ge 1$, the mirabolic torus embedding carries $\eta_{n, k}$ onto $\omega_{n, k}$. -/
@[simp]
theorem mirabolicEmbed_hookEffectiveCoweight {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    mirabolicTorusEmbed n (hookEffectiveCoweight n k).1 = hookCoweight n k := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · have hne : n ≠ 0 := by omega
    simp [hookCoweight, hne]
  · intro j
    simp [hookEffectiveCoweight, hookCoweight]

/-- For $n \ge 1$, the single-row hook coweight $\omega_{n, k}$ lies in the image of
`AutomorphicForm.mirabolicTorusEmbed`. -/
theorem hookCoweight_eq_mirabolicEmbed {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    hookCoweight n k = mirabolicTorusEmbed n (hookEffectiveCoweight n k).1 :=
  (mirabolicEmbed_hookEffectiveCoweight hn k).symm

/-- For $n \ge 1$, $k \mapsto \eta_{n, k}$ injects $\mathbb{N}$ into `EffectiveCoweight n`. -/
theorem hookEffectiveCoweight_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (hookEffectiveCoweight n) := by
  intro k₁ k₂ h
  have hval := congr_fun (congr_arg Subtype.val h) ⟨0, hn⟩
  simpa [hookEffectiveCoweight] using hval

end CoweightsAndMirabolic

/-! ### 2. Weyl Vector Pairing $2\langle \rho_n, \lambda \rangle$ and Modular Cancellation -/

section WeylWeightAndCancellation

/-- Total degree $|\lambda| = \sum_{i=0}^{n-1} \lambda_i$ of a nonnegative coweight
$\lambda : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def coweightDeg (n : ℕ) (lam : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, lam i

/-- Unfolding formula for `AutomorphicForm.coweightDeg`. -/
lemma coweightDeg_def (n : ℕ) (lam : Fin n → ℕ) :
    coweightDeg n lam = ∑ i : Fin n, lam i := rfl

/-- Total degree of the zero coweight is $0$. -/
@[simp]
lemma coweightDeg_zero (n : ℕ) :
    coweightDeg n 0 = 0 := by
  simp [coweightDeg]

/-- Total degree at rank $0$ is $0$. -/
@[simp]
lemma coweightDeg_empty (lam : Fin 0 → ℕ) :
    coweightDeg 0 lam = 0 := by
  simp [coweightDeg]

/-- Each coordinate of $\lambda : \mathrm{Fin}\,n \to \mathbb{N}$ is bounded by
`coweightDeg n lam`. -/
lemma le_coweightDeg (n : ℕ) (lam : Fin n → ℕ) (i : Fin n) :
    lam i ≤ coweightDeg n lam :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The mirabolic torus embedding preserves total coweight degree: $|\iota_n(\mu)| = |\mu|$. -/
@[simp]
theorem coweightDeg_mirabolicEmbed (n : ℕ) (μ : Fin n → ℕ) :
    coweightDeg (n + 1) (mirabolicTorusEmbed n μ) = coweightDeg n μ := by
  rw [coweightDeg, Fin.sum_univ_castSucc]
  simp [coweightDeg]

/-- Total degree of the single-row hook coweight $\omega_{n, k}$ equals $k$. -/
@[simp]
theorem coweightDeg_hookCoweight (n k : ℕ) :
    coweightDeg (n + 1) (hookCoweight n k) = k := by
  rw [coweightDeg, Fin.sum_univ_succ]
  simp

/-- For $n \ge 1$, the total degree of $\eta_{n, k}$ equals $k$. -/
@[simp]
theorem coweightDeg_hookEffectiveCoweight {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    coweightDeg n (hookEffectiveCoweight n k).1 = k := by
  rw [← coweightDeg_mirabolicEmbed, mirabolicEmbed_hookEffectiveCoweight hn,
    coweightDeg_hookCoweight]

/-- Doubled Weyl vector pairing $2\langle \rho_n, \lambda \rangle = \sum_{i=0}^{n-1} (n - 1 - 2i)
\lambda_i \in \mathbb{Z}$. -/
def twoRhoWeight (n : ℕ) (lam : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (lam i : ℤ)

/-- Unfolding formula for `AutomorphicForm.twoRhoWeight`. -/
lemma twoRhoWeight_def (n : ℕ) (lam : Fin n → ℕ) :
    twoRhoWeight n lam = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (lam i : ℤ) := rfl

/-- The doubled Weyl pairing vanishes at the zero coweight. -/
@[simp]
lemma twoRhoWeight_zero (n : ℕ) :
    twoRhoWeight n 0 = 0 := by
  simp [twoRhoWeight]

/-- The doubled Weyl pairing vanishes at rank $0$. -/
@[simp]
lemma twoRhoWeight_empty (lam : Fin 0 → ℕ) :
    twoRhoWeight 0 lam = 0 := by
  simp [twoRhoWeight]

/-- Doubled Weyl pairing on the single-row hook coweight:
$2\langle \rho_{n+1}, \omega_{n, k} \rangle = n k$. -/
@[simp]
theorem twoRhoWeight_hookCoweight (n k : ℕ) :
    twoRhoWeight (n + 1) (hookCoweight n k) = (n : ℤ) * (k : ℤ) := by
  rw [twoRhoWeight, Fin.sum_univ_succ]
  simp

/-- Fundamental mirabolic Weyl shift:
$2\langle \rho_{n+1}, \iota_n(\mu) \rangle = 2\langle \rho_n, \mu \rangle + |\mu|$. -/
theorem twoRhoWeight_mirabolicEmbed (n : ℕ) (μ : Fin n → ℕ) :
    twoRhoWeight (n + 1) (mirabolicTorusEmbed n μ) = twoRhoWeight n μ + (coweightDeg n μ : ℤ) := by
  rw [twoRhoWeight, Fin.sum_univ_castSucc]
  simp only [mirabolicTorusEmbed_castSucc, Fin.val_castSucc, mirabolicTorusEmbed_last,
    Nat.cast_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  have hsplit : ∀ i : Fin n,
      (((n : ℤ) + 1 - 1 - 2 * (i : ℤ)) * (μ i : ℤ)) =
        (((n : ℤ) - 1 - 2 * (i : ℤ)) * (μ i : ℤ)) + (μ i : ℤ) := by
    intro i
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← twoRhoWeight_def, coweightDeg_def, Nat.cast_sum]

/-- Exact mirabolic modular Jacobian cancellation: for $q > 0$,
$q^{-2\langle \rho_{n+1}, \iota_n(\mu) \rangle}\,q^{2\langle \rho_n, \mu \rangle} =
(q^{|\mu|})^{-1}$. -/
theorem mirabolic_modular_cancellation (n : ℕ) (μ : Fin n → ℕ) {q : ℝ} (hq : 0 < q) :
    q ^ (-twoRhoWeight (n + 1) (mirabolicTorusEmbed n μ)) * q ^ twoRhoWeight n μ =
      (q ^ coweightDeg n μ)⁻¹ := by
  rw [← zpow_add₀ hq.ne', twoRhoWeight_mirabolicEmbed]
  have hexp : -(twoRhoWeight n μ + (coweightDeg n μ : ℤ)) + twoRhoWeight n μ =
      -(coweightDeg n μ : ℤ) := by ring
  rw [hexp, zpow_neg, zpow_natCast]

end WeylWeightAndCancellation

/-! ### 3. Gelfand–Tsetlin Interlacing and Division-Free Recursive Schur Polynomials -/

section GelfandTsetlinSchur

/-- Gelfand–Tsetlin / Pieri interlacing predicate $\lambda_{i+1} \le \mu_i \le \lambda_i$ for all
$i \in \mathrm{Fin}\,n$. -/
def Interlaces (n : ℕ) (lam : Fin (n + 1) → ℕ) (μ : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, lam (Fin.succ i) ≤ μ i ∧ μ i ≤ lam (Fin.castSucc i)

/-- Unfolding formula for `AutomorphicForm.Interlaces`. -/
lemma interlaces_def (n : ℕ) (lam : Fin (n + 1) → ℕ) (μ : Fin n → ℕ) :
    Interlaces n lam μ = ∀ i : Fin n, lam (Fin.succ i) ≤ μ i ∧ μ i ≤ lam (Fin.castSucc i) := rfl

/-- Characterization of `AutomorphicForm.Interlaces`. -/
@[simp]
lemma interlaces_iff {n : ℕ} {lam : Fin (n + 1) → ℕ} {μ : Fin n → ℕ} :
    Interlaces n lam μ ↔ ∀ i : Fin n, lam (Fin.succ i) ≤ μ i ∧ μ i ≤ lam (Fin.castSucc i) :=
  Iff.rfl

/-- Any tuple $\mu$ interlacing an antitone tuple $\lambda$ is itself antitone. -/
theorem Interlaces.antitone_of_antitone {n : ℕ} {lam : Fin (n + 1) → ℕ} {μ : Fin n → ℕ}
    (h : Interlaces n lam μ) (hlam : Antitone lam) : Antitone μ := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hsucc : Fin.succ i ≤ Fin.castSucc j := by
      rw [Fin.le_iff_val_le_val]
      exact hlt
    exact le_trans (h j).2 (le_trans (hlam hsucc) (h i).1)

/-- Total degree monotonicity $|\mu| \le |\lambda|$ under `AutomorphicForm.Interlaces` (ensuring
exact subtraction $|\lambda| - |\mu|$ in `AutomorphicForm.coweightSchur`). -/
theorem Interlaces.coweightDeg_le {n : ℕ} {lam : Fin (n + 1) → ℕ} {μ : Fin n → ℕ}
    (h : Interlaces n lam μ) : coweightDeg n μ ≤ coweightDeg (n + 1) lam := by
  rw [coweightDeg, coweightDeg, Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin n, μ i ≤ ∑ i : Fin n, lam (Fin.castSucc i) :=
    Finset.sum_le_sum fun i _ ↦ (h i).2
  exact le_trans hsum (Nat.le_add_right _ _)

/-- Finite Gelfand–Tsetlin interlacing box $\mathcal{I}_n(\lambda) = \{\mu : \mathrm{Fin}\,n \to
\mathbb{N} \mid \mathrm{Interlaces}\,n\,\lambda\,\mu\}$. -/
def interlacingFinset (n : ℕ) (lam : Fin (n + 1) → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n ↦ Finset.Icc (lam (Fin.succ i)) (lam (Fin.castSucc i))

/-- Membership in `AutomorphicForm.interlacingFinset` is equivalent to `Interlaces`. -/
@[simp]
theorem mem_interlacingFinset_iff (n : ℕ) (lam : Fin (n + 1) → ℕ) (μ : Fin n → ℕ) :
    μ ∈ interlacingFinset n lam ↔ Interlaces n lam μ := by
  simp [interlacingFinset, Fintype.mem_piFinset, Interlaces]

/-- At rank $n = 0$, the interlacing box $\mathcal{I}_0(\lambda)$ is the singleton $\{0\}$. -/
@[simp]
lemma interlacingFinset_zero_rank (lam : Fin 1 → ℕ) :
    interlacingFinset 0 lam = {0} := by
  ext μ
  simp only [mem_interlacingFinset_iff, Finset.mem_singleton]
  refine ⟨fun _ ↦ Subsingleton.elim μ 0, fun _ i ↦ Fin.elim0 i⟩

/-- At the zero coweight $\lambda = 0$, the interlacing box $\mathcal{I}_n(0)$ is $\{0\}$. -/
@[simp]
lemma interlacingFinset_zero_coweight (n : ℕ) :
    interlacingFinset n 0 = {0} := by
  ext μ
  simp only [mem_interlacingFinset_iff, Interlaces, Pi.zero_apply, nonpos_iff_eq_zero, zero_le,
    true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ funext h, fun h i ↦ congr_fun h i⟩

/-- For a single-row hook coweight $\omega_{n+1, k}$, the interlacing box is the injective image of
`Finset.range (k + 1)` under `hookCoweight n`. -/
lemma interlacingFinset_hookCoweight_succ (n k : ℕ) :
    interlacingFinset (n + 1) (hookCoweight (n + 1) k) =
      (Finset.range (k + 1)).image (hookCoweight n) := by
  ext μ
  simp only [mem_interlacingFinset_iff, Finset.mem_image, Finset.mem_range]
  refine ⟨fun h ↦ ⟨μ 0, ?_, ?_⟩, ?_⟩
  · have h0 := (h 0).2
    simp only [Fin.castSucc_zero, hookCoweight_zero_idx] at h0
    exact Nat.lt_succ_of_le h0
  · ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro r
      have hr := (h (Fin.succ r)).2
      have hcast : Fin.castSucc (Fin.succ r) = Fin.succ (Fin.castSucc r) :=
        Fin.castSucc_succ r
      rw [hcast, hookCoweight_succ_idx] at hr
      simp [Nat.eq_zero_of_le_zero hr]
  · rintro ⟨j, hj, rfl⟩ i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, hookCoweight_zero_idx]
      have hone : hookCoweight (n + 1) k 1 = 0 := hookCoweight_succ_idx (n + 1) k 0
      rw [hone]
      exact ⟨Nat.zero_le j, Nat.le_of_lt_succ hj⟩
    · intro r
      have hcast : Fin.castSucc (Fin.succ r) = Fin.succ (Fin.castSucc r) :=
        Fin.castSucc_succ r
      rw [hcast]
      simp

/-- The zero coweight in $\mathbb{N}^n$ interlaces the zero coweight in $\mathbb{N}^{n+1}$. -/
theorem interlaces_zero (n : ℕ) :
    Interlaces n 0 0 :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- Every single-row hook coweight $\omega_{n, k}$ interlaces $\omega_{n+1, k}$. -/
theorem interlaces_hookCoweight_succ (n k : ℕ) :
    Interlaces (n + 1) (hookCoweight (n + 1) k) (hookCoweight n k) := by
  rw [← mem_interlacingFinset_iff, interlacingFinset_hookCoweight_succ]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- Cardinality bound $\#\mathcal{I}_n(\lambda) \le (|\lambda| + 1)^n$. -/
theorem card_interlacingFinset_le (n : ℕ) (lam : Fin (n + 1) → ℕ) :
    (interlacingFinset n lam).card ≤ (coweightDeg (n + 1) lam + 1) ^ n := by
  rw [interlacingFinset, Fintype.card_piFinset]
  have hfac : ∀ i : Fin n,
      (Finset.Icc (lam (Fin.succ i)) (lam (Fin.castSucc i))).card ≤
        coweightDeg (n + 1) lam + 1 := by
    intro i
    have hsub : Finset.Icc (lam (Fin.succ i)) (lam (Fin.castSucc i)) ⊆
        Finset.range (coweightDeg (n + 1) lam + 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (le_trans hm.2 (le_coweightDeg (n + 1) lam (Fin.castSucc i)))
    exact le_trans (Finset.card_le_card hsub) (by simp)
  calc
    ∏ i : Fin n, (Finset.Icc (lam (Fin.succ i)) (lam (Fin.castSucc i))).card
      ≤ ∏ _i : Fin n, (coweightDeg (n + 1) lam + 1) :=
        Finset.prod_le_prod fun i _ ↦ hfac i
    _ = (coweightDeg (n + 1) lam + 1) ^ n := by simp

/-- Division-free recursive coweight Schur polynomial $s_\lambda(\alpha) \in \mathbb{C}$ defined via
the Gelfand–Tsetlin / Pieri branching rule over `AutomorphicForm.interlacingFinset`. -/
noncomputable def coweightSchur : (n : ℕ) → (Fin n → ℕ) → (Fin n → ℂ) → ℂ
  | 0, _, _ => 1
  | n + 1, lam, α =>
    ∑ μ ∈ interlacingFinset n lam,
      α (Fin.last n) ^ (coweightDeg (n + 1) lam - coweightDeg n μ) *
        coweightSchur n μ (Fin.init α)

/-- Base evaluation of `AutomorphicForm.coweightSchur` at rank $0$. -/
@[simp]
lemma coweightSchur_zero_rank (lam : Fin 0 → ℕ) (α : Fin 0 → ℂ) :
    coweightSchur 0 lam α = 1 := rfl

/-- Recursive Pieri step for `AutomorphicForm.coweightSchur` at rank $n + 1$. -/
lemma coweightSchur_succ (n : ℕ) (lam : Fin (n + 1) → ℕ) (α : Fin (n + 1) → ℂ) :
    coweightSchur (n + 1) lam α =
      ∑ μ ∈ interlacingFinset n lam,
        α (Fin.last n) ^ (coweightDeg (n + 1) lam - coweightDeg n μ) *
          coweightSchur n μ (Fin.init α) := rfl

/-- At rank $1$, $s_\lambda(\alpha_0) = \alpha_0^{\lambda_0}$. -/
@[simp]
theorem coweightSchur_one (lam : Fin 1 → ℕ) (α : Fin 1 → ℂ) :
    coweightSchur 1 lam α = α 0 ^ lam 0 := by
  rw [coweightSchur_succ, interlacingFinset_zero_rank, Finset.sum_singleton]
  simp [coweightDeg]

/-- Normalized spherical Whittaker identity at the zero coweight: $s_0(\alpha) = 1$. -/
@[simp]
theorem coweightSchur_zero_coweight (n : ℕ) (α : Fin n → ℂ) :
    coweightSchur n 0 α = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [coweightSchur_succ, interlacingFinset_zero_coweight, Finset.sum_singleton]
    simp [ih (Fin.init α)]

/-- Base single-row hook evaluation at rank $1$: $s_{\omega_{0, k}}(\alpha_0) = \alpha_0^k$. -/
theorem coweightSchur_hookCoweight_zero (k : ℕ) (α : Fin 1 → ℂ) :
    coweightSchur 1 (hookCoweight 0 k) α = α 0 ^ k := by
  simp

/-- Complete-homogeneous single-row hook recursion:
$s_{\omega_{n+1, k}}(\alpha) = \sum_{j=0}^k \alpha_{n+1}^{k-j}
s_{\omega_{n, j}}(\mathrm{init}\,\alpha)$. -/
theorem coweightSchur_hookCoweight_succ (n k : ℕ) (α : Fin (n + 2) → ℂ) :
    coweightSchur (n + 2) (hookCoweight (n + 1) k) α =
      ∑ j ∈ Finset.range (k + 1),
        α (Fin.last (n + 1)) ^ (k - j) *
          coweightSchur (n + 1) (hookCoweight n j) (Fin.init α) := by
  rw [coweightSchur_succ, interlacingFinset_hookCoweight_succ]
  rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hookCoweight_injective n h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coweightDeg_hookCoweight, coweightDeg_hookCoweight]

/-- Explicit Gelfand–Tsetlin pattern-count degree bound: if $\|\alpha_i\| \le M$ with $0 \le M$,
then $\|s_\lambda(\alpha)\| \le (|\lambda| + 1)^{n^2} M^{|\lambda|}$. -/
theorem norm_coweightSchur_le :
    ∀ (n : ℕ) (lam : Fin n → ℕ) (α : Fin n → ℂ) {M : ℝ},
      0 ≤ M → (∀ i : Fin n, ‖α i‖ ≤ M) →
        ‖coweightSchur n lam α‖ ≤ ((coweightDeg n lam + 1 : ℝ) ^ (n * n)) * M ^ coweightDeg n lam
  | 0, lam, α, M, _, _ => by
    simp
  | n + 1, lam, α, M, hM0, hα => by
    rw [coweightSchur_succ]
    set D := coweightDeg (n + 1) lam
    have hterm : ∀ μ ∈ interlacingFinset n lam,
        ‖α (Fin.last n) ^ (D - coweightDeg n μ) * coweightSchur n μ (Fin.init α)‖ ≤
          ((D + 1 : ℝ) ^ (n * n)) * M ^ D := by
      intro μ hμ
      have hle : coweightDeg n μ ≤ D :=
        Interlaces.coweightDeg_le ((mem_interlacingFinset_iff n lam μ).mp hμ)
      have hinit : ∀ i : Fin n, ‖Fin.init α i‖ ≤ M := fun i ↦ hα (Fin.castSucc i)
      have hih := norm_coweightSchur_le n μ (Fin.init α) hM0 hinit
      have hlast : ‖α (Fin.last n)‖ ^ (D - coweightDeg n μ) ≤ M ^ (D - coweightDeg n μ) :=
        pow_le_pow_left₀ (norm_nonneg _) (hα (Fin.last n)) _
      have hdeg_pow : ((coweightDeg n μ + 1 : ℝ) ^ (n * n)) ≤ ((D + 1 : ℝ) ^ (n * n)) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        exact_mod_cast Nat.add_le_add_right hle 1
      rw [norm_mul, norm_pow]
      calc
        ‖α (Fin.last n)‖ ^ (D - coweightDeg n μ) * ‖coweightSchur n μ (Fin.init α)‖
          ≤ M ^ (D - coweightDeg n μ) *
              (((coweightDeg n μ + 1 : ℝ) ^ (n * n)) * M ^ coweightDeg n μ) :=
            mul_le_mul hlast hih (norm_nonneg _) (pow_nonneg hM0 _)
        _ = ((coweightDeg n μ + 1 : ℝ) ^ (n * n)) *
              (M ^ (D - coweightDeg n μ) * M ^ coweightDeg n μ) := by ring
        _ = ((coweightDeg n μ + 1 : ℝ) ^ (n * n)) * M ^ D := by
            rw [← pow_add, Nat.sub_add_cancel hle]
        _ ≤ ((D + 1 : ℝ) ^ (n * n)) * M ^ D :=
            mul_le_mul_of_nonneg_right hdeg_pow (pow_nonneg hM0 _)
    have hcard : ((interlacingFinset n lam).card : ℝ) ≤ (D + 1 : ℝ) ^ n := by
      exact_mod_cast card_interlacingFinset_le n lam
    have hn_le : n + n * n ≤ (n + 1) * (n + 1) :=
      calc
        n + n * n ≤ 2 * n + n * n + 1 := by omega
        _ = (n + 1) * (n + 1) := by ring
    have hexp : ((D + 1 : ℝ) ^ (n + n * n)) ≤ ((D + 1 : ℝ) ^ ((n + 1) * (n + 1))) :=
      pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]) hn_le
    calc
      ‖∑ μ ∈ interlacingFinset n lam,
          α (Fin.last n) ^ (D - coweightDeg n μ) * coweightSchur n μ (Fin.init α)‖
        ≤ ∑ μ ∈ interlacingFinset n lam,
            ‖α (Fin.last n) ^ (D - coweightDeg n μ) * coweightSchur n μ (Fin.init α)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _μ ∈ interlacingFinset n lam, (((D + 1 : ℝ) ^ (n * n)) * M ^ D) :=
          Finset.sum_le_sum hterm
      _ = ((interlacingFinset n lam).card : ℝ) * (((D + 1 : ℝ) ^ (n * n)) * M ^ D) := by
          simp
      _ ≤ ((D + 1 : ℝ) ^ n) * (((D + 1 : ℝ) ^ (n * n)) * M ^ D) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((D + 1 : ℝ) ^ (n + n * n)) * M ^ D := by
          rw [← mul_assoc, ← pow_add]
      _ ≤ ((D + 1 : ℝ) ^ ((n + 1) * (n + 1))) * M ^ D :=
          mul_le_mul_of_nonneg_right hexp (pow_nonneg hM0 _)

end GelfandTsetlinSchur

/-! ### 4. Casselman–Shalika Spherical Whittaker Function and Mirabolic Kirillov $L^2$-Model -/

section CasselmanShalikaAndKirillov

/-- Casselman–Shalika spherical Whittaker evaluation $W_{q, \alpha}^\circ(\lambda)$ on coweights
$\lambda \in \mathbb{Z}^n$, equal to $(\sqrt{q})^{-2\langle \rho_n, |\lambda| \rangle}
s_{|\lambda|}(\alpha)$ on the effective dominant cone $\Lambda_n^{\mathrm{eff}}$ and $0$ outside
$\Lambda_n^{\mathrm{eff}}$ (Casselman–Shalika 1980, Theorem 5.4). -/
noncomputable def casselmanShalikaVal (n : ℕ) (q : ℝ) (α : Fin n → ℂ) (lam : Fin n → ℤ) : ℂ :=
  if IsEffectiveCoweight n lam then
    ((((Real.sqrt q) ^ (-twoRhoWeight n fun i ↦ (lam i).natAbs) : ℝ) : ℂ) *
      coweightSchur n (fun i ↦ (lam i).natAbs) α)
  else
    0

/-- Unfolding formula for `AutomorphicForm.casselmanShalikaVal`. -/
lemma casselmanShalikaVal_def (n : ℕ) (q : ℝ) (α : Fin n → ℂ) (lam : Fin n → ℤ) :
    casselmanShalikaVal n q α lam =
      if IsEffectiveCoweight n lam then
        ((((Real.sqrt q) ^ (-twoRhoWeight n fun i ↦ (lam i).natAbs) : ℝ) : ℂ) *
          coweightSchur n (fun i ↦ (lam i).natAbs) α)
      else
        0 := rfl

/-- Vanishing of `AutomorphicForm.casselmanShalikaVal` outside `IsEffectiveCoweight`. -/
lemma casselmanShalikaVal_of_not_isEffectiveCoweight {n : ℕ} (q : ℝ) (α : Fin n → ℂ)
    {lam : Fin n → ℤ} (h : ¬ IsEffectiveCoweight n lam) :
    casselmanShalikaVal n q α lam = 0 := by
  rw [casselmanShalikaVal_def]
  split_ifs
  rfl

/-- Support vanishing when any coweight coordinate is strictly negative ($\lambda_i < 0$). -/
theorem casselmanShalikaVal_of_neg {n : ℕ} (q : ℝ) (α : Fin n → ℂ) {lam : Fin n → ℤ}
    (h : ∃ i : Fin n, lam i < 0) :
    casselmanShalikaVal n q α lam = 0 := by
  rcases h with ⟨i, hi⟩
  refine casselmanShalikaVal_of_not_isEffectiveCoweight q α fun heff ↦ ?_
  exact not_le_of_gt hi (heff.2 i)

/-- Support vanishing outside the dominant chamber ($\neg \mathrm{Antitone}\,\lambda$). -/
theorem casselmanShalikaVal_of_not_antitone {n : ℕ} (q : ℝ) (α : Fin n → ℂ) {lam : Fin n → ℤ}
    (h : ¬ Antitone lam) :
    casselmanShalikaVal n q α lam = 0 :=
  casselmanShalikaVal_of_not_isEffectiveCoweight q α fun heff ↦ h heff.1

/-- Evaluation of `AutomorphicForm.casselmanShalikaVal` on an antitone $\mathbb{N}$-valued
coweight. -/
theorem casselmanShalikaVal_natCast_of_antitone {n : ℕ} (q : ℝ) (α : Fin n → ℂ) {μ : Fin n → ℕ}
    (hμ : Antitone μ) :
    casselmanShalikaVal n q α (fun i ↦ (μ i : ℤ)) =
      (((Real.sqrt q) ^ (-twoRhoWeight n μ) : ℝ) : ℂ) * coweightSchur n μ α := by
  have heff : IsEffectiveCoweight n (fun i ↦ (μ i : ℤ)) :=
    (isEffectiveCoweight_natCast_iff n μ).mpr hμ
  have hnat : (fun i ↦ ((μ i : ℤ)).natAbs) = μ := by
    ext i
    exact Int.natAbs_natCast (μ i)
  rw [casselmanShalikaVal_def]
  split_ifs
  rw [hnat]

/-- Normalized spherical Whittaker value at the identity torus element:
$W_{q, \alpha}^\circ(0) = 1$. -/
@[simp]
theorem casselmanShalikaVal_zero (n : ℕ) (q : ℝ) (α : Fin n → ℂ) :
    casselmanShalikaVal n q α 0 = 1 := by
  have hcast : (0 : Fin n → ℤ) = fun i ↦ ((0 : Fin n → ℕ) i : ℤ) := by
    ext i
    simp
  rw [hcast, casselmanShalikaVal_natCast_of_antitone q α (μ := 0) antitone_const]
  simp

/-- Unramified mirabolic Kirillov $L^2$-space for a generic unramified representation of
$\mathrm{GL}_{n+1}(F_v)$ with local residue cardinality $q > 1$ and nonzero Satake parameters
$\alpha : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$, equipped with its Casselman–Shalika spherical
Whittaker vector $W_{\mathrm{sph}}$ and mirabolic $L^2$-summability over `EffectiveCoweight n`. -/
structure UnramifiedMirabolicKirillovSpace (n : ℕ) (q : ℝ) (α : Fin (n + 1) → ℂ) : Type where
  /-- Residue field cardinality bound $q_v > 1$. -/
  one_lt_q : 1 < q
  /-- Invertibility of all local Satake parameters $\alpha_i \ne 0$. -/
  satake_ne_zero : ∀ i : Fin (n + 1), α i ≠ 0
  /-- Coweight spherical Whittaker function $W^\circ : \mathbb{Z}^{n+1} \to \mathbb{C}$. -/
  wSph : (Fin (n + 1) → ℤ) → ℂ
  /-- Pointwise agreement of $W_{\mathrm{sph}}$ with the Casselman–Shalika formula. -/
  w_sph_eq : ∀ lam : Fin (n + 1) → ℤ, wSph lam = casselmanShalikaVal (n + 1) q α lam
  /-- Square-integrability of $W_{\mathrm{sph}}|_{P_{n+1}}$ in the unitary Kirillov $L^2$-space. -/
  summable_kirillov :
    Summable fun μ : EffectiveCoweight n ↦
      ‖wSph (fun i ↦ (mirabolicTorusEmbed n μ.1 i : ℤ))‖ ^ 2 * q ^ twoRhoWeight n μ.1

/-- Squared mirabolic Kirillov $L^2$-norm of the spherical Whittaker vector:
$\|W_{\mathrm{sph}}\|_{\mathcal{K}}^2 = \sum_{\mu \in \Lambda_n^{\mathrm{eff}}}
\|W_{\mathrm{sph}}(\iota_n(\mu))\|^2 q^{2\langle \rho_n, \mu \rangle}$. -/
noncomputable def kirillovNormSq {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) : ℝ :=
  ∑' μ : EffectiveCoweight n,
    ‖M.wSph (fun i ↦ (mirabolicTorusEmbed n μ.1 i : ℤ))‖ ^ 2 * q ^ twoRhoWeight n μ.1

/-- Helper algebraic cancellation for any $q > 0$ on `casselmanShalikaVal` along
`mirabolicTorusEmbed`. -/
private lemma casselmanShalikaVal_mirabolicEmbed_norm_sq {n : ℕ} {q : ℝ} (hq : 0 < q)
    (α : Fin (n + 1) → ℂ) (μ : EffectiveCoweight n) :
    ‖casselmanShalikaVal (n + 1) q α (fun i ↦ (mirabolicTorusEmbed n μ.1 i : ℤ))‖ ^ 2 *
        q ^ twoRhoWeight n μ.1 =
      ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ coweightDeg n μ.1 := by
  have hanti : Antitone (mirabolicTorusEmbed n μ.1) :=
    (antitone_mirabolicEmbed_iff n μ.1).mpr μ.2
  rw [casselmanShalikaVal_natCast_of_antitone q α hanti, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  set w := -twoRhoWeight (n + 1) (mirabolicTorusEmbed n μ.1)
  have hsqrt_sq : ((Real.sqrt q) ^ w) ^ 2 = q ^ w :=
    calc
      ((Real.sqrt q) ^ w) ^ 2 = (Real.sqrt q) ^ w * (Real.sqrt q) ^ w := sq _
      _ = (Real.sqrt q * Real.sqrt q) ^ w := (mul_zpow (Real.sqrt q) (Real.sqrt q) w).symm
      _ = ((Real.sqrt q) ^ 2) ^ w := by rw [← sq]
      _ = q ^ w := by rw [Real.sq_sqrt hq.le]
  rw [hsqrt_sq]
  calc
    q ^ w * ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 * q ^ twoRhoWeight n μ.1
      = (q ^ w * q ^ twoRhoWeight n μ.1) *
          ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 := by ring
    _ = (q ^ coweightDeg n μ.1)⁻¹ *
          ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 := by
        rw [mirabolic_modular_cancellation n μ.1 hq]
    _ = ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ coweightDeg n μ.1 := by
        rw [div_eq_mul_inv, mul_comm]

/-- Termwise modular-weight cancellation in the mirabolic Kirillov $L^2$-norm:
$\|W_{\mathrm{sph}}(\iota_n(\mu))\|^2 q^{2\langle \rho_n, \mu \rangle} =
\|s_{\iota_n(\mu)}(\alpha)\|^2 / q^{|\mu|}$. -/
theorem kirillovSummand_eq_norm_coweightSchur_sq_div {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) (μ : EffectiveCoweight n) :
    ‖M.wSph (fun i ↦ (mirabolicTorusEmbed n μ.1 i : ℤ))‖ ^ 2 * q ^ twoRhoWeight n μ.1 =
      ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ coweightDeg n μ.1 := by
  rw [M.w_sph_eq]
  exact casselmanShalikaVal_mirabolicEmbed_norm_sq (lt_trans zero_lt_one M.one_lt_q) α μ

/-- Multi-coweight Schur summability deduced from an `UnramifiedMirabolicKirillovSpace`. -/
theorem summable_mirabolicEmbed_coweightSchur_of_kirillovSpace {n : ℕ} {q : ℝ}
    {α : Fin (n + 1) → ℂ} (M : UnramifiedMirabolicKirillovSpace n q α) :
    Summable fun μ : EffectiveCoweight n ↦
      ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ coweightDeg n μ.1 := by
  have heq : (fun μ : EffectiveCoweight n ↦
      ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ coweightDeg n μ.1) =
    fun μ : EffectiveCoweight n ↦
      ‖M.wSph (fun i ↦ (mirabolicTorusEmbed n μ.1 i : ℤ))‖ ^ 2 * q ^ twoRhoWeight n μ.1 := by
    ext μ
    exact (kirillovSummand_eq_norm_coweightSchur_sq_div M μ).symm
  rw [heq]
  exact M.summable_kirillov

/-- Identity expressing `kirillovNormSq` as the multi-coweight Schur $L^2$-series. -/
theorem tsum_mirabolicEmbed_coweightSchur_eq_kirillovNormSq {n : ℕ} {q : ℝ}
    {α : Fin (n + 1) → ℂ} (M : UnramifiedMirabolicKirillovSpace n q α) :
    (∑' μ : EffectiveCoweight n,
      ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ coweightDeg n μ.1) =
        kirillovNormSq M := by
  rw [kirillovNormSq]
  refine tsum_congr fun μ ↦ ?_
  exact (kirillovSummand_eq_norm_coweightSchur_sq_div M μ).symm

/-- Nonnegativity of `AutomorphicForm.kirillovNormSq`. -/
lemma kirillovNormSq_nonneg {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) :
    0 ≤ kirillovNormSq M := by
  rw [← tsum_mirabolicEmbed_coweightSchur_eq_kirillovNormSq M]
  have hq0 : 0 ≤ q := le_of_lt (lt_trans zero_lt_one M.one_lt_q)
  exact tsum_nonneg fun μ ↦ div_nonneg (sq_nonneg _) (pow_nonneg hq0 _)

/-- Lower bound $1 \le \|W_{\mathrm{sph}}\|_{\mathcal{K}}^2$ from the identity-coweight term
$\mu = 0$. -/
theorem one_le_kirillovNormSq {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (M : UnramifiedMirabolicKirillovSpace n q α) :
    1 ≤ kirillovNormSq M := by
  rw [← tsum_mirabolicEmbed_coweightSchur_eq_kirillovNormSq M]
  let μ₀ : EffectiveCoweight n := ⟨0, antitone_const⟩
  have hq0 : 0 ≤ q := le_of_lt (lt_trans zero_lt_one M.one_lt_q)
  have hle := (summable_mirabolicEmbed_coweightSchur_of_kirillovSpace M).le_tsum μ₀
    fun μ _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg hq0 _)
  have hμ₀ : ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ₀.1) α‖ ^ 2 / q ^ coweightDeg n μ₀.1 =
      1 := by
    simp [μ₀]
  linarith

/-- Headline Casselman–Shalika Mirabolic Bessel Summability: for $n \ge 1$
($\mathrm{GL}_{n+1}(F_v)$ with $n + 1 \ge 2$), the single-row hook Schur $L^2$-series
$\sum_{k=0}^\infty \|s_{\omega_{n, k}}(\alpha)\|^2 / q^k$ is summable. -/
theorem summable_hook_coweightSchur_of_kirillovSpace {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (hn : 1 ≤ n) (M : UnramifiedMirabolicKirillovSpace n q α) :
    Summable fun k : ℕ ↦ ‖coweightSchur (n + 1) (hookCoweight n k) α‖ ^ 2 / q ^ k := by
  have hcomp := (summable_mirabolicEmbed_coweightSchur_of_kirillovSpace M).comp_injective
    (hookEffectiveCoweight_injective hn)
  refine hcomp.congr fun k ↦ ?_
  simp only [Function.comp_apply, mirabolicEmbed_hookEffectiveCoweight hn,
    coweightDeg_hookEffectiveCoweight hn]

/-- Headline Casselman–Shalika Mirabolic Bessel Inequality: for $n \ge 1$,
$\sum_{k=0}^\infty \|s_{\omega_{n, k}}(\alpha)\|^2 / q^k \le
\|W_{\mathrm{sph}}\|_{\mathcal{K}}^2$. -/
theorem tsum_hook_coweightSchur_le_kirillovNormSq {n : ℕ} {q : ℝ} {α : Fin (n + 1) → ℂ}
    (hn : 1 ≤ n) (M : UnramifiedMirabolicKirillovSpace n q α) :
    (∑' k : ℕ, ‖coweightSchur (n + 1) (hookCoweight n k) α‖ ^ 2 / q ^ k) ≤ kirillovNormSq M := by
  rw [← tsum_mirabolicEmbed_coweightSchur_eq_kirillovNormSq M]
  have hq0 : 0 ≤ q := le_of_lt (lt_trans zero_lt_one M.one_lt_q)
  have hsub :
      (∑' k : ℕ,
        ‖coweightSchur (n + 1) (mirabolicTorusEmbed n (hookEffectiveCoweight n k).1) α‖ ^ 2 /
          q ^ coweightDeg n (hookEffectiveCoweight n k).1) ≤
      ∑' μ : EffectiveCoweight n,
        ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ coweightDeg n μ.1 :=
    Summable.tsum_le_tsum_of_inj
      (hookEffectiveCoweight n) (hookEffectiveCoweight_injective hn)
      (fun μ _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg hq0 _))
      (fun _ ↦ le_rfl)
      ((summable_mirabolicEmbed_coweightSchur_of_kirillovSpace M).comp_injective
        (hookEffectiveCoweight_injective hn))
      (summable_mirabolicEmbed_coweightSchur_of_kirillovSpace M)
  have heq :
      (∑' k : ℕ, ‖coweightSchur (n + 1) (hookCoweight n k) α‖ ^ 2 / q ^ k) =
      ∑' k : ℕ,
        ‖coweightSchur (n + 1) (mirabolicTorusEmbed n (hookEffectiveCoweight n k).1) α‖ ^ 2 /
          q ^ coweightDeg n (hookEffectiveCoweight n k).1 := by
    refine tsum_congr fun k ↦ ?_
    rw [mirabolicEmbed_hookEffectiveCoweight hn, coweightDeg_hookEffectiveCoweight hn]
  exact heq.trans_le hsub

end CasselmanShalikaAndKirillov

/-! ### 5. Sub-$\sqrt{q}$ Kirillov Producers, Witnesses, and Trivial-Representation Sharpness -/

section ProducersAndSharpness

/-- Elementary product dominance $(\sum_{i \in s} f(i)) + 1 \le \prod_{i \in s} (f(i) + 1)$ for
natural numbers. -/
private lemma sum_add_one_le_prod_add_one {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) : (∑ i ∈ s, f i) + 1 ≤ ∏ i ∈ s, (f i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul : (f a + 1) * ((∑ i ∈ s, f i) + 1) =
        f a * (∑ i ∈ s, f i) + (f a + ∑ i ∈ s, f i + 1) := by ring
    calc
      (f a + ∑ i ∈ s, f i) + 1
        ≤ f a * (∑ i ∈ s, f i) + (f a + ∑ i ∈ s, f i + 1) := Nat.le_add_left _ _
      _ = (f a + 1) * ((∑ i ∈ s, f i) + 1) := hmul.symm
      _ ≤ (f a + 1) * ∏ i ∈ s, (f i + 1) := Nat.mul_le_mul_left _ ih

/-- One-dimensional summability of $(k + 1)^P r^k$ for $0 \le r < 1$. -/
private lemma summable_add_one_pow_mul_geometric (P : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ P) * r ^ k := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    simp [zero_pow hk]
  · have hnorm : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg hr0]
      exact hr1
    have hbase : Summable fun m : ℕ ↦ (m : ℝ) ^ P * r ^ m :=
      summable_pow_mul_geometric_of_norm_lt_one P hnorm
    have hshift : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ P * r ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr hbase
    have hmul : Summable fun k : ℕ ↦ r⁻¹ * (((k + 1 : ℕ) : ℝ) ^ P * r ^ (k + 1)) :=
      hshift.mul_left r⁻¹
    refine hmul.congr fun k ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    have hne : r ≠ 0 := hrpos.ne'
    field_simp [hne]

/-- Multi-index Cartesian product summability $\sum_{\mu \in \mathbb{N}^n} \prod_i f(\mu_i) <
\infty$ for nonnegative summable $f : \mathbb{N} \to \mathbb{R}$. -/
private lemma summable_pi_nat_prod :
    ∀ (n : ℕ) {f : ℕ → ℝ}, (∀ k : ℕ, 0 ≤ f k) → Summable f →
      Summable fun μ : Fin n → ℕ ↦ ∏ i : Fin n, f (μ i)
  | 0, f, _, _ => hasSum_fintype _ |>.summable
  | n + 1, f, hf0, hf => by
    have ih := summable_pi_nat_prod n hf0 hf
    have hprod : Summable fun p : ℕ × (Fin n → ℕ) ↦ f p.1 * ∏ i : Fin n, f (p.2 i) :=
      Summable.mul_of_nonneg hf ih (fun k ↦ hf0 k)
        (fun μ ↦ Finset.prod_nonneg fun i _ ↦ hf0 (μ i))
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun μ ↦ (μ 0, fun i ↦ μ (Fin.succ i))
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun μ ↦ Fin.cons_self_tail μ
        right_inv := fun p ↦ by
          ext
          · simp
          · simp }
    have hcomp := hprod.comp_injective e.injective
    refine hcomp.congr fun μ ↦ ?_
    change f (μ 0) * ∏ i : Fin n, f (μ (Fin.succ i)) = ∏ i : Fin (n + 1), f (μ i)
    rw [Fin.prod_univ_succ]

/-- Single-coordinate polynomial-geometric majorant factor $(k + 1)^P r^k$. -/
private irreducible_def polyGeomFactor (P : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  ((k + 1 : ℝ) ^ P) * r ^ k

/-- Nonnegativity of `polyGeomFactor` for $0 \le r$. -/
private lemma polyGeomFactor_nonneg (P : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (k : ℕ) :
    0 ≤ polyGeomFactor P r k := by
  rw [polyGeomFactor_def]
  exact mul_nonneg (pow_nonneg (by positivity) P) (pow_nonneg hr0 k)

/-- Summability of `polyGeomFactor P r` for $0 \le r < 1$. -/
private lemma summable_polyGeomFactor (P : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (polyGeomFactor P r) := by
  have h := summable_add_one_pow_mul_geometric P hr0 hr1
  exact h.congr fun k ↦ (polyGeomFactor_def P r k).symm

/-- Pointwise comparison bounding a Kirillov summand by a factored polynomial-geometric product
given a uniform Satake bound $\|\alpha_i\| \le M$. -/
private lemma kirillovSummand_le_prod_of_le (n : ℕ) {q M r : ℝ} (hq0 : 0 < q) (hM0 : 0 ≤ M)
    (hr0 : 0 ≤ r) (hr_eq : M ^ 2 / q = r) {α : Fin (n + 1) → ℂ}
    (hM_le : ∀ i : Fin (n + 1), ‖α i‖ ≤ M) (P : ℕ)
    (hP : P = 2 * ((n + 1) * (n + 1))) (μ : EffectiveCoweight n) :
    ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ coweightDeg n μ.1 ≤
      ∏ i : Fin n, polyGeomFactor P r (μ.1 i) := by
  set d := coweightDeg n μ.1
  have hschur_raw := norm_coweightSchur_le (n + 1) (mirabolicTorusEmbed n μ.1) α hM0 hM_le
  rw [coweightDeg_mirabolicEmbed] at hschur_raw
  have hsq_le :
      ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 ≤
        ((d + 1 : ℝ) ^ P) * (M ^ 2) ^ d := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hschur_raw 2
    have hrhs : (((d + 1 : ℝ) ^ ((n + 1) * (n + 1))) * M ^ d) ^ 2 =
        ((d + 1 : ℝ) ^ P) * (M ^ 2) ^ d := by
      rw [hP, mul_pow, ← pow_mul, mul_comm ((n + 1) * (n + 1)) 2, ← pow_mul, ← pow_mul,
        mul_comm d 2]
    exact hpow.trans_eq hrhs
  have hdiv_le :
      ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ d ≤
        ((d + 1 : ℝ) ^ P) * r ^ d := by
    calc
      ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ d
        ≤ (((d + 1 : ℝ) ^ P) * (M ^ 2) ^ d) / q ^ d :=
          div_le_div_of_nonneg_right hsq_le (pow_nonneg hq0.le d)
      _ = ((d + 1 : ℝ) ^ P) * ((M ^ 2) ^ d / q ^ d) := mul_div_assoc _ _ _
      _ = ((d + 1 : ℝ) ^ P) * r ^ d := by rw [← div_pow, hr_eq]
  have hd_prod_nat : d + 1 ≤ ∏ i : Fin n, (μ.1 i + 1) :=
    sum_add_one_le_prod_add_one Finset.univ μ.1
  have hd_prod_real : (d + 1 : ℝ) ≤ ∏ i : Fin n, (μ.1 i + 1 : ℝ) := by
    exact_mod_cast hd_prod_nat
  have hd_pow_le : ((d + 1 : ℝ) ^ P) ≤ (∏ i : Fin n, (μ.1 i + 1 : ℝ)) ^ P :=
    pow_le_pow_left₀ (by positivity) hd_prod_real P
  have hrd : r ^ d = ∏ i : Fin n, r ^ μ.1 i := by
    change r ^ (∑ i : Fin n, μ.1 i) = _
    exact (Finset.prod_pow_eq_pow_sum Finset.univ μ.1 r).symm
  calc
    ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ d
      ≤ ((d + 1 : ℝ) ^ P) * r ^ d := hdiv_le
    _ ≤ ((∏ i : Fin n, (μ.1 i + 1 : ℝ)) ^ P) * r ^ d :=
        mul_le_mul_of_nonneg_right hd_pow_le (pow_nonneg hr0 d)
    _ = (∏ i : Fin n, ((μ.1 i + 1 : ℝ) ^ P)) * (∏ i : Fin n, r ^ μ.1 i) := by
        rw [Finset.prod_pow, hrd]
    _ = ∏ i : Fin n, (((μ.1 i + 1 : ℝ) ^ P) * r ^ μ.1 i) := Finset.prod_mul_distrib.symm
    _ = ∏ i : Fin n, polyGeomFactor P r (μ.1 i) := by
        refine Finset.prod_congr rfl fun i _ ↦ (polyGeomFactor_def P r (μ.1 i)).symm

/-- Uniform strict-to-nonstrict norm upper bound over `Fin m` without lattice `Finset.sup'`. -/
private lemma exists_norm_bound_lt :
    ∀ (m : ℕ) {B : ℝ}, 0 < B → ∀ (β : Fin m → ℂ), (∀ i : Fin m, ‖β i‖ < B) →
      ∃ M : ℝ, 0 ≤ M ∧ M < B ∧ ∀ i : Fin m, ‖β i‖ ≤ M
  | 0, _, hB, _, _ => ⟨0, le_rfl, hB, fun i ↦ Fin.elim0 i⟩
  | m + 1, _, hB, β, hβ => by
    obtain ⟨M', hM'0, hM'lt, hM'le⟩ :=
      exists_norm_bound_lt m hB (fun j : Fin m ↦ β (Fin.succ j)) fun j ↦ hβ (Fin.succ j)
    refine ⟨max ‖β 0‖ M', le_max_of_le_right hM'0, max_lt (hβ 0) hM'lt, fun i ↦ ?_⟩
    refine Fin.cases (le_max_left _ _) (fun j ↦ ?_) i
    exact le_trans (hM'le j) (le_max_right _ _)

/-- Whenever $1 < q$ and $\|\alpha_i\| < \sqrt{q}$ for all $i$, the full multi-coweight mirabolic
Kirillov $L^2$-series over `EffectiveCoweight n` is summable. -/
theorem summable_kirillov_of_norm_lt_sqrt (n : ℕ) {q : ℝ} (hq : 1 < q) {α : Fin (n + 1) → ℂ}
    (hα : ∀ i : Fin (n + 1), ‖α i‖ < Real.sqrt q) :
    Summable fun μ : EffectiveCoweight n ↦
      ‖casselmanShalikaVal (n + 1) q α (fun i ↦ (mirabolicTorusEmbed n μ.1 i : ℤ))‖ ^ 2 *
        q ^ twoRhoWeight n μ.1 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  obtain ⟨M, hM0, hM_lt, hM_le⟩ :=
    exists_norm_bound_lt (n + 1) (Real.sqrt_pos.mpr hq0) α hα
  have hr0 : 0 ≤ M ^ 2 / q := div_nonneg (sq_nonneg M) hq0.le
  have hr1 : M ^ 2 / q < 1 := by
    rw [div_lt_one hq0]
    have hsq : M ^ 2 < (Real.sqrt q) ^ 2 := pow_lt_pow_left₀ hM_lt hM0 two_ne_zero
    rwa [Real.sq_sqrt hq0.le] at hsq
  let P : ℕ := 2 * ((n + 1) * (n + 1))
  have h1d : Summable (polyGeomFactor P (M ^ 2 / q)) :=
    summable_polyGeomFactor P hr0 hr1
  have hpi : Summable fun ν : Fin n → ℕ ↦ ∏ i : Fin n, polyGeomFactor P (M ^ 2 / q) (ν i) :=
    summable_pi_nat_prod n (polyGeomFactor_nonneg P hr0) h1d
  have hsub : Summable fun μ : EffectiveCoweight n ↦
      ∏ i : Fin n, polyGeomFactor P (M ^ 2 / q) (μ.1 i) :=
    (hpi.comp_injective Subtype.val_injective).congr fun _ ↦ rfl
  have hdom : Summable fun μ : EffectiveCoweight n ↦
      ‖coweightSchur (n + 1) (mirabolicTorusEmbed n μ.1) α‖ ^ 2 / q ^ coweightDeg n μ.1 :=
    Summable.of_nonneg_of_le
      (fun μ ↦ div_nonneg (sq_nonneg _) (pow_nonneg hq0.le _))
      (kirillovSummand_le_prod_of_le n hq0 hM0 hr0 rfl hM_le P rfl)
      hsub
  exact hdom.congr fun μ ↦ (casselmanShalikaVal_mirabolicEmbed_norm_sq hq0 α μ).symm

/-- Canonical producer constructing a genuine `UnramifiedMirabolicKirillovSpace` whenever $1 < q$,
all $\alpha_i \ne 0$, and all $\|\alpha_i\| < \sqrt{q}$. -/
noncomputable def mkMirabolicKirillovSpaceOfNormLtSqrt (n : ℕ) {q : ℝ} (hq : 1 < q)
    {α : Fin (n + 1) → ℂ} (hα0 : ∀ i : Fin (n + 1), α i ≠ 0)
    (hα : ∀ i : Fin (n + 1), ‖α i‖ < Real.sqrt q) :
    UnramifiedMirabolicKirillovSpace n q α where
  one_lt_q := hq
  satake_ne_zero := hα0
  wSph := casselmanShalikaVal (n + 1) q α
  w_sph_eq _ := rfl
  summable_kirillov := summable_kirillov_of_norm_lt_sqrt n hq hα

/-- Canonical producer for any tempered unitary Satake tuple ($\|\alpha_i\| = 1$ for all $i$). -/
noncomputable def mkTemperedMirabolicKirillovSpace (n : ℕ) {q : ℝ} (hq : 1 < q)
    {α : Fin (n + 1) → ℂ} (htemp : ∀ i : Fin (n + 1), ‖α i‖ = 1) :
    UnramifiedMirabolicKirillovSpace n q α :=
  mkMirabolicKirillovSpaceOfNormLtSqrt n hq
    (fun i h0 ↦ by
      have hn1 := htemp i
      rw [h0, norm_zero] at hn1
      exact zero_ne_one hn1)
    (fun i ↦ by
      rw [htemp i]
      exact (Real.lt_sqrt zero_le_one).mpr (by simpa using hq))

/-- Concrete tempered unitary Satake pair $(1, -1)$ for $\mathrm{GL}_2$. -/
def gl2TemperedSatake : Fin 2 → ℂ :=
  ![1, -1]

/-- Unconditional mirabolic Kirillov space witness for the tempered $\mathrm{GL}_2$ Satake pair
$(1, -1)$. -/
noncomputable def gl2TemperedKirillovSpace {q : ℝ} (hq : 1 < q) :
    UnramifiedMirabolicKirillovSpace 1 q gl2TemperedSatake :=
  mkTemperedMirabolicKirillovSpace 1 hq fun i ↦ by
    fin_cases i
    · simp [gl2TemperedSatake]
    · simp [gl2TemperedSatake]

/-- Single-row hook Bessel summability for the tempered $\mathrm{GL}_2$ witness $(1, -1)$. -/
theorem summable_hook_gl2Tempered {q : ℝ} (hq : 1 < q) :
    Summable fun k : ℕ ↦ ‖coweightSchur 2 (hookCoweight 1 k) gl2TemperedSatake‖ ^ 2 / q ^ k :=
  summable_hook_coweightSchur_of_kirillovSpace le_rfl (gl2TemperedKirillovSpace hq)

/-- Concrete tempered unitary Satake triple $(1, i, -i)$ for $\mathrm{GL}_3$. -/
noncomputable def gl3TemperedSatake : Fin 3 → ℂ :=
  ![1, Complex.I, -Complex.I]

/-- Unconditional mirabolic Kirillov space witness for the tempered $\mathrm{GL}_3$ Satake triple
$(1, i, -i)$. -/
noncomputable def gl3TemperedKirillovSpace {q : ℝ} (hq : 1 < q) :
    UnramifiedMirabolicKirillovSpace 2 q gl3TemperedSatake :=
  mkTemperedMirabolicKirillovSpace 2 hq fun i ↦ by
    fin_cases i
    · simp [gl3TemperedSatake]
    · simp [gl3TemperedSatake]
    · simp [gl3TemperedSatake]

/-- Single-row hook Bessel summability for the tempered $\mathrm{GL}_3$ witness $(1, i, -i)$. -/
theorem summable_hook_gl3Tempered {q : ℝ} (hq : 1 < q) :
    Summable fun k : ℕ ↦ ‖coweightSchur 3 (hookCoweight 2 k) gl3TemperedSatake‖ ^ 2 / q ^ k :=
  summable_hook_coweightSchur_of_kirillovSpace (by decide) (gl3TemperedKirillovSpace hq)

/-- Concrete non-tempered unitary complementary-series Satake pair $(q^{1/4}, q^{-1/4})$ on
$\mathrm{GL}_2$. -/
noncomputable def gl2ComplementarySatake (q : ℝ) : Fin 2 → ℂ :=
  ![((q ^ (1 / 4 : ℝ) : ℝ) : ℂ), (((q ^ (1 / 4 : ℝ) : ℝ) : ℂ))⁻¹]

/-- Explicit non-temperedness witness: for $1 < q$, $\|\alpha_{\mathrm{comp}}(q)_0\| = q^{1/4} >
1$. -/
theorem one_lt_norm_gl2ComplementarySatake_zero {q : ℝ} (hq : 1 < q) :
    1 < ‖gl2ComplementarySatake q 0‖ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hrpos : 0 < q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 _
  simp only [gl2ComplementarySatake, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hrpos]
  exact Real.one_lt_rpow hq (by norm_num)

/-- Unconditional mirabolic Kirillov space witness for the non-tempered $\mathrm{GL}_2$
complementary-series Satake pair $(q^{1/4}, q^{-1/4})$. -/
noncomputable def gl2ComplementarySeriesKirillovSpace {q : ℝ} (hq : 1 < q) :
    UnramifiedMirabolicKirillovSpace 1 q (gl2ComplementarySatake q) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hrpos : 0 < q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hr_gt1 : 1 < q ^ (1 / 4 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  have hr_lt_sqrt : q ^ (1 / 4 : ℝ) < Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num)
  refine mkMirabolicKirillovSpaceOfNormLtSqrt 1 hq
    (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [gl2ComplementarySatake, Matrix.cons_val_zero, ne_eq, Complex.ofReal_eq_zero]
    exact hrpos.ne'
  · simp only [gl2ComplementarySatake, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
      inv_eq_zero, Complex.ofReal_eq_zero]
    exact hrpos.ne'
  · simp only [gl2ComplementarySatake, Matrix.cons_val_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hrpos]
    exact hr_lt_sqrt
  · simp only [gl2ComplementarySatake, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    have hinv_lt1 : (q ^ (1 / 4 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    exact lt_trans hinv_lt1 (lt_trans hr_gt1 hr_lt_sqrt)

/-- Single-row hook Bessel summability for the non-tempered $\mathrm{GL}_2$ complementary-series
witness $(q^{1/4}, q^{-1/4})$. -/
theorem summable_hook_gl2ComplementarySeries {q : ℝ} (hq : 1 < q) :
    Summable fun k : ℕ ↦
      ‖coweightSchur 2 (hookCoweight 1 k) (gl2ComplementarySatake q)‖ ^ 2 / q ^ k :=
  summable_hook_coweightSchur_of_kirillovSpace le_rfl (gl2ComplementarySeriesKirillovSpace hq)

/-- Satake parameter pair $(\sqrt{q}, (\sqrt{q})^{-1})$ of the non-generic trivial representation
of $\mathrm{GL}_2(F_v)$. -/
noncomputable def gl2TrivialSatake (q : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹]

/-- Divergence of the single-row hook Schur $L^2$-series at the trivial representation of
$\mathrm{GL}_2(F_v)$. -/
theorem not_summable_hook_gl2_trivial_rep {q : ℝ} (hq : 1 < q) :
    ¬ Summable fun k : ℕ ↦ ‖coweightSchur 2 (hookCoweight 1 k) (gl2TrivialSatake q)‖ ^ 2 / q ^ k :=
  by
  intro hsum
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hone_le : ∀ k : ℕ,
      1 ≤ ‖coweightSchur 2 (hookCoweight 1 k) (gl2TrivialSatake q)‖ ^ 2 / q ^ k := by
    intro k
    have heval : coweightSchur 2 (hookCoweight 1 k) (gl2TrivialSatake q) =
        ((∑ j ∈ Finset.range (k + 1), (Real.sqrt q)⁻¹ ^ (k - j) * (Real.sqrt q) ^ j : ℝ) : ℂ) := by
      rw [coweightSchur_hookCoweight_succ 0 k (gl2TrivialSatake q)]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlast : gl2TrivialSatake q 1 = ((Real.sqrt q : ℂ))⁻¹ := by
        simp [gl2TrivialSatake]
      have hinit : Fin.init (gl2TrivialSatake q) 0 = (Real.sqrt q : ℂ) := by
        simp [Fin.init, gl2TrivialSatake]
      rw [coweightSchur_hookCoweight_zero, hlast, hinit]
    have hreal_ge : (Real.sqrt q) ^ k ≤
        ∑ j ∈ Finset.range (k + 1), (Real.sqrt q)⁻¹ ^ (k - j) * (Real.sqrt q) ^ j := by
      have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
      have hle := Finset.single_le_sum
        (f := fun j ↦ (Real.sqrt q)⁻¹ ^ (k - j) * (Real.sqrt q) ^ j)
        (fun j _ ↦ by positivity) hmem
      simpa using hle
    have hnorm_ge : (Real.sqrt q) ^ k ≤
        ‖coweightSchur 2 (hookCoweight 1 k) (gl2TrivialSatake q)‖ := by
      rw [heval, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_trans (by positivity) hreal_ge)]
      exact hreal_ge
    have hsq_ge : q ^ k ≤ ‖coweightSchur 2 (hookCoweight 1 k) (gl2TrivialSatake q)‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hnorm_ge 2
      have hsq_q : ((Real.sqrt q) ^ k) ^ 2 = q ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hq0.le]
      rwa [hsq_q] at hpow
    exact (one_le_div (pow_pos hq0 k)).mpr hsq_ge
  have hconst : Summable fun _ : ℕ ↦ (1 : ℝ) :=
    Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) hone_le hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst.tendsto_atTop_zero)

/-- Sharpness counterexample: for $1 < q$, the mirabolic Kirillov $L^2$-series diverges at the
trivial representation's Satake parameters $(\sqrt{q}, (\sqrt{q})^{-1})$ on $\mathrm{GL}_2$,
demonstrating sharpness of the Jacquet–Shalika threshold $\|\alpha_i\| < \sqrt{q}$. -/
theorem not_kirillov_l2_gl2_trivial_rep {q : ℝ} (hq : 1 < q) :
    ¬ Summable fun μ : EffectiveCoweight 1 ↦
      ‖casselmanShalikaVal 2 q (gl2TrivialSatake q)
          (fun i ↦ (mirabolicTorusEmbed 1 μ.1 i : ℤ))‖ ^ 2 *
        q ^ twoRhoWeight 1 μ.1 := by
  intro hsum
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have h1 : (1 : ℕ) ≤ 1 := le_rfl
  have hcomp := hsum.comp_injective (hookEffectiveCoweight_injective h1)
  have hhook : Summable fun k : ℕ ↦
      ‖coweightSchur 2 (hookCoweight 1 k) (gl2TrivialSatake q)‖ ^ 2 / q ^ k := by
    refine hcomp.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [casselmanShalikaVal_mirabolicEmbed_norm_sq hq0 (gl2TrivialSatake q)
      (hookEffectiveCoweight 1 k)]
    rw [mirabolicEmbed_hookEffectiveCoweight h1, coweightDeg_hookEffectiveCoweight h1]
  exact not_summable_hook_gl2_trivial_rep hq hhook

/-- Consequently, no unitary mirabolic Kirillov space exists for the trivial representation's
Satake parameters $(\sqrt{q}, (\sqrt{q})^{-1})$ on $\mathrm{GL}_2(F_v)$. -/
theorem isEmpty_kirillovSpace_gl2_trivial_rep {q : ℝ} (hq : 1 < q) :
    IsEmpty (UnramifiedMirabolicKirillovSpace 1 q (gl2TrivialSatake q)) :=
  ⟨fun M ↦ not_kirillov_l2_gl2_trivial_rep hq (by simpa [M.w_sph_eq] using M.summable_kirillov)⟩

end ProducersAndSharpness

end AutomorphicForm
