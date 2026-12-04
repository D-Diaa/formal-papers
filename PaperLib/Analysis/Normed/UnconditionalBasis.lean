module

public import PaperLib.Analysis.C0DirectSum.Theory
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.BanachLocalTheory.Kahane
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.RCLike.Inner

/-!
# Unconditional Bases, Grothendieck's Inequality, and Uniqueness in `ℓ¹` and `ℓ²`

This module develops normalized unconditional Schauder bases over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`),
establishes Grothendieck's inequality over `ℝ` and `𝕜` via an elementary finite-sign-cube
Rademacher truncation argument, and proves under standard Lean axioms that both
`lp (fun _ : ℕ ↦ 𝕜) 2` (Köthe–Toeplitz / Bari) and `lp (fun _ : ℕ ↦ 𝕜) 1`
(Lindenstrauss–Pełczyński 1968) have a unique normalized unconditional basis up to equivalence.

## Main definitions

- `PaperLib.NormedSpace.NormalizedUnconditionalBasis`: a normalized unconditional Schauder basis
  `(vec, coord)` of a normed space `E` over `𝕜`, together with a finite unconditional constant.
- `PaperLib.NormedSpace.NormalizedUnconditionalBasis.initSubspace`: the `n`-th initial coordinate
  span `span 𝕜 {vec 0, ..., vec n} ≤ E`.
- `PaperLib.NormedSpace.NormalizedUnconditionalBasis.c0InitSum`: the `c₀`-direct sum
  `C0DirectSum 𝕜 (fun n ↦ b.initSubspace n)` of the initial coordinate spans.
- `PaperLib.NormedSpace.NormalizedUnconditionalBasis.Equivalent`: equivalence of two normalized
  unconditional bases via a topological `𝕜`-linear automorphism of `E`.
- `PaperLib.NormedSpace.HasUniqueUnconditionalBasis`: predicate asserting that `E` admits a
  normalized unconditional basis and every two such bases are equivalent.
- `PaperLib.NormedSpace.standardBasisLp`: the canonical unit-vector basis of
  `lp (fun _ : ℕ ↦ 𝕜) p` for `1 ≤ p < ∞`.

## Main results

- `PaperLib.NormedSpace.grothendieck_inequality_real`: Grothendieck's inequality over `ℝ` with
  explicit constant `162` (under standard Lean axioms).
- `PaperLib.NormedSpace.grothendieck_inequality`: Grothendieck's inequality over `𝕜 ∈ {ℝ, ℂ}` with
  explicit constant `324` (under standard Lean axioms).
- `PaperLib.NormedSpace.c0SumLpEquivC0InitSum`: surjective linear isometry
  `c0SumLp 𝕜 p ≃ₗᵢ[𝕜] (standardBasisLp 𝕜 p hp).c0InitSum` for every `1 ≤ p < ∞`.
- `PaperLib.NormedSpace.hasUniqueUnconditionalBasis_lp_two`: uniqueness of normalized
  unconditional basis in `lp (fun _ : ℕ ↦ 𝕜) 2` (under standard Lean axioms).
- `PaperLib.NormedSpace.hasUniqueUnconditionalBasis_lp_one`: uniqueness of normalized
  unconditional basis in `lp (fun _ : ℕ ↦ 𝕜) 1` (under standard Lean axioms).

- `\label{def:c0sum-unconditional-basis}`: `NormalizedUnconditionalBasis`, `initSubspace`,
  `c0InitSum`, `Equivalent`, `HasUniqueUnconditionalBasis`.
- `\label{thm:c0sum-grothendieck}`: `grothendieck_inequality_real`, `grothendieck_inequality`.
- `\label{prop:c0sum-standard-lp-basis}`: `standardBasisLp`, `c0SumLpEquivC0InitSum`.
- `\label{thm:c0sum-unique-ub-l1-l2}`: `hasUniqueUnconditionalBasis_lp_two`,
  `hasUniqueUnconditionalBasis_lp_one`.

## References

* A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques*,
  Bol. Soc. Mat. São Paulo **8** (1953), 1–79.
* J. Lindenstrauss and A. Pełczyński, *Absolutely summing operators in $\mathcal{L}_p$-spaces and
  their applications*, Studia Math. **29** (1968), 275–326, Theorems 4.1 and 6.1,
  DOI `10.4064/sm-29-3-275-326`.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I and II*, Classics in Mathematics,
  Springer, Berlin, 1996, Theorems 2.b.5, 2.b.6, and 2.b.10,
  DOI `10.1007/978-3-662-53294-2`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, Cham, 2016, Theorems 7.2.1 and 7.3.1,
  DOI `10.1007/978-3-319-31557-7`.
-/

public section

noncomputable section

open Filter Finset NormedSpace Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal ZeroAtInfty

namespace PaperLib.NormedSpace

/-! ### Part 1: Normalized Unconditional Schauder Bases -/

/-- A normalized unconditional Schauder basis of a normed space `E` over `𝕜 ∈ {ℝ, ℂ}` consists of
unit vectors `vec : ℕ → E`, biorthogonal continuous coordinate functionals `coord : ℕ → StrongDual
𝕜 E` realizing unconditional expansions `x = ∑' n, coord n x • vec n`, and a finite unconditional
basis constant `K > 0`. -/
@[ext]
structure NormalizedUnconditionalBasis (𝕜 : Type*) (E : Type*)
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  /-- The basis vectors indexed by `ℕ`. -/
  vec : ℕ → E
  /-- Every basis vector has norm `1`. -/
  norm_vec : ∀ n : ℕ, ‖vec n‖ = 1
  /-- The biorthogonal continuous coordinate functionals. -/
  coord : ℕ → StrongDual 𝕜 E
  /-- Unconditional basis expansion of every vector `x : E`. -/
  hasSum_repr : ∀ x : E, HasSum (fun n ↦ coord n x • vec n) x
  /-- Biorthogonality of `coord` and `vec`. -/
  coord_vec : ∀ m n : ℕ, coord m (vec n) = if m = n then 1 else 0
  /-- Existence of a finite unconditional sign-change constant on finite linear combinations. -/
  unconditional_const : ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (a : ℕ → 𝕜) (ε : ℕ → ℤˣ),
    ‖∑ n ∈ s, ε n • (a n • vec n)‖ ≤ K * ‖∑ n ∈ s, a n • vec n‖

namespace NormalizedUnconditionalBasis

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `n`-th initial finite-dimensional coordinate span `span 𝕜 {vec 0, ..., vec n} ≤ E`. -/
def initSubspace (b : NormalizedUnconditionalBasis 𝕜 E) (n : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (b.vec '' Set.Iic n)

/-- Unfolding lemma expressing `b.initSubspace n` as `Submodule.span 𝕜 (b.vec '' Set.Iic n)`. -/
theorem initSubspace_eq_span (b : NormalizedUnconditionalBasis 𝕜 E) (n : ℕ) :
    b.initSubspace n = Submodule.span 𝕜 (b.vec '' Set.Iic n) := by
  unfold initSubspace; rfl

/-- The `c₀`-direct sum `C0DirectSum 𝕜 (fun n ↦ b.initSubspace n)` of the initial coordinate spans
of a normalized unconditional basis `b`. -/
abbrev c0InitSum (b : NormalizedUnconditionalBasis 𝕜 E) :=
  C0DirectSum 𝕜 (fun n : ℕ ↦ b.initSubspace n)

/-- Every basis vector `b.vec k` with `k ≤ n` belongs to `b.initSubspace n`. -/
theorem vec_mem_initSubspace (b : NormalizedUnconditionalBasis 𝕜 E) {k n : ℕ} (hk : k ≤ n) :
    b.vec k ∈ b.initSubspace n :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- Applying `b.coord m` to a finite linear combination extracts the `m`-th coefficient. -/
theorem coord_sum_smul (b : NormalizedUnconditionalBasis 𝕜 E) (s : Finset ℕ) (a : ℕ → 𝕜) (m : ℕ) :
    b.coord m (∑ n ∈ s, a n • b.vec n) = if m ∈ s then a m else 0 := by
  classical
  rw [map_sum]
  calc ∑ n ∈ s, b.coord m (a n • b.vec n)
      = ∑ n ∈ s, if m = n then a n else 0 := by
        refine sum_congr rfl fun n _ ↦ ?_
        rw [map_smul, b.coord_vec]
        by_cases h : m = n <;> simp [h]
    _ = if m ∈ s then a m else 0 := by
        by_cases hm : m ∈ s
        · rw [ite_eq_left_iff.2 fun h ↦ (h hm).elim, sum_eq_single m]
          · simp
          · intro n _ hnm; simp [Ne.symm hnm]
          · intro h; exact (h hm).elim
        · rw [ite_eq_right_iff.2 fun h ↦ (hm h).elim]
          refine sum_eq_zero fun n hn ↦ ?_
          have hne : m ≠ n := fun h ↦ hm (h ▸ hn)
          simp [hne]

/-- Two normalized unconditional bases `b₁, b₂` of `E` are equivalent if there is a topological
`𝕜`-linear automorphism `T : E ≃L[𝕜] E` sending `b₁.vec n` to `b₂.vec n` for every `n : ℕ`. -/
def Equivalent (b₁ b₂ : NormalizedUnconditionalBasis 𝕜 E) : Prop :=
  ∃ T : E ≃L[𝕜] E, ∀ n : ℕ, T (b₁.vec n) = b₂.vec n

theorem Equivalent.refl (b : NormalizedUnconditionalBasis 𝕜 E) : b.Equivalent b :=
  ⟨ContinuousLinearEquiv.refl 𝕜 E, fun _ ↦ rfl⟩

theorem Equivalent.symm {b₁ b₂ : NormalizedUnconditionalBasis 𝕜 E} (h : b₁.Equivalent b₂) :
    b₂.Equivalent b₁ := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T.symm, fun n ↦ ?_⟩
  rw [← hT n, T.symm_apply_apply]

theorem Equivalent.trans {b₁ b₂ b₃ : NormalizedUnconditionalBasis 𝕜 E}
    (h₁₂ : b₁.Equivalent b₂) (h₂₃ : b₂.Equivalent b₃) : b₁.Equivalent b₃ := by
  obtain ⟨T₁, hT₁⟩ := h₁₂
  obtain ⟨T₂, hT₂⟩ := h₂₃
  refine ⟨T₁.trans T₂, fun n ↦ ?_⟩
  simp [hT₁ n, hT₂ n]

end NormalizedUnconditionalBasis

/-- A normed space `E` over `𝕜` has a unique normalized unconditional basis if it admits at least
one normalized unconditional basis and every two normalized unconditional bases are equivalent. -/
def HasUniqueUnconditionalBasis (𝕜 : Type*) (E : Type*)
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  Nonempty (NormalizedUnconditionalBasis 𝕜 E) ∧
  ∀ b₁ b₂ : NormalizedUnconditionalBasis 𝕜 E, b₁.Equivalent b₂

theorem hasUniqueUnconditionalBasis_iff (𝕜 : Type*) (E : Type*)
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasUniqueUnconditionalBasis 𝕜 E ↔
      Nonempty (NormalizedUnconditionalBasis 𝕜 E) ∧
      ∀ b₁ b₂ : NormalizedUnconditionalBasis 𝕜 E, b₁.Equivalent b₂ :=
  Iff.rfl

/-! ### Part 2: Elementary Rademacher-Truncation Proof of Grothendieck's Inequality -/

section Grothendieck

private lemma norm_rclike_I_le_one (𝕜 : Type*) [RCLike 𝕜] : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  by_cases h : (RCLike.I : 𝕜) = 0
  · simp [h]
  · exact (RCLike.norm_I_of_ne_zero h).le

private lemma expect_mul_rademacher_lin {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (𝔼 σ : Fin d → ℤˣ, (∑ k, (σ k : ℝ) * u.ofLp k) * (∑ k, (σ k : ℝ) * v.ofLp k)) =
      ⟪u, v⟫_ℝ := by
  have hsq (w : EuclideanSpace ℝ (Fin d)) :
      (𝔼 σ : Fin d → ℤˣ, (∑ k, (σ k : ℝ) * w.ofLp k) ^ 2) = ‖w‖ ^ 2 := by
    have h1 := TauCeti.expect_norm_sum_units_smul_sq ℝ (fun k : Fin d ↦ w.ofLp k)
    have h2 : (𝔼 σ : Fin d → ℤˣ, (∑ k, (σ k : ℝ) * w.ofLp k) ^ 2) =
        ∑ k : Fin d, ‖w.ofLp k‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul] using h1
    rw [h2, PiLp.norm_sq_eq_of_L2]
  have hpol (σ : Fin d → ℤˣ) :
      (∑ k, (σ k : ℝ) * u.ofLp k) * (∑ k, (σ k : ℝ) * v.ofLp k) =
        ((∑ k, (σ k : ℝ) * (u + v).ofLp k) ^ 2 - (∑ k, (σ k : ℝ) * (u - v).ofLp k) ^ 2) / 4 := by
    have hadd : ∑ k, (σ k : ℝ) * (u + v).ofLp k =
        (∑ k, (σ k : ℝ) * u.ofLp k) + (∑ k, (σ k : ℝ) * v.ofLp k) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ ↦ by simp [mul_add]
    have hsub : ∑ k, (σ k : ℝ) * (u - v).ofLp k =
        (∑ k, (σ k : ℝ) * u.ofLp k) - (∑ k, (σ k : ℝ) * v.ofLp k) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by simp [mul_sub]
    rw [hadd, hsub]; ring
  rw [expect_congr rfl fun σ _ ↦ hpol σ, ← expect_div, expect_sub_distrib, hsq (u + v),
    hsq (u - v), norm_add_sq_real, norm_sub_sq_real]
  ring

private lemma grothendieck_inequality_real_euclidean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) {M : ℝ}
    (hA : ∀ (s : ι → ℝ) (t : κ → ℝ), (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
      |∑ i, ∑ j, A i j * s i * t j| ≤ M) :
    ∀ (d : ℕ) (x : ι → EuclideanSpace ℝ (Fin d)) (y : κ → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖x i‖ ≤ 1) → (∀ j, ‖y j‖ ≤ 1) →
      |∑ i, ∑ j, A i j * ⟪x i, y j⟫_ℝ| ≤ 162 * M := by
  classical
  let S : Set ℝ :=
    {r : ℝ | ∃ (d : ℕ) (x : ι → EuclideanSpace ℝ (Fin d)) (y : κ → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖x i‖ ≤ 1) ∧ (∀ j, ‖y j‖ ≤ 1) ∧ r = |∑ i, ∑ j, A i j * ⟪x i, y j⟫_ℝ|}
  have hS_ne : S.Nonempty :=
    ⟨|∑ i, ∑ j, A i j * ⟪(0 : EuclideanSpace ℝ (Fin 0)), 0⟫_ℝ|, 0, fun _ ↦ 0, fun _ ↦ 0,
      fun _ ↦ by simp, fun _ ↦ by simp, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
    rintro r ⟨d, x, y, hx, hy, rfl⟩
    calc |∑ i, ∑ j, A i j * ⟪x i, y j⟫_ℝ|
        ≤ ∑ i, |∑ j, A i j * ⟪x i, y j⟫_ℝ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |A i j * ⟪x i, y j⟫_ℝ| := sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |A i j| := by
          refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hip : |⟪x i, y j⟫_ℝ| ≤ 1 :=
            (abs_real_inner_le_norm (x i) (y j)).trans <|
              (mul_le_mul (hx i) (hy j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          simpa using mul_le_mul_of_nonneg_left hip (abs_nonneg (A i j))
  set K : ℝ := sSup S
  have hmem_le (d : ℕ) (x : ι → EuclideanSpace ℝ (Fin d)) (y : κ → EuclideanSpace ℝ (Fin d))
      (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
      |∑ i, ∑ j, A i j * ⟪x i, y j⟫_ℝ| ≤ K :=
    le_csSup hS_bdd ⟨d, x, y, hx, hy, rfl⟩
  have hK_le : K ≤ 36 * M + (7 / 9 : ℝ) * K := by
    refine csSup_le hS_ne ?_
    rintro r ⟨d, x, y, hx, hy, rfl⟩
    let Ω := Fin d → ℤˣ
    let eΩ : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
    have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
    let sΩ : ℝ := (Real.sqrt (Fintype.card Ω))⁻¹
    have hsΩ_sq : sΩ ^ 2 = (Fintype.card Ω : ℝ)⁻¹ := by simp [sΩ, Real.sq_sqrt hcard_pos.le]
    let toEuc (f : Ω → ℝ) : EuclideanSpace ℝ (Fin (Fintype.card Ω)) :=
      WithLp.toLp 2 (fun t ↦ sΩ * f (eΩ.symm t))
    have hinner_toEuc (f g : Ω → ℝ) :
        ⟪toEuc f, toEuc g⟫_ℝ = 𝔼 σ : Ω, f σ * g σ := by
      rw [PiLp.inner_apply]
      have hsum : ∑ t : Fin (Fintype.card Ω), (sΩ * g (eΩ.symm t)) * (sΩ * f (eΩ.symm t)) =
          (Fintype.card Ω : ℝ)⁻¹ * ∑ σ : Ω, f σ * g σ := by
        have h1 (t : Fin (Fintype.card Ω)) :
            (sΩ * g (eΩ.symm t)) * (sΩ * f (eΩ.symm t)) =
              sΩ ^ 2 * (f (eΩ.symm t) * g (eΩ.symm t)) := by ring
        simp_rw [h1, ← mul_sum, hsΩ_sq]
        congr 1; exact eΩ.symm.sum_comp (fun σ ↦ f σ * g σ)
      simpa [toEuc, RCLike.inner_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using hsum
    have hnorm_sq_toEuc (f : Ω → ℝ) : ‖toEuc f‖ ^ 2 = 𝔼 σ : Ω, f σ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinner_toEuc]
      exact expect_congr rfl fun σ _ ↦ by ring
    let X (w : EuclideanSpace ℝ (Fin d)) (σ : Ω) : ℝ := ∑ k : Fin d, (σ k : ℝ) * w.ofLp k
    let X1 (w : EuclideanSpace ℝ (Fin d)) (σ : Ω) : ℝ := if |X w σ| ≤ 6 then X w σ else 0
    let X2 (w : EuclideanSpace ℝ (Fin d)) (σ : Ω) : ℝ := X w σ - X1 w σ
    have hX1_abs (w : EuclideanSpace ℝ (Fin d)) (σ : Ω) : |X1 w σ| ≤ 6 := by
      dsimp [X1]
      split_ifs with h
      · exact h
      · norm_num
    have hX1_norm (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ ≤ 1) : ‖toEuc (X1 w)‖ ≤ 1 := by
      have hsq : ‖toEuc (X1 w)‖ ^ 2 ≤ 1 ^ 2 := by
        rw [hnorm_sq_toEuc]
        calc 𝔼 σ : Ω, X1 w σ ^ 2
            ≤ 𝔼 σ : Ω, X w σ ^ 2 := expect_le_expect fun σ _ ↦ by
              dsimp [X1]
              split_ifs
              · exact le_rfl
              · simp [sq_nonneg]
          _ = ⟪w, w⟫_ℝ := by simpa [sq] using expect_mul_rademacher_lin w w
          _ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
          _ ≤ 1 ^ 2 := by nlinarith [norm_nonneg w]
      nlinarith [norm_nonneg (toEuc (X1 w))]
    have hX2_norm (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ ≤ 1) :
        ‖(3 : ℝ) • toEuc (X2 w)‖ ≤ 1 := by
      have hsq_le : ‖toEuc (X2 w)‖ ^ 2 ≤ (1 / 9 : ℝ) := by
        rw [hnorm_sq_toEuc]
        have hpt (σ : Ω) : X2 w σ ^ 2 ≤ (1 / 36 : ℝ) * X w σ ^ 4 := by
          dsimp [X2, X1]
          split_ifs with h
          · simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0)]; positivity
          · push Not at h
            simp only [sub_zero]
            have h6 : (36 : ℝ) ≤ X w σ ^ 2 := by nlinarith [sq_abs (X w σ)]
            have h4 : 36 * X w σ ^ 2 ≤ X w σ ^ 4 := by nlinarith [sq_nonneg (X w σ)]
            linarith
        have h4 : (𝔼 σ : Ω, X w σ ^ 4) ≤ 3 * ‖w‖ ^ 4 := by
          simpa [X] using TauCeti.expect_sum_units_smul_pow_four_le w.ofLp
        have hw4 : ‖w‖ ^ 4 ≤ 1 := by
          have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
          nlinarith [sq_nonneg ‖w‖]
        calc 𝔼 σ : Ω, X2 w σ ^ 2
            ≤ 𝔼 σ : Ω, (1 / 36 : ℝ) * X w σ ^ 4 := expect_le_expect fun σ _ ↦ hpt σ
          _ = (1 / 36 : ℝ) * 𝔼 σ : Ω, X w σ ^ 4 := (mul_expect _ _ _).symm
          _ ≤ (1 / 36 : ℝ) * (3 * ‖w‖ ^ 4) := by gcongr
          _ ≤ (1 / 36 : ℝ) * (3 * 1) := by gcongr
          _ ≤ (1 / 9 : ℝ) := by norm_num
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [norm_nonneg (toEuc (X2 w))]
    have hterm1 : |∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X1 (y j))⟫_ℝ| ≤ 36 * M := by
      have heq : ∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X1 (y j))⟫_ℝ =
          𝔼 σ : Ω, ∑ i, ∑ j, A i j * X1 (x i) σ * X1 (y j) σ := by
        simp_rw [hinner_toEuc]
        calc ∑ i, ∑ j, A i j * 𝔼 σ : Ω, X1 (x i) σ * X1 (y j) σ
            = ∑ i, ∑ j, 𝔼 σ : Ω, A i j * X1 (x i) σ * X1 (y j) σ :=
              sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
                rw [mul_expect]; exact expect_congr rfl fun σ _ ↦ by ring
          _ = ∑ i, 𝔼 σ : Ω, ∑ j, A i j * X1 (x i) σ * X1 (y j) σ :=
              sum_congr rfl fun i _ ↦ by rw [expect_sum_comm]
          _ = 𝔼 σ : Ω, ∑ i, ∑ j, A i j * X1 (x i) σ * X1 (y j) σ := by rw [expect_sum_comm]
      rw [heq]
      have hpt (σ : Ω) : |∑ i, ∑ j, A i j * X1 (x i) σ * X1 (y j) σ| ≤ 36 * M := by
        have hsc := hA (fun i ↦ X1 (x i) σ / 6) (fun j ↦ X1 (y j) σ / 6)
          (fun i ↦ by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
            linarith [hX1_abs (x i) σ])
          (fun j ↦ by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
            linarith [hX1_abs (y j) σ])
        have hfac : ∑ i, ∑ j, A i j * X1 (x i) σ * X1 (y j) σ =
            36 * ∑ i, ∑ j, A i j * (X1 (x i) σ / 6) * (X1 (y j) σ / 6) := by
          rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        rw [hfac, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 36)]; linarith
      calc |𝔼 σ : Ω, ∑ i, ∑ j, A i j * X1 (x i) σ * X1 (y j) σ|
          ≤ 𝔼 σ : Ω, |∑ i, ∑ j, A i j * X1 (x i) σ * X1 (y j) σ| := by
            rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
              abs_of_pos hcard_pos]
            exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hcard_pos.le
        _ ≤ 𝔼 σ : Ω, (36 * M) := expect_le_expect fun σ _ ↦ hpt σ
        _ = 36 * M := expect_const univ_nonempty _
    have hterm2 : |∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X2 (y j))⟫_ℝ| ≤ (1 / 3 : ℝ) * K := by
      have hsc := hmem_le (Fintype.card Ω) (fun i ↦ toEuc (X1 (x i)))
        (fun j ↦ (3 : ℝ) • toEuc (X2 (y j))) (fun i ↦ hX1_norm (x i) (hx i))
        (fun j ↦ hX2_norm (y j) (hy j))
      have hfac : ∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), (3 : ℝ) • toEuc (X2 (y j))⟫_ℝ =
          3 * ∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X2 (y j))⟫_ℝ := by
        rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right]; ring
      rw [hfac, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hsc; linarith
    have hterm3 : |∑ i, ∑ j, A i j * ⟪toEuc (X2 (x i)), toEuc (X1 (y j))⟫_ℝ| ≤ (1 / 3 : ℝ) * K := by
      have hsc := hmem_le (Fintype.card Ω) (fun i ↦ (3 : ℝ) • toEuc (X2 (x i)))
        (fun j ↦ toEuc (X1 (y j))) (fun i ↦ hX2_norm (x i) (hx i))
        (fun j ↦ hX1_norm (y j) (hy j))
      have hfac : ∑ i, ∑ j, A i j * ⟪(3 : ℝ) • toEuc (X2 (x i)), toEuc (X1 (y j))⟫_ℝ =
          3 * ∑ i, ∑ j, A i j * ⟪toEuc (X2 (x i)), toEuc (X1 (y j))⟫_ℝ := by
        rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left]; ring
      rw [hfac, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hsc; linarith
    have hterm4 : |∑ i, ∑ j, A i j * ⟪toEuc (X2 (x i)), toEuc (X2 (y j))⟫_ℝ| ≤ (1 / 9 : ℝ) * K := by
      have hsc := hmem_le (Fintype.card Ω) (fun i ↦ (3 : ℝ) • toEuc (X2 (x i)))
        (fun j ↦ (3 : ℝ) • toEuc (X2 (y j))) (fun i ↦ hX2_norm (x i) (hx i))
        (fun j ↦ hX2_norm (y j) (hy j))
      have hfac : ∑ i, ∑ j, A i j * ⟪(3 : ℝ) • toEuc (X2 (x i)), (3 : ℝ) • toEuc (X2 (y j))⟫_ℝ =
          9 * ∑ i, ∑ j, A i j * ⟪toEuc (X2 (x i)), toEuc (X2 (y j))⟫_ℝ := by
        rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [hfac, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at hsc; linarith
    have hdecomp : ∑ i, ∑ j, A i j * ⟪x i, y j⟫_ℝ =
        (∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X1 (y j))⟫_ℝ) +
        (∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X2 (y j))⟫_ℝ) +
        (∑ i, ∑ j, A i j * ⟪toEuc (X2 (x i)), toEuc (X1 (y j))⟫_ℝ) +
        (∑ i, ∑ j, A i j * ⟪toEuc (X2 (x i)), toEuc (X2 (y j))⟫_ℝ) := by
      have hpair (i : ι) (j : κ) :
          ⟪x i, y j⟫_ℝ =
            ⟪toEuc (X1 (x i)), toEuc (X1 (y j))⟫_ℝ + ⟪toEuc (X1 (x i)), toEuc (X2 (y j))⟫_ℝ +
            ⟪toEuc (X2 (x i)), toEuc (X1 (y j))⟫_ℝ + ⟪toEuc (X2 (x i)), toEuc (X2 (y j))⟫_ℝ := by
        rw [← expect_mul_rademacher_lin (x i) (y j)]
        simp_rw [hinner_toEuc]
        rw [← expect_add_distrib, ← expect_add_distrib, ← expect_add_distrib]
        exact expect_congr rfl fun σ _ ↦ by dsimp [X2]; ring
      simp_rw [hpair, mul_add, sum_add_distrib]
    rw [hdecomp]
    have htri := abs_add_le
      ((∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X1 (y j))⟫_ℝ) +
       (∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X2 (y j))⟫_ℝ) +
       (∑ i, ∑ j, A i j * ⟪toEuc (X2 (x i)), toEuc (X1 (y j))⟫_ℝ))
      (∑ i, ∑ j, A i j * ⟪toEuc (X2 (x i)), toEuc (X2 (y j))⟫_ℝ)
    have htri2 := abs_add_le
      ((∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X1 (y j))⟫_ℝ) +
       (∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X2 (y j))⟫_ℝ))
      (∑ i, ∑ j, A i j * ⟪toEuc (X2 (x i)), toEuc (X1 (y j))⟫_ℝ)
    have htri3 := abs_add_le
      (∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X1 (y j))⟫_ℝ)
      (∑ i, ∑ j, A i j * ⟪toEuc (X1 (x i)), toEuc (X2 (y j))⟫_ℝ)
    linarith
  have hK_bound : K ≤ 162 * M := by linarith
  intro d x y hx hy
  exact (hmem_le d x y hx hy).trans hK_bound

/-- **Grothendieck's inequality over `ℝ` (under standard Lean axioms)**: for any finite real
matrix `A` whose `ℓ_∞ × ℓ_∞` bilinear form is bounded by `M ≥ 0`, the Hilbert-space bilinear form
evaluated on any unit vectors in any real inner product space `H` is bounded by `162 * M`. -/
theorem grothendieck_inequality_real {ι κ H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ι → κ → ℝ) {M : ℝ}
    (hA : ∀ (s : ι → ℝ) (t : κ → ℝ), (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
      |∑ i, ∑ j, A i j * s i * t j| ≤ M)
    (x : ι → H) (y : κ → H) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * ⟪x i, y j⟫_ℝ| ≤ 162 * M := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range x ∪ Set.range y)
  have hfd : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range x).union (Set.finite_range y))
  let b := stdOrthonormalBasis ℝ S
  let x' : ι → EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) := fun i ↦
    b.repr ⟨x i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let y' : κ → EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) := fun j ↦
    b.repr ⟨y j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
  have hinner (i : ι) (j : κ) : ⟪x' i, y' j⟫_ℝ = ⟪x i, y j⟫_ℝ := by
    simp [x', y']
  simpa only [hinner] using grothendieck_inequality_real_euclidean A hA (Module.finrank ℝ S) x' y'
    (fun i ↦ by simpa [x'] using hx i) (fun j ↦ by simpa [y'] using hy j)

/-- **Grothendieck's inequality over `𝕜 ∈ {ℝ, ℂ}` (under standard Lean axioms)**: for any finite
matrix `A : ι → κ → 𝕜` whose `ℓ_∞ × ℓ_∞` bilinear form is bounded by `M ≥ 0`, the inner-product
bilinear form evaluated on unit vectors in any `𝕜`-inner product space `H` is bounded by
`324 * M`. -/
theorem grothendieck_inequality {𝕜 ι κ H : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (A : ι → κ → 𝕜) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ (s : ι → 𝕜) (t : κ → 𝕜), (∀ i, ‖s i‖ ≤ 1) → (∀ j, ‖t j‖ ≤ 1) →
      ‖∑ i, ∑ j, A i j * s i * t j‖ ≤ M)
    (x : ι → H) (y : κ → H) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    ‖∑ i, ∑ j, A i j * ⟪x i, y j⟫_𝕜‖ ≤ 324 * M := by
  let S : 𝕜 := ∑ i, ∑ j, A i j * ⟪x i, y j⟫_𝕜
  by_cases hS : S = 0
  · rw [show (∑ i, ∑ j, A i j * ⟪x i, y j⟫_𝕜) = 0 from hS, norm_zero]; positivity
  let c : 𝕜 := (starRingEnd 𝕜 S) / ((‖S‖ : ℝ) : 𝕜)
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.2 hS),
      div_self (norm_pos_iff.2 hS).ne']
  have hS_re : ‖S‖ = RCLike.re (c * S) := by
    have hcs : c * S = ((‖S‖ : ℝ) : 𝕜) := by
      have hmul : starRingEnd 𝕜 S * S = ((‖S‖ : ℝ) : 𝕜) * ((‖S‖ : ℝ) : 𝕜) := by
        rw [RCLike.conj_mul, sq]
      rw [show c * S = (starRingEnd 𝕜 S * S) / ((‖S‖ : ℝ) : 𝕜) by ring, hmul,
        mul_div_cancel_right₀ _ (RCLike.ofReal_ne_zero.2 (norm_pos_iff.2 hS).ne')]
    rw [hcs, RCLike.ofReal_re]
  let B : ι → κ → 𝕜 := fun i j ↦ c * A i j
  have hB (s : ι → 𝕜) (t : κ → 𝕜) (hs : ∀ i, ‖s i‖ ≤ 1) (ht : ∀ j, ‖t j‖ ≤ 1) :
      ‖∑ i, ∑ j, B i j * s i * t j‖ ≤ M := by
    have hfac : ∑ i, ∑ j, B i j * s i * t j = c * ∑ i, ∑ j, A i j * s i * t j := by
      rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by dsimp [B]; ring
    rw [hfac, norm_mul, hc_norm, one_mul]; exact hA s t hs ht
  let instR : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  have hre_bound : |∑ i, ∑ j, RCLike.re (B i j) * @inner ℝ H instR.toInner (x i) (y j)| ≤
      162 * M := by
    refine @grothendieck_inequality_real ι κ H _ _ _ instR (fun i j ↦ RCLike.re (B i j)) M
      ?_ x y hx hy
    intro s t hs ht
    have hsum_re : ∑ i, ∑ j, RCLike.re (B i j) * s i * t j =
        RCLike.re (∑ i, ∑ j, B i j * (s i : 𝕜) * (t j : 𝕜)) := by
      rw [map_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc (B i j), ← RCLike.ofReal_mul, RCLike.mul_re (B i j), RCLike.ofReal_re,
        RCLike.ofReal_im, mul_zero, sub_zero, mul_assoc]
    rw [hsum_re]
    exact (RCLike.abs_re_le_norm _).trans <| hB (fun i ↦ (s i : 𝕜)) (fun j ↦ (t j : 𝕜))
      (fun i ↦ by rw [RCLike.norm_ofReal]; exact hs i)
      (fun j ↦ by rw [RCLike.norm_ofReal]; exact ht j)
  let yI : κ → H := fun j ↦ (-RCLike.I : 𝕜) • y j
  have hyI (j : κ) : ‖yI j‖ ≤ 1 := by
    dsimp [yI]; rw [norm_smul, norm_neg]
    exact (mul_le_mul (norm_rclike_I_le_one 𝕜) (hy j) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have him_bound : |∑ i, ∑ j, RCLike.im (B i j) * @inner ℝ H instR.toInner (x i) (yI j)| ≤
      162 * M := by
    refine @grothendieck_inequality_real ι κ H _ _ _ instR (fun i j ↦ RCLike.im (B i j)) M
      ?_ x yI hx hyI
    intro s t hs ht
    have hsum_im : ∑ i, ∑ j, RCLike.im (B i j) * s i * t j =
        RCLike.im (∑ i, ∑ j, B i j * (s i : 𝕜) * (t j : 𝕜)) := by
      rw [map_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc (B i j), ← RCLike.ofReal_mul, RCLike.mul_im (B i j), RCLike.ofReal_re,
        RCLike.ofReal_im, mul_zero, zero_add, mul_assoc]
    rw [hsum_im]
    exact (RCLike.abs_im_le_norm _).trans <| hB (fun i ↦ (s i : 𝕜)) (fun j ↦ (t j : 𝕜))
      (fun i ↦ by rw [RCLike.norm_ofReal]; exact hs i)
      (fun j ↦ by rw [RCLike.norm_ofReal]; exact ht j)
  have hre_split : RCLike.re (c * S) =
      (∑ i, ∑ j, RCLike.re (B i j) * @inner ℝ H instR.toInner (x i) (y j)) -
      (∑ i, ∑ j, RCLike.im (B i j) * @inner ℝ H instR.toInner (x i) (yI j)) := by
    have hfac : c * S = ∑ i, ∑ j, B i j * ⟪x i, y j⟫_𝕜 := by
      dsimp [S, B]; rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    rw [hfac, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.mul_re]
    have him_eq : RCLike.im (B i j) * RCLike.im ⟪x i, y j⟫_𝕜 =
        RCLike.im (B i j) * @inner ℝ H instR.toInner (x i) (yI j) := by
      change RCLike.im (B i j) * RCLike.im ⟪x i, y j⟫_𝕜 =
        RCLike.im (B i j) * RCLike.re ⟪x i, (-RCLike.I : 𝕜) • y j⟫_𝕜
      rw [inner_smul_right, neg_mul, map_neg, RCLike.I_mul_re, neg_neg]
    rw [him_eq]; rfl
  change ‖S‖ ≤ 324 * M
  rw [hS_re, hre_split]
  have h1 := le_abs_self (∑ i, ∑ j, RCLike.re (B i j) * @inner ℝ H instR.toInner (x i) (y j))
  have h2 := neg_le_abs (∑ i, ∑ j, RCLike.im (B i j) * @inner ℝ H instR.toInner (x i) (yI j))
  linarith

end Grothendieck

/-! ### Part 3: Canonical Basis of `ℓ^p` and Isometric Identification of `c0SumLp` -/

section StandardLpBasis

variable (𝕜 : Type*) [RCLike 𝕜]

private abbrev lpSingle (p : ℝ≥0∞) (n : ℕ) (c : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) p :=
  lp.single (E := fun _ : ℕ ↦ 𝕜) p n c

private lemma lp_sum_apply {α : Type*} {p : ℝ≥0∞} (s : Finset α)
    (f : α → lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, (f i) k := by
  let ev : lp (fun _ : ℕ ↦ 𝕜) p →+ 𝕜 :=
    { toFun := fun g ↦ g k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact map_sum ev f s

/-- The canonical unit-vector basis `e_n = lp.single p n 1` of `lp (fun _ : ℕ ↦ 𝕜) p` for
`1 ≤ p < ∞`. -/
def standardBasisLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    NormalizedUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) where
  vec n := lpSingle 𝕜 p n 1
  norm_vec n := by
    dsimp [lpSingle]
    rw [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_one]
  coord n := LinearMap.mkContinuous
    { toFun := fun f ↦ f n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' f n
  hasSum_repr f := by
    refine (lp.hasSum_single hp f).congr_fun fun n ↦ ?_
    change f n • lpSingle 𝕜 p n 1 = lpSingle 𝕜 p n (f n)
    dsimp [lpSingle]
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  coord_vec m n := by
    change (lpSingle 𝕜 p n 1) m = if m = n then 1 else 0
    dsimp [lpSingle]; rw [Pi.single_apply]
  unconditional_const := by
    refine ⟨1, zero_lt_one, fun s a ε ↦ ?_⟩
    rw [one_mul]
    have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    have hcoord (k : ℕ) :
        ‖(∑ n ∈ s, ε n • (a n • lpSingle 𝕜 p n 1)) k‖ =
          ‖(∑ n ∈ s, a n • lpSingle 𝕜 p n 1) k‖ := by
      rw [lp_sum_apply, lp_sum_apply]
      by_cases hk : k ∈ s
      · rw [sum_eq_single k, sum_eq_single k]
        · change ‖(ε k : ℤ) • (a k * (lpSingle 𝕜 p k 1) k)‖ =
            ‖a k * (lpSingle 𝕜 p k 1) k‖
          rcases Int.units_eq_one_or (ε k) with hε | hε <;> simp [hε]
        · intro n _ hnk
          change a n * (lpSingle 𝕜 p n 1) k = 0
          dsimp [lpSingle]; rw [Pi.single_eq_of_ne (Ne.symm hnk), mul_zero]
        · intro h; exact (h hk).elim
        · intro n _ hnk
          change (ε n : ℤ) • (a n * (lpSingle 𝕜 p n 1) k) = 0
          dsimp [lpSingle]; rw [Pi.single_eq_of_ne (Ne.symm hnk), mul_zero, smul_zero]
        · intro h; exact (h hk).elim
      · have hz1 : ∑ n ∈ s, (ε n • (a n • lpSingle 𝕜 p n 1)) k = 0 :=
          sum_eq_zero fun n hn ↦ by
            have hne : k ≠ n := fun h ↦ hk (h ▸ hn)
            change (ε n : ℤ) • (a n * (lpSingle 𝕜 p n 1) k) = 0
            dsimp [lpSingle]; rw [Pi.single_eq_of_ne hne, mul_zero, smul_zero]
        have hz2 : ∑ n ∈ s, (a n • lpSingle 𝕜 p n 1) k = 0 :=
          sum_eq_zero fun n hn ↦ by
            have hne : k ≠ n := fun h ↦ hk (h ▸ hn)
            change a n * (lpSingle 𝕜 p n 1) k = 0
            dsimp [lpSingle]; rw [Pi.single_eq_of_ne hne, mul_zero]
        rw [hz1, hz2]
    rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
    exact le_of_eq (by congr 1; exact tsum_congr fun k ↦ by rw [hcoord k])

private theorem mem_initSubspace_standardBasisLp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (n : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    x ∈ (standardBasisLp 𝕜 p hp).initSubspace n ↔ ∀ k : ℕ, n < k → x k = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ ∀ k, n < k → y k = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, hm, rfl⟩ k hk
      change (lpSingle 𝕜 p m 1) k = 0
      dsimp [lpSingle]; rw [Pi.single_eq_of_ne (Nat.ne_of_gt (lt_of_le_of_lt hm hk))]
    · intro k _; rfl
    · intro u v _ _ hu hv k hk
      change u k + v k = 0; rw [hu k hk, hv k hk, add_zero]
    · intro c u _ hu k hk
      change c * u k = 0; rw [hu k hk, mul_zero]
  · intro hx
    have hrepr : x = ∑ i : Fin (n + 1), x i.1 • (standardBasisLp 𝕜 p hp).vec i.1 := by
      ext k
      rw [lp_sum_apply]
      by_cases hk : k ≤ n
      · let ik : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
        rw [sum_eq_single ik]
        · change x k = x k * (lpSingle 𝕜 p k 1) k
          dsimp [lpSingle]; rw [Pi.single_eq_same, mul_one]
        · intro i _ hik
          change x i.1 * (lpSingle 𝕜 p i.1 1) k = 0
          dsimp [lpSingle]; rw [Pi.single_eq_of_ne (fun h ↦ hik (Fin.ext h.symm)), mul_zero]
        · intro h; exact (h (mem_univ ik)).elim
      · rw [hx k (Nat.lt_of_not_ge hk), eq_comm]
        refine sum_eq_zero fun i _ ↦ ?_
        change x i.1 * (lpSingle 𝕜 p i.1 1) k = 0
        have hne : k ≠ i.1 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.le_of_lt_succ i.2)
          (Nat.lt_of_not_ge hk))
        dsimp [lpSingle]; rw [Pi.single_eq_of_ne hne, mul_zero]
    rw [hrepr]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact (standardBasisLp 𝕜 p hp).vec_mem_initSubspace (Nat.le_of_lt_succ i.2)

/-- Fiberwise surjective linear isometry `PiLp p (Fin (n + 1) → 𝕜) ≃ₗᵢ[𝕜] initSubspace n`
for the canonical basis of `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`). -/
def piLpEquivStandardInitSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    PiLp p (fun _ : Fin (n + 1) ↦ 𝕜) ≃ₗᵢ[𝕜] (standardBasisLp 𝕜 p hp).initSubspace n := by
  let toFun : PiLp p (fun _ : Fin (n + 1) ↦ 𝕜) → (standardBasisLp 𝕜 p hp).initSubspace n :=
    fun v ↦ ⟨∑ i : Fin (n + 1), v.ofLp i • (standardBasisLp 𝕜 p hp).vec i.1,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        ((standardBasisLp 𝕜 p hp).vec_mem_initSubspace (Nat.le_of_lt_succ i.2))⟩
  let invFun : (standardBasisLp 𝕜 p hp).initSubspace n → PiLp p (fun _ : Fin (n + 1) ↦ 𝕜) :=
    fun x ↦ WithLp.toLp p (fun i : Fin (n + 1) ↦ x.1 i.1)
  have hval (v : PiLp p (fun _ : Fin (n + 1) ↦ 𝕜)) (k : ℕ) :
      (toFun v).1 k = if hk : k < n + 1 then v.ofLp ⟨k, hk⟩ else 0 := by
    change (∑ i : Fin (n + 1), v.ofLp i • (standardBasisLp 𝕜 p hp).vec i.1) k = _
    rw [lp_sum_apply]
    split_ifs with hk
    · rw [sum_eq_single ⟨k, hk⟩]
      · change v.ofLp ⟨k, hk⟩ * (lpSingle 𝕜 p k 1) k = v.ofLp ⟨k, hk⟩
        dsimp [lpSingle]; rw [Pi.single_eq_same, mul_one]
      · intro i _ hik
        change v.ofLp i * (lpSingle 𝕜 p i.1 1) k = 0
        dsimp [lpSingle]; rw [Pi.single_eq_of_ne (fun h ↦ hik (Fin.ext h.symm)), mul_zero]
      · intro h; exact (h (mem_univ _)).elim
    · refine sum_eq_zero fun i _ ↦ ?_
      change v.ofLp i * (lpSingle 𝕜 p i.1 1) k = 0
      dsimp [lpSingle]; rw [Pi.single_eq_of_ne (fun h ↦ hk (by rw [h]; exact i.2)), mul_zero]
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := fun u v ↦ Subtype.ext <| lp.ext <| funext fun k ↦ by
        change (toFun (u + v)).1 k = (toFun u).1 k + (toFun v).1 k
        rw [hval, hval, hval]; split_ifs <;> simp
      map_smul' := fun c v ↦ Subtype.ext <| lp.ext <| funext fun k ↦ by
        change (toFun (c • v)).1 k = c * (toFun v).1 k
        rw [hval, hval]; split_ifs <;> simp
      left_inv := fun v ↦ by
        ext i; change (toFun v).1 i.1 = v.ofLp i
        rw [hval]; simp [i.2]
      right_inv := fun x ↦ Subtype.ext <| lp.ext <| funext fun k ↦ by
        rw [hval]
        split_ifs with hk
        · rfl
        · exact ((mem_initSubspace_standardBasisLp_iff 𝕜 hp n x.1).1 x.2 k
            (Nat.lt_of_succ_le (Nat.le_of_not_lt hk))).symm
      norm_map' := fun v ↦ by
        have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
        change ‖(toFun v).1‖ = ‖v‖
        rw [lp.norm_eq_tsum_rpow hp_pos, PiLp.norm_eq_sum hp_pos]
        congr 1
        rw [tsum_eq_sum (s := Finset.range (n + 1))]
        · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖(toFun v).1 k‖ ^ p.toReal) (n + 1)]
          exact sum_congr rfl fun i _ ↦ by rw [hval v i.1]; simp [i.2]
        · intro k hk
          have hnot : ¬ k < n + 1 := by simpa [Finset.mem_range] using hk
          rw [hval v k]; simp [hnot, Real.zero_rpow hp_pos.ne'] }

/-- Surjective linear isometry between the model space `c0SumLp 𝕜 p` and the `c₀`-direct sum
`(standardBasisLp 𝕜 p hp).c0InitSum` of initial coordinate spans of `lp (fun _ : ℕ ↦ 𝕜) p`
for every `1 ≤ p < ∞`. -/
def c0SumLpEquivC0InitSum (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    c0SumLp 𝕜 p ≃ₗᵢ[𝕜] (standardBasisLp 𝕜 p hp).c0InitSum := by
  let e (n : ℕ) := piLpEquivStandardInitSubspace 𝕜 p hp n
  refine
    { toFun := fun x ↦ C0DirectSum.mk (fun n ↦ e n (x n)) <| by
        simpa only [LinearIsometryEquiv.norm_map] using x.tendsto_norm_cofinite
      invFun := fun y ↦ C0DirectSum.mk (fun n ↦ (e n).symm (y n)) <| by
        simpa only [LinearIsometryEquiv.norm_map] using y.tendsto_norm_cofinite
      map_add' := fun x y ↦ C0DirectSum.ext <| funext fun n ↦ (e n).map_add (x n) (y n)
      map_smul' := fun c x ↦ C0DirectSum.ext <| funext fun n ↦ (e n).map_smul c (x n)
      left_inv := fun x ↦ C0DirectSum.ext <| funext fun n ↦ (e n).symm_apply_apply (x n)
      right_inv := fun y ↦ C0DirectSum.ext <| funext fun n ↦ (e n).apply_symm_apply (y n)
      norm_map' := fun x ↦ by
        rw [C0DirectSum.norm_def, C0DirectSum.norm_def]
        exact iSup_congr fun n ↦ (e n).norm_map (x n) }

end StandardLpBasis

/-! ### Part 4: Uniqueness of Normalized Unconditional Basis in `ℓ²` and `ℓ¹` -/

section UniqueUnconditionalBasis

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem equivalent_standardBasisLp_of_bounds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (b : NormalizedUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c * (∑ n ∈ s, ‖a n‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖∑ n ∈ s, a n • b.vec n‖)
    (hupper : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ n ∈ s, a n • b.vec n‖ ≤ C * (∑ n ∈ s, ‖a n‖ ^ p.toReal) ^ (1 / p.toReal)) :
    (standardBasisLp 𝕜 p hp).Equivalent b := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hsum_coord_le (x : lp (fun _ : ℕ ↦ 𝕜) p) (s : Finset ℕ) :
      ∑ n ∈ s, ‖b.coord n x‖ ^ p.toReal ≤ (‖x‖ / c) ^ p.toReal := by
    have hlim : Tendsto (fun t : Finset ℕ ↦ ‖∑ n ∈ t, b.coord n x • b.vec n‖ / c)
        atTop (𝓝 (‖x‖ / c)) := (b.hasSum_repr x).norm.div_const c
    have hle_lim : (∑ n ∈ s, ‖b.coord n x‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖x‖ / c := by
      refine ge_of_tendsto hlim (eventually_atTop.2 ⟨s, fun t hst ↦ ?_⟩)
      have hsub : ∑ n ∈ s, ‖b.coord n x‖ ^ p.toReal ≤ ∑ n ∈ t, ‖b.coord n x‖ ^ p.toReal :=
        sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hrpow : (∑ n ∈ s, ‖b.coord n x‖ ^ p.toReal) ^ (1 / p.toReal) ≤
          (∑ n ∈ t, ‖b.coord n x‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub
          (one_div_nonneg.2 hp_pos.le)
      rw [le_div_iff₀ hc, mul_comm]
      exact (mul_le_mul_of_nonneg_left hrpow hc.le).trans (hlower t fun n ↦ b.coord n x)
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
      hle_lim hp_pos.le
    rwa [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
  have hmem_coord (x : lp (fun _ : ℕ ↦ 𝕜) p) : Memℓp (fun n ↦ b.coord n x) p :=
    (memℓp_gen_iff hp_pos).2 <|
      summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (hsum_coord_le x)
  let R : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨fun n ↦ b.coord n x, hmem_coord x⟩
        map_add' := fun x y ↦ lp.ext <| funext fun n ↦ (b.coord n).map_add x y
        map_smul' := fun r x ↦ lp.ext <| funext fun n ↦ (b.coord n).map_smul r x }
      (c⁻¹) fun x ↦ by
        rw [lp.norm_eq_tsum_rpow hp_pos]
        have htsum : ∑' n, ‖b.coord n x‖ ^ p.toReal ≤ (‖x‖ / c) ^ p.toReal :=
          Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            fun N ↦ hsum_coord_le x (Finset.range N)
        calc (∑' n, ‖b.coord n x‖ ^ p.toReal) ^ (1 / p.toReal)
            ≤ ((‖x‖ / c) ^ p.toReal) ^ (1 / p.toReal) :=
              Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) htsum
                (one_div_nonneg.2 hp_pos.le)
          _ = ‖x‖ / c := by
              rw [← Real.rpow_mul (div_nonneg (norm_nonneg _) hc.le),
                mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ = c⁻¹ * ‖x‖ := by rw [div_eq_inv_mul]
  have hSummable_S (a : lp (fun _ : ℕ ↦ 𝕜) p) : Summable (fun n ↦ a n • b.vec n) := by
    rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
    intro ε hε
    have ha_sum : Summable (fun n ↦ ‖a n‖ ^ p.toReal) := (memℓp_gen_iff hp_pos).1 (lp.memℓp a)
    obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.1 ha_sum) ((ε / (2 * C)) ^ p.toReal)
      (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
    refine ⟨s₀, fun s hs t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff : (∑ n ∈ s, a n • b.vec n) - (∑ n ∈ t, a n • b.vec n) =
        ∑ n ∈ s \ t, a n • b.vec n - ∑ n ∈ t \ s, a n • b.vec n := by
      have hs1 : ∑ n ∈ s, a n • b.vec n =
          ∑ n ∈ s \ t, a n • b.vec n + ∑ n ∈ s ∩ t, a n • b.vec n := by
        rw [← sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
      have ht1 : ∑ n ∈ t, a n • b.vec n =
          ∑ n ∈ t \ s, a n • b.vec n + ∑ n ∈ s ∩ t, a n • b.vec n := by
        rw [Finset.inter_comm, ← sum_union (Finset.disjoint_sdiff_inter t s),
          Finset.sdiff_union_inter]
      rw [hs1, ht1]; abel
    have htail (u : Finset ℕ) (hu : Disjoint u s₀) : ‖∑ n ∈ u, a n • b.vec n‖ < ε / 2 := by
      have hsum_lt : ∑ n ∈ u, ‖a n‖ ^ p.toReal < (ε / (2 * C)) ^ p.toReal := by
        have := hs₀ u hu
        rwa [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at this
      have hrpow_lt : (∑ n ∈ u, ‖a n‖ ^ p.toReal) ^ (1 / p.toReal) < ε / (2 * C) := by
        calc (∑ n ∈ u, ‖a n‖ ^ p.toReal) ^ (1 / p.toReal)
            < ((ε / (2 * C)) ^ p.toReal) ^ (1 / p.toReal) :=
              Real.rpow_lt_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_lt
                (one_div_pos.2 hp_pos)
          _ = ε / (2 * C) := by
              rw [← Real.rpow_mul (div_nonneg hε.le (by positivity)),
                mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      calc ‖∑ n ∈ u, a n • b.vec n‖
          ≤ C * (∑ n ∈ u, ‖a n‖ ^ p.toReal) ^ (1 / p.toReal) := hupper u fun n ↦ a n
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hrpow_lt hC
        _ = ε / 2 := by field_simp [hC.ne']
    rw [hdiff]
    calc ‖∑ n ∈ s \ t, a n • b.vec n - ∑ n ∈ t \ s, a n • b.vec n‖
        ≤ ‖∑ n ∈ s \ t, a n • b.vec n‖ + ‖∑ n ∈ t \ s, a n • b.vec n‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (htail _ (disjoint_sdiff_self_left.mono_right ht))
          (htail _ (disjoint_sdiff_self_left.mono_right hs))
      _ = ε := add_halves ε
  let S : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    LinearMap.mkContinuous
      { toFun := fun a ↦ ∑' n, a n • b.vec n
        map_add' := fun a₁ a₂ ↦ by
          have h12 : HasSum (fun n ↦ (a₁ + a₂) n • b.vec n)
              ((∑' n, a₁ n • b.vec n) + (∑' n, a₂ n • b.vec n)) := by
            convert (hSummable_S a₁).hasSum.add (hSummable_S a₂).hasSum using 1
            funext n; exact add_smul (a₁ n) (a₂ n) (b.vec n)
          exact h12.tsum_eq
        map_smul' := fun r a ↦ by
          have h1 : HasSum (fun n ↦ (r • a) n • b.vec n) (r • ∑' n, a n • b.vec n) := by
            convert (hSummable_S a).hasSum.const_smul r using 1
            funext n; exact smul_assoc r (a n) (b.vec n)
          exact h1.tsum_eq }
      C fun a ↦ by
        have hlim : Tendsto (fun s : Finset ℕ ↦ ‖∑ n ∈ s, a n • b.vec n‖)
            atTop (𝓝 ‖∑' n, a n • b.vec n‖) := (hSummable_S a).hasSum.norm
        refine le_of_tendsto hlim (Eventually.of_forall fun s ↦ (hupper s fun n ↦ a n).trans ?_)
        gcongr
        have ha_sum : Summable (fun n ↦ ‖a n‖ ^ p.toReal) :=
          (memℓp_gen_iff hp_pos).1 (lp.memℓp a)
        rw [lp.norm_eq_tsum_rpow hp_pos]
        exact Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (ha_sum.sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (one_div_nonneg.2 hp_pos.le)
  have hSR : Function.LeftInverse S R := fun x ↦ (b.hasSum_repr x).tsum_eq
  have hRS : Function.RightInverse S R := by
    intro a; ext m
    change b.coord m (∑' n, a n • b.vec n) = a m
    have hmap : HasSum (fun n ↦ b.coord m (a n • b.vec n)) (b.coord m (∑' n, a n • b.vec n)) :=
      (hSummable_S a).hasSum.map (b.coord m).toLinearMap (b.coord m).continuous
    rw [← hmap.tsum_eq]
    have hterm (n : ℕ) : b.coord m (a n • b.vec n) = if n = m then a m else 0 := by
      rw [map_smul, b.coord_vec]
      by_cases h : n = m
      · subst h; simp
      · simp [Ne.symm h, h]
    simp [hterm]
  refine ⟨ContinuousLinearEquiv.equivOfInverse S R hRS hSR, fun n ↦ ?_⟩
  change ∑' m, (lpSingle 𝕜 p n 1) m • b.vec m = b.vec n
  have hterm (m : ℕ) : (lpSingle 𝕜 p n 1) m • b.vec m = if m = n then b.vec n else 0 := by
    dsimp [lpSingle]; rw [Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  simp_rw [hterm]; simp

end UniqueUnconditionalBasis

/-- **Köthe–Toeplitz / Bari theorem (under standard Lean axioms)**: the Hilbert sequence space
`lp (fun _ : ℕ ↦ 𝕜) 2` has a unique normalized unconditional basis up to equivalence. -/
theorem hasUniqueUnconditionalBasis_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    HasUniqueUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by simp
  refine ⟨⟨standardBasisLp 𝕜 2 h2ne⟩, fun b₁ b₂ ↦ ?_⟩
  have hequiv (b : NormalizedUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :
      (standardBasisLp 𝕜 2 h2ne).Equivalent b := by
    obtain ⟨K, hK, hunc⟩ := b.unconditional_const
    have hrad_id (s : Finset ℕ) (a : ℕ → 𝕜) :
        (𝔼 ε : s → ℤˣ, ‖∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)‖ ^ 2) =
          ∑ n ∈ s, ‖a n‖ ^ 2 := by
      have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hnorm_sq (f : lp (fun _ : ℕ ↦ 𝕜) 2) : ‖f‖ ^ 2 = ∑' k : ℕ, ‖f k‖ ^ 2 := by
        simpa [ENNReal.toReal_ofNat] using lp.norm_rpow_eq_tsum h2pos f
      have hsumm (ε : s → ℤˣ) :
          Summable (fun k : ℕ ↦ ‖(∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)) k‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat] using
          (memℓp_gen_iff h2pos).1 (lp.memℓp (∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)))
      have heval (ε : s → ℤˣ) (k : ℕ) :
          (∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)) k =
            ∑ n ∈ s.attach, ε n • (a n.1 * (b.vec n.1) k) := by
        rw [lp_sum_apply]
        exact sum_congr rfl fun n _ ↦ by rw [Units.smul_def, Units.smul_def]; rfl
      calc (𝔼 ε : s → ℤˣ, ‖∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)‖ ^ 2)
          = (Fintype.card (s → ℤˣ) : ℝ)⁻¹ *
              ∑ ε : s → ℤˣ, ∑' k : ℕ, ‖(∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)) k‖ ^ 2 := by
            rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
            congr 1; exact sum_congr rfl fun ε _ ↦ hnorm_sq _
        _ = (Fintype.card (s → ℤˣ) : ℝ)⁻¹ *
              ∑' k : ℕ, ∑ ε : s → ℤˣ, ‖(∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)) k‖ ^ 2 := by
            rw [Summable.tsum_finsetSum fun ε _ ↦ hsumm ε]
        _ = ∑' k : ℕ, (𝔼 ε : s → ℤˣ, ‖(∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)) k‖ ^ 2) := by
            rw [← tsum_mul_left]
            exact tsum_congr fun k ↦ by rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
        _ = ∑' k : ℕ, ∑ n ∈ s.attach, ‖a n.1 * (b.vec n.1) k‖ ^ 2 := by
            refine tsum_congr fun k ↦ ?_
            simp_rw [heval]
            simpa using TauCeti.expect_norm_sum_units_smul_sq 𝕜
              (fun n : s ↦ a n.1 * (b.vec n.1) k)
        _ = ∑ n ∈ s.attach, ∑' k : ℕ, ‖a n.1‖ ^ 2 * ‖(b.vec n.1) k‖ ^ 2 := by
            have hsumm_n (n : s) : Summable (fun k : ℕ ↦ ‖a n.1‖ ^ 2 * ‖(b.vec n.1) k‖ ^ 2) :=
              (by simpa [ENNReal.toReal_ofNat] using
                (memℓp_gen_iff h2pos).1 (lp.memℓp (b.vec n.1)) :
                Summable (fun k : ℕ ↦ ‖(b.vec n.1) k‖ ^ 2)).mul_left _
            rw [← Summable.tsum_finsetSum fun n _ ↦ hsumm_n n]
            exact tsum_congr fun k ↦ sum_congr rfl fun n _ ↦ by rw [norm_mul, mul_pow]
        _ = ∑ n ∈ s.attach, ‖a n.1‖ ^ 2 * ‖b.vec n.1‖ ^ 2 :=
            sum_congr rfl fun n _ ↦ by rw [tsum_mul_left, hnorm_sq (b.vec n.1)]
        _ = ∑ n ∈ s, ‖a n‖ ^ 2 := by
            simp_rw [b.norm_vec, one_pow, mul_one]; exact sum_attach s (fun n ↦ ‖a n‖ ^ 2)
    refine equivalent_standardBasisLp_of_bounds h2ne b (inv_pos.2 hK) hK ?_ ?_
    · intro s a
      have hsq : (∑ n ∈ s, ‖a n‖ ^ 2) ≤ (K * ‖∑ n ∈ s, a n • b.vec n‖) ^ 2 := by
        rw [← hrad_id s a]
        have hpt (ε : s → ℤˣ) :
            ‖∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)‖ ^ 2 ≤
              (K * ‖∑ n ∈ s, a n • b.vec n‖) ^ 2 := by
          let ε' : ℕ → ℤˣ := fun n ↦ if h : n ∈ s then ε ⟨n, h⟩ else 1
          have heq : ∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1) =
              ∑ n ∈ s, ε' n • (a n • b.vec n) := by
            rw [← sum_attach s (fun n ↦ ε' n • (a n • b.vec n))]
            exact sum_congr rfl fun n _ ↦ by simp [ε', n.2]
          rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) (hunc s a ε') 2
        calc (𝔼 ε : s → ℤˣ, ‖∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)‖ ^ 2)
            ≤ 𝔼 _ : s → ℤˣ, (K * ‖∑ n ∈ s, a n • b.vec n‖) ^ 2 :=
              expect_le_expect fun ε _ ↦ hpt ε
          _ = (K * ‖∑ n ∈ s, a n • b.vec n‖) ^ 2 := expect_const univ_nonempty _
      have hr : (∑ n ∈ s, ‖a n‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) ≤
          K * ‖∑ n ∈ s, a n • b.vec n‖ := by
        have h1 : Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) ≤ K * ‖∑ n ∈ s, a n • b.vec n‖ :=
          Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩
        simpa [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow] using h1
      rw [inv_mul_le_iff₀ hK]; exact hr
    · intro s a
      have hsq : ‖∑ n ∈ s, a n • b.vec n‖ ^ 2 ≤ K ^ 2 * (∑ n ∈ s, ‖a n‖ ^ 2) := by
        rw [← hrad_id s a, mul_expect]
        have hpt (ε : s → ℤˣ) :
            ‖∑ n ∈ s, a n • b.vec n‖ ^ 2 ≤
              K ^ 2 * ‖∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)‖ ^ 2 := by
          let ε' : ℕ → ℤˣ := fun n ↦ if h : n ∈ s then ε ⟨n, h⟩ else 1
          let a' : ℕ → 𝕜 := fun n ↦ ((ε' n : ℤ) : 𝕜) * a n
          have h1 : ∑ n ∈ s, ε' n • (a' n • b.vec n) = ∑ n ∈ s, a n • b.vec n :=
            sum_congr rfl fun n _ ↦ by
              rcases Int.units_eq_one_or (ε' n) with h | h <;> simp [a', h]
          have h2 : ∑ n ∈ s, a' n • b.vec n = ∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1) := by
            rw [← sum_attach s (fun n ↦ a' n • b.vec n)]
            refine sum_congr rfl fun n _ ↦ ?_
            have hε : ε' n.1 = ε n := by simp [ε', n.2]
            rcases Int.units_eq_one_or (ε n) with h | h <;> simp [a', hε, h]
          have hle := hunc s a' ε'; rw [h1, h2] at hle
          calc ‖∑ n ∈ s, a n • b.vec n‖ ^ 2
              ≤ (K * ‖∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ = K ^ 2 * ‖∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)‖ ^ 2 := mul_pow _ _ _
        calc ‖∑ n ∈ s, a n • b.vec n‖ ^ 2
            = 𝔼 _ : s → ℤˣ, ‖∑ n ∈ s, a n • b.vec n‖ ^ 2 := (expect_const univ_nonempty _).symm
          _ ≤ 𝔼 ε : s → ℤˣ, K ^ 2 * ‖∑ n ∈ s.attach, ε n • (a n.1 • b.vec n.1)‖ ^ 2 :=
              expect_le_expect fun ε _ ↦ hpt ε
      have hr : ‖∑ n ∈ s, a n • b.vec n‖ ≤ K * Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) := by
        rw [← Real.sqrt_sq hK.le, ← Real.sqrt_mul (sq_nonneg K)]
        exact Real.le_sqrt_of_sq_le hsq
      simpa [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow] using hr
  exact (hequiv b₁).symm.trans (hequiv b₂)

section UniqueUnconditionalBasisL1

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_add_sum_real_mul_le_of_signs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {B : ℝ} (s : Finset ℕ) (v : ℕ → E) :
    ∀ (w : E), (∀ ε : ℕ → ℤˣ, ‖w + ∑ n ∈ s, ε n • v n‖ ≤ B) →
    ∀ t : ℕ → ℝ, (∀ n ∈ s, |t n| ≤ 1) → ‖w + ∑ n ∈ s, (t n : 𝕜) • v n‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro w hs t _; simpa using hs (fun _ ↦ 1)
  | @insert k s hk ih =>
    intro w hs t ht
    have htk : |t k| ≤ 1 := ht k (mem_insert_self k s)
    let p : ℝ := (1 + t k) / 2
    let q : ℝ := (1 - t k) / 2
    have hp : 0 ≤ p := by dsimp [p]; linarith [(abs_le.1 htk).1]
    have hq : 0 ≤ q := by dsimp [q]; linarith [(abs_le.1 htk).2]
    have hpq : p + q = 1 := by dsimp [p, q]; ring
    have hsp : w + ∑ n ∈ insert k s, (t n : 𝕜) • v n =
        (p : 𝕜) • ((w + v k) + ∑ n ∈ s, (t n : 𝕜) • v n) +
        (q : 𝕜) • ((w - v k) + ∑ n ∈ s, (t n : 𝕜) • v n) := by
      rw [sum_insert hk]
      have htk_eq : (t k : 𝕜) = (p : 𝕜) - (q : 𝕜) := by
        have : t k = p - q := by dsimp [p, q]; ring
        rw [this, RCLike.ofReal_sub]
      rw [htk_eq, sub_smul, smul_add, smul_add, smul_add, smul_sub]
      have h1 (z : E) : (p : 𝕜) • z + (q : 𝕜) • z = z := by
        rw [← add_smul, ← RCLike.ofReal_add, hpq, RCLike.ofReal_one, one_smul]
      have hw := h1 w; have hsum := h1 (∑ n ∈ s, (t n : 𝕜) • v n)
      calc w + (((p : 𝕜) • v k - (q : 𝕜) • v k) + ∑ n ∈ s, (t n : 𝕜) • v n)
          = ((p : 𝕜) • w + (q : 𝕜) • w) + (((p : 𝕜) • v k - (q : 𝕜) • v k) +
              ((p : 𝕜) • ∑ n ∈ s, (t n : 𝕜) • v n + (q : 𝕜) • ∑ n ∈ s, (t n : 𝕜) • v n)) := by
            rw [hw, hsum]
        _ = ((p : 𝕜) • w + (p : 𝕜) • v k + (p : 𝕜) • ∑ n ∈ s, (t n : 𝕜) • v n) +
              ((q : 𝕜) • w - (q : 𝕜) • v k + (q : 𝕜) • ∑ n ∈ s, (t n : 𝕜) • v n) := by abel
    have hpos : ‖(w + v k) + ∑ n ∈ s, (t n : 𝕜) • v n‖ ≤ B :=
      ih (w + v k) (fun ε ↦ by
        let ε' : ℕ → ℤˣ := fun n ↦ if n = k then 1 else ε n
        have heq : w + ∑ n ∈ insert k s, ε' n • v n = (w + v k) + ∑ n ∈ s, ε n • v n := by
          rw [sum_insert hk, add_assoc]
          have hfirst : ε' k • v k = v k := by simp [ε']
          have hrest : ∑ n ∈ s, ε' n • v n = ∑ n ∈ s, ε n • v n :=
            sum_congr rfl fun n hn ↦ by
              have hne : n ≠ k := fun h ↦ hk (h ▸ hn); simp [ε', hne]
          rw [hfirst, hrest]
        simpa [heq] using hs ε') t (fun n hn ↦ ht n (mem_insert_of_mem hn))
    have hneg : ‖(w - v k) + ∑ n ∈ s, (t n : 𝕜) • v n‖ ≤ B :=
      ih (w - v k) (fun ε ↦ by
        let ε' : ℕ → ℤˣ := fun n ↦ if n = k then -1 else ε n
        have heq : w + ∑ n ∈ insert k s, ε' n • v n = (w - v k) + ∑ n ∈ s, ε n • v n := by
          rw [sum_insert hk, sub_eq_add_neg, add_assoc]
          have hfirst : ε' k • v k = -v k := by simp [ε']
          have hrest : ∑ n ∈ s, ε' n • v n = ∑ n ∈ s, ε n • v n :=
            sum_congr rfl fun n hn ↦ by
              have hne : n ≠ k := fun h ↦ hk (h ▸ hn); simp [ε', hne]
          rw [hfirst, hrest]
        simpa [heq] using hs ε') t (fun n hn ↦ ht n (mem_insert_of_mem hn))
    rw [hsp]
    calc ‖(p : 𝕜) • ((w + v k) + ∑ n ∈ s, (t n : 𝕜) • v n) +
            (q : 𝕜) • ((w - v k) + ∑ n ∈ s, (t n : 𝕜) • v n)‖
        ≤ ‖(p : 𝕜) • ((w + v k) + ∑ n ∈ s, (t n : 𝕜) • v n)‖ +
          ‖(q : 𝕜) • ((w - v k) + ∑ n ∈ s, (t n : 𝕜) • v n)‖ := norm_add_le _ _
      _ = p * ‖(w + v k) + ∑ n ∈ s, (t n : 𝕜) • v n‖ +
          q * ‖(w - v k) + ∑ n ∈ s, (t n : 𝕜) • v n‖ := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg hp, abs_of_nonneg hq]
      _ ≤ p * B + q * B := by gcongr
      _ = B := by rw [← add_mul, hpq, one_mul]

private lemma norm_sum_rclike_mul_le_of_unconditional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {B : ℝ} (s : Finset ℕ) (v : ℕ → E)
    (hsign : ∀ ε : ℕ → ℤˣ, ‖∑ n ∈ s, ε n • v n‖ ≤ B)
    (α : ℕ → 𝕜) (hα : ∀ n ∈ s, ‖α n‖ ≤ 1) :
    ‖∑ n ∈ s, α n • v n‖ ≤ 2 * B := by
  have hsplit : ∑ n ∈ s, α n • v n =
      (∑ n ∈ s, ((RCLike.re (α n) : ℝ) : 𝕜) • v n) +
      (RCLike.I : 𝕜) • (∑ n ∈ s, ((RCLike.im (α n) : ℝ) : 𝕜) • v n) := by
    rw [smul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ by
      rw [smul_smul, mul_comm (RCLike.I : 𝕜), ← add_smul, RCLike.re_add_im]
  rw [hsplit]
  have hre : ‖∑ n ∈ s, ((RCLike.re (α n) : ℝ) : 𝕜) • v n‖ ≤ B := by
    simpa using norm_add_sum_real_mul_le_of_signs s v 0 (fun ε ↦ by simpa using hsign ε)
      (fun n ↦ RCLike.re (α n)) (fun n hn ↦ (RCLike.abs_re_le_norm (α n)).trans (hα n hn))
  have him : ‖∑ n ∈ s, ((RCLike.im (α n) : ℝ) : 𝕜) • v n‖ ≤ B := by
    simpa using norm_add_sum_real_mul_le_of_signs s v 0 (fun ε ↦ by simpa using hsign ε)
      (fun n ↦ RCLike.im (α n)) (fun n hn ↦ (RCLike.abs_im_le_norm (α n)).trans (hα n hn))
  calc ‖(∑ n ∈ s, ((RCLike.re (α n) : ℝ) : 𝕜) • v n) +
          (RCLike.I : 𝕜) • (∑ n ∈ s, ((RCLike.im (α n) : ℝ) : 𝕜) • v n)‖
      ≤ ‖∑ n ∈ s, ((RCLike.re (α n) : ℝ) : 𝕜) • v n‖ +
        ‖(RCLike.I : 𝕜)‖ * ‖∑ n ∈ s, ((RCLike.im (α n) : ℝ) : 𝕜) • v n‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul])
    _ ≤ B + 1 * B :=
        add_le_add hre (mul_le_mul (norm_rclike_I_le_one 𝕜) him (norm_nonneg _) zero_le_one)
    _ = 2 * B := by ring

private lemma lp_one_rademacher_cotype_two (m : ℕ) (y : Fin m → lp (fun _ : ℕ ↦ 𝕜) 1) :
    ‖WithLp.toLp 2 (fun i : Fin m ↦ ‖y i‖)‖ ≤
      √2 * 𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • y i‖ := by
  classical
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have htrunc (u : Finset ℕ) :
      ‖WithLp.toLp 2 (fun i : Fin m ↦ ∑ k ∈ u, ‖y i k‖)‖ ≤
        √2 * 𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • y i‖ := by
    have hmink : ‖WithLp.toLp 2 (fun i : Fin m ↦ ∑ k ∈ u, ‖y i k‖)‖ ≤
        ∑ k ∈ u, ‖WithLp.toLp 2 (fun i : Fin m ↦ y i k)‖ := by
      let w : ℕ → PiLp 2 (fun _ : Fin m ↦ ℝ) := fun k ↦ WithLp.toLp 2 (fun i ↦ ‖y i k‖)
      have hsum_eq : WithLp.toLp 2 (fun i : Fin m ↦ ∑ k ∈ u, ‖y i k‖) = ∑ k ∈ u, w k := by
        ext i; simp [w]
      rw [hsum_eq]
      exact (norm_sum_le u w).trans_eq
        (sum_congr rfl fun k _ ↦ PiLp.norm_norm (WithLp.toLp 2 (fun i ↦ y i k)))
    have hkhin (k : ℕ) : ‖WithLp.toLp 2 (fun i : Fin m ↦ y i k)‖ ≤
        √2 * 𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • y i k‖ := by
      have hk_sq : ‖WithLp.toLp 2 (fun i : Fin m ↦ y i k)‖ =
          TauCeti.rademacherSecondMoment (fun i : Fin m ↦ y i k) := by
        rw [TauCeti.rademacherSecondMoment_def, TauCeti.expect_norm_sum_units_smul_sq 𝕜,
          PiLp.norm_eq_of_L2]
      have hk_kah :=
        BanachLocalTheory.one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one
          (fun i : Fin m ↦ y i k)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hsqrt2_pos, mul_comm] at hk_kah
      have hm1 : TauCeti.rademacherMomentKhintchine 1 (fun i : Fin m ↦ y i k) =
          𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • y i k‖ := by
        simp [TauCeti.rademacherMoment_def_khintchine]
      rw [hk_sq, ← hm1]; exact hk_kah
    have hcoord_sum (ε : Fin m → ℤˣ) :
        ∑ k ∈ u, ‖∑ i : Fin m, ε i • y i k‖ ≤ ‖∑ i : Fin m, ε i • y i‖ := by
      have happly (k : ℕ) : (∑ i : Fin m, ε i • y i) k = ∑ i : Fin m, ε i • y i k := by
        rw [lp_sum_apply]
        exact sum_congr rfl fun i _ ↦ by rw [Units.smul_def, Units.smul_def]; rfl
      have hle := lp.sum_rpow_le_norm_rpow (p := (1 : ℝ≥0∞)) one_pos (∑ i : Fin m, ε i • y i) u
      simp only [ENNReal.toReal_one, Real.rpow_one] at hle
      exact (sum_congr rfl fun k _ ↦ by rw [← happly k]).trans_le hle
    calc ‖WithLp.toLp 2 (fun i : Fin m ↦ ∑ k ∈ u, ‖y i k‖)‖
        ≤ ∑ k ∈ u, ‖WithLp.toLp 2 (fun i : Fin m ↦ y i k)‖ := hmink
      _ ≤ ∑ k ∈ u, √2 * 𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • y i k‖ :=
          sum_le_sum fun k _ ↦ hkhin k
      _ = √2 * 𝔼 ε : Fin m → ℤˣ, ∑ k ∈ u, ‖∑ i : Fin m, ε i • y i k‖ := by
          rw [← mul_sum, ← Finset.expect_sum_comm]
      _ ≤ √2 * 𝔼 ε : Fin m → ℤˣ, ‖∑ i : Fin m, ε i • y i‖ :=
          mul_le_mul_of_nonneg_left (expect_le_expect fun ε _ ↦ hcoord_sum ε) hsqrt2_pos.le
  have htend_coord (i : Fin m) : Tendsto (fun u : Finset ℕ ↦ ∑ k ∈ u, ‖y i k‖) atTop (𝓝 ‖y i‖) := by
    have hsum : Tendsto (fun u : Finset ℕ ↦ ∑ k ∈ u, ‖y i k‖ ^ (1 : ℝ≥0∞).toReal)
        atTop (𝓝 (‖y i‖ ^ (1 : ℝ≥0∞).toReal)) := by
      rw [lp.norm_rpow_eq_tsum (by simp)]
      exact ((lp.memℓp (y i)).summable (by simp)).hasSum
    simpa [ENNReal.toReal_one, Real.rpow_one] using hsum
  have htend : Tendsto (fun u : Finset ℕ ↦ ‖WithLp.toLp 2 (fun i : Fin m ↦ ∑ k ∈ u, ‖y i k‖)‖)
      atTop (𝓝 ‖WithLp.toLp 2 (fun i : Fin m ↦ ‖y i‖)‖) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 htend_coord)).norm
  exact le_of_tendsto htend (Eventually.of_forall htrunc)

private lemma lp_one_coord_op_bound
    (b : NormalizedUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) {K : ℝ}
    (hunc : ∀ (s : Finset ℕ) (a : ℕ → 𝕜) (ε : ℕ → ℤˣ),
      ‖∑ n ∈ s, ε n • (a n • b.vec n)‖ ≤ K * ‖∑ n ∈ s, a n • b.vec n‖)
    (s : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ‖WithLp.toLp 2 (fun n : s ↦ b.coord n.1 x)‖ ≤ (√2 * K) * ‖x‖ := by
  classical
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hstep (t : Finset ℕ) (hst : s ⊆ t) :
      ‖WithLp.toLp 2 (fun n : s ↦ b.coord n.1 x)‖ ≤
        (√2 * K) * ‖∑ n ∈ t, b.coord n x • b.vec n‖ := by
    let eT : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let yT : Fin t.card → lp (fun _ : ℕ ↦ 𝕜) 1 := fun i ↦ b.coord (eT i).1 x • b.vec (eT i).1
    have hcot := lp_one_rademacher_cotype_two t.card yT
    have hlhs_le : ‖WithLp.toLp 2 (fun n : s ↦ b.coord n.1 x)‖ ≤
        ‖WithLp.toLp 2 (fun i : Fin t.card ↦ ‖yT i‖)‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∑ i : Fin t.card, ‖‖yT i‖‖ ^ 2 = ∑ n ∈ t, ‖b.coord n x‖ ^ 2 := by
        have hterm (i : Fin t.card) : ‖‖yT i‖‖ ^ 2 = ‖b.coord (eT i).1 x‖ ^ 2 := by
          simp [yT, norm_smul, b.norm_vec]
        simp_rw [hterm]
        rw [eT.sum_comp (fun n : t ↦ ‖b.coord n.1 x‖ ^ 2)]
        exact sum_attach t (fun n ↦ ‖b.coord n x‖ ^ 2)
      rw [h1, show ∑ n : s, ‖b.coord n.1 x‖ ^ 2 = ∑ n ∈ s, ‖b.coord n x‖ ^ 2 from
        sum_attach s (fun n ↦ ‖b.coord n x‖ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ sq_nonneg _
    have hrhs_le : (𝔼 ε : Fin t.card → ℤˣ, ‖∑ i : Fin t.card, ε i • yT i‖) ≤
        K * ‖∑ n ∈ t, b.coord n x • b.vec n‖ := by
      have hpt (ε : Fin t.card → ℤˣ) :
          ‖∑ i : Fin t.card, ε i • yT i‖ ≤ K * ‖∑ n ∈ t, b.coord n x • b.vec n‖ := by
        let ε' : ℕ → ℤˣ := fun n ↦ if h : n ∈ t then ε (eT.symm ⟨n, h⟩) else 1
        have heq : ∑ i : Fin t.card, ε i • yT i = ∑ n ∈ t, ε' n • (b.coord n x • b.vec n) := by
          rw [← sum_attach t (fun n ↦ ε' n • (b.coord n x • b.vec n))]
          change ∑ i : Fin t.card, ε i • yT i = ∑ n : t, ε' n.1 • (b.coord n.1 x • b.vec n.1)
          rw [← eT.sum_comp (fun n : t ↦ ε' n.1 • (b.coord n.1 x • b.vec n.1))]
          exact sum_congr rfl fun i _ ↦ by simp [ε', yT, (eT i).2]
        rw [heq]; exact hunc t (fun n ↦ b.coord n x) ε'
      calc (𝔼 ε : Fin t.card → ℤˣ, ‖∑ i : Fin t.card, ε i • yT i‖)
          ≤ 𝔼 _ : Fin t.card → ℤˣ, (K * ‖∑ n ∈ t, b.coord n x • b.vec n‖) :=
            expect_le_expect fun ε _ ↦ hpt ε
        _ = K * ‖∑ n ∈ t, b.coord n x • b.vec n‖ := expect_const univ_nonempty _
    calc ‖WithLp.toLp 2 (fun n : s ↦ b.coord n.1 x)‖
        ≤ ‖WithLp.toLp 2 (fun i : Fin t.card ↦ ‖yT i‖)‖ := hlhs_le
      _ ≤ √2 * 𝔼 ε : Fin t.card → ℤˣ, ‖∑ i : Fin t.card, ε i • yT i‖ := hcot
      _ ≤ √2 * (K * ‖∑ n ∈ t, b.coord n x • b.vec n‖) :=
          mul_le_mul_of_nonneg_left hrhs_le hsqrt2_pos.le
      _ = (√2 * K) * ‖∑ n ∈ t, b.coord n x • b.vec n‖ := by ring
  have hlim : Tendsto (fun t : Finset ℕ ↦ (√2 * K) * ‖∑ n ∈ t, b.coord n x • b.vec n‖)
      atTop (𝓝 ((√2 * K) * ‖x‖)) := (b.hasSum_repr x).norm.const_mul (√2 * K)
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨s, hstep⟩)

private lemma lp_one_lower_bound_of_unconditional
    (b : NormalizedUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) {K : ℝ} (hK : 0 < K)
    (hunc : ∀ (s : Finset ℕ) (a : ℕ → 𝕜) (ε : ℕ → ℤˣ),
      ‖∑ n ∈ s, ε n • (a n • b.vec n)‖ ≤ K * ‖∑ n ∈ s, a n • b.vec n‖)
    (s : Finset ℕ) (a : ℕ → 𝕜) :
    ∑ n ∈ s, ‖a n‖ ≤ 648 * √2 * K ^ 2 * ‖∑ n ∈ s, a n • b.vec n‖ := by
  classical
  have h1ne : (1 : ℝ≥0∞) ≠ ∞ := by simp
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsqrt2K_pos : (0 : ℝ) < √2 * K := mul_pos hsqrt2_pos hK
  let Ts : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] EuclideanSpace 𝕜 s :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 (fun n : s ↦ b.coord n.1 x)
        map_add' := fun x y ↦ by ext n; exact (b.coord n.1).map_add x y
        map_smul' := fun r x ↦ by ext n; exact (b.coord n.1).map_smul r x }
      (√2 * K) (lp_one_coord_op_bound b hunc s)
  have hTs_op : ‖Ts‖ ≤ √2 * K :=
    LinearMap.mkContinuous_norm_le _ hsqrt2K_pos.le (lp_one_coord_op_bound b hunc s)
  let phase (z : 𝕜) : 𝕜 := if z = 0 then 0 else z / ((‖z‖ : ℝ) : 𝕜)
  have hphase_norm (z : 𝕜) : ‖phase z‖ ≤ 1 := by
    dsimp [phase]; split_ifs with hz
    · simp
    · rw [norm_div, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.2 hz),
        div_self (norm_pos_iff.2 hz).ne']
  let u : s → EuclideanSpace 𝕜 s := fun n ↦ EuclideanSpace.single n (phase (a n.1))
  have hu_norm (n : s) : ‖u n‖ ≤ 1 := by
    have hsq : ‖u n‖ ^ 2 = ‖phase (a n.1)‖ ^ 2 := by
      dsimp [u]; rw [PiLp.norm_sq_eq_of_L2, sum_eq_single n]
      · simp [EuclideanSpace.single]
      · intro m _ hmn; simp [EuclideanSpace.single, hmn]
      · intro h; exact (h (mem_univ n)).elim
    have hle : ‖u n‖ ≤ ‖phase (a n.1)‖ := by
      nlinarith [norm_nonneg (u n), norm_nonneg (phase (a n.1))]
    exact hle.trans (hphase_norm (a n.1))
  let y : s → lp (fun _ : ℕ ↦ 𝕜) 1 := fun n ↦ a n.1 • b.vec n.1
  have htrunc (N : ℕ) :
      ‖∑ n : s, ⟪u n, Ts (∑ k : Fin N, (y n k.1) • lpSingle 𝕜 1 k.1 1)⟫_𝕜‖ ≤
        648 * √2 * K ^ 2 * ‖∑ n ∈ s, a n • b.vec n‖ := by
    let A : s → Fin N → 𝕜 := fun n k ↦ y n k.1
    let cInv : 𝕜 := (((√2 * K)⁻¹ : ℝ) : 𝕜)
    let v : Fin N → EuclideanSpace 𝕜 s := fun k ↦ cInv • Ts (lpSingle 𝕜 1 k.1 1)
    have hv_norm (k : Fin N) : ‖v k‖ ≤ 1 := by
      dsimp [v, cInv]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hsqrt2K_pos)]
      have h1 : ‖Ts (lpSingle 𝕜 1 k.1 1)‖ ≤ √2 * K := by
        calc ‖Ts (lpSingle 𝕜 1 k.1 1)‖
            ≤ ‖Ts‖ * ‖lpSingle 𝕜 1 k.1 1‖ := Ts.le_opNorm _
          _ ≤ (√2 * K) * 1 := by
              rw [show ‖lpSingle 𝕜 1 k.1 1‖ = 1 by
                dsimp [lpSingle]; rw [lp.norm_single one_pos, norm_one]]
              gcongr
          _ = √2 * K := mul_one _
      calc (√2 * K)⁻¹ * ‖Ts (lpSingle 𝕜 1 k.1 1)‖
          ≤ (√2 * K)⁻¹ * (√2 * K) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hsqrt2K_pos.le)
        _ = 1 := inv_mul_cancel₀ hsqrt2K_pos.ne'
    have hA_bound (α : s → 𝕜) (β : Fin N → 𝕜) (hα : ∀ n, ‖α n‖ ≤ 1) (hβ : ∀ k, ‖β k‖ ≤ 1) :
        ‖∑ n : s, ∑ k : Fin N, A n k * α n * β k‖ ≤ 2 * K * ‖∑ n ∈ s, a n • b.vec n‖ := by
      let α' : ℕ → 𝕜 := fun n ↦ if h : n ∈ s then α ⟨n, h⟩ else 0
      have hsum_eq : ∑ n : s, ∑ k : Fin N, A n k * α n * β k =
          ∑ k : Fin N, β k * (∑ n ∈ s, α' n • (a n • b.vec n)) k.1 := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        have heval : (∑ n ∈ s, α' n • (a n • b.vec n)) k.1 = ∑ n : s, α n * A n k := by
          rw [lp_sum_apply, ← sum_attach s]
          exact sum_congr rfl fun n _ ↦ by simp [α', A, y, n.2]
        rw [heval, mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
      rw [hsum_eq]
      have hnorm_le : ‖∑ k : Fin N, β k * (∑ n ∈ s, α' n • (a n • b.vec n)) k.1‖ ≤
          ‖∑ n ∈ s, α' n • (a n • b.vec n)‖ := by
        calc ‖∑ k : Fin N, β k * (∑ n ∈ s, α' n • (a n • b.vec n)) k.1‖
            ≤ ∑ k : Fin N, ‖β k * (∑ n ∈ s, α' n • (a n • b.vec n)) k.1‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin N, ‖(∑ n ∈ s, α' n • (a n • b.vec n)) k.1‖ := sum_le_sum fun k _ ↦ by
              rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right (hβ k) (norm_nonneg _)
          _ = ∑ k ∈ Finset.range N, ‖(∑ n ∈ s, α' n • (a n • b.vec n)) k‖ :=
              Fin.sum_univ_eq_sum_range (fun k ↦ ‖(∑ n ∈ s, α' n • (a n • b.vec n)) k‖) N
          _ ≤ ‖∑ n ∈ s, α' n • (a n • b.vec n)‖ := by
              have hle := lp.sum_rpow_le_norm_rpow (p := (1 : ℝ≥0∞)) one_pos
                (∑ n ∈ s, α' n • (a n • b.vec n)) (Finset.range N)
              simpa [ENNReal.toReal_one, Real.rpow_one] using hle
      exact (hnorm_le.trans <| norm_sum_rclike_mul_le_of_unconditional s (fun n ↦ a n • b.vec n)
        (fun ε ↦ hunc s a ε) α' fun n hn ↦ by simpa [α', hn] using hα ⟨n, hn⟩).trans_eq (by ring)
    have hgroth := grothendieck_inequality A (by positivity) hA_bound u v hu_norm hv_norm
    have hrewrite :
        ∑ n : s, ⟪u n, Ts (∑ k : Fin N, (y n k.1) • lpSingle 𝕜 1 k.1 1)⟫_𝕜 =
          ((√2 * K : ℝ) : 𝕜) * ∑ n : s, ∑ k : Fin N, A n k * ⟪u n, v k⟫_𝕜 := by
      rw [mul_sum]; refine sum_congr rfl fun n _ ↦ ?_
      rw [map_sum, inner_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, inner_smul_right]; dsimp [A, v, cInv]; rw [inner_smul_right]
      have hcancel : ((√2 * K : ℝ) : 𝕜) * (((√2 * K)⁻¹ : ℝ) : 𝕜) = 1 := by
        rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hsqrt2K_pos.ne', RCLike.ofReal_one]
      calc y n k.1 * ⟪u n, Ts (lpSingle 𝕜 1 k.1 1)⟫_𝕜
          = (((√2 * K : ℝ) : 𝕜) * (((√2 * K)⁻¹ : ℝ) : 𝕜)) *
              (y n k.1 * ⟪u n, Ts (lpSingle 𝕜 1 k.1 1)⟫_𝕜) := by rw [hcancel, one_mul]
        _ = ((√2 * K : ℝ) : 𝕜) *
              (y n k.1 * ((((√2 * K)⁻¹ : ℝ) : 𝕜) * ⟪u n, Ts (lpSingle 𝕜 1 k.1 1)⟫_𝕜)) := by ring
    rw [hrewrite, norm_mul, RCLike.norm_ofReal, abs_of_pos hsqrt2K_pos]
    calc (√2 * K) * ‖∑ n : s, ∑ k : Fin N, A n k * ⟪u n, v k⟫_𝕜‖
        ≤ (√2 * K) * (324 * (2 * K * ‖∑ n ∈ s, a n • b.vec n‖)) :=
          mul_le_mul_of_nonneg_left hgroth hsqrt2K_pos.le
      _ = 648 * √2 * K ^ 2 * ‖∑ n ∈ s, a n • b.vec n‖ := by ring
  have htend_N :
      Tendsto (fun N : ℕ ↦
          ‖∑ n : s, ⟪u n, Ts (∑ k : Fin N, (y n k.1) • lpSingle 𝕜 1 k.1 1)⟫_𝕜‖)
        atTop (𝓝 ‖∑ n : s, ⟪u n, Ts (y n)⟫_𝕜‖) := by
    refine Tendsto.norm ?_
    have hcoord (n : s) :
        Tendsto (fun N : ℕ ↦ ⟪u n, Ts (∑ k : Fin N, (y n k.1) • lpSingle 𝕜 1 k.1 1)⟫_𝕜)
          atTop (𝓝 ⟪u n, Ts (y n)⟫_𝕜) := by
      have hy_lim : Tendsto (fun N : ℕ ↦ ∑ k : Fin N, (y n k.1) • lpSingle 𝕜 1 k.1 1)
          atTop (𝓝 (y n)) := by
        have hrange := ((standardBasisLp 𝕜 1 h1ne).hasSum_repr (y n)).tendsto_sum_nat
        exact hrange.congr fun N ↦
          (Fin.sum_univ_eq_sum_range (fun k ↦ (y n k) • lpSingle 𝕜 1 k 1) N).symm
      exact ((innerSL 𝕜 (u n)).continuous.comp Ts.continuous).continuousAt.tendsto.comp hy_lim
    have hsum_lim (t : Finset s) :
        Tendsto (fun N : ℕ ↦ ∑ n ∈ t, ⟪u n, Ts (∑ k : Fin N, (y n k.1) • lpSingle 𝕜 1 k.1 1)⟫_𝕜)
          atTop (𝓝 (∑ n ∈ t, ⟪u n, Ts (y n)⟫_𝕜)) := by
      refine Finset.induction_on t ?_ ?_
      · simp
      · intro a t' ha ih
        simp_rw [sum_insert ha]
        exact (hcoord a).add ih
    exact hsum_lim univ
  have hlim_le := le_of_tendsto htend_N (Eventually.of_forall htrunc)
  have hsum_val : ‖∑ n : s, ⟪u n, Ts (y n)⟫_𝕜‖ = ∑ n ∈ s, ‖a n‖ := by
    have hterm (n : s) : ⟪u n, Ts (y n)⟫_𝕜 = ((‖a n.1‖ : ℝ) : 𝕜) := by
      dsimp [u]; rw [EuclideanSpace.inner_single_left]
      have hcoord_y : (Ts (y n)).ofLp n = a n.1 := by
        change b.coord n.1 (a n.1 • b.vec n.1) = a n.1
        rw [map_smul, b.coord_vec, ite_eq_left_iff.2 fun h ↦ (h rfl).elim, smul_eq_mul, mul_one]
      rw [hcoord_y]; dsimp [phase]
      split_ifs with hz
      · simp [hz]
      · rw [map_div₀, RCLike.conj_ofReal, div_mul_eq_mul_div, RCLike.conj_mul, sq,
          mul_div_cancel_right₀ _ (RCLike.ofReal_ne_zero.2 (norm_pos_iff.2 hz).ne')]
    simp_rw [hterm, ← map_sum (algebraMap ℝ 𝕜)]
    rw [show ∑ n : s, ‖a n.1‖ = ∑ n ∈ s, ‖a n‖ from sum_attach s (fun n ↦ ‖a n‖),
      RCLike.norm_ofReal, abs_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
  rwa [hsum_val] at hlim_le

end UniqueUnconditionalBasisL1

/-- **Lindenstrauss–Pełczyński theorem (under standard Lean axioms)**: the Banach space
`lp (fun _ : ℕ ↦ 𝕜) 1` has a unique normalized unconditional basis up to equivalence. -/
theorem hasUniqueUnconditionalBasis_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    HasUniqueUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := by
  have h1ne : (1 : ℝ≥0∞) ≠ ∞ := by simp
  refine ⟨⟨standardBasisLp 𝕜 1 h1ne⟩, fun b₁ b₂ ↦ ?_⟩
  have hequiv (b : NormalizedUnconditionalBasis 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) :
      (standardBasisLp 𝕜 1 h1ne).Equivalent b := by
    obtain ⟨K, hK, hunc⟩ := b.unconditional_const
    have hc_pos : (0 : ℝ) < (648 * √2 * K ^ 2)⁻¹ := by positivity
    refine equivalent_standardBasisLp_of_bounds h1ne b hc_pos zero_lt_one ?_ ?_
    · intro s a
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      rw [inv_mul_le_iff₀ (by positivity)]
      exact lp_one_lower_bound_of_unconditional b hK hunc s a
    · intro s a
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one, one_mul]
      exact (norm_sum_le _ _).trans_eq <|
        sum_congr rfl fun n _ ↦ by rw [norm_smul, b.norm_vec, mul_one]
  exact (hequiv b₁).symm.trans (hequiv b₂)

end PaperLib.NormedSpace

end
