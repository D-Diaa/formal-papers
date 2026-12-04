module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Algebraic Invariants and R-Quadratic Convergence of Standard-Form Doubling

This module formalizes the structure-preserving doubling iteration (SDA) in standard form over
arbitrary rings and establishes its exact algebraic invariants and R-quadratic convergence over
$\mathbb{R}$ and $\mathbb{C}$ under arbitrary seminorms:

1. **Standard-form doubling step and sequence (`Matrix`)**:
   `Matrix.IsDoublingStep` and `Matrix.IsDoublingSequence` over any ring $R$, together with
   commutativity specializations (`Matrix.isDoublingStep_iff_inv`), symmetry under swapping
   $(E, G) \leftrightarrow (F, P)$ (`Matrix.IsDoublingStep.swap`), and functoriality under ring
   homomorphisms (`Matrix.IsDoublingStep.map`).
2. **Exact noncommutative ring algebraic invariants**:
   `Matrix.doubling_left_invariants`, `Matrix.doubling_right_invariants`, and the coupled
   bilinear residual identity `Matrix.doubling_coupled_eq`, proved purely in the noncommutative
   matrix ring $M_{n \times n}(R)$ without commutativity assumptions.
3. **R-quadratic convergence over $\mathbb{C}$ and $\mathbb{R}$**:
   `Matrix.doubling_tendsto_and_limsup_pow_le_complex` and
   `Matrix.doubling_tendsto_and_limsup_pow_le_real` show that when $\rho(W) \le \tau < 1$ and
   $\rho(V) \le \tau < 1$, we have $P_l \to X$, $G_l \to Y$, $E_l \to 0$, $F_l \to 0$ with
   $\limsup_{l \to \infty} p(P_l - X)^{1/2^l} \le \tau^2$,
   $\limsup_{l \to \infty} p(G_l - Y)^{1/2^l} \le \tau^2$,
   $\limsup_{l \to \infty} p(E_l)^{1/2^l} \le \tau$, and
   $\limsup_{l \to \infty} p(F_l)^{1/2^l} \le \tau$ for every seminorm $p$.
   `Matrix.doubling_tendsto_left_of_bdd_complex` and `Matrix.doubling_tendsto_left_of_bdd_real`
   establish convergence $P_l \to X$ with $\limsup_{l \to \infty} p(P_l - X)^{1/2^l} \le \tau$
   under left invariants and boundedness of $(F_l)$ alone.
4. **Concrete $2 \times 2$ closed-form doubling witness**:
   With definitional formulas `doublingWitness₂E_def`, `doublingWitness₂F_def`,
   `doublingWitness₂G_def`, `doublingWitness₂P_def`, `doublingWitness₂X_def`,
   `doublingWitness₂Y_def`, `doublingWitness₂W_def`, and `doublingWitness₂V_def`,
   `Matrix.doublingWitness₂E`, `Matrix.doublingWitness₂F`, `Matrix.doublingWitness₂G`, and
   `Matrix.doublingWitness₂P` exhibit an explicit non-constant $2 \times 2$ real doubling
   sequence with contraction rate $\tau = 1/2$.

## Main declarations

* `Matrix.IsDoublingStep`, `Matrix.isDoublingStep_def`, `Matrix.isDoublingStep_iff`,
  `Matrix.isDoublingStep_iff_inv`, `Matrix.IsDoublingStep.swap`, `Matrix.IsDoublingStep.map`.
* `Matrix.IsDoublingSequence`, `Matrix.isDoublingSequence_def`, `Matrix.isDoublingSequence_iff`,
  `Matrix.isDoublingSequence_iff_inv`, `Matrix.IsDoublingSequence.swap`,
  `Matrix.IsDoublingSequence.map`.
* `Matrix.doubling_left_invariants`, `Matrix.doubling_right_invariants`,
  `Matrix.doubling_coupled_eq`.
* `Matrix.doubling_tendsto_and_limsup_pow_le_complex`,
  `Matrix.doubling_tendsto_and_limsup_pow_le_real`,
  `Matrix.doubling_tendsto_left_of_bdd_complex`,
  `Matrix.doubling_tendsto_left_of_bdd_real`.
* `Matrix.doublingWitness₂E`, `Matrix.doublingWitness₂F`, `Matrix.doublingWitness₂G`,
  `Matrix.doublingWitness₂P`, `Matrix.doublingWitness₂X`, `Matrix.doublingWitness₂Y`,
  `Matrix.doublingWitness₂W`, `Matrix.doublingWitness₂V`,
  `Matrix.isDoublingSequence_doublingWitness₂`, `Matrix.doublingWitness₂_tendsto_and_limsup`.
-/

public section

open Filter Topology
open scoped Matrix Ring

namespace Matrix

/-! ### Standard-form doubling steps and sequences -/

section Ring

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- A single standard-form doubling step `(E₀, F₀, G₀, P₀) ↦ (E₁, F₁, G₁, P₁)` over a ring `R`,
requiring `1 - G₀ * P₀` and `1 - P₀ * G₀` to be units in `Matrix n n R`. -/
def IsDoublingStep (E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ : Matrix n n R) : Prop :=
  IsUnit (1 - G₀ * P₀) ∧ IsUnit (1 - P₀ * G₀) ∧
    E₁ = E₀ * (1 - G₀ * P₀)⁻¹ʳ * E₀ ∧
    P₁ = P₀ + F₀ * (1 - P₀ * G₀)⁻¹ʳ * P₀ * E₀ ∧
    F₁ = F₀ * (1 - P₀ * G₀)⁻¹ʳ * F₀ ∧
    G₁ = G₀ + E₀ * (1 - G₀ * P₀)⁻¹ʳ * G₀ * F₀

/-- Definitional expansion of `Matrix.IsDoublingStep`. -/
theorem isDoublingStep_def (E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ : Matrix n n R) :
    IsDoublingStep E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ ↔
      IsUnit (1 - G₀ * P₀) ∧ IsUnit (1 - P₀ * G₀) ∧
        E₁ = E₀ * (1 - G₀ * P₀)⁻¹ʳ * E₀ ∧
        P₁ = P₀ + F₀ * (1 - P₀ * G₀)⁻¹ʳ * P₀ * E₀ ∧
        F₁ = F₀ * (1 - P₀ * G₀)⁻¹ʳ * F₀ ∧
        G₁ = G₀ + E₀ * (1 - G₀ * P₀)⁻¹ʳ * G₀ * F₀ :=
  Iff.rfl

/-- Unfolding lemma for `Matrix.IsDoublingStep`. -/
@[simp, grind =]
theorem isDoublingStep_iff (E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ : Matrix n n R) :
    IsDoublingStep E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ ↔
      IsUnit (1 - G₀ * P₀) ∧ IsUnit (1 - P₀ * G₀) ∧
        E₁ = E₀ * (1 - G₀ * P₀)⁻¹ʳ * E₀ ∧
        P₁ = P₀ + F₀ * (1 - P₀ * G₀)⁻¹ʳ * P₀ * E₀ ∧
        F₁ = F₀ * (1 - P₀ * G₀)⁻¹ʳ * F₀ ∧
        G₁ = G₀ + E₀ * (1 - G₀ * P₀)⁻¹ʳ * G₀ * F₀ :=
  Iff.rfl

/-- Left-right duality of a doubling step under simultaneously swapping `(E, G) ↔ (F, P)`. -/
theorem IsDoublingStep.swap {E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ : Matrix n n R}
    (h : IsDoublingStep E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁) :
    IsDoublingStep F₀ E₀ P₀ G₀ F₁ E₁ P₁ G₁ := by
  rcases h with ⟨hGP, hPG, hE₁, hP₁, hF₁, hG₁⟩
  exact ⟨hPG, hGP, hF₁, hG₁, hE₁, hP₁⟩

/-- Functoriality of a doubling step under entrywise application of a ring homomorphism. -/
theorem IsDoublingStep.map {S : Type*} [Ring S] (f : R →+* S)
    {E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ : Matrix n n R}
    (h : IsDoublingStep E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁) :
    IsDoublingStep (E₀.map f) (F₀.map f) (G₀.map f) (P₀.map f)
      (E₁.map f) (F₁.map f) (G₁.map f) (P₁.map f) := by
  rcases h with ⟨hGP, hPG, hE₁, hP₁, hF₁, hG₁⟩
  let φ : Matrix n n R →+* Matrix n n S := RingHom.mapMatrix f
  have hGP_map : φ (1 - G₀ * P₀) = 1 - G₀.map f * P₀.map f := by
    simp only [φ, RingHom.mapMatrix_apply, map_sub, map_one, map_mul]
  have hPG_map : φ (1 - P₀ * G₀) = 1 - P₀.map f * G₀.map f := by
    simp only [φ, RingHom.mapMatrix_apply, map_sub, map_one, map_mul]
  have hGP' : IsUnit (1 - G₀.map f * P₀.map f) := by
    rw [← hGP_map]
    exact hGP.map φ
  have hPG' : IsUnit (1 - P₀.map f * G₀.map f) := by
    rw [← hPG_map]
    exact hPG.map φ
  have hinvGP : (1 - G₀.map f * P₀.map f)⁻¹ʳ = ((1 - G₀ * P₀)⁻¹ʳ).map f := by
    obtain ⟨u, hu⟩ := hGP
    have hu' : (↑(Units.map φ.toMonoidHom u) : Matrix n n S) = 1 - G₀.map f * P₀.map f := by
      change φ u = _
      rw [hu, hGP_map]
    rw [← hu', Ring.inverse_unit, ← hu, Ring.inverse_unit]
    rfl
  have hinvPG : (1 - P₀.map f * G₀.map f)⁻¹ʳ = ((1 - P₀ * G₀)⁻¹ʳ).map f := by
    obtain ⟨u, hu⟩ := hPG
    have hu' : (↑(Units.map φ.toMonoidHom u) : Matrix n n S) = 1 - P₀.map f * G₀.map f := by
      change φ u = _
      rw [hu, hPG_map]
    rw [← hu', Ring.inverse_unit, ← hu, Ring.inverse_unit]
    rfl
  refine ⟨hGP', hPG', ?_, ?_, ?_, ?_⟩
  · have h := congrArg φ hE₁
    simp only [φ, RingHom.mapMatrix_apply, map_mul] at h
    rwa [← hinvGP] at h
  · have h := congrArg φ hP₁
    simp only [φ, RingHom.mapMatrix_apply, map_add, map_mul] at h
    rwa [← hinvPG] at h
  · have h := congrArg φ hF₁
    simp only [φ, RingHom.mapMatrix_apply, map_mul] at h
    rwa [← hinvPG] at h
  · have h := congrArg φ hG₁
    simp only [φ, RingHom.mapMatrix_apply, map_add, map_mul] at h
    rwa [← hinvGP] at h

/-- A sequence `(E, F, G, P)` of square matrices over `R` is a standard-form doubling sequence
if `(E (l + 1), F (l + 1), G (l + 1), P (l + 1))` is obtained from `(E l, F l, G l, P l)` by
a doubling step for every `l : ℕ`. -/
def IsDoublingSequence (E F G P : ℕ → Matrix n n R) : Prop :=
  ∀ l : ℕ, IsDoublingStep (E l) (F l) (G l) (P l) (E (l + 1)) (F (l + 1)) (G (l + 1)) (P (l + 1))

/-- Definitional expansion of `Matrix.IsDoublingSequence`. -/
theorem isDoublingSequence_def (E F G P : ℕ → Matrix n n R) :
    IsDoublingSequence E F G P ↔
      ∀ l : ℕ,
        IsDoublingStep (E l) (F l) (G l) (P l) (E (l + 1)) (F (l + 1)) (G (l + 1)) (P (l + 1)) :=
  Iff.rfl

/-- Unfolding lemma for `Matrix.IsDoublingSequence`. -/
@[simp, grind =]
theorem isDoublingSequence_iff (E F G P : ℕ → Matrix n n R) :
    IsDoublingSequence E F G P ↔
      ∀ l : ℕ,
        IsDoublingStep (E l) (F l) (G l) (P l) (E (l + 1)) (F (l + 1)) (G (l + 1)) (P (l + 1)) :=
  Iff.rfl

/-- Left-right duality of a doubling sequence under swapping `(E, G) ↔ (F, P)`. -/
theorem IsDoublingSequence.swap {E F G P : ℕ → Matrix n n R} (h : IsDoublingSequence E F G P) :
    IsDoublingSequence F E P G :=
  fun l ↦ (h l).swap

/-- Functoriality of a doubling sequence under entrywise application of a ring homomorphism. -/
theorem IsDoublingSequence.map {S : Type*} [Ring S] (f : R →+* S)
    {E F G P : ℕ → Matrix n n R} (h : IsDoublingSequence E F G P) :
    IsDoublingSequence (fun l ↦ (E l).map f) (fun l ↦ (F l).map f)
      (fun l ↦ (G l).map f) (fun l ↦ (P l).map f) :=
  fun l ↦ (h l).map f

end Ring

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Over a commutative ring `R`, `Matrix.IsDoublingStep` is equivalently expressed in terms of the
nonsingular matrix inverse `⁻¹`. -/
theorem isDoublingStep_iff_inv (E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ : Matrix n n R) :
    IsDoublingStep E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ ↔
      IsUnit (1 - G₀ * P₀) ∧ IsUnit (1 - P₀ * G₀) ∧
        E₁ = E₀ * (1 - G₀ * P₀)⁻¹ * E₀ ∧
        P₁ = P₀ + F₀ * (1 - P₀ * G₀)⁻¹ * P₀ * E₀ ∧
        F₁ = F₀ * (1 - P₀ * G₀)⁻¹ * F₀ ∧
        G₁ = G₀ + E₀ * (1 - G₀ * P₀)⁻¹ * G₀ * F₀ := by
  simp [isDoublingStep_iff, nonsing_inv_eq_ringInverse]

/-- Over a commutative ring `R`, `Matrix.IsDoublingSequence` is equivalently expressed in terms of
the nonsingular matrix inverse `⁻¹`. -/
theorem isDoublingSequence_iff_inv (E F G P : ℕ → Matrix n n R) :
    IsDoublingSequence E F G P ↔
      ∀ l : ℕ,
        IsUnit (1 - G l * P l) ∧ IsUnit (1 - P l * G l) ∧
          E (l + 1) = E l * (1 - G l * P l)⁻¹ * E l ∧
          P (l + 1) = P l + F l * (1 - P l * G l)⁻¹ * P l * E l ∧
          F (l + 1) = F l * (1 - P l * G l)⁻¹ * F l ∧
          G (l + 1) = G l + E l * (1 - G l * P l)⁻¹ * G l * F l := by
  rw [isDoublingSequence_iff]
  simp_rw [isDoublingStep_iff_inv]

end CommRing

/-! ### Exact noncommutative ring algebraic invariants -/

section Invariants

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- One-step propagation of the left invariant relations `E = (1 - G * X) * W` and
`X - P = F * X * W` in an arbitrary noncommutative matrix ring `Matrix n n R`. -/
private theorem doubling_left_step {E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁ X W : Matrix n n R}
    (hstep : IsDoublingStep E₀ F₀ G₀ P₀ E₁ F₁ G₁ P₁)
    (hE₀ : E₀ = (1 - G₀ * X) * W) (hP₀ : X - P₀ = F₀ * X * W) :
    E₁ = (1 - G₁ * X) * (W * W) ∧ X - P₁ = F₁ * X * (W * W) := by
  rcases hstep with ⟨hGP, hPG, hE₁, hP₁, hF₁, hG₁⟩
  set M : Matrix n n R := (1 - G₀ * P₀)⁻¹ʳ
  set N : Matrix n n R := (1 - P₀ * G₀)⁻¹ʳ
  have hM : 1 + M * G₀ * P₀ = M := by
    have hmul : M * (1 - G₀ * P₀) = 1 := Ring.inverse_mul_cancel _ hGP
    calc
      1 + M * G₀ * P₀ = M * (1 - G₀ * P₀) + M * G₀ * P₀ := by rw [hmul]
      _ = M := by noncomm_ring
  have hN : 1 + N * P₀ * G₀ = N := by
    have hmul : N * (1 - P₀ * G₀) = 1 := Ring.inverse_mul_cancel _ hPG
    calc
      1 + N * P₀ * G₀ = N * (1 - P₀ * G₀) + N * P₀ * G₀ := by rw [hmul]
      _ = N := by noncomm_ring
  have hGX₁ : (1 - G₁ * X) * W = E₀ * M * (1 - G₀ * X) := by
    calc
      (1 - G₁ * X) * W = (1 - (G₀ + E₀ * M * G₀ * F₀) * X) * W := by rw [hG₁]
      _ = (1 - G₀ * X) * W - E₀ * M * G₀ * (F₀ * X * W) := by noncomm_ring
      _ = E₀ - E₀ * M * G₀ * (X - P₀) := by rw [hE₀, hP₀]
      _ = E₀ * (1 + M * G₀ * P₀) - E₀ * M * G₀ * X := by noncomm_ring
      _ = E₀ * M - E₀ * M * G₀ * X := by rw [hM]
      _ = E₀ * M * (1 - G₀ * X) := by noncomm_ring
  refine ⟨?_, ?_⟩
  · calc
      E₁ = E₀ * M * E₀ := hE₁
      _ = E₀ * M * ((1 - G₀ * X) * W) := by rw [hE₀]
      _ = ((1 - G₁ * X) * W) * W := by rw [← Matrix.mul_assoc, hGX₁]
      _ = (1 - G₁ * X) * (W * W) := by rw [Matrix.mul_assoc]
  · calc
      X - P₁ = (X - P₀) - F₀ * N * P₀ * E₀ := by rw [hP₁]; noncomm_ring
      _ = F₀ * X * W - F₀ * N * P₀ * ((1 - G₀ * X) * W) := by rw [hP₀, hE₀]
      _ = F₀ * ((1 + N * P₀ * G₀) * X - N * P₀) * W := by noncomm_ring
      _ = F₀ * (N * X - N * P₀) * W := by rw [hN]
      _ = F₀ * N * (X - P₀) * W := by noncomm_ring
      _ = F₀ * N * (F₀ * X * W) * W := by rw [hP₀]
      _ = (F₀ * N * F₀) * X * (W * W) := by noncomm_ring
      _ = F₁ * X * (W * W) := by rw [hF₁]

/-- Exact left algebraic invariants of a standard-form doubling sequence over any ring `R`:
if `E 0 = (1 - G 0 * X) * W` and `X - P 0 = F 0 * X * W`, then for every `l : ℕ`,
`E l = (1 - G l * X) * W ^ (2 ^ l)` and `X - P l = F l * X * W ^ (2 ^ l)`. -/
theorem doubling_left_invariants {E F G P : ℕ → Matrix n n R} {X W : Matrix n n R}
    (hseq : IsDoublingSequence E F G P)
    (hE₀ : E 0 = (1 - G 0 * X) * W) (hP₀ : X - P 0 = F 0 * X * W) (l : ℕ) :
    E l = (1 - G l * X) * W ^ (2 ^ l) ∧ X - P l = F l * X * W ^ (2 ^ l) := by
  induction l with
  | zero => simpa using And.intro hE₀ hP₀
  | succ l ih =>
    have hpow : W ^ (2 ^ (l + 1)) = W ^ (2 ^ l) * W ^ (2 ^ l) := by
      rw [pow_succ, mul_two, pow_add]
    rw [hpow]
    exact doubling_left_step (hseq l) ih.1 ih.2

/-- Exact right algebraic invariants of a standard-form doubling sequence over any ring `R`:
if `F 0 = (1 - P 0 * Y) * V` and `Y - G 0 = E 0 * Y * V`, then for every `l : ℕ`,
`F l = (1 - P l * Y) * V ^ (2 ^ l)` and `Y - G l = E l * Y * V ^ (2 ^ l)`. -/
theorem doubling_right_invariants {E F G P : ℕ → Matrix n n R} {Y V : Matrix n n R}
    (hseq : IsDoublingSequence E F G P)
    (hF₀ : F 0 = (1 - P 0 * Y) * V) (hG₀ : Y - G 0 = E 0 * Y * V) (l : ℕ) :
    F l = (1 - P l * Y) * V ^ (2 ^ l) ∧ Y - G l = E l * Y * V ^ (2 ^ l) :=
  doubling_left_invariants hseq.swap hF₀ hG₀ l

/-- Coupled noncommutative residual equations when both left and right invariants hold:
`(X - P l) * (1 - Y * V ^ (2 ^ l) * X * W ^ (2 ^ l)) = (1 - X * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l)`
and
`(Y - G l) * (1 - X * W ^ (2 ^ l) * Y * V ^ (2 ^ l)) = (1 - Y * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l)`.
-/
theorem doubling_coupled_eq {E F G P : ℕ → Matrix n n R} {X Y W V : Matrix n n R}
    (hseq : IsDoublingSequence E F G P)
    (hE₀ : E 0 = (1 - G 0 * X) * W) (hP₀ : X - P 0 = F 0 * X * W)
    (hF₀ : F 0 = (1 - P 0 * Y) * V) (hG₀ : Y - G 0 = E 0 * Y * V) (l : ℕ) :
    (X - P l) * (1 - Y * V ^ (2 ^ l) * X * W ^ (2 ^ l)) =
        (1 - X * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l) ∧
      (Y - G l) * (1 - X * W ^ (2 ^ l) * Y * V ^ (2 ^ l)) =
        (1 - Y * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l) := by
  obtain ⟨hE, hP⟩ := doubling_left_invariants hseq hE₀ hP₀ l
  obtain ⟨hF, hG⟩ := doubling_right_invariants hseq hF₀ hG₀ l
  have hP' : P l * Y * V ^ (2 ^ l) * X * W ^ (2 ^ l) =
      P l - X + V ^ (2 ^ l) * X * W ^ (2 ^ l) := by
    have h1 : X - P l = (1 - P l * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l) := by
      rw [hP, hF]
    calc
      P l * Y * V ^ (2 ^ l) * X * W ^ (2 ^ l)
          = V ^ (2 ^ l) * X * W ^ (2 ^ l) - (1 - P l * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l) := by
            noncomm_ring
      _ = V ^ (2 ^ l) * X * W ^ (2 ^ l) - (X - P l) := by rw [← h1]
      _ = P l - X + V ^ (2 ^ l) * X * W ^ (2 ^ l) := by noncomm_ring
  have hG' : G l * X * W ^ (2 ^ l) * Y * V ^ (2 ^ l) =
      G l - Y + W ^ (2 ^ l) * Y * V ^ (2 ^ l) := by
    have h2 : Y - G l = (1 - G l * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l) := by
      rw [hG, hE]
    calc
      G l * X * W ^ (2 ^ l) * Y * V ^ (2 ^ l)
          = W ^ (2 ^ l) * Y * V ^ (2 ^ l) - (1 - G l * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l) := by
            noncomm_ring
      _ = W ^ (2 ^ l) * Y * V ^ (2 ^ l) - (Y - G l) := by rw [← h2]
      _ = G l - Y + W ^ (2 ^ l) * Y * V ^ (2 ^ l) := by noncomm_ring
  refine ⟨?_, ?_⟩
  · calc
      (X - P l) * (1 - Y * V ^ (2 ^ l) * X * W ^ (2 ^ l))
          = X - P l - X * Y * V ^ (2 ^ l) * X * W ^ (2 ^ l) +
              P l * Y * V ^ (2 ^ l) * X * W ^ (2 ^ l) := by noncomm_ring
      _ = X - P l - X * Y * V ^ (2 ^ l) * X * W ^ (2 ^ l) +
            (P l - X + V ^ (2 ^ l) * X * W ^ (2 ^ l)) := by rw [hP']
      _ = (1 - X * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l) := by noncomm_ring
  · calc
      (Y - G l) * (1 - X * W ^ (2 ^ l) * Y * V ^ (2 ^ l))
          = Y - G l - Y * X * W ^ (2 ^ l) * Y * V ^ (2 ^ l) +
              G l * X * W ^ (2 ^ l) * Y * V ^ (2 ^ l) := by noncomm_ring
      _ = Y - G l - Y * X * W ^ (2 ^ l) * Y * V ^ (2 ^ l) +
            (G l - Y + W ^ (2 ^ l) * Y * V ^ (2 ^ l)) := by rw [hG']
      _ = (1 - Y * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l) := by noncomm_ring

end Invariants

/-! ### R-quadratic convergence over `ℂ` and `ℝ` under arbitrary seminorms -/

section Convergence

/-- Helper: in any finite-dimensional normed space over a complete nontrivially normed field `𝕜`,
every `Seminorm 𝕜 E` is bounded above by a nonnegative multiple of the norm. -/
private theorem seminorm_le_const_mul_norm {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (p : Seminorm 𝕜 E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  let b := Module.finBasis 𝕜 E
  have hsum : ∀ (s : Finset (Fin (Module.finrank 𝕜 E)))
      (f : Fin (Module.finrank 𝕜 E) → E), p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add p _ _).trans (add_le_add_right ih _)
  refine ⟨∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i), ?_, fun x ↦ ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p _)
  · calc
      p x = p (∑ i, b.coord i x • b i) := by
        simp only [Module.Basis.coord_apply]
        rw [b.sum_repr x]
      _ ≤ ∑ i, p (b.coord i x • b i) := hsum _ _
      _ = ∑ i, ‖b.coord i x‖ * p (b i) := by simp [map_smul_eq_mul]
      _ ≤ ∑ i, (‖(b.coord i).toContinuousLinearMap‖ * ‖x‖) * p (b i) := by
        gcongr with i
        exact (b.coord i).toContinuousLinearMap.le_opNorm x
      _ = (∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)) * ‖x‖ := by
        simp_rw [Finset.sum_mul, mul_right_comm]

/-- Helper: convergence of `A l - L` in `Matrix.linftyOpNormedAddCommGroup` implies convergence
`Tendsto A atTop (nhds L)` in the default product topology on `Matrix n n α`. -/
private theorem tendsto_of_linftyOpNorm_sub_tendsto_zero {n α : Type*} [Fintype n]
    [NormedAddCommGroup α] {A : ℕ → Matrix n n α} {L : Matrix n n α}
    (h : Tendsto (fun l ↦ @norm _ Matrix.linftyOpNormedAddCommGroup.toNorm (A l - L))
      atTop (nhds 0)) :
    Tendsto A atTop (nhds L) := by
  let : NormedAddCommGroup (Matrix n n α) := Matrix.linftyOpNormedAddCommGroup
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) h
  have hrow : ‖(A l - L) i j‖ ≤ ∑ k : n, ‖(A l - L) i k‖ :=
    Finset.single_le_sum (fun k _ ↦ norm_nonneg _) (Finset.mem_univ j)
  have hsup : (∑ k : n, ‖(A l - L) i k‖) ≤ ‖A l - L‖ := by
    rw [linfty_opNorm_def]
    have hnn : (∑ k : n, ‖(A l - L) i k‖₊) ≤
        Finset.univ.sup fun r : n ↦ ∑ k : n, ‖(A l - L) r k‖₊ :=
      Finset.le_sup (f := fun r : n ↦ ∑ k : n, ‖(A l - L) r k‖₊) (Finset.mem_univ i)
    calc
      ∑ k : n, ‖(A l - L) i k‖ = ↑(∑ k : n, ‖(A l - L) i k‖₊) := by
        rw [NNReal.coe_sum]; rfl
      _ ≤ ↑(Finset.univ.sup fun r : n ↦ ∑ k : n, ‖(A l - L) r k‖₊) := NNReal.coe_le_coe.2 hnn
  exact hrow.trans hsup

/-- Helper: boundedness of `Set.range (fun l i j ↦ F l i j)` in `ℕ → n → n → α` yields a uniform
bound on `Matrix.linftyOpNormedAddCommGroup` norms. -/
private theorem exists_linftyOpNorm_le_of_isBounded {n α : Type*} [Fintype n]
    [NormedAddCommGroup α] {F : ℕ → Matrix n n α}
    (hF : Bornology.IsBounded (Set.range fun l (i j : n) ↦ F l i j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ,
      @norm _ Matrix.linftyOpNormedAddCommGroup.toNorm (F l) ≤ C := by
  let : NormedAddCommGroup (Matrix n n α) := Matrix.linftyOpNormedAddCommGroup
  have hentry : ∀ i j : n, ∃ Cij : ℝ, 0 ≤ Cij ∧ ∀ l : ℕ, ‖F l i j‖ ≤ Cij := by
    intro i j
    have hb : Bornology.IsBounded (Set.range fun l ↦ F l i j) := by
      have heval : Bornology.IsBounded
          ((fun M : n → n → α ↦ M i j) '' Set.range fun l (i j : n) ↦ F l i j) :=
        ((LipschitzWith.eval j).comp
          (LipschitzWith.eval (α := fun _ : n ↦ n → α) i)).isBounded_image hF
      rwa [← Set.range_comp] at heval
    obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hb
    exact ⟨max C₀ 0, le_max_right _ _, fun l ↦ (hC₀ _ ⟨l, rfl⟩).trans (le_max_left _ _)⟩
  choose Cij hCij₀ hCij using hentry
  refine ⟨∑ i : n, ∑ j : n, Cij i j, ?_, fun l ↦ ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCij₀ i j
  · rw [linfty_opNorm_def]
    have hnn : (Finset.univ.sup fun i : n ↦ ∑ j : n, ‖F l i j‖₊) ≤
        ∑ i : n, ∑ j : n, Real.toNNReal (Cij i j) :=
      Finset.sup_le fun i _ ↦
        (Finset.sum_le_sum fun j _ ↦
          (Real.le_toNNReal_iff_coe_le (hCij₀ i j)).2
            (show ((‖F l i j‖₊ : NNReal) : ℝ) ≤ Cij i j from hCij i j l)).trans
          (Finset.single_le_sum (f := fun r : n ↦ ∑ j : n, Real.toNNReal (Cij r j))
            (fun _ _ ↦ bot_le) (Finset.mem_univ i))
    have hcoe : ((∑ i : n, ∑ j : n, Real.toNNReal (Cij i j) : NNReal) : ℝ) =
        ∑ i : n, ∑ j : n, Cij i j := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact Real.coe_toNNReal _ (hCij₀ i j)
    exact (NNReal.coe_le_coe.2 hnn).trans_eq hcoe

/-- Helper: in `Matrix.linftyOpNormedAddCommGroup`, mapping a real matrix via `Complex.ofReal`
preserves the norm. -/
private theorem linftyOpNorm_map_ofReal {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    @norm (Matrix n n ℝ) Matrix.linftyOpNormedAddCommGroup.toNorm M =
      @norm (Matrix n n ℂ) Matrix.linftyOpNormedAddCommGroup.toNorm (M.map Complex.ofReal) := by
  let : NormedAddCommGroup (Matrix n n ℝ) := Matrix.linftyOpNormedAddCommGroup
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.linftyOpNormedAddCommGroup
  change ‖M‖ = ‖M.map Complex.ofReal‖
  simp only [linfty_opNorm_def, Matrix.map_apply, Complex.nnNorm_real]

/-- Helper: Gelfand's spectral radius formula specialized to `2 ^ l`-th powers in a complex
Banach algebra `A` when `spectralRadius ℂ W ≤ ENNReal.ofReal τ` with `0 ≤ τ < 1`. -/
private theorem gelfand_two_pow_bounds {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {W : A} {τ : ℝ}
    (hW : spectralRadius ℂ W ≤ ENNReal.ofReal τ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    Tendsto (fun l : ℕ ↦ ‖W ^ (2 ^ l)‖) atTop (nhds 0) ∧
      ∀ σ : ℝ, τ < σ → ∀ᶠ l : ℕ in atTop, ‖W ^ (2 ^ l)‖ ^ ((1 : ℝ) / (2 : ℝ) ^ l) ≤ σ := by
  have hgelf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius W
  have htwo : Tendsto (fun l : ℕ ↦ (2 : ℕ) ^ l) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ hn.trans Nat.lt_two_pow_self.le⟩
  have hgelf2 : Tendsto (fun l : ℕ ↦ ENNReal.ofReal (‖W ^ (2 ^ l)‖ ^ ((1 : ℝ) / (2 ^ l : ℕ))))
      atTop (nhds (spectralRadius ℂ W)) := hgelf.comp htwo
  have hev_le : ∀ σ : ℝ, τ < σ →
      ∀ᶠ l : ℕ in atTop, ‖W ^ (2 ^ l)‖ ^ ((1 : ℝ) / (2 : ℝ) ^ l) ≤ σ := by
    intro σ hτσ
    have hσ_pos : 0 < σ := lt_of_le_of_lt hτ₀ hτσ
    have hlt : spectralRadius ℂ W < ENNReal.ofReal σ :=
      lt_of_le_of_lt hW ((ENNReal.ofReal_lt_ofReal_iff hσ_pos).2 hτσ)
    filter_upwards [hgelf2.eventually (Iio_mem_nhds hlt)] with l hl
    have hl' : ‖W ^ (2 ^ l)‖ ^ ((1 : ℝ) / (2 ^ l : ℕ)) < σ :=
      (ENNReal.ofReal_lt_ofReal_iff hσ_pos).1 hl
    simpa [Nat.cast_pow] using hl'.le
  refine ⟨?_, hev_le⟩
  let σ : ℝ := (τ + 1) / 2
  have hτσ : τ < σ := by dsimp [σ]; linarith
  have hσ₀ : 0 < σ := lt_of_le_of_lt hτ₀ hτσ
  have hσ₁ : σ < 1 := by dsimp [σ]; linarith
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ₀.le hσ₁).comp htwo)
  filter_upwards [hev_le σ hτσ] with l hl
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ l := pow_pos zero_lt_two l
  have hnonneg : 0 ≤ ‖W ^ (2 ^ l)‖ := norm_nonneg _
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hl hpow_pos.le
  rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hpow_pos.ne', Real.rpow_one] at h1
  norm_cast at h1

/-- Helper: `Filter.limsup (fun l ↦ (a l) ^ (1 / 2 ^ l)) atTop ≤ τ₁ * τ₂` whenever `0 ≤ a l` and
`a l ≤ C * b₁ l * b₂ l` eventually with `limsup bᵢ^(1/2^l) ≤ τᵢ`. -/
private theorem limsup_rpow_two_pow_le_of_mul_two {a b₁ b₂ : ℕ → ℝ} {C τ₁ τ₂ : ℝ}
    (ha : ∀ l, 0 ≤ a l) (hb₁ : ∀ l, 0 ≤ b₁ l) (hb₂ : ∀ l, 0 ≤ b₂ l)
    (hC : 0 ≤ C) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hdom : ∀ᶠ l in atTop, a l ≤ C * b₁ l * b₂ l)
    (he₁ : ∀ σ : ℝ, τ₁ < σ → ∀ᶠ l in atTop, (b₁ l) ^ ((1 : ℝ) / (2 : ℝ) ^ l) ≤ σ)
    (he₂ : ∀ σ : ℝ, τ₂ < σ → ∀ᶠ l in atTop, (b₂ l) ^ ((1 : ℝ) / (2 : ℝ) ^ l) ≤ σ) :
    Filter.limsup (fun l : ℕ ↦ (a l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ₁ * τ₂ := by
  have h_inv_zero : Tendsto (fun l : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ l) atTop (nhds 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  have hC_ev : ∀ η : ℝ, 1 < η → ∀ᶠ l in atTop, C ^ ((1 : ℝ) / (2 : ℝ) ^ l) ≤ η := by
    intro η hη
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · refine Filter.Eventually.of_forall fun l ↦ ?_
      have hr : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ l := by positivity
      rw [Real.zero_rpow hr.ne']
      linarith
    · have hlim : Tendsto (fun l : ℕ ↦ C ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop (nhds 1) := by
        have h1 : Tendsto (fun l : ℕ ↦ C ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop (nhds (C ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow hCpos.ne').tendsto.comp h_inv_zero
        rwa [Real.rpow_zero] at h1
      exact hlim.eventually (Iic_mem_nhds hη)
  have h_ev_le : ∀ y : ℝ, τ₁ * τ₂ < y →
      ∀ᶠ l in atTop, (a l) ^ ((1 : ℝ) / (2 : ℝ) ^ l) ≤ y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_le_of_lt (mul_nonneg hτ₁ hτ₂) hy
    let δ : ℝ := y - τ₁ * τ₂
    have hδ : 0 < δ := sub_pos.2 hy
    let σ₁ : ℝ := τ₁ + min 1 (δ / (2 * (τ₂ + 1)))
    let σ₂ : ℝ := τ₂ + min 1 (δ / (2 * (τ₁ + 2)))
    have hστ₁ : τ₁ < σ₁ := by
      dsimp [σ₁]
      have : 0 < min 1 (δ / (2 * (τ₂ + 1))) := lt_min zero_lt_one (by positivity)
      linarith
    have hστ₂ : τ₂ < σ₂ := by
      dsimp [σ₂]
      have : 0 < min 1 (δ / (2 * (τ₁ + 2))) := lt_min zero_lt_one (by positivity)
      linarith
    have hσ₁_pos : 0 < σ₁ := lt_of_le_of_lt hτ₁ hστ₁
    have hσ₂_pos : 0 < σ₂ := lt_of_le_of_lt hτ₂ hστ₂
    have hσ₁_le : σ₁ ≤ τ₁ + 1 := by dsimp [σ₁]; linarith [min_le_left 1 (δ / (2 * (τ₂ + 1)))]
    have hσ₁₂_lt : σ₁ * σ₂ < y := by
      have h1 : σ₁ * σ₂ - τ₁ * τ₂ = (σ₁ - τ₁) * τ₂ + σ₁ * (σ₂ - τ₂) := by ring
      have h2 : (σ₁ - τ₁) * τ₂ ≤ δ / 2 := by
        have hm : σ₁ - τ₁ ≤ δ / (2 * (τ₂ + 1)) := by
          dsimp [σ₁]; linarith [min_le_right 1 (δ / (2 * (τ₂ + 1)))]
        calc
          (σ₁ - τ₁) * τ₂ ≤ (δ / (2 * (τ₂ + 1))) * τ₂ := mul_le_mul_of_nonneg_right hm hτ₂
          _ ≤ (δ / (2 * (τ₂ + 1))) * (τ₂ + 1) := by gcongr; linarith
          _ = δ / 2 := by field_simp
      have h3 : σ₁ * (σ₂ - τ₂) ≤ δ / 2 := by
        have hm : σ₂ - τ₂ ≤ δ / (2 * (τ₁ + 2)) := by
          dsimp [σ₂]; linarith [min_le_right 1 (δ / (2 * (τ₁ + 2)))]
        calc
          σ₁ * (σ₂ - τ₂) ≤ (τ₁ + 1) * (δ / (2 * (τ₁ + 2))) :=
            mul_le_mul hσ₁_le hm (by linarith) (by positivity)
          _ ≤ (τ₁ + 2) * (δ / (2 * (τ₁ + 2))) := by gcongr; linarith
          _ = δ / 2 := by field_simp
      have hdiff : σ₁ * σ₂ - τ₁ * τ₂ ≤ y - τ₁ * τ₂ := by
        calc
          σ₁ * σ₂ - τ₁ * τ₂ = (σ₁ - τ₁) * τ₂ + σ₁ * (σ₂ - τ₂) := h1
          _ ≤ δ / 2 + δ / 2 := add_le_add h2 h3
          _ = y - τ₁ * τ₂ := by dsimp [δ]; ring
      have hle : σ₁ * σ₂ ≤ y := by
        have := sub_le_iff_le_add.1 hdiff
        linarith
      exact lt_of_le_of_ne hle fun heq ↦ by
        rw [heq] at hdiff
        have hlt2 : σ₁ * (σ₂ - τ₂) < δ / 2 := by
          have hm : σ₂ - τ₂ ≤ δ / (2 * (τ₁ + 2)) := by
            dsimp [σ₂]; linarith [min_le_right 1 (δ / (2 * (τ₁ + 2)))]
          calc
            σ₁ * (σ₂ - τ₂) ≤ (τ₁ + 1) * (δ / (2 * (τ₁ + 2))) :=
              mul_le_mul hσ₁_le hm (by linarith) (by positivity)
            _ < (τ₁ + 2) * (δ / (2 * (τ₁ + 2))) := by
              exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
            _ = δ / 2 := by field_simp
        linarith [h1, h2, hlt2]
    have hσprod_pos : 0 < σ₁ * σ₂ := mul_pos hσ₁_pos hσ₂_pos
    let η : ℝ := y / (σ₁ * σ₂)
    have hη : 1 < η := (one_lt_div hσprod_pos).2 hσ₁₂_lt
    filter_upwards [hdom, hC_ev η hη, he₁ σ₁ hστ₁, he₂ σ₂ hστ₂] with l hl hCl hb₁l hb₂l
    have hr : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ l := by positivity
    calc
      (a l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)
          ≤ (C * b₁ l * b₂ l) ^ ((1 : ℝ) / (2 : ℝ) ^ l) :=
            Real.rpow_le_rpow (ha l) hl hr
      _ = C ^ ((1 : ℝ) / (2 : ℝ) ^ l) * (b₁ l) ^ ((1 : ℝ) / (2 : ℝ) ^ l) *
            (b₂ l) ^ ((1 : ℝ) / (2 : ℝ) ^ l) := by
            rw [Real.mul_rpow (mul_nonneg hC (hb₁ l)) (hb₂ l), Real.mul_rpow hC (hb₁ l)]
      _ ≤ η * σ₁ * σ₂ := by
            refine mul_le_mul (mul_le_mul hCl hb₁l (Real.rpow_nonneg (hb₁ l) _) (by positivity))
              hb₂l (Real.rpow_nonneg (hb₂ l) _) (by positivity)
      _ = y := by dsimp [η]; field_simp
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun l : ℕ ↦ (a l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) :=
    ⟨0, fun b hb ↦ by
      obtain ⟨l, hl⟩ := (Filter.eventually_map.1 hb).exists
      exact (Real.rpow_nonneg (ha l) _).trans hl⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun l : ℕ ↦ (a l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) :=
    ⟨τ₁ * τ₂ + 1, Filter.eventually_map.2 (h_ev_le (τ₁ * τ₂ + 1) (by linarith))⟩
  rw [Filter.limsup_le_iff hcobdd hbdd]
  intro y hy
  let y' : ℝ := (τ₁ * τ₂ + y) / 2
  have hy'₁ : τ₁ * τ₂ < y' := by dsimp [y']; linarith
  have hy'₂ : y' < y := by dsimp [y']; linarith
  filter_upwards [h_ev_le y' hy'₁] with l hl
  exact lt_of_le_of_lt hl hy'₂

/-- Helper: `Filter.limsup (fun l ↦ (a l) ^ (1 / 2 ^ l)) atTop ≤ τ` whenever `0 ≤ a l` and
`a l ≤ C * b l` eventually with `limsup b^(1/2^l) ≤ τ`. -/
private theorem limsup_rpow_two_pow_le_of_mul_one {a b : ℕ → ℝ} {C τ : ℝ}
    (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hdom : ∀ᶠ l in atTop, a l ≤ C * b l)
    (he : ∀ σ : ℝ, τ < σ → ∀ᶠ l in atTop, (b l) ^ ((1 : ℝ) / (2 : ℝ) ^ l) ≤ σ) :
    Filter.limsup (fun l : ℕ ↦ (a l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ := by
  have h1 : ∀ l : ℕ, 0 ≤ (1 : ℝ) := fun _ ↦ zero_le_one
  have he1 : ∀ σ : ℝ, 1 < σ → ∀ᶠ l in atTop, (1 : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ l) ≤ σ := by
    intro σ hσ
    exact Filter.Eventually.of_forall fun _ ↦ by simpa using hσ.le
  simpa using limsup_rpow_two_pow_le_of_mul_two ha hb h1 hC hτ zero_le_one
    (by simpa using hdom) he he1

/-- Helper: transferring `limsup (fun l ↦ (b l) ^ (1 / 2 ^ l)) atTop ≤ τ` across `a l ≤ C * b l`. -/
private theorem limsup_rpow_two_pow_transfer {a b : ℕ → ℝ} {C τ : ℝ}
    (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hdom : ∀ l, a l ≤ C * b l)
    (hb_lim : Tendsto b atTop (nhds 0))
    (hlim : Filter.limsup (fun l : ℕ ↦ (b l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ) :
    Filter.limsup (fun l : ℕ ↦ (a l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun l : ℕ ↦ (b l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) :=
    ⟨0, fun x hx ↦ by
      obtain ⟨l, hl⟩ := (Filter.eventually_map.1 hx).exists
      exact (Real.rpow_nonneg (hb l) _).trans hl⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun l : ℕ ↦ (b l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) := by
    refine ⟨1, Filter.eventually_map.2 ?_⟩
    filter_upwards [hb_lim.eventually (Iic_mem_nhds zero_lt_one)] with l hl
    exact Real.rpow_le_one (hb l) hl (by positivity)
  refine limsup_rpow_two_pow_le_of_mul_one ha hb hC hτ (Filter.Eventually.of_forall hdom) ?_
  intro σ hτσ
  filter_upwards [(Filter.limsup_le_iff hcobdd hbdd).1 hlim σ hτσ] with l hl
  exact hl.le

/-- **R-quadratic convergence of standard-form doubling over `ℂ`**:
under both left and right algebraic invariants with `spectralRadius ℂ W ≤ ENNReal.ofReal τ` and
`spectralRadius ℂ V ≤ ENNReal.ofReal τ` (`0 ≤ τ < 1`), the iterates satisfy `P l → X`, `G l → Y`,
`E l → 0`, and `F l → 0`, and for every complex seminorm `p` on `Matrix n n ℂ`,
`limsup p(P l - X)^(1/2^l) ≤ τ^2`, `limsup p(G l - Y)^(1/2^l) ≤ τ^2`,
`limsup p(E l)^(1/2^l) ≤ τ`, and `limsup p(F l)^(1/2^l) ≤ τ`. -/
theorem doubling_tendsto_and_limsup_pow_le_complex {n : Type*} [Fintype n] [DecidableEq n]
    {E F G P : ℕ → Matrix n n ℂ} {X Y W V : Matrix n n ℂ} {τ : ℝ}
    (hseq : IsDoublingSequence E F G P)
    (hE₀ : E 0 = (1 - G 0 * X) * W) (hP₀ : X - P 0 = F 0 * X * W)
    (hF₀ : F 0 = (1 - P 0 * Y) * V) (hG₀ : Y - G 0 = E 0 * Y * V)
    (hW : spectralRadius ℂ W ≤ ENNReal.ofReal τ)
    (hV : spectralRadius ℂ V ≤ ENNReal.ofReal τ)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    Tendsto P atTop (nhds X) ∧ Tendsto G atTop (nhds Y) ∧
      Tendsto E atTop (nhds 0) ∧ Tendsto F atTop (nhds 0) ∧
      ∀ p : Seminorm ℂ (Matrix n n ℂ),
        Filter.limsup (fun l : ℕ ↦ p (P l - X) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ ^ 2 ∧
        Filter.limsup (fun l : ℕ ↦ p (G l - Y) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ ^ 2 ∧
        Filter.limsup (fun l : ℕ ↦ p (E l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ ∧
        Filter.limsup (fun l : ℕ ↦ p (F l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ := by
  let : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨hW_norm_lim, hW_ev⟩ := gelfand_two_pow_bounds hW hτ₀ hτ₁
  obtain ⟨hV_norm_lim, hV_ev⟩ := gelfand_two_pow_bounds hV hτ₀ hτ₁
  let Rseq : ℕ → Matrix n n ℂ := fun l ↦ Y * V ^ (2 ^ l) * X * W ^ (2 ^ l)
  let Sseq : ℕ → Matrix n n ℂ := fun l ↦ X * W ^ (2 ^ l) * Y * V ^ (2 ^ l)
  have hR_lim : Tendsto (fun l : ℕ ↦ ‖Rseq l‖) atTop (nhds 0) := by
    refine squeeze_zero (g := fun l ↦ ‖Y‖ * ‖V ^ (2 ^ l)‖ * ‖X‖ * ‖W ^ (2 ^ l)‖)
      (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) ?_
    · calc
        ‖Rseq l‖ ≤ ‖Y * V ^ (2 ^ l) * X‖ * ‖W ^ (2 ^ l)‖ := norm_mul_le _ _
        _ ≤ ‖Y * V ^ (2 ^ l)‖ * ‖X‖ * ‖W ^ (2 ^ l)‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖Y‖ * ‖V ^ (2 ^ l)‖ * ‖X‖ * ‖W ^ (2 ^ l)‖ := by gcongr; exact norm_mul_le _ _
    · simpa using ((tendsto_const_nhds.mul hV_norm_lim).mul tendsto_const_nhds).mul hW_norm_lim
  have hS_lim : Tendsto (fun l : ℕ ↦ ‖Sseq l‖) atTop (nhds 0) := by
    refine squeeze_zero (g := fun l ↦ ‖X‖ * ‖W ^ (2 ^ l)‖ * ‖Y‖ * ‖V ^ (2 ^ l)‖)
      (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) ?_
    · calc
        ‖Sseq l‖ ≤ ‖X * W ^ (2 ^ l) * Y‖ * ‖V ^ (2 ^ l)‖ := norm_mul_le _ _
        _ ≤ ‖X * W ^ (2 ^ l)‖ * ‖Y‖ * ‖V ^ (2 ^ l)‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ ‖X‖ * ‖W ^ (2 ^ l)‖ * ‖Y‖ * ‖V ^ (2 ^ l)‖ := by gcongr; exact norm_mul_le _ _
    · simpa using ((tendsto_const_nhds.mul hW_norm_lim).mul tendsto_const_nhds).mul hV_norm_lim
  have h1_norm : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [linfty_opNorm_def]
    have hnn : (Finset.univ.sup fun i : n ↦ ∑ j : n, ‖(1 : Matrix n n ℂ) i j‖₊) ≤ 1 :=
      Finset.sup_le fun i _ ↦ by
        simp [Matrix.one_apply, apply_ite nnNorm]
    exact NNReal.coe_le_coe.2 hnn
  have hPX_dom : ∀ᶠ l in atTop,
      ‖P l - X‖ ≤ (2 * ‖1 - X * Y‖ * ‖X‖) * ‖V ^ (2 ^ l)‖ * ‖W ^ (2 ^ l)‖ := by
    filter_upwards [hR_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with l hl
    have hl1 : ‖Rseq l‖ < 1 := lt_of_le_of_lt hl (by norm_num)
    let u : (Matrix n n ℂ)ˣ := Units.oneSub (Rseq l) hl1
    have hu_inv : ‖(↑u⁻¹ : Matrix n n ℂ)‖ ≤ 2 := by
      have h1 : ‖∑' m : ℕ, (Rseq l) ^ m‖ ≤ ‖(1 : Matrix n n ℂ)‖ - 1 + (1 - ‖Rseq l‖)⁻¹ :=
        tsum_geometric_le_of_norm_lt_one (Rseq l) hl1
      have h3 : (1 - ‖Rseq l‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      change ‖∑' m : ℕ, (Rseq l) ^ m‖ ≤ 2
      linarith
    have hcoupled := (doubling_coupled_eq hseq hE₀ hP₀ hF₀ hG₀ l).1
    have hu_mul : (1 - Rseq l) * (↑u⁻¹ : Matrix n n ℂ) = 1 := u.mul_inv
    have hsolve : X - P l =
        (1 - X * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l) * (↑u⁻¹ : Matrix n n ℂ) := by
      calc
        X - P l = (X - P l) * ((1 - Rseq l) * (↑u⁻¹ : Matrix n n ℂ)) := by
          rw [hu_mul, Matrix.mul_one]
        _ = ((X - P l) * (1 - Rseq l)) * (↑u⁻¹ : Matrix n n ℂ) := by rw [Matrix.mul_assoc]
        _ = (1 - X * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l) * (↑u⁻¹ : Matrix n n ℂ) := by rw [hcoupled]
    calc
      ‖P l - X‖ = ‖X - P l‖ := norm_sub_rev _ _
      _ = ‖(1 - X * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l) * (↑u⁻¹ : Matrix n n ℂ)‖ := by rw [hsolve]
      _ ≤ ‖(1 - X * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l)‖ * ‖(↑u⁻¹ : Matrix n n ℂ)‖ :=
          norm_mul_le _ _
      _ ≤ (‖1 - X * Y‖ * ‖V ^ (2 ^ l)‖ * ‖X‖ * ‖W ^ (2 ^ l)‖) * 2 := by
          refine mul_le_mul ?_ hu_inv (norm_nonneg _) (by positivity)
          calc
            ‖(1 - X * Y) * V ^ (2 ^ l) * X * W ^ (2 ^ l)‖
                ≤ ‖(1 - X * Y) * V ^ (2 ^ l) * X‖ * ‖W ^ (2 ^ l)‖ := norm_mul_le _ _
            _ ≤ ‖(1 - X * Y) * V ^ (2 ^ l)‖ * ‖X‖ * ‖W ^ (2 ^ l)‖ := by
                gcongr; exact norm_mul_le _ _
            _ ≤ ‖1 - X * Y‖ * ‖V ^ (2 ^ l)‖ * ‖X‖ * ‖W ^ (2 ^ l)‖ := by
                gcongr; exact norm_mul_le _ _
      _ = (2 * ‖1 - X * Y‖ * ‖X‖) * ‖V ^ (2 ^ l)‖ * ‖W ^ (2 ^ l)‖ := by ring
  have hGY_dom : ∀ᶠ l in atTop,
      ‖G l - Y‖ ≤ (2 * ‖1 - Y * X‖ * ‖Y‖) * ‖W ^ (2 ^ l)‖ * ‖V ^ (2 ^ l)‖ := by
    filter_upwards [hS_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with l hl
    have hl1 : ‖Sseq l‖ < 1 := lt_of_le_of_lt hl (by norm_num)
    let u : (Matrix n n ℂ)ˣ := Units.oneSub (Sseq l) hl1
    have hu_inv : ‖(↑u⁻¹ : Matrix n n ℂ)‖ ≤ 2 := by
      have h1 : ‖∑' m : ℕ, (Sseq l) ^ m‖ ≤ ‖(1 : Matrix n n ℂ)‖ - 1 + (1 - ‖Sseq l‖)⁻¹ :=
        tsum_geometric_le_of_norm_lt_one (Sseq l) hl1
      have h3 : (1 - ‖Sseq l‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      change ‖∑' m : ℕ, (Sseq l) ^ m‖ ≤ 2
      linarith
    have hcoupled := (doubling_coupled_eq hseq hE₀ hP₀ hF₀ hG₀ l).2
    have hu_mul : (1 - Sseq l) * (↑u⁻¹ : Matrix n n ℂ) = 1 := u.mul_inv
    have hsolve : Y - G l =
        (1 - Y * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l) * (↑u⁻¹ : Matrix n n ℂ) := by
      calc
        Y - G l = (Y - G l) * ((1 - Sseq l) * (↑u⁻¹ : Matrix n n ℂ)) := by
          rw [hu_mul, Matrix.mul_one]
        _ = ((Y - G l) * (1 - Sseq l)) * (↑u⁻¹ : Matrix n n ℂ) := by rw [Matrix.mul_assoc]
        _ = (1 - Y * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l) * (↑u⁻¹ : Matrix n n ℂ) := by rw [hcoupled]
    calc
      ‖G l - Y‖ = ‖Y - G l‖ := norm_sub_rev _ _
      _ = ‖(1 - Y * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l) * (↑u⁻¹ : Matrix n n ℂ)‖ := by rw [hsolve]
      _ ≤ ‖(1 - Y * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l)‖ * ‖(↑u⁻¹ : Matrix n n ℂ)‖ :=
          norm_mul_le _ _
      _ ≤ (‖1 - Y * X‖ * ‖W ^ (2 ^ l)‖ * ‖Y‖ * ‖V ^ (2 ^ l)‖) * 2 := by
          refine mul_le_mul ?_ hu_inv (norm_nonneg _) (by positivity)
          calc
            ‖(1 - Y * X) * W ^ (2 ^ l) * Y * V ^ (2 ^ l)‖
                ≤ ‖(1 - Y * X) * W ^ (2 ^ l) * Y‖ * ‖V ^ (2 ^ l)‖ := norm_mul_le _ _
            _ ≤ ‖(1 - Y * X) * W ^ (2 ^ l)‖ * ‖Y‖ * ‖V ^ (2 ^ l)‖ := by
                gcongr; exact norm_mul_le _ _
            _ ≤ ‖1 - Y * X‖ * ‖W ^ (2 ^ l)‖ * ‖Y‖ * ‖V ^ (2 ^ l)‖ := by
                gcongr; exact norm_mul_le _ _
      _ = (2 * ‖1 - Y * X‖ * ‖Y‖) * ‖W ^ (2 ^ l)‖ * ‖V ^ (2 ^ l)‖ := by ring
  have hP_norm_lim : Tendsto (fun l : ℕ ↦ ‖P l - X‖) atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hPX_dom
      (by simpa using (tendsto_const_nhds.mul hV_norm_lim).mul hW_norm_lim)
  have hG_norm_lim : Tendsto (fun l : ℕ ↦ ‖G l - Y‖) atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hGY_dom
      (by simpa using (tendsto_const_nhds.mul hW_norm_lim).mul hV_norm_lim)
  have hE_dom : ∀ᶠ l in atTop, ‖E l‖ ≤ (‖1 - Y * X‖ + ‖X‖) * ‖W ^ (2 ^ l)‖ := by
    filter_upwards [hG_norm_lim.eventually (Iic_mem_nhds zero_lt_one)] with l hl
    rw [(doubling_left_invariants hseq hE₀ hP₀ l).1]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc
      ‖1 - G l * X‖ = ‖(1 - Y * X) - (G l - Y) * X‖ := by congr 1; noncomm_ring
      _ ≤ ‖1 - Y * X‖ + ‖(G l - Y) * X‖ := norm_sub_le _ _
      _ ≤ ‖1 - Y * X‖ + ‖G l - Y‖ * ‖X‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖1 - Y * X‖ + 1 * ‖X‖ := by gcongr
      _ = ‖1 - Y * X‖ + ‖X‖ := by ring
  have hF_dom : ∀ᶠ l in atTop, ‖F l‖ ≤ (‖1 - X * Y‖ + ‖Y‖) * ‖V ^ (2 ^ l)‖ := by
    filter_upwards [hP_norm_lim.eventually (Iic_mem_nhds zero_lt_one)] with l hl
    rw [(doubling_right_invariants hseq hF₀ hG₀ l).1]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc
      ‖1 - P l * Y‖ = ‖(1 - X * Y) - (P l - X) * Y‖ := by congr 1; noncomm_ring
      _ ≤ ‖1 - X * Y‖ + ‖(P l - X) * Y‖ := norm_sub_le _ _
      _ ≤ ‖1 - X * Y‖ + ‖P l - X‖ * ‖Y‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖1 - X * Y‖ + 1 * ‖Y‖ := by gcongr
      _ = ‖1 - X * Y‖ + ‖Y‖ := by ring
  have hE_norm_lim : Tendsto (fun l : ℕ ↦ ‖E l - 0‖) atTop (nhds 0) := by
    simpa only [sub_zero] using squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hE_dom (by simpa using tendsto_const_nhds.mul hW_norm_lim)
  have hF_norm_lim : Tendsto (fun l : ℕ ↦ ‖F l - 0‖) atTop (nhds 0) := by
    simpa only [sub_zero] using squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hF_dom (by simpa using tendsto_const_nhds.mul hV_norm_lim)
  refine ⟨tendsto_of_linftyOpNorm_sub_tendsto_zero hP_norm_lim,
    tendsto_of_linftyOpNorm_sub_tendsto_zero hG_norm_lim,
    tendsto_of_linftyOpNorm_sub_tendsto_zero hE_norm_lim,
    tendsto_of_linftyOpNorm_sub_tendsto_zero hF_norm_lim, fun p ↦ ?_⟩
  obtain ⟨Cp, hCp₀, hCp⟩ := seminorm_le_const_mul_norm p
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdom' : ∀ᶠ l in atTop,
        p (P l - X) ≤ (Cp * (2 * ‖1 - X * Y‖ * ‖X‖)) * ‖V ^ (2 ^ l)‖ * ‖W ^ (2 ^ l)‖ := by
      filter_upwards [hPX_dom] with l hl
      exact (hCp _).trans ((mul_le_mul_of_nonneg_left hl hCp₀).trans_eq (by ring))
    simpa [sq] using limsup_rpow_two_pow_le_of_mul_two
      (fun l ↦ apply_nonneg p _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (by positivity) hτ₀ hτ₀ hdom' hV_ev hW_ev
  · have hdom' : ∀ᶠ l in atTop,
        p (G l - Y) ≤ (Cp * (2 * ‖1 - Y * X‖ * ‖Y‖)) * ‖W ^ (2 ^ l)‖ * ‖V ^ (2 ^ l)‖ := by
      filter_upwards [hGY_dom] with l hl
      exact (hCp _).trans ((mul_le_mul_of_nonneg_left hl hCp₀).trans_eq (by ring))
    simpa [sq] using limsup_rpow_two_pow_le_of_mul_two
      (fun l ↦ apply_nonneg p _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (by positivity) hτ₀ hτ₀ hdom' hW_ev hV_ev
  · have hdom' : ∀ᶠ l in atTop,
        p (E l) ≤ (Cp * (‖1 - Y * X‖ + ‖X‖)) * ‖W ^ (2 ^ l)‖ := by
      filter_upwards [hE_dom] with l hl
      exact (hCp _).trans ((mul_le_mul_of_nonneg_left hl hCp₀).trans_eq (by ring))
    exact limsup_rpow_two_pow_le_of_mul_one
      (fun l ↦ apply_nonneg p _) (fun _ ↦ norm_nonneg _) (by positivity) hτ₀ hdom' hW_ev
  · have hdom' : ∀ᶠ l in atTop,
        p (F l) ≤ (Cp * (‖1 - X * Y‖ + ‖Y‖)) * ‖V ^ (2 ^ l)‖ := by
      filter_upwards [hF_dom] with l hl
      exact (hCp _).trans ((mul_le_mul_of_nonneg_left hl hCp₀).trans_eq (by ring))
    exact limsup_rpow_two_pow_le_of_mul_one
      (fun l ↦ apply_nonneg p _) (fun _ ↦ norm_nonneg _) (by positivity) hτ₀ hdom' hV_ev

/-- Helper: entrywise convergence to `0` in `Matrix n n α` implies convergence to `0` in
`Matrix.linftyOpNormedAddCommGroup`. -/
private theorem linftyOpNorm_tendsto_zero_of_tendsto_zero {n α : Type*} [Fintype n]
    [NormedAddCommGroup α] {A : ℕ → Matrix n n α} (h : Tendsto A atTop (nhds 0)) :
    Tendsto (fun l ↦ @norm _ Matrix.linftyOpNormedAddCommGroup.toNorm (A l))
      atTop (nhds 0) := by
  classical
  let : NormedAddCommGroup (Matrix n n α) := Matrix.linftyOpNormedAddCommGroup
  have hsum : ∀ (s : Finset n) (g : n → ℕ → ℝ),
      (∀ j ∈ s, Tendsto (g j) atTop (nhds 0)) →
      Tendsto (fun l ↦ ∑ j ∈ s, g j l) atTop (nhds 0) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hg a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    (hsum Finset.univ (fun i l ↦ ∑ j : n, ‖A l i j‖) fun i _ ↦
      hsum Finset.univ (fun j l ↦ ‖A l i j‖) fun j _ ↦
        tendsto_zero_iff_norm_tendsto_zero.1 ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j)))
  rw [linfty_opNorm_def]
  have hnn : (Finset.univ.sup fun i : n ↦ ∑ j : n, ‖A l i j‖₊) ≤
      ∑ i : n, ∑ j : n, ‖A l i j‖₊ :=
    Finset.sup_le fun i _ ↦
      Finset.single_le_sum (f := fun r : n ↦ ∑ j : n, ‖A l r j‖₊)
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  calc
    ↑(Finset.univ.sup fun i : n ↦ ∑ j : n, ‖A l i j‖₊)
        ≤ ↑(∑ i : n, ∑ j : n, ‖A l i j‖₊) := NNReal.coe_le_coe.2 hnn
    _ = ∑ i : n, ∑ j : n, ‖A l i j‖ := by
        rw [NNReal.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [NNReal.coe_sum]
        rfl

/-- **R-quadratic convergence of standard-form doubling over `ℝ`**:
transferring via `Matrix.map Complex.ofReal`, if
`spectralRadius ℂ (W.map Complex.ofReal) ≤ ENNReal.ofReal τ` and
`spectralRadius ℂ (V.map Complex.ofReal) ≤ ENNReal.ofReal τ` (`0 ≤ τ < 1`), then `P l → X`,
`G l → Y`, `E l → 0`, and `F l → 0`, and for every real seminorm `p` on `Matrix n n ℝ`,
`limsup p(P l - X)^(1/2^l) ≤ τ^2`, `limsup p(G l - Y)^(1/2^l) ≤ τ^2`,
`limsup p(E l)^(1/2^l) ≤ τ`, and `limsup p(F l)^(1/2^l) ≤ τ`. -/
theorem doubling_tendsto_and_limsup_pow_le_real {n : Type*} [Fintype n] [DecidableEq n]
    {E F G P : ℕ → Matrix n n ℝ} {X Y W V : Matrix n n ℝ} {τ : ℝ}
    (hseq : IsDoublingSequence E F G P)
    (hE₀ : E 0 = (1 - G 0 * X) * W) (hP₀ : X - P 0 = F 0 * X * W)
    (hF₀ : F 0 = (1 - P 0 * Y) * V) (hG₀ : Y - G 0 = E 0 * Y * V)
    (hW : spectralRadius ℂ (W.map Complex.ofReal) ≤ ENNReal.ofReal τ)
    (hV : spectralRadius ℂ (V.map Complex.ofReal) ≤ ENNReal.ofReal τ)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    Tendsto P atTop (nhds X) ∧ Tendsto G atTop (nhds Y) ∧
      Tendsto E atTop (nhds 0) ∧ Tendsto F atTop (nhds 0) ∧
      ∀ p : Seminorm ℝ (Matrix n n ℝ),
        Filter.limsup (fun l : ℕ ↦ p (P l - X) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ ^ 2 ∧
        Filter.limsup (fun l : ℕ ↦ p (G l - Y) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ ^ 2 ∧
        Filter.limsup (fun l : ℕ ↦ p (E l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ ∧
        Filter.limsup (fun l : ℕ ↦ p (F l) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ := by
  let ι : ℝ →+* ℂ := Complex.ofRealHom
  have hι : (⇑ι : ℝ → ℂ) = Complex.ofReal := rfl
  let φ : Matrix n n ℝ →+* Matrix n n ℂ := RingHom.mapMatrix ι
  have hE₀' : (E 0).map ι = (1 - (G 0).map ι * X.map ι) * W.map ι := by
    have h := congrArg φ hE₀
    simp only [φ, RingHom.mapMatrix_apply, map_sub, map_one, map_mul] at h
    exact h
  have hP₀' : X.map ι - (P 0).map ι = (F 0).map ι * X.map ι * W.map ι := by
    have h := congrArg φ hP₀
    simp only [φ, RingHom.mapMatrix_apply, map_sub, map_mul] at h
    exact h
  have hF₀' : (F 0).map ι = (1 - (P 0).map ι * Y.map ι) * V.map ι := by
    have h := congrArg φ hF₀
    simp only [φ, RingHom.mapMatrix_apply, map_sub, map_one, map_mul] at h
    exact h
  have hG₀' : Y.map ι - (G 0).map ι = (E 0).map ι * Y.map ι * V.map ι := by
    have h := congrArg φ hG₀
    simp only [φ, RingHom.mapMatrix_apply, map_sub, map_mul] at h
    exact h
  have hW' : spectralRadius ℂ (W.map ι) ≤ ENNReal.ofReal τ := by rwa [hι]
  have hV' : spectralRadius ℂ (V.map ι) ≤ ENNReal.ofReal τ := by rwa [hι]
  obtain ⟨hP_c, hG_c, hE_c, hF_c, hsem_c⟩ :=
    doubling_tendsto_and_limsup_pow_le_complex (hseq.map ι) hE₀' hP₀' hF₀' hG₀' hW' hV' hτ₀ hτ₁
  have h_tendsto_of_map : ∀ (A : ℕ → Matrix n n ℝ) (L : Matrix n n ℝ),
      Tendsto (fun l ↦ (A l).map ι) atTop (nhds (L.map ι)) → Tendsto A atTop (nhds L) := by
    intro A L hAL
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have hij := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hAL i) j
    exact (Complex.reCLM.continuous.tendsto (L.map ι i j)).comp hij
  let : NormedAddCommGroup (Matrix n n ℝ) := Matrix.linftyOpNormedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedSpace
  let : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  let q₀ : Seminorm ℂ (Matrix n n ℂ) := normSeminorm ℂ (Matrix n n ℂ)
  obtain ⟨hqP, hqG, hqE, hqF⟩ := hsem_c q₀
  have hP_r := h_tendsto_of_map P X hP_c
  have hG_r := h_tendsto_of_map G Y hG_c
  have hE_r := h_tendsto_of_map E 0 (by simpa [φ] using hE_c)
  have hF_r := h_tendsto_of_map F 0 (by simpa [φ] using hF_c)
  refine ⟨hP_r, hG_r, hE_r, hF_r, fun p ↦ ?_⟩
  obtain ⟨Cp, hCp₀, hCp⟩ := seminorm_le_const_mul_norm p
  have hbound : ∀ M : Matrix n n ℝ, p M ≤ Cp * q₀ (M.map ι) := by
    intro M
    calc
      p M ≤ Cp * ‖M‖ := hCp M
      _ = Cp * ‖M.map Complex.ofReal‖ := by rw [linftyOpNorm_map_ofReal M]
      _ = Cp * q₀ (M.map ι) := rfl
  have hsubP : ∀ l : ℕ, (P l - X).map ι = (P l).map ι - X.map ι := fun l ↦ map_sub φ (P l) X
  have hsubG : ∀ l : ℕ, (G l - Y).map ι = (G l).map ι - Y.map ι := fun l ↦ map_sub φ (G l) Y
  have hqP_lim : Tendsto (fun l : ℕ ↦ q₀ ((P l).map ι - X.map ι)) atTop (nhds 0) := by
    have h1 := linftyOpNorm_tendsto_zero_of_tendsto_zero (tendsto_sub_nhds_zero_iff.2 hP_r)
    refine h1.congr fun l ↦ ?_
    calc
      ‖P l - X‖ = ‖(P l - X).map Complex.ofReal‖ := linftyOpNorm_map_ofReal (P l - X)
      _ = q₀ ((P l).map ι - X.map ι) := by rw [← hsubP l]; rfl
  have hqG_lim : Tendsto (fun l : ℕ ↦ q₀ ((G l).map ι - Y.map ι)) atTop (nhds 0) := by
    have h1 := linftyOpNorm_tendsto_zero_of_tendsto_zero (tendsto_sub_nhds_zero_iff.2 hG_r)
    refine h1.congr fun l ↦ ?_
    calc
      ‖G l - Y‖ = ‖(G l - Y).map Complex.ofReal‖ := linftyOpNorm_map_ofReal (G l - Y)
      _ = q₀ ((G l).map ι - Y.map ι) := by rw [← hsubG l]; rfl
  have hqE_lim : Tendsto (fun l : ℕ ↦ q₀ ((E l).map ι)) atTop (nhds 0) := by
    have h1 := linftyOpNorm_tendsto_zero_of_tendsto_zero hE_r
    refine h1.congr fun l ↦ ?_
    calc
      ‖E l‖ = ‖(E l).map Complex.ofReal‖ := linftyOpNorm_map_ofReal (E l)
      _ = q₀ ((E l).map ι) := rfl
  have hqF_lim : Tendsto (fun l : ℕ ↦ q₀ ((F l).map ι)) atTop (nhds 0) := by
    have h1 := linftyOpNorm_tendsto_zero_of_tendsto_zero hF_r
    refine h1.congr fun l ↦ ?_
    calc
      ‖F l‖ = ‖(F l).map Complex.ofReal‖ := linftyOpNorm_map_ofReal (F l)
      _ = q₀ ((F l).map ι) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact limsup_rpow_two_pow_transfer (fun l ↦ apply_nonneg p _)
      (fun l ↦ apply_nonneg q₀ _) hCp₀ (sq_nonneg τ)
      (fun l ↦ (hbound (P l - X)).trans_eq (by rw [hsubP])) hqP_lim hqP
  · exact limsup_rpow_two_pow_transfer (fun l ↦ apply_nonneg p _)
      (fun l ↦ apply_nonneg q₀ _) hCp₀ (sq_nonneg τ)
      (fun l ↦ (hbound (G l - Y)).trans_eq (by rw [hsubG])) hqG_lim hqG
  · exact limsup_rpow_two_pow_transfer (fun l ↦ apply_nonneg p _)
      (fun l ↦ apply_nonneg q₀ _) hCp₀ hτ₀ (fun l ↦ hbound (E l)) hqE_lim hqE
  · exact limsup_rpow_two_pow_transfer (fun l ↦ apply_nonneg p _)
      (fun l ↦ apply_nonneg q₀ _) hCp₀ hτ₀ (fun l ↦ hbound (F l)) hqF_lim hqF

/-- Helper: one-sided convergence over `ℂ` given an explicit uniform `linftyOpNorm` bound on `F`. -/
private theorem doubling_tendsto_left_of_norm_le_complex {n : Type*} [Fintype n] [DecidableEq n]
    {E F G P : ℕ → Matrix n n ℂ} {X W : Matrix n n ℂ} {CF τ : ℝ}
    (hseq : IsDoublingSequence E F G P)
    (hE₀ : E 0 = (1 - G 0 * X) * W) (hP₀ : X - P 0 = F 0 * X * W)
    (hCF₀ : 0 ≤ CF)
    (hCF : ∀ l : ℕ, @norm _ Matrix.linftyOpNormedAddCommGroup.toNorm (F l) ≤ CF)
    (hW : spectralRadius ℂ W ≤ ENNReal.ofReal τ)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    Tendsto P atTop (nhds X) ∧
      ∀ p : Seminorm ℂ (Matrix n n ℂ),
        Filter.limsup (fun l : ℕ ↦ p (P l - X) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ := by
  let : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨hW_norm_lim, hW_ev⟩ := gelfand_two_pow_bounds hW hτ₀ hτ₁
  have hPX_dom : ∀ l : ℕ, ‖P l - X‖ ≤ (CF * ‖X‖) * ‖W ^ (2 ^ l)‖ := by
    intro l
    calc
      ‖P l - X‖ = ‖X - P l‖ := norm_sub_rev _ _
      _ = ‖F l * X * W ^ (2 ^ l)‖ := by rw [(doubling_left_invariants hseq hE₀ hP₀ l).2]
      _ ≤ ‖F l * X‖ * ‖W ^ (2 ^ l)‖ := norm_mul_le _ _
      _ ≤ ‖F l‖ * ‖X‖ * ‖W ^ (2 ^ l)‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (CF * ‖X‖) * ‖W ^ (2 ^ l)‖ := by gcongr; exact hCF l
  have hP_norm_lim : Tendsto (fun l : ℕ ↦ ‖P l - X‖) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hPX_dom (by simpa using tendsto_const_nhds.mul hW_norm_lim)
  refine ⟨tendsto_of_linftyOpNorm_sub_tendsto_zero hP_norm_lim, fun p ↦ ?_⟩
  obtain ⟨Cp, hCp₀, hCp⟩ := seminorm_le_const_mul_norm p
  have hdom' : ∀ᶠ l in atTop, p (P l - X) ≤ (Cp * (CF * ‖X‖)) * ‖W ^ (2 ^ l)‖ :=
    Filter.Eventually.of_forall fun l ↦
      (hCp _).trans ((mul_le_mul_of_nonneg_left (hPX_dom l) hCp₀).trans_eq (by ring))
  exact limsup_rpow_two_pow_le_of_mul_one
    (fun l ↦ apply_nonneg p _) (fun _ ↦ norm_nonneg _) (by positivity) hτ₀ hdom' hW_ev

/-- **One-sided doubling convergence over `ℂ` under boundedness of `(F l)`**:
if `IsDoublingSequence E F G P`, the left invariants `E 0 = (1 - G 0 * X) * W` and
`X - P 0 = F 0 * X * W` hold, `spectralRadius ℂ W ≤ ENNReal.ofReal τ` (`0 ≤ τ < 1`), and `(F l)`
is bounded, then `P l → X` and `limsup p(P l - X)^(1/2^l) ≤ τ` for every complex seminorm `p`. -/
theorem doubling_tendsto_left_of_bdd_complex {n : Type*} [Fintype n] [DecidableEq n]
    {E F G P : ℕ → Matrix n n ℂ} {X W : Matrix n n ℂ} {τ : ℝ}
    (hseq : IsDoublingSequence E F G P)
    (hE₀ : E 0 = (1 - G 0 * X) * W) (hP₀ : X - P 0 = F 0 * X * W)
    (hF_bdd : Bornology.IsBounded (Set.range fun l (i j : n) ↦ F l i j))
    (hW : spectralRadius ℂ W ≤ ENNReal.ofReal τ)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    Tendsto P atTop (nhds X) ∧
      ∀ p : Seminorm ℂ (Matrix n n ℂ),
        Filter.limsup (fun l : ℕ ↦ p (P l - X) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ := by
  obtain ⟨CF, hCF₀, hCF⟩ := exists_linftyOpNorm_le_of_isBounded hF_bdd
  exact doubling_tendsto_left_of_norm_le_complex hseq hE₀ hP₀ hCF₀ hCF hW hτ₀ hτ₁

/-- **One-sided doubling convergence over `ℝ` under boundedness of `(F l)`**:
if `IsDoublingSequence E F G P`, the left invariants `E 0 = (1 - G 0 * X) * W` and
`X - P 0 = F 0 * X * W` hold, `spectralRadius ℂ (W.map Complex.ofReal) ≤ ENNReal.ofReal τ`
(`0 ≤ τ < 1`), and `(F l)` is bounded, then `P l → X` and `limsup p(P l - X)^(1/2^l) ≤ τ`
for every real seminorm `p`. -/
theorem doubling_tendsto_left_of_bdd_real {n : Type*} [Fintype n] [DecidableEq n]
    {E F G P : ℕ → Matrix n n ℝ} {X W : Matrix n n ℝ} {τ : ℝ}
    (hseq : IsDoublingSequence E F G P)
    (hE₀ : E 0 = (1 - G 0 * X) * W) (hP₀ : X - P 0 = F 0 * X * W)
    (hF_bdd : Bornology.IsBounded (Set.range fun l (i j : n) ↦ F l i j))
    (hW : spectralRadius ℂ (W.map Complex.ofReal) ≤ ENNReal.ofReal τ)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) :
    Tendsto P atTop (nhds X) ∧
      ∀ p : Seminorm ℝ (Matrix n n ℝ),
        Filter.limsup (fun l : ℕ ↦ p (P l - X) ^ ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ τ := by
  let ι : ℝ →+* ℂ := Complex.ofRealHom
  have hι : (⇑ι : ℝ → ℂ) = Complex.ofReal := rfl
  let φ : Matrix n n ℝ →+* Matrix n n ℂ := RingHom.mapMatrix ι
  have hE₀' : (E 0).map ι = (1 - (G 0).map ι * X.map ι) * W.map ι := by
    have h := congrArg φ hE₀
    simp only [φ, RingHom.mapMatrix_apply, map_sub, map_one, map_mul] at h
    exact h
  have hP₀' : X.map ι - (P 0).map ι = (F 0).map ι * X.map ι * W.map ι := by
    have h := congrArg φ hP₀
    simp only [φ, RingHom.mapMatrix_apply, map_sub, map_mul] at h
    exact h
  have hW' : spectralRadius ℂ (W.map ι) ≤ ENNReal.ofReal τ := by rwa [hι]
  obtain ⟨CF, hCF₀, hCF⟩ := exists_linftyOpNorm_le_of_isBounded hF_bdd
  have hCF' : ∀ l : ℕ, @norm _ Matrix.linftyOpNormedAddCommGroup.toNorm ((F l).map ι) ≤ CF :=
    fun l ↦ (linftyOpNorm_map_ofReal (F l)).symm.trans_le (hCF l)
  obtain ⟨hP_c, hsem_c⟩ :=
    doubling_tendsto_left_of_norm_le_complex (hseq.map ι) hE₀' hP₀' hCF₀ hCF' hW' hτ₀ hτ₁
  have hP_r : Tendsto P atTop (nhds X) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have hij := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP_c i) j
    exact (Complex.reCLM.continuous.tendsto (X.map ι i j)).comp hij
  let : NormedAddCommGroup (Matrix n n ℝ) := Matrix.linftyOpNormedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedSpace
  let : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  let q₀ : Seminorm ℂ (Matrix n n ℂ) := normSeminorm ℂ (Matrix n n ℂ)
  refine ⟨hP_r, fun p ↦ ?_⟩
  obtain ⟨Cp, hCp₀, hCp⟩ := seminorm_le_const_mul_norm p
  have hsubP : ∀ l : ℕ, (P l - X).map ι = (P l).map ι - X.map ι := fun l ↦ map_sub φ (P l) X
  have hqP_lim : Tendsto (fun l : ℕ ↦ q₀ ((P l).map ι - X.map ι)) atTop (nhds 0) := by
    have h1 := linftyOpNorm_tendsto_zero_of_tendsto_zero (tendsto_sub_nhds_zero_iff.2 hP_r)
    refine h1.congr fun l ↦ ?_
    calc
      ‖P l - X‖ = ‖(P l - X).map Complex.ofReal‖ := linftyOpNorm_map_ofReal (P l - X)
      _ = q₀ ((P l).map ι - X.map ι) := by rw [← hsubP l]; rfl
  refine limsup_rpow_two_pow_transfer (fun l ↦ apply_nonneg p _)
    (fun l ↦ apply_nonneg q₀ _) hCp₀ hτ₀ (fun l ↦ ?_) hqP_lim (hsem_c q₀)
  calc
    p (P l - X) ≤ Cp * ‖P l - X‖ := hCp _
    _ = Cp * ‖(P l - X).map Complex.ofReal‖ := by rw [linftyOpNorm_map_ofReal]
    _ = Cp * q₀ ((P l).map ι - X.map ι) := by rw [← hsubP l]; rfl

end Convergence

/-! ### Concrete `Fin 2` non-trivial closed-form doubling witness -/

section Witness

private noncomputable def witnessRate (q : ℝ) (l : ℕ) : ℝ := q ^ (2 ^ l)

private noncomputable def witnessScalarE (q : ℝ) (l : ℕ) : ℝ :=
  3 * witnessRate q l / (4 - (witnessRate q l) ^ 2)

private noncomputable def witnessScalarP (q : ℝ) (l : ℕ) : ℝ :=
  2 * (1 - (witnessRate q l) ^ 2) / (4 - (witnessRate q l) ^ 2)

private theorem witnessRate_succ (q : ℝ) (l : ℕ) :
    witnessRate q (l + 1) = (witnessRate q l) ^ 2 := by
  dsimp only [witnessRate]
  rw [pow_succ, mul_two, pow_add, sq]

private theorem witnessScalar_step {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (l : ℕ) :
    let e₀ := witnessScalarE q l
    let p₀ := witnessScalarP q l
    let e₁ := witnessScalarE q (l + 1)
    let p₁ := witnessScalarP q (l + 1)
    1 - p₀ ^ 2 ≠ 0 ∧
      e₁ = e₀ * (1 - p₀ ^ 2)⁻¹ * e₀ ∧
      p₁ = p₀ + e₀ * (1 - p₀ ^ 2)⁻¹ * p₀ * e₀ := by
  dsimp only
  set r : ℝ := witnessRate q l
  have hr₀ : 0 ≤ r := pow_nonneg hq₀ _
  have hr₁ : r < 1 := pow_lt_one₀ hq₀ hq₁ (pow_ne_zero l two_ne_zero)
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hd : 4 - r ^ 2 ≠ 0 := by linarith
  have hd2 : 4 - r ^ 4 ≠ 0 := by nlinarith
  have h1p : 1 - (2 * (1 - r ^ 2) / (4 - r ^ 2)) ^ 2 =
      3 * (4 - r ^ 4) / (4 - r ^ 2) ^ 2 := by
    field_simp
    ring
  have h1p_ne : 1 - (witnessScalarP q l) ^ 2 ≠ 0 := by
    dsimp [witnessScalarP]
    rw [h1p]
    positivity
  refine ⟨h1p_ne, ?_, ?_⟩
  · dsimp [witnessScalarE, witnessScalarP]
    rw [witnessRate_succ]
    change 3 * r ^ 2 / (4 - (r ^ 2) ^ 2) =
      (3 * r / (4 - r ^ 2)) * (1 - (2 * (1 - r ^ 2) / (4 - r ^ 2)) ^ 2)⁻¹ * (3 * r / (4 - r ^ 2))
    rw [h1p]
    field_simp
  · dsimp [witnessScalarE, witnessScalarP]
    rw [witnessRate_succ]
    change 2 * (1 - (r ^ 2) ^ 2) / (4 - (r ^ 2) ^ 2) =
      2 * (1 - r ^ 2) / (4 - r ^ 2) +
        (3 * r / (4 - r ^ 2)) * (1 - (2 * (1 - r ^ 2) / (4 - r ^ 2)) ^ 2)⁻¹ *
          (2 * (1 - r ^ 2) / (4 - r ^ 2)) * (3 * r / (4 - r ^ 2))
    rw [h1p]
    field_simp
    ring

/-- Explicit `2 × 2` real matrix sequence `E l` for a non-constant standard-form doubling
iteration with contraction rate `τ = 1/2`. -/
@[expose] noncomputable def doublingWitness₂E (l : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal
    ![3 * ((1 / 2 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
      3 * ((1 / 4 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)]

/-- Definitional formula for `Matrix.doublingWitness₂E`. -/
theorem doublingWitness₂E_def :
    doublingWitness₂E = fun l : ℕ ↦
      Matrix.diagonal
        ![3 * ((1 / 2 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
          3 * ((1 / 4 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)] :=
  rfl

/-- Applied formula for `Matrix.doublingWitness₂E`. -/
@[simp, grind =]
theorem doublingWitness₂E_apply (l : ℕ) :
    doublingWitness₂E l =
      Matrix.diagonal
        ![3 * ((1 / 2 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
          3 * ((1 / 4 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)] :=
  rfl

/-- Explicit `2 × 2` real matrix sequence `F l` for the doubling witness. -/
@[expose] noncomputable def doublingWitness₂F (l : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal
    ![3 * ((1 / 2 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
      3 * ((1 / 4 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)]

/-- Definitional formula for `Matrix.doublingWitness₂F`. -/
theorem doublingWitness₂F_def :
    doublingWitness₂F = fun l : ℕ ↦
      Matrix.diagonal
        ![3 * ((1 / 2 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
          3 * ((1 / 4 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)] :=
  rfl

/-- Applied formula for `Matrix.doublingWitness₂F`. -/
@[simp, grind =]
theorem doublingWitness₂F_apply (l : ℕ) :
    doublingWitness₂F l =
      Matrix.diagonal
        ![3 * ((1 / 2 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
          3 * ((1 / 4 : ℝ) ^ (2 ^ l)) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)] :=
  rfl

/-- Explicit `2 × 2` real matrix sequence `G l` for the doubling witness. -/
@[expose] noncomputable def doublingWitness₂G (l : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal
    ![2 * (1 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
      2 * (1 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)]

/-- Definitional formula for `Matrix.doublingWitness₂G`. -/
theorem doublingWitness₂G_def :
    doublingWitness₂G = fun l : ℕ ↦
      Matrix.diagonal
        ![2 * (1 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
          2 * (1 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)] :=
  rfl

/-- Applied formula for `Matrix.doublingWitness₂G`. -/
@[simp, grind =]
theorem doublingWitness₂G_apply (l : ℕ) :
    doublingWitness₂G l =
      Matrix.diagonal
        ![2 * (1 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
          2 * (1 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)] :=
  rfl

/-- Explicit `2 × 2` real matrix sequence `P l` for the doubling witness. -/
@[expose] noncomputable def doublingWitness₂P (l : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal
    ![2 * (1 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
      2 * (1 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)]

/-- Definitional formula for `Matrix.doublingWitness₂P`. -/
theorem doublingWitness₂P_def :
    doublingWitness₂P = fun l : ℕ ↦
      Matrix.diagonal
        ![2 * (1 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
          2 * (1 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)] :=
  rfl

/-- Applied formula for `Matrix.doublingWitness₂P`. -/
@[simp, grind =]
theorem doublingWitness₂P_apply (l : ℕ) :
    doublingWitness₂P l =
      Matrix.diagonal
        ![2 * (1 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 2 : ℝ) ^ (2 ^ l)) ^ 2),
          2 * (1 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2) / (4 - ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2)] :=
  rfl

/-- Limit matrix `X = diag(1/2, 1/2)` of `Matrix.doublingWitness₂P`. -/
@[expose] noncomputable def doublingWitness₂X : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 2, 1 / 2]

/-- Definitional formula for `Matrix.doublingWitness₂X`. -/
theorem doublingWitness₂X_def :
    doublingWitness₂X = Matrix.diagonal ![(1 : ℝ) / 2, 1 / 2] :=
  rfl

/-- Entrywise evaluation of `Matrix.doublingWitness₂X`. -/
@[simp, grind =]
theorem doublingWitness₂X_apply (i j : Fin 2) :
    doublingWitness₂X i j = Matrix.diagonal ![(1 : ℝ) / 2, 1 / 2] i j :=
  rfl

/-- Limit matrix `Y = diag(1/2, 1/2)` of `Matrix.doublingWitness₂G`. -/
@[expose] noncomputable def doublingWitness₂Y : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 2, 1 / 2]

/-- Definitional formula for `Matrix.doublingWitness₂Y`. -/
theorem doublingWitness₂Y_def :
    doublingWitness₂Y = Matrix.diagonal ![(1 : ℝ) / 2, 1 / 2] :=
  rfl

/-- Entrywise evaluation of `Matrix.doublingWitness₂Y`. -/
@[simp, grind =]
theorem doublingWitness₂Y_apply (i j : Fin 2) :
    doublingWitness₂Y i j = Matrix.diagonal ![(1 : ℝ) / 2, 1 / 2] i j :=
  rfl

/-- Left contraction matrix `W = diag(1/2, 1/4)` of the `2 × 2` doubling witness. -/
@[expose] noncomputable def doublingWitness₂W : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 2, 1 / 4]

/-- Definitional formula for `Matrix.doublingWitness₂W`. -/
theorem doublingWitness₂W_def :
    doublingWitness₂W = Matrix.diagonal ![(1 : ℝ) / 2, 1 / 4] :=
  rfl

/-- Entrywise evaluation of `Matrix.doublingWitness₂W`. -/
@[simp, grind =]
theorem doublingWitness₂W_apply (i j : Fin 2) :
    doublingWitness₂W i j = Matrix.diagonal ![(1 : ℝ) / 2, 1 / 4] i j :=
  rfl

/-- Right contraction matrix `V = diag(1/2, 1/4)` of the `2 × 2` doubling witness. -/
@[expose] noncomputable def doublingWitness₂V : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 2, 1 / 4]

/-- Definitional formula for `Matrix.doublingWitness₂V`. -/
theorem doublingWitness₂V_def :
    doublingWitness₂V = Matrix.diagonal ![(1 : ℝ) / 2, 1 / 4] :=
  rfl

/-- Entrywise evaluation of `Matrix.doublingWitness₂V`. -/
@[simp, grind =]
theorem doublingWitness₂V_apply (i j : Fin 2) :
    doublingWitness₂V i j = Matrix.diagonal ![(1 : ℝ) / 2, 1 / 4] i j :=
  rfl

private theorem diagonal_two_mul (a b c d : ℝ) :
    Matrix.diagonal ![a, b] * Matrix.diagonal ![c, d] = Matrix.diagonal ![a * c, b * d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem diagonal_two_add (a b c d : ℝ) :
    Matrix.diagonal ![a, b] + Matrix.diagonal ![c, d] = Matrix.diagonal ![a + c, b + d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem diagonal_two_sub (a b c d : ℝ) :
    Matrix.diagonal ![a, b] - Matrix.diagonal ![c, d] = Matrix.diagonal ![a - c, b - d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem one_eq_diagonal_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem diagonal_two_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := by
  let u : (Fin 2 → ℝ)ˣ :=
    { val := ![a, b]
      inv := ![a⁻¹, b⁻¹]
      val_inv := by ext i; fin_cases i <;> simp [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
      inv_val := by ext i; fin_cases i <;> simp [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb] }
  have hvec : (![a, b] : Fin 2 → ℝ)⁻¹ʳ = ![a⁻¹, b⁻¹] := Ring.inverse_unit u
  rw [Matrix.inv_diagonal, hvec]

private theorem doublingWitness₂E_eq_scalar (l : ℕ) :
    doublingWitness₂E l = Matrix.diagonal ![witnessScalarE (1 / 2) l, witnessScalarE (1 / 4) l] :=
  rfl

private theorem doublingWitness₂G_eq_scalar (l : ℕ) :
    doublingWitness₂G l = Matrix.diagonal ![witnessScalarP (1 / 2) l, witnessScalarP (1 / 4) l] :=
  rfl

/-- The `2 × 2` witness `(doublingWitness₂E, doublingWitness₂F, doublingWitness₂G,
doublingWitness₂P)` is a genuine standard-form doubling sequence over `ℝ`. -/
theorem isDoublingSequence_doublingWitness₂ :
    IsDoublingSequence doublingWitness₂E doublingWitness₂F doublingWitness₂G doublingWitness₂P := by
  rw [isDoublingSequence_iff_inv]
  intro l
  obtain ⟨h0_ne, h0_e, h0_p⟩ := witnessScalar_step (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1) l
  obtain ⟨h1_ne, h1_e, h1_p⟩ := witnessScalar_step (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 : ℝ) / 4 < 1) l
  have hFE : doublingWitness₂F l = doublingWitness₂E l := rfl
  have hPG : doublingWitness₂P l = doublingWitness₂G l := rfl
  have hcomm : doublingWitness₂P l * doublingWitness₂G l =
      doublingWitness₂G l * doublingWitness₂P l := by rw [hPG]
  have hdiag : 1 - doublingWitness₂G l * doublingWitness₂P l =
      Matrix.diagonal ![1 - (witnessScalarP (1 / 2) l) ^ 2,
        1 - (witnessScalarP (1 / 4) l) ^ 2] := by
    rw [hPG, doublingWitness₂G_eq_scalar, one_eq_diagonal_two, diagonal_two_mul, diagonal_two_sub]
    simp only [sq]
  have hunit : IsUnit (1 - doublingWitness₂G l * doublingWitness₂P l) := by
    rw [hdiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    exact h0_ne.isUnit.mul h1_ne.isUnit
  have hinv : (1 - doublingWitness₂G l * doublingWitness₂P l)⁻¹ =
      Matrix.diagonal ![(1 - (witnessScalarP (1 / 2) l) ^ 2)⁻¹,
        (1 - (witnessScalarP (1 / 4) l) ^ 2)⁻¹] := by
    rw [hdiag]
    exact diagonal_two_inv h0_ne h1_ne
  refine ⟨hunit, by rwa [hcomm], ?_, ?_, ?_, ?_⟩
  · rw [doublingWitness₂E_eq_scalar (l + 1), doublingWitness₂E_eq_scalar l, hinv,
      diagonal_two_mul, diagonal_two_mul, h0_e, h1_e]
  · change doublingWitness₂G (l + 1) = doublingWitness₂P l +
      doublingWitness₂F l * (1 - doublingWitness₂P l * doublingWitness₂G l)⁻¹ *
        doublingWitness₂P l * doublingWitness₂E l
    rw [hFE, hcomm, hinv, hPG, doublingWitness₂G_eq_scalar (l + 1), doublingWitness₂G_eq_scalar l,
      doublingWitness₂E_eq_scalar l, diagonal_two_mul, diagonal_two_mul, diagonal_two_mul,
      diagonal_two_add, h0_p, h1_p]
  · change doublingWitness₂E (l + 1) =
      doublingWitness₂F l * (1 - doublingWitness₂P l * doublingWitness₂G l)⁻¹ *
        doublingWitness₂F l
    rw [hFE, hcomm, hinv, doublingWitness₂E_eq_scalar (l + 1), doublingWitness₂E_eq_scalar l,
      diagonal_two_mul, diagonal_two_mul, h0_e, h1_e]
  · rw [hFE, hinv, doublingWitness₂G_eq_scalar (l + 1), doublingWitness₂G_eq_scalar l,
      doublingWitness₂E_eq_scalar l, diagonal_two_mul, diagonal_two_mul, diagonal_two_mul,
      diagonal_two_add, h0_p, h1_p]

/-- Exact initial left invariants at `l = 0` for the `2 × 2` doubling witness. -/
theorem doublingWitness₂_left_invariants_zero :
    doublingWitness₂E 0 =
        (1 - doublingWitness₂G 0 * doublingWitness₂X) * doublingWitness₂W ∧
      doublingWitness₂X - doublingWitness₂P 0 =
        doublingWitness₂F 0 * doublingWitness₂X * doublingWitness₂W := by
  have hE0 : doublingWitness₂E 0 = Matrix.diagonal ![2 / 5, 4 / 21] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hF0 : doublingWitness₂F 0 = Matrix.diagonal ![2 / 5, 4 / 21] := hE0
  have hG0 : doublingWitness₂G 0 = Matrix.diagonal ![2 / 5, 10 / 21] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hP0 : doublingWitness₂P 0 = Matrix.diagonal ![2 / 5, 10 / 21] := hG0
  rw [hE0, hF0, hG0, hP0, doublingWitness₂X_def, doublingWitness₂W_def, one_eq_diagonal_two,
    diagonal_two_mul, diagonal_two_sub, diagonal_two_mul, diagonal_two_sub, diagonal_two_mul,
    diagonal_two_mul]
  refine ⟨congrArg Matrix.diagonal ?_, congrArg Matrix.diagonal ?_⟩ <;>
  · ext i; fin_cases i <;> simp <;> norm_num

/-- Exact initial right invariants at `l = 0` for the `2 × 2` doubling witness. -/
theorem doublingWitness₂_right_invariants_zero :
    doublingWitness₂F 0 =
        (1 - doublingWitness₂P 0 * doublingWitness₂Y) * doublingWitness₂V ∧
      doublingWitness₂Y - doublingWitness₂G 0 =
        doublingWitness₂E 0 * doublingWitness₂Y * doublingWitness₂V :=
  doublingWitness₂_left_invariants_zero

/-- The complexified contraction matrix `doublingWitness₂W.map Complex.ofReal` has spectral
radius at most `1 / 2`. -/
theorem spectralRadius_doublingWitness₂W_le :
    spectralRadius ℂ (doublingWitness₂W.map Complex.ofReal) ≤ ENNReal.ofReal (1 / 2) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  refine (spectralRadius_le_nnNorm _).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  change ‖doublingWitness₂W.map Complex.ofReal‖ ≤ 1 / 2
  rw [linfty_opNorm_def]
  have hnn : (Finset.univ.sup fun i : Fin 2 ↦
      ∑ j : Fin 2, ‖doublingWitness₂W.map Complex.ofReal i j‖₊) ≤ (1 / 2 : NNReal) :=
    Finset.sup_le fun i _ ↦ by
      fin_cases i
      · simp
      · simp; norm_num
  exact_mod_cast hnn

/-- The complexified contraction matrix `doublingWitness₂V.map Complex.ofReal` has spectral
radius at most `1 / 2`. -/
theorem spectralRadius_doublingWitness₂V_le :
    spectralRadius ℂ (doublingWitness₂V.map Complex.ofReal) ≤ ENNReal.ofReal (1 / 2) :=
  spectralRadius_doublingWitness₂W_le

/-- Concrete R-quadratic convergence (`τ = 1/2`, `τ^2 = 1/4`) of the `2 × 2` witness under
every real seminorm on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem doublingWitness₂_tendsto_and_limsup :
    Tendsto doublingWitness₂P atTop (nhds doublingWitness₂X) ∧
      Tendsto doublingWitness₂G atTop (nhds doublingWitness₂Y) ∧
      Tendsto doublingWitness₂E atTop (nhds 0) ∧
      Tendsto doublingWitness₂F atTop (nhds 0) ∧
      ∀ p : Seminorm ℝ (Matrix (Fin 2) (Fin 2) ℝ),
        Filter.limsup (fun l : ℕ ↦ p (doublingWitness₂P l - doublingWitness₂X) ^
          ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ (1 / 2 : ℝ) ^ 2 ∧
        Filter.limsup (fun l : ℕ ↦ p (doublingWitness₂G l - doublingWitness₂Y) ^
          ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ (1 / 2 : ℝ) ^ 2 ∧
        Filter.limsup (fun l : ℕ ↦ p (doublingWitness₂E l) ^
          ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ (1 / 2 : ℝ) ∧
        Filter.limsup (fun l : ℕ ↦ p (doublingWitness₂F l) ^
          ((1 : ℝ) / (2 : ℝ) ^ l)) atTop ≤ (1 / 2 : ℝ) :=
  doubling_tendsto_and_limsup_pow_le_real isDoublingSequence_doublingWitness₂
    doublingWitness₂_left_invariants_zero.1 doublingWitness₂_left_invariants_zero.2
    doublingWitness₂_right_invariants_zero.1 doublingWitness₂_right_invariants_zero.2
    spectralRadius_doublingWitness₂W_le spectralRadius_doublingWitness₂V_le
    (by norm_num) (by norm_num)

end Witness

end Matrix
