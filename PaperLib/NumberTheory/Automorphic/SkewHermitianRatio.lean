module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Unitary Satake Euler Factors, Block Hermitian Extensions, and Seesaw Period Algebra

This module develops local unramified unitary Euler factors, block-matrix skew-Hermitian
extensions, and global algebraic Euler-period identities associated with equal-rank unitary groups
`U(W) × U(W)` and codimension-one embeddings `U(W) ↪ U(V)` for `V = W ⊕ E e₀`:

1. **Unramified Local Unitary Satake Euler Factors and Tempered Positivity**:
   Over `UnramifiedSatake n` (`1 < q_v`, `η_v ∈ {1, -1}`, rank-`n` Satake tuples `α, β`, and
   character uniformizer value `μ_v`), we define:
   - the Gross unitary motive polynomial `unitaryPoly` (`Δ_{U_{n+1}, v}(s)⁻¹`),
   - the degree-`2n²` Rankin–Selberg base-change polynomial `rankinSelbergPoly` in `X = q_v^{-s}`
     (splitting into contragredient pairs `(αᵢ βⱼ μᵥ⁻¹, αᵢ⁻¹ βⱼ⁻¹ μᵥ)` at split places `η = 1`
     and quadratic-field parameter `X² = q_v^{-2s}` at inert places `η = -1`),
   - the degree-`n²` adjoint / twisted-Asai polynomial `adjointPoly` (split adjoint `αᵢ αⱼ⁻¹`
     at `η = 1` and Galois-twisted Asai `As^{(-1)^n}` at `η = -1`),
   and prove strict real positivity and nonvanishing of all inverse polynomials, Euler factors,
   and denominators on tempered admissible tuples.
2. **Geometric-Series Expansion and Infinite-to-Finite Product Reduction**:
   We establish convergent geometric mode series for every split and inert factor of
   `rankinSelbergFactor P`, verify strict positivity of `unramifiedEulerRatio P`, and prove
   `HasProd` and `tprod` reduction to finite sets for normalized local period families equal to `1`
   outside a finite set `S`.
3. **Block-Matrix Hermitian Extensions, Unitary Embeddings, and Seesaw Period Algebra**:
   From skew-Hermitian `J` and trace-zero `τ`, we construct `hermitianExt τ c₀ J` on `Fin (n + 1)`
   with determinant `c₀ * τ ^ n * J.det` and `unitaryEmbed` proving `U(J) = Stab_{U(H)}(e₀)`,
   prove linear seesaw reciprocity `besselPeriod = fjPeriod` on `UnitarySeesaw`, and derive
   characteristic-zero global period ratio cancellation, nonvanishing equivalence, and `S ⊆ S'`
   inflation invariance.
4. **Concrete Ground Realizations and Sharpness Counterexamples**:
   Closed non-scalar ground realizations in ranks `2` and `3`, paired with four sharpness theorems
   (`q = 1`, omitted `Δ_{U_{n+1}, v}`, `ε(1/2) = -1`, and non-tempered poles).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge Univ. Press, 1997.
* D. Ginzburg, S. Rallis, and D. Soudry, *The Descent Map from Automorphic Representations of
  GL(n) to Classical Groups*, World Scientific, 2011.
* W. Zhang, *Fourier transform and the global Gan–Gross–Prasad conjecture for unitary groups*,
  Ann. of Math. (2) **180** (2014), 971–1049.
* R. Beuzart-Plessis, *Endoscopie et conjecture locale raffinée de Gan–Gross–Prasad pour les
  groupes unitaires*, Compos. Math. **151** (2015), 1309–1371.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SkewHermitianRatio

open scoped Matrix BigOperators

/-! ### Part 1: Unramified Local Unitary Satake Parameters and Polynomial Euler Factors -/

/-- Unramified local Satake parameters at a finite place of residue cardinality `residueCard`,
carrying quadratic character sign `quadSign`, rank-`n` Satake tuples `satakeLeft` and
`satakeRight`, and conjugate-symplectic uniformizer value `conjSympVal`. -/
structure UnramifiedSatake (n : ℕ) where
  /-- Residual cardinality `q_v` of the non-archimedean local place `v`. -/
  residueCard : ℝ
  /-- Quadratic extension character sign `η_{E/F, v} ∈ {1, -1}` at `v`. -/
  quadSign : ℝ
  /-- Primary rank-`n` unramified Satake parameter tuple `α` of `π_{1,v}` (or `BC(π_{1,v})`). -/
  satakeLeft : Fin n → ℂ
  /-- Secondary rank-`n` unramified Satake parameter tuple `β` of `π_{2,v}` (or `BC(π_{2,v})`). -/
  satakeRight : Fin n → ℂ
  /-- Uniformizer value `μ_v` of the conjugate-symplectic character. -/
  conjSympVal : ℂ

/-- Conjugate-self-duality condition `α (Fin.rev i) = (α i)⁻¹` on an `n`-tuple of Satake
parameters (characterizing unramified base change at inert places). -/
@[expose] def IsConjSelfDualTuple {n : ℕ} (α : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, α (Fin.rev i) = (α i)⁻¹

/-- Nonvanishing local Satake regime: `1 < q`, `η ∈ {1, -1}`, and nonzero Satake coordinates. -/
@[expose] def IsNonzeroSatake {n : ℕ} (P : UnramifiedSatake n) : Prop :=
  1 < P.residueCard ∧ (P.quadSign = 1 ∨ P.quadSign = -1) ∧
    (∀ i : Fin n, P.satakeLeft i ≠ 0 ∧ P.satakeRight i ≠ 0) ∧ P.conjSympVal ≠ 0

/-- Tempered admissible local Satake regime: `1 < q`, `η ∈ {1, -1}`, unit-circle norms `‖αᵢ‖ = 1`
and `‖βᵢ‖ = 1`, `‖μ_v‖ = 1`, and at inert places (`η = -1`) conjugate-self-duality of `α, β` and
`μ_v ∈ {1, -1}`. -/
@[expose] def IsTemperedSatake {n : ℕ} (P : UnramifiedSatake n) : Prop :=
  1 < P.residueCard ∧ (P.quadSign = 1 ∨ P.quadSign = -1) ∧
    (∀ i : Fin n, ‖P.satakeLeft i‖ = 1 ∧ ‖P.satakeRight i‖ = 1) ∧ ‖P.conjSympVal‖ = 1 ∧
    (P.quadSign = -1 →
      IsConjSelfDualTuple P.satakeLeft ∧ IsConjSelfDualTuple P.satakeRight ∧
        (P.conjSympVal = 1 ∨ P.conjSympVal = -1))

/-- Every tempered Satake parameter tuple has strictly nonzero coordinates and character value. -/
theorem isNonzeroSatake_of_tempered {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) : IsNonzeroSatake P :=
  ⟨hP.1, hP.2.1, fun i =>
    ⟨norm_ne_zero_iff.mp (by rw [(hP.2.2.1 i).1]; exact one_ne_zero),
     norm_ne_zero_iff.mp (by rw [(hP.2.2.1 i).2]; exact one_ne_zero)⟩,
   norm_ne_zero_iff.mp (by rw [hP.2.2.2.1]; exact one_ne_zero)⟩

/-- Split-place base-change lift `(αᵢ, αᵢ⁻¹)` on `Fin 2 × Fin n`. -/
@[expose] noncomputable def conjSelfDual {n : ℕ} (α : Fin n → ℂ) (u : Fin 2 × Fin n) : ℂ :=
  if u.1 = 0 then α u.2 else (α u.2)⁻¹

/-- Evaluation of `conjSelfDual` on the primary branch `(0, i)`. -/
@[scoped simp] theorem conjSelfDual_zero {n : ℕ} (α : Fin n → ℂ) (i : Fin n) :
    conjSelfDual α (0, i) = α i := by simp [conjSelfDual]

/-- Evaluation of `conjSelfDual` on the contragredient branch `(1, i)`. -/
@[scoped simp] theorem conjSelfDual_one {n : ℕ} (α : Fin n → ℂ) (i : Fin n) :
    conjSelfDual α (1, i) = (α i)⁻¹ := by simp [conjSelfDual]

/-- Contragredient involution `(conjSelfDual α (swap u))⁻¹ = conjSelfDual α u`. -/
theorem conjSelfDual_involution {n : ℕ} (α : Fin n → ℂ) (u : Fin 2 × Fin n) :
    (conjSelfDual α (Equiv.swap (0 : Fin 2) 1 u.1, u.2))⁻¹ = conjSelfDual α u := by
  rcases u with ⟨b, i⟩
  fin_cases b
  · have hswap : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
    simp [hswap]
  · have hswap : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
    simp [hswap]

/-- Exact reciprocal pairing `conjSelfDual α u * conjSelfDual α (swap u) = 1`. -/
theorem conjSelfDual_mul_swap {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, α i ≠ 0) (u : Fin 2 × Fin n) :
    conjSelfDual α u * conjSelfDual α (Equiv.swap (0 : Fin 2) 1 u.1, u.2) = 1 := by
  rcases u with ⟨b, i⟩
  fin_cases b
  · have hswap : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
    dsimp; rw [hswap, conjSelfDual_zero, conjSelfDual_one]; exact mul_inv_cancel₀ (hα i)
  · have hswap : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
    dsimp; rw [hswap, conjSelfDual_one, conjSelfDual_zero]; exact inv_mul_cancel₀ (hα i)

/-- Every coordinate of `conjSelfDual α` lies on the unit circle whenever every `α i` does. -/
theorem norm_conjSelfDual_eq_one {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ = 1) (u : Fin 2 × Fin n) : ‖conjSelfDual α u‖ = 1 := by
  rcases u with ⟨b, i⟩; fin_cases b <;> simp [hα i]

/-- On the unit circle `‖z‖ = 1`, the inverse `z⁻¹` equals `star z`. -/
theorem inv_eq_star_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = star z := by
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [Complex.inv_def, hns, inv_one]; simp [RCLike.star_def]

/-- On unit-circle parameters `‖α i‖ = 1`, swapping branches in `conjSelfDual` conjugates. -/
theorem conjSelfDual_swap_eq_star {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ = 1) (u : Fin 2 × Fin n) :
    conjSelfDual α (Equiv.swap (0 : Fin 2) 1 u.1, u.2) = star (conjSelfDual α u) := by
  rcases u with ⟨b, i⟩
  fin_cases b
  · have hswap : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
    dsimp; rw [hswap, conjSelfDual_one, conjSelfDual_zero, inv_eq_star_of_norm_eq_one (hα i)]; rfl
  · have hswap : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
    dsimp; rw [hswap, conjSelfDual_zero, conjSelfDual_one, inv_eq_star_of_norm_eq_one (hα i)]
    exact (star_star (α i)).symm

/-- Inverse Euler polynomial in `X = q_v^{-s}` for the Gross motive `Δ_{U_{n+1}, v}(s)`. -/
@[expose] noncomputable def unitaryPoly (n : ℕ) (η q : ℝ) : Polynomial ℂ :=
  ∏ k : Fin (n + 1),
    (1 - Polynomial.C (((η ^ (k.val + 1) * q⁻¹ ^ (k.val + 1) : ℝ) : ℂ)) * Polynomial.X)

/-- Inverse local unitary factor `Δ_{U_{n+1}, v}(s)⁻¹` evaluated at `X = q_v^{-s}`. -/
@[expose] noncomputable def unitaryInvAt (n : ℕ) (η q : ℝ) (X : ℂ) : ℂ :=
  Polynomial.eval X (unitaryPoly n η q)

/-- Explicit product formula for `unitaryInvAt n η q X`. -/
theorem unitaryInvAt_eq_prod (n : ℕ) (η q : ℝ) (X : ℂ) :
    unitaryInvAt n η q X =
      ∏ k : Fin (n + 1), (1 - ((η ^ (k.val + 1) * q⁻¹ ^ (k.val + 1) : ℝ) : ℂ) * X) := by
  unfold unitaryInvAt unitaryPoly; rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ => by simp

/-- Local unitary group factor `Δ_{U_{n+1}, v} = ∏_{j=1}^{n+1} (1 - η_v^j q_v^{-j})⁻¹`. -/
@[expose] noncomputable def unitaryFactor {n : ℕ} (P : UnramifiedSatake n) : ℂ :=
  (unitaryInvAt n P.quadSign P.residueCard 1)⁻¹

/-- Inverse Rankin–Selberg base-change polynomial in `X = q_v^{-s}` of degree `2n²`:
at split places (`η = 1`), `∏_{i, j} (1 - αᵢ βⱼ μ⁻¹ X)(1 - αᵢ⁻¹ βⱼ⁻¹ μ X)`;
at inert places (`η ≠ 1`), `∏_{i, j} (1 - αᵢ βⱼ μ⁻¹ X²)`. -/
@[expose] noncomputable def rankinSelbergPoly {n : ℕ}
    (α β : Fin n → ℂ) (μ : ℂ) (η : ℝ) : Polynomial ℂ :=
  if η = 1 then
    ∏ i : Fin n, ∏ j : Fin n,
      (1 - Polynomial.C (α i * β j * μ⁻¹) * Polynomial.X) *
      (1 - Polynomial.C ((α i)⁻¹ * (β j)⁻¹ * μ) * Polynomial.X)
  else
    ∏ i : Fin n, ∏ j : Fin n, (1 - Polynomial.C (α i * β j * μ⁻¹) * Polynomial.X ^ 2)

/-- Inverse local Rankin–Selberg base-change factor evaluated at `X = q_v^{-1/2}`. -/
@[expose] noncomputable def rankinSelbergInv {n : ℕ} (P : UnramifiedSatake n) : ℂ :=
  Polynomial.eval (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ)
    (rankinSelbergPoly P.satakeLeft P.satakeRight P.conjSympVal P.quadSign)

/-- Split-place (`η = 1`) product formula for `rankinSelbergInv P`. -/
theorem rankinSelbergInv_split_eq_prod {n : ℕ} {P : UnramifiedSatake n} (hη : P.quadSign = 1) :
    rankinSelbergInv P =
      ∏ i : Fin n, ∏ j : Fin n,
        (1 - P.satakeLeft i * P.satakeRight j * P.conjSympVal⁻¹ *
          (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ)) *
        (1 - (P.satakeLeft i)⁻¹ * (P.satakeRight j)⁻¹ * P.conjSympVal *
          (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ)) := by
  unfold rankinSelbergInv rankinSelbergPoly
  rw [ite_eq_left_of_eq_true _ _ (eq_true hη), Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun j _ => by simp [mul_assoc]

/-- Inert-place (`η ≠ 1`, `0 ≤ q_v`) product formula for `rankinSelbergInv P` in `q_v⁻¹`. -/
theorem rankinSelbergInv_inert_eq_prod {n : ℕ} {P : UnramifiedSatake n}
    (hη : P.quadSign ≠ 1) (hq : 0 ≤ P.residueCard) :
    rankinSelbergInv P =
      ∏ i : Fin n, ∏ j : Fin n,
        (1 - P.satakeLeft i * P.satakeRight j * P.conjSympVal⁻¹ *
          ((P.residueCard⁻¹ : ℝ) : ℂ)) := by
  have hsq : (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ) ^ 2 = ((P.residueCard⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hq]
  unfold rankinSelbergInv rankinSelbergPoly
  rw [ite_eq_right_of_eq_false _ _ (eq_false hη), Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hsq, mul_assoc]

/-- Local central Rankin–Selberg Euler factor `L_v(1/2, BC(π_{1,v}) × BC(π_{2,v}) × μ_v⁻¹)`. -/
@[expose] noncomputable def rankinSelbergFactor {n : ℕ} (P : UnramifiedSatake n) : ℂ :=
  (rankinSelbergInv P)⁻¹

/-- Inverse unitary adjoint / Asai Euler polynomial in `X = q_v^{-s}` of degree `n²`:
at split places (`η = 1`), `∏_{i, j} (1 - αᵢ αⱼ⁻¹ X)`;
at inert places (`η ≠ 1`), the Galois-twisted Asai polynomial `Q_As(X; (-1)^n, α)`:
`(∏ᵢ (1 - (-1)^n αᵢ X)) * ∏_{i < j} (1 - αᵢ αⱼ X²)`. -/
@[expose] noncomputable def adjointPoly {n : ℕ} (α : Fin n → ℂ) (η : ℝ) : Polynomial ℂ :=
  if η = 1 then
    ∏ i : Fin n, ∏ j : Fin n, (1 - Polynomial.C (α i * (α j)⁻¹) * Polynomial.X)
  else
    (∏ i : Fin n, (1 - Polynomial.C ((((-1 : ℤ) ^ n : ℤ) : ℂ) * α i) * Polynomial.X)) *
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (1 - Polynomial.C (α p.1 * α p.2) * Polynomial.X ^ 2)

/-- Inverse local unitary adjoint factor at `s = 1` (`X = q_v⁻¹`). -/
@[expose] noncomputable def adjointInv {n : ℕ} (α : Fin n → ℂ) (η q : ℝ) : ℂ :=
  Polynomial.eval ((q⁻¹ : ℝ) : ℂ) (adjointPoly α η)

/-- Split-place (`η = 1`) explicit product formula for `adjointInv α 1 q`. -/
theorem adjointInv_split_eq_prod {n : ℕ} (α : Fin n → ℂ) (q : ℝ) :
    adjointInv α 1 q =
      ∏ i : Fin n, ∏ j : Fin n, (1 - α i * (α j)⁻¹ * ((q⁻¹ : ℝ) : ℂ)) := by
  unfold adjointInv adjointPoly
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun j _ => by simp [mul_assoc]

/-- Inert-place (`η ≠ 1`) explicit twisted Asai product formula for `adjointInv α η q`. -/
theorem adjointInv_inert_eq_prod {n : ℕ} (α : Fin n → ℂ) {η : ℝ} (hη : η ≠ 1) (q : ℝ) :
    adjointInv α η q =
      (∏ i : Fin n, (1 - ((((-1 : ℤ) ^ n : ℤ) : ℂ) * α i) * ((q⁻¹ : ℝ) : ℂ))) *
        ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          (1 - α p.1 * α p.2 * ((q⁻¹ ^ 2 : ℝ) : ℂ)) := by
  unfold adjointInv adjointPoly
  rw [ite_eq_right_of_eq_false _ _ (eq_false hη), Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_prod]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp [mul_assoc]
  · exact Finset.prod_congr rfl fun p _ => by simp [Complex.ofReal_pow, mul_assoc]

/-- Local unitary adjoint Euler factor `L_v(1, π_v, Ad)` at `s = 1`. -/
@[expose] noncomputable def adjointFactor {n : ℕ} (α : Fin n → ℂ) (η q : ℝ) : ℂ :=
  (adjointInv α η q)⁻¹

/-- Full local Euler denominator `Δ_{U_{n+1}, v} * L_v(1, π₁, Ad) * L_v(1, π₂, Ad)`. -/
@[expose] noncomputable def eulerDenom {n : ℕ} (P : UnramifiedSatake n) : ℂ :=
  unitaryFactor P * adjointFactor P.satakeLeft P.quadSign P.residueCard *
    adjointFactor P.satakeRight P.quadSign P.residueCard

/-- Full inverse local Euler denominator polynomial value at `s = 0` and `s = 1`. -/
@[expose] noncomputable def eulerDenomInv {n : ℕ} (P : UnramifiedSatake n) : ℂ :=
  unitaryInvAt n P.quadSign P.residueCard 1 *
    adjointInv P.satakeLeft P.quadSign P.residueCard *
    adjointInv P.satakeRight P.quadSign P.residueCard

/-! #### Positivity and Nonvanishing of Local Unitary, Rankin–Selberg, and Adjoint Factors -/

private theorem sign_pow_bounds {η : ℝ} (hη : η = 1 ∨ η = -1) (m : ℕ) :
    -1 ≤ η ^ m ∧ η ^ m ≤ 1 := by
  rcases hη with rfl | rfl
  · simp
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [pow_add, ← mul_pow]; norm_num
    · rw [pow_add, pow_mul]; norm_num

private theorem inv_pow_bounds {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) :
    0 < q⁻¹ ^ m ∧ q⁻¹ ^ m < 1 := by
  have hinv0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  exact ⟨pow_pos hinv0 m, pow_lt_one₀ hinv0.le (inv_lt_one_of_one_lt₀ hq) (Nat.ne_of_gt hm)⟩

private theorem im_zero_re_pos_mul {u v : ℂ}
    (hu : u.im = 0 ∧ 0 < u.re) (hv : v.im = 0 ∧ 0 < v.re) :
    (u * v).im = 0 ∧ 0 < (u * v).re := by
  have hu' : u = (u.re : ℂ) := Complex.ext rfl (by simp [hu.1])
  have hv' : v = (v.re : ℂ) := Complex.ext rfl (by simp [hv.1])
  rw [hu', hv', ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _, by simpa using mul_pos hu.2 hv.2⟩

private theorem im_zero_re_pos_inv {u : ℂ} (hu : u.im = 0 ∧ 0 < u.re) :
    u⁻¹.im = 0 ∧ 0 < u⁻¹.re ∧ u⁻¹ ≠ 0 := by
  have hu' : u = (u.re : ℂ) := Complex.ext rfl (by simp [hu.1])
  rw [hu', ← Complex.ofReal_inv]
  have hpos : 0 < u.re⁻¹ := inv_pos.mpr hu.2
  exact ⟨Complex.ofReal_im _, by simpa using hpos, Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)⟩

private theorem prod_real_pos_of_involution {α : Type*} :
    ∀ (n : ℕ) (S : Finset α), S.card ≤ n →
      ∀ (σ : α → α) (f : α → ℂ),
        (∀ x ∈ S, σ x ∈ S) → (∀ x ∈ S, σ (σ x) = x) →
        (∀ x ∈ S, f (σ x) = star (f x)) → (∀ x ∈ S, f x ≠ 0) →
        (∀ x ∈ S, σ x = x → 0 < (f x).re) →
        (∏ x ∈ S, f x).im = 0 ∧ 0 < (∏ x ∈ S, f x).re := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard _ _ _ _ _ _ _
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst h0; simp
  | succ n ih =>
    intro S hcard σ f hmem hinv hstar hne hfix
    by_cases hE : S = ∅
    · subst hE; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      by_cases hfx : σ x = x
      · let S' := S.erase x
        have hS'card : S'.card ≤ n := by
          have hlt : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hx
          dsimp only [S']; omega
        have hmem' : ∀ y ∈ S', σ y ∈ S' := fun y hy => by
          rcases Finset.mem_erase.mp hy with ⟨hyne, hyS⟩
          exact Finset.mem_erase.mpr ⟨fun hxy => hyne (by rw [← hinv y hyS, hxy, hfx]),
            hmem y hyS⟩
        have hS' := ih S' hS'card σ f hmem'
          (fun y hy => hinv y (Finset.mem_erase.mp hy).2)
          (fun y hy => hstar y (Finset.mem_erase.mp hy).2)
          (fun y hy => hne y (Finset.mem_erase.mp hy).2)
          (fun y hy => hfix y (Finset.mem_erase.mp hy).2)
        have hx_im : (f x).im = 0 := by
          have hs := hstar x hx; rw [hfx] at hs
          have him := congrArg Complex.im hs; simp only [RCLike.star_def, Complex.conj_im] at him
          linarith
        rw [← Finset.mul_prod_erase S f hx]; exact im_zero_re_pos_mul ⟨hx_im, hfix x hx hfx⟩ hS'
      · let S' := (S.erase x).erase (σ x)
        have hx' : σ x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx, hmem x hx⟩
        have hS'card : S'.card ≤ n := by
          have h1 := Finset.card_erase_of_mem hx; have h2 := Finset.card_erase_of_mem hx'
          dsimp only [S']; omega
        have hmem' : ∀ y ∈ S', σ y ∈ S' := fun y hy => by
          rcases Finset.mem_erase.mp hy with ⟨hysx, hy1⟩
          rcases Finset.mem_erase.mp hy1 with ⟨hyx, hyS⟩
          exact Finset.mem_erase.mpr
            ⟨fun heq => hyx (by rw [← hinv y hyS, heq, hinv x hx]),
             Finset.mem_erase.mpr ⟨fun heq => hysx (by rw [← hinv y hyS, heq]), hmem y hyS⟩⟩
        have hS' := ih S' hS'card σ f hmem'
          (fun y hy => hinv y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2)
          (fun y hy => hstar y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2)
          (fun y hy => hne y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2)
          (fun y hy => hfix y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2)
        have hpair : (f x * f (σ x)).im = 0 ∧ 0 < (f x * f (σ x)).re := by
          rw [hstar x hx, RCLike.star_def, Complex.mul_conj]
          exact ⟨Complex.ofReal_im _, by simpa using Complex.normSq_pos.mpr (hne x hx)⟩
        rw [← Finset.mul_prod_erase S f hx, ← Finset.mul_prod_erase (S.erase x) f hx', ← mul_assoc]
        exact im_zero_re_pos_mul hpair hS'

/-- Every real factor `1 - η^j q^{-j}` ($j \ge 1$) is positive for `1 < q`, `η ∈ {1, -1}`. -/
theorem one_sub_sign_inv_pow_pos {η q : ℝ} (hq : 1 < q) (hη : η = 1 ∨ η = -1)
    {m : ℕ} (hm : 1 ≤ m) : 0 < 1 - η ^ m * q⁻¹ ^ m := by
  obtain ⟨_, hη_le⟩ := sign_pow_bounds hη m; obtain ⟨hpow_pos, _⟩ := inv_pow_bounds hq hm
  have hle : η ^ m * q⁻¹ ^ m ≤ 1 * q⁻¹ ^ m := mul_le_mul_of_nonneg_right hη_le hpow_pos.le
  linarith

/-- Strict real positivity and zero imaginary part of `unitaryInvAt n η q 1`. -/
theorem unitaryInvAt_one_real_pos (n : ℕ) {η q : ℝ} (hq : 1 < q) (hη : η = 1 ∨ η = -1) :
    (unitaryInvAt n η q 1).im = 0 ∧ 0 < (unitaryInvAt n η q 1).re := by
  rw [unitaryInvAt_eq_prod]
  have hreal : (∏ k : Fin (n + 1), (1 - ((η ^ (k.val + 1) * q⁻¹ ^ (k.val + 1) : ℝ) : ℂ) * 1)) =
      (((∏ k : Fin (n + 1), (1 - η ^ (k.val + 1) * q⁻¹ ^ (k.val + 1))) : ℝ) : ℂ) := by
    push_cast; exact Finset.prod_congr rfl fun _ _ => by ring
  rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Finset.prod_pos fun k _ =>
    one_sub_sign_inv_pow_pos hq hη (Nat.succ_le_succ (Nat.zero_le k.val))⟩

/-- Strict real positivity and nonvanishing of the local unitary group factor `Δ_{U_{n+1}, v}`. -/
theorem unitaryFactor_pos_and_ne_zero {n : ℕ} {P : UnramifiedSatake n}
    (hq : 1 < P.residueCard) (hη : P.quadSign = 1 ∨ P.quadSign = -1) :
    (unitaryFactor P).im = 0 ∧ 0 < (unitaryFactor P).re ∧ unitaryFactor P ≠ 0 :=
  im_zero_re_pos_inv (unitaryInvAt_one_real_pos n hq hη)

/-- Strict real positivity of `adjointInv α η q` for tempered admissible Satake parameters. -/
theorem adjointInv_tempered_real_pos {n : ℕ} {α : Fin n → ℂ} {η q : ℝ}
    (hq : 1 < q) (hη : η = 1 ∨ η = -1) (hα : ∀ i : Fin n, ‖α i‖ = 1)
    (hsd : η = -1 → IsConjSelfDualTuple α) :
    (adjointInv α η q).im = 0 ∧ 0 < (adjointInv α η q).re := by
  obtain ⟨hq_pos, hq_lt⟩ := inv_pow_bounds hq (le_refl 1); simp only [pow_one] at hq_pos hq_lt
  rcases hη with rfl | rfl
  · rw [adjointInv_split_eq_prod]
    let f : Fin n × Fin n → ℂ := fun p => 1 - α p.1 * (α p.2)⁻¹ * ((q⁻¹ : ℝ) : ℂ)
    change (∏ i : Fin n, ∏ j : Fin n, f (i, j)).im = 0 ∧
      0 < (∏ i : Fin n, ∏ j : Fin n, f (i, j)).re
    rw [← Fintype.prod_prod_type']
    refine prod_real_pos_of_involution (Fintype.card (Fin n × Fin n)) Finset.univ (le_refl _)
      (fun p => (p.2, p.1)) f (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
      (fun p _ => ?_) (fun p _ => ?_) (fun p _ hp => ?_)
    · dsimp [f]; rw [inv_eq_star_of_norm_eq_one (hα p.1), inv_eq_star_of_norm_eq_one (hα p.2)]
      simp [mul_assoc, mul_comm, mul_left_comm]
    · intro h0
      have heq : α p.1 * (α p.2)⁻¹ * ((q⁻¹ : ℝ) : ℂ) = 1 := by linear_combination -h0
      have hnorm := congrArg norm heq
      rw [norm_mul, norm_mul, hα p.1, norm_inv, hα p.2, inv_one, Complex.norm_real,
        Real.norm_of_nonneg hq_pos.le, norm_one] at hnorm; linarith
    · have hp' : p.2 = p.1 := congrArg Prod.fst hp
      have hne : α p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hα p.1]; exact one_ne_zero)
      dsimp [f]; rw [hp', mul_inv_cancel₀ hne, one_mul, Complex.ofReal_re]; linarith
  · have hsd' : IsConjSelfDualTuple α := hsd rfl
    rw [adjointInv_inert_eq_prod α (by norm_num) q]
    have hlin : (∏ i : Fin n, (1 - ((((-1 : ℤ) ^ n : ℤ) : ℂ) * α i) * ((q⁻¹ : ℝ) : ℂ))).im = 0 ∧
        0 < (∏ i : Fin n, (1 - ((((-1 : ℤ) ^ n : ℤ) : ℂ) * α i) * ((q⁻¹ : ℝ) : ℂ))).re := by
      let f : Fin n → ℂ := fun i => 1 - ((((-1 : ℤ) ^ n : ℤ) : ℂ) * α i) * ((q⁻¹ : ℝ) : ℂ)
      refine prod_real_pos_of_involution (Fintype.card (Fin n)) Finset.univ (le_refl _)
        Fin.rev f (fun _ _ => Finset.mem_univ _) (fun i _ => Fin.rev_rev i)
        (fun i _ => ?_) (fun i _ => ?_) (fun i _ hi => ?_)
      · dsimp [f]; rw [hsd' i, inv_eq_star_of_norm_eq_one (hα i)]; simp [mul_assoc]
      · intro h0
        have heq : ((((-1 : ℤ) ^ n : ℤ) : ℂ) * α i) * ((q⁻¹ : ℝ) : ℂ) = 1 := by
          linear_combination -h0
        have hnorm := congrArg norm heq; have hsn : ‖((((-1 : ℤ) ^ n : ℤ) : ℂ))‖ = 1 := by simp
        rw [norm_mul, norm_mul, hsn, hα i, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hq_pos.le, norm_one] at hnorm; linarith
      · dsimp [f]; have hinv : (α i)⁻¹ = α i := by rw [← hsd' i, hi]
        have hsq : α i ^ 2 = 1 := by
          have hne : α i ≠ 0 := norm_ne_zero_iff.mp (by rw [hα i]; exact one_ne_zero)
          rw [sq]; nth_rw 1 [← hinv]; exact inv_mul_cancel₀ hne
        rcases sq_eq_one_iff.mp hsq with h1 | h1
        · have hre : (((((-1 : ℤ) ^ n : ℤ) : ℂ) * α i) * ((q⁻¹ : ℝ) : ℂ)) =
              ((((-1 : ℝ) ^ n * q⁻¹ : ℝ) : ℂ)) := by rw [h1]; push_cast; ring
          rw [hre, Complex.ofReal_re]; have hle := (sign_pow_bounds (Or.inr rfl) n).2; nlinarith
        · have hre : (((((-1 : ℤ) ^ n : ℤ) : ℂ) * α i) * ((q⁻¹ : ℝ) : ℂ)) =
              (((-((-1 : ℝ) ^ n) * q⁻¹ : ℝ) : ℂ)) := by rw [h1]; push_cast; ring
          rw [hre, Complex.ofReal_re]; have hge := (sign_pow_bounds (Or.inr rfl) n).1; nlinarith
    have hquad : (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          (1 - α p.1 * α p.2 * ((q⁻¹ ^ 2 : ℝ) : ℂ))).im = 0 ∧
        0 < (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          (1 - α p.1 * α p.2 * ((q⁻¹ ^ 2 : ℝ) : ℂ))).re := by
      let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
      let σ : Fin n × Fin n → Fin n × Fin n := fun p => (p.2.rev, p.1.rev)
      let g : Fin n × Fin n → ℂ := fun p => 1 - α p.1 * α p.2 * ((q⁻¹ ^ 2 : ℝ) : ℂ)
      refine prod_real_pos_of_involution S.card S (le_refl _) σ g
        (fun p hp => ?_) (fun p _ => ?_) (fun p _ => ?_) (fun p _ => ?_) (fun p _ hp => ?_)
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, σ] at hp ⊢
        exact Fin.rev_lt_rev.mpr hp
      · simp [σ, Fin.rev_rev]
      · dsimp [g, σ]; rw [hsd' p.2, hsd' p.1, inv_eq_star_of_norm_eq_one (hα p.2),
          inv_eq_star_of_norm_eq_one (hα p.1)]; simp [mul_assoc, mul_comm, mul_left_comm]
      · intro h0
        have heq : α p.1 * α p.2 * ((q⁻¹ ^ 2 : ℝ) : ℂ) = 1 := by linear_combination -h0
        have hnorm := congrArg norm heq; have hq2_pos : 0 < q⁻¹ ^ 2 := pow_pos hq_pos 2
        have hq2_lt : q⁻¹ ^ 2 < 1 := pow_lt_one₀ hq_pos.le hq_lt (by norm_num)
        rw [norm_mul, norm_mul, hα p.1, hα p.2, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hq2_pos.le, norm_one] at hnorm; linarith
      · have hp2 : p.2 = p.1.rev := by simpa [σ] using congrArg Fin.rev (congrArg Prod.fst hp)
        have hne : α p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hα p.1]; exact one_ne_zero)
        dsimp [g]; rw [hp2, hsd' p.1, mul_inv_cancel₀ hne, one_mul, Complex.ofReal_re]
        have hq2_lt : q⁻¹ ^ 2 < 1 := pow_lt_one₀ hq_pos.le hq_lt (by norm_num); linarith
    exact im_zero_re_pos_mul hlin hquad

/-- Strict real positivity and nonvanishing of `adjointFactor α η q` for tempered admissible `α`.
-/
theorem adjointFactor_tempered_pos {n : ℕ} {α : Fin n → ℂ} {η q : ℝ}
    (hq : 1 < q) (hη : η = 1 ∨ η = -1) (hα : ∀ i : Fin n, ‖α i‖ = 1)
    (hsd : η = -1 → IsConjSelfDualTuple α) :
    (adjointFactor α η q).im = 0 ∧ 0 < (adjointFactor α η q).re ∧
      adjointFactor α η q ≠ 0 :=
  im_zero_re_pos_inv (adjointInv_tempered_real_pos hq hη hα hsd)

/-- Strict real positivity and nonvanishing of `eulerDenom P` for any tempered Satake tuple. -/
theorem eulerDenom_tempered_pos {n : ℕ} {P : UnramifiedSatake n} (hP : IsTemperedSatake P) :
    (eulerDenom P).im = 0 ∧ 0 < (eulerDenom P).re ∧ eulerDenom P ≠ 0 := by
  obtain ⟨hu_im, hu_re, _⟩ := unitaryFactor_pos_and_ne_zero hP.1 hP.2.1
  obtain ⟨h1_im, h1_re, _⟩ := adjointFactor_tempered_pos hP.1 hP.2.1
    (fun i => (hP.2.2.1 i).1) (fun h => (hP.2.2.2.2 h).1)
  obtain ⟨h2_im, h2_re, _⟩ := adjointFactor_tempered_pos hP.1 hP.2.1
    (fun i => (hP.2.2.1 i).2) (fun h => (hP.2.2.2.2 h).2.1)
  have hprod := im_zero_re_pos_mul (im_zero_re_pos_mul ⟨hu_im, hu_re⟩ ⟨h1_im, h1_re⟩)
    ⟨h2_im, h2_re⟩
  refine ⟨hprod.1, hprod.2, fun h0 => ?_⟩
  unfold eulerDenom at h0; rw [h0] at hprod; exact lt_irrefl 0 hprod.2

/-- Exact reciprocal relation `eulerDenom P = (eulerDenomInv P)⁻¹`. -/
theorem eulerDenom_eq_inv {n : ℕ} (P : UnramifiedSatake n) :
    eulerDenom P = (eulerDenomInv P)⁻¹ := by
  unfold eulerDenom eulerDenomInv unitaryFactor adjointFactor; rw [mul_inv, mul_inv]
/-- Nonvanishing of `eulerDenomInv P` under tempered Satake parameters. -/
theorem eulerDenomInv_tempered_ne_zero {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) : eulerDenomInv P ≠ 0 := by
  obtain ⟨_, _, hne⟩ := eulerDenom_tempered_pos hP
  intro h0; rw [eulerDenom_eq_inv, h0, inv_zero] at hne; exact hne rfl

/-- In the split tempered regime (`η = 1`), every Rankin–Selberg mode has norm `< 1`. -/
theorem norm_rankinSelberg_split_mode_lt_one {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) (i j : Fin n) :
    ‖P.satakeLeft i * P.satakeRight j * P.conjSympVal⁻¹ *
        (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ)‖ < 1 ∧
      ‖(P.satakeLeft i)⁻¹ * (P.satakeRight j)⁻¹ * P.conjSympVal *
        (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ)‖ < 1 := by
  have hsq1 : 1 < Real.sqrt P.residueCard := by rw [Real.lt_sqrt zero_le_one]; linarith [hP.1]
  have hsq_pos : 0 < (Real.sqrt P.residueCard)⁻¹ := inv_pos.mpr (by linarith)
  have hsq_lt : (Real.sqrt P.residueCard)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq1
  refine ⟨?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_mul, (hP.2.2.1 i).1, (hP.2.2.1 j).2, norm_inv, hP.2.2.2.1,
      inv_one, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]; linarith
  · rw [norm_mul, norm_mul, norm_mul, norm_inv, (hP.2.2.1 i).1, norm_inv, (hP.2.2.1 j).2,
      hP.2.2.2.1, inv_one, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]; linarith

/-- In the inert tempered regime (`η = -1`), every quadratic Rankin–Selberg mode has norm `< 1`. -/
theorem norm_rankinSelberg_inert_mode_lt_one {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) (i j : Fin n) :
    ‖P.satakeLeft i * P.satakeRight j * P.conjSympVal⁻¹ *
      ((P.residueCard⁻¹ : ℝ) : ℂ)‖ < 1 := by
  obtain ⟨hq_pos, hq_lt⟩ := inv_pow_bounds hP.1 (le_refl 1); simp only [pow_one] at hq_pos hq_lt
  rw [norm_mul, norm_mul, norm_mul, (hP.2.2.1 i).1, (hP.2.2.1 j).2, norm_inv, hP.2.2.2.1,
    inv_one, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; linarith

/-- Strict real positivity and nonvanishing of `rankinSelbergInv P` under `IsTemperedSatake`. -/
theorem rankinSelbergInv_tempered_real_pos {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) : (rankinSelbergInv P).im = 0 ∧ 0 < (rankinSelbergInv P).re := by
  rcases hP.2.1 with hη | hη
  · rw [rankinSelbergInv_split_eq_prod hη]
    let f : Fin n × Fin n → ℂ := fun p =>
      (1 - P.satakeLeft p.1 * P.satakeRight p.2 * P.conjSympVal⁻¹ *
          (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ)) *
        (1 - (P.satakeLeft p.1)⁻¹ * (P.satakeRight p.2)⁻¹ * P.conjSympVal *
          (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ))
    change (∏ i : Fin n, ∏ j : Fin n, f (i, j)).im = 0 ∧
      0 < (∏ i : Fin n, ∏ j : Fin n, f (i, j)).re
    rw [← Fintype.prod_prod_type']
    have hprod_real : (∏ p : Fin n × Fin n, f p) = (((∏ p : Fin n × Fin n, Complex.normSq
        (1 - P.satakeLeft p.1 * P.satakeRight p.2 * P.conjSympVal⁻¹ *
          (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun p _ => ?_; dsimp [f]
      have hconj : 1 - (P.satakeLeft p.1)⁻¹ * (P.satakeRight p.2)⁻¹ * P.conjSympVal *
            (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ) = star (1 - P.satakeLeft p.1 *
            P.satakeRight p.2 * P.conjSympVal⁻¹ * (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ)) := by
        rw [inv_eq_star_of_norm_eq_one (hP.2.2.1 p.1).1,
          inv_eq_star_of_norm_eq_one (hP.2.2.1 p.2).2, inv_eq_star_of_norm_eq_one hP.2.2.2.1]
        simp [RCLike.star_def]
      rw [hconj, RCLike.star_def, Complex.mul_conj]
    rw [hprod_real, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, Finset.prod_pos fun p _ => Complex.normSq_pos.mpr fun h0 => ?_⟩
    have heq : P.satakeLeft p.1 * P.satakeRight p.2 * P.conjSympVal⁻¹ *
        (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ) = 1 := by linear_combination -h0
    have hlt := (norm_rankinSelberg_split_mode_lt_one hP p.1 p.2).1
    rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
  · have hηne : P.quadSign ≠ 1 := by rw [hη]; norm_num
    obtain ⟨hsdL, hsdR, hμ⟩ := hP.2.2.2.2 hη
    obtain ⟨hq_pos, hq_lt⟩ := inv_pow_bounds hP.1 (le_refl 1); simp only [pow_one] at hq_pos hq_lt
    rw [rankinSelbergInv_inert_eq_prod hηne (by linarith [hP.1])]
    let f : Fin n × Fin n → ℂ := fun p =>
      1 - P.satakeLeft p.1 * P.satakeRight p.2 * P.conjSympVal⁻¹ * ((P.residueCard⁻¹ : ℝ) : ℂ)
    change (∏ i : Fin n, ∏ j : Fin n, f (i, j)).im = 0 ∧
      0 < (∏ i : Fin n, ∏ j : Fin n, f (i, j)).re
    rw [← Fintype.prod_prod_type']
    refine prod_real_pos_of_involution (Fintype.card (Fin n × Fin n)) Finset.univ (le_refl _)
      (fun p => (p.1.rev, p.2.rev)) f (fun _ _ => Finset.mem_univ _)
      (fun p _ => by simp [Fin.rev_rev]) (fun p _ => ?_) (fun p _ => ?_) (fun p _ hp => ?_)
    · dsimp [f]; rw [hsdL p.1, hsdR p.2, inv_eq_star_of_norm_eq_one (hP.2.2.1 p.1).1,
        inv_eq_star_of_norm_eq_one (hP.2.2.1 p.2).2]
      have hμ_inv : (starRingEnd ℂ) P.conjSympVal⁻¹ = P.conjSympVal⁻¹ := by
        rcases hμ with h | h <;> rw [h] <;> simp
      simp only [map_sub, map_one, map_mul, RCLike.star_def, hμ_inv, mul_assoc,
        Complex.conj_ofReal]
    · intro h0
      have heq : P.satakeLeft p.1 * P.satakeRight p.2 * P.conjSympVal⁻¹ *
          ((P.residueCard⁻¹ : ℝ) : ℂ) = 1 := by linear_combination -h0
      have hlt := norm_rankinSelberg_inert_mode_lt_one hP p.1 p.2
      rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
    · have h1 := congrArg P.satakeLeft (congrArg Prod.fst hp)
      have h2 := congrArg P.satakeRight (congrArg Prod.snd hp)
      have hsq1 : P.satakeLeft p.1 ^ 2 = 1 := by
        rw [sq]; conv_lhs => lhs; rw [← h1, hsdL p.1]
        exact inv_mul_cancel₀ ((isNonzeroSatake_of_tempered hP).2.2.1 p.1).1
      have hsq2 : P.satakeRight p.2 ^ 2 = 1 := by
        rw [sq]; conv_lhs => lhs; rw [← h2, hsdR p.2]
        exact inv_mul_cancel₀ ((isNonzeroSatake_of_tempered hP).2.2.1 p.2).2
      dsimp [f]
      have htri : (P.satakeLeft p.1 * P.satakeRight p.2 * P.conjSympVal⁻¹).re ≤ 1 ∧
          (P.satakeLeft p.1 * P.satakeRight p.2 * P.conjSympVal⁻¹).im = 0 := by
        rcases sq_eq_one_iff.mp hsq1 with ha | ha <;>
          rcases sq_eq_one_iff.mp hsq2 with hb | hb <;>
          rcases hμ with hc | hc <;> simp [ha, hb, hc]
      have hval : (P.satakeLeft p.1 * P.satakeRight p.2 * P.conjSympVal⁻¹ *
          ((P.residueCard⁻¹ : ℝ) : ℂ)).re =
          (P.satakeLeft p.1 * P.satakeRight p.2 * P.conjSympVal⁻¹).re * P.residueCard⁻¹ := by
        simp [Complex.mul_re, htri.2]
      rw [hval]; nlinarith [htri.1]

/-- Strict real positivity and nonvanishing of `rankinSelbergFactor P` under `IsTemperedSatake`. -/
theorem rankinSelbergFactor_tempered_pos {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) : (rankinSelbergFactor P).im = 0 ∧
      0 < (rankinSelbergFactor P).re ∧ rankinSelbergFactor P ≠ 0 :=
  im_zero_re_pos_inv (rankinSelbergInv_tempered_real_pos hP)

/-- Both `rankinSelbergInv P` and `rankinSelbergFactor P` are nonzero under `IsTemperedSatake`. -/
theorem rankinSelberg_tempered_ne_zero {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) : rankinSelbergInv P ≠ 0 ∧ rankinSelbergFactor P ≠ 0 := by
  obtain ⟨_, _, hne⟩ := rankinSelbergFactor_tempered_pos hP
  refine ⟨fun h0 => ?_, hne⟩; rw [rankinSelbergFactor, h0, inv_zero] at hne; exact hne rfl

/-! ### Part 2: Geometric-Series Expansion and Infinite-to-Finite Product Reduction -/

/-- Geometric mode `k ↦ z ^ k` for an elementary Euler factor `(1 - z)⁻¹`. -/
@[expose] noncomputable def eulerMode (z : ℂ) (k : ℕ) : ℂ := z ^ k
/-- Zero-th mode `eulerMode z 0 = 1`. -/
@[scoped simp] theorem eulerMode_zero (z : ℂ) : eulerMode z 0 = 1 := by simp [eulerMode]
/-- Summability of `eulerMode z` for `‖z‖ < 1`. -/
theorem summable_eulerMode {z : ℂ} (hz : ‖z‖ < 1) : Summable (eulerMode z) :=
  summable_geometric_of_norm_lt_one hz
/-- Exact `HasSum` evaluation of `eulerMode z` for `‖z‖ < 1`. -/
theorem hasSum_eulerMode {z : ℂ} (hz : ‖z‖ < 1) : HasSum (eulerMode z) (1 - z)⁻¹ :=
  hasSum_geometric_of_norm_lt_one hz

/-- Geometric-series product formula for `rankinSelbergFactor P` at split places (`η = 1`). -/
theorem rankinSelbergFactor_split_eq_prod_tsum {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) (hη : P.quadSign = 1) :
    rankinSelbergFactor P =
      ∏ i : Fin n, ∏ j : Fin n,
        (∑' k : ℕ, eulerMode (P.satakeLeft i * P.satakeRight j * P.conjSympVal⁻¹ *
          (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ)) k) *
        (∑' k : ℕ, eulerMode ((P.satakeLeft i)⁻¹ * (P.satakeRight j)⁻¹ * P.conjSympVal *
          (((Real.sqrt P.residueCard)⁻¹ : ℝ) : ℂ)) k) := by
  unfold rankinSelbergFactor; rw [rankinSelbergInv_split_eq_prod hη, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_; rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨h1, h2⟩ := norm_rankinSelberg_split_mode_lt_one hP i j
  rw [mul_inv, (hasSum_eulerMode h1).tsum_eq, (hasSum_eulerMode h2).tsum_eq]

/-- Geometric-series product formula for `rankinSelbergFactor P` at inert places (`η = -1`). -/
theorem rankinSelbergFactor_inert_eq_prod_tsum {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) (hη : P.quadSign = -1) :
    rankinSelbergFactor P =
      ∏ i : Fin n, ∏ j : Fin n,
        ∑' k : ℕ, eulerMode (P.satakeLeft i * P.satakeRight j * P.conjSympVal⁻¹ *
          ((P.residueCard⁻¹ : ℝ) : ℂ)) k := by
  have hηne : P.quadSign ≠ 1 := by rw [hη]; norm_num
  unfold rankinSelbergFactor
  rw [rankinSelbergInv_inert_eq_prod hηne (by linarith [hP.1]), ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_; rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ =>
    (hasSum_eulerMode (norm_rankinSelberg_inert_mode_lt_one hP i j)).tsum_eq.symm

/-- Unramified local Euler ratio `L_v(1/2, ...) / (Δ_{U_{n+1}, v} L_v(1, π₁, Ad) L_v(1, π₂, Ad))`.
-/
@[expose] noncomputable def unramifiedEulerRatio {n : ℕ} (P : UnramifiedSatake n) : ℂ :=
  rankinSelbergFactor P / eulerDenom P

/-- Strict real positivity and nonvanishing of `unramifiedEulerRatio P` on tempered tuples. -/
theorem unramifiedEulerRatio_tempered_pos {n : ℕ} {P : UnramifiedSatake n}
    (hP : IsTemperedSatake P) : (unramifiedEulerRatio P).im = 0 ∧
      0 < (unramifiedEulerRatio P).re ∧ unramifiedEulerRatio P ≠ 0 := by
  obtain ⟨hnum_im, hnum_re, _⟩ := rankinSelbergFactor_tempered_pos hP
  obtain ⟨hden_im, hden_re, _⟩ := eulerDenom_tempered_pos hP
  obtain ⟨hinv_im, hinv_re, _⟩ := im_zero_re_pos_inv ⟨hden_im, hden_re⟩
  have hmul := im_zero_re_pos_mul ⟨hnum_im, hnum_re⟩ ⟨hinv_im, hinv_re⟩
  refine ⟨hmul.1, hmul.2, fun h0 => ?_⟩
  unfold unramifiedEulerRatio at h0; rw [div_eq_mul_inv] at h0; rw [h0] at hmul
  exact lt_irrefl 0 hmul.2

/-- Tamagawa-rescaled local Euler ratio `Δ_{U_{n+1}, v}² * unramifiedEulerRatio P`. -/
@[expose] noncomputable def tamagawaEulerRatio {n : ℕ} (P : UnramifiedSatake n) : ℂ :=
  unitaryFactor P ^ 2 * unramifiedEulerRatio P

/-- Exact cancellation formula for `tamagawaEulerRatio P` at a tempered unramified place. -/
theorem tamagawaEulerRatio_eq_ratio {n : ℕ} {P : UnramifiedSatake n} (hP : IsTemperedSatake P) :
    tamagawaEulerRatio P = (unitaryFactor P * rankinSelbergFactor P) /
      (adjointFactor P.satakeLeft P.quadSign P.residueCard *
        adjointFactor P.satakeRight P.quadSign P.residueCard) := by
  obtain ⟨_, _, hu_ne⟩ := unitaryFactor_pos_and_ne_zero hP.1 hP.2.1
  obtain ⟨_, _, h1_ne⟩ := adjointFactor_tempered_pos hP.1 hP.2.1
    (fun i => (hP.2.2.1 i).1) (fun h => (hP.2.2.2.2 h).1)
  obtain ⟨_, _, h2_ne⟩ := adjointFactor_tempered_pos hP.1 hP.2.1
    (fun i => (hP.2.2.1 i).2) (fun h => (hP.2.2.2.2 h).2.1)
  obtain ⟨_, _, hden_ne⟩ := eulerDenom_tempered_pos hP
  unfold tamagawaEulerRatio unramifiedEulerRatio
  unfold eulerDenom at hden_ne ⊢; field_simp [hden_ne, hu_ne, h1_ne, h2_ne]

/-- **Infinite-to-Finite Euler Product Reduction (`HasProd` and `tprod`)**:
Whenever a local factor family `αLoc : ι → ℂ` equals `1` outside a finite set `S : Finset ι`,
`HasProd αLoc (∏ v ∈ S, αLoc v)` and `(∏' v : ι, αLoc v) = ∏ v ∈ S, αLoc v`. -/
theorem hasProd_eq_prod_outside_finset {ι : Type*} (S : Finset ι) (αLoc : ι → ℂ)
    (hOne : ∀ v, v ∉ S → αLoc v = 1) :
    HasProd αLoc (∏ v ∈ S, αLoc v) ∧ (∏' v : ι, αLoc v) = ∏ v ∈ S, αLoc v :=
  ⟨hasProd_prod_of_ne_finset_one hOne, tprod_eq_prod hOne⟩

/-! ### Part 3: Concrete Block-Matrix Unitary Seesaw Duality and Global Period Factorization -/

/-- Ambient `(n + 1) × (n + 1)` Hermitian matrix `H = τ J ⊕ ⟨c₀⟩` on `V = W ⊕ E e₀`. -/
@[expose] def hermitianExt {n : ℕ} {K : Type*} [Zero K] [Mul K]
    (τ c₀ : K) (J : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then τ * J ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j.val < n then 0 else c₀

/-- Upper-left `n × n` block entry of `hermitianExt τ c₀ J`. -/
@[scoped simp] theorem hermitianExt_castSucc_castSucc {n : ℕ} {K : Type*} [Zero K] [Mul K]
    (τ c₀ : K) (J : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    hermitianExt τ c₀ J i.castSucc j.castSucc = τ * J i j := by
  simp [hermitianExt, i.isLt, j.isLt]

/-- Right border vanishing of `hermitianExt τ c₀ J`. -/
@[scoped simp] theorem hermitianExt_castSucc_last {n : ℕ} {K : Type*} [Zero K] [Mul K]
    (τ c₀ : K) (J : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    hermitianExt τ c₀ J i.castSucc (Fin.last n) = 0 := by simp [hermitianExt, i.isLt]

/-- Bottom border vanishing of `hermitianExt τ c₀ J`. -/
@[scoped simp] theorem hermitianExt_last_castSucc {n : ℕ} {K : Type*} [Zero K] [Mul K]
    (τ c₀ : K) (J : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    hermitianExt τ c₀ J (Fin.last n) j.castSucc = 0 := by simp [hermitianExt, j.isLt]
/-- Corner entry `hermitianExt τ c₀ J (Fin.last n) (Fin.last n) = c₀` on `E e₀`. -/
@[scoped simp] theorem hermitianExt_last_last {n : ℕ} {K : Type*} [Zero K] [Mul K]
    (τ c₀ : K) (J : Matrix (Fin n) (Fin n) K) :
    hermitianExt τ c₀ J (Fin.last n) (Fin.last n) = c₀ := by simp [hermitianExt]

/-- If `Jᴴ = -J`, `star τ = -τ`, and `star c₀ = c₀`, then `hermitianExt τ c₀ J` is Hermitian. -/
theorem isHermitian_hermitianExt {n : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {τ c₀ : K} {J : Matrix (Fin n) (Fin n) K}
    (hJ : Jᴴ = -J) (hτ : star τ = -τ) (hc₀ : star c₀ = c₀) :
    (hermitianExt τ c₀ J).IsHermitian := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ => ?_) i
  · exact Fin.lastCases (by simp [Matrix.conjTranspose_apply, hc₀])
      (fun _ => by simp [Matrix.conjTranspose_apply]) j
  · refine Fin.lastCases (by simp [Matrix.conjTranspose_apply]) (fun j₀ => ?_) j
    simp only [Matrix.conjTranspose_apply, hermitianExt_castSucc_castSucc, star_mul']
    have hJij : star (J j₀ i₀) = -J i₀ j₀ := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hJ i₀) j₀
    rw [hJij, hτ, mul_comm]; ring

/-- Exact block determinant formula `det (hermitianExt τ c₀ J) = c₀ * τ ^ n * det J`. -/
theorem det_hermitianExt {n : ℕ} {K : Type*} [CommRing K]
    (τ c₀ : K) (J : Matrix (Fin n) (Fin n) K) :
    (hermitianExt τ c₀ J).det = c₀ * τ ^ n * J.det := by
  rw [Matrix.det_succ_row (hermitianExt τ c₀ J) (Fin.last n), Fin.sum_univ_castSucc]
  have hzero : (∑ j : Fin n, (-1 : K) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) *
      hermitianExt τ c₀ J (Fin.last n) j.castSucc *
      ((hermitianExt τ c₀ J).submatrix (Fin.last n).succAbove j.castSucc.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hermitianExt_last_castSucc]; ring
  rw [hzero, zero_add, hermitianExt_last_last, Fin.succAbove_last]
  have hsign : (-1 : K) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    simp only [Fin.val_last]; rw [pow_add, ← mul_pow]; norm_num
  have hsub : (hermitianExt τ c₀ J).submatrix Fin.castSucc Fin.castSucc = τ • J := by
    ext i j; simp [Matrix.submatrix_apply, Matrix.smul_apply]
  rw [hsign, one_mul, hsub, Matrix.det_smul, Fintype.card_fin]; ring

/-- Codimension-one unitary block embedding `g ↦ diag(g, 1)` fixing `e₀`. -/
@[expose] def unitaryEmbed {n : ℕ} {K : Type*} [Zero K] [One K]
    (g : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    if hi : i.val < n then (if hj : j.val < n then g ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0)
    else if j.val < n then 0 else 1

/-- Upper-left block entry of `unitaryEmbed g`. -/
@[scoped simp] theorem unitaryEmbed_castSucc_castSucc {n : ℕ} {K : Type*} [Zero K] [One K]
    (g : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    unitaryEmbed g i.castSucc j.castSucc = g i j := by simp [unitaryEmbed, i.isLt, j.isLt]
/-- Right border vanishing of `unitaryEmbed g`. -/
@[scoped simp] theorem unitaryEmbed_castSucc_last {n : ℕ} {K : Type*} [Zero K] [One K]
    (g : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    unitaryEmbed g i.castSucc (Fin.last n) = 0 := by simp [unitaryEmbed, i.isLt]
/-- Bottom border vanishing of `unitaryEmbed g`. -/
@[scoped simp] theorem unitaryEmbed_last_castSucc {n : ℕ} {K : Type*} [Zero K] [One K]
    (g : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    unitaryEmbed g (Fin.last n) j.castSucc = 0 := by simp [unitaryEmbed, j.isLt]
/-- Corner entry `unitaryEmbed g (Fin.last n) (Fin.last n) = 1` fixing `e₀`. -/
@[scoped simp] theorem unitaryEmbed_last_last {n : ℕ} {K : Type*} [Zero K] [One K]
    (g : Matrix (Fin n) (Fin n) K) :
    unitaryEmbed g (Fin.last n) (Fin.last n) = 1 := by simp [unitaryEmbed]
/-- Identity preservation `unitaryEmbed 1 = 1`. -/
@[scoped simp] theorem unitaryEmbed_one {n : ℕ} {K : Type*} [Zero K] [One K] :
    unitaryEmbed (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun i₀ => ?_) i
  · refine Fin.lastCases (by simp) (fun j₀ => by simp [(Fin.castSucc_ne_last j₀).symm]) j
  · refine Fin.lastCases (by simp [Fin.castSucc_ne_last i₀])
      (fun j₀ => by simp [Matrix.one_apply, Fin.castSucc_inj]) j

/-- Multiplicative homomorphism law `unitaryEmbed (g₁ * g₂) = unitaryEmbed g₁ * unitaryEmbed g₂`. -/
theorem unitaryEmbed_mul {n : ℕ} {K : Type*} [Semiring K]
    (g₁ g₂ : Matrix (Fin n) (Fin n) K) :
    unitaryEmbed (g₁ * g₂) = unitaryEmbed g₁ * unitaryEmbed g₂ := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases (Fin.lastCases (by simp) (fun _ => by simp) j) (fun _ => ?_) i
  exact Fin.lastCases (by simp) (fun _ => by simp [Matrix.mul_apply]) j

/-- Conjugate-transpose compatibility `(unitaryEmbed g)ᴴ = unitaryEmbed (gᴴ)`. -/
theorem unitaryEmbed_conjTranspose {n : ℕ} {K : Type*} [Semiring K] [StarRing K]
    (g : Matrix (Fin n) (Fin n) K) : (unitaryEmbed g)ᴴ = unitaryEmbed (gᴴ) := by
  ext i j; refine Fin.lastCases (Fin.lastCases (by simp [Matrix.conjTranspose_apply])
    (fun _ => by simp [Matrix.conjTranspose_apply]) j) (fun _ => ?_) i
  exact Fin.lastCases (by simp [Matrix.conjTranspose_apply])
    (fun _ => by simp [Matrix.conjTranspose_apply]) j

/-- Exact determinant preservation `det (unitaryEmbed g) = det g`. -/
theorem det_unitaryEmbed {n : ℕ} {K : Type*} [CommRing K]
    (g : Matrix (Fin n) (Fin n) K) : (unitaryEmbed g).det = g.det := by
  rw [Matrix.det_succ_row (unitaryEmbed g) (Fin.last n), Fin.sum_univ_castSucc]
  have hzero : (∑ j : Fin n, (-1 : K) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) *
      unitaryEmbed g (Fin.last n) j.castSucc *
      ((unitaryEmbed g).submatrix (Fin.last n).succAbove j.castSucc.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [unitaryEmbed_last_castSucc]; ring
  rw [hzero, zero_add, unitaryEmbed_last_last, Fin.succAbove_last]
  have hsign : (-1 : K) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    simp only [Fin.val_last]; rw [pow_add, ← mul_pow]; norm_num
  have hsub : (unitaryEmbed g).submatrix Fin.castSucc Fin.castSucc = g := by
    ext i j; simp [Matrix.submatrix_apply]
  rw [hsign, one_mul, one_mul, hsub]

private theorem block_quad_entry {n : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (τ : K) (J g : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (∑ x : Fin n, (∑ y : Fin n, gᴴ i y * (τ * J y x)) * g x j) = τ * ((gᴴ * J * g) i j) := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Codimension-One Unitary Stabilizer Equivalence (`U(W) = Stab_{U(V)}(e₀)`)**:
Over a field `K` with `τ ≠ 0`, `unitaryEmbed g` preserves `hermitianExt τ c₀ J` iff `g`
preserves `J`. -/
theorem unitaryEmbed_preserves_hermitianExt_iff {n : ℕ} {K : Type*} [Field K] [StarRing K]
    {τ c₀ : K} (hτ : τ ≠ 0) (J g : Matrix (Fin n) (Fin n) K) :
    (unitaryEmbed g)ᴴ * hermitianExt τ c₀ J * unitaryEmbed g = hermitianExt τ c₀ J ↔
      gᴴ * J * g = J := by
  constructor
  · intro hH; ext i j
    have hij := congrFun (congrFun hH i.castSucc) j.castSucc
    rw [unitaryEmbed_conjTranspose] at hij
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, unitaryEmbed_castSucc_castSucc,
      unitaryEmbed_castSucc_last, unitaryEmbed_last_castSucc, hermitianExt_castSucc_castSucc,
      hermitianExt_castSucc_last, mul_zero, zero_mul, add_zero] at hij
    rw [block_quad_entry] at hij; exact mul_left_cancel₀ hτ hij
  · intro hJ; ext i j; rw [unitaryEmbed_conjTranspose]
    refine Fin.lastCases (Fin.lastCases (by simp [Matrix.mul_apply, Fin.sum_univ_castSucc])
      (fun _ => by simp [Matrix.mul_apply, Fin.sum_univ_castSucc]) j) (fun i₀ => ?_) i
    refine Fin.lastCases (by simp [Matrix.mul_apply, Fin.sum_univ_castSucc]) (fun j₀ => ?_) j
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, unitaryEmbed_castSucc_castSucc,
      unitaryEmbed_castSucc_last, unitaryEmbed_last_castSucc, hermitianExt_castSucc_castSucc,
      hermitianExt_castSucc_last, mul_zero, zero_mul, add_zero]
    rw [block_quad_entry, congrFun (congrFun hJ i₀) j₀]

/-- Concrete unitary seesaw configuration of rank `n` and finite automorphic orbit size `m` over
`K`, carrying `skewForm` on `W`, `skewUnit`, `lineCoeff` on `E e₀`, `orbitMat`, and
`thetaKernel`. -/
structure UnitarySeesaw (n m : ℕ) (K : Type*) where
  /-- Skew-Hermitian form matrix `J` on the `n`-dimensional space `W`. -/
  skewForm : Matrix (Fin n) (Fin n) K
  /-- Nonzero trace-zero scalar `τ` converting skew-Hermitian `J` to Hermitian `τ J`. -/
  skewUnit : K
  /-- Self-conjugate anisotropic line coefficient `c₀` on the orthogonal complement `E e₀`. -/
  lineCoeff : K
  /-- Finite family of `n × n` unitary matrices representing orbit points on `U(W)`. -/
  orbitMat : Fin m → Matrix (Fin n) (Fin n) K
  /-- Bivariate theta kernel restricted along the seesaw pair. -/
  thetaKernel : Fin m → Fin m → K

/-- Admissibility of a `UnitarySeesaw`: `skewForm` is nondegenerate skew-Hermitian, `skewUnit` is
nonzero skew-conjugate, `lineCoeff` is nonzero self-conjugate, and `orbitMat` preserves
`skewForm`. -/
@[expose] def IsSkewSeesaw {n m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (S : UnitarySeesaw n m K) : Prop :=
  S.skewFormᴴ = -S.skewForm ∧
    (star S.skewUnit = -S.skewUnit ∧ star S.lineCoeff = S.lineCoeff) ∧
    (S.skewUnit ≠ 0 ∧ S.lineCoeff ≠ 0 ∧ IsUnit S.skewForm.det) ∧
    ∀ a : Fin m, (S.orbitMat a)ᴴ * S.skewForm * S.orbitMat a = S.skewForm

/-- Ambient `(n + 1) × (n + 1)` Hermitian matrix attached to a `UnitarySeesaw`. -/
@[expose] def ambientHermitian {n m : ℕ} {K : Type*} [Zero K] [Mul K]
    (S : UnitarySeesaw n m K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  hermitianExt S.skewUnit S.lineCoeff S.skewForm

/-- Every admissible `UnitarySeesaw` over a field `K` yields a nondegenerate Hermitian ambient
matrix `ambientHermitian S` preserved by `unitaryEmbed (S.orbitMat a)`. -/
theorem ambientHermitian_properties {n m : ℕ} {K : Type*} [Field K] [StarRing K]
    {S : UnitarySeesaw n m K} (hS : IsSkewSeesaw S) :
    (ambientHermitian S).IsHermitian ∧ (ambientHermitian S).det ≠ 0 ∧
      ∀ a : Fin m,
        (unitaryEmbed (S.orbitMat a))ᴴ * ambientHermitian S * unitaryEmbed (S.orbitMat a) =
          ambientHermitian S := by
  unfold ambientHermitian
  refine ⟨isHermitian_hermitianExt hS.1 hS.2.1.1 hS.2.1.2, ?_, fun a =>
    (unitaryEmbed_preserves_hermitianExt_iff hS.2.2.1.1 S.skewForm (S.orbitMat a)).mpr
      (hS.2.2.2 a)⟩
  rw [det_hermitianExt]
  exact mul_ne_zero (mul_ne_zero hS.2.2.1.2.1 (pow_ne_zero n hS.2.2.1.1)) hS.2.2.1.2.2.ne_zero

/-- Forward `K`-linear theta lift `θ_Θ : (Fin m → K) →ₗ[K] (Fin m → K)` from `U(W)` to `U(V)`. -/
@[expose] def thetaLiftLin {n m : ℕ} {K : Type*} [CommSemiring K]
    (S : UnitarySeesaw n m K) : (Fin m → K) →ₗ[K] (Fin m → K) where
  toFun φ₁ b := ∑ a : Fin m, S.thetaKernel a b * φ₁ a
  map_add' _ _ := by ext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Dual `K`-linear Weil–Jacobi series operator `θ_Θ^* : (Fin m → K) →ₗ[K] (Fin m → K)`. -/
@[expose] def dualThetaLin {n m : ℕ} {K : Type*} [CommSemiring K]
    (S : UnitarySeesaw n m K) : (Fin m → K) →ₗ[K] (Fin m → K) where
  toFun φ₂ a := ∑ b : Fin m, S.thetaKernel a b * φ₂ b
  map_add' _ _ := by ext a; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Codimension-one Bessel period pairing `P_Bessel(θ_Θ(φ₁), φ₂)`. -/
@[expose] def besselPeriod {n m : ℕ} {K : Type*} [CommSemiring K]
    (S : UnitarySeesaw n m K) (φ₁ φ₂ : Fin m → K) : K := ∑ b : Fin m, thetaLiftLin S φ₁ b * φ₂ b
/-- Equal-rank Fourier–Jacobi period pairing `P_FJ(φ₁, φ₂, Θ)`. -/
@[expose] def fjPeriod {n m : ℕ} {K : Type*} [CommSemiring K]
    (S : UnitarySeesaw n m K) (φ₁ φ₂ : Fin m → K) : K := ∑ a : Fin m, φ₁ a * dualThetaLin S φ₂ a

/-- **Unitary Seesaw Reciprocity Identity**:
`besselPeriod S φ₁ φ₂ = fjPeriod S φ₁ φ₂` over any commutative semiring `K`. -/
theorem besselPeriod_eq_fjPeriod {n m : ℕ} {K : Type*} [CommSemiring K]
    (S : UnitarySeesaw n m K) (φ₁ φ₂ : Fin m → K) :
    besselPeriod S φ₁ φ₂ = fjPeriod S φ₁ φ₂ := by
  unfold besselPeriod fjPeriod thetaLiftLin dualThetaLin
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Diagonal kernel specialization reducing `fjPeriod` to `∑ a, φ₁ a * φ₂ a * θ_φ a`. -/
theorem fjPeriod_of_diagonal_kernel {n m : ℕ} {K : Type*} [CommSemiring K]
    (S : UnitarySeesaw n m K) (θφ : Fin m → K)
    (hdiag : ∀ a b : Fin m, S.thetaKernel a b = if a = b then θφ a else 0)
    (φ₁ φ₂ : Fin m → K) :
    fjPeriod S φ₁ φ₂ = ∑ a : Fin m, φ₁ a * φ₂ a * θφ a := by
  unfold fjPeriod dualThetaLin; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinner : (∑ b : Fin m, S.thetaKernel a b * φ₂ b) = θφ a * φ₂ a := by simp [hdiag]
  rw [hinner]; ring

/-! #### Global Algebraic Euler-Period Factorization and Inflation Invariance -/

/-- Global Fourier–Jacobi period data over place index type `ι` and rank `n`. -/
structure GlobalPeriod (ι : Type*) (n : ℕ) where
  /-- Arthur packet size exponent `β` governing the dyadic factor `2^{-β}`. -/
  arthurExp : ℕ
  /-- Global root number `ε(1/2)` of the conjugate-self-dual Rankin–Selberg product. -/
  rootSign : ℂ
  /-- Finite set `S` containing all archimedean and ramified places. -/
  ramifiedSet : Finset ι
  /-- Partial unitary motive product `Δ_{U_{n+1}}^S` outside `ramifiedSet`. -/
  partialUnitary : ℂ
  /-- Partial central Rankin–Selberg `L`-value `L^S(1/2, ...)` outside `ramifiedSet`. -/
  partialCentralL : ℂ
  /-- Partial adjoint `L`-value `L^S(1, π₁, Ad)` outside `ramifiedSet`. -/
  partialAdjointLeft : ℂ
  /-- Partial adjoint `L`-value `L^S(1, π₂, Ad)` outside `ramifiedSet`. -/
  partialAdjointRight : ℂ
  /-- Family of unramified local Satake parameter tuples indexed by places `v : ι`. -/
  localSatake : ι → UnramifiedSatake n
  /-- Family of normalized local Fourier–Jacobi period values `α_v^{FJ, ♮}`. -/
  localNormFJ : ι → ℂ

/-- Admissibility of global Fourier–Jacobi period data outside `ramifiedSet`. -/
@[expose] def IsUnramifiedOutside {ι : Type*} {n : ℕ} (G : GlobalPeriod ι n) : Prop :=
  (G.rootSign = 1 ∨ G.rootSign = -1) ∧
    (G.partialUnitary ≠ 0 ∧ G.partialAdjointLeft ≠ 0 ∧ G.partialAdjointRight ≠ 0) ∧
    (∀ v : ι, v ∉ G.ramifiedSet → IsTemperedSatake (G.localSatake v)) ∧
    ∀ v : ι, v ∉ G.ramifiedSet → G.localNormFJ v = 1

/-- Characteristic-zero algebraic global Euler-period RHS over `[Field K]`. -/
@[expose] def algebraicPeriodRHS {ι : Type*} {K : Type*} [Field K]
    (β : ℕ) (Δ Lc Lad₁ Lad₂ : K) (S : Finset ι) (αLoc : ι → K) : K :=
  (2 : K)⁻¹ ^ β * ((Δ * Lc) / (Lad₁ * Lad₂)) * ∏ v ∈ S, αLoc v

/-- Nonvanishing of the dyadic Arthur packet factor `(2 : K)⁻¹ ^ β` in characteristic zero. -/
theorem two_inv_pow_ne_zero {K : Type*} [Field K] [CharZero K] (β : ℕ) : (2 : K)⁻¹ ^ β ≠ 0 :=
  pow_ne_zero β (inv_ne_zero two_ne_zero)

/-- Characteristic-zero nonvanishing equivalence for `algebraicPeriodRHS` over `[Field K]`. -/
theorem algebraicPeriodRHS_ne_zero_iff {ι : Type*} {K : Type*} [Field K] [CharZero K]
    (β : ℕ) {Δ Lc Lad₁ Lad₂ : K} (hΔ : Δ ≠ 0) (hLad₁ : Lad₁ ≠ 0) (hLad₂ : Lad₂ ≠ 0)
    (S : Finset ι) (αLoc : ι → K) :
    algebraicPeriodRHS β Δ Lc Lad₁ Lad₂ S αLoc ≠ 0 ↔ Lc ≠ 0 ∧ ∀ v ∈ S, αLoc v ≠ 0 := by
  unfold algebraicPeriodRHS
  have h2 : (2 : K)⁻¹ ^ β ≠ 0 := two_inv_pow_ne_zero β
  have hden : Lad₁ * Lad₂ ≠ 0 := mul_ne_zero hLad₁ hLad₂
  constructor
  · intro hne
    have hdiv : (Δ * Lc) / (Lad₁ * Lad₂) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hnum : Δ * Lc ≠ 0 := fun h0 => by rw [h0, zero_div] at hdiv; exact hdiv rfl
    exact ⟨right_ne_zero_of_mul hnum,
      fun v hv => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) v hv⟩
  · rintro ⟨hLc, hα⟩
    exact mul_ne_zero (mul_ne_zero h2 (div_ne_zero (mul_ne_zero hΔ hLc) hden))
      (Finset.prod_ne_zero_iff.mpr hα)

/-- Complex global Euler-period right-hand side on `GlobalPeriod ι n`. -/
@[expose] noncomputable def globalPeriodRHS {ι : Type*} {n : ℕ} (G : GlobalPeriod ι n) : ℂ :=
  algebraicPeriodRHS G.arthurExp G.partialUnitary G.partialCentralL
    G.partialAdjointLeft G.partialAdjointRight G.ramifiedSet G.localNormFJ

/-- **Algebraic Seesaw-to-Fourier–Jacobi Cancellation Bridge**:
Combining unitary seesaw reciprocity `besselPeriod = fjPeriod` with Rallis auxiliary-factor
cancellation yields `normSq (fjPeriod S φ₁ φ₂)` equal to `globalPeriodRHS G`. -/
theorem seesaw_bessel_to_fj_global {ι : Type*} {n m : ℕ}
    (S : UnitarySeesaw n m ℂ) (φ₁ φ₂ : Fin m → ℂ) (G : GlobalPeriod ι n)
    (Laux Lrallis : ℂ) (hLaux : Laux ≠ 0) (hLrallis : Lrallis ≠ 0)
    (hAd₁ : G.partialAdjointLeft ≠ 0) (hAd₂ : G.partialAdjointRight ≠ 0)
    (hBesselRallis :
      ((Complex.normSq (besselPeriod S φ₁ φ₂) : ℝ) : ℂ) =
        (2 : ℂ)⁻¹ ^ G.arthurExp *
          ((G.partialUnitary * (G.partialCentralL * Laux)) /
            ((G.partialAdjointLeft * Lrallis) * G.partialAdjointRight)) *
          (Lrallis / Laux) * ∏ v ∈ G.ramifiedSet, G.localNormFJ v) :
    ((Complex.normSq (fjPeriod S φ₁ φ₂) : ℝ) : ℂ) = globalPeriodRHS G := by
  rw [← besselPeriod_eq_fjPeriod S φ₁ φ₂, hBesselRallis]
  unfold globalPeriodRHS algebraicPeriodRHS; field_simp [hLaux, hLrallis, hAd₁, hAd₂]

/-- **Global Nonvanishing Equivalence**:
Whenever `normSq (fjPeriod S φ₁ φ₂) = globalPeriodRHS G` on an admissible `GlobalPeriod`,
`fjPeriod S φ₁ φ₂ ≠ 0` iff `G.partialCentralL ≠ 0` and every `G.localNormFJ v ≠ 0` (`v ∈ S`). -/
theorem fjPeriod_ne_zero_iff_centralL_and_local {ι : Type*} {n m : ℕ}
    (S : UnitarySeesaw n m ℂ) (φ₁ φ₂ : Fin m → ℂ) {G : GlobalPeriod ι n}
    (hG : IsUnramifiedOutside G)
    (hId : ((Complex.normSq (fjPeriod S φ₁ φ₂) : ℝ) : ℂ) = globalPeriodRHS G) :
    fjPeriod S φ₁ φ₂ ≠ 0 ↔
      G.partialCentralL ≠ 0 ∧ ∀ v ∈ G.ramifiedSet, G.localNormFJ v ≠ 0 := by
  have hsq_iff : fjPeriod S φ₁ φ₂ ≠ 0 ↔ ((Complex.normSq (fjPeriod S φ₁ φ₂) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact not_congr Complex.normSq_eq_zero.symm
  rw [hsq_iff, hId]
  exact algebraicPeriodRHS_ne_zero_iff G.arthurExp hG.2.1.1 hG.2.1.2.1 hG.2.1.2.2
    G.ramifiedSet G.localNormFJ

/-- **Finite-Set Inflation Invariance (`S ⊆ S'`) for Normalized Local Products**:
Replacing `G.ramifiedSet` by any superset `S'` preserves `globalPeriodRHS G` and `HasProd`. -/
theorem globalPeriodRHS_subset_invariant {ι : Type*} {n : ℕ}
    {G : GlobalPeriod ι n} (hG : IsUnramifiedOutside G)
    {S' : Finset ι} (hsub : G.ramifiedSet ⊆ S') :
    (∏ v ∈ S', G.localNormFJ v) = (∏ v ∈ G.ramifiedSet, G.localNormFJ v) ∧
      algebraicPeriodRHS G.arthurExp G.partialUnitary G.partialCentralL
        G.partialAdjointLeft G.partialAdjointRight S' G.localNormFJ = globalPeriodRHS G ∧
      HasProd G.localNormFJ (∏ v ∈ G.ramifiedSet, G.localNormFJ v) := by
  have hprod_eq := (Finset.prod_subset hsub fun v _ hv => hG.2.2.2 v hv).symm
  refine ⟨hprod_eq, ?_, (hasProd_eq_prod_outside_finset G.ramifiedSet G.localNormFJ hG.2.2.2).1⟩
  unfold globalPeriodRHS algebraicPeriodRHS; rw [hprod_eq]

/-- **Simultaneous Partial-`L^S` Inflation Invariance (`S ⊆ S'`)**:
Stripping local Euler factors over `S' \ S` from partial global Euler products while multiplying
by `tamagawaEulerRatio (G.localSatake v)` over `v ∈ S' \ S` preserves `globalPeriodRHS G`. -/
theorem partialEuler_inflation_invariant {ι : Type*} [DecidableEq ι] {n : ℕ}
    {G : GlobalPeriod ι n} (hG : IsUnramifiedOutside G)
    {S' : Finset ι} (hsub : G.ramifiedSet ⊆ S') :
    algebraicPeriodRHS G.arthurExp
      (G.partialUnitary / ∏ v ∈ S' \ G.ramifiedSet, unitaryFactor (G.localSatake v))
      (G.partialCentralL / ∏ v ∈ S' \ G.ramifiedSet, rankinSelbergFactor (G.localSatake v))
      (G.partialAdjointLeft / ∏ v ∈ S' \ G.ramifiedSet,
        adjointFactor (G.localSatake v).satakeLeft
          (G.localSatake v).quadSign (G.localSatake v).residueCard)
      (G.partialAdjointRight / ∏ v ∈ S' \ G.ramifiedSet,
        adjointFactor (G.localSatake v).satakeRight
          (G.localSatake v).quadSign (G.localSatake v).residueCard)
      S' (fun v => if v ∈ G.ramifiedSet then G.localNormFJ v
        else tamagawaEulerRatio (G.localSatake v)) = globalPeriodRHS G := by
  have htemp : ∀ v ∈ S' \ G.ramifiedSet, IsTemperedSatake (G.localSatake v) :=
    fun v hv => hG.2.2.1 v (Finset.mem_sdiff.mp hv).2
  have hu_ne : (∏ v ∈ S' \ G.ramifiedSet, unitaryFactor (G.localSatake v)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv =>
      (unitaryFactor_pos_and_ne_zero (htemp v hv).1 (htemp v hv).2.1).2.2
  have hrs_ne : (∏ v ∈ S' \ G.ramifiedSet, rankinSelbergFactor (G.localSatake v)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv => (rankinSelberg_tempered_ne_zero (htemp v hv)).2
  have h1_ne : (∏ v ∈ S' \ G.ramifiedSet, adjointFactor (G.localSatake v).satakeLeft
      (G.localSatake v).quadSign (G.localSatake v).residueCard) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv => (adjointFactor_tempered_pos (htemp v hv).1
      (htemp v hv).2.1 (fun i => ((htemp v hv).2.2.1 i).1)
      (fun h => ((htemp v hv).2.2.2.2 h).1)).2.2
  have h2_ne : (∏ v ∈ S' \ G.ramifiedSet, adjointFactor (G.localSatake v).satakeRight
      (G.localSatake v).quadSign (G.localSatake v).residueCard) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv => (adjointFactor_tempered_pos (htemp v hv).1
      (htemp v hv).2.1 (fun i => ((htemp v hv).2.2.1 i).2)
      (fun h => ((htemp v hv).2.2.2.2 h).2.1)).2.2
  have hsplit : (∏ v ∈ S', if v ∈ G.ramifiedSet then G.localNormFJ v
        else tamagawaEulerRatio (G.localSatake v)) = (∏ v ∈ G.ramifiedSet, G.localNormFJ v) *
          ∏ v ∈ S' \ G.ramifiedSet, tamagawaEulerRatio (G.localSatake v) := by
    rw [← Finset.prod_sdiff hsub, mul_comm]; congr 1
    · exact Finset.prod_congr rfl fun v hv => by simp [hv]
    · exact Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
  have htam : (∏ v ∈ S' \ G.ramifiedSet, tamagawaEulerRatio (G.localSatake v)) =
      ((∏ v ∈ S' \ G.ramifiedSet, unitaryFactor (G.localSatake v)) *
        (∏ v ∈ S' \ G.ramifiedSet, rankinSelbergFactor (G.localSatake v))) /
      ((∏ v ∈ S' \ G.ramifiedSet, adjointFactor (G.localSatake v).satakeLeft
          (G.localSatake v).quadSign (G.localSatake v).residueCard) *
        (∏ v ∈ S' \ G.ramifiedSet, adjointFactor (G.localSatake v).satakeRight
          (G.localSatake v).quadSign (G.localSatake v).residueCard)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun v hv => tamagawaEulerRatio_eq_ratio (htemp v hv)
  unfold globalPeriodRHS algebraicPeriodRHS; rw [hsplit, htam]
  have hAdL := hG.2.1.2.1; have hAdR := hG.2.1.2.2
  field_simp [hu_ne, hrs_ne, h1_ne, h2_ne, hAdL, hAdR]

/-! ### Part 4: Concrete Ground Realizations (`Fin 2` and `Fin 3`) and Sharpness Theorems -/

private theorem norm_pythagorean_unit {a b c : ℝ} (hc : 0 < c) (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I) / (c : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hsq : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = c ^ 2 := by
    have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
    have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    rw [Complex.normSq_apply, hre, him]; nlinarith
  rw [Complex.norm_def, hsq, Real.sqrt_sq hc.le, div_self (ne_of_gt hc)]

private theorem inv_pythagorean_unit {a b c : ℝ} (hc : 0 < c) (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    (((a : ℂ) + (b : ℂ) * Complex.I) / (c : ℂ))⁻¹ =
      ((a : ℂ) + (-b : ℂ) * Complex.I) / (c : ℂ) := by
  rw [inv_eq_star_of_norm_eq_one (norm_pythagorean_unit hc hpyth)]; simp [RCLike.star_def]

/-- Concrete rank-`2` inert conjugate-self-dual Satake parameter at `q = 3` (`η = -1`). -/
@[expose] noncomputable def inertSatake : UnramifiedSatake 2 where
  residueCard := 3; quadSign := -1
  satakeLeft := ![((3 : ℂ) + (4 : ℂ) * Complex.I) / (5 : ℂ),
    ((3 : ℂ) + (-4 : ℂ) * Complex.I) / (5 : ℂ)]
  satakeRight := ![((5 : ℂ) + (12 : ℂ) * Complex.I) / (13 : ℂ),
    ((5 : ℂ) + (-12 : ℂ) * Complex.I) / (13 : ℂ)]
  conjSympVal := -1
/-- Concrete rank-`3` split Satake parameter at prime `q = 5` (`η = 1`) on `Fin 3`. -/
@[expose] noncomputable def splitSatake : UnramifiedSatake 3 where
  residueCard := 5; quadSign := 1
  satakeLeft := ![((3 : ℂ) + (4 : ℂ) * Complex.I) / (5 : ℂ),
    ((5 : ℂ) + (-12 : ℂ) * Complex.I) / (13 : ℂ), -Complex.I]
  satakeRight := ![((8 : ℂ) + (15 : ℂ) * Complex.I) / (17 : ℂ),
    ((4 : ℂ) + (3 : ℂ) * Complex.I) / (5 : ℂ), 1]
  conjSympVal := ((3 : ℂ) + (-4 : ℂ) * Complex.I) / (5 : ℂ)

/-- Ground temperedness producer for `inertSatake`. -/
theorem inertSatake_tempered : IsTemperedSatake inertSatake := by
  refine ⟨by norm_num [inertSatake], Or.inr rfl, fun i => ?_, by simp [inertSatake], fun _ => ?_⟩
  · fin_cases i
    · exact ⟨by simpa [inertSatake] using
        norm_pythagorean_unit (a := 3) (b := 4) (c := 5) (by norm_num) (by norm_num),
        by simpa [inertSatake] using
        norm_pythagorean_unit (a := 5) (b := 12) (c := 13) (by norm_num) (by norm_num)⟩
    · exact ⟨by simpa [inertSatake] using
        norm_pythagorean_unit (a := 3) (b := -4) (c := 5) (by norm_num) (by norm_num),
        by simpa [inertSatake] using
        norm_pythagorean_unit (a := 5) (b := -12) (c := 13) (by norm_num) (by norm_num)⟩
  · refine ⟨fun i => ?_, fun i => ?_, Or.inr rfl⟩
    · fin_cases i
      · simpa [inertSatake] using
          (inv_pythagorean_unit (a := 3) (b := 4) (c := 5) (by norm_num) (by norm_num)).symm
      · simpa [inertSatake] using
          (inv_pythagorean_unit (a := 3) (b := -4) (c := 5) (by norm_num) (by norm_num)).symm
    · fin_cases i
      · simpa [inertSatake] using
          (inv_pythagorean_unit (a := 5) (b := 12) (c := 13) (by norm_num) (by norm_num)).symm
      · simpa [inertSatake] using
          (inv_pythagorean_unit (a := 5) (b := -12) (c := 13) (by norm_num) (by norm_num)).symm
/-- Ground nonvanishing producer for `inertSatake`. -/
theorem inertSatake_nonzero : IsNonzeroSatake inertSatake :=
  isNonzeroSatake_of_tempered inertSatake_tempered

/-- Ground temperedness producer for `splitSatake`. -/
theorem splitSatake_tempered : IsTemperedSatake splitSatake := by
  refine ⟨by norm_num [splitSatake], Or.inl rfl, fun i => ?_,
    by simpa [splitSatake] using
      norm_pythagorean_unit (a := 3) (b := -4) (c := 5) (by norm_num) (by norm_num),
    fun h => by simp only [splitSatake] at h; norm_num at h⟩
  fin_cases i
  · exact ⟨by simpa [splitSatake] using
      norm_pythagorean_unit (a := 3) (b := 4) (c := 5) (by norm_num) (by norm_num),
      by simpa [splitSatake] using
      norm_pythagorean_unit (a := 8) (b := 15) (c := 17) (by norm_num) (by norm_num)⟩
  · exact ⟨by simpa [splitSatake] using
      norm_pythagorean_unit (a := 5) (b := -12) (c := 13) (by norm_num) (by norm_num),
      by simpa [splitSatake] using
      norm_pythagorean_unit (a := 4) (b := 3) (c := 5) (by norm_num) (by norm_num)⟩
  · exact ⟨by simp [splitSatake], by simp [splitSatake]⟩
/-- Ground nonvanishing producer for `splitSatake`. -/
theorem splitSatake_nonzero : IsNonzeroSatake splitSatake :=
  isNonzeroSatake_of_tempered splitSatake_tempered

/-- Exact closed ground evaluation of `inertSatake`, including `unitaryFactor = 729 / 896`
and strict positivity of `unramifiedEulerRatio`. -/
theorem inertSatake_ground_eval :
    conjSelfDual inertSatake.satakeLeft (0, 0) ≠ conjSelfDual inertSatake.satakeLeft (1, 0) ∧
      Polynomial.eval 0 (rankinSelbergPoly inertSatake.satakeLeft
        inertSatake.satakeRight inertSatake.conjSympVal inertSatake.quadSign) = 1 ∧
      unitaryFactor inertSatake = (729 : ℂ) / 896 ∧
      0 < (unramifiedEulerRatio inertSatake).re := by
  refine ⟨?_, ?_, ?_, (unramifiedEulerRatio_tempered_pos inertSatake_tempered).2.1⟩
  · intro heq
    have hinv : conjSelfDual inertSatake.satakeLeft (1, 0) =
        ((3 : ℂ) + (-4 : ℂ) * Complex.I) / 5 := by
      simpa [inertSatake] using
        inv_pythagorean_unit (a := 3) (b := 4) (c := 5) (by norm_num) (by norm_num)
    rw [conjSelfDual_zero, hinv] at heq
    have him := congrArg Complex.im heq; norm_num [inertSatake] at him
  · unfold rankinSelbergPoly
    have hηne : inertSatake.quadSign ≠ 1 := by norm_num [inertSatake]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hηne), Polynomial.eval_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_one fun j _ => by simp
  · unfold unitaryFactor; rw [unitaryInvAt_eq_prod, Fin.prod_univ_three]
    simp only [inertSatake, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num

/-- Closed ground theorem exercising `adjointPoly`, `eulerDenomInv`, `eulerMode`, and
`tamagawaEulerRatio` on `splitSatake`. -/
theorem splitSatake_ground_eval :
    Polynomial.eval 0 (adjointPoly splitSatake.satakeLeft 1) = 1 ∧
      eulerDenomInv splitSatake ≠ 0 ∧ eulerMode (splitSatake.satakeLeft 0) 0 = 1 ∧
      tamagawaEulerRatio splitSatake ≠ 0 := by
  obtain ⟨_, _, hu_ne⟩ := unitaryFactor_pos_and_ne_zero
    splitSatake_tempered.1 splitSatake_tempered.2.1
  obtain ⟨_, _, hur_ne⟩ := unramifiedEulerRatio_tempered_pos splitSatake_tempered
  refine ⟨?_, eulerDenomInv_tempered_ne_zero splitSatake_tempered, eulerMode_zero _, ?_⟩
  · unfold adjointPoly; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Polynomial.eval_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_one fun j _ => by simp
  · unfold tamagawaEulerRatio; exact mul_ne_zero (pow_ne_zero 2 hu_ne) hur_ne

/-- Closed ground evaluation of `unitaryPoly`, `unitaryInvAt`, `adjointInv`, and `adjointFactor`
on `inertSatake`. -/
theorem inertSatake_factors_ground :
    Polynomial.eval 1 (unitaryPoly 2 (-1) 3) = (896 : ℂ) / 729 ∧
      unitaryInvAt 2 (-1) 3 1 = (896 : ℂ) / 729 ∧
      0 < (adjointInv inertSatake.satakeLeft (-1) 3).re ∧
      0 < (adjointFactor inertSatake.satakeRight (-1) 3).re := by
  have hinv : unitaryInvAt 2 (-1) 3 1 = (896 : ℂ) / 729 := by
    rw [unitaryInvAt_eq_prod, Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
  exact ⟨hinv, hinv,
    (adjointInv_tempered_real_pos (by norm_num) (Or.inr rfl)
      (fun i => (inertSatake_tempered.2.2.1 i).1)
      (fun h => (inertSatake_tempered.2.2.2.2 h).1)).2,
    (adjointFactor_tempered_pos (by norm_num) (Or.inr rfl)
      (fun i => (inertSatake_tempered.2.2.1 i).2)
      (fun h => (inertSatake_tempered.2.2.2.2 h).2.1)).2.1⟩

/-- Concrete rank-`2` complex unitary seesaw on `Fin 2` with non-scalar symplectic-unitary
matrices `[[1, 1], [0, 1]]` and `[[2, 1], [1, 1]]` preserving `J₂ = [[0, 1], [-1, 0]]`. -/
@[expose] def rankTwoSeesaw : UnitarySeesaw 2 2 ℂ :=
  { skewForm := Matrix.of ![![0, (1 : ℂ)], ![(-1 : ℂ), 0]], skewUnit := Complex.I, lineCoeff := 2,
    orbitMat := ![Matrix.of ![![(1 : ℂ), 1], ![0, 1]], Matrix.of ![![(2 : ℂ), 1], ![1, 1]]],
    thetaKernel := Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 3]] }
/-- Concrete rank-`3` complex unitary seesaw on `Fin 3` with mixed hyperbolic-anisotropic
skew-Hermitian form `J₃ = diag([[0, 1], [-1, 0]], i)` and non-scalar complex isometries. -/
@[expose] def rankThreeSeesaw : UnitarySeesaw 3 2 ℂ :=
  { skewForm := Matrix.of ![![0, (1 : ℂ), 0], ![(-1 : ℂ), 0, 0], ![0, 0, Complex.I]],
    skewUnit := Complex.I, lineCoeff := 3,
    orbitMat := ![Matrix.of ![![(1 : ℂ), 1, 0], ![0, 1, 0], ![0, 0, 1]],
      Matrix.of ![![0, (-1 : ℂ), 0], ![(1 : ℂ), 0, 0], ![0, 0, Complex.I]]],
    thetaKernel := Matrix.of ![![(1 : ℂ) + Complex.I, 2], ![3, (1 : ℂ) - Complex.I]] }

/-- Ground producer proving `IsSkewSeesaw rankTwoSeesaw`. -/
theorem rankTwoSeesaw_skew : IsSkewSeesaw rankTwoSeesaw := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [rankTwoSeesaw],
    ⟨by simp [rankTwoSeesaw], by simp [rankTwoSeesaw]⟩,
    ⟨Complex.I_ne_zero, by norm_num [rankTwoSeesaw], ?_⟩, fun a => ?_⟩
  · have hdet : rankTwoSeesaw.skewForm.det = 1 := by
      rw [Matrix.det_fin_two]; norm_num [rankTwoSeesaw]
    rw [hdet]; exact isUnit_one
  · fin_cases a
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rankTwoSeesaw, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rankTwoSeesaw, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num

/-- Ground producer proving `IsSkewSeesaw rankThreeSeesaw`. -/
theorem rankThreeSeesaw_skew : IsSkewSeesaw rankThreeSeesaw := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [rankThreeSeesaw],
    ⟨by simp [rankThreeSeesaw], by simp [rankThreeSeesaw]⟩,
    ⟨Complex.I_ne_zero, by norm_num [rankThreeSeesaw], ?_⟩, fun a => ?_⟩
  · rw [show rankThreeSeesaw.skewForm.det = Complex.I by
      rw [Matrix.det_fin_three]; simp [rankThreeSeesaw]]
    exact Complex.I_ne_zero.isUnit
  · fin_cases a <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [rankThreeSeesaw, Matrix.mul_apply, Fin.sum_univ_three])

/-- Closed ground evaluation of `rankTwoSeesaw`: ambient determinant `-2`, `unitaryEmbed`
determinant `1`, and explicit seesaw period value `1 + 4i`. -/
theorem rankTwoSeesaw_ground_eval :
    (unitaryEmbed (rankTwoSeesaw.orbitMat 0)).det = 1 ∧
      (ambientHermitian rankTwoSeesaw).det = -2 ∧
      besselPeriod rankTwoSeesaw ![(1 : ℂ), 2] ![(1 : ℂ), Complex.I] = 1 + 4 * Complex.I ∧
      fjPeriod rankTwoSeesaw ![(1 : ℂ), 2] ![(1 : ℂ), Complex.I] = 1 + 4 * Complex.I := by
  have hbessel :
      besselPeriod rankTwoSeesaw ![(1 : ℂ), 2] ![(1 : ℂ), Complex.I] = 1 + 4 * Complex.I := by
    unfold besselPeriod thetaLiftLin; simp only [LinearMap.coe_mk, AddHom.coe_mk,
      Fin.sum_univ_two, rankTwoSeesaw, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [Complex.I_sq]; ring
  refine ⟨?_, ?_, hbessel, ?_⟩
  · rw [det_unitaryEmbed, Matrix.det_fin_two]; norm_num [rankTwoSeesaw]
  · unfold ambientHermitian; rw [det_hermitianExt, Matrix.det_fin_two]; norm_num [rankTwoSeesaw]
  · rw [← besselPeriod_eq_fjPeriod]; exact hbessel

/-- Closed ground evaluation of `hermitianExt`, `thetaLiftLin`, and `dualThetaLin` on
`rankTwoSeesaw`. -/
theorem rankTwoSeesaw_operators_ground :
    hermitianExt Complex.I (2 : ℂ) rankTwoSeesaw.skewForm = ambientHermitian rankTwoSeesaw ∧
      thetaLiftLin rankTwoSeesaw ![(1 : ℂ), 2] 0 = 2 - 2 * Complex.I ∧
      dualThetaLin rankTwoSeesaw ![(1 : ℂ), Complex.I] 0 = 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold thetaLiftLin; simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
      rankTwoSeesaw, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · unfold dualThetaLin; simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
      rankTwoSeesaw, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [Complex.I_sq]; ring

/-- Closed ground evaluation of `rankThreeSeesaw`: ambient `4 × 4` Hermitian determinant `3`,
Hermitian symmetry, and exact seesaw period value `15`. -/
theorem rankThreeSeesaw_ground_eval :
    rankThreeSeesaw.orbitMat 0 ≠ rankThreeSeesaw.orbitMat 1 ∧
      (ambientHermitian rankThreeSeesaw).det = 3 ∧
      (ambientHermitian rankThreeSeesaw).IsHermitian ∧
      fjPeriod rankThreeSeesaw ![(2 : ℂ), 1] ![(1 : ℂ), 2] = 15 := by
  obtain ⟨hherm, _, _⟩ := ambientHermitian_properties rankThreeSeesaw_skew
  refine ⟨fun heq => by have h00 := congrFun (congrFun heq 0) 0
                        norm_num [rankThreeSeesaw] at h00, ?_, hherm, ?_⟩
  · unfold ambientHermitian
    rw [det_hermitianExt, show rankThreeSeesaw.skewForm.det = Complex.I by
      rw [Matrix.det_fin_three]; simp [rankThreeSeesaw]]
    simp only [rankThreeSeesaw]; ring_nf
    rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  · unfold fjPeriod dualThetaLin; simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
      rankThreeSeesaw, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Concrete rank-`2` global period realization over `ℕ` with ramified set `{0, 1}`. -/
@[expose] noncomputable def inertPeriod : GlobalPeriod ℕ 2 :=
  { arthurExp := 1, rootSign := 1, ramifiedSet := {0, 1},
    partialUnitary := 4, partialCentralL := 6, partialAdjointLeft := 3, partialAdjointRight := 5,
    localSatake := fun v => { inertSatake with residueCard := (v : ℝ) + 3 },
    localNormFJ := fun v => if v = 0 then (3 : ℂ) / 4 else if v = 1 then (5 : ℂ) / 6 else 1 }
/-- Concrete rank-`3` global period realization over `Fin 3` with ramified singleton `{0}`. -/
@[expose] noncomputable def splitPeriod : GlobalPeriod (Fin 3) 3 :=
  { arthurExp := 2, rootSign := 1, ramifiedSet := {0},
    partialUnitary := 8, partialCentralL := 9, partialAdjointLeft := 2, partialAdjointRight := 3,
    localSatake := fun i => { splitSatake with residueCard := 2 * (i.val : ℝ) + 3 },
    localNormFJ := fun i => if i = 0 then (2 : ℂ) / 3 else 1 }

/-- Ground producer proving `IsUnramifiedOutside inertPeriod`. -/
theorem inertPeriod_admissible : IsUnramifiedOutside inertPeriod := by
  have h2 := inertSatake_tempered
  refine ⟨Or.inl rfl, ⟨by norm_num [inertPeriod], by norm_num [inertPeriod],
    by norm_num [inertPeriod]⟩, ?_, fun v hv => ?_⟩
  · intro v _; refine ⟨?_, Or.inr rfl, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
    simp only [inertPeriod]; linarith [Nat.cast_nonneg (α := ℝ) v]
  · have hv0 : v ≠ 0 := fun h => hv (by simp [inertPeriod, h])
    have hv1 : v ≠ 1 := fun h => hv (by simp [inertPeriod, h])
    simp [inertPeriod, hv0, hv1]
/-- Ground producer proving `IsUnramifiedOutside splitPeriod`. -/
theorem splitPeriod_admissible : IsUnramifiedOutside splitPeriod := by
  have h3 := splitSatake_tempered
  refine ⟨Or.inl rfl, ⟨by norm_num [splitPeriod], by norm_num [splitPeriod],
    by norm_num [splitPeriod]⟩, ?_, fun i hi => ?_⟩
  · intro i _; refine ⟨?_, Or.inl rfl, h3.2.2.1, h3.2.2.2.1,
      fun h => by simp only [splitPeriod, splitSatake] at h; norm_num at h⟩
    simp only [splitPeriod]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · have hi0 : i ≠ 0 := fun h => hi (by simp [splitPeriod, h]); simp [splitPeriod, hi0]

/-- Closed ground evaluation of `inertPeriod` over `ℚ` and `ℂ`. -/
theorem inertPeriod_ground_eval :
    (inertPeriod.localSatake 0).residueCard ≠ (inertPeriod.localSatake 1).residueCard ∧
      algebraicPeriodRHS 1 (4 : ℚ) 6 3 5 ({0, 1} : Finset ℕ)
        (fun v => if v = 0 then 3 / 4 else 5 / 6) = 1 / 2 ∧
      globalPeriodRHS inertPeriod = (1 : ℂ) / 2 ∧
      HasProd inertPeriod.localNormFJ ((5 : ℂ) / 8) := by
  have hprod : (∏ v ∈ inertPeriod.ramifiedSet, inertPeriod.localNormFJ v) = (5 : ℂ) / 8 := by
    have hset : inertPeriod.ramifiedSet = ({0, 1} : Finset ℕ) := rfl
    rw [hset, Finset.prod_pair zero_ne_one]; norm_num [inertPeriod]
  have hhas := (globalPeriodRHS_subset_invariant inertPeriod_admissible
    (Finset.Subset.refl _)).2.2
  refine ⟨by norm_num [inertPeriod], ?_, ?_, ?_⟩
  · unfold algebraicPeriodRHS; rw [Finset.prod_pair zero_ne_one]; norm_num
  · unfold globalPeriodRHS algebraicPeriodRHS; rw [hprod]; norm_num [inertPeriod]
  · rwa [hprod] at hhas
/-- Closed ground evaluation of `splitPeriod`: distinct residue cardinalities,
exact global RHS value `2`, and inflation invariance from `{0}` to `Finset.univ`. -/
theorem splitPeriod_ground_eval :
    (splitPeriod.localSatake 0).residueCard ≠ (splitPeriod.localSatake 2).residueCard ∧
      splitPeriod.localNormFJ 0 ≠ splitPeriod.localNormFJ 1 ∧
      globalPeriodRHS splitPeriod = 2 ∧
      (∏ i ∈ (Finset.univ : Finset (Fin 3)), splitPeriod.localNormFJ i) = (2 : ℂ) / 3 := by
  have hinv := (globalPeriodRHS_subset_invariant splitPeriod_admissible
    (Finset.subset_univ _)).1
  have hprod : (∏ i ∈ splitPeriod.ramifiedSet, splitPeriod.localNormFJ i) = (2 : ℂ) / 3 := by
    have hset : splitPeriod.ramifiedSet = ({0} : Finset (Fin 3)) := rfl
    rw [hset, Finset.prod_singleton]; norm_num [splitPeriod]
  have hn1 : splitPeriod.localNormFJ 1 = 1 := splitPeriod_admissible.2.2.2 1 (by decide)
  refine ⟨by norm_num [splitPeriod], ?_, ?_, ?_⟩
  · rw [hn1]; norm_num [splitPeriod]
  · unfold globalPeriodRHS algebraicPeriodRHS; rw [hprod]; norm_num [splitPeriod]
  · rw [hinv, hprod]

/-! #### Sharpness and Counterexample Theorems -/

/-- **Sharpness 1 (Degenerate Residue Cardinality `q = 1` Kills the Unitary Denominator)**:
For every `1 ≤ n` and `η ∈ {1, -1}`, `unitaryInvAt n η 1 1 = 0`. -/
theorem unitaryInvAt_eq_zero_at_q_one {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η = 1 ∨ η = -1) :
    unitaryInvAt n η 1 1 = 0 := by
  rw [unitaryInvAt_eq_prod]; apply Finset.prod_eq_zero (i := ⟨1, Nat.lt_succ_of_le hn⟩)
    (Finset.mem_univ _)
  have hsq : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  simp [hsq]

/-- **Sharpness 2 (Failure of `S ⊆ S'` Inflation Invariance Without `Δ_{U_{n+1}, v}`)**:
Omitting `unitaryFactor` from the normalizing denominator of `unramifiedEulerRatio` yields
`(unitaryFactor P)⁻¹ = 896 / 729 ≠ 1` at `inertSatake`, breaking inflation invariance. -/
theorem inflation_fails_without_unitaryFactor :
    (eulerDenom inertSatake / unitaryFactor inertSatake / rankinSelbergFactor inertSatake) *
        unramifiedEulerRatio inertSatake = (896 : ℂ) / 729 ∧
      (∏ v ∈ ({0, 1} : Finset ℕ),
          if v = 0 then (3 : ℂ) / 4
          else (eulerDenom inertSatake / unitaryFactor inertSatake /
            rankinSelbergFactor inertSatake) * unramifiedEulerRatio inertSatake) ≠
        ∏ v ∈ ({0} : Finset ℕ),
          if v = 0 then (3 : ℂ) / 4
          else (eulerDenom inertSatake / unitaryFactor inertSatake /
            rankinSelbergFactor inertSatake) * unramifiedEulerRatio inertSatake := by
  obtain ⟨_, _, hden_ne⟩ := eulerDenom_tempered_pos inertSatake_tempered
  obtain ⟨_, hrs_ne⟩ := rankinSelberg_tempered_ne_zero inertSatake_tempered
  have hu_val : unitaryFactor inertSatake = (729 : ℂ) / 896 := inertSatake_ground_eval.2.2.1
  have hu_ne : unitaryFactor inertSatake ≠ 0 := by rw [hu_val]; norm_num
  have hraw1 : (eulerDenom inertSatake / unitaryFactor inertSatake /
      rankinSelbergFactor inertSatake) * unramifiedEulerRatio inertSatake = (896 : ℂ) / 729 := by
    unfold unramifiedEulerRatio
    have hsimp : (eulerDenom inertSatake / unitaryFactor inertSatake /
        rankinSelbergFactor inertSatake) * (rankinSelbergFactor inertSatake /
        eulerDenom inertSatake) = (unitaryFactor inertSatake)⁻¹ := by
      field_simp [hden_ne, hrs_ne, hu_ne]
    rw [hsimp, hu_val]; norm_num
  refine ⟨hraw1, ?_⟩
  rw [Finset.prod_pair zero_ne_one, Finset.prod_singleton]
  simp only [↓reduceIte, one_ne_zero, hraw1]; norm_num

/-- **Sharpness 3 (Negative Root Number `ε(1/2) = -1` Forces Global Period Vanishing)**:
Over `[Field K] [CharZero K]`, `Lc = ε * Lc` with `ε = -1` forces `Lc = 0` and
`algebraicPeriodRHS = 0` even when every local normalized factor is nonzero. -/
theorem period_eq_zero_of_neg_rootSign {ι : Type*} {K : Type*} [Field K] [CharZero K]
    (β : ℕ) (Δ Lc Lad₁ Lad₂ ε : K) (S : Finset ι) (αLoc : ι → K)
    (hfe : Lc = ε * Lc) (hε : ε = -1) :
    Lc = 0 ∧ algebraicPeriodRHS β Δ Lc Lad₁ Lad₂ S αLoc = 0 ∧
      ∃ αPos : ι → K, (∀ v ∈ S, αPos v ≠ 0) ∧
        algebraicPeriodRHS β Δ Lc Lad₁ Lad₂ S αPos = 0 := by
  have h2Lc : (2 : K) * Lc = 0 := by rw [hε] at hfe; linear_combination hfe
  have hLc0 : Lc = 0 := (mul_eq_zero.mp h2Lc).resolve_left two_ne_zero
  have hrhs : ∀ f : ι → K, algebraicPeriodRHS β Δ Lc Lad₁ Lad₂ S f = 0 := fun f => by
    unfold algebraicPeriodRHS; rw [hLc0, mul_zero, zero_div, mul_zero, zero_mul]
  exact ⟨hLc0, hrhs αLoc, fun _ => 1, fun _ _ => one_ne_zero, hrhs _⟩

/-- Concrete non-tempered Satake parameter on `Fin 2` at `q = 4` (`1 < 4`) with `α₀ = 2 = √q`. -/
@[expose] def nontemperedPoleSatake : UnramifiedSatake 2 where
  residueCard := 4; quadSign := 1
  satakeLeft := ![(2 : ℂ), 3]; satakeRight := ![(1 : ℂ), 2]; conjSympVal := 1

/-- **Sharpness 4 (Central Pole Formation Off the Tempered Unit Circle)**:
Violating `‖α₀‖ = 1` at `q = 4` causes `rankinSelbergInv nontemperedPoleSatake = 0` at `s = 1/2`. -/
theorem nontemperedPoleSatake_rankinSelbergInv_eq_zero :
    IsNonzeroSatake nontemperedPoleSatake ∧ ¬IsTemperedSatake nontemperedPoleSatake ∧
      rankinSelbergInv nontemperedPoleSatake = 0 := by
  have hnz : IsNonzeroSatake nontemperedPoleSatake := by
    refine ⟨by norm_num [nontemperedPoleSatake], Or.inl rfl, fun i => ?_,
      by norm_num [nontemperedPoleSatake]⟩
    fin_cases i <;> exact ⟨by norm_num [nontemperedPoleSatake], by norm_num [nontemperedPoleSatake]⟩
  have hnot : ¬IsTemperedSatake nontemperedPoleSatake := by
    intro hT; have hn0 := (hT.2.2.1 0).1; norm_num [nontemperedPoleSatake] at hn0
  refine ⟨hnz, hnot, ?_⟩
  rw [rankinSelbergInv_split_eq_prod rfl]
  apply Finset.prod_eq_zero (i := (0 : Fin 2)) (Finset.mem_univ _)
  apply Finset.prod_eq_zero (i := (0 : Fin 2)) (Finset.mem_univ _)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [nontemperedPoleSatake, hsqrt4]
/-- Closed positive evaluation of `nontemperedPoleSatake` in the nonvanishing Satake regime with
central Rankin–Selberg inverse polynomial zero. -/
theorem nontemperedPoleSatake_pole_eval :
    IsNonzeroSatake nontemperedPoleSatake ∧ rankinSelbergInv nontemperedPoleSatake = 0 :=
  ⟨nontemperedPoleSatake_rankinSelbergInv_eq_zero.1,
    nontemperedPoleSatake_rankinSelbergInv_eq_zero.2.2⟩

end PaperLib.NumberTheory.Automorphic.SkewHermitianRatio
