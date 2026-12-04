module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Tactic

/-!
# Kuga-Sato Varieties, l-Adic Cohomology of Modular Curves, and Eichler-Shimura

This module develops the algebraic and cohomological foundations of the Kuga-Sato realization
of weight `k ≥ 2` modular forms and their attached `ℓ`-adic Galois representations:

1. **Universal elliptic families and Kuga-Sato fiber products**: an elliptic curve family over a
   base `Y`, the `r`-fold fiber product `KugaSatoFiber Y E π r` modeling `W_{k-2}` (`r = k - 2`),
   and the canonical permutation action of `Equiv.Perm (Fin r)`.
2. **Symmetric power local system**: the explicit `(r + 1) × (r + 1)` symmetric power
   representation `symPowerMatrix r` and group homomorphism
   `symPowerGL r : GL (Fin 2) R →* GL (Fin (r + 1)) R` modeling `Sym^{k-2} R^1 π_* ℚ_ℓ`,
   together with multiplicativity, trace, and determinant formulas.
3. **Parabolic group cohomology**: `1`-cocycles `Z^1(Γ, M)`, `1`-coboundaries `B^1(Γ, M)`,
   parabolic `1`-cocycles `Z^1_par(Γ, P, M)`, the parabolic cohomology quotient
   `H^1_par(Γ, P, M)`, and functoriality under `Γ`-equivariant linear maps.
4. **Eichler-Shimura relation and `ℓ`-adic Galois representations**: explicit Frobenius matrices
   in `GL (Fin 2) ℚ_[ℓ]`, the Eichler-Shimura congruence relation, `ModularGaloisRep` (with a
   concrete unramified realization), Chebyshev trace recurrence for symmetric powers, and the
   equivalence between the Ramanujan-Petersson bound and weight-`(k - 1)` purity.
-/

@[expose] public section

namespace PaperLib.NumberTheory.ModularForms.DeligneRamanujan.KugaSatoCohomology

open Polynomial Matrix

/-! ### Section 1: Elliptic Families and Kuga-Sato Fiber Products -/

/-- A family of elliptic curves parametrized by a base type `Y` over a commutative ring `R`. -/
structure EllipticFamily (Y : Type*) (R : Type*) [CommRing R] where
  /-- The Weierstrass curve over each base point `y : Y`. -/
  curve : Y → WeierstrassCurve R
  /-- Every fiber is a nonsingular elliptic curve (invertible discriminant). -/
  isElliptic : ∀ y, (curve y).IsElliptic

/-- The constant elliptic family `y² = x³ - x` over any base `Y` and ring `R` where `2` is a
unit (for instance `ℚ` or `ℚ_[ℓ]` for an odd prime `ℓ`). -/
def constantEllipticFamily (Y : Type*) (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    EllipticFamily Y R where
  curve := fun _ => ⟨0, 0, 0, -1, 0⟩
  isElliptic := fun _ => by
    constructor
    have h64 : (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve R).Δ = (2 : R) ^ 6 := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [h64]
    exact h2.pow 6

/-- The `r`-fold fiber product `W_r = E ×_Y ⋯ ×_Y E` of a family `π : E → Y` over `Y`.
For a weight `k ≥ 2` modular form, `r = k - 2` gives the Kuga-Sato variety `W_{k-2}`. -/
def KugaSatoFiber (Y E : Type*) (π : E → Y) (r : ℕ) : Type _ :=
  { p : Y × (Fin r → E) // ∀ i : Fin r, π (p.2 i) = p.1 }

/-- The canonical structural projection `W_r → Y` of the `r`-fold fiber product. -/
def kugaSatoProj {Y E : Type*} {π : E → Y} {r : ℕ} (x : KugaSatoFiber Y E π r) : Y :=
  x.1.1

/-- The permutation action of `Equiv.Perm (Fin r)` on the `r`-fold fiber product `W_r`. -/
def kugaSatoPermAction {Y E : Type*} {π : E → Y} {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (x : KugaSatoFiber Y E π r) : KugaSatoFiber Y E π r :=
  ⟨(x.1.1, fun i => x.1.2 (σ⁻¹ i)), fun i => x.2 (σ⁻¹ i)⟩

/-! ### Section 2: Symmetric Power Representation `Sym^r` -/

/-- The `r`-th symmetric power matrix representation
`Sym^r : M_2(R) → M_{r+1}(R)` in the monomial basis `X^{r-j} Y^j` (`0 ≤ j ≤ r`).
The `(i, j)`-entry is the coefficient of `X^i` in `(g₀₀ + g₁₀ X)^{r-j} (g₀₁ + g₁₁ X)^j`. -/
noncomputable def symPowerMatrix {R : Type*} [CommRing R] (r : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i j =>
    ((C (g 0 0) + C (g 1 0) * X) ^ (r - j.1) *
      (C (g 0 1) + C (g 1 1) * X) ^ j.1).coeff i.1

/-- Homogenized degree-`d` evaluation `∑_{k=0}^d p.coeff k * A^{d-k} * B^k` of a polynomial `p`
at two polynomials `A, B`. -/
private noncomputable def homEval {R : Type*} [CommRing R] (d : ℕ) (p A B : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * A ^ (d - k) * B ^ k

private lemma homEval_zero {R : Type*} [CommRing R] (p A B : R[X]) :
    homEval 0 p A B = C (p.coeff 0) := by
  simp [homEval]

private lemma homEval_linear {R : Type*} [CommRing R] (c₀ c₁ : R) (A B : R[X]) :
    homEval 1 (C c₀ + C c₁ * X) A B = C c₀ * A + C c₁ * B := by
  simp [homEval, Finset.sum_range_succ]

private lemma homEval_mul {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (A B : R[X]) :
    homEval (d₁ + d₂) (p * q) A B = homEval d₁ p A B * homEval d₂ q A B := by
  unfold homEval
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)
    (t := Finset.range (d₁ + d₂ + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    symm
    trans ∑ x ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter
        (fun x => x.1 + x.2 = k),
        C (p.coeff x.1 * q.coeff x.2) * A ^ (d₁ + d₂ - k) * B ^ k
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      have hsub : d₁ + d₂ - k = (d₁ - x.1) + (d₂ - x.2) := by omega
      have hadd : k = x.1 + x.2 := hx.2.symm
      rw [map_mul, hsub, pow_add, hadd, pow_add]
      ring
    · refine Finset.sum_subset ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
        exact hx.2
      · intro x hx hnot
        simp only [Finset.mem_antidiagonal] at hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hx,
          and_true, not_and_or, not_lt] at hnot
        rcases hnot with h1 | h2
        · have h0 : p.coeff x.1 = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [h0]
        · have h0 : q.coeff x.2 = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [h0]
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    omega

private lemma homEval_linear_pow {R : Type*} [CommRing R] (n : ℕ) (c₀ c₁ : R) (A B : R[X]) :
    homEval n ((C c₀ + C c₁ * X) ^ n) A B = (C c₀ * A + C c₁ * B) ^ n := by
  have hlin : (C c₀ + C c₁ * X).natDegree ≤ 1 := by
    refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans natDegree_mul_le (by simpa using natDegree_X_le)
  induction n with
  | zero =>
    simp [homEval_zero]
  | succ n ih =>
    have hpow : ((C c₀ + C c₁ * X) ^ n).natDegree ≤ n :=
      le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left n hlin)
    rw [pow_succ, pow_succ, homEval_mul hpow hlin, ih, homEval_linear]

/-- `Sym^r(I₂) = I_{r+1}`. -/
lemma symPowerMatrix_one {R : Type*} [CommRing R] (r : ℕ) :
    symPowerMatrix r (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  simp [symPowerMatrix, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff]

/-- Scalar homogeneity: `Sym^r(s • g) = s^r • Sym^r(g)`. -/
lemma symPowerMatrix_smul {R : Type*} [CommRing R] (r : ℕ) (s : R)
    (g : Matrix (Fin 2) (Fin 2) R) :
    symPowerMatrix r (s • g) = s ^ r • symPowerMatrix r g := by
  ext i j
  simp only [symPowerMatrix, Matrix.smul_apply, smul_eq_mul]
  have h1 : C (s * g 0 0) + C (s * g 1 0) * X = C s * (C (g 0 0) + C (g 1 0) * X) := by
    simp only [map_mul]
    ring
  have h2 : C (s * g 0 1) + C (s * g 1 1) * X = C s * (C (g 0 1) + C (g 1 1) * X) := by
    simp only [map_mul]
    ring
  have hpoly :
      (C (s * g 0 0) + C (s * g 1 0) * X) ^ (r - j.1) *
        (C (s * g 0 1) + C (s * g 1 1) * X) ^ j.1 =
      C (s ^ r) * ((C (g 0 0) + C (g 1 0) * X) ^ (r - j.1) *
        (C (g 0 1) + C (g 1 1) * X) ^ j.1) := by
    rw [h1, h2, mul_pow, mul_pow]
    have hpow : C s ^ (r - j.1) * C s ^ j.1 = C (s ^ r) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.2), map_pow]
    rw [← hpow]
    ring
  rw [hpoly, coeff_C_mul]

/-- Multiplicativity of the symmetric power representation:
`Sym^r(g * h) = Sym^r(g) * Sym^r(h)`. -/
theorem symPowerMatrix_mul {R : Type*} [CommRing R] (r : ℕ)
    (g h : Matrix (Fin 2) (Fin 2) R) :
    symPowerMatrix r (g * h) = symPowerMatrix r g * symPowerMatrix r h := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [symPowerMatrix]
  set A : R[X] := C (g 0 0) + C (g 1 0) * X
  set B : R[X] := C (g 0 1) + C (g 1 1) * X
  set p : R[X] := (C (h 0 0) + C (h 1 0) * X) ^ (r - j.1)
  set q : R[X] := (C (h 0 1) + C (h 1 1) * X) ^ j.1
  have h0 : C ((g * h) 0 0) + C ((g * h) 1 0) * X = C (h 0 0) * A + C (h 1 0) * B := by
    simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    ring
  have h1 : C ((g * h) 0 1) + C ((g * h) 1 1) * X = C (h 0 1) * A + C (h 1 1) * B := by
    simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    ring
  have hdeg : ∀ (c₀ c₁ : R) (n : ℕ), ((C c₀ + C c₁ * X) ^ n).natDegree ≤ n := fun c₀ c₁ n => by
    calc ((C c₀ + C c₁ * X) ^ n).natDegree
        ≤ n * (C c₀ + C c₁ * X).natDegree := natDegree_pow_le
      _ ≤ n * 1 := Nat.mul_le_mul_left n (by
          calc (C c₀ + C c₁ * X).natDegree
              ≤ max (C c₀).natDegree (C c₁ * X).natDegree := natDegree_add_le _ _
            _ ≤ max 0 (0 + 1) := max_le_max (by simp)
                (natDegree_mul_le.trans (add_le_add (by simp) natDegree_X_le))
            _ = 1 := by simp)
      _ = n := mul_one n
  have hpoly :
      (C ((g * h) 0 0) + C ((g * h) 1 0) * X) ^ (r - j.1) *
        (C ((g * h) 0 1) + C ((g * h) 1 1) * X) ^ j.1 =
      homEval r (p * q) A B := by
    rw [h0, h1, ← homEval_linear_pow, ← homEval_linear_pow,
      ← homEval_mul (hdeg (h 0 0) (h 1 0) (r - j.1)) (hdeg (h 0 1) (h 1 1) j.1) A B,
      Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)]
  rw [hpoly, homEval, ← Polynomial.lcoeff_apply, map_sum,
    Fin.sum_univ_eq_sum_range
      (fun k => (A ^ (r - k) * B ^ k).coeff i.1 * (p * q).coeff k) (r + 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.lcoeff_apply, mul_assoc, Polynomial.coeff_C_mul, mul_comm]

/-- The group homomorphism `Sym^r : GL₂(R) →* GL_{r+1}(R)` induced by `symPowerMatrix`. -/
noncomputable def symPowerGL {R : Type*} [CommRing R] (r : ℕ) :
    GL (Fin 2) R →* GL (Fin (r + 1)) R where
  toFun g :=
    { val := symPowerMatrix r g.val
      inv := symPowerMatrix r g.inv
      val_inv := by rw [← symPowerMatrix_mul, g.val_inv, symPowerMatrix_one]
      inv_val := by rw [← symPowerMatrix_mul, g.inv_val, symPowerMatrix_one] }
  map_one' := by
    ext i j
    exact congr_fun (congr_fun (symPowerMatrix_one r) i) j
  map_mul' g h := by
    ext i j
    exact congr_fun (congr_fun (symPowerMatrix_mul r g.val h.val) i) j

/-- On a diagonal matrix `diag(α, β)`, `Sym^r` is diagonal with entries `α^{r-i} β^i`. -/
lemma symPowerMatrix_diagonal {R : Type*} [CommRing R] (r : ℕ) (α β : R) :
    symPowerMatrix r (Matrix.diagonal ![α, β]) =
      Matrix.diagonal (fun i : Fin (r + 1) => α ^ (r - i.1) * β ^ i.1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  simp only [symPowerMatrix, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h01, h10, ↓reduceIte, map_zero, zero_mul,
    add_zero, zero_add]
  rw [mul_pow, ← mul_assoc, ← map_pow, ← map_pow, ← map_mul, coeff_C_mul, coeff_X_pow]
  by_cases h : i = j
  · subst h
    simp
  · have h' : i.1 ≠ j.1 := fun heq => h (Fin.ext heq)
    simp [h, h']

/-- The trace of `Sym^r(diag(α, β))` is `∑_{i=0}^r α^{r-i} β^i`. -/
lemma trace_symPowerMatrix_diagonal {R : Type*} [CommRing R] (r : ℕ) (α β : R) :
    Matrix.trace (symPowerMatrix r (Matrix.diagonal ![α, β])) =
      ∑ i : Fin (r + 1), α ^ (r - i.1) * β ^ i.1 := by
  rw [symPowerMatrix_diagonal, Matrix.trace_diagonal]

private lemma sum_fin_range_sub (r : ℕ) :
    ∑ i : Fin (r + 1), (r - i.1) = r * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right, ih]
    have h : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_comm]

private lemma sum_fin_range_id (r : ℕ) :
    ∑ i : Fin (r + 1), i.1 = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

/-- The determinant of `Sym^r(diag(α, β))` is `(α * β)^{r(r+1)/2}`. -/
theorem det_symPowerMatrix_diagonal {R : Type*} [CommRing R] (r : ℕ) (α β : R) :
    Matrix.det (symPowerMatrix r (Matrix.diagonal ![α, β])) =
      (α * β) ^ (r * (r + 1) / 2) := by
  rw [symPowerMatrix_diagonal, Matrix.det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    sum_fin_range_sub, sum_fin_range_id, ← mul_pow]

/-! ### Section 3: Parabolic Group Cohomology `H¹_par(Γ, M)` -/

/-- The `R`-submodule `Z¹(Γ, M)` of `1`-cocycles `c : Γ → M` satisfying
`c(γ₁ γ₂) = c(γ₁) + γ₁ • c(γ₂)`. -/
def oneCocycle (Γ R M : Type*) [Group Γ] [CommRing R] [AddCommGroup M] [Module R M]
    [DistribMulAction Γ M] [SMulCommClass Γ R M] : Submodule R (Γ → M) where
  carrier := { c | ∀ γ₁ γ₂ : Γ, c (γ₁ * γ₂) = c γ₁ + γ₁ • c γ₂ }
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {c₁ c₂} hc₁ hc₂ γ₁ γ₂ => by
    simp only [Pi.add_apply, hc₁ γ₁ γ₂, hc₂ γ₁ γ₂, smul_add]
    abel
  smul_mem' := fun r {c} hc γ₁ γ₂ => by
    simp only [Pi.smul_apply, hc γ₁ γ₂, smul_add, smul_comm]

/-- The `R`-submodule `B¹(Γ, M)` of `1`-coboundaries `γ ↦ γ • m - m`. -/
def oneCoboundary (Γ R M : Type*) [Group Γ] [CommRing R] [AddCommGroup M] [Module R M]
    [DistribMulAction Γ M] [SMulCommClass Γ R M] : Submodule R (Γ → M) where
  carrier := { c | ∃ m : M, ∀ γ : Γ, c γ = γ • m - m }
  zero_mem' := ⟨0, fun γ => by simp⟩
  add_mem' := fun {c₁ c₂} ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ => ⟨m₁ + m₂, fun γ => by
    simp only [Pi.add_apply, hm₁ γ, hm₂ γ, smul_add]
    abel⟩
  smul_mem' := fun r {c} ⟨m, hm⟩ => ⟨r • m, fun γ => by
    simp only [Pi.smul_apply, hm γ, smul_sub, smul_comm]⟩

/-- The `R`-submodule `Z¹_par(Γ, P, M)` of parabolic `1`-cocycles, i.e. `1`-cocycles whose
restriction to every parabolic element `γ ∈ P` is a coboundary `γ • m - m`. -/
def parabolicCocycle (Γ R M : Type*) [Group Γ] [CommRing R] [AddCommGroup M] [Module R M]
    [DistribMulAction Γ M] [SMulCommClass Γ R M] (P : Set Γ) : Submodule R (Γ → M) where
  carrier := { c | c ∈ oneCocycle Γ R M ∧ ∀ γ ∈ P, ∃ m : M, c γ = γ • m - m }
  zero_mem' := ⟨(oneCocycle Γ R M).zero_mem, fun γ _ => ⟨0, by simp⟩⟩
  add_mem' := fun {c₁ c₂} ⟨hc₁, hp₁⟩ ⟨hc₂, hp₂⟩ =>
    ⟨(oneCocycle Γ R M).add_mem hc₁ hc₂, fun γ hγ => by
      rcases hp₁ γ hγ with ⟨m₁, hm₁⟩
      rcases hp₂ γ hγ with ⟨m₂, hm₂⟩
      exact ⟨m₁ + m₂, by simp only [Pi.add_apply, hm₁, hm₂, smul_add]; abel⟩⟩
  smul_mem' := fun r {c} ⟨hc, hp⟩ =>
    ⟨(oneCocycle Γ R M).smul_mem r hc, fun γ hγ => by
      rcases hp γ hγ with ⟨m, hm⟩
      exact ⟨r • m, by simp only [Pi.smul_apply, hm, smul_sub, smul_comm]⟩⟩

/-- Every `1`-cocycle vanishes at the identity `1 : Γ`. -/
lemma oneCocycle_one {Γ R M : Type*} [Group Γ] [CommRing R] [AddCommGroup M] [Module R M]
    [DistribMulAction Γ M] [SMulCommClass Γ R M] {c : Γ → M} (hc : c ∈ oneCocycle Γ R M) :
    c 1 = 0 := by
  have h := hc 1 1
  simp only [mul_one, one_smul] at h
  exact add_left_cancel (by rw [add_zero]; exact h.symm)

/-- Every `1`-cocycle satisfies `c(γ⁻¹) = -(γ⁻¹ • c(γ))`. -/
lemma oneCocycle_inv {Γ R M : Type*} [Group Γ] [CommRing R] [AddCommGroup M] [Module R M]
    [DistribMulAction Γ M] [SMulCommClass Γ R M] {c : Γ → M} (hc : c ∈ oneCocycle Γ R M)
    (γ : Γ) : c γ⁻¹ = -(γ⁻¹ • c γ) := by
  have h := hc γ⁻¹ γ
  rw [inv_mul_cancel, oneCocycle_one hc] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Every `1`-coboundary is a parabolic `1`-cocycle. -/
lemma oneCoboundary_le_parabolicCocycle (Γ R M : Type*) [Group Γ] [CommRing R] [AddCommGroup M]
    [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M] (P : Set Γ) :
    oneCoboundary Γ R M ≤ parabolicCocycle Γ R M P := by
  rintro c ⟨m, hm⟩
  refine ⟨fun γ₁ γ₂ => ?_, fun γ _ => ⟨m, hm γ⟩⟩
  rw [hm, hm, hm, smul_sub, mul_smul]
  abel

/-- The parabolic cohomology `R`-module `H¹_par(Γ, P, M) = Z¹_par(Γ, P, M) / B¹(Γ, M)`. -/
abbrev ParabolicCohomology (Γ R M : Type*) [Group Γ] [CommRing R] [AddCommGroup M] [Module R M]
    [DistribMulAction Γ M] [SMulCommClass Γ R M] (P : Set Γ) : Type _ :=
  parabolicCocycle Γ R M P ⧸
    (oneCoboundary Γ R M).comap (parabolicCocycle Γ R M P).subtype

/-- Functoriality of parabolic cohomology: any `Γ`-equivariant `R`-linear map `f : M →ₗ[R] N`
induces an `R`-linear map `H¹_par(Γ, P, M) →ₗ[R] H¹_par(Γ, P, N)`. -/
def parabolicCohomologyMap {Γ R M N : Type*} [Group Γ] [CommRing R]
    [AddCommGroup M] [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M]
    [AddCommGroup N] [Module R N] [DistribMulAction Γ N] [SMulCommClass Γ R N]
    (P : Set Γ) (f : M →ₗ[R] N) (hf : ∀ (γ : Γ) (m : M), f (γ • m) = γ • f m) :
    ParabolicCohomology Γ R M P →ₗ[R] ParabolicCohomology Γ R N P :=
  Submodule.mapQ
    ((oneCoboundary Γ R M).comap (parabolicCocycle Γ R M P).subtype)
    ((oneCoboundary Γ R N).comap (parabolicCocycle Γ R N P).subtype)
    { toFun := fun c =>
        ⟨fun γ => f (c.1 γ),
          ⟨fun γ₁ γ₂ => by simp [c.2.1 γ₁ γ₂, hf],
           fun γ hγ => by
             rcases c.2.2 γ hγ with ⟨m, hm⟩
             exact ⟨f m, by simp [hm, hf]⟩⟩⟩
      map_add' := fun c₁ c₂ => by ext γ; simp
      map_smul' := fun r c => by ext γ; simp }
    (by
      intro c hc
      rcases hc with ⟨m, hm⟩
      refine ⟨f m, fun γ => ?_⟩
      change f (c.1 γ) = γ • f m - f m
      rw [show c.1 γ = γ • m - m from hm γ, map_sub, hf])

/-! ### Section 4: Eichler-Shimura Congruence Relation and `ℓ`-Adic Galois Representations -/

/-- The `2 × 2` companion matrix `[[0, -d], [1, a]]` with trace `a` and determinant `d`. -/
def eichlerShimuraMatrix {R : Type*} [CommRing R] (a d : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, -d; 1, a]

private lemma trace_eichlerShimuraMatrix {R : Type*} [CommRing R] (a d : R) :
    Matrix.trace (eichlerShimuraMatrix a d) = a := by
  simp [eichlerShimuraMatrix, Matrix.trace]

private lemma det_eichlerShimuraMatrix {R : Type*} [CommRing R] (a d : R) :
    Matrix.det (eichlerShimuraMatrix a d) = d := by
  simp [eichlerShimuraMatrix, Matrix.det_fin_two]

/-- The explicit invertible Frobenius matrix in `GL₂(ℚ_[ℓ])` attached to trace `a` and
nonzero determinant `d`. -/
noncomputable def eichlerShimuraGL {ℓ : ℕ} [Fact ℓ.Prime] (a d : ℚ_[ℓ]) (hd : d ≠ 0) :
    GL (Fin 2) ℚ_[ℓ] where
  val := eichlerShimuraMatrix a d
  inv := !![a * d⁻¹, 1; -d⁻¹, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eichlerShimuraMatrix, Matrix.mul_apply, hd]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eichlerShimuraMatrix, Matrix.mul_apply, hd]

/-- Cayley-Hamilton / Eichler-Shimura quadratic relation: any `2 × 2` matrix `M` over a
commutative ring `R` with trace `a` and determinant `d` satisfies `M² - a • M + d • 1 = 0`. -/
theorem eichlerShimura_relation_of_trace_det {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (a d : R) (htr : M.trace = a) (hdet : M.det = d) :
    M ^ 2 - a • M + d • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  rw [← htr, ← hdet]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;>
    ring

/-- A `2`-dimensional `ℓ`-adic Galois representation attached to a weight `k ≥ 2`, level `N`
Hecke eigensystem `(heckeEig, nebentypus)`, satisfying the Eichler-Shimura trace and
determinant relations at all unramified primes `p ∤ N * ℓ`. -/
structure ModularGaloisRep (G : Type*) [Group G] (N k ℓ : ℕ) [Fact ℓ.Prime] where
  /-- The weight is at least `2`. -/
  weight_ge_two : 2 ≤ k
  /-- The `2`-dimensional `ℓ`-adic representation `ρ : G →* GL₂(ℚ_[ℓ])`. -/
  rep : G →* GL (Fin 2) ℚ_[ℓ]
  /-- Frobenius elements `Frob_p ∈ G` for primes `p`. -/
  frob : ℕ → G
  /-- Hecke eigenvalues `a_p ∈ ℚ_[ℓ]`. -/
  heckeEig : ℕ → ℚ_[ℓ]
  /-- Nebentypus character values `χ(p) ∈ ℚ_[ℓ]`. -/
  nebentypus : ℕ → ℚ_[ℓ]
  /-- Trace of `ρ(Frob_p)` equals `a_p` at unramified primes `p ∤ N * ℓ`. -/
  trace_frob : ∀ p : ℕ, p.Prime → ¬ p ∣ N * ℓ →
    Matrix.trace (rep (frob p)).val = heckeEig p
  /-- Determinant of `ρ(Frob_p)` equals `χ(p) * p^{k-1}` at unramified primes `p ∤ N * ℓ`. -/
  det_frob : ∀ p : ℕ, p.Prime → ¬ p ∣ N * ℓ →
    Matrix.det (rep (frob p)).val = nebentypus p * (p : ℚ_[ℓ]) ^ (k - 1)

/-- Concrete nontrivial witness: given a weight `k ≥ 2`, level `N`, prime `ℓ`, trace `a`, and
nonzero determinant `d`, the cyclic representation generated by `eichlerShimuraGL a d hd`
instantiates `ModularGaloisRep (Multiplicative ℤ) N k ℓ`. -/
noncomputable def mkCyclicModularGaloisRep (N k ℓ : ℕ) [Fact ℓ.Prime] (hk : 2 ≤ k)
    (a : ℚ_[ℓ]) (d : ℚ_[ℓ]) (hd : d ≠ 0) :
    ModularGaloisRep (Multiplicative ℤ) N k ℓ where
  weight_ge_two := hk
  rep := zpowersHom (GL (Fin 2) ℚ_[ℓ]) (eichlerShimuraGL a d hd)
  frob := fun _ => Multiplicative.ofAdd (1 : ℤ)
  heckeEig := fun _ => a
  nebentypus := fun p => d * ((p : ℚ_[ℓ]) ^ (k - 1))⁻¹
  trace_frob := fun _ _ _ => by
    simp [eichlerShimuraGL, trace_eichlerShimuraMatrix]
  det_frob := fun p hp _ => by
    have hp0 : (p : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpow : (p : ℚ_[ℓ]) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hp0
    simp [eichlerShimuraGL, det_eichlerShimuraMatrix, hpow]

/-- The characteristic polynomial of `ρ(Frob_p)` at every unramified prime `p ∤ N * ℓ` is
`X² - a_p X + χ(p) p^{k-1}`. -/
theorem ModularGaloisRep.charpoly_frob {G : Type*} [Group G] {N k ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : ModularGaloisRep G N k ℓ) {p : ℕ} (hp : p.Prime) (hN : ¬ p ∣ N * ℓ) :
    (ρ.rep (ρ.frob p)).val.charpoly =
      X ^ 2 - C (ρ.heckeEig p) * X + C (ρ.nebentypus p * (p : ℚ_[ℓ]) ^ (k - 1)) := by
  rw [← ρ.trace_frob p hp hN, ← ρ.det_frob p hp hN]
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  ring

/-- The Eichler-Shimura congruence relation in `M₂(ℚ_[ℓ])`: at every unramified prime
`p ∤ N * ℓ`, `ρ(Frob_p) + χ(p) p^{k-1} ρ(Frob_p)⁻¹ = a_p • I₂`. -/
theorem ModularGaloisRep.eichlerShimura_congruence {G : Type*} [Group G] {N k ℓ : ℕ}
    [Fact ℓ.Prime] (ρ : ModularGaloisRep G N k ℓ) {p : ℕ} (hp : p.Prime) (hN : ¬ p ∣ N * ℓ) :
    (ρ.rep (ρ.frob p)).val +
      (ρ.nebentypus p * (p : ℚ_[ℓ]) ^ (k - 1)) • (ρ.rep (ρ.frob p)).inv =
      ρ.heckeEig p • (1 : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) := by
  set g := ρ.rep (ρ.frob p)
  have hrel := eichlerShimura_relation_of_trace_det g.val (ρ.heckeEig p)
    (ρ.nebentypus p * (p : ℚ_[ℓ]) ^ (k - 1)) (ρ.trace_frob p hp hN) (ρ.det_frob p hp hN)
  have hmul : (g.val ^ 2 - ρ.heckeEig p • g.val +
      (ρ.nebentypus p * (p : ℚ_[ℓ]) ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[ℓ])) * g.inv
          = 0 := by
    rw [hrel, zero_mul]
  simp only [add_mul, sub_mul, sq, mul_assoc, smul_mul_assoc, g.val_inv, mul_one, one_mul] at hmul
  apply eq_of_sub_eq_zero
  rw [← hmul]
  abel

/-- Chebyshev recurrence for the symmetric power Frobenius traces: if `α + β = a` and
`α * β = d`, then
`tr(Sym^{r+2}(diag(α, β))) = a * tr(Sym^{r+1}(diag(α, β))) - d * tr(Sym^r(diag(α, β)))`. -/
theorem symPower_trace_recurrence {R : Type*} [CommRing R] (r : ℕ) (α β a d : R)
    (hsum : α + β = a) (hprod : α * β = d) :
    Matrix.trace (symPowerMatrix (r + 2) (Matrix.diagonal ![α, β])) =
      a * Matrix.trace (symPowerMatrix (r + 1) (Matrix.diagonal ![α, β])) -
        d * Matrix.trace (symPowerMatrix r (Matrix.diagonal ![α, β])) := by
  rw [trace_symPowerMatrix_diagonal, trace_symPowerMatrix_diagonal, trace_symPowerMatrix_diagonal,
    ← hsum, ← hprod]
  have hstep : ∀ n : ℕ,
      (∑ i : Fin (n + 2), α ^ (n + 1 - i.1) * β ^ i.1) =
        α * (∑ i : Fin (n + 1), α ^ (n - i.1) * β ^ i.1) + β ^ (n + 1) := by
    intro n
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul, Fin.val_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : n + 1 - i.1 = (n - i.1) + 1 := by omega
    rw [hi, pow_succ]
    ring
  rw [hstep (r + 1), hstep r]
  ring

private lemma complex_norm_eq_of_sum_real_prod_pos {α β : ℂ} {a : ℝ} {q : ℝ}
    (hq : 0 < q) (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ))
    (hbound : |a| ≤ 2 * Real.sqrt q) :
    ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q := by
  have hre_sum : α.re + β.re = a := by
    have := congr_arg Complex.re hsum
    simpa using this
  have him_sum : α.im + β.im = 0 := by
    have := congr_arg Complex.im hsum
    simpa using this
  have him : β.im = -α.im := by linarith
  have hre_prod : α.re * β.re - α.im * β.im = q := by
    have := congr_arg Complex.re hprod
    simpa using this
  have him_prod : α.re * β.im + α.im * β.re = 0 := by
    have := congr_arg Complex.im hprod
    simpa using this
  have ha2 : a ^ 2 ≤ 4 * q := by
    nlinarith [abs_nonneg a, Real.sqrt_nonneg q, Real.sq_sqrt hq.le, sq_abs a]
  have hre : α.re = β.re := by
    rcases eq_or_ne α.im 0 with him0 | him0
    · have hre_prod' : α.re * β.re = q := by simpa [him0] using hre_prod
      have hsq : (α.re - β.re) ^ 2 = a ^ 2 - 4 * q := by
        rw [← hre_sum, ← hre_prod']
        ring
      have hsq0 : (α.re - β.re) ^ 2 = 0 := by linarith [sq_nonneg (α.re - β.re)]
      have hsub : α.re - β.re = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    · rw [him] at him_prod
      have hmul : α.im * (β.re - α.re) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h him0
      · linarith
  have hα : α.re * α.re + α.im * α.im = q := by
    rw [← hre, him] at hre_prod
    linarith
  have hβ : β.re * β.re + β.im * β.im = q := by
    rw [← hre, him]
    linarith
  constructor
  · rw [Complex.norm_def, Complex.normSq_apply, hα]
  · rw [Complex.norm_def, Complex.normSq_apply, hβ]

private lemma abs_le_two_sqrt_of_norm_eq {α β : ℂ} {a : ℝ} {q : ℝ}
    (_hq : 0 < q) (hsum : α + β = (a : ℂ))
    (hα : ‖α‖ = Real.sqrt q) (hβ : ‖β‖ = Real.sqrt q) :
    |a| ≤ 2 * Real.sqrt q := by
  have h : ‖(a : ℂ)‖ ≤ ‖α‖ + ‖β‖ := by
    rw [← hsum]
    exact norm_add_le α β
  simp only [Complex.norm_real, Real.norm_eq_abs, hα, hβ] at h
  linarith

/-- Equivalence of the Ramanujan-Petersson bound and Deligne weight-`(k - 1)` purity:
for `a ∈ ℝ`, `p > 0`, `k ≥ 2`, and complex Frobenius eigenvalues `α, β ∈ ℂ` satisfying
`α + β = a` and `α * β = p^{k-1}`, we have `‖α‖ = ‖β‖ = √(p^{k-1})` if and only if
`|a| ≤ 2 √(p^{k-1})`. -/
theorem ramanujan_bound_iff_weight_purity {α β : ℂ} {a : ℝ} {p : ℕ} {k : ℕ}
    (hp : 0 < p) (hsum : α + β = (a : ℂ)) (hprod : α * β = ((p : ℝ) ^ (k - 1) : ℂ)) :
    (‖α‖ = Real.sqrt ((p : ℝ) ^ (k - 1)) ∧ ‖β‖ = Real.sqrt ((p : ℝ) ^ (k - 1))) ↔
      |a| ≤ 2 * Real.sqrt ((p : ℝ) ^ (k - 1)) := by
  have hq : 0 < (p : ℝ) ^ (k - 1) := by positivity
  have hprod' : α * β = (((p : ℝ) ^ (k - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact hprod
  exact ⟨fun ⟨hα, hβ⟩ => abs_le_two_sqrt_of_norm_eq hq hsum hα hβ,
    fun hbound => complex_norm_eq_of_sum_real_prod_pos hq hsum hprod' hbound⟩

end PaperLib.NumberTheory.ModularForms.DeligneRamanujan.KugaSatoCohomology
