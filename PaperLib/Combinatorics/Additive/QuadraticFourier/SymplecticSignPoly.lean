module

public import PaperLib.Combinatorics.Additive.QuadraticFourier.DerivativeFourier
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Symmetric & Alternating Matrix Extension and Boolean Sign Polynomials on $\mathbb{F}_2^n$

Develops subspace-to-ambient symmetric and zero-diagonal alternating matrix extensions over
$\mathbb{F}_2$, together with degree lowering and $U^3$-invariance for Reed–Muller Boolean sign
polynomials $f(x) = (-1)^{P(x)}$:

1. **Symmetric & zero-diagonal matrix extension**: extending any $D \in \mathrm{Mat}_{n \times n}
   (\mathbb{F}_2)$ from $\{u \mid D u = D^{\mathrm{T}} u\}$ to a globally symmetric matrix $S$,
   proving $\langle x, S x \rangle = \langle x, \mathrm{diag}(S) \rangle$, and modifying $S$ on
   $\mathrm{diag}(S)^\perp$ to a zero-diagonal symmetric matrix $B = A + A^{\mathrm{T}}$.
2. **Reed–Muller Boolean sign polynomials**: `PaperLib.QuadraticFourier.HasSignPolyDegreeLE d f`,
   degree lowering under directional differentiation `PaperLib.QuadraticFourier.f2Deriv`, exact
   identity $\|g\|_{U^{d+1}} = 1$ for degree-$\le d$ sign polynomials, and quadratic phase
   invariance $\|f g\|_{U^3} = \|f\|_{U^3}$.

## Main definitions

* `PaperLib.QuadraticFourier.HasSignPolyDegreeLE`: predicate that $f : \mathbb{F}_2^n \to
  \mathbb{R}$ is represented as $f(x) = (-1)^{P(x)}$ for a polynomial $P \in
  \mathbb{F}_2[X_1, \dots, X_n]$ of total degree at most $d$.

## Main results

* `PaperLib.QuadraticFourier.exists_isSymm_mulVec_eq_of_mulVec_eq_transpose`: subspace-to-ambient
  symmetric matrix extension from $\{u \mid D u = D^{\mathrm{T}} u\}$.
* `PaperLib.QuadraticFourier.dotProduct_mulVec_self_eq_diag`: identity
  $\langle x, S x \rangle = \langle x, \mathrm{diag}(S) \rangle$ for symmetric matrices over
  $\mathbb{F}_2$.
* `PaperLib.QuadraticFourier.exists_isSymm_diag_zero_and_upperTriangular`: modification of a
  symmetric matrix on $\mathrm{diag}(S)^\perp$ to a zero-diagonal symmetric matrix
  $B = A + A^{\mathrm{T}}$.
* `PaperLib.QuadraticFourier.HasSignPolyDegreeLE.f2Deriv`: degree lowering under directional
  differentiation.
* `PaperLib.QuadraticFourier.HasSignPolyDegreeLE.realGowersNorm_succ_eq_one`: exact Gowers norm
  identity $\|g\|_{U^{d+1}} = 1$ for degree-$\le d$ Boolean sign polynomials.
* `PaperLib.QuadraticFourier.realGowersNorm_three_mul_of_hasSignPolyDegreeLE_two`: quadratic phase
  invariance $\|f g\|_{U^3} = \|f\|_{U^3}$.

## References

* A. Samorodnitsky, *Low-degree tests at large distances*, Proceedings of the 39th Annual ACM
  Symposium on Theory of Computing (STOC 2007), 506–515. DOI: 10.1145/1250790.1250864.
* B. Green and T. Tao, *An inverse theorem for the Gowers $U^3(G)$ norm*, Proceedings of the
  Edinburgh Mathematical Society **51** (2008), 73–153. DOI: 10.1017/s0013091505000325.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, 1977. DOI: 10.1016/s0924-6509(08)x7030-8.
-/

public section

open scoped BigOperators

namespace PaperLib.QuadraticFourier

section SymplecticAndSignPoly

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma f2Deriv_eq_sp {n : ℕ} (y : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) :
    f2Deriv y f x = f x * f (x + y) := rfl

private lemma f2Fourier_eq_sp {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (α : Fin n → ZMod 2) :
    f2Fourier f α = 𝔼 x : Fin n → ZMod 2, f x * f2Walsh α x := rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a; decide

private lemma f2Vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

/-- **Subspace-to-Ambient Symmetric Matrix Extension over $\mathbb{F}_2$**: for any
$D \in \mathrm{Mat}_{n \times n}(\mathrm{ZMod}\,2)$, there exists a symmetric matrix
$S \in \mathrm{Mat}_{n \times n}(\mathrm{ZMod}\,2)$ ($S^{\mathrm{T}} = S$) such that $S u = D u$
for all $u \in \mathbb{F}_2^n$ satisfying $D u = D^{\mathrm{T}} u$. -/
theorem exists_isSymm_mulVec_eq_of_mulVec_eq_transpose {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∃ S : Matrix (Fin n) (Fin n) (ZMod 2),
      S.IsSymm ∧ ∀ u : Fin n → ZMod 2, D.mulVec u = D.transpose.mulVec u →
        S.mulVec u = D.mulVec u := by
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    LinearMap.ker (Matrix.toLin' D - Matrix.toLin' D.transpose)
  have hmemU : ∀ u : Fin n → ZMod 2, u ∈ U ↔ D.mulVec u = D.transpose.mulVec u := by
    intro u
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
      sub_eq_zero]
  obtain ⟨Q, hQ⟩ := U.exists_isCompl
  let πSub : (Fin n → ZMod 2) →ₗ[ZMod 2] U :=
    (LinearMap.fst (ZMod 2) U Q).comp (U.prodEquivOfIsCompl Q hQ).symm.toLinearMap
  let π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := U.subtype.comp πSub
  have hπ_mem : ∀ a : Fin n → ZMod 2, π a ∈ U := fun a ↦ (πSub a).2
  have hπ_id : ∀ u : Fin n → ZMod 2, u ∈ U → π u = u := by
    intro u hu
    have hpair : (U.prodEquivOfIsCompl Q hQ) (⟨u, hu⟩, 0) = u := by simp
    have h1 := LinearEquiv.symm_apply_apply (U.prodEquivOfIsCompl Q hQ) (⟨u, hu⟩, 0)
    rw [hpair] at h1
    exact congrArg (fun p ↦ (p.1 : Fin n → ZMod 2)) h1
  let ρ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := LinearMap.id + π
  let β : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 := fun a b ↦
    dotProduct (π a) (D.mulVec (π b)) +
      dotProduct (ρ a) (D.mulVec (π b)) +
      dotProduct (ρ b) (D.mulVec (π a))
  have hβ_symm : ∀ a b, β a b = β b a := by
    intro a b
    have haU : D.mulVec (π a) = D.transpose.mulVec (π a) := (hmemU _).mp (hπ_mem a)
    have hmid : dotProduct (π a) (D.mulVec (π b)) = dotProduct (π b) (D.mulVec (π a)) := by
      calc dotProduct (π a) (D.mulVec (π b))
          = dotProduct (D.transpose.mulVec (π a)) (π b) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (D.mulVec (π a)) (π b) := by rw [← haU]
        _ = dotProduct (π b) (D.mulVec (π a)) := dotProduct_comm _ _
    dsimp [β]
    rw [hmid]
    abel
  let S : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j ↦ β (Pi.single i 1) (Pi.single j 1)
  refine ⟨S, ?_, ?_⟩
  · ext i j
    exact hβ_symm (Pi.single j 1) (Pi.single i 1)
  · intro u hu
    have huU : u ∈ U := (hmemU u).mpr hu
    have hπu : π u = u := hπ_id u huU
    have hρu : ρ u = 0 := by simp [ρ, hπu, f2Vec_add_self]
    ext i
    have hexp : u = ∑ j : Fin n, u j • Pi.single j 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hβ_lin : ∀ (a : Fin n → ZMod 2) (c₁ c₂ : ZMod 2) (b₁ b₂ : Fin n → ZMod 2),
        β a (c₁ • b₁ + c₂ • b₂) = c₁ * β a b₁ + c₂ * β a b₂ := by
      intro a c₁ c₂ b₁ b₂
      dsimp [β]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_add, dotProduct_smul, dotProduct_smul, add_dotProduct, smul_dotProduct,
        smul_dotProduct]
      simp only [smul_eq_mul]
      ring
    have hβ_sum : ∀ s : Finset (Fin n),
        β (Pi.single i 1) (∑ j ∈ s, u j • Pi.single j 1) =
          ∑ j ∈ s, u j * β (Pi.single i 1) (Pi.single j 1) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [β]
      | cons j s hjs ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have h1 := hβ_lin (Pi.single i 1) (u j) 1 (Pi.single j 1) (∑ k ∈ s, u k • Pi.single k 1)
        simpa [one_smul, one_mul, ih] using h1
    have hlin_b : (S.mulVec u) i = β (Pi.single i 1) u := by
      have hSu : (S.mulVec u) i = ∑ j : Fin n, β (Pi.single i 1) (Pi.single j 1) * u j := rfl
      rw [hSu]
      conv_rhs => rw [hexp]
      rw [hβ_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hlin_b]
    dsimp [β]
    rw [hπu, hρu, zero_dotProduct, add_zero, ← add_dotProduct]
    have hsum_id : π (Pi.single i 1) + ρ (Pi.single i 1) = Pi.single i 1 := by
      change π (Pi.single i 1) + (Pi.single i 1 + π (Pi.single i 1)) = Pi.single i 1
      rw [add_comm (Pi.single i 1), ← add_assoc, f2Vec_add_self, zero_add]
    rw [hsum_id, single_dotProduct, one_mul]

private lemma symm_decomp_upper_diag {n : ℕ} {S : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hS : S.IsSymm) :
    let L : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j ↦ if i < j then S i j else 0
    let D₀ : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.diagonal (Matrix.diag S)
    S = L + D₀ + L.transpose := by
  intro L D₀
  ext i j
  change S i j = (if i < j then S i j else 0) + (if i = j then S i i else 0) +
    (if j < i then S j i else 0)
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : ¬ i = j := ne_of_lt hij
    have h2 : ¬ j < i := not_lt.mpr (le_of_lt hij)
    simp [hij, h1, h2]
  · simp
  · have h1 : ¬ i < j := not_lt.mpr (le_of_lt hji)
    have h2 : ¬ i = j := ne_of_gt hji
    have hsym : S j i = S i j := hS.apply i j
    simp [h1, h2, hji, hsym]

/-- Over $\mathbb{F}_2$, the quadratic form $\langle x, S x \rangle$ of any symmetric matrix $S$
equals the linear form $\langle x, \mathrm{diag}(S) \rangle$. -/
theorem dotProduct_mulVec_self_eq_diag {n : ℕ} {S : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hS : S.IsSymm) (x : Fin n → ZMod 2) :
    dotProduct x (S.mulVec x) = dotProduct x (Matrix.diag S) := by
  let L : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j ↦ if i < j then S i j else 0
  let D₀ : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.diagonal (Matrix.diag S)
  have hdec : S = L + D₀ + L.transpose := symm_decomp_upper_diag hS
  conv_lhs => rw [hdec]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  have hLT : dotProduct x (L.transpose.mulVec x) = dotProduct x (L.mulVec x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hcancel : dotProduct x (L.mulVec x) + dotProduct x (D₀.mulVec x) +
      dotProduct x (L.transpose.mulVec x) = dotProduct x (D₀.mulVec x) := by
    rw [hLT, add_right_comm, zmod2_add_self, zero_add]
  rw [hcancel]
  dsimp [D₀, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_comm (x i) (Matrix.diag S i), mul_assoc,
    zmod2_mul_self, mul_comm]
  rfl

/-- **Zero-Diagonal Symmetric Matrix Modification & Upper-Triangular Decomposition over
$\mathbb{F}_2$**: given any symmetric matrix $S \in \mathrm{Mat}_{n \times n}(\mathrm{ZMod}\,2)$,
there exist a zero-diagonal symmetric matrix $B$ and an upper-triangular matrix $A$ such that
$B = A + A^{\mathrm{T}}$ and $B x = S x$ whenever $\langle x, \mathrm{diag}(S) \rangle = 0$. -/
theorem exists_isSymm_diag_zero_and_upperTriangular {n : ℕ}
    {S : Matrix (Fin n) (Fin n) (ZMod 2)} (hS : S.IsSymm) :
    ∃ B A : Matrix (Fin n) (Fin n) (ZMod 2),
      B.IsSymm ∧ (∀ i, B i i = 0) ∧ B = A + A.transpose ∧
        ∀ x : Fin n → ZMod 2, dotProduct x (Matrix.diag S) = 0 → B.mulVec x = S.mulVec x := by
  let d : Fin n → ZMod 2 := Matrix.diag S
  by_cases hd0 : d = 0
  · let A : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j ↦ if i < j then S i j else 0
    have hdiag0 : ∀ i, S i i = 0 := fun i ↦ congrFun hd0 i
    have hD₀ : Matrix.diagonal (Matrix.diag S) = 0 := by
      ext i j; simp [Matrix.diagonal_apply, hdiag0]
    have hBA : S = A + A.transpose := by
      have hdec : S = A + Matrix.diagonal (Matrix.diag S) + A.transpose :=
        symm_decomp_upper_diag hS
      rw [hD₀, add_zero] at hdec
      exact hdec
    exact ⟨S, A, hS, hdiag0, hBA, fun _ _ ↦ rfl⟩
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd0
    have hdi₀ : d i₀ = 1 := by
      rcases zmod2_eq_zero_or_one (d i₀) with h0 | h1
      · exact absurd h0 hi₀
      · exact h1
    let w : Fin n → ZMod 2 := Pi.single i₀ 1
    have hwd : dotProduct w d = 1 := by simp [w, hdi₀]
    let π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      LinearMap.id + LinearMap.smulRight
        { toFun := fun a ↦ dotProduct a d
          map_add' := fun a₁ a₂ ↦ add_dotProduct a₁ a₂ d
          map_smul' := fun r a ↦ by simp [smul_dotProduct] } w
    have hπ_apply : ∀ a, π a = a + (dotProduct a d) • w := fun _ ↦ rfl
    have hπ_ortho : ∀ a, dotProduct (π a) d = 0 := by
      intro a
      rw [hπ_apply, add_dotProduct, smul_dotProduct, hwd, smul_eq_mul, mul_one, zmod2_add_self]
    let γ : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 := fun a b ↦
      dotProduct (π a) (S.mulVec (π b)) +
        dotProduct a d * dotProduct w (S.mulVec (π b)) +
        dotProduct b d * dotProduct w (S.mulVec (π a))
    have hγ_symm : ∀ a b, γ a b = γ b a := by
      intro a b
      have hmid : dotProduct (π a) (S.mulVec (π b)) = dotProduct (π b) (S.mulVec (π a)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hS.eq, dotProduct_comm]
      dsimp [γ]
      rw [hmid]
      abel
    have hγ_diag : ∀ a, γ a a = 0 := by
      intro a
      dsimp [γ]
      rw [dotProduct_mulVec_self_eq_diag hS (π a), hπ_ortho a, zero_add, zmod2_add_self]
    let B : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j ↦ γ (Pi.single i 1) (Pi.single j 1)
    have hB_symm : B.IsSymm := by
      ext i j; exact hγ_symm (Pi.single j 1) (Pi.single i 1)
    have hB_diag0 : ∀ i, B i i = 0 := fun i ↦ hγ_diag (Pi.single i 1)
    let A : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j ↦ if i < j then B i j else 0
    have hD₀ : Matrix.diagonal (Matrix.diag B) = 0 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.diag_apply, hB_diag0]
    have hBA : B = A + A.transpose := by
      have hdec : B = A + Matrix.diagonal (Matrix.diag B) + A.transpose :=
        symm_decomp_upper_diag hB_symm
      rw [hD₀, add_zero] at hdec
      exact hdec
    refine ⟨B, A, hB_symm, hB_diag0, hBA, ?_⟩
    intro x hxd
    have hπx : π x = x := by rw [hπ_apply, hxd, zero_smul, add_zero]
    ext i
    have hexp : x = ∑ j : Fin n, x j • Pi.single j 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hγ_lin : ∀ (a : Fin n → ZMod 2) (c₁ c₂ : ZMod 2) (b₁ b₂ : Fin n → ZMod 2),
        γ a (c₁ • b₁ + c₂ • b₂) = c₁ * γ a b₁ + c₂ * γ a b₂ := by
      intro a c₁ c₂ b₁ b₂
      dsimp [γ]
      rw [map_add, map_smul, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, add_dotProduct, smul_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul]
      ring
    have hγ_sum : ∀ s : Finset (Fin n),
        γ (Pi.single i 1) (∑ j ∈ s, x j • Pi.single j 1) =
          ∑ j ∈ s, x j * γ (Pi.single i 1) (Pi.single j 1) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [γ]
      | cons j s hjs ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have h1 := hγ_lin (Pi.single i 1) (x j) 1 (Pi.single j 1) (∑ k ∈ s, x k • Pi.single k 1)
        simpa [one_smul, one_mul, ih] using h1
    have hBx : (B.mulVec x) i = γ (Pi.single i 1) x := by
      have h1 : (B.mulVec x) i = ∑ j : Fin n, γ (Pi.single i 1) (Pi.single j 1) * x j := rfl
      rw [h1]
      conv_rhs => rw [hexp]
      rw [hγ_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hBx]
    dsimp [γ]
    rw [hπx, hxd, zero_mul, add_zero, ← smul_eq_mul, ← smul_dotProduct, ← add_dotProduct]
    have hrec : π (Pi.single i 1) + dotProduct (Pi.single i 1) d • w = Pi.single i 1 := by
      rw [hπ_apply, add_assoc, f2Vec_add_self, add_zero]
    rw [hrec, single_dotProduct, one_mul]

/-- Predicate that $f : \mathbb{F}_2^n \to \mathbb{R}$ is represented as $f(x) = (-1)^{P(x)}$ by an
$n$-variate polynomial $P \in \mathbb{F}_2[X_1, \dots, X_n]$ of total degree at most $d$. -/
@[expose] def HasSignPolyDegreeLE {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ d ∧
    ∀ x : Fin n → ZMod 2, f x = f2Sign (MvPolynomial.eval x P)

/-- Every function satisfying `HasSignPolyDegreeLE d f` is Boolean-valued. -/
theorem HasSignPolyDegreeLE.isF2BoolFun {n d : ℕ} {f : (Fin n → ZMod 2) → ℝ}
    (hf : HasSignPolyDegreeLE d f) : IsF2BoolFun f := by
  rcases hf with ⟨P, _, hP⟩
  intro x; rw [hP x]; exact f2Sign_eq_one_or_neg_one _

/-- Monotonicity of `HasSignPolyDegreeLE` in the degree bound. -/
theorem HasSignPolyDegreeLE.mono {n d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {f : (Fin n → ZMod 2) → ℝ}
    (hf : HasSignPolyDegreeLE d₁ f) : HasSignPolyDegreeLE d₂ f := by
  rcases hf with ⟨P, hdeg, hP⟩
  exact ⟨P, hdeg.trans hle, hP⟩

private noncomputable def shiftPoly {n : ℕ} (y : Fin n → ZMod 2) :
    MvPolynomial (Fin n) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (y i)

private lemma eval_shiftPoly {n : ℕ} (y x : Fin n → ZMod 2)
    (P : MvPolynomial (Fin n) (ZMod 2)) :
    MvPolynomial.eval x (shiftPoly y P) = MvPolynomial.eval (x + y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftPoly]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, ih]
    simp [shiftPoly]

private lemma totalDegree_shiftPoly_le {n : ℕ} (y : Fin n → ZMod 2)
    (P : MvPolynomial (Fin n) (ZMod 2)) :
    (shiftPoly y P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  have hlin : ∀ i : Fin n,
      (MvPolynomial.X i + MvPolynomial.C (y i) :
        MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    exact max_le le_rfl (Nat.zero_le 1)
  have hmon : shiftPoly y (MvPolynomial.monomial m (P.coeff m)) =
      MvPolynomial.C (P.coeff m) *
        ∏ i ∈ m.support, (MvPolynomial.X i + MvPolynomial.C (y i)) ^ m i := by
    rw [shiftPoly, MvPolynomial.aeval_monomial]
    rfl
  rw [hmon]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hpow : ∑ i ∈ m.support,
      ((MvPolynomial.X i + MvPolynomial.C (y i) :
        MvPolynomial (Fin n) (ZMod 2)) ^ m i).totalDegree ≤
      ∑ i ∈ m.support, m i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simpa using Nat.mul_le_mul_left (m i) (hlin i)
  exact hpow.trans (MvPolynomial.le_totalDegree hm)

private lemma totalDegree_pow_X_add_C_sub {n : ℕ} (i : Fin n) (b : ZMod 2) :
    ∀ a : ℕ, 1 ≤ a →
      ((MvPolynomial.X i + MvPolynomial.C b : MvPolynomial (Fin n) (ZMod 2)) ^ a +
        MvPolynomial.X i ^ a).totalDegree ≤ a - 1
  | 0, ha => absurd ha (by omega)
  | 1, _ => by
    have h1 : (MvPolynomial.X i + MvPolynomial.C b : MvPolynomial (Fin n) (ZMod 2)) ^ 1 +
        MvPolynomial.X i ^ 1 = MvPolynomial.C b := by
      rw [pow_one, pow_one, add_comm (MvPolynomial.X i), add_assoc, CharTwo.add_self_eq_zero,
        add_zero]
    rw [h1, MvPolynomial.totalDegree_C]
  | a + 2, _ => by
    have ih := totalDegree_pow_X_add_C_sub i b (a + 1) (by omega)
    set Xb : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X i + MvPolynomial.C b
    set Xi : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X i
    have hstep : Xb ^ (a + 2) + Xi ^ (a + 2) =
        Xb * (Xb ^ (a + 1) + Xi ^ (a + 1)) + MvPolynomial.C b * Xi ^ (a + 1) := by
      have h1 : Xb ^ (a + 2) + Xi ^ (a + 2) = Xb * Xb ^ (a + 1) + Xi * Xi ^ (a + 1) := by
        rw [pow_succ' Xb (a + 1), pow_succ' Xi (a + 1)]
      have h2 : Xb * (Xb ^ (a + 1) + Xi ^ (a + 1)) =
          Xb * Xb ^ (a + 1) + (Xi * Xi ^ (a + 1) + MvPolynomial.C b * Xi ^ (a + 1)) := by
        dsimp [Xb]; ring
      rw [h1, h2]
      set U := Xb * Xb ^ (a + 1)
      set V := Xi * Xi ^ (a + 1)
      set W := MvPolynomial.C b * Xi ^ (a + 1)
      calc U + V
          = U + V + (W + W) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (U + (V + W)) + W := by abel
    rw [hstep]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hXb_deg : Xb.totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans ?_
        rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
        exact max_le le_rfl (Nat.zero_le 1)
      omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
      omega

private lemma totalDegree_shiftPoly_monomial_add_le {n : ℕ} (y : Fin n → ZMod 2)
    (m : Fin n →₀ ℕ) :
    (shiftPoly y (MvPolynomial.monomial m 1) + MvPolynomial.monomial m 1).totalDegree ≤
      (m.sum fun _ e ↦ e) - 1 := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    have h0 : shiftPoly y (MvPolynomial.monomial 0 1) + MvPolynomial.monomial 0 1 = 0 := by
      simp [shiftPoly, CharTwo.add_self_eq_zero]
    rw [h0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  | @single_add i a m' hi ha ih =>
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
    have hsum_deg : (Finsupp.single i a + m').sum (fun _ e ↦ e) =
        a + m'.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    have hsplit : MvPolynomial.monomial (Finsupp.single i a + m') (1 : ZMod 2) =
        MvPolynomial.X i ^ a * MvPolynomial.monomial m' 1 := by
      symm
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    set M' : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.monomial m' 1
    set Xb : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X i + MvPolynomial.C (y i)
    set Xi : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X i
    have hshiftX : shiftPoly y (Xi ^ a * M') = Xb ^ a * shiftPoly y M' := by
      simp [shiftPoly, Xb, Xi, map_mul, map_pow]
    have hident : Xb ^ a * shiftPoly y M' + Xi ^ a * M' =
        (Xb ^ a + Xi ^ a) * shiftPoly y M' + Xi ^ a * (shiftPoly y M' + M') := by
      calc Xb ^ a * shiftPoly y M' + Xi ^ a * M'
          = Xb ^ a * shiftPoly y M' + Xi ^ a * M' +
              (Xi ^ a * shiftPoly y M' + Xi ^ a * shiftPoly y M') := by
                rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (Xb ^ a * shiftPoly y M' + Xi ^ a * shiftPoly y M') +
              (Xi ^ a * shiftPoly y M' + Xi ^ a * M') := by abel
        _ = (Xb ^ a + Xi ^ a) * shiftPoly y M' + Xi ^ a * (shiftPoly y M' + M') := by ring
    rw [hsplit, hshiftX, hident, hsum_deg]
    have hM'_deg : M'.totalDegree = m'.sum fun _ e ↦ e :=
      MvPolynomial.totalDegree_monomial m' one_ne_zero
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (Xb ^ a + Xi ^ a).totalDegree ≤ a - 1 :=
        totalDegree_pow_X_add_C_sub i (y i) a ha1
      have h2 := (totalDegree_shiftPoly_le y M').trans_eq hM'_deg
      omega
    · by_cases hm'0 : m' = 0
      · subst hm'0
        have hM'1 : shiftPoly y M' + M' = 0 := by
          simp [M', shiftPoly, CharTwo.add_self_eq_zero]
        rw [hM'1, mul_zero, MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _
      · have hm'_pos : 1 ≤ m'.sum fun _ e ↦ e := by
          obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm'0
          have hj_pos : 1 ≤ m' j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          exact hj_pos.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X_pow]
        omega

/-- **Degree Lowering under Directional Differentiation**: if $f$ has a Boolean sign polynomial
representation of degree at most $d + 1$, then for every direction $y \in \mathbb{F}_2^n$,
$f_y(x) = f(x) f(x + y)$ has a Boolean sign polynomial representation of degree at most $d$. -/
theorem HasSignPolyDegreeLE.f2Deriv {n d : ℕ} {f : (Fin n → ZMod 2) → ℝ}
    (hf : HasSignPolyDegreeLE (d + 1) f) (y : Fin n → ZMod 2) :
    HasSignPolyDegreeLE d (f2Deriv y f) := by
  classical
  rcases hf with ⟨P, hdeg, hP⟩
  let Q : MvPolynomial (Fin n) (ZMod 2) := shiftPoly y P + P
  refine ⟨Q, ?_, ?_⟩
  · have hQ_sum : Q = ∑ m ∈ P.support,
        MvPolynomial.C (P.coeff m) *
          (shiftPoly y (MvPolynomial.monomial m 1) + MvPolynomial.monomial m 1) := by
      have hPas : P = ∑ m ∈ P.support,
          MvPolynomial.C (P.coeff m) * MvPolynomial.monomial m 1 := by
        conv_lhs => rw [P.as_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.C_mul_monomial, mul_one]
      dsimp [Q]
      conv_lhs => rw [hPas]
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hC : shiftPoly y (MvPolynomial.C (P.coeff m)) =
          MvPolynomial.C (P.coeff m) := by simp [shiftPoly]
      rw [map_mul, hC, mul_add]
    rw [hQ_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hm_le : (m.sum fun _ e ↦ e) ≤ d + 1 := (MvPolynomial.le_totalDegree hm).trans hdeg
    exact (totalDegree_shiftPoly_monomial_add_le y m).trans (by omega)
  · intro x
    rw [f2Deriv_eq_sp, hP x, hP (x + y)]
    dsimp [Q]
    rw [map_add, eval_shiftPoly, f2Sign_add, mul_comm]

/-- A degree-$0$ Boolean sign polynomial is constant $\pm 1$, hence satisfies
`realGowersNorm 1 g = 1`. -/
theorem HasSignPolyDegreeLE.realGowersNorm_one_eq_one {n : ℕ} {g : (Fin n → ZMod 2) → ℝ}
    (hg : HasSignPolyDegreeLE 0 g) : realGowersNorm 1 g = 1 := by
  rcases hg with ⟨P, hdeg, hP⟩
  have hP_const : P = MvPolynomial.C (MvPolynomial.constantCoeff P) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hg_const : ∀ x, g x = f2Sign (MvPolynomial.constantCoeff P) := by
    intro x; rw [hP x, hP_const]; simp
  rw [realGowersNorm_one_eq_abs_expect]
  simp_rw [hg_const]
  simp

/-- Every Boolean sign polynomial of degree at most $d$ has $(d + 1)$-st Gowers uniformity norm
equal to $1$. -/
theorem HasSignPolyDegreeLE.realGowersNorm_succ_eq_one {n : ℕ} :
    ∀ {d : ℕ} {g : (Fin n → ZMod 2) → ℝ},
      HasSignPolyDegreeLE d g → realGowersNorm (d + 1) g = 1
  | 0, _, hg => hg.realGowersNorm_one_eq_one
  | d + 1, g, hg => by
    have hpow : realGowersNorm (d + 2) g ^ (2 ^ (d + 2)) = 1 := by
      rw [realGowersNorm_succ_pow_eq_expect_deriv (by omega : 1 ≤ d + 1)]
      have hy : ∀ y : Fin n → ZMod 2,
          realGowersNorm (d + 1) (fun x ↦ g x * g (x + y)) ^ (2 ^ (d + 1)) = 1 := by
        intro y
        have hd := (hg.f2Deriv y).realGowersNorm_succ_eq_one
        change realGowersNorm (d + 1) (PaperLib.QuadraticFourier.f2Deriv y g) ^ (2 ^ (d + 1)) = 1
        rw [hd, one_pow]
      simp_rw [hy]
      simp
    have hnn : 0 ≤ realGowersNorm (d + 2) g := realGowersNorm_nonneg (by omega) g
    have h1 : realGowersNorm (d + 2) g ^ (2 ^ (d + 2)) = (1 : ℝ) ^ (2 ^ (d + 2)) := by
      rw [hpow, one_pow]
    exact (pow_left_inj₀ hnn zero_le_one (by positivity)).mp h1

/-- **Quadratic Phase Invariance of $U^3(\mathbb{F}_2^n)$**: multiplying $f : \mathbb{F}_2^n \to
\mathbb{R}$ by a degree-$2$ Boolean sign polynomial $g$ leaves $\|f\|_{U^3}$ unchanged. -/
theorem realGowersNorm_three_mul_of_hasSignPolyDegreeLE_two {n : ℕ}
    (f : (Fin n → ZMod 2) → ℝ) {g : (Fin n → ZMod 2) → ℝ}
    (hg : HasSignPolyDegreeLE 2 g) :
    realGowersNorm 3 (f * g) = realGowersNorm 3 f := by
  have hg3 : ∀ y₁ y₂ y₃ x : Fin n → ZMod 2,
      f2Deriv y₃ (f2Deriv y₂ (f2Deriv y₁ g)) x = 1 := by
    intro y₁ y₂ y₃ x
    have hdeg0 : HasSignPolyDegreeLE 0 (f2Deriv y₂ (f2Deriv y₁ g)) :=
      (hg.f2Deriv y₁).f2Deriv y₂
    rcases hdeg0 with ⟨P, hdegP, hP⟩
    have hP_const : P = MvPolynomial.C (MvPolynomial.constantCoeff P) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdegP)
    simp_rw [f2Deriv_eq_sp] at hP ⊢
    rw [hP x, hP (x + y₃), hP_const]
    simp
  have hpow8 : realGowersNorm 3 (f * g) ^ 8 = realGowersNorm 3 f ^ 8 := by
    have h8 : 2 ^ 3 = 8 := rfl
    rw [← h8, realGowersNorm_pow_two_pow (by norm_num), realGowersNorm_pow_two_pow (by norm_num)]
    refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun h _ ↦ ?_
    simp_rw [Pi.mul_apply, Finset.prod_mul_distrib]
    suffices hg_prod : (∏ ω : Fin 3 → Bool, g (x + AddCommGroup.cubeShift ω h)) = 1 by
      rw [hg_prod, mul_one]
    let eqv3 : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        invFun := fun ω ↦ (ω 0, ω 1, ω 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ω ↦ by ext i; fin_cases i <;> rfl }
    rw [← Fintype.prod_equiv eqv3 _ _ (fun _ ↦ rfl)]
    have heqv3 : ∀ a b c : Bool, eqv3 (a, b, c) = ![a, b, c] := fun _ _ _ ↦ rfl
    have h2 : ∀ a b c : Bool, (![a, b, c] : Fin 3 → Bool) 2 = c := fun _ _ _ ↦ rfl
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, heqv3, AddCommGroup.cubeShift_def,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2, Bool.false_eq_true,
      ↓reduceIte, add_zero, zero_add]
    have hmatch := hg3 (h 0) (h 1) (h 2) x
    simp_rw [f2Deriv_eq_sp] at hmatch
    have hring :
        (g (x + (h 0 + h 1 + h 2)) * g (x + (h 0 + h 1)) *
          (g (x + (h 0 + h 2)) * g (x + h 0))) *
        (g (x + (h 1 + h 2)) * g (x + h 1) * (g (x + h 2) * g x)) =
        g x * g (x + h 0) * (g (x + h 1) * g (x + h 1 + h 0)) *
        (g (x + h 2) * g (x + h 2 + h 0) * (g (x + h 2 + h 1) * g (x + h 2 + h 1 + h 0))) := by
      have ha1 : x + (h 0 + h 1 + h 2) = x + h 2 + h 1 + h 0 := by abel
      have ha2 : x + (h 0 + h 1) = x + h 1 + h 0 := by abel
      have ha3 : x + (h 0 + h 2) = x + h 2 + h 0 := by abel
      have ha4 : x + (h 1 + h 2) = x + h 2 + h 1 := by abel
      rw [ha1, ha2, ha3, ha4]
      ring
    rw [hring, hmatch]
  exact (pow_left_inj₀ (realGowersNorm_nonneg (by norm_num) _)
    (realGowersNorm_nonneg (by norm_num) _) (by norm_num)).mp hpow8

private theorem deriv_fourier_witness_bent_f2_four :
    ∃ f : (Fin 4 → ZMod 2) → ℝ,
      Nontrivial (Fin 4 → ZMod 2) ∧
      IsF2BoolFun f ∧
      HasSignPolyDegreeLE 2 f ∧
      realGowersNorm 3 f = 1 ∧
      realGowersNorm 2 f < 1 := by
  let P : MvPolynomial (Fin 4) (ZMod 2) :=
    MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3
  let f : (Fin 4 → ZMod 2) → ℝ := fun x ↦ f2Sign (MvPolynomial.eval x P)
  have hnt : Nontrivial (Fin 4 → ZMod 2) :=
    ⟨⟨0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩⟩
  have hdeg : HasSignPolyDegreeLE 2 f := by
    refine ⟨P, ?_, fun _ ↦ rfl⟩
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  have hu3 : realGowersNorm 3 f = 1 := hdeg.realGowersNorm_succ_eq_one
  have hu2_pow : realGowersNorm 2 f ^ 4 = 1 / 16 := by
    rw [realGowersNorm_two_pow_four_eq_sum_pow_four]
    have hf_eval : ∀ x : Fin 4 → ZMod 2, f x = f2Sign (x 0 * x 1 + x 2 * x 3) := by
      intro x; simp [f, P]
    have hhat : ∀ α : Fin 4 → ZMod 2, f2Fourier f α ^ 4 = (1 / 4 : ℝ) ^ 4 := by
      intro α
      rw [f2Fourier_eq_sp]
      simp_rw [hf_eval, f2Walsh_def, dotProduct, Fin.sum_univ_four,
        Fintype.expect_eq_sum_div_card]
      have hcard : (Fintype.card (Fin 4 → ZMod 2) : ℝ) = 16 := by
        rw [show Fintype.card (Fin 4 → ZMod 2) = 16 by decide]; norm_num
      rw [hcard]
      have hfactor :
          (∑ x : Fin 4 → ZMod 2,
            f2Sign (x 0 * x 1 + x 2 * x 3) *
              f2Sign (α 0 * x 0 + α 1 * x 1 + α 2 * x 2 + α 3 * x 3)) =
          (∑ x0 : ZMod 2, ∑ x1 : ZMod 2, f2Sign (x0 * x1 + α 0 * x0 + α 1 * x1)) *
            (∑ x2 : ZMod 2, ∑ x3 : ZMod 2, f2Sign (x2 * x3 + α 2 * x2 + α 3 * x3)) := by
        let eqv4 : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ≃ (Fin 4 → ZMod 2) :=
          { toFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
            invFun := fun x ↦ (x 0, x 1, x 2, x 3)
            left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
            right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
        rw [← Fintype.sum_equiv eqv4 _ _ (fun _ ↦ rfl)]
        have heqv4 : ∀ a b c d : ZMod 2, eqv4 (a, b, c, d) = ![a, b, c, d] :=
          fun _ _ _ _ ↦ rfl
        simp only [Fintype.sum_prod_type, heqv4]
        have hidx : ∀ a b c d : ZMod 2,
            (![a, b, c, d] : Fin 4 → ZMod 2) 2 = c ∧ (![a, b, c, d] : Fin 4 → ZMod 2) 3 = d :=
          fun _ _ _ _ ↦ ⟨rfl, rfl⟩
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun x1 _ ↦
          Finset.sum_congr rfl fun x2 _ ↦ Finset.sum_congr rfl fun x3 _ ↦ ?_
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h23 := hidx x0 x1 x2 x3
        rw [h23.1, h23.2, ← f2Sign_add, ← f2Sign_add]
        congr 1; ring
      have hpair_sq : ∀ u v : ZMod 2,
          (∑ a : ZMod 2, ∑ b : ZMod 2, f2Sign (a * b + u * a + v * b)) ^ 2 = 4 := by
        have hz2 : ∀ g : ZMod 2 → ℝ, (∑ a : ZMod 2, g a) = g 0 + g 1 := by
          intro g
          have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
          rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
        intro u v
        simp_rw [hz2]
        have hdec : ∀ u v : ZMod 2,
            ((if 0 * 0 + u * 0 + v * 0 = (0 : ZMod 2) then (1 : ℤ) else -1) +
              (if 0 * 1 + u * 0 + v * 1 = 0 then 1 else -1) +
              ((if 1 * 0 + u * 1 + v * 0 = 0 then 1 else -1) +
                (if 1 * 1 + u * 1 + v * 1 = 0 then 1 else -1))) ^ 2 = 4 := by decide
        have hcast := congrArg (Int.cast (R := ℝ)) (hdec u v)
        simpa [f2Sign_def] using hcast
      rw [hfactor]
      have hsq1 := hpair_sq (α 0) (α 1)
      have hsq2 := hpair_sq (α 2) (α 3)
      set S1 := ∑ x0 : ZMod 2, ∑ x1 : ZMod 2, f2Sign (x0 * x1 + α 0 * x0 + α 1 * x1)
      set S2 := ∑ x2 : ZMod 2, ∑ x3 : ZMod 2, f2Sign (x2 * x3 + α 2 * x2 + α 3 * x3)
      calc (S1 * S2 / 16) ^ 4
          = (S1 ^ 2) ^ 2 * (S2 ^ 2) ^ 2 / 16 ^ 4 := by ring
        _ = 4 ^ 2 * 4 ^ 2 / 16 ^ 4 := by rw [hsq1, hsq2]
        _ = (1 / 4 : ℝ) ^ 4 := by norm_num
    simp_rw [hhat]
    rw [Finset.sum_const, Finset.card_univ,
      show Fintype.card (Fin 4 → ZMod 2) = 16 by decide, nsmul_eq_mul]
    norm_num
  have hu2_lt : realGowersNorm 2 f < 1 := by
    by_contra hge1
    have hge1' : 1 ≤ realGowersNorm 2 f := not_lt.mp hge1
    have hp : (1 : ℝ) ^ 4 ≤ realGowersNorm 2 f ^ 4 :=
      pow_le_pow_left₀ zero_le_one hge1' 4
    linarith [hu2_pow]
  exact ⟨f, hnt, hdeg.isF2BoolFun, hdeg, hu3, hu2_lt⟩

end SymplecticAndSignPoly

end PaperLib.QuadraticFourier
