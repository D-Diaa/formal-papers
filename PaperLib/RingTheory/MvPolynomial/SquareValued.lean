module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import Mathlib.FieldTheory.Finite.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CafureMatera
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Square-Valued Multivariate Polynomials over Finite Fields

Domain-agnostic multivariate polynomial theory governing when a polynomial
$f \in \mathbb{F}_q[X_\sigma]$ taking only square values on $\mathbb{F}_q^\sigma$ is the square
of a polynomial in $\mathbb{F}_q[X_\sigma]$:

1. **Irreducibility of $Y^2 - f$**: over any integral domain $R$, $Y^2 - f$ is irreducible in
   $R[Y]$ (and $Y^2 - f(X)$ is irreducible in $R[X_\sigma, Y]$) iff $f$ is not a square; over any
   field $K$, $Y^2 - f(X)$ is absolutely irreducible iff $f$ is not a square over $\overline{K}$.
2. **Frobenius anti-invariance dichotomy over finite fields**: over any finite field $F$, if
   $Y^2 - f(X)$ is not absolutely irreducible, then either $f$ is a square in $F[X_\sigma]$, or
   $f = c h^2$ for a nonsquare $c \in F$ and $h \in F[X_\sigma]$ — equivalently, $f = g^2$ over a
   quadratic extension $E / F$ inside $\overline{F}$ with $g^\sigma = -g$ under the $F$-Frobenius
   automorphism $\sigma$ of $E$.
3. **Low-degree square-valued polynomials**: over a finite field $F$ of odd characteristic, no
   polynomial of total degree $1$ takes only square values, and whenever $|F| \ge 5$, every
   polynomial of total degree at most $2$ taking only square values is a square in $F[X_\sigma]$
   (sharp at $|F| = 3$ via $2 X_0^2 + 1 \in \mathbb{F}_3[X_0]$).
4. **Unconditional large-field square-valued polynomial theorem**: combining the Frobenius
   dichotomy, affine Schwartz--Zippel, and the unconditional Cafure--Matera affine hypersurface
   point-count bound, every $f \in F[X_\sigma]$ over a finite field $F$ of odd characteristic with
   $(\deg f)^6 \le |F|$ taking only square values on $F^\sigma$ is a square in $F[X_\sigma]$.

## Main declarations

* `Polynomial.irreducible_X_sq_sub_C_iff`, `Polynomial.not_irreducible_X_sq_sub_C_iff`,
  `MvPolynomial.irreducible_X_none_sq_sub_rename_some_iff`,
  `MvPolynomial.not_irreducible_X_none_sq_sub_rename_some_iff`,
  `MvPolynomial.isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_algebraicClosure`.
* `MvPolynomial.isSquare_or_exists_nonSquare_mul_sq_of_not_isAbsolutelyIrreducible`,
  `MvPolynomial.isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_of_finite`,
  `MvPolynomial.isSquare_or_exists_finrank_two_frobenius_neg_of_not_isAbsolutelyIrreducible`,
  `MvPolynomial.not_isAbsolutelyIrreducible_X_none_sq_sub_iff_isSquare_or_nonSquare_mul_sq`,
  `MvPolynomial.not_isAbsolutelyIrreducible_X_none_sq_sub_iff_finrank_two_frobenius_neg`.
* `MvPolynomial.not_forall_eval_isSquare_of_totalDegree_eq_one`,
  `MvPolynomial.isSquare_of_totalDegree_le_two_of_forall_eval_isSquare`.
* `MvPolynomial.totalDegree_X_none_sq_sub_rename_some_of_two_le`,
  `MvPolynomial.affineHypersurfaceCard_X_none_sq_sub_rename_some_add`,
  `MvPolynomial.isSquare_of_forall_eval_isSquare`,
  `MvPolynomial.isSquare_of_totalDegree_le_of_forall_eval_isSquare`,
  `MvPolynomial.even_and_exists_eq_sq_and_isHomogeneous_of_forall_eval_isSquare`,
  `MvPolynomial.exists_eq_sq_and_isHomogeneous_of_forall_eval_isSquare`.
* `MvPolynomial.isAbsolutelyIrreducible_X_none_sq_sub_X_some_zmod_three`,
  `MvPolynomial.not_isSquare_and_not_isAbsolutelyIrreducible_zmod_three`,
  `MvPolynomial.exists_totalDegree_two_forall_eval_isSquare_not_isSquare_zmod_three`.
-/

@[expose] public section

/-! ### 1. Irreducibility of `Y ^ 2 - f` over integral domains -/

section UnivariateQuadraticIrreducibility

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain $R$, the quadratic polynomial $X^2 - C f \in R[X]$ is irreducible
if and only if $f$ is not a square in $R$. -/
theorem irreducible_X_sq_sub_C_iff (f : R) :
    Irreducible (X ^ 2 - C f : R[X]) ↔ ¬ IsSquare f := by
  have hmon : (X ^ 2 - C f : R[X]).Monic := monic_X_pow_sub_C f (by decide)
  have hdeg : (X ^ 2 - C f : R[X]).natDegree = 2 := natDegree_X_pow_sub_C f
  refine ⟨fun hirr ⟨g, hg⟩ ↦ ?_, fun hnsq ↦ ?_⟩
  · have hfac : (X ^ 2 - C f : R[X]) = (X - C g) * (X + C g) := by rw [hg, map_mul]; ring
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have h0 := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at h0; omega
    · have h0 := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_add_C] at h0; omega
  · refine ⟨fun hu ↦ by have h0 := natDegree_eq_zero_of_isUnit hu; omega, fun P Q hPQ ↦ ?_⟩
    have hP0 : P ≠ 0 := fun h0 ↦ hmon.ne_zero (by simp [hPQ, h0])
    have hQ0 : Q ≠ 0 := fun h0 ↦ hmon.ne_zero (by simp [hPQ, h0])
    have hsum : P.natDegree + Q.natDegree = 2 := by
      rw [← natDegree_mul hP0 hQ0, ← hPQ, hdeg]
    have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hPQ, hmon.leadingCoeff]
    by_cases hPd : P.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero hPd, show P.coeff 0 = P.leadingCoeff by rw [leadingCoeff, hPd]]
      exact (isUnit_iff_exists_inv.mpr ⟨Q.leadingCoeff, hlc⟩).map C
    · by_cases hQd : Q.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hQd,
          show Q.coeff 0 = Q.leadingCoeff by rw [leadingCoeff, hQd]]
        exact (isUnit_iff_exists_inv.mpr
          ⟨P.leadingCoeff, mul_comm P.leadingCoeff Q.leadingCoeff ▸ hlc⟩).map C
      · exfalso
        have hP1 : P.natDegree = 1 := by omega
        have hQ1 : Q.natDegree = 1 := by omega
        have hPeq : P = C (P.coeff 1) * X + C (P.coeff 0) := by
          simpa [leadingCoeff, hP1] using eq_X_add_C_of_natDegree_le_one hP1.le
        have hQeq : Q = C (Q.coeff 1) * X + C (Q.coeff 0) := by
          simpa [leadingCoeff, hQ1] using eq_X_add_C_of_natDegree_le_one hQ1.le
        set a := P.coeff 1
        set c := P.coeff 0
        set b := Q.coeff 1
        set d := Q.coeff 0
        have hab : a * b = 1 := by simpa [a, b, leadingCoeff, hP1, hQ1] using hlc
        have hmul : P * Q = C (a * b) * X ^ 2 + C (a * d + c * b) * X + C (c * d) := by
          rw [hPeq, hQeq]; simp only [map_add, map_mul]; ring
        have hcoeff1 : a * d + c * b = 0 := by
          have h1 := congrArg (fun p : R[X] ↦ p.coeff 1) (hPQ.trans hmul)
          simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1
          simpa using h1.symm
        have hcoeff0 : c * d = -f := by
          have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) (hPQ.trans hmul)
          simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0
          simpa using h0.symm
        have hd : d = -(b * (c * b)) := by linear_combination b * hcoeff1 - d * hab
        exact hnsq ⟨b * c, by linear_combination hcoeff0 - c * hd⟩

/-- Over an integral domain $R$, the quadratic polynomial $X^2 - C f \in R[X]$ is reducible
(not irreducible) if and only if $f$ is a square in $R$. -/
theorem not_irreducible_X_sq_sub_C_iff (f : R) :
    ¬ Irreducible (X ^ 2 - C f : R[X]) ↔ IsSquare f := by
  rw [irreducible_X_sq_sub_C_iff, not_not]

end Polynomial

end UnivariateQuadraticIrreducibility

section MultivariateQuadraticIrreducibility

namespace MvPolynomial

private lemma optionEquivLeft_rename_some_eq {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    optionEquivLeft R σ (rename some f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain $R$, the polynomial $Y^2 - f(X) \in R[X_\sigma, Y]$ is irreducible
if and only if $f$ is not a square in $R[X_\sigma]$. -/
theorem irreducible_X_none_sq_sub_rename_some_iff (f : MvPolynomial σ R) :
    Irreducible (X none ^ 2 - rename some f : MvPolynomial (Option σ) R) ↔ ¬ IsSquare f := by
  rw [← MulEquiv.irreducible_iff (optionEquivLeft R σ).toMulEquiv]
  have hmap : (optionEquivLeft R σ).toMulEquiv (X none ^ 2 - rename some f) =
      Polynomial.X ^ 2 - Polynomial.C f := by
    change optionEquivLeft R σ (X none ^ 2 - rename some f) = _
    rw [map_sub, map_pow, optionEquivLeft_X_none, optionEquivLeft_rename_some_eq]
  rw [hmap]
  exact Polynomial.irreducible_X_sq_sub_C_iff f

/-- Over an integral domain $R$, the polynomial $Y^2 - f(X) \in R[X_\sigma, Y]$ is reducible
(not irreducible) if and only if $f$ is a square in $R[X_\sigma]$. -/
theorem not_irreducible_X_none_sq_sub_rename_some_iff (f : MvPolynomial σ R) :
    ¬ Irreducible (X none ^ 2 - rename some f : MvPolynomial (Option σ) R) ↔ IsSquare f := by
  rw [irreducible_X_none_sq_sub_rename_some_iff, not_not]

/-- Over any field $K$, the polynomial $Y^2 - f(X) \in K[X_\sigma, Y]$ is absolutely irreducible
if and only if the scalar extension of $f$ to $\overline{K}[X_\sigma]$ is not a square. -/
theorem isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_algebraicClosure
    {σ K : Type*} [Field K] (f : MvPolynomial σ K) :
    (X none ^ 2 - rename some f : MvPolynomial (Option σ) K).IsAbsolutelyIrreducible ↔
      ¬ IsSquare (f.map (algebraMap K (AlgebraicClosure K))) := by
  rw [isAbsolutelyIrreducible_iff, map_sub, map_pow, map_X, map_rename,
    irreducible_X_none_sq_sub_rename_some_iff]

end MvPolynomial

end MultivariateQuadraticIrreducibility

/-! ### 2. Frobenius anti-invariance dichotomy over finite fields -/

section FrobeniusDichotomy

namespace MvPolynomial

private lemma exists_map_algebraMap_eq_of_map_frobenius_eq {σ F Ω : Type*} [Field F] [Fintype F]
    [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] {g : MvPolynomial σ Ω}
    (hge : g.map ((FiniteField.frobeniusAlgEquivOfAlgebraic F Ω : Ω ≃ₐ[F] Ω) : Ω →+* Ω) = g) :
    ∃ g₀ : MvPolynomial σ F, g₀.map (algebraMap F Ω) = g := by
  classical
  have hcoeff : ∀ d : σ →₀ ℕ, ∃ c : F, algebraMap F Ω c = g.coeff d := fun d ↦ by
    refine (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (g.coeff d)).mp ?_
    simpa [coeff_map, FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using
      congrArg (fun p ↦ p.coeff d) hge
  choose c hc using hcoeff
  refine ⟨∑ d ∈ g.support, monomial d (c d), ?_⟩
  rw [map_sum]
  simpa only [map_monomial, hc] using g.support_sum_monomial_coeff

private lemma not_isAbsolutelyIrreducible_of_isSquare_C_mul
    {σ K : Type*} [Field K] {f : MvPolynomial σ K} {c : K} (hc : c ≠ 0)
    (hsq : IsSquare (C c * f)) :
    ¬ (X none ^ 2 - rename some f).IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_algebraicClosure, not_not]
  rcases hsq with ⟨h, hh⟩
  obtain ⟨β, hβ⟩ := IsAlgClosed.isSquare (algebraMap K (AlgebraicClosure K) c⁻¹)
  refine ⟨C β * h.map (algebraMap K (AlgebraicClosure K)), ?_⟩
  have hf : f = C c⁻¹ * (C c * f) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [hf, hh, map_mul, map_C, hβ, C_mul, map_mul]
  ring

private lemma exists_nonSquare_mul_sq_of_frobenius_neg {σ F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial σ F} {g : MvPolynomial σ (AlgebraicClosure F)}
    (hg : f.map (algebraMap F (AlgebraicClosure F)) = g * g)
    (hneg : g.map (FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F) :
      AlgebraicClosure F →+* AlgebraicClosure F) = -g)
    (hne : g.map (FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F) :
      AlgebraicClosure F →+* AlgebraicClosure F) ≠ g) :
    ∃ (c : F) (h : MvPolynomial σ F), ¬ IsSquare c ∧ f = C c * h ^ 2 := by
  set Ω := AlgebraicClosure F
  let σ_Ω : Ω ≃ₐ[F] Ω := FiniteField.frobeniusAlgEquivOfAlgebraic F Ω
  have hg0 : g ≠ 0 := fun h0 ↦ hne (by simp [h0])
  obtain ⟨d₀, hd₀⟩ := exists_coeff_ne_zero hg0
  set α : Ω := g.coeff d₀
  have hα_neg : σ_Ω α = -α := by
    simpa [coeff_map, σ_Ω] using congrArg (fun p ↦ p.coeff d₀) hneg
  have hα_not_fix : σ_Ω α ≠ α := fun hfix ↦ hne <| by
    have h2 : (2 : Ω) = 0 :=
      (mul_eq_zero.mp (show (2 : Ω) * α = 0 by linear_combination hα_neg - hfix)).resolve_right hd₀
    rw [hneg]; ext d; rw [coeff_neg]; linear_combination -(g.coeff d) * h2
  have hα_not_mem : α ∉ Set.range (algebraMap F Ω) := fun hmem ↦
    hα_not_fix ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap α).mpr hmem)
  have hα_sq_fix : (α ^ 2) ^ Fintype.card F = α ^ 2 := by
    change σ_Ω (α ^ 2) = α ^ 2; rw [map_pow, hα_neg, neg_sq]
  obtain ⟨c, hc⟩ :=
    (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (α ^ 2)).mp hα_sq_fix
  have hnsq_c : ¬ IsSquare c := by
    rintro ⟨r, rfl⟩
    have hsq0 : (α - algebraMap F Ω r) * (α + algebraMap F Ω r) = 0 := by
      have : α ^ 2 = algebraMap F Ω r * algebraMap F Ω r := by rw [← map_mul, hc]
      linear_combination this
    rcases mul_eq_zero.mp hsq0 with hsub | hadd
    · exact hα_not_mem ⟨r, (sub_eq_zero.mp hsub).symm⟩
    · exact hα_not_mem ⟨-r, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hadd).symm⟩
  let g' : MvPolynomial σ Ω := C α⁻¹ * g
  have hg'_fix : g'.map (σ_Ω : Ω →+* Ω) = g' := by
    dsimp only [g']
    rw [map_mul, map_C, RingHom.coe_coe, map_inv₀, hα_neg, inv_neg, map_neg, hneg]; ring
  obtain ⟨h, hh⟩ := exists_map_algebraMap_eq_of_map_frobenius_eq (F := F) hg'_fix
  refine ⟨c, h, hnsq_c, map_injective (algebraMap F Ω) (algebraMap F Ω).injective ?_⟩
  have hmul : g = C α * g' := by
    dsimp only [g']; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hd₀, C_1, one_mul]
  rw [map_mul, map_C, map_pow, hh, hc, hg, hmul, C_pow]; ring

/-- Over any finite field $F$, if $Y^2 - f(X) \in F[X_\sigma, Y]$ is not absolutely irreducible,
then either $f$ is a square in $F[X_\sigma]$ or $f = c h^2$ for some nonsquare $c \in F$ and
$h \in F[X_\sigma]$. -/
theorem isSquare_or_exists_nonSquare_mul_sq_of_not_isAbsolutelyIrreducible
    {σ F : Type*} [Field F] [Finite F] {f : MvPolynomial σ F}
    (hred : ¬ (X none ^ 2 - rename some f).IsAbsolutelyIrreducible) :
    IsSquare f ∨ ∃ c : F, ¬ IsSquare c ∧ ∃ h : MvPolynomial σ F, f = C c * h ^ 2 := by
  have : Fintype F := Fintype.ofFinite F
  rw [isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_algebraicClosure, not_not] at hred
  rcases hred with ⟨g, hg⟩
  set Ω := AlgebraicClosure F
  let σ_Ω : Ω ≃ₐ[F] Ω := FiniteField.frobeniusAlgEquivOfAlgebraic F Ω
  let g_σ : MvPolynomial σ Ω := g.map (σ_Ω : Ω →+* Ω)
  have hfix_f : (f.map (algebraMap F Ω)).map (σ_Ω : Ω →+* Ω) = f.map (algebraMap F Ω) := by
    rw [map_map]; exact congrArg (fun φ ↦ f.map φ) (RingHom.ext σ_Ω.commutes)
  have hsq_eq : (g - g_σ) * (g + g_σ) = 0 := by
    have hg_σ_sq : g_σ * g_σ = g * g := by dsimp only [g_σ]; rw [← map_mul, ← hg, hfix_f, hg]
    linear_combination -hg_σ_sq
  by_cases hge : g_σ = g
  · left
    obtain ⟨g₀, hg₀⟩ := exists_map_algebraMap_eq_of_map_frobenius_eq (F := F) hge
    exact ⟨g₀, map_injective (algebraMap F Ω) (algebraMap F Ω).injective
      (by rw [map_mul, hg₀, ← hg])⟩
  · right
    have hneg : g_σ = -g := by
      rcases mul_eq_zero.mp hsq_eq with hsub | hadd
      · exact (hge (sub_eq_zero.mp hsub).symm).elim
      · exact eq_neg_of_add_eq_zero_right hadd
    obtain ⟨c, h, hnsq, hf⟩ := exists_nonSquare_mul_sq_of_frobenius_neg hg hneg hge
    exact ⟨c, hnsq, h, hf⟩

/-- Over any finite field $F$, $Y^2 - f(X) \in F[X_\sigma, Y]$ is absolutely irreducible if and
only if $c \cdot f$ is not a square in $F[X_\sigma]$ for every nonzero $c \in F$. -/
theorem isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_of_finite
    {σ F : Type*} [Field F] [Finite F] (f : MvPolynomial σ F) :
    (X none ^ 2 - rename some f).IsAbsolutelyIrreducible ↔
      ∀ c : F, c ≠ 0 → ¬ IsSquare (C c * f) := by
  refine ⟨fun habs c hc hsq ↦ not_isAbsolutelyIrreducible_of_isSquare_C_mul hc hsq habs,
    fun hall ↦ ?_⟩
  by_contra hred
  rcases isSquare_or_exists_nonSquare_mul_sq_of_not_isAbsolutelyIrreducible hred with
    hsq | ⟨c, hnsq, h, hf⟩
  · exact hall 1 one_ne_zero (by simpa using hsq)
  · have hc0 : c ≠ 0 := fun h0 ↦ hnsq (h0 ▸ IsSquare.zero)
    refine hall c⁻¹ (inv_ne_zero hc0) ⟨h, ?_⟩
    rw [hf, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul, sq]

/-- **Frobenius Anti-Invariance Dichotomy**: over any finite field $F$, if
$Y^2 - f(X) \in F[X_\sigma, Y]$ is not absolutely irreducible, then either $f$ is a square in
$F[X_\sigma]$, or there exist a quadratic intermediate field $E / F$ inside $\overline{F}$
($[E : F] = 2$) and $g \in E[X_\sigma]$ such that $f = g^2$ in $E[X_\sigma]$ and $g^\sigma = -g$
for the $F$-Frobenius automorphism $\sigma$ of $E$. -/
theorem isSquare_or_exists_finrank_two_frobenius_neg_of_not_isAbsolutelyIrreducible
    {σ F : Type*} [Field F] [Fintype F] {f : MvPolynomial σ F}
    (hred : ¬ (X none ^ 2 - rename some f).IsAbsolutelyIrreducible) :
    IsSquare f ∨
      ∃ (E : IntermediateField F (AlgebraicClosure F)) (g : MvPolynomial σ E),
        Module.finrank F E = 2 ∧
        f.map (algebraMap F E) = g ^ 2 ∧
        g.map (FiniteField.frobeniusAlgEquivOfAlgebraic F E : E →+* E) = -g := by
  rcases isSquare_or_exists_nonSquare_mul_sq_of_not_isAbsolutelyIrreducible hred with
    hsq | ⟨c, hnsq, h, hf⟩
  · exact Or.inl hsq
  · right
    set Ω := AlgebraicClosure F
    obtain ⟨α, hα_mul⟩ := IsAlgClosed.isSquare (algebraMap F Ω c)
    have hα_sq : α ^ 2 = algebraMap F Ω c := by rw [sq, ← hα_mul]
    have hmin_irr : Irreducible (Polynomial.X ^ 2 - Polynomial.C c : Polynomial F) :=
      (Polynomial.irreducible_X_sq_sub_C_iff c).mpr hnsq
    have hmin : minpoly F α = Polynomial.X ^ 2 - Polynomial.C c := by
      refine (minpoly.eq_of_irreducible_of_monic hmin_irr ?_
        (Polynomial.monic_X_pow_sub_C c (by decide))).symm
      simp [hα_sq]
    let E : IntermediateField F Ω := IntermediateField.adjoin F {α}
    have hfin : Module.finrank F E = 2 := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin,
        Polynomial.natDegree_X_pow_sub_C]
    let β : E := IntermediateField.AdjoinSimple.gen F α
    have hβ_sq : β ^ 2 = algebraMap F E c := by
      apply (algebraMap E Ω).injective
      rw [map_pow, show algebraMap E Ω β = α from rfl, hα_sq, ← IsScalarTower.algebraMap_apply]
    have hβ_frob : FiniteField.frobeniusAlgEquivOfAlgebraic F E β = -β := by
      change β ^ Fintype.card F = -β
      have hno : ¬ ∃ t : F, t ^ 2 + 0 * t + (-c) = 0 := by
        rintro ⟨t, ht⟩; exact hnsq ⟨t, by linear_combination -ht⟩
      have hroot : β ^ 2 + algebraMap F E 0 * β + algebraMap F E (-c) = 0 := by
        rw [map_zero, zero_mul, add_zero, map_neg, hβ_sq, add_neg_cancel]
      simpa using TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root hno hroot
    let g : MvPolynomial σ E := C β * h.map (algebraMap F E)
    refine ⟨E, g, hfin, ?_, ?_⟩
    · dsimp only [g]; rw [hf, map_mul, map_C, map_pow, mul_pow, ← C_pow, hβ_sq]
    · dsimp only [g]
      have hfix_h :
          (h.map (algebraMap F E)).map
            (FiniteField.frobeniusAlgEquivOfAlgebraic F E : E →+* E) =
          h.map (algebraMap F E) := by
        rw [map_map]
        exact congrArg (fun φ ↦ h.map φ)
          (RingHom.ext (FiniteField.frobeniusAlgEquivOfAlgebraic F E).commutes)
      rw [map_mul, map_C, RingHom.coe_coe, hβ_frob, hfix_h, map_neg, neg_mul]

/-- Full biconditional characterization of failure of absolute irreducibility of
$Y^2 - f(X) \in F[X_\sigma, Y]$ over a finite field $F$ in terms of nonsquare scalar twists. -/
theorem not_isAbsolutelyIrreducible_X_none_sq_sub_iff_isSquare_or_nonSquare_mul_sq
    {σ F : Type*} [Field F] [Finite F] (f : MvPolynomial σ F) :
    ¬ (X none ^ 2 - rename some f).IsAbsolutelyIrreducible ↔
      IsSquare f ∨ ∃ c : F, ¬ IsSquare c ∧ ∃ h : MvPolynomial σ F, f = C c * h ^ 2 := by
  refine ⟨isSquare_or_exists_nonSquare_mul_sq_of_not_isAbsolutelyIrreducible, ?_⟩
  rw [isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_of_finite]
  rintro (hsq | ⟨c, hnsq, h, hf⟩) hall
  · exact hall 1 one_ne_zero (by simpa using hsq)
  · have hc0 : c ≠ 0 := fun h0 ↦ hnsq (h0 ▸ IsSquare.zero)
    exact hall c⁻¹ (inv_ne_zero hc0) ⟨h, by
      rw [hf, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul, sq]⟩

/-- Full biconditional characterization of failure of absolute irreducibility of
$Y^2 - f(X) \in F[X_\sigma, Y]$ over a finite field $F$ via quadratic Frobenius anti-invariance. -/
theorem not_isAbsolutelyIrreducible_X_none_sq_sub_iff_finrank_two_frobenius_neg
    {σ F : Type*} [Field F] [Fintype F] (f : MvPolynomial σ F) :
    ¬ (X none ^ 2 - rename some f).IsAbsolutelyIrreducible ↔
      IsSquare f ∨
        ∃ (E : IntermediateField F (AlgebraicClosure F)) (g : MvPolynomial σ E),
          Module.finrank F E = 2 ∧
          f.map (algebraMap F E) = g ^ 2 ∧
          g.map (FiniteField.frobeniusAlgEquivOfAlgebraic F E : E →+* E) = -g := by
  refine ⟨isSquare_or_exists_finrank_two_frobenius_neg_of_not_isAbsolutelyIrreducible, ?_⟩
  rw [isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_algebraicClosure, not_not]
  rintro (⟨h, hh⟩ | ⟨E, g, _, hfg, _⟩)
  · exact ⟨h.map (algebraMap F (AlgebraicClosure F)), by rw [hh, map_mul]⟩
  · refine ⟨g.map (algebraMap E (AlgebraicClosure F)), ?_⟩
    have hmap := congrArg (MvPolynomial.map (algebraMap E (AlgebraicClosure F))) hfg
    rw [map_map, ← IsScalarTower.algebraMap_eq F E (AlgebraicClosure F), map_pow, sq] at hmap
    exact hmap

end MvPolynomial

end FrobeniusDichotomy

/-! ### 3. Low-degree obstructions and sharp degree-2 square-valued theorem -/

section LowDegreeSquareValued

namespace MvPolynomial

private lemma exists_eval_ne_zero_of_totalDegree_lt {F σ : Type*} [Field F] [Fintype F]
    [Fintype σ] {f : MvPolynomial σ F} (hf : f ≠ 0) (hd : 1 ≤ Fintype.card σ)
    (hlt : f.totalDegree < Fintype.card F) : ∃ v : σ → F, eval v f ≠ 0 := by
  classical
  by_contra! hall0
  have hsz := natCard_affineZero_le_totalDegree_mul_pow hf
  have hcard_eq : Nat.card {v : σ → F // eval v f = 0} = Fintype.card F ^ Fintype.card σ := by
    rw [Nat.card_congr
      { toFun := fun v ↦ v.1
        invFun := fun v ↦ ⟨v, hall0 v⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }, Nat.card_eq_fintype_card, Fintype.card_fun]
  rw [hcard_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hsz
  have hpow : Fintype.card F ^ Fintype.card σ =
      Fintype.card F * Fintype.card F ^ (Fintype.card σ - 1) := by
    conv_lhs => rw [show Fintype.card σ = (Fintype.card σ - 1) + 1 by omega, pow_succ']
  rw [hpow] at hsz
  have hle : Fintype.card F ≤ f.totalDegree :=
    Nat.le_of_mul_le_mul_right hsz (pow_pos Fintype.card_pos _)
  omega

/-- Over a finite field $F$ of odd characteristic, no multivariate polynomial of total degree $1$
takes only square values on $F^\sigma$. -/
theorem not_forall_eval_isSquare_of_totalDegree_eq_one {F σ : Type*} [Field F] [Finite F]
    [Finite σ] (hchar : ringChar F ≠ 2) {f : MvPolynomial σ F} (hdeg : f.totalDegree = 1) :
    ¬ ∀ v : σ → F, IsSquare (eval v f) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype σ := Fintype.ofFinite σ
  intro hval
  obtain ⟨i₀, hi₀⟩ := exists_coeff_single_one_ne_zero_of_totalDegree_eq_one hdeg
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hchar
  let v : σ → F := Function.update 0 i₀ ((u - f.coeff 0) * (f.coeff (Finsupp.single i₀ 1))⁻¹)
  have hev : eval v f = u := by
    rw [eval_eq_of_totalDegree_le_one hdeg.le, Finset.sum_eq_single i₀]
    · simp only [v, Function.update_self]; field_simp [hi₀]; ring
    · intro j _ hji; simp [v, Function.update_of_ne hji]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  exact hu (hev ▸ hval v)

private lemma card_sq_eq_of_isSquare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {a : F} (ha : IsSquare a) :
    (Finset.univ.filter fun y : F ↦ y ^ 2 = a).card = if a = 0 then 1 else 2 := by
  split_ifs with ha0
  · subst ha0
    rw [show (Finset.univ.filter fun y : F ↦ y ^ 2 = (0 : F)) = {0} by ext y; simp,
      Finset.card_singleton]
  · rcases ha with ⟨r, rfl⟩
    have hr0 : r ≠ 0 := fun h0 ↦ ha0 (by simp [h0])
    have hne : r ≠ -r := fun h ↦ h2 ((mul_eq_zero.mp (by linear_combination h)).resolve_right hr0)
    have hset : (Finset.univ.filter fun y : F ↦ y ^ 2 = r * r) = {r, -r} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← sq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hne]

private lemma card_affineConic_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {a Δ : F} (ha : a ≠ 0) (hΔ : Δ ≠ 0) :
    (Finset.univ.filter fun p : F × F ↦ p.2 ^ 2 - a * p.1 ^ 2 = Δ).card ≤ Fintype.card F + 1 := by
  set S := Finset.univ.filter fun p : F × F ↦ p.2 ^ 2 - a * p.1 ^ 2 = Δ
  by_cases hsq : IsSquare a
  · rcases hsq with ⟨r, rfl⟩
    have hr0 : r ≠ 0 := fun h0 ↦ ha (by simp [h0])
    let φ : F × F → F := fun p ↦ p.2 - r * p.1
    have hinj : Set.InjOn φ S := by
      intro p hp q hq heq
      have hsub : p.2 - r * p.1 = q.2 - r * q.1 := heq
      have hφp : (p.2 - r * p.1) * (p.2 + r * p.1) = Δ := by
        linear_combination (Finset.mem_filter.mp hp).2
      have hφq : (q.2 - r * q.1) * (q.2 + r * q.1) = Δ := by
        linear_combination (Finset.mem_filter.mp hq).2
      have hv0 : p.2 - r * p.1 ≠ 0 := fun h0 ↦ hΔ (by rw [← hφp, h0, zero_mul])
      have hsum : p.2 + r * p.1 = q.2 + r * q.1 :=
        mul_left_cancel₀ hv0 (by rw [hφp, ← hφq, hsub])
      have h2y : (2 : F) * (p.2 - q.2) = 0 := by linear_combination hsub + hsum
      have hy : p.2 = q.2 := sub_eq_zero.mp ((mul_eq_zero.mp h2y).resolve_left h2)
      have h2rx : (2 * r) * (p.1 - q.1) = 0 := by linear_combination hsum - hsub
      have hx : p.1 = q.1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp h2rx).resolve_left (mul_ne_zero h2 hr0))
      exact Prod.ext hx hy
    exact (Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj).trans (by simp)
  · classical
    set Ω := AlgebraicClosure F
    set q := Fintype.card F
    obtain ⟨α, hα_mul⟩ := IsAlgClosed.isSquare (algebraMap F Ω a)
    have hα_sq : α ^ 2 = algebraMap F Ω a := by rw [sq, ← hα_mul]
    have hα_frob : α ^ q = -α := by
      have hno : ¬ ∃ t : F, t ^ 2 + 0 * t + (-a) = 0 := by
        rintro ⟨t, ht⟩; exact hsq ⟨t, by linear_combination -ht⟩
      have hroot : α ^ 2 + algebraMap F Ω 0 * α + algebraMap F Ω (-a) = 0 := by
        rw [map_zero, zero_mul, add_zero, map_neg, hα_sq, add_neg_cancel]
      simpa [q] using TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root hno hroot
    let ψ : F × F → Ω := fun p ↦ algebraMap F Ω p.2 + α * algebraMap F Ω p.1
    have hinj : Function.Injective ψ := by
      intro p₁ p₂ heq
      have hdiff : α * algebraMap F Ω (p₁.1 - p₂.1) = algebraMap F Ω (p₂.2 - p₁.2) := by
        simp only [ψ, map_sub] at heq ⊢; linear_combination heq
      by_cases hx : p₁.1 = p₂.1
      · rw [hx, sub_self, map_zero, mul_zero] at hdiff
        exact Prod.ext hx (sub_eq_zero.mp
          ((map_eq_zero_iff (algebraMap F Ω) (algebraMap F Ω).injective).mp hdiff.symm)).symm
      · exfalso
        have hne_map : algebraMap F Ω (p₁.1 - p₂.1) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap F Ω).injective).mpr (sub_ne_zero.mpr hx)
        have hα_eq : α = algebraMap F Ω ((p₂.2 - p₁.2) * (p₁.1 - p₂.1)⁻¹) := by
          rw [map_mul, map_inv₀]
          exact mul_right_cancel₀ hne_map
            (by rw [hdiff, mul_assoc, inv_mul_cancel₀ hne_map, mul_one])
        refine hsq ⟨(p₂.2 - p₁.2) * (p₁.1 - p₂.1)⁻¹, (algebraMap F Ω).injective ?_⟩
        rw [map_mul, ← sq, ← hα_eq, hα_sq]
    let P : Polynomial Ω := Polynomial.X ^ (q + 1) - Polynomial.C (algebraMap F Ω Δ)
    have hP_ne : P ≠ 0 := (Polynomial.monic_X_pow_sub_C _ (Nat.succ_ne_zero q)).ne_zero
    have hmem : ∀ p ∈ S, ψ p ∈ P.roots.toFinset := by
      intro p hp
      have hp' : p.2 ^ 2 - a * p.1 ^ 2 = Δ := (Finset.mem_filter.mp hp).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero]
      have hpow_q : (ψ p) ^ q = algebraMap F Ω p.2 - α * algebraMap F Ω p.1 := by
        have h1 : (ψ p) ^ q =
            FiniteField.frobeniusAlgHom F Ω (algebraMap F Ω p.2 + α * algebraMap F Ω p.1) := rfl
        rw [h1, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
        change algebraMap F Ω p.2 + α ^ q * algebraMap F Ω p.1 = _
        rw [hα_frob]; ring
      rw [pow_succ, hpow_q]
      dsimp only [ψ]
      calc
        (algebraMap F Ω p.2 - α * algebraMap F Ω p.1) *
            (algebraMap F Ω p.2 + α * algebraMap F Ω p.1) =
            algebraMap F Ω p.2 ^ 2 - α ^ 2 * algebraMap F Ω p.1 ^ 2 := by ring
        _ = algebraMap F Ω (p.2 ^ 2 - a * p.1 ^ 2) := by rw [hα_sq]; simp
        _ = algebraMap F Ω Δ := by rw [hp']
    exact (Finset.card_le_card_of_injOn ψ hmem fun _ _ _ _ h ↦ hinj h).trans
      ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans_eq (Polynomial.natDegree_X_pow_sub_C _)))

private lemma quad_discriminant_eq_zero_of_forall_isSquare {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hq : 5 ≤ Fintype.card F) {a b c : F}
    (hval : ∀ t : F, IsSquare (a * t ^ 2 + b * t + c)) :
    b ^ 2 = 4 * a * c := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  by_cases ha : a = 0
  · subst ha
    by_contra hb0
    have hb : b ≠ 0 := fun h0 ↦ hb0 (by simp [h0])
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hchar
    have hev : (0 : F) * ((u - c) * b⁻¹) ^ 2 + b * ((u - c) * b⁻¹) + c = u := by
      field_simp [hb]; ring
    exact hu (hev ▸ hval ((u - c) * b⁻¹))
  · by_contra hdisc
    have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have h4a : (4 : F) * a ≠ 0 := mul_ne_zero h4 ha
    let Δ : F := c - b ^ 2 * (4 * a)⁻¹
    have hΔ : Δ ≠ 0 := fun h0 ↦ hdisc <| by
      have h1 : b ^ 2 * (4 * a)⁻¹ = c := (sub_eq_zero.mp h0).symm
      rw [← h1, mul_comm (4 * a), mul_assoc, inv_mul_cancel₀ h4a, mul_one]
    have hval' : ∀ u : F, IsSquare (a * u ^ 2 + Δ) := fun u ↦ by
      have hshift : a * (u - b * (2 * a)⁻¹) ^ 2 + b * (u - b * (2 * a)⁻¹) + c = a * u ^ 2 + Δ := by
        dsimp only [Δ]; field_simp [h2, ha, h4]; ring
      exact hshift ▸ hval (u - b * (2 * a)⁻¹)
    set S := Finset.univ.filter fun p : F × F ↦ p.2 ^ 2 - a * p.1 ^ 2 = Δ
    set Z := Finset.univ.filter fun u : F ↦ a * u ^ 2 + Δ = 0
    have hZ_le : Z.card ≤ 2 := by
      let P : Polynomial F := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C Δ
      have hP_ne : P ≠ 0 := fun h0 ↦ ha <| by
        simpa [P, Polynomial.coeff_X_pow] using congrArg (fun p : Polynomial F ↦ p.coeff 2) h0
      have hP_deg : P.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      have hsub : Z ⊆ P.roots.toFinset := fun u hu ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simpa [P] using (Finset.mem_filter.mp hu).2
      exact (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))
    have hS_add_Z : S.card + Z.card = 2 * Fintype.card F := by
      have hS_sum : S.card =
          ∑ u : F, (Finset.univ.filter fun y : F ↦ y ^ 2 = a * u ^ 2 + Δ).card := by
        dsimp only [S]
        rw [show (Finset.univ : Finset (F × F)) = Finset.univ ×ˢ Finset.univ from rfl,
          Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [sub_eq_iff_eq_add']
      rw [hS_sum, Finset.card_filter, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl (g := fun _ ↦ 2) fun u _ ↦ by
        rw [card_sq_eq_of_isSquare h2 (hval' u)]; split_ifs <;> omega).trans (by simp [mul_comm])
    have hS_le : S.card ≤ Fintype.card F + 1 := card_affineConic_le h2 ha hΔ
    omega

private lemma isSquare_of_totalDegree_le_one_of_forall_eval_isSquare {F σ : Type*} [Field F]
    [Finite F] [Finite σ] (hchar : ringChar F ≠ 2) {f : MvPolynomial σ F}
    (hdeg : f.totalDegree ≤ 1) (hval : ∀ v : σ → F, IsSquare (eval v f)) :
    IsSquare f := by
  by_cases hdeg0 : f.totalDegree = 0
  · have hfC := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    rcases hval 0 with ⟨r, hr⟩
    have hc : f.coeff 0 = r * r := by rw [hfC, eval_C] at hr; exact hr
    exact ⟨C r, by rw [hfC, hc, map_mul]⟩
  · exact (not_forall_eval_isSquare_of_totalDegree_eq_one hchar (by omega) hval).elim

/-- **Sharp Degree-$\le 2$ Square-Valued Polynomial Theorem**: over a finite field $F$ of odd
characteristic with $|F| \ge 5$, every polynomial $f \in F[X_\sigma]$ of total degree at most $2$
that takes only square values on $F^\sigma$ is the square of a polynomial in $F[X_\sigma]$. -/
theorem isSquare_of_totalDegree_le_two_of_forall_eval_isSquare {F σ : Type*} [Field F] [Fintype F]
    [Finite σ] (hchar : ringChar F ≠ 2) (hq : 5 ≤ Fintype.card F) {f : MvPolynomial σ F}
    (hdeg : f.totalDegree ≤ 2) (hval : ∀ v : σ → F, IsSquare (eval v f)) :
    IsSquare f := by
  have : Fintype σ := Fintype.ofFinite σ
  by_cases hdeg1 : f.totalDegree ≤ 1
  · exact isSquare_of_totalDegree_le_one_of_forall_eval_isSquare hchar hdeg1 hval
  · have hdeg2 : f.totalDegree = 2 := by omega
    have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg2
    have hd1 : 1 ≤ Fintype.card σ :=
      one_le_card_of_one_le_totalDegree (by omega : 0 < f.totalDegree)
    obtain ⟨v₀, hv₀⟩ := exists_eval_ne_zero_of_totalDegree_lt hf0 hd1 (by omega)
    rcases hval v₀ with ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hv₀ (by simp [hr, h0])
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    let h : MvPolynomial σ F := taylor v₀ f
    have hh_deg : h.totalDegree ≤ 2 := (totalDegree_taylor_le v₀ f).trans hdeg
    let Q : MvPolynomial σ F := homogeneousComponent 2 h
    let L : MvPolynomial σ F := homogeneousComponent 1 h
    have hQ_hom : Q.IsHomogeneous 2 := homogeneousComponent_isHomogeneous 2 h
    have hL_hom : L.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 h
    have hh_decomp : h = C (r * r) + L + Q := by
      have h0 : homogeneousComponent 0 h = C (r * r) := by
        rw [homogeneousComponent_zero, ← constantCoeff_eq, constantCoeff_taylor, hr]
      have hsplit : ∑ i ∈ Finset.range (h.totalDegree + 1), homogeneousComponent i h =
          ∑ i ∈ Finset.range 3, homogeneousComponent i h :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦
          homogeneousComponent_eq_zero i h (by simp only [Finset.mem_range] at hnot; omega)
      rw [← sum_homogeneousComponent h, hsplit, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, h0]
    have hdisc : ∀ w : σ → F, (eval w L) ^ 2 = 4 * eval w Q * (r * r) := fun w ↦ by
      refine quad_discriminant_eq_zero_of_forall_isSquare hchar hq fun t ↦ ?_
      have hev : eval w Q * t ^ 2 + eval w L * t + r * r = eval (t • w + v₀) f := by
        rw [← eval_taylor v₀ (t • w) f]
        change _ = eval (t • w) h
        rw [hh_decomp, map_add, map_add, eval_C, hL_hom.eval_smul, hQ_hom.eval_smul]
        simp only [pow_one]; ring
      exact hev ▸ hval (t • w + v₀)
    let g : MvPolynomial σ F := C (2 * r)⁻¹ * L + C r
    have hg_deg : g.totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans
          (by rw [totalDegree_C, zero_add]; exact hL_hom.totalDegree_le))
        (by simp))
    have hdiff_deg : (h - g * g).totalDegree ≤ 2 := by
      rw [sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le hh_deg ?_)
      rw [totalDegree_neg]
      exact (totalDegree_mul _ _).trans (by omega)
    have hdiff_zero : ∀ w : σ → F, eval w (h - g * g) = 0 := fun w ↦ by
      have h2r : (2 : F) * r ≠ 0 := mul_ne_zero h2 hr0
      rw [map_sub, map_mul, hh_decomp]
      simp only [g, map_add, map_mul, eval_C]
      have hd := hdisc w; field_simp [h2r]; linear_combination -hd
    have hh_eq : h = g * g := by
      by_contra hne
      obtain ⟨w, hw⟩ := exists_eval_ne_zero_of_totalDegree_lt (sub_ne_zero.mpr hne) hd1 (by omega)
      exact hw (hdiff_zero w)
    refine ⟨taylor (-v₀) g, ?_⟩
    rw [← map_mul, ← hh_eq]; dsimp only [h]; rw [taylor_taylor, neg_add_cancel, taylor_zero]

end MvPolynomial

end LowDegreeSquareValued

/-! ### 4. Unconditional square-valued polynomial theorem (`deg(f) ^ 6 ≤ |F|`) -/

section SquareValuedTheorem

namespace MvPolynomial

/-- Over a nontrivial commutative ring $R$, whenever $\deg(f) \ge 2$, the polynomial
$Y^2 - f(X) \in R[X_\sigma, Y]$ has the same total degree as $f$. -/
theorem totalDegree_X_none_sq_sub_rename_some_of_two_le {R σ : Type*} [CommRing R] [Nontrivial R]
    {f : MvPolynomial σ R} (hf : 2 ≤ f.totalDegree) :
    (X none ^ 2 - rename some f : MvPolynomial (Option σ) R).totalDegree = f.totalDegree := by
  classical
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by simp [totalDegree_X, hf])
    · rw [totalDegree_neg]; exact totalDegree_rename_le some f
  · have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
    obtain ⟨s, hs_mem, hs_deg⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf0)
      (fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e)
    let m : Option σ →₀ ℕ := s.mapDomain some
    have hm_none : m none = 0 := Finsupp.mapDomain_of_notMem_range s none (by simp)
    have hcoeff_X : (X none ^ 2 : MvPolynomial (Option σ) R).coeff m = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial]
      refine ite_eq_right_iff.mpr fun heq ↦ ?_
      have h0 := DFunLike.congr_fun heq none; simp [hm_none] at h0
    have hcoeff_ne : (X none ^ 2 - rename some f : MvPolynomial (Option σ) R).coeff m ≠ 0 := by
      rw [coeff_sub, hcoeff_X, coeff_rename_mapDomain some (Option.some_injective σ) f s,
        zero_sub, neg_ne_zero]
      exact mem_support_iff.mp hs_mem
    have hsum : m.sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) :=
      Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    have hle := le_totalDegree (mem_support_iff.mpr hcoeff_ne)
    rw [hsum] at hle
    exact hs_deg.le.trans hle

/-- Over a finite field $F$ of odd characteristic, if $f \in F[X_\sigma]$ takes only square values
on $F^\sigma$, then the affine zero counts of $Y^2 - f(X)$ and $f$ satisfy
$|V_F(Y^2 - f(X))| + |V_F(f)| = 2 |F|^{|\sigma|}$. -/
theorem affineHypersurfaceCard_X_none_sq_sub_rename_some_add {F σ : Type*} [Field F] [Fintype F]
    [Fintype σ] (hchar : ringChar F ≠ 2) {f : MvPolynomial σ F}
    (hval : ∀ v : σ → F, IsSquare (eval v f)) :
    affineHypersurfaceCard F (X none ^ 2 - rename some f) + affineHypersurfaceCard F f =
      2 * Fintype.card F ^ Fintype.card σ := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  let e : (Option σ → F) ≃ (σ → F) × F :=
    { toFun := fun p ↦ (p ∘ some, p none)
      invFun := fun q i ↦ Option.casesOn i q.2 q.1
      left_inv := fun p ↦ funext fun i ↦ by cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heval_iff (v : σ → F) (y : F) :
      eval (e.symm (v, y)) (X none ^ 2 - rename some f) = 0 ↔ y ^ 2 = eval v f := by
    simp only [map_sub, map_pow, eval_X, eval_rename, sub_eq_zero]; rfl
  have hcard_G : affineHypersurfaceCard F (X none ^ 2 - rename some f) =
      ∑ v : σ → F, (Finset.univ.filter fun y : F ↦ y ^ 2 = eval v f).card := by
    rw [affineHypersurfaceCard_eq_natCard,
      Nat.card_congr (β := {q : (σ → F) × F // q.2 ^ 2 = eval q.1 f})
        { toFun := fun p ↦ ⟨e p.1, by
            have hp := p.2
            rw [← e.symm_apply_apply p.1] at hp
            exact (heval_iff (e p.1).1 (e p.1).2).mp hp⟩
          invFun := fun q ↦ ⟨e.symm q.1, (heval_iff q.1.1 q.1.2).mpr q.2⟩
          left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.1)
          right_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.1) },
      Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ : Finset ((σ → F) × F)) = Finset.univ ×ˢ Finset.univ from rfl,
      Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_filter]
  have hcard_f : affineHypersurfaceCard F f = ∑ v : σ → F, if eval v f = 0 then 1 else 0 := by
    rw [affineHypersurfaceCard_eq_card_zeroFinset,
      show affineHypersurfaceZeroFinset F f = Finset.univ.filter fun v : σ → F ↦ eval v f = 0 by
        ext v; simp [mem_affineHypersurfaceZeroFinset_iff],
      Finset.card_filter]
  rw [hcard_G, hcard_f, ← Finset.sum_add_distrib]
  calc
    ∑ v : σ → F, ((Finset.univ.filter fun y : F ↦ y ^ 2 = eval v f).card +
        if eval v f = 0 then 1 else 0) =
        ∑ _v : σ → F, 2 := Finset.sum_congr rfl fun v _ ↦ by
          rw [card_sq_eq_of_isSquare h2 (hval v)]; split_ifs <;> omega
    _ = 2 * Fintype.card F ^ Fintype.card σ := by simp [mul_comm]

private lemma cafureMateraError_lt_mul_pow_of_pow_six_le {q d δ : ℕ} (hd : 1 ≤ d) (hδ : 3 ≤ δ)
    (hq : δ ^ 6 ≤ q) :
    cafureMateraError q d δ < (49 / 54 : ℝ) * (q : ℝ) ^ (d - 1) := by
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have hδ3 : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hq_ge : (δ : ℝ) ^ 6 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hq_ge
  rw [cafureMateraError_eq]
  have hr1 : (q : ℝ) ^ ((d : ℝ) - 3 / 2) = (q : ℝ) ^ (d - 1) * (Real.sqrt (q : ℝ))⁻¹ := by
    rw [show (d : ℝ) - 3 / 2 = ((d - 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) by rw [Nat.cast_sub hd]; ring,
      Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_neg hq_pos.le, Real.sqrt_eq_rpow]
  have hr2 : (q : ℝ) ^ ((d : ℝ) - 2) = (q : ℝ) ^ (d - 1) * (q : ℝ)⁻¹ := by
    rw [show (d : ℝ) - 2 = ((d - 1 : ℕ) : ℝ) + (-1 : ℝ) by rw [Nat.cast_sub hd]; ring,
      Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_neg_one]
  rw [hr1, hr2]
  have hsqrt : (δ : ℝ) ^ 3 ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (δ : ℝ) ^ 3),
      show ((δ : ℝ) ^ 3) ^ 2 = (δ : ℝ) ^ 6 by ring]
    exact Real.sqrt_le_sqrt hq_ge
  have hterm1 : ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * (Real.sqrt (q : ℝ))⁻¹ ≤
      ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((δ : ℝ) ^ 3)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsqrt) (by nlinarith)
  have hterm2 : 5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ)⁻¹ ≤
      5 * ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
    have hr6 : ((δ : ℝ) ^ 6)⁻¹ = (δ : ℝ) ^ (-6 : ℝ) := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
    have hprod : (δ : ℝ) ^ ((13 : ℝ) / 3) * (δ : ℝ) ^ (-6 : ℝ) =
        ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_add hδ_pos, show ((13 : ℝ) / 3) + (-6 : ℝ) = -((5 : ℝ) / 3) by norm_num,
        Real.rpow_neg hδ_pos.le]
    calc
      5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ)⁻¹ ≤
          5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * ((δ : ℝ) ^ 6)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hq_ge) (by positivity)
      _ = 5 * ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹ := by rw [hr6, mul_assoc, hprod]
  have hcoeff : ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((δ : ℝ) ^ 3)⁻¹ +
      5 * ((δ : ℝ) ^ ((5 : ℝ) / 3))⁻¹ < 49 / 54 := by
    rcases eq_or_lt_of_le hδ with rfl | hδ4
    · push_cast
      have hinv : ((3 : ℝ) ^ ((5 : ℝ) / 3))⁻¹ < (6 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) six_lt_three_rpow_five_div_three
      linarith [show ((3 : ℝ) - 1) * ((3 : ℝ) - 2) * ((3 : ℝ) ^ 3)⁻¹ = 2 / 27 by norm_num]
    · have hδ4' : (4 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ4
      have h1 : ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((δ : ℝ) ^ 3)⁻¹ ≤ 1 / 4 := by
        have hquad : ((δ : ℝ) - 1) * ((δ : ℝ) - 2) ≤ (δ : ℝ) ^ 2 := by nlinarith
        have hne : (δ : ℝ) ≠ 0 := by linarith
        calc
          ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((δ : ℝ) ^ 3)⁻¹ ≤ (δ : ℝ) ^ 2 * ((δ : ℝ) ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_right hquad (by positivity)
          _ = (δ : ℝ)⁻¹ := by field_simp [hne]
          _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hδ4'
      have h10 : (10 : ℝ) < (δ : ℝ) ^ ((5 : ℝ) / 3) :=
        ten_lt_four_rpow_five_div_three.trans_le
          (Real.rpow_le_rpow (by norm_num) hδ4' (by positivity))
      linarith [inv_strictAnti₀ (by norm_num) h10]
  calc
    ((δ : ℝ) - 1) * ((δ : ℝ) - 2) * ((q : ℝ) ^ (d - 1) * (Real.sqrt (q : ℝ))⁻¹) +
        5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * ((q : ℝ) ^ (d - 1) * (q : ℝ)⁻¹) =
        (((δ : ℝ) - 1) * ((δ : ℝ) - 2) * (Real.sqrt (q : ℝ))⁻¹ +
          5 * (δ : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ)⁻¹) * (q : ℝ) ^ (d - 1) := by ring
    _ < (49 / 54 : ℝ) * (q : ℝ) ^ (d - 1) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)

/-- **Unconditional Square-Valued Polynomial Theorem**: over any finite field $F$ of odd
characteristic and any finite variable set $\sigma$, every polynomial $f \in F[X_\sigma]$
satisfying $(\deg f)^6 \le |F|$ that takes only square values on $F^\sigma$ is the square of a
polynomial in $F[X_\sigma]$. -/
theorem isSquare_of_forall_eval_isSquare {F σ : Type*} [Field F] [Fintype F] [Finite σ]
    (hchar : ringChar F ≠ 2) {f : MvPolynomial σ F}
    (hq : f.totalDegree ^ 6 ≤ Fintype.card F) (hval : ∀ v : σ → F, IsSquare (eval v f)) :
    IsSquare f := by
  have : Fintype σ := Fintype.ofFinite σ
  by_cases hdeg2 : f.totalDegree ≤ 2
  · by_cases hdeg1 : f.totalDegree ≤ 1
    · exact isSquare_of_totalDegree_le_one_of_forall_eval_isSquare hchar hdeg1 hval
    · have hq5 : 5 ≤ Fintype.card F := by rw [show f.totalDegree = 2 by omega] at hq; omega
      exact isSquare_of_totalDegree_le_two_of_forall_eval_isSquare hchar hq5 hdeg2 hval
  · push Not at hdeg2
    have hdeg3 : 3 ≤ f.totalDegree := hdeg2
    have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg3
    have hd1 : 1 ≤ Fintype.card σ :=
      one_le_card_of_one_le_totalDegree (Nat.lt_of_lt_of_le (by decide) hdeg3)
    set n := f.totalDegree; set q := Fintype.card F; set d := Fintype.card σ
    by_contra hnsq
    by_cases habs : (X none ^ 2 - rename some f).IsAbsolutelyIrreducible
    · have hG_deg : (X none ^ 2 - rename some f).totalDegree = n :=
        totalDegree_X_none_sq_sub_rename_some_of_two_le (by omega)
      have hG_add : affineHypersurfaceCard F (X none ^ 2 - rename some f) +
          affineHypersurfaceCard F f = 2 * q ^ d :=
        affineHypersurfaceCard_X_none_sq_sub_rename_some_add hchar hval
      have hf_sz : affineHypersurfaceCard F f ≤ n * q ^ (d - 1) := by
        rw [affineHypersurfaceCard_eq_natCard]
        simpa only [Nat.card_eq_fintype_card, n, q, d] using
          natCard_affineZero_le_totalDegree_mul_pow hf0
      have hcm := abs_affineHypersurfaceCard_sub_pow_le_cafureMateraError habs
      rw [Fintype.card_option, Nat.add_sub_cancel, hG_deg] at hcm
      have hcast : ((2 * q ^ d : ℕ) : ℝ) ≤
          ((affineHypersurfaceCard F (X none ^ 2 - rename some f) + n * q ^ (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * q ^ d ≤
          affineHypersurfaceCard F (X none ^ 2 - rename some f) + n * q ^ (d - 1))
      push_cast at hcast
      have herr := cafureMateraError_lt_mul_pow_of_pow_six_le (d := d + 1) (by omega) hdeg3 hq
      rw [Nat.add_sub_cancel] at herr
      have hlt : (q : ℝ) ^ d - (n : ℝ) * (q : ℝ) ^ (d - 1) < (49 / 54 : ℝ) * (q : ℝ) ^ d := by
        linarith [(abs_sub_le_iff.mp hcm).1]
      have hpow_split : (q : ℝ) ^ d = (q : ℝ) * (q : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (d - 1) := by
        have : 0 < q := Fintype.card_pos; positivity
      rw [hpow_split] at hlt
      have h5q_nat : 5 * q < 54 * n := by
        exact_mod_cast show (5 : ℝ) * (q : ℝ) < 54 * (n : ℝ) by
          have : ((5 / 54 : ℝ) * (q : ℝ) - (n : ℝ)) * (q : ℝ) ^ (d - 1) < 0 := by linarith
          nlinarith
      have hn5 : 54 ≤ 5 * n ^ 5 :=
        le_trans (by omega : 54 ≤ 5 * 3 ^ 5) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hdeg3 5))
      have h54_le : 54 * n ≤ 5 * n ^ 6 :=
        (Nat.mul_le_mul_right n hn5).trans_eq (by ring)
      omega
    · rcases isSquare_or_exists_nonSquare_mul_sq_of_not_isAbsolutelyIrreducible habs with
        hsq | ⟨c, hnsq_c, h, hf_eq⟩
      · exact hnsq hsq
      · have hc0 : c ≠ 0 := fun h0 ↦ hnsq_c (h0 ▸ IsSquare.zero)
        have hh0 : h ≠ 0 := fun h0 ↦ hf0 (by simp [hf_eq, h0])
        have hh_deg : h.totalDegree ≤ n := by
          have h1 : n = (C c * h ^ 2).totalDegree := by rw [← hf_eq]
          rw [← smul_eq_C_mul, totalDegree_smul_of_ne_zero hc0, sq,
            totalDegree_mul_of_isDomain hh0 hh0] at h1
          omega
        have hn_lt : n < n ^ 6 := by
          have h1 : 1 < n ^ 5 := lt_of_lt_of_le (by omega : 1 < 3 ^ 5) (Nat.pow_le_pow_left hdeg3 5)
          exact (one_mul n ▸ Nat.mul_lt_mul_of_pos_right h1 (by omega)).trans_eq (by ring)
        obtain ⟨v, hvh⟩ := exists_eval_ne_zero_of_totalDegree_lt hh0 hd1 (by omega)
        rcases hval v with ⟨r, hr⟩
        have hr' : c * eval v h ^ 2 = r * r := by
          simpa [hf_eq, map_mul, eval_C, map_pow] using hr
        refine hnsq_c ⟨r * (eval v h)⁻¹, ?_⟩
        field_simp [hvh]; linear_combination hr'

/-- Degree-bound specialization of `MvPolynomial.isSquare_of_forall_eval_isSquare`: if
$\deg(f) \le n$ and $n^6 \le |F|$, then $f$ is a square in $F[X_\sigma]$. -/
theorem isSquare_of_totalDegree_le_of_forall_eval_isSquare {F σ : Type*} [Field F] [Fintype F]
    [Finite σ] (hchar : ringChar F ≠ 2) {f : MvPolynomial σ F} {n : ℕ}
    (hdeg : f.totalDegree ≤ n) (hq : n ^ 6 ≤ Fintype.card F)
    (hval : ∀ v : σ → F, IsSquare (eval v f)) :
    IsSquare f :=
  isSquare_of_forall_eval_isSquare hchar ((Nat.pow_le_pow_left hdeg 6).trans hq) hval

/-- Homogeneous refinement of `MvPolynomial.isSquare_of_forall_eval_isSquare`: if $f$ is
homogeneous of arbitrary degree $n$ over a finite field $F$ of odd characteristic with
$n^6 \le |F|$ and takes only square values on $F^\sigma$, then $n$ is even whenever $f \neq 0$,
and $f = g^2$ for some homogeneous polynomial $g \in F[X_\sigma]$ of degree $n / 2$. -/
theorem even_and_exists_eq_sq_and_isHomogeneous_of_forall_eval_isSquare {F σ : Type*} [Field F]
    [Fintype F] [Finite σ] (hchar : ringChar F ≠ 2) {f : MvPolynomial σ F} {n : ℕ}
    (hhom : f.IsHomogeneous n) (hq : n ^ 6 ≤ Fintype.card F)
    (hval : ∀ v : σ → F, IsSquare (eval v f)) :
    (f ≠ 0 → Even n) ∧ ∃ g : MvPolynomial σ F, g.IsHomogeneous (n / 2) ∧ f = g ^ 2 := by
  obtain ⟨g, hg⟩ := isSquare_of_totalDegree_le_of_forall_eval_isSquare hchar hhom.totalDegree_le hq
    hval
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨fun hf0 ↦ (hf0 (by simpa using hg)).elim, 0, isHomogeneous_zero σ F (n / 2), ?_⟩
    simpa using hg
  · have hgg0 : g * g ≠ 0 := mul_ne_zero hg0 hg0
    have hghom : g.IsHomogeneous g.totalDegree := (hg ▸ hhom).of_mul_left hg0
    have hn_eq : n = g.totalDegree + g.totalDegree := by
      have h1 := (hg ▸ hhom).totalDegree hgg0
      rw [totalDegree_mul_of_isDomain hg0 hg0] at h1
      exact h1.symm
    refine ⟨fun _ ↦ ⟨g.totalDegree, hn_eq⟩, g, ?_, by rw [hg, sq]⟩
    have hdiv : n / 2 = g.totalDegree := by omega
    exact hdiv.symm ▸ hghom

/-- Even-degree specialization of
`MvPolynomial.even_and_exists_eq_sq_and_isHomogeneous_of_forall_eval_isSquare`: if $f$ is
homogeneous of degree $2 m$ over a finite field $F$ of odd characteristic with $(2 m)^6 \le |F|$
and takes only square values on $F^\sigma$, then $f = g^2$ for some homogeneous polynomial
$g \in F[X_\sigma]$ of degree $m$. -/
theorem exists_eq_sq_and_isHomogeneous_of_forall_eval_isSquare {F σ : Type*} [Field F]
    [Fintype F] [Finite σ] (hchar : ringChar F ≠ 2) {f : MvPolynomial σ F} {m : ℕ}
    (hhom : f.IsHomogeneous (2 * m)) (hq : (2 * m) ^ 6 ≤ Fintype.card F)
    (hval : ∀ v : σ → F, IsSquare (eval v f)) :
    ∃ g : MvPolynomial σ F, g.IsHomogeneous m ∧ f = g ^ 2 := by
  simpa using (even_and_exists_eq_sq_and_isHomogeneous_of_forall_eval_isSquare hchar hhom hq
    hval).2

end MvPolynomial

end SquareValuedTheorem

/-! ### 5. Concrete nontriviality and sharpness witnesses over `𝔽_3` -/

section Witnesses

namespace MvPolynomial

private local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Concrete positive witness for absolute irreducibility of $Y^2 - f(X)$: over $\mathbb{F}_3$,
$Y^2 - X_0 \in \mathbb{F}_3[X_0, Y]$ is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_X_none_sq_sub_X_some_zmod_three :
    (X none ^ 2 - rename some (X 0 : MvPolynomial (Fin 1) (ZMod 3))).IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_of_finite]
  rintro c hc ⟨h, hh⟩
  have hh0 : h ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hh
    exact mul_ne_zero (C_ne_zero.mpr hc) (X_ne_zero (R := ZMod 3) 0) hh
  have hdeg := congrArg totalDegree hh
  rw [← smul_eq_C_mul, totalDegree_smul_of_ne_zero hc, totalDegree_X,
    totalDegree_mul_of_isDomain hh0 hh0] at hdeg
  omega

/-- Concrete witness for the nonsquare-twist branch of the Frobenius dichotomy over
$\mathbb{F}_3$: $2 X_0^2 \in \mathbb{F}_3[X_0]$ is not a square in $\mathbb{F}_3[X_0]$, yet
$Y^2 - 2 X_0^2$ is not absolutely irreducible over $\mathbb{F}_3$. -/
theorem not_isSquare_and_not_isAbsolutelyIrreducible_zmod_three :
    ¬ IsSquare (C (2 : ZMod 3) * (X 0 : MvPolynomial (Fin 1) (ZMod 3)) ^ 2) ∧
      ¬ IsAbsolutelyIrreducible (X none ^ 2 - rename some
          (C (2 : ZMod 3) * (X 0 : MvPolynomial (Fin 1) (ZMod 3)) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    have hev := congrArg (eval ![1]) hh
    simp only [map_mul, eval_C, map_pow, eval_X, Matrix.cons_val_zero, one_pow, mul_one] at hev
    exact (by decide : ¬ IsSquare (2 : ZMod 3)) ⟨eval ![1] h, hev⟩
  · rw [isAbsolutelyIrreducible_X_none_sq_sub_rename_some_iff_of_finite]
    push Not
    refine ⟨(2 : ZMod 3), by decide, X 0, ?_⟩
    rw [← mul_assoc, ← C_mul, show (2 : ZMod 3) * 2 = 1 by decide, C_1, one_mul, sq]

/-- **Sharpness Counterexample at $|F| = 3$ and $\deg(f) = 2$**: over $\mathbb{F}_3$, the
polynomial $f(X_0) = 2 X_0^2 + 1 \in \mathbb{F}_3[X_0]$ has total degree $2$, takes only square
values ($0$ and $1$) on $\mathbb{F}_3^1$, and is not a square in $\mathbb{F}_3[X_0]$. This shows
that both $|F| \ge 5$ in `MvPolynomial.isSquare_of_totalDegree_le_two_of_forall_eval_isSquare` and
$(\deg f)^6 \le |F|$ in `MvPolynomial.isSquare_of_forall_eval_isSquare` cannot be dropped. -/
theorem exists_totalDegree_two_forall_eval_isSquare_not_isSquare_zmod_three :
    ∃ f : MvPolynomial (Fin 1) (ZMod 3),
      f.totalDegree = 2 ∧ (∀ v : Fin 1 → ZMod 3, IsSquare (eval v f)) ∧ ¬ IsSquare f := by
  let f : MvPolynomial (Fin 1) (ZMod 3) := C (2 : ZMod 3) * X 0 ^ 2 + 1
  refine ⟨f, ?_, ?_, ?_⟩
  · refine le_antisymm ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]
          exact (totalDegree_pow _ _).trans (by simp [totalDegree_X]))) (by simp))) ?_
    have hcoeff : f.coeff (Finsupp.single (0 : Fin 1) 2) ≠ 0 := by
      have h1 : (1 : MvPolynomial (Fin 1) (ZMod 3)).coeff (Finsupp.single 0 2) = 0 := by
        rw [coeff_one, ite_eq_right_iff]; intro h; simpa using DFunLike.congr_fun h 0
      have hadd : f.coeff (Finsupp.single (0 : Fin 1) 2) =
          (C (2 : ZMod 3) * (X 0 : MvPolynomial (Fin 1) (ZMod 3)) ^ 2).coeff (Finsupp.single 0 2) +
            (1 : MvPolynomial (Fin 1) (ZMod 3)).coeff (Finsupp.single 0 2) := by
        dsimp only [f]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [hadd, h1, add_zero, X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
      simp only [↓reduceIte]; decide
    simpa using le_totalDegree (mem_support_iff.mpr hcoeff)
  · intro v
    rw [show eval v f = 2 * (v 0) ^ 2 + 1 by simp [f]]
    generalize v 0 = x; fin_cases x <;> decide
  · rintro ⟨g, hg⟩
    have hP : (Polynomial.C (2 : ZMod 3) * Polynomial.X ^ 2 + 1) =
        uniqueAlgEquiv (ZMod 3) (Fin 1) g * uniqueAlgEquiv (ZMod 3) (Fin 1) g := by
      simpa [f] using congrArg (uniqueAlgEquiv (ZMod 3) (Fin 1)) hg
    have hdegP : (Polynomial.C (2 : ZMod 3) * Polynomial.X ^ 2 + 1).natDegree = 2 := by
      refine le_antisymm ((Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)))
        (Polynomial.le_natDegree_of_ne_zero ?_)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_one, ↓reduceIte, mul_one, ne_eq]; decide
    have hlc2 : (Polynomial.C (2 : ZMod 3) * Polynomial.X ^ 2 + 1).leadingCoeff = 2 := by
      rw [Polynomial.leadingCoeff, hdegP]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hlc := congrArg Polynomial.leadingCoeff hP
    rw [hlc2, Polynomial.leadingCoeff_mul] at hlc
    exact (by decide : ¬ IsSquare (2 : ZMod 3)) ⟨_, hlc⟩

end MvPolynomial

end Witnesses
