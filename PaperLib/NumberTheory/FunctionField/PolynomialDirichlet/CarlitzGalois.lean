module

import PaperLib.NumberTheory.FunctionField.Cyclotomic.Basic
public import PaperLib.NumberTheory.FunctionField.CarlitzModule
public import PaperLib.NumberTheory.MulChar.DavenportHasse
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import PaperLib.NumberTheory.ExponentialSum.MonicEuler
import PaperLib.NumberTheory.MulChar.Orthogonality
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc

/-!
# Polynomial Dirichlet $L$-Polynomials and Carlitz Cyclotomic Galois Action

Over a finite field $F$ ($q = |F|$) and a monic modulus $Q \in F[X]$ of degree $d \ge 1$, every
multiplicative character $\chi : F[X] / (Q) \to \mathbb{C}$ attaches a polynomial Dirichlet
$L$-polynomial $L(u, \chi) = \sum_{n=0}^{d - 1} (\sum_{f \in \mathcal{M}_{n, q}} \chi(f)) u^n$.
When $\chi \ne 1$, division with remainder modulo $Q$ annihilates the degree-$n$ character sum for
all $n \ge d$, identifying $L(u, \chi)$ with the full monic Dirichlet $L$-series. We then prove the
Carlitz recurrence, the congruence $C_P(Y) \equiv Y^{|F|^{\deg P}} \pmod{P}$, the Carlitz--Artin
Galois isomorphism $\mathrm{Gal}(\mathrm{SplittingField}(C_Q^{F(X)}) / F(X)) \simeq^*
(F[X] / (Q))^\times$, exactness of the constant field $F$, and Frobenius identification.

## Main declarations

* `PaperLib.Polynomial.dirichletLPoly`, `PaperLib.Polynomial.dirichletLPoly_def`,
  `PaperLib.Polynomial.coeff_dirichletLPoly`, `PaperLib.Polynomial.coeff_dirichletLPoly_of_lt`,
  `PaperLib.Polynomial.coeff_dirichletLPoly_of_le`,
  `PaperLib.Polynomial.coeff_zero_dirichletLPoly`, `PaperLib.Polynomial.eval_zero_dirichletLPoly`,
  `PaperLib.Polynomial.natDegree_dirichletLPoly_le`,
  `PaperLib.Polynomial.sum_monicOfDegreeFinset_mulChar_eq_zero`,
  `PaperLib.Polynomial.coeff_dirichletLPoly_eq_sum_monicOfDegreeFinset`.
* `PaperLib.Polynomial.X_pow_sub_X_mul_coeff_carlitzPoly`,
  `PaperLib.Polynomial.exists_carlitzPoly_eq_X_pow_add_C_mul`.
* `PaperLib.Polynomial.carlitzCyclotomicGalHom`,
  `PaperLib.Polynomial.carlitzCyclotomicGalHom_injective`,
  `PaperLib.Polynomial.carlitzCyclotomicGalHom_bijective`,
  `PaperLib.Polynomial.carlitzCyclotomicGalEquiv`,
  `PaperLib.Polynomial.isIntegrallyClosedIn_carlitzSplittingField`,
  `PaperLib.Polynomial.unitOfIrreducibleNotDvd`,
  `PaperLib.Polynomial.unramified_and_relativeDegree_eq_orderOf_carlitz`.
-/

public section

open scoped BigOperators

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### 1. Polynomial Dirichlet $L$-Polynomials and Vanishing Above $\deg Q - 1$ -/

section FieldHelpers

variable {F : Type*} [Field F]

private noncomputable def polyOfFin (d : ℕ) (r : Fin d → F) : F[X] :=
  ∑ i : Fin d, C (r i) * X ^ (i : ℕ)

private lemma coeff_polyOfFin (d : ℕ) (r : Fin d → F) (k : ℕ) :
    (polyOfFin d r).coeff k = if hk : k < d then r ⟨k, hk⟩ else 0 := by
  simp only [polyOfFin, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < d
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · exact fun i _ hne ↦ ite_eq_right fun h ↦ hne (Fin.ext h.symm)
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h : k = i ↦ hk (h ▸ i.2)

private lemma degree_polyOfFin_lt {d : ℕ} (r : Fin d → F) :
    (polyOfFin d r).degree < (d : WithBot ℕ) := by
  by_cases h0 : polyOfFin d r = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe d
  · rw [degree_eq_natDegree h0]
    refine (Nat.cast_lt (α := WithBot ℕ)).mpr ?_
    by_contra! hle
    have hc := coeff_polyOfFin d r (polyOfFin d r).natDegree
    rw [dite_eq_right (not_lt.mpr hle)] at hc
    exact leadingCoeff_ne_zero.mpr h0 hc

private lemma polyOfFin_coeff_of_degree_lt {p : F[X]} {d : ℕ} (hp : p.degree < (d : WithBot ℕ)) :
    polyOfFin d (fun i ↦ p.coeff i) = p := by
  ext k; rw [coeff_polyOfFin]; split_ifs with hk
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hp.trans_le (Nat.cast_le.mpr (not_lt.mp hk)))).symm

private lemma bijective_mk_polyOfFin {Q : F[X]} (hQ : Q.Monic) (hQ0 : Q ≠ 0) :
    Function.Bijective (fun r : Fin Q.natDegree → F ↦
      Ideal.Quotient.mk (Ideal.span {Q}) (polyOfFin Q.natDegree r)) := by
  have hQdeg : Q.degree = (Q.natDegree : WithBot ℕ) := degree_eq_natDegree hQ0
  refine ⟨fun r₁ r₂ h ↦ ?_, fun x ↦ ?_⟩
  · have hdvd : Q ∣ polyOfFin Q.natDegree r₁ - polyOfFin Q.natDegree r₂ := by
      rwa [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have hlt : (polyOfFin Q.natDegree r₁ - polyOfFin Q.natDegree r₂).degree < Q.degree := by
      rw [hQdeg]
      exact (degree_sub_le _ _).trans_lt (max_lt (degree_polyOfFin_lt r₁) (degree_polyOfFin_lt r₂))
    have hsub0 : polyOfFin Q.natDegree r₁ - polyOfFin Q.natDegree r₂ = 0 := by
      by_contra hne; exact not_le_of_gt hlt (degree_le_of_dvd hdvd hne)
    ext ⟨k, hk⟩
    simpa only [coeff_polyOfFin, dite_eq_left hk] using
      congrArg (fun p : F[X] ↦ p.coeff k) (sub_eq_zero.mp hsub0)
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hlt : (p %ₘ Q).degree < (Q.natDegree : WithBot ℕ) := hQdeg ▸ degree_modByMonic_lt p hQ
    refine ⟨fun i ↦ (p %ₘ Q).coeff i, ?_⟩
    dsimp only; rw [polyOfFin_coeff_of_degree_lt hlt]
    conv_rhs => rw [← modByMonic_add_div p Q]
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q),
      zero_mul, add_zero]

private lemma mul_divByMonic_of_dvd {a b : F[X]} (hb : b.Monic) (hdvd : b ∣ a) :
    b * (a /ₘ b) = a := by
  have h := modByMonic_add_div a b
  rwa [(modByMonic_eq_zero_iff_dvd hb).mpr hdvd, zero_add] at h

private lemma exists_eq_X_sq_mul_of_coeff_zero_one {R : Type*} [CommRing R] {D : R[X]}
    (h0 : D.coeff 0 = 0) (h1 : D.coeff 1 = 0) : ∃ H : R[X], D = X ^ 2 * H := by
  obtain ⟨H₁, hH₁⟩ := X_dvd_iff.mpr h0
  obtain ⟨H, hH⟩ := X_dvd_iff.mpr (show H₁.coeff 0 = 0 by rwa [hH₁, coeff_X_mul] at h1)
  exact ⟨H, by rw [hH₁, hH, sq, mul_assoc]⟩

private lemma card_le_of_forall_pow_eq_self {L : Type*} [Field L] [Fintype L] {N : ℕ}
    (hN : 1 < N) (hall : ∀ y : L, y ^ N = y) : Fintype.card L ≤ N := by
  classical
  set g : L[X] := X ^ N - X
  have hg_deg : g.natDegree = N := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hN),
      natDegree_X_pow]
  have hg_ne : g ≠ 0 := fun h0 ↦ by have := congrArg natDegree h0; simp [hg_deg] at this; omega
  have hsub : (Finset.univ : Finset L) ⊆ g.roots.toFinset := fun y _ ↦ by
    rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
    simp [g, hall y]
  calc Fintype.card L = (Finset.univ : Finset L).card := Finset.card_univ.symm
    _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' g
    _ = N := hg_deg

private lemma algebraMap_poly_ratFunc_injective :
    Function.Injective (algebraMap F[X] (RatFunc F)) :=
  IsFractionRing.injective F[X] (RatFunc F)

private lemma algebraMap_poly_mem_integers_of_adic {E : Type*} [Field E] [Algebra F E]
    [Algebra (RatFunc F) E] [Algebra F[X] E] [IsScalarTower F (RatFunc F) E]
    [IsScalarTower F[X] (RatFunc F) E] [Algebra.IsIntegral (RatFunc F) E]
    {R : F[X]} (hR : Irreducible R) {𝔓 : TauCeti.Place F E}
    (h𝔓 : 𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR) (p : F[X]) :
    algebraMap F[X] E p ∈ 𝔓.integers := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [map_zero]; exact 𝔓.integers.zero_mem
  · rw [𝔓.mem_integers_iff_ord_nonneg, IsScalarTower.algebraMap_apply F[X] (RatFunc F) E,
      TauCeti.Place.ord_algebraMap_eq_of_restrict_eq hR h𝔓]
    positivity

private lemma aeval_mem_integers_of_adic {E : Type*} [Field E] [Algebra F E]
    [Algebra (RatFunc F) E] [Algebra F[X] E] [IsScalarTower F (RatFunc F) E]
    [IsScalarTower F[X] (RatFunc F) E] [Algebra.IsIntegral (RatFunc F) E]
    {R : F[X]} (hR : Irreducible R) {𝔓 : TauCeti.Place F E}
    (h𝔓 : 𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR)
    {z : E} (hz : z ∈ 𝔓.integers) (G : Polynomial F[X]) :
    aeval z G ∈ 𝔓.integers := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact mul_mem (algebraMap_poly_mem_integers_of_adic hR h𝔓 c) (pow_mem hz k)

/-- Construct the unit $R \bmod Q \in (F[X] / (Q))^\times$ for an irreducible
$R \nmid Q$. -/
@[expose] noncomputable def unitOfIrreducibleNotDvd {Q R : F[X]} (hR : Irreducible R)
    (hRQ : ¬ (R ∣ Q)) : (F[X] ⧸ Ideal.span {Q})ˣ :=
  let hcop : IsCoprime R Q := hR.coprime_iff_not_dvd.mpr hRQ
  Units.mkOfMulEqOne (Ideal.Quotient.mk (Ideal.span {Q}) R)
    (Ideal.Quotient.mk (Ideal.span {Q}) hcop.choose)
    (by
      calc Ideal.Quotient.mk (Ideal.span {Q}) R * Ideal.Quotient.mk (Ideal.span {Q}) hcop.choose
          = Ideal.Quotient.mk (Ideal.span {Q})
              (hcop.choose * R + hcop.choose_spec.choose * Q) := by
            rw [map_add, map_mul, map_mul,
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q),
              mul_zero, add_zero, mul_comm]
        _ = 1 := by rw [hcop.choose_spec.choose_spec, map_one])

/-- Underlying quotient element of `PaperLib.Polynomial.unitOfIrreducibleNotDvd`. -/
@[simp] theorem val_unitOfIrreducibleNotDvd {Q R : F[X]} (hR : Irreducible R)
    (hRQ : ¬ (R ∣ Q)) :
    (unitOfIrreducibleNotDvd hR hRQ : F[X] ⧸ Ideal.span {Q}) =
      Ideal.Quotient.mk (Ideal.span {Q}) R := rfl

end FieldHelpers

section DirichletLPoly

variable {F : Type*} [Field F] [Fintype F]

/-- The polynomial Dirichlet $L$-polynomial
$L(u, \chi) = \sum_{n=0}^{\deg Q - 1} (\sum_{f \in \mathcal{M}_n} \chi(f \bmod Q)) u^n \in
\mathbb{C}[u]$ attached to a modulus $Q \in F[X]$ and a multiplicative character
$\chi : F[X] / (Q) \to \mathbb{C}$. -/
@[expose] noncomputable def dirichletLPoly (Q : F[X])
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) : ℂ[X] :=
  ∑ n ∈ Finset.range Q.natDegree,
    Polynomial.C (∑ f ∈ monicOfDegreeFinset F n, χ (Ideal.Quotient.mk (Ideal.span {Q}) f)) *
      Polynomial.X ^ n

/-- Explicit definitional unfolding of `PaperLib.Polynomial.dirichletLPoly`. -/
theorem dirichletLPoly_def (Q : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    dirichletLPoly Q χ = ∑ n ∈ Finset.range Q.natDegree,
      Polynomial.C (∑ f ∈ monicOfDegreeFinset F n, χ (Ideal.Quotient.mk (Ideal.span {Q}) f)) *
        Polynomial.X ^ n := rfl

/-- Coefficient formula for `PaperLib.Polynomial.dirichletLPoly` across all degrees
$n \in \mathbb{N}$. -/
theorem coeff_dirichletLPoly (Q : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (n : ℕ) :
    (dirichletLPoly Q χ).coeff n =
      if n < Q.natDegree then
        ∑ f ∈ monicOfDegreeFinset F n, χ (Ideal.Quotient.mk (Ideal.span {Q}) f)
      else 0 := by
  rw [dirichletLPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

/-- Below `Q.natDegree`, the $n$-th coefficient of `dirichletLPoly Q χ` sums $\chi(f \bmod Q)$ over
monic polynomials of degree $n$. -/
theorem coeff_dirichletLPoly_of_lt {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    {n : ℕ} (hn : n < Q.natDegree) :
    (dirichletLPoly Q χ).coeff n =
      ∑ f ∈ monicOfDegreeFinset F n, χ (Ideal.Quotient.mk (Ideal.span {Q}) f) := by
  rw [coeff_dirichletLPoly, ite_eq_left hn]

/-- At or above `Q.natDegree`, the $n$-th coefficient of `dirichletLPoly Q χ` vanishes by
truncation. -/
theorem coeff_dirichletLPoly_of_le {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    {n : ℕ} (hn : Q.natDegree ≤ n) :
    (dirichletLPoly Q χ).coeff n = 0 := by
  rw [coeff_dirichletLPoly, ite_eq_right (not_lt.mpr hn)]

/-- When $1 \le \deg Q$, `dirichletLPoly Q χ` has constant term $1$. -/
@[simp] theorem coeff_zero_dirichletLPoly {Q : F[X]} (hd : 1 ≤ Q.natDegree)
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    (dirichletLPoly Q χ).coeff 0 = 1 := by
  rw [coeff_dirichletLPoly_of_lt (Nat.pos_of_ne_zero (by omega)), monicOfDegreeFinset_zero,
    Finset.sum_singleton, map_one, MulChar.map_one]

/-- When $1 \le \deg Q$, evaluating `dirichletLPoly Q χ` at $0$ gives $1$. -/
@[simp] theorem eval_zero_dirichletLPoly {Q : F[X]} (hd : 1 ≤ Q.natDegree)
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    (dirichletLPoly Q χ).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_dirichletLPoly hd χ]

/-- When $1 \le \deg Q$, `dirichletLPoly Q χ` has natural degree at most $\deg Q - 1$. -/
theorem natDegree_dirichletLPoly_le {Q : F[X]} (hd : 1 ≤ Q.natDegree)
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    (dirichletLPoly Q χ).natDegree ≤ Q.natDegree - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_dirichletLPoly_of_le (by omega)

/-- **Vanishing of monic character sums above $\deg Q - 1$**: for a monic polynomial $Q \in F[X]$
of degree $d \ge 1$, a non-principal character $\chi \ne 1$ modulo $Q$, and every $n \ge d$,
$$\sum_{f \in \mathcal{M}_{n, q}} \chi(f \bmod Q) = 0.$$ -/
theorem sum_monicOfDegreeFinset_mulChar_eq_zero {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) {n : ℕ} (hn : Q.natDegree ≤ n) :
    ∑ f ∈ monicOfDegreeFinset F n, χ (Ideal.Quotient.mk (Ideal.span {Q}) f) = 0 := by
  classical
  have hQ0 : Q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hd; omega
  set d := Q.natDegree
  have hQdeg : Q.degree = (d : WithBot ℕ) := degree_eq_natDegree hQ0
  let eQuot : (Fin d → F) ≃ (F[X] ⧸ Ideal.span {Q}) :=
    Equiv.ofBijective _ (bijective_mk_polyOfFin hQ hQ0)
  let _ : Fintype (F[X] ⧸ Ideal.span {Q}) := Fintype.ofEquiv (Fin d → F) eQuot
  have hsum_quot : ∑ r : Fin d → F, χ (Ideal.Quotient.mk (Ideal.span {Q}) (polyOfFin d r)) = 0 := by
    change ∑ r : Fin d → F, χ (eQuot r) = 0
    rw [eQuot.sum_comp]; exact MulChar.sum_eq_zero_of_ne_one hχ
  have hbij : ∑ f ∈ monicOfDegreeFinset F n, χ (Ideal.Quotient.mk (Ideal.span {Q}) f) =
      ∑ p ∈ monicOfDegreeFinset F (n - d) ×ˢ (Finset.univ : Finset (Fin d → F)),
        χ (Ideal.Quotient.mk (Ideal.span {Q}) (polyOfFin d p.2)) := by
    symm
    refine Finset.sum_nbij' (fun p ↦ p.1 * Q + polyOfFin d p.2)
      (fun f ↦ (f /ₘ Q, fun i ↦ (f %ₘ Q).coeff i)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨h, r⟩ hp
      obtain ⟨hhm, hhd⟩ := mem_monicOfDegreeFinset.mp (Finset.mem_product.mp hp).1
      have hmul_m : (h * Q).Monic := hhm.mul hQ
      have hmul_d : (h * Q).natDegree = n := by
        rw [hhm.natDegree_mul hQ, hhd, Nat.sub_add_cancel hn]
      have hlt : (polyOfFin d r).degree < (h * Q).degree := by
        rw [degree_eq_natDegree hmul_m.ne_zero, hmul_d]
        exact (degree_polyOfFin_lt r).trans_le (Nat.cast_le.mpr hn)
      exact mem_monicOfDegreeFinset.mpr
        ⟨hmul_m.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hmul_d⟩
    · intro f hf
      obtain ⟨hfm, hfd⟩ := mem_monicOfDegreeFinset.mp hf
      refine Finset.mem_product.mpr ⟨mem_monicOfDegreeFinset.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
      · have heq : Q * (f /ₘ Q) = f + -(f %ₘ Q) := by
          have := modByMonic_add_div f Q; linear_combination this
        have hlt : (-(f %ₘ Q)).degree < f.degree := by
          rw [degree_neg, degree_eq_natDegree hfm.ne_zero, hfd]
          exact (degree_modByMonic_lt f hQ).trans_le (hQdeg ▸ Nat.cast_le.mpr hn)
        have hlc : (Q * (f /ₘ Q)).leadingCoeff = 1 := by
          rw [heq, leadingCoeff_add_of_degree_lt' hlt, hfm.leadingCoeff]
        rwa [leadingCoeff_mul, hQ.leadingCoeff, one_mul] at hlc
      · rw [natDegree_divByMonic f hQ, hfd]
    · rintro ⟨h, r⟩ _
      have huniq := div_modByMonic_unique (f := h * Q + polyOfFin d r) (g := Q)
        h (polyOfFin d r) hQ ⟨by rw [mul_comm, add_comm], hQdeg ▸ degree_polyOfFin_lt r⟩
      ext1
      · exact huniq.1
      · ext ⟨k, hk⟩; dsimp only; rw [huniq.2, coeff_polyOfFin, dite_eq_left hk]
    · intro f _; dsimp only
      rw [polyOfFin_coeff_of_degree_lt (hQdeg ▸ degree_modByMonic_lt f hQ),
        mul_comm, add_comm, modByMonic_add_div]
    · rintro ⟨h, r⟩ _; dsimp only
      rw [map_add, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q), mul_zero, zero_add]
  rw [hbij, Finset.sum_product]
  exact Finset.sum_eq_zero fun _ _ ↦ hsum_quot

/-- For a monic modulus $Q \in F[X]$ of degree $d \ge 1$ and a non-principal character $\chi \ne 1$,
every coefficient $[u^n] L(u, \chi)$ ($n \in \mathbb{N}$) equals the degree-$n$ monic character
sum $\sum_{f \in \mathcal{M}_{n, q}} \chi(f \bmod Q)$. -/
theorem coeff_dirichletLPoly_eq_sum_monicOfDegreeFinset {Q : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) (n : ℕ) :
    (dirichletLPoly Q χ).coeff n =
      ∑ f ∈ monicOfDegreeFinset F n, χ (Ideal.Quotient.mk (Ideal.span {Q}) f) := by
  by_cases hn : n < Q.natDegree
  · exact coeff_dirichletLPoly_of_lt hn
  · rw [coeff_dirichletLPoly_of_le (not_lt.mp hn),
      sum_monicOfDegreeFinset_mulChar_eq_zero hQ hd hχ (not_lt.mp hn)]

end DirichletLPoly

/-! ### 2. Carlitz Coefficient Recurrence and Prime Congruence Modulo Irreducibles -/

section CarlitzCongruence

variable {F : Type*} [Field F] [Finite F]

private lemma coeff_pow_natCard_mul (G : Polynomial F[X]) (m : ℕ) :
    (G ^ Nat.card F).coeff (m * Nat.card F) = (G.coeff m) ^ Nat.card F := by
  classical
  let _ := Fintype.ofFinite F
  set q := Nat.card F
  have hq : 0 < q := Finite.card_pos
  have hexp : G ^ q = ∑ k ∈ G.support, C ((G.coeff k) ^ q) * X ^ (k * q) := by
    conv_lhs => rw [G.as_sum_support_C_mul_X_pow]
    have hmap := map_sum (FiniteField.frobeniusAlgHom F (Polynomial F[X]))
      (fun k ↦ C (G.coeff k) * X ^ k) G.support
    simp only [FiniteField.coe_frobeniusAlgHom, ← Nat.card_eq_fintype_card] at hmap
    rw [hmap]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← C_pow, ← pow_mul]
  rw [hexp, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m ∈ G.support
  · rw [Finset.sum_eq_single m (fun k _ hne ↦ ite_eq_right fun h ↦
      hne (Nat.eq_of_mul_eq_mul_right hq h.symm)) (fun hnot ↦ False.elim (hnot hm))]
    simp
  · rw [Finset.sum_eq_zero, notMem_support_iff.mp hm, zero_pow hq.ne']
    intro k hk; refine ite_eq_right fun h ↦ hm ?_
    have hkm : m = k := Nat.eq_of_mul_eq_mul_right hq h; rwa [hkm]

/-- **Carlitz coefficient recurrence**: for every $a \in F[X]$ and every $j \ge 1$, writing
$q = |F|$, the coefficients of the universal Carlitz polynomial $C_a(Y) \in (F[X])[Y]$ satisfy
$$(X^{q^j} - X) \cdot [Y^{q^j}] C_a(Y) = ([Y^{q^{j-1}}] C_a(Y))^q - [Y^{q^{j-1}}] C_a(Y).$$ -/
theorem X_pow_sub_X_mul_coeff_carlitzPoly (a : F[X]) {j : ℕ} (hj : 1 ≤ j) :
    (X ^ (Nat.card F ^ j) - X) * (carlitzPoly F a).coeff (Nat.card F ^ j) =
      ((carlitzPoly F a).coeff (Nat.card F ^ (j - 1))) ^ Nat.card F -
        (carlitzPoly F a).coeff (Nat.card F ^ (j - 1)) := by
  classical
  let _ := Fintype.ofFinite F
  set q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hcomm := carlitzPoly_comp_comm (F := F) X a
  rw [carlitzPoly_X] at hcomm
  have hlhs : ((C (X : F[X]) * X + X ^ q).comp (carlitzPoly F a)).coeff (q ^ j) =
      X * (carlitzPoly F a).coeff (q ^ j) +
        ((carlitzPoly F a).coeff (q ^ (j - 1))) ^ q := by
    rw [add_comp, mul_comp, C_comp, pow_comp, X_comp, coeff_add, coeff_C_mul]
    congr 1
    have hqj : q ^ j = q ^ (j - 1) * q := by conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
    rw [hqj]; exact coeff_pow_natCard_mul (carlitzPoly F a) (q ^ (j - 1))
  obtain ⟨f, hf⟩ :=
    (isQLinearized_iff_mem_range_qLinearizedMap hq).mp (isQLinearized_carlitzPoly (F := F) a)
  have hf_coeff : ∀ i : ℕ, f.coeff i = (carlitzPoly F a).coeff (q ^ i) := fun i ↦ by
    rw [← hf, coeff_qLinearizedMap_pow hq]
  have hrhs : ((carlitzPoly F a).comp (C (X : F[X]) * X + X ^ q)).coeff (q ^ j) =
      X ^ (q ^ j) * (carlitzPoly F a).coeff (q ^ j) +
        (carlitzPoly F a).coeff (q ^ (j - 1)) := by
    have hf_sum : carlitzPoly F a = ∑ i ∈ f.support, C (f.coeff i) * X ^ (q ^ i) := by
      rw [← hf]; conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ qLinearizedMap_C_mul_X_pow q i (f.coeff i)
    have hcomp_sum : (carlitzPoly F a).comp (C (X : F[X]) * X + X ^ q) =
        ∑ i ∈ f.support,
          (C (f.coeff i * X ^ (q ^ i)) * X ^ (q ^ i) + C (f.coeff i) * X ^ (q ^ (i + 1))) := by
      conv_lhs => rw [hf_sum]
      rw [sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comp, C_comp, pow_comp, X_comp]
      have hpow_add : (C (X : F[X]) * X + X ^ q) ^ (q ^ i) =
          (C (X : F[X]) * X) ^ (q ^ i) + (X ^ q : Polynomial F[X]) ^ (q ^ i) := by
        simpa only [TauCeti.FiniteField.frobeniusAlgHom_pow_apply] using
          map_add ((FiniteField.frobeniusAlgHom F (Polynomial F[X])) ^ i)
            (C (X : F[X]) * X) (X ^ q)
      rw [hpow_add, mul_pow, ← C_pow, ← pow_mul, pow_succ', mul_add, ← mul_assoc, ← C_mul]
    rw [hcomp_sum, Finset.sum_add_distrib, coeff_add, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    have hs1 : (∑ i ∈ f.support, if q ^ j = q ^ i then f.coeff i * X ^ (q ^ i) else 0) =
        X ^ (q ^ j) * (carlitzPoly F a).coeff (q ^ j) := by
      by_cases hj_mem : j ∈ f.support
      · rw [Finset.sum_eq_single j (fun i _ hne ↦ ite_eq_right fun h ↦
          hne (Nat.pow_right_injective hq h.symm)) (fun hnot ↦ False.elim (hnot hj_mem)),
          ite_eq_left rfl, hf_coeff j, mul_comm]
      · rw [Finset.sum_eq_zero, ← hf_coeff j, notMem_support_iff.mp hj_mem, mul_zero]
        intro i hi; refine ite_eq_right fun h ↦ hj_mem ?_
        have hij : j = i := Nat.pow_right_injective hq h; rwa [hij]
    have hs2 : (∑ i ∈ f.support, if q ^ j = q ^ (i + 1) then f.coeff i else 0) =
        (carlitzPoly F a).coeff (q ^ (j - 1)) := by
      by_cases hj1_mem : j - 1 ∈ f.support
      · rw [Finset.sum_eq_single (j - 1) (fun i _ hne ↦ ite_eq_right fun h ↦ hne <| by
          have := Nat.pow_right_injective hq h; omega) (fun hnot ↦ False.elim (hnot hj1_mem)),
          Nat.sub_add_cancel hj, ite_eq_left rfl, hf_coeff]
      · rw [Finset.sum_eq_zero, ← hf_coeff (j - 1), notMem_support_iff.mp hj1_mem]
        intro i hi; refine ite_eq_right fun h ↦ hj1_mem ?_
        have heq := Nat.pow_right_injective hq h
        have : j - 1 = i := by omega
        rwa [this]
    rw [hs1, hs2]
  have heq := congrArg (fun P : Polynomial F[X] ↦ P.coeff (q ^ j)) hcomm
  rw [hlhs, hrhs, add_comm (X * _)] at heq
  rw [sub_mul, sub_eq_sub_iff_add_eq_add]; exact heq.symm

/-- **Polynomial decomposition of $C_P(Y)$ modulo $P$**: for every monic irreducible $P \in F[X]$,
there exists $G \in (F[X])[Y]$ of degree strictly less than $|F|^{\deg P}$ such that
$$C_P(Y) = Y^{|F|^{\deg P}} + C(P) \cdot G(Y).$$ -/
theorem exists_carlitzPoly_eq_X_pow_add_C_mul {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) :
    ∃ G : Polynomial F[X], G.degree < ((Nat.card F ^ P.natDegree : ℕ) : WithBot ℕ) ∧
      carlitzPoly F P = X ^ (Nat.card F ^ P.natDegree) + C P * G := by
  classical
  set N : ℕ := Nat.card F ^ P.natDegree
  have hmonic : (carlitzPoly F P).Monic := monic_carlitzPoly_iff.mpr hPm
  have hdeg : (carlitzPoly F P).natDegree = N := natDegree_carlitzPoly hP.ne_zero
  set D : Polynomial F[X] := carlitzPoly F P - X ^ N
  have hD_deg : D.degree < (N : WithBot ℕ) := by
    have hXN : (X ^ N : Polynomial F[X]).Monic := monic_X_pow N
    have hdeg_eq : (carlitzPoly F P).degree = (X ^ N : Polynomial F[X]).degree := by
      rw [degree_eq_natDegree hmonic.ne_zero, hdeg, degree_X_pow]
    have hlt := degree_sub_lt_left hdeg_eq hmonic.ne_zero
      (hmonic.leadingCoeff.trans hXN.leadingCoeff.symm)
    rwa [degree_eq_natDegree hmonic.ne_zero, hdeg] at hlt
  have hD_dvd : ∀ k : ℕ, P ∣ D.coeff k := fun k ↦ by
    by_cases hk : k = N
    · rw [hk, coeff_eq_zero_of_degree_lt hD_deg]; exact dvd_zero P
    · simp only [D, coeff_sub, coeff_X_pow, ite_eq_right hk, sub_zero]
      exact PaperLib.Polynomial.dvd_coeff_carlitzPoly_of_irreducible hP hk
  choose g hg using hD_dvd
  let G : Polynomial F[X] := ∑ k ∈ Finset.range N, C (g k) * X ^ k
  have hG_coeff : ∀ k : ℕ, G.coeff k = if k < N then g k else 0 := fun k ↦ by
    simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
  have hCG : C P * G = D := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
    rw [coeff_C_mul, hG_coeff]; split_ifs with hk
    · exact (hg k).symm
    · rw [mul_zero]
      exact (coeff_eq_zero_of_degree_lt
        (hD_deg.trans_le ((Nat.cast_le (α := WithBot ℕ)).mpr (not_lt.mp hk)))).symm
  refine ⟨G, ?_, by rw [hCG]; simp [D]⟩
  by_cases hG0 : G = 0
  · rw [hG0, degree_zero]; exact WithBot.bot_lt_coe N
  · rw [degree_eq_natDegree hG0]
    refine (Nat.cast_lt (α := WithBot ℕ)).mpr ?_
    by_contra! hle
    have hc := hG_coeff G.natDegree
    rw [ite_eq_right (not_lt.mpr hle)] at hc
    exact leadingCoeff_ne_zero.mpr hG0 hc

end CarlitzCongruence

/-! ### 3. Carlitz Cyclotomic Galois Representation, Ramification, and Frobenius -/

section CarlitzCyclotomic

variable {F : Type*} [Field F] [Finite F]

/-- Tower compatibility between $F$, $F[X]$, and $\mathrm{SplittingField}(C_Q^{F(X)})$. -/
theorem isScalarTower_carlitzSplittingField (Q : F[X]) :
    IsScalarTower F F[X] (carlitzPolyMap F (RatFunc F) Q).SplittingField :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply F (RatFunc F) _,
      IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) _]

private lemma algebraMap_poly_splittingField_injective (Q : F[X]) :
    Function.Injective (algebraMap F[X] (carlitzPolyMap F (RatFunc F) Q).SplittingField) := by
  rw [IsScalarTower.algebraMap_eq F[X] (RatFunc F) _]
  exact (algebraMap (RatFunc F) _).injective.comp algebraMap_poly_ratFunc_injective

private lemma splits_carlitzPolyMap_splittingField (Q : F[X]) :
    (carlitzPolyMap F (carlitzPolyMap F (RatFunc F) Q).SplittingField Q).Splits := by
  have heq : carlitzPolyMap F (carlitzPolyMap F (RatFunc F) Q).SplittingField Q =
      (carlitzPolyMap F (RatFunc F) Q).map
        (algebraMap (RatFunc F) (carlitzPolyMap F (RatFunc F) Q).SplittingField) := by
    rw [carlitzPolyMap_def, carlitzPolyMap_def, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq F[X] (RatFunc F)]
  rw [heq]; exact Polynomial.SplittingField.splits _

private lemma gal_carlitzHom_comm (Q b : F[X])
    (σ : (carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
      (carlitzPolyMap F (RatFunc F) Q).SplittingField)
    (x : (carlitzPolyMap F (RatFunc F) Q).SplittingField) :
    σ (carlitzHom F _ b x) = carlitzHom F _ b (σ x) := by
  have := isScalarTower_carlitzSplittingField (F := F) Q
  exact algHom_carlitzHom (σ.restrictScalars F[X]).toAlgHom b x

private noncomputable def torsionAutOfGal (Q a : F[X]) :
    ((carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
      (carlitzPolyMap F (RatFunc F) Q).SplittingField) →*
    (Carlitz.torsion F (carlitzPolyMap F (RatFunc F) Q).SplittingField a ≃ₗ[F[X]]
      Carlitz.torsion F (carlitzPolyMap F (RatFunc F) Q).SplittingField a) where
  toFun σ :=
    { toFun := fun x ↦ ⟨Carlitz.toCarlitz (σ x.1.ofCarlitz), by
        rw [Carlitz.mem_torsion_iff, Carlitz.ofCarlitz_toCarlitz, ← gal_carlitzHom_comm,
          Carlitz.mem_torsion_iff.mp x.2, map_zero]⟩
      invFun := fun x ↦ ⟨Carlitz.toCarlitz (σ.symm x.1.ofCarlitz), by
        rw [Carlitz.mem_torsion_iff, Carlitz.ofCarlitz_toCarlitz, ← gal_carlitzHom_comm,
          Carlitz.mem_torsion_iff.mp x.2, map_zero]⟩
      left_inv := fun _ ↦ Subtype.ext (Carlitz.ext (by simp))
      right_inv := fun _ ↦ Subtype.ext (Carlitz.ext (by simp))
      map_add' := fun _ _ ↦ Subtype.ext (Carlitz.ext (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (Carlitz.ext (by simp [gal_carlitzHom_comm])) }
  map_one' := LinearEquiv.ext fun _ ↦ Subtype.ext (Carlitz.ext rfl)
  map_mul' _ _ := LinearEquiv.ext fun _ ↦ Subtype.ext (Carlitz.ext rfl)

/-- The canonical Carlitz cyclotomic Galois representation
$\rho_Q : \mathrm{Gal}(\mathrm{SplittingField}(C_Q^{F(X)}) / F(X)) \to^* (F[X] / (Q))^\times$. -/
noncomputable def carlitzCyclotomicGalHom {Q : F[X]} (hQ : Q ≠ 0) :
    ((carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
      (carlitzPolyMap F (RatFunc F) Q).SplittingField) →*
    (F[X] ⧸ Ideal.span {Q})ˣ :=
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  (Carlitz.torsionAutMulEquivUnits (algebraMap_poly_splittingField_injective Q) hQ
    (splits_carlitzPolyMap_splittingField Q)).symm.toMonoidHom.comp (torsionAutOfGal Q Q)

private lemma carlitzCyclotomicGalHom_def_eq {Q : F[X]} (hQ : Q ≠ 0) :
    carlitzCyclotomicGalHom hQ =
      let _ := isScalarTower_carlitzSplittingField (F := F) Q
      (Carlitz.torsionAutMulEquivUnits (algebraMap_poly_splittingField_injective Q) hQ
        (splits_carlitzPolyMap_splittingField Q)).symm.toMonoidHom.comp (torsionAutOfGal Q Q) := rfl

private lemma apply_eq_carlitzHom_of_carlitzCyclotomicGalHom {Q m : F[X]} (hQ : Q ≠ 0)
    (σ : (carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
      (carlitzPolyMap F (RatFunc F) Q).SplittingField)
    (hm : (carlitzCyclotomicGalHom hQ σ : F[X] ⧸ Ideal.span {Q}) =
      Ideal.Quotient.mk (Ideal.span {Q}) m)
    {z : (carlitzPolyMap F (RatFunc F) Q).SplittingField}
    (hz : carlitzHom F _ Q z = 0) :
    σ z = carlitzHom F _ m z := by
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hinj := algebraMap_poly_splittingField_injective (F := F) Q
  have hsp := splits_carlitzPolyMap_splittingField (F := F) Q
  let x : Carlitz.torsion F (carlitzPolyMap F (RatFunc F) Q).SplittingField Q :=
    ⟨Carlitz.toCarlitz z, by rwa [Carlitz.mem_torsion_iff]⟩
  have h1 := Carlitz.torsionAutOfUnits_mk (carlitzCyclotomicGalHom hQ σ) hm x
  have h2 : Carlitz.torsionAutOfUnits (carlitzCyclotomicGalHom hQ σ) = torsionAutOfGal Q Q σ := by
    rw [← Carlitz.torsionAutMulEquivUnits_apply hinj hQ hsp, carlitzCyclotomicGalHom_def_eq]
    exact (Carlitz.torsionAutMulEquivUnits hinj hQ hsp).apply_symm_apply (torsionAutOfGal Q Q σ)
  rwa [h2] at h1

private lemma dvd_sub_of_apply_torsionGenerator {Q d r : F[X]} (hQ : Q ≠ 0) (hd : d ≠ 0)
    (hdQ : d ∣ Q)
    (σ : (carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
      (carlitzPolyMap F (RatFunc F) Q).SplittingField)
    (m : F[X])
    (hm : (carlitzCyclotomicGalHom hQ σ : F[X] ⧸ Ideal.span {Q}) =
      Ideal.Quotient.mk (Ideal.span {Q}) m)
    (hact : let _ := isScalarTower_carlitzSplittingField (F := F) Q
      ∀ (hsplits_d : (carlitzPolyMap F _ d).Splits),
      σ (Carlitz.torsionGenerator (algebraMap_poly_splittingField_injective Q) hd
          hsplits_d).1.ofCarlitz =
        carlitzHom F _ r (Carlitz.torsionGenerator (algebraMap_poly_splittingField_injective Q)
          hd hsplits_d).1.ofCarlitz) :
    d ∣ m - r := by
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hinj := algebraMap_poly_splittingField_injective (F := F) Q
  have hsplits_d : (carlitzPolyMap F _ d).Splits :=
    (splits_carlitzPolyMap_splittingField Q).of_dvd (carlitzPolyMap_ne_zero hinj hQ)
      (carlitzPolyMap_dvd_of_dvd hdQ)
  let lam := Carlitz.torsionGenerator hinj hd hsplits_d
  have hQ_zero : carlitzHom F _ Q lam.1.ofCarlitz = 0 :=
    Carlitz.mem_torsion_iff.mp (Carlitz.torsion_le_of_dvd hdQ lam.2)
  have hm_eq := (apply_eq_carlitzHom_of_carlitzCyclotomicGalHom hQ σ hm hQ_zero).symm.trans
    (hact hsplits_d)
  have hsub0 : carlitzHom F _ (m - r) lam.1.ofCarlitz = 0 := by
    rw [sub_eq_add_neg, carlitzHom_add_apply, hm_eq,
      show (-r : F[X]) = (-1 : F) • r by simp, map_smul, LinearMap.smul_apply, neg_one_smul,
      add_neg_cancel]
  rw [← Ideal.mem_span_singleton, ← Carlitz.torsionGenerator_spec hinj hd hsplits_d,
    Ideal.mem_torsionOf_iff, ← Carlitz.ofCarlitz_eq_zero, Carlitz.ofCarlitz_smul]
  exact hsub0

private lemma aeval_carlitzPolyMap_splittingField (Q : F[X])
    (z : (carlitzPolyMap F (RatFunc F) Q).SplittingField) :
    aeval z (carlitzPolyMap F (RatFunc F) Q) = carlitzHom F _ Q z := by
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hmap : (carlitzPolyMap F (RatFunc F) Q).map
      (algebraMap (RatFunc F) (carlitzPolyMap F (RatFunc F) Q).SplittingField) =
      carlitzPolyMap F (carlitzPolyMap F (RatFunc F) Q).SplittingField Q := by
    rw [carlitzPolyMap_def, carlitzPolyMap_def, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq F[X] (RatFunc F)]
  rw [aeval_def, ← eval_map, hmap, eval_carlitzPolyMap]

/-- `PaperLib.Polynomial.carlitzCyclotomicGalHom` is injective for every nonzero $Q \in F[X]$. -/
theorem carlitzCyclotomicGalHom_injective {Q : F[X]} (hQ : Q ≠ 0) :
    Function.Injective (carlitzCyclotomicGalHom (F := F) hQ) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro σ hσ; rw [MonoidHom.mem_ker] at hσ
  let S : Subalgebra (RatFunc F) (carlitzPolyMap F (RatFunc F) Q).SplittingField :=
    AlgHom.equalizer σ.toAlgHom (AlgHom.id (RatFunc F) _)
  have hroot : (carlitzPolyMap F (RatFunc F) Q).rootSet
      (carlitzPolyMap F (RatFunc F) Q).SplittingField ⊆ S := fun z hz ↦ by
    rw [mem_rootSet_of_ne (carlitzPolyMap_ne_zero algebraMap_poly_ratFunc_injective hQ),
      aeval_carlitzPolyMap_splittingField] at hz
    have hfix := apply_eq_carlitzHom_of_carlitzCyclotomicGalHom hQ σ
      (by rw [hσ, Units.val_one, ← map_one (Ideal.Quotient.mk (Ideal.span {Q}))]) hz
    rw [carlitzHom_one_apply] at hfix
    exact (AlgHom.mem_equalizer σ.toAlgHom (AlgHom.id _ _) z).mpr hfix
  have htop : (⊤ : Subalgebra (RatFunc F) _) ≤ S := by
    rw [← Polynomial.SplittingField.adjoin_rootSet (carlitzPolyMap F (RatFunc F) Q)]
    exact Algebra.adjoin_le hroot
  ext x; exact (AlgHom.mem_equalizer σ.toAlgHom (AlgHom.id _ _) x).mp (htop Algebra.mem_top)

private lemma carlitzPoly_eq_C_mul_X_add_X_sq_mul (a : F[X]) :
    ∃ H : Polynomial F[X], carlitzPoly F a = C a * X + X ^ 2 * H := by
  obtain ⟨H, hH⟩ := exists_eq_X_sq_mul_of_coeff_zero_one (D := carlitzPoly F a - C a * X)
    (by rw [coeff_sub, coeff_zero_eq_eval_zero, eval_zero_carlitzPoly, coeff_C_mul, coeff_X_zero,
      mul_zero, sub_self])
    (by simp [coeff_carlitzPoly_one])
  exact ⟨H, eq_add_of_sub_eq' hH⟩

private lemma carlitzPoly_eq_X_pow_add_C_mul_X_add_sq {P : F[X]} (hPm : P.Monic)
    (hP : Irreducible P) :
    ∃ G : Polynomial F[X],
      carlitzPoly F P = X ^ (Nat.card F ^ P.natDegree) + C P * X + C P * (X ^ 2 * G) := by
  obtain ⟨G₀, _, hG₀⟩ := exists_carlitzPoly_eq_X_pow_add_C_mul (F := F) hPm hP
  set N : ℕ := Nat.card F ^ P.natDegree
  have hN_gt : 1 < N := Nat.one_lt_pow hP.natDegree_pos.ne' Finite.one_lt_card
  have hG₀_0 : G₀.coeff 0 = 0 := by
    have hc0 := congrArg (fun f : Polynomial F[X] ↦ f.coeff 0) hG₀
    rw [coeff_zero_eq_eval_zero, eval_zero_carlitzPoly, coeff_add, coeff_X_pow,
      ite_eq_right (by omega : 0 ≠ N), zero_add, coeff_C_mul] at hc0
    exact (mul_eq_zero.mp hc0.symm).resolve_left hP.ne_zero
  have hG₀_1 : G₀.coeff 1 = 1 := by
    have hc1 := congrArg (fun f : Polynomial F[X] ↦ f.coeff 1) hG₀
    rw [coeff_carlitzPoly_one, coeff_add, coeff_X_pow, ite_eq_right hN_gt.ne, zero_add,
      coeff_C_mul] at hc1
    exact mul_left_cancel₀ hP.ne_zero (hc1.symm.trans (mul_one P).symm)
  obtain ⟨G, hG⟩ := exists_eq_X_sq_mul_of_coeff_zero_one (D := G₀ - X)
    (by simp [hG₀_0]) (by simp [hG₀_1])
  exact ⟨G, by rw [hG₀, eq_add_of_sub_eq' hG, mul_add, ← add_assoc]⟩

private lemma mem_integers_of_carlitzHom_eq_zero {E : Type*} [Field E] [Algebra F E]
    [Algebra (RatFunc F) E] [Algebra F[X] E] [IsScalarTower F F[X] E]
    [IsScalarTower F (RatFunc F) E] [IsScalarTower F[X] (RatFunc F) E]
    [Algebra.IsIntegral (RatFunc F) E]
    {R : F[X]} (hR : Irreducible R) {𝔓 : TauCeti.Place F E}
    (h𝔓 : 𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR)
    {a : F[X]} (ha : a.Monic) {z : E} (hz : carlitzHom F E a z = 0) :
    z ∈ 𝔓.integers :=
  𝔓.mem_integers_of_isIntegral (algebraMap_poly_mem_integers_of_adic hR h𝔓)
    ⟨carlitzPoly F a, monic_carlitzPoly_iff.mpr ha, by rw [← aeval_def, aeval_carlitzPoly, hz]⟩

private lemma ord_eq_zero_of_carlitzHom_eq_zero_of_not_dvd {E : Type*} [Field E] [Algebra F E]
    [Algebra (RatFunc F) E] [Algebra F[X] E] [IsScalarTower F F[X] E]
    [IsScalarTower F (RatFunc F) E] [IsScalarTower F[X] (RatFunc F) E]
    [Algebra.IsIntegral (RatFunc F) E]
    {R : F[X]} (hR : Irreducible R) {𝔓 : TauCeti.Place F E}
    (h𝔓 : 𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR)
    {a : F[X]} (ha : a.Monic) (hna : ¬ (R ∣ a)) {z : E} (hz0 : z ≠ 0)
    (hz : carlitzHom F E a z = 0) :
    𝔓.ord z = 0 := by
  have hz_int : z ∈ 𝔓.integers := mem_integers_of_carlitzHom_eq_zero hR h𝔓 ha hz
  obtain ⟨H, hH⟩ := carlitzPoly_eq_C_mul_X_add_X_sq_mul (F := F) a
  have hev : algebraMap F[X] E a * z + z ^ 2 * aeval z H = 0 := by
    have h1 := congrArg (aeval z) hH
    rw [aeval_carlitzPoly, hz, map_add, map_mul, aeval_C, aeval_X, map_mul, map_pow,
      aeval_X] at h1
    exact h1.symm
  have hrel : algebraMap F[X] E a = -(z * aeval z H) := by
    have hfac : z * (algebraMap F[X] E a + z * aeval z H) = 0 := by linear_combination hev
    have := (mul_eq_zero.mp hfac).resolve_left hz0
    linear_combination this
  have hinj : Function.Injective (algebraMap F[X] E) := by
    rw [IsScalarTower.algebraMap_eq F[X] (RatFunc F) E]
    exact (algebraMap (RatFunc F) E).injective.comp algebraMap_poly_ratFunc_injective
  have haE_ne : algebraMap F[X] E a ≠ 0 :=
    fun h0 ↦ ha.ne_zero (hinj (h0.trans (map_zero _).symm))
  have hw_ne : aeval z H ≠ 0 := fun h0 ↦ haE_ne (by rw [hrel, h0, mul_zero, neg_zero])
  have hw_int : aeval z H ∈ 𝔓.integers := aeval_mem_integers_of_adic hR h𝔓 hz_int H
  have ha_ord : 𝔓.ord (algebraMap F[X] E a) = 0 := by
    rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) E,
      TauCeti.Place.ord_algebraMap_eq_of_restrict_eq hR h𝔓,
      multiplicity_eq_zero_of_not_dvd hna, Nat.cast_zero, mul_zero]
  rw [hrel, 𝔓.ord_neg, 𝔓.ord_mul hz0 hw_ne] at ha_ord
  have := 𝔓.mem_integers_iff_ord_nonneg.mp hz_int
  have := 𝔓.mem_integers_iff_ord_nonneg.mp hw_int
  omega

private lemma eq_of_residue_eq_of_carlitzHom_eq_zero {E : Type*} [Field E] [Algebra F E]
    [Algebra (RatFunc F) E] [Algebra F[X] E] [IsScalarTower F F[X] E]
    [IsScalarTower F (RatFunc F) E] [IsScalarTower F[X] (RatFunc F) E]
    [Algebra.IsIntegral (RatFunc F) E]
    {R : F[X]} (hR : Irreducible R) {𝔓 : TauCeti.Place F E}
    (h𝔓 : 𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR)
    {a : F[X]} (ha : a.Monic) (hna : ¬ (R ∣ a)) {z₁ z₂ : E}
    (hz₁ : carlitzHom F E a z₁ = 0) (hz₂ : carlitzHom F E a z₂ = 0)
    (hres : IsLocalRing.residue 𝔓.integers ⟨z₁, mem_integers_of_carlitzHom_eq_zero hR h𝔓 ha hz₁⟩ =
      IsLocalRing.residue 𝔓.integers ⟨z₂, mem_integers_of_carlitzHom_eq_zero hR h𝔓 ha hz₂⟩) :
    z₁ = z₂ := by
  by_contra hne
  have hsub_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_z : carlitzHom F E a (z₁ - z₂) = 0 := by rw [map_sub, hz₁, hz₂, sub_self]
  have hord0 := ord_eq_zero_of_carlitzHom_eq_zero_of_not_dvd hR h𝔓 ha hna hsub_ne hsub_z
  have hres0 : IsLocalRing.residue 𝔓.integers
      ⟨z₁ - z₂, mem_integers_of_carlitzHom_eq_zero hR h𝔓 ha hsub_z⟩ = 0 := by
    change IsLocalRing.residue 𝔓.integers
      (⟨z₁, mem_integers_of_carlitzHom_eq_zero hR h𝔓 ha hz₁⟩ -
        ⟨z₂, mem_integers_of_carlitzHom_eq_zero hR h𝔓 ha hz₂⟩) = 0
    rw [map_sub, hres, sub_self]
  have hord_pos : 0 < 𝔓.ord (z₁ - z₂) := (𝔓.residue_eq_zero_iff_ord_pos hsub_ne).mp hres0
  omega

private lemma totient_primePow_dvd_ramificationIdx {Q P : F[X]} (hQ : Q.Monic) (hPm : P.Monic)
    (hP : Irreducible P) {e : ℕ} (he : 1 ≤ e) (hPe : P ^ e ∣ Q)
    {𝔓 : TauCeti.Place F (carlitzPolyMap F (RatFunc F) Q).SplittingField}
    (h𝔓 : 𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hP) :
    ((Nat.card F ^ P.natDegree - 1) * Nat.card F ^ (P.natDegree * (e - 1))) ∣
      TauCeti.Place.ramificationIdx (RatFunc F) 𝔓 := by
  let E := (carlitzPolyMap F (RatFunc F) Q).SplittingField
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hinj := algebraMap_poly_splittingField_injective (F := F) Q
  have hsplits := splits_carlitzPolyMap_splittingField (F := F) Q
  set q : ℕ := Nat.card F
  set m : ℕ := P.natDegree
  have hqm_gt : 1 < q ^ m := Nat.one_lt_pow hP.natDegree_pos.ne' Finite.one_lt_card
  set e𝔓 : ℕ := TauCeti.Place.ramificationIdx (RatFunc F) 𝔓
  have he𝔓_pos : 0 < e𝔓 := TauCeti.Place.ramificationIdx_pos (RatFunc F) 𝔓
  have hordP : 𝔓.ord (algebraMap F[X] E P) = (e𝔓 : ℤ) := by
    rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) E,
      TauCeti.Place.ord_algebraMap_eq_of_restrict_eq hP h𝔓,
      multiplicity_self (FiniteMultiplicity.of_not_isUnit hP.not_isUnit hP.ne_zero),
      Nat.cast_one, mul_one]
  have hPE_ne : algebraMap F[X] E P ≠ 0 :=
    fun h0 ↦ hP.ne_zero (hinj (h0.trans (map_zero _).symm))
  obtain ⟨G, hCP⟩ := carlitzPoly_eq_X_pow_add_C_mul_X_add_sq (F := F) hPm hP
  have hevalP : ∀ z : E,
      carlitzHom F E P z = z ^ (q ^ m) + algebraMap F[X] E P * z * (1 + z * aeval z G) := fun z ↦ by
    have h1 := congrArg (aeval z) hCP
    rw [aeval_carlitzPoly, map_add, map_add, map_pow, aeval_X, map_mul, aeval_C, aeval_X,
      map_mul, aeval_C, map_mul, map_pow, aeval_X] at h1
    rw [h1]; ring
  have hu_ord : ∀ {z : E}, z ≠ 0 → z ∈ 𝔓.integers → 0 < 𝔓.ord z →
      1 + z * aeval z G ≠ 0 ∧ 𝔓.ord (1 + z * aeval z G) = 0 := by
    intro z hz0 hz_int hz_pos
    by_cases hw0 : z * aeval z G = 0
    · rw [hw0, add_zero]; exact ⟨one_ne_zero, 𝔓.ord_one⟩
    · have hw_pos : 0 < 𝔓.ord (z * aeval z G) := by
        rw [𝔓.ord_mul hz0 (right_ne_zero_of_mul hw0)]
        have := 𝔓.mem_integers_iff_ord_nonneg.mp (aeval_mem_integers_of_adic hP h𝔓 hz_int G)
        omega
      have h1_ne : (1 : E) + z * aeval z G ≠ 0 := fun h0 ↦ by
        have heq := eq_neg_of_add_eq_zero_right h0
        rw [heq, 𝔓.ord_neg, 𝔓.ord_one] at hw_pos; omega
      refine ⟨h1_ne, ?_⟩
      rw [𝔓.ord_add_eq_min_of_ord_ne one_ne_zero hw0 (by rw [𝔓.ord_one]; omega), 𝔓.ord_one]
      exact min_eq_left hw_pos.le
  have hord_pos_of_map : ∀ {z : E}, z ≠ 0 → z ∈ 𝔓.integers →
      (carlitzHom F E P z = 0 ∨ 0 < 𝔓.ord (carlitzHom F E P z)) → 0 < 𝔓.ord z := by
    intro z hz0 hz_int hmap
    have hz_nn : 0 ≤ 𝔓.ord z := 𝔓.mem_integers_iff_ord_nonneg.mp hz_int
    by_contra! hz_le
    have hz_ord0 : 𝔓.ord z = 0 := le_antisymm hz_le hz_nn
    have hzpow_ord0 : 𝔓.ord (z ^ (q ^ m)) = 0 := by rw [𝔓.ord_pow, hz_ord0, mul_zero]
    set t := algebraMap F[X] E P * z * (1 + z * aeval z G)
    have ht_int : 1 + z * aeval z G ∈ 𝔓.integers :=
      add_mem 𝔓.integers.one_mem (mul_mem hz_int (aeval_mem_integers_of_adic hP h𝔓 hz_int G))
    rcases eq_or_ne t 0 with ht0 | ht0
    · have hcz : carlitzHom F E P z = z ^ (q ^ m) := by
        rw [hevalP]; change z ^ (q ^ m) + t = z ^ (q ^ m); rw [ht0, add_zero]
      rcases hmap with h0 | hpos
      · exact pow_ne_zero (q ^ m) hz0 (hcz.symm.trans h0)
      · rw [hcz, hzpow_ord0] at hpos; omega
    · have ht_pos : 0 < 𝔓.ord t := by
        rw [𝔓.ord_mul (mul_ne_zero hPE_ne hz0) (right_ne_zero_of_mul ht0),
          𝔓.ord_mul hPE_ne hz0, hordP, hz_ord0]
        have := 𝔓.mem_integers_iff_ord_nonneg.mp ht_int; omega
      have hcz_ord0 : 𝔓.ord (carlitzHom F E P z) = 0 := by
        rw [hevalP, 𝔓.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hz0) ht0
          (by rw [hzpow_ord0]; omega), hzpow_ord0]
        exact min_eq_left ht_pos.le
      rcases hmap with h0 | hpos
      · have heq : z ^ (q ^ m) = -t := eq_neg_of_add_eq_zero_left ((hevalP z).symm.trans h0)
        rw [heq, 𝔓.ord_neg] at hzpow_ord0; linarith
      · omega
  let lam := Carlitz.torsionGenerator hinj hQ.ne_zero hsplits
  have hlam_ann := Carlitz.torsionGenerator_spec hinj hQ.ne_zero hsplits
  let y : ℕ → E := fun k ↦ carlitzHom F E (Q /ₘ P ^ k) lam.1.ofCarlitz
  have hy_props : ∀ k : ℕ, 1 ≤ k → k ≤ e →
      y k ≠ 0 ∧ y k ∈ 𝔓.integers ∧
        ((q ^ m - 1 : ℕ) : ℤ) * ((q ^ (m * (k - 1)) : ℕ) : ℤ) * 𝔓.ord (y k) = (e𝔓 : ℤ) := by
    intro k hk1 hke
    induction k with
    | zero => omega
    | succ r ih =>
      have hPk_dvd : P ^ (r + 1) ∣ Q := (pow_dvd_pow P hke).trans hPe
      have hPk_m : (P ^ (r + 1)).Monic := hPm.pow (r + 1)
      have hmul_eq : P ^ (r + 1) * (Q /ₘ P ^ (r + 1)) = Q := mul_divByMonic_of_dvd hPk_m hPk_dvd
      have hy_ne : y (r + 1) ≠ 0 := fun h0 ↦ by
        have hmem : Q /ₘ P ^ (r + 1) ∈ Ideal.torsionOf F[X] (Carlitz F E) lam.1 := by
          rw [Ideal.mem_torsionOf_iff, ← Carlitz.ofCarlitz_eq_zero, Carlitz.ofCarlitz_smul]
          exact h0
        rw [hlam_ann, Ideal.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hq_ne : Q /ₘ P ^ (r + 1) ≠ 0 := fun hq0 ↦ hQ.ne_zero (by rw [← hmul_eq, hq0, mul_zero])
        have h1 : (Q /ₘ P ^ (r + 1)) * 1 = (Q /ₘ P ^ (r + 1)) * (P ^ (r + 1) * c) := by
          rw [mul_one, ← mul_assoc, mul_comm _ (P ^ (r + 1)), hmul_eq, hc]
        have hunit : IsUnit (P ^ (r + 1)) := isUnit_of_dvd_one ⟨c, mul_left_cancel₀ hq_ne h1⟩
        rw [pow_succ'] at hunit; exact hP.not_isUnit (isUnit_of_mul_isUnit_left hunit)
      have hy_tors : carlitzHom F E (P ^ (r + 1)) (y (r + 1)) = 0 := by
        dsimp only [y]; rw [← carlitzHom_mul_apply, hmul_eq]
        exact Carlitz.mem_torsion_iff.mp lam.2
      have hy_int : y (r + 1) ∈ 𝔓.integers :=
        mem_integers_of_carlitzHom_eq_zero hP h𝔓 hPk_m hy_tors
      rcases eq_or_ne r 0 with rfl | hr0
      · simp only [zero_add, pow_one] at hy_tors ⊢
        obtain ⟨hu_ne, hu0⟩ := hu_ord hy_ne hy_int (hord_pos_of_map hy_ne hy_int (Or.inl hy_tors))
        have hord_eq := congrArg 𝔓.ord
          (eq_neg_of_add_eq_zero_left ((hevalP (y 1)).symm.trans hy_tors))
        rw [𝔓.ord_pow, 𝔓.ord_neg, 𝔓.ord_mul (mul_ne_zero hPE_ne hy_ne) hu_ne,
          𝔓.ord_mul hPE_ne hy_ne, hordP, hu0, add_zero] at hord_eq
        refine ⟨hy_ne, hy_int, ?_⟩
        simp only [Nat.sub_self, mul_zero, pow_zero, Nat.cast_one, mul_one,
          Int.natCast_sub hqm_gt.le]; linarith
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hre : r ≤ e := Nat.le_of_succ_le hke
        obtain ⟨hyr_ne, _, hyr_eq⟩ := ih hr1 hre
        have hdiv_step : P * (Q /ₘ P ^ (r + 1)) = Q /ₘ P ^ r :=
          mul_left_cancel₀ (pow_ne_zero r hP.ne_zero) <| by
            rw [← mul_assoc, ← pow_succ, hmul_eq,
              mul_divByMonic_of_dvd (hPm.pow r) ((pow_dvd_pow P hre).trans hPe)]
        have hstep_map : carlitzHom F E P (y (r + 1)) = y r := by
          dsimp only [y]; rw [← carlitzHom_mul_apply, hdiv_step]
        have h1_fac : (1 : ℤ) ≤ ((q ^ m - 1 : ℕ) : ℤ) * ((q ^ (m * (r - 1)) : ℕ) : ℤ) := by
          have ha : (1 : ℤ) ≤ ((q ^ m - 1 : ℕ) : ℤ) :=
            Nat.cast_le.mpr (Nat.sub_pos_of_lt hqm_gt)
          have hb : (1 : ℤ) ≤ ((q ^ (m * (r - 1)) : ℕ) : ℤ) :=
            Nat.cast_le.mpr (Nat.one_le_pow _ _ Finite.card_pos)
          exact one_le_mul_of_one_le_of_one_le ha hb
        have hvr_pos : 0 < 𝔓.ord (y r) := by nlinarith
        have hvr_le : 𝔓.ord (y r) ≤ (e𝔓 : ℤ) := by nlinarith
        obtain ⟨hu_ne, hu0⟩ := hu_ord hy_ne hy_int
          (hord_pos_of_map hy_ne hy_int (Or.inr (hstep_map ▸ hvr_pos)))
        set t := -(algebraMap F[X] E P * y (r + 1) * (1 + y (r + 1) * aeval (y (r + 1)) G))
        have ht_ne : t ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hPE_ne hy_ne) hu_ne)
        have ht_ord : 𝔓.ord t = (e𝔓 : ℤ) + 𝔓.ord (y (r + 1)) := by
          rw [𝔓.ord_neg, 𝔓.ord_mul (mul_ne_zero hPE_ne hy_ne) hu_ne,
            𝔓.ord_mul hPE_ne hy_ne, hordP, hu0, add_zero]
        have heq_pow : (y (r + 1)) ^ (q ^ m) = y r + t := by
          have h1 := (hevalP (y (r + 1))).symm.trans hstep_map
          dsimp only [t]; linear_combination h1
        have hvk_pos : 0 < 𝔓.ord (y (r + 1)) :=
          hord_pos_of_map hy_ne hy_int (Or.inr (hstep_map ▸ hvr_pos))
        have hord_pow := congrArg 𝔓.ord heq_pow
        rw [𝔓.ord_pow, 𝔓.ord_add_eq_min_of_ord_ne hyr_ne ht_ne (by rw [ht_ord]; omega),
          min_eq_left (by rw [ht_ord]; omega)] at hord_pow
        refine ⟨hy_ne, hy_int, ?_⟩
        have hexp : m * r = m * (r - 1) + m := by
          conv_lhs => rw [← Nat.sub_add_cancel hr1, mul_add, mul_one]
        simp only [Nat.add_sub_cancel, hexp, pow_add, Nat.cast_mul]
        calc ((q ^ m - 1 : ℕ) : ℤ) * (((q ^ (m * (r - 1)) : ℕ) : ℤ) * ((q ^ m : ℕ) : ℤ)) *
              𝔓.ord (y (r + 1))
            = ((q ^ m - 1 : ℕ) : ℤ) * ((q ^ (m * (r - 1)) : ℕ) : ℤ) *
                (((q ^ m : ℕ) : ℤ) * 𝔓.ord (y (r + 1))) := by ring
          _ = (e𝔓 : ℤ) := by rw [hord_pow, hyr_eq]
  obtain ⟨_, hy_int, hye_eq⟩ := hy_props e he le_rfl
  have hve_nn : 0 ≤ 𝔓.ord (y e) := 𝔓.mem_integers_iff_ord_nonneg.mp hy_int
  refine ⟨(𝔓.ord (y e)).toNat, ?_⟩
  have hcast : (((q ^ m - 1) * q ^ (m * (e - 1)) * (𝔓.ord (y e)).toNat : ℕ) : ℤ) = (e𝔓 : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hve_nn, hye_eq]
  exact_mod_cast hcast.symm

private lemma natCard_units_quotient_primePow {P : F[X]} (hPm : P.Monic) (hP : Irreducible P)
    {e : ℕ} (he : 1 ≤ e) :
    Nat.card (F[X] ⧸ Ideal.span {P ^ e})ˣ =
      (Nat.card F ^ P.natDegree - 1) * Nat.card F ^ (P.natDegree * (e - 1)) := by
  classical
  let _ := Fintype.ofFinite F
  set q := Nat.card F
  set m := P.natDegree
  have hq : 1 < q := Finite.one_lt_card
  let Re := F[X] ⧸ Ideal.span {P ^ e}
  let R1 := F[X] ⧸ Ideal.span {P}
  have hPe_m : (P ^ e).Monic := hPm.pow e
  let _ : Fintype Re := Fintype.ofEquiv _
    (Equiv.ofBijective _ (bijective_mk_polyOfFin hPe_m hPe_m.ne_zero))
  let _ : Fintype R1 := Fintype.ofEquiv _
    (Equiv.ofBijective _ (bijective_mk_polyOfFin hPm hP.ne_zero))
  have hcard_Re : Fintype.card Re = q ^ (e * m) := by
    rw [Fintype.card_congr (Equiv.ofBijective _ (bijective_mk_polyOfFin hPe_m hPe_m.ne_zero)).symm,
      Fintype.card_fun, Fintype.card_fin, natDegree_pow, ← Nat.card_eq_fintype_card]
  have hcard_R1 : Fintype.card R1 = q ^ m := by
    rw [Fintype.card_congr (Equiv.ofBijective _ (bijective_mk_polyOfFin hPm hP.ne_zero)).symm,
      Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  have _ : Nontrivial R1 := Fintype.one_lt_card_iff_nontrivial.mp
    (hcard_R1 ▸ Nat.one_lt_pow hP.natDegree_pos.ne' hq)
  let π : Re →+* R1 :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self P (by omega)))
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ f, rfl⟩
  have hunit_iff : ∀ x : Re, IsUnit x ↔ π x ≠ 0 := fun x ↦ by
    refine ⟨fun hu h0 ↦ (hu.map π).ne_zero h0, fun hne ↦ ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hndvd : ¬ (P ∣ f) := fun hdvd ↦ hne <| by
      change Ideal.Quotient.mk (Ideal.span {P}) f = 0
      rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨u, v, huv⟩ := (hP.coprime_iff_not_dvd.mpr hndvd).pow_left
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {P ^ e}) v, ?_⟩
    calc Ideal.Quotient.mk (Ideal.span {P ^ e}) f * Ideal.Quotient.mk (Ideal.span {P ^ e}) v
        = Ideal.Quotient.mk (Ideal.span {P ^ e}) (u * P ^ e + v * f) := by
          rw [map_add, map_mul, map_mul,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (P ^ e)),
            mul_zero, zero_add, mul_comm]
      _ = 1 := by rw [huv, map_one]
  let eKerQuot : (Re ⧸ (RingHom.ker π).toAddSubgroup) ≃ R1 :=
    (RingHom.quotientKerEquivOfSurjective hπ_surj).toEquiv
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (RingHom.ker π).toAddSubgroup
  rw [Nat.card_congr eKerQuot, Nat.card_eq_fintype_card (α := Re),
    Nat.card_eq_fintype_card (α := R1)] at hlag
  have hexp : e * m = m + m * (e - 1) := by
    calc e * m = (1 + (e - 1)) * m := by congr 1; omega
      _ = m + m * (e - 1) := by ring
  have hcard_ker : Nat.card (RingHom.ker π).toAddSubgroup = q ^ (m * (e - 1)) := by
    rw [hcard_Re, hexp, pow_add, hcard_R1] at hlag
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) m) hlag.symm
  have hpart := Fintype.card_congr (Equiv.sumCompl fun x : Re ↦ IsUnit x)
  rw [Fintype.card_sum] at hpart
  have hcompl_card : Fintype.card {x : Re // ¬ IsUnit x} =
      Nat.card (RingHom.ker π).toAddSubgroup := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1, Classical.not_not.mp (mt (hunit_iff x.1).mpr x.2)⟩
        invFun := fun y ↦ ⟨y.1, fun hu ↦ (hunit_iff y.1).mp hu y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hunits_card : Nat.card Reˣ = Fintype.card {x : Re // IsUnit x} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun u ↦ ⟨u, u.isUnit⟩
        invFun := fun x ↦ x.2.unit
        left_inv := fun _ ↦ Units.ext rfl
        right_inv := fun x ↦ Subtype.ext x.2.unit_spec }
  rw [hunits_card]
  have hsum : Fintype.card {x : Re // IsUnit x} + q ^ (m * (e - 1)) =
      q ^ m * q ^ (m * (e - 1)) := by
    rw [hcompl_card, hcard_ker, hcard_Re, hexp, pow_add] at hpart; omega
  calc Fintype.card {x : Re // IsUnit x}
      = q ^ m * q ^ (m * (e - 1)) - 1 * q ^ (m * (e - 1)) := by omega
    _ = (q ^ m - 1) * q ^ (m * (e - 1)) := (Nat.sub_mul (q ^ m) 1 _).symm

private noncomputable def monicPrimeFactors {G : Type*} [Field G] [Fintype G] (Q : G[X]) :
    Finset G[X] :=
  let _ := Classical.decEq G
  let _ := Classical.propDecidable
  (ExponentialSum.monicIrredsLe G Q.natDegree).filter (· ∣ Q)

private lemma mem_monicPrimeFactors {G : Type*} [Field G] [Fintype G] {Q P : G[X]}
    (hQ0 : Q ≠ 0) :
    P ∈ monicPrimeFactors Q ↔ P.Monic ∧ Irreducible P ∧ P ∣ Q := by
  classical
  simp only [monicPrimeFactors, Finset.mem_filter, ExponentialSum.mem_monicIrredsLe]
  exact ⟨fun ⟨⟨hm, hi, _⟩, hdvd⟩ ↦ ⟨hm, hi, hdvd⟩,
    fun ⟨hm, hi, hdvd⟩ ↦ ⟨⟨hm, hi, natDegree_le_of_dvd hdvd hQ0⟩, hdvd⟩⟩

private lemma prod_monicPrimeFactors_pow_multiplicity {G : Type*} [Field G] [Fintype G]
    {Q : G[X]} (hQ : Q.Monic) :
    ∏ P ∈ monicPrimeFactors Q, P ^ multiplicity P Q = Q := by
  classical
  set S := monicPrimeFactors Q
  have hcop : ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ →
      IsCoprime (P₁ ^ multiplicity P₁ Q) (P₂ ^ multiplicity P₂ Q) := fun P₁ h₁ P₂ h₂ hne ↦ by
    obtain ⟨hm₁, hi₁, -⟩ := (mem_monicPrimeFactors hQ.ne_zero).mp h₁
    obtain ⟨hm₂, hi₂, -⟩ := (mem_monicPrimeFactors hQ.ne_zero).mp h₂
    exact (hi₁.coprime_iff_not_dvd.mpr fun hdvd ↦
      hne (eq_of_monic_of_associated hm₁ hm₂ (hi₁.associated_of_dvd hi₂ hdvd))).pow
  have hM_dvd : (∏ P ∈ S, P ^ multiplicity P Q) ∣ Q :=
    Finset.prod_dvd_of_coprime hcop fun P _ ↦ pow_multiplicity_dvd P Q
  set M := ∏ P ∈ S, P ^ multiplicity P Q
  have hMm : M.Monic := monic_prod_of_monic S _ fun P hP ↦
    ((mem_monicPrimeFactors hQ.ne_zero).mp hP).1.pow _
  have hmul := mul_divByMonic_of_dvd hMm hM_dvd
  set R := Q /ₘ M
  have hRm : R.Monic := by
    have hlc := congrArg leadingCoeff hmul
    rwa [leadingCoeff_mul, hMm.leadingCoeff, one_mul, hQ.leadingCoeff] at hlc
  have hRu : IsUnit R := by
    by_contra hnu
    obtain ⟨q₀, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hRm.ne_zero
    have hlc : q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqi.ne_zero
    have hu : IsUnit (C q₀.leadingCoeff⁻¹ : G[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
    set P₀ := C q₀.leadingCoeff⁻¹ * q₀
    have hP₀m : P₀.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
    have hP₀i : Irreducible P₀ := (associated_unit_mul_left q₀ _ hu).symm.irreducible hqi
    have hP₀R : P₀ ∣ R := (associated_unit_mul_left q₀ _ hu).dvd_iff_dvd_left.mpr hqd
    have hP₀Q : P₀ ∣ Q := hP₀R.trans ⟨M, by rw [mul_comm, hmul]⟩
    have hP₀S : P₀ ∈ S := (mem_monicPrimeFactors hQ.ne_zero).mpr ⟨hP₀m, hP₀i, hP₀Q⟩
    have hP₀M : P₀ ^ multiplicity P₀ Q ∣ M := Finset.dvd_prod_of_mem _ hP₀S
    have hpow_succ : P₀ ^ (multiplicity P₀ Q + 1) ∣ Q := by
      have h1 : P₀ ^ (multiplicity P₀ Q + 1) ∣ M * R := by
        rw [pow_succ]; exact mul_dvd_mul hP₀M hP₀R
      rwa [hmul] at h1
    have hfin := FiniteMultiplicity.of_not_isUnit hP₀i.not_isUnit hQ.ne_zero
    have := hfin.le_multiplicity_of_pow_dvd hpow_succ
    omega
  rw [eq_one_of_monic_natDegree_zero hRm (natDegree_eq_zero_of_isUnit hRu), mul_one] at hmul
  exact hmul

private lemma carlitzCyclotomicGal_exists_factor_prod {Q : F[X]} (hQ : Q.Monic)
    (PFix : ((carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
      (carlitzPolyMap F (RatFunc F) Q).SplittingField) → Prop)
    (hFix_one : PFix 1)
    (hFix_mul : ∀ {σ τ : (carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
        (carlitzPolyMap F (RatFunc F) Q).SplittingField}, PFix σ → PFix τ → PFix (σ * τ))
    (hFix_inertia : ∀ {P : F[X]} (hP : Irreducible P), P ∣ Q →
      ∀ (𝔓 : TauCeti.Place F (carlitzPolyMap F (RatFunc F) Q).SplittingField),
        𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hP →
        ∀ g : 𝔓.integers.inertiaSubgroup (RatFunc F),
          PFix ((g : 𝔓.integers.decompositionSubgroup (RatFunc F)) :
            (carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
            (carlitzPolyMap F (RatFunc F) Q).SplittingField)) :
    ∀ u : (F[X] ⧸ Ideal.span {Q})ˣ,
      ∃ σ : (carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
        (carlitzPolyMap F (RatFunc F) Q).SplittingField,
        PFix σ ∧ carlitzCyclotomicGalHom (F := F) hQ.ne_zero σ = u := by
  classical
  let _ := Fintype.ofFinite F
  let K := RatFunc F
  let E := (carlitzPolyMap F K Q).SplittingField
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hinj_poly := algebraMap_poly_splittingField_injective (F := F) Q
  have hsep : (carlitzPolyMap F K Q).Separable :=
    separable_carlitzPolyMap algebraMap_poly_ratFunc_injective hQ.ne_zero
  have _ : IsGalois K E := IsGalois.of_separable_splitting_field hsep
  have hK_ff : TauCeti.IsFunctionField F K := TauCeti.IsFunctionField.ratFunc F
  have hE_ff : TauCeti.IsFunctionField F E := hK_ff.finite_extension
  set S := monicPrimeFactors Q
  let fIdeal : S → Ideal F[X] := fun P ↦ Ideal.span {P.1 ^ multiplicity P.1 Q}
  have hcop_poly : ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ →
      IsCoprime (P₁ ^ multiplicity P₁ Q) (P₂ ^ multiplicity P₂ Q) := fun P₁ h₁ P₂ h₂ hne ↦ by
    obtain ⟨hm₁, hi₁, -⟩ := (mem_monicPrimeFactors hQ.ne_zero).mp h₁
    obtain ⟨hm₂, hi₂, -⟩ := (mem_monicPrimeFactors hQ.ne_zero).mp h₂
    exact (hi₁.coprime_iff_not_dvd.mpr fun hdvd ↦
      hne (eq_of_monic_of_associated hm₁ hm₂ (hi₁.associated_of_dvd hi₂ hdvd))).pow
  have hcop_ideal : Pairwise (Function.onFun IsCoprime fIdeal) := by
    rintro ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ hne
    obtain ⟨u, v, huv⟩ := hcop_poly P₁ h₁ P₂ h₂ fun h ↦ hne (Subtype.ext h)
    exact Ideal.isCoprime_iff_exists.mpr ⟨u * P₁ ^ multiplicity P₁ Q,
      Ideal.mul_mem_left _ u (Ideal.mem_span_singleton_self _),
      v * P₂ ^ multiplicity P₂ Q,
      Ideal.mul_mem_left _ v (Ideal.mem_span_singleton_self _), huv⟩
  have hinf_eq : (⨅ P : S, fIdeal P) = Ideal.span {Q} := by
    refine le_antisymm (fun p hp ↦ ?_) (le_iInf_iff.mpr fun ⟨P, _⟩ ↦
      Ideal.span_singleton_le_span_singleton.mpr (pow_multiplicity_dvd P Q))
    rw [Ideal.mem_iInf] at hp
    rw [Ideal.mem_span_singleton, ← prod_monicPrimeFactors_pow_multiplicity hQ]
    exact Finset.prod_dvd_of_coprime hcop_poly fun P hP ↦ Ideal.mem_span_singleton.mp (hp ⟨P, hP⟩)
  let crtRing : (F[X] ⧸ Ideal.span {Q}) ≃+* ∀ P : S, F[X] ⧸ fIdeal P :=
    (Ideal.quotEquivOfEq hinf_eq.symm).trans
      (Ideal.quotientInfRingEquivPiQuotient fIdeal hcop_ideal)
  let crtUnits : (F[X] ⧸ Ideal.span {Q})ˣ ≃* ∀ P : S, (F[X] ⧸ fIdeal P)ˣ :=
    (Units.mapEquiv crtRing.toMulEquiv).trans MulEquiv.piUnits
  have hcrt_mk : ∀ (u : (F[X] ⧸ Ideal.span {Q})ˣ) (m : F[X]),
      (u : F[X] ⧸ Ideal.span {Q}) = Ideal.Quotient.mk (Ideal.span {Q}) m →
      ∀ P : S, ((crtUnits u P : (F[X] ⧸ fIdeal P)ˣ) : F[X] ⧸ fIdeal P) =
        Ideal.Quotient.mk (fIdeal P) m := fun u _ hm _ ↦ by
    change crtRing (u : F[X] ⧸ Ideal.span {Q}) _ = _; rw [hm]; rfl
  let Φ := crtUnits.toMonoidHom.comp (carlitzCyclotomicGalHom (F := F) hQ.ne_zero)
  have hΦ_inj : Function.Injective Φ :=
    crtUnits.injective.comp (carlitzCyclotomicGalHom_injective hQ.ne_zero)
  have hfactor_surj : ∀ P : S, ∀ uP : (F[X] ⧸ fIdeal P)ˣ,
      ∃ σ : E ≃ₐ[K] E, PFix σ ∧ Φ σ P = uP ∧ ∀ P' : S, P' ≠ P → Φ σ P' = 1 := fun P uP ↦ by
    obtain ⟨hPm, hPi, hPQ⟩ := (mem_monicPrimeFactors hQ.ne_zero).mp P.2
    set eP := multiplicity P.1 Q
    have heP : 1 ≤ eP := multiplicity_pos_of_dvd hPQ
      (FiniteMultiplicity.of_not_isUnit hPi.not_isUnit hQ.ne_zero)
    obtain ⟨𝔓, h𝔓⟩ :=
      TauCeti.Place.restrict_surjective_of_finiteDimensional (k' := F) hK_ff hE_ff
        (TauCeti.Place.adicOfIrreducible hPi)
    dsimp only at h𝔓
    have _ : FiniteDimensional F (𝔓.restrict F K).ResidueField :=
      (𝔓.restrict F K).finiteDimensional_residueField hK_ff
    have _ : Finite (𝔓.restrict F K).ResidueField := Module.finite_of_finite F
    have _ : Algebra.IsSeparable (𝔓.restrict F K).ResidueField 𝔓.ResidueField := inferInstance
    let IP := 𝔓.integers.inertiaSubgroup K
    have hcard_IP : Nat.card IP = TauCeti.Place.ramificationIdx K 𝔓 :=
      TauCeti.Place.card_inertiaSubgroup K 𝔓
    have hdvd_ram := totient_primePow_dvd_ramificationIdx hQ hPm hPi heP
      (pow_multiplicity_dvd P.1 Q) h𝔓
    have hcard_UP : Nat.card (F[X] ⧸ fIdeal P)ˣ =
        (Nat.card F ^ P.1.natDegree - 1) * Nat.card F ^ (P.1.natDegree * (eP - 1)) :=
      natCard_units_quotient_primePow hPm hPi heP
    have hoff : ∀ g : IP, ∀ P' : S, P' ≠ P →
        Φ ((g : 𝔓.integers.decompositionSubgroup K) : E ≃ₐ[K] E) P' = 1 := fun g P' hne ↦ by
      obtain ⟨hP'm, hP'i, _⟩ := (mem_monicPrimeFactors hQ.ne_zero).mp P'.2
      set eP' := multiplicity P'.1 Q
      have hP'e_m : (P'.1 ^ eP').Monic := hP'm.pow eP'
      have hndvd : ¬ (P.1 ∣ P'.1 ^ eP') := fun hd ↦
        hne (Subtype.ext (eq_of_monic_of_associated hP'm hPm
          (hPi.associated_of_dvd hP'i (hPi.prime.dvd_of_dvd_pow hd)).symm))
      set σ : E ≃ₐ[K] E := ((g : 𝔓.integers.decompositionSubgroup K) : E ≃ₐ[K] E)
      obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective
        (carlitzCyclotomicGalHom hQ.ne_zero σ : F[X] ⧸ Ideal.span {Q})
      have hdvd_m : P'.1 ^ eP' ∣ m - 1 := dvd_sub_of_apply_torsionGenerator hQ.ne_zero
        hP'e_m.ne_zero (pow_multiplicity_dvd P'.1 Q) σ m hm.symm fun hsplits' ↦ by
        let lam' := Carlitz.torsionGenerator hinj_poly hP'e_m.ne_zero hsplits'
        have hz_P' : carlitzHom F E (P'.1 ^ eP') lam'.1.ofCarlitz = 0 :=
          Carlitz.mem_torsion_iff.mp lam'.2
        have hσz_P' : carlitzHom F E (P'.1 ^ eP') (σ lam'.1.ofCarlitz) = 0 := by
          rw [← gal_carlitzHom_comm, hz_P', map_zero]
        have hz_int : lam'.1.ofCarlitz ∈ 𝔓.integers :=
          mem_integers_of_carlitzHom_eq_zero hPi h𝔓 hP'e_m hz_P'
        have hres_eq := (ValuationSubring.mem_inertiaSubgroup_iff _ g.1).mp g.2 ⟨_, hz_int⟩
        rw [carlitzHom_one_apply]
        exact eq_of_residue_eq_of_carlitzHom_eq_zero hPi h𝔓 hP'e_m hndvd hσz_P' hz_P' hres_eq
      apply Units.ext
      change ((crtUnits (carlitzCyclotomicGalHom hQ.ne_zero σ) P' : (F[X] ⧸ fIdeal P')ˣ) :
        F[X] ⧸ fIdeal P') = ((1 : (F[X] ⧸ fIdeal P')ˣ) : F[X] ⧸ fIdeal P')
      rw [hcrt_mk _ m hm.symm P', Units.val_one, ← map_one (Ideal.Quotient.mk (fIdeal P')),
        Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hdvd_m
    let projP : IP → (F[X] ⧸ fIdeal P)ˣ :=
      fun g ↦ Φ ((g : 𝔓.integers.decompositionSubgroup K) : E ≃ₐ[K] E) P
    have hproj_inj : Function.Injective projP := fun g₁ g₂ h ↦ by
      have hΦ_eq : Φ ((g₁ : 𝔓.integers.decompositionSubgroup K) : E ≃ₐ[K] E) =
          Φ ((g₂ : 𝔓.integers.decompositionSubgroup K) : E ≃ₐ[K] E) := by
        ext P' : 1
        by_cases hP' : P' = P
        · subst hP'; exact h
        · rw [hoff g₁ P' hP', hoff g₂ P' hP']
      exact Subtype.ext (Subtype.ext (hΦ_inj hΦ_eq))
    have _ : Finite IP := Subtype.finite
    have _ : Finite (F[X] ⧸ fIdeal P)ˣ := Nat.finite_of_card_ne_zero <| by
      rw [hcard_UP]
      exact (Nat.mul_pos (Nat.sub_pos_of_lt
        (Nat.one_lt_pow hPi.natDegree_pos.ne' Finite.one_lt_card))
        (pow_pos Finite.card_pos _)).ne'
    let _ := Fintype.ofFinite IP
    let _ := Fintype.ofFinite (F[X] ⧸ fIdeal P)ˣ
    have hcard_le1 : Nat.card IP ≤ Nat.card (F[X] ⧸ fIdeal P)ˣ :=
      Nat.card_le_card_of_injective projP hproj_inj
    have hcard_le2 : Nat.card (F[X] ⧸ fIdeal P)ˣ ≤ Nat.card IP := by
      rw [hcard_UP, hcard_IP]; exact Nat.le_of_dvd (TauCeti.Place.ramificationIdx_pos K 𝔓) hdvd_ram
    have hproj_bij : Function.Bijective projP :=
      (Fintype.bijective_iff_injective_and_card projP).mpr ⟨hproj_inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; omega⟩
    obtain ⟨g, hg⟩ := hproj_bij.2 uP
    exact ⟨((g : 𝔓.integers.decompositionSubgroup K) : E ≃ₐ[K] E),
      hFix_inertia hPi hPQ 𝔓 h𝔓 g, hg, hoff g⟩
  intro u
  set v := crtUnits u
  have hex_on : ∀ T : Finset S, ∃ σ : E ≃ₐ[K] E, PFix σ ∧ ∀ P₀ ∈ T, Φ σ P₀ = v P₀ := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, hFix_one, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert P₁ T hP₁ ih =>
      obtain ⟨σT, hσT_p, hσT⟩ := ih
      obtain ⟨σ₁, hσ₁_p, hσ₁_diag, hσ₁_off⟩ := hfactor_surj P₁ (v P₁ * (Φ σT P₁)⁻¹)
      refine ⟨σ₁ * σT, hFix_mul hσ₁_p hσT_p, fun P₀ hP₀ ↦ ?_⟩
      rw [map_mul, Pi.mul_apply]
      rcases Finset.mem_insert.mp hP₀ with rfl | hmem
      · rw [hσ₁_diag, inv_mul_cancel_right]
      · rw [hσ₁_off P₀ (fun h ↦ hP₁ (h ▸ hmem)), one_mul, hσT P₀ hmem]
  obtain ⟨σ, hσ_p, hσ⟩ := hex_on Finset.univ
  have hΦ_eq : Φ σ = v := by ext P₀ : 1; exact hσ P₀ (Finset.mem_univ P₀)
  exact ⟨σ, hσ_p, crtUnits.injective hΦ_eq⟩

/-- **Carlitz--Artin cyclotomic Galois theorem**: for every monic polynomial $Q \in F[X]$,
`PaperLib.Polynomial.carlitzCyclotomicGalHom` is bijective. -/
theorem carlitzCyclotomicGalHom_bijective {Q : F[X]} (hQ : Q.Monic) :
    Function.Bijective (carlitzCyclotomicGalHom (F := F) hQ.ne_zero) :=
  ⟨carlitzCyclotomicGalHom_injective hQ.ne_zero, fun u ↦ by
    obtain ⟨σ, -, hσ⟩ := carlitzCyclotomicGal_exists_factor_prod hQ (fun _ ↦ True) trivial
      (fun _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) u
    exact ⟨σ, hσ⟩⟩

/-- **Carlitz--Artin cyclotomic Galois isomorphism**: for every monic polynomial $Q \in F[X]$,
$\mathrm{Gal}(\mathrm{SplittingField}(C_Q^{F(X)}) / F(X)) \simeq^* (F[X] / (Q))^\times$. -/
@[expose] noncomputable def carlitzCyclotomicGalEquiv {Q : F[X]} (hQ : Q.Monic) :
    ((carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
      (carlitzPolyMap F (RatFunc F) Q).SplittingField) ≃* (F[X] ⧸ Ideal.span {Q})ˣ :=
  MulEquiv.ofBijective (carlitzCyclotomicGalHom hQ.ne_zero) (carlitzCyclotomicGalHom_bijective hQ)

/-- Forward evaluation of `PaperLib.Polynomial.carlitzCyclotomicGalEquiv`. -/
@[simp] theorem carlitzCyclotomicGalEquiv_apply {Q : F[X]} (hQ : Q.Monic)
    (σ : (carlitzPolyMap F (RatFunc F) Q).SplittingField ≃ₐ[RatFunc F]
      (carlitzPolyMap F (RatFunc F) Q).SplittingField) :
    carlitzCyclotomicGalEquiv hQ σ = carlitzCyclotomicGalHom hQ.ne_zero σ := rfl

/-- **Exactness of the constant field $F$ in the Carlitz cyclotomic splitting field**: for every
monic polynomial $Q \in F[X]$, $F$ is algebraically closed in
$\mathrm{SplittingField}(C_Q^{F(X)})$. -/
theorem isIntegrallyClosedIn_carlitzSplittingField {Q : F[X]} (hQ : Q.Monic) :
    IsIntegrallyClosedIn F (carlitzPolyMap F (RatFunc F) Q).SplittingField := by
  let K := RatFunc F
  let E := (carlitzPolyMap F K Q).SplittingField
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hsep : (carlitzPolyMap F K Q).Separable :=
    separable_carlitzPolyMap algebraMap_poly_ratFunc_injective hQ.ne_zero
  have _ : IsGalois K E := IsGalois.of_separable_splitting_field hsep
  rw [TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic]
  intro c hc
  have hfix : ∀ σ : E ≃ₐ[K] E, σ c = c := fun σ ↦ by
    obtain ⟨τ, hτ_c, hτ_eq⟩ := carlitzCyclotomicGal_exists_factor_prod hQ (fun τ ↦ τ c = c) rfl
      (fun h₁ h₂ ↦ by rw [AlgEquiv.mul_apply, h₂, h₁])
      (fun {P} _ _ 𝔓 _ g ↦ by
        set σ₀ : E ≃ₐ[K] E := ((g : 𝔓.integers.decompositionSubgroup K) : E ≃ₐ[K] E)
        have hc_int : c ∈ 𝔓.integers :=
          𝔓.mem_integers_of_mem_algebraicClosure (mem_algebraicClosure_iff.mpr hc)
        have hσc_alg : IsAlgebraic F (σ₀ c) :=
          (isAlgebraic_algHom_iff (σ₀.restrictScalars F).toAlgHom
            (σ₀.restrictScalars F).injective).mpr hc
        have hσc_int : σ₀ c ∈ 𝔓.integers :=
          𝔓.mem_integers_of_mem_algebraicClosure (mem_algebraicClosure_iff.mpr hσc_alg)
        have hres := (ValuationSubring.mem_inertiaSubgroup_iff _ g.1).mp g.2 ⟨c, hc_int⟩
        have hsub_alg : IsAlgebraic F (σ₀ c - c) := mem_algebraicClosure_iff.mp <|
          (algebraicClosure F E).sub_mem (mem_algebraicClosure_iff.mpr hσc_alg)
            (mem_algebraicClosure_iff.mpr hc)
        by_contra hne
        have hval1 := 𝔓.valuation_eq_one_of_isAlgebraic hsub_alg (sub_ne_zero.mpr hne)
        have hval_lt : 𝔓.valuation (σ₀ c - c) < 1 := by
          rw [← 𝔓.residue_eq_zero_iff_valuation_lt_one
            (f := (⟨σ₀ c - c, sub_mem hσc_int hc_int⟩ : 𝔓.integers))]
          change IsLocalRing.residue 𝔓.integers (⟨σ₀ c, hσc_int⟩ - ⟨c, hc_int⟩) = 0
          rw [map_sub, show (⟨σ₀ c, hσc_int⟩ : 𝔓.integers) = g.1 • ⟨c, hc_int⟩ from rfl, hres,
            sub_self]
        exact lt_irrefl 1 (hval1 ▸ hval_lt)) (carlitzCyclotomicGalHom hQ.ne_zero σ)
    rw [← carlitzCyclotomicGalHom_injective hQ.ne_zero hτ_eq, hτ_c]
  obtain ⟨cK, hcK⟩ := (IsGalois.mem_range_algebraMap_iff_fixed c).mpr hfix
  have hcK_alg : IsAlgebraic F cK := by
    rw [← hcK] at hc; exact (isAlgebraic_algebraMap_iff (algebraMap K E).injective).mp hc
  obtain ⟨cF, hcF⟩ :=
    (TauCeti.isIntegrallyClosedIn_ratFunc).algebraMap_eq_of_integral hcK_alg.isIntegral
  exact ⟨cF, by rw [← hcK, ← hcF, ← IsScalarTower.algebraMap_apply F K E]⟩

private lemma orderOf_frobeniusAlgEquiv {κ₀ κ₁ : Type*} [Field κ₀] [Finite κ₀] [Field κ₁]
    [Algebra κ₀ κ₁] [FiniteDimensional κ₀ κ₁] :
    let _ := Fintype.ofFinite κ₀
    have : Finite κ₁ := Module.finite_of_finite κ₀
    orderOf (AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom κ₀ κ₁)
      (Finite.injective_iff_bijective.mp (FiniteField.frobeniusAlgHom κ₀ κ₁).injective)) =
      Module.finrank κ₀ κ₁ := by
  let _ := Fintype.ofFinite κ₀
  have _ : Finite κ₁ := Module.finite_of_finite κ₀
  let _ := Fintype.ofFinite κ₁
  set q₀ := Nat.card κ₀
  have hq₀ : 1 < q₀ := Finite.one_lt_card
  set f := Module.finrank κ₀ κ₁
  have hf_pos : 0 < f := Module.finrank_pos
  let φ : κ₁ ≃ₐ[κ₀] κ₁ := AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom κ₀ κ₁)
    (Finite.injective_iff_bijective.mp (FiniteField.frobeniusAlgHom κ₀ κ₁).injective)
  have hφ_pow : ∀ (n : ℕ) (y : κ₁), (φ ^ n) y = y ^ (q₀ ^ n) := fun n y ↦ by
    induction n generalizing y with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, AlgEquiv.ofBijective_apply,
        FiniteField.coe_frobeniusAlgHom, ← Nat.card_eq_fintype_card]
      dsimp only
      rw [← pow_mul, pow_succ]
  have hcard_κ₁ : Fintype.card κ₁ = q₀ ^ f := by
    rw [Module.card_eq_pow_finrank (K := κ₀) (V := κ₁), ← Nat.card_eq_fintype_card]
  have hdvd : orderOf φ ∣ f := orderOf_dvd_of_pow_eq_one <| by
    ext y; rw [hφ_pow, ← hcard_κ₁, FiniteField.pow_card, AlgEquiv.one_apply]
  set r := orderOf φ
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hf_pos.ne' (zero_dvd_iff.mp (hr0 ▸ hdvd))
  have hle := card_le_of_forall_pow_eq_self (Nat.one_lt_pow hr_pos.ne' hq₀) fun y ↦ by
    rw [← hφ_pow r y, pow_orderOf_eq_one, AlgEquiv.one_apply]
  rw [hcard_κ₁] at hle
  exact le_antisymm (Nat.le_of_dvd hf_pos hdvd) ((Nat.pow_le_pow_iff_right hq₀).mp hle)

/-- **Unramifiedness and Frobenius order at $R \nmid Q$**: in the Carlitz cyclotomic extension
$E = \mathrm{SplittingField}(C_Q^{F(X)})$, every place $\mathfrak{P}$ over a monic irreducible
$R \nmid Q$ is unramified over $F(X)$ and has relative degree equal to the multiplicative order of
$R \bmod Q$ in $(F[X] / (Q))^\times$. -/
theorem unramified_and_relativeDegree_eq_orderOf_carlitz {Q R : F[X]} (hQ : Q.Monic)
    (hRm : R.Monic) (hR : Irreducible R) (hRQ : ¬ (R ∣ Q))
    {𝔓 : TauCeti.Place F (carlitzPolyMap F (RatFunc F) Q).SplittingField}
    (h𝔓 : 𝔓.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible hR) :
    TauCeti.Place.ramificationIdx (RatFunc F) 𝔓 = 1 ∧
      TauCeti.Place.relativeDegree F (RatFunc F) 𝔓 =
        orderOf ((unitOfIrreducibleNotDvd hR hRQ : (F[X] ⧸ Ideal.span {Q})ˣ)) := by
  let _ := Fintype.ofFinite F
  let K := RatFunc F
  let E := (carlitzPolyMap F K Q).SplittingField
  let _ := isScalarTower_carlitzSplittingField (F := F) Q
  have hinj_poly := algebraMap_poly_splittingField_injective (F := F) Q
  have _ : IsGalois K E := IsGalois.of_separable_splitting_field
    (separable_carlitzPolyMap algebraMap_poly_ratFunc_injective hQ.ne_zero)
  have hK_ff : TauCeti.IsFunctionField F K := TauCeti.IsFunctionField.ratFunc F
  have hE_ff : TauCeti.IsFunctionField F E := hK_ff.finite_extension
  have _ : FiniteDimensional F (𝔓.restrict F K).ResidueField :=
    (𝔓.restrict F K).finiteDimensional_residueField hK_ff
  have _ : Finite (𝔓.restrict F K).ResidueField := Module.finite_of_finite F
  have _ : FiniteDimensional F 𝔓.ResidueField := 𝔓.finiteDimensional_residueField hE_ff
  have _ : Finite 𝔓.ResidueField := Module.finite_of_finite F
  have _ : Algebra.IsSeparable (𝔓.restrict F K).ResidueField 𝔓.ResidueField := inferInstance
  have hinertia_bot : 𝔓.integers.inertiaSubgroup K = ⊥ := by
    rw [eq_bot_iff]; intro g hg
    set σ : E ≃ₐ[K] E := (g : E ≃ₐ[K] E)
    obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective
      (carlitzCyclotomicGalHom hQ.ne_zero σ : F[X] ⧸ Ideal.span {Q})
    have hdvd_m : Q ∣ m - 1 := dvd_sub_of_apply_torsionGenerator hQ.ne_zero hQ.ne_zero dvd_rfl σ m
      hm.symm fun hsplits_Q ↦ by
      let lam := Carlitz.torsionGenerator hinj_poly hQ.ne_zero hsplits_Q
      have hz_Q : carlitzHom F E Q lam.1.ofCarlitz = 0 := Carlitz.mem_torsion_iff.mp lam.2
      have hσz_Q : carlitzHom F E Q (σ lam.1.ofCarlitz) = 0 := by
        rw [← gal_carlitzHom_comm, hz_Q, map_zero]
      have hz_int : lam.1.ofCarlitz ∈ 𝔓.integers :=
        mem_integers_of_carlitzHom_eq_zero hR h𝔓 hQ hz_Q
      have hres_eq := (ValuationSubring.mem_inertiaSubgroup_iff _ g).mp hg ⟨_, hz_int⟩
      rw [carlitzHom_one_apply]
      exact eq_of_residue_eq_of_carlitzHom_eq_zero hR h𝔓 hQ hRQ hσz_Q hz_Q hres_eq
    have hρ1 : carlitzCyclotomicGalHom hQ.ne_zero σ = 1 := Units.ext <| by
      rw [← hm, Units.val_one, ← map_one (Ideal.Quotient.mk (Ideal.span {Q})),
        Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hdvd_m
    exact Subtype.ext (carlitzCyclotomicGalHom_injective hQ.ne_zero (hρ1.trans (map_one _).symm))
  have he1 : TauCeti.Place.ramificationIdx K 𝔓 = 1 := by
    rw [← TauCeti.Place.card_inertiaSubgroup K 𝔓, hinertia_bot]; exact Nat.card_unique
  refine ⟨he1, ?_⟩
  let resEquiv := MulEquiv.ofBijective (TauCeti.Place.residueAut K 𝔓)
    ⟨(MonoidHom.ker_eq_bot_iff _).mp (by rw [TauCeti.Place.ker_residueAut, hinertia_bot]),
      TauCeti.Place.residueAut_surjective K 𝔓⟩
  let _ := Fintype.ofFinite (𝔓.restrict F K).ResidueField
  let frobEquiv : 𝔓.ResidueField ≃ₐ[(𝔓.restrict F K).ResidueField] 𝔓.ResidueField :=
    AlgEquiv.ofBijective
      (FiniteField.frobeniusAlgHom (𝔓.restrict F K).ResidueField 𝔓.ResidueField)
      (Finite.injective_iff_bijective.mp
        (FiniteField.frobeniusAlgHom (𝔓.restrict F K).ResidueField 𝔓.ResidueField).injective)
  have hcard_base : Fintype.card (𝔓.restrict F K).ResidueField = Nat.card F ^ R.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F), ← Nat.card_eq_fintype_card,
      ← TauCeti.Place.degree_eq_finrank, h𝔓, TauCeti.Place.degree_adicOfIrreducible]
  let g₀ : 𝔓.integers.decompositionSubgroup K := resEquiv.symm frobEquiv
  have hg₀_res : TauCeti.Place.residueAut K 𝔓 g₀ = frobEquiv :=
    resEquiv.apply_symm_apply frobEquiv
  set σ₀ : E ≃ₐ[K] E := (g₀ : E ≃ₐ[K] E)
  have hρ_σ₀ : carlitzCyclotomicGalHom hQ.ne_zero σ₀ = unitOfIrreducibleNotDvd hR hRQ := by
    obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective
      (carlitzCyclotomicGalHom hQ.ne_zero σ₀ : F[X] ⧸ Ideal.span {Q})
    have hdvd_m : Q ∣ m - R := dvd_sub_of_apply_torsionGenerator hQ.ne_zero hQ.ne_zero dvd_rfl σ₀ m
      hm.symm fun hsplits_Q ↦ by
      let lam := Carlitz.torsionGenerator hinj_poly hQ.ne_zero hsplits_Q
      set z := lam.1.ofCarlitz
      have hz_Q : carlitzHom F E Q z = 0 := Carlitz.mem_torsion_iff.mp lam.2
      have hσz_Q : carlitzHom F E Q (σ₀ z) = 0 := by rw [← gal_carlitzHom_comm, hz_Q, map_zero]
      have hRz_Q : carlitzHom F E Q (carlitzHom F E R z) = 0 := by
        rw [← carlitzHom_mul_apply, mul_comm, carlitzHom_mul_apply, hz_Q, map_zero]
      have hz_int : z ∈ 𝔓.integers := mem_integers_of_carlitzHom_eq_zero hR h𝔓 hQ hz_Q
      have hres_σ : IsLocalRing.residue 𝔓.integers
            ⟨σ₀ z, mem_integers_of_carlitzHom_eq_zero hR h𝔓 hQ hσz_Q⟩ =
          (IsLocalRing.residue 𝔓.integers ⟨z, hz_int⟩) ^ (Nat.card F ^ R.natDegree) := by
        have h1 := TauCeti.Place.residueAut_residue K 𝔓 g₀ ⟨z, hz_int⟩
        have hsmul : g₀ • (⟨z, hz_int⟩ : 𝔓.integers) =
            ⟨σ₀ z, mem_integers_of_carlitzHom_eq_zero hR h𝔓 hQ hσz_Q⟩ := Subtype.ext rfl
        rw [hg₀_res, hsmul] at h1; rw [← h1, AlgEquiv.ofBijective_apply,
          FiniteField.coe_frobeniusAlgHom, hcard_base]
      obtain ⟨G, _, hCR⟩ := exists_carlitzPoly_eq_X_pow_add_C_mul (F := F) hRm hR
      have hevR : carlitzHom F E R z =
          z ^ (Nat.card F ^ R.natDegree) + algebraMap F[X] E R * aeval z G := by
        have h1 := congrArg (aeval z) hCR
        rwa [aeval_carlitzPoly, map_add, map_pow, aeval_X, map_mul, aeval_C] at h1
      have hRE_ne : algebraMap F[X] E R ≠ 0 :=
        fun h0 ↦ hR.ne_zero (hinj_poly (h0.trans (map_zero _).symm))
      have hR_int : algebraMap F[X] E R ∈ 𝔓.integers :=
        algebraMap_poly_mem_integers_of_adic hR h𝔓 R
      have hR_res0 : IsLocalRing.residue 𝔓.integers ⟨algebraMap F[X] E R, hR_int⟩ = 0 := by
        rw [𝔓.residue_eq_zero_iff_ord_pos hRE_ne]; change 0 < 𝔓.ord (algebraMap F[X] E R)
        rw [IsScalarTower.algebraMap_apply F[X] K E]
        exact TauCeti.Place.ord_algebraMap_pos_of_restrict_eq hR h𝔓 hR.ne_zero dvd_rfl
      have hG_int : aeval z G ∈ 𝔓.integers := aeval_mem_integers_of_adic hR h𝔓 hz_int G
      have hres_R : IsLocalRing.residue 𝔓.integers
            ⟨carlitzHom F E R z, mem_integers_of_carlitzHom_eq_zero hR h𝔓 hQ hRz_Q⟩ =
          (IsLocalRing.residue 𝔓.integers ⟨z, hz_int⟩) ^ (Nat.card F ^ R.natDegree) := by
        have hsub_eq : (⟨carlitzHom F E R z, mem_integers_of_carlitzHom_eq_zero hR h𝔓 hQ hRz_Q⟩ :
              𝔓.integers) =
            ⟨z, hz_int⟩ ^ (Nat.card F ^ R.natDegree) +
              ⟨algebraMap F[X] E R, hR_int⟩ * ⟨aeval z G, hG_int⟩ := Subtype.ext hevR
        rw [hsub_eq, map_add, map_pow, map_mul, hR_res0, zero_mul, add_zero]
      exact eq_of_residue_eq_of_carlitzHom_eq_zero hR h𝔓 hQ hRQ hσz_Q hRz_Q
        (hres_σ.trans hres_R.symm)
    exact Units.ext (by
      rw [← hm, val_unitOfIrreducibleNotDvd, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hdvd_m)
  have hord_frob : orderOf frobEquiv = TauCeti.Place.relativeDegree F K 𝔓 := by
    rw [TauCeti.Place.relativeDegree_def]; exact orderOf_frobeniusAlgEquiv
  have hord_g₀ : orderOf g₀ = orderOf frobEquiv :=
    orderOf_injective resEquiv.symm.toMonoidHom resEquiv.symm.injective frobEquiv
  have hord_σ₀ : orderOf σ₀ = orderOf g₀ :=
    orderOf_injective (𝔓.integers.decompositionSubgroup K).subtype
      (Subgroup.subtype_injective _) g₀
  have hord_u : orderOf (unitOfIrreducibleNotDvd hR hRQ) = orderOf σ₀ := by
    rw [← hρ_σ₀]
    exact orderOf_injective (carlitzCyclotomicGalHom hQ.ne_zero)
      (carlitzCyclotomicGalHom_injective hQ.ne_zero) σ₀
  rw [← hord_frob, ← hord_g₀, ← hord_σ₀, hord_u]

end CarlitzCyclotomic

end PaperLib.Polynomial
