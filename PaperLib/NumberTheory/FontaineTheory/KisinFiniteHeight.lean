module

public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.WittVector.Domain
public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Torsion-Free Breuil-Kisin Modules of Finite $E(u)$-Height
This module develops the algebraic and categorical theory of finite free Breuil-Kisin modules of
finite $E(u)$-height over polynomial and formal power-series Frobenius bases, following Kisin
(2006) and Liu (2008).
## Main declarations
- `FontaineTheory.KisinFiniteHeight.polyFrobenius`, `FontaineTheory.KisinFiniteHeight.bkFrobenius`,
  `FontaineTheory.KisinFiniteHeight.BreuilKisinRing`,
  `FontaineTheory.KisinFiniteHeight.wittBkFrobenius`: Frobenius lifts on $R[u]$,
  $R\llbracket u \rrbracket$, and $W(k)\llbracket u \rrbracket$.
- `FontaineTheory.KisinFiniteHeight.EisensteinPoly`,
  `FontaineTheory.KisinFiniteHeight.pureEisensteinPoly`,
  `FontaineTheory.KisinFiniteHeight.quadEisensteinTwo`,
  `FontaineTheory.KisinFiniteHeight.cubicEisensteinThree`,
  `FontaineTheory.KisinFiniteHeight.cyclotomicEisensteinThree`: Eisenstein polynomials and examples.
- `FontaineTheory.KisinFiniteHeight.KisinModule`, `FontaineTheory.KisinFiniteHeight.KisinHom`,
  `FontaineTheory.KisinFiniteHeight.detWeight`,
  `FontaineTheory.KisinFiniteHeight.KisinModule.kisinFil`,
  `FontaineTheory.KisinFiniteHeight.KisinModule.hodgeTateFil`: finite-height modules, morphisms,
  determinant height weights, Kisin and Hodge-Tate filtrations, producers, and sharpness theorems.
-/

@[expose] public section

namespace FontaineTheory.KisinFiniteHeight

open Polynomial Matrix

section CommRingBase
variable {R : Type*} [CommRing R]
/-- Polynomial Frobenius lift $\varphi_{\sigma, p} : R[u] \to R[u]$ with $u \mapsto u^p$. -/
noncomputable def polyFrobenius (σ : R →+* R) (p : ℕ) : Polynomial R →+* Polynomial R :=
  Polynomial.eval₂RingHom (Polynomial.C.comp σ) (Polynomial.X ^ p)
/-- `polyFrobenius` acts on constant polynomials via $\sigma$. -/
@[scoped simp] lemma polyFrobenius_C (σ : R →+* R) (p : ℕ) (r : R) :
    polyFrobenius σ p (Polynomial.C r) = Polynomial.C (σ r) := by simp [polyFrobenius]
/-- `polyFrobenius` raises `X` to the $p$-th power. -/
@[scoped simp] lemma polyFrobenius_X (σ : R →+* R) (p : ℕ) :
    polyFrobenius σ p Polynomial.X = Polynomial.X ^ p := by simp [polyFrobenius]
/-- `polyFrobenius` maps $r u^n$ to $\sigma(r) u^{p n}$. -/
@[scoped simp] lemma polyFrobenius_monomial (σ : R →+* R) (p n : ℕ) (r : R) : polyFrobenius σ p
    (Polynomial.monomial n r) = Polynomial.monomial (p * n) (σ r) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
    map_pow, polyFrobenius_C, polyFrobenius_X, ← pow_mul]
/-- Frobenius congruence $\varphi_{\sigma, p}(P) \equiv P^p \pmod{\pi R[u]}$ when $\pi \mid p$. -/
theorem polyFrobenius_sub_pow_dvd {σ : R →+* R} {p : ℕ} {π : R} (hp : Nat.Prime p) (hπp : π ∣ (p :
    R)) (hσ : ∀ r : R, π ∣ σ r - r ^ p) (P : Polynomial R) : Polynomial.C π ∣ polyFrobenius σ p P -
    P ^ p := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    have hbinom : Polynomial.C π ∣ (f + g) ^ p - f ^ p - g ^ p := by
      rw [add_pow f g p, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one]
      rcases Nat.exists_eq_succ_of_ne_zero hp.ne_zero with ⟨m, rfl⟩
      rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one]
      have hmid : (∑ k ∈ Finset.range m,
          f ^ (k + 1) * g ^ (m + 1 - (k + 1)) * ↑((m + 1).choose (k + 1)) + g ^ (m + 1) +
            f ^ (m + 1)) - f ^ (m + 1) - g ^ (m + 1) = ∑ k ∈ Finset.range m,
            f ^ (k + 1) * g ^ (m + 1 - (k + 1)) * ↑((m + 1).choose (k + 1)) := by ring
      rw [hmid]
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hlt : k + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
      have hπc : π ∣ (((m + 1).choose (k + 1) : ℕ) : R) :=
        dvd_trans hπp (Nat.cast_dvd_cast (Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero k) hlt))
      rw [← Polynomial.C_eq_natCast]
      exact dvd_mul_of_dvd_right (map_dvd Polynomial.C hπc) _
    have hdecomp : polyFrobenius σ p (f + g) - (f + g) ^ p =
        (polyFrobenius σ p f - f ^ p) + (polyFrobenius σ p g - g ^ p) -
          ((f + g) ^ p - f ^ p - g ^ p) := by
      rw [map_add]
      ring
    exact hdecomp ▸ dvd_sub (dvd_add hf hg) hbinom
  | monomial n r =>
    have hmon : polyFrobenius σ p (Polynomial.monomial n r) - (Polynomial.monomial n r) ^ p =
        Polynomial.C (σ r - r ^ p) * Polynomial.X ^ (p * n) := by
      rw [polyFrobenius_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, ← pow_mul, mul_comm n p, map_sub]
      ring
    exact hmon ▸ dvd_mul_of_dvd_left (map_dvd Polynomial.C (hσ r)) _
/-- Power-series Frobenius lift sending $c_n u^n \mapsto \sigma(c_n) u^{pn}$ for $p \neq 0$. -/
noncomputable def bkFrobenius (σ : R →+* R) (p : ℕ) (hp : p ≠ 0) : PowerSeries R →+* PowerSeries R
    :=
  (PowerSeries.expand p hp).toRingHom.comp (PowerSeries.map σ)
/-- `bkFrobenius` acts via $\sigma$ on constant power series. -/
@[scoped simp] lemma bkFrobenius_C (σ : R →+* R) (p : ℕ) (hp : p ≠ 0) (r : R) : bkFrobenius σ p hp
    (PowerSeries.C r) = PowerSeries.C (σ r) := by
  simp [bkFrobenius, PowerSeries.expand_C]
/-- `bkFrobenius` maps $u \in R\llbracket u \rrbracket$ to $u^p$. -/
@[scoped simp] lemma bkFrobenius_X (σ : R →+* R) (p : ℕ) (hp : p ≠ 0) :
    bkFrobenius σ p hp PowerSeries.X = PowerSeries.X ^ p := by simp [bkFrobenius]
/-- `bkFrobenius` maps $r u^n \in R\llbracket u \rrbracket$ to $\sigma(r) u^{p n}$. -/
@[scoped simp] lemma bkFrobenius_monomial (σ : R →+* R) (p : ℕ) (hp : p ≠ 0) (n : ℕ) (r : R) :
    bkFrobenius σ p hp (PowerSeries.monomial n r) = PowerSeries.monomial (p * n) (σ r) := by
  have hmap : PowerSeries.map σ (PowerSeries.monomial n r) = PowerSeries.monomial n (σ r) :=
    PowerSeries.ext fun _ ↦ by simp [PowerSeries.coeff_monomial, apply_ite σ]
  simp [bkFrobenius, hmap]
/-- Taking the constant term commutes with `bkFrobenius` via $\sigma$. -/
@[scoped simp] lemma constantCoeff_bkFrobenius (σ : R →+* R) (p : ℕ) (hp : p ≠ 0) (f : PowerSeries
    R) : PowerSeries.constantCoeff (bkFrobenius σ p hp f) = σ (PowerSeries.constantCoeff f) := by
  simp [bkFrobenius, ← PowerSeries.coeff_zero_eq_constantCoeff]
/-- Coercion $R[u] \hookrightarrow R\llbracket u \rrbracket$ intertwines Frobenius lifts. -/
theorem coe_polyFrobenius_eq_bkFrobenius (σ : R →+* R) (p : ℕ) (hp : p ≠ 0) (P : Polynomial R) :
    ((polyFrobenius σ p P : Polynomial R) : PowerSeries R) = bkFrobenius σ p hp (P : PowerSeries R)
    := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, Polynomial.coe_add, hf, hg]
  | monomial n r =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyFrobenius_C,
      polyFrobenius_X, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X, bkFrobenius_C, bkFrobenius_X]
end CommRingBase

/-- The classical Breuil-Kisin ring $\mathfrak{S} = W(k)\llbracket u \rrbracket$. -/
abbrev BreuilKisinRing.{u} (p : ℕ) (k : Type u) : Type u := PowerSeries (WittVector p k)
/-- Canonical Breuil-Kisin Frobenius $\varphi_{\mathfrak{S}}$ on $W(k)\llbracket u \rrbracket$. -/
noncomputable def wittBkFrobenius (p : ℕ) [hp : Fact p.Prime] (k : Type*) [CommRing k] :
    BreuilKisinRing p k →+* BreuilKisinRing p k :=
  bkFrobenius (WittVector.frobenius (p := p) (R := k)) p hp.out.ne_zero
/-- `wittBkFrobenius` acts as Witt-vector Frobenius on scalar Witt vectors. -/
@[scoped simp] lemma wittBkFrobenius_C (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (w :
    WittVector p k) : wittBkFrobenius p k (PowerSeries.C w) = PowerSeries.C (WittVector.frobenius w)
    := by
  simp [wittBkFrobenius]
/-- `wittBkFrobenius` raises $u \in W(k)\llbracket u \rrbracket$ to the $p$-th power. -/
@[scoped simp] lemma wittBkFrobenius_X (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    wittBkFrobenius p k PowerSeries.X = PowerSeries.X ^ p := by simp [wittBkFrobenius]
/-- In characteristic $p$, Witt coordinates of $\varphi_{\mathfrak{S}}(f)(0)$ raise by $p$. -/
theorem wittBkFrobenius_constantCoeff_coeff_charP (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] (f : BreuilKisinRing p k) (n : ℕ) : (PowerSeries.constantCoeff (wittBkFrobenius p k
    f)).coeff n = (PowerSeries.constantCoeff f).coeff n ^ p := by
  rw [wittBkFrobenius, constantCoeff_bkFrobenius, WittVector.coeff_frobenius_charP]
/-- An Eisenstein uniformizer polynomial $E(u) \in R[u]$ of degree $e \ge 1$ wrt $\pi \in R$. -/
structure EisensteinPoly (R : Type*) [CommRing R] (π : R) (e : ℕ) where
  /-- The underlying polynomial $E(u) \in R[u]$. -/
  poly : Polynomial R
  /-- Positivity of the Eisenstein degree $e \ge 1$. -/
  deg_pos : 1 ≤ e
  /-- Monicity of $E(u)$. -/
  monic : poly.Monic
  /-- Exact degree $e$ in `WithBot ℕ`. -/
  degree_eq : poly.degree = (e : WithBot ℕ)
  /-- Eisenstein condition at the principal ideal $(\pi) \subseteq R$. -/
  eisenstein : poly.IsEisensteinAt (Ideal.span ({π} : Set R))
  /-- Regularity of the constant coefficient $E(0) = a_0$ in $R$. -/
  const_regular : IsRegular (poly.coeff 0)

section EisensteinBasic
variable {R : Type*} [CommRing R] {π : R} {e : ℕ}
/-- Canonical image of $E(u) \in R[u]$ inside $R\llbracket u \rrbracket$. -/
noncomputable def EisensteinPoly.toPowerSeries (E : EisensteinPoly R π e) : PowerSeries R :=
  (E.poly : PowerSeries R)
/-- Constant coefficient of `EisensteinPoly.toPowerSeries`. -/
@[scoped simp] lemma EisensteinPoly.constantCoeff_toPowerSeries (E : EisensteinPoly R π e) :
    PowerSeries.constantCoeff E.toPowerSeries = E.poly.coeff 0 := by
  simp [EisensteinPoly.toPowerSeries]
/-- Top-degree coefficient $a_e = 1$ of an Eisenstein polynomial of degree $e$. -/
@[scoped simp] lemma EisensteinPoly.coeff_deg (E : EisensteinPoly R π e) : E.poly.coeff e = 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hnd : Polynomial.natDegree E.poly = e :=
      Polynomial.natDegree_eq_of_degree_eq_some E.degree_eq
    have hcoeff : E.poly.coeff (Polynomial.natDegree E.poly) = 1 := E.monic.coeff_natDegree
    rwa [hnd] at hcoeff
/-- Vanishing of coefficients of $E(u)$ strictly above degree $e$. -/
lemma EisensteinPoly.coeff_eq_zero_of_gt (E : EisensteinPoly R π e) {i : ℕ} (hi : e < i) :
    E.poly.coeff i = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt (E.degree_eq ▸ Nat.cast_lt.mpr hi)
/-- Every lower-degree coefficient $a_i$ ($0 \le i < e$) of $E(u)$ is divisible by $\pi$. -/
theorem EisensteinPoly.dvd_coeff_of_lt (E : EisensteinPoly R π e) {i : ℕ} (hi : i < e) : π ∣
    E.poly.coeff i := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  · have hnd : Polynomial.natDegree E.poly = e :=
      Polynomial.natDegree_eq_of_degree_eq_some E.degree_eq
    have hi' : i < Polynomial.natDegree E.poly := by omega
    exact Ideal.mem_span_singleton.mp (E.eisenstein.mem hi')
/-- The constant coefficient $a_0 = E(0)$ is not divisible by $\pi^2$. -/
theorem EisensteinPoly.not_pow_two_dvd_coeff_zero (E : EisensteinPoly R π e) :
    ¬ π ^ 2 ∣ E.poly.coeff 0 := fun hdvd ↦
  E.eisenstein.notMem (by rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton])
/-- Every `EisensteinPoly` is distinguished at $(\pi)$ with regular constant evaluation $E(0)$. -/
theorem EisensteinPoly.isDistinguished_and_eval_zero (E : EisensteinPoly R π e) :
    E.poly.IsDistinguishedAt (Ideal.span ({π} : Set R)) ∧ IsRegular (E.poly.eval 0) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact ⟨⟨E.eisenstein.isWeaklyEisensteinAt, E.monic⟩, E.const_regular⟩
/-- Regularity of $E(u)$ and every power $E(u)^h$ in $R[u]$. -/
theorem EisensteinPoly.poly_pow_isRegular (E : EisensteinPoly R π e) (h : ℕ) :
    IsRegular E.poly ∧ IsRegular (E.poly ^ h) := ⟨E.monic.isRegular, E.monic.isRegular.pow h⟩
/-- Any $f \in R\llbracket u \rrbracket$ with regular constant term $f(0) \in R$ is regular. -/
theorem isRegular_powerSeries_of_constantCoeff {f : PowerSeries R} (hf : IsRegular
    (PowerSeries.constantCoeff f)) : IsRegular f := by
  have hleft : IsLeftRegular f := fun g₁ g₂ heq ↦ by
    dsimp at heq
    have hzero : f * (g₁ - g₂) = 0 := by rw [mul_sub, heq, sub_self]
    have hcoeff : ∀ n : ℕ, PowerSeries.coeff n (g₁ - g₂) = 0 := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        have hmul : PowerSeries.coeff n (f * (g₁ - g₂)) = 0 := by rw [hzero, map_zero]
        rw [PowerSeries.coeff_mul] at hmul
        have hsingle : (∑ p ∈ Finset.antidiagonal n,
            PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 (g₁ - g₂)) =
              PowerSeries.coeff 0 f * PowerSeries.coeff n (g₁ - g₂) := by
          refine Finset.sum_eq_single (0, n) (fun p hp hne ↦ ?_)
            (fun hnm ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnm)
          have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
          have hp2lt : p.2 < n := by
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          rw [ih p.2 hp2lt, mul_zero]
        rw [hsingle, PowerSeries.coeff_zero_eq_constantCoeff] at hmul
        exact hf.left (hmul.trans (mul_zero _).symm)
    exact sub_eq_zero.mp (PowerSeries.ext fun n ↦ (hcoeff n).trans (map_zero _).symm)
  exact ⟨hleft, hleft.right_of_commute fun g ↦ Commute.all f g⟩
/-- Regularity of $E(u)$ and every power $E(u)^h$ inside $R\llbracket u \rrbracket$. -/
theorem EisensteinPoly.toPowerSeries_pow_isRegular (E : EisensteinPoly R π e) (h : ℕ) : IsRegular
    E.toPowerSeries ∧ IsRegular (E.toPowerSeries ^ h) := by
  have hc : IsRegular (PowerSeries.constantCoeff E.toPowerSeries) := by
    rw [E.constantCoeff_toPowerSeries]
    exact E.const_regular
  have hreg := isRegular_powerSeries_of_constantCoeff hc
  exact ⟨hreg, hreg.pow h⟩
end EisensteinBasic

/-- Scalar multiplication by $E^h$ for a regular element $E \in S$ is injective on $S^d$. -/
theorem smul_pow_injective_on_free {S : Type*} [CommRing S] {E : S} (hE : IsRegular E) (d h : ℕ) :
    Function.Injective (fun v : Fin d → S ↦ (E ^ h) • v) :=
  fun _ _ heq ↦ funext fun i ↦ (hE.pow h).left (congrFun heq i)
/-- Over an integral domain $R$, an Eisenstein polynomial wrt prime $\pi \in R$ is irreducible. -/
theorem EisensteinPoly.irreducible {R : Type*} [CommRing R] [IsDomain R] {π : R} {e : ℕ} (E :
    EisensteinPoly R π e) (hπ : Prime π) : Irreducible E.poly := by
  have hnd : Polynomial.natDegree E.poly = e :=
    Polynomial.natDegree_eq_of_degree_eq_some E.degree_eq
  have hdeg := E.deg_pos
  have hpos : 0 < Polynomial.natDegree E.poly := by omega
  exact E.eisenstein.irreducible ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ)
    E.monic.isPrimitive hpos
/-- Over a UFD $R$, every Eisenstein polynomial wrt a prime $\pi \in R$ is prime in $R[u]$. -/
theorem EisensteinPoly.prime {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {π
    : R} {e : ℕ} (E : EisensteinPoly R π e) (hπ : Prime π) : Prime E.poly :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (E.irreducible hπ)
private lemma isUnit_powerSeries_of_mul_assoc_prime {R : Type*} [CommRing R] [IsDomain R] {π : R}
    (hπ : Prime π) {u : Rˣ} {f g : PowerSeries R} (hprod : PowerSeries.constantCoeff f *
    PowerSeries.constantCoeff g = π * (u : R)) (hdvd : π ∣ PowerSeries.constantCoeff f) : IsUnit g
    := by
  rcases hdvd with ⟨c, hcf⟩
  have heq : π * (c * PowerSeries.constantCoeff g) = π * (u : R) := by
    rw [← mul_assoc, ← hcf, hprod]
  have hcg : c * PowerSeries.constantCoeff g = (u : R) := mul_left_cancel₀ hπ.ne_zero heq
  refine PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_exists_inv.mpr ⟨c * ↑u⁻¹, ?_⟩)
  calc
    PowerSeries.constantCoeff g * (c * ↑u⁻¹) = (c * PowerSeries.constantCoeff g) * ↑u⁻¹ := by ring
    _ = 1 := by rw [hcg, Units.mul_inv]
/-- Irreducibility of `toPowerSeries` when $\pi$ is prime and $E(0)$ is associate to $\pi$. -/
theorem EisensteinPoly.toPowerSeries_irreducible {R : Type*} [CommRing R] [IsDomain R] {π : R} {e :
    ℕ} (E : EisensteinPoly R π e) (hπ : Prime π) (hassoc : Associated (E.poly.coeff 0) π) :
    Irreducible E.toPowerSeries := by
  refine ⟨fun hunit ↦ ?_, fun f g hfg ↦ ?_⟩
  · have hc := PowerSeries.isUnit_iff_constantCoeff.mp hunit
    rw [E.constantCoeff_toPowerSeries] at hc
    exact hπ.not_isUnit (hassoc.isUnit_iff.mp hc)
  · rcases hassoc.symm with ⟨u, hu⟩
    have hprod : PowerSeries.constantCoeff f * PowerSeries.constantCoeff g = π * (u : R) := by
      rw [← map_mul, ← hfg, E.constantCoeff_toPowerSeries, hu]
    rcases hπ.dvd_or_dvd ⟨(u : R), hprod⟩ with hdf | hdg
    · exact Or.inr (isUnit_powerSeries_of_mul_assoc_prime hπ hprod hdf)
    · exact Or.inl (isUnit_powerSeries_of_mul_assoc_prime hπ ((mul_comm _ _).trans hprod) hdg)
/-- Pure uniformizer Eisenstein polynomial $E(u) = u^e - \pi \in R[u]$ for any prime $\pi \in R$. -/
noncomputable def pureEisensteinPoly (R : Type*) [CommRing R] [IsDomain R] {π : R} (hπ : Prime π) (e
    : ℕ) (he : 1 ≤ e) : EisensteinPoly R π e where
  poly := Polynomial.X ^ e - Polynomial.C π
  deg_pos := he
  monic := Polynomial.monic_X_pow_sub_C π (Nat.ne_of_gt he)
  degree_eq := Polynomial.degree_X_pow_sub_C he π
  eisenstein := by
    refine ⟨?_, fun {n} hn ↦ ?_, ?_⟩
    · rw [(Polynomial.monic_X_pow_sub_C π (Nat.ne_of_gt he)).leadingCoeff, Ideal.mem_span_singleton]
      exact fun hd ↦ hπ.not_isUnit (isUnit_of_dvd_one hd)
    · rw [Polynomial.natDegree_X_pow_sub_C (a := π)] at hn
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hn), zero_sub]
      by_cases hn0 : n = 0
      · subst hn0
        rw [Polynomial.coeff_C_zero, neg_mem_iff, Ideal.mem_span_singleton]
      · rw [Polynomial.coeff_C_of_ne_zero hn0, neg_zero]
        exact Ideal.zero_mem _
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Nat.ne_of_gt he),
        Polynomial.coeff_C_zero, zero_sub]
      rintro ⟨c, hc⟩
      have hmul : π * (π * c) = π * (-1) := by
        calc
          π * (π * c) = π ^ 2 * c := by ring
          _ = π * (-1) := by rw [← hc, neg_eq_neg_one_mul, mul_comm]
      have h1 : π * c = -1 := mul_left_cancel₀ hπ.ne_zero hmul
      exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨-c, by rw [mul_neg, h1, neg_neg]⟩)
  const_regular := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Nat.ne_of_gt he),
      Polynomial.coeff_C_zero, zero_sub]
    have hne : (-π : R) ≠ 0 := neg_ne_zero.mpr hπ.ne_zero
    exact ⟨fun _ _ h ↦ mul_left_cancel₀ hne h, fun _ _ h ↦ mul_right_cancel₀ hne h⟩
/-- Closed ground quadratic Eisenstein polynomial $E(u) = u^2 - 2 \in \mathbb{Z}[u]$ at $p = 2$. -/
noncomputable def quadEisensteinTwo : EisensteinPoly ℤ 2 2 :=
  pureEisensteinPoly ℤ Int.prime_two 2 (by norm_num)
/-- Closed ground cubic Eisenstein polynomial $E(u) = u^3 - 3 \in \mathbb{Z}[u]$ at $p = 3$. -/
noncomputable def cubicEisensteinThree : EisensteinPoly ℤ 3 3 :=
  pureEisensteinPoly ℤ Int.prime_three 3 (by norm_num)
/-- Closed ground cyclotomic Eisenstein polynomial $E(u) = u^2 + 3 u + 3 \in \mathbb{Z}[u]$. -/
noncomputable def cyclotomicEisensteinThree : EisensteinPoly ℤ 3 2 where
  poly := Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 3
  deg_pos := by norm_num
  monic := by
    rw [add_assoc]
    exact (Polynomial.monic_X_pow 2).add_of_left (by compute_degree!)
  degree_eq := by compute_degree!
  eisenstein := by
    have hmonic :
        (Polynomial.X ^ 2 + Polynomial.C (3 : ℤ) * Polynomial.X + Polynomial.C 3).Monic := by
      rw [add_assoc]
      exact (Polynomial.monic_X_pow 2).add_of_left (by compute_degree!)
    refine ⟨?_, fun {n} hn ↦ ?_, ?_⟩
    · rw [hmonic.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · have hnd : (Polynomial.X ^ 2 + Polynomial.C (3 : ℤ) * Polynomial.X +
          Polynomial.C 3).natDegree = 2 :=
        Polynomial.natDegree_eq_of_degree_eq_some (by compute_degree!)
      rw [hnd] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n
      · simp
      · simp
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp
  const_regular := by
    have hc0 : (Polynomial.X ^ 2 + Polynomial.C (3 : ℤ) * Polynomial.X +
        Polynomial.C 3).coeff 0 = 3 := by simp
    rw [hc0]
    exact ⟨fun _ _ h ↦ mul_left_cancel₀ (by norm_num) h,
      fun _ _ h ↦ mul_right_cancel₀ (by norm_num) h⟩
/-- A finite free Breuil-Kisin module of rank $d$ and $E$-height $\le h$ over $(S, \varphi, E)$. -/
structure KisinModule (S : Type*) [CommRing S] (φ : S →+* S) (E : S) (d h : ℕ) where
  /-- Matrix $A \in M_d(S)$ of the linearized Frobenius $1 \otimes \varphi_M$ on $S^d$. -/
  frobMatrix : Matrix (Fin d) (Fin d) S
  /-- Verschiebung matrix $B \in M_d(S)$ inverting $A$ up to $E^h$. -/
  verschiebungMatrix : Matrix (Fin d) (Fin d) S
  /-- Right Verschiebung relation $A B = E^h I_d$. -/
  frob_mul_verschiebung : frobMatrix * verschiebungMatrix = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S)
  /-- Left Verschiebung relation $B A = E^h I_d$. -/
  verschiebung_mul_frob : verschiebungMatrix * frobMatrix = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S)
/-- A morphism $f : M_1 \to M_2$ in the category of finite free Breuil-Kisin modules. -/
structure KisinHom {S : Type*} [CommRing S] {φ : S →+* S} {E : S} {d₁ h₁ d₂ h₂ : ℕ} (M₁ :
    KisinModule S φ E d₁ h₁) (M₂ : KisinModule S φ E d₂ h₂) where
  /-- Underlying $S$-linear matrix $H \in M_{d_2 \times d_1}(S)$. -/
  matrix : Matrix (Fin d₂) (Fin d₁) S
  /-- Semilinear Frobenius intertwining law $H A_1 = A_2 \varphi(H)$. -/
  comm_frob : matrix * M₁.frobMatrix = M₂.frobMatrix * matrix.map φ

open scoped TensorProduct in
/-- Canonical $S$-linear equivalence $(S^{d_1}) \otimes_S (S^{d_2}) \simeq_S S^{d_1 d_2}$. -/
noncomputable def tensorFreeEquiv (S : Type*) [CommRing S] (d₁ d₂ : ℕ) : ((Fin d₁ → S) ⊗[S] (Fin d₂
    → S)) ≃ₗ[S] (Fin (d₁ * d₂) → S) :=
  ((Pi.basisFun S (Fin d₁)).tensorProduct (Pi.basisFun S (Fin d₂))).equivFun.trans
    (LinearEquiv.funCongrLeft S S finProdFinEquiv.symm)

section CommRingOps
open scoped Kronecker TensorProduct
variable {S : Type*} [CommRing S] {φ : S →+* S} {E : S}
/-- Linearized Frobenius endomorphism $1 \otimes \varphi_M : S^d \to_S S^d$. -/
def KisinModule.linFrob {d h : ℕ} (M : KisinModule S φ E d h) : (Fin d → S) →ₗ[S] (Fin d → S) :=
  Matrix.toLin' M.frobMatrix
/-- Linearized Verschiebung map $\psi_M : S^d \to_S S^d$. -/
def KisinModule.linVerschiebung {d h : ℕ} (M : KisinModule S φ E d h) :
    (Fin d → S) →ₗ[S] (Fin d → S) := Matrix.toLin' M.verschiebungMatrix
/-- The $\varphi$-semilinear Frobenius operator $\varphi_M : S^d \to_{\varphi} S^d$. -/
def KisinModule.semiFrob {d h : ℕ} (M : KisinModule S φ E d h) : (Fin d → S) →ₛₗ[φ] (Fin d → S)
    where
  toFun v := M.frobMatrix *ᵥ (φ ∘ v)
  map_add' u v := by
    have hcomp : φ ∘ (u + v) = (φ ∘ u) + (φ ∘ v) := funext fun _ ↦ map_add φ _ _
    rw [hcomp, Matrix.mulVec_add]
  map_smul' c v := by
    have hcomp : φ ∘ (c • v) = φ c • (φ ∘ v) := funext fun _ ↦ map_mul φ _ _
    rw [hcomp, Matrix.mulVec_smul]
/-- Evaluation of `KisinModule.linFrob`. -/
@[scoped simp] lemma KisinModule.linFrob_apply {d h : ℕ} (M : KisinModule S φ E d h)
    (v : Fin d → S) : M.linFrob v = M.frobMatrix *ᵥ v := rfl
/-- Evaluation of `KisinModule.linVerschiebung`. -/
@[scoped simp] lemma KisinModule.linVerschiebung_apply {d h : ℕ} (M : KisinModule S φ E d h)
    (v : Fin d → S) : M.linVerschiebung v = M.verschiebungMatrix *ᵥ v := rfl
/-- Evaluation of `KisinModule.semiFrob`. -/
@[scoped simp] lemma KisinModule.semiFrob_apply {d h : ℕ} (M : KisinModule S φ E d h)
    (v : Fin d → S) : M.semiFrob v = M.frobMatrix *ᵥ (φ ∘ v) := rfl
/-- On standard basis vectors $e_j$, $\varphi_M(e_j) = (1 \otimes \varphi_M)(e_j)$. -/
lemma KisinModule.semiFrob_single_one {d h : ℕ} (M : KisinModule S φ E d h) (j : Fin d) : M.semiFrob
    (Pi.single j 1) = M.linFrob (Pi.single j 1) := by
  rw [M.semiFrob_apply, M.linFrob_apply]
  refine congrArg (M.frobMatrix *ᵥ ·) (funext fun i ↦ ?_)
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Pi.single_eq_of_ne hij]
/-- Composition $(1 \otimes \varphi_M) \circ \psi_M$ equals $E^h \cdot \mathrm{id}$. -/
@[scoped simp] lemma KisinModule.linFrob_comp_linVerschiebung {d h : ℕ} (M : KisinModule S φ E d h)
    : M.linFrob.comp M.linVerschiebung = (E ^ h) • LinearMap.id := by
  rw [KisinModule.linFrob, KisinModule.linVerschiebung, ← Matrix.toLin'_mul,
    M.frob_mul_verschiebung, map_smul, Matrix.toLin'_one]
/-- Composition $\psi_M \circ (1 \otimes \varphi_M)$ equals $E^h \cdot \mathrm{id}$. -/
@[scoped simp] lemma KisinModule.linVerschiebung_comp_linFrob {d h : ℕ} (M : KisinModule S φ E d h)
    : M.linVerschiebung.comp M.linFrob = (E ^ h) • LinearMap.id := by
  rw [KisinModule.linFrob, KisinModule.linVerschiebung, ← Matrix.toLin'_mul,
    M.verschiebung_mul_frob, map_smul, Matrix.toLin'_one]
/-- When $E \in S$ is regular, $1 \otimes \varphi_M$ is injective. -/
theorem KisinModule.linFrob_injective {d h : ℕ} (M : KisinModule S φ E d h) (hE : IsRegular E) :
    Function.Injective M.linFrob := fun u v huv ↦ by
  have hpsi : (M.linVerschiebung.comp M.linFrob) u = (M.linVerschiebung.comp M.linFrob) v :=
    congrArg M.linVerschiebung huv
  rw [M.linVerschiebung_comp_linFrob] at hpsi
  exact smul_pow_injective_on_free hE d h hpsi
/-- The cokernel $(S^d) / \mathrm{im}(1 \otimes \varphi_M)$ is annihilated by $E^h$. -/
theorem KisinModule.coker_smul_eq_zero {d h : ℕ} (M : KisinModule S φ E d h) (q : (Fin d → S) ⧸
    LinearMap.range M.linFrob) : (E ^ h) • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨M.linVerschiebung x, LinearMap.congr_fun M.linFrob_comp_linVerschiebung x⟩
/-- Two-sided Verschiebung $A B = B A = E^h I_d$ iff $1 \otimes \varphi_M$ injective, $E^h$-onto. -/
theorem exists_verschiebung_iff_injective_and_le_range (hE : IsRegular E) (d h : ℕ) (A : Matrix (Fin
    d) (Fin d) S) : (∃ B : Matrix (Fin d) (Fin d) S, A * B = (E ^ h) • (1 : Matrix (Fin d) (Fin d)
    S) ∧ B * A = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S)) ↔ Function.Injective (Matrix.toLin' A) ∧
    ∀ x : Fin d → S, (E ^ h) • x ∈ LinearMap.range (Matrix.toLin' A) := by
  refine ⟨fun ⟨B, hAB, hBA⟩ ↦ ?_, fun ⟨hinj, hcoker⟩ ↦ ?_⟩
  · let M : KisinModule S (RingHom.id S) E d h := ⟨A, B, hAB, hBA⟩
    exact ⟨M.linFrob_injective hE,
      fun x ↦ ⟨M.linVerschiebung x, LinearMap.congr_fun M.linFrob_comp_linVerschiebung x⟩⟩
  · let col : Fin d → (Fin d → S) := fun j ↦ Classical.choose (hcoker (Pi.single j 1))
    have hcol : ∀ j : Fin d, A *ᵥ col j = (E ^ h) • Pi.single j 1 :=
      fun j ↦ Classical.choose_spec (hcoker (Pi.single j 1))
    let B : Matrix (Fin d) (Fin d) S := Matrix.of fun i j ↦ col j i
    have hAB : A * B = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S) := Matrix.ext fun i j ↦ by
      simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply]
        using congrFun (hcol j) i
    have hABA : A * (B * A) = A * ((E ^ h) • (1 : Matrix (Fin d) (Fin d) S)) := by
      rw [← Matrix.mul_assoc, hAB, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    refine ⟨B, hAB, Matrix.ext fun i j ↦ ?_⟩
    have hj : Matrix.toLin' A (fun k ↦ (B * A) k j) =
        Matrix.toLin' A (fun k ↦ ((E ^ h) • (1 : Matrix (Fin d) (Fin d) S)) k j) :=
      funext fun r ↦ by
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
          congrFun (congrFun hABA r) j
    exact congrFun (hinj hj) i
/-- Extensionality of Breuil-Kisin morphisms via their underlying matrices. -/
@[scoped ext] lemma KisinHom.ext {d₁ h₁ d₂ h₂ : ℕ} {M₁ : KisinModule S φ E d₁ h₁}
    {M₂ : KisinModule S φ E d₂ h₂} {f g : KisinHom M₁ M₂} (h : f.matrix = g.matrix) : f = g := by
  cases f
  cases g
  dsimp at h
  subst h
  rfl
/-- Underlying $S$-linear map $(S^{d_1}) \to_S (S^{d_2})$ of a Breuil-Kisin morphism. -/
def KisinHom.toLin {d₁ h₁ d₂ h₂ : ℕ} {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule S φ E d₂ h₂}
    (f : KisinHom M₁ M₂) : (Fin d₁ → S) →ₗ[S] (Fin d₂ → S) :=
  Matrix.toLin' f.matrix
/-- Frobenius-pullback $S$-linear map $\varphi^* f : \varphi^* M_1 \to_S \varphi^* M_2$. -/
def KisinHom.pullbackLin {d₁ h₁ d₂ h₂ : ℕ} {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule S φ E d₂
    h₂} (f : KisinHom M₁ M₂) : (Fin d₁ → S) →ₗ[S] (Fin d₂ → S) :=
  Matrix.toLin' (f.matrix.map φ)
/-- Every `KisinHom` intertwines the $\varphi$-semilinear Frobenius operators on all vectors. -/
theorem KisinHom.toLin_semiFrob {d₁ h₁ d₂ h₂ : ℕ} {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule S
    φ E d₂ h₂} (f : KisinHom M₁ M₂) (v : Fin d₁ → S) : f.toLin (M₁.semiFrob v) = M₂.semiFrob
    (f.toLin v) := by
  have hmap : φ ∘ (f.matrix *ᵥ v) = f.matrix.map φ *ᵥ (φ ∘ v) :=
    funext fun _ ↦ by simp [Matrix.mulVec, dotProduct, map_sum]
  simp only [KisinHom.toLin, KisinModule.semiFrob_apply, Matrix.toLin'_apply]
  rw [Matrix.mulVec_mulVec, f.comm_frob, ← Matrix.mulVec_mulVec, hmap]
/-- Characterization: $H A_1 = A_2 \varphi(H)$ holds iff `toLin' H` commutes with $\varphi_M$. -/
theorem matrix_comm_frob_iff_semiFrob {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂ :
    KisinModule S φ E d₂ h₂) (H : Matrix (Fin d₂) (Fin d₁) S) : H * M₁.frobMatrix = M₂.frobMatrix *
    H.map φ ↔ ∀ v : Fin d₁ → S, Matrix.toLin' H (M₁.semiFrob v) = M₂.semiFrob (Matrix.toLin' H v) :=
    by
  refine ⟨fun hcomm ↦ (KisinHom.mk H hcomm).toLin_semiFrob, fun hv ↦ Matrix.ext fun i j ↦ ?_⟩
  have hj := congrFun (hv (Pi.single j 1)) i
  have hsingle : φ ∘ (Pi.single j (1 : S)) = Pi.single j 1 := funext fun k ↦ by
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [Pi.single_eq_of_ne hkj]
  have hmap : φ ∘ (H *ᵥ Pi.single j 1) = H.map φ *ᵥ Pi.single j 1 :=
    funext fun _ ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [M₁.semiFrob_apply, M₂.semiFrob_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
    hsingle, hmap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hj
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hj
/-- Every `KisinHom` intertwines the linearized Frobenius maps via `pullbackLin`. -/
theorem KisinHom.linFrob_comp_pullbackLin {d₁ h₁ d₂ h₂ : ℕ} {M₁ : KisinModule S φ E d₁ h₁} {M₂ :
    KisinModule S φ E d₂ h₂} (f : KisinHom M₁ M₂) : M₂.linFrob.comp f.pullbackLin = f.toLin.comp
    M₁.linFrob := by
  rw [KisinModule.linFrob, KisinModule.linFrob, KisinHom.pullbackLin, KisinHom.toLin,
    ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, f.comm_frob]
/-- When $E$ is regular, every `KisinHom` at common height $h$ intertwines `verschiebungMatrix`. -/
theorem KisinHom.comm_verschiebung {d₁ d₂ h : ℕ} {M₁ : KisinModule S φ E d₁ h} {M₂ : KisinModule S φ
    E d₂ h} (f : KisinHom M₁ M₂) (hE : IsRegular E) : M₂.verschiebungMatrix * f.matrix =
    f.matrix.map φ * M₁.verschiebungMatrix := by
  have hscaled : (E ^ h) • (M₂.verschiebungMatrix * f.matrix) =
      (E ^ h) • (f.matrix.map φ * M₁.verschiebungMatrix) := by
    calc
      (E ^ h) • (M₂.verschiebungMatrix * f.matrix) =
          M₂.verschiebungMatrix * (f.matrix * M₁.frobMatrix) * M₁.verschiebungMatrix := by
        rw [← Matrix.mul_one (M₂.verschiebungMatrix * f.matrix), ← Matrix.mul_smul,
          ← M₁.frob_mul_verschiebung]
        simp only [Matrix.mul_assoc]
      _ = (E ^ h) • (f.matrix.map φ * M₁.verschiebungMatrix) := by
        rw [f.comm_frob, ← Matrix.mul_assoc M₂.verschiebungMatrix, M₂.verschiebung_mul_frob,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  exact Matrix.ext fun i j ↦ (hE.pow h).left (congrFun (congrFun hscaled i) j)
/-- Identity morphism of a Breuil-Kisin module. -/
def KisinHom.id {d h : ℕ} (M : KisinModule S φ E d h) : KisinHom M M where
  matrix := 1
  comm_frob := by
    have hone : (1 : Matrix (Fin d) (Fin d) S).map φ = 1 :=
      Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply, apply_ite φ]
    rw [Matrix.one_mul, hone, Matrix.mul_one]
/-- Composition of Breuil-Kisin morphisms. -/
def KisinHom.comp {d₁ h₁ d₂ h₂ d₃ h₃ : ℕ} {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule S φ E d₂
    h₂} {M₃ : KisinModule S φ E d₃ h₃} (g : KisinHom M₂ M₃) (f : KisinHom M₁ M₂) : KisinHom M₁ M₃
    where
  matrix := g.matrix * f.matrix
  comm_frob := by
    rw [Matrix.mul_assoc, f.comm_frob, ← Matrix.mul_assoc, g.comm_frob, Matrix.mul_assoc,
      Matrix.map_mul]
/-- Left identity law for `KisinHom.comp`. -/
@[scoped simp] lemma KisinHom.id_comp {d₁ h₁ d₂ h₂ : ℕ} {M₁ : KisinModule S φ E d₁ h₁} {M₂ :
    KisinModule S φ E d₂ h₂} (f : KisinHom M₁ M₂) : (KisinHom.id M₂).comp f = f :=
  KisinHom.ext (Matrix.one_mul _)
/-- Right identity law for `KisinHom.comp`. -/
@[scoped simp] lemma KisinHom.comp_id {d₁ h₁ d₂ h₂ : ℕ} {M₁ : KisinModule S φ E d₁ h₁} {M₂ :
    KisinModule S φ E d₂ h₂} (f : KisinHom M₁ M₂) : f.comp (KisinHom.id M₁) = f :=
  KisinHom.ext (Matrix.mul_one _)
/-- Associativity of `KisinHom.comp`. -/
@[scoped simp] lemma KisinHom.comp_assoc {d₁ h₁ d₂ h₂ d₃ h₃ d₄ h₄ : ℕ}
    {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule S φ E d₂ h₂}
    {M₃ : KisinModule S φ E d₃ h₃} {M₄ : KisinModule S φ E d₄ h₄}
    (k : KisinHom M₃ M₄) (g : KisinHom M₂ M₃) (f : KisinHom M₁ M₂) :
    (k.comp g).comp f = k.comp (g.comp f) := KisinHom.ext (Matrix.mul_assoc _ _ _)
/-- Linear map of `KisinHom.id` is `LinearMap.id`. -/
@[scoped simp] lemma KisinHom.toLin_id {d h : ℕ} (M : KisinModule S φ E d h) :
    (KisinHom.id M).toLin = LinearMap.id := Matrix.toLin'_one
/-- Linear map of `KisinHom.comp` is `LinearMap.comp`. -/
@[scoped simp] lemma KisinHom.toLin_comp {d₁ h₁ d₂ h₂ d₃ h₃ : ℕ}
    {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule S φ E d₂ h₂} {M₃ : KisinModule S φ E d₃ h₃}
    (g : KisinHom M₂ M₃) (f : KisinHom M₁ M₂) : (g.comp f).toLin = g.toLin.comp f.toLin :=
  Matrix.toLin'_mul g.matrix f.matrix
/-- Faithfulness of `KisinHom.toLin` into $S$-linear maps. -/
@[scoped simp] lemma KisinHom.toLin_eq_iff {d₁ h₁ d₂ h₂ : ℕ}
    {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule S φ E d₂ h₂} (f g : KisinHom M₁ M₂) :
    f.toLin = g.toLin ↔ f = g := ⟨fun h ↦ KisinHom.ext (Matrix.toLin'.injective h), fun h ↦ h ▸ rfl⟩
/-- Vanishing of `KisinHom.toLin` iff the underlying matrix vanishes. -/
@[scoped simp] lemma KisinHom.toLin_eq_zero_iff {d₁ h₁ d₂ h₂ : ℕ}
    {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule S φ E d₂ h₂} (f : KisinHom M₁ M₂) :
    f.toLin = 0 ↔ f.matrix = 0 := Matrix.toLin'.map_eq_zero_iff
/-- Height relaxation from $h_1$ to $h_2 \ge h_1$, scaling Verschiebung by $E^{h_2 - h_1}$. -/
def KisinModule.monoHeight {d h₁ : ℕ} (M : KisinModule S φ E d h₁) (h₂ : ℕ) (hh : h₁ ≤ h₂) :
    KisinModule S φ E d h₂ where
  frobMatrix := M.frobMatrix
  verschiebungMatrix := (E ^ (h₂ - h₁)) • M.verschiebungMatrix
  frob_mul_verschiebung := by
    rw [Matrix.mul_smul, M.frob_mul_verschiebung, smul_smul, ← pow_add, Nat.sub_add_cancel hh]
  verschiebung_mul_frob := by
    rw [Matrix.smul_mul, M.verschiebung_mul_frob, smul_smul, ← pow_add, Nat.sub_add_cancel hh]
private lemma map_units_mul_inv (φ : S →+* S) {d : ℕ} (U : (Matrix (Fin d) (Fin d) S)ˣ) : U.val.map
    φ * U⁻¹.val.map φ = 1 ∧ U⁻¹.val.map φ * U.val.map φ = 1 := by
  have h1 : (1 : Matrix (Fin d) (Fin d) S).map φ = 1 :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply, apply_ite φ]
  exact ⟨by rw [← Matrix.map_mul, Units.mul_inv, h1], by rw [← Matrix.map_mul, Units.inv_mul, h1]⟩
/-- Change of $S$-basis by $U \in \mathrm{GL}_d(S)$, sending $A \mapsto U^{-1} A \varphi(U)$. -/
def KisinModule.changeBasis {d h : ℕ} (M : KisinModule S φ E d h) (U : (Matrix (Fin d) (Fin d) S)ˣ)
    : KisinModule S φ E d h where
  frobMatrix := U⁻¹.val * M.frobMatrix * U.val.map φ
  verschiebungMatrix := U⁻¹.val.map φ * M.verschiebungMatrix * U.val
  frob_mul_verschiebung := by
    calc
      (U⁻¹.val * M.frobMatrix * U.val.map φ) * (U⁻¹.val.map φ * M.verschiebungMatrix * U.val) =
          U⁻¹.val * M.frobMatrix * (U.val.map φ * U⁻¹.val.map φ) *
            M.verschiebungMatrix * U.val := by simp only [Matrix.mul_assoc]
      _ = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S) := by
        rw [(map_units_mul_inv φ U).1, Matrix.mul_one,
          Matrix.mul_assoc U⁻¹.val M.frobMatrix M.verschiebungMatrix, M.frob_mul_verschiebung,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.inv_mul]
  verschiebung_mul_frob := by
    calc
      (U⁻¹.val.map φ * M.verschiebungMatrix * U.val) * (U⁻¹.val * M.frobMatrix * U.val.map φ) =
          U⁻¹.val.map φ * M.verschiebungMatrix * (U.val * U⁻¹.val) * M.frobMatrix *
            U.val.map φ := by simp only [Matrix.mul_assoc]
      _ = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S) := by
        rw [Units.mul_inv, Matrix.mul_one,
          Matrix.mul_assoc (U⁻¹.val.map φ) M.verschiebungMatrix M.frobMatrix,
          M.verschiebung_mul_frob, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          (map_units_mul_inv φ U).2]
/-- Canonical Breuil-Kisin isomorphism $M.\mathrm{changeBasis}(U) \to M$ represented by $U$. -/
def KisinModule.changeBasisHom {d h : ℕ} (M : KisinModule S φ E d h) (U : (Matrix (Fin d) (Fin d)
    S)ˣ) : KisinHom (M.changeBasis U) M where
  matrix := U.val
  comm_frob := by
    dsimp [KisinModule.changeBasis]
    calc
      U.val * (U⁻¹.val * M.frobMatrix * U.val.map φ) =
          (U.val * U⁻¹.val) * M.frobMatrix * U.val.map φ := by simp only [Matrix.mul_assoc]
      _ = M.frobMatrix * U.val.map φ := by rw [Units.mul_inv, Matrix.one_mul]
private lemma fromBlocks_smul_one (c : S) (d₁ d₂ : ℕ) : Matrix.fromBlocks (c • (1 : Matrix (Fin d₁)
    (Fin d₁) S)) 0 0 (c • (1 : Matrix (Fin d₂) (Fin d₂) S)) = c • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin
    d₁ ⊕ Fin d₂) S) := by
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
/-- Direct sum $M_1 \oplus M_2$ preserving the sharp height bound $\max(h_1, h_2)$. -/
def KisinModule.directSum {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂ : KisinModule S φ E
    d₂ h₂) : KisinModule S φ E (d₁ + d₂) (max h₁ h₂) where
  frobMatrix :=
    Matrix.reindexAlgEquiv S S finSumFinEquiv (Matrix.fromBlocks M₁.frobMatrix 0 0 M₂.frobMatrix)
  verschiebungMatrix :=
    Matrix.reindexAlgEquiv S S finSumFinEquiv
      (Matrix.fromBlocks ((E ^ (max h₁ h₂ - h₁)) • M₁.verschiebungMatrix) 0 0
        ((E ^ (max h₁ h₂ - h₂)) • M₂.verschiebungMatrix))
  frob_mul_verschiebung := by
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.mul_smul, M₁.frob_mul_verschiebung, smul_smul, ← pow_add,
      Nat.sub_add_cancel (le_max_left h₁ h₂), Matrix.mul_smul, M₂.frob_mul_verschiebung,
      smul_smul, ← pow_add, Nat.sub_add_cancel (le_max_right h₁ h₂), fromBlocks_smul_one,
      map_smul, map_one]
  verschiebung_mul_frob := by
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.smul_mul, M₁.verschiebung_mul_frob, smul_smul, ← pow_add,
      Nat.sub_add_cancel (le_max_left h₁ h₂), Matrix.smul_mul, M₂.verschiebung_mul_frob,
      smul_smul, ← pow_add, Nat.sub_add_cancel (le_max_right h₁ h₂), fromBlocks_smul_one,
      map_smul, map_one]
/-- Direct sum $M_1 \oplus M_2$ viewed at additive height $h_1 + h_2$. -/
def KisinModule.directSumAdd {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂ : KisinModule S φ
    E d₂ h₂) : KisinModule S φ E (d₁ + d₂) (h₁ + h₂) :=
  (M₁.directSum M₂).monoHeight (h₁ + h₂)
    (max_le (Nat.le_add_right h₁ h₂) (Nat.le_add_left h₂ h₁))
/-- Upper-block-triangular extension $0 \to M_1 \to M \to M_2 \to 0$ of height $h_1 + h_2$. -/
def KisinModule.extensionModule {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂ : KisinModule S
    φ E d₂ h₂) (C : Matrix (Fin d₁) (Fin d₂) S) : KisinModule S φ E (d₁ + d₂) (h₁ + h₂) where
  frobMatrix :=
    Matrix.reindexAlgEquiv S S finSumFinEquiv (Matrix.fromBlocks M₁.frobMatrix C 0 M₂.frobMatrix)
  verschiebungMatrix :=
    Matrix.reindexAlgEquiv S S finSumFinEquiv
      (Matrix.fromBlocks ((E ^ h₂) • M₁.verschiebungMatrix)
        (-(M₁.verschiebungMatrix * C * M₂.verschiebungMatrix))
        0 ((E ^ h₁) • M₂.verschiebungMatrix))
  frob_mul_verschiebung := by
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hprod : M₁.frobMatrix * (M₁.verschiebungMatrix * C * M₂.verschiebungMatrix) =
        C * ((E ^ h₁) • M₂.verschiebungMatrix) := by
      calc
        M₁.frobMatrix * (M₁.verschiebungMatrix * C * M₂.verschiebungMatrix) =
            (M₁.frobMatrix * M₁.verschiebungMatrix) * C * M₂.verschiebungMatrix := by
          simp only [Matrix.mul_assoc]
        _ = C * ((E ^ h₁) • M₂.verschiebungMatrix) := by
          rw [M₁.frob_mul_verschiebung, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
            Matrix.mul_smul]
    rw [Matrix.mul_neg, hprod, neg_add_cancel, Matrix.mul_smul, M₁.frob_mul_verschiebung,
      Matrix.mul_smul, M₂.frob_mul_verschiebung, smul_smul, smul_smul, ← pow_add, ← pow_add,
      add_comm h₂ h₁, fromBlocks_smul_one, map_smul, map_one]
  verschiebung_mul_frob := by
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hprod : (M₁.verschiebungMatrix * C * M₂.verschiebungMatrix) * M₂.frobMatrix =
        ((E ^ h₂) • M₁.verschiebungMatrix) * C := by
      rw [Matrix.mul_assoc (M₁.verschiebungMatrix * C), M₂.verschiebung_mul_frob,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [Matrix.neg_mul, hprod, add_neg_cancel, Matrix.smul_mul, M₁.verschiebung_mul_frob,
      Matrix.smul_mul, M₂.verschiebung_mul_frob, smul_smul, smul_smul, ← pow_add, ← pow_add,
      add_comm h₂ h₁, fromBlocks_smul_one, map_smul, map_one]
/-- Tensor product $M_1 \otimes_S M_2$ of rank $d_1 d_2$ and height $h_1 + h_2$. -/
def KisinModule.tensor {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂ : KisinModule S φ E d₂
    h₂) : KisinModule S φ E (d₁ * d₂) (h₁ + h₂) where
  frobMatrix := Matrix.reindexAlgEquiv S S finProdFinEquiv (M₁.frobMatrix ⊗ₖ M₂.frobMatrix)
  verschiebungMatrix :=
    Matrix.reindexAlgEquiv S S finProdFinEquiv (M₁.verschiebungMatrix ⊗ₖ M₂.verschiebungMatrix)
  frob_mul_verschiebung := by
    rw [← map_mul, ← Matrix.mul_kronecker_mul, M₁.frob_mul_verschiebung,
      M₂.frob_mul_verschiebung, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      ← pow_add, Matrix.one_kronecker_one, map_smul, map_one]
  verschiebung_mul_frob := by
    rw [← map_mul, ← Matrix.mul_kronecker_mul, M₁.verschiebung_mul_frob,
      M₂.verschiebung_mul_frob, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      ← pow_add, Matrix.one_kronecker_one, map_smul, map_one]
/-- `tensorFreeEquiv` intertwines `TensorProduct.map` with `KisinModule.tensor`. -/
theorem KisinModule.tensorFreeEquiv_linFrob {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂ :
    KisinModule S φ E d₂ h₂) : (tensorFreeEquiv S d₁ d₂).toLinearMap.comp (TensorProduct.map
    M₁.linFrob M₂.linFrob) = (M₁.tensor M₂).linFrob.comp (tensorFreeEquiv S d₁ d₂).toLinearMap := by
  apply ((Pi.basisFun S (Fin d₁)).tensorProduct (Pi.basisFun S (Fin d₂))).ext
  rintro ⟨i, j⟩
  have hsingle : tensorFreeEquiv S d₁ d₂
      (((Pi.basisFun S (Fin d₁)).tensorProduct (Pi.basisFun S (Fin d₂))) (i, j)) =
      Pi.single (finProdFinEquiv (i, j)) 1 := funext fun k ↦ by
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
    by_cases ha : i = a
    · subst ha
      by_cases hb : j = b
      · subst hb
        simp [tensorFreeEquiv]
      · have hne : finProdFinEquiv (i, b) ≠ finProdFinEquiv (i, j) :=
          fun h ↦ hb (Prod.ext_iff.mp (finProdFinEquiv.injective h.symm)).2
        rw [Pi.single_eq_of_ne hne]
        simp [tensorFreeEquiv, Pi.single_eq_of_ne (Ne.symm hb)]
    · have hne : finProdFinEquiv (a, b) ≠ finProdFinEquiv (i, j) :=
        fun h ↦ ha (Prod.ext_iff.mp (finProdFinEquiv.injective h.symm)).1
      rw [Pi.single_eq_of_ne hne]
      simp [tensorFreeEquiv, Pi.single_eq_of_ne (Ne.symm ha)]
  ext k
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hsingle, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul]
  dsimp [tensorFreeEquiv]
  rw [Equiv.symm_apply_apply, Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [Pi.basisFun_apply, Pi.basisFun_repr, Matrix.mulVec_single_one, smul_eq_mul]
  change M₂.frobMatrix.col j r₂ * M₁.frobMatrix.col i r₁ =
    ((Matrix.reindexAlgEquiv S S finProdFinEquiv
      (M₁.frobMatrix ⊗ₖ M₂.frobMatrix)).col (finProdFinEquiv (i, j))) (finProdFinEquiv (r₁, r₂))
  simp [Matrix.coe_reindexAlgEquiv, Matrix.kroneckerMap_apply, mul_comm]
/-- Breuil-Kisin twist $M(r)$, multiplying `frobMatrix` by $E^r$ and shifting height to $h + r$. -/
def KisinModule.twist {d h : ℕ} (M : KisinModule S φ E d h) (r : ℕ) : KisinModule S φ E d (h + r)
    where
  frobMatrix := (E ^ r) • M.frobMatrix
  verschiebungMatrix := M.verschiebungMatrix
  frob_mul_verschiebung := by
    rw [Matrix.smul_mul, M.frob_mul_verschiebung, smul_smul, ← pow_add, add_comm r h]
  verschiebung_mul_frob := by
    rw [Matrix.mul_smul, M.verschiebung_mul_frob, smul_smul, ← pow_add, add_comm r h]
/-- Functorial action of Breuil-Kisin twist $M \mapsto M(r)$ on morphisms. -/
def KisinHom.twist {d₁ h₁ d₂ h₂ : ℕ} {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule S φ E d₂ h₂}
    (f : KisinHom M₁ M₂) (r : ℕ) : KisinHom (M₁.twist r) (M₂.twist r) where
  matrix := f.matrix
  comm_frob := by
    dsimp [KisinModule.twist]
    rw [Matrix.mul_smul, Matrix.smul_mul, f.comm_frob]
private lemma diagonal_const_eq_smul_one (c : S) (d : ℕ) : Matrix.diagonal (fun _ : Fin d ↦ c) = c •
    (1 : Matrix (Fin d) (Fin d) S) :=
  Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
private lemma diag_frob_mul {d : ℕ} (h : ℕ) (u : Fin d → Sˣ) (r : Fin d → ℕ) (hr : ∀ i : Fin d, r i
    ≤ h) : Matrix.diagonal (fun i ↦ (u i : S) * E ^ r i) * Matrix.diagonal (fun i ↦ ((u i)⁻¹ : Sˣ) *
    E ^ (h - r i)) = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S) := by
  rw [Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin d ↦ ((u i : S) * E ^ r i) * (((u i)⁻¹ : Sˣ) * E ^ (h - r i))) =
      fun _ ↦ E ^ h := funext fun i ↦ by
    calc
      ((u i : S) * E ^ r i) * (((u i)⁻¹ : Sˣ) * E ^ (h - r i)) =
          ((u i : S) * ↑(u i)⁻¹) * (E ^ r i * E ^ (h - r i)) := by ring
      _ = E ^ h := by rw [Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_of_le (hr i)]
  rw [hdiag, diagonal_const_eq_smul_one]
/-- Diagonal rank-$d$ Breuil-Kisin module with units $u_i \in S^\times$ and $r_i \le h$. -/
def diagonalModule (φ : S →+* S) (E : S) {d : ℕ} (h : ℕ) (u : Fin d → Sˣ) (r : Fin d → ℕ) (hr : ∀ i
    : Fin d, r i ≤ h) : KisinModule S φ E d h where
  frobMatrix := Matrix.diagonal fun i ↦ (u i : S) * E ^ r i
  verschiebungMatrix := Matrix.diagonal fun i ↦ ((u i)⁻¹ : Sˣ) * E ^ (h - r i)
  frob_mul_verschiebung := by exact diag_frob_mul h u r hr
  verschiebung_mul_frob := by
    have hcomm : Matrix.diagonal (fun i ↦ ((u i)⁻¹ : Sˣ) * E ^ (h - r i)) *
        Matrix.diagonal (fun i ↦ (u i : S) * E ^ r i) =
        Matrix.diagonal (fun i ↦ (u i : S) * E ^ r i) *
          Matrix.diagonal (fun i ↦ ((u i)⁻¹ : Sˣ) * E ^ (h - r i)) := by
      simp [Matrix.diagonal_mul_diagonal, mul_comm]
    rw [hcomm, diag_frob_mul h u r hr]
end CommRingOps

/-- Over a domain, height $\le h$ iff $1 \otimes \varphi_M$ is injective and $E^h$ kills coker. -/
theorem exists_verschiebung_iff_coker_killed {S : Type*} [CommRing S] [IsDomain S] {E : S} (hE : E ≠
    0) (d h : ℕ) (A : Matrix (Fin d) (Fin d) S) : (∃ B : Matrix (Fin d) (Fin d) S, A * B = (E ^ h) •
    (1 : Matrix (Fin d) (Fin d) S) ∧ B * A = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S)) ↔
    Function.Injective (Matrix.toLin' A) ∧ ∀ q : (Fin d → S) ⧸ LinearMap.range (Matrix.toLin' A), (E
    ^ h) • q = 0 := by
  have hreg : IsRegular E :=
    ⟨fun _ _ hxy ↦ mul_left_cancel₀ hE hxy, fun _ _ hxy ↦ mul_right_cancel₀ hE hxy⟩
  rw [exists_verschiebung_iff_injective_and_le_range hreg d h A]
  refine and_congr_right fun _ ↦ ⟨fun hrange q ↦ ?_, fun hquot x ↦ ?_⟩
  · induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hrange x
  · have hq := hquot (Submodule.Quotient.mk x)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq

section DetCommRing
open scoped Kronecker
variable {S : Type*} [CommRing S] {φ : S →+* S} {E : S}
/-- On $\bigwedge^d_S (S^d)$, $1 \otimes \varphi_M$ scales top basis by $\det(A)$. -/
theorem exteriorPower_top_linFrob {d h : ℕ} (M : KisinModule S φ E d h) : exteriorPower.map d
    M.linFrob (exteriorPower.ιMulti S d (Pi.basisFun S (Fin d))) = M.frobMatrix.det •
    exteriorPower.ιMulti S d (Pi.basisFun S (Fin d)) := by
  let b := Pi.basisFun S (Fin d)
  apply (b.exteriorPower d).ext_elem
  intro s
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, exteriorPower.basis_repr_apply,
    exteriorPower.basis_repr_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMultiDual_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
  let g : Fin d → Fin d := fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm s j
  let P : Matrix (Fin d) (Fin d) S := Matrix.of fun i j ↦ (1 : Matrix (Fin d) (Fin d) S) (g j) i
  have hlhs : (Matrix.of fun i j ↦ b.coord (g j) (M.linFrob (b i))) = M.frobMatrixᵀ * P :=
    Matrix.ext fun _ _ ↦ by simp [b, P, KisinModule.linFrob_apply, Matrix.mul_apply,
      Matrix.one_apply]
  have hrhs : (Matrix.of fun i j ↦ b.coord (g j) (b i)) = P :=
    Matrix.ext fun _ _ ↦ by simp [b, P, Matrix.one_apply, Pi.single_apply]
  change (Matrix.of fun i j ↦ b.coord (g j) (M.linFrob (b i))).det =
    M.frobMatrix.det * (Matrix.of fun i j ↦ b.coord (g j) (b i)).det
  rw [hlhs, hrhs, Matrix.det_mul, Matrix.det_transpose]
/-- Determinant product $\det(A) \det(B) = E^{d h}$ and divisibility $\det(A) \mid E^{d h}$. -/
theorem KisinModule.det_frob_mul_and_dvd {d h : ℕ} (M : KisinModule S φ E d h) : M.frobMatrix.det *
    M.verschiebungMatrix.det = E ^ (d * h) ∧ M.frobMatrix.det ∣ E ^ (d * h) := by
  have hdet : M.frobMatrix.det * M.verschiebungMatrix.det = E ^ (d * h) := by
    rw [← Matrix.det_mul, M.frob_mul_verschiebung, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one, ← pow_mul, mul_comm h d]
  exact ⟨hdet, M.verschiebungMatrix.det, hdet.symm⟩
/-- Rank-1 determinant Breuil-Kisin module $\det(M)$ of height $d h$. -/
def KisinModule.detModule {d h : ℕ} (M : KisinModule S φ E d h) : KisinModule S φ E 1 (d * h) where
  frobMatrix := Matrix.of fun _ _ ↦ M.frobMatrix.det
  verschiebungMatrix := Matrix.of fun _ _ ↦ M.verschiebungMatrix.det
  frob_mul_verschiebung := Matrix.ext fun i j ↦ by
    fin_cases i
    fin_cases j
    simpa [Matrix.mul_apply, Matrix.one_apply] using M.det_frob_mul_and_dvd.1
  verschiebung_mul_frob := Matrix.ext fun i j ↦ by
    fin_cases i
    fin_cases j
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using M.det_frob_mul_and_dvd.1
/-- Semilinear conjugation determinant formulas for $U \in \mathrm{GL}_d(S)$. -/
theorem det_semilinearConj_formulas (φ : S →+* S) {d : ℕ} (A : Matrix (Fin d) (Fin d) S) (U :
    (Matrix (Fin d) (Fin d) S)ˣ) : (U⁻¹.val.map φ * A * U.val).det = φ U⁻¹.val.det * U.val.det *
    A.det ∧ (U⁻¹.val * A * U.val.map φ).det = U⁻¹.val.det * φ U.val.det * A.det := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    ring
  · rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    ring
/-- Determinant of a block-triangular extension $0 \to M_1 \to M \to M_2 \to 0$. -/
theorem KisinModule.det_extensionModule {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂ :
    KisinModule S φ E d₂ h₂) (C : Matrix (Fin d₁) (Fin d₂) S) : (M₁.extensionModule M₂
    C).frobMatrix.det = M₁.frobMatrix.det * M₂.frobMatrix.det := by
  change (Matrix.reindexAlgEquiv S S finSumFinEquiv
    (Matrix.fromBlocks M₁.frobMatrix C 0 M₂.frobMatrix)).det = _
  rw [Matrix.det_reindexAlgEquiv, Matrix.det_fromBlocks_zero₂₁]
private lemma inv_unit_pow_mul {E : S} {w h : ℕ} (u₀ : Sˣ) (hw : w ≤ h) : (u₀⁻¹.val * E ^ (h - w)) *
    ((u₀ : S) * E ^ w) = E ^ h := by
  calc
    (u₀⁻¹.val * E ^ (h - w)) * ((u₀ : S) * E ^ w) =
        (u₀⁻¹.val * u₀.val) * (E ^ (h - w) * E ^ w) := by ring
    _ = E ^ h := by rw [Units.inv_mul, one_mul, ← pow_add, Nat.sub_add_cancel hw]
/-- Cramer adjugate converse: $\det(A) = u_0 E^w$ ($w \le h$) implies height $\le h$. -/
def kisinModuleOfDetEqUnitMulPow (φ : S →+* S) {E : S} {d w h : ℕ} (A : Matrix (Fin d) (Fin d) S)
    (u₀ : Sˣ) (hw : w ≤ h) (hdet : A.det = (u₀ : S) * E ^ w) : KisinModule S φ E d h where
  frobMatrix := A
  verschiebungMatrix := (u₀⁻¹.val * E ^ (h - w)) • A.adjugate
  frob_mul_verschiebung := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, hdet, smul_smul, inv_unit_pow_mul u₀ hw]
  verschiebung_mul_frob := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, hdet, smul_smul, inv_unit_pow_mul u₀ hw]
end DetCommRing

section DetDomain
open scoped Kronecker
variable {S : Type*} [CommRing S] [IsDomain S] {φ : S →+* S} {E : S}
private lemma exists_unit_mul_pow_of_dvd_prime_pow (hE : Prime E) :
    ∀ (N : ℕ) {a : S}, a ∣ E ^ N → ∃ w : ℕ, ∃ u₀ : Sˣ, w ≤ N ∧ a = (u₀ : S) * E ^ w
  | 0, a, ⟨b, hab⟩ => by
    rw [pow_zero] at hab
    exact ⟨0, Units.mkOfMulEqOne a b hab.symm, le_rfl, by simp⟩
  | N + 1, a, ⟨b, hab⟩ => by
    rw [pow_succ'] at hab
    rcases hE.dvd_or_dvd ⟨E ^ N, hab.symm⟩ with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · have hab' : E * (a' * b) = E * E ^ N := by rw [← mul_assoc, hab]
      rcases exists_unit_mul_pow_of_dvd_prime_pow hE N
          ⟨b, (mul_left_cancel₀ hE.ne_zero hab').symm⟩ with ⟨w, u₀, hw, rfl⟩
      refine ⟨w + 1, u₀, Nat.succ_le_succ hw, ?_⟩
      rw [pow_succ']
      ring
    · have hab' : E * (a * b') = E * E ^ N := by
        calc
          E * (a * b') = a * (E * b') := by ring
          _ = E * E ^ N := hab.symm
      rcases exists_unit_mul_pow_of_dvd_prime_pow hE N
          ⟨b', (mul_left_cancel₀ hE.ne_zero hab').symm⟩ with ⟨w, u₀, hw, rfl⟩
      exact ⟨w, u₀, Nat.le_succ_of_le hw, rfl⟩
private lemma le_of_unit_mul_prime_pow_eq (hE : Prime E) {w₁ w₂ : ℕ} {u₁ u₂ : Sˣ} (heq : (u₁ : S) *
    E ^ w₁ = (u₂ : S) * E ^ w₂) : w₂ ≤ w₁ := by
  by_contra hnotle
  have hsplit : E ^ w₂ = E ^ w₁ * (E * E ^ (w₂ - w₁ - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hmul : E ^ w₁ * (u₁ : S) = E ^ w₁ * (E * ((u₂ : S) * E ^ (w₂ - w₁ - 1))) := by
    calc
      E ^ w₁ * (u₁ : S) = (u₂ : S) * E ^ w₂ := (mul_comm _ _).trans heq
      _ = E ^ w₁ * (E * ((u₂ : S) * E ^ (w₂ - w₁ - 1))) := by
        rw [hsplit]
        ring
  have hu₁ : (u₁ : S) = E * ((u₂ : S) * E ^ (w₂ - w₁ - 1)) :=
    mul_left_cancel₀ (pow_ne_zero w₁ hE.ne_zero) hmul
  exact hE.not_isUnit (isUnit_of_dvd_unit ⟨(u₂ : S) * E ^ (w₂ - w₁ - 1), hu₁⟩ u₁.isUnit)
/-- Uniqueness of the prime-power exponent $w$ in $a = u_0 E^w$ ($u_0 \in S^\times$). -/
theorem eq_of_unit_mul_prime_pow_eq (hE : Prime E) {w₁ w₂ : ℕ} {u₁ u₂ : Sˣ} (heq : (u₁ : S) * E ^ w₁
    = (u₂ : S) * E ^ w₂) : w₁ = w₂ :=
  le_antisymm (le_of_unit_mul_prime_pow_eq hE heq.symm) (le_of_unit_mul_prime_pow_eq hE heq)
/-- Determinant Height Factorization $\det(A) = u_0 E^w$ with $u_0 \in S^\times$ and $w \le d h$. -/
theorem KisinModule.exists_unit_mul_pow_det {d h : ℕ} (M : KisinModule S φ E d h) (hE : Prime E) : ∃
    w : ℕ, ∃ u₀ : Sˣ, w ≤ d * h ∧ M.frobMatrix.det = (u₀ : S) * E ^ w :=
  exists_unit_mul_pow_of_dvd_prime_pow hE (d * h) M.det_frob_mul_and_dvd.2
/-- Total determinant $E$-weight $w(M) \in \mathbb{N}$ of a Breuil-Kisin module. -/
noncomputable def detWeight {d h : ℕ} (M : KisinModule S φ E d h) (hE : Prime E) : ℕ :=
  Classical.choose (M.exists_unit_mul_pow_det hE)
/-- Defining specification of `detWeight`: $w(M) \le d h$ and $\det(A) = u_0 E^{w(M)}$. -/
theorem detWeight_spec {d h : ℕ} (M : KisinModule S φ E d h) (hE : Prime E) : detWeight M hE ≤ d * h
    ∧ ∃ u₀ : Sˣ, M.frobMatrix.det = (u₀ : S) * E ^ detWeight M hE :=
  let ⟨u₀, hw, hdet⟩ := Classical.choose_spec (M.exists_unit_mul_pow_det hE)
  ⟨hw, u₀, hdet⟩
/-- Unique characterization of `detWeight` from $\det(A) = u_0 E^w$. -/
theorem detWeight_eq_of_det_eq {d h : ℕ} (M : KisinModule S φ E d h) (hE : Prime E) {w : ℕ} {u₀ :
    Sˣ} (hdet : M.frobMatrix.det = (u₀ : S) * E ^ w) : detWeight M hE = w := by
  rcases (detWeight_spec M hE).2 with ⟨_, hu₁⟩
  exact eq_of_unit_mul_prime_pow_eq hE (hu₁.symm.trans hdet)
/-- Invariance of `detWeight` under change of $S$-basis $U \in \mathrm{GL}_d(S)$. -/
theorem detWeight_changeBasis {d h : ℕ} (M : KisinModule S φ E d h) (U : (Matrix (Fin d) (Fin d)
    S)ˣ) (hE : Prime E) : detWeight (M.changeBasis U) hE = detWeight M hE := by
  rcases (detWeight_spec M hE).2 with ⟨u₀, hu₀⟩
  let uU : Sˣ := Units.map Matrix.detMonoidHom U
  let uφU : Sˣ := Units.map φ.toMonoidHom uU
  have huU_inv : (uU⁻¹ : Sˣ).val = U⁻¹.val.det := rfl
  have huφU_val : uφU.val = φ U.val.det := rfl
  apply detWeight_eq_of_det_eq (M.changeBasis U) hE (u₀ := uU⁻¹ * uφU * u₀)
  dsimp [KisinModule.changeBasis]
  rw [(det_semilinearConj_formulas φ M.frobMatrix U).2, hu₀]
  change U⁻¹.val.det * φ U.val.det * (u₀.val * E ^ detWeight M hE) =
    ((uU⁻¹ : Sˣ).val * uφU.val * u₀.val) * E ^ detWeight M hE
  rw [huU_inv, huφU_val]
  ring
/-- Additivity of `detWeight` along block-triangular extensions and direct sums. -/
theorem detWeight_extension_and_directSum {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂ :
    KisinModule S φ E d₂ h₂) (C : Matrix (Fin d₁) (Fin d₂) S) (hE : Prime E) : detWeight
    (M₁.extensionModule M₂ C) hE = detWeight M₁ hE + detWeight M₂ hE ∧ detWeight (M₁.directSum M₂)
    hE = detWeight M₁ hE + detWeight M₂ hE := by
  rcases (detWeight_spec M₁ hE).2 with ⟨u₁, hu₁⟩
  rcases (detWeight_spec M₂ hE).2 with ⟨u₂, hu₂⟩
  refine ⟨detWeight_eq_of_det_eq _ hE (u₀ := u₁ * u₂) ?_,
    detWeight_eq_of_det_eq _ hE (u₀ := u₁ * u₂) ?_⟩
  · rw [M₁.det_extensionModule M₂ C, hu₁, hu₂, Units.val_mul, pow_add]
    ring
  · change (Matrix.reindexAlgEquiv S S finSumFinEquiv
      (Matrix.fromBlocks M₁.frobMatrix 0 0 M₂.frobMatrix)).det = _
    rw [Matrix.det_reindexAlgEquiv, Matrix.det_fromBlocks_zero₂₁, hu₁, hu₂, Units.val_mul, pow_add]
    ring
/-- Tensor-product determinant weight formula $w(M_1 \otimes_S M_2) = d_1 w(M_2) + d_2 w(M_1)$. -/
theorem detWeight_tensor {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂ : KisinModule S φ E d₂
    h₂) (hE : Prime E) : detWeight (M₁.tensor M₂) hE = d₁ * detWeight M₂ hE + d₂ * detWeight M₁ hE
    := by
  rcases (detWeight_spec M₁ hE).2 with ⟨u₁, hu₁⟩
  rcases (detWeight_spec M₂ hE).2 with ⟨u₂, hu₂⟩
  apply detWeight_eq_of_det_eq (M₁.tensor M₂) hE (u₀ := u₁ ^ d₂ * u₂ ^ d₁)
  change (Matrix.reindexAlgEquiv S S finProdFinEquiv (M₁.frobMatrix ⊗ₖ M₂.frobMatrix)).det = _
  rw [Matrix.det_reindexAlgEquiv, Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin, hu₁,
    hu₂, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, pow_add]
  ring_nf
/-- Determinant weight of twists $M(t)$ and diagonal modules $\mathrm{diag}(u_i E^{r_i})$. -/
theorem detWeight_twist_and_diagonal {d h : ℕ} (M : KisinModule S φ E d h) (t : ℕ) (u : Fin d → Sˣ)
    (r : Fin d → ℕ) (hr : ∀ i : Fin d, r i ≤ h) (hE : Prime E) : detWeight (M.twist t) hE =
    detWeight M hE + d * t ∧ detWeight (diagonalModule φ E h u r hr) hE = ∑ i : Fin d, r i := by
  rcases (detWeight_spec M hE).2 with ⟨u₀, hu₀⟩
  refine ⟨detWeight_eq_of_det_eq _ hE (u₀ := u₀) ?_,
    detWeight_eq_of_det_eq _ hE (u₀ := ∏ i : Fin d, u i) ?_⟩
  · dsimp [KisinModule.twist]
    rw [Matrix.det_smul, Fintype.card_fin, hu₀, ← pow_mul, mul_comm t d, pow_add]
    ring
  · dsimp [diagonalModule]
    have hprod : (∏ i : Fin d, (u i : S)) = ((∏ i : Fin d, u i : Sˣ) : S) :=
      (map_prod (Units.coeHom S) u Finset.univ).symm
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, hprod, Finset.prod_pow_eq_pow_sum]
/-- Complete Determinant Criterion for Finite $E$-Height over an integral domain with prime $E$. -/
theorem exists_verschiebung_iff_det_eq_unit_mul_pow (hE : Prime E) {d : ℕ} (A : Matrix (Fin d)
    (Fin d) S) : (∃ h : ℕ, ∃ B : Matrix (Fin d) (Fin d) S, A * B = (E ^ h) • (1 : Matrix (Fin d)
    (Fin d) S) ∧ B * A = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S)) ↔ ∃ w : ℕ, ∃ u₀ : Sˣ, A.det = (u₀
    : S) * E ^ w := by
  refine ⟨fun ⟨h, B, hAB, hBA⟩ ↦ ?_, fun ⟨w, u₀, hdet⟩ ↦ ?_⟩
  · rcases (KisinModule.mk A B hAB hBA (φ := RingHom.id S)).exists_unit_mul_pow_det hE with
      ⟨w, u₀, _, hdet⟩
    exact ⟨w, u₀, hdet⟩
  · let M := kisinModuleOfDetEqUnitMulPow (RingHom.id S) A u₀ le_rfl hdet
    exact ⟨w, M.verschiebungMatrix, M.frob_mul_verschiebung, M.verschiebung_mul_frob⟩
end DetDomain

/-- The $S$-submodule $E^i S^d \subseteq S^d$ of vectors divisible coordinatewise by $E^i$. -/
def powSubmodule (S : Type*) [CommRing S] (E : S) (d i : ℕ) : Submodule S (Fin d → S) :=
  LinearMap.range ((E ^ i) • (LinearMap.id : (Fin d → S) →ₗ[S] (Fin d → S)))

section FilCommRing
variable {S : Type*} [CommRing S] {φ : S →+* S} {E : S}
/-- Coordinatewise divisibility characterization of membership in `powSubmodule`. -/
@[scoped simp] lemma mem_powSubmodule_iff {d i : ℕ} {v : Fin d → S} : v ∈ powSubmodule S E d i ↔ ∀ k
    : Fin d, E ^ i ∣ v k := by
  rw [powSubmodule, LinearMap.mem_range]
  exact ⟨fun ⟨w, hw⟩ k ↦ ⟨w k, congrFun hw.symm k⟩, fun hdvd ↦ ⟨fun k ↦ Classical.choose (hdvd k),
    funext fun k ↦ (Classical.choose_spec (hdvd k)).symm⟩⟩
/-- The decreasing Kisin filtration $\mathrm{Fil}^i(\varphi^* M)$ on $\varphi^* M = S^d$. -/
def KisinModule.kisinFil {d h : ℕ} (M : KisinModule S φ E d h) (i : ℕ) :
    Submodule S (Fin d → S) := (powSubmodule S E d i).comap M.linFrob
/-- Coordinatewise membership criterion for `KisinModule.kisinFil`. -/
@[scoped simp] lemma KisinModule.mem_kisinFil_iff {d h : ℕ} (M : KisinModule S φ E d h) {i : ℕ} {x :
    Fin d → S} : x ∈ M.kisinFil i ↔ ∀ k : Fin d, E ^ i ∣ M.linFrob x k := by
  simp [KisinModule.kisinFil]
/-- Vector criterion $x \in \mathrm{Fil}^i \iff \exists y, (1 \otimes \varphi_M)(x) = E^i y$. -/
lemma KisinModule.mem_kisinFil_iff_exists {d h : ℕ} (M : KisinModule S φ E d h) {i : ℕ} {x : Fin d →
    S} : x ∈ M.kisinFil i ↔ ∃ y : Fin d → S, M.linFrob x = (E ^ i) • y := by
  rw [M.mem_kisinFil_iff]
  exact ⟨fun hdvd ↦ ⟨fun k ↦ Classical.choose (hdvd k),
    funext fun k ↦ Classical.choose_spec (hdvd k)⟩, fun ⟨y, hy⟩ k ↦ ⟨y k, congrFun hy k⟩⟩
/-- Exhaustiveness $\mathrm{Fil}^0(\varphi^* M) = \varphi^* M$. -/
@[scoped simp] lemma KisinModule.kisinFil_zero {d h : ℕ} (M : KisinModule S φ E d h) :
    M.kisinFil 0 = ⊤ := Submodule.ext fun _ ↦ by simp
/-- Decreasing step $\mathrm{Fil}^{i + 1} \subseteq \mathrm{Fil}^i$ and `Antitone` property. -/
theorem KisinModule.kisinFil_antitone {d h : ℕ} (M : KisinModule S φ E d h) : (∀ i : ℕ, M.kisinFil
    (i + 1) ≤ M.kisinFil i) ∧ Antitone M.kisinFil := by
  have hsucc : ∀ i : ℕ, M.kisinFil (i + 1) ≤ M.kisinFil i := fun i x hx ↦ by
    rw [M.mem_kisinFil_iff] at hx ⊢
    exact fun k ↦ let ⟨c, hc⟩ := hx k
      ⟨E * c, by rw [hc, pow_succ, mul_assoc]⟩
  exact ⟨hsucc, antitone_nat_of_succ_le hsucc⟩
/-- $E$-shift on `kisinFil` and inclusion `powSubmodule S E d i ≤ M.kisinFil i`. -/
theorem KisinModule.smul_kisinFil_and_powSubmodule_le {d h : ℕ} (M : KisinModule S φ E d h) (i : ℕ)
    : (M.kisinFil i).map (E • (LinearMap.id : (Fin d → S) →ₗ[S] (Fin d → S))) ≤ M.kisinFil (i + 1) ∧
    powSubmodule S E d i ≤ M.kisinFil i := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, M.mem_kisinFil_iff] at hx
    rw [M.mem_kisinFil_iff]
    intro k
    rcases hx k with ⟨c, hc⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨c, by rw [hc, pow_succ', mul_assoc]⟩
  · rcases hx with ⟨z, rfl⟩
    exact M.mem_kisinFil_iff_exists.mpr ⟨M.linFrob z, by simp⟩
/-- When $E$ is regular, $\mathrm{Fil}^h(\varphi^* M) = \mathrm{im}(\psi_M)$. -/
theorem KisinModule.kisinFil_height_eq_range_verschiebung {d h : ℕ} (M : KisinModule S φ E d h) (hE
    : IsRegular E) : M.kisinFil h = LinearMap.range M.linVerschiebung := by
  ext x
  rw [M.mem_kisinFil_iff_exists, LinearMap.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, M.linFrob_injective hE ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, hy ▸ LinearMap.congr_fun M.linFrob_comp_linVerschiebung y⟩⟩
  rw [hy]
  exact LinearMap.congr_fun M.linFrob_comp_linVerschiebung y
/-- Saturation above height $h$: $\mathrm{Fil}^i(\varphi^* M) = E^{i - h} \mathrm{Fil}^h$. -/
theorem KisinModule.kisinFil_eq_smul_of_ge {d h : ℕ} (M : KisinModule S φ E d h) (hE : IsRegular E)
    {i : ℕ} (hi : h ≤ i) : M.kisinFil i = (M.kisinFil h).map ((E ^ (i - h)) • (LinearMap.id : (Fin d
    → S) →ₗ[S] (Fin d → S))) := by
  apply le_antisymm
  · intro x hx
    rcases M.mem_kisinFil_iff_exists.mp hx with ⟨y, hy⟩
    have hfy : M.linFrob (M.linVerschiebung y) = (E ^ h) • y :=
      LinearMap.congr_fun M.linFrob_comp_linVerschiebung y
    refine ⟨M.linVerschiebung y, ?_, M.linFrob_injective hE ?_⟩
    · rw [M.kisinFil_height_eq_range_verschiebung hE]
      exact ⟨y, rfl⟩
    · simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      rw [hfy, smul_smul, ← pow_add, Nat.sub_add_cancel hi, hy]
  · rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, M.mem_kisinFil_iff_exists] at hz
    rcases hz with ⟨y, hy⟩
    rw [M.mem_kisinFil_iff_exists]
    exact ⟨y, by simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, hy, smul_smul,
      ← pow_add, Nat.sub_add_cancel hi]⟩
/-- Krull separatedness: $\bigcap_n (E^n) = \{0\}$ gives $\bigcap_i \mathrm{Fil}^i = \bot$. -/
theorem KisinModule.iInf_kisinFil_eq_bot {d h : ℕ} (M : KisinModule S φ E d h) (hE : IsRegular E)
    (hsep : ∀ s : S, (∀ n : ℕ, E ^ n ∣ s) → s = 0) : (⨅ i : ℕ, M.kisinFil i) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  have hfrob : M.linFrob x = 0 := funext fun k ↦
    hsep (M.linFrob x k) fun n ↦ (M.mem_kisinFil_iff.mp (hx n)) k
  exact M.linFrob_injective hE (hfrob.trans (map_zero M.linFrob).symm)
/-- Functoriality of Kisin filtration: $\varphi^* f(\mathrm{Fil}^i) \subseteq \mathrm{Fil}^i$. -/
theorem KisinHom.map_kisinFil_le {d₁ h₁ d₂ h₂ : ℕ} {M₁ : KisinModule S φ E d₁ h₁} {M₂ : KisinModule
    S φ E d₂ h₂} (f : KisinHom M₁ M₂) (i : ℕ) : (M₁.kisinFil i).map f.pullbackLin ≤ M₂.kisinFil i :=
    by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, M₁.mem_kisinFil_iff_exists] at hx
  rcases hx with ⟨y, hy⟩
  rw [M₂.mem_kisinFil_iff_exists]
  have hcomm := LinearMap.congr_fun f.linFrob_comp_pullbackLin x
  dsimp at hcomm
  exact ⟨f.toLin y, by rw [hcomm, hy, map_smul]⟩
/-- Compatibility of the Kisin filtration with direct sums $M_1 \oplus M_2$. -/
theorem KisinModule.mem_kisinFil_directSum_iff {d₁ h₁ d₂ h₂ : ℕ} (M₁ : KisinModule S φ E d₁ h₁) (M₂
    : KisinModule S φ E d₂ h₂) (i : ℕ) (x : Fin (d₁ + d₂) → S) : x ∈ (M₁.directSum M₂).kisinFil i ↔
    (fun j ↦ x (finSumFinEquiv (Sum.inl j))) ∈ M₁.kisinFil i ∧ (fun j ↦ x (finSumFinEquiv (Sum.inr
    j))) ∈ M₂.kisinFil i := by
  rw [(M₁.directSum M₂).mem_kisinFil_iff, M₁.mem_kisinFil_iff, M₂.mem_kisinFil_iff]
  have hinl : ∀ k₁ : Fin d₁, (M₁.directSum M₂).linFrob x (finSumFinEquiv (Sum.inl k₁)) =
      M₁.linFrob (fun j ↦ x (finSumFinEquiv (Sum.inl j))) k₁ := fun k₁ ↦ by
    simp [KisinModule.directSum, KisinModule.linFrob, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  have hinr : ∀ k₂ : Fin d₂, (M₁.directSum M₂).linFrob x (finSumFinEquiv (Sum.inr k₂)) =
      M₂.linFrob (fun j ↦ x (finSumFinEquiv (Sum.inr j))) k₂ := fun k₂ ↦ by
    simp [KisinModule.directSum, KisinModule.linFrob, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  refine ⟨fun hall ↦ ⟨fun k₁ ↦ hinl k₁ ▸ hall _, fun k₂ ↦ hinr k₂ ▸ hall _⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  obtain ⟨k₁ | k₂, rfl⟩ := finSumFinEquiv.surjective k
  · exact hinl k₁ ▸ h₁ k₁
  · exact hinr k₂ ▸ h₂ k₂
/-- Induced Hodge-Tate filtration on $\varphi^* M / E \varphi^* M = S^d / E S^d$. -/
def KisinModule.hodgeTateFil {d h : ℕ} (M : KisinModule S φ E d h) (i : ℕ) : Submodule S ((Fin d →
    S) ⧸ powSubmodule S E d 1) :=
  (M.kisinFil i).map (powSubmodule S E d 1).mkQ
/-- Exhaustiveness $\mathrm{Fil}^0_{\mathrm{HT}} = \top$, antitonicity, and vanishing above $h$. -/
theorem KisinModule.hodgeTateFil_properties {d h : ℕ} (M : KisinModule S φ E d h) (hE : IsRegular E)
    : M.hodgeTateFil 0 = ⊤ ∧ Antitone M.hodgeTateFil ∧ ∀ i : ℕ, h < i → M.hodgeTateFil i = ⊥ := by
  refine ⟨by rw [KisinModule.hodgeTateFil, M.kisinFil_zero, Submodule.map_top, Submodule.range_mkQ],
    fun _ _ hij ↦ Submodule.map_mono (M.kisinFil_antitone.2 hij), fun i hi ↦ ?_⟩
  rw [KisinModule.hodgeTateFil, eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, M.kisinFil_eq_smul_of_ge hE (Nat.le_of_lt hi)] at hx
  rcases hx with ⟨z, _, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_powSubmodule_iff]
  intro k
  refine ⟨E ^ (i - h - 1) * z k, ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  calc
    E ^ (i - h) * z k = E ^ (1 + (i - h - 1)) * z k := by
      congr 2
      omega
    _ = E ^ 1 * (E ^ (i - h - 1) * z k) := by rw [pow_add, mul_assoc]
end FilCommRing

/-- Unconditional separatedness $\bigcap_i \mathrm{Fil}^i(\varphi^* M) = \bot$ over $R[u]$. -/
theorem EisensteinPoly.iInf_kisinFil_eq_bot {R : Type*} [CommRing R] [IsDomain R] {π : R} {e d h :
    ℕ} (P : EisensteinPoly R π e) {φ : Polynomial R →+* Polynomial R} (M : KisinModule (Polynomial
    R) φ P.poly d h) : (⨅ i : ℕ, M.kisinFil i) = ⊥ := by
  refine M.iInf_kisinFil_eq_bot (P.poly_pow_isRegular 1).1 fun f hf ↦ ?_
  by_contra hne
  have hndP : Polynomial.natDegree P.poly = e :=
    Polynomial.natDegree_eq_of_degree_eq_some P.degree_eq
  have hle : Polynomial.natDegree (P.poly ^ (Polynomial.natDegree f + 1)) ≤
      Polynomial.natDegree f :=
    Polynomial.natDegree_le_of_dvd (hf (Polynomial.natDegree f + 1)) hne
  rw [Polynomial.natDegree_pow, hndP] at hle
  have hgt : Polynomial.natDegree f < (Polynomial.natDegree f + 1) * e :=
    Nat.lt_of_lt_of_le (by omega : Polynomial.natDegree f < (Polynomial.natDegree f + 1) * 1)
      (Nat.mul_le_mul_left _ P.deg_pos)
  omega
/-- Exact coordinate description of `kisinFil` on a diagonal rank-$d$ Breuil-Kisin module. -/
theorem mem_kisinFil_diagonalModule_iff {S : Type*} [CommRing S] [IsDomain S] {φ : S →+* S} {E : S}
    {d h : ℕ} (u : Fin d → Sˣ) (r : Fin d → ℕ) (hr : ∀ k : Fin d, r k ≤ h) (hE : Prime E) (i : ℕ) (x
    : Fin d → S) : x ∈ (diagonalModule φ E h u r hr).kisinFil i ↔ ∀ k : Fin d, r k ≤ i → E ^ (i - r
    k) ∣ x k := by
  rw [(diagonalModule φ E h u r hr).mem_kisinFil_iff]
  refine forall_congr' fun k ↦ ?_
  have happly : (diagonalModule φ E h u r hr).linFrob x k = (u k : S) * E ^ r k * x k := by
    simp [diagonalModule, KisinModule.linFrob_apply, Matrix.mulVec_diagonal]
  rw [happly]
  by_cases hir : i ≤ r k
  · refine ⟨fun _ hri ↦ ?_, fun _ ↦ ⟨(u k : S) * E ^ (r k - i) * x k, ?_⟩⟩
    · rw [le_antisymm hir hri, Nat.sub_self, pow_zero]
      exact one_dvd _
    · calc
        (u k : S) * E ^ r k * x k = (u k : S) * (E ^ i * E ^ (r k - i)) * x k := by
          rw [← pow_add, Nat.add_sub_of_le hir]
        _ = E ^ i * ((u k : S) * E ^ (r k - i) * x k) := by ring
  · have hlt : r k < i := Nat.lt_of_not_ge hir
    have hri : r k ≤ i := Nat.le_of_lt hlt
    refine ⟨fun ⟨c, hc⟩ _ ↦ ?_, fun hdvd ↦ ?_⟩
    · have hmul : E ^ r k * ((u k : S) * x k) = E ^ r k * (E ^ (i - r k) * c) := by
        calc
          E ^ r k * ((u k : S) * x k) = (u k : S) * E ^ r k * x k := by ring
          _ = E ^ i * c := hc
          _ = E ^ r k * (E ^ (i - r k) * c) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hri]
      have hux : (u k : S) * x k = E ^ (i - r k) * c :=
        mul_left_cancel₀ (pow_ne_zero (r k) hE.ne_zero) hmul
      refine ⟨(u k)⁻¹.val * c, ?_⟩
      calc
        x k = (u k)⁻¹.val * ((u k : S) * x k) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = E ^ (i - r k) * ((u k)⁻¹.val * c) := by
          rw [hux]
          ring
    · rcases hdvd hri with ⟨c, hc⟩
      refine ⟨(u k : S) * c, ?_⟩
      calc
        (u k : S) * E ^ r k * x k = (u k : S) * (E ^ r k * E ^ (i - r k)) * c := by
          rw [hc]
          ring
        _ = E ^ i * ((u k : S) * c) := by
          rw [← pow_add, Nat.add_sub_of_le hri]
          ring
/-- Diagonal Hodge-Tate jumps: $\overline{e}_k \in \mathrm{Fil}^i_{\mathrm{HT}} \iff i \le r_k$. -/
theorem basis_mem_hodgeTateFil_diagonalModule_iff {S : Type*} [CommRing S] [IsDomain S] {φ : S →+*
    S} {E : S} {d h : ℕ} (u : Fin d → Sˣ) (r : Fin d → ℕ) (hr : ∀ k : Fin d, r k ≤ h) (hE : Prime E)
    (k : Fin d) (i : ℕ) : (powSubmodule S E d 1).mkQ (Pi.single k 1) ∈ (diagonalModule φ E h u r
    hr).hodgeTateFil i ↔ i ≤ r k := by
  refine ⟨fun ⟨x, hx, hmk⟩ ↦ ?_, fun hir ↦ ⟨Pi.single k 1, ?_, rfl⟩⟩
  · by_contra hnotle
    have hlt : r k < i := Nat.lt_of_not_ge hnotle
    rw [SetLike.mem_coe, mem_kisinFil_diagonalModule_iff u r hr hE i] at hx
    rcases hx k (Nat.le_of_lt hlt) with ⟨c, hc⟩
    have hE_xk : E ∣ x k := ⟨E ^ (i - r k - 1) * c, by
      calc
        x k = E ^ (1 + (i - r k - 1)) * c := by
          rw [hc]
          congr 2
          omega
        _ = E * (E ^ (i - r k - 1) * c) := by rw [pow_add, pow_one, mul_assoc]⟩
    have hdiff : x - Pi.single k 1 ∈ powSubmodule S E d 1 :=
      (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr hmk)
    have hE_diff : E ∣ x k - 1 := by simpa using (mem_powSubmodule_iff.mp hdiff) k
    have h1 : (1 : S) = x k - (x k - 1) := by ring
    exact hE.not_isUnit (isUnit_of_dvd_one (h1 ▸ dvd_sub hE_xk hE_diff))
  · rw [SetLike.mem_coe, mem_kisinFil_diagonalModule_iff u r hr hE i]
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [le_antisymm hir hj, Nat.sub_self, pow_zero]
      exact one_dvd _
    · rw [Pi.single_eq_of_ne hjk]
      exact dvd_zero _

section GroundProducersAndSharpness
private lemma mat2_ext {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := Matrix.ext fun i j ↦ by
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
private lemma diag_two_mul_id {S : Type*} [CommRing S] (c : S) : Matrix.diagonal ![1, c] *
    Matrix.diagonal ![c, 1] = c • (1 : Matrix (Fin 2) (Fin 2) S) ∧ Matrix.diagonal ![c, 1] *
    Matrix.diagonal ![1, c] = c • (1 : Matrix (Fin 2) (Fin 2) S) :=
  ⟨mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]),
    mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])⟩
/-- Parametric upper-triangular rank-2 Breuil-Kisin extension of height $1$. -/
def upperTriTwoModule {S : Type*} [CommRing S] (φ : S →+* S) (E c : S) : KisinModule S φ E 2 1 where
  frobMatrix := Matrix.of ![![1, c], ![0, E]]
  verschiebungMatrix := Matrix.of ![![E, -c], ![0, 1]]
  frob_mul_verschiebung := by
    exact mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  verschiebung_mul_frob := by
    refine mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two]) ?_
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero]
    ring
/-- Closed rank-2 non-diagonal upper-triangular Breuil-Kisin extension over $\mathbb{Z}[u]$. -/
noncomputable def rankTwoExtensionKisinZPoly : KisinModule (Polynomial ℤ) (polyFrobenius (RingHom.id
    ℤ) 2) quadEisensteinTwo.poly 2 1 :=
  upperTriTwoModule (polyFrobenius (RingHom.id ℤ) 2) quadEisensteinTwo.poly Polynomial.X
/-- Closed rank-2 split diagonal module $\mathrm{diag}(1, u^2 - 2)$ over $\mathbb{Z}[u]$. -/
noncomputable def rankTwoSplitKisinZPoly : KisinModule (Polynomial ℤ) (polyFrobenius (RingHom.id ℤ)
    2) quadEisensteinTwo.poly 2 1 where
  frobMatrix := Matrix.diagonal ![1, quadEisensteinTwo.poly]
  verschiebungMatrix := Matrix.diagonal ![quadEisensteinTwo.poly, 1]
  frob_mul_verschiebung := by simpa [pow_one] using (diag_two_mul_id quadEisensteinTwo.poly).1
  verschiebung_mul_frob := by simpa [pow_one] using (diag_two_mul_id quadEisensteinTwo.poly).2
/-- Closed rank-3 non-diagonal Breuil-Kisin module over $\mathbb{Z}\llbracket u \rrbracket$. -/
noncomputable def rankThreePowerSeriesKisinZ : KisinModule (PowerSeries ℤ) (bkFrobenius (RingHom.id
    ℤ) 3 (by norm_num)) cubicEisensteinThree.toPowerSeries 3 2 :=
  (upperTriTwoModule (bkFrobenius (RingHom.id ℤ) 3 (by norm_num))
      cubicEisensteinThree.toPowerSeries PowerSeries.X).directSum
    (diagonalModule (bkFrobenius (RingHom.id ℤ) 3 (by norm_num))
      cubicEisensteinThree.toPowerSeries (d := 1) 2 (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ le_rfl))
/-- Closed non-identity rank-$2 \to 2$ Breuil-Kisin subobject morphism over $\mathbb{Z}[u]$. -/
noncomputable def rankTwoSubobjectHomZPoly : KisinHom rankTwoSplitKisinZPoly
    rankTwoExtensionKisinZPoly where
  matrix := Matrix.of ![![1, 0], ![0, 0]]
  comm_frob := by
    exact mat2_ext
      (by simp [rankTwoSplitKisinZPoly, rankTwoExtensionKisinZPoly, upperTriTwoModule,
        Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [rankTwoSplitKisinZPoly, rankTwoExtensionKisinZPoly, upperTriTwoModule,
        Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [rankTwoSplitKisinZPoly, rankTwoExtensionKisinZPoly, upperTriTwoModule,
        Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [rankTwoSplitKisinZPoly, rankTwoExtensionKisinZPoly, upperTriTwoModule,
        Matrix.mul_apply, Fin.sum_univ_two])
/-- Closed non-identity rank-$2 \to 2$ Breuil-Kisin quotient morphism over $\mathbb{Z}[u]$. -/
noncomputable def rankTwoQuotientHomZPoly : KisinHom rankTwoExtensionKisinZPoly
    rankTwoSplitKisinZPoly where
  matrix := Matrix.of ![![0, 0], ![0, 1]]
  comm_frob := by
    exact mat2_ext
      (by simp [rankTwoSplitKisinZPoly, rankTwoExtensionKisinZPoly, upperTriTwoModule,
        Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [rankTwoSplitKisinZPoly, rankTwoExtensionKisinZPoly, upperTriTwoModule,
        Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [rankTwoSplitKisinZPoly, rankTwoExtensionKisinZPoly, upperTriTwoModule,
        Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [rankTwoSplitKisinZPoly, rankTwoExtensionKisinZPoly, upperTriTwoModule,
        Matrix.mul_apply, Fin.sum_univ_two])
/-- Closed non-identity rank-$3 \to 2$ projection over $\mathbb{Z}\llbracket u \rrbracket$. -/
noncomputable def rankThreeFirstSummandHomPowerSeriesZ : KisinHom rankThreePowerSeriesKisinZ
    (upperTriTwoModule (bkFrobenius (RingHom.id ℤ) 3 (by norm_num))
    cubicEisensteinThree.toPowerSeries PowerSeries.X) where
  matrix := Matrix.of fun i k ↦
    match (finSumFinEquiv (m := 2) (n := 1)).symm k with
    | Sum.inl i' => if i = i' then 1 else 0
    | Sum.inr _ => 0
  comm_frob := Matrix.ext fun i k ↦ by
    obtain ⟨j | j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 1)).surjective k
    · simp [rankThreePowerSeriesKisinZ, KisinModule.directSum, Matrix.mul_apply,
        ← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := 1)), Fintype.sum_sum_type, apply_ite]
    · simp [rankThreePowerSeriesKisinZ, KisinModule.directSum, Matrix.mul_apply,
        ← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := 1)), Fintype.sum_sum_type]
/-- Non-diagonality of `rankTwoExtensionKisinZPoly` and vanishing composite morphism. -/
theorem rankTwoExtension_nonDiag_and_exact : ¬ rankTwoExtensionKisinZPoly.frobMatrix.IsDiag ∧
    rankTwoSubobjectHomZPoly.matrix ≠ 0 ∧ rankTwoQuotientHomZPoly.matrix ≠ 0 ∧
    (rankTwoQuotientHomZPoly.comp rankTwoSubobjectHomZPoly).matrix = 0 := by
  refine ⟨fun hdiag ↦ ?_, fun hz ↦ ?_, fun hz ↦ ?_,
    mat2_ext (by simp [KisinHom.comp, rankTwoSubobjectHomZPoly, rankTwoQuotientHomZPoly])
      (by simp [KisinHom.comp, rankTwoSubobjectHomZPoly, rankTwoQuotientHomZPoly])
      (by simp [KisinHom.comp, rankTwoSubobjectHomZPoly, rankTwoQuotientHomZPoly])
      (by simp [KisinHom.comp, rankTwoSubobjectHomZPoly, rankTwoQuotientHomZPoly])⟩
  · have h01 : rankTwoExtensionKisinZPoly.frobMatrix 0 1 = 0 := hdiag (by decide)
    simp [rankTwoExtensionKisinZPoly, upperTriTwoModule] at h01
  · have h00 : rankTwoSubobjectHomZPoly.matrix 0 0 = 0 := congrFun (congrFun hz 0) 0
    norm_num [rankTwoSubobjectHomZPoly] at h00
  · have h11 : rankTwoQuotientHomZPoly.matrix 1 1 = 0 := congrFun (congrFun hz 1) 1
    norm_num [rankTwoQuotientHomZPoly] at h11
/-- Sharpness (a): if prime $\varpi \mid \det(A)$ and $\varpi \nmid E$, no finite height exists. -/
theorem no_finite_height_of_prime_dvd_det_not_dvd {S : Type*} [CommRing S] {E ϖ : S} {d : ℕ}
    {A : Matrix (Fin d) (Fin d) S} (hϖ : Prime ϖ) (hdvd : ϖ ∣ A.det) (hndvd : ¬ ϖ ∣ E) (h : ℕ) :
    ¬ ∃ B : Matrix (Fin d) (Fin d) S, A * B = (E ^ h) • (1 : Matrix (Fin d) (Fin d) S) := by
  rintro ⟨B, hAB⟩
  have hdet : A.det ∣ E ^ (d * h) := ⟨B.det, by
    rw [← Matrix.det_mul, hAB, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      ← pow_mul, mul_comm h d]⟩
  exact hndvd (hϖ.dvd_of_dvd_pow (dvd_trans hdvd hdet))
/-- Sharpness (a1)-(a2): $\mathrm{diag}(u, u^2 - 2)$ has no finite $(u^2 - 2)$-height. -/
theorem not_finite_height_diag_X_mul_eisenstein (h : ℕ) : (¬ ∃ B : Matrix (Fin 2) (Fin 2)
    (Polynomial ℤ), Matrix.diagonal ![Polynomial.X, quadEisensteinTwo.poly] * B =
    (quadEisensteinTwo.poly ^ h) • 1) ∧ ¬ ∃ B : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ),
    Matrix.diagonal ![PowerSeries.X, quadEisensteinTwo.toPowerSeries] * B =
    (quadEisensteinTwo.toPowerSeries ^ h) • 1 := by
  refine ⟨?_, ?_⟩
  · apply no_finite_height_of_prime_dvd_det_not_dvd Polynomial.prime_X
    · rw [Matrix.det_diagonal, Fin.prod_univ_two]
      exact dvd_mul_right _ _
    · rintro ⟨q, hq⟩
      have hc0 := congrArg (fun f : Polynomial ℤ ↦ f.coeff 0) hq
      simp [quadEisensteinTwo, pureEisensteinPoly] at hc0
  · apply no_finite_height_of_prime_dvd_det_not_dvd PowerSeries.prime_X
    · rw [Matrix.det_diagonal, Fin.prod_univ_two]
      exact dvd_mul_right _ _
    · rw [PowerSeries.X_dvd_iff, quadEisensteinTwo.constantCoeff_toPowerSeries]
      simp [quadEisensteinTwo, pureEisensteinPoly]
/-- Sharpness (b): $\mathrm{diag}(1, E^h)$ has height $h$ and fails height $h - 1$ ($h \ge 1$). -/
theorem sharp_height_diag_one_pow {S : Type*} [CommRing S] [IsDomain S] {E : S} (hE0 : E ≠ 0)
    (hEunit : ¬ IsUnit E) {h : ℕ} (hh : 1 ≤ h) : (∃ B : Matrix (Fin 2) (Fin 2) S, Matrix.diagonal
    ![1, E ^ h] * B = (E ^ h) • 1 ∧ B * Matrix.diagonal ![1, E ^ h] = (E ^ h) • 1) ∧ (E ^ (h - 1)) •
    Pi.single 1 (1 : S) ∉ LinearMap.range (Matrix.toLin' (Matrix.diagonal ![1, E ^ h])) ∧ ¬ ∃ B :
    Matrix (Fin 2) (Fin 2) S, Matrix.diagonal ![1, E ^ h] * B = (E ^ (h - 1)) • 1 := by
  have hnotmem : (E ^ (h - 1)) • Pi.single 1 (1 : S) ∉
      LinearMap.range (Matrix.toLin' (Matrix.diagonal ![1, E ^ h])) := by
    rintro ⟨v, hv⟩
    have hv1 : E ^ h * v 1 = E ^ (h - 1) := by
      simpa [Matrix.toLin'_apply, Matrix.mulVec_diagonal] using congrFun hv 1
    have hmul : E ^ (h - 1) * (E * v 1) = E ^ (h - 1) * 1 := by
      calc
        E ^ (h - 1) * (E * v 1) = E ^ (h - 1 + 1) * v 1 := by rw [pow_add, pow_one, mul_assoc]
        _ = E ^ (h - 1) * 1 := by rw [Nat.sub_add_cancel hh, hv1, mul_one]
    have hunit1 : E * v 1 = 1 := mul_left_cancel₀ (pow_ne_zero (h - 1) hE0) hmul
    exact hEunit (isUnit_iff_exists_inv.mpr ⟨v 1, hunit1⟩)
  refine ⟨⟨Matrix.diagonal ![E ^ h, 1], diag_two_mul_id (E ^ h)⟩, hnotmem, fun ⟨B, hAB⟩ ↦
    hnotmem ⟨fun i ↦ B i 1, funext fun i ↦ ?_⟩⟩
  simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
    Pi.single_apply, eq_comm] using congrFun (congrFun hAB i) 1
/-- Closed height-$h$ sharpness over $\mathbb{Z}\llbracket u \rrbracket$ for $E(u) = u^2 - 2$. -/
theorem sharp_height_quadEisensteinTwo_powerSeries {h : ℕ} (hh : 1 ≤ h) : (∃ B : Matrix (Fin 2) (Fin
    2) (PowerSeries ℤ), Matrix.diagonal ![1, quadEisensteinTwo.toPowerSeries ^ h] * B =
    (quadEisensteinTwo.toPowerSeries ^ h) • 1 ∧ B * Matrix.diagonal ![1,
    quadEisensteinTwo.toPowerSeries ^ h] = (quadEisensteinTwo.toPowerSeries ^ h) • 1) ∧ ¬ ∃ B :
    Matrix (Fin 2) (Fin 2) (PowerSeries ℤ), Matrix.diagonal ![1, quadEisensteinTwo.toPowerSeries ^
    h] * B = (quadEisensteinTwo.toPowerSeries ^ (h - 1)) • 1 := by
  have hc0 : quadEisensteinTwo.poly.coeff 0 = -2 := by simp [quadEisensteinTwo, pureEisensteinPoly]
  have hne : quadEisensteinTwo.toPowerSeries ≠ 0 := fun hz ↦ by
    have hc := congrArg PowerSeries.constantCoeff hz
    rw [quadEisensteinTwo.constantCoeff_toPowerSeries, hc0, map_zero] at hc
    omega
  have hnunit : ¬ IsUnit quadEisensteinTwo.toPowerSeries := by
    rw [PowerSeries.isUnit_iff_constantCoeff, quadEisensteinTwo.constantCoeff_toPowerSeries, hc0]
    intro hu
    rcases Int.isUnit_iff.mp hu with h1 | hm1
    · omega
    · omega
  have hsharp := sharp_height_diag_one_pow hne hnunit hh
  exact ⟨hsharp.1, hsharp.2.2⟩

end GroundProducersAndSharpness

end FontaineTheory.KisinFiniteHeight
