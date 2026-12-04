module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Hankel Porteous Determinants, Unitriangular Twist Invariance, and Toeplitz Duality

This module develops the universal formal power-series algebra underlying the Thom–Porteous
determinantal formula over an arbitrary commutative ring $R$, corresponding to parts (a)–(b) of
Definition `\label{def:enum-porteous-determinant}` and the universal power-series identities of
Theorem:

1. **Expected determinantal codimension and Hankel Porteous determinants**
   (`\label{def:enum-porteous-determinant}` (a)–(b)): expected determinantal codimension
   $(e - r)(f - r)$ and its Grassmannian kernel-resolution identity $(e - r) f - (e - r) r$; signed
   integer-indexed power-series coefficient lookup `PowerSeries.coeffInt`; and the $p \times p$
   Hankel Porteous matrix `PowerSeries.porteousMatrix` and determinant `PowerSeries.porteousDet`,
   together with low-order formulas and ring-homomorphism functoriality.
2. **Universal unitriangular twist invariance** (`\label{thm:enum-porteous-twist-and-duality}` (a)):
   the explicit linear unit $1 + l X \in R\llbracket X \rrbracket^\times$ (`oneAddLinearUnit`), the
   zero-constant-term substitution series $X (1 + l X)^{-1}$ (`twistSubstSeries`), the
   $(p, q)$-twisted power series $\widetilde{Q}_l(X) = (1 + l X)^{q - p} Q(X / (1 + l X))$
   (`porteousTwist`), explicit upper-unitriangular matrices `porteousTwistLeft` and
   `porteousTwistRight`, the characteristic-free Vandermonde matrix factorization
   $M^{(p)}_q(\widetilde{Q}_l) = U_L(l) \, M^{(p)}_q(Q) \, U_R(l)$, and determinant twist
   invariance $\Delta^{(p)}_q(\widetilde{Q}_l) = \Delta^{(p)}_q(Q)$.
3. **Complementary Toeplitz duality** (`\label{thm:enum-porteous-twist-and-duality}` (b)): the
   dual-inverse formal power series $Q(-X)^{-1}$ (`dualInvSeries`) for $Q(0) = 1$ and the
   complementary Toeplitz block-elimination identity
   $\Delta^{(q)}_p(Q(-X)^{-1}) = \Delta^{(p)}_q(Q(X))$.

## Main declarations

* `AlgebraicGeometry.expectedDegeneracyCodim`,
  `AlgebraicGeometry.grassmannianResolutionCodim_eq_expectedDegeneracyCodim`,
  `AlgebraicGeometry.grassmannianResolutionCodim_nat_eq_expectedDegeneracyCodim`
* `PowerSeries.coeffInt`, `PowerSeries.porteousMatrix`, `PowerSeries.porteousDet`,
  `PowerSeries.map_porteousDet`
* `PowerSeries.oneAddLinearUnit`, `PowerSeries.twistSubstSeries`, `PowerSeries.porteousTwist`,
  `PowerSeries.porteousTwistLeft`, `PowerSeries.porteousTwistRight`,
  `PowerSeries.det_porteousTwistLeft`, `PowerSeries.det_porteousTwistRight`,
  `PowerSeries.porteousMatrix_porteousTwist`, `PowerSeries.porteousDet_porteousTwist`
* `PowerSeries.dualInvSeries`, `PowerSeries.porteousDet_dualInvSeries`,
  `PowerSeries.porteousDet_witness_nontrivial`
-/

public section

namespace AlgebraicGeometry

/-- Expected determinantal codimension `(e - r) * (f - r)` of the rank-at-most-`r` degeneracy locus
$D_r(\varphi)$ of a morphism $\varphi \colon \mathcal{E} \to \mathcal{F}$ between vector bundles of
ranks $e$ and $f$. -/
def expectedDegeneracyCodim (e f r : ℕ) : ℕ :=
  (e - r) * (f - r)

/-- Defining formula for `expectedDegeneracyCodim`. -/
lemma expectedDegeneracyCodim_def (e f r : ℕ) :
    expectedDegeneracyCodim e f r = (e - r) * (f - r) := by rfl

/-- Symmetry of the expected determinantal codimension under interchanging source and target bundle
ranks. -/
theorem expectedDegeneracyCodim_comm (e f r : ℕ) :
    expectedDegeneracyCodim e f r = expectedDegeneracyCodim f e r := by
  rw [expectedDegeneracyCodim_def, expectedDegeneracyCodim_def, Nat.mul_comm]

/-- When $r = e$, the expected determinantal codimension vanishes. -/
@[simp, grind =] lemma expectedDegeneracyCodim_self_left (e f : ℕ) :
    expectedDegeneracyCodim e f e = 0 := by
  simp [expectedDegeneracyCodim_def]

/-- When $r = f$, the expected determinantal codimension vanishes. -/
@[simp, grind =] lemma expectedDegeneracyCodim_self_right (e f : ℕ) :
    expectedDegeneracyCodim e f f = 0 := by
  simp [expectedDegeneracyCodim_def]

/-- Positivity of `expectedDegeneracyCodim e f r` iff $r < e$ and $r < f$. -/
@[simp, grind =] theorem expectedDegeneracyCodim_pos_iff {e f r : ℕ} :
    0 < expectedDegeneracyCodim e f r ↔ r < e ∧ r < f := by
  rw [expectedDegeneracyCodim_def]
  constructor
  · intro h
    exact ⟨Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_right h),
      Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_left h)⟩
  · rintro ⟨hre, hrf⟩
    exact Nat.mul_pos (Nat.sub_pos_of_lt hre) (Nat.sub_pos_of_lt hrf)

/-- Cast identity `(expectedDegeneracyCodim e f r : ℤ) = (e - r) * (f - r)` in the geometric range
$r \le e$ and $r \le f$. -/
theorem natCast_expectedDegeneracyCodim {e f r : ℕ} (hre : r ≤ e) (hrf : r ≤ f) :
    (expectedDegeneracyCodim e f r : ℤ) = ((e : ℤ) - (r : ℤ)) * ((f : ℤ) - (r : ℤ)) := by
  rw [expectedDegeneracyCodim_def, Nat.cast_mul, Nat.cast_sub hre, Nat.cast_sub hrf]

/-- Grassmannian kernel-subspace resolution identity in $\mathbb{Z}$: resolving $D_r(\varphi)$
inside $\mathrm{Gr}_{e - r}(\mathcal{E})$ cuts out a rank-$(e - r) f$ bundle over fibers of
relative dimension $(e - r) r$, giving net codimension $(e - r) f - (e - r) r = (e - r)(f - r)$
whenever $r \le f$. -/
theorem grassmannianResolutionCodim_eq_expectedDegeneracyCodim {e f r : ℕ} (hrf : r ≤ f) :
    (((e - r) * f : ℕ) : ℤ) - (((e - r) * r : ℕ) : ℤ) = (expectedDegeneracyCodim e f r : ℤ) := by
  rw [← Nat.cast_sub (Nat.mul_le_mul_left (e - r) hrf), ← Nat.mul_sub,
    expectedDegeneracyCodim_def]

/-- Natural-number Grassmannian resolution decomposition `(e - r) * f - (e - r) * r =
expectedDegeneracyCodim e f r`. -/
theorem grassmannianResolutionCodim_nat_eq_expectedDegeneracyCodim (e f r : ℕ) :
    (e - r) * f - (e - r) * r = expectedDegeneracyCodim e f r := by
  rw [expectedDegeneracyCodim_def, ← Nat.mul_sub]

end AlgebraicGeometry

namespace PowerSeries

section CoeffInt

variable {R : Type*} [Semiring R]

/-- Signed integer-indexed coefficient lookup $q_n \in R$ for a formal power series
$Q(X) = \sum_{n \ge 0} q_n X^n \in R\llbracket X \rrbracket$, equal to `PowerSeries.coeff n.toNat Q`
for $n \ge 0$ and $0$ for $n < 0$. -/
noncomputable def coeffInt (Q : R⟦X⟧) (n : ℤ) : R :=
  if 0 ≤ n then coeff n.toNat Q else 0

/-- Defining formula for `PowerSeries.coeffInt`. -/
lemma coeffInt_def (Q : R⟦X⟧) (n : ℤ) :
    Q.coeffInt n = if 0 ≤ n then coeff n.toNat Q else 0 := by rfl

/-- On nonnegative integers, `coeffInt` agrees with the usual power-series coefficient. -/
lemma coeffInt_of_nonneg (Q : R⟦X⟧) {n : ℤ} (hn : 0 ≤ n) :
    Q.coeffInt n = coeff n.toNat Q := by
  rw [coeffInt_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- On negative integers, `coeffInt` vanishes. -/
@[simp, grind =] lemma coeffInt_of_neg (Q : R⟦X⟧) {n : ℤ} (hn : n < 0) :
    Q.coeffInt n = 0 := by
  rw [coeffInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)]

/-- Evaluation of `coeffInt` on a natural-number cast `(n : ℤ)`. -/
@[simp, grind =] lemma coeffInt_natCast (Q : R⟦X⟧) (n : ℕ) :
    Q.coeffInt (n : ℤ) = coeff n Q := by
  rw [coeffInt_def, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg n) h, Int.toNat_natCast]

/-- The index-`0` signed coefficient of `Q` is `constantCoeff Q`. -/
@[simp, grind =] lemma coeffInt_zero_right (Q : R⟦X⟧) :
    Q.coeffInt 0 = constantCoeff Q := by
  rw [coeffInt_of_nonneg Q le_rfl, Int.toNat_zero, coeff_zero_eq_constantCoeff]

/-- All signed coefficients of the zero power series vanish. -/
@[simp, grind =] lemma coeffInt_zero_left (n : ℤ) :
    (0 : R⟦X⟧).coeffInt n = 0 := by
  simp [coeffInt_def]

/-- Signed coefficients of the unit power series `1`. -/
@[simp, grind =] lemma coeffInt_one (n : ℤ) :
    (1 : R⟦X⟧).coeffInt n = if n = 0 then 1 else 0 := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [coeffInt_natCast, coeff_one]
    simp
  · have hne : n ≠ 0 := by omega
    rw [coeffInt_of_neg _ (not_le.mp hn), ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Additivity of `coeffInt` in the power series argument. -/
@[simp, grind =] lemma coeffInt_add (Q₁ Q₂ : R⟦X⟧) (n : ℤ) :
    (Q₁ + Q₂).coeffInt n = Q₁.coeffInt n + Q₂.coeffInt n := by
  by_cases hn : 0 ≤ n <;> simp [coeffInt_def, hn]

/-- Compatibility of `coeffInt` with mapping coefficients along a ring homomorphism `φ`. -/
@[simp, grind =] lemma coeffInt_map {S : Type*} [Semiring S] (φ : R →+* S) (Q : R⟦X⟧) (n : ℤ) :
    (Q.map φ).coeffInt n = φ (Q.coeffInt n) := by
  by_cases hn : 0 ≤ n <;> simp [coeffInt_def, hn]

end CoeffInt

section PorteousDet

variable {R : Type*} [CommRing R]

/-- The $p \times p$ Hankel Porteous matrix $M^{(p)}_q(Q) \in M_p(R)$ associated to a formal power
series $Q \in R\llbracket X \rrbracket$, with $(i, j)$-entry $q_{q + j - i}$ ($0 \le i, j < p$). -/
noncomputable def porteousMatrix (p q : ℕ) (Q : R⟦X⟧) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j : Fin p ↦ Q.coeffInt ((q : ℤ) + (j : ℕ) - (i : ℕ))

/-- Defining formula for `PowerSeries.porteousMatrix`. -/
lemma porteousMatrix_def (p q : ℕ) (Q : R⟦X⟧) :
    Q.porteousMatrix p q =
      Matrix.of fun i j : Fin p ↦ Q.coeffInt ((q : ℤ) + (j : ℕ) - (i : ℕ)) := by rfl

/-- The `(i, j)`-entry of `Q.porteousMatrix p q` is `Q.coeffInt (q + j - i)`. -/
@[simp, grind =] lemma porteousMatrix_apply (p q : ℕ) (Q : R⟦X⟧) (i j : Fin p) :
    Q.porteousMatrix p q i j = Q.coeffInt ((q : ℤ) + (j : ℕ) - (i : ℕ)) := by
  simp [porteousMatrix_def]

/-- Map compatibility of the Hankel Porteous matrix along a ring homomorphism $\varphi \colon R \to
S$. -/
@[simp, grind =] theorem map_porteousMatrix {S : Type*} [CommRing S] (φ : R →+* S) (p q : ℕ)
    (Q : R⟦X⟧) :
    (Q.porteousMatrix p q).map φ = (Q.map φ).porteousMatrix p q := by
  ext i j
  simp

/-- The Hankel Porteous determinant $\Delta^{(p)}_q(Q) = \det M^{(p)}_q(Q) \in R$ of order $(p, q)$
associated to $Q \in R\llbracket X \rrbracket$. -/
noncomputable def porteousDet (p q : ℕ) (Q : R⟦X⟧) : R :=
  (Q.porteousMatrix p q).det

/-- Defining formula for `PowerSeries.porteousDet`. -/
lemma porteousDet_def (p q : ℕ) (Q : R⟦X⟧) :
    Q.porteousDet p q = (Q.porteousMatrix p q).det := by rfl

/-- Order-$(0, q)$ Porteous determinant $\Delta^{(0)}_q(Q) = 1$. -/
@[simp, grind =] theorem porteousDet_zero_left (q : ℕ) (Q : R⟦X⟧) :
    Q.porteousDet 0 q = 1 := by
  simp [porteousDet_def]

/-- Order-$(1, q)$ Porteous determinant $\Delta^{(1)}_q(Q) = \mathrm{coeff}_q(Q)$. -/
@[simp, grind =] theorem porteousDet_one_left (q : ℕ) (Q : R⟦X⟧) :
    Q.porteousDet 1 q = coeff q Q := by
  rw [porteousDet_def, Matrix.det_unique, porteousMatrix_apply]
  simp

/-- Order-$(2, q)$ Porteous determinant $\Delta^{(2)}_q(Q) = q_q^2 - q_{q + 1} q_{q - 1}$. -/
theorem porteousDet_two_left (q : ℕ) (Q : R⟦X⟧) :
    Q.porteousDet 2 q = Q.coeffInt (q : ℤ) * Q.coeffInt (q : ℤ) -
      Q.coeffInt ((q : ℤ) + 1) * Q.coeffInt ((q : ℤ) - 1) := by
  rw [porteousDet_def, Matrix.det_fin_two]
  simp

/-- When $q = 0$ and $Q(0) = 1$, $M^{(p)}_0(Q)$ is upper-unitriangular and $\Delta^{(p)}_0(Q) =
1$. -/
theorem porteousDet_zero_right_of_constantCoeff_eq_one {Q : R⟦X⟧} (hQ : constantCoeff Q = 1)
    (p : ℕ) :
    Q.porteousDet p 0 = 1 := by
  rw [porteousDet_def, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [hQ]
  · intro i j hij
    have hlt : (j : ℕ) < (i : ℕ) := hij
    rw [porteousMatrix_apply, coeffInt_of_neg _ (by omega)]

/-- Ring homomorphisms commute with the Hankel Porteous determinant $\Delta^{(p)}_q$. -/
@[simp, grind =] theorem map_porteousDet {S : Type*} [CommRing S] (φ : R →+* S) (p q : ℕ)
    (Q : R⟦X⟧) :
    φ (Q.porteousDet p q) = (Q.map φ).porteousDet p q := by
  rw [porteousDet_def, porteousDet_def, RingHom.map_det, RingHom.mapMatrix_apply,
    map_porteousMatrix]

end PorteousDet

section TwistAndDuality

variable {R : Type*} [CommRing R]

/-- The linear formal power series $1 + l X$ as an explicit unit in
$R\llbracket X \rrbracket^\times$ with inverse $\sum_{n \ge 0} (-l)^n X^n$. -/
noncomputable def oneAddLinearUnit (l : R) : R⟦X⟧ˣ where
  val := 1 + C l * X
  inv := mk fun n ↦ (-l) ^ n
  val_inv := by
    have h1 : (1 + C l * X : R⟦X⟧) = 1 - C (-l) * X := by
      rw [map_neg, neg_mul, sub_neg_eq_add]
    rw [h1, mul_comm]
    exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (-l)
  inv_val := by
    have h1 : (1 + C l * X : R⟦X⟧) = 1 - C (-l) * X := by
      rw [map_neg, neg_mul, sub_neg_eq_add]
    rw [h1]
    exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (-l)

/-- Underlying power series of `oneAddLinearUnit l` is `1 + C l * X`. -/
@[simp, grind =] lemma val_oneAddLinearUnit (l : R) :
    ((oneAddLinearUnit l : R⟦X⟧ˣ) : R⟦X⟧) = 1 + C l * X := by rfl

/-- Underlying power series of `(oneAddLinearUnit l)⁻¹` is `∑ (-l)^n X^n`. -/
@[simp, grind =] lemma val_inv_oneAddLinearUnit (l : R) :
    (((oneAddLinearUnit l)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = mk fun n ↦ (-l) ^ n := by rfl

/-- At $l = 0$, the linear unit $1 + 0 \cdot X$ equals $1$. -/
@[simp, grind =] theorem oneAddLinearUnit_zero :
    oneAddLinearUnit (0 : R) = 1 := by
  ext
  simp

private lemma val_inv_oneAddLinearUnit_eq_rescale (l : R) :
    (((oneAddLinearUnit l)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = rescale (-l) (mk 1) := by
  rw [val_inv_oneAddLinearUnit, rescale_mk]
  simp

/-- Negative-binomial coefficient formula for $(1 + l X)^{-(N + 1)}$. -/
theorem coeff_zpow_oneAddLinearUnit_neg_succ (l : R) (N k : ℕ) :
    coeff k ((((oneAddLinearUnit l) ^ (-(N + 1 : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧)) =
      ((N + k).choose N : R) * (-l) ^ k := by
  have hz : (-(N + 1 : ℤ)) = -((N + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hz, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    val_inv_oneAddLinearUnit_eq_rescale, ← map_pow, mk_one_pow_eq_mk_choose_add, coeff_rescale,
    coeff_mk, mul_comm]

/-- Positive-binomial coefficient formula for $(1 + l X)^d$. -/
theorem coeff_pow_oneAddLinearUnit (l : R) (d k : ℕ) :
    coeff k ((((oneAddLinearUnit l) ^ d : R⟦X⟧ˣ) : R⟦X⟧)) = (d.choose k : R) * l ^ k := by
  have h1 : ((oneAddLinearUnit l : R⟦X⟧ˣ) : R⟦X⟧) = rescale l (1 + X) := by
    rw [val_oneAddLinearUnit, map_add, map_one, rescale_X]
  have hpoly : (1 + X : R⟦X⟧) = ((Polynomial.X + 1 : Polynomial R) : R⟦X⟧) := by
    rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one, add_comm]
  rw [Units.val_pow_eq_pow_val, h1, ← map_pow, coeff_rescale, hpoly, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, Polynomial.coeff_X_add_one_pow, mul_comm]

/-- Unified coefficient identity $\mathrm{coeff}_k((1 + l X)^{k - 1 - N}) = \binom{N}{k} (-l)^k$
for all $N, k \in \mathbb{N}$: when $k \le N$ it follows from the negative binomial series, and when
$k > N$ both sides vanish by degree bound. -/
theorem coeff_zpow_oneAddLinearUnit_sub_succ (l : R) (N k : ℕ) :
    coeff k ((((oneAddLinearUnit l) ^ ((k : ℤ) - 1 - (N : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧)) =
      (N.choose k : R) * (-l) ^ k := by
  rcases le_or_gt k N with hk | hk
  · have hexp : (k : ℤ) - 1 - (N : ℤ) = -(((N - k : ℕ) : ℤ) + 1) := by omega
    have hadd : (N - k) + k = N := Nat.sub_add_cancel hk
    rw [hexp, coeff_zpow_oneAddLinearUnit_neg_succ, hadd, Nat.choose_symm hk]
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (k : ℤ) - 1 - (N : ℤ) = (d : ℤ) :=
      ⟨k - 1 - N, by omega⟩
    have hdk : d < k := by omega
    rw [hd, zpow_natCast, coeff_pow_oneAddLinearUnit, Nat.choose_eq_zero_of_lt hdk,
      Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul, zero_mul]

/-- Zero-constant-term substitution power series $X (1 + l X)^{-1} \in R\llbracket X \rrbracket$
governing line-bundle twists of relative Chern series. -/
noncomputable def twistSubstSeries (l : R) : R⟦X⟧ :=
  X * (((oneAddLinearUnit l)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)

/-- Defining formula for `PowerSeries.twistSubstSeries`. -/
lemma twistSubstSeries_def (l : R) :
    twistSubstSeries l = X * (((oneAddLinearUnit l)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by rfl

/-- The substitution series $X (1 + l X)^{-1}$ has zero constant term. -/
@[simp, grind =] theorem constantCoeff_twistSubstSeries (l : R) :
    constantCoeff (twistSubstSeries l) = 0 := by
  simp [twistSubstSeries_def]

/-- The substitution series $X (1 + l X)^{-1}$ satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_twistSubstSeries (l : R) : HasSubst (twistSubstSeries l) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_twistSubstSeries l)

/-- At $l = 0$, the substitution series $X (1 + 0 \cdot X)^{-1}$ equals $X$. -/
@[simp, grind =] theorem twistSubstSeries_zero :
    twistSubstSeries (0 : R) = X := by
  simp [twistSubstSeries_def]

private lemma coeff_subst_twistSubstSeries_eq_sum_range (l : R) (Q : R⟦X⟧) (d : ℕ) :
    coeff d (Q.subst (twistSubstSeries l)) =
      ∑ m ∈ Finset.range (d + 1), coeff m Q * coeff d ((twistSubstSeries l) ^ m) := by
  rw [coeff_subst' (hasSubst_twistSubstSeries l), finsum_eq_sum_of_support_subset
    (s := Finset.range (d + 1))]
  · refine Finset.sum_congr rfl fun m _ ↦ smul_eq_mul _ _
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hle
    apply hm
    rw [twistSubstSeries_def, mul_pow, coeff_X_pow_mul',
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hle), smul_zero]

/-- The $(p, q)$-twisted formal power series $\widetilde{Q}_l(X) = (1 + l X)^{q - p} Q(X / (1 +
l X)) \in R\llbracket X \rrbracket$. -/
noncomputable def porteousTwist (p q : ℕ) (l : R) (Q : R⟦X⟧) : R⟦X⟧ :=
  (((oneAddLinearUnit l) ^ ((q : ℤ) - (p : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧) * Q.subst (twistSubstSeries l)

/-- Defining formula for `PowerSeries.porteousTwist`. -/
lemma porteousTwist_def (p q : ℕ) (l : R) (Q : R⟦X⟧) :
    Q.porteousTwist p q l =
      (((oneAddLinearUnit l) ^ ((q : ℤ) - (p : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧) *
        Q.subst (twistSubstSeries l) := by rfl

/-- At $l = 0$, the $(p, q)$-twisted power series $\widetilde{Q}_0$ equals $Q$. -/
@[simp, grind =] theorem porteousTwist_zero (p q : ℕ) (Q : R⟦X⟧) :
    Q.porteousTwist p q 0 = Q := by
  simp [porteousTwist_def]

/-- Explicit $X^n$-coefficient expansion of the $(p, q)$-twisted power series
$\widetilde{Q}_l(X)$. -/
theorem coeff_porteousTwist (p q : ℕ) (l : R) (Q : R⟦X⟧) (n : ℕ) :
    coeff n (Q.porteousTwist p q l) =
      ∑ m ∈ Finset.range (n + 1),
        coeff m Q * coeff (n - m)
          ((((oneAddLinearUnit l) ^ ((q : ℤ) - (p : ℤ) - (m : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧)) := by
  let U : R⟦X⟧ := (((oneAddLinearUnit l) ^ ((q : ℤ) - (p : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧)
  let T : R⟦X⟧ := ∑ m ∈ Finset.range (n + 1), C (coeff m Q) * (twistSubstSeries l) ^ m
  have hdiff : ∀ d ≤ n, coeff d (Q.subst (twistSubstSeries l)) = coeff d T := by
    intro d hd
    rw [coeff_subst_twistSubstSeries_eq_sum_range]
    dsimp only [T]
    rw [map_sum, ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.add_le_add_right hd 1))]
    · refine Finset.sum_congr rfl fun m _ ↦
        (coeff_C_mul d (twistSubstSeries l ^ m) (coeff m Q)).symm
    · intro m _ hmd
      have hgt : d < m := by simp at hmd; omega
      rw [coeff_C_mul, twistSubstSeries_def, mul_pow, coeff_X_pow_mul',
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt), mul_zero]
  have heq : coeff n (U * Q.subst (twistSubstSeries l)) = coeff n (U * T) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [hdiff ab.2 (by omega)]
  rw [porteousTwist_def]
  change coeff n (U * Q.subst (twistSubstSeries l)) = _
  rw [heq]
  simp only [T, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hunit : U * (C (coeff m Q) * (twistSubstSeries l) ^ m) =
      C (coeff m Q) * (X ^ m *
        ((((oneAddLinearUnit l) ^ ((q : ℤ) - (p : ℤ) - (m : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧))) := by
    have hprod : U * ((((oneAddLinearUnit l)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) ^ m) =
        ((((oneAddLinearUnit l) ^ ((q : ℤ) - (p : ℤ) - (m : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧)) := by
      dsimp only [U]
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 1
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
    calc
      U * (C (coeff m Q) * (twistSubstSeries l) ^ m)
        = C (coeff m Q) * (X ^ m * (U * ((((oneAddLinearUnit l)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) ^ m))) := by
          rw [twistSubstSeries_def, mul_pow]
          ring
      _ = C (coeff m Q) * (X ^ m *
          ((((oneAddLinearUnit l) ^ ((q : ℤ) - (p : ℤ) - (m : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧))) := by
          rw [hprod]
  rw [hunit, coeff_C_mul, coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hmn h]

/-- Left upper-unitriangular $p \times p$ twist matrix $U_L(l) \in M_p(R)$ with $(i, a)$-entry
$\binom{p - 1 - i}{a - i} (-l)^{a - i}$ for $i \le a$ and $0$ for $a < i$. -/
def porteousTwistLeft (p : ℕ) (l : R) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i a : Fin p ↦
    if (i : ℕ) ≤ (a : ℕ) then
      (((p - 1 - (i : ℕ)).choose ((a : ℕ) - (i : ℕ)) : ℕ) : R) * (-l) ^ ((a : ℕ) - (i : ℕ))
    else 0

/-- Defining formula for `PowerSeries.porteousTwistLeft`. -/
lemma porteousTwistLeft_def (p : ℕ) (l : R) :
    porteousTwistLeft p l =
      Matrix.of fun i a : Fin p ↦
        if (i : ℕ) ≤ (a : ℕ) then
          (((p - 1 - (i : ℕ)).choose ((a : ℕ) - (i : ℕ)) : ℕ) : R) * (-l) ^ ((a : ℕ) - (i : ℕ))
        else 0 := by rfl

/-- Entry formula for the left twist-factor matrix `porteousTwistLeft p l`. -/
@[simp, grind =] lemma porteousTwistLeft_apply (p : ℕ) (l : R) (i a : Fin p) :
    porteousTwistLeft p l i a =
      if (i : ℕ) ≤ (a : ℕ) then
        (((p - 1 - (i : ℕ)).choose ((a : ℕ) - (i : ℕ)) : ℕ) : R) * (-l) ^ ((a : ℕ) - (i : ℕ))
      else 0 := by
  simp [porteousTwistLeft_def]

/-- Right upper-unitriangular $p \times p$ twist matrix $U_R(l) \in M_p(R)$ with $(b, j)$-entry
$\binom{j}{b} (-l)^{j - b}$ for $b \le j$ and $0$ for $j < b$. -/
def porteousTwistRight (p : ℕ) (l : R) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun b j : Fin p ↦
    if (b : ℕ) ≤ (j : ℕ) then
      (((j : ℕ).choose (b : ℕ) : ℕ) : R) * (-l) ^ ((j : ℕ) - (b : ℕ))
    else 0

/-- Defining formula for `PowerSeries.porteousTwistRight`. -/
lemma porteousTwistRight_def (p : ℕ) (l : R) :
    porteousTwistRight p l =
      Matrix.of fun b j : Fin p ↦
        if (b : ℕ) ≤ (j : ℕ) then
          (((j : ℕ).choose (b : ℕ) : ℕ) : R) * (-l) ^ ((j : ℕ) - (b : ℕ))
        else 0 := by rfl

/-- Entry formula for the right twist-factor matrix `porteousTwistRight p l`. -/
@[simp, grind =] lemma porteousTwistRight_apply (p : ℕ) (l : R) (b j : Fin p) :
    porteousTwistRight p l b j =
      if (b : ℕ) ≤ (j : ℕ) then
        (((j : ℕ).choose (b : ℕ) : ℕ) : R) * (-l) ^ ((j : ℕ) - (b : ℕ))
      else 0 := by
  simp [porteousTwistRight_def]

/-- `porteousTwistLeft p l` is upper-unitriangular and hence has determinant $1$. -/
@[simp, grind =] theorem det_porteousTwistLeft (p : ℕ) (l : R) :
    (porteousTwistLeft p l).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    simp
  · intro i a hia
    have hlt : (a : ℕ) < (i : ℕ) := hia
    rw [porteousTwistLeft_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]

/-- `porteousTwistRight p l` is upper-unitriangular and hence has determinant $1$. -/
@[simp, grind =] theorem det_porteousTwistRight (p : ℕ) (l : R) :
    (porteousTwistRight p l).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    simp
  · intro b j hbj
    have hlt : (j : ℕ) < (b : ℕ) := hbj
    rw [porteousTwistRight_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]

private lemma sum_choose_vandermonde_weighted (uMax vMax : ℕ) (g : ℕ → R) :
    ∑ u ∈ Finset.range (uMax + 1), ∑ v ∈ Finset.range (vMax + 1),
        ((uMax.choose u : ℕ) : R) * ((vMax.choose v : ℕ) : R) * g (u + v) =
      ∑ k ∈ Finset.range (uMax + vMax + 1), (((uMax + vMax).choose k : ℕ) : R) * g k := by
  let term : ℕ × ℕ → R := fun uv ↦
    ((uMax.choose uv.1 : ℕ) : R) * ((vMax.choose uv.2 : ℕ) : R) * g (uv.1 + uv.2)
  let S := Finset.range (uMax + 1) ×ˢ Finset.range (vMax + 1)
  have hmaps : ∀ uv ∈ S, uv.1 + uv.2 ∈ Finset.range (uMax + vMax + 1) := by
    intro uv huv
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at huv
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_product' (Finset.range (uMax + 1)) (Finset.range (vMax + 1))
    (fun u v ↦ ((uMax.choose u : ℕ) : R) * ((vMax.choose v : ℕ) : R) * g (u + v)),
    ← Finset.sum_fiberwise_of_maps_to hmaps term]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.add_choose_eq uMax vMax k, Nat.cast_sum, Finset.sum_mul]
  symm
  have hvanish : ∀ uv ∈ Finset.antidiagonal k, uv ∉ S → term uv = 0 := by
    intro uv _ huvS
    simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at huvS
    rcases huvS with hu | hv
    · dsimp only [term]
      rw [Nat.choose_eq_zero_of_lt hu, Nat.cast_zero, zero_mul, zero_mul]
    · dsimp only [term]
      rw [Nat.choose_eq_zero_of_lt hv, Nat.cast_zero, mul_zero, zero_mul]
  calc
    ∑ uv ∈ Finset.antidiagonal k, (((uMax.choose uv.1 * vMax.choose uv.2 : ℕ) : R) * g k)
      = ∑ uv ∈ Finset.antidiagonal k, term uv := by
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        rw [Finset.mem_antidiagonal] at huv
        dsimp only [term]
        rw [huv, Nat.cast_mul]
    _ = ∑ uv ∈ (Finset.antidiagonal k).filter (· ∈ S), term uv := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal k) (· ∈ S),
          Finset.sum_eq_zero (fun uv huv ↦ hvanish uv (Finset.mem_filter.mp huv).1
            (Finset.mem_filter.mp huv).2), add_zero]
    _ = ∑ uv ∈ S with uv.1 + uv.2 = k, term uv := by
        congr 1
        ext uv
        simp [Finset.mem_antidiagonal, and_comm]

/-- Characteristic-free unitriangular matrix factorization
$M^{(p)}_q(\widetilde{Q}_l) = U_L(l) \, M^{(p)}_q(Q) \, U_R(l)$ for the Hankel Porteous matrix of
any formal power series $Q \in R\llbracket X \rrbracket$. -/
theorem porteousMatrix_porteousTwist (p q : ℕ) (l : R) (Q : R⟦X⟧) :
    (Q.porteousTwist p q l).porteousMatrix p q =
      porteousTwistLeft p l * Q.porteousMatrix p q * porteousTwistRight p l := by
  ext i j
  let i0 : ℕ := i.1
  let j0 : ℕ := j.1
  have hi0 : i0 < p := i.isLt
  have hj0 : j0 < p := j.isLt
  let N : ℕ := (p - 1 - i0) + j0
  have hrhs : (porteousTwistLeft p l * Q.porteousMatrix p q * porteousTwistRight p l) i j =
      ∑ k ∈ Finset.range (N + 1),
        (N.choose k : R) * (-l) ^ k * Q.coeffInt ((q : ℤ) + (j0 : ℤ) - (i0 : ℤ) - (k : ℤ)) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hinner : ∀ a : Fin p,
        porteousTwistLeft p l i a * (Q.porteousMatrix p q * porteousTwistRight p l) a j =
        if i0 ≤ (a : ℕ) then
          ∑ v ∈ Finset.range (j0 + 1),
            (((p - 1 - i0).choose ((a : ℕ) - i0) : ℕ) : R) *
              ((j0.choose v : ℕ) : R) *
              ((-l) ^ (((a : ℕ) - i0) + v) *
                Q.coeffInt ((q : ℤ) + (j0 : ℤ) - (i0 : ℤ) - ((((a : ℕ) - i0) + v : ℕ) : ℤ)))
        else 0 := by
      intro a
      rw [Matrix.mul_apply, porteousTwistLeft_apply]
      simp only [porteousMatrix_apply, porteousTwistRight_apply]
      change (if i0 ≤ (a : ℕ) then
          (((p - 1 - i0).choose ((a : ℕ) - i0) : ℕ) : R) * (-l) ^ ((a : ℕ) - i0) else 0) *
        ∑ b : Fin p, Q.coeffInt ((q : ℤ) + (b : ℕ) - (a : ℕ)) *
          (if (b : ℕ) ≤ j0 then ((j0.choose (b : ℕ) : ℕ) : R) * (-l) ^ (j0 - (b : ℕ)) else 0) = _
      split_ifs with hia
      · rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun b ↦
          (((p - 1 - i0).choose ((a : ℕ) - i0) : ℕ) : R) * (-l) ^ ((a : ℕ) - i0) *
          (Q.coeffInt ((q : ℤ) + (b : ℕ) - (a : ℕ)) *
            if b ≤ j0 then ((j0.choose b : ℕ) : R) * (-l) ^ (j0 - b) else 0)) p]
        have hsub_range : Finset.range (j0 + 1) ⊆ Finset.range p :=
          Finset.range_subset_range.mpr (by omega)
        rw [← Finset.sum_subset hsub_range (fun b _ hbj ↦ by
          have : ¬ b ≤ j0 := by simp at hbj; omega
          simp [this])]
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvj : v ≤ j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        have hsub1 : j0 + 1 - 1 - v = j0 - v := by omega
        have hsub2 : j0 - (j0 - v) = v := Nat.sub_sub_self hvj
        have hidx : (q : ℤ) + ((j0 - v : ℕ) : ℤ) - (a : ℕ) =
            (q : ℤ) + (j0 : ℤ) - (i0 : ℤ) - ((((a : ℕ) - i0) + v : ℕ) : ℤ) := by omega
        rw [hsub1, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le j0 v) h, hsub2,
          Nat.choose_symm hvj, hidx, pow_add]
        ring
      · rw [zero_mul]
    simp_rw [hinner]
    let fa : ℕ → R := fun a ↦ if i0 ≤ a then
      ∑ v ∈ Finset.range (j0 + 1),
        (((p - 1 - i0).choose (a - i0) : ℕ) : R) * ((j0.choose v : ℕ) : R) *
          ((-l) ^ ((a - i0) + v) *
            Q.coeffInt ((q : ℤ) + (j0 : ℤ) - (i0 : ℤ) - (((a - i0) + v : ℕ) : ℤ))) else 0
    change (∑ a : Fin p, fa (a : ℕ)) = _
    rw [Fin.sum_univ_eq_sum_range fa p]
    have hlen : p = i0 + (p - 1 - i0 + 1) := by omega
    rw [hlen, Finset.sum_range_add]
    have h0 : ∑ x ∈ Finset.range i0, fa x = 0 := Finset.sum_eq_zero fun x hx ↦ by
      dsimp only [fa]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hx))
    rw [h0, zero_add]
    have hshift : (∑ u ∈ Finset.range (p - 1 - i0 + 1), fa (i0 + u)) =
        ∑ u ∈ Finset.range (p - 1 - i0 + 1), ∑ v ∈ Finset.range (j0 + 1),
          (((p - 1 - i0).choose u : ℕ) : R) * ((j0.choose v : ℕ) : R) *
            ((-l) ^ (u + v) * Q.coeffInt ((q : ℤ) + (j0 : ℤ) - (i0 : ℤ) - ((u + v : ℕ) : ℤ))) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [fa]
      simp
    rw [hshift, sum_choose_vandermonde_weighted (p - 1 - i0) j0
      (fun k ↦ (-l) ^ k * Q.coeffInt ((q : ℤ) + (j0 : ℤ) - (i0 : ℤ) - (k : ℤ)))]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrhs, porteousMatrix_apply]
  change coeffInt (Q.porteousTwist p q l) ((q : ℤ) + (j0 : ℤ) - (i0 : ℤ)) = _
  rcases lt_or_ge ((q : ℤ) + (j0 : ℤ) - (i0 : ℤ)) 0 with hneg | hnonneg
  · rw [coeffInt_of_neg _ hneg, eq_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coeffInt_of_neg _ (by omega), mul_zero]
  · obtain ⟨M, hM⟩ : ∃ M : ℕ, (q : ℤ) + (j0 : ℤ) - (i0 : ℤ) = (M : ℤ) :=
      Int.eq_ofNat_of_zero_le hnonneg
    rw [hM, coeffInt_natCast, coeff_porteousTwist, ← Finset.sum_range_reflect]
    have hterm_eq : ∀ k ≤ M,
        coeff (M - k) Q *
          coeff (M - (M - k))
            ((((oneAddLinearUnit l) ^ ((q : ℤ) - (p : ℤ) - ((M - k : ℕ) : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧)) =
        (N.choose k : R) * (-l) ^ k * Q.coeffInt ((M : ℤ) - (k : ℤ)) := by
      intro k hkM
      have hsub2 : M - (M - k) = k := Nat.sub_sub_self hkM
      have hexp : (q : ℤ) - (p : ℤ) - ((M - k : ℕ) : ℤ) = (k : ℤ) - 1 - (N : ℤ) := by
        dsimp [N]; omega
      have hci : Q.coeffInt ((M : ℤ) - (k : ℤ)) = coeff (M - k) Q := by
        have hcast : (M : ℤ) - (k : ℤ) = ((M - k : ℕ) : ℤ) := by omega
        rw [hcast, coeffInt_natCast]
      rw [hsub2, hexp, coeff_zpow_oneAddLinearUnit_sub_succ, hci]
      ring
    have hlhs_rw : (∑ k ∈ Finset.range (M + 1),
        coeff (M + 1 - 1 - k) Q *
          coeff (M - (M + 1 - 1 - k))
            ((((oneAddLinearUnit l) ^ ((q : ℤ) - (p : ℤ) - ((M + 1 - 1 - k : ℕ) : ℤ)) :
              R⟦X⟧ˣ) : R⟦X⟧))) =
        ∑ k ∈ Finset.range (M + 1),
          (N.choose k : R) * (-l) ^ k * Q.coeffInt ((M : ℤ) - (k : ℤ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : M + 1 - 1 - k = M - k := by omega
      rw [hsub1]
      exact hterm_eq k hkM
    rw [hlhs_rw]
    have hle1 : M + 1 ≤ max M N + 1 := Nat.add_le_add_right (le_max_left M N) 1
    have hle2 : N + 1 ≤ max M N + 1 := Nat.add_le_add_right (le_max_right M N) 1
    calc
      ∑ k ∈ Finset.range (M + 1), (N.choose k : R) * (-l) ^ k * Q.coeffInt ((M : ℤ) - (k : ℤ))
        = ∑ k ∈ Finset.range (max M N + 1),
            (N.choose k : R) * (-l) ^ k * Q.coeffInt ((M : ℤ) - (k : ℤ)) := by
          refine Finset.sum_subset (Finset.range_subset_range.mpr hle1) fun k _ hkM ↦ ?_
          have hgt : M < k := by simp at hkM; omega
          rw [coeffInt_of_neg _ (by omega), mul_zero]
      _ = ∑ k ∈ Finset.range (N + 1),
            (N.choose k : R) * (-l) ^ k * Q.coeffInt ((M : ℤ) - (k : ℤ)) := by
          symm
          refine Finset.sum_subset (Finset.range_subset_range.mpr hle2) fun k _ hkN ↦ ?_
          have hgt : N < k := by simp at hkN; omega
          rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, zero_mul]

/-- Universal power-series twist invariance $\Delta^{(p)}_q(\widetilde{Q}_l) = \Delta^{(p)}_q(Q)$
for all $p, q \in \mathbb{N}$, $l \in R$, and $Q \in R\llbracket X \rrbracket$. -/
@[simp, grind =] theorem porteousDet_porteousTwist (p q : ℕ) (l : R) (Q : R⟦X⟧) :
    (Q.porteousTwist p q l).porteousDet p q = Q.porteousDet p q := by
  rw [porteousDet_def, porteousDet_def, porteousMatrix_porteousTwist, Matrix.det_mul,
    Matrix.det_mul, det_porteousTwistLeft, det_porteousTwistRight, one_mul, mul_one]

/-- Dual-inverse power series $Q(-X)^{-1} \in R\llbracket X \rrbracket$ of a formal power series
$Q$ with constant term $Q(0) = 1$. -/
noncomputable def dualInvSeries (Q : R⟦X⟧) : R⟦X⟧ :=
  invOfUnit (evalNegHom Q) 1

/-- Defining formula for `PowerSeries.dualInvSeries`. -/
lemma dualInvSeries_def (Q : R⟦X⟧) :
    Q.dualInvSeries = invOfUnit (evalNegHom Q) 1 := by rfl

/-- The dual-inverse power series $Q(-X)^{-1}$ has constant term $1$. -/
@[simp, grind =] theorem constantCoeff_dualInvSeries (Q : R⟦X⟧) :
    constantCoeff Q.dualInvSeries = 1 := by
  simp [dualInvSeries_def]

/-- Right inverse identity $Q(-X) \cdot Q(-X)^{-1} = 1$ when $Q(0) = 1$. -/
theorem evalNegHom_mul_dualInvSeries {Q : R⟦X⟧} (hQ : constantCoeff Q = 1) :
    evalNegHom Q * Q.dualInvSeries = 1 := by
  have hc : constantCoeff (evalNegHom Q) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, evalNegHom, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, hQ]
  rw [dualInvSeries_def]
  exact mul_invOfUnit (evalNegHom Q) 1 hc

/-- Left inverse identity $Q(-X)^{-1} \cdot Q(-X) = 1$ when $Q(0) = 1$. -/
theorem dualInvSeries_mul_evalNegHom {Q : R⟦X⟧} (hQ : constantCoeff Q = 1) :
    Q.dualInvSeries * evalNegHom Q = 1 := by
  rw [mul_comm, evalNegHom_mul_dualInvSeries hQ]

/-- Commutation of negation and inversion: $Q(-X)^{-1}$ agrees with substituting $-X$ into
$Q(X)^{-1}$ when $Q(0) = 1$. -/
theorem dualInvSeries_eq_evalNegHom_invOfUnit {Q : R⟦X⟧} (hQ : constantCoeff Q = 1) :
    Q.dualInvSeries = evalNegHom (invOfUnit Q 1) := by
  have hmul : evalNegHom Q * evalNegHom (invOfUnit Q 1) = 1 := by
    rw [← map_mul, mul_invOfUnit Q 1 hQ, map_one]
  calc
    Q.dualInvSeries = (evalNegHom Q * evalNegHom (invOfUnit Q 1)) * Q.dualInvSeries := by
      rw [hmul, one_mul]
    _ = evalNegHom (invOfUnit Q 1) * (evalNegHom Q * Q.dualInvSeries) := by ring
    _ = evalNegHom (invOfUnit Q 1) := by rw [evalNegHom_mul_dualInvSeries hQ, mul_one]

/-- Involution identity $(Q(-X)^{-1})(-X)^{-1} = Q(X)$ when $Q(0) = 1$. -/
@[simp, grind =] theorem dualInvSeries_dualInvSeries {Q : R⟦X⟧} (hQ : constantCoeff Q = 1) :
    Q.dualInvSeries.dualInvSeries = Q := by
  have heval : evalNegHom (evalNegHom Q) = Q := by
    ext n
    rw [evalNegHom, coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
  have hmul : evalNegHom Q.dualInvSeries * Q = 1 := by
    have h := congr_arg evalNegHom (dualInvSeries_mul_evalNegHom hQ)
    rwa [map_mul, heval, map_one] at h
  calc
    Q.dualInvSeries.dualInvSeries
      = (Q * evalNegHom Q.dualInvSeries) * Q.dualInvSeries.dualInvSeries := by
        rw [mul_comm Q, hmul, one_mul]
    _ = Q * (evalNegHom Q.dualInvSeries * Q.dualInvSeries.dualInvSeries) := by ring
    _ = Q := by rw [evalNegHom_mul_dualInvSeries (constantCoeff_dualInvSeries Q), mul_one]

private lemma sum_Icc_coeffInt_mul_inv {Q S : R⟦X⟧} (hSQ : S * Q = 1) {v u : ℕ} :
    ∑ w ∈ Finset.Icc v u, S.coeffInt ((u : ℤ) - (w : ℤ)) * Q.coeffInt ((w : ℤ) - (v : ℤ)) =
      if u = v then 1 else 0 := by
  by_cases hvu : v ≤ u
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hvu
    have hIcc : Finset.Icc v (v + d) = Finset.Ico v (v + d + 1) := by ext; simp
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hlen : v + d + 1 - v = d + 1 := by omega
    rw [hlen]
    have hcoeff := congr_arg (coeff d) hSQ
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at hcoeff
    rw [← Finset.sum_range_reflect]
    have hif : (if v + d = v then (1 : R) else 0) = if d = 0 then 1 else 0 := by
      by_cases hd : d = 0 <;> simp [hd]
    rw [hif, ← hcoeff]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub1 : d + 1 - 1 - r = d - r := by omega
    have h1 : (((v + d : ℕ) : ℤ) - ((v + (d - r) : ℕ) : ℤ)) = (r : ℤ) := by omega
    have h2 : (((v + (d - r) : ℕ) : ℤ) - (v : ℤ)) = ((d - r : ℕ) : ℤ) := by omega
    rw [hsub1, h1, h2, coeffInt_natCast, coeffInt_natCast]
  · have hne : u ≠ v := by omega
    rw [Finset.Icc_eq_empty hvu, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Complementary Toeplitz duality $\Delta^{(q)}_p(Q(-X)^{-1}) = \Delta^{(p)}_q(Q(X))$ for every
formal power series $Q \in R\llbracket X \rrbracket$ with constant term $Q(0) = 1$ and all
$p, q \in \mathbb{N}$. -/
theorem porteousDet_dualInvSeries {Q : R⟦X⟧} (hQ : constantCoeff Q = 1) (p q : ℕ) :
    Q.dualInvSeries.porteousDet q p = Q.porteousDet p q := by
  let S : R⟦X⟧ := invOfUnit Q 1
  have hSQ : S * Q = 1 := invOfUnit_mul Q 1 hQ
  have hS0 : constantCoeff S = 1 := by simp [S]
  let T : Matrix (Fin (q + p)) (Fin (q + p)) R :=
    Matrix.of fun u v ↦ Q.coeffInt ((u : ℕ) - (v : ℕ))
  let Tinv : Matrix (Fin (q + p)) (Fin (q + p)) R :=
    Matrix.of fun u v ↦ S.coeffInt ((u : ℕ) - (v : ℕ))
  have hTinvT : Tinv * T = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [T, Tinv, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun w ↦ S.coeffInt ((u : ℕ) - (w : ℤ)) *
      Q.coeffInt ((w : ℤ) - (v : ℕ))) (q + p)]
    have hsub : Finset.Icc (v : ℕ) (u : ℕ) ⊆ Finset.range (q + p) := by
      intro w hw
      rw [Finset.mem_Icc] at hw
      exact Finset.mem_range.mpr (lt_of_le_of_lt hw.2 u.isLt)
    rw [← Finset.sum_subset hsub]
    · simpa [Fin.ext_iff] using sum_Icc_coeffInt_mul_inv hSQ (v := (v : ℕ)) (u := (u : ℕ))
    · intro w _ hw
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with hwv | hwu
      · rw [Q.coeffInt_of_neg (by omega), mul_zero]
      · rw [S.coeffInt_of_neg (by omega), zero_mul]
  have hdetTinv : Tinv.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Tinv]
    · refine Finset.prod_eq_one fun u _ ↦ ?_
      simp [Tinv, sub_self, coeffInt_of_nonneg _ le_rfl, coeff_zero_eq_constantCoeff, hS0]
    · intro u v huv
      have hlt : (u : ℕ) < (v : ℕ) := huv
      simp only [Tinv, Matrix.of_apply]
      exact coeffInt_of_neg _ (by omega)
  let e : Fin q ⊕ Fin p ≃ Fin (q + p) := finSumFinEquiv
  let Xmat : Matrix (Fin (q + p)) (Fin (q + p)) R :=
    Matrix.of fun u y ↦
      match e.symm y with
      | Sum.inl a => if u = e (Sum.inl a) then 1 else 0
      | Sum.inr j => Q.coeffInt ((u : ℕ) - (j : ℕ))
  have hXblocks : Xmat.submatrix e e =
      Matrix.fromBlocks 1 (Matrix.of fun a j : Fin _ ↦ Q.coeffInt ((a : ℕ) - (j : ℕ)))
        0 (Q.porteousMatrix p q).transpose := by
    ext u v
    rcases u with a | i <;> rcases v with b | j
    · simp [Xmat, Matrix.one_apply, e.injective.eq_iff]
    · simp [Xmat, e]
    · simp [Xmat]
    · simp only [Xmat, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.transpose_apply, porteousMatrix_apply, Equiv.symm_apply_apply]
      simp only [e, finSumFinEquiv_apply_right, Fin.val_natAdd, Nat.cast_add]
  have hdetX : Xmat.det = Q.porteousDet p q := by
    rw [← Matrix.det_submatrix_equiv_self e Xmat, hXblocks, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul, Matrix.det_transpose, porteousDet_def]
  have hdetTinvX : (Tinv * Xmat).det = Q.porteousDet p q := by
    rw [Matrix.det_mul, hdetTinv, one_mul, hdetX]
  have hcol_inl : ∀ (u : Fin (q + p)) (a : Fin q),
      (Tinv * Xmat) u (e (Sum.inl a)) = S.coeffInt ((u : ℕ) - (a : ℕ)) := by
    intro u a
    rw [Matrix.mul_apply, Finset.sum_eq_single (e (Sum.inl a))]
    · simp [Xmat, Tinv, e]
    · intro w _ hne
      simp [Xmat, hne]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hcol_inr : ∀ (u : Fin (q + p)) (j : Fin p),
      (Tinv * Xmat) u (e (Sum.inr j)) = if (u : ℕ) = (j : ℕ) then 1 else 0 := by
    intro u j
    let j' : Fin (q + p) := ⟨(j : ℕ), by have := j.isLt; omega⟩
    have hj_col : ∀ w : Fin (q + p), Xmat w (e (Sum.inr j)) = T w j' := by
      intro w
      simp [Xmat, T, j']
    simp_rw [Matrix.mul_apply, hj_col, ← Matrix.mul_apply, hTinvT, Matrix.one_apply, Fin.ext_iff,
      j']
  let e_row : Fin p ⊕ Fin q ≃ Fin (q + p) := finSumFinEquiv.trans (finCongr (add_comm p q))
  let e_col : Fin p ⊕ Fin q ≃ Fin (q + p) := (Equiv.sumComm (Fin p) (Fin q)).trans e
  have hTXblocks : (Tinv * Xmat).submatrix e_row e_col =
      Matrix.fromBlocks 1 (Matrix.of fun j b : Fin _ ↦ S.coeffInt ((j : ℕ) - (b : ℕ)))
        0 (Matrix.of fun a b : Fin q ↦ S.coeffInt ((p : ℤ) + (a : ℕ) - (b : ℕ))) := by
    ext u v
    rcases u with i | a <;> rcases v with j | b
    · simp only [Matrix.submatrix_apply, e_row, e_col, Equiv.trans_apply, Equiv.sumComm_apply,
        Sum.swap_inl, hcol_inr, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.ext_iff]
    · simp [e_row, e_col, hcol_inl]
    · simp only [Matrix.submatrix_apply, e_row, e_col, Equiv.trans_apply, Equiv.sumComm_apply,
        Sum.swap_inl, hcol_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have : p + (a : ℕ) ≠ (j : ℕ) := by have := j.isLt; omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h this
    · simp only [Matrix.submatrix_apply, e_row, e_col, Equiv.trans_apply, Equiv.sumComm_apply,
        Sum.swap_inr, hcol_inl, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Nat.cast_add]
  let σ : Equiv.Perm (Fin (q + p)) := e_col.symm.trans e_row
  have hsub_perm : (Tinv * Xmat).submatrix e_row e_col =
      ((Tinv * Xmat).submatrix σ id).submatrix e_col e_col := by
    ext u v
    simp [σ]
  have hσ_eq : σ = finAddFlip.trans (finCongr (add_comm p q)) := by
    apply Equiv.ext
    intro x
    obtain ⟨y, rfl⟩ := e_col.surjective x
    rcases y with i | a <;> simp [σ, e_row, e_col, e, finAddFlip]
  have hsignσ : ((Equiv.Perm.sign σ : ℤ) : R) = (-1 : R) ^ (q * p) := by
    rw [hσ_eq, TauCeti.sign_finAddFlip_trans_finCongr q p]
    push_cast
    rfl
  have hdet_rel : ((Tinv * Xmat).submatrix e_row e_col).det =
      (-1 : R) ^ (q * p) * (Tinv * Xmat).det := by
    rw [hsub_perm, Matrix.det_submatrix_equiv_self, Matrix.det_permute, hsignσ]
  rw [hTXblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hdetTinvX] at hdet_rel
  let M_sub : Matrix (Fin q) (Fin q) R :=
    Matrix.of fun a b : Fin q ↦ S.coeffInt ((p : ℤ) + (a : ℕ) - (b : ℕ))
  change M_sub.det = (-1 : R) ^ (q * p) * Q.porteousDet p q at hdet_rel
  have hdual_mat : (Q.dualInvSeries.porteousMatrix q p).transpose =
      Matrix.diagonal (fun a : Fin q ↦ (-1 : R) ^ (p + (a : ℕ))) * M_sub *
        Matrix.diagonal (fun b : Fin q ↦ (-1 : R) ^ (b : ℕ)) := by
    ext a b
    rw [Matrix.transpose_apply, porteousMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      dualInvSeries_eq_evalNegHom_invOfUnit hQ]
    change (evalNegHom S).coeffInt ((p : ℤ) + (a : ℕ) - (b : ℕ)) =
      (-1 : R) ^ (p + (a : ℕ)) * S.coeffInt ((p : ℤ) + (a : ℕ) - (b : ℕ)) * (-1 : R) ^ (b : ℕ)
    rcases lt_or_ge ((p : ℤ) + (a : ℕ) - (b : ℕ)) 0 with hneg | hnonneg
    · rw [coeffInt_of_neg _ hneg, coeffInt_of_neg _ hneg, mul_zero, zero_mul]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnonneg
      rw [hm, coeffInt_natCast, coeffInt_natCast, evalNegHom, coeff_rescale]
      have hpow : (-1 : R) ^ (p + (a : ℕ)) * (-1 : R) ^ (b : ℕ) = (-1 : R) ^ m := by
        have hsum : (p + (a : ℕ)) + (b : ℕ) = m + 2 * (b : ℕ) := by omega
        rw [← pow_add, hsum, pow_add, pow_mul]
        simp
      rw [← hpow]
      ring
  have hp : (∏ a : Fin q, (-1 : R) ^ (p + (a : ℕ))) * (∏ b : Fin q, (-1 : R) ^ (b : ℕ)) =
      (-1 : R) ^ (q * p) := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ a : Fin q,
        (-1 : R) ^ (p + (a : ℕ)) * (-1 : R) ^ (a : ℕ) = (-1 : R) ^ p := by
      intro a
      rw [← pow_add, show p + (a : ℕ) + (a : ℕ) = p + 2 * (a : ℕ) by omega, pow_add, pow_mul]
      simp
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm p q]
  calc
    Q.dualInvSeries.porteousDet q p
      = (Q.dualInvSeries.porteousMatrix q p).transpose.det := by
        rw [porteousDet_def, Matrix.det_transpose]
    _ = (∏ a : Fin q, (-1 : R) ^ (p + (a : ℕ))) * M_sub.det *
          (∏ b : Fin q, (-1 : R) ^ (b : ℕ)) := by
        rw [hdual_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    _ = ((∏ a : Fin q, (-1 : R) ^ (p + (a : ℕ))) * (∏ b : Fin q, (-1 : R) ^ (b : ℕ))) *
          M_sub.det := by ring
    _ = (-1 : R) ^ (q * p) * M_sub.det := by rw [hp]
    _ = Q.porteousDet p q := by
        rw [hdet_rel, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]


/-- Non-vacuity and separation witness over any nontrivial commutative ring `R`: on `Q = 1 + X`,
the `(2, 1)` Hankel Porteous determinant equals `1 ≠ 0` and stays invariant under twisting and
duality, whereas the zero series has vanishing determinant; simultaneously, the expected
determinantal codimension separates positive (`(3, 2, 1) ↦ 2`) from vanishing (`(2, 2, 2) ↦ 0`)
cases. -/
theorem porteousDet_witness_nontrivial [Nontrivial R] (l : R) :
    ((1 + X : R⟦X⟧).porteousDet 2 1 = 1 ∧ (1 + X : R⟦X⟧).porteousDet 2 1 ≠ 0) ∧
      (((1 + X : R⟦X⟧).porteousTwist 2 1 l).porteousDet 2 1 = 1 ∧
        (1 + X : R⟦X⟧).dualInvSeries.porteousDet 1 2 = 1) ∧
      (0 : R⟦X⟧).porteousDet 2 1 = 0 ∧
      (0 < AlgebraicGeometry.expectedDegeneracyCodim 3 2 1 ∧
        AlgebraicGeometry.expectedDegeneracyCodim 2 2 2 = 0) := by
  have h1 : (1 + X : R⟦X⟧).porteousDet 2 1 = 1 := by
    rw [porteousDet_two_left]
    have h2 : ((1 : ℕ) : ℤ) + 1 = (2 : ℕ) := by decide
    have h0 : ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) := by decide
    rw [coeffInt_natCast, h2, coeffInt_natCast, h0, coeffInt_natCast]
    simp [coeff_X]
  have h0 : (0 : R⟦X⟧).porteousDet 2 1 = 0 := by
    rw [porteousDet_two_left]
    simp
  have hQ0 : constantCoeff (1 + X : R⟦X⟧) = 1 := by simp
  refine ⟨⟨h1, h1.symm ▸ one_ne_zero⟩,
    ⟨by rw [porteousDet_porteousTwist, h1],
      by rw [porteousDet_dualInvSeries hQ0, h1]⟩,
    h0, ⟨by decide, by decide⟩⟩

end TwistAndDuality

end PowerSeries
