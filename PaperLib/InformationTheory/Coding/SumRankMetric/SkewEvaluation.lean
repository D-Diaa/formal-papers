module

public import PaperLib.InformationTheory.Coding.SumRankMetric.Basic
public import TauCeti.Algebra.OreExtension.Basic
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.Algebra.OreExtension.SkewPolynomial
public import Mathlib.Algebra.SkewPolynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic

import PaperLib.Algebra.OreExtension.Division
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot

/-!
# Skew Polynomial Evaluation, Linearized Reed–Solomon Codes, and Gabidulin Codes

Frobenius Ore polynomial evaluation and skew Reed–Solomon, linearized Reed–Solomon, and Gabidulin
codes under standard Lean axioms:

1. **Truncated Frobenius norm powers**: `PaperLib.RankMetric.frobeniusNormPower`,
   conjugation-power identities (`PaperLib.RankMetric.frobeniusNormPower_mul_pow_pred`), and
   `PaperLib.RankMetric.frobeniusAlgHom`.
2. **Lam–Leroy skew evaluation & skew Reed–Solomon codes**: `PaperLib.RankMetric.skewEval`,
   `PaperLib.RankMetric.exists_eq_mul_X_sub_C_add_skewEval`, `PaperLib.RankMetric.degreeLt`, and
   `PaperLib.RankMetric.skewReedSolomonCode`.
3. **Frobenius operator evaluation, LRS, & Gabidulin codes**:
   `PaperLib.RankMetric.frobeniusTwistOp`, `PaperLib.RankMetric.frobeniusOpEval`,
   `PaperLib.RankMetric.linearizedReedSolomonCode`, `PaperLib.RankMetric.skewGabidulinCode`, and
   diagonal equivalences with `PaperLib.RankMetric.skewReedSolomonCode`.
4. **Root-space bound, MSRD/MRD optimality, & $\mathbb{F}_4 / \mathbb{F}_2$ witness**:
   `PaperLib.RankMetric.IsFrobeniusConjugate`,
   `PaperLib.RankMetric.sum_finrank_frobeniusRootSpace_le`, MSRD/MRD dimension and minimum-distance
   theorems, and concrete witnesses over $\mathbb{F}_2$.
-/

public section

namespace PaperLib.RankMetric

open TauCeti (OreExtension)

/-! ### 1. Truncated Frobenius norm powers and Frobenius endomorphisms -/

section FrobeniusNormPower
variable {K : Type*} [CommSemiring K]

/-- The *truncated Frobenius norm power* $N_{q,r}(x) = \prod_{s = 0}^{r - 1} x^{q^s}$. -/
@[expose] def frobeniusNormPower (q : ℕ) (x : K) (r : ℕ) : K :=
  ∏ s ∈ Finset.range r, x ^ (q ^ s)

theorem frobeniusNormPower_def (q : ℕ) (x : K) (r : ℕ) :
    frobeniusNormPower q x r = ∏ s ∈ Finset.range r, x ^ (q ^ s) := rfl

@[simp, grind =] theorem frobeniusNormPower_zero (q : ℕ) (x : K) :
    frobeniusNormPower q x 0 = 1 := by simp [frobeniusNormPower_def]

@[simp, grind =] theorem frobeniusNormPower_succ (q : ℕ) (x : K) (r : ℕ) :
    frobeniusNormPower q x (r + 1) = frobeniusNormPower q x r * x ^ (q ^ r) := by
  rw [frobeniusNormPower_def, Finset.prod_range_succ, ← frobeniusNormPower_def]

/-- Horner-style recursion $N_{q, r + 1}(x) = N_{q, r}(x)^q \cdot x$. -/
theorem frobeniusNormPower_succ' (q : ℕ) (x : K) (r : ℕ) :
    frobeniusNormPower q x (r + 1) = (frobeniusNormPower q x r) ^ q * x := by
  rw [frobeniusNormPower_def, Finset.prod_range_succ', pow_zero, pow_one, frobeniusNormPower_def,
    ← Finset.prod_pow]
  exact congrArg (· * x) (Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, pow_succ])

theorem frobeniusNormPower_one (q : ℕ) (x : K) :
    frobeniusNormPower q x 1 = x := by simp [frobeniusNormPower_succ]

@[simp, grind =] theorem frobeniusNormPower_one_left (q r : ℕ) :
    frobeniusNormPower q (1 : K) r = 1 := by simp [frobeniusNormPower_def]

/-- Multiplicativity of `frobeniusNormPower` in the base element. -/
theorem frobeniusNormPower_mul (q : ℕ) (a b : K) (r : ℕ) :
    frobeniusNormPower q (a * b) r = frobeniusNormPower q a r * frobeniusNormPower q b r := by
  simp only [frobeniusNormPower_def, mul_pow, Finset.prod_mul_distrib]

/-- Telescoping power identity $N_{q,r}(\beta^{q-1}) \cdot \beta = \beta^{q^r}$ for $1 \le q$. -/
theorem frobeniusNormPower_pow_pred (q : ℕ) (hq : 1 ≤ q) (β : K) (r : ℕ) :
    frobeniusNormPower q (β ^ (q - 1)) r * β = β ^ (q ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [frobeniusNormPower_succ, mul_right_comm, ih, ← pow_mul, ← pow_add, ← one_add_mul,
      Nat.add_sub_of_le hq, pow_succ']

/-- Fundamental conjugation-power identity
$N_{q,r}(a \beta^{q-1}) \cdot \beta = N_{q,r}(a) \cdot \beta^{q^r}$ for $1 \le q$. -/
theorem frobeniusNormPower_mul_pow_pred (q : ℕ) (hq : 1 ≤ q) (a β : K) (r : ℕ) :
    frobeniusNormPower q (a * β ^ (q - 1)) r * β = frobeniusNormPower q a r * β ^ (q ^ r) := by
  rw [frobeniusNormPower_mul, mul_assoc, frobeniusNormPower_pow_pred q hq β r]

/-- Truncated Frobenius norm powers of nonzero elements in a domain are nonzero. -/
theorem frobeniusNormPower_ne_zero [NoZeroDivisors K] [Nontrivial K] (q : ℕ) {a : K} (ha : a ≠ 0)
    (r : ℕ) : frobeniusNormPower q a r ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ ha

end FrobeniusNormPower

section FiniteFrobeniusAlgHom
variable (F K : Type*) [Field F] [Finite F] [CommRing K] [Algebra F K]

/-- The canonical $q$-Frobenius $F$-algebra endomorphism $x \mapsto x^{|F|}$. -/
@[expose] noncomputable def frobeniusAlgHom : K →ₐ[F] K where
  toFun x := x ^ Nat.card F
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow Nat.card_pos.ne'
  map_add' x y := by
    rcases subsingleton_or_nontrivial K with _ | _
    · exact Subsingleton.elim _ _
    · have : CharP K (ringChar F) :=
        charP_of_injective_algebraMap (algebraMap F K).injective (ringChar F)
      let _ : Fintype F := Fintype.ofFinite F
      obtain ⟨n, hn_prime, hn⟩ := FiniteField.card F (ringChar F)
      rw [show Nat.card F = ringChar F ^ (n : ℕ) by rw [Nat.card_eq_fintype_card, hn]]
      exact @add_pow_char_pow K _ x y (ringChar F) (n : ℕ) ⟨hn_prime⟩ _
  commutes' c := by
    let _ : Fintype F := Fintype.ofFinite F
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

@[simp, grind =] theorem frobeniusAlgHom_apply (x : K) :
    frobeniusAlgHom F K x = x ^ Nat.card F := rfl

end FiniteFrobeniusAlgHom

/-! ### 2. Lam–Leroy skew evaluation, SkewPolynomial bridge, and Skew Reed–Solomon codes -/

section SkewEvaluation
variable {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K] {θ : K →ₐ[F] K}

/-- Lam–Leroy skew evaluation $P(b) = \sum_r c_r N_{q,r}(b)$ of $P = \sum_r c_r X^r$. -/
@[expose] def skewEval (q : ℕ) (b : K) (P : OreExtension θ 0) : K :=
  P.toFinsupp.sum fun r c ↦ c * frobeniusNormPower q b r

theorem skewEval_def (q : ℕ) (b : K) (P : OreExtension θ 0) :
    skewEval q b P = P.toFinsupp.sum fun r c ↦ c * frobeniusNormPower q b r := rfl

@[simp, grind =] theorem skewEval_zero (q : ℕ) (b : K) :
    skewEval q b (0 : OreExtension θ 0) = 0 := by simp [skewEval_def]

@[simp, grind =] theorem skewEval_add (q : ℕ) (b : K) (P Q : OreExtension θ 0) :
    skewEval q b (P + Q) = skewEval q b P + skewEval q b Q := by
  rw [skewEval_def, skewEval_def, skewEval_def, OreExtension.toFinsupp_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

@[simp, grind =] theorem skewEval_smul (q : ℕ) (b c : K) (P : OreExtension θ 0) :
    skewEval q b (c • P) = c * skewEval q b P := by
  rw [skewEval_def, skewEval_def, OreExtension.toFinsupp_smul,
    Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [smul_eq_mul, mul_assoc]

/-- Left $K$-linear skew evaluation map `OreExtension θ 0 →ₗ[K] K` at $b \in K$. -/
@[expose] def skewEvalLinearMap (q : ℕ) (b : K) : OreExtension θ 0 →ₗ[K] K where
  toFun := skewEval q b; map_add' := skewEval_add q b
  map_smul' c P := by simp [skewEval_smul]

@[simp, grind =] theorem skewEvalLinearMap_apply (q : ℕ) (b : K) (P : OreExtension θ 0) :
    skewEvalLinearMap q b P = skewEval q b P := rfl

@[simp, grind =] theorem skewEval_monomial (q : ℕ) (b : K) (r : ℕ) (c : K) :
    skewEval q b (OreExtension.monomial (σ := θ) (δ := 0) r c) =
      c * frobeniusNormPower q b r := by simp [skewEval_def]

@[simp, grind =] theorem skewEval_C (q : ℕ) (b c : K) :
    skewEval q b (OreExtension.C (σ := θ) (δ := 0) c) = c := by
  rw [← OreExtension.monomial_zero_left, skewEval_monomial, frobeniusNormPower_zero, mul_one]

@[simp, grind =] theorem skewEval_one (q : ℕ) (b : K) :
    skewEval q b (1 : OreExtension θ 0) = 1 := by rw [← OreExtension.C_one, skewEval_C]

@[simp, grind =] theorem skewEval_X_pow (q : ℕ) (b : K) (r : ℕ) :
    skewEval q b ((OreExtension.X (σ := θ) (δ := 0)) ^ r) = frobeniusNormPower q b r := by
  rw [OreExtension.X_pow_eq_monomial, skewEval_monomial, one_mul]

@[simp, grind =] theorem skewEval_X (q : ℕ) (b : K) :
    skewEval q b (OreExtension.X (σ := θ) (δ := 0)) = b := by
  simpa using skewEval_X_pow (θ := θ) q b 1

@[simp, grind =] theorem skewEval_C_mul (q : ℕ) (b c : K) (P : OreExtension θ 0) :
    skewEval q b (OreExtension.C c * P) = c * skewEval q b P := by
  rw [← OreExtension.smul_eq_C_mul, skewEval_smul]

@[simp, grind =] theorem skewEval_X_mul (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (b : K)
    (P : OreExtension θ 0) : skewEval q b (OreExtension.X * P) = θ (skewEval q b P) * b := by
  induction P using OreExtension.induction_on with
  | zero => simp
  | add r c P _ _ ih =>
    rw [mul_add, skewEval_add, skewEval_add, ih, OreExtension.X_mul_monomial,
      TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply,
      map_zero (OreExtension.monomial (σ := θ) (δ := 0) r), add_zero, skewEval_monomial,
      skewEval_monomial, frobeniusNormPower_succ', map_add, map_mul, hθ,
      hθ (frobeniusNormPower q b r)]
    ring

/-- $F$-algebra isomorphism between `OreExtension θ 0` and Mathlib's `SkewPolynomial K`. -/
@[expose] noncomputable def frobeniusSkewPolynomialAlgEquiv
    [MulSemiringAction (Multiplicative ℕ) K] [SMulCommClass (Multiplicative ℕ) F K]
    (hθ : ∀ a : K, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = θ a) :
    OreExtension θ 0 ≃ₐ[F] SkewPolynomial K := OreExtension.skewPolynomialAlgEquiv hθ

/-- Lam–Leroy skew evaluation on Mathlib's `SkewPolynomial K`. -/
@[expose] def skewPolynomialEval (q : ℕ) (b : K) (P : SkewPolynomial K) : K :=
  P.sum fun r c ↦ c * frobeniusNormPower q b r

theorem skewPolynomialEval_def (q : ℕ) (b : K) (P : SkewPolynomial K) :
    skewPolynomialEval q b P = P.sum fun r c ↦ c * frobeniusNormPower q b r := rfl

/-- Skew evaluation on `OreExtension θ 0` coincides with `skewPolynomialEval`. -/
theorem skewPolynomialEval_frobeniusSkewPolynomialAlgEquiv
    [MulSemiringAction (Multiplicative ℕ) K] [SMulCommClass (Multiplicative ℕ) F K]
    (hθ : ∀ a : K, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = θ a) (q : ℕ) (b : K)
    (P : OreExtension θ 0) :
    skewPolynomialEval q b (frobeniusSkewPolynomialAlgEquiv hθ P) = skewEval q b P := by
  rw [skewPolynomialEval_def, SkewPolynomial.sum_def, skewEval_def, Finsupp.sum]
  have hsupp : (frobeniusSkewPolynomialAlgEquiv hθ P).support = P.toFinsupp.support := by
    ext n; simp only [SkewPolynomial.mem_support_iff, Finsupp.mem_support_iff,
      frobeniusSkewPolynomialAlgEquiv, OreExtension.skewPolynomialAlgEquiv_apply,
      OreExtension.coeff_skewPolynomialEquiv, OreExtension.coeff_def]
  rw [hsupp]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [frobeniusSkewPolynomialAlgEquiv, OreExtension.skewPolynomialAlgEquiv_apply,
      OreExtension.coeff_skewPolynomialEquiv, OreExtension.coeff_def]

/-- The $K$-submodule of Ore polynomials in $K[X; \theta_q]$ of degree strictly less than $k$. -/
@[expose] def degreeLt (k : ℕ) : Submodule K (OreExtension θ 0) where
  carrier := {P | P = 0 ∨ P.natDegree < k}
  zero_mem' := Or.inl rfl
  add_mem' {P Q} hP hQ := by
    rcases hP with rfl | hP; · simpa using hQ
    rcases hQ with rfl | hQ; · simpa using Or.inr hP
    rcases eq_or_ne (P + Q) 0 with h0 | _
    · exact Or.inl h0
    · exact Or.inr ((OreExtension.natDegree_add_le P Q).trans_lt (max_lt hP hQ))
  smul_mem' c {P} hP := by
    rcases hP with rfl | hP; · simp
    rcases eq_or_ne (c • P) 0 with h0 | _
    · exact Or.inl h0
    · rw [OreExtension.smul_eq_C_mul]
      exact Or.inr ((OreExtension.natDegree_mul_le _ _).trans_lt (by simpa using hP))

@[simp, grind =] theorem mem_degreeLt {k : ℕ} {P : OreExtension θ 0} :
    P ∈ degreeLt (θ := θ) k ↔ P = 0 ∨ P.natDegree < k := Iff.rfl

theorem degreeLt_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    degreeLt (θ := θ) k₁ ≤ degreeLt (θ := θ) k₂ := fun _ hP ↦ hP.imp id fun h ↦ lt_of_lt_of_le h hk

/-- The **skew Reed–Solomon code** $\mathrm{SRS}_{q, k}(\mathbf{b}) \le K^\iota$. -/
@[expose] noncomputable def skewReedSolomonCode (q k : ℕ) {ι : Type*} (b : ι → K) :
    Submodule K (ι → K) :=
  (degreeLt (θ := θ) k).map (LinearMap.pi fun j ↦ skewEvalLinearMap (θ := θ) q (b j))

theorem skewReedSolomonCode_def (q k : ℕ) {ι : Type*} (b : ι → K) :
    skewReedSolomonCode (θ := θ) q k b =
      (degreeLt (θ := θ) k).map (LinearMap.pi fun j ↦ skewEvalLinearMap (θ := θ) q (b j)) := rfl

theorem mem_skewReedSolomonCode {q k : ℕ} {ι : Type*} {b : ι → K} {c : ι → K} :
    c ∈ skewReedSolomonCode (θ := θ) q k b ↔
      ∃ P ∈ degreeLt (θ := θ) k, ∀ j : ι, skewEval q (b j) P = c j := by
  simp [skewReedSolomonCode_def, funext_iff]

end SkewEvaluation

section SkewRemainderRing
variable {F K : Type*} [CommSemiring F] [CommRing K] [Algebra F K] {θ : K →ₐ[F] K}

private lemma frobeniusNormPower_eq_oreNormPower (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (b : K)
    (r : ℕ) : frobeniusNormPower q b r = OreExtension.normPower θ 0 b r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [frobeniusNormPower_succ', OreExtension.normPower_succ,
      TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ih, hθ]

private lemma skewEval_eq_oreSkewEval (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (b : K)
    (P : OreExtension θ 0) : skewEval q b P = OreExtension.skewEval b P := by
  rw [skewEval_def, OreExtension.skewEval_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    dsimp only; rw [OreExtension.coeff_def, frobeniusNormPower_eq_oreNormPower q hθ]

/-- **Lam–Leroy right-remainder characterization**: $P = Q (X - b) + P(b)$ over a ring $K$. -/
theorem exists_eq_mul_X_sub_C_add_skewEval (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (b : K)
    (P : OreExtension θ 0) :
    ∃ Q : OreExtension θ 0,
      P = Q * (OreExtension.X - OreExtension.C b) + OreExtension.C (skewEval q b P) := by
  obtain ⟨Q, hQ, _⟩ := OreExtension.existsUnique_mul_X_sub_C_add_C_skewEval b P
  exact ⟨Q, by rwa [skewEval_eq_oreSkewEval q hθ]⟩

/-- Uniqueness of the right-division quotient $Q$ in $P = Q (X - b) + P(b)$. -/
theorem existsUnique_eq_mul_X_sub_C_add_skewEval (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (b : K)
    (P : OreExtension θ 0) :
    ∃! Q : OreExtension θ 0,
      P = Q * (OreExtension.X - OreExtension.C b) + OreExtension.C (skewEval q b P) := by
  rw [skewEval_eq_oreSkewEval q hθ]; exact OreExtension.existsUnique_mul_X_sub_C_add_C_skewEval b P

/-- **Skew factor theorem**: $P(b) = 0 \iff P = Q (X - b)$ for some $Q$. -/
theorem skewEval_eq_zero_iff_exists_mul_X_sub_C (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (b : K)
    (P : OreExtension θ 0) :
    skewEval q b P = 0 ↔
      ∃ Q : OreExtension θ 0, P = Q * (OreExtension.X - OreExtension.C b) := by
  rw [skewEval_eq_oreSkewEval q hθ]; exact OreExtension.skewEval_eq_zero_iff_exists_mul_X_sub_C b P

end SkewRemainderRing

section DegreeLtFinrank
variable {F K : Type*} [CommSemiring F] [Field K] [Algebra F K] {θ : K →ₐ[F] K}

/-- Standard monomial $K$-basis $\{1, X, \dots, X^{k-1}\}$ of `degreeLt k` over a field $K$. -/
noncomputable def degreeLtBasis (k : ℕ) : _root_.Module.Basis (Fin k) K (degreeLt (θ := θ) k) :=
  _root_.Module.Basis.mk
    (v := fun i : Fin k ↦
      ⟨OreExtension.monomial (σ := θ) (δ := 0) (i : ℕ) 1,
        Or.inr (by rw [OreExtension.natDegree_monomial _ one_ne_zero]; exact i.isLt)⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hcoeff := congrArg (fun x : degreeLt (θ := θ) k ↦ OreExtension.coeff x.1 i) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, OreExtension.finsetSum_coeff,
        OreExtension.coeff_smul, OreExtension.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
        mul_zero, ZeroMemClass.coe_zero, OreExtension.coeff_zero, Fin.val_inj,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
      exact hcoeff)
    (by
      rintro ⟨P, hP⟩ _
      rcases hP with rfl | hP; · exact Submodule.zero_mem _
      have hlt_of : ∀ n ∈ P.toFinsupp.support, n < k := fun n hn ↦ lt_of_le_of_lt
        (OreExtension.le_natDegree_of_ne_zero
          (by simpa [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hn)) hP
      have hsum : (⟨P, Or.inr hP⟩ : degreeLt (θ := θ) k) =
          ∑ n ∈ P.toFinsupp.support.attach, OreExtension.coeff P n.1 •
            ⟨OreExtension.monomial (σ := θ) (δ := 0) n.1 1,
              Or.inr (by
                rw [OreExtension.natDegree_monomial _ one_ne_zero]; exact hlt_of n.1 n.2)⟩ := by
        ext : 1
        simp only [Submodule.coe_sum, Submodule.coe_smul, OreExtension.smul_monomial,
          smul_eq_mul, mul_one]
        rw [Finset.sum_attach P.toFinsupp.support fun n ↦
          OreExtension.monomial (σ := θ) (δ := 0) n (OreExtension.coeff P n)]
        exact (OreExtension.sum_monomial_eq P).symm
      rw [hsum]
      exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨n.1, hlt_of n.1 n.2⟩, rfl⟩))

/-- Over a field $K$, the degree-bounded subspace `degreeLt k` has $K$-dimension $k$. -/
@[simp] theorem finrank_degreeLt (k : ℕ) : Module.finrank K (degreeLt (θ := θ) k) = k := by
  rw [Module.finrank_eq_card_basis (degreeLtBasis (θ := θ) k), Fintype.card_fin]

end DegreeLtFinrank

/-! ### 3. Frobenius operator evaluation, Linearized Reed–Solomon, and Gabidulin codes -/

section FrobeniusOpEval
variable {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K] {θ : K →ₐ[F] K}

/-- The $F$-linear twisted Frobenius operator $\mathcal{D}_{a}(\beta) = a \cdot \theta_q(\beta)$. -/
@[expose] def frobeniusTwistOp (a : K) : K →ₗ[F] K := (LinearMap.mulLeft F a).comp θ.toLinearMap

theorem frobeniusTwistOp_def (a : K) :
    frobeniusTwistOp (F := F) (θ := θ) a = (LinearMap.mulLeft F a).comp θ.toLinearMap := rfl

@[simp, grind =] theorem frobeniusTwistOp_apply (a β : K) :
    frobeniusTwistOp (F := F) (θ := θ) a β = a * θ β := rfl

/-- Iterates expand via norm powers: $\mathcal{D}_a^r(\beta) = N_{q,r}(a) \cdot \beta^{q^r}$. -/
theorem frobeniusTwistOp_iterate_apply (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (a β : K) (r : ℕ) :
    (frobeniusTwistOp (F := F) (θ := θ) a)^[r] β = frobeniusNormPower q a r * β ^ (q ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, frobeniusTwistOp_apply, hθ, mul_pow, ← pow_mul,
      ← pow_succ, ← mul_assoc, mul_comm a, ← frobeniusNormPower_succ']

/-- Frobenius operator evaluation $P(\mathcal{D}_a)(\beta) =
\sum_r c_r N_{q,r}(a) \beta^{q^r}$. -/
@[expose] def frobeniusOpEval (q : ℕ) (a β : K) (P : OreExtension θ 0) : K :=
  P.toFinsupp.sum fun r c ↦ c * (frobeniusNormPower q a r * β ^ (q ^ r))

theorem frobeniusOpEval_def (q : ℕ) (a β : K) (P : OreExtension θ 0) :
    frobeniusOpEval q a β P =
      P.toFinsupp.sum fun r c ↦ c * (frobeniusNormPower q a r * β ^ (q ^ r)) := rfl

/-- Operator-iterate expansion $P(\mathcal{D}_a)(\beta) = \sum_r c_r \mathcal{D}_a^r(\beta)$. -/
theorem frobeniusOpEval_eq_sum_iterate (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (a β : K)
    (P : OreExtension θ 0) :
    frobeniusOpEval q a β P =
      P.toFinsupp.sum fun r c ↦ c * ((frobeniusTwistOp (F := F) (θ := θ) a)^[r] β) := by
  rw [frobeniusOpEval_def, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [frobeniusTwistOp_iterate_apply q hθ]

@[simp, grind =] theorem frobeniusOpEval_zero (q : ℕ) (a β : K) :
    frobeniusOpEval q a β (0 : OreExtension θ 0) = 0 := by simp [frobeniusOpEval_def]

@[simp, grind =] theorem frobeniusOpEval_add (q : ℕ) (a β : K) (P Q : OreExtension θ 0) :
    frobeniusOpEval q a β (P + Q) = frobeniusOpEval q a β P + frobeniusOpEval q a β Q := by
  rw [frobeniusOpEval_def, frobeniusOpEval_def, frobeniusOpEval_def, OreExtension.toFinsupp_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

@[simp, grind =] theorem frobeniusOpEval_smul (q : ℕ) (a β c : K) (P : OreExtension θ 0) :
    frobeniusOpEval q a β (c • P) = c * frobeniusOpEval q a β P := by
  rw [frobeniusOpEval_def, frobeniusOpEval_def, OreExtension.toFinsupp_smul,
    Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [smul_eq_mul, mul_assoc]

@[simp, grind =] theorem frobeniusOpEval_monomial (q : ℕ) (a β : K) (r : ℕ) (c : K) :
    frobeniusOpEval q a β (OreExtension.monomial (σ := θ) (δ := 0) r c) =
      c * (frobeniusNormPower q a r * β ^ (q ^ r)) := by simp [frobeniusOpEval_def]

@[simp, grind =] theorem frobeniusOpEval_C (q : ℕ) (a β c : K) :
    frobeniusOpEval q a β (OreExtension.C (σ := θ) (δ := 0) c) = c * β := by
  rw [← OreExtension.monomial_zero_left, frobeniusOpEval_monomial, frobeniusNormPower_zero,
    pow_zero, pow_one, one_mul]

@[simp, grind =] theorem frobeniusOpEval_one (q : ℕ) (a β : K) :
    frobeniusOpEval q a β (1 : OreExtension θ 0) = β := by
  rw [← OreExtension.C_one, frobeniusOpEval_C, one_mul]

@[simp, grind =] theorem frobeniusOpEval_X_pow (q : ℕ) (a β : K) (r : ℕ) :
    frobeniusOpEval q a β ((OreExtension.X (σ := θ) (δ := 0)) ^ r) =
      frobeniusNormPower q a r * β ^ (q ^ r) := by
  rw [OreExtension.X_pow_eq_monomial, frobeniusOpEval_monomial, one_mul]

@[simp, grind =] theorem frobeniusOpEval_X (q : ℕ) (a β : K) :
    frobeniusOpEval q a β (OreExtension.X (σ := θ) (δ := 0)) = a * β ^ q := by
  simpa using frobeniusOpEval_X_pow (θ := θ) q a β 1

/-- Bridge between Frobenius operator evaluation and Lam–Leroy skew evaluation:
$P(\mathcal{D}_a)(\beta) = P(a \beta^{q-1}) \cdot \beta$ for $1 \le q$. -/
theorem frobeniusOpEval_eq_skewEval_mul (q : ℕ) (hq : 1 ≤ q) (a β : K) (P : OreExtension θ 0) :
    frobeniusOpEval q a β P = skewEval q (a * β ^ (q - 1)) P * β := by
  rw [frobeniusOpEval_def, skewEval_def, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [mul_assoc (P.toFinsupp r), ← frobeniusNormPower_mul_pow_pred q hq a β r, ← mul_assoc]

/-- Left multiplication on $K$ as an $F$-algebra homomorphism $K \to_F \mathrm{End}_F(K)$. -/
def leftMulEndAlgHom : K →ₐ[F] Module.End F K where
  toFun := LinearMap.mulLeft F; map_one' := LinearMap.ext fun _ ↦ one_mul _
  map_mul' _ _ := LinearMap.ext fun _ ↦ mul_assoc _ _ _
  map_zero' := LinearMap.ext fun _ ↦ zero_mul _
  map_add' _ _ := LinearMap.ext fun _ ↦ add_mul _ _ _
  commutes' _ := LinearMap.ext fun _ ↦ by simp [Algebra.smul_def]

/-- The $F$-algebra homomorphism $K[X; \theta_q] \to \mathrm{End}_F(K)$ sending $X \mapsto
\mathcal{D}_a$ and $c \mapsto (y \mapsto c y)$. -/
noncomputable def frobeniusOpAlgHom (a : K) : OreExtension θ 0 →ₐ[F] Module.End F K :=
  OreExtension.liftAlgHom (leftMulEndAlgHom (F := F) (K := K))
    (frobeniusTwistOp (F := F) (θ := θ) a) fun c ↦ LinearMap.ext fun y ↦ by
      simp only [mul_apply_eq_comp, frobeniusTwistOp_apply, leftMulEndAlgHom, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeft_apply,
        TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, map_mul]
      ring

theorem frobeniusOpAlgHom_apply (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (a β : K)
    (P : OreExtension θ 0) :
    frobeniusOpAlgHom (F := F) (θ := θ) a P β = frobeniusOpEval q a β P := by
  rw [frobeniusOpEval_eq_sum_iterate q hθ]
  induction P using OreExtension.induction_on with
  | zero => simp
  | add r c P _ _ ih =>
    have hcoeff : (OreExtension.monomial (σ := θ) (δ := 0) r c + P).toFinsupp =
        Finsupp.single r c + P.toFinsupp := by
      rw [OreExtension.toFinsupp_add, OreExtension.toFinsupp_monomial]
    conv_lhs =>
      rw [← OreExtension.C_mul_X_pow_eq_monomial, map_add, LinearMap.add_apply, map_mul,
        map_pow, frobeniusOpAlgHom, OreExtension.liftAlgHom_C, OreExtension.liftAlgHom_X,
        mul_apply_eq_comp]
      change c * (frobeniusTwistOp (F := F) (θ := θ) a ^ r) β +
        frobeniusOpAlgHom (F := F) (θ := θ) a P β
      rw [pow_apply_eq_iterate]
    rw [ih, hcoeff, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _)]

/-- Multiplicativity: $(P Q)(\mathcal{D}_a)(\beta) = P(\mathcal{D}_a)(Q(\mathcal{D}_a)(\beta))$. -/
theorem frobeniusOpEval_mul (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (a β : K)
    (P Q : OreExtension θ 0) :
    frobeniusOpEval q a β (P * Q) = frobeniusOpEval q a (frobeniusOpEval q a β Q) P := by
  rw [← frobeniusOpAlgHom_apply q hθ, ← frobeniusOpAlgHom_apply q hθ,
    ← frobeniusOpAlgHom_apply q hθ, map_mul, mul_apply_eq_comp]

/-- Left $K$-linear evaluation map `P ↦ frobeniusOpEval q a β P`. -/
@[expose] def frobeniusOpEvalLeftLinearMap (q : ℕ) (a β : K) : OreExtension θ 0 →ₗ[K] K where
  toFun := frobeniusOpEval q a β; map_add' := frobeniusOpEval_add q a β
  map_smul' c P := by simp [frobeniusOpEval_smul]

@[simp, grind =] theorem frobeniusOpEvalLeftLinearMap_apply (q : ℕ) (a β : K)
    (P : OreExtension θ 0) :
    frobeniusOpEvalLeftLinearMap q a β P = frobeniusOpEval q a β P := rfl

/-- Right $F$-linear evaluation map `β ↦ frobeniusOpEval q a β P` for fixed $a$ and $P$. -/
noncomputable def frobeniusOpEvalRightLinearMap (a : K) (P : OreExtension θ 0) : K →ₗ[F] K :=
  frobeniusOpAlgHom (F := F) (θ := θ) a P

theorem frobeniusOpEvalRightLinearMap_apply (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) (a β : K)
    (P : OreExtension θ 0) :
    frobeniusOpEvalRightLinearMap (F := F) (θ := θ) a P β = frobeniusOpEval q a β P :=
  frobeniusOpAlgHom_apply q hθ a β P

/-- Diagonal right-multiplication $K$-linear operator $(c_j)_j \mapsto (c_j \gamma_j)_j$. -/
@[expose] def diagMulLinearMap {ι : Type*} (γ : ι → K) : (ι → K) →ₗ[K] (ι → K) where
  toFun c j := c j * γ j; map_add' _ _ := funext fun _ ↦ add_mul _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_assoc _ _ _

@[simp, grind =] theorem diagMulLinearMap_apply {ι : Type*} (γ : ι → K) (c : ι → K) (j : ι) :
    diagMulLinearMap γ c j = c j * γ j := rfl

/-- The **linearized Reed–Solomon code** $\mathrm{LRS}_{q, k}(\mathbf{a}, \boldsymbol{\beta})
\le \prod_{i \in \alpha} K^{\nu_i}$. -/
@[expose] noncomputable def linearizedReedSolomonCode (q k : ℕ) {α : Type*} {ν : α → Type*}
    (a : α → K) (β : ∀ i : α, ν i → K) : Submodule K (∀ i : α, ν i → K) :=
  (degreeLt (θ := θ) k).map
    (LinearMap.pi fun i ↦
      LinearMap.pi fun j ↦ frobeniusOpEvalLeftLinearMap (θ := θ) q (a i) (β i j))

theorem linearizedReedSolomonCode_def (q k : ℕ) {α : Type*} {ν : α → Type*}
    (a : α → K) (β : ∀ i : α, ν i → K) :
    linearizedReedSolomonCode (θ := θ) q k a β =
      (degreeLt (θ := θ) k).map
        (LinearMap.pi fun i ↦
          LinearMap.pi fun j ↦ frobeniusOpEvalLeftLinearMap (θ := θ) q (a i) (β i j)) := rfl

theorem mem_linearizedReedSolomonCode {q k : ℕ} {α : Type*} {ν : α → Type*}
    {a : α → K} {β : ∀ i : α, ν i → K} {c : ∀ i : α, ν i → K} :
    c ∈ linearizedReedSolomonCode (θ := θ) q k a β ↔
      ∃ P ∈ degreeLt (θ := θ) k,
        ∀ (i : α) (j : ν i), frobeniusOpEval q (a i) (β i j) P = c i j := by
  simp [linearizedReedSolomonCode_def, funext_iff]

/-- The **Gabidulin code** $\mathcal{G}_{q, k}(\boldsymbol{\zeta}) \le K^\iota$. -/
@[expose] noncomputable def skewGabidulinCode (q k : ℕ) {ι : Type*} (ζ : ι → K) :
    Submodule K (ι → K) :=
  (degreeLt (θ := θ) k).map
    (LinearMap.pi fun j ↦ frobeniusOpEvalLeftLinearMap (θ := θ) q 1 (ζ j))

theorem skewGabidulinCode_def (q k : ℕ) {ι : Type*} (ζ : ι → K) :
    skewGabidulinCode (θ := θ) q k ζ =
      (degreeLt (θ := θ) k).map
        (LinearMap.pi fun j ↦ frobeniusOpEvalLeftLinearMap (θ := θ) q 1 (ζ j)) := rfl

theorem mem_skewGabidulinCode {q k : ℕ} {ι : Type*} {ζ : ι → K} {c : ι → K} :
    c ∈ skewGabidulinCode (θ := θ) q k ζ ↔
      ∃ P ∈ degreeLt (θ := θ) k, ∀ j : ι, frobeniusOpEval q 1 (ζ j) P = c j := by
  simp [skewGabidulinCode_def, funext_iff]

/-- Currying $K$-linear equivalence $\prod_{i \in \alpha} K^{\nu_i} \simeq_K K^{\sum_i \nu_i}$. -/
@[expose] def piCurryLinearEquiv (α : Type*) (ν : α → Type*) :
    (∀ i : α, ν i → K) ≃ₗ[K] ((Σ i : α, ν i) → K) where
  toFun f p := f p.1 p.2; invFun g i j := g ⟨i, j⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem piCurryLinearEquiv_apply {α : Type*} {ν : α → Type*}
    (f : ∀ i : α, ν i → K) (p : Σ i : α, ν i) : piCurryLinearEquiv α ν f p = f p.1 p.2 := rfl

@[simp, grind =] theorem piCurryLinearEquiv_symm_apply {α : Type*} {ν : α → Type*}
    (g : (Σ i : α, ν i) → K) (i : α) (j : ν i) :
    (piCurryLinearEquiv α ν).symm g i j = g ⟨i, j⟩ := rfl

/-- Single-block $K$-linear equivalence $(\prod_{i \in \alpha} K^{\nu_i}) \simeq_K K^{\nu_{\star}}$
when `[Unique α]`. -/
@[expose] def piUniqueLinearEquiv {α : Type*} [Unique α] (ν : α → Type*) :
    (∀ i : α, ν i → K) ≃ₗ[K] (ν default → K) where
  toFun f := f default; invFun g i := Unique.eq_default i ▸ g
  left_inv f := funext fun i ↦ by cases Unique.eq_default i; rfl
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem piUniqueLinearEquiv_apply {α : Type*} [Unique α] {ν : α → Type*}
    (f : ∀ i : α, ν i → K) : piUniqueLinearEquiv ν f = f default := rfl

/-- **Diagonal equivalence between linearized Reed–Solomon and skew Reed–Solomon codes**. -/
theorem linearizedReedSolomonCode_eq_map_skewReedSolomonCode (q : ℕ) (hq : 1 ≤ q) (k : ℕ)
    {α : Type*} {ν : α → Type*} (a : α → K) (β : ∀ i : α, ν i → K) :
    linearizedReedSolomonCode (θ := θ) q k a β =
      ((skewReedSolomonCode (θ := θ) q k
        (fun p : Σ i : α, ν i ↦ a p.1 * β p.1 p.2 ^ (q - 1))).map
          (diagMulLinearMap (fun p : Σ i : α, ν i ↦ β p.1 p.2))).map
        (piCurryLinearEquiv α ν).symm.toLinearMap := by
  ext c; simp only [mem_linearizedReedSolomonCode, Submodule.mem_map, mem_skewReedSolomonCode,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨P, hP, hc⟩
    refine ⟨fun p : Σ i : α, ν i ↦ skewEval q (a p.1 * β p.1 p.2 ^ (q - 1)) P * β p.1 p.2,
      ⟨_, ⟨P, hP, fun _ ↦ rfl⟩, rfl⟩, funext fun i ↦ funext fun j ↦ ?_⟩
    rw [piCurryLinearEquiv_symm_apply, ← frobeniusOpEval_eq_skewEval_mul q hq, hc]
  · rintro ⟨_, ⟨_, ⟨P, hP, h1⟩, h2⟩, rfl⟩
    exact ⟨P, hP, fun i j ↦ by
      rw [← h2, piCurryLinearEquiv_symm_apply, diagMulLinearMap_apply, ← h1 ⟨i, j⟩,
        frobeniusOpEval_eq_skewEval_mul q hq]⟩

/-- **Diagonal equivalence between Gabidulin and skew Reed–Solomon codes**:
$\mathcal{G}_{q, k}(\boldsymbol{\zeta}) =
\mathrm{SRS}_{q, k}(\boldsymbol{\zeta}^{q-1}) \cdot \mathrm{diag}(\boldsymbol{\zeta})$. -/
theorem skewGabidulinCode_eq_map_skewReedSolomonCode (q : ℕ) (hq : 1 ≤ q) (k : ℕ) {ι : Type*}
    (ζ : ι → K) :
    skewGabidulinCode (θ := θ) q k ζ =
      (skewReedSolomonCode (θ := θ) q k (fun j ↦ ζ j ^ (q - 1))).map (diagMulLinearMap ζ) := by
  ext c; simp only [mem_skewGabidulinCode, Submodule.mem_map, mem_skewReedSolomonCode]
  constructor
  · rintro ⟨P, hP, hc⟩
    refine ⟨fun j ↦ skewEval q (ζ j ^ (q - 1)) P, ⟨P, hP, fun _ ↦ rfl⟩, funext fun j ↦ ?_⟩
    rw [diagMulLinearMap_apply, ← one_mul (ζ j ^ (q - 1)),
      ← frobeniusOpEval_eq_skewEval_mul q hq, hc]
  · rintro ⟨_, ⟨P, hP, h1⟩, rfl⟩
    exact ⟨P, hP, fun j ↦ by
      rw [diagMulLinearMap_apply, ← h1 j, frobeniusOpEval_eq_skewEval_mul q hq, one_mul]⟩

/-- **Single-block specialization**: for `[Unique α]` and $a = 1$,
`linearizedReedSolomonCode` recovers `skewGabidulinCode`. -/
theorem linearizedReedSolomonCode_unique_one_eq_skewGabidulinCode (q k : ℕ) {α : Type*} [Unique α]
    {ν : α → Type*} (β : ∀ i : α, ν i → K) :
    (linearizedReedSolomonCode (θ := θ) q k (fun _ ↦ (1 : K)) β).map
      (piUniqueLinearEquiv ν).toLinearMap = skewGabidulinCode (θ := θ) q k (β default) := by
  ext c; simp only [Submodule.mem_map, mem_linearizedReedSolomonCode, mem_skewGabidulinCode,
    LinearEquiv.coe_coe, piUniqueLinearEquiv_apply]
  constructor
  · rintro ⟨d, ⟨P, hP, hd⟩, rfl⟩; exact ⟨P, hP, fun j ↦ hd default j⟩
  · rintro ⟨P, hP, hc⟩
    exact ⟨fun i j ↦ frobeniusOpEval q 1 (β i j) P, ⟨P, hP, fun _ _ ↦ rfl⟩, funext hc⟩

end FrobeniusOpEval

/-! ### 4. Multi-block root-space dimension bound and MRD / MSRD optimality -/

section RootSpaceDef

/-- Two elements $a, a' \in K$ are *$\theta_q$-conjugate* if $a' = a c^{q - 1}$ for some
nonzero $c \in K$. -/
@[expose] def IsFrobeniusConjugate {K : Type*} [CommSemiring K] (q : ℕ) (a a' : K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ a' = a * c ^ (q - 1)

theorem isFrobeniusConjugate_def {K : Type*} [CommSemiring K] (q : ℕ) (a a' : K) :
    IsFrobeniusConjugate q a a' ↔ ∃ c : K, c ≠ 0 ∧ a' = a * c ^ (q - 1) := Iff.rfl

theorem IsFrobeniusConjugate.refl {K : Type*} [CommSemiring K] [Nontrivial K] (q : ℕ) (a : K) :
    IsFrobeniusConjugate q a a := ⟨1, one_ne_zero, by simp⟩

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {θ : K →ₐ[F] K}

/-- The $F$-linear root space $\{\gamma \in K \mid P(\mathcal{D}_a)(\gamma) = 0\}$. -/
@[expose] noncomputable def frobeniusRootSpace (a : K) (P : OreExtension θ 0) : Submodule F K :=
  LinearMap.ker (frobeniusOpEvalRightLinearMap (F := F) (θ := θ) a P)

theorem frobeniusRootSpace_def (a : K) (P : OreExtension θ 0) :
    frobeniusRootSpace (F := F) (θ := θ) a P =
      LinearMap.ker (frobeniusOpEvalRightLinearMap (F := F) (θ := θ) a P) := rfl

theorem mem_frobeniusRootSpace (q : ℕ) (hθ : ∀ x : K, θ x = x ^ q) {a γ : K}
    {P : OreExtension θ 0} :
    γ ∈ frobeniusRootSpace (F := F) (θ := θ) a P ↔ frobeniusOpEval q a γ P = 0 := by
  rw [frobeniusRootSpace_def, LinearMap.mem_ker, frobeniusOpEvalRightLinearMap_apply q hθ]

end RootSpaceDef

section RootSpaceAndMSRD
variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] {θ : K →ₐ[F] K}

private lemma coeff_sum_monomial {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → K) (n : ℕ) :
    (∑ i ∈ s, Polynomial.monomial (e i) (c i)).coeff n =
      ∑ i ∈ s, if e i = n then c i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_monomial,
      Finsupp.single_apply, ih, Finset.sum_insert ha]

private lemma eval_sum_monomial {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → K) (x : K) :
    Polynomial.eval x (∑ i ∈ s, Polynomial.monomial (e i) (c i)) = ∑ i ∈ s, c i * x ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval_add, Polynomial.eval_monomial, ih,
      Finset.sum_insert ha]

private lemma finite_frobeniusRootSpace (hθ : ∀ x : K, θ x = x ^ Nat.card F) {a : K} (ha : a ≠ 0)
    {P : OreExtension θ 0} (hP : P ≠ 0) : Finite (frobeniusRootSpace (F := F) (θ := θ) a P) := by
  classical
  let q := Nat.card F
  have hq : 1 < q := by
    let _ : Fintype F := Fintype.ofFinite F
    rw [show q = Fintype.card F from Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  let Φ : Polynomial K := ∑ r ∈ P.toFinsupp.support,
    Polynomial.monomial (q ^ r) (OreExtension.coeff P r * frobeniusNormPower q a r)
  have hd_mem : P.natDegree ∈ P.toFinsupp.support := by
    rw [Finsupp.mem_support_iff, ← OreExtension.coeff_def, ← OreExtension.leadingCoeff_def]
    exact OreExtension.leadingCoeff_eq_zero.not.mpr hP
  have hΦ_ne : Φ ≠ 0 := by
    intro h0; have hcoeff : Φ.coeff (q ^ P.natDegree) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [coeff_sum_monomial, Finset.sum_eq_single P.natDegree] at hcoeff
    · simp only [↓reduceIte, mul_eq_zero] at hcoeff
      rcases hcoeff with hlc | hnp
      · rw [← OreExtension.leadingCoeff_def] at hlc
        exact OreExtension.leadingCoeff_eq_zero.not.mpr hP hlc
      · exact frobeniusNormPower_ne_zero q ha P.natDegree hnp
    · intro r hr hrd
      have hlt : r < P.natDegree := lt_of_le_of_ne (OreExtension.le_natDegree_of_ne_zero
        (by simpa [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hr)) hrd
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.pow_lt_pow_right hq hlt).ne
    · exact absurd hd_mem
  have hsub : ∀ γ : frobeniusRootSpace (F := F) (θ := θ) a P, γ.1 ∈ Φ.roots.toFinset := by
    rintro ⟨γ, hγ⟩; rw [Multiset.mem_toFinset, Polynomial.mem_roots hΦ_ne, Polynomial.IsRoot.def]
    have hev : Polynomial.eval γ Φ = frobeniusOpEval q a γ P := by
      rw [eval_sum_monomial, frobeniusOpEval_def, Finsupp.sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [OreExtension.coeff_def, mul_assoc]
    rwa [hev, ← mem_frobeniusRootSpace q hθ]
  exact Finite.of_injective (fun γ ↦ (⟨γ.1, hsub γ⟩ : Φ.roots.toFinset))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma moduleFinite_frobeniusRootSpace (hθ : ∀ x : K, θ x = x ^ Nat.card F) {a : K}
    (ha : a ≠ 0) {P : OreExtension θ 0} (hP : P ≠ 0) :
    Module.Finite F (frobeniusRootSpace (F := F) (θ := θ) a P) :=
  @Module.Finite.of_finite _ _ _ _ _ (finite_frobeniusRootSpace hθ ha hP)

private lemma pow_card_sub_one_eq_one_mem_range {z : K} (hz : z ^ (Nat.card F - 1) = 1) :
    ∃ u : F, algebraMap F K u = z := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq_card : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hlt1 : 1 < Fintype.card F := Fintype.one_lt_card
  let Ψ : Polynomial K := Polynomial.X ^ (Fintype.card F - 1) - 1
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0; have hc : Ψ.coeff (Fintype.card F - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    simp only [Ψ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_one] at hc
    split_ifs at hc <;> [omega; simp at hc]
  let f : Fˣ → K := fun u ↦ algebraMap F K u.1
  have hf_sub : Finset.univ.image f ⊆ Ψ.roots.toFinset := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hΨ_ne, Polynomial.IsRoot.def]
    simp only [Ψ, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← map_pow, FiniteField.pow_card_sub_one_eq_one u.1 u.ne_zero,
      map_one, sub_self]
  have hcard : Ψ.roots.toFinset.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Units.ext ((algebraMap F K).injective h)),
      Finset.card_univ, Fintype.card_units]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Ψ).trans
      ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
  have hz_mem : z ∈ Ψ.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hΨ_ne, Polynomial.IsRoot.def]
    simp only [Ψ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← hq_card, hz, sub_self]
  rw [← Finset.eq_of_subset_of_card_le hf_sub hcard] at hz_mem
  rcases Finset.mem_image.mp hz_mem with ⟨u, _, rfl⟩; exact ⟨u.1, rfl⟩

private lemma frobeniusRootSpace_factor_restrict (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    {a b₀ : K} {P Q : OreExtension θ 0} (hfac : P = Q * (OreExtension.X - OreExtension.C b₀)) :
    ∃ φ : frobeniusRootSpace (F := F) (θ := θ) a P →ₗ[F]
        frobeniusRootSpace (F := F) (θ := θ) a Q,
      ∀ x ∈ LinearMap.ker φ, (x.1 : K) ≠ 0 → a * (x.1 : K) ^ (Nat.card F - 1) = b₀ := by
  let q := Nat.card F; have hq : 1 ≤ q := Nat.card_pos
  let L := OreExtension.X (σ := θ) (δ := 0) - OreExtension.C b₀
  let T : K →ₗ[F] K := frobeniusOpEvalRightLinearMap (F := F) (θ := θ) a L
  have hT_apply : ∀ γ : K, T γ = a * γ ^ q - b₀ * γ := fun γ ↦ by
    rw [frobeniusOpEvalRightLinearMap_apply q hθ]
    simp only [L, sub_eq_add_neg, frobeniusOpEval_add]
    have hneg : frobeniusOpEval q a γ (-OreExtension.C (σ := θ) (δ := 0) b₀) = -(b₀ * γ) := by
      rw [← neg_one_smul K, frobeniusOpEval_smul, frobeniusOpEval_C]; ring
    rw [frobeniusOpEval_X, hneg]
  have hmap : ∀ γ ∈ frobeniusRootSpace (F := F) (θ := θ) a P,
      T γ ∈ frobeniusRootSpace (F := F) (θ := θ) a Q := fun γ hγ ↦ by
    rw [mem_frobeniusRootSpace q hθ, hfac, frobeniusOpEval_mul q hθ] at hγ
    rw [mem_frobeniusRootSpace q hθ]
    change frobeniusOpEval q a (frobeniusOpEval q a γ L) Q = 0 at hγ
    rwa [← frobeniusOpEvalRightLinearMap_apply q hθ a γ L] at hγ
  refine ⟨T.restrict hmap, fun ⟨γ, _⟩ hx hγ_ne ↦ ?_⟩
  have hγ : a * γ ^ q - b₀ * γ = 0 := by
    rw [← hT_apply γ]; exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  rw [sub_eq_zero, show γ ^ q = γ ^ (q - 1) * γ by rw [← pow_succ, Nat.sub_add_cancel hq],
    ← mul_assoc] at hγ
  exact mul_right_cancel₀ hγ_ne hγ

private lemma finrank_frobeniusRootSpace_mul_X_sub_C_eq_le (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    {a₀ γ₀ : K} (ha₀ : a₀ ≠ 0) (hγ₀ : γ₀ ≠ 0) {P Q : OreExtension θ 0} (hP : P ≠ 0)
    (hfac : P = Q * (OreExtension.X - OreExtension.C (a₀ * γ₀ ^ (Nat.card F - 1)))) :
    Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) a₀ P) ≤
      Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) a₀ Q) + 1 := by
  let q := Nat.card F; have hQ : Q ≠ 0 := by rintro rfl; simp [hfac] at hP
  have := moduleFinite_frobeniusRootSpace hθ ha₀ hP
  have := moduleFinite_frobeniusRootSpace hθ ha₀ hQ
  obtain ⟨φ, hker_eq⟩ := frobeniusRootSpace_factor_restrict (F := F) (a := a₀) hθ hfac
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrng_le : Module.finrank F (LinearMap.range φ) ≤
      Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) a₀ Q) := Submodule.finrank_le _
  have hker_sub : ∀ x ∈ LinearMap.ker φ, (x.1 : K) ∈ Submodule.span F ({γ₀} : Set K) := by
    rintro ⟨γ, hγP⟩ hx
    rcases eq_or_ne γ 0 with rfl | hγ_ne; · exact Submodule.zero_mem _
    have h2 : γ ^ (q - 1) = γ₀ ^ (q - 1) := mul_left_cancel₀ ha₀ (hker_eq ⟨γ, hγP⟩ hx hγ_ne)
    obtain ⟨u, hu⟩ := pow_card_sub_one_eq_one_mem_range (z := γ * γ₀⁻¹)
      (by rw [mul_pow, h2, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hγ₀)])
    exact Submodule.mem_span_singleton.mpr
      ⟨u, by rw [Algebra.smul_def, hu, inv_mul_cancel_right₀ hγ₀]⟩
  let ψ : LinearMap.ker φ →ₗ[F] LinearMap.range (LinearMap.toSpanSingleton F K γ₀) :=
    { toFun := fun x ↦ ⟨(x.1 : K), (LinearMap.span_singleton_eq_range F K γ₀) ▸ hker_sub x x.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker_le : Module.finrank F (LinearMap.ker φ) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_injective (f := ψ) fun _ _ h ↦
      Subtype.ext (Subtype.ext (Subtype.mk.inj h))).trans
      ((LinearMap.finrank_range_le _).trans (Module.finrank_self F).le)
  omega

private lemma finrank_frobeniusRootSpace_mul_X_sub_C_ne_le (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    {a a₀ γ₀ : K} (ha : a ≠ 0) (hγ₀ : γ₀ ≠ 0)
    (hnc : ¬ IsFrobeniusConjugate (Nat.card F) a₀ a) {P Q : OreExtension θ 0} (hP : P ≠ 0)
    (hfac : P = Q * (OreExtension.X - OreExtension.C (a₀ * γ₀ ^ (Nat.card F - 1)))) :
    Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) a P) ≤
      Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) a Q) := by
  have hQ : Q ≠ 0 := by rintro rfl; simp [hfac] at hP
  have := moduleFinite_frobeniusRootSpace hθ ha hP
  have := moduleFinite_frobeniusRootSpace hθ ha hQ
  obtain ⟨φ, hker_eq⟩ := frobeniusRootSpace_factor_restrict (F := F) (a := a) hθ hfac
  refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨γ, hγP⟩ hx
  suffices γ = 0 by subst this; rfl
  by_contra hγ_ne; have h1 := hker_eq ⟨γ, hγP⟩ hx hγ_ne
  refine hnc ⟨γ₀ * γ⁻¹, mul_ne_zero hγ₀ (inv_ne_zero hγ_ne), ?_⟩
  rw [mul_pow, ← mul_assoc, ← h1, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hγ_ne)]

/-- **Multi-block root-space dimension bound** (Lam–Leroy 1988; Martínez-Peñas 2018):
for pairwise non-$\theta_q$-conjugate nonzero multipliers $(a_i)_{i \in \alpha}$ and any nonzero
Ore polynomial $P \in K[X; \theta_q]$,
$\sum_{i \in \alpha} \dim_F \{\gamma \in K \mid P(\mathcal{D}_{a_i})(\gamma) = 0\} \le \deg P$. -/
theorem sum_finrank_frobeniusRootSpace_le (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    {α : Type*} [Fintype α] {a : α → K} (ha_ne : ∀ i : α, a i ≠ 0)
    (ha_conj : Pairwise (fun i j ↦ ¬ IsFrobeniusConjugate (Nat.card F) (a i) (a j)))
    {P : OreExtension θ 0} (hP : P ≠ 0) :
    ∑ i : α, Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) P) ≤ P.natDegree := by
  classical
  let q := Nat.card F; have hq : 1 ≤ q := Nat.card_pos
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d := ⟨P.natDegree, rfl⟩
  induction d using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    subst hd
    rcases eq_or_ne
        (∑ i : α, Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) P)) 0 with h0 | hne
    · omega
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : α,
        Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i₀) P) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero fun i _ ↦ hall i)
    have hbot : frobeniusRootSpace (F := F) (θ := θ) (a i₀) P ≠ ⊥ := fun h ↦ by
      rw [h, finrank_bot] at hi₀; exact hi₀ rfl
    obtain ⟨γ₀, hγ₀_mem, hγ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    rw [mem_frobeniusRootSpace q hθ, frobeniusOpEval_eq_skewEval_mul q hq] at hγ₀_mem
    have hsk : skewEval q (a i₀ * γ₀ ^ (q - 1)) P = 0 :=
      mul_right_cancel₀ hγ₀ (hγ₀_mem.trans (zero_mul γ₀).symm)
    obtain ⟨Q, hfac⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C q hθ _ P).mp hsk
    have hQ : Q ≠ 0 := by rintro rfl; simp [hfac] at hP
    let L := OreExtension.X (σ := θ) (δ := 0) - OreExtension.C (a i₀ * γ₀ ^ (q - 1))
    have hL_deg : L.natDegree = 1 := by
      dsimp only [L]; rw [← OreExtension.monomial_zero_left]
      have hdegX : (OreExtension.X (σ := θ) (δ := 0)).natDegree = 1 := OreExtension.natDegree_X
      have hle : (OreExtension.X (σ := θ) (δ := 0) -
          OreExtension.monomial (σ := θ) (δ := 0) 0 (a i₀ * γ₀ ^ (q - 1))).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]; refine (OreExtension.natDegree_add_le _ _).trans ?_
        have hneg : (-OreExtension.monomial (σ := θ) (δ := 0) 0
            (a i₀ * γ₀ ^ (q - 1))).natDegree ≤ 0 := by
          rw [← neg_one_smul K, OreExtension.smul_monomial]
          exact OreExtension.natDegree_monomial_le 0 _
        omega
      exact hle.antisymm (OreExtension.le_natDegree_of_ne_zero (by simp))
    have hP_deg : P.natDegree = Q.natDegree + 1 := by
      rw [hfac, OreExtension.natDegree_mul θ.injective hQ (by
        intro hL0; change L = 0 at hL0
        rw [hL0, OreExtension.natDegree_zero] at hL_deg; exact zero_ne_one hL_deg), hL_deg]
    have hIH := ih Q.natDegree (by omega) hQ rfl
    have hstep : ∑ i : α, Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) P) ≤
        (∑ i : α, Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) Q)) + 1 := by
      calc ∑ i : α, Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) P)
        _ ≤ ∑ i : α, (Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) Q) +
              if i = i₀ then 1 else 0) := Finset.sum_le_sum fun i _ ↦ by
            by_cases hi : i = i₀
            · subst hi
              simpa using finrank_frobeniusRootSpace_mul_X_sub_C_eq_le hθ (ha_ne i) hγ₀ hP hfac
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), add_zero]
              exact finrank_frobeniusRootSpace_mul_X_sub_C_ne_le hθ (ha_ne i) hγ₀
                (ha_conj (Ne.symm hi)) hP hfac
        _ = (∑ i : α, Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) Q)) + 1 := by
            simp [Finset.sum_add_distrib]
    omega

omit [Finite F] in
private lemma linearCombination_injective_of_linearIndependent {ι : Type*} [Fintype ι] {v : ι → K}
    (hv : LinearIndependent F v) : Function.Injective (Fintype.linearCombination F v) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hu
  exact funext fun j ↦ (Fintype.linearIndependent_iff.mp hv) u hu j

private lemma finrank_le_frobeniusRootSpace_of_eval_eq_zero (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    {a : K} (ha : a ≠ 0) {P : OreExtension θ 0} (hP : P ≠ 0)
    {ι : Type*} [Fintype ι] {β : ι → K} (hβ : LinearIndependent F β)
    (heval : ∀ j : ι, frobeniusOpEval (Nat.card F) a (β j) P = 0) :
    Fintype.card ι ≤ Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) a P) := by
  have := moduleFinite_frobeniusRootSpace hθ ha hP
  let ψ : (ι → F) →ₗ[F] K := Fintype.linearCombination F β
  have hψ_sub : ∀ u : ι → F, ψ u ∈ frobeniusRootSpace (F := F) (θ := θ) a P := fun u ↦ by
    rw [mem_frobeniusRootSpace (Nat.card F) hθ]; dsimp only [ψ]
    rw [Fintype.linearCombination_apply, ← frobeniusOpEvalRightLinearMap_apply (Nat.card F) hθ,
      map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul, frobeniusOpEvalRightLinearMap_apply (Nat.card F) hθ, heval j, smul_zero]
  have hfin := LinearMap.finrank_le_finrank_of_injective
    (f := ψ.codRestrict (frobeniusRootSpace (F := F) (θ := θ) a P) hψ_sub)
    fun _ _ h ↦ linearCombination_injective_of_linearIndependent hβ (Subtype.mk.inj h)
  rwa [Module.finrank_fintype_fun_eq_card] at hfin

/-- **Minimum sum-rank distance of linearized Reed–Solomon codes**: every nonzero codeword
$c \in \mathrm{LRS}_{q, k}(\mathbf{a}, \boldsymbol{\beta})$ satisfies
$w_{\mathrm{SR}}(c) \ge n - k + 1$, where $n = \sum_{i \in \alpha} |\nu_i|$. -/
theorem linearizedReedSolomonCode_le_sumRankVecWeight (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    (k : ℕ) {α : Type*} [Fintype α] {ν : α → Type*} [∀ i : α, Fintype (ν i)]
    {a : α → K} (ha_ne : ∀ i : α, a i ≠ 0)
    (ha_conj : Pairwise (fun i j ↦ ¬ IsFrobeniusConjugate (Nat.card F) (a i) (a j)))
    {β : ∀ i : α, ν i → K} (hβ : ∀ i : α, LinearIndependent F (β i))
    {c : ∀ i : α, ν i → K} (hc_mem : c ∈ linearizedReedSolomonCode (θ := θ) (Nat.card F) k a β)
    (hc_ne : c ≠ 0) :
    (∑ i : α, Fintype.card (ν i)) - k + 1 ≤ PaperLib.Submodule.sumRankVecWeight F c := by
  rcases lt_or_ge (∑ i : α, Fintype.card (ν i)) k with hnk | hnk
  · rw [Nat.sub_eq_zero_of_le hnk.le, zero_add]
    have hpos : 0 < PaperLib.Submodule.sumRankVecWeight F c := by
      by_contra h0
      rw [not_lt, Nat.le_zero, PaperLib.Submodule.sumRankVecWeight_eq_zero_iff] at h0
      exact hc_ne h0
    omega
  let q := Nat.card F; obtain ⟨P, hP_deg, hP_eval⟩ := mem_linearizedReedSolomonCode.mp hc_mem
  have hP_ne : P ≠ 0 := by
    rintro rfl; apply hc_ne; ext i j
    rw [← hP_eval i j, frobeniusOpEval_zero, Pi.zero_apply, Pi.zero_apply]
  have hP_lt : P.natDegree < k := hP_deg.resolve_left hP_ne
  have hblock : ∀ i : α, Fintype.card (ν i) ≤ PaperLib.Submodule.vecRankWeight F (c i) +
      Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) P) := fun i ↦ by
    have := moduleFinite_frobeniusRootSpace hθ (ha_ne i) hP_ne
    let φ : (ν i → F) →ₗ[F] K := Fintype.linearCombination F (c i)
    let ψ : (ν i → F) →ₗ[F] K := Fintype.linearCombination F (β i)
    have hker_map : ∀ u ∈ LinearMap.ker φ, ψ u ∈ frobeniusRootSpace (F := F) (θ := θ) (a i) P := by
      intro u hu; rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hu
      rw [mem_frobeniusRootSpace q hθ]; dsimp only [ψ]
      rw [Fintype.linearCombination_apply, ← frobeniusOpEvalRightLinearMap_apply q hθ, map_sum]
      have hterm : ∀ j : ν i,
          frobeniusOpEvalRightLinearMap (F := F) (θ := θ) (a i) P (u j • β i j) = u j • c i j :=
        fun j ↦ by rw [map_smul, frobeniusOpEvalRightLinearMap_apply q hθ, hP_eval i j]
      simp_rw [hterm]; exact hu
    have hker_le : Module.finrank F (LinearMap.ker φ) ≤
        Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) P) :=
      LinearMap.finrank_le_finrank_of_injective (f := ψ.restrict hker_map) fun _ _ h ↦
        Subtype.ext (linearCombination_injective_of_linearIndependent (hβ i)
          (congrArg Subtype.val h))
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fintype_fun_eq_card] at hrk
    have hrng : Module.finrank F (LinearMap.range φ) = PaperLib.Submodule.vecRankWeight F (c i) :=
      PaperLib.Submodule.linearCombination_rankWeight F (c i)
    omega
  have hsum_blk : ∑ i : α, Fintype.card (ν i) ≤ PaperLib.Submodule.sumRankVecWeight F c +
      ∑ i : α, Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) P) := by
    rw [PaperLib.Submodule.sumRankVecWeight_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hblock i
  have hroot := sum_finrank_frobeniusRootSpace_le (θ := θ) hθ ha_ne ha_conj hP_ne; omega

private lemma linearizedReedSolomonEval_injective (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    (k : ℕ) {α : Type*} [Fintype α] {ν : α → Type*} [∀ i : α, Fintype (ν i)]
    (hk : k ≤ ∑ i : α, Fintype.card (ν i)) {a : α → K} (ha_ne : ∀ i : α, a i ≠ 0)
    (ha_conj : Pairwise (fun i j ↦ ¬ IsFrobeniusConjugate (Nat.card F) (a i) (a j)))
    {β : ∀ i : α, ν i → K} (hβ : ∀ i : α, LinearIndependent F (β i)) :
    Function.Injective ((LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
      frobeniusOpEvalLeftLinearMap (θ := θ) (Nat.card F) (a i) (β i j)).domRestrict
        (degreeLt (θ := θ) k)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ⟨P, hP⟩ hker
  rw [LinearMap.mem_ker] at hker; by_contra hP_ne
  have hP0 : P ≠ 0 := fun h ↦ hP_ne (Subtype.ext h)
  have hsum0 : ∑ i : α, Fintype.card (ν i) ≤
      ∑ i : α, Module.finrank F (frobeniusRootSpace (F := F) (θ := θ) (a i) P) :=
    Finset.sum_le_sum fun i _ ↦
      finrank_le_frobeniusRootSpace_of_eval_eq_zero hθ (ha_ne i) hP0 (hβ i) fun j ↦
        congr_fun (congr_fun hker i) j
  have hroot := sum_finrank_frobeniusRootSpace_le (θ := θ) hθ ha_ne ha_conj hP0
  have hP_lt : P.natDegree < k := hP.resolve_left hP0; omega

/-- **Dimension of linearized Reed–Solomon codes**: for $k \le n = \sum_{i \in \alpha} |\nu_i|$,
$\dim_K \mathrm{LRS}_{q, k}(\mathbf{a}, \boldsymbol{\beta}) = k$. -/
theorem finrank_linearizedReedSolomonCode (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    (k : ℕ) {α : Type*} [Fintype α] {ν : α → Type*} [∀ i : α, Fintype (ν i)]
    (hk : k ≤ ∑ i : α, Fintype.card (ν i)) {a : α → K} (ha_ne : ∀ i : α, a i ≠ 0)
    (ha_conj : Pairwise (fun i j ↦ ¬ IsFrobeniusConjugate (Nat.card F) (a i) (a j)))
    {β : ∀ i : α, ν i → K} (hβ : ∀ i : α, LinearIndependent F (β i)) :
    Module.finrank K (linearizedReedSolomonCode (θ := θ) (Nat.card F) k a β) = k := by
  let ev := (LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    frobeniusOpEvalLeftLinearMap (θ := θ) (Nat.card F) (a i) (β i j)).domRestrict
      (degreeLt (θ := θ) k)
  have hrng : LinearMap.range ev = linearizedReedSolomonCode (θ := θ) (Nat.card F) k a β := by
    ext c; simp [ev, linearizedReedSolomonCode_def]
  rw [← hrng, LinearMap.finrank_range_of_inj
    (linearizedReedSolomonEval_injective hθ k hk ha_ne ha_conj hβ), finrank_degreeLt]

omit [Finite F] in
/-- **MSRD optimality (Singleton bound tightness)**: when $1 \le k \le n = \sum_{i \in \alpha}
|\nu_i|$, there exists a nonzero codeword in $\mathrm{LRS}_{q, k}(\mathbf{a}, \boldsymbol{\beta})$
of exact sum-rank weight $n - k + 1$. -/
theorem exists_linearizedReedSolomonCode_sumRankVecWeight_eq [Finite F]
    (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    (k : ℕ) (hk1 : 1 ≤ k) {α : Type*} [Fintype α] {ν : α → Type*} [∀ i : α, Fintype (ν i)]
    (hk : k ≤ ∑ i : α, Fintype.card (ν i)) {a : α → K} (ha_ne : ∀ i : α, a i ≠ 0)
    (ha_conj : Pairwise (fun i j ↦ ¬ IsFrobeniusConjugate (Nat.card F) (a i) (a j)))
    {β : ∀ i : α, ν i → K} (hβ : ∀ i : α, LinearIndependent F (β i)) :
    ∃ c ∈ linearizedReedSolomonCode (θ := θ) (Nat.card F) k a β,
      c ≠ 0 ∧ PaperLib.Submodule.sumRankVecWeight F c = (∑ i : α, Fintype.card (ν i)) - k + 1 := by
  classical
  have : Module.Finite K (degreeLt (θ := θ) k) := Module.Finite.of_basis (degreeLtBasis (θ := θ) k)
  obtain ⟨S, _, hS_card⟩ :=
    Finset.exists_subset_card_eq (n := k - 1) (s := (Finset.univ : Finset (Σ i : α, ν i)))
      (by rw [Finset.card_univ, Fintype.card_sigma]; omega)
  let res : degreeLt (θ := θ) k →ₗ[K] (S → K) := LinearMap.pi fun s : S ↦
    (frobeniusOpEvalLeftLinearMap (θ := θ) (Nat.card F) (a s.1.1) (β s.1.1 s.1.2)).domRestrict
      (degreeLt (θ := θ) k)
  have hker_pos : 0 < Module.finrank K (LinearMap.ker res) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker res; rw [finrank_degreeLt] at hrk
    have hrng_le : Module.finrank K (LinearMap.range res) ≤ k - 1 :=
      (Submodule.finrank_le _).trans
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS_card])
    omega
  have hker_ne_bot : LinearMap.ker res ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos; exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨Psub, hP_ker, hP_ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  let ev := (LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    frobeniusOpEvalLeftLinearMap (θ := θ) (Nat.card F) (a i) (β i j)).domRestrict
      (degreeLt (θ := θ) k)
  let c : ∀ i : α, ν i → K := ev Psub
  have hc_mem : c ∈ linearizedReedSolomonCode (θ := θ) (Nat.card F) k a β :=
    Submodule.mem_map_of_mem Psub.2
  have hc_ne : c ≠ 0 := fun hc0 ↦
    hP_ne_sub (linearizedReedSolomonEval_injective hθ k hk ha_ne ha_conj hβ
      (hc0.trans (map_zero ev).symm))
  have hge := linearizedReedSolomonCode_le_sumRankVecWeight (θ := θ) hθ k ha_ne ha_conj hβ
    hc_mem hc_ne
  have hle : PaperLib.Submodule.sumRankVecWeight F c ≤ (∑ i : α, Fintype.card (ν i)) - k + 1 := by
    let Si := fun i : α ↦ Finset.univ.filter fun j : ν i ↦ (⟨i, j⟩ : Σ i, ν i) ∈ S
    have hSi_sum : ∑ i : α, (Si i).card = S.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦
        (Finset.card_bij (s := S.filter fun p : Σ i, ν i ↦ p.1 = i) (t := Si i)
          (fun p hp ↦ (Finset.mem_filter.mp hp).2 ▸ p.2)
          (fun ⟨i', j⟩ hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨hpS, hpi⟩; subst hpi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpS⟩)
          (fun ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ h ↦ by
            rcases Finset.mem_filter.mp hp₁ with ⟨_, hpi₁⟩
            rcases Finset.mem_filter.mp hp₂ with ⟨_, hpi₂⟩
            subst hpi₁; subst hpi₂; exact congrArg (Sigma.mk _) h)
          (fun j hj ↦ ⟨⟨i, j⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩)).symm
    have hblk_le : ∀ i : α,
        PaperLib.Submodule.vecRankWeight F (c i) ≤ Fintype.card (ν i) - (Si i).card :=
      fun i ↦ by
      let comp := Finset.univ \ Si i
      let g : (comp → F) →ₗ[F] K := Fintype.linearCombination F (fun j : comp ↦ c i j.1)
      have hspan : PaperLib.Submodule.vecRankSupport F (c i) ≤ LinearMap.range g := by
        rw [PaperLib.Submodule.vecRankSupport_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
        by_cases hj : j ∈ Si i
        · have hc0 : c i j = 0 := congr_fun (LinearMap.mem_ker.mp hP_ker)
            ⟨⟨i, j⟩, (Finset.mem_filter.mp hj).2⟩
          rw [hc0]; exact Submodule.zero_mem _
        · have hjc : j ∈ comp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
          refine ⟨Pi.single ⟨j, hjc⟩ 1, ?_⟩
          rw [Fintype.linearCombination_apply, Finset.sum_eq_single ⟨j, hjc⟩]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro habs; exact absurd (Finset.mem_univ _) habs
      calc PaperLib.Submodule.vecRankWeight F (c i)
        _ ≤ Module.finrank F (LinearMap.range g) := Submodule.finrank_mono hspan
        _ ≤ Module.finrank F (comp → F) := LinearMap.finrank_range_le g
        _ = Fintype.card (ν i) - (Si i).card := by
            rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
            simp [comp, Finset.card_sdiff]
    have hsum_le : ∑ i : α, PaperLib.Submodule.vecRankWeight F (c i) ≤
        (∑ i : α, Fintype.card (ν i)) - ∑ i : α, (Si i).card := by
      rw [← Finset.sum_tsub_distrib]
      · exact Finset.sum_le_sum fun i _ ↦ hblk_le i
      · intro i _; exact Finset.card_le_univ (Si i)
    rw [PaperLib.Submodule.sumRankVecWeight_def]; omega
  exact ⟨c, hc_mem, hc_ne, le_antisymm hle hge⟩

omit [Finite F] in
/-- **Dimension of Gabidulin codes**: for $k \le |\iota|$ and $F$-linearly independent
$\boldsymbol{\zeta} : \iota \to K$, $\dim_K \mathcal{G}_{q, k}(\boldsymbol{\zeta}) = k$. -/
theorem finrank_skewGabidulinCode [Finite F] (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    (k : ℕ) {ι : Type*} [Fintype ι] (hk : k ≤ Fintype.card ι) {ζ : ι → K}
    (hζ : LinearIndependent F ζ) :
    Module.finrank K (skewGabidulinCode (θ := θ) (Nat.card F) k ζ) = k := by
  let β : Unit → ι → K := fun _ ↦ ζ
  rw [← linearizedReedSolomonCode_unique_one_eq_skewGabidulinCode (θ := θ) (Nat.card F) k β,
    LinearEquiv.finrank_map_eq]
  exact finrank_linearizedReedSolomonCode (θ := θ) hθ k (by simpa using hk)
    (fun _ ↦ one_ne_zero) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ hζ)

omit [Finite F] in
/-- **Minimum rank distance of Gabidulin codes**: for $F$-linearly independent evaluation points
$\boldsymbol{\zeta} : \iota \to K$, every nonzero codeword
$c \in \mathcal{G}_{q, k}(\boldsymbol{\zeta})$ satisfies $w_{\mathrm{R}}(c) \ge |\iota| - k + 1$. -/
theorem skewGabidulinCode_le_vecRankWeight [Finite F] (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    (k : ℕ) {ι : Type*} [Fintype ι] {ζ : ι → K} (hζ : LinearIndependent F ζ)
    {c : ι → K} (hc_mem : c ∈ skewGabidulinCode (θ := θ) (Nat.card F) k ζ) (hc_ne : c ≠ 0) :
    Fintype.card ι - k + 1 ≤ PaperLib.Submodule.vecRankWeight F c := by
  let β : Unit → ι → K := fun _ ↦ ζ
  rw [← linearizedReedSolomonCode_unique_one_eq_skewGabidulinCode (θ := θ) (Nat.card F) k β]
    at hc_mem
  rcases Submodule.mem_map.mp hc_mem with ⟨d, hd, rfl⟩
  have hd_ne : d ≠ 0 := fun h ↦ hc_ne (by simp [h])
  simpa using linearizedReedSolomonCode_le_sumRankVecWeight (θ := θ) hθ k
    (fun _ ↦ one_ne_zero) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun _ ↦ hζ) hd hd_ne

omit [Finite F] in
/-- **MRD optimality of Gabidulin codes**: when $1 \le k \le |\iota|$ and $\boldsymbol{\zeta}$
is $F$-linearly independent, there exists a nonzero codeword in
$\mathcal{G}_{q, k}(\boldsymbol{\zeta})$ of exact rank weight $|\iota| - k + 1$. -/
theorem exists_skewGabidulinCode_vecRankWeight_eq [Finite F] (hθ : ∀ x : K, θ x = x ^ Nat.card F)
    (k : ℕ) (hk1 : 1 ≤ k) {ι : Type*} [Fintype ι] (hk : k ≤ Fintype.card ι) {ζ : ι → K}
    (hζ : LinearIndependent F ζ) :
    ∃ c ∈ skewGabidulinCode (θ := θ) (Nat.card F) k ζ,
      c ≠ 0 ∧ PaperLib.Submodule.vecRankWeight F c = Fintype.card ι - k + 1 := by
  let β : Unit → ι → K := fun _ ↦ ζ
  obtain ⟨c', hc'_mem, hc'_ne, hc'_wt⟩ :=
    exists_linearizedReedSolomonCode_sumRankVecWeight_eq (θ := θ) hθ k hk1
      (β := β) (by simpa using hk)
      (fun _ ↦ one_ne_zero) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ hζ)
  refine ⟨c' (), ?_, fun h ↦ hc'_ne (funext fun u ↦ by cases u; exact h), by simpa using hc'_wt⟩
  rw [← linearizedReedSolomonCode_unique_one_eq_skewGabidulinCode (θ := θ) (Nat.card F) k β]
  exact Submodule.mem_map_of_mem hc'_mem

end RootSpaceAndMSRD

/-! ### 5. Non-degenerate concrete witness over $\mathbb{F}_2$ -/

section ConcreteWitnessZMod2

/-- Irreducible quadratic polynomial $X^2 + X + 1 \in \mathbb{F}_2[X]$ generating $\mathbb{F}_4$. -/
@[expose] noncomputable def f2QuadPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

private lemma f2QuadPoly_natDegree : f2QuadPoly.natDegree = 2 := by
  unfold f2QuadPoly; compute_degree!

private lemma irreducible_f2QuadPoly : Irreducible f2QuadPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [f2QuadPoly_natDegree]; decide
  · rw [Polynomial.IsRoot.def, f2QuadPoly, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hx
    fin_cases x <;> revert hx <;> decide

private instance instFactIrreducibleF2QuadPoly : Fact (Irreducible f2QuadPoly) :=
  ⟨irreducible_f2QuadPoly⟩

/-- Concrete norm-power benchmark over
$\mathbb{F}_4 = \mathbb{F}_2[\omega]/(\omega^2 + \omega + 1)$:
$N_{2, 0}(\omega) = 1$, $N_{2, 1}(\omega) = \omega$, and
$N_{2, 2}(\omega) = \omega \cdot \omega^2 = 1$. -/
theorem frobeniusNormPower_zmod_two_ext :
    let ω : AdjoinRoot f2QuadPoly := AdjoinRoot.root f2QuadPoly
    frobeniusNormPower 2 ω 0 = 1 ∧
      frobeniusNormPower 2 ω 1 = ω ∧
      frobeniusNormPower 2 ω 2 = 1 := by
  dsimp only
  have haev : Polynomial.aeval (AdjoinRoot.root f2QuadPoly) f2QuadPoly = 0 :=
    (AdjoinRoot.aeval_eq f2QuadPoly).trans AdjoinRoot.mk_self
  have hroot : AdjoinRoot.root f2QuadPoly ^ 2 + AdjoinRoot.root f2QuadPoly + 1 = 0 := by
    unfold f2QuadPoly at haev
    rwa [map_add, map_add, map_pow, Polynomial.aeval_X, map_one] at haev
  have hcube : AdjoinRoot.root f2QuadPoly ^ 3 = 1 := by
    calc AdjoinRoot.root f2QuadPoly ^ 3
      _ = (AdjoinRoot.root f2QuadPoly - 1) *
            (AdjoinRoot.root f2QuadPoly ^ 2 + AdjoinRoot.root f2QuadPoly + 1) + 1 := by ring
      _ = 1 := by rw [hroot, mul_zero, zero_add]
  refine ⟨frobeniusNormPower_zero 2 _, frobeniusNormPower_one 2 _, ?_⟩
  rw [frobeniusNormPower_succ, frobeniusNormPower_one, pow_one, ← pow_succ', hcube]

/-- Concrete $[2, 1, 2]_4$ Gabidulin MRD code witness over $\mathbb{F}_4 / \mathbb{F}_2$:
for $\boldsymbol{\zeta} = (1, \omega)$, the dimension-$1$ Gabidulin code over $\mathbb{F}_4$ has
every nonzero codeword of full $\mathbb{F}_2$-rank weight $2$. -/
theorem skewGabidulinCode_zmod_two_ext_mrd :
    let K := AdjoinRoot f2QuadPoly
    let θ := frobeniusAlgHom (ZMod 2) K
    let ζ : Fin 2 → K := fun i ↦ if i = 0 then 1 else AdjoinRoot.root f2QuadPoly
    Module.finrank K (skewGabidulinCode (θ := θ) 2 1 ζ) = 1 ∧
      ∀ c ∈ skewGabidulinCode (θ := θ) 2 1 ζ, c ≠ 0 →
        PaperLib.Submodule.vecRankWeight (ZMod 2) c = 2 := by
  dsimp only
  let K := AdjoinRoot f2QuadPoly; let θ := frobeniusAlgHom (ZMod 2) K
  let ζ : Fin 2 → K := fun i ↦ if i = 0 then 1 else AdjoinRoot.root f2QuadPoly
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hθ : ∀ x : K, θ x = x ^ Nat.card (ZMod 2) := fun _ ↦ rfl
  let pb := AdjoinRoot.powerBasis irreducible_f2QuadPoly.ne_zero
  have hdim : pb.dim = 2 := f2QuadPoly_natDegree
  have hli : LinearIndependent (ZMod 2) ζ := by
    have hli0 := pb.basis.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli0 ⊢; intro g hg i
    have hg' : ∑ j : Fin pb.dim, g (Fin.cast hdim j) • pb.basis j = 0 := by
      have h01 : ∑ x : Fin 2, g x • ζ x = g 0 • ζ 0 + g 1 • ζ 1 := Fin.sum_univ_two _
      have hb01 : ∑ j : Fin pb.dim, g (Fin.cast hdim j) • pb.basis j =
          g (Fin.cast hdim ⟨0, by omega⟩) • pb.basis ⟨0, by omega⟩ +
            g (Fin.cast hdim ⟨1, by omega⟩) • pb.basis ⟨1, by omega⟩ := by
        refine (Fintype.sum_equiv (finCongr hdim).symm
          (fun m : Fin 2 ↦ g m • pb.basis (Fin.cast hdim.symm m))
          (fun j : Fin pb.dim ↦ g (Fin.cast hdim j) • pb.basis j) fun m ↦ ?_).symm.trans
            (Fin.sum_univ_two _)
        fin_cases m <;> rfl
      rw [hb01, pb.basis_eq_pow, pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
      simp only [pow_zero, pow_one, ζ, ↓reduceIte, one_ne_zero] at h01 ⊢
      exact h01.symm.trans hg
    have h0 := hli0 (fun j ↦ g (Fin.cast hdim j)) hg' (Fin.cast hdim.symm i)
    fin_cases i <;> simpa using h0
  have hdim_code : Module.finrank K (skewGabidulinCode (θ := θ) 2 1 ζ) = 1 := by
    have h := finrank_skewGabidulinCode (θ := θ) hθ 1 (by rw [Fintype.card_fin]; decide) hli
    rwa [hq] at h
  refine ⟨hdim_code, fun c hc_mem hc_ne ↦ ?_⟩
  have hge : 2 ≤ PaperLib.Submodule.vecRankWeight (ZMod 2) c := by
    have h := skewGabidulinCode_le_vecRankWeight (θ := θ) hθ 1 hli (by rwa [hq]) hc_ne
    rw [Fintype.card_fin] at h; exact h
  have hle : PaperLib.Submodule.vecRankWeight (ZMod 2) c ≤ 2 := by
    have h := PaperLib.Submodule.vecRankWeight_le_card (ZMod 2) c
    rw [Fintype.card_fin] at h; exact h
  omega

end ConcreteWitnessZMod2

end PaperLib.RankMetric
