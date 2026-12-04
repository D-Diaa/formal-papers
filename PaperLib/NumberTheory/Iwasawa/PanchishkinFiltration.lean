/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Locally Algebraic Torus Specializations, Unitary Hodge–Tate Profiles, and Panchishkin Filtrations

This module develops three reusable building blocks in multivariable $p$-adic Iwasawa theory for
unitary groups, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Multivariable locally algebraic torus characters**: algebraic characters
   $t \mapsto \prod_{i=1}^n t_i^{k_i}$ of $(\mathbb{Z}_p^\times)^n$, locally algebraic
   decompositions $\chi(t) = \varepsilon(t) \prod_{i=1}^n t_i^{k_i}$ with open-kernel finite-order
   factor $\varepsilon$, and **uniqueness** of both the algebraic weight $k \in \mathbb{Z}^n$ and
   the finite-order character $\varepsilon$ over any characteristic-zero $\mathbb{Z}_p$-algebra
   field.
2. **Dominant and $(r, s)$-classical unitary weight cones and Hodge–Tate profiles**: the graded
   Hodge–Tate weights of conjugate self-dual $p$-adic Galois representations attached to ordinary
   families on $\mathrm{U}(r, s)$ at split primes $\mathfrak{p}$ and $\mathfrak{p}^c$, together with
   their exact conjugate self-duality symmetry
   $w_{\mathfrak{p}^c}(j) = -w_{\mathfrak{p}}(n - 1 - j) - (n - 1)$.
3. **Greenberg's Panchishkin condition and the shifted-piano criterion**: uniqueness of the
   Panchishkin positive-weight index set for any Hodge–Tate profile, and the exact equivalence
   between Greenberg's Panchishkin condition for the rank-6 induced Rankin–Selberg family on
   $\mathrm{U}(2, 1) \times \mathrm{U}(1, 1)$ and the shifted-piano inequalities
   $k_1 \le k'_1 \le k_2$ and $k_3 \le k'_2$.

## Main definitions

* `Iwasawa.torusAlgChar`: multivariable algebraic torus character
  $(\mathbb{Z}_p^\times)^n \to K^\times$.
* `Iwasawa.IsOpenKernelChar`, `Iwasawa.IsLocallyAlgDecomp`: open congruence kernel predicate and
  locally algebraic character decomposition $\chi = \varepsilon \cdot t^k$.
* `Iwasawa.IsDominantWeight`, `Iwasawa.IsClassicalUnitaryWeight`: dominant and $(r, s)$-classical
  weight cones in $\mathbb{Z}^n$.
* `Iwasawa.unitaryHTWeightP`, `Iwasawa.unitaryHTWeightPc`: graded Hodge–Tate profiles at
  $\mathfrak{p}$ and $\mathfrak{p}^c$.
* `Iwasawa.IsPanchishkinSplit`: Greenberg's Panchishkin splitting predicate ($w > 0$ on $S$,
  $w \le 0$ outside $S$).
* `Iwasawa.u21x11FilPlusWeights`, `Iwasawa.u21x11QuotWeights`, `Iwasawa.u21x11TotalWeights`,
  `Iwasawa.IsShiftedPianoCritical`: the 6 sub-filtration and 6 quotient Hodge–Tate weights for
  $\mathrm{U}(2, 1) \times \mathrm{U}(1, 1)$ and the shifted-piano critical cone.

## Main results

* `Iwasawa.coe_torusAlgChar`, `Iwasawa.one_add_prime_pow_isUnit`,
  `Iwasawa.locallyAlgDecomp_unique`: scalar evaluation of algebraic torus characters, invertibility
  of principal units $1 + p^m \in \mathbb{Z}_p^\times$, and uniqueness of $(k, \varepsilon)$.
* `Iwasawa.unitaryHTWeightPc_eq_dual`: exact conjugate self-duality symmetry between
  $w_{\mathfrak{p}}$ and $w_{\mathfrak{p}^c}$.
* `Iwasawa.isPanchishkinSplit_unique`, `Iwasawa.isPanchishkinSplit_posSet`: existence and
  uniqueness of the Panchishkin positive-weight index set $\{i \mid 0 < w(i)\}$.
* `Iwasawa.u21x11FilPlusWeights_explicit`, `Iwasawa.u21x11QuotWeights_explicit`,
  `Iwasawa.u21x11_panchishkin_iff_shiftedPiano`: explicit weight formulas and exact equivalence
  between Greenberg's Panchishkin condition on $\mathrm{U}(2, 1) \times \mathrm{U}(1, 1)$ and the
  shifted-piano inequalities.

## References

* M. Courtieu and A. A. Panchishkin, *Non-Archimedean $L$-Functions and Arithmetical Siegel Modular
  Forms*, Lecture Notes in Mathematics **1471**, Springer-Verlag, Berlin, 1991,
  `doi:10.1007/b13348`.
* H. Hida, *Modular Forms and Galois Cohomology*, Cambridge University Press, Cambridge, 2000,
  `doi:10.1017/cbo9780511526046`.
* H. Hida, *$p$-Adic Automorphic Forms on Shimura Varieties*, Springer, London, 2004,
  `doi:10.1007/978-1-4684-9390-0`.
* C. Cornut and V. Vatsal, *Nontriviality of Rankin–Selberg $L$-functions and CM points*, in
  *L-Functions and Galois Representations*, Cambridge University Press, 2007,
  `doi:10.1017/cbo9780511721267.005`.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Inventiones
  Mathematicae **195** (2014), 1–277, `doi:10.1007/s00222-013-0448-1`.

## Tags

Iwasawa theory, locally algebraic characters, Hodge–Tate weights, Panchishkin filtration,
unitary groups
-/

public section

namespace Iwasawa

/-! ### Multivariable Locally Algebraic Torus Characters and Uniqueness -/

/-- Multivariable algebraic character $t \mapsto \prod_{i \in \mathrm{Fin}\,n} \iota(t_i)^{k_i}$
from $(\mathbb{Z}_p^\times)^n$ to $K^\times$ along $\iota : \mathbb{Z}_p \to+* K$. -/
@[expose] noncomputable def torusAlgChar {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (ι : ℤ_[p] →+* K) {n : ℕ} (k : Fin n → ℤ) : (Fin n → ℤ_[p]ˣ) →* Kˣ where
  toFun t := ∏ i : Fin n, (Units.map ι.toMonoidHom (t i)) ^ (k i)
  map_one' := by simp
  map_mul' s t := by
    simp only [Pi.mul_apply, map_mul]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ mul_zpow _ _ (k i)

/-- Scalar evaluation of `Iwasawa.torusAlgChar` in the target field `K`. -/
@[simp]
theorem coe_torusAlgChar {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (ι : ℤ_[p] →+* K) {n : ℕ} (k : Fin n → ℤ) (t : Fin n → ℤ_[p]ˣ) :
    (torusAlgChar ι k t : K) = ∏ i : Fin n, ι (t i : ℤ_[p]) ^ (k i) := by
  simp [torusAlgChar]

/-- Predicate that a character $\varepsilon : (\mathbb{Z}_p^\times)^n \to K^\times$ factors through
a finite congruence quotient $\bigl(\mathbb{Z}_p^\times / (1 + p^m \mathbb{Z}_p)\bigr)^n$ for some
$m \ge 1$. -/
@[expose] def IsOpenKernelChar {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {n : ℕ}
    (ε : (Fin n → ℤ_[p]ˣ) →* Kˣ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ t : Fin n → ℤ_[p]ˣ,
    (∀ i : Fin n, (p : ℤ_[p]) ^ m ∣ ((t i : ℤ_[p]) - 1)) → ε t = 1

/-- Predicate that $(k, \varepsilon)$ is a locally algebraic decomposition of a character
$\chi : (\mathbb{Z}_p^\times)^n \to K^\times$ along $\iota : \mathbb{Z}_p \to+* K$. -/
@[expose] def IsLocallyAlgDecomp {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (ι : ℤ_[p] →+* K) {n : ℕ} (χ : (Fin n → ℤ_[p]ˣ) →* Kˣ)
    (k : Fin n → ℤ) (ε : (Fin n → ℤ_[p]ˣ) →* Kˣ) : Prop :=
  IsOpenKernelChar ε ∧ ∀ t : Fin n → ℤ_[p]ˣ, χ t = ε t * torusAlgChar ι k t

/-- Principal unit $1 + p^m \in \mathbb{Z}_p^\times$ for $m \ge 1$. -/
theorem one_add_prime_pow_isUnit {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (1 + (p : ℤ_[p]) ^ m) := by
  rw [PadicInt.isUnit_iff]
  have hp_lt : ‖(p : ℤ_[p]) ^ m‖ < 1 := by
    rw [norm_pow]
    have hp1 : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    exact pow_lt_one₀ (norm_nonneg _) hp1 (by omega)
  have hne : ‖(1 : ℤ_[p])‖ ≠ ‖(p : ℤ_[p]) ^ m‖ := by
    rw [norm_one]
    exact ne_of_gt hp_lt
  rw [PadicInt.norm_add_eq_max_of_ne hne, norm_one, max_eq_left (le_of_lt hp_lt)]

private theorem pow_dvd_ite_unit_sub_one {p : ℕ} [Fact p.Prime] {n m M : ℕ}
    (hm : m ≤ M) (hM : 1 ≤ M) (i j : Fin n) :
    (p : ℤ_[p]) ^ m ∣
      (((if j = i then (one_add_prime_pow_isUnit (p := p) hM).unit else 1 : ℤ_[p]ˣ) :
        ℤ_[p]) - 1) := by
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]
    change (p : ℤ_[p]) ^ m ∣ (1 + (p : ℤ_[p]) ^ M - 1)
    rw [add_sub_cancel_left]
    exact pow_dvd_pow (p : ℤ_[p]) hm
  · simp [hji]

/-- Uniqueness of the weight $k \in \mathbb{Z}^n$ and finite-order character $\varepsilon$ in any
locally algebraic decomposition $\chi = \varepsilon \cdot t^k$ over a characteristic-zero field. -/
theorem locallyAlgDecomp_unique {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (ι : ℤ_[p] →+* K) {n : ℕ} {χ : (Fin n → ℤ_[p]ˣ) →* Kˣ}
    {k₁ k₂ : Fin n → ℤ} {ε₁ ε₂ : (Fin n → ℤ_[p]ˣ) →* Kˣ}
    (h₁ : IsLocallyAlgDecomp ι χ k₁ ε₁) (h₂ : IsLocallyAlgDecomp ι χ k₂ ε₂) :
    k₁ = k₂ ∧ ε₁ = ε₂ := by
  have hk : k₁ = k₂ := by
    rcases h₁.1 with ⟨m₁, hm₁, hker₁⟩
    rcases h₂.1 with ⟨m₂, _, hker₂⟩
    set M := m₁ + m₂
    have hM₁ : m₁ ≤ M := Nat.le_add_right m₁ m₂
    have hM₂ : m₂ ≤ M := Nat.le_add_left m₂ m₁
    have hM_pos : 1 ≤ M := le_trans hm₁ hM₁
    let u : ℤ_[p]ˣ := (one_add_prime_pow_isUnit (p := p) hM_pos).unit
    have hu_val : (u : ℤ_[p]) = ((1 + p ^ M : ℕ) : ℤ_[p]) := by
      change 1 + (p : ℤ_[p]) ^ M = ((1 + p ^ M : ℕ) : ℤ_[p])
      push_cast
      rfl
    ext i
    classical
    let t : Fin n → ℤ_[p]ˣ := fun j ↦ if j = i then u else 1
    have heq_units : ε₁ t * torusAlgChar ι k₁ t = ε₂ t * torusAlgChar ι k₂ t :=
      (h₁.2 t).symm.trans (h₂.2 t)
    rw [hker₁ t (pow_dvd_ite_unit_sub_one hM₁ hM_pos i),
      hker₂ t (pow_dvd_ite_unit_sub_one hM₂ hM_pos i), one_mul, one_mul] at heq_units
    have hprod (k : Fin n → ℤ) :
        (torusAlgChar ι k t : K) = ι (u : ℤ_[p]) ^ (k i) := by
      rw [coe_torusAlgChar, Finset.prod_eq_single i]
      · simp [t]
      · intro j _ hji; simp [t, hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have heq_K : ι (u : ℤ_[p]) ^ (k₁ i) = ι (u : ℤ_[p]) ^ (k₂ i) := by
      simpa only [hprod] using congrArg Units.val heq_units
    rw [hu_val, map_natCast] at heq_K
    set N : ℕ := 1 + p ^ M
    have hN_gt : 1 < N := by
      have hp_pos : 0 < p ^ M := pow_pos (Fact.out : p.Prime).pos M
      omega
    have hcast_Q : ((N : ℚ) ^ k₁ i : ℚ) = (N : ℚ) ^ k₂ i := by
      apply (algebraMap ℚ K).injective
      simpa [map_zpow₀, map_natCast] using heq_K
    have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ne1 : (N : ℚ) ≠ 1 := by exact_mod_cast (ne_of_gt hN_gt)
    exact (zpow_right_inj₀ hN_pos hN_ne1).mp hcast_Q
  refine ⟨hk, ?_⟩
  subst hk
  apply MonoidHom.ext
  intro t
  have heq : ε₁ t * torusAlgChar ι k₁ t = ε₂ t * torusAlgChar ι k₁ t :=
    (h₁.2 t).symm.trans (h₂.2 t)
  exact mul_right_cancel heq

/-! ### Dominant & $(r, s)$-Classical Unitary Weights and Conjugate Self-Dual HT Profiles -/

/-- Dominant algebraic weight $k_0 \le k_1 \le \dots \le k_{n-1}$ in $\mathbb{Z}^n$. -/
@[expose] def IsDominantWeight {n : ℕ} (k : Fin n → ℤ) : Prop :=
  ∀ i j : Fin n, i ≤ j → k i ≤ k j

/-- Equivalence characterization of `Iwasawa.IsDominantWeight`. -/
@[simp]
theorem isDominantWeight_iff {n : ℕ} {k : Fin n → ℤ} :
    IsDominantWeight k ↔ ∀ i j : Fin n, i ≤ j → k i ≤ k j :=
  Iff.rfl

/-- Classical algebraic weight cone for holomorphic families on $\mathrm{U}(r, s)$:
$k_0 \le \dots \le k_{r-1}$, $k_r \le \dots \le k_{r+s-1}$, and the regularity gap
$k_r - k_{r-1} > r + s - 1$ whenever $r \ge 1$ and $s \ge 1$. -/
@[expose] def IsClassicalUnitaryWeight (r s : ℕ) (k : Fin (r + s) → ℤ) : Prop :=
  (∀ i j : Fin (r + s), (i : ℕ) < r → (j : ℕ) < r → i ≤ j → k i ≤ k j) ∧
  (∀ i j : Fin (r + s), r ≤ (i : ℕ) → r ≤ (j : ℕ) → i ≤ j → k i ≤ k j) ∧
  (∀ (hr : 0 < r) (hs : 0 < s),
    (r + s - 1 : ℤ) <
      k ⟨r, Nat.lt_add_of_pos_right hs⟩ - k ⟨r - 1, by omega⟩)

/-- Equivalence characterization of `Iwasawa.IsClassicalUnitaryWeight`. -/
@[simp]
theorem isClassicalUnitaryWeight_iff {r s : ℕ} {k : Fin (r + s) → ℤ} :
    IsClassicalUnitaryWeight r s k ↔
      (∀ i j : Fin (r + s), (i : ℕ) < r → (j : ℕ) < r → i ≤ j → k i ≤ k j) ∧
      (∀ i j : Fin (r + s), r ≤ (i : ℕ) → r ≤ (j : ℕ) → i ≤ j → k i ≤ k j) ∧
      (∀ (hr : 0 < r) (hs : 0 < s),
        (r + s - 1 : ℤ) <
          k ⟨r, Nat.lt_add_of_pos_right hs⟩ - k ⟨r - 1, by omega⟩) :=
  Iff.rfl

/-- Graded Hodge–Tate weight profile at $\mathfrak{p}$ of the ordinary family on $\mathrm{U}(r, s)$
(under the geometric convention $\mathrm{HT}(\mathbb{Q}_p(1)) = 1$):
$-k_j - s - j$ for $0 \le j < r$, and $-k_j + r - j$ for $r \le j < r + s$. -/
@[expose] def unitaryHTWeightP (r s : ℕ) (k : Fin (r + s) → ℤ) (j : Fin (r + s)) : ℤ :=
  if (j : ℕ) < r then -k j - (s : ℤ) - (j : ℤ) else -k j + (r : ℤ) - (j : ℤ)

/-- Graded Hodge–Tate weight profile at $\mathfrak{p}^c$ of the ordinary family on
$\mathrm{U}(r, s)$: $k_{r + s - 1 - j} - r - j$ for $0 \le j < s$, and
$k_{r + s - 1 - j} + s - j$ for $s \le j < r + s$. -/
@[expose] def unitaryHTWeightPc (r s : ℕ) (k : Fin (r + s) → ℤ) (j : Fin (r + s)) : ℤ :=
  let j' : Fin (r + s) := ⟨r + s - 1 - (j : ℕ), by omega⟩
  if (j : ℕ) < s then k j' - (r : ℤ) - (j : ℤ) else k j' + (s : ℤ) - (j : ℤ)

/-- Exact conjugate self-duality identity
$w_{\mathfrak{p}^c}(j) = -w_{\mathfrak{p}}(r + s - 1 - j) - (r + s - 1)$ matching
$V_{\boldsymbol{f}}^\vee \simeq V_{\boldsymbol{f}}^c \otimes
\varepsilon_{\mathrm{cyc}}^{r + s - 1}$. -/
theorem unitaryHTWeightPc_eq_dual (r s : ℕ) (k : Fin (r + s) → ℤ) (j : Fin (r + s)) :
    unitaryHTWeightPc r s k j =
      -unitaryHTWeightP r s k ⟨r + s - 1 - (j : ℕ), by omega⟩ - ((r + s : ℕ) - 1 : ℤ) := by
  have hj_lt : (j : ℕ) < r + s := j.2
  simp only [unitaryHTWeightPc, unitaryHTWeightP]
  split_ifs with hjs hrev <;> omega

/-! ### Greenberg's Panchishkin Splitting and the Shifted-Piano Critical Range -/

/-- Greenberg's Panchishkin condition on an indexed Hodge–Tate profile $w : \iota \to \mathbb{Z}$:
every index in $S$ has strictly positive Hodge–Tate weight ($w(i) > 0$), while every index outside
$S$ has non-positive Hodge–Tate weight ($w(i) \le 0$). -/
@[expose] def IsPanchishkinSplit {ι : Type*} (w : ι → ℤ) (S : Set ι) : Prop :=
  (∀ i ∈ S, 0 < w i) ∧ (∀ i, i ∉ S → w i ≤ 0)

/-- Equivalence characterization of `Iwasawa.IsPanchishkinSplit`. -/
@[simp]
theorem isPanchishkinSplit_iff {ι : Type*} {w : ι → ℤ} {S : Set ι} :
    IsPanchishkinSplit w S ↔ (∀ i ∈ S, 0 < w i) ∧ (∀ i, i ∉ S → w i ≤ 0) :=
  Iff.rfl

/-- Uniqueness of the Panchishkin index set: for any Hodge–Tate profile $w$, at most one subset
$S$ can satisfy Greenberg's Panchishkin condition, namely $\{i \mid 0 < w(i)\}$. -/
theorem isPanchishkinSplit_unique {ι : Type*} {w : ι → ℤ} {S₁ S₂ : Set ι}
    (h₁ : IsPanchishkinSplit w S₁) (h₂ : IsPanchishkinSplit w S₂) :
    S₁ = S₂ := by
  ext i
  refine ⟨fun hi₁ ↦ ?_, fun hi₂ ↦ ?_⟩
  · by_contra hi₂
    exact not_lt_of_ge (h₂.2 i hi₂) (h₁.1 i hi₁)
  · by_contra hi₁
    exact not_lt_of_ge (h₁.2 i hi₁) (h₂.1 i hi₂)

/-- Every integer-valued Hodge–Tate profile admits a canonical Panchishkin set
$\{i \mid 0 < w(i)\}$; the arithmetic content in a family is that a fixed filtration of constant
rank achieves this split simultaneously across all critical specializations. -/
theorem isPanchishkinSplit_posSet {ι : Type*} (w : ι → ℤ) :
    IsPanchishkinSplit w {i | 0 < w i} :=
  ⟨fun _ hi ↦ hi, fun _ hi ↦ not_lt.mp hi⟩

/-- The 6 Hodge–Tate weights of the fixed rank-6 Greenberg sub-filtration
$\mathrm{Fil}^+ \mathbf{V} = (\mathrm{Fil}^+_{\mathfrak{p}} V_{\boldsymbol{f}\boldsymbol{g}}
  \oplus \mathrm{Fil}^+_{\mathfrak{p}^c} V_{\boldsymbol{f}\boldsymbol{g}}) \otimes
  \varepsilon_{\mathrm{cyc}}$ for $\mathrm{U}(2, 1) \times \mathrm{U}(1, 1)$ at weights
$k = (k_1, k_2, k_3)$ and $k' = (k'_1, k'_2)$:
four weights at $\mathfrak{p}$ and two weights at $\mathfrak{p}^c$. -/
@[expose] def u21x11FilPlusWeights (k : Fin 3 → ℤ) (k' : Fin 2 → ℤ) : Fin 6 → ℤ
  | 0 => (unitaryHTWeightP 2 1 k 0) + (-unitaryHTWeightP 1 1 k' 1) + 1
  | 1 => (unitaryHTWeightP 2 1 k 0) + (-unitaryHTWeightP 1 1 k' 0) + 1
  | 2 => (unitaryHTWeightP 2 1 k 1) + (-unitaryHTWeightP 1 1 k' 1) + 1
  | 3 => (unitaryHTWeightP 2 1 k 2) + (-unitaryHTWeightP 1 1 k' 1) + 1
  | 4 => (unitaryHTWeightPc 2 1 k 0) + (-unitaryHTWeightPc 1 1 k' 1) + 1
  | 5 => (unitaryHTWeightPc 2 1 k 1) + (-unitaryHTWeightPc 1 1 k' 1) + 1

/-- The 6 Hodge–Tate weights of the quotient $\mathbf{V} / \mathrm{Fil}^+ \mathbf{V}$ for
$\mathrm{U}(2, 1) \times \mathrm{U}(1, 1)$: two weights at $\mathfrak{p}$ and four weights at
$\mathfrak{p}^c$. -/
@[expose] def u21x11QuotWeights (k : Fin 3 → ℤ) (k' : Fin 2 → ℤ) : Fin 6 → ℤ
  | 0 => (unitaryHTWeightP 2 1 k 1) + (-unitaryHTWeightP 1 1 k' 0) + 1
  | 1 => (unitaryHTWeightP 2 1 k 2) + (-unitaryHTWeightP 1 1 k' 0) + 1
  | 2 => (unitaryHTWeightPc 2 1 k 2) + (-unitaryHTWeightPc 1 1 k' 1) + 1
  | 3 => (unitaryHTWeightPc 2 1 k 0) + (-unitaryHTWeightPc 1 1 k' 0) + 1
  | 4 => (unitaryHTWeightPc 2 1 k 1) + (-unitaryHTWeightPc 1 1 k' 0) + 1
  | 5 => (unitaryHTWeightPc 2 1 k 2) + (-unitaryHTWeightPc 1 1 k' 0) + 1

/-- Combined 12-element Hodge–Tate profile of $\mathbf{V} =
\mathrm{Ind}_{\Gamma_E}^{\Gamma_{\mathbb{Q}}}(V_{\boldsymbol{f}} \otimes V_{\boldsymbol{g}}^\vee
\otimes \varepsilon_{\mathrm{cyc}})$ indexed by `Fin 6 ⊕ Fin 6` (`Sum.inl` for
$\mathrm{Fil}^+ \mathbf{V}$, `Sum.inr` for $\mathbf{V} / \mathrm{Fil}^+ \mathbf{V}$). -/
@[expose] def u21x11TotalWeights (k : Fin 3 → ℤ) (k' : Fin 2 → ℤ) : Fin 6 ⊕ Fin 6 → ℤ :=
  Sum.elim (u21x11FilPlusWeights k k') (u21x11QuotWeights k k')

/-- The shifted-piano critical weight inequalities $k_1 \le k'_1 \le k_2$ and $k_3 \le k'_2$ for
$\mathrm{U}(2, 1) \times \mathrm{U}(1, 1)$. -/
@[expose] def IsShiftedPianoCritical (k : Fin 3 → ℤ) (k' : Fin 2 → ℤ) : Prop :=
  k 0 ≤ k' 0 ∧ k' 0 ≤ k 1 ∧ k 2 ≤ k' 1

/-- Equivalence characterization of `Iwasawa.IsShiftedPianoCritical`. -/
@[simp]
theorem isShiftedPianoCritical_iff {k : Fin 3 → ℤ} {k' : Fin 2 → ℤ} :
    IsShiftedPianoCritical k k' ↔ k 0 ≤ k' 0 ∧ k' 0 ≤ k 1 ∧ k 2 ≤ k' 1 :=
  Iff.rfl

/-- Explicit formulas for all 6 Hodge–Tate weights of $\mathrm{Fil}^+ \mathbf{V}$:
$\{k'_2 - k_1,\, k'_1 - k_1 + 1,\, k'_2 - k_2 - 1,\, k'_2 - k_3 + 1,\, k_3 - k'_1 - 1,\,
  k_2 - k'_1 + 1\}$. -/
theorem u21x11FilPlusWeights_explicit (k : Fin 3 → ℤ) (k' : Fin 2 → ℤ) :
    u21x11FilPlusWeights k k' 0 = k' 1 - k 0 ∧
    u21x11FilPlusWeights k k' 1 = k' 0 - k 0 + 1 ∧
    u21x11FilPlusWeights k k' 2 = k' 1 - k 1 - 1 ∧
    u21x11FilPlusWeights k k' 3 = k' 1 - k 2 + 1 ∧
    u21x11FilPlusWeights k k' 4 = k 2 - k' 0 - 1 ∧
    u21x11FilPlusWeights k k' 5 = k 1 - k' 0 + 1 := by
  simp only [u21x11FilPlusWeights, unitaryHTWeightP, unitaryHTWeightPc, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ↓reduceIte, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceSub, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Explicit formulas for all 6 quotient weights of $\mathbf{V} / \mathrm{Fil}^+ \mathbf{V}$:
$\{k'_1 - k_2,\, k'_1 - k_3 + 2,\, k_1 - k'_1,\, k_3 - k'_2,\, k_2 - k'_2 + 2,\,
  k_1 - k'_2 + 1\}$. -/
theorem u21x11QuotWeights_explicit (k : Fin 3 → ℤ) (k' : Fin 2 → ℤ) :
    u21x11QuotWeights k k' 0 = k' 0 - k 1 ∧
    u21x11QuotWeights k k' 1 = k' 0 - k 2 + 2 ∧
    u21x11QuotWeights k k' 2 = k 0 - k' 0 ∧
    u21x11QuotWeights k k' 3 = k 2 - k' 1 ∧
    u21x11QuotWeights k k' 4 = k 1 - k' 1 + 2 ∧
    u21x11QuotWeights k k' 5 = k 0 - k' 1 + 1 := by
  simp only [u21x11QuotWeights, unitaryHTWeightP, unitaryHTWeightPc, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ↓reduceIte, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceSub, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **Shifted-Piano Panchishkin Theorem**: for any classical unitary weights $k$ of signature
$(2, 1)$ and $k'$ of signature $(1, 1)$, the fixed rank-6 filtration $\mathrm{Fil}^+ \mathbf{V}$
satisfies Greenberg's Panchishkin condition on $\mathbf{V}$ if and only if $(k, k')$ lies in the
shifted-piano critical range $k_1 \le k'_1 \le k_2$ and $k_3 \le k'_2$. -/
theorem u21x11_panchishkin_iff_shiftedPiano {k : Fin 3 → ℤ} {k' : Fin 2 → ℤ}
    (hk : IsClassicalUnitaryWeight 2 1 k) (hk' : IsClassicalUnitaryWeight 1 1 k') :
    IsPanchishkinSplit (u21x11TotalWeights k k') (Set.range Sum.inl) ↔
      IsShiftedPianoCritical k k' := by
  have hk01 : k 0 ≤ k 1 := hk.1 0 1 (by decide) (by decide) (by decide)
  have hk12 : 2 < k 2 - k 1 := by simpa using hk.2.2 (by decide) (by decide)
  have hk'01 : 1 < k' 1 - k' 0 := by simpa using hk'.2.2 (by decide) (by decide)
  rcases u21x11FilPlusWeights_explicit k k' with ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩
  rcases u21x11QuotWeights_explicit k k' with ⟨hq0, hq1, hq2, hq3, hq4, hq5⟩
  constructor
  · intro hpanch
    have hpos1 : 0 < u21x11FilPlusWeights k k' 1 := hpanch.1 (Sum.inl 1) ⟨1, rfl⟩
    have hpos3 : 0 < u21x11FilPlusWeights k k' 3 := hpanch.1 (Sum.inl 3) ⟨3, rfl⟩
    have hpos5 : 0 < u21x11FilPlusWeights k k' 5 := hpanch.1 (Sum.inl 5) ⟨5, rfl⟩
    rw [isShiftedPianoCritical_iff]
    exact ⟨by linarith [hf1, hpos1], by linarith [hf5, hpos5], by linarith [hf3, hpos3]⟩
  · intro hcrit
    rw [isShiftedPianoCritical_iff] at hcrit
    refine ⟨?_, ?_⟩
    · rintro x ⟨i, rfl⟩
      change 0 < u21x11FilPlusWeights k k' i
      fin_cases i
      · change 0 < u21x11FilPlusWeights k k' 0; linarith [hf0, hk01, hk12, hcrit.1, hcrit.2.2]
      · change 0 < u21x11FilPlusWeights k k' 1; linarith [hf1, hcrit.1]
      · change 0 < u21x11FilPlusWeights k k' 2; linarith [hf2, hk12, hcrit.2.2]
      · change 0 < u21x11FilPlusWeights k k' 3; linarith [hf3, hcrit.2.2]
      · change 0 < u21x11FilPlusWeights k k' 4; linarith [hf4, hk12, hcrit.2.1]
      · change 0 < u21x11FilPlusWeights k k' 5; linarith [hf5, hk'01, hk01, hcrit.2.1]
    · intro x hx
      cases x with
      | inl i => exact False.elim (hx ⟨i, rfl⟩)
      | inr i =>
        change u21x11QuotWeights k k' i ≤ 0
        fin_cases i
        · change u21x11QuotWeights k k' 0 ≤ 0; linarith [hq0, hcrit.2.1]
        · change u21x11QuotWeights k k' 1 ≤ 0; linarith [hq1, hk12, hcrit.2.1]
        · change u21x11QuotWeights k k' 2 ≤ 0; linarith [hq2, hcrit.1]
        · change u21x11QuotWeights k k' 3 ≤ 0; linarith [hq3, hcrit.2.2]
        · change u21x11QuotWeights k k' 4 ≤ 0; linarith [hq4, hk12, hcrit.2.2]
        · change u21x11QuotWeights k k' 5 ≤ 0; linarith [hq5, hk01, hk12, hcrit.2.2]

section NonVacuity

example {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] (ι : ℤ_[p] →+* K) {n : ℕ}
    (k : Fin n → ℤ) : IsLocallyAlgDecomp ι (torusAlgChar ι k) k 1 :=
  ⟨⟨1, le_rfl, fun _ _ ↦ rfl⟩, fun _ ↦ (one_mul _).symm⟩

example (n : ℕ) (c : ℤ) : IsDominantWeight (fun _ : Fin n ↦ c) :=
  fun _ _ _ ↦ le_rfl

example :
    IsClassicalUnitaryWeight 2 1 ![0, 1, 4] ∧
      IsClassicalUnitaryWeight 1 1 ![1, 4] ∧
      IsShiftedPianoCritical ![0, 1, 4] ![1, 4] ∧
      IsPanchishkinSplit (u21x11TotalWeights ![0, 1, 4] ![1, 4])
        (Set.range Sum.inl) := by
  have hk : IsClassicalUnitaryWeight 2 1 ![0, 1, 4] :=
    ⟨fun i j _ _ hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
     fun i j hi hj _ ↦ by fin_cases i <;> fin_cases j <;> simp_all,
     fun _ _ ↦ by norm_num⟩
  have hk' : IsClassicalUnitaryWeight 1 1 ![1, 4] :=
    ⟨fun i j hi hj _ ↦ by fin_cases i <;> fin_cases j <;> simp_all,
     fun i j hi hj _ ↦ by fin_cases i <;> fin_cases j <;> simp_all,
     fun _ _ ↦ by norm_num⟩
  have hcrit : IsShiftedPianoCritical ![0, 1, 4] ![1, 4] :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨hk, hk', hcrit, (u21x11_panchishkin_iff_shiftedPiano hk hk').mpr hcrit⟩

end NonVacuity

end Iwasawa
