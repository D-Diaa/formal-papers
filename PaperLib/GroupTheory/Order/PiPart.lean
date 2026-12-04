module

public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import TauCeti.GroupTheory.OrderOfElement.PPart

/-!
# Arithmetic $\pi$-Projections, Canonical $\pi$-Parts, and Commuting LCM Realization

Arithmetic $\pi$-projections `Nat.piProj`, canonical power-based $(\pi', \pi)$-decompositions
(`Monoid.piFreePart`, `Group.piPart`) in monoids and groups, the explicit subgroup witness
`Group.commutingLcmElem` realizing $\mathrm{lcm}(\mathrm{ord}(x), \mathrm{ord}(y))$ for commuting
finite-order elements, sharp extension bounds for `Monoid.exponent` on
$(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ and $\mathbb{Z}/4\mathbb{Z}$, and an
explicit $(\pi', \pi)$-decomposition and LCM calculation in $\mathbb{Z}/12\mathbb{Z}$.

## Main declarations

- `Nat.piProj`: the $\pi$-projection $\prod_{p \in \mathcal{P}(n) \cap \pi} p^{v_p(n)}$.
- `Monoid.piFreeExponent`, `Monoid.piFreePart`: Euler-totient exponent and $\pi'$-part.
- `Group.piPart`: canonical $\pi$-part $(x_{\pi'})^{-1} x$ and `TauCeti.pPart` bridge.
- `Group.commutingLcmElem`: witness $x_\pi y_{\pi'}$ of least-common-multiple order.
- `Subgroup.exponentExists_iff_normal_and_quotient`, `Subgroup.lcm_exponent_normal_quotient_dvd`,
  `Subgroup.exponent_dvd_mul_normal_quotient`, `Subgroup.exponent_eq_mul_of_coprime`.
- `zmodTwoProdFstSubgroup`, `zmodFourTwoSubgroup`, `zmodTwelveGen`: concrete witnesses.
-/

@[expose] public section

/-! ### 1. Arithmetic $\pi$-projections of natural numbers -/

namespace Nat

/-- Arithmetic $\pi$-projection $n_\pi = \prod_{p \in \mathcal{P}(n) \cap \pi} p^{v_p(n)}$. -/
noncomputable def piProj (π : Set ℕ) (n : ℕ) : ℕ :=
  @Finset.prod ℕ ℕ _ (@Finset.filter ℕ (· ∈ π) (Classical.decPred _) n.primeFactors)
    fun p ↦ p ^ n.factorization p

/-- Definitional expansion of `Nat.piProj`. -/
theorem piProj_def (π : Set ℕ) (n : ℕ) :
    piProj π n =
      @Finset.prod ℕ ℕ _ (@Finset.filter ℕ (· ∈ π) (Classical.decPred _) n.primeFactors)
        fun p ↦ p ^ n.factorization p := rfl

/-- Every $\pi$-projection $n_\pi$ is strictly positive. -/
theorem piProj_pos (π : Set ℕ) (n : ℕ) : 0 < piProj π n := by
  classical
  rw [piProj_def]
  exact Finset.prod_pos fun _ hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

/-- Every $\pi$-projection $n_\pi$ is nonzero. -/
theorem piProj_ne_zero (π : Set ℕ) (n : ℕ) : piProj π n ≠ 0 := (piProj_pos π n).ne'

/-- The $\pi$-projection of $0$ is $1$. -/
@[simp, grind =] theorem piProj_zero (π : Set ℕ) : piProj π 0 = 1 := by classical simp [piProj_def]

/-- The $\pi$-projection of $1$ is $1$. -/
@[simp, grind =] theorem piProj_one (π : Set ℕ) : piProj π 1 = 1 := by classical simp [piProj_def]

/-- The $\emptyset$-projection of any natural number $n$ is $1$. -/
@[simp, grind =] theorem piProj_empty (n : ℕ) : piProj ∅ n = 1 := by classical simp [piProj_def]

/-- Valuation of $n_\pi$ at any $p \in \mathbb{N}$: $v_p(n)$ if $p \in \pi$, else $0$. -/
theorem factorization_piProj (π : Set ℕ) (n p : ℕ) :
    (piProj π n).factorization p =
      @ite ℕ (p ∈ π) (Classical.propDecidable _) (n.factorization p) 0 := by
  classical
  rw [piProj_def, Nat.factorization_prod_apply]
  · have hsum : ∀ q ∈ ({q ∈ n.primeFactors | q ∈ π} : Finset ℕ),
        (q ^ n.factorization q).factorization p = if q = p then n.factorization p else 0 := by
      intro q hq
      rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).factorization_pow,
        Finsupp.single_apply]
      split_ifs with hqp
      · subst hqp; rfl
      · rfl
    rw [Finset.sum_congr rfl hsum]
    by_cases hp_mem : p ∈ n.primeFactors
    · by_cases hpπ : p ∈ π
      · rw [ite_eq_left hpπ, Finset.sum_ite_eq']
        exact ite_eq_left (Finset.mem_filter.mpr ⟨hp_mem, hpπ⟩)
      · rw [ite_eq_right hpπ, Finset.sum_ite_eq']
        exact ite_eq_right fun h ↦ hpπ (Finset.mem_filter.mp h).2
    · have hfac0 : n.factorization p = 0 := by
        rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp_mem
      rw [hfac0, ite_self, Finset.sum_ite_eq']
      exact ite_eq_right fun h ↦ hp_mem (Finset.mem_filter.mp h).1
  · exact fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero

/-- A prime $p$ divides $n_\pi$ if and only if $p \in \pi$, $p \mid n$, and $n \neq 0$. -/
theorem prime_dvd_piProj_iff (π : Set ℕ) {n p : ℕ} (hp : p.Prime) :
    p ∣ piProj π n ↔ p ∈ π ∧ p ∣ n ∧ n ≠ 0 := by
  classical
  rw [hp.dvd_iff_one_le_factorization (piProj_ne_zero π n), factorization_piProj]
  by_cases hpπ : p ∈ π
  · by_cases hn : n = 0
    · simp [hpπ, hn]
    · simp [hpπ, hn, hp.dvd_iff_one_le_factorization hn]
  · simp [hpπ]

/-- For $n \neq 0$, projecting onto `Set.univ` recovers $n$. -/
theorem piProj_univ {n : ℕ} (hn : n ≠ 0) : piProj Set.univ n = n := by
  classical
  exact Nat.eq_of_factorization_eq (piProj_ne_zero _ _) hn fun p ↦ by simp [factorization_piProj]

/-- Disjoint-union multiplicativity: $n_{\pi_1 \cup \pi_2} = n_{\pi_1} n_{\pi_2}$. -/
theorem piProj_union_of_disjoint {π₁ π₂ : Set ℕ} (h : Disjoint π₁ π₂) (n : ℕ) :
    piProj (π₁ ∪ π₂) n = piProj π₁ n * piProj π₂ n := by
  classical
  refine Nat.eq_of_factorization_eq (piProj_ne_zero _ _)
    (Nat.mul_ne_zero (piProj_ne_zero _ _) (piProj_ne_zero _ _)) fun p ↦ ?_
  rw [Nat.factorization_mul (piProj_ne_zero _ _) (piProj_ne_zero _ _), Finsupp.add_apply,
    factorization_piProj, factorization_piProj, factorization_piProj]
  by_cases hp₁ : p ∈ π₁
  · simp [hp₁, Set.disjoint_left.mp h hp₁]
  · simp [hp₁]

/-- Projections of $n$ onto disjoint sets $\pi_1$ and $\pi_2$ are coprime. -/
theorem coprime_piProj_of_disjoint {π₁ π₂ : Set ℕ} (h : Disjoint π₁ π₂) (n : ℕ) :
    (piProj π₁ n).Coprime (piProj π₂ n) :=
  Nat.coprime_of_dvd fun _ hp hd₁ hd₂ ↦ Set.disjoint_left.mp h
    ((prime_dvd_piProj_iff π₁ hp).mp hd₁).1 ((prime_dvd_piProj_iff π₂ hp).mp hd₂).1

/-- For any $\pi \subseteq \mathbb{N}$ and $n \in \mathbb{N}$, $\gcd(n_\pi, n_{\pi^c}) = 1$. -/
theorem coprime_piProj_compl (π : Set ℕ) (n : ℕ) : (piProj π n).Coprime (piProj πᶜ n) :=
  coprime_piProj_of_disjoint disjoint_compl_right n

/-- For $n \neq 0$, $n$ factors as the product $n_\pi \cdot n_{\pi^c}$. -/
theorem piProj_mul_piProj_compl (π : Set ℕ) {n : ℕ} (hn : n ≠ 0) :
    piProj π n * piProj πᶜ n = n := by
  rw [← piProj_union_of_disjoint disjoint_compl_right, Set.union_compl_self, piProj_univ hn]

/-- Unconditionally in $\mathbb{N}$, $n_\pi$ divides $n$. -/
theorem piProj_dvd (π : Set ℕ) (n : ℕ) : piProj π n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact ⟨piProj πᶜ n, (piProj_mul_piProj_compl π hn).symm⟩

/-- Iterated $\pi$-projections satisfy $(n_{\pi_2})_{\pi_1} = n_{\pi_1 \cap \pi_2}$. -/
@[simp, grind =] theorem piProj_piProj (π₁ π₂ : Set ℕ) (n : ℕ) :
    piProj π₁ (piProj π₂ n) = piProj (π₁ ∩ π₂) n := by
  classical
  refine Nat.eq_of_factorization_eq (piProj_ne_zero _ _) (piProj_ne_zero _ _) fun p ↦ ?_
  rw [factorization_piProj, factorization_piProj, factorization_piProj]
  by_cases hp₁ : p ∈ π₁ <;> by_cases hp₂ : p ∈ π₂ <;> simp [hp₁, hp₂]

/-- The $\pi$-projection is idempotent: $(n_\pi)_\pi = n_\pi$. -/
theorem piProj_idem (π : Set ℕ) (n : ℕ) : piProj π (piProj π n) = piProj π n := by
  rw [piProj_piProj, Set.inter_self]

/-- Single-prime specialization: for a prime $p$, $n_{\{p\}} = p^{v_p(n)}$. -/
theorem piProj_singleton_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    piProj {p} n = p ^ n.factorization p := by
  classical
  refine Nat.eq_of_factorization_eq (piProj_ne_zero _ _) (pow_ne_zero _ hp.ne_zero) fun q ↦ ?_
  rw [factorization_piProj, hp.factorization_pow, Finsupp.single_apply]
  by_cases hqp : q = p
  · subst hqp; simp
  · simp [hqp, Ne.symm hqp]

/-- Unconditional singleton bridge to `ordProj[p] n` for any $p, n \in \mathbb{N}$. -/
theorem piProj_singleton_eq_ordProj (p n : ℕ) : piProj {p} n = ordProj[p] n := by
  by_cases hp : p.Prime
  · exact piProj_singleton_prime hp n
  · classical
    rw [Nat.ordProj_of_not_prime n p hp]
    refine Nat.eq_of_factorization_eq (piProj_ne_zero _ _) one_ne_zero fun q ↦ ?_
    rw [factorization_piProj, Nat.factorization_one, Finsupp.zero_apply]
    by_cases hqp : q = p
    · subst hqp; simp [Nat.factorization_eq_zero_of_not_prime n hp]
    · simp [hqp]

/-- Unconditional complementary singleton bridge to `ordCompl[p] n` for $n \neq 0$. -/
theorem piProj_compl_singleton_eq_ordCompl {p n : ℕ} (hn : n ≠ 0) :
    piProj {p}ᶜ n = ordCompl[p] n :=
  Nat.eq_of_mul_eq_mul_left (Nat.ordProj_pos n p) <|
    (congrArg (· * piProj {p}ᶜ n) (piProj_singleton_eq_ordProj p n).symm).trans <|
      (piProj_mul_piProj_compl {p} hn).trans (Nat.ordProj_mul_ordCompl_eq_self n p).symm

/-- Single-prime complement: for prime $p$ and $n \neq 0$, $n_{\{p\}^c} = n / p^{v_p(n)}$. -/
theorem piProj_compl_singleton_prime {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    piProj {p}ᶜ n = n / p ^ n.factorization p := by
  rw [piProj_compl_singleton_eq_ordCompl hn, ← piProj_singleton_prime hp n,
    piProj_singleton_eq_ordProj]

end Nat

/-! ### 2. Canonical $\pi'$-part and $\pi$-part of an element -/

namespace Monoid

variable {M M' : Type*} [Monoid M] [Monoid M']

/-- Exponent $e_\pi(x) = (\mathrm{ord}(x)_\pi)^{\varphi(\mathrm{ord}(x)_{\pi^c})}$ for $x \in M$. -/
noncomputable def piFreeExponent (π : Set ℕ) (x : M) : ℕ :=
  (Nat.piProj π (orderOf x)) ^ (Nat.piProj πᶜ (orderOf x)).totient

/-- Definitional expansion of `Monoid.piFreeExponent`. -/
theorem piFreeExponent_def (π : Set ℕ) (x : M) :
    piFreeExponent π x = (Nat.piProj π (orderOf x)) ^ (Nat.piProj πᶜ (orderOf x)).totient := rfl

/-- The canonical $\pi'$-part (or $\pi$-free part) $x_{\pi'} = x^{e_\pi(x)}$ of $x \in M$. -/
noncomputable def piFreePart (π : Set ℕ) (x : M) : M := x ^ piFreeExponent π x

/-- Definitional expansion of `Monoid.piFreePart`. -/
theorem piFreePart_def (π : Set ℕ) (x : M) : piFreePart π x = x ^ piFreeExponent π x := rfl

/-- The $\pi'$-part of $x$ belongs to the submonoid generated by $x$. -/
theorem piFreePart_mem_powers (π : Set ℕ) (x : M) : piFreePart π x ∈ Submonoid.powers x :=
  pow_mem (Submonoid.mem_powers x) _

/-- The $\pi'$-part of $1$ is $1$. -/
@[simp, grind =] theorem piFreePart_one (π : Set ℕ) : piFreePart π (1 : M) = 1 := one_pow _

/-- The $\emptyset'$-part of $x$ is $x$. -/
@[simp, grind =] theorem piFreePart_empty (x : M) : piFreePart ∅ x = x := by
  simp [piFreePart_def, piFreeExponent_def]

/-- Every element of infinite order ($\mathrm{orderOf}(x) = 0$) is its own $\pi'$-part. -/
theorem piFreePart_of_orderOf_eq_zero (π : Set ℕ) {x : M} (hx : orderOf x = 0) :
    piFreePart π x = x := by simp [piFreePart_def, piFreeExponent_def, hx]

/-- Any element $y$ commuting with $x$ commutes with $x_{\pi'}$. -/
theorem commute_piFreePart (π : Set ℕ) {y x : M} (h : Commute y x) :
    Commute y (piFreePart π x) := h.pow_right _

/-- For finite-order $x \in M$, its $\mathbb{N}'$-part (`piFreePart Set.univ x`) is $1$. -/
theorem piFreePart_univ_of_isOfFinOrder {x : M} (hx : IsOfFinOrder x) :
    piFreePart Set.univ x = 1 := by
  simp [piFreePart_def, piFreeExponent_def, Nat.piProj_univ hx.orderOf_pos.ne', pow_orderOf_eq_one]

/-- Injective monoid homomorphisms preserve `Monoid.piFreePart`. -/
theorem _root_.MonoidHom.map_piFreePart_of_injective (π : Set ℕ) (f : M →* M')
    (hf : Function.Injective f) (x : M) : f (piFreePart π x) = piFreePart π (f x) := by
  rw [piFreePart_def, piFreePart_def, map_pow, piFreeExponent_def, piFreeExponent_def,
    orderOf_injective f hf x]

/-- Multiplicative equivalences preserve `Monoid.piFreePart`. -/
@[simp] theorem _root_.MulEquiv.map_piFreePart (π : Set ℕ) (e : M ≃* M') (x : M) :
    e (piFreePart π x) = piFreePart π (e x) :=
  e.toMonoidHom.map_piFreePart_of_injective π e.injective x

private theorem piFreeExponent_pos (π : Set ℕ) (x : M) : 0 < piFreeExponent π x :=
  pow_pos (Nat.piProj_pos π (orderOf x)) _

private theorem piProj_dvd_piFreeExponent (π : Set ℕ) (x : M) :
    Nat.piProj π (orderOf x) ∣ piFreeExponent π x :=
  dvd_pow_self _ (Nat.totient_pos.2 (Nat.piProj_pos πᶜ (orderOf x))).ne'

private theorem piProj_compl_dvd_piFreeExponent_sub_one (π : Set ℕ) (x : M) :
    Nat.piProj πᶜ (orderOf x) ∣ piFreeExponent π x - 1 :=
  (Nat.modEq_iff_dvd' (piFreeExponent_pos π x)).mp
    (Nat.ModEq.pow_totient (Nat.coprime_piProj_compl π (orderOf x))).symm

private theorem gcd_orderOf_piFreeExponent (π : Set ℕ) {x : M} (hx : IsOfFinOrder x) :
    Nat.gcd (orderOf x) (piFreeExponent π x) = Nat.piProj π (orderOf x) := by
  obtain ⟨f, hf⟩ := piProj_dvd_piFreeExponent π x
  have hfm : (Nat.piProj πᶜ (orderOf x)).Coprime f :=
    (Nat.Coprime.coprime_dvd_left ⟨Nat.piProj π (orderOf x), hf.trans (mul_comm _ _)⟩
      ((Nat.coprime_piProj_compl π (orderOf x)).pow_left _)).symm
  have hlhs := (Nat.piProj_mul_piProj_compl π hx.orderOf_pos.ne').symm
  exact (congrArg₂ Nat.gcd hlhs hf).trans (by rw [Nat.gcd_mul_left, hfm.gcd_eq_one, mul_one])

/-- For a finite-order element $x \in M$, $\mathrm{ord}(x_{\pi'}) = \mathrm{ord}(x)_{\pi^c}$. -/
@[simp, grind =] theorem orderOf_piFreePart (π : Set ℕ) {x : M} (hx : IsOfFinOrder x) :
    orderOf (piFreePart π x) = Nat.piProj πᶜ (orderOf x) := by
  rw [piFreePart_def, orderOf_pow' _ (piFreeExponent_pos π x).ne',
    gcd_orderOf_piFreeExponent π hx]
  refine Nat.eq_of_mul_eq_mul_left (Nat.piProj_pos π (orderOf x)) ?_
  rw [Nat.mul_div_cancel' (Nat.piProj_dvd π (orderOf x)),
    Nat.piProj_mul_piProj_compl π hx.orderOf_pos.ne']

/-- For a finite-order element $x \in M$, no prime in $\pi$ divides $\mathrm{ord}(x_{\pi'})$. -/
theorem not_dvd_orderOf_piFreePart_of_mem {π : Set ℕ} {x : M} (hx : IsOfFinOrder x)
    {p : ℕ} (hp : p.Prime) (hpπ : p ∈ π) : ¬ p ∣ orderOf (piFreePart π x) := by
  rw [orderOf_piFreePart π hx, Nat.prime_dvd_piProj_iff πᶜ hp]
  exact fun h ↦ h.1 hpπ

/-- Uniqueness of $x_{\pi'}$: if $s, u$ commute of finite order with $s u = x$, primes of
$\mathrm{ord}(s)$ outside $\pi$, and primes of $\mathrm{ord}(u)$ in $\pi$, then $s = x_{\pi'}$. -/
theorem eq_piFreePart {π : Set ℕ} {x s u : M} (hsu : Commute s u) (hmul : s * u = x)
    (hs_fin : IsOfFinOrder s) (hu_fin : IsOfFinOrder u)
    (hs : ∀ p : ℕ, p.Prime → p ∣ orderOf s → p ∉ π)
    (hu : ∀ p : ℕ, p.Prime → p ∣ orderOf u → p ∈ π) : s = piFreePart π x := by
  have hs0 : orderOf s ≠ 0 := hs_fin.orderOf_pos.ne'
  have hu0 : orderOf u ≠ 0 := hu_fin.orderOf_pos.ne'
  have hcop : (orderOf s).Coprime (orderOf u) :=
    Nat.coprime_of_dvd fun p hp hds hdu ↦ hs p hp hds (hu p hp hdu)
  have hord : orderOf x = orderOf s * orderOf u := by
    rw [← hmul, hsu.orderOf_mul_eq_mul_orderOf_of_coprime hcop]
  have hx0 : orderOf x ≠ 0 := hord ▸ Nat.mul_ne_zero hs0 hu0
  have hproj_u : Nat.piProj π (orderOf x) = orderOf u := by
    classical
    refine Nat.eq_of_factorization_eq (Nat.piProj_ne_zero _ _) hu0 fun p ↦ ?_
    rw [Nat.factorization_piProj, hord, Nat.factorization_mul hs0 hu0, Finsupp.add_apply]
    by_cases hp : p.Prime
    · by_cases hpπ : p ∈ π
      · simp [hpπ, Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hs p hp hd hpπ]
      · simp [hpπ, Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hpπ (hu p hp hd)]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hproj_s : Nat.piProj πᶜ (orderOf x) = orderOf s := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.piProj_pos π (orderOf x)) ?_
    rw [Nat.piProj_mul_piProj_compl π hx0, hproj_u, hord, mul_comm]
  have hu1 : u ^ piFreeExponent π x = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hproj_u ▸ piProj_dvd_piFreeExponent π x)
  have hs1 : s ^ piFreeExponent π x = s := by
    have h1 : 1 ≤ piFreeExponent π x := piFreeExponent_pos π x
    obtain ⟨d, hd⟩ : ∃ d, piFreeExponent π x = d + 1 := ⟨piFreeExponent π x - 1, by omega⟩
    have hsd : s ^ d = 1 := by
      refine orderOf_dvd_iff_pow_eq_one.mp ?_
      have hdvd := piProj_compl_dvd_piFreeExponent_sub_one π x
      rwa [hproj_s, hd, Nat.add_sub_cancel_right] at hdvd
    rw [hd, pow_succ, hsd, one_mul]
  calc
    s = s ^ piFreeExponent π x * u ^ piFreeExponent π x := by rw [hu1, mul_one, hs1]
    _ = (s * u) ^ piFreeExponent π x := (hsu.mul_pow _).symm
    _ = piFreePart π x := by rw [hmul, ← piFreePart_def]

/-- Unconditional single-prime bridge: `Monoid.piFreePart {p} x = TauCeti.pFreePart p x`. -/
theorem piFreePart_singleton_eq_pFreePart {p : ℕ} (hp : p.Prime) (x : M) :
    piFreePart {p} x = TauCeti.pFreePart p x := by
  rcases eq_or_ne (orderOf x) 0 with hx0 | hx0
  · rw [piFreePart_of_orderOf_eq_zero {p} hx0, TauCeti.pFreePart_of_orderOf_eq_zero p hx0]
  · have hx_fin : IsOfFinOrder x := orderOf_pos_iff.mp (Nat.pos_of_ne_zero hx0)
    let x₀ : Mˣ := hx_fin.unit
    have hx₀_val : (x₀ : M) = x := IsOfFinOrder.val_unit hx_fin
    have hx₀_ord : orderOf x₀ = orderOf x := by rw [← hx₀_val, orderOf_units]
    let s₀ : Mˣ := TauCeti.pFreePart p x₀
    let u₀ : Mˣ := TauCeti.pPart p x₀
    have hcomm : Commute (s₀ : M) (u₀ : M) := (TauCeti.commute_pFreePart_pPart p x₀).units_val
    have hmul : (s₀ : M) * (u₀ : M) = x := by
      rw [← Units.val_mul, TauCeti.pFreePart_mul_pPart, hx₀_val]
    have hs_ord : orderOf (s₀ : M) = ordCompl[p] (orderOf x) := by
      rw [orderOf_units, TauCeti.orderOf_pFreePart p x₀, hx₀_ord]
    have hu_ord : orderOf (u₀ : M) = p ^ (orderOf x).factorization p := by
      rw [orderOf_units, TauCeti.orderOf_pPart p x₀, hx₀_ord]
    have hs_ndvd : ¬ p ∣ orderOf (s₀ : M) := hs_ord ▸ Nat.not_dvd_ordCompl hp hx0
    have hs_eq₁ : (s₀ : M) = piFreePart {p} x := by
      refine eq_piFreePart hcomm hmul (orderOf_pos_iff.mp (hs_ord ▸ Nat.ordCompl_pos p hx0))
        (orderOf_pos_iff.mp (hu_ord ▸ pow_pos hp.pos _))
        (fun q _ hdvd hqp ↦ hs_ndvd (Set.mem_singleton_iff.mp hqp ▸ hdvd)) fun q hq hdvd ↦ ?_
      rw [hu_ord] at hdvd
      exact Set.mem_singleton_iff.mpr
        ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
    exact hs_eq₁.symm.trans (TauCeti.eq_pFreePart hp hcomm hmul hs_ndvd hu_ord)

end Monoid

namespace Group

variable {G G' : Type*} [Group G] [Group G']

/-- The canonical $\pi$-part $x_\pi = (x_{\pi'})^{-1} x$ of an element $x$ in a group $G$. -/
noncomputable def piPart (π : Set ℕ) (x : G) : G := (Monoid.piFreePart π x)⁻¹ * x

/-- Definitional expansion of `Group.piPart`. -/
theorem piPart_def (π : Set ℕ) (x : G) : piPart π x = (Monoid.piFreePart π x)⁻¹ * x := rfl

/-- The $\pi'$-part and $\pi$-part of $x$ multiply to $x$. -/
@[simp, grind =] theorem piFreePart_mul_piPart (π : Set ℕ) (x : G) :
    Monoid.piFreePart π x * piPart π x = x := mul_inv_cancel_left _ _

/-- In a group $G$, $x_{\pi'}$ lies in the cyclic subgroup $\langle x \rangle$. -/
theorem piFreePart_mem_zpowers (π : Set ℕ) (x : G) :
    Monoid.piFreePart π x ∈ Subgroup.zpowers x :=
  Monoid.piFreePart_def π x ▸ Subgroup.npow_mem_zpowers x _

/-- In a group $G$, $x_\pi$ lies in the cyclic subgroup $\langle x \rangle$. -/
theorem piPart_mem_zpowers (π : Set ℕ) (x : G) : piPart π x ∈ Subgroup.zpowers x :=
  mul_mem (inv_mem (piFreePart_mem_zpowers π x)) (Subgroup.mem_zpowers x)

/-- The $\pi'$-part and $\pi$-part of $x$ commute with each other. -/
theorem commute_piFreePart_piPart (π : Set ℕ) (x : G) :
    Commute (Monoid.piFreePart π x) (piPart π x) := by
  rw [piPart_def, Monoid.piFreePart_def]
  exact (Commute.refl _).inv_right.mul_right ((Commute.refl x).pow_left _)

/-- Any element $y \in G$ commuting with $x$ commutes with $x_\pi$. -/
theorem commute_piPart (π : Set ℕ) {y x : G} (h : Commute y x) : Commute y (piPart π x) :=
  piPart_def π x ▸ (Monoid.commute_piFreePart π h).inv_right.mul_right h

/-- The reversed product $x_\pi \cdot x_{\pi'}$ also equals $x$. -/
@[simp, grind =] theorem piPart_mul_piFreePart (π : Set ℕ) (x : G) :
    piPart π x * Monoid.piFreePart π x = x := by
  rw [← (commute_piFreePart_piPart π x).eq, piFreePart_mul_piPart]

/-- The $\pi$-part of $1$ is $1$. -/
@[simp, grind =] theorem piPart_one (π : Set ℕ) : piPart π (1 : G) = 1 := by
  rw [piPart_def, Monoid.piFreePart_one, inv_one, mul_one]

/-- The $\emptyset$-part of any $x \in G$ is $1$. -/
@[simp, grind =] theorem piPart_empty (x : G) : piPart ∅ x = 1 := by
  rw [piPart_def, Monoid.piFreePart_empty, inv_mul_cancel]

/-- An element of infinite order ($\mathrm{orderOf}(x) = 0$) has trivial $\pi$-part. -/
theorem piPart_of_orderOf_eq_zero (π : Set ℕ) {x : G} (hx : orderOf x = 0) : piPart π x = 1 := by
  rw [piPart_def, Monoid.piFreePart_of_orderOf_eq_zero π hx, inv_mul_cancel]

/-- For an element $x \in G$ of finite order, its $\mathbb{N}$-part (`piPart Set.univ x`) is $x$. -/
theorem piPart_univ_of_isOfFinOrder {x : G} (hx : IsOfFinOrder x) : piPart Set.univ x = x := by
  rw [piPart_def, Monoid.piFreePart_univ_of_isOfFinOrder hx, inv_one, one_mul]

/-- Injective group homomorphisms preserve `Group.piPart`. -/
theorem _root_.MonoidHom.map_piPart_of_injective (π : Set ℕ) (f : G →* G')
    (hf : Function.Injective f) (x : G) : f (piPart π x) = piPart π (f x) := by
  rw [piPart_def, piPart_def, map_mul, map_inv, f.map_piFreePart_of_injective π hf x]

/-- Multiplicative equivalences preserve `Group.piPart`. -/
@[simp] theorem _root_.MulEquiv.map_piPart (π : Set ℕ) (e : G ≃* G') (x : G) :
    e (piPart π x) = piPart π (e x) :=
  e.toMonoidHom.map_piPart_of_injective π e.injective x

/-- Conjugation equivariance of `Monoid.piFreePart`: $(g x g^{-1})_{\pi'} = g x_{\pi'} g^{-1}$. -/
@[simp] theorem piFreePart_conj (π : Set ℕ) (g x : G) :
    Monoid.piFreePart π (g * x * g⁻¹) = g * Monoid.piFreePart π x * g⁻¹ :=
  ((MulAut.conj g).map_piFreePart π x).symm

/-- Conjugation equivariance of `Group.piPart`: $(g x g^{-1})_\pi = g x_\pi g^{-1}$. -/
@[simp] theorem piPart_conj (π : Set ℕ) (g x : G) :
    piPart π (g * x * g⁻¹) = g * piPart π x * g⁻¹ :=
  ((MulAut.conj g).map_piPart π x).symm

private theorem piPart_pow_piProj (π : Set ℕ) {x : G} (hx : IsOfFinOrder x) :
    piPart π x ^ Nat.piProj π (orderOf x) = 1 := by
  have hn : orderOf x ≠ 0 := hx.orderOf_pos.ne'
  have h1 : 1 ≤ Monoid.piFreeExponent π x := pow_pos (Nat.piProj_pos π (orderOf x)) _
  have hsplit : Monoid.piFreeExponent π x * Nat.piProj π (orderOf x) =
      Nat.piProj π (orderOf x) + Nat.piProj π (orderOf x) * (Monoid.piFreeExponent π x - 1) := by
    obtain ⟨d, hd⟩ : ∃ d, Monoid.piFreeExponent π x = d + 1 :=
      ⟨Monoid.piFreeExponent π x - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel_right]
    ring
  have hcompl_dvd : Nat.piProj πᶜ (orderOf x) ∣ Monoid.piFreeExponent π x - 1 :=
    (Nat.modEq_iff_dvd' h1).mp
      (Nat.ModEq.pow_totient (Nat.coprime_piProj_compl π (orderOf x))).symm
  have hkill : x ^ (Nat.piProj π (orderOf x) * (Monoid.piFreeExponent π x - 1)) = 1 := by
    refine orderOf_dvd_iff_pow_eq_one.mp ?_
    have hd := Nat.mul_dvd_mul_left (Nat.piProj π (orderOf x)) hcompl_dvd
    rwa [Nat.piProj_mul_piProj_compl π hn] at hd
  have hxeq : x ^ (Monoid.piFreeExponent π x * Nat.piProj π (orderOf x)) =
      x ^ Nat.piProj π (orderOf x) := by rw [hsplit, pow_add, hkill, mul_one]
  have hc : Commute (Monoid.piFreePart π x)⁻¹ x :=
    Monoid.piFreePart_def π x ▸ ((Commute.refl x).pow_left _).inv_left
  rw [piPart_def, hc.mul_pow, inv_pow, Monoid.piFreePart_def, ← pow_mul, hxeq, inv_mul_cancel]

/-- For an element $x \in G$ of finite order, the order of $x_\pi$ is $\mathrm{ord}(x)_\pi$. -/
@[simp, grind =] theorem orderOf_piPart (π : Set ℕ) {x : G} (hx : IsOfFinOrder x) :
    orderOf (piPart π x) = Nat.piProj π (orderOf x) := by
  have hdvd : orderOf (piPart π x) ∣ Nat.piProj π (orderOf x) :=
    orderOf_dvd_of_pow_eq_one (piPart_pow_piProj π hx)
  have hcop : (orderOf (Monoid.piFreePart π x)).Coprime (orderOf (piPart π x)) := by
    rw [Monoid.orderOf_piFreePart π hx]
    exact (Nat.coprime_piProj_compl π (orderOf x)).symm.coprime_dvd_right hdvd
  have hmul := (commute_piFreePart_piPart π x).orderOf_mul_eq_mul_orderOf_of_coprime hcop
  rw [piFreePart_mul_piPart, Monoid.orderOf_piFreePart π hx] at hmul
  refine Nat.eq_of_mul_eq_mul_left (Nat.piProj_pos πᶜ (orderOf x)) ?_
  rw [← hmul, mul_comm, Nat.piProj_mul_piProj_compl π hx.orderOf_pos.ne']

/-- Every prime dividing $\mathrm{ord}(x_\pi)$ for finite-order $x \in G$ lies in $\pi$. -/
theorem mem_of_prime_dvd_orderOf_piPart {π : Set ℕ} {x : G} (hx : IsOfFinOrder x)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ orderOf (piPart π x)) : p ∈ π := by
  rw [orderOf_piPart π hx] at hdvd
  exact ((Nat.prime_dvd_piProj_iff π hp).mp hdvd).1

/-- For any finite-order element $x \in G$, $\langle x_\pi \rangle$ is a torsion $\pi$-group. -/
theorem isPiGroup_zpowers_piPart (π : Set ℕ) {x : G} (hx : IsOfFinOrder x) :
    IsPiGroup π (Subgroup.zpowers (piPart π x)) := by
  have hfin_pi : IsOfFinOrder (piPart π x) :=
    orderOf_pos_iff.mp ((orderOf_piPart π hx) ▸ Nat.piProj_pos π (orderOf x))
  have : Finite (Subgroup.zpowers (piPart π x)) := hfin_pi.finite_zpowers
  rw [isPiGroup_iff_prime_dvd_card, Nat.card_zpowers, orderOf_piPart π hx]
  exact fun _ hp hdvd ↦ ((Nat.prime_dvd_piProj_iff π hp).mp hdvd).1

/-- Uniqueness of $x_\pi$: if $s, u$ commute of finite order with $s u = x$, primes of
$\mathrm{ord}(s)$ outside $\pi$, and primes of $\mathrm{ord}(u)$ in $\pi$, then $u = x_\pi$. -/
theorem eq_piPart {π : Set ℕ} {x s u : G} (hsu : Commute s u) (hmul : s * u = x)
    (hs_fin : IsOfFinOrder s) (hu_fin : IsOfFinOrder u)
    (hs : ∀ p : ℕ, p.Prime → p ∣ orderOf s → p ∉ π)
    (hu : ∀ p : ℕ, p.Prime → p ∣ orderOf u → p ∈ π) : u = piPart π x := by
  rw [piPart_def, ← Monoid.eq_piFreePart hsu hmul hs_fin hu_fin hs hu, ← hmul, inv_mul_cancel_left]

/-- For a finite-order element $x \in G$, $x_{\pi^c} = x_{\pi'}$. -/
theorem piPart_compl (π : Set ℕ) {x : G} (hx : IsOfFinOrder x) :
    piPart πᶜ x = Monoid.piFreePart π x := by
  have hs_fin : IsOfFinOrder (piPart π x) :=
    orderOf_pos_iff.mp ((orderOf_piPart π hx) ▸ Nat.piProj_pos π (orderOf x))
  have hu_fin : IsOfFinOrder (Monoid.piFreePart π x) :=
    orderOf_pos_iff.mp ((Monoid.orderOf_piFreePart π hx) ▸ Nat.piProj_pos πᶜ (orderOf x))
  refine (eq_piPart (π := πᶜ) (commute_piFreePart_piPart π x).symm (piPart_mul_piFreePart π x)
    hs_fin hu_fin (fun _ hp hdvd hmem ↦ hmem (mem_of_prime_dvd_orderOf_piPart hx hp hdvd))
    fun _ hp hdvd ↦ ?_).symm
  rw [Monoid.orderOf_piFreePart π hx] at hdvd
  exact ((Nat.prime_dvd_piProj_iff πᶜ hp).mp hdvd).1

/-- For finite-order $x \in G$, $(x_{\pi_2})_{\pi_1} = x_{\pi_1 \cap \pi_2}$. -/
theorem piPart_piPart (π₁ π₂ : Set ℕ) {x : G} (hx : IsOfFinOrder x) :
    piPart π₁ (piPart π₂ x) = piPart (π₁ ∩ π₂) x := by
  let y := piPart π₂ x
  have hy_fin : IsOfFinOrder y :=
    orderOf_pos_iff.mp ((orderOf_piPart π₂ hx) ▸ Nat.piProj_pos π₂ (orderOf x))
  let s₂ := Monoid.piFreePart π₂ x
  let s₁ := Monoid.piFreePart π₁ y
  have hs₂_y : Commute s₂ y := commute_piFreePart_piPart π₂ x
  have hs₂_s₁ : Commute s₂ s₁ := Monoid.commute_piFreePart π₁ hs₂_y
  have hs_fin : IsOfFinOrder (s₂ * s₁) := hs₂_s₁.isOfFinOrder_mul
    (orderOf_pos_iff.mp ((Monoid.orderOf_piFreePart π₂ hx) ▸ Nat.piProj_pos π₂ᶜ (orderOf x)))
    (orderOf_pos_iff.mp ((Monoid.orderOf_piFreePart π₁ hy_fin) ▸ Nat.piProj_pos π₁ᶜ (orderOf y)))
  have hu_fin : IsOfFinOrder (piPart π₁ y) :=
    orderOf_pos_iff.mp ((orderOf_piPart π₁ hy_fin) ▸ Nat.piProj_pos π₁ (orderOf y))
  refine eq_piPart ((commute_piPart π₁ hs₂_y).mul_left (commute_piFreePart_piPart π₁ y))
    (by rw [mul_assoc, piFreePart_mul_piPart, piFreePart_mul_piPart]) hs_fin hu_fin ?_ ?_
  · intro p hp hdvd hmem
    rcases hp.dvd_mul.mp (hdvd.trans hs₂_s₁.orderOf_mul_dvd_mul_orderOf) with hd₂ | hd₁
    · rw [Monoid.orderOf_piFreePart π₂ hx] at hd₂
      exact ((Nat.prime_dvd_piProj_iff π₂ᶜ hp).mp hd₂).1 hmem.2
    · rw [Monoid.orderOf_piFreePart π₁ hy_fin] at hd₁
      exact ((Nat.prime_dvd_piProj_iff π₁ᶜ hp).mp hd₁).1 hmem.1
  · intro p hp hdvd
    rw [orderOf_piPart π₁ hy_fin, orderOf_piPart π₂ hx, Nat.piProj_piProj] at hdvd
    exact ((Nat.prime_dvd_piProj_iff (π₁ ∩ π₂) hp).mp hdvd).1

/-- For a finite-order element $x \in G$, $(x_\pi)_\pi = x_\pi$. -/
theorem piPart_idem (π : Set ℕ) {x : G} (hx : IsOfFinOrder x) :
    piPart π (piPart π x) = piPart π x := by rw [piPart_piPart π π hx, Set.inter_self]

/-- Unconditional single-prime bridge: `Group.piPart {p} x = TauCeti.pPart p x`. -/
theorem piPart_singleton_eq_pPart {p : ℕ} (hp : p.Prime) (x : G) :
    piPart {p} x = TauCeti.pPart p x := by
  refine mul_left_cancel (a := Monoid.piFreePart {p} x) ?_
  rw [piFreePart_mul_piPart, Monoid.piFreePart_singleton_eq_pFreePart hp x,
    TauCeti.pFreePart_mul_pPart]

/-! ### 3. Commuting least-common-multiple order realization -/

/-- Witness $x_\pi y_{\pi'}$ for $\pi = \{p \mid v_p(\mathrm{ord}(y)) \le v_p(\mathrm{ord}(x))\}$,
realizing $\mathrm{lcm}(\mathrm{ord}(x), \mathrm{ord}(y))$ for commuting finite-order $x, y$. -/
noncomputable def commutingLcmElem (x y : G) : G :=
  piPart {p : ℕ | (orderOf y).factorization p ≤ (orderOf x).factorization p} x *
    Monoid.piFreePart {p : ℕ | (orderOf y).factorization p ≤ (orderOf x).factorization p} y

/-- Definitional expansion of `Group.commutingLcmElem`. -/
theorem commutingLcmElem_def (x y : G) :
    commutingLcmElem x y =
      piPart {p : ℕ | (orderOf y).factorization p ≤ (orderOf x).factorization p} x *
      Monoid.piFreePart {p : ℕ | (orderOf y).factorization p ≤ (orderOf x).factorization p} y := rfl

/-- `Group.commutingLcmElem x y` lies in the subgroup $\langle x, y \rangle$ generated by $x, y$. -/
theorem commutingLcmElem_mem_closure (x y : G) :
    commutingLcmElem x y ∈ Subgroup.closure ({x, y} : Set G) := by
  rw [commutingLcmElem_def]
  exact mul_mem
    (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)) (piPart_mem_zpowers _ x))
    (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)) (piFreePart_mem_zpowers _ y))

/-- Every element $w \in G$ commuting with both $x$ and $y$ commutes with `commutingLcmElem x y`. -/
theorem commute_commutingLcmElem {w x y : G} (hwx : Commute w x) (hwy : Commute w y) :
    Commute w (commutingLcmElem x y) := by
  rw [commutingLcmElem_def]
  exact (commute_piPart _ hwx).mul_right (Monoid.commute_piFreePart _ hwy)

/-- Every element $w \in C_G(x) \cap C_G(y)$ commutes with `Group.commutingLcmElem x y`. -/
theorem commutingLcmElem_mem_centralizer {w x y : G}
    (hw : w ∈ Subgroup.centralizer ({x} : Set G) ⊓ Subgroup.centralizer ({y} : Set G)) :
    Commute w (commutingLcmElem x y) := by
  have hwx : w ∈ Subgroup.centralizer ({x} : Set G) := hw.1
  have hwy : w ∈ Subgroup.centralizer ({y} : Set G) := hw.2
  rw [Subgroup.mem_centralizer_iff] at hwx hwy
  exact commute_commutingLcmElem
    (Commute.symm (hwx x (Set.mem_singleton x))) (Commute.symm (hwy y (Set.mem_singleton y)))

/-- For commuting finite-order $x, y$,
`orderOf (commutingLcmElem x y) = Nat.lcm (orderOf x) (orderOf y)`. -/
theorem orderOf_commutingLcmElem {x y : G} (hxy : Commute x y)
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    orderOf (commutingLcmElem x y) = Nat.lcm (orderOf x) (orderOf y) := by
  let π : Set ℕ := {p : ℕ | (orderOf y).factorization p ≤ (orderOf x).factorization p}
  have hx0 : orderOf x ≠ 0 := hx.orderOf_pos.ne'
  have hy0 : orderOf y ≠ 0 := hy.orderOf_pos.ne'
  have hcomm : Commute (piPart π x) (Monoid.piFreePart π y) :=
    Monoid.commute_piFreePart π (commute_piPart π hxy.symm).symm
  have hcop : (orderOf (piPart π x)).Coprime (orderOf (Monoid.piFreePart π y)) := by
    rw [orderOf_piPart π hx, Monoid.orderOf_piFreePart π hy]
    exact Nat.coprime_of_dvd fun _ hp hd₁ hd₂ ↦
      ((Nat.prime_dvd_piProj_iff πᶜ hp).mp hd₂).1 ((Nat.prime_dvd_piProj_iff π hp).mp hd₁).1
  rw [commutingLcmElem_def, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop,
    orderOf_piPart π hx, Monoid.orderOf_piFreePart π hy]
  classical
  refine Nat.eq_of_factorization_eq
    (Nat.mul_ne_zero (Nat.piProj_ne_zero _ _) (Nat.piProj_ne_zero _ _))
    (Nat.lcm_ne_zero hx0 hy0) fun p ↦ ?_
  rw [Nat.factorization_mul (Nat.piProj_ne_zero _ _) (Nat.piProj_ne_zero _ _), Finsupp.add_apply,
    Nat.factorization_piProj, Nat.factorization_piProj, Nat.factorization_lcm hx0 hy0,
    Finsupp.sup_apply]
  by_cases hpπ : p ∈ π
  · have hle : (orderOf y).factorization p ≤ (orderOf x).factorization p := hpπ
    simp [hpπ, sup_of_le_left hle]
  · have hlt : (orderOf x).factorization p < (orderOf y).factorization p := not_le.mp hpπ
    simp [hpπ, sup_of_le_right hlt.le]

end Group

/-! ### 4. Exponent bounds in group extensions and sharpness -/

namespace Subgroup

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- For $N \trianglelefteq G$, $G$ has bounded exponent iff both $N$ and $G / N$ do. -/
theorem exponentExists_iff_normal_and_quotient :
    Monoid.ExponentExists G ↔ Monoid.ExponentExists N ∧ Monoid.ExponentExists (G ⧸ N) := by
  constructor
  · rintro ⟨n, hn, hpow⟩
    refine ⟨⟨n, hn, fun x ↦ Subtype.ext (by simp [hpow x.1])⟩, ⟨n, hn, fun q ↦ ?_⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [← map_pow, hpow g, map_one]
  · rintro ⟨⟨a, ha, hN⟩, ⟨b, hb, hQ⟩⟩
    refine ⟨b * a, Nat.mul_pos hb ha, fun g ↦ ?_⟩
    have hgb : g ^ b ∈ N := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
      exact hQ (QuotientGroup.mk' N g)
    rw [pow_mul]
    exact congrArg Subtype.val (hN ⟨g ^ b, hgb⟩)

/-- Unconditionally, $\mathrm{lcm}(\mathrm{exp}(N), \mathrm{exp}(G / N)) \mid \mathrm{exp}(G)$. -/
theorem lcm_exponent_normal_quotient_dvd :
    Nat.lcm (Monoid.exponent N) (Monoid.exponent (G ⧸ N)) ∣ Monoid.exponent G :=
  Nat.lcm_dvd (Monoid.exponent_dvd_of_monoidHom N.subtype N.subtype_injective)
    (Group.exponent_quotient_dvd N)

/-- Unconditionally, $\mathrm{exp}(G) \mid \mathrm{exp}(N) \cdot \mathrm{exp}(G / N)$. -/
theorem exponent_dvd_mul_normal_quotient :
    Monoid.exponent G ∣ Monoid.exponent N * Monoid.exponent (G ⧸ N) := by
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
  have hmem : g ^ Monoid.exponent (G ⧸ N) ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
    exact Monoid.pow_exponent_eq_one (QuotientGroup.mk' N g)
  rw [mul_comm, pow_mul]
  exact Subgroup.pow_exponent_eq_one hmem

/-- Coprime extension exponents satisfy $\mathrm{exp}(G) = \mathrm{exp}(N) \mathrm{exp}(G / N)$. -/
theorem exponent_eq_mul_of_coprime
    (hcop : (Monoid.exponent N).Coprime (Monoid.exponent (G ⧸ N))) :
    Monoid.exponent G = Monoid.exponent N * Monoid.exponent (G ⧸ N) :=
  Nat.dvd_antisymm (exponent_dvd_mul_normal_quotient N)
    (hcop.lcm_eq_mul ▸ lcm_exponent_normal_quotient_dvd N)

end Subgroup

private theorem exponent_multiplicative_zmod (n : ℕ) :
    Monoid.exponent (Multiplicative (ZMod n)) = n := by
  rw [Monoid.exponent_multiplicative, ← ringChar_eq_addMonoidExponent, ZMod.ringChar_zmod_n]

private theorem exponent_eq_two_of_sq_eq_one {H : Type*} [Group H] [Nontrivial H]
    (hsq : ∀ x : H, x ^ 2 = 1) : Monoid.exponent H = 2 := by
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hsq) ?_
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  exact (orderOf_eq_prime (hsq x) hx) ▸ Monoid.order_dvd_exponent x

/-- Subgroup $(\mathbb{Z}/2\mathbb{Z}) \times \{0\} \le$ `Multiplicative (ZMod 2 × ZMod 2)`. -/
def zmodTwoProdFstSubgroup : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
  Subgroup.zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))

/-- Definitional expansion of `zmodTwoProdFstSubgroup`. -/
theorem zmodTwoProdFstSubgroup_def :
    zmodTwoProdFstSubgroup =
      Subgroup.zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) := rfl

/-- `Multiplicative (ZMod 2 × ZMod 2)` has exponent $2 = \mathrm{lcm}(2, 2) < 2 \cdot 2$. -/
theorem exponent_multiplicative_zmod_two_prod :
    Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2)) = 2 := by
  rw [Monoid.exponent_multiplicative, AddMonoid.exponent_prod, ← ringChar_eq_addMonoidExponent,
    ZMod.ringChar_zmod_n]
  decide

/-- The normal subgroup `zmodTwoProdFstSubgroup` has exponent $2$. -/
theorem exponent_zmodTwoProdFstSubgroup : Monoid.exponent zmodTwoProdFstSubgroup = 2 := by
  have : Nontrivial zmodTwoProdFstSubgroup :=
    ⟨⟨Multiplicative.ofAdd (1, 0), Subgroup.mem_zpowers _⟩, 1, by decide⟩
  exact exponent_eq_two_of_sq_eq_one fun x ↦ Subtype.ext (by
    have h := Monoid.pow_exponent_eq_one x.1
    rwa [exponent_multiplicative_zmod_two_prod] at h)

/-- The quotient `Multiplicative (ZMod 2 × ZMod 2) ⧸ zmodTwoProdFstSubgroup` has exponent $2$. -/
theorem exponent_quotient_zmodTwoProdFstSubgroup :
    Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2) ⧸ zmodTwoProdFstSubgroup) = 2 := by
  have hnotmem : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ∉ zmodTwoProdFstSubgroup := by
    rintro ⟨k, hk⟩
    have hfst : (k • ((1, 0) : ZMod 2 × ZMod 2)).2 = (0 : ZMod 2) := by simp
    rw [show k • ((1, 0) : ZMod 2 × ZMod 2) = (0, 1) from congrArg Multiplicative.toAdd hk] at hfst
    exact zero_ne_one hfst.symm
  have : Nontrivial (Multiplicative (ZMod 2 × ZMod 2) ⧸ zmodTwoProdFstSubgroup) :=
    ⟨QuotientGroup.mk' zmodTwoProdFstSubgroup (Multiplicative.ofAdd (0, 1)), 1,
      fun h ↦ hnotmem ((QuotientGroup.eq_one_iff _).mp h)⟩
  refine exponent_eq_two_of_sq_eq_one fun q ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective zmodTwoProdFstSubgroup q
  have hg := Monoid.pow_exponent_eq_one g
  rw [exponent_multiplicative_zmod_two_prod] at hg
  rw [← map_pow, hg, map_one]

/-- Subgroup $2\mathbb{Z}/4\mathbb{Z} \le$ `Multiplicative (ZMod 4)`. -/
def zmodFourTwoSubgroup : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

/-- Definitional expansion of `zmodFourTwoSubgroup`. -/
theorem zmodFourTwoSubgroup_def :
    zmodFourTwoSubgroup = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := rfl

/-- The cyclic group `Multiplicative (ZMod 4)` has exponent $4 = 2 \cdot 2 > \mathrm{lcm}(2, 2)$. -/
theorem exponent_multiplicative_zmod_four : Monoid.exponent (Multiplicative (ZMod 4)) = 4 :=
  exponent_multiplicative_zmod 4

/-- The normal subgroup `zmodFourTwoSubgroup` has exponent $2$. -/
theorem exponent_zmodFourTwoSubgroup : Monoid.exponent zmodFourTwoSubgroup = 2 := by
  have : Nontrivial zmodFourTwoSubgroup :=
    ⟨⟨Multiplicative.ofAdd (2 : ZMod 4), Subgroup.mem_zpowers _⟩, 1, by decide⟩
  refine exponent_eq_two_of_sq_eq_one fun x ↦ Subtype.ext ?_
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
  change x.1 ^ 2 = 1
  rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    show (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1 by decide, one_zpow]

/-- The quotient `Multiplicative (ZMod 4) ⧸ zmodFourTwoSubgroup` has exponent $2$. -/
theorem exponent_quotient_zmodFourTwoSubgroup :
    Monoid.exponent (Multiplicative (ZMod 4) ⧸ zmodFourTwoSubgroup) = 2 := by
  have hnotmem : Multiplicative.ofAdd (1 : ZMod 4) ∉ zmodFourTwoSubgroup := by
    rintro ⟨k, hk⟩
    have heq : k • (2 : ZMod 4) = 1 := congrArg Multiplicative.toAdd hk
    have h2 : (2 : ZMod 4) * (k • (2 : ZMod 4)) = 0 := by
      rw [zsmul_eq_mul, mul_left_comm, show (2 : ZMod 4) * 2 = 0 by decide, mul_zero]
    rw [heq, mul_one] at h2
    exact absurd h2 (by decide)
  have : Nontrivial (Multiplicative (ZMod 4) ⧸ zmodFourTwoSubgroup) :=
    ⟨QuotientGroup.mk' zmodFourTwoSubgroup (Multiplicative.ofAdd (1 : ZMod 4)), 1,
      fun h ↦ hnotmem ((QuotientGroup.eq_one_iff _).mp h)⟩
  refine exponent_eq_two_of_sq_eq_one fun q ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective zmodFourTwoSubgroup q
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  refine ⟨(Multiplicative.toAdd g).val, Multiplicative.toAdd.injective ?_⟩
  change ((Multiplicative.toAdd g).val : ℤ) • (2 : ZMod 4) = 2 • Multiplicative.toAdd g
  rw [zsmul_eq_mul, two_nsmul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_two]

/-! ### 5. Explicit $(\pi', \pi)$-decomposition and LCM realization in $\mathbb{Z}/12\mathbb{Z}$ -/

/-- Canonical generator $g = \mathrm{ofAdd}(1)$ of `Multiplicative (ZMod 12)`. -/
def zmodTwelveGen : Multiplicative (ZMod 12) := Multiplicative.ofAdd (1 : ZMod 12)

/-- Definitional expansion of `zmodTwelveGen`. -/
theorem zmodTwelveGen_def : zmodTwelveGen = Multiplicative.ofAdd (1 : ZMod 12) := rfl

/-- The generator `zmodTwelveGen` of `Multiplicative (ZMod 12)` has multiplicative order $12$. -/
@[simp] theorem orderOf_zmodTwelveGen : orderOf zmodTwelveGen = 12 := by
  rw [zmodTwelveGen_def, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

private theorem factorization_six_eq (p : ℕ) :
    (6 : ℕ).factorization p = if p = 2 then 1 else if p = 3 then 1 else 0 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases hp2 : p = 2
  · subst hp2; simp
  · by_cases hp3 : p = 3
    · subst hp3; simp
    · simp [hp2, hp3, Ne.symm hp2, Ne.symm hp3]

private theorem factorization_four_eq (p : ℕ) :
    (4 : ℕ).factorization p = if p = 2 then 2 else 0 := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.prime_two.factorization_pow, Finsupp.single_apply]
  by_cases hp2 : p = 2
  · subst hp2; simp
  · simp [hp2, Ne.symm hp2]

/-- For $\pi = \{2, 5\}$, the $\pi$-projection of $12$ is $4$. -/
theorem piProj_two_five_twelve : Nat.piProj ({2, 5} : Set ℕ) 12 = 4 := by
  classical
  refine Nat.eq_of_factorization_eq (Nat.piProj_ne_zero _ _) (by decide) fun p ↦ ?_
  rw [Nat.factorization_piProj, show (12 : ℕ) = 4 * 3 from rfl,
    Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, factorization_four_eq,
    Nat.prime_three.factorization, Finsupp.single_apply]
  by_cases hp2 : p = 2 <;> by_cases hp5 : p = 5 <;> simp_all

/-- For $\pi = \{2, 5\}$, the complementary $\pi^c$-projection of $12$ is $3$. -/
theorem piProj_compl_two_five_twelve : Nat.piProj ({2, 5} : Set ℕ)ᶜ 12 = 3 := by
  have hmul := Nat.piProj_mul_piProj_compl ({2, 5} : Set ℕ) (n := 12) (by decide)
  rw [piProj_two_five_twelve] at hmul
  omega

/-- Euler's totient at $12_{\{2, 5\}^c} = 3$ equals $2$. -/
theorem totient_piProj_compl_two_five_twelve :
    (Nat.piProj ({2, 5} : Set ℕ)ᶜ 12).totient = 2 := by
  rw [piProj_compl_two_five_twelve, Nat.totient_prime Nat.prime_three]

/-- For $g = \mathrm{zmodTwelveGen}$ and $\pi = \{2, 5\}$, $e_\pi(g) = 16$. -/
theorem piFreeExponent_two_five_zmodTwelveGen :
    Monoid.piFreeExponent ({2, 5} : Set ℕ) zmodTwelveGen = 16 := by
  simp [Monoid.piFreeExponent_def, piProj_two_five_twelve, totient_piProj_compl_two_five_twelve]

/-- For $g = \mathrm{zmodTwelveGen}$ and $\pi = \{2, 5\}$, $g_{\pi'} = g^4$. -/
theorem piFreePart_two_five_zmodTwelveGen :
    Monoid.piFreePart ({2, 5} : Set ℕ) zmodTwelveGen = zmodTwelveGen ^ 4 :=
  (congrArg (zmodTwelveGen ^ ·) piFreeExponent_two_five_zmodTwelveGen).trans (by decide)

/-- The $\{2, 5\}'$-part of `zmodTwelveGen` has order $3$. -/
theorem orderOf_piFreePart_two_five_zmodTwelveGen :
    orderOf (Monoid.piFreePart ({2, 5} : Set ℕ) zmodTwelveGen) = 3 := by
  rw [Monoid.orderOf_piFreePart _ (orderOf_pos_iff.mp (by rw [orderOf_zmodTwelveGen]; decide)),
    orderOf_zmodTwelveGen, piProj_compl_two_five_twelve]

/-- For $g = \mathrm{zmodTwelveGen}$ and $\pi = \{2, 5\}$, $g_\pi = g^{-3}$. -/
theorem piPart_two_five_zmodTwelveGen :
    Group.piPart ({2, 5} : Set ℕ) zmodTwelveGen = zmodTwelveGen ^ (-3 : ℤ) :=
  (congrArg (·⁻¹ * zmodTwelveGen) piFreePart_two_five_zmodTwelveGen).trans (by decide)

/-- The $\{2, 5\}$-part of `zmodTwelveGen` has order $4$. -/
theorem orderOf_piPart_two_five_zmodTwelveGen :
    orderOf (Group.piPart ({2, 5} : Set ℕ) zmodTwelveGen) = 4 := by
  rw [Group.orderOf_piPart _ (orderOf_pos_iff.mp (by rw [orderOf_zmodTwelveGen]; decide)),
    orderOf_zmodTwelveGen, piProj_two_five_twelve]

/-- Product check $g_{\{2, 5\}'} \cdot g_{\{2, 5\}} = g$ in `Multiplicative (ZMod 12)`. -/
theorem piFreePart_mul_piPart_two_five_zmodTwelveGen :
    Monoid.piFreePart ({2, 5} : Set ℕ) zmodTwelveGen *
      Group.piPart ({2, 5} : Set ℕ) zmodTwelveGen = zmodTwelveGen :=
  Group.piFreePart_mul_piPart ({2, 5} : Set ℕ) zmodTwelveGen

/-- In `Multiplicative (ZMod 12)`, $x = g^2$ has order $6$. -/
theorem orderOf_zmodTwelveGen_pow_two : orderOf (zmodTwelveGen ^ 2) = 6 := by
  rw [orderOf_pow' _ (by decide), orderOf_zmodTwelveGen]
  decide

/-- In `Multiplicative (ZMod 12)`, $y = g^3$ has order $4$. -/
theorem orderOf_zmodTwelveGen_pow_three : orderOf (zmodTwelveGen ^ 3) = 4 := by
  rw [orderOf_pow' _ (by decide), orderOf_zmodTwelveGen]
  decide

/-- For $x = g^2$ and $y = g^3$ in `Multiplicative (ZMod 12)`, `commutingLcmElem x y = g ^ 11`. -/
theorem commutingLcmElem_zmodTwelveGen_pow_two_pow_three :
    Group.commutingLcmElem (zmodTwelveGen ^ 2) (zmodTwelveGen ^ 3) = zmodTwelveGen ^ 11 := by
  let x := zmodTwelveGen ^ 2
  let y := zmodTwelveGen ^ 3
  let π : Set ℕ := {p : ℕ | (orderOf y).factorization p ≤ (orderOf x).factorization p}
  have hx_ord : orderOf x = 6 := orderOf_zmodTwelveGen_pow_two
  have hy_ord : orderOf y = 4 := orderOf_zmodTwelveGen_pow_three
  have h2_not_mem : (2 : ℕ) ∉ π := by
    change ¬ (orderOf y).factorization 2 ≤ (orderOf x).factorization 2
    rw [hx_ord, hy_ord, factorization_six_eq, factorization_four_eq]
    decide
  have h3_mem : (3 : ℕ) ∈ π := by
    change (orderOf y).factorization 3 ≤ (orderOf x).factorization 3
    rw [hx_ord, hy_ord, factorization_six_eq, factorization_four_eq]
    decide
  have hx_proj : Nat.piProj π (orderOf x) = 3 := by
    classical
    refine Nat.eq_of_factorization_eq (Nat.piProj_ne_zero _ _) (by decide) fun p ↦ ?_
    rw [Nat.factorization_piProj, hx_ord, factorization_six_eq, Nat.prime_three.factorization,
      Finsupp.single_apply]
    by_cases hp2 : p = 2
    · subst hp2; simp [h2_not_mem]
    · by_cases hp3 : p = 3
      · subst hp3; simp [h3_mem]
      · simp [hp2, hp3, Ne.symm hp3]
  have hx_compl : Nat.piProj πᶜ (orderOf x) = 2 := by
    have hmul := (hx_proj ▸ Nat.piProj_mul_piProj_compl π (by rw [hx_ord]; decide)).trans hx_ord
    omega
  have hy_proj : Nat.piProj π (orderOf y) = 1 := by
    classical
    refine Nat.eq_of_factorization_eq (Nat.piProj_ne_zero _ _) one_ne_zero fun p ↦ ?_
    rw [Nat.factorization_piProj, hy_ord, factorization_four_eq, Nat.factorization_one,
      Finsupp.zero_apply]
    by_cases hp2 : p = 2 <;> simp_all
  have hx_exp : Monoid.piFreeExponent π x = 3 := by
    rw [Monoid.piFreeExponent_def, hx_proj, hx_compl, Nat.totient_prime Nat.prime_two, pow_one]
  have hy_exp : Monoid.piFreeExponent π y = 1 := by
    rw [Monoid.piFreeExponent_def, hy_proj, one_pow]
  rw [Group.commutingLcmElem_def, Group.piPart_def, Monoid.piFreePart_def, Monoid.piFreePart_def]
  change ((x ^ Monoid.piFreeExponent π x)⁻¹ * x) * y ^ Monoid.piFreeExponent π y =
    zmodTwelveGen ^ 11
  rw [hx_exp, hy_exp]
  decide

/-- `commutingLcmElem (g ^ 2) (g ^ 3)` in `Multiplicative (ZMod 12)` has order $12$. -/
theorem orderOf_commutingLcmElem_zmodTwelveGen_pow_two_pow_three :
    orderOf (Group.commutingLcmElem (zmodTwelveGen ^ 2) (zmodTwelveGen ^ 3)) = 12 := by
  rw [Group.orderOf_commutingLcmElem (Commute.all _ _)
      (orderOf_pos_iff.mp (by rw [orderOf_zmodTwelveGen_pow_two]; decide))
      (orderOf_pos_iff.mp (by rw [orderOf_zmodTwelveGen_pow_three]; decide)),
    orderOf_zmodTwelveGen_pow_two, orderOf_zmodTwelveGen_pow_three]
  decide

/-- In `Multiplicative (ZMod 12)`, $(g^2) (g^3) = g^5$ has order $12 = \mathrm{lcm}(6, 4)$. -/
theorem orderOf_zmodTwelveGen_pow_five : orderOf (zmodTwelveGen ^ 5) = 12 := by
  rw [orderOf_pow' _ (by decide), orderOf_zmodTwelveGen]
  decide

/-- In `Multiplicative (ZMod 12)`, $(g^2)^2 (g^3) = g^7$ has order $12 = \mathrm{lcm}(6, 4)$. -/
theorem orderOf_zmodTwelveGen_pow_seven : orderOf (zmodTwelveGen ^ 7) = 12 := by
  rw [orderOf_pow' _ (by decide), orderOf_zmodTwelveGen]
  decide

