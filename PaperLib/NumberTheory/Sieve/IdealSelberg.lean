module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

import TauCeti.NumberTheory.LFunctions.Mertens

/-!
# Ideal-Theoretic Selberg Upper-Bound Sieve for Number Fields

This module develops an abstract ideal-theoretic Selberg $\Lambda^2$ upper-bound sieve over the
ring of integers $\mathcal{O}_F$ of a number field $F$, together with elementary Stirling and
Mertens lower bounds for the truncated ideal Selberg denominator.

## Main declarations

- **Abstract ideal-poset Selberg $\Lambda^2$ sieve**: `NumberField.idealProd`,
  `NumberField.normProd`, `NumberField.nuProd`, `NumberField.hProd`,
  `NumberField.idealSelbergDenom`, `NumberField.idealSelbergWeight`,
  `NumberField.idealSelbergDenom_ge_one`, `NumberField.idealSelbergWeight_empty`,
  `NumberField.idealSelbergWeight_eq_zero_of_lt`, `NumberField.abs_idealSelbergWeight_le_one`,
  `NumberField.idealSelberg_upper_bound`, `NumberField.idealSelberg_upper_bound_ideal`
- **Stirling and Mertens denominator lower bounds**: `Finset.sum_powersetCard_prod_le`,
  `NumberField.idealSelbergDenom_ge_exp_sub_tail`, `NumberField.idealSelbergDenom_ge_half_exp`,
  `NumberField.sum_inv_absNorm_sub_one_le`
-/

@[expose] public section

open scoped NumberField

/-! ### Elementary Subset-Product Inequality -/

namespace Finset

/-- For nonnegative weights $a$ on a finite set $P$, the $r$-th elementary symmetric sum satisfies
$\sum_{T \in \binom{P}{r}} \prod_{x \in T} a(x) \le (\sum_{x \in P} a(x))^r / r!$. -/
theorem sum_powersetCard_prod_le {α : Type*} (P : Finset α) {a : α → ℝ}
    (ha : ∀ x ∈ P, 0 ≤ a x) (r : ℕ) :
    ∑ T ∈ P.powersetCard r, ∏ x ∈ T, a x ≤ (∑ x ∈ P, a x) ^ r / (r.factorial : ℝ) := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
    have hbij : ∑ T ∈ P.powersetCard (r + 1), ∏ x ∈ T, a x =
        (∑ y ∈ P, a y * ∑ S ∈ (P.erase y).powersetCard r, ∏ x ∈ S, a x) / ((r + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hr1.ne', mul_comm, Finset.mul_sum]
      have hcard : ∀ T ∈ P.powersetCard (r + 1),
          ((r + 1 : ℕ) : ℝ) * (∏ x ∈ T, a x) = ∑ y ∈ T, a y * ∏ x ∈ T.erase y, a x := fun T hT ↦ by
        rw [← (Finset.mem_powersetCard.mp hT).2, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun y hy ↦ (Finset.mul_prod_erase T a hy).symm
      rw [Finset.sum_congr rfl hcard, Finset.sum_congr rfl (fun T hT ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1] :
        ∀ T ∈ P.powersetCard (r + 1), (∑ y ∈ T, a y * ∏ x ∈ T.erase y, a x) =
          ∑ y ∈ P, if y ∈ T then a y * ∏ x ∈ T.erase y, a x else 0), Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun T _ ↦ T.erase y)
        (fun T hT ↦ by
          rcases Finset.mem_filter.mp hT with ⟨hTP, hyT⟩
          rcases Finset.mem_powersetCard.mp hTP with ⟨hsub, hcardT⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase y hsub,
            by rw [Finset.card_erase_of_mem hyT, hcardT]; omega⟩)
        (fun T₁ hT₁ T₂ hT₂ heq ↦ by
          rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq])
        (fun S hS ↦ by
          rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcardS⟩
          have hyS : y ∉ S := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
          exact ⟨insert y S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset_iff.mpr ⟨hy, hsub.trans (Finset.erase_subset y P)⟩,
              by rw [Finset.card_insert_of_notMem hyS, hcardS]⟩,
            Finset.mem_insert_self y S⟩, Finset.erase_insert hyS⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Nat.factorial_succ, Nat.cast_mul, mul_comm ((r + 1 : ℕ) : ℝ), ← div_div]
    refine div_le_div_of_nonneg_right ?_ hr1.le
    calc ∑ y ∈ P, a y * ∑ S ∈ (P.erase y).powersetCard r, ∏ x ∈ S, a x
        ≤ ∑ y ∈ P, a y * ∑ S ∈ P.powersetCard r, ∏ x ∈ S, a x :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.powersetCard_mono (Finset.erase_subset y P)) fun S hS _ ↦
                Finset.prod_nonneg fun x hx ↦ ha x ((Finset.mem_powersetCard.mp hS).1 hx)) (ha y hy)
      _ = (∑ y ∈ P, a y) * ∑ S ∈ P.powersetCard r, ∏ x ∈ S, a x := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ y ∈ P, a y) * ((∑ x ∈ P, a x) ^ r / (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg ha)
      _ = (∑ x ∈ P, a x) ^ (r + 1) / (r.factorial : ℝ) := by rw [pow_succ']; ring

end Finset

/-! ### Part 1: Abstract Ideal-Poset Selberg $\Lambda^2$ Upper-Bound Sieve -/

namespace NumberField

open IsDedekindDomain

section IdealPosetBase

variable {F : Type*} [Field F]

/-- Product of the prime ideals in a finite set `T` of height-one primes of `𝓞 F`. -/
def idealProd (T : Finset (HeightOneSpectrum (𝓞 F))) : Ideal (𝓞 F) := ∏ p ∈ T, p.asIdeal

/-- Definitional unfolding of `NumberField.idealProd`. -/
lemma idealProd_def (T : Finset (HeightOneSpectrum (𝓞 F))) :
    idealProd T = ∏ p ∈ T, p.asIdeal := rfl

/-- On the empty set, `NumberField.idealProd` is the unit ideal `⊤`. -/
@[simp, grind =]
lemma idealProd_empty : idealProd (∅ : Finset (HeightOneSpectrum (𝓞 F))) = ⊤ := by
  simp [idealProd_def, Ideal.one_eq_top]

/-- Multiplicative density product $\nu(T) := \prod_{\mathfrak{p} \in T} \nu(\mathfrak{p})$. -/
def nuProd (ν : HeightOneSpectrum (𝓞 F) → ℝ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) : ℝ := ∏ p ∈ T, ν p

/-- Definitional unfolding of `NumberField.nuProd`. -/
lemma nuProd_def (ν : HeightOneSpectrum (𝓞 F) → ℝ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) : nuProd ν T = ∏ p ∈ T, ν p := rfl

/-- On the empty set, `NumberField.nuProd` equals $1$. -/
@[simp, grind =]
lemma nuProd_empty (ν : HeightOneSpectrum (𝓞 F) → ℝ) : nuProd ν ∅ = 1 := by simp [nuProd_def]

/-- Selberg factor product
$h(T) := \prod_{\mathfrak{p} \in T} \nu(\mathfrak{p}) / (1 - \nu(\mathfrak{p}))$. -/
noncomputable def hProd (ν : HeightOneSpectrum (𝓞 F) → ℝ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) : ℝ := ∏ p ∈ T, ν p / (1 - ν p)

/-- Definitional unfolding of `NumberField.hProd`. -/
lemma hProd_def (ν : HeightOneSpectrum (𝓞 F) → ℝ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) : hProd ν T = ∏ p ∈ T, ν p / (1 - ν p) := rfl

/-- On the empty set, `NumberField.hProd` equals $1$. -/
@[simp, grind =]
lemma hProd_empty (ν : HeightOneSpectrum (𝓞 F) → ℝ) : hProd ν ∅ = 1 := by simp [hProd_def]

private lemma nuProd_pos {Q T : Finset (HeightOneSpectrum (𝓞 F))}
    {ν : HeightOneSpectrum (𝓞 F) → ℝ} (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) (hT : T ⊆ Q) :
    0 < nuProd ν T := Finset.prod_pos fun p hp ↦ (hν p (hT hp)).1

private lemma hProd_pos {Q T : Finset (HeightOneSpectrum (𝓞 F))}
    {ν : HeightOneSpectrum (𝓞 F) → ℝ} (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) (hT : T ⊆ Q) :
    0 < hProd ν T :=
  Finset.prod_pos fun p hp ↦ div_pos (hν p (hT hp)).1 (sub_pos.mpr (hν p (hT hp)).2)

private lemma sum_powerset_hProd_eq {Q T : Finset (HeightOneSpectrum (𝓞 F))}
    {ν : HeightOneSpectrum (𝓞 F) → ℝ} (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) (hT : T ⊆ Q) :
    ∑ U ∈ T.powerset, hProd ν U = hProd ν T / nuProd ν T := by
  have h1 : ∏ p ∈ T, (1 + ν p / (1 - ν p)) = ∑ U ∈ T.powerset, hProd ν U := by
    simpa [hProd_def] using Finset.prod_one_add (s := T) (f := fun p ↦ ν p / (1 - ν p))
  rw [← h1, hProd_def, nuProd_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have := (hν p (hT hp)).1.ne'; have := (sub_pos.mpr (hν p (hT hp)).2).ne'; field_simp; ring

private lemma sum_powerset_hProd_inv_eq {Q A : Finset (HeightOneSpectrum (𝓞 F))}
    {ν : HeightOneSpectrum (𝓞 F) → ℝ} (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) (hA : A ⊆ Q) :
    ∑ L ∈ A.powerset, (hProd ν L)⁻¹ = (nuProd ν A)⁻¹ := by
  have h1 : ∏ p ∈ A, (1 + (ν p / (1 - ν p))⁻¹) = ∑ L ∈ A.powerset, (hProd ν L)⁻¹ := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun L _ ↦ by rw [hProd_def, Finset.prod_inv_distrib]
  rw [← h1, nuProd_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have := (hν p (hA hp)).1.ne'; have := (sub_pos.mpr (hν p (hA hp)).2).ne'; field_simp; ring

end IdealPosetBase

section IdealPosetSelberg

variable {F : Type*} [Field F] [NumberField F]

/-- Product of the absolute norms of the prime ideals in `T`. -/
noncomputable def normProd (T : Finset (HeightOneSpectrum (𝓞 F))) : ℕ :=
  ∏ p ∈ T, Ideal.absNorm p.asIdeal

/-- Definitional unfolding of `NumberField.normProd`. -/
lemma normProd_def (T : Finset (HeightOneSpectrum (𝓞 F))) :
    normProd T = ∏ p ∈ T, Ideal.absNorm p.asIdeal := rfl

/-- On the empty set, `NumberField.normProd` equals $1$. -/
@[simp, grind =]
lemma normProd_empty : normProd (∅ : Finset (HeightOneSpectrum (𝓞 F))) = 1 := by
  simp [normProd_def]

/-- `NumberField.normProd T` equals the absolute norm of `NumberField.idealProd T`. -/
@[simp]
lemma absNorm_idealProd (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Ideal.absNorm (idealProd T) = normProd T := by rw [idealProd_def, normProd_def, map_prod]

/-- The product of norms of a finite set of height-one primes is positive. -/
lemma normProd_pos (T : Finset (HeightOneSpectrum (𝓞 F))) : 0 < normProd T :=
  Finset.prod_pos fun p _ ↦ lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p)

/-- The product of norms of a finite set of height-one primes is at least $1$. -/
lemma one_le_normProd (T : Finset (HeightOneSpectrum (𝓞 F))) : 1 ≤ normProd T := normProd_pos T

/-- `NumberField.normProd` is monotone with respect to subset inclusion. -/
lemma normProd_mono {S T : Finset (HeightOneSpectrum (𝓞 F))} (hST : S ⊆ T) :
    normProd S ≤ normProd T := by
  classical
  rw [normProd_def, normProd_def, ← Finset.union_sdiff_of_subset hST,
    Finset.prod_union Finset.disjoint_sdiff]
  exact Nat.le_mul_of_pos_right _ (normProd_pos (T \ S))

omit [NumberField F] in
/-- The product of a finite set of height-one prime ideals is nonzero. -/
lemma idealProd_ne_bot (T : Finset (HeightOneSpectrum (𝓞 F))) : idealProd T ≠ ⊥ := by
  rw [idealProd_def, ← Ideal.zero_eq_bot]
  exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ by rw [Ideal.zero_eq_bot]; exact p.ne_bot

/-- Membership in the squarefree ideal product `idealProd T` is equivalent to membership in every
prime ideal $p \in T$. -/
theorem mem_idealProd_iff (T : Finset (HeightOneSpectrum (𝓞 F))) (x : 𝓞 F) :
    x ∈ idealProd T ↔ ∀ p ∈ T, x ∈ p.asIdeal := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    rw [idealProd_def, Finset.prod_insert hpS, ← idealProd_def]
    have hcop : IsCoprime p.asIdeal (idealProd S) := by
      rw [idealProd_def]
      refine IsCoprime.prod_right fun q hq ↦ ?_
      have hne : p ≠ q := fun h ↦ hpS (h ▸ hq)
      rw [Ideal.isCoprime_iff_sup_eq]; by_contra hne_top
      have hle : q.asIdeal ≤ p.asIdeal :=
        le_sup_right.trans ((p.isPrime.isMaximal p.ne_bot).eq_of_le hne_top le_sup_left).symm.le
      exact hne (HeightOneSpectrum.ext
        ((q.isPrime.isMaximal q.ne_bot).eq_of_le p.isPrime.ne_top hle).symm)
    rw [Ideal.mul_eq_inf_of_isCoprime hcop, Ideal.mem_inf, ih]; simp

/-- Distinct finite sets of height-one primes have distinct ideal products. -/
theorem idealProd_injective : Function.Injective (idealProd (F := F)) := by
  have hmem : ∀ {S T : Finset (HeightOneSpectrum (𝓞 F))}, idealProd S = idealProd T → S ⊆ T := by
    intro S T hST p hpS
    have hdvd : p.asIdeal ∣ ∏ q ∈ T, q.asIdeal :=
      (idealProd_def T ▸ hST) ▸ (idealProd_def S ▸ Finset.dvd_prod_of_mem _ hpS)
    rcases ((Ideal.prime_of_isPrime p.ne_bot p.isPrime).dvd_finsetProd_iff _).mp hdvd with
      ⟨q, hqT, hpq⟩
    exact (HeightOneSpectrum.ext
      ((q.isPrime.isMaximal q.ne_bot).eq_of_le p.isPrime.ne_top (Ideal.dvd_iff_le.mp hpq))) ▸ hqT
  exact fun _ _ h ↦ Finset.Subset.antisymm (hmem h) (hmem h.symm)

/-- For the canonical prime-ideal density $\nu(\mathfrak{p}) = N(\mathfrak{p})^{-1}$, the Selberg
factor is $h(T) = \prod_{\mathfrak{p} \in T} (N(\mathfrak{p}) - 1)^{-1}$. -/
lemma hProd_inv_absNorm (T : Finset (HeightOneSpectrum (𝓞 F))) :
    hProd (fun p : HeightOneSpectrum (𝓞 F) ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) T =
      ∏ p ∈ T, ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹ := by
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hN : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
  have : (Ideal.absNorm p.asIdeal : ℝ) ≠ 0 := by linarith
  have : (Ideal.absNorm p.asIdeal : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- Truncated ideal Selberg denominator
$V(Q, \nu, z) := \sum_{T \subseteq Q,\, N(T) \le z} h(T)$. -/
noncomputable def idealSelbergDenom (Q : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : HeightOneSpectrum (𝓞 F) → ℝ) (z : ℝ) : ℝ :=
  ∑ T ∈ Q.powerset with (normProd T : ℝ) ≤ z, hProd ν T

/-- Definitional unfolding of `NumberField.idealSelbergDenom`. -/
lemma idealSelbergDenom_def (Q : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : HeightOneSpectrum (𝓞 F) → ℝ) (z : ℝ) :
    idealSelbergDenom Q ν z = ∑ T ∈ Q.powerset with (normProd T : ℝ) ≤ z, hProd ν T := rfl

/-- For cutoff $z < 1$, `NumberField.idealSelbergDenom` vanishes. -/
@[simp, grind =]
lemma idealSelbergDenom_of_lt_one (Q : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : HeightOneSpectrum (𝓞 F) → ℝ) {z : ℝ} (hz : z < 1) :
    idealSelbergDenom Q ν z = 0 := by
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have h1 : (1 : ℝ) ≤ normProd T := by exact_mod_cast one_le_normProd T
  linarith [(Finset.mem_filter.mp hT).2]

/-- Optimal Selberg $\Lambda^2$-sieve weights on the Boolean ideal poset $Q.\mathrm{powerset}$. -/
noncomputable def idealSelbergWeight (Q : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : HeightOneSpectrum (𝓞 F) → ℝ) (z : ℝ) (T : Finset (HeightOneSpectrum (𝓞 F))) : ℝ := by
  classical
  exact if T ⊆ Q then
    ((-1 : ℝ) ^ T.card / (nuProd ν T * idealSelbergDenom Q ν z)) *
      ∑ S ∈ Q.powerset with T ⊆ S ∧ (normProd S : ℝ) ≤ z, hProd ν S
  else 0

/-- Definitional unfolding of `NumberField.idealSelbergWeight`. -/
lemma idealSelbergWeight_def [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (Q : Finset (HeightOneSpectrum (𝓞 F))) (ν : HeightOneSpectrum (𝓞 F) → ℝ) (z : ℝ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    idealSelbergWeight Q ν z T =
      if T ⊆ Q then
        ((-1 : ℝ) ^ T.card / (nuProd ν T * idealSelbergDenom Q ν z)) *
          ∑ S ∈ Q.powerset with T ⊆ S ∧ (normProd S : ℝ) ≤ z, hProd ν S
      else 0 := by unfold idealSelbergWeight; congr!

/-- Lower bound $1 \le V(Q, \nu, z)$ for $z \ge 1$ and valid local densities $0 < \nu < 1$. -/
theorem idealSelbergDenom_ge_one (Q : Finset (HeightOneSpectrum (𝓞 F)))
    {ν : HeightOneSpectrum (𝓞 F) → ℝ} (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ idealSelbergDenom Q ν z := by
  rw [idealSelbergDenom_def, ← hProd_empty ν]
  exact Finset.single_le_sum
    (fun T hT ↦ (hProd_pos hν (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)).le)
    (Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset Q, by simpa using hz⟩)

/-- Normalization $\lambda_{\emptyset} = 1$ for $z \ge 1$. -/
theorem idealSelbergWeight_empty (Q : Finset (HeightOneSpectrum (𝓞 F)))
    {ν : HeightOneSpectrum (𝓞 F) → ℝ} (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) {z : ℝ} (hz : 1 ≤ z) :
    idealSelbergWeight Q ν z ∅ = 1 := by
  classical
  have hV : idealSelbergDenom Q ν z ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (idealSelbergDenom_ge_one Q hν hz)).ne'
  rw [idealSelbergWeight_def]
  simp only [Finset.empty_subset, ↓reduceIte, Finset.card_empty, pow_zero, nuProd_empty, one_mul,
    one_div, true_and, ← idealSelbergDenom_def]
  exact inv_mul_cancel₀ hV

/-- Support cutoff: $\lambda_T = 0$ whenever $N(T) > z$. -/
theorem idealSelbergWeight_eq_zero_of_lt (Q : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : HeightOneSpectrum (𝓞 F) → ℝ) {z : ℝ} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (h : z < (normProd T : ℝ)) : idealSelbergWeight Q ν z T = 0 := by
  classical
  rw [idealSelbergWeight_def]; split_ifs with hTQ
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S hS ↦ ?_)
    have hle : (normProd T : ℝ) ≤ normProd S := by
      exact_mod_cast normProd_mono (Finset.mem_filter.mp hS).2.1
    linarith [(Finset.mem_filter.mp hS).2.2]
  · rfl

/-- Uniform bound $|\lambda_T| \le 1$ on the optimal ideal Selberg weights for $z \ge 1$. -/
theorem abs_idealSelbergWeight_le_one (Q : Finset (HeightOneSpectrum (𝓞 F)))
    {ν : HeightOneSpectrum (𝓞 F) → ℝ} (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) {z : ℝ} (hz : 1 ≤ z)
    (T : Finset (HeightOneSpectrum (𝓞 F))) : |idealSelbergWeight Q ν z T| ≤ 1 := by
  classical
  rw [idealSelbergWeight_def]; split_ifs with hTQ
  · have hVpos : 0 < idealSelbergDenom Q ν z :=
      lt_of_lt_of_le zero_lt_one (idealSelbergDenom_ge_one Q hν hz)
    have hnuPos : 0 < nuProd ν T := nuProd_pos hν hTQ
    have hsum_nonneg : 0 ≤ ∑ S ∈ Q.powerset with T ⊆ S ∧ (normProd S : ℝ) ≤ z, hProd ν S :=
      Finset.sum_nonneg fun S hS ↦
        (hProd_pos hν (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)).le
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (mul_pos hnuPos hVpos), abs_of_nonneg hsum_nonneg,
      one_div_mul_eq_div, div_le_one (mul_pos hnuPos hVpos)]
    let Rf := (Q \ T).powerset.filter fun R ↦ (normProd T : ℝ) * (normProd R : ℝ) ≤ z
    have hbij : ∑ S ∈ Q.powerset with T ⊆ S ∧ (normProd S : ℝ) ≤ z, hProd ν S =
        hProd ν T * ∑ R ∈ Rf, hProd ν R := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ ↦ S \ T)
        (fun S hS ↦ by
          rcases Finset.mem_filter.mp hS with ⟨hSQ, hTS, hSz⟩
          have hN : normProd S = normProd T * normProd (S \ T) := by
            rw [normProd_def, normProd_def, normProd_def,
              ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTS]
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSQ) subset_rfl),
            by simpa [hN, Nat.cast_mul] using hSz⟩)
        (fun S₁ hS₁ S₂ hS₂ heq ↦ by
          rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2.1,
            ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2.1, heq])
        (fun R hR ↦ by
          rcases Finset.mem_filter.mp hR with ⟨hRQ, hNR⟩
          have hRsub := Finset.mem_powerset.mp hRQ
          have hdisj : Disjoint T R := Finset.disjoint_sdiff.mono_right hRsub
          have hN : normProd (T ∪ R) = normProd T * normProd R := by
            rw [normProd_def, normProd_def, normProd_def, Finset.prod_union hdisj]
          exact ⟨T ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset hTQ (hRsub.trans Finset.sdiff_subset)),
            Finset.subset_union_left, by simpa [hN, Nat.cast_mul] using hNR⟩,
            Finset.union_sdiff_cancel_left hdisj⟩)
        (fun S hS ↦ by
          rw [hProd_def, hProd_def, hProd_def, ← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2.1])
    rw [← div_le_iff₀' hnuPos, hbij, mul_div_right_comm, ← sum_powerset_hProd_eq hν hTQ,
      Finset.sum_mul_sum, ← Finset.sum_product', idealSelbergDenom_def]
    have hsum_eq : ∑ p ∈ T.powerset ×ˢ Rf, hProd ν p.1 * hProd ν p.2 =
        ∑ p ∈ T.powerset ×ˢ Rf, hProd ν (p.1 ∪ p.2) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [hProd_def, hProd_def, hProd_def, Finset.prod_union (Finset.disjoint_sdiff.mono
          (Finset.mem_powerset.mp hp1) (Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1))]
    rw [hsum_eq]
    have hinj : Set.InjOn (fun p : Finset (HeightOneSpectrum (𝓞 F)) ×
        Finset (HeightOneSpectrum (𝓞 F)) ↦ p.1 ∪ p.2) ↑(T.powerset ×ˢ Rf) := by
      intro p hp q hq hpq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hq) with ⟨hq1, hq2⟩
      have hp1T := Finset.mem_powerset.mp hp1; have hq1T := Finset.mem_powerset.mp hq1
      have hp2T : Disjoint T p.2 :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1)
      have hq2T : Disjoint T q.2 :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hq2).1)
      exact Prod.ext
        (by simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp1T,
              Finset.inter_eq_left.mpr hq1T, Finset.disjoint_iff_inter_eq_empty.mp hp2T.symm,
              Finset.disjoint_iff_inter_eq_empty.mp hq2T.symm] using congrArg (· ∩ T) hpq)
        (by simpa [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hp1T,
              Finset.sdiff_eq_empty_iff_subset.mpr hq1T, hp2T.sdiff_eq_right,
              hq2T.sdiff_eq_right] using congrArg (· \ T) hpq)
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun M hM ↦ ?_) fun M hM _ ↦
      (hProd_pos hν (Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1)).le
    rcases Finset.mem_image.mp hM with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hp2Q, hp2N⟩
    have hp1T := Finset.mem_powerset.mp hp1; have hp2sub := Finset.mem_powerset.mp hp2Q
    have hN : normProd (p.1 ∪ p.2) = normProd p.1 * normProd p.2 := by
      rw [normProd_def, normProd_def, normProd_def,
        Finset.prod_union (Finset.disjoint_sdiff.mono hp1T hp2sub)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (hp1T.trans hTQ) (hp2sub.trans Finset.sdiff_subset)), ?_⟩
    rw [hN, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast normProd_mono hp1T)
      (Nat.cast_nonneg _)).trans hp2N
  · simp

private lemma sum_neg_one_pow_subset_interval {α : Type*} [DecidableEq α]
    {Q L S : Finset α} (hSQ : S ⊆ Q) :
    (∑ T ∈ Q.powerset, if L ⊆ T ∧ T ⊆ S then (-1 : ℝ) ^ T.card else 0) =
      if S = L then (-1 : ℝ) ^ L.card else 0 := by
  by_cases hLS : L ⊆ S
  · have hbij : (∑ T ∈ Q.powerset, if L ⊆ T ∧ T ⊆ S then (-1 : ℝ) ^ T.card else 0) =
        (-1 : ℝ) ^ L.card * ∑ U ∈ (S \ L).powerset, (-1 : ℝ) ^ U.card := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun T _ ↦ T \ L)
        (fun T hT ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hT).2.2 subset_rfl))
        (fun T₁ hT₁ T₂ hT₂ heq ↦ by
          rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT₁).2.1,
            ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT₂).2.1, heq])
        (fun U hU ↦ by
          have hUsub := Finset.mem_powerset.mp hU
          exact ⟨L ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset (hLS.trans hSQ) ((hUsub.trans Finset.sdiff_subset).trans hSQ)),
            Finset.subset_union_left, Finset.union_subset hLS (hUsub.trans Finset.sdiff_subset)⟩,
            Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right hUsub)⟩)
        (fun T hT ↦ by
          rw [show T.card = L.card + (T \ L).card by
            rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2.1], pow_add])
    have hpow : (∑ U ∈ (S \ L).powerset, (-1 : ℝ) ^ U.card) = if S \ L = ∅ then 1 else 0 := by
      rw [show (∑ U ∈ (S \ L).powerset, (-1 : ℝ) ^ U.card) = ∏ _x ∈ S \ L, ((1 : ℝ) + (-1 : ℝ)) by
        rw [Finset.prod_one_add]; exact Finset.sum_congr rfl fun _ _ ↦ by simp,
        add_neg_cancel, Finset.prod_const]
      by_cases hE : S \ L = ∅
      · simp [hE]
      · simp [hE, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hE))]
    rw [hbij, hpow, mul_ite, mul_one, mul_zero]
    by_cases hSL : S = L
    · subst hSL; simp
    · simp [hSL, show S \ L ≠ ∅ from fun h ↦
        hSL (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) hLS)]
  · have hne : S ≠ L := fun h ↦ hLS (h ▸ subset_rfl)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hLS (h.1.trans h.2))

private lemma idealSelbergWeight_mainSum_eq [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (Q : Finset (HeightOneSpectrum (𝓞 F)))
    {ν : HeightOneSpectrum (𝓞 F) → ℝ} (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) {z : ℝ} (hz : 1 ≤ z) :
    ∑ T₁ ∈ Q.powerset with (normProd T₁ : ℝ) ≤ z,
      ∑ T₂ ∈ Q.powerset with (normProd T₂ : ℝ) ≤ z,
        idealSelbergWeight Q ν z T₁ * idealSelbergWeight Q ν z T₂ * nuProd ν (T₁ ∪ T₂) =
      (idealSelbergDenom Q ν z)⁻¹ := by
  let w := idealSelbergWeight Q ν z
  have hw0 : ∀ T ∈ Q.powerset, ¬ (normProd T : ℝ) ≤ z → w T = 0 := fun _ _ h ↦
    idealSelbergWeight_eq_zero_of_lt Q ν (lt_of_not_ge h)
  have hext : (∑ T₁ ∈ Q.powerset with (normProd T₁ : ℝ) ≤ z,
      ∑ T₂ ∈ Q.powerset with (normProd T₂ : ℝ) ≤ z, w T₁ * w T₂ * nuProd ν (T₁ ∪ T₂)) =
      ∑ T₁ ∈ Q.powerset, ∑ T₂ ∈ Q.powerset, w T₁ * w T₂ * nuProd ν (T₁ ∪ T₂) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T₁ hT₁ ↦ ?_
    by_cases h1 : (normProd T₁ : ℝ) ≤ z
    · simp only [h1, ↓reduceIte, Finset.sum_filter]
      exact Finset.sum_congr rfl fun T₂ hT₂ ↦ by
        by_cases h2 : (normProd T₂ : ℝ) ≤ z <;> simp [h2, hw0 T₂ hT₂]
    · simp only [h1, ↓reduceIte]; exact (Finset.sum_eq_zero fun _ _ ↦ by simp [hw0 T₁ hT₁ h1]).symm
  rw [hext]
  have hdiag : (∑ T₁ ∈ Q.powerset, ∑ T₂ ∈ Q.powerset, w T₁ * w T₂ * nuProd ν (T₁ ∪ T₂)) =
      ∑ L ∈ Q.powerset, (hProd ν L)⁻¹ *
        (∑ T ∈ Q.powerset, if L ⊆ T then nuProd ν T * w T else 0) ^ 2 := by
    have hterm : ∀ T₁ ∈ Q.powerset, ∀ T₂ ∈ Q.powerset, w T₁ * w T₂ * nuProd ν (T₁ ∪ T₂) =
        ∑ L ∈ Q.powerset, if L ⊆ T₁ ∧ L ⊆ T₂ then
          (hProd ν L)⁻¹ * ((nuProd ν T₁ * w T₁) * (nuProd ν T₂ * w T₂)) else 0 := by
      intro T₁ hT₁ T₂ _
      have h12 : nuProd ν (T₁ ∪ T₂) * nuProd ν (T₁ ∩ T₂) = nuProd ν T₁ * nuProd ν T₂ := by
        simpa [nuProd_def] using Finset.prod_union_inter (s₁ := T₁) (s₂ := T₂) (f := ν)
      have hinter_pos : nuProd ν (T₁ ∩ T₂) ≠ 0 :=
        (nuProd_pos hν (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hT₁))).ne'
      have hnuU : nuProd ν (T₁ ∪ T₂) =
          nuProd ν T₁ * nuProd ν T₂ * ∑ L ∈ (T₁ ∩ T₂).powerset, (hProd ν L)⁻¹ := by
        rw [sum_powerset_hProd_inv_eq hν
          (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hT₁)),
          ← h12, mul_assoc, mul_inv_cancel₀ hinter_pos, mul_one]
      have hfilt : (T₁ ∩ T₂).powerset = Q.powerset.filter fun L ↦ L ⊆ T₁ ∧ L ⊆ T₂ := by
        ext L; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
        exact ⟨fun ⟨hL1, hL2⟩ ↦ ⟨hL1.trans (Finset.mem_powerset.mp hT₁), hL1, hL2⟩, fun h ↦ h.2⟩
      rw [hnuU, hfilt, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun T₁ hT₁ ↦ Finset.sum_congr rfl fun T₂ hT₂ ↦ hterm T₁ hT₁ T₂ hT₂,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₁ _ ↦ Finset.sum_congr rfl fun T₂ _ ↦ ?_
    by_cases h1 : L ⊆ T₁ <;> by_cases h2 : L ⊆ T₂ <;> simp only [h1, h2, and_self, and_false,
      false_and, ↓reduceIte] <;> ring
  rw [hdiag]
  have hinner : ∀ L ∈ Q.powerset,
      (∑ T ∈ Q.powerset, if L ⊆ T then nuProd ν T * w T else 0) =
        if (normProd L : ℝ) ≤ z then (-1 : ℝ) ^ L.card * hProd ν L / idealSelbergDenom Q ν z
        else 0 := by
    intro L hL
    have hrew : ∀ T ∈ Q.powerset, (if L ⊆ T then nuProd ν T * w T else 0) =
        ∑ S ∈ Q.powerset with (normProd S : ℝ) ≤ z,
          if L ⊆ T ∧ T ⊆ S then (-1 : ℝ) ^ T.card * hProd ν S / idealSelbergDenom Q ν z else 0 := by
      intro T hT
      have hTQ := Finset.mem_powerset.mp hT; have hnu0 : nuProd ν T ≠ 0 := (nuProd_pos hν hTQ).ne'
      have hcancel : nuProd ν T * ((-1 : ℝ) ^ T.card / (nuProd ν T * idealSelbergDenom Q ν z)) =
          (-1 : ℝ) ^ T.card / idealSelbergDenom Q ν z := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; field_simp
      simp only [w, idealSelbergWeight_def, hTQ, ↓reduceIte, ← mul_assoc, hcancel, Finset.mul_sum]
      by_cases hLT : L ⊆ T
      · simp only [hLT, ↓reduceIte, true_and, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hTS : T ⊆ S <;> by_cases hSz : (normProd S : ℝ) ≤ z <;> simp [hTS, hSz]; ring
      · simp [hLT]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hS : ∀ S ∈ Q.powerset.filter (fun S ↦ (normProd S : ℝ) ≤ z),
        (∑ T ∈ Q.powerset,
          if L ⊆ T ∧ T ⊆ S then (-1 : ℝ) ^ T.card * hProd ν S / idealSelbergDenom Q ν z else 0) =
        if S = L then (-1 : ℝ) ^ L.card * hProd ν L / idealSelbergDenom Q ν z else 0 := by
      intro S hS
      rw [Finset.sum_congr rfl (fun _ _ ↦ by split_ifs <;> ring : ∀ T ∈ Q.powerset,
          (if L ⊆ T ∧ T ⊆ S then (-1 : ℝ) ^ T.card * hProd ν S / idealSelbergDenom Q ν z else 0) =
            (if L ⊆ T ∧ T ⊆ S then (-1 : ℝ) ^ T.card else 0) *
              (hProd ν S / idealSelbergDenom Q ν z)),
        ← Finset.sum_mul,
        sum_neg_one_pow_subset_interval (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)]
      split_ifs with hSL
      · subst hSL; ring
      · ring
    rw [Finset.sum_congr rfl hS, Finset.sum_ite_eq']; simp [hL]
  have hterm2 : ∀ L ∈ Q.powerset, (hProd ν L)⁻¹ *
      (∑ T ∈ Q.powerset, if L ⊆ T then nuProd ν T * w T else 0) ^ 2 =
        if (normProd L : ℝ) ≤ z then hProd ν L * ((idealSelbergDenom Q ν z) ^ 2)⁻¹ else 0 := by
    intro L hL; rw [hinner L hL]; split_ifs with hLz
    · have hh0 : hProd ν L ≠ 0 := (hProd_pos hν (Finset.mem_powerset.mp hL)).ne'
      have hneg1 : ((-1 : ℝ) ^ L.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, mul_pow, hneg1]; field_simp
    · simp
  rw [Finset.sum_congr rfl hterm2, ← Finset.sum_filter, ← Finset.sum_mul, ← idealSelbergDenom_def]
  have hV0 : idealSelbergDenom Q ν z ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (idealSelbergDenom_ge_one Q hν hz)).ne'
  field_simp

/-- **Abstract ideal-poset Selberg $\Lambda^2$ upper-bound sieve.** Given a finite set $A$ with
nonnegative weights $w$, a divisibility predicate `divP` at prime ideals $p \in Q$, local
densities $0 < \nu(p) < 1$, cutoff $z \ge 1$, and main mass $X$, the sifted weight sum is bounded
by $X / V(Q, \nu, z)$ plus the double remainder sum over $T_1, T_2 \subseteq Q$ of norm $\le z$. -/
theorem idealSelberg_upper_bound [DecidableEq (HeightOneSpectrum (𝓞 F))] {ι : Type*}
    (A : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ A, 0 ≤ w a)
    (Q : Finset (HeightOneSpectrum (𝓞 F))) (divP : HeightOneSpectrum (𝓞 F) → ι → Prop)
    [∀ p a, Decidable (divP p a)] {ν : HeightOneSpectrum (𝓞 F) → ℝ}
    (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) {z : ℝ} (hz : 1 ≤ z) (X : ℝ) :
    (∑ a ∈ A with ∀ p ∈ Q, ¬ divP p a, w a) ≤
      X / idealSelbergDenom Q ν z +
        ∑ T₁ ∈ Q.powerset with (normProd T₁ : ℝ) ≤ z,
          ∑ T₂ ∈ Q.powerset with (normProd T₂ : ℝ) ≤ z,
            |(∑ a ∈ A with ∀ p ∈ T₁ ∪ T₂, divP p a, w a) - nuProd ν (T₁ ∪ T₂) * X| := by
  let D := Q.powerset.filter fun T ↦ (normProd T : ℝ) ≤ z
  let lam := idealSelbergWeight Q ν z
  have h1 : (∑ a ∈ A with ∀ p ∈ Q, ¬ divP p a, w a) ≤
      ∑ a ∈ A, w a * (∑ T ∈ D with ∀ p ∈ T, divP p a, lam T) ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_le_sum fun a ha ↦ ?_
    split_ifs with hcop
    · have hfilt : D.filter (fun T ↦ ∀ p ∈ T, divP p a) = {∅} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_singleton, D, Finset.mem_powerset]
        exact ⟨fun ⟨⟨hTQ, _⟩, hdiv⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun p hpT ↦
          hcop p (hTQ hpT) (hdiv p hpT),
          fun h ↦ h ▸ ⟨⟨Finset.empty_subset Q, by simpa using hz⟩, by simp⟩⟩
      rw [hfilt, Finset.sum_singleton]; dsimp only [lam]
      rw [idealSelbergWeight_empty Q hν hz]; norm_num
    · exact mul_nonneg (hw a ha) (sq_nonneg _)
  have hexp : (∑ a ∈ A, w a * (∑ T ∈ D with ∀ p ∈ T, divP p a, lam T) ^ 2) =
      ∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * (∑ a ∈ A with ∀ p ∈ T₁ ∪ T₂, divP p a, w a) := by
    calc (∑ a ∈ A, w a * (∑ T ∈ D with ∀ p ∈ T, divP p a, lam T) ^ 2)
        = ∑ a ∈ A, ∑ T₁ ∈ D, ∑ T₂ ∈ D,
            if (∀ p ∈ T₁, divP p a) ∧ (∀ p ∈ T₂, divP p a) then lam T₁ * lam T₂ * w a else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [sq, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T₁ _ ↦ ?_; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun T₂ _ ↦ by split_ifs <;> first | tauto | ring
      _ = ∑ T₁ ∈ D, ∑ T₂ ∈ D, ∑ a ∈ A,
            if ∀ p ∈ T₁ ∪ T₂, divP p a then lam T₁ * lam T₂ * w a else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T₂ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          have hiff : ((∀ p ∈ T₁, divP p a) ∧ (∀ p ∈ T₂, divP p a)) ↔
              (∀ p ∈ T₁ ∪ T₂, divP p a) := by
            simp only [Finset.mem_union]
            exact ⟨fun ⟨h1, h2⟩ p hp ↦ hp.elim (h1 p) (h2 p),
              fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩⟩
          simp only [hiff]
      _ = ∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * (∑ a ∈ A with ∀ p ∈ T₁ ∪ T₂, divP p a, w a) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum, Finset.sum_filter]
  have hsplit : (∑ T₁ ∈ D, ∑ T₂ ∈ D,
      lam T₁ * lam T₂ * (∑ a ∈ A with ∀ p ∈ T₁ ∪ T₂, divP p a, w a)) =
      X * (∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ * nuProd ν (T₁ ∪ T₂)) +
        ∑ T₁ ∈ D, ∑ T₂ ∈ D, lam T₁ * lam T₂ *
          ((∑ a ∈ A with ∀ p ∈ T₁ ∪ T₂, divP p a, w a) - nuProd ν (T₁ ∪ T₂) * X) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine h1.trans ?_
  rw [hexp, hsplit, idealSelbergWeight_mainSum_eq Q hν hz, ← div_eq_mul_inv]
  refine add_le_add_right (Finset.sum_le_sum fun T₁ _ ↦ Finset.sum_le_sum fun T₂ _ ↦ ?_) _
  have hlam : |lam T₁ * lam T₂| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_idealSelbergWeight_le_one Q hν hz T₁,
      abs_idealSelbergWeight_le_one Q hν hz T₂, abs_nonneg (lam T₁), abs_nonneg (lam T₂)]
  exact (le_abs_self _).trans (by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hlam (abs_nonneg _)).trans_eq (one_mul _))

/-- Specialization of `NumberField.idealSelberg_upper_bound` to an ideal-divisibility predicate
`div : Ideal (𝓞 F) → ι → Prop` satisfying `div (idealProd T) a ↔ ∀ p ∈ T, div p.asIdeal a`. -/
theorem idealSelberg_upper_bound_ideal [DecidableEq (HeightOneSpectrum (𝓞 F))] {ι : Type*}
    (A : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ A, 0 ≤ w a) (Q : Finset (HeightOneSpectrum (𝓞 F)))
    (div : Ideal (𝓞 F) → ι → Prop) [∀ I a, Decidable (div I a)]
    (hdiv : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ a ∈ A,
      div (idealProd T) a ↔ ∀ p ∈ T, div p.asIdeal a)
    {ν : HeightOneSpectrum (𝓞 F) → ℝ} (hν : ∀ p ∈ Q, 0 < ν p ∧ ν p < 1) {z : ℝ} (hz : 1 ≤ z)
    (X : ℝ) :
    (∑ a ∈ A with ∀ p ∈ Q, ¬ div p.asIdeal a, w a) ≤
      X / idealSelbergDenom Q ν z +
        ∑ T₁ ∈ Q.powerset with (normProd T₁ : ℝ) ≤ z,
          ∑ T₂ ∈ Q.powerset with (normProd T₂ : ℝ) ≤ z,
            |(∑ a ∈ A with div (idealProd (T₁ ∪ T₂)) a, w a) - nuProd ν (T₁ ∪ T₂) * X| := by
  refine (idealSelberg_upper_bound A hw Q (fun p a ↦ div p.asIdeal a) hν hz X).trans_eq
    (congrArg (X / idealSelbergDenom Q ν z + ·)
      (Finset.sum_congr rfl fun T₁ _ ↦ Finset.sum_congr rfl fun T₂ _ ↦ ?_))
  have hcongr : (∑ a ∈ A with ∀ p ∈ T₁ ∪ T₂, div p.asIdeal a, w a) =
      ∑ a ∈ A with div (idealProd (T₁ ∪ T₂)) a, w a :=
    Finset.sum_congr (by ext a; simp only [Finset.mem_filter]; exact and_congr_right fun ha ↦
      (hdiv (T₁ ∪ T₂) a ha).symm) fun _ _ ↦ rfl
  rw [hcongr]

end IdealPosetSelberg

/-! ### Part 2: Elementary Stirling and Mertens Lower Bounds for `idealSelbergDenom` -/

section DenominatorLowerBounds

variable {F : Type*} [Field F] [NumberField F]

/-- **Truncated Euler product / Stirling tail lower bound** for the canonical ideal Selberg
denominator: if $y \ge 1$ and $y^k \le z$, then
$V(Q, N^{-1}, z) \ge \exp(\sum_{p \in P_y} N(p)^{-1}) - \sum_{r = k + 1}^{|P_y|} M^r / r!$,
where $P_y = \{p \in Q : N(p) \le y\}$ and $M = \sum_{p \in P_y} (N(p) - 1)^{-1}$. -/
theorem idealSelbergDenom_ge_exp_sub_tail (Q : Finset (HeightOneSpectrum (𝓞 F)))
    {z y : ℝ} {k : ℕ} (hy : 1 ≤ y) (hyk : y ^ k ≤ z) :
    Real.exp (∑ p ∈ Q with (Ideal.absNorm p.asIdeal : ℝ) ≤ y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) -
        ∑ r ∈ Finset.Ioc k (Q.filter fun p ↦ (Ideal.absNorm p.asIdeal : ℝ) ≤ y).card,
          (∑ p ∈ Q with (Ideal.absNorm p.asIdeal : ℝ) ≤ y,
            ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹) ^ r / (r.factorial : ℝ) ≤
      idealSelbergDenom Q (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) z := by
  classical
  let Py := Q.filter fun p ↦ (Ideal.absNorm p.asIdeal : ℝ) ≤ y
  let ν : HeightOneSpectrum (𝓞 F) → ℝ := fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹
  let M : ℝ := ∑ p ∈ Py, ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹
  have hν_nonneg : ∀ p : HeightOneSpectrum (𝓞 F), 0 ≤ ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹ :=
    fun p ↦ inv_nonneg.mpr (by
      have h2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
      linarith)
  have hexp_le : Real.exp (∑ p ∈ Py, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) ≤
      ∑ T ∈ Py.powerset, hProd ν T := by
    rw [Real.exp_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p _ ↦ ?_).trans_eq
      (by rw [Finset.prod_one_add]; exact Finset.sum_congr rfl fun T _ ↦ (hProd_inv_absNorm T).symm)
    have h2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
    have hsub_pos : 0 < 1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹ :=
      sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))
    have he2 : Real.exp (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤
        (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹)⁻¹ := by
      rw [← inv_inv (Real.exp (Ideal.absNorm p.asIdeal : ℝ)⁻¹), ← Real.exp_neg]
      exact inv_anti₀ hsub_pos
        (by linarith [Real.add_one_le_exp (-(Ideal.absNorm p.asIdeal : ℝ)⁻¹)])
    refine he2.trans_eq ?_
    have : (Ideal.absNorm p.asIdeal : ℝ) ≠ 0 := by linarith
    have : (Ideal.absNorm p.asIdeal : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hpart : ∑ T ∈ Py.powerset, hProd ν T =
      (∑ T ∈ Py.powerset with T.card ≤ k, hProd ν T) +
        ∑ r ∈ Finset.Ioc k Py.card, ∑ T ∈ Py.powersetCard r, hProd ν T := by
    rw [← Finset.sum_filter_add_sum_filter_not Py.powerset (fun T ↦ T.card ≤ k)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Ioc k Py.card)
      (fun T hT ↦ by
        rcases Finset.mem_filter.mp hT with ⟨hsub, hgt⟩
        exact Finset.mem_Ioc.mpr ⟨by omega, Finset.card_le_card (Finset.mem_powerset.mp hsub)⟩)]
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    have hrk : k < r := (Finset.mem_Ioc.mp hr).1
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩
  have hhead : ∑ T ∈ Py.powerset with T.card ≤ k, hProd ν T ≤ idealSelbergDenom Q ν z := by
    rw [idealSelbergDenom_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT ↦ ?_) fun T _ _ ↦ by
      rw [hProd_inv_absNorm]; exact Finset.prod_nonneg fun p _ ↦ hν_nonneg p
    rcases Finset.mem_filter.mp hT with ⟨hTPy, hcard⟩
    have hTPy' := Finset.mem_powerset.mp hTPy
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hTPy'.trans (Finset.filter_subset _ _)), ?_⟩
    calc (normProd T : ℝ) = ∏ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ) := by
          rw [normProd_def, Nat.cast_prod]
      _ ≤ ∏ _p ∈ T, y := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
          fun p hp ↦ (Finset.mem_filter.mp (hTPy' hp)).2
      _ = y ^ T.card := Finset.prod_const y
      _ ≤ y ^ k := pow_le_pow_right₀ hy hcard
      _ ≤ z := hyk
  have htail : ∑ r ∈ Finset.Ioc k Py.card, ∑ T ∈ Py.powersetCard r, hProd ν T ≤
      ∑ r ∈ Finset.Ioc k Py.card, M ^ r / (r.factorial : ℝ) :=
    Finset.sum_le_sum fun r _ ↦ by
      rw [Finset.sum_congr rfl fun T _ ↦ hProd_inv_absNorm T]
      exact Finset.sum_powersetCard_prod_le Py (fun p _ ↦ hν_nonneg p) r
  linarith

/-- **Clean half-exponential lower bound** for the canonical ideal Selberg denominator: if
$k \ge 2$, $y \ge 1$, $y^k \le z$, and $5 \sum_{p \in Q,\, N(p) \le y} (N(p) - 1)^{-1} \le k$,
then $V(Q, N^{-1}, z) \ge \frac{1}{2} \exp(\sum_{p \in Q,\, N(p) \le y} N(p)^{-1})$. -/
theorem idealSelbergDenom_ge_half_exp (Q : Finset (HeightOneSpectrum (𝓞 F)))
    {z y : ℝ} {k : ℕ} (hk : 2 ≤ k) (hy : 1 ≤ y) (hyk : y ^ k ≤ z)
    (hM : 5 * ∑ p ∈ Q with (Ideal.absNorm p.asIdeal : ℝ) ≤ y,
        ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹ ≤ k) :
    (1 / 2 : ℝ) *
        Real.exp (∑ p ∈ Q with (Ideal.absNorm p.asIdeal : ℝ) ≤ y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) ≤
      idealSelbergDenom Q (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) z := by
  let Py := Q.filter fun p ↦ (Ideal.absNorm p.asIdeal : ℝ) ≤ y
  let M : ℝ := ∑ p ∈ Py, ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun p _ ↦ inv_nonneg.mpr (by
    have h2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
    linarith)
  have hbase := idealSelbergDenom_ge_exp_sub_tail Q hy hyk
  have htail_le : ∑ r ∈ Finset.Ioc k Py.card, M ^ r / (r.factorial : ℝ) ≤ 1 / 2 := by
    have hterm : ∀ r ∈ Finset.Ioc k Py.card, M ^ r / (r.factorial : ℝ) ≤ (11 / 20 : ℝ) ^ r := by
      intro r hr
      have hrk : k < r := (Finset.mem_Ioc.mp hr).1
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have hrr_le : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1) ^ r := by
        rw [← Real.exp_nat_mul, mul_one]
        exact (Finset.single_le_sum (fun _ _ ↦ by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self r))).trans
          (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1))
      have hMr : M / (r : ℝ) ≤ 1 / 5 := by
        rw [div_le_iff₀ hr_pos]
        have hkr : (k : ℝ) ≤ r := by exact_mod_cast hrk.le
        linarith
      have hratio : M / (r : ℝ) * Real.exp 1 ≤ 11 / 20 := by
        have := lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 11 / 4)
        nlinarith [Real.exp_pos 1, div_nonneg hM_nonneg hr_pos.le]
      calc M ^ r / (r.factorial : ℝ)
          = (M / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by rw [div_pow]; field_simp
        _ ≤ (M / (r : ℝ)) ^ r * (Real.exp 1) ^ r :=
            mul_le_mul_of_nonneg_left hrr_le (pow_nonneg (div_nonneg hM_nonneg hr_pos.le) r)
        _ = (M / (r : ℝ) * Real.exp 1) ^ r := (mul_pow _ _ r).symm
        _ ≤ (11 / 20 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hratio r
    calc ∑ r ∈ Finset.Ioc k Py.card, M ^ r / (r.factorial : ℝ)
        ≤ ∑ r ∈ Finset.Ioc k Py.card, (11 / 20 : ℝ) ^ r := Finset.sum_le_sum hterm
      _ ≤ ∑ r ∈ Finset.Icc 3 (max Py.card 3), (11 / 20 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
            rcases Finset.mem_Ioc.mp hr with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨by omega, le_max_of_le_left h2⟩) (fun _ _ _ ↦ by positivity)
      _ ≤ 1 / 2 := by
          set N := max Py.card 3
          have hsub_sum : ∑ r ∈ Finset.Icc 3 N, (11 / 20 : ℝ) ^ r =
              (11 / 20 : ℝ) ^ 3 * ∑ j ∈ Finset.range (N - 2), (11 / 20 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ ↦ r - 3)
              (fun r hr ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega))
              (fun r₁ hr₁ r₂ hr₂ heq ↦ by
                have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega)
              (fun j hj ↦ ⟨j + 3, Finset.mem_Icc.mpr ⟨by omega,
                by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
              (fun r hr ↦ by
                have := (Finset.mem_Icc.mp hr).1
                rw [← pow_add, show 3 + (r - 3) = r by omega])
          rw [hsub_sum, geom_sum_eq (by norm_num : (11 / 20 : ℝ) ≠ 1)]
          have : 0 ≤ (11 / 20 : ℝ) ^ (N - 2) := by positivity
          have : ((11 / 20 : ℝ) ^ (N - 2) - 1) / (11 / 20 - 1) =
              (1 - (11 / 20 : ℝ) ^ (N - 2)) * (20 / 9) := by ring
          nlinarith
  have hexp_ge_one : 1 ≤ Real.exp (∑ p ∈ Py, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) :=
    Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
  linarith

end DenominatorLowerBounds

/-- **Mertens upper bound for prime ideal reciprocal sums.** For any number field $F$, there exists
$C_F > 0$ such that for every finite set $Q$ of height-one primes and every $y \ge 3$,
$\sum_{p \in Q,\, N(p) \le y} (N(p) - 1)^{-1} \le C_F (\log\log y + 1)$. -/
theorem sum_inv_absNorm_sub_one_le (F : Type*) [Field F] [NumberField F] :
    ∃ C > (0 : ℝ), ∀ (Q : Finset (HeightOneSpectrum (𝓞 F))) {y : ℝ}, 3 ≤ y →
      ∑ p ∈ Q with (Ideal.absNorm p.asIdeal : ℝ) ≤ y,
          ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹ ≤
        C * (Real.log (Real.log y) + 1) := by
  obtain ⟨c, hc⟩ :=
    (TauCeti.LFunctions.isBigO_primeSummatory_inv_absNorm_sub_log_log_sub_mertensConstant F).bound
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hc
  let Y := max Y₀ 3
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
  let S : ℝ → ℝ := TauCeti.primeSummatory F (fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹)
  have hSY : 0 ≤ S Y := TauCeti.summatory_nonneg _ (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) Y
  let B := |TauCeti.LFunctions.mertensConstant F| + |c| + S Y + 1
  have hB1 : 1 ≤ B := by linarith [abs_nonneg (TauCeti.LFunctions.mertensConstant F), abs_nonneg c]
  refine ⟨2 * B, by linarith, fun Q {y} hy ↦ ?_⟩
  have hcomp : ∑ p ∈ Q with (Ideal.absNorm p.asIdeal : ℝ) ≤ y,
      ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹ ≤ 2 * S y := by
    dsimp only [S]; rw [TauCeti.primeSummatory_apply, Finset.mul_sum]
    refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp ↦ (TauCeti.mem_normLE _).mpr (Finset.mem_filter.mp hp).2)
      fun _ _ _ ↦ by positivity)
    have h2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hll : 0 ≤ Real.log (Real.log y) :=
    Real.log_nonneg (hlog3.le.trans (Real.log_le_log (by norm_num) hy))
  have hSy : S y ≤ B * (Real.log (Real.log y) + 1) := by
    by_cases hyY : Y ≤ y
    · have hbd := hY₀ y ((le_max_left Y₀ 3).trans hyY)
      have hlogy : (1 : ℝ) < Real.log y := hlog3.trans_le (Real.log_le_log (by norm_num) hy)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))] at hbd
      have hc1 : c * (Real.log y)⁻¹ ≤ |c| :=
        (mul_le_mul_of_nonneg_right (le_abs_self c) (inv_nonneg.mpr (by linarith))).trans
          ((mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hlogy.le) (abs_nonneg c)).trans_eq
            (mul_one _))
      nlinarith [(abs_le.mp hbd).2, le_abs_self (TauCeti.LFunctions.mertensConstant F)]
    · have hle : S y ≤ S Y :=
        TauCeti.summatory_mono _ (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (le_of_not_ge hyY)
      nlinarith [abs_nonneg (TauCeti.LFunctions.mertensConstant F), abs_nonneg c]
  nlinarith

/-! ### Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for `NumberField.idealSelbergDenom`,
`NumberField.idealSelbergWeight`, `NumberField.idealSelberg_upper_bound`, and
`NumberField.sum_inv_absNorm_sub_one_le` over $\mathbb{Q}$. -/
lemma rat_idealSelberg_nonvacuity [DecidableEq (HeightOneSpectrum (𝓞 ℚ))] :
    idealSelbergDenom (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
        (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) 2 = 1 ∧
      idealSelbergWeight (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
        (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) 2 ∅ = 1 ∧
      (∑ _a ∈ ({0, 1} : Finset ℕ) with
          ∀ p ∈ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))), ¬ (p.asIdeal ≠ ⊥), (1 : ℝ)) ≤
        (2 : ℝ) / idealSelbergDenom (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
          (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) 2 +
          ∑ T₁ ∈ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))).powerset with (normProd T₁ : ℝ) ≤ 2,
            ∑ T₂ ∈ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))).powerset with (normProd T₂ : ℝ) ≤ 2,
              |(∑ _a ∈ ({0, 1} : Finset ℕ) with ∀ p ∈ T₁ ∪ T₂, p.asIdeal ≠ ⊥, (1 : ℝ)) -
                nuProd (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) (T₁ ∪ T₂) * 2| ∧
      ∃ C > (0 : ℝ), ∀ y : ℝ, 3 ≤ y →
        ∑ p ∈ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) with (Ideal.absNorm p.asIdeal : ℝ) ≤ y,
            ((Ideal.absNorm p.asIdeal : ℝ) - 1)⁻¹ ≤
          C * (Real.log (Real.log y) + 1) := by
  have hdenom :
      idealSelbergDenom (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
        (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) 2 = 1 := by
    rw [idealSelbergDenom_def, Finset.powerset_empty, Finset.filter_singleton]
    simp [normProd_empty]
  have hwt :
      idealSelbergWeight (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
        (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) 2 ∅ = 1 :=
    idealSelbergWeight_empty (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) (by simp) (by norm_num)
  have hsieve := idealSelberg_upper_bound ({0, 1} : Finset ℕ) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (fun p _ ↦ p.asIdeal ≠ ⊥) (ν := fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹)
    (by simp) (by norm_num : (1 : ℝ) ≤ 2) (2 : ℝ)
  obtain ⟨C, hC, hbd⟩ := sum_inv_absNorm_sub_one_le ℚ
  exact ⟨hdenom, hwt, hsieve, C, hC, fun y hy ↦ hbd ∅ hy⟩

end NumberField
