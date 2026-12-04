module

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import PaperLib.RingTheory.Ideal.SymbolicPower

/-!
# Associated-Prime Symbolic Powers and Primary-Component Grouping

For any ideal `I` of a commutative semiring `R`, its `n`-th associated-prime symbolic power
`I.associatedSymbolicPow n` is the intersection
`⨅ p : I.associatedPrimes, (I ^ n).saturationBy p.1.primeCompl` of the `(R \ p)`-saturations of
`I ^ n` over all associated primes `p ∈ I.associatedPrimes`. In any localization `S` of `R` at
`p ∈ I.associatedPrimes` (`[IsLocalization.AtPrime S p.1]`), the `p`-factor coincides with the
contraction `((I.map (algebraMap R S)) ^ n).comap (algebraMap R S)` (`(I^n R_p) ∩ R`), giving
`Ideal.associatedSymbolicPow_eq_iInf_comap_map_atPrime`.

While `Ideal.minimalSymbolicPow` intersects only over minimal primes, `Ideal.associatedSymbolicPow`
accounts for embedded associated primes:
1. For a `P`-primary ideal `Q` (in particular for a prime ideal `P`), `Q.associatedPrimes = {P}`
   and `P.associatedSymbolicPow n = P.symbolicPow n`.
2. `I.associatedSymbolicPow` forms a multiplicative ideal filtration (`Ideal.IsMulFiltration`)
   containing `I ^ n`, with `I.associatedSymbolicPow 1 = I` whenever `I` admits a minimal primary
   decomposition (hence unconditionally over any `[CommRing R] [IsNoetherianRing R]`), and
   `I.associatedSymbolicPow n ≤ I.minimalSymbolicPow n`.
3. Whenever `I` is radical and admits a minimal primary decomposition (or `[IsNoetherianRing R]`),
   `I.associatedPrimes = I.minimalPrimes` and `I.associatedSymbolicPow n = I.minimalSymbolicPow n`
   for all `n : ℕ`.
4. Passing to the inclusion-maximal associated primes `I.maximalAssociatedPrimes` omits redundant
   smaller primes: whenever `I` admits a minimal primary decomposition `t`,
   `I.associatedSymbolicPow n` reduces to the finite infimum over `m : I.maximalAssociatedPrimes`
   of `(I ^ n).saturationBy m.1.primeCompl`, each factor equals
   `(J_m ^ n).saturationBy m.1.primeCompl` where `J_m = ⨅ Q ∈ {Q ∈ t | Q.radical ≤ m.1}`,
   and whenever `J_m ^ n` is `m.1.primeCompl`-saturated (such as for monomial ideals over a
   domain), `I.associatedSymbolicPow n = ⨅ m : I.maximalAssociatedPrimes, J_m ^ n`.
5. Over `ℚ[X, Y]` (`Ideal.embIdeal = (X^2, X Y)`), `embIdeal.associatedSymbolicPow 1 = embIdeal <
   embIdeal.minimalSymbolicPow 1`, separating the two notions of symbolic power, while on
   `Ideal.QuadCone` the prime `quadConePrime` satisfies
   `quadConePrime ^ 2 < quadConePrime.associatedSymbolicPow 2`.

## Main declarations

* `Ideal.associatedSymbolicPow`, `Ideal.associatedSymbolicPow_def`,
  `Ideal.mem_associatedSymbolicPow_iff`, `Ideal.mem_associatedSymbolicPow_iff_forall`,
  `Ideal.associatedSymbolicPow_eq_iInf_comap_map_atPrime`: associated-prime symbolic powers and
  localization contraction formula.
* `Ideal.associatedSymbolicPow_top`, `Ideal.associatedSymbolicPow_zero`,
  `Ideal.associatedPrimes_of_isPrimary`, `Ideal.associatedSymbolicPow_of_isPrimary`,
  `Ideal.associatedSymbolicPow_of_isPrime`, `Ideal.pow_le_associatedSymbolicPow`,
  `Ideal.associatedSymbolicPow_succ_le`, `Ideal.antitone_associatedSymbolicPow`,
  `Ideal.associatedSymbolicPow_mul_le`, `Ideal.instIsMulFiltrationAssociatedSymbolicPow`:
  boundaries, primary/prime collapse, and multiplicative filtration structure.
* `Ideal.associatedSymbolicPow_one_of_isMinimalPrimaryDecomposition`,
  `Ideal.associatedSymbolicPow_one`,
  `Ideal.associatedSymbolicPow_le_self_of_isMinimalPrimaryDecomposition`,
  `Ideal.radical_associatedSymbolicPow_of_isMinimalPrimaryDecomposition`,
  `Ideal.minimalPrimes_subset_associatedPrimes_of_isMinimalPrimaryDecomposition`,
  `Ideal.associatedSymbolicPow_le_minimalSymbolicPow_of_isMinimalPrimaryDecomposition`,
  `Ideal.associatedPrimes_eq_minimalPrimes_of_isRadical_of_isMinimalPrimaryDecomposition`,
  `Ideal.associatedSymbolicPow_eq_minimalSymbolicPow_of_isRadical_of_isMinimalPrimaryDecomposition`:
  exact `n = 1` identity, comparison with `minimalSymbolicPow`, and radical coincidence.
* `Ideal.maximalAssociatedPrimes`, `Ideal.maximalAssociatedPrimes_def`,
  `Ideal.mem_maximalAssociatedPrimes_iff`,
  `Ideal.associatedSymbolicPow_eq_iInf_maximal_of_forall_le`,
  `Ideal.associatedSymbolicPow_eq_iInf_maximal_of_isMinimalPrimaryDecomposition`,
  `Ideal.saturationBy_pow_eq_iInf_filter_of_isMinimalPrimaryDecomposition`,
  `Ideal.associatedSymbolicPow_eq_iInf_pow_maximal_of_isSaturatedBy`: reduction to maximal
  associated primes and primary-component grouping.
* `Ideal.associatedSymbolicPow_one_embIdeal`,
  `Ideal.associatedSymbolicPow_one_lt_minimalSymbolicPow_embIdeal`,
  `Ideal.quadConePrime_sq_lt_associatedSymbolicPow_two`: separating witnesses in `ℚ[X, Y]` and on
  the quadratic cone.
-/

@[expose] public section

namespace Ideal

/-! ### Associated-prime symbolic powers and filtration structure -/

section Core

variable {R : Type*} [CommSemiring R]

/-- The `n`-th associated-prime symbolic power `I^{(n)}` of an ideal `I : Ideal R`, defined as
`⨅ p : I.associatedPrimes, (I ^ n).saturationBy p.1.primeCompl`. -/
def associatedSymbolicPow (I : Ideal R) (n : ℕ) : Ideal R :=
  ⨅ p : I.associatedPrimes, (I ^ n).saturationBy p.1.primeCompl

/-- Definitional expansion of `Ideal.associatedSymbolicPow`. -/
theorem associatedSymbolicPow_def (I : Ideal R) (n : ℕ) :
    I.associatedSymbolicPow n =
      ⨅ p : I.associatedPrimes, (I ^ n).saturationBy p.1.primeCompl :=
  rfl

/-- Elementwise membership criterion for `I.associatedSymbolicPow n`. -/
@[simp, grind =]
theorem mem_associatedSymbolicPow_iff {I : Ideal R} {n : ℕ} {r : R} :
    r ∈ I.associatedSymbolicPow n ↔
      ∀ p : I.associatedPrimes, ∃ s ∉ p.1, s * r ∈ I ^ n := by
  rw [associatedSymbolicPow_def, Submodule.mem_iInf]
  refine forall_congr' fun p ↦ ?_
  rw [Submodule.mem_saturationBy_iff]
  simp only [mem_primeCompl_iff, smul_eq_mul]

/-- Unbundled prime quantification for `I.associatedSymbolicPow n`. -/
theorem mem_associatedSymbolicPow_iff_forall {I : Ideal R} {n : ℕ} {r : R} :
    r ∈ I.associatedSymbolicPow n ↔
      ∀ P : Ideal R, P ∈ I.associatedPrimes →
        ∀ [P.IsPrime], r ∈ (I ^ n).saturationBy P.primeCompl := by
  rw [associatedSymbolicPow_def, Submodule.mem_iInf]
  exact ⟨fun h P hP _ ↦ h ⟨P, hP⟩, fun h p ↦ h p.1 p.2⟩

/-- Localization-contraction characterization of `I.associatedSymbolicPow n`:
`I.associatedSymbolicPow n = ⨅ p : I.associatedPrimes, ((I.map ι_p) ^ n).comap ι_p`. -/
theorem associatedSymbolicPow_eq_iInf_comap_map_atPrime (I : Ideal R) (n : ℕ) :
    I.associatedSymbolicPow n =
      ⨅ p : I.associatedPrimes,
        ((I.map (algebraMap R (Localization.AtPrime p.1))) ^ n).comap
          (algebraMap R (Localization.AtPrime p.1)) := by
  rw [associatedSymbolicPow_def]
  refine iInf_congr fun p ↦ ?_
  rw [← Ideal.map_pow, comap_map_algebraMap_eq_saturationBy p.1.primeCompl]

/-- Every associated-prime symbolic power of the unit ideal `⊤` equals `⊤`. -/
@[simp, grind =]
theorem associatedSymbolicPow_top (n : ℕ) :
    (⊤ : Ideal R).associatedSymbolicPow n = ⊤ := by
  ext r
  simp only [mem_associatedSymbolicPow_iff, Submodule.mem_top, iff_true]
  intro ⟨p, hp⟩
  exfalso
  obtain ⟨hp_prime, x, hpx⟩ := hp
  have htop_col : (⊤ : Ideal R).colon ({x} : Set R) = ⊤ := by
    ext y
    simp only [Submodule.mem_colon_singleton, Submodule.mem_top]
  rw [htop_col, radical_top] at hpx
  exact hp_prime.ne_top hpx

/-- The `0`-th associated-prime symbolic power of any ideal `I` equals `⊤`. -/
@[simp, grind =]
theorem associatedSymbolicPow_zero (I : Ideal R) :
    I.associatedSymbolicPow 0 = ⊤ := by
  rw [associatedSymbolicPow_def]
  simp only [pow_zero, one_eq_top, Submodule.saturationBy_top, iInf_top]

/-- Any `P`-primary ideal `Q` satisfies `Q.IsMinimalPrimaryDecomposition {Q}`. -/
theorem isMinimalPrimaryDecomposition_singleton_of_isPrimary {Q : Ideal R}
    (hQ : Q.IsPrimary) :
    Q.IsMinimalPrimaryDecomposition ({Q} : Finset (Ideal R)) := by
  refine isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.inf_singleton, id_eq]
  · intro J hJ
    rwa [Finset.mem_singleton.mp hJ]
  · intro J₁ hJ₁ J₂ hJ₂ hne
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hJ₁ hJ₂
    exact absurd (hJ₁.trans hJ₂.symm) hne
  · intro J hJ hle
    rw [Finset.mem_singleton.mp hJ, Finset.erase_singleton, Finset.inf_empty] at hle
    exact hQ.ne_top (top_unique hle)

/-- Over any commutative semiring, the associated primes of a primary ideal `Q` form the singleton
`{Q.radical}`. -/
theorem associatedPrimes_of_isPrimary {Q : Ideal R} (hQ : Q.IsPrimary) :
    Q.associatedPrimes = {Q.radical} := by
  rw [← image_radical_eq_associatedPrimes_ideal
    (isMinimalPrimaryDecomposition_singleton_of_isPrimary hQ)]
  simp only [Finset.coe_singleton, Set.image_singleton]

/-- Over any commutative semiring, a `P`-primary ideal `Q` has associated-prime symbolic powers
`Q.associatedSymbolicPow n = (Q ^ n).saturationBy P.primeCompl`. -/
theorem associatedSymbolicPow_of_isPrimary {Q P : Ideal R} (hQ : Q.IsPPrimary P) (n : ℕ) :
    have : P.IsPrime := hQ.isPrime
    Q.associatedSymbolicPow n = (Q ^ n).saturationBy P.primeCompl := by
  have hP : P.IsPrime := hQ.isPrime
  have hass : Q.associatedPrimes = {P} := by
    rw [associatedPrimes_of_isPrimary hQ.isPrimary, hQ.radical_eq]
  refine le_antisymm ?_ (le_iInf fun ⟨J, hJp⟩ ↦ ?_)
  · have hmem : P ∈ Q.associatedPrimes := hass ▸ Set.mem_singleton P
    exact iInf_le (fun p : Q.associatedPrimes ↦ (Q ^ n).saturationBy p.1.primeCompl) ⟨P, hmem⟩
  · obtain rfl : J = P := Set.mem_singleton_iff.mp (hass ▸ hJp)
    exact le_rfl

/-- When `P` is a prime ideal, `P.associatedSymbolicPow n` coincides with `P.symbolicPow n`. -/
@[simp, grind =]
theorem associatedSymbolicPow_of_isPrime (P : Ideal R) [hP : P.IsPrime] (n : ℕ) :
    P.associatedSymbolicPow n = P.symbolicPow n := by
  rw [associatedSymbolicPow_of_isPrimary hP.isPPrimary_self n, symbolicPow_def]

/-- Every ordinary power `I ^ n` of an ideal `I` is contained in `I.associatedSymbolicPow n`. -/
theorem pow_le_associatedSymbolicPow (I : Ideal R) (n : ℕ) :
    I ^ n ≤ I.associatedSymbolicPow n :=
  le_iInf fun p ↦ (I ^ n).le_saturationBy p.1.primeCompl

/-- Associated-prime symbolic powers decrease by single steps:
`I.associatedSymbolicPow (n + 1) ≤ I.associatedSymbolicPow n`. -/
theorem associatedSymbolicPow_succ_le (I : Ideal R) (n : ℕ) :
    I.associatedSymbolicPow (n + 1) ≤ I.associatedSymbolicPow n :=
  iInf_mono fun _ ↦ Submodule.saturationBy_mono (pow_le_pow_right (Nat.le_succ n))

/-- The associated-prime symbolic power sequence `n ↦ I.associatedSymbolicPow n` is antitone. -/
theorem antitone_associatedSymbolicPow (I : Ideal R) :
    Antitone I.associatedSymbolicPow :=
  antitone_nat_of_succ_le (associatedSymbolicPow_succ_le I)

/-- Submultiplicativity of associated-prime symbolic powers:
`I.associatedSymbolicPow m * I.associatedSymbolicPow n ≤ I.associatedSymbolicPow (m + n)`. -/
theorem associatedSymbolicPow_mul_le (I : Ideal R) (m n : ℕ) :
    I.associatedSymbolicPow m * I.associatedSymbolicPow n ≤
      I.associatedSymbolicPow (m + n) := by
  refine le_iInf fun p ↦ Submodule.mul_le.mpr fun x hx y hy ↦ ?_
  obtain ⟨s, hs, hsx⟩ := mem_associatedSymbolicPow_iff.mp hx p
  obtain ⟨t, ht, hty⟩ := mem_associatedSymbolicPow_iff.mp hy p
  refine Submodule.mem_saturationBy_iff.mpr
    ⟨s * t, p.1.primeCompl.mul_mem hs ht, ?_⟩
  have heq : (s * t) • (x * y) = (s * x) * (t * y) := by
    rw [smul_eq_mul]
    ring
  rw [heq, pow_add]
  exact mul_mem_mul hsx hty

/-- For any ideal `I`, `I.associatedSymbolicPow` forms a multiplicative ideal filtration
(`Ideal.IsMulFiltration`). -/
instance instIsMulFiltrationAssociatedSymbolicPow (I : Ideal R) :
    IsMulFiltration I.associatedSymbolicPow where
  zero_eq_top := associatedSymbolicPow_zero I
  antitone := antitone_associatedSymbolicPow I
  mul_le := associatedSymbolicPow_mul_le I

end Core

/-! ### Primary decompositions, minimal-prime comparison, and radical coincidence -/

section PrimaryComparison

variable {R : Type*} [CommSemiring R]

/-- If `I` admits a minimal primary decomposition `t`, then `I.associatedSymbolicPow 1 = I`. -/
theorem associatedSymbolicPow_one_of_isMinimalPrimaryDecomposition {I : Ideal R}
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) :
    I.associatedSymbolicPow 1 = I := by
  refine le_antisymm ?_ ((pow_one I).symm.trans_le (pow_le_associatedSymbolicPow I 1))
  have hle_mem : ∀ Q : Ideal R, Q ∈ t → I.associatedSymbolicPow 1 ≤ Q := by
    intro Q hQ
    have hQprim : Q.IsPrimary := ht.primary hQ
    have hQprime : Q.radical.IsPrime := isPrime_radical hQprim
    have hQp : Q.IsPPrimary Q.radical := ⟨hQprim, rfl⟩
    have hass : Q.radical ∈ I.associatedPrimes := radical_mem_associatedPrimes_of_mem ht hQ
    have hle1 : I.associatedSymbolicPow 1 ≤ (I ^ 1).saturationBy Q.radical.primeCompl :=
      iInf_le (fun q : I.associatedPrimes ↦ (I ^ 1).saturationBy q.1.primeCompl) ⟨Q.radical, hass⟩
    have hIQ : I ≤ Q := ht.inf_eq.symm.trans_le (Finset.inf_le hQ)
    refine hle1.trans ?_
    rw [pow_one]
    exact (Submodule.saturationBy_le_iff hQp.isSaturatedBy_primeCompl).mpr hIQ
  calc
    I.associatedSymbolicPow 1 ≤ t.inf id := by
      rw [Finset.inf_eq_iInf]
      exact le_iInf fun (Q : Ideal R) ↦ le_iInf fun hQ ↦ hle_mem Q hQ
    _ = I := ht.inf_eq

/-- For `n ≠ 0`, `I.associatedSymbolicPow n ≤ I` whenever `I` admits a minimal primary
decomposition `t`. -/
theorem associatedSymbolicPow_le_self_of_isMinimalPrimaryDecomposition {I : Ideal R}
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) {n : ℕ} (hn : n ≠ 0) :
    I.associatedSymbolicPow n ≤ I := by
  refine (antitone_associatedSymbolicPow I (Nat.one_le_iff_ne_zero.mpr hn)).trans ?_
  exact (associatedSymbolicPow_one_of_isMinimalPrimaryDecomposition ht).le

/-- For `n ≠ 0`, the radical of `I.associatedSymbolicPow n` equals `I.radical` whenever `I` admits
a minimal primary decomposition `t`. -/
theorem radical_associatedSymbolicPow_of_isMinimalPrimaryDecomposition {I : Ideal R}
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) {n : ℕ} (hn : n ≠ 0) :
    (I.associatedSymbolicPow n).radical = I.radical := by
  refine le_antisymm
    (radical_mono (associatedSymbolicPow_le_self_of_isMinimalPrimaryDecomposition ht hn)) ?_
  rw [← radical_pow I hn]
  exact radical_mono (pow_le_associatedSymbolicPow I n)

/-- If `I` admits a minimal primary decomposition `t`, every minimal prime over `I` belongs to
`I.associatedPrimes`. -/
theorem minimalPrimes_subset_associatedPrimes_of_isMinimalPrimaryDecomposition {I : Ideal R}
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) :
    I.minimalPrimes ⊆ I.associatedPrimes := by
  rw [← image_radical_eq_associatedPrimes_ideal ht]
  exact IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical ht

/-- Whenever `I` admits a minimal primary decomposition `t`, `I.associatedSymbolicPow n` is
contained in `I.minimalSymbolicPow n`. -/
theorem associatedSymbolicPow_le_minimalSymbolicPow_of_isMinimalPrimaryDecomposition
    {I : Ideal R} {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) (n : ℕ) :
    I.associatedSymbolicPow n ≤ I.minimalSymbolicPow n := by
  refine le_iInf fun p ↦ ?_
  have hp_ass : p.1 ∈ I.associatedPrimes :=
    minimalPrimes_subset_associatedPrimes_of_isMinimalPrimaryDecomposition ht p.2
  have hle : I.associatedSymbolicPow n ≤ (I ^ n).saturationBy p.1.primeCompl :=
    iInf_le (fun q : I.associatedPrimes ↦ (I ^ n).saturationBy q.1.primeCompl) ⟨p.1, hp_ass⟩
  exact hle.trans (Submodule.saturationBy_mono (pow_right_mono p.2.le n))

/-- If `I` is radical and admits a minimal primary decomposition `t`, then
`I.associatedPrimes = I.minimalPrimes`. -/
theorem associatedPrimes_eq_minimalPrimes_of_isRadical_of_isMinimalPrimaryDecomposition
    {I : Ideal R} {t : Finset (Ideal R)} (hrad : I.IsRadical)
    (ht : I.IsMinimalPrimaryDecomposition t) :
    I.associatedPrimes = I.minimalPrimes := by
  classical
  refine Set.Subset.antisymm ?_
    (minimalPrimes_subset_associatedPrimes_of_isMinimalPrimaryDecomposition ht)
  intro P hP
  obtain ⟨hP_prime, x, hPx⟩ := hP
  have hcol_rad : (I.colon ({x} : Set R)).IsRadical := by
    intro r ⟨k, hk⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hk ⊢
    refine hrad ⟨k + 1, ?_⟩
    have hpow : (r * x) ^ (k + 1) = (r * x ^ k) * (r ^ k * x) := by ring
    exact hpow ▸ I.mul_mem_left (r * x ^ k) hk
  have hP_col : P = I.colon ({x} : Set R) := hPx.trans hcol_rad.radical
  have hmin_fin : I.minimalPrimes.Finite :=
    (t.finite_toSet.image Ideal.radical).subset
      (image_radical_eq_associatedPrimes_ideal ht ▸
        minimalPrimes_subset_associatedPrimes_of_isMinimalPrimaryDecomposition ht)
  let mf : Finset (Ideal R) := hmin_fin.toFinset
  have hmf_eq : mf.inf id = I := by
    rw [Finset.inf_id_eq_sInf, hmin_fin.coe_toFinset, sInf_minimalPrimes, hrad.radical]
  have hP_inf : P = mf.inf (fun q : Ideal R ↦ q.colon ({x} : Set R)) := by
    rw [hP_col, ← hmf_eq, Submodule.colon_finsetInf]
    rfl
  let gf : Finset (Ideal R) := mf.filter (fun q ↦ x ∉ q)
  have hP_gf : P = gf.inf id := by
    rw [hP_inf]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf fun q hqg ↦ ?_
      exact Finset.inf_le (Finset.mem_filter.mp hqg).1 |>.trans
        (fun y hy ↦ (Finset.mem_filter.mp hqg).1 |> fun hqm ↦ by
          have hqp : q.IsPrime := (hmin_fin.mem_toFinset.mp hqm).isPrime
          have hxy : y * x ∈ q := Submodule.mem_colon_singleton.mp hy
          exact (hqp.mem_or_mem hxy).resolve_right (Finset.mem_filter.mp hqg).2)
    · refine Finset.le_inf fun q hqm ↦ ?_
      by_cases hxq : x ∈ q
      · have htop : q.colon ({x} : Set R) = ⊤ := by
          ext y
          simp only [Submodule.mem_colon_singleton, Submodule.mem_top, iff_true, smul_eq_mul]
          exact q.mul_mem_left y hxq
        rw [htop]
        exact le_top
      · refine (Finset.inf_le (Finset.mem_filter.mpr ⟨hqm, hxq⟩)).trans ?_
        exact fun y hy ↦ Submodule.mem_colon_singleton.mpr (q.mul_mem_right x hy)
  have hgf_ne : gf.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty] at hP_gf
    exact hP_prime.ne_top hP_gf
  have hprod_le : ∏ q ∈ gf, q ≤ P := by
    rw [hP_gf, Finset.inf_eq_iInf]
    exact le_iInf fun (q : Ideal R) ↦ le_iInf fun hq ↦
      Ideal.prod_le_inf.trans (Finset.inf_le hq)
  obtain ⟨q, hqg, hqp⟩ := hP_prime.prod_le.mp hprod_le
  have hq_min : q ∈ I.minimalPrimes :=
    hmin_fin.mem_toFinset.mp (Finset.mem_filter.mp hqg).1
  have hPq : P ≤ q := hP_gf.symm ▸ (Finset.inf_le hqg)
  exact (le_antisymm hPq hqp).symm ▸ hq_min

/-- If `I` is radical and admits a minimal primary decomposition `t`, then
`I.associatedSymbolicPow n = I.minimalSymbolicPow n` for all `n : ℕ`. -/
theorem associatedSymbolicPow_eq_minimalSymbolicPow_of_isRadical_of_isMinimalPrimaryDecomposition
    {I : Ideal R} {t : Finset (Ideal R)} (hrad : I.IsRadical)
    (ht : I.IsMinimalPrimaryDecomposition t) (n : ℕ) :
    I.associatedSymbolicPow n = I.minimalSymbolicPow n := by
  classical
  refine le_antisymm
    (associatedSymbolicPow_le_minimalSymbolicPow_of_isMinimalPrimaryDecomposition ht n) ?_
  have hass_eq : I.associatedPrimes = I.minimalPrimes :=
    associatedPrimes_eq_minimalPrimes_of_isRadical_of_isMinimalPrimaryDecomposition hrad ht
  refine le_iInf fun p ↦ ?_
  have hp_min : p.1 ∈ I.minimalPrimes := hass_eq ▸ p.2
  have hmin_fin : I.minimalPrimes.Finite :=
    (t.finite_toSet.image Ideal.radical).subset
      (hass_eq ▸ image_radical_eq_associatedPrimes_ideal ht ▸ Set.Subset.rfl)
  let others : Finset (Ideal R) := hmin_fin.toFinset.erase p.1
  have hwitness (q : others) : ∃ u ∈ p.1.primeCompl, u ∈ q.1 := by
    obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp q.2
    have hq_min : q.1 ∈ I.minimalPrimes := hmin_fin.mem_toFinset.mp hq_mem
    have hnotle : ¬ q.1 ≤ p.1 := fun hle ↦
      hq_ne (le_antisymm hle (hp_min.2 ⟨hq_min.isPrime, hq_min.le⟩ hle))
    obtain ⟨u, huq, hup⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    exact ⟨u, hup, huq⟩
  choose u hu_pc hu_q using hwitness
  let w : R := ∏ q ∈ others.attach, u q
  have hw_pc : w ∈ p.1.primeCompl := p.1.primeCompl.prod_mem fun q _ ↦ hu_pc q
  have hw_mul_le : span {w} * p.1 ≤ I := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    rw [← hrad.radical, ← sInf_minimalPrimes, mem_sInf]
    intro J hJ
    by_cases hJp : J = p.1
    · rw [hJp]
      exact p.1.mul_mem_left w hx
    · have hJ_others : J ∈ others := Finset.mem_erase.mpr ⟨hJp, hmin_fin.mem_toFinset.mpr hJ⟩
      let q : others := ⟨J, hJ_others⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem u (Finset.mem_attach _ q)
      have heq : w * x = (c * x) * u q := by
        change (∏ i ∈ others.attach, u i) * x = (c * x) * u q
        rw [hc]
        ring
      exact heq ▸ J.mul_mem_left (c * x) (hu_q q)
  have hw_pow_le : span {w ^ n} * p.1 ^ n ≤ I ^ n := by
    calc
      span {w ^ n} * p.1 ^ n = span {w} ^ n * p.1 ^ n := by rw [span_singleton_pow]
      _ = (span {w} * p.1) ^ n := (mul_pow _ _ n).symm
      _ ≤ I ^ n := pow_right_mono hw_mul_le n
  refine (iInf_le (fun q : I.minimalPrimes ↦ q.1.symbolicPow n) ⟨p.1, hp_min⟩).trans ?_
  intro r hr
  obtain ⟨s, hs, hsr⟩ := mem_symbolicPow_iff.mp hr
  refine Submodule.mem_saturationBy_iff.mpr
    ⟨s * w ^ n, p.1.primeCompl.mul_mem hs (p.1.primeCompl.pow_mem hw_pc n), ?_⟩
  have heq : (s * w ^ n) • r = w ^ n * (s * r) := by
    rw [smul_eq_mul]
    ring
  rw [heq]
  exact hw_pow_le (mul_mem_mul (subset_span rfl) hsr)

end PrimaryComparison

section NoetherianComparison

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- Over any Noetherian commutative ring `R`, `I.associatedSymbolicPow 1 = I` for every ideal
`I`. -/
theorem associatedSymbolicPow_one (I : Ideal R) :
    I.associatedSymbolicPow 1 = I := by
  obtain ⟨t, ht⟩ := exists_isMinimalPrimaryDecomposition I
  exact associatedSymbolicPow_one_of_isMinimalPrimaryDecomposition ht

/-- Over a Noetherian commutative ring, `I.associatedSymbolicPow n ≤ I.minimalSymbolicPow n` for
all ideals `I` and `n : ℕ`. -/
theorem associatedSymbolicPow_le_minimalSymbolicPow (I : Ideal R) (n : ℕ) :
    I.associatedSymbolicPow n ≤ I.minimalSymbolicPow n := by
  obtain ⟨t, ht⟩ := exists_isMinimalPrimaryDecomposition I
  exact associatedSymbolicPow_le_minimalSymbolicPow_of_isMinimalPrimaryDecomposition ht n

/-- Over a Noetherian commutative ring, any radical ideal `I` satisfies
`I.associatedSymbolicPow n = I.minimalSymbolicPow n` for all `n : ℕ`. -/
theorem associatedSymbolicPow_eq_minimalSymbolicPow_of_isRadical {I : Ideal R}
    (hrad : I.IsRadical) (n : ℕ) :
    I.associatedSymbolicPow n = I.minimalSymbolicPow n := by
  obtain ⟨t, ht⟩ := exists_isMinimalPrimaryDecomposition I
  exact associatedSymbolicPow_eq_minimalSymbolicPow_of_isRadical_of_isMinimalPrimaryDecomposition
    hrad ht n

end NoetherianComparison

/-! ### Maximal associated primes and primary-component grouping -/

section MaximalAndGrouping

variable {R : Type*} [CommSemiring R]

/-- The set `{p : Ideal R | Maximal (· ∈ I.associatedPrimes) p}` of inclusion-maximal associated
primes of `I`. -/
def maximalAssociatedPrimes (I : Ideal R) : Set (Ideal R) :=
  {p : Ideal R | Maximal (· ∈ I.associatedPrimes) p}

/-- Definitional expansion of `Ideal.maximalAssociatedPrimes`. -/
theorem maximalAssociatedPrimes_def (I : Ideal R) :
    I.maximalAssociatedPrimes = {p : Ideal R | Maximal (· ∈ I.associatedPrimes) p} :=
  rfl

/-- Membership characterization of `Ideal.maximalAssociatedPrimes I`. -/
@[simp, grind =]
theorem mem_maximalAssociatedPrimes_iff {I P : Ideal R} :
    P ∈ I.maximalAssociatedPrimes ↔ Maximal (· ∈ I.associatedPrimes) P :=
  Iff.rfl

/-- Every maximal associated prime of `I` belongs to `I.associatedPrimes`. -/
theorem maximalAssociatedPrimes_subset_associatedPrimes (I : Ideal R) :
    I.maximalAssociatedPrimes ⊆ I.associatedPrimes :=
  fun _ hP ↦ hP.1

/-- Every `p : I.maximalAssociatedPrimes` is a prime ideal. -/
instance instIsPrimeCoeMaximalAssociatedPrimes {I : Ideal R}
    (p : I.maximalAssociatedPrimes) : p.1.IsPrime :=
  p.2.1.toIsPrime

/-- The set of maximal associated primes of `⊤` is empty. -/
@[simp, grind =]
theorem maximalAssociatedPrimes_top :
    (⊤ : Ideal R).maximalAssociatedPrimes = ∅ := by
  ext P
  simp only [mem_maximalAssociatedPrimes_iff, Set.mem_empty_iff_false, iff_false]
  intro hP
  obtain ⟨hP_prime, x, hx⟩ := hP.1
  have htop_col : (⊤ : Ideal R).colon ({x} : Set R) = ⊤ := by
    ext y
    simp only [Submodule.mem_colon_singleton, Submodule.mem_top]
  rw [htop_col, radical_top] at hx
  exact hP_prime.ne_top hx

/-- If `P₁ ≤ P₂` are prime ideals, saturating any ideal `J` by `P₂.primeCompl` yields a smaller
ideal than saturating by `P₁.primeCompl`. -/
theorem saturationBy_primeCompl_anti {J P₁ P₂ : Ideal R} [P₁.IsPrime] [P₂.IsPrime]
    (hle : P₁ ≤ P₂) :
    J.saturationBy P₂.primeCompl ≤ J.saturationBy P₁.primeCompl := by
  intro r hr
  obtain ⟨s, hs, hsr⟩ := Submodule.mem_saturationBy_iff.mp hr
  exact Submodule.mem_saturationBy_iff.mpr ⟨s, fun h ↦ hs (hle h), hsr⟩

/-- When every associated prime of `I` is contained in a maximal associated prime (e.g. when
`I.associatedPrimes` is finite), `I.associatedSymbolicPow n` equals the intersection over
`I.maximalAssociatedPrimes`. -/
theorem associatedSymbolicPow_eq_iInf_maximal_of_forall_le (I : Ideal R) (n : ℕ)
    (hmax : ∀ p ∈ I.associatedPrimes, ∃ m ∈ I.maximalAssociatedPrimes, p ≤ m) :
    I.associatedSymbolicPow n =
      ⨅ m : I.maximalAssociatedPrimes, (I ^ n).saturationBy m.1.primeCompl := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun m ↦ ?_
    exact iInf_le (fun p : I.associatedPrimes ↦ (I ^ n).saturationBy p.1.primeCompl) ⟨m.1, m.2.1⟩
  · refine le_iInf fun p ↦ ?_
    obtain ⟨m, hm, hpm⟩ := hmax p.1 p.2
    have hm_prime : m.IsPrime := hm.1.toIsPrime
    have h1 :
        ⨅ r : I.maximalAssociatedPrimes, (I ^ n).saturationBy r.1.primeCompl ≤
          (I ^ n).saturationBy m.primeCompl :=
      iInf_le (fun r : I.maximalAssociatedPrimes ↦ (I ^ n).saturationBy r.1.primeCompl) ⟨m, hm⟩
    exact h1.trans (saturationBy_primeCompl_anti hpm)

/-- When `I` admits a minimal primary decomposition `t`, `I.associatedSymbolicPow n` equals the
intersection over `I.maximalAssociatedPrimes`. -/
theorem associatedSymbolicPow_eq_iInf_maximal_of_isMinimalPrimaryDecomposition {I : Ideal R}
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) (n : ℕ) :
    I.associatedSymbolicPow n =
      ⨅ m : I.maximalAssociatedPrimes, (I ^ n).saturationBy m.1.primeCompl := by
  refine associatedSymbolicPow_eq_iInf_maximal_of_forall_le I n fun p hp ↦ ?_
  have hass_fin : I.associatedPrimes.Finite :=
    image_radical_eq_associatedPrimes_ideal ht ▸ (t.finite_toSet.image Ideal.radical)
  obtain ⟨m, hpm, hm⟩ := hass_fin.exists_le_maximal hp
  exact ⟨m, hm, hpm⟩

/-- **Primary-component grouping saturation identity.** For any minimal primary decomposition `t` of
`I`, prime ideal `p`, and `n : ℕ`, `(I ^ n).saturationBy p.primeCompl` equals
`((⨅ Q ∈ {Q ∈ (t : Set (Ideal R)) | Q.radical ≤ p}, Q) ^ n).saturationBy p.primeCompl`. -/
theorem saturationBy_pow_eq_iInf_filter_of_isMinimalPrimaryDecomposition {I p : Ideal R}
    [p.IsPrime] {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) (n : ℕ) :
    (I ^ n).saturationBy p.primeCompl =
      ((⨅ Q ∈ {Q ∈ (t : Set (Ideal R)) | Q.radical ≤ p}, Q) ^ n).saturationBy p.primeCompl := by
  classical
  set tP : Finset (Ideal R) := t.filter fun Q ↦ Q.radical ≤ p
  have hJ_eq : (⨅ Q ∈ {Q ∈ (t : Set (Ideal R)) | Q.radical ≤ p}, Q) = tP.inf id := by
    rw [Finset.inf_eq_iInf]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun (Q : Ideal R) ↦ le_iInf fun hQ ↦ ?_
      exact iInf_le_of_le Q (iInf_le _ ⟨(Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp hQ).2⟩)
    · refine le_iInf fun (Q : Ideal R) ↦ le_iInf fun hQ ↦ ?_
      exact iInf_le_of_le Q (iInf_le _ (Finset.mem_filter.mpr hQ))
  rw [hJ_eq]
  have hI_le_J : I ≤ tP.inf id := by
    rw [← ht.inf_eq]
    exact Finset.inf_mono (Finset.filter_subset _ t)
  refine le_antisymm (Submodule.saturationBy_mono (pow_right_mono hI_le_J n)) ?_
  let outside : Finset (Ideal R) := t.filter fun Q ↦ ¬ Q.radical ≤ p
  have hwitness (Q : outside) : ∃ u ∈ p.primeCompl, u ∈ Q.1 := by
    have hnotle : ¬ Q.1.radical ≤ p := (Finset.mem_filter.mp Q.2).2
    obtain ⟨x, hx_rad, hxp⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    obtain ⟨m, hxm⟩ := mem_radical_iff.mp hx_rad
    exact ⟨x ^ m, p.primeCompl.pow_mem hxp m, hxm⟩
  choose u hu_pc hu_Q using hwitness
  let w : R := ∏ Q ∈ outside.attach, u Q
  have hw_pc : w ∈ p.primeCompl := p.primeCompl.prod_mem fun Q _ ↦ hu_pc Q
  have hw_mul_le : span {w} * tP.inf id ≤ I := by
    intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy'
    rw [← ht.inf_eq, Submodule.mem_finsetInf]
    intro (Q : Ideal R) hQt
    rw [id_eq]
    by_cases hQp : Q.radical ≤ p
    · exact Q.mul_mem_left w (Submodule.mem_finsetInf.mp hy Q (Finset.mem_filter.mpr ⟨hQt, hQp⟩))
    · let q : outside := ⟨Q, Finset.mem_filter.mpr ⟨hQt, hQp⟩⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem u (Finset.mem_attach _ q)
      have heq : w * y = (c * y) * u q := by
        change (∏ i ∈ outside.attach, u i) * y = (c * y) * u q
        rw [hc]
        ring
      exact heq ▸ Q.mul_mem_left (c * y) (hu_Q q)
  have hw_pow_le : span {w ^ n} * (tP.inf id) ^ n ≤ I ^ n := by
    calc
      span {w ^ n} * (tP.inf id) ^ n = span {w} ^ n * (tP.inf id) ^ n := by
        rw [span_singleton_pow]
      _ = (span {w} * tP.inf id) ^ n := (mul_pow _ _ n).symm
      _ ≤ I ^ n := pow_right_mono hw_mul_le n
  intro r hr
  obtain ⟨s, hs, hsr⟩ := Submodule.mem_saturationBy_iff.mp hr
  refine Submodule.mem_saturationBy_iff.mpr
    ⟨s * w ^ n, p.primeCompl.mul_mem hs (p.primeCompl.pow_mem hw_pc n), ?_⟩
  rw [smul_eq_mul] at hsr ⊢
  have heq : (s * w ^ n) * r = w ^ n * (s * r) := by ring
  rw [heq]
  exact hw_pow_le (mul_mem_mul (subset_span rfl) hsr)

/-- **Abstract Cooper–Embree–Hà–Hoefel component grouping theorem.** If `I` admits a minimal
primary decomposition `t` and for every maximal associated prime `m ∈ I.maximalAssociatedPrimes`
the `n`-th power `(⨅ Q ∈ {Q ∈ (t : Set (Ideal R)) | Q.radical ≤ m}, Q) ^ n` is saturated with
respect to `m.primeCompl`, then `I.associatedSymbolicPow n` equals the intersection of these
powers. -/
theorem associatedSymbolicPow_eq_iInf_pow_maximal_of_isSaturatedBy {I : Ideal R}
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) (n : ℕ)
    (hsat : ∀ m : I.maximalAssociatedPrimes,
      ((⨅ Q ∈ {Q ∈ (t : Set (Ideal R)) | Q.radical ≤ m.1}, Q) ^ n).IsSaturatedBy
        m.1.primeCompl) :
    I.associatedSymbolicPow n =
      ⨅ m : I.maximalAssociatedPrimes,
        (⨅ Q ∈ {Q ∈ (t : Set (Ideal R)) | Q.radical ≤ m.1}, Q) ^ n := by
  rw [associatedSymbolicPow_eq_iInf_maximal_of_isMinimalPrimaryDecomposition ht n]
  refine iInf_congr fun m ↦ ?_
  rw [saturationBy_pow_eq_iInf_filter_of_isMinimalPrimaryDecomposition ht n]
  exact Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp (hsat m)

end MaximalAndGrouping

/-! ### Domain-authentic separating witnesses -/

section Witnesses

/-- On `ℚ[X, Y]`, `(Ideal.embIdeal).associatedSymbolicPow 1 = Ideal.embIdeal`. -/
theorem associatedSymbolicPow_one_embIdeal :
    embIdeal.associatedSymbolicPow 1 = embIdeal :=
  associatedSymbolicPow_one_of_isMinimalPrimaryDecomposition
    isMinimalPrimaryDecomposition_embIdeal_fst

/-- Strict separation in `ℚ[X, Y]` between associated-prime and minimal-prime symbolic powers:
`embIdeal.associatedSymbolicPow 1 < embIdeal.minimalSymbolicPow 1`. -/
theorem associatedSymbolicPow_one_lt_minimalSymbolicPow_embIdeal :
    embIdeal.associatedSymbolicPow 1 < embIdeal.minimalSymbolicPow 1 := by
  refine lt_of_le_of_ne
    (associatedSymbolicPow_le_minimalSymbolicPow_of_isMinimalPrimaryDecomposition
      isMinimalPrimaryDecomposition_embIdeal_fst 1) fun heq ↦ ?_
  rw [associatedSymbolicPow_one_embIdeal, minimalSymbolicPow_one_eq_radical] at heq
  have hrad : embIdeal.IsRadical := heq.symm.le
  have hass_eq :=
    associatedPrimes_eq_minimalPrimes_of_isRadical_of_isMinimalPrimaryDecomposition
      hrad isMinimalPrimaryDecomposition_embIdeal_fst
  have hemb := isEmbeddedComponent_embIdeal_compEmb₁
  exact hemb.radical_notMem_minimalPrimes (hass_eq ▸ hemb.radical_mem_associatedPrimes)

/-- On the affine quadratic cone `Ideal.QuadCone`, the ruling prime `quadConePrime = (x₀, x₂)`
satisfies strict containment `quadConePrime ^ 2 < quadConePrime.associatedSymbolicPow 2`. -/
theorem quadConePrime_sq_lt_associatedSymbolicPow_two :
    quadConePrime ^ 2 < quadConePrime.associatedSymbolicPow 2 := by
  rw [associatedSymbolicPow_of_isPrime quadConePrime 2]
  exact quadConePrime_sq_lt_symbolicPow_two

end Witnesses

end Ideal

end
