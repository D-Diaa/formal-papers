module

public import PaperLib.NumberTheory.QuadraticForms.ParahoricMoyVolume

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prasad's Parahoric Volume Formula and Gan–Yu Local Unitary Densities

This module formalizes the closed-form rational formulas for Prasad's parahoric volumes and the
Braun–Shimura–Gan–Yu local Hermitian representation densities over combinatorial
`ParahoricLattice` data (rather than measure-theoretic Haar measures or scheme-theoretic Néron
models) at all finite places—including tamely ramified odd primes and Type-I / Type-II wildly
ramified dyadic ($p = 2$) primes—following G. Prasad (1989, *Publ. Math. Inst. Hautes Études
Sci.* 69, 91–114) and W. T. Gan and J.-K. Yu (2000, *Duke Math. J.* 105, 497–524):

1. **Local Dirichlet–Artin $L$-factors of $\mathrm{U}(n)$ and $\mathrm{SU}(n)$**:
   `localArtinLFactor`, `unitaryMotiveLFactor`, and `specialUnitaryMotiveLFactor`, encoding
   inertia drop $L_v(2j - 1, \chi) = 1$ versus unramified persistence $L_v(2j, \chi^2) =
   (1 - q^{-2j})^{-1}$ at all ramified primes, together with the unramified Siegel–Weil–Tamagawa
   identity $L_v(M_{\mathrm{U}(n)})^{-1} = |\mathrm{U}_n(\mathbb{F}_q)| / q^{n^2}$.
2. **Prasad's twisted invariant exponents $s(\mathrm{SU}(n))$ and $s(\mathrm{U}(n))$**:
   closed-form polynomial identities $s(\mathrm{U}(n)) = r(2r - 1)$ ($r = \lfloor (n + 1)/2
   \rfloor$), $s(\mathrm{SU}(2m)) = (m - 1)(2m + 1)$, and $s(\mathrm{SU}(2m + 1)) = m(2m + 3)$,
   parity integrality of $r + (n^2 - 1) + s(\mathrm{SU}(n))$ across quasi-split maximal
   parahorics, and Prasad's volume ratio $q^m + 1$ on $\mathrm{SU}(2m)$ in the tame regime
   ($t = 1$).
3. **Closed-form Gan–Yu local unitary densities including $p = 2$**:
   `UnitaryDensityLattice` with five canonical combinatorial producer families,
   `ganYuLocalDensity`, `tamagawaNormalizedVolumeU`, the Jacobowitz–Gan–Hanke–Yu universal
   odd-rank ramified identity ($\beta_v(L_0) = 2 L_v(M_{\mathrm{U}(2m+1)})^{-1}$ and
   $\tau_v^{\mathrm{loc}}(L_0) = 2$ independent of wild different exponent $t \ge 1$), and the
   even- vs. odd-$t$ dichotomy on the hyperbolic plane $H_2$.
4. **Closed-form rank $1, 2, 3$ evaluations, global genus masses, and dyadic sharpness**:
   reconciliation of $\beta_2$ with stabilized finite-ring matrix counts on $\mathbb{F}_4$,
   $\mathbb{Z}_2[i] / 4$, and $\mathbb{Z}_2[\sqrt{2}] / 8$, exact rational genus masses for
   $D \in \{3, 4, 8, 11\}$ via `rankTwoPrimePowerMass`, and sharpness counterexamples showing
   failure when substituting naive mod-$2$ reduction or omitting the discriminant factor $D = 2^t$.

## Main declarations

- `HermitianLattice.localArtinLFactor`, `HermitianLattice.unitaryMotiveLFactor`,
  `HermitianLattice.specialUnitaryMotiveLFactor`,
  `HermitianLattice.inert_inverse_unitaryMotiveLFactor_eq_card_div`
- `HermitianLattice.prasadExponentSU`, `HermitianLattice.prasadExponentU`,
  `HermitianLattice.prasadExponentU_closed_form`,
  `HermitianLattice.prasadExponentSU_even_closed_form`,
  `HermitianLattice.prasadExponentSU_odd_closed_form`,
  `HermitianLattice.prasadParahoricVolumeSU`,
  `HermitianLattice.prasadParahoricVolumeSU_ratio_even_rank`
- `HermitianLattice.UnitaryDensityLattice`, `HermitianLattice.ganYuLocalDensity`,
  `HermitianLattice.tamagawaNormalizedVolumeU`,
  `HermitianLattice.ganYuLocalDensity_oddRamified_oddRank`,
  `HermitianLattice.ganYuLocalDensity_dyadic_oddRank`,
  `HermitianLattice.ganYuLocalDensity_hyperbolicPlane_of_even_diffExp`,
  `HermitianLattice.ganYuLocalDensity_hyperbolicPlane_of_odd_diffExp`
- `HermitianLattice.rankTwoPrimePowerMass`,
  `HermitianLattice.rankTwoPrimePowerMass_exact_benchmarks`,
  `HermitianLattice.dyadic_naive_density_violates_gaussian_mass`,
  `HermitianLattice.omitting_discriminant_factor_violates_dyadic_mass`
-/

@[expose] public section

namespace HermitianLattice

/-! ### 1. Local Dirichlet–Artin $L$-Factors of Unitary Motives -/

section LocalArtinLFactors

/-- Local Dirichlet–Artin Euler factor $L_v(i, \chi^i) \in \mathbb{Q}$ attached to a local
quadratic extension ring `L` at motive degree $i \in \mathbb{N}$. -/
def localArtinLFactor (L : LocalQuadRing) (i : ℕ) : ℚ :=
  if i = 0 then 1
  else if Odd i then
    if L.ramIdx = 1 then (L.resCard : ℚ) ^ i / ((L.resCard : ℚ) ^ i + 1) else 1
  else (L.resCard : ℚ) ^ i / ((L.resCard : ℚ) ^ i - 1)

/-- Definitional unfolding of `localArtinLFactor`. -/
theorem localArtinLFactor_def (L : LocalQuadRing) (i : ℕ) :
    localArtinLFactor L i =
      if i = 0 then 1
      else if Odd i then
        if L.ramIdx = 1 then (L.resCard : ℚ) ^ i / ((L.resCard : ℚ) ^ i + 1) else 1
      else (L.resCard : ℚ) ^ i / ((L.resCard : ℚ) ^ i - 1) :=
  rfl

/-- At degree $0$, `localArtinLFactor L 0 = 1`. -/
@[scoped simp]
theorem localArtinLFactor_zero (L : LocalQuadRing) :
    localArtinLFactor L 0 = 1 :=
  rfl

/-- At any ramified place ($e = 2$, odd or dyadic), odd-degree Euler factors $L_v(i, \chi)$ drop
to $1$ by nontriviality of $\chi$ on inertia. -/
@[scoped simp]
theorem localArtinLFactor_ramified_odd {L : LocalQuadRing} (hram : L.ramIdx = 2)
    {i : ℕ} (hodd : Odd i) :
    localArtinLFactor L i = 1 := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    omega
  have hne1 : L.ramIdx ≠ 1 := by omega
  simp [localArtinLFactor, hi0, hodd, hne1]

/-- At any even positive degree $i \ge 1$, $\chi^i = \mathbf{1}$ is unramified so
$L_v(i, \chi^i) = q^i / (q^i - 1)$ across both inert and ramified places. -/
theorem localArtinLFactor_even (L : LocalQuadRing) {i : ℕ} (hi : 1 ≤ i) (heven : Even i) :
    localArtinLFactor L i = (L.resCard : ℚ) ^ i / ((L.resCard : ℚ) ^ i - 1) := by
  have hi0 : i ≠ 0 := by omega
  have hnodd : ¬ Odd i := Nat.not_odd_iff_even.mpr heven
  simp [localArtinLFactor, hi0, hnodd]

/-- At an inert place ($e = 1$) and odd degree $i$, $L_v(i, \chi) = q^i / (q^i + 1)$. -/
theorem localArtinLFactor_inert_odd {L : LocalQuadRing} (hinert : L.ramIdx = 1)
    {i : ℕ} (hodd : Odd i) :
    localArtinLFactor L i = (L.resCard : ℚ) ^ i / ((L.resCard : ℚ) ^ i + 1) := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    omega
  simp [localArtinLFactor, hi0, hodd, hinert]

/-- Strict positivity $L_v(i, \chi^i) > 0$ for every local quadratic extension and $i \in
\mathbb{N}$. -/
theorem localArtinLFactor_pos (L : LocalQuadRing) (i : ℕ) :
    0 < localArtinLFactor L i := by
  rw [localArtinLFactor]
  have hq2 : 2 ≤ L.resCard := L.two_le_resCard
  split_ifs with hi0 hodd hinert
  · exact zero_lt_one
  · have hqpos : (0 : ℚ) < (L.resCard : ℚ) ^ i := by positivity
    have hden : (0 : ℚ) < (L.resCard : ℚ) ^ i + 1 := by positivity
    exact div_pos hqpos hden
  · exact zero_lt_one
  · have hi1 : 1 ≤ i := by omega
    have hpow_nat : 2 ≤ L.resCard ^ i := by
      calc
        2 ≤ L.resCard ^ 1 := by simpa using hq2
        _ ≤ L.resCard ^ i := Nat.pow_le_pow_right (by omega) hi1
    have hpow_q : (2 : ℚ) ≤ (L.resCard : ℚ) ^ i := by exact_mod_cast hpow_nat
    exact div_pos (by linarith) (by linarith)

/-- Local motive $L$-factor $L_v(M_{\mathrm{U}(n)}) = \prod_{i=1}^n L_v(i, \chi^i)$ of the
unitary group $\mathrm{U}(n)$. -/
def unitaryMotiveLFactor (L : LocalQuadRing) (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, localArtinLFactor L i

/-- Definitional unfolding of `unitaryMotiveLFactor`. -/
theorem unitaryMotiveLFactor_def (L : LocalQuadRing) (n : ℕ) :
    unitaryMotiveLFactor L n = ∏ i ∈ Finset.Icc 1 n, localArtinLFactor L i :=
  rfl

/-- At rank $0$, `unitaryMotiveLFactor L 0 = 1`. -/
@[scoped simp]
theorem unitaryMotiveLFactor_zero (L : LocalQuadRing) :
    unitaryMotiveLFactor L 0 = 1 := by
  simp [unitaryMotiveLFactor]

/-- Local motive $L$-factor $L_v(M_{\mathrm{SU}(n)}) = \prod_{i=2}^n L_v(i, \chi^i)$ of the
special unitary group $\mathrm{SU}(n)$. -/
def specialUnitaryMotiveLFactor (L : LocalQuadRing) (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 2 n, localArtinLFactor L i

/-- Definitional unfolding of `specialUnitaryMotiveLFactor`. -/
theorem specialUnitaryMotiveLFactor_def (L : LocalQuadRing) (n : ℕ) :
    specialUnitaryMotiveLFactor L n = ∏ i ∈ Finset.Icc 2 n, localArtinLFactor L i :=
  rfl

/-- Inductive step $L_v(M_{\mathrm{U}(n+1)}) = L_v(n + 1, \chi^{n+1}) \cdot
L_v(M_{\mathrm{U}(n)})$. -/
theorem unitaryMotiveLFactor_succ (L : LocalQuadRing) (n : ℕ) :
    unitaryMotiveLFactor L (n + 1) =
      localArtinLFactor L (n + 1) * unitaryMotiveLFactor L n := by
  rw [unitaryMotiveLFactor, unitaryMotiveLFactor]
  have hicc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hicc, Finset.prod_insert hnot]

/-- Strict positivity $L_v(M_{\mathrm{U}(n)}) > 0$. -/
theorem unitaryMotiveLFactor_pos (L : LocalQuadRing) (n : ℕ) :
    0 < unitaryMotiveLFactor L n := by
  rw [unitaryMotiveLFactor]
  apply Finset.prod_pos
  intro i _
  exact localArtinLFactor_pos L i

/-- Strict positivity $L_v(M_{\mathrm{SU}(n)}) > 0$. -/
theorem specialUnitaryMotiveLFactor_pos (L : LocalQuadRing) (n : ℕ) :
    0 < specialUnitaryMotiveLFactor L n := by
  rw [specialUnitaryMotiveLFactor]
  apply Finset.prod_pos
  intro i _
  exact localArtinLFactor_pos L i

/-- Motive factorization $L_v(M_{\mathrm{U}(n)}) = L_v(1, \chi) \cdot L_v(M_{\mathrm{SU}(n)})$
for all $n \ge 1$. -/
theorem unitaryMotiveLFactor_eq_mul_specialUnitary (L : LocalQuadRing) {n : ℕ} (hn : 1 ≤ n) :
    unitaryMotiveLFactor L n = localArtinLFactor L 1 * specialUnitaryMotiveLFactor L n := by
  rw [unitaryMotiveLFactor, specialUnitaryMotiveLFactor]
  have hicc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [hicc, Finset.prod_insert hnot]

/-- Hyperspecial unramified Siegel–Weil–Tamagawa identity: at every inert place ($e = 1$,
including $p = 2$ Artin–Schreier extensions), $L_v(M_{\mathrm{U}(n)})^{-1} =
|\mathrm{U}_n(\mathbb{F}_q)| / q^{n^2}$ for all $n \in \mathbb{N}$. -/
theorem inert_inverse_unitaryMotiveLFactor_eq_card_div {L : LocalQuadRing}
    (hinert : L.ramIdx = 1) (n : ℕ) :
    (unitaryMotiveLFactor L n)⁻¹ =
      (finiteUnitaryCard L.resCard n : ℚ) / (L.resCard : ℚ) ^ (n ^ 2) := by
  have hq2 : 2 ≤ L.resCard := L.two_le_resCard
  have hq_ne : (L.resCard : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : L.resCard ≠ 0)
  induction n with
  | zero =>
    simp [finiteUnitaryCard_zero]
  | succ k ih =>
    rw [unitaryMotiveLFactor_succ, mul_inv, ih, finiteUnitaryCard_succ]
    have hpow_nat : 1 ≤ L.resCard ^ (k + 1) := by
      calc
        1 ≤ L.resCard ^ 1 := by simpa using (by omega : 1 ≤ L.resCard)
        _ ≤ L.resCard ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hfac_inv :
        (localArtinLFactor L (k + 1))⁻¹ =
          ((if Odd (k + 1) then L.resCard ^ (k + 1) + 1
            else L.resCard ^ (k + 1) - 1 : ℕ) : ℚ) / (L.resCard : ℚ) ^ (k + 1) := by
      by_cases hodd : Odd (k + 1)
      · rw [localArtinLFactor_inert_odd hinert hodd, inv_div]
        simp [hodd]
      · have heven : Even (k + 1) := Nat.not_odd_iff_even.mp hodd
        rw [localArtinLFactor_even L (by omega) heven, inv_div]
        simp [hodd, hpow_nat]
    rw [hfac_inv]
    simp only [Nat.cast_mul, Nat.cast_pow]
    have hexp : (k + 1) ^ 2 = k + (k + 1) + k ^ 2 := by ring
    rw [hexp, pow_add, pow_add]
    field_simp [hq_ne]
    ring

end LocalArtinLFactors

/-! ### 2. Prasad's Twisted Exponent $s(G)$ and Parahoric Haar Volumes -/

section PrasadVolume

/-- Prasad's twisted invariant exponent $s(\mathrm{SU}(n)) = \sum_{2 \le d \le n,\, d\text{ odd}}
(2d - 1)$ for outer forms ${}^2 A_{n-1}$. -/
def prasadExponentSU (n : ℕ) : ℕ :=
  ∑ d ∈ (Finset.Icc 2 n).filter Odd, (2 * d - 1)

/-- Definitional unfolding of `prasadExponentSU`. -/
theorem prasadExponentSU_def (n : ℕ) :
    prasadExponentSU n = ∑ d ∈ (Finset.Icc 2 n).filter Odd, (2 * d - 1) :=
  rfl

/-- Prasad's twisted invariant exponent $s(\mathrm{U}(n)) = \sum_{1 \le d \le n,\, d\text{ odd}}
(2d - 1)$ for the full unitary group $\mathrm{U}(n)$. -/
def prasadExponentU (n : ℕ) : ℕ :=
  ∑ d ∈ (Finset.Icc 1 n).filter Odd, (2 * d - 1)

/-- Definitional unfolding of `prasadExponentU`. -/
theorem prasadExponentU_def (n : ℕ) :
    prasadExponentU n = ∑ d ∈ (Finset.Icc 1 n).filter Odd, (2 * d - 1) :=
  rfl

/-- At rank $0$, `prasadExponentU 0 = 0`. -/
@[scoped simp]
theorem prasadExponentU_zero :
    prasadExponentU 0 = 0 :=
  rfl

/-- At rank $0$, `prasadExponentSU 0 = 0`. -/
@[scoped simp]
theorem prasadExponentSU_zero :
    prasadExponentSU 0 = 0 :=
  rfl

/-- At rank $1$, `prasadExponentSU 1 = 0`. -/
@[scoped simp]
theorem prasadExponentSU_one :
    prasadExponentSU 1 = 0 :=
  rfl

/-- At rank $2$, `prasadExponentSU 2 = 0` (reflecting $\mathrm{SU}(1, 1) \cong \mathrm{SL}_2$). -/
@[scoped simp]
theorem prasadExponentSU_two :
    prasadExponentSU 2 = 0 := by
  decide

/-- Relation $s(\mathrm{U}(n)) = s(\mathrm{SU}(n)) + 1$ for every $n \ge 1$. -/
theorem prasadExponentU_eq_add_one {n : ℕ} (hn : 1 ≤ n) :
    prasadExponentU n = prasadExponentSU n + 1 := by
  rw [prasadExponentU, prasadExponentSU]
  have hfilt :
      (Finset.Icc 1 n).filter Odd = insert 1 ((Finset.Icc 2 n).filter Odd) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hd1, hdn⟩, hodd⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      · exact Or.inr ⟨⟨by omega, hdn⟩, hodd⟩
    · rintro (rfl | ⟨⟨hd2, hdn⟩, hodd⟩)
      · exact ⟨⟨le_rfl, hn⟩, ⟨0, rfl⟩⟩
      · exact ⟨⟨by omega, hdn⟩, hodd⟩
  have hnot : (1 : ℕ) ∉ (Finset.Icc 2 n).filter Odd := by simp
  rw [hfilt, Finset.sum_insert hnot]
  omega

private lemma prasadExponentU_succ (n : ℕ) :
    prasadExponentU (n + 1) =
      prasadExponentU n + if Odd (n + 1) then 2 * (n + 1) - 1 else 0 := by
  rw [prasadExponentU, prasadExponentU]
  have hicc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hicc, Finset.filter_insert]
  split_ifs with hodd
  · have hnot : n + 1 ∉ (Finset.Icc 1 n).filter Odd := by simp
    rw [Finset.sum_insert hnot]
    omega
  · omega

/-- Exact closed-form binomial identity $s(\mathrm{U}(n)) = r(2r - 1)$ with $r = \lfloor (n + 1)
/ 2 \rfloor$ for all $n \in \mathbb{N}$. -/
theorem prasadExponentU_closed_form (n : ℕ) :
    prasadExponentU n = ((n + 1) / 2) * (2 * ((n + 1) / 2) - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [prasadExponentU_succ, ih]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hodd : Odd (m + m + 1) := ⟨m, by ring⟩
      have hd1 : (m + m + 1) / 2 = m := by omega
      have hd2 : (m + m + 1 + 1) / 2 = m + 1 := by omega
      simp only [hodd, ↓reduceIte, hd1, hd2]
      cases m with
      | zero => simp
      | succ j =>
        have hs1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        have hs2 : 2 * (j + 1 + 1) - 1 = 2 * j + 3 := by omega
        have hs3 : 2 * (j + 1 + (j + 1) + 1) - 1 = 4 * j + 5 := by omega
        rw [hs1, hs2, hs3]
        ring
    · have hnodd : ¬ Odd (2 * m + 1 + 1) := by
        intro h
        rcases h with ⟨c, hc⟩
        omega
      have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hd2 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
      simp [hnodd, hd1, hd2]

/-- Closed-form polynomial $s(\mathrm{SU}(2m)) = (m - 1)(2m + 1)$ for all $m \ge 1$. -/
theorem prasadExponentSU_even_closed_form {m : ℕ} (hm : 1 ≤ m) :
    prasadExponentSU (2 * m) = (m - 1) * (2 * m + 1) := by
  have h1 : 1 ≤ 2 * m := by omega
  have hu := prasadExponentU_eq_add_one h1
  have hcf := prasadExponentU_closed_form (2 * m)
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv] at hcf
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel]
  have hs : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hs] at hcf
  have hgoal : (k + 1) * (2 * k + 1) = k * (2 * (k + 1) + 1) + 1 := by ring
  omega

/-- Closed-form polynomial $s(\mathrm{SU}(2m + 1)) = m(2m + 3)$ for all $m \in \mathbb{N}$. -/
theorem prasadExponentSU_odd_closed_form (m : ℕ) :
    prasadExponentSU (2 * m + 1) = m * (2 * m + 3) := by
  have h1 : 1 ≤ 2 * m + 1 := by omega
  have hu := prasadExponentU_eq_add_one h1
  have hcf := prasadExponentU_closed_form (2 * m + 1)
  have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hs : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hdiv, hs] at hcf
  have hgoal : (m + 1) * (2 * m + 1) = m * (2 * m + 3) + 1 := by ring
  omega

/-- Parity integrality of Prasad's exponent sum in odd rank $n = 2m + 1$ ($r = m(2m + 1)$). -/
theorem prasadTameDimSum_odd_even (m : ℕ) :
    Even (m * (2 * m + 1) + ((2 * m + 1) ^ 2 - 1) + prasadExponentSU (2 * m + 1)) := by
  rw [prasadExponentSU_odd_closed_form]
  have hsq : (2 * m + 1) ^ 2 - 1 = 4 * m ^ 2 + 4 * m := by
    have h1 : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
    omega
  rw [hsq]
  refine ⟨4 * m ^ 2 + 4 * m, ?_⟩
  ring

/-- Parity integrality of Prasad's exponent sum in even rank $n = 2m$ ($m \ge 1$) for the
symplectic parahoric ($r = m(2m + 1)$). -/
theorem prasadTameDimSum_even_sp_even {m : ℕ} (hm : 1 ≤ m) :
    Even (m * (2 * m + 1) + ((2 * m) ^ 2 - 1) + prasadExponentSU (2 * m)) := by
  rw [prasadExponentSU_even_closed_form hm]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsq : (2 * (k + 1)) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := by
    have h1 : (2 * (k + 1)) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
    omega
  rw [hsq, Nat.add_sub_cancel]
  refine ⟨4 * k ^ 2 + 8 * k + 3, ?_⟩
  ring

/-- Parity integrality of Prasad's exponent sum in even rank $n = 2m$ ($m \ge 1$) for the
special-orthogonal parahoric ($r = m(2m - 1)$). -/
theorem prasadTameDimSum_even_so_even {m : ℕ} (hm : 1 ≤ m) :
    Even (m * (2 * m - 1) + ((2 * m) ^ 2 - 1) + prasadExponentSU (2 * m)) := by
  rw [prasadExponentSU_even_closed_form hm]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsq : (2 * (k + 1)) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := by
    have h1 : (2 * (k + 1)) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
    omega
  have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hsq, hsub, Nat.add_sub_cancel]
  refine ⟨4 * k ^ 2 + 7 * k + 2, ?_⟩
  ring

/-- Closed-form rational formula for Prasad's parahoric volume on $\mathrm{SU}(n)$:
$|\overline{\mathcal{M}}(\mathbb{F}_q)| / q^{(r + (n^2 - 1) + t \cdot s(\mathrm{SU}(n))) / 2}$,
taking explicit reductive dimension `redDim` ($r$) and point count `redCard`.
Uses truncating `ℕ` division `/ 2` and is intended for parameters where
`redDim + (n ^ 2 - 1) + L.diffExp * prasadExponentSU n` is even (in particular, quasi-split
maximal parahorics in the tame regime `L.diffExp ≤ 1`). -/
def prasadParahoricVolumeSU (L : LocalQuadRing) (n redDim redCard : ℕ) : ℚ :=
  (redCard : ℚ) /
    (L.resCard : ℚ) ^ ((redDim + (n ^ 2 - 1) + L.diffExp * prasadExponentSU n) / 2)

/-- Definitional unfolding of `prasadParahoricVolumeSU`. -/
theorem prasadParahoricVolumeSU_def (L : LocalQuadRing) (n redDim redCard : ℕ) :
    prasadParahoricVolumeSU L n redDim redCard =
      (redCard : ℚ) /
        (L.resCard : ℚ) ^ ((redDim + (n ^ 2 - 1) + L.diffExp * prasadExponentSU n) / 2) :=
  rfl

/-- On $\mathrm{SU}(2m)$ ($m \ge 1$) at any tamely ramified place ($t = 1$), Prasad's canonical
Haar volume ratio between the $\mathfrak{P}_E$-modular symplectic parahoric $P_1$
($\overline{\mathcal{M}}_1 = \mathrm{Sp}_{2m}$) and the self-dual special-orthogonal parahoric
$P_0$ ($\overline{\mathcal{M}}_0 = \mathrm{SO}_{2m}^+$, order $\frac{1}{2}|\mathrm{O}_{2m}^+|$)
equals $q^m + 1$. -/
theorem prasadParahoricVolumeSU_ratio_even_rank {L : LocalQuadRing} (ht : L.diffExp = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    prasadParahoricVolumeSU L (2 * m) (m * (2 * m + 1))
        (finiteSymplecticCard L.resCard m) /
      prasadParahoricVolumeSU L (2 * m) (m * (2 * m - 1))
        (finiteEvenOrthogonalPlusCard L.resCard m / 2) =
      (L.resCard : ℚ) ^ m + 1 := by
  rw [prasadParahoricVolumeSU, prasadParahoricVolumeSU, ht, one_mul]
  rw [prasadExponentSU_even_closed_form hm]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hq2 : 2 ≤ L.resCard := L.two_le_resCard
  have hq_ne : (L.resCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : L.resCard ≠ 0)
  have he1 :
      ((k + 1) * (2 * (k + 1) + 1) + ((2 * (k + 1)) ^ 2 - 1) +
        (k + 1 - 1) * (2 * (k + 1) + 1)) / 2 = 4 * k ^ 2 + 8 * k + 3 := by
    have hsq : (2 * (k + 1)) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := by
      have h1 : (2 * (k + 1)) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
      omega
    rw [hsq, Nat.add_sub_cancel]
    have htot :
        (k + 1) * (2 * (k + 1) + 1) + (4 * k ^ 2 + 8 * k + 3) + k * (2 * (k + 1) + 1) =
          2 * (4 * k ^ 2 + 8 * k + 3) := by ring
    rw [htot, Nat.mul_div_right _ (by decide)]
  have he0 :
      ((k + 1) * (2 * (k + 1) - 1) + ((2 * (k + 1)) ^ 2 - 1) +
        (k + 1 - 1) * (2 * (k + 1) + 1)) / 2 = 4 * k ^ 2 + 7 * k + 2 := by
    have hsq : (2 * (k + 1)) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := by
      have h1 : (2 * (k + 1)) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
      omega
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsq, hsub, Nat.add_sub_cancel]
    have htot :
        (k + 1) * (2 * k + 1) + (4 * k ^ 2 + 8 * k + 3) + k * (2 * (k + 1) + 1) =
          2 * (4 * k ^ 2 + 7 * k + 2) := by ring
    rw [htot, Nat.mul_div_right _ (by decide)]
  rw [he1, he0]
  have heven_orth :
      finiteEvenOrthogonalPlusCard L.resCard (k + 1) / 2 =
        L.resCard ^ ((k + 1) * k) * (L.resCard ^ (k + 1) - 1) *
          ∏ i ∈ Finset.Icc 1 k, (L.resCard ^ (2 * i) - 1) := by
    rw [finiteEvenOrthogonalPlusCard_def]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hmul :
        2 * L.resCard ^ ((k + 1) * k) * (L.resCard ^ (k + 1) - 1) *
          ∏ i ∈ Finset.Icc 1 k, (L.resCard ^ (2 * i) - 1) =
        2 * (L.resCard ^ ((k + 1) * k) * (L.resCard ^ (k + 1) - 1) *
          ∏ i ∈ Finset.Icc 1 k, (L.resCard ^ (2 * i) - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rw [heven_orth]
  have hqm1_nat : 1 ≤ L.resCard ^ (k + 1) := by
    calc
      1 ≤ L.resCard ^ 1 := by simpa using (by omega : 1 ≤ L.resCard)
      _ ≤ L.resCard ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2m1_nat : 1 ≤ L.resCard ^ (2 * (k + 1)) := by
    calc
      1 ≤ L.resCard ^ (k + 1) := hqm1_nat
      _ ≤ L.resCard ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 k, (L.resCard ^ (2 * i) - 1) := by
    apply Finset.prod_pos
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hqi : 2 ≤ L.resCard ^ (2 * i) := by
      calc
        2 ≤ L.resCard ^ 1 := by simpa using hq2
        _ ≤ L.resCard ^ (2 * i) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hprod_ne : ((∏ i ∈ Finset.Icc 1 k, (L.resCard ^ (2 * i) - 1) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hprod_pos.ne'
  have hqm_ne : (L.resCard : ℚ) ^ (k + 1) - 1 ≠ 0 := by
    have h2 : 2 ≤ L.resCard ^ (k + 1) := by
      calc
        2 ≤ L.resCard ^ 1 := by simpa using hq2
        _ ≤ L.resCard ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hq_gt : (1 : ℚ) < (L.resCard : ℚ) ^ (k + 1) := by exact_mod_cast (by omega : 1 < _)
    linarith
  have hsp : (finiteSymplecticCard L.resCard (k + 1) : ℚ) =
      (L.resCard : ℚ) ^ (k ^ 2) * (L.resCard : ℚ) ^ (2 * k + 1) *
        (((L.resCard : ℚ) ^ (k + 1) - 1) * ((L.resCard : ℚ) ^ (k + 1) + 1)) *
        ((∏ i ∈ Finset.Icc 1 k, (L.resCard ^ (2 * i) - 1) : ℕ) : ℚ) := by
    rw [finiteSymplecticCard_succ, finiteSymplecticCard_def]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq2m1_nat, Nat.cast_one]
    have hpow2 : (L.resCard : ℚ) ^ (2 * (k + 1)) = ((L.resCard : ℚ) ^ (k + 1)) ^ 2 := by ring
    rw [hpow2]
    ring
  rw [hsp]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hqm1_nat, Nat.cast_one]
  have hk2 : (k + 1) * k = k ^ 2 + k := by ring
  rw [hk2]
  field_simp [hq_ne, hprod_ne, hqm_ne]
  ring

end PrasadVolume

/-! ### 3. Closed-Form Gan–Yu Local Unitary Densities Including $p = 2$ -/

section GanYuLocalDensity

/-- Combinatorial data for the closed-form Gan–Yu local unitary density formula, pairing a
`ParahoricLattice` with its non-negative Jacobian trace/dilatation valuation exponent
`jacobianTraceExp`. -/
structure UnitaryDensityLattice where
  /-- Underlying combinatorial parahoric lattice and special-fiber reductive quotient. -/
  parahoric : ParahoricLattice
  /-- Valuation exponent $w \ge 0$ of the coordinate-to-smooth Jacobian index $q^w$. -/
  jacobianTraceExp : ℕ

/-- Combinatorial data for an inert unimodular Hermitian lattice of rank $n$
($\mathcal{R} = \mathrm{U}_n$, $w = 0$). Intended for inert rings (`L.ramIdx = 1`,
`L.diffExp = 0`); ramification hypotheses are supplied explicitly in downstream theorems. -/
def inertUnimodularDensityLattice (L : LocalQuadRing) (n : ℕ) : UnitaryDensityLattice where
  parahoric := inertHyperspecialLattice L n
  jacobianTraceExp := 0

/-- Combinatorial data for an odd-ramified unimodular Hermitian lattice of odd rank $2m + 1$
($\mathcal{R} = \mathrm{O}_{2m+1}$, $w = 0$). Intended for tamely ramified odd rings
(`L.ramIdx = 2`, `L.diffExp = 1`); ramification hypotheses are supplied in downstream theorems. -/
def oddRamifiedOddRankDensityLattice (L : LocalQuadRing) (m : ℕ) : UnitaryDensityLattice where
  parahoric := ramifiedOddSelfDualLattice L m
  jacobianTraceExp := 0

/-- Combinatorial data for a wildly ramified dyadic unimodular Hermitian lattice of odd rank
$2m + 1$ ($\mathcal{R} = \mathbb{Z}/2\mathbb{Z} \times \mathrm{Sp}_{2m}$, $w = 0$). Intended for
wildly ramified dyadic rings (`L.ramIdx = 2`, `2 ≤ L.diffExp`). -/
def dyadicOddRankDensityLattice (L : LocalQuadRing) (m : ℕ) : UnitaryDensityLattice where
  parahoric := dyadicOddRankSmoothLattice L m
  jacobianTraceExp := 0

/-- Combinatorial data for a ramified unimodular hyperbolic plane $H_2$ ($n = 2$), exhibiting
Gan–Yu's parity dichotomy: reductive fiber $\mathrm{Sp}_2$ when $t$ is even versus
$\mathrm{O}_2^+$ when $t$ is odd, with Jacobian trace exponent $w = 2 \lfloor t / 2 \rfloor$.
Intended for ramified rings (`L.ramIdx = 2`, `1 ≤ L.diffExp`). -/
def ramifiedHyperbolicPlaneDensityLattice (L : LocalQuadRing) : UnitaryDensityLattice where
  parahoric :=
    if Even L.diffExp then ramifiedModularSymplecticLattice L 1
    else ramifiedSplitSelfDualLattice L 1
  jacobianTraceExp := 2 * L.traceValExp

/-- Combinatorial data for an odd-ramified anisotropic unimodular Hermitian plane $I_2$
(reductive fiber $\mathrm{O}_2^-$, $w = 0$). Intended for tamely ramified odd rings with
`L.ramIdx = 2`, `L.diffExp = 1`, and $q \equiv 3 \pmod 4$. -/
def oddRamifiedAnisotropicPlaneDensityLattice (L : LocalQuadRing) : UnitaryDensityLattice where
  parahoric :=
    { baseRing := L
      rank := 2
      specialFiber := .evenOrthogonalMinus 1
      reductiveDim_le_ambientDim := by decide }
  jacobianTraceExp := 0

/-- Default `Inhabited` instance on `UnitaryDensityLattice`. -/
instance instInhabitedUnitaryDensityLattice : Inhabited UnitaryDensityLattice :=
  ⟨inertUnimodularDensityLattice inertDyadicQuadRing 1⟩

/-- Closed-form rational Gan–Yu local Hermitian representation density
$\beta_v(D) = q^w \cdot |\overline{\underline{L}}(\mathbb{F}_q)| / q^{n^2} \in \mathbb{Q}$. -/
def ganYuLocalDensity (D : UnitaryDensityLattice) : ℚ :=
  (D.parahoric.baseRing.resCard : ℚ) ^ D.jacobianTraceExp *
    ((D.parahoric.specialFiberCard : ℚ) /
      (D.parahoric.baseRing.resCard : ℚ) ^ (D.parahoric.rank ^ 2))

/-- Definitional unfolding of `ganYuLocalDensity`. -/
theorem ganYuLocalDensity_def (D : UnitaryDensityLattice) :
    ganYuLocalDensity D =
      (D.parahoric.baseRing.resCard : ℚ) ^ D.jacobianTraceExp *
        ((D.parahoric.specialFiberCard : ℚ) /
          (D.parahoric.baseRing.resCard : ℚ) ^ (D.parahoric.rank ^ 2)) :=
  rfl

/-- Local Tamagawa convergence product $\tau_v^{\mathrm{loc}}(D) = L_v(M_{\mathrm{U}(n)}) \cdot
\beta_v(D) \in \mathbb{Q}$. -/
def tamagawaNormalizedVolumeU (D : UnitaryDensityLattice) : ℚ :=
  unitaryMotiveLFactor D.parahoric.baseRing D.parahoric.rank * ganYuLocalDensity D

/-- Definitional unfolding of `tamagawaNormalizedVolumeU`. -/
theorem tamagawaNormalizedVolumeU_def (D : UnitaryDensityLattice) :
    tamagawaNormalizedVolumeU D =
      unitaryMotiveLFactor D.parahoric.baseRing D.parahoric.rank * ganYuLocalDensity D :=
  rfl

/-- Reductive-quotient simplification $\beta_v(D) = q^w \cdot |\overline{\mathcal{G}}^{\mathrm{red}}
(\mathbb{F}_q)| / q^{\dim \overline{\mathcal{G}}^{\mathrm{red}}}$. -/
theorem ganYuLocalDensity_eq_reductive_form (D : UnitaryDensityLattice) :
    ganYuLocalDensity D =
      (D.parahoric.baseRing.resCard : ℚ) ^ D.jacobianTraceExp *
        ((D.parahoric.reductiveCard : ℚ) /
          (D.parahoric.baseRing.resCard : ℚ) ^ D.parahoric.reductiveDim) := by
  rw [ganYuLocalDensity, D.parahoric.specialFiberCard_div_pow_eq]

/-- Strict positivity $\beta_v(D) > 0$ whenever
$|\overline{\mathcal{G}}^{\mathrm{red}}(\mathbb{F}_q)| > 0$. -/
theorem ganYuLocalDensity_pos {D : UnitaryDensityLattice}
    (hcard : 0 < D.parahoric.reductiveCard) :
    0 < ganYuLocalDensity D := by
  rw [ganYuLocalDensity_eq_reductive_form]
  have hq : 2 ≤ D.parahoric.baseRing.resCard := D.parahoric.baseRing.two_le_resCard
  have hqpos : (0 : ℚ) < (D.parahoric.baseRing.resCard : ℚ) := by
    exact_mod_cast (by omega : 0 < D.parahoric.baseRing.resCard)
  have hcpos : (0 : ℚ) < (D.parahoric.reductiveCard : ℚ) := by exact_mod_cast hcard
  positivity

/-- At every inert place ($e = 1$, odd or dyadic), $\beta_v(L_0) = L_v(M_{\mathrm{U}(n)})^{-1}$. -/
theorem ganYuLocalDensity_inert_eq_inv_lfactor {L : LocalQuadRing} (hinert : L.ramIdx = 1)
    (n : ℕ) :
    ganYuLocalDensity (inertUnimodularDensityLattice L n) = (unitaryMotiveLFactor L n)⁻¹ := by
  rw [ganYuLocalDensity_eq_reductive_form, inert_inverse_unitaryMotiveLFactor_eq_card_div hinert]
  change (L.resCard : ℚ) ^ 0 * ((finiteUnitaryCard L.resCard n : ℚ) / (L.resCard : ℚ) ^ (n ^ 2)) =
    (finiteUnitaryCard L.resCard n : ℚ) / (L.resCard : ℚ) ^ (n ^ 2)
  rw [pow_zero, one_mul]

/-- At every inert place ($e = 1$), the Tamagawa-normalized local product equals $1$. -/
theorem tamagawaNormalizedVolumeU_inert_eq_one {L : LocalQuadRing} (hinert : L.ramIdx = 1)
    (n : ℕ) :
    tamagawaNormalizedVolumeU (inertUnimodularDensityLattice L n) = 1 := by
  rw [tamagawaNormalizedVolumeU]
  have hrk : (inertUnimodularDensityLattice L n).parahoric.rank = n := rfl
  have hbase : (inertUnimodularDensityLattice L n).parahoric.baseRing = L := rfl
  rw [hrk, hbase, ganYuLocalDensity_inert_eq_inv_lfactor hinert]
  exact mul_inv_cancel₀ (unitaryMotiveLFactor_pos L n).ne'

private lemma ramified_inv_unitaryMotiveLFactor_odd_rank {L : LocalQuadRing}
    (hram : L.ramIdx = 2) (m : ℕ) :
    (unitaryMotiveLFactor L (2 * m + 1))⁻¹ =
      (finiteSymplecticCard L.resCard m : ℚ) / (L.resCard : ℚ) ^ (m * (2 * m + 1)) := by
  have hq2 : 2 ≤ L.resCard := L.two_le_resCard
  have hq_ne : (L.resCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : L.resCard ≠ 0)
  induction m with
  | zero =>
    rw [show 2 * 0 + 1 = 0 + 1 from rfl, unitaryMotiveLFactor_succ, unitaryMotiveLFactor_zero,
      localArtinLFactor_ramified_odd hram (⟨0, rfl⟩ : Odd (0 + 1)), finiteSymplecticCard_zero]
    norm_num
  | succ k ih =>
    have hstep1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
    have hstep2 : 2 * k + 2 = (2 * k + 1) + 1 := by ring
    rw [hstep1, unitaryMotiveLFactor_succ, hstep2, unitaryMotiveLFactor_succ]
    have hodd : Odd ((2 * k + 1) + 1 + 1) := ⟨k + 1, by ring⟩
    have heven : Even ((2 * k + 1) + 1) := ⟨k + 1, by ring⟩
    rw [localArtinLFactor_ramified_odd hram hodd, one_mul, mul_inv, ih]
    rw [localArtinLFactor_even L (by omega) heven, inv_div]
    rw [finiteSymplecticCard_succ]
    have hpow_nat : 1 ≤ L.resCard ^ (2 * (k + 1)) := by
      calc
        1 ≤ L.resCard ^ 1 := by simpa using (by omega : 1 ≤ L.resCard)
        _ ≤ L.resCard ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have heq2 : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
    rw [heq2]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hpow_nat, Nat.cast_one]
    have hdim : (k + 1) * (2 * (k + 1) + 1) = (2 * k + 1) + 2 * (k + 1) + k * (2 * k + 1) := by
      ring
    rw [hdim, pow_add, pow_add]
    field_simp [hq_ne]
    ring

/-- Jacobowitz–Gan–Hanke–Yu odd-ramified odd-rank identity: $\beta_v(L_0) =
2 L_v(M_{\mathrm{U}(2m+1)})^{-1}$. -/
theorem ganYuLocalDensity_oddRamified_oddRank {L : LocalQuadRing} (hram : L.ramIdx = 2)
    (m : ℕ) :
    ganYuLocalDensity (oddRamifiedOddRankDensityLattice L m) =
      2 * (unitaryMotiveLFactor L (2 * m + 1))⁻¹ := by
  rw [ganYuLocalDensity_eq_reductive_form, ramified_inv_unitaryMotiveLFactor_odd_rank hram]
  change (L.resCard : ℚ) ^ 0 *
      ((finiteOddOrthogonalCard L.resCard m : ℚ) / (L.resCard : ℚ) ^ (m * (2 * m + 1))) = _
  rw [pow_zero, one_mul, finiteOddOrthogonalCard_def, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]

/-- Jacobowitz–Gan–Hanke–Yu dyadic odd-rank identity: $\beta_v(L_0) =
2 L_v(M_{\mathrm{U}(2m+1)})^{-1}$ for any ramified ring (`L.ramIdx = 2`), modeling the wildly
ramified dyadic regime ($t \ge 2$). -/
theorem ganYuLocalDensity_dyadic_oddRank {L : LocalQuadRing} (hram : L.ramIdx = 2)
    (m : ℕ) :
    ganYuLocalDensity (dyadicOddRankDensityLattice L m) =
      2 * (unitaryMotiveLFactor L (2 * m + 1))⁻¹ := by
  rw [ganYuLocalDensity_eq_reductive_form, ramified_inv_unitaryMotiveLFactor_odd_rank hram]
  change (L.resCard : ℚ) ^ 0 *
      (((2 * finiteSymplecticCard L.resCard m : ℕ) : ℚ) /
        (L.resCard : ℚ) ^ (m * (2 * m + 1))) = _
  rw [pow_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]

/-- Universal odd-rank ramified Tamagawa convergence value $\tau_v^{\mathrm{loc}}(L_0) = 2$
(tame odd case). -/
theorem tamagawaNormalizedVolumeU_oddRamified_oddRank_eq_two {L : LocalQuadRing}
    (hram : L.ramIdx = 2) (m : ℕ) :
    tamagawaNormalizedVolumeU (oddRamifiedOddRankDensityLattice L m) = 2 := by
  rw [tamagawaNormalizedVolumeU]
  have hrk : (oddRamifiedOddRankDensityLattice L m).parahoric.rank = 2 * m + 1 := rfl
  have hbase : (oddRamifiedOddRankDensityLattice L m).parahoric.baseRing = L := rfl
  rw [hrk, hbase, ganYuLocalDensity_oddRamified_oddRank hram]
  have hpos := (unitaryMotiveLFactor_pos L (2 * m + 1)).ne'
  field_simp [hpos]

/-- Universal odd-rank ramified Tamagawa convergence value $\tau_v^{\mathrm{loc}}(L_0) = 2$
(dyadic wild case, independent of the wild different exponent $t \ge 2$). -/
theorem tamagawaNormalizedVolumeU_dyadic_oddRank_eq_two {L : LocalQuadRing}
    (hram : L.ramIdx = 2) (m : ℕ) :
    tamagawaNormalizedVolumeU (dyadicOddRankDensityLattice L m) = 2 := by
  rw [tamagawaNormalizedVolumeU]
  have hrk : (dyadicOddRankDensityLattice L m).parahoric.rank = 2 * m + 1 := rfl
  have hbase : (dyadicOddRankDensityLattice L m).parahoric.baseRing = L := rfl
  rw [hrk, hbase, ganYuLocalDensity_dyadic_oddRank hram]
  have hpos := (unitaryMotiveLFactor_pos L (2 * m + 1)).ne'
  field_simp [hpos]

/-- Gan–Yu Type-II even-different formula on the hyperbolic plane $H_2$: whenever `L.diffExp`
is even (modeling the Type-II ramified regime $t \ge 2$), $\beta_v(H_2) = q^t (1 - q^{-2})$. -/
theorem ganYuLocalDensity_hyperbolicPlane_of_even_diffExp {L : LocalQuadRing}
    (heven : Even L.diffExp) :
    ganYuLocalDensity (ramifiedHyperbolicPlaneDensityLattice L) =
      (L.resCard : ℚ) ^ L.diffExp * (1 - 1 / (L.resCard : ℚ) ^ 2) := by
  rw [ganYuLocalDensity_eq_reductive_form]
  have hpar : (ramifiedHyperbolicPlaneDensityLattice L).parahoric =
      ramifiedModularSymplecticLattice L 1 := by
    change (if Even L.diffExp then ramifiedModularSymplecticLattice L 1
      else ramifiedSplitSelfDualLattice L 1) = _
    simp [heven]
  have hj : (ramifiedHyperbolicPlaneDensityLattice L).jacobianTraceExp = L.diffExp := by
    change 2 * L.traceValExp = L.diffExp
    rw [LocalQuadRing.traceValExp_def]
    rcases heven with ⟨k, hk⟩
    omega
  rw [hj, hpar]
  change (L.resCard : ℚ) ^ L.diffExp *
      ((finiteSymplecticCard L.resCard 1 : ℚ) / (L.resCard : ℚ) ^ (1 * (2 * 1 + 1))) = _
  rw [finiteSymplecticCard_one]
  have hq2 : 2 ≤ L.resCard := L.two_le_resCard
  have hq_ne : (L.resCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : L.resCard ≠ 0)
  have hpow_nat : 1 ≤ L.resCard ^ 2 := by nlinarith
  push_cast [hpow_nat]
  field_simp [hq_ne]

/-- Gan–Yu odd-different formula on the hyperbolic plane $H_2$: when $t$ is odd (both tame
$t = 1$ and Type-I wild dyadic $t = 2 e_0 + 1$), $\beta_v(H_2) = 2 q^{t - 1} (1 - q^{-1})$. -/
theorem ganYuLocalDensity_hyperbolicPlane_of_odd_diffExp {L : LocalQuadRing}
    (hodd : Odd L.diffExp) :
    ganYuLocalDensity (ramifiedHyperbolicPlaneDensityLattice L) =
      2 * (L.resCard : ℚ) ^ (L.diffExp - 1) * (1 - 1 / (L.resCard : ℚ)) := by
  rw [ganYuLocalDensity_eq_reductive_form]
  have hneven : ¬ Even L.diffExp := Nat.not_even_iff_odd.mpr hodd
  have hpar : (ramifiedHyperbolicPlaneDensityLattice L).parahoric =
      ramifiedSplitSelfDualLattice L 1 := by
    change (if Even L.diffExp then ramifiedModularSymplecticLattice L 1
      else ramifiedSplitSelfDualLattice L 1) = _
    simp [hneven]
  have hj : (ramifiedHyperbolicPlaneDensityLattice L).jacobianTraceExp = L.diffExp - 1 := by
    change 2 * L.traceValExp = L.diffExp - 1
    rw [LocalQuadRing.traceValExp_def]
    rcases hodd with ⟨k, hk⟩
    omega
  rw [hj, hpar]
  change (L.resCard : ℚ) ^ (L.diffExp - 1) *
      ((finiteEvenOrthogonalPlusCard L.resCard 1 : ℚ) /
        (L.resCard : ℚ) ^ (1 * (2 * 1 - 1))) = _
  rw [finiteEvenOrthogonalPlusCard_def]
  simp only [one_ne_zero, ↓reduceIte, mul_zero, pow_zero, mul_one, tsub_self,
    Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty, pow_one]
  have hq2 : 2 ≤ L.resCard := L.two_le_resCard
  have hq_ne : (L.resCard : ℚ) ≠ 0 := by exact_mod_cast (by omega : L.resCard ≠ 0)
  have hq1 : 1 ≤ L.resCard := by omega
  push_cast [hq1]
  field_simp [hq_ne]

end GanYuLocalDensity

/-! ### 4. Rank $1, 2, 3$ Evaluations, Global Genus Mass Verification, and Sharpness -/

section BenchmarksAndMass

/-- Reconciliation in rank $1$ over inert dyadic $\mathbb{Z}_2[\omega]$: $\beta_2 = 3 / 2 =
|\mathrm{U}_1(\mathbb{F}_4)| / 2$. -/
theorem ganYuLocalDensity_rankOne_inertDyadic_eq_matrix :
    ganYuLocalDensity (inertUnimodularDensityLattice inertDyadicQuadRing 1) = 3 / 2 ∧
      ganYuLocalDensity (inertUnimodularDensityLattice inertDyadicQuadRing 1) =
        (Nat.card (quadUnitarySubgroup (1 : ZMod 2) 1
          (identityGram (Fin 1) (ZMod 2) 1 1)) : ℚ) / 2 := by
  have hinert : inertDyadicQuadRing.ramIdx = 1 := rfl
  have hres : inertDyadicQuadRing.resCard = 2 := rfl
  have hval : ganYuLocalDensity (inertUnimodularDensityLattice inertDyadicQuadRing 1) = 3 / 2 := by
    rw [ganYuLocalDensity_inert_eq_inv_lfactor hinert,
      inert_inverse_unitaryMotiveLFactor_eq_card_div hinert, hres, finiteUnitaryCard_one]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, card_quadUnitary_inert_zmodTwo.1]
  norm_num

/-- Reconciliation in rank $1$ over Type-II dyadic $\mathbb{Z}_2[i]$ ($t = 2$): $\beta_2 = 2 =
|\mathrm{U}_1(\mathbb{Z}_2[i] / 4)| / 4$. -/
theorem ganYuLocalDensity_rankOne_dyadicGaussian_eq_matrix :
    ganYuLocalDensity (dyadicOddRankDensityLattice dyadicGaussianQuadRing 0) = 2 ∧
      ganYuLocalDensity (dyadicOddRankDensityLattice dyadicGaussianQuadRing 0) =
        (Nat.card (quadUnitarySubgroup (-2 : ZMod 4) 2
          (identityGram (Fin 1) (ZMod 4) (-2) 2)) : ℚ) / 4 := by
  have hram : dyadicGaussianQuadRing.ramIdx = 2 := rfl
  have hval :
      ganYuLocalDensity (dyadicOddRankDensityLattice dyadicGaussianQuadRing 0) = 2 := by
    rw [ganYuLocalDensity_dyadic_oddRank hram 0, show 2 * 0 + 1 = 0 + 1 from rfl,
      unitaryMotiveLFactor_succ, unitaryMotiveLFactor_zero,
      localArtinLFactor_ramified_odd hram (⟨0, rfl⟩ : Odd (0 + 1))]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, card_quadUnitary_dyadicGaussian_modFour]
  norm_num

/-- Reconciliation in rank $1$ over Type-I dyadic $\mathbb{Z}_2[\sqrt{2}]$ ($t = 3$): $\beta_2 =
2 = |\mathrm{U}_1(\mathbb{Z}_2[\sqrt{2}] / 8)| / 8$. -/
theorem ganYuLocalDensity_rankOne_dyadicRootTwo_eq_matrix :
    ganYuLocalDensity (dyadicOddRankDensityLattice dyadicRootTwoQuadRing 0) = 2 ∧
      ganYuLocalDensity (dyadicOddRankDensityLattice dyadicRootTwoQuadRing 0) =
        (Nat.card (quadUnitarySubgroup (2 : ZMod 8) 0
          (identityGram (Fin 1) (ZMod 8) 2 0)) : ℚ) / 8 := by
  have hram : dyadicRootTwoQuadRing.ramIdx = 2 := rfl
  have hval :
      ganYuLocalDensity (dyadicOddRankDensityLattice dyadicRootTwoQuadRing 0) = 2 := by
    rw [ganYuLocalDensity_dyadic_oddRank hram 0, show 2 * 0 + 1 = 0 + 1 from rfl,
      unitaryMotiveLFactor_succ, unitaryMotiveLFactor_zero,
      localArtinLFactor_ramified_odd hram (⟨0, rfl⟩ : Odd (0 + 1))]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, card_quadUnitary_dyadicRootTwo_modEight]
  norm_num

/-- Closed-form rank-$2$ local density benchmarks across inert, odd-ramified, Type-II dyadic
($t = 2$), and Type-I dyadic ($t = 3$) quadratic extensions. -/
theorem ganYuLocalDensity_rankTwo_benchmarks :
    ganYuLocalDensity (inertUnimodularDensityLattice inertTernaryQuadRing 2) = 32 / 27 ∧
      ganYuLocalDensity (inertUnimodularDensityLattice inertDyadicQuadRing 2) = 9 / 8 ∧
      ganYuLocalDensity (ramifiedHyperbolicPlaneDensityLattice tameTernaryQuadRing) = 4 / 3 ∧
      ganYuLocalDensity (oddRamifiedAnisotropicPlaneDensityLattice tameTernaryQuadRing) = 8 / 3 ∧
      ganYuLocalDensity (ramifiedHyperbolicPlaneDensityLattice dyadicGaussianQuadRing) = 3 ∧
      ganYuLocalDensity (ramifiedHyperbolicPlaneDensityLattice dyadicRootTwoQuadRing) = 4 := by
  have hi3 : inertTernaryQuadRing.ramIdx = 1 := rfl
  have hr3 : inertTernaryQuadRing.resCard = 3 := rfl
  have hi2 : inertDyadicQuadRing.ramIdx = 1 := rfl
  have hr2 : inertDyadicQuadRing.resCard = 2 := rfl
  have ht_tame : Odd tameTernaryQuadRing.diffExp := ⟨0, rfl⟩
  have hd_tame : tameTernaryQuadRing.diffExp = 1 := rfl
  have hq_tame : tameTernaryQuadRing.resCard = 3 := rfl
  have ht_gauss : Even dyadicGaussianQuadRing.diffExp := ⟨1, rfl⟩
  have hd_gauss : dyadicGaussianQuadRing.diffExp = 2 := rfl
  have hq_gauss : dyadicGaussianQuadRing.resCard = 2 := rfl
  have ht_rt2 : Odd dyadicRootTwoQuadRing.diffExp := ⟨1, rfl⟩
  have hd_rt2 : dyadicRootTwoQuadRing.diffExp = 3 := rfl
  have hq_rt2 : dyadicRootTwoQuadRing.resCard = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ganYuLocalDensity_inert_eq_inv_lfactor hi3,
      inert_inverse_unitaryMotiveLFactor_eq_card_div hi3, hr3, finiteUnitaryCard_two]
    norm_num
  · rw [ganYuLocalDensity_inert_eq_inv_lfactor hi2,
      inert_inverse_unitaryMotiveLFactor_eq_card_div hi2, hr2, finiteUnitaryCard_two]
    norm_num
  · rw [ganYuLocalDensity_hyperbolicPlane_of_odd_diffExp ht_tame, hd_tame, hq_tame]
    norm_num
  · rw [ganYuLocalDensity_eq_reductive_form]
    change (3 : ℚ) ^ 0 * ((finiteEvenOrthogonalMinusCard 3 1 : ℚ) / (3 : ℚ) ^ 1) = 8 / 3
    rw [finiteEvenOrthogonalMinusCard_def]
    norm_num
  · rw [ganYuLocalDensity_hyperbolicPlane_of_even_diffExp ht_gauss, hd_gauss, hq_gauss]
    norm_num
  · rw [ganYuLocalDensity_hyperbolicPlane_of_odd_diffExp ht_rt2, hd_rt2, hq_rt2]
    norm_num

/-- Closed-form rank-$3$ local density benchmarks across inert dyadic, odd-ramified, and both
Type-II and Type-I wildly ramified dyadic quadratic extensions. -/
theorem ganYuLocalDensity_rankThree_benchmarks :
    ganYuLocalDensity (inertUnimodularDensityLattice inertDyadicQuadRing 3) = 81 / 64 ∧
      ganYuLocalDensity (oddRamifiedOddRankDensityLattice tameTernaryQuadRing 1) = 16 / 9 ∧
      ganYuLocalDensity (dyadicOddRankDensityLattice dyadicGaussianQuadRing 1) = 3 / 2 ∧
      ganYuLocalDensity (dyadicOddRankDensityLattice dyadicRootTwoQuadRing 1) = 3 / 2 := by
  have hi2 : inertDyadicQuadRing.ramIdx = 1 := rfl
  have hr2 : inertDyadicQuadRing.resCard = 2 := rfl
  have hram3 : tameTernaryQuadRing.ramIdx = 2 := rfl
  have hq3 : tameTernaryQuadRing.resCard = 3 := rfl
  have hram_g : dyadicGaussianQuadRing.ramIdx = 2 := rfl
  have hq_g : dyadicGaussianQuadRing.resCard = 2 := rfl
  have hram_r : dyadicRootTwoQuadRing.ramIdx = 2 := rfl
  have hq_r : dyadicRootTwoQuadRing.resCard = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ganYuLocalDensity_inert_eq_inv_lfactor hi2,
      inert_inverse_unitaryMotiveLFactor_eq_card_div hi2, hr2, finiteUnitaryCard_three]
    norm_num
  · rw [ganYuLocalDensity_oddRamified_oddRank hram3 1,
      ramified_inv_unitaryMotiveLFactor_odd_rank hram3 1, hq3, finiteSymplecticCard_one]
    norm_num
  · rw [ganYuLocalDensity_dyadic_oddRank hram_g 1,
      ramified_inv_unitaryMotiveLFactor_odd_rank hram_g 1, hq_g, finiteSymplecticCard_one]
    norm_num
  · rw [ganYuLocalDensity_dyadic_oddRank hram_r 1,
      ramified_inv_unitaryMotiveLFactor_odd_rank hram_r 1, hq_r, finiteSymplecticCard_one]
    norm_num

/-- Rational Braun–Shimura–Gan–Hanke–Yu rank-$2$ unimodular genus mass
$\mathrm{Mass}(\mathrm{Gen}(I_2)) = \frac{D \cdot h}{12 w} \cdot \frac{1 - p_0^{-2}}{\beta_{p_0}}$
for an imaginary quadratic field $\mathbb{Q}(\sqrt{-D})$ ramified at a single prime $p_0 \mid D$. -/
def rankTwoPrimePowerMass (disc classNum rootsOfUnity ramPrime : ℕ) (ramDensity : ℚ) : ℚ :=
  ((disc : ℚ) * (classNum : ℚ) / (12 * (rootsOfUnity : ℚ))) *
    ((1 - 1 / (ramPrime : ℚ) ^ 2) / ramDensity)

/-- Definitional unfolding of `rankTwoPrimePowerMass`. -/
theorem rankTwoPrimePowerMass_def (disc classNum rootsOfUnity ramPrime : ℕ) (ramDensity : ℚ) :
    rankTwoPrimePowerMass disc classNum rootsOfUnity ramPrime ramDensity =
      ((disc : ℚ) * (classNum : ℚ) / (12 * (rootsOfUnity : ℚ))) *
        ((1 - 1 / (ramPrime : ℚ) ^ 2) / ramDensity) :=
  rfl

/-- Exact global rank-$2$ unimodular Hermitian genus masses across tame ($D = 3, 11$), Type-II
dyadic ($D = 4$), and Type-I dyadic ($D = 8$) imaginary quadratic fields, including the
two-class genus decomposition $5 / 24 = 1 / 8 + 1 / 12$ at $D = 11$. -/
theorem rankTwoPrimePowerMass_exact_benchmarks :
    rankTwoPrimePowerMass 3 1 6 3 (8 / 3) = 1 / 72 ∧
      rankTwoPrimePowerMass 4 1 4 2 2 = 1 / 32 ∧
      rankTwoPrimePowerMass 8 1 2 2 2 = 1 / 8 ∧
      rankTwoPrimePowerMass 11 1 2 11 (24 / 11) = 1 / 8 + 1 / 12 := by
  simp only [rankTwoPrimePowerMass]
  norm_num

/-- Sharpness of the smooth Gan–Yu group-scheme model at $p = 2$: substituting the naive mod-$2$
reduction density $\beta_2^{\mathrm{naive}}(I_2) = 1$ in place of $\beta_2(I_2) = 2$ falsifies
both the Gaussian ($D = 4$) and octic-discriminant ($D = 8$) single-class genus masses. -/
theorem dyadic_naive_density_violates_gaussian_mass :
    rankTwoPrimePowerMass 4 1 4 2 1 = 1 / 16 ∧
      rankTwoPrimePowerMass 4 1 4 2 1 ≠ 1 / 32 ∧
      rankTwoPrimePowerMass 8 1 2 2 1 = 1 / 4 ∧
      rankTwoPrimePowerMass 8 1 2 2 1 ≠ 1 / 8 := by
  simp only [rankTwoPrimePowerMass]
  norm_num

/-- Sharpness of Prasad's field-discriminant power $D = 2^t$: omitting the ramified discriminant
factor (setting $D = 1$) yields $1 / 128 < 1 / 32$ at $D = 4$ and $1 / 64 < 1 / 8$ at $D = 8$,
strictly violating the automorphism lower bound $\mathrm{Mass}(\mathrm{Gen}(I_2)) \ge
1 / |\mathrm{Aut}(I_2)|$. -/
theorem omitting_discriminant_factor_violates_dyadic_mass :
    rankTwoPrimePowerMass 1 1 4 2 2 = 1 / 128 ∧
      rankTwoPrimePowerMass 1 1 4 2 2 < 1 / 32 ∧
      rankTwoPrimePowerMass 1 1 2 2 2 = 1 / 64 ∧
      rankTwoPrimePowerMass 1 1 2 2 2 < 1 / 8 := by
  simp only [rankTwoPrimePowerMass]
  norm_num

end BenchmarksAndMass

end HermitianLattice
