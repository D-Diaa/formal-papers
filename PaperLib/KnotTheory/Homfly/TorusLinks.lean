module

public import PaperLib.KnotTheory.Homfly.Integral

import TauCeti.KnotTheory.Homfly.Alexander
import TauCeti.KnotTheory.Markov.Alexander

/-!
# Two-Strand Torus Links, Amphicheiral Exponent Obstructions, and the Borromean Rings

Amphicheirality obstructions and disjoint-union/unlink laws for extremal HOMFLY-PT $a$-exponents,
complete resolution of the two-strand torus braid family `twoStrand m` ($m \in \mathbb{Z}$) across
integral, commutative-ring, and arbitrary-characteristic field coefficients (second-order skein
recurrence, low-crossing closed forms through $\lvert m \rvert \le 5$, extremal $a$-slice
recurrences, unit and minus-one bi-extremal coefficients, exact `homflyMinExp`, `homflyMaxExp`,
`homflySpread`, and `braidIndex`, strict chirality for $\lvert m \rvert \ge 2$, and the complete
Markov equivalence classification `markovEquiv_twoStrand_iff`), and the integral/ring/field
HOMFLY-PT and Conway polynomials, extremal $a$-degrees, and Conway non-splittability of the
three-strand Borromean rings `borromeanBraid`.

## Main declarations

- `MarkovBraid.IsAmphicheiral.homflyMinExp_nonpos`,
  `MarkovBraid.IsAmphicheiral.homflyMaxExp_nonneg`,
  `MarkovBraid.homflyMinExp_disjointUnion`,
  `MarkovBraid.homflyMaxExp_disjointUnion`, `MarkovBraid.homflyMinExp_one`,
  `MarkovBraid.homflyMaxExp_one`, `MarkovBraid.homflySpread_one`.
- `MarkovBraid.intReducedHomfly_twoStrand_add_two`,
  `MarkovBraid.coeff_intReducedHomfly_twoStrand_min`,
  `MarkovBraid.coeff_intReducedHomfly_twoStrand_max`,
  `MarkovBraid.homflyMinExp_twoStrand`, `MarkovBraid.homflyMaxExp_twoStrand`,
  `MarkovBraid.homflySpread_twoStrand`, `MarkovBraid.braidIndex_twoStrand`,
  `MarkovBraid.isAmphicheiral_twoStrand_iff`,
  `MarkovBraid.markovEquiv_twoStrand_iff`.
- `MarkovBraid.conwayPolynomial_disjointUnion`,
  `MarkovBraid.not_markovEquiv_disjointUnion_of_conwayPolynomial_ne_zero`,
  `MarkovBraid.intReducedHomfly_borromeanBraid`,
  `MarkovBraid.conwayPolynomial_borromeanBraid`,
  `MarkovBraid.homflyMinExp_borromeanBraid`,
  `MarkovBraid.homflyMaxExp_borromeanBraid`,
  `MarkovBraid.homflySpread_borromeanBraid`.
-/

public noncomputable section

open scoped LaurentPolynomial Pointwise Polynomial

namespace MarkovBraid

open TauCeti TauCeti.MarkovBraid BraidGroup KnotTheory LaurentPolynomial
open PaperLib.BraidGroup PaperLib.KnotTheory PaperLib.MarkovBraid

/-! ### 1. Amphicheirality $a$-exponent obstructions and disjoint-union/unlink exponents -/

section AmphicheiralityAndUnlink

/-- `homflyMinExp K β = m` iff the $a^m$-slice is nonzero and all lower $a$-slices vanish. -/
theorem homflyMinExp_eq_iff (K : Type*) [Field K] {β : MarkovBraid} {m : ℤ} :
    homflyMinExp K β = m ↔
      (β.reducedHomfly K).coeff m ≠ 0 ∧ ∀ k : ℤ, k < m → (β.reducedHomfly K).coeff k = 0 := by
  refine ⟨?_, fun ⟨hmem, hlow⟩ ↦ le_antisymm (homflyMinExp_le_of_coeff_ne_zero hmem) ?_⟩
  · rintro rfl; exact ⟨coeff_reducedHomfly_homflyMinExp_ne_zero K β,
      fun _ hk ↦ coeff_reducedHomfly_eq_zero_of_lt_homflyMinExp hk⟩
  · by_contra hlt; exact coeff_reducedHomfly_homflyMinExp_ne_zero K β (hlow _ (lt_of_not_ge hlt))

/-- `homflyMaxExp K β = M` iff the $a^M$-slice is nonzero and all higher $a$-slices vanish. -/
theorem homflyMaxExp_eq_iff (K : Type*) [Field K] {β : MarkovBraid} {M : ℤ} :
    homflyMaxExp K β = M ↔
      (β.reducedHomfly K).coeff M ≠ 0 ∧ ∀ k : ℤ, M < k → (β.reducedHomfly K).coeff k = 0 := by
  refine ⟨?_, fun ⟨hmem, hhigh⟩ ↦ le_antisymm ?_ (le_homflyMaxExp_of_coeff_ne_zero hmem)⟩
  · rintro rfl; exact ⟨coeff_reducedHomfly_homflyMaxExp_ne_zero K β,
      fun _ hk ↦ coeff_reducedHomfly_eq_zero_of_homflyMaxExp_lt hk⟩
  · by_contra hgt; exact coeff_reducedHomfly_homflyMaxExp_ne_zero K β (hhigh _ (lt_of_not_ge hgt))

/-- For an amphicheiral braid `γ` and field `K`, $E_{\min}^K(\gamma) = -E_{\max}^K(\gamma)$. -/
theorem IsAmphicheiral.homflyMinExp_eq_neg_homflyMaxExp (K : Type*) [Field K] {γ : MarkovBraid}
    (hγ : γ.IsAmphicheiral) : homflyMinExp K γ = -homflyMaxExp K γ := by
  rw [PaperLib.MarkovEquiv.homflyMinExp_eq K ((isAmphicheiral_iff γ).mp hγ), homflyMinExp_mirror]

/-- For an amphicheiral braid `γ` and field `K`, $E_{\max}^K(\gamma) = -E_{\min}^K(\gamma)$. -/
theorem IsAmphicheiral.homflyMaxExp_eq_neg_homflyMinExp (K : Type*) [Field K] {γ : MarkovBraid}
    (hγ : γ.IsAmphicheiral) : homflyMaxExp K γ = -homflyMinExp K γ := by
  rw [PaperLib.MarkovEquiv.homflyMaxExp_eq K ((isAmphicheiral_iff γ).mp hγ), homflyMaxExp_mirror]

/-- **Amphicheirality obstruction on `homflyMinExp`**: `homflyMinExp K γ ≤ 0` over any field `K`. -/
theorem IsAmphicheiral.homflyMinExp_nonpos (K : Type*) [Field K] {γ : MarkovBraid}
    (hγ : γ.IsAmphicheiral) : homflyMinExp K γ ≤ 0 := by
  have := IsAmphicheiral.homflyMinExp_eq_neg_homflyMaxExp K hγ
  have := homflyMinExp_le_homflyMaxExp K γ; omega

/-- **Amphicheirality obstruction on `homflyMaxExp`**: `0 ≤ homflyMaxExp K γ` over any field `K`. -/
theorem IsAmphicheiral.homflyMaxExp_nonneg (K : Type*) [Field K] {γ : MarkovBraid}
    (hγ : γ.IsAmphicheiral) : 0 ≤ homflyMaxExp K γ := by
  have := IsAmphicheiral.homflyMinExp_eq_neg_homflyMaxExp K hγ
  have := homflyMinExp_le_homflyMaxExp K γ; omega

/-- If `homflyMaxExp K γ < 0` over some field `K`, then `γ` is strictly chiral. -/
theorem not_isAmphicheiral_of_homflyMaxExp_neg {K : Type*} [Field K] {γ : MarkovBraid}
    (h : homflyMaxExp K γ < 0) : ¬ γ.IsAmphicheiral :=
  fun hγ ↦ h.not_ge (IsAmphicheiral.homflyMaxExp_nonneg K hγ)

/-- If `0 < homflyMinExp K γ` over some field `K`, then `γ` is strictly chiral. -/
theorem not_isAmphicheiral_of_homflyMinExp_pos {K : Type*} [Field K] {γ : MarkovBraid}
    (h : 0 < homflyMinExp K γ) : ¬ γ.IsAmphicheiral :=
  fun hγ ↦ h.not_ge (IsAmphicheiral.homflyMinExp_nonpos K hγ)

/-- Adding an uncrossed top strand via `BraidGroup.strandIncl` decreases `homflyMinExp` by `1`. -/
@[simp] theorem homflyMinExp_strandIncl (K : Type*) [Field K] {n : ℕ} (b : BraidGroup (n + 1)) :
    homflyMinExp K ⟨n + 1, strandIncl b⟩ = homflyMinExp K ⟨n, b⟩ - 1 := by
  rw [homflyMinExp_eq_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [reducedHomfly_strandIncl, coeff_homflyUnknot_mul, sub_add_cancel,
      coeff_reducedHomfly_eq_zero_of_lt_homflyMinExp (by omega), mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (isUnit_T (R := K) (-1)).ne_zero
      (coeff_reducedHomfly_homflyMinExp_ne_zero K ⟨n, b⟩))
  · rw [reducedHomfly_strandIncl, coeff_homflyUnknot_mul,
      coeff_reducedHomfly_eq_zero_of_lt_homflyMinExp (by omega),
      coeff_reducedHomfly_eq_zero_of_lt_homflyMinExp (by omega), mul_zero, sub_self]

/-- Adding an uncrossed top strand via `BraidGroup.strandIncl` increases `homflyMaxExp` by `1`. -/
@[simp] theorem homflyMaxExp_strandIncl (K : Type*) [Field K] {n : ℕ} (b : BraidGroup (n + 1)) :
    homflyMaxExp K ⟨n + 1, strandIncl b⟩ = homflyMaxExp K ⟨n, b⟩ + 1 := by
  rw [homflyMaxExp_eq_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [reducedHomfly_strandIncl, coeff_homflyUnknot_mul, add_sub_cancel_right,
      coeff_reducedHomfly_eq_zero_of_homflyMaxExp_lt (k := homflyMaxExp K ⟨n, b⟩ + 1 + 1)
        (by omega), mul_zero, sub_zero]
    exact mul_ne_zero (isUnit_T (R := K) (-1)).ne_zero
      (coeff_reducedHomfly_homflyMaxExp_ne_zero K ⟨n, b⟩)
  · rw [reducedHomfly_strandIncl, coeff_homflyUnknot_mul,
      coeff_reducedHomfly_eq_zero_of_homflyMaxExp_lt (by omega),
      coeff_reducedHomfly_eq_zero_of_homflyMaxExp_lt (by omega), mul_zero, sub_self]

/-- Adding an uncrossed top strand via `BraidGroup.strandIncl` increases `homflySpread` by `2`. -/
@[simp] theorem homflySpread_strandIncl (K : Type*) [Field K] {n : ℕ} (b : BraidGroup (n + 1)) :
    homflySpread K ⟨n + 1, strandIncl b⟩ = homflySpread K ⟨n, b⟩ + 2 := by
  apply Int.natCast_inj.mp
  rw [Nat.cast_add, natCast_homflySpread, natCast_homflySpread, homflyMaxExp_strandIncl,
    homflyMinExp_strandIncl]; ring

/-- Minimum HOMFLY $a$-exponent of a disjoint union `β₁.disjointUnion β₂` over any field `K`. -/
@[simp] theorem homflyMinExp_disjointUnion (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    homflyMinExp K (β₁.disjointUnion β₂) = homflyMinExp K β₁ + homflyMinExp K β₂ - 1 := by
  let γ : MarkovBraid :=
    ⟨(β₁.connectedSum β₂).predStrands + 1, strandIncl (β₁.connectedSum β₂).braid⟩
  have heq : (β₁.disjointUnion β₂).reducedHomfly K = γ.reducedHomfly K := by
    rw [reducedHomfly_strandIncl, reducedHomfly_disjointUnion, reducedHomfly_connectedSum,
      mul_assoc]
  have hmin : homflyMinExp K (β₁.disjointUnion β₂) = homflyMinExp K γ := by
    simp only [homflyMinExp_def, heq]
  rw [hmin, homflyMinExp_strandIncl, homflyMinExp_connectedSum]

/-- Maximum HOMFLY $a$-exponent of a disjoint union `β₁.disjointUnion β₂` over any field `K`. -/
@[simp] theorem homflyMaxExp_disjointUnion (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    homflyMaxExp K (β₁.disjointUnion β₂) = homflyMaxExp K β₁ + homflyMaxExp K β₂ + 1 := by
  let γ : MarkovBraid :=
    ⟨(β₁.connectedSum β₂).predStrands + 1, strandIncl (β₁.connectedSum β₂).braid⟩
  have heq : (β₁.disjointUnion β₂).reducedHomfly K = γ.reducedHomfly K := by
    rw [reducedHomfly_strandIncl, reducedHomfly_disjointUnion, reducedHomfly_connectedSum,
      mul_assoc]
  have hmax : homflyMaxExp K (β₁.disjointUnion β₂) = homflyMaxExp K γ := by
    simp only [homflyMaxExp_def, heq]
  rw [hmax, homflyMaxExp_strandIncl, homflyMaxExp_connectedSum]

/-- HOMFLY $a$-spread of a disjoint union `β₁.disjointUnion β₂` over any field `K`. -/
@[simp] theorem homflySpread_disjointUnion (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    homflySpread K (β₁.disjointUnion β₂) = homflySpread K β₁ + homflySpread K β₂ + 2 := by
  apply Int.natCast_inj.mp
  rw [Nat.cast_add, Nat.cast_add, natCast_homflySpread, natCast_homflySpread, natCast_homflySpread,
    homflyMaxExp_disjointUnion, homflyMinExp_disjointUnion]; ring

/-- Minimum HOMFLY $a$-exponent of the $(n + 1)$-component unlink `(n, 1)` over every field `K`. -/
@[simp] theorem homflyMinExp_one (K : Type*) [Field K] : ∀ n : ℕ, homflyMinExp K ⟨n, 1⟩ = -(n : ℤ)
  | 0 => by simp
  | n + 1 => by
    rw [show (1 : BraidGroup (n + 2)) = strandIncl 1 from (map_one strandIncl).symm,
      homflyMinExp_strandIncl, homflyMinExp_one K n]; push_cast; ring

/-- Maximum HOMFLY $a$-exponent of the $(n + 1)$-component unlink `(n, 1)` over every field `K`. -/
@[simp] theorem homflyMaxExp_one (K : Type*) [Field K] : ∀ n : ℕ, homflyMaxExp K ⟨n, 1⟩ = (n : ℤ)
  | 0 => by simp
  | n + 1 => by
    rw [show (1 : BraidGroup (n + 2)) = strandIncl 1 from (map_one strandIncl).symm,
      homflyMaxExp_strandIncl, homflyMaxExp_one K n]; push_cast; ring

/-- HOMFLY $a$-spread of the $(n + 1)$-component unlink `(n, 1)` over every field `K`. -/
@[simp] theorem homflySpread_one (K : Type*) [Field K] (n : ℕ) : homflySpread K ⟨n, 1⟩ = 2 * n := by
  apply Int.natCast_inj.mp
  rw [natCast_homflySpread, homflyMaxExp_one, homflyMinExp_one]; push_cast; ring

end AmphicheiralityAndUnlink

/-! ### 2. Complete two-strand torus family `twoStrand m` -/

section TwoStrandRecurrenceAndValues

/-- Crossing writhe of the two-strand torus braid `twoStrand m`: $w(\beta_2(m)) = m$. -/
@[simp] theorem writhe_twoStrand (m : ℤ) : writhe (twoStrand m) = m := by
  rw [twoStrand_def, writhe_mk, writhe_zpow, writhe_sigma, mul_one]

/-- Bennequin self-linking number of `twoStrand m`: $\mathrm{sl}(\beta_2(m)) = m - 2$. -/
@[simp] theorem selfLinking_twoStrand (m : ℤ) : selfLinking (twoStrand m) = m - 2 := by
  rw [selfLinking_def, writhe_twoStrand, strands_twoStrand]; rfl

/-- Positive stabilization identifies `twoStrand 1` with the one-strand unknot `(0, 1)`. -/
theorem markovEquiv_twoStrand_one : MarkovEquiv (twoStrand 1) ⟨0, 1⟩ := by
  have h := (IsMarkovMove.stabilize (1 : BraidGroup 1)).markovEquiv
  rwa [map_one, one_mul, show sigma (n := 2) (Fin.last 0) = sigma 0 ^ (1 : ℤ) by rw [zpow_one]; rfl,
    ← twoStrand_def] at h

/-- Negative stabilization identifies `twoStrand (-1)` with the one-strand unknot `(0, 1)`. -/
theorem markovEquiv_twoStrand_neg_one : MarkovEquiv (twoStrand (-1)) ⟨0, 1⟩ := by
  have h := (IsMarkovMove.stabilizeInv (1 : BraidGroup 1)).markovEquiv
  rwa [map_one, one_mul,
    show (sigma (n := 2) (Fin.last 0))⁻¹ = sigma 0 ^ (-1 : ℤ) by rw [zpow_neg_one]; rfl,
    ← twoStrand_def] at h

/-- Oriented skein relation on `twoStrand m` over `ℤ`. -/
theorem intReducedHomfly_twoStrand_skein (m : ℤ) :
    T 1 * (twoStrand (m + 2)).intReducedHomfly - T (-1) * (twoStrand m).intReducedHomfly =
      C (T 1) * (twoStrand (m + 1)).intReducedHomfly := by
  have hsk := intReducedHomfly_skein (sigma (n := 2) 0 ^ (m + 1)) 1 0
  have hp : sigma (n := 2) 0 ^ (m + 1) * sigma 0 * 1 = sigma 0 ^ (m + 2) := by
    rw [mul_one, ← zpow_add_one, show m + 1 + 1 = m + 2 by ring]
  have hn : sigma (n := 2) 0 ^ (m + 1) * (sigma 0)⁻¹ * 1 = sigma 0 ^ m := by
    rw [mul_one, ← zpow_sub_one, add_sub_cancel_right]
  rwa [hp, hn, mul_one, ← twoStrand_def, ← twoStrand_def, ← twoStrand_def] at hsk

/-- **Second-order skein recurrence for `intReducedHomfly` on two-strand torus links**. -/
theorem intReducedHomfly_twoStrand_add_two (m : ℤ) : (twoStrand (m + 2)).intReducedHomfly =
      T (-1) * C (T 1) * (twoStrand (m + 1)).intReducedHomfly +
        T (-2) * (twoStrand m).intReducedHomfly := by
  have hsk := congrArg (T (-1) * ·) (intReducedHomfly_twoStrand_skein m)
  simp only [mul_sub, ← mul_assoc, ← T_add] at hsk
  rw [show (-1 : ℤ) + 1 = 0 from rfl, show (-1 : ℤ) + -1 = -2 from rfl, T_zero, one_mul,
    sub_eq_iff_eq_add] at hsk
  exact hsk

/-- Second-order skein recurrence for `ringReducedHomfly R` on `twoStrand` over any `CommRing R`. -/
theorem ringReducedHomfly_twoStrand_add_two (R : Type*) [CommRing R] (m : ℤ) :
    (twoStrand (m + 2)).ringReducedHomfly R =
      T (-1) * C (T 1) * (twoStrand (m + 1)).ringReducedHomfly R +
        T (-2) * (twoStrand m).ringReducedHomfly R := by
  simpa only [ringReducedHomfly_def, map_add, map_mul, homflyMapRingHom_T, homflyMapRingHom_C_T]
    using congrArg (homflyMapRingHom (Int.castRingHom R)) (intReducedHomfly_twoStrand_add_two m)

/-- Second-order skein recurrence for `reducedHomfly K` on `twoStrand` over any `Field K`. -/
theorem reducedHomfly_twoStrand_add_two (K : Type*) [Field K] (m : ℤ) :
    (twoStrand (m + 2)).reducedHomfly K = T (-1) * C (T 1) * (twoStrand (m + 1)).reducedHomfly K +
        T (-2) * (twoStrand m).reducedHomfly K := by
  simpa only [ringReducedHomfly_eq_reducedHomfly] using ringReducedHomfly_twoStrand_add_two K m

/-- Mirror law $P_{\mathbb{Z}}(\beta_2(-m)) = \mu_{\mathbb{Z}}(P_{\mathbb{Z}}(\beta_2(m)))$. -/
theorem intReducedHomfly_twoStrand_neg (m : ℤ) :
    (twoStrand (-m)).intReducedHomfly = homflyMirrorEquiv ℤ (twoStrand m).intReducedHomfly := by
  rw [← mirror_twoStrand, intReducedHomfly_mirror]

/-- Mirror law for `ringReducedHomfly R` on `twoStrand` over any commutative ring `R`. -/
theorem ringReducedHomfly_twoStrand_neg (R : Type*) [CommRing R] (m : ℤ) :
    (twoStrand (-m)).ringReducedHomfly R =
      homflyMirrorEquiv R ((twoStrand m).ringReducedHomfly R) := by
  rw [← mirror_twoStrand, ringReducedHomfly_mirror]

/-- Mirror law for `reducedHomfly K` on `twoStrand` over any field `K`. -/
theorem reducedHomfly_twoStrand_neg (K : Type*) [Field K] (m : ℤ) :
    (twoStrand (-m)).reducedHomfly K = homflyMirrorEquiv K ((twoStrand m).reducedHomfly K) := by
  rw [← mirror_twoStrand, reducedHomfly_mirror]

/-- Integral reduced HOMFLY-PT polynomial of the two-component unlink `twoStrand 0`. -/
@[simp] theorem intReducedHomfly_twoStrand_zero :
    (twoStrand 0).intReducedHomfly = intHomflyUnknot := by
  rw [twoStrand_def, zpow_zero, intReducedHomfly_one, pow_one]

/-- Universal reduced HOMFLY-PT polynomial of the two-component unlink `twoStrand 0`. -/
@[simp] theorem ringReducedHomfly_twoStrand_zero (R : Type*) [CommRing R] :
    (twoStrand 0).ringReducedHomfly R = ringHomflyUnknot R := by
  rw [ringReducedHomfly_def, intReducedHomfly_twoStrand_zero, homflyMapRingHom_intHomflyUnknot]

/-- Field-level reduced HOMFLY-PT polynomial of the two-component unlink `twoStrand 0`. -/
@[simp] theorem reducedHomfly_twoStrand_zero (K : Type*) [Field K] :
    (twoStrand 0).reducedHomfly K = homflyUnknot K := by
  rw [← ringReducedHomfly_eq_reducedHomfly, ringReducedHomfly_twoStrand_zero,
    ringHomflyUnknot_eq_homflyUnknot]

/-- Integral reduced HOMFLY-PT polynomial of `twoStrand 1`. -/
@[simp] theorem intReducedHomfly_twoStrand_one : (twoStrand 1).intReducedHomfly = 1 := by
  rw [markovEquiv_twoStrand_one.intReducedHomfly_eq, intReducedHomfly_one, pow_zero]

/-- Universal reduced HOMFLY-PT polynomial of `twoStrand 1`. -/
@[simp] theorem ringReducedHomfly_twoStrand_one (R : Type*) [CommRing R] :
    (twoStrand 1).ringReducedHomfly R = 1 := by
  rw [ringReducedHomfly_def, intReducedHomfly_twoStrand_one, map_one]

/-- Field-level reduced HOMFLY-PT polynomial of `twoStrand 1`. -/
@[simp] theorem reducedHomfly_twoStrand_one (K : Type*) [Field K] :
    (twoStrand 1).reducedHomfly K = 1 := by
  rw [← ringReducedHomfly_eq_reducedHomfly, ringReducedHomfly_twoStrand_one]

/-- Integral reduced HOMFLY-PT polynomial of `twoStrand (-1)`. -/
@[simp] theorem intReducedHomfly_twoStrand_neg_one : (twoStrand (-1)).intReducedHomfly = 1 := by
  rw [markovEquiv_twoStrand_neg_one.intReducedHomfly_eq, intReducedHomfly_one, pow_zero]

/-- Universal reduced HOMFLY-PT polynomial of `twoStrand (-1)`. -/
@[simp] theorem ringReducedHomfly_twoStrand_neg_one (R : Type*) [CommRing R] :
    (twoStrand (-1)).ringReducedHomfly R = 1 := by
  rw [ringReducedHomfly_def, intReducedHomfly_twoStrand_neg_one, map_one]

/-- Field-level reduced HOMFLY-PT polynomial of `twoStrand (-1)`. -/
@[simp] theorem reducedHomfly_twoStrand_neg_one (K : Type*) [Field K] :
    (twoStrand (-1)).reducedHomfly K = 1 := by
  rw [← ringReducedHomfly_eq_reducedHomfly, ringReducedHomfly_twoStrand_neg_one]

/-- Expanded formula $P_{\mathbb{Z}}(\beta_2(2)) = a^{-1} z + (a^{-1} - a^{-3}) z^{-1}$. -/
theorem intReducedHomfly_twoStrand_two_expanded :
    (twoStrand 2).intReducedHomfly = T (-1) * C (T 1) + (T (-1) - T (-3)) * C (T (-1)) := by
  rw [intReducedHomfly_twoStrand_two, intHomflyUnknot_def, ringHomflyUnknot_def]
  simp only [mul_sub, ← mul_assoc, ← T_add]; norm_num

/-- Negative Hopf link value $P_{\mathbb{Z}}(\beta_2(-2)) = (a^3 - a) z^{-1} - a z$. -/
@[simp] theorem intReducedHomfly_twoStrand_neg_two :
    (twoStrand (-2)).intReducedHomfly = (T 3 - T 1) * C (T (-1)) - T 1 * C (T 1) := by
  rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, intReducedHomfly_twoStrand_neg,
    intReducedHomfly_twoStrand_two_expanded]
  simp only [map_add, map_sub, map_mul, homflyMirrorEquiv_T, homflyMirrorEquiv_C_T]; norm_num; ring

/-- Field-level reduced HOMFLY-PT polynomial of the positive Hopf link `twoStrand 2`. -/
@[simp] theorem reducedHomfly_twoStrand_two (K : Type*) [Field K] :
    (twoStrand 2).reducedHomfly K = T (-1) * C (T 1) + (T (-1) - T (-3)) * C (T (-1)) := by
  rw [← homflyMapRingHom_intReducedHomfly K, intReducedHomfly_twoStrand_two_expanded]
  simp only [map_add, map_sub, map_mul, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Field-level reduced HOMFLY-PT polynomial of the negative Hopf link `twoStrand (-2)`. -/
@[simp] theorem reducedHomfly_twoStrand_neg_two (K : Type*) [Field K] :
    (twoStrand (-2)).reducedHomfly K = (T 3 - T 1) * C (T (-1)) - T 1 * C (T 1) := by
  rw [← homflyMapRingHom_intReducedHomfly K, intReducedHomfly_twoStrand_neg_two]
  simp only [map_sub, map_mul, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Integral reduced HOMFLY-PT polynomial of Solomon's positive link `twoStrand 4` ($4_1^2$):
$P_{\mathbb{Z}}(\beta_2(4)) = a^{-3} z^3 + (3 a^{-3} - a^{-5}) z + (a^{-3} - a^{-5}) z^{-1}$. -/
@[simp] theorem intReducedHomfly_twoStrand_four : (twoStrand 4).intReducedHomfly =
      T (-3) * C (T 3) + (3 * T (-3) - T (-5)) * C (T 1) + (T (-3) - T (-5)) * C (T (-1)) := by
  have hrec := intReducedHomfly_twoStrand_add_two 2
  rw [show (2 : ℤ) + 2 = 4 from rfl, show (2 : ℤ) + 1 = 3 from rfl] at hrec
  rw [hrec, intReducedHomfly_twoStrand_three, intReducedHomfly_twoStrand_two_expanded]
  trans (T (-1) * T (-2)) * (C (T 1) * C (T 2)) + 2 * (T (-1) * T (-2)) * C (T 1) -
      (T (-1) * T (-4)) * C (T 1) + (T (-2) * T (-1)) * C (T 1) +
      (T (-2) * (T (-1) - T (-3))) * C (T (-1))
  · ring
  · simp only [← map_mul, mul_sub, ← T_add]; norm_num; ring

/-- Integral reduced HOMFLY-PT polynomial of Solomon's negative link `twoStrand (-4)`:
$P_{\mathbb{Z}}(\beta_2(-4)) = (a^5 - 3 a^3) z + (a^5 - a^3) z^{-1} - a^3 z^3$. -/
@[simp] theorem intReducedHomfly_twoStrand_neg_four : (twoStrand (-4)).intReducedHomfly =
      (T 5 - 3 * T 3) * C (T 1) + (T 5 - T 3) * C (T (-1)) - T 3 * C (T 3) := by
  rw [show (-4 : ℤ) = -(4 : ℤ) from rfl, intReducedHomfly_twoStrand_neg,
    intReducedHomfly_twoStrand_four]
  simp only [map_add, map_sub, map_mul, map_ofNat, homflyMirrorEquiv_T, homflyMirrorEquiv_C_T]
  norm_num; ring

/-- Field-level reduced HOMFLY-PT polynomial of Solomon's positive link `twoStrand 4`. -/
@[simp] theorem reducedHomfly_twoStrand_four (K : Type*) [Field K] : (twoStrand 4).reducedHomfly K =
      T (-3) * C (T 3) + (3 * T (-3) - T (-5)) * C (T 1) + (T (-3) - T (-5)) * C (T (-1)) := by
  rw [← homflyMapRingHom_intReducedHomfly K, intReducedHomfly_twoStrand_four]
  simp only [map_add, map_sub, map_mul, map_ofNat, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Field-level reduced HOMFLY-PT polynomial of Solomon's negative link `twoStrand (-4)`. -/
@[simp] theorem reducedHomfly_twoStrand_neg_four (K : Type*) [Field K] :
    (twoStrand (-4)).reducedHomfly K =
      (T 5 - 3 * T 3) * C (T 1) + (T 5 - T 3) * C (T (-1)) - T 3 * C (T 3) := by
  rw [← homflyMapRingHom_intReducedHomfly K, intReducedHomfly_twoStrand_neg_four]
  simp only [map_add, map_sub, map_mul, map_ofNat, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Integral reduced HOMFLY-PT polynomial of the right-handed cinquefoil `twoStrand 5` ($5_1$):
$P_{\mathbb{Z}}(\beta_2(5)) = a^{-4} z^4 + (4 a^{-4} - a^{-6}) z^2 + (3 a^{-4} - 2 a^{-6})$. -/
@[simp] theorem intReducedHomfly_twoStrand_five : (twoStrand 5).intReducedHomfly =
      T (-4) * C (T 4) + (4 * T (-4) - T (-6)) * C (T 2) + (3 * T (-4) - 2 * T (-6)) := by
  have hrec := intReducedHomfly_twoStrand_add_two 3
  rw [show (3 : ℤ) + 2 = 5 from rfl, show (3 : ℤ) + 1 = 4 from rfl] at hrec
  rw [hrec, intReducedHomfly_twoStrand_four, intReducedHomfly_twoStrand_three]
  trans (T (-1) * T (-3)) * (C (T 1) * C (T 3)) +
      (3 * (T (-1) * T (-3)) - T (-1) * T (-5)) * (C (T 1) * C (T 1)) +
      (T (-1) * T (-3) - T (-1) * T (-5)) * (C (T 1) * C (T (-1))) +
      (T (-2) * T (-2)) * C (T 2) + 2 * (T (-2) * T (-2)) - T (-2) * T (-4)
  · ring
  · simp only [← map_mul, ← T_add]; norm_num; ring

/-- Integral reduced HOMFLY-PT polynomial of the left-handed cinquefoil `twoStrand (-5)`:
$P_{\mathbb{Z}}(\beta_2(-5)) = a^4 z^4 + (4 a^4 - a^6) z^2 + (3 a^4 - 2 a^6)$. -/
@[simp] theorem intReducedHomfly_twoStrand_neg_five : (twoStrand (-5)).intReducedHomfly =
      T 4 * C (T 4) + (4 * T 4 - T 6) * C (T 2) + (3 * T 4 - 2 * T 6) := by
  rw [show (-5 : ℤ) = -(5 : ℤ) from rfl, intReducedHomfly_twoStrand_neg,
    intReducedHomfly_twoStrand_five]
  simp only [map_add, map_sub, map_mul, map_ofNat, homflyMirrorEquiv_T, homflyMirrorEquiv_C_T]
  norm_num

/-- Field-level reduced HOMFLY-PT polynomial of the right-handed cinquefoil `twoStrand 5`. -/
@[simp] theorem reducedHomfly_twoStrand_five (K : Type*) [Field K] : (twoStrand 5).reducedHomfly K =
      T (-4) * C (T 4) + (4 * T (-4) - T (-6)) * C (T 2) + (3 * T (-4) - 2 * T (-6)) := by
  rw [← homflyMapRingHom_intReducedHomfly K, intReducedHomfly_twoStrand_five]
  simp only [map_add, map_sub, map_mul, map_ofNat, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Field-level reduced HOMFLY-PT polynomial of the left-handed cinquefoil `twoStrand (-5)`. -/
@[simp] theorem reducedHomfly_twoStrand_neg_five (K : Type*) [Field K] :
    (twoStrand (-5)).reducedHomfly K =
      T 4 * C (T 4) + (4 * T 4 - T 6) * C (T 2) + (3 * T 4 - 2 * T 6) := by
  rw [← homflyMapRingHom_intReducedHomfly K, intReducedHomfly_twoStrand_neg_five]
  simp only [map_add, map_sub, map_mul, map_ofNat, homflyMapRingHom_T, homflyMapRingHom_C_T]

end TwoStrandRecurrenceAndValues

section TwoStrandExtremalAndClassification

private theorem coeff_twoStrand_add_two_apply (m j : ℤ) :
    ((twoStrand (m + 2)).intReducedHomfly).coeff j =
      T 1 * ((twoStrand (m + 1)).intReducedHomfly).coeff (j + 1) +
        ((twoStrand m).intReducedHomfly).coeff (j + 2) := by
  rw [intReducedHomfly_twoStrand_add_two, mul_assoc (T (-1)) (C (T 1)), AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_T_mul, coeff_C_mul, coeff_T_mul, sub_neg_eq_add, sub_neg_eq_add]

/-- Lowest $a$-slice of `twoStrand 2`: $[a^{-3}] P_{\mathbb{Z}}(\beta_2(2)) = -z^{-1}$. -/
theorem coeff_intReducedHomfly_twoStrand_two_min :
    ((twoStrand 2).intReducedHomfly).coeff (-3) = -T (-1) := by
  rw [intReducedHomfly_twoStrand_two_expanded, sub_mul, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_mul, coeff_T_mul,
    coeff_T_mul, C_apply, C_apply, C_apply]; norm_num

/-- Lowest $a$-slice of `twoStrand 3`: $[a^{-4}] P_{\mathbb{Z}}(\beta_2(3)) = -1$. -/
theorem coeff_intReducedHomfly_twoStrand_three_min :
    ((twoStrand 3).intReducedHomfly).coeff (-4) = -1 := by
  rw [intReducedHomfly_twoStrand_three,
    show (2 : LaurentPolynomial (LaurentPolynomial ℤ)) = C 2 from rfl, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul,
    coeff_C_mul, C_apply, T_apply, T_apply]; norm_num

/-- **Lowest $a$-slice recurrence**: $L_{m + 2}(z) = z L_{m + 1}(z) + L_m(z)$ for all `m : ℤ`. -/
theorem coeff_intReducedHomfly_twoStrand_add_two_min (m : ℤ) :
    ((twoStrand (m + 2)).intReducedHomfly).coeff (-(m + 2 + 1)) =
      T 1 * ((twoStrand (m + 1)).intReducedHomfly).coeff (-(m + 1 + 1)) +
        ((twoStrand m).intReducedHomfly).coeff (-(m + 1)) := by
  rw [coeff_twoStrand_add_two_apply, show -(m + 2 + 1) + 1 = -(m + 1 + 1) by ring,
    show -(m + 2 + 1) + 2 = -(m + 1) by ring]

private def TwoStrandMinProp (d : ℕ) : Prop :=
  (∀ k : ℤ, (d : ℤ) - 1 < k →
      (((twoStrand ((d : ℤ) + 2)).intReducedHomfly).coeff (-((d : ℤ) + 3))).coeff k = 0) ∧
    (((twoStrand ((d : ℤ) + 2)).intReducedHomfly).coeff (-((d : ℤ) + 3))).coeff ((d : ℤ) - 1) = -1

private theorem twoStrandMinProp_zero : TwoStrandMinProp 0 := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · change (((twoStrand 2).intReducedHomfly).coeff (-3)).coeff k = 0
    rw [coeff_intReducedHomfly_twoStrand_two_min, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      T_apply, neg_eq_zero, ite_eq_right_iff]; omega
  · change (((twoStrand 2).intReducedHomfly).coeff (-3)).coeff (-1) = -1
    rw [coeff_intReducedHomfly_twoStrand_two_min, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      T_apply]; simp

private theorem twoStrandMinProp_one : TwoStrandMinProp 1 := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · change (((twoStrand 3).intReducedHomfly).coeff (-4)).coeff k = 0
    rw [coeff_intReducedHomfly_twoStrand_three_min, ← T_zero, AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, T_apply, neg_eq_zero, ite_eq_right_iff]; omega
  · change (((twoStrand 3).intReducedHomfly).coeff (-4)).coeff 0 = -1
    rw [coeff_intReducedHomfly_twoStrand_three_min, ← T_zero, AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, T_apply]; simp

private theorem twoStrandMinProp_pair : ∀ d : ℕ, TwoStrandMinProp d ∧ TwoStrandMinProp (d + 1)
  | 0 => ⟨twoStrandMinProp_zero, twoStrandMinProp_one⟩
  | d + 1 => by
    obtain ⟨hd, hd1⟩ := twoStrandMinProp_pair d
    have hrec := coeff_intReducedHomfly_twoStrand_add_two_min ((d : ℤ) + 2)
    rw [show (d : ℤ) + 2 + 2 = ((d + 1 + 1 : ℕ) : ℤ) + 2 by push_cast; ring,
      show -(((d + 1 + 1 : ℕ) : ℤ) + 2 + 1) = -(((d + 1 + 1 : ℕ) : ℤ) + 3) by ring,
      show (d : ℤ) + 2 + 1 = ((d + 1 : ℕ) : ℤ) + 2 by push_cast; ring,
      show -(((d + 1 : ℕ) : ℤ) + 2 + 1) = -(((d + 1 : ℕ) : ℤ) + 3) by ring,
      show -(((d + 1 : ℕ) : ℤ) + 2) = -((d : ℤ) + 3) by push_cast; ring] at hrec
    refine ⟨hd1, fun k hk ↦ ?_, ?_⟩
    · rw [hrec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul,
        hd1.1 (k - 1) (by omega), hd.1 k (by omega), add_zero]
    · rw [hrec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul,
        show ((d + 1 + 1 : ℕ) : ℤ) - 1 - 1 = ((d + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
        hd1.2, hd.1 _ (by omega), add_zero]

/-- For $m \ge 2$ and $k > m - 3$, $[a^{-(m + 1)} z^k] P_{\mathbb{Z}}(\beta_2(m)) = 0$. -/
theorem coeff_intReducedHomfly_twoStrand_min_eq_zero_of_gt {m : ℕ} (hm : 2 ≤ m) {k : ℤ}
    (hk : (m : ℤ) - 3 < k) :
    (((twoStrand (m : ℤ)).intReducedHomfly).coeff (-((m : ℤ) + 1))).coeff k = 0 := by
  have h0 := (twoStrandMinProp_pair (m - 2)).1.1 k (by omega)
  rwa [show ((m - 2 : ℕ) : ℤ) + 2 = (m : ℤ) by omega,
    show -(((m - 2 : ℕ) : ℤ) + 3) = -((m : ℤ) + 1) by omega] at h0

/-- **Minus-one lowest-$a$ leading-$z$ coefficient for positive two-strand torus links**: for every
$m \ge 2$, $[a^{-(m + 1)} z^{m - 3}] P_{\mathbb{Z}}(\beta_2(m)) = -1$. -/
theorem coeff_intReducedHomfly_twoStrand_min {m : ℕ} (hm : 2 ≤ m) :
    (((twoStrand (m : ℤ)).intReducedHomfly).coeff (-((m : ℤ) + 1))).coeff ((m : ℤ) - 3) = -1 := by
  have h1 := (twoStrandMinProp_pair (m - 2)).1.2
  rwa [show ((m - 2 : ℕ) : ℤ) + 2 = (m : ℤ) by omega,
    show -(((m - 2 : ℕ) : ℤ) + 3) = -((m : ℤ) + 1) by omega,
    show ((m - 2 : ℕ) : ℤ) - 1 = (m : ℤ) - 3 by omega] at h1

/-- Over any `CommRing R` and $m \ge 2$, $[a^{-(m + 1)} z^{m - 3}] P_R(\beta_2(m)) = -1$. -/
theorem coeff_ringReducedHomfly_twoStrand_min (R : Type*) [CommRing R] {m : ℕ} (hm : 2 ≤ m) :
    (((twoStrand (m : ℤ)).ringReducedHomfly R).coeff (-((m : ℤ) + 1))).coeff ((m : ℤ) - 3) =
      -1 := by
  rw [ringReducedHomfly_def, coeff_homflyMapRingHom, coeff_intReducedHomfly_twoStrand_min hm,
    map_neg, map_one]

/-- Over any field `K` and $m \ge 2$, $[a^{-(m + 1)} z^{m - 3}] P_K(\beta_2(m)) = -1$. -/
theorem coeff_reducedHomfly_twoStrand_min (K : Type*) [Field K] {m : ℕ} (hm : 2 ≤ m) :
    (((twoStrand (m : ℤ)).reducedHomfly K).coeff (-((m : ℤ) + 1))).coeff ((m : ℤ) - 3) = -1 := by
  rw [← ringReducedHomfly_eq_reducedHomfly, coeff_ringReducedHomfly_twoStrand_min K hm]

private def TwoStrandMaxProp (m : ℕ) : Prop :=
  (∀ (j k : ℤ), (m : ℤ) - 1 < k → (((twoStrand (m : ℤ)).intReducedHomfly).coeff j).coeff k = 0) ∧
    (((twoStrand (m : ℤ)).intReducedHomfly).coeff (1 - (m : ℤ))).coeff ((m : ℤ) - 1) = 1

private theorem twoStrandMaxProp_zero : TwoStrandMaxProp 0 := by
  refine ⟨fun j k hk ↦ ?_, ?_⟩
  · change ((intReducedHomfly (twoStrand 0)).coeff j).coeff k = 0
    rw [intReducedHomfly_twoStrand_zero, intHomflyUnknot_def, ringHomflyUnknot_def, sub_mul,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_mul, coeff_T_mul,
      C_apply, C_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    split_ifs <;> simp [T_apply, show (-1 : ℤ) ≠ k by omega]
  · change ((intReducedHomfly (twoStrand 0)).coeff 1).coeff (-1) = 1
    rw [intReducedHomfly_twoStrand_zero, intHomflyUnknot_def, ringHomflyUnknot_def, sub_mul,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_mul, coeff_T_mul,
      C_apply, C_apply]; simp [T_apply]

private theorem twoStrandMaxProp_one : TwoStrandMaxProp 1 := by
  refine ⟨fun j k hk ↦ ?_, ?_⟩
  · change ((intReducedHomfly (twoStrand 1)).coeff j).coeff k = 0
    rw [intReducedHomfly_twoStrand_one, ← map_one C, C_apply]
    split_ifs
    · rw [← T_zero, T_apply, ite_eq_right_iff]; omega
    · simp
  · change ((intReducedHomfly (twoStrand 1)).coeff 0).coeff 0 = 1
    rw [intReducedHomfly_twoStrand_one, ← map_one C, C_apply]; simp

private theorem twoStrandMaxProp_pair : ∀ m : ℕ, TwoStrandMaxProp m ∧ TwoStrandMaxProp (m + 1)
  | 0 => ⟨twoStrandMaxProp_zero, twoStrandMaxProp_one⟩
  | m + 1 => by
    obtain ⟨hm, hm1⟩ := twoStrandMaxProp_pair m
    refine ⟨hm1, fun j k hk ↦ ?_, ?_⟩
    · have hrec := coeff_twoStrand_add_two_apply (m : ℤ) j
      rw [show (m : ℤ) + 2 = ((m + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
        show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hrec
      rw [hrec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul,
        hm1.1 (j + 1) (k - 1) (by omega), hm.1 (j + 2) k (by omega), add_zero]
    · have hrec := coeff_twoStrand_add_two_apply (m : ℤ) (1 - ((m + 1 + 1 : ℕ) : ℤ))
      rw [show (m : ℤ) + 2 = ((m + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
        show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hrec
      rw [hrec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul,
        show 1 - ((m + 1 + 1 : ℕ) : ℤ) + 1 = 1 - ((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((m + 1 + 1 : ℕ) : ℤ) - 1 - 1 = ((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
        hm1.2, hm.1 _ _ (by omega), add_zero]

/-- Upper $z$-degree bound for nonnegative two-strand torus braids: for $m \in \mathbb{N}$,
$j \in \mathbb{Z}$, and $k > m - 1$, $[a^j z^k] P_{\mathbb{Z}}(\beta_2(m)) = 0$. -/
theorem coeff_intReducedHomfly_twoStrand_eq_zero_of_z_gt (m : ℕ) (j : ℤ) {k : ℤ}
    (hk : (m : ℤ) - 1 < k) :
    (((twoStrand (m : ℤ)).intReducedHomfly).coeff j).coeff k = 0 :=
  (twoStrandMaxProp_pair m).1.1 j k hk

/-- **Unit bi-extremal coefficient for nonnegative two-strand torus braids**: for every
$m \in \mathbb{N}$, $[a^{1 - m} z^{m - 1}] P_{\mathbb{Z}}(\beta_2(m)) = 1$. -/
theorem coeff_intReducedHomfly_twoStrand_max (m : ℕ) :
    (((twoStrand (m : ℤ)).intReducedHomfly).coeff (1 - (m : ℤ))).coeff ((m : ℤ) - 1) = 1 :=
  (twoStrandMaxProp_pair m).1.2

/-- Over any `CommRing R` and $m \in \mathbb{N}$, $[a^{1 - m} z^{m - 1}] P_R(\beta_2(m)) = 1_R$. -/
theorem coeff_ringReducedHomfly_twoStrand_max (R : Type*) [CommRing R] (m : ℕ) :
    (((twoStrand (m : ℤ)).ringReducedHomfly R).coeff (1 - (m : ℤ))).coeff ((m : ℤ) - 1) = 1 := by
  rw [ringReducedHomfly_def, coeff_homflyMapRingHom, coeff_intReducedHomfly_twoStrand_max m,
    map_one]

/-- Over any field `K` and $m \in \mathbb{N}$, $[a^{1 - m} z^{m - 1}] P_K(\beta_2(m)) = 1_K$. -/
theorem coeff_reducedHomfly_twoStrand_max (K : Type*) [Field K] (m : ℕ) :
    (((twoStrand (m : ℤ)).reducedHomfly K).coeff (1 - (m : ℤ))).coeff ((m : ℤ) - 1) = 1 := by
  rw [← ringReducedHomfly_eq_reducedHomfly, coeff_ringReducedHomfly_twoStrand_max K m]

private theorem homflyMinExp_twoStrand_nat_of_two_le (K : Type*) [Field K] {m : ℕ} (hm : 2 ≤ m) :
    homflyMinExp K (twoStrand (m : ℤ)) = -(m : ℤ) - 1 := by
  apply le_antisymm
  · refine homflyMinExp_le_of_coeff_ne_zero fun h0 ↦ ?_
    have hc := congrArg (fun p : LaurentPolynomial K ↦ p.coeff ((m : ℤ) - 3)) h0
    rw [show -(m : ℤ) - 1 = -((m : ℤ) + 1) by ring, coeff_reducedHomfly_twoStrand_min K hm,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact neg_ne_zero.mpr one_ne_zero hc
  · have hmin := neg_writhe_sub_strands_add_one_le_homflyMinExp K (twoStrand (m : ℤ))
    rw [writhe_twoStrand, strands_twoStrand] at hmin; omega

private theorem homflyMaxExp_twoStrand_nat (K : Type*) [Field K] (m : ℕ) :
    homflyMaxExp K (twoStrand (m : ℤ)) = -(m : ℤ) + 1 := by
  apply le_antisymm
  · have hmax := homflyMaxExp_le_neg_writhe_add_strands_sub_one K (twoStrand (m : ℤ))
    rw [writhe_twoStrand, strands_twoStrand] at hmax; omega
  · refine le_homflyMaxExp_of_coeff_ne_zero fun h0 ↦ ?_
    have hc := congrArg (fun p : LaurentPolynomial K ↦ p.coeff ((m : ℤ) - 1)) h0
    rw [show -(m : ℤ) + 1 = 1 - (m : ℤ) by ring, coeff_reducedHomfly_twoStrand_max K m,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact one_ne_zero hc

/-- **Exact `homflyMinExp` of `twoStrand m`** for $m \neq 1$ over any field `K`. -/
theorem homflyMinExp_twoStrand_of_ne_one (K : Type*) [Field K] {m : ℤ} (h1 : m ≠ 1) :
    homflyMinExp K (twoStrand m) = -m - 1 := by
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · rw [show m = -(((-m).toNat : ℕ) : ℤ) by omega, ← mirror_twoStrand, homflyMinExp_mirror,
      homflyMaxExp_twoStrand_nat K (-m).toNat]; ring
  · rw [twoStrand_def, zpow_zero, homflyMinExp_one]; norm_num
  · rw [show m = ((m.toNat : ℕ) : ℤ) by omega, homflyMinExp_twoStrand_nat_of_two_le K (by omega)]

/-- **Exact `homflyMaxExp` of `twoStrand m`** for $m \neq -1$ over any field `K`. -/
theorem homflyMaxExp_twoStrand_of_ne_neg_one (K : Type*) [Field K] {m : ℤ} (hn1 : m ≠ -1) :
    homflyMaxExp K (twoStrand m) = -m + 1 := by
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · rw [show m = -(((-m).toNat : ℕ) : ℤ) by omega, ← mirror_twoStrand, homflyMaxExp_mirror,
      homflyMinExp_twoStrand_nat_of_two_le K (by omega)]; ring
  · rw [twoStrand_def, zpow_zero, homflyMaxExp_one]; norm_num
  · rw [show m = ((m.toNat : ℕ) : ℤ) by omega, homflyMaxExp_twoStrand_nat K m.toNat]

/-- **Exact HOMFLY $a$-spread of `twoStrand m`** for $m \notin \{-1, 1\}$ over any field `K`. -/
theorem homflySpread_twoStrand_of_ne (K : Type*) [Field K] {m : ℤ} (h1 : m ≠ 1) (hn1 : m ≠ -1) :
    homflySpread K (twoStrand m) = 2 := by
  apply Int.natCast_inj.mp
  rw [natCast_homflySpread, homflyMaxExp_twoStrand_of_ne_neg_one K hn1,
    homflyMinExp_twoStrand_of_ne_one K h1]; norm_num

/-- Minimum HOMFLY $a$-exponent of `twoStrand 1` (the unknot) is `0`. -/
@[simp] theorem homflyMinExp_twoStrand_one (K : Type*) [Field K] :
    homflyMinExp K (twoStrand 1) = 0 := by
  rw [PaperLib.MarkovEquiv.homflyMinExp_eq K markovEquiv_twoStrand_one, homflyMinExp_one_strand]

/-- Maximum HOMFLY $a$-exponent of `twoStrand 1` (the unknot) is `0`. -/
@[simp] theorem homflyMaxExp_twoStrand_one (K : Type*) [Field K] :
    homflyMaxExp K (twoStrand 1) = 0 := by
  rw [PaperLib.MarkovEquiv.homflyMaxExp_eq K markovEquiv_twoStrand_one, homflyMaxExp_one_strand]

/-- HOMFLY $a$-spread of `twoStrand 1` (the unknot) is `0`. -/
@[simp] theorem homflySpread_twoStrand_one (K : Type*) [Field K] :
    homflySpread K (twoStrand 1) = 0 := by
  rw [PaperLib.MarkovEquiv.homflySpread_eq K markovEquiv_twoStrand_one, homflySpread_one_strand]

/-- Minimum HOMFLY $a$-exponent of `twoStrand (-1)` (the unknot) is `0`. -/
@[simp] theorem homflyMinExp_twoStrand_neg_one (K : Type*) [Field K] :
    homflyMinExp K (twoStrand (-1)) = 0 := by
  rw [PaperLib.MarkovEquiv.homflyMinExp_eq K markovEquiv_twoStrand_neg_one, homflyMinExp_one_strand]

/-- Maximum HOMFLY $a$-exponent of `twoStrand (-1)` (the unknot) is `0`. -/
@[simp] theorem homflyMaxExp_twoStrand_neg_one (K : Type*) [Field K] :
    homflyMaxExp K (twoStrand (-1)) = 0 := by
  rw [PaperLib.MarkovEquiv.homflyMaxExp_eq K markovEquiv_twoStrand_neg_one, homflyMaxExp_one_strand]

/-- HOMFLY $a$-spread of `twoStrand (-1)` (the unknot) is `0`. -/
@[simp] theorem homflySpread_twoStrand_neg_one (K : Type*) [Field K] :
    homflySpread K (twoStrand (-1)) = 0 := by
  rw [PaperLib.MarkovEquiv.homflySpread_eq K markovEquiv_twoStrand_neg_one, homflySpread_one_strand]

/-- Complete formula for `homflyMinExp` of `twoStrand m` ($m \in \mathbb{Z}$) over any field `K`. -/
theorem homflyMinExp_twoStrand (K : Type*) [Field K] (m : ℤ) :
    homflyMinExp K (twoStrand m) = if m = 1 ∨ m = -1 then 0 else -m - 1 := by
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · push Not at h; exact homflyMinExp_twoStrand_of_ne_one K h.1

/-- Complete formula for `homflyMaxExp` of `twoStrand m` ($m \in \mathbb{Z}$) over any field `K`. -/
theorem homflyMaxExp_twoStrand (K : Type*) [Field K] (m : ℤ) :
    homflyMaxExp K (twoStrand m) = if m = 1 ∨ m = -1 then 0 else -m + 1 := by
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · push Not at h; exact homflyMaxExp_twoStrand_of_ne_neg_one K h.2

/-- Complete formula for `homflySpread` of `twoStrand m` ($m \in \mathbb{Z}$) over any field `K`. -/
theorem homflySpread_twoStrand (K : Type*) [Field K] (m : ℤ) :
    homflySpread K (twoStrand m) = if m = 1 ∨ m = -1 then 0 else 2 := by
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · push Not at h; exact homflySpread_twoStrand_of_ne K h.1 h.2

/-- **Exact braid index of `twoStrand m`** for $m \notin \{-1, 1\}$. -/
theorem braidIndex_twoStrand_of_ne {m : ℤ} (h1 : m ≠ 1) (hn1 : m ≠ -1) :
    braidIndex (twoStrand m) = 2 := by
  have hle := (braidIndex_le_strands (twoStrand m)).trans_eq (strands_twoStrand m)
  have hmfw := homflySpread_add_two_le_two_mul_braidIndex ℚ (twoStrand m)
  rw [homflySpread_twoStrand_of_ne ℚ h1 hn1] at hmfw; omega

/-- Exact braid index of `twoStrand 0` (the two-component unlink) is `2`. -/
@[simp] theorem braidIndex_twoStrand_zero : braidIndex (twoStrand 0) = 2 :=
  braidIndex_twoStrand_of_ne (by decide) (by decide)

/-- Exact braid index of `twoStrand 1` (the unknot) is `1`. -/
@[simp] theorem braidIndex_twoStrand_one : braidIndex (twoStrand 1) = 1 := by
  rw [PaperLib.MarkovEquiv.braidIndex_eq markovEquiv_twoStrand_one, braidIndex_one]

/-- Exact braid index of `twoStrand (-1)` (the unknot) is `1`. -/
@[simp] theorem braidIndex_twoStrand_neg_one : braidIndex (twoStrand (-1)) = 1 := by
  rw [PaperLib.MarkovEquiv.braidIndex_eq markovEquiv_twoStrand_neg_one, braidIndex_one]

/-- Complete formula for the braid index of `twoStrand m` ($m \in \mathbb{Z}$). -/
theorem braidIndex_twoStrand (m : ℤ) :
    braidIndex (twoStrand m) = if m = 1 ∨ m = -1 then 1 else 2 := by
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · push Not at h; exact braidIndex_twoStrand_of_ne h.1 h.2

/-- **Strict chirality**: for $2 \le \lvert m \rvert$, `twoStrand m` is not amphicheiral. -/
theorem not_isAmphicheiral_twoStrand_of_two_le_natAbs {m : ℤ} (hm : 2 ≤ m.natAbs) :
    ¬ (twoStrand m).IsAmphicheiral := by
  rcases le_or_gt 2 m with hm_pos | hm_neg
  · refine not_isAmphicheiral_of_homflyMaxExp_neg (K := ℚ) ?_
    rw [homflyMaxExp_twoStrand_of_ne_neg_one ℚ (by omega)]; omega
  · refine not_isAmphicheiral_of_homflyMinExp_pos (K := ℚ) ?_
    rw [homflyMinExp_twoStrand_of_ne_one ℚ (by omega)]; omega

/-- **Amphicheirality classification of `twoStrand m`**: amphicheiral iff $m \in \{0, 1, -1\}$. -/
theorem isAmphicheiral_twoStrand_iff (m : ℤ) :
    (twoStrand m).IsAmphicheiral ↔ m = 0 ∨ m = 1 ∨ m = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hm; exact not_isAmphicheiral_twoStrand_of_two_le_natAbs (by omega) h
  · rintro (rfl | rfl | rfl)
    · rw [isAmphicheiral_iff, mirror_twoStrand, neg_zero]
    · rw [isAmphicheiral_iff, mirror_twoStrand]
      exact markovEquiv_twoStrand_one.trans markovEquiv_twoStrand_neg_one.symm
    · rw [isAmphicheiral_iff, mirror_twoStrand, neg_neg]
      exact markovEquiv_twoStrand_neg_one.trans markovEquiv_twoStrand_one.symm

/-- **Complete Markov equivalence classification of the two-strand torus family**:
`MarkovEquiv (twoStrand m) (twoStrand m')` iff $m = m'$ or $\{m, m'\} \subseteq \{1, -1\}$. -/
theorem markovEquiv_twoStrand_iff (m m' : ℤ) : MarkovEquiv (twoStrand m) (twoStrand m') ↔
      m = m' ∨ ((m = 1 ∨ m = -1) ∧ (m' = 1 ∨ m' = -1)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsp := PaperLib.MarkovEquiv.homflySpread_eq ℚ h
    rw [homflySpread_twoStrand, homflySpread_twoStrand] at hsp
    split_ifs at hsp with hm hm' hm'
    · exact Or.inr ⟨hm, hm'⟩
    · push Not at hm hm'; have hmin := PaperLib.MarkovEquiv.homflyMinExp_eq ℚ h
      rw [homflyMinExp_twoStrand_of_ne_one ℚ hm.1,
        homflyMinExp_twoStrand_of_ne_one ℚ hm'.1] at hmin
      exact Or.inl (by omega)
  · rintro (rfl | ⟨hm, hm'⟩)
    · exact MarkovEquiv.refl _
    · have aux : ∀ {x : ℤ}, x = 1 ∨ x = -1 → MarkovEquiv (twoStrand x) ⟨0, 1⟩ := by
        rintro x (rfl | rfl); exacts [markovEquiv_twoStrand_one, markovEquiv_twoStrand_neg_one]
      exact (aux hm).trans (aux hm').symm

end TwoStrandExtremalAndClassification

/-! ### 3. Borromean rings HOMFLY-PT, Conway split-link vanishing, and non-splittability -/

section BorromeanAndConway

private theorem eq_conwayPolynomial_of_eval₂_reducedHomfly_aux (K : Type*) [Field K] [CharZero K]
    {β : MarkovBraid} {q : ℤ[X]}
    (hq : ∀ z : (RatFunc K)ˣ,
      eval₂ (eval₂ (algebraMap K (RatFunc K)) z) 1 (β.reducedHomfly K) =
        Polynomial.eval₂ (Int.castRingHom (RatFunc K)) (z : RatFunc K) q) :
    β.conwayPolynomial = q := by
  let s : (RatFunc K)ˣ := (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
  let z : (RatFunc K)ˣ :=
    Units.mk0 (RatFunc.X - RatFunc.X⁻¹) (transcendental_ratFunc_X_sub_inv K).ne_zero
  have hz : (z : RatFunc K) = ((s⁻¹ : (RatFunc K)ˣ) : RatFunc K) - (s : RatFunc K) := by simp [s, z]
  have heval :
      Polynomial.eval₂ (Int.castRingHom (RatFunc K)) (z : RatFunc K) β.conwayPolynomial =
        eval₂ (eval₂ (algebraMap K (RatFunc K)) z) 1 (β.reducedHomfly K) := by
    rw [hz, ← normalizedBurauAlexander_eq_eval₂_conwayPolynomial β s,
      ← eval₂_reducedHomfly_eq_normalizedBurauAlexander β (algebraMap K (RatFunc K)) s z hz]
  let p : ℤ[X] := β.conwayPolynomial - q
  have hdiff : Polynomial.eval₂ (Int.castRingHom (RatFunc K)) (z : RatFunc K) p = 0 := by
    simp only [p, Polynomial.eval₂_sub, heval, hq z, sub_self]
  rw [Subsingleton.elim (Int.castRingHom (RatFunc K))
    ((algebraMap K (RatFunc K)).comp (Int.castRingHom K)), ← Polynomial.eval₂_map,
    ← Polynomial.aeval_def] at hdiff
  have h0 : p.map (Int.castRingHom K) = 0 := (transcendental_iff_injective.mp
    (transcendental_ratFunc_X_sub_inv K)) (hdiff.trans (map_zero _).symm)
  exact sub_eq_zero.mp (Polynomial.map_injective _ Int.cast_injective
    (h0.trans (Polynomial.map_zero _).symm))

/-- **Disjoint-union vanishing of the Conway polynomial**: $\nabla(\beta_1 \sqcup \beta_2) = 0$. -/
@[simp] theorem conwayPolynomial_disjointUnion (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).conwayPolynomial = 0 := by
  refine eq_conwayPolynomial_of_eval₂_reducedHomfly_aux ℚ fun z ↦ ?_
  rw [reducedHomfly_disjointUnion, homflyUnknot_def]; simp [eval₂_T, eval₂_C]

/-- **Conway non-splittability**: `β.conwayPolynomial ≠ 0` forbids `β₁.disjointUnion β₂`. -/
theorem not_markovEquiv_disjointUnion_of_conwayPolynomial_ne_zero {β : MarkovBraid}
    (hβ : β.conwayPolynomial ≠ 0) (β₁ β₂ : MarkovBraid) :
    ¬ MarkovEquiv β (β₁.disjointUnion β₂) :=
  fun h ↦ hβ (by rw [h.conwayPolynomial_eq, conwayPolynomial_disjointUnion])

/-- **Integral reduced HOMFLY-PT polynomial of the Borromean rings `borromeanBraid`**:
$P_{\mathbb{Z}}(\beta_{\mathrm{Bor}}) = z^4 - (a - a^{-1})^2 z^2 + (a - a^{-1})^2 z^{-2}$. -/
@[simp] theorem intReducedHomfly_borromeanBraid : borromeanBraid.intReducedHomfly =
      C (T 4) - (T 1 - T (-1)) ^ 2 * C (T 2) + (T 1 - T (-1)) ^ 2 * C (T (-2)) := by
  let w₂ : BraidGroup 3 := sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹
  have hs : strandIncl (sigma (n := 2) 0) = sigma (n := 3) 0 := strandIncl_sigma 0
  have hl : sigma (n := 3) (Fin.last 1) = sigma 1 := rfl
  have hsq0 : sigma (n := 3) 0 ^ (2 : ℤ) = sigma 0 * sigma 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq]
  have hsk2 := intReducedHomfly_skein (sigma (n := 3) 0 ^ (2 : ℤ)) (sigma 0 * (sigma 1)⁻¹) 1
  have h2_pos_eq : sigma (n := 3) 0 ^ (2 : ℤ) * sigma 1 * (sigma 0 * (sigma 1)⁻¹) =
      (sigma 0)⁻¹ * (strandIncl (sigma (n := 2) 0 ^ (2 : ℤ)) * sigma (Fin.last 1)) *
        ((sigma 0)⁻¹)⁻¹ := by
    rw [map_zpow, hs, hl]
    calc sigma (n := 3) 0 ^ (2 : ℤ) * sigma 1 * (sigma 0 * (sigma 1)⁻¹)
        = sigma 0 * (sigma 0 * sigma 1 * sigma 0) * (sigma 1)⁻¹ := by rw [hsq0]; group
      _ = sigma 0 * (sigma 1 * sigma 0 * sigma 1) * (sigma 1)⁻¹ := by rw [sigma_braid (Or.inl rfl)]
      _ = (sigma 0)⁻¹ * (sigma 0 ^ (2 : ℤ) * sigma 1) * ((sigma 0)⁻¹)⁻¹ := by rw [hsq0]; group
  have h2_pos : intReducedHomfly ⟨2,
      sigma (n := 3) 0 ^ (2 : ℤ) * sigma 1 * (sigma 0 * (sigma 1)⁻¹)⟩ =
      (twoStrand 2).intReducedHomfly := by
    rw [h2_pos_eq, ((IsMarkovMove.conj _ _).markovEquiv.trans
      (IsMarkovMove.stabilize _).markovEquiv).intReducedHomfly_eq, ← twoStrand_def]
  have h2_neg_eq : sigma (n := 3) 0 ^ (2 : ℤ) * (sigma 1)⁻¹ * (sigma 0 * (sigma 1)⁻¹) =
      sigma 0 * w₂ := by rw [hsq0]; simp only [w₂, mul_assoc]
  have h2_zero : intReducedHomfly ⟨2, sigma (n := 3) 0 ^ (2 : ℤ) * (sigma 0 * (sigma 1)⁻¹)⟩ =
      (twoStrand 3).intReducedHomfly := by
    have hb : sigma (n := 3) 0 ^ (2 : ℤ) * (sigma 0 * (sigma 1)⁻¹) =
        strandIncl (sigma (n := 2) 0 ^ (3 : ℤ)) * (sigma (Fin.last 1))⁻¹ := by
      rw [map_zpow, hs, hl, hsq0, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hb, (IsMarkovMove.stabilizeInv _).markovEquiv.intReducedHomfly_eq, ← twoStrand_def]
  rw [h2_pos, h2_neg_eq, h2_zero] at hsk2
  have hw2 : intReducedHomfly ⟨2, sigma (n := 3) 0 * w₂⟩ =
      T 2 * (twoStrand 2).intReducedHomfly - T 1 * C (T 1) * (twoStrand 3).intReducedHomfly := by
    have hm := congrArg (T 1 * ·) hsk2; simp only [mul_sub, ← mul_assoc, ← T_add] at hm
    rw [show (1 : ℤ) + 1 = 2 from rfl, show (1 : ℤ) + -1 = 0 from rfl, T_zero, one_mul,
      sub_eq_iff_eq_add] at hm
    exact eq_sub_iff_add_eq'.mpr hm.symm
  have hsk1 := intReducedHomfly_skein (sigma (n := 3) 0) w₂ 1
  have h1_pos_eq : sigma (n := 3) 0 * sigma 1 * w₂ =
      sigma 1 * strandIncl (sigma (n := 2) 0 ^ (2 : ℤ)) * (sigma 1)⁻¹ := by
    rw [map_zpow, hs]
    calc sigma (n := 3) 0 * sigma 1 * w₂
        = (sigma 0 * sigma 1 * sigma 0) * ((sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) := by
          simp only [w₂, mul_assoc]
      _ = (sigma 1 * sigma 0 * sigma 1) * ((sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) := by
          rw [sigma_braid (Or.inl rfl)]
      _ = sigma 1 * sigma 0 ^ (2 : ℤ) * (sigma 1)⁻¹ := by rw [hsq0]; group
  have h1_pos : intReducedHomfly ⟨2, sigma (n := 3) 0 * sigma 1 * w₂⟩ =
      intHomflyUnknot * (twoStrand 2).intReducedHomfly := by
    rw [h1_pos_eq, (IsMarkovMove.conj _ _).markovEquiv.intReducedHomfly_eq,
      intReducedHomfly_strandIncl, ← twoStrand_def]
  have h1_neg : intReducedHomfly ⟨2, sigma (n := 3) 0 * (sigma 1)⁻¹ * w₂⟩ =
      borromeanBraid.intReducedHomfly := by
    rw [borromeanBraid_def]; congr 1; simp only [w₂, pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h1_pos, h1_neg, hw2] at hsk1
  have hbor : borromeanBraid.intReducedHomfly =
      T 2 * (intHomflyUnknot * (twoStrand 2).intReducedHomfly) -
        T 1 * C (T 1) * (T 2 * (twoStrand 2).intReducedHomfly -
          T 1 * C (T 1) * (twoStrand 3).intReducedHomfly) := by
    have hm := congrArg (T 1 * ·) hsk1
    rw [mul_sub, ← mul_assoc (T 1) (T 1), ← mul_assoc (T 1) (T (-1)), ← mul_assoc (T 1) (C (T 1)),
      ← T_add, ← T_add, show (1 : ℤ) + 1 = 2 from rfl, show (1 : ℤ) + -1 = 0 from rfl, T_zero,
      one_mul, sub_eq_iff_eq_add] at hm
    exact eq_sub_iff_add_eq'.mpr hm.symm
  rw [hbor, intReducedHomfly_twoStrand_two_expanded, intReducedHomfly_twoStrand_three,
    intHomflyUnknot_def, ringHomflyUnknot_def]
  have hsq : (T 1 - T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) ^ 2 =
      T 2 - 2 + T (-2) := by simp only [sq, sub_mul, mul_sub, ← T_add]; norm_num; ring
  have hterm1 : (T 2 : LaurentPolynomial (LaurentPolynomial ℤ)) *
      ((T 1 - T (-1)) * C (T (-1)) * (T (-1) * C (T 1) + (T (-1) - T (-3)) * C (T (-1)))) =
      (T 2 - 1) + (T 2 - 2 + T (-2)) * C (T (-2)) := by
    trans (T 2 * (T 1 - T (-1)) * T (-1)) * (C (T (-1)) * C (T 1)) +
        (T 2 * (T 1 - T (-1)) * (T (-1) - T (-3))) * (C (T (-1)) * C (T (-1)))
    · ring
    · simp only [← map_mul, mul_sub, sub_mul, ← T_add]; norm_num; ring
  have hterm2 : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * C (T 1) *
      (T 2 * (T (-1) * C (T 1) + (T (-1) - T (-3)) * C (T (-1))) -
        T 1 * C (T 1) * (T (-2) * C (T 2) + 2 * T (-2) - T (-4))) =
      (T 2 - 2 + T (-2)) * C (T 2) + (T 2 - 1) - C (T 4) := by
    trans (T 1 * T 2 * T (-1)) * (C (T 1) * C (T 1)) +
        (T 1 * T 2 * (T (-1) - T (-3))) * (C (T 1) * C (T (-1))) -
        (T 1 * T 1 * T (-2)) * ((C (T 1) * C (T 1)) * C (T 2)) -
        2 * (T 1 * T 1 * T (-2)) * (C (T 1) * C (T 1)) +
        (T 1 * T 1 * T (-4)) * (C (T 1) * C (T 1))
    · ring
    · simp only [← map_mul, mul_sub, ← T_add]; norm_num; ring
  rw [hsq, hterm1, hterm2]; ring

/-- Expanded $a$-slice form of `borromeanBraid.intReducedHomfly`. -/
theorem intReducedHomfly_borromeanBraid_expanded :
    borromeanBraid.intReducedHomfly =
      C (T 4) - (T 2 - 2 + T (-2)) * C (T 2) + (T 2 - 2 + T (-2)) * C (T (-2)) := by
  have hsq : (T 1 - T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) ^ 2 =
      T 2 - 2 + T (-2) := by simp only [sq, sub_mul, mul_sub, ← T_add]; norm_num; ring
  rw [intReducedHomfly_borromeanBraid, hsq]

/-- Universal commutative-ring reduced HOMFLY-PT polynomial of the Borromean rings braid. -/
@[simp] theorem ringReducedHomfly_borromeanBraid (R : Type*) [CommRing R] :
    borromeanBraid.ringReducedHomfly R =
      C (T 4) - (T 1 - T (-1)) ^ 2 * C (T 2) + (T 1 - T (-1)) ^ 2 * C (T (-2)) := by
  rw [ringReducedHomfly_def, intReducedHomfly_borromeanBraid]
  simp only [map_add, map_sub, map_mul, map_pow, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Field-level reduced HOMFLY-PT polynomial of the Borromean rings braid. -/
@[simp] theorem reducedHomfly_borromeanBraid (K : Type*) [Field K] :
    borromeanBraid.reducedHomfly K =
      C (T 4) - (T 1 - T (-1)) ^ 2 * C (T 2) + (T 1 - T (-1)) ^ 2 * C (T (-2)) := by
  rw [← ringReducedHomfly_eq_reducedHomfly, ringReducedHomfly_borromeanBraid]

/-- **Conway polynomial of the Borromean rings**: $\nabla(\beta_{\mathrm{Bor}}) = z^4$. -/
@[simp] theorem conwayPolynomial_borromeanBraid :
    borromeanBraid.conwayPolynomial = Polynomial.X ^ 4 := by
  refine eq_conwayPolynomial_of_eval₂_reducedHomfly_aux ℚ fun z ↦ ?_
  rw [reducedHomfly_borromeanBraid]; simp [eval₂_T, eval₂_C]

private theorem coeff_reducedHomfly_borromeanBraid (K : Type*) [Field K] (j : ℤ) :
    (borromeanBraid.reducedHomfly K).coeff j =
      (if 0 = j then T 4 + 2 * T 2 - 2 * T (-2) else 0) +
        (if 2 = j then -T 2 + T (-2) else 0) + (if -2 = j then -T 2 + T (-2) else 0) := by
  have hexp : borromeanBraid.reducedHomfly K =
      C (T 4 + 2 * T 2 - 2 * T (-2)) + C (-T 2 + T (-2)) * T 2 + C (-T 2 + T (-2)) * T (-2) := by
    have hsq : (T 1 - T (-1) : LaurentPolynomial (LaurentPolynomial K)) ^ 2 =
        T 2 - 2 + T (-2) := by simp only [sq, sub_mul, mul_sub, ← T_add]; norm_num; ring
    have hc2 : (2 : LaurentPolynomial (LaurentPolynomial K)) = C 2 := rfl
    rw [reducedHomfly_borromeanBraid, hsq, hc2]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]; ring
  rw [hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, C_apply, coeff_C_mul, coeff_C_mul, T_apply, T_apply]
  by_cases h0 : j = 0 <;> simp [h0, eq_comm]

/-- **Minimum HOMFLY $a$-exponent of `borromeanBraid`** over every field `K`. -/
@[simp] theorem homflyMinExp_borromeanBraid (K : Type*) [Field K] :
    homflyMinExp K borromeanBraid = -2 := by
  rw [homflyMinExp_eq_iff]; refine ⟨fun h0 ↦ ?_, fun k hk ↦ ?_⟩
  · have hc := congrArg (fun p : LaurentPolynomial K ↦ p.coeff (-2)) h0
    rw [coeff_reducedHomfly_borromeanBraid] at hc; norm_num [T_apply] at hc
  · rw [coeff_reducedHomfly_borromeanBraid]
    split_ifs <;> [omega; omega; omega; omega; omega; omega; omega; simp]

/-- **Maximum HOMFLY $a$-exponent of `borromeanBraid`** over every field `K`. -/
@[simp] theorem homflyMaxExp_borromeanBraid (K : Type*) [Field K] :
    homflyMaxExp K borromeanBraid = 2 := by
  rw [homflyMaxExp_eq_iff]; refine ⟨fun h0 ↦ ?_, fun k hk ↦ ?_⟩
  · have hc := congrArg (fun p : LaurentPolynomial K ↦ p.coeff (-2)) h0
    rw [coeff_reducedHomfly_borromeanBraid] at hc; norm_num [T_apply] at hc
  · rw [coeff_reducedHomfly_borromeanBraid]
    split_ifs <;> [omega; omega; omega; omega; omega; omega; omega; simp]

/-- **HOMFLY $a$-spread of `borromeanBraid`** over every field `K`. -/
@[simp] theorem homflySpread_borromeanBraid (K : Type*) [Field K] :
    homflySpread K borromeanBraid = 4 := by
  rw [homflySpread_def, homflyMaxExp_borromeanBraid, homflyMinExp_borromeanBraid]; rfl

/-- `borromeanBraid` is not Markov equivalent to `(twoStrand 2).disjointUnion ⟨0, 1⟩`. -/
theorem not_markovEquiv_borromeanBraid_hopf_disjointUnion_unknot :
    ¬ MarkovEquiv borromeanBraid ((twoStrand 2).disjointUnion ⟨0, 1⟩) :=
  not_markovEquiv_disjointUnion_of_conwayPolynomial_ne_zero
    (by rw [conwayPolynomial_borromeanBraid]; exact pow_ne_zero 4 Polynomial.X_ne_zero) _ _

/-- `borromeanBraid` is not Markov equivalent to `(twoStrand (-2)).disjointUnion ⟨0, 1⟩`. -/
theorem not_markovEquiv_borromeanBraid_neg_hopf_disjointUnion_unknot :
    ¬ MarkovEquiv borromeanBraid ((twoStrand (-2)).disjointUnion ⟨0, 1⟩) :=
  not_markovEquiv_disjointUnion_of_conwayPolynomial_ne_zero
    (by rw [conwayPolynomial_borromeanBraid]; exact pow_ne_zero 4 Polynomial.X_ne_zero) _ _

end BorromeanAndConway

end MarkovBraid

namespace MarkovQuotient

open TauCeti TauCeti.MarkovQuotient PaperLib PaperLib.MarkovQuotient

/-- In `MarkovQuotient`, `[twoStrand m] = [twoStrand m']` iff $m = m'$ or $m, m' \in \{1, -1\}$. -/
theorem toMarkovQuotient_twoStrand_eq_iff (m m' : ℤ) :
    PaperLib.MarkovBraid.toMarkovQuotient (TauCeti.MarkovBraid.twoStrand m) =
      PaperLib.MarkovBraid.toMarkovQuotient (TauCeti.MarkovBraid.twoStrand m') ↔
      m = m' ∨ ((m = 1 ∨ m = -1) ∧ (m' = 1 ∨ m' = -1)) := by
  rw [PaperLib.MarkovBraid.toMarkovQuotient_eq_iff, MarkovBraid.markovEquiv_twoStrand_iff]

/-- In `MarkovQuotient`, any `[β]` with `β.conwayPolynomial ≠ 0` is indecomposable under semigroup
multiplication: `toMarkovQuotient β ≠ q₁ * q₂` for all `q₁, q₂ : MarkovQuotient`. -/
theorem ne_mul_of_conwayPolynomial_ne_zero {β : MarkovBraid} (hβ : β.conwayPolynomial ≠ 0)
    (q₁ q₂ : MarkovQuotient) : PaperLib.MarkovBraid.toMarkovQuotient β ≠ q₁ * q₂ :=
  Quotient.inductionOn₂ q₁ q₂ fun β₁ β₂ h ↦ by
    change PaperLib.MarkovBraid.toMarkovQuotient β =
      PaperLib.MarkovBraid.toMarkovQuotient β₁ * PaperLib.MarkovBraid.toMarkovQuotient β₂ at h
    rw [mul_toMarkovQuotient, PaperLib.MarkovBraid.toMarkovQuotient_eq_iff] at h
    exact MarkovBraid.not_markovEquiv_disjointUnion_of_conwayPolynomial_ne_zero hβ β₁ β₂ h

end MarkovQuotient
