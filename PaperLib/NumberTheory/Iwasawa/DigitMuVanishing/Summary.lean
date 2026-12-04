module

public import PaperLib.NumberTheory.Iwasawa.WeylTorusEquidistribution.Summary
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.TeichmullerSpan
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.LevelCriterion
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.HalfSystemJump
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.DyadicStickelberger

import TauCeti.RingTheory.QuotSMulTop

/-!
# The Ferrero–Washington Theorem: Joint $p$-Adic Digit Normality and Vanishing of $\mu_p$

This headline synthesis module completes the proof of the Ferrero–Washington theorem (B. Ferrero
and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number fields*, Ann. of
Math. (2) **109** (1979), 377–395, L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed.,
GTM 83, Springer, 1997, §7.5), uniting multi-dimensional torus equidistribution and joint $p$-adic
normality (`WeylTorusEquidistribution`, following H. Weyl, *Math. Ann.* **77** (1916), 313–352, and
L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, Wiley-Interscience, 1974) with
free $\mathbb{Z}$-basis extraction on half-system Teichmüller lifts (`TeichmullerSpan`),
Washington's Lemma 7.11 and Iwasawa coinvariant growth bridges (`LevelCriterion`), odd-prime
single-flip jump formulas (`HalfSystemJump`), and dyadic Stickelberger series
(`DyadicStickelberger`). Every theorem is proved unconditionally under standard Lean axioms.

## Main mathematical results

1. **Unconditional Half-System Single-Flip Existence (`p ≠ 2`)**:
   `exists_unit_normal_teichmuller_intBasis`, `exists_halfSystem_sectorFloorCRT_single_flip`, and
   `exists_halfSystem_single_flip` produce `η : ℤ_[p]ˣ` and positive levels `1 ≤ n₀, n₁` across
   which `(M * (η * ω_p(a₀)).appr (n + 1)) / p ^ (n + 1)` jumps from `0` to `1` while every other
   half-system branch `a ≠ a₀` retains a common sector index `k a < M` at both levels.
2. **Odd-Prime Ferrero–Washington Vanishing (`p ≥ 3`, Prime and Composite Conductors)**:
   `muInvariant_regularizerSeries_eq_zero_of_two_le` (`μ(R_c) = 0` for all `c ≥ 2`) and
   `regularizerSeries_mul_stickelbergerSeries_conductor_prime_comm` combine with single-flip jump
   evaluations at `M = 2` and `M = d ≥ 2` to prove `muInvariant_stickelbergerSeries_conductor_prime`
   and `muInvariant_unregStickelbergerSeries_eq_zero` /
   `muInvariant_stickelbergerSeries_composite_eq_zero`.
3. **All-Prime Synthesis (`p = 2` and `p ≥ 3`) and Purely Linear Cyclotomic Growth**:
   `primeConductorStickelbergerSeries` and `compositeUnregStickelbergerSeries` unify `p = 2` and
   `p ≥ 3`, proving `muInvariant = 0` for every prime `p`, cyclic and multi-character product
   Iwasawa module vanishing, and purely linear `nuSeries` / `omegaSeries` coinvariant growth.
4. **Explicit Multi-Prime Witnesses (`p = 2, 3, 5, 7`) and Sharpness Counterexamples**:
   Concrete `ℤ_[p]` witnesses across conductors `4, 12, 3, 5, 20, 7` (including the `p = 7`
   Eisenstein rank-drop `1 + ω_7(2) - ω_7(3) = 0`, `finrank = 2 < 3`), together with sharpness
   counterexamples for even characters, `c = 1`, dyadic `c = 5`, and vertical `C p * (1 + X)`.
-/

@[expose] public section

open IsLocalRing PowerSeries
open scoped Iwasawa.WeylTorusEquidistribution

namespace Iwasawa.DigitMuVanishing

/-! ### 1. Unconditional Half-System Single-Flip Existence via Joint $p$-Adic Normality -/

section HalfSystemSingleFlip

private lemma mul_sum_zsmul_padicInt {p r : ℕ} [Fact p.Prime] (u : ℤ_[p])
    (v : Fin r → ℤ) (β : Fin r → ℤ_[p]) :
    u * (∑ j : Fin r, v j • β j) = ∑ j : Fin r, v j • (u * β j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]

/-- **Jointly $p$-adic normal Teichmüller $\mathbb{Z}$-basis theorem** (Ferrero and Washington
1979, §2, Washington GTM 83, §7.5): for every odd prime `p ≠ 2`, there exist `1 ≤ r ≤ (p - 1) / 2`,
a $\mathbb{Z}$-linearly independent `β : Fin r → ℤ_[p]`, `coord : (ZMod p)ˣ → Fin r → ℤ`, and
`η : ℤ_[p]ˣ` such that `fun j ↦ (η : ℤ_[p]) * β j` is jointly $p$-adic normal,
`ω_p(a) = ∑ j, coord a j • β j` on `halfSystem p`, and each `![η * ω_p(a)]` is $p$-adic normal. -/
theorem exists_unit_normal_teichmuller_intBasis {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (r : ℕ) (β : Fin r → ℤ_[p]) (coord : (ZMod p)ˣ → Fin r → ℤ) (η : ℤ_[p]ˣ),
      1 ≤ r ∧ r ≤ (p - 1) / 2 ∧
      WeylTorusEquidistribution.IsJointlyPadicNormal p (fun j ↦ (η : ℤ_[p]) * β j) ∧
      (∀ a ∈ halfSystem p, (teichmullerPadic p a : ℤ_[p]) = ∑ j, coord a j • β j) ∧
      (∀ a ∈ halfSystem p, WeylTorusEquidistribution.IsJointlyPadicNormal p
        ![((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p])]) := by
  obtain ⟨r, β, coord, hr_le, hβ, -, hexp⟩ := exists_intBasis_span_of_finset_padicInt p
    (halfSystem p) (fun a : (ZMod p)ˣ ↦ (teichmullerPadic p a : ℤ_[p]))
  have hr_pos : 1 ≤ r := pos_rank_of_halfSystem_teichmuller_expansion hp2 hexp
  have hr_half : r ≤ (p - 1) / 2 := by rwa [card_halfSystem] at hr_le
  obtain ⟨η, hη⟩ := WeylTorusEquidistribution.exists_unit_multiple_isJointlyPadicNormal p β hβ
  refine ⟨r, β, coord, η, hr_pos, hr_half, hη, hexp, fun a ha ↦ ?_⟩
  have hcoord_ne : coord a ≠ 0 := fun h0 ↦ coe_teichmullerPadic_ne_zero a (by
    rw [hexp a ha, h0]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero])
  let A : Fin 1 → Fin r → ℤ := fun _ ↦ coord a
  have hA_ker : ∀ m : Fin 1 → ℤ, (fun j : Fin r ↦ ∑ i : Fin 1, m i * A i j) = 0 → m = 0 := by
    intro m hm0
    rcases Function.ne_iff.mp hcoord_ne with ⟨j₀, hj₀⟩
    have hj := congrFun hm0 j₀
    rw [Fin.sum_univ_one] at hj
    change m 0 * coord a j₀ = 0 at hj
    have hm0_zero : m 0 = 0 := (mul_eq_zero.mp hj).resolve_right hj₀
    ext i
    exact Subsingleton.elim i 0 ▸ hm0_zero
  have hmap := hη.map_intMatrix A hA_ker
  have heq : (fun i : Fin 1 ↦ ∑ j : Fin r, A i j • ((η : ℤ_[p]) * β j)) =
      ![((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p])] := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change (∑ j : Fin r, coord a j • ((η : ℤ_[p]) * β j)) =
      ((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p])
    rw [← mul_sum_zsmul_padicInt, ← hexp a ha, Units.val_mul]
  rwa [heq] at hmap

/-- Simultaneous irrationality over `ℚ` of `η * ω_p(a)` across `a ∈ halfSystem p` (`p ≠ 2`). -/
theorem exists_unit_halfSystem_irrational {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ η : ℤ_[p]ˣ, ∀ a ∈ halfSystem p,
      (((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) ∉
        Set.range (Rat.cast : ℚ → ℚ_[p]) := by
  obtain ⟨_, _, _, η, _, _, _, _, hbranch⟩ := exists_unit_normal_teichmuller_intBasis hp2
  exact ⟨η, fun a ha ↦ (hbranch a ha).coe_notMem_range_ratCast⟩

/-- **Unconditional half-system discrete $M$-sector and CRT single-flip theorem** (Ferrero and
Washington 1979, §2, Washington GTM 83, §7.5): for `p ≠ 2`, `M ≥ 2`, and `a₀ ∈ halfSystem p`, there
exist `η : ℤ_[p]ˣ`, `1 ≤ n₀, n₁`, and `k : (ZMod p)ˣ → ℕ` (`k a < M` for `a ≠ a₀`) such that
`η * ω_p(a₀)` flips from discrete $M$-sector `0` at `n₀` to `1` at `n₁` while every other branch
`a ∈ halfSystem p` retains `HasPadicSectorFloorCRT` of index `k a` at both `n₀` and `n₁`. -/
theorem exists_halfSystem_sectorFloorCRT_single_flip {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {M : ℕ} (hM : 2 ≤ M) {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p) :
    ∃ (η : ℤ_[p]ˣ) (n₀ n₁ : ℕ) (k : (ZMod p)ˣ → ℕ),
      1 ≤ n₀ ∧ 1 ≤ n₁ ∧ (∀ a ∈ halfSystem p, a ≠ a₀ → k a < M) ∧
      WeylTorusEquidistribution.HasPadicSectorFloorCRT p M 0
        ((η * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]) n₀ ∧
      WeylTorusEquidistribution.HasPadicSectorFloorCRT p M 1
        ((η * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]) n₁ ∧
      (∀ a ∈ halfSystem p, a ≠ a₀ →
        WeylTorusEquidistribution.HasPadicSectorFloorCRT p M (k a)
          ((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]) n₀ ∧
        WeylTorusEquidistribution.HasPadicSectorFloorCRT p M (k a)
          ((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]) n₁) := by
  obtain ⟨r, β, coord, hβ, hexp, hne0, hnc⟩ := exists_halfSystem_teichmuller_intBasis p hp2
  obtain ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha₀_0, ha₀_1, hrest⟩ :=
    WeylTorusEquidistribution.exists_unit_and_levels_sector_wall_crossing p hM (halfSystem p) ha₀
      β hβ coord (hne0 a₀ ha₀) (fun a ha hne ↦ hnc a ha a₀ ha₀ hne)
  rw [← hexp a₀ ha₀, ← Units.val_mul] at ha₀_0 ha₀_1
  refine ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha₀_0, ha₀_1, fun a ha hne ↦ ?_⟩
  obtain ⟨h0, h1⟩ := hrest a ha hne
  rw [← hexp a ha, ← Units.val_mul] at h0 h1
  exact ⟨h0, h1⟩

/-- **Unconditional half-system natural-number floor single-flip theorem** (Ferrero and Washington
1979, §2, Washington GTM 83, §7.5): `(M * (η * ω_p(a₀)).appr (n + 1)) / p ^ (n + 1)` jumps from `0`
at `n₀` to `1` at `n₁` while every other branch `a ∈ halfSystem p` (`a ≠ a₀`) equals `k a < M` at
both levels. -/
theorem exists_halfSystem_single_flip {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {M : ℕ} (hM : 2 ≤ M) {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p) :
    ∃ (η : ℤ_[p]ˣ) (n₀ n₁ : ℕ) (k : (ZMod p)ˣ → ℕ),
      1 ≤ n₀ ∧ 1 ≤ n₁ ∧ (∀ a ∈ halfSystem p, a ≠ a₀ → k a < M) ∧
      (M * ((η * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0 ∧
      (M * ((η * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1 ∧
      (∀ a ∈ halfSystem p, a ≠ a₀ →
        (M * ((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = k a ∧
          (M * ((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) =
            k a) := by
  obtain ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha₀_0, ha₀_1, hrest⟩ :=
    exists_halfSystem_sectorFloorCRT_single_flip hp2 hM ha₀
  exact ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha₀_0.1, ha₀_1.1,
    fun a ha hne ↦ ⟨(hrest a ha hne).1.1, (hrest a ha hne).2.1⟩⟩

/-- Direct cross-level floor-equality projection of `exists_halfSystem_single_flip`. -/
theorem exists_halfSystem_single_flip_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {M : ℕ} (hM : 2 ≤ M) {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p) :
    ∃ (η : ℤ_[p]ˣ) (n₀ n₁ : ℕ),
      1 ≤ n₀ ∧ 1 ≤ n₁ ∧
      (M * ((η * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0 ∧
      (M * ((η * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1 ∧
      (∀ a ∈ halfSystem p, a ≠ a₀ →
        (M * ((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) =
          (M * ((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1)) := by
  obtain ⟨η, n₀, n₁, _, hn₀, hn₁, _, h0, h1, hrest⟩ := exists_halfSystem_single_flip hp2 hM ha₀
  exact ⟨η, n₀, n₁, hn₀, hn₁, h0, h1,
    fun a ha hne ↦ (hrest a ha hne).1.trans (hrest a ha hne).2.symm⟩

/-- Canonical specialization of `exists_halfSystem_single_flip` at `a₀ = 1 ∈ halfSystem p`. -/
theorem exists_halfSystem_single_flip_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ (η : ℤ_[p]ˣ) (n₀ n₁ : ℕ) (k : (ZMod p)ˣ → ℕ),
      1 ≤ n₀ ∧ 1 ≤ n₁ ∧ (∀ a ∈ halfSystem p, a ≠ 1 → k a < M) ∧
      (M * (η : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = 0 ∧
      (M * (η : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) = 1 ∧
      (∀ a ∈ halfSystem p, a ≠ 1 →
        (M * ((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) = k a ∧
          (M * ((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1) =
            k a) := by
  obtain ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, h0, h1, hrest⟩ :=
    exists_halfSystem_single_flip hp2 hM (one_mem_halfSystem hp2)
  rw [map_one, mul_one] at h0 h1
  exact ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, h0, h1, hrest⟩

end HalfSystemSingleFlip

/-! ### 2. Odd-Prime Ferrero–Washington Theorem (`p ≥ 3`, Prime and Composite Conductors) -/

private lemma regularizerLevel_eq {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {O : Type*} [CommRing O]
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) :
    regularizerLevel hp2 χ hc n =
      1 - MonoidAlgebra.single (diamondProj hp2 n (ZMod.unitOfCoprime c (hc.pow_right (n + 1))))
        ((c : O) * χ (c : ZMod (d * p))) :=
  rfl

section OddPrimeFerreroWashington

private lemma ne_zero_of_muInvariant_eq_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {F : O⟦X⟧} (hμ : F.muInvariant = 0) : F ≠ 0 := by
  intro h0
  rw [h0, PowerSeries.muInvariant_zero] at hμ
  exact WithTop.top_ne_zero hμ

/-- For `p ≠ 2` and `c ≥ 2` coprime to `p`, at `n = c ^ (p - 1)` the diamond projection of `c`
modulo `p ^ (n + 1)` is nontrivial (`≠ 1`). -/
theorem diamondProj_unitOfCoprime_ne_one_of_two_le {p c : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hc : Nat.Coprime c p) (hc2 : 2 ≤ c) :
    diamondProj hp2 (c ^ (p - 1))
      (ZMod.unitOfCoprime c (hc.pow_right (c ^ (p - 1) + 1))) ≠ 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have h2le : 2 ≤ p := hp_prime.two_le
    omega
  set n : ℕ := c ^ (p - 1)
  set P : ℕ := p ^ (n + 1)
  have : NeZero P := ⟨(pow_pos hp_prime.pos (n + 1)).ne'⟩
  set uc : (ZMod P)ˣ := ZMod.unitOfCoprime c (hc.pow_right (n + 1))
  intro hproj
  have hproj1 : diamondProj hp2 n uc = diamondProj hp2 n (unitModPow p (n + 1) 1) := by
    rw [hproj, map_one, map_one]
  obtain ⟨a, ha, -⟩ := (diamondProj_eq_iff_existsUnique_teichmuller hp2 n 1 uc).mp hproj1
  have hpow : uc ^ (p - 1) = 1 := by
    rw [ha, one_mul, ← map_pow, teichmullerPadic_pow_sub_one, map_one]
  have hn_lt_P : n < P := (Nat.lt_succ_self n).trans (Nat.lt_pow_self hp_prime.one_lt)
  have h1_lt_P : 1 < P := Nat.one_lt_pow (Nat.succ_ne_zero n) hp_prime.one_lt
  have hval_lhs : (((uc ^ (p - 1) : (ZMod P)ˣ) : ZMod P)).val = n := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
      ZMod.val_natCast_of_lt hn_lt_P]
  have hval_rhs : (((1 : (ZMod P)ˣ) : ZMod P)).val = 1 := by
    rw [Units.val_one, ← Nat.cast_one, ZMod.val_natCast_of_lt h1_lt_P]
  have hn_eq_1 : n = 1 := by rw [← hval_lhs, hpow, hval_rhs]
  have hn_gt_1 : 1 < n := Nat.one_lt_pow (by omega : p - 1 ≠ 0) (by omega : 1 < c)
  omega

/-- **Universal regularizer $\mu = 0$ theorem (`c ≥ 2`)**: over any complete DVR `O` with
`(p : O) ∈ maximalIdeal O` (`p ≠ 2`), `(regularizerSeries hp2 hp χ hc).muInvariant = 0` for every
`c ≥ 2` coprime to `p`. -/
theorem muInvariant_regularizerSeries_eq_zero_of_two_le {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (hc2 : 2 ≤ c) :
    (regularizerSeries hp2 hp χ hc).muInvariant = 0 := by
  set n : ℕ := c ^ (p - 1)
  have hne := diamondProj_unitOfCoprime_ne_one_of_two_le hp2 hc hc2
  refine muInvariant_eq_zero_of_coeff_levelCoordinate_notMem_maximalIdeal hp (n := n) (g := 1) ?_
  rw [levelCoordinate_regularizerSeries, regularizerLevel_eq, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, sub_zero]
  exact fun h1 ↦ (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- For every `c ≥ 2` coprime to `p ≠ 2`, `regularizerSeries hp2 hp χ hc ≠ 0`. -/
theorem regularizerSeries_ne_zero_of_two_le {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (hc2 : 2 ≤ c) :
    regularizerSeries hp2 hp χ hc ≠ 0 :=
  ne_zero_of_muInvariant_eq_zero (muInvariant_regularizerSeries_eq_zero_of_two_le hp2 hp χ hc hc2)

/-- Unit-sum representation of `stickelbergerLevel` at prime conductor `1 * p`. -/
theorem stickelbergerLevel_conductor_prime_eq_sum_units {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (1 * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) :
    stickelbergerLevel hp2 hp χ hc n =
      ∑ u : (ZMod (p ^ (n + 1)))ˣ,
        MonoidAlgebra.single
          (diamondProj hp2 n (ZMod.unitOfCoprime c (hc.pow_right (n + 1)) * u))
          (χ ((c * (u : ZMod (p ^ (n + 1))).val : ℕ) : ZMod (1 * p)) *
            regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (1 * p ^ (n + 1)) c
              (((u : ZMod (p ^ (n + 1))).val : ℕ) : ZMod (1 * p ^ (n + 1)))) := by
  set P : ℕ := p ^ (n + 1)
  have hP_pos : 0 < P := pow_pos (Fact.out : p.Prime).pos (n + 1)
  have : NeZero P := ⟨hP_pos.ne'⟩
  have : NeZero (1 * P) := ⟨Nat.mul_ne_zero one_ne_zero hP_pos.ne'⟩
  have hcop_u (u : (ZMod P)ˣ) : (((u : ZMod P).val : ℕ) : ZMod (1 * P)).val.Coprime p := by
    rw [ZMod.val_natCast_of_lt ((u : ZMod P).val_lt.trans_eq (one_mul P).symm)]
    exact (Nat.coprime_pow_right_iff (Nat.succ_pos n) _ p).mp
      ((ZMod.isUnit_iff_coprime _ P).mp (by
        rw [ZMod.natCast_zmod_val]
        exact u.isUnit))
  rw [stickelbergerLevel_def]
  symm
  refine Finset.sum_nbij'
    (fun u ↦ ⟨(((u : ZMod P).val : ℕ) : ZMod (1 * P)), hcop_u u⟩)
    (fun z ↦ ZMod.unitOfCoprime z.1.val (z.2.pow_right (n + 1)))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun u _ ↦ ?_) (fun z _ ↦ ?_) (fun u _ ↦ ?_)
  · ext
    rw [ZMod.coe_unitOfCoprime,
      ZMod.val_natCast_of_lt ((u : ZMod P).val_lt.trans_eq (one_mul P).symm),
      ZMod.natCast_zmod_val]
  · apply Subtype.ext
    change ((((ZMod.unitOfCoprime z.1.val (z.2.pow_right (n + 1)) : (ZMod P)ˣ) : ZMod P).val :
      ℕ) : ZMod (1 * P)) = z.1
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (z.1.val_lt.trans_eq (one_mul P)),
      ZMod.natCast_zmod_val]
  · have hlt : (u : ZMod P).val < 1 * P := (u : ZMod P).val_lt.trans_eq (one_mul P).symm
    have hmul_eq : ZMod.unitOfCoprime c (hc.pow_right (n + 1)) * u =
        mulUnitModPow hc n (((u : ZMod P).val : ℕ) : ZMod (1 * P)) (hcop_u u) := by
      ext
      rw [Units.val_mul, coe_mulUnitModPow, ZMod.coe_unitOfCoprime,
        ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
    rw [hmul_eq]
    congr 2
    rw [ZMod.val_natCast_of_lt hlt]

private lemma reg_cross_step_conductor_prime {P : ℕ} [NeZero P] {O : Type*} [CommRing O]
    (h2 : IsUnit (2 : O)) (c c' : ℕ) (u : (ZMod P)ˣ) (uc : (ZMod P)ˣ) (huc : (uc : ZMod P) = c)
    (uc' : (ZMod P)ˣ) (huc' : (uc' : ZMod P) = c') :
    regBernoulliWeight O h2 (1 * P) c ((((uc' * u : (ZMod P)ˣ) : ZMod P).val : ℕ) : ZMod (1 * P)) -
        (c' : O) * regBernoulliWeight O h2 (1 * P) c (((u : ZMod P).val : ℕ) : ZMod (1 * P)) =
      regBernoulliWeight O h2 (1 * P) c'
          ((((uc * u : (ZMod P)ˣ) : ZMod P).val : ℕ) : ZMod (1 * P)) -
        (c : O) * regBernoulliWeight O h2 (1 * P) c' (((u : ZMod P).val : ℕ) : ZMod (1 * P)) := by
  have hP_pos : 0 < P := NeZero.pos P
  have : NeZero (1 * P) := ⟨Nat.mul_ne_zero one_ne_zero hP_pos.ne'⟩
  set z : ℕ := (u : ZMod P).val
  have hval (m : ℕ) (um : (ZMod P)ˣ) (hum : (um : ZMod P) = m) :
      ((um * u : (ZMod P)ˣ) : ZMod P).val = (m * z) % P := by
    have h1 : ((um * u : (ZMod P)ˣ) : ZMod P) = ((m * z : ℕ) : ZMod P) := by
      rw [Units.val_mul, hum, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact (congrArg ZMod.val h1).trans (ZMod.val_natCast (n := P) (m * z))
  have hdiv (a b : ℕ) : (a * (b * z)) / P = (a * ((b * z) % P)) / P + a * ((b * z) / P) := by
    have heucl : b * z = (b * z) % P + P * ((b * z) / P) := by
      linarith [Nat.div_add_mod (b * z) P]
    have hmul : a * (b * z) = a * ((b * z) % P) + (a * ((b * z) / P)) * P := by
      nth_rw 1 [heucl]
      ring
    rw [hmul, Nat.add_mul_div_right _ _ hP_pos]
  have hnat_eq : (c * ((c' * z) % P)) / P + c * ((c' * z) / P) =
      (c' * ((c * z) % P)) / P + c' * ((c * z) / P) := by
    rw [← hdiv c c', ← hdiv c' c, Nat.mul_left_comm]
  have hcast :
      (((c * ((c' * z) % P)) / P : ℕ) : O) + (c : O) * (((c' * z) / P : ℕ) : O) =
        (((c' * ((c * z) % P)) / P : ℕ) : O) + (c' : O) * (((c * z) / P : ℕ) : O) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := O)) hnat_eq
  have hz_lt : z < 1 * P := (u : ZMod P).val_lt.trans_eq (one_mul P).symm
  have hr_lt (m : ℕ) : (m * z) % P < 1 * P := (Nat.mod_lt _ hP_pos).trans_eq (one_mul P).symm
  apply h2.mul_left_cancel
  rw [mul_sub, mul_sub, two_mul_regBernoulliWeight, ← mul_assoc (2 : O) (c' : O),
    mul_comm (2 : O) (c' : O), mul_assoc (c' : O), two_mul_regBernoulliWeight,
    two_mul_regBernoulliWeight, ← mul_assoc (2 : O) (c : O), mul_comm (2 : O) (c : O),
    mul_assoc (c : O), two_mul_regBernoulliWeight, hval c uc huc, hval c' uc' huc',
    ZMod.val_natCast_of_lt (hr_lt c'), ZMod.val_natCast_of_lt hz_lt,
    ZMod.val_natCast_of_lt (hr_lt c), one_mul P]
  linear_combination -2 * hcast

private lemma regularizerLevel_mul_stickelbergerLevel_expand {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (1 * p)) O) {c c' : ℕ} (hc : Nat.Coprime c p) (hc' : Nat.Coprime c' p)
    (n : ℕ) :
    regularizerLevel hp2 χ hc' n * stickelbergerLevel hp2 hp χ hc n =
      ∑ w : (ZMod (p ^ (n + 1)))ˣ,
        MonoidAlgebra.single
          (diamondProj hp2 n (ZMod.unitOfCoprime c (hc.pow_right (n + 1)) *
            (ZMod.unitOfCoprime c' (hc'.pow_right (n + 1)) * w)))
          (χ ((c * c' * (w : ZMod (p ^ (n + 1))).val : ℕ) : ZMod (1 * p)) *
            (regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (1 * p ^ (n + 1)) c
                (((((ZMod.unitOfCoprime c' (hc'.pow_right (n + 1)) * w :
                  (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))).val : ℕ) :
                    ZMod (1 * p ^ (n + 1)))) -
              (c' : O) *
                regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (1 * p ^ (n + 1)) c
                  (((w : ZMod (p ^ (n + 1))).val : ℕ) : ZMod (1 * p ^ (n + 1))))) := by
  set P : ℕ := p ^ (n + 1)
  have : NeZero P := ⟨(pow_pos (Fact.out : p.Prime).pos (n + 1)).ne'⟩
  set h2 := isUnit_two_of_mem_maximalIdeal hp2 hp
  set uc : (ZMod P)ˣ := ZMod.unitOfCoprime c (hc.pow_right (n + 1))
  set uc' : (ZMod P)ˣ := ZMod.unitOfCoprime c' (hc'.pow_right (n + 1))
  rw [stickelbergerLevel_conductor_prime_eq_sum_units hp2 hp χ hc n,
    regularizerLevel_eq hp2 χ hc' n, sub_mul, one_mul, Finset.mul_sum]
  have hshift :
      ∑ u : (ZMod P)ˣ, MonoidAlgebra.single (diamondProj hp2 n (uc * u))
          (χ ((c * (u : ZMod P).val : ℕ) : ZMod (1 * p)) *
            regBernoulliWeight O h2 (1 * P) c (((u : ZMod P).val : ℕ) : ZMod (1 * P))) =
        ∑ w : (ZMod P)ˣ, MonoidAlgebra.single (diamondProj hp2 n (uc * (uc' * w)))
          (χ ((c * ((uc' * w : (ZMod P)ˣ) : ZMod P).val : ℕ) : ZMod (1 * p)) *
            regBernoulliWeight O h2 (1 * P) c
              ((((uc' * w : (ZMod P)ˣ) : ZMod P).val : ℕ) : ZMod (1 * P))) :=
    (Fintype.sum_bijective (fun w ↦ uc' * w) (Group.mulLeft_bijective uc') _ _ fun _ ↦ rfl).symm
  rw [hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [MonoidAlgebra.single_mul_single, ← map_mul (diamondProj hp2 n), mul_left_comm uc' uc w,
    ← MonoidAlgebra.single_sub]
  congr 1
  have hmod_P : ((uc' * w : (ZMod P)ˣ) : ZMod P).val = (c' * (w : ZMod P).val) % P := by
    have h1 : ((uc' * w : (ZMod P)ˣ) : ZMod P) = ((c' * (w : ZMod P).val : ℕ) : ZMod P) := by
      rw [Units.val_mul, ZMod.coe_unitOfCoprime, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact (congrArg ZMod.val h1).trans (ZMod.val_natCast (n := P) (c' * (w : ZMod P).val))
  have hchar1 : χ ((c * ((uc' * w : (ZMod P)ˣ) : ZMod P).val : ℕ) : ZMod (1 * p)) =
      χ ((c * c' * (w : ZMod P).val : ℕ) : ZMod (1 * p)) := by
    rw [hmod_P]
    have hdvd : 1 * p ∣ P := (one_mul p).symm ▸ dvd_pow_self p (Nat.succ_ne_zero n)
    have hcast : (((c' * (w : ZMod P).val) % P : ℕ) : ZMod (1 * p)) =
        ((c' * (w : ZMod P).val : ℕ) : ZMod (1 * p)) := by
      simpa only [map_natCast] using
        congrArg (ZMod.castHom hdvd (ZMod (1 * p))) (ZMod.natCast_mod (c' * (w : ZMod P).val) P)
    rw [Nat.cast_mul, hcast, ← Nat.cast_mul, Nat.mul_assoc]
  have hchar2 : χ (c' : ZMod (1 * p)) * χ ((c * (w : ZMod P).val : ℕ) : ZMod (1 * p)) =
      χ ((c * c' * (w : ZMod P).val : ℕ) : ZMod (1 * p)) := by
    rw [← map_mul, ← Nat.cast_mul, Nat.mul_left_comm c' c, Nat.mul_assoc]
  rw [hchar1]
  linear_combination
    -(c' : O) * regBernoulliWeight O h2 (1 * P) c (((w : ZMod P).val : ℕ) : ZMod (1 * P)) * hchar2

/-- **Levelwise Kubota–Leopoldt cross-regularizer symmetry** at prime conductor `1 * p`. -/
theorem regularizerLevel_mul_stickelbergerLevel_conductor_prime_comm
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {O : Type*} [CommRing O] [IsLocalRing O]
    (hp : (p : O) ∈ maximalIdeal O) (χ : MulChar (ZMod (1 * p)) O)
    {c c' : ℕ} (hc : Nat.Coprime c p) (hc' : Nat.Coprime c' p) (n : ℕ) :
    regularizerLevel hp2 χ hc' n * stickelbergerLevel hp2 hp χ hc n =
      regularizerLevel hp2 χ hc n * stickelbergerLevel hp2 hp χ hc' n := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (Fact.out : p.Prime).ne_zero⟩
  rw [regularizerLevel_mul_stickelbergerLevel_expand hp2 hp χ hc hc' n,
    regularizerLevel_mul_stickelbergerLevel_expand hp2 hp χ hc' hc n]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mul_left_comm (ZMod.unitOfCoprime c' (hc'.pow_right (n + 1)))
    (ZMod.unitOfCoprime c (hc.pow_right (n + 1))) w, Nat.mul_comm c' c]
  congr 2
  exact reg_cross_step_conductor_prime (isUnit_two_of_mem_maximalIdeal hp2 hp) c c' w
    (ZMod.unitOfCoprime c (hc.pow_right (n + 1))) (ZMod.coe_unitOfCoprime _ _)
    (ZMod.unitOfCoprime c' (hc'.pow_right (n + 1))) (ZMod.coe_unitOfCoprime _ _)

/-- **Kubota–Leopoldt cross-regularizer symmetry in `O⟦X⟧`** at prime conductor `1 * p`:
`R_{c'}(χ, X) * F_c(χ, X) = R_c(χ, X) * F_{c'}(χ, X)`. -/
theorem regularizerSeries_mul_stickelbergerSeries_conductor_prime_comm
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (1 * p)) O) {c c' : ℕ} (hc : Nat.Coprime c p) (hc' : Nat.Coprime c' p) :
    regularizerSeries hp2 hp χ hc' * stickelbergerSeries hp2 hp χ hc =
      regularizerSeries hp2 hp χ hc * stickelbergerSeries hp2 hp χ hc' := by
  apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp
  ext n : 1
  simp only [map_mul, TauCeti.Iwasawa.iwasawaCoordinate_apply,
    levelCoordinate_regularizerSeries, levelCoordinate_stickelbergerSeries]
  exact regularizerLevel_mul_stickelbergerLevel_conductor_prime_comm hp2 hp χ hc hc' n

/-- **Odd-Prime Ferrero–Washington Theorem at Prime Conductor `p` (`c = 2`)** (Ferrero and
Washington 1979, Washington GTM 83, §7.5): every odd `χ : MulChar (ZMod (1 * p)) O` satisfies
`μ(F_2(χ, X)) = 0`. -/
theorem muInvariant_stickelbergerSeries_conductor_prime_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1) :
    (stickelbergerSeries hp2 hp χ (coprime_two_of_ne_two hp2)).muInvariant = 0 := by
  obtain ⟨u, n₀, n₁, _, _, h0, h1, hrest⟩ :=
    exists_halfSystem_single_flip_eq hp2 (le_refl 2) (one_mem_halfSystem hp2)
  exact muInvariant_stickelbergerSeries_eq_zero_of_single_flip hp2 hp hχ_odd
    (one_mem_halfSystem hp2) h0 h1 hrest

/-- Non-vanishing of `F_2(χ, X)` at prime conductor `1 * p` for every odd character `χ`. -/
theorem stickelbergerSeries_conductor_prime_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1) :
    stickelbergerSeries hp2 hp χ (coprime_two_of_ne_two hp2) ≠ 0 :=
  ne_zero_of_muInvariant_eq_zero (muInvariant_stickelbergerSeries_conductor_prime_two hp2 hp hχ_odd)

/-- Regularizer-transfer form at prime conductor `1 * p`: whenever `μ(R_c(χ, X)) = 0`, any odd
character `χ` satisfies `μ(F_c(χ, X)) = 0`. -/
theorem muInvariant_stickelbergerSeries_conductor_prime_of_regularizer {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1) {c : ℕ} (hc : Nat.Coprime c p)
    (hμR : (regularizerSeries hp2 hp χ hc).muInvariant = 0) :
    (stickelbergerSeries hp2 hp χ hc).muInvariant = 0 := by
  have hc2 := coprime_two_of_ne_two hp2
  have hcomm := regularizerSeries_mul_stickelbergerSeries_conductor_prime_comm hp2 hp χ hc hc2
  have hprod :
      (regularizerSeries hp2 hp χ hc2 * stickelbergerSeries hp2 hp χ hc).muInvariant = 0 := by
    rw [hcomm, muInvariant_mul_eq_zero_iff]
    exact ⟨hμR, muInvariant_stickelbergerSeries_conductor_prime_two hp2 hp hχ_odd⟩
  exact (muInvariant_mul_eq_zero_iff.mp hprod).2

/-- **Unconditional Odd-Prime Ferrero–Washington Theorem at Prime Conductor `p` (`c ≥ 2`)**:
for every odd `χ` modulo `1 * p` and `c ≥ 2` coprime to `p`, `μ(F_c(χ, X)) = 0`. -/
theorem muInvariant_stickelbergerSeries_conductor_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1)
    {c : ℕ} (hc : Nat.Coprime c p) (hc2 : 2 ≤ c) :
    (stickelbergerSeries hp2 hp χ hc).muInvariant = 0 :=
  muInvariant_stickelbergerSeries_conductor_prime_of_regularizer hp2 hp hχ_odd hc
    (muInvariant_regularizerSeries_eq_zero_of_two_le hp2 hp χ hc hc2)

/-- Non-vanishing of `stickelbergerSeries` at prime conductor `1 * p` for every `c ≥ 2`. -/
theorem stickelbergerSeries_conductor_prime_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1)
    {c : ℕ} (hc : Nat.Coprime c p) (hc2 : 2 ≤ c) :
    stickelbergerSeries hp2 hp χ hc ≠ 0 :=
  ne_zero_of_muInvariant_eq_zero
    (muInvariant_stickelbergerSeries_conductor_prime hp2 hp hχ_odd hc hc2)

/-- Canonical `c = 1 + 1 * p` specialization at prime conductor `1 * p`. -/
theorem muInvariant_stickelbergerSeries_conductor_prime_one_add_mul {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (1 * p)) O} (hχ_odd : χ (-1) = -1) :
    (stickelbergerSeries hp2 hp χ (coprime_one_add_mul_prime 1 p)).muInvariant = 0 := by
  have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact muInvariant_stickelbergerSeries_conductor_prime hp2 hp hχ_odd
    (coprime_one_add_mul_prime 1 p) (by omega)

/-- Whenever `[NeZero d]` and `charModD hd_cop χ ≠ 1`, the tame modulus `d` satisfies `2 ≤ d`. -/
theorem two_le_of_charModD_ne_one {d p : ℕ} [NeZero d] (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1) :
    2 ≤ d := by
  have hd_ne0 : d ≠ 0 := NeZero.ne d
  by_contra hlt
  have hd1 : d = 1 := by omega
  subst hd1
  apply hχd
  refine MulChar.ext fun u ↦ ?_
  rw [Subsingleton.elim u 1, Units.val_one, map_one, map_one]

/-- **Unconditional Unregularized Odd-Prime Ferrero–Washington Theorem at Composite Conductor
`d * p`** (Ferrero and Washington 1979, Washington GTM 83, §7.5): for `[NeZero d]` coprime to `p`,
odd `χ`, and `hχd : charModD hd_cop χ ≠ 1`, `(unregStickelbergerSeries ...).muInvariant = 0`. -/
theorem muInvariant_unregStickelbergerSeries_eq_zero {p d : ℕ} [Fact p.Prime] [NeZero d]
    (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1) :
    (unregStickelbergerSeries hp2 hd_cop hp hχd).muInvariant = 0 := by
  obtain ⟨η', n₀, n₁, _, _, h0, h1, hrest⟩ :=
    exists_halfSystem_single_flip_eq hp2 (two_le_of_charModD_ne_one hd_cop hχd)
      (one_mem_halfSystem hp2)
  exact muInvariant_unregStickelbergerSeries_eq_zero_of_single_flip hp2 hd_cop hp hχ_odd hχd
    (one_mem_halfSystem hp2) h0 h1 hrest

/-- Non-vanishing of `unregStickelbergerSeries` at composite conductor `d * p`. -/
theorem unregStickelbergerSeries_ne_zero {p d : ℕ} [Fact p.Prime] [NeZero d]
    (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1) :
    unregStickelbergerSeries hp2 hd_cop hp hχd ≠ 0 :=
  ne_zero_of_muInvariant_eq_zero
    (muInvariant_unregStickelbergerSeries_eq_zero hp2 hd_cop hp hχ_odd hχd)

/-- Regularizer-transfer form at composite conductor `d * p` when `μ(R_c(χ, X)) = 0`. -/
theorem muInvariant_stickelbergerSeries_composite_of_regularizer {p d : ℕ} [Fact p.Prime]
    [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1)
    {c : ℕ} (hc_dp : Nat.Coprime c (d * p))
    (hμR : (regularizerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2).muInvariant = 0) :
    (stickelbergerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2).muInvariant = 0 := by
  rw [muInvariant_stickelbergerSeries_eq_unreg hp2 hd_cop hp hχd hc_dp hμR]
  exact muInvariant_unregStickelbergerSeries_eq_zero hp2 hd_cop hp hχ_odd hχd

/-- **Unconditional Regularized Odd-Prime Ferrero–Washington Theorem at Composite Conductor
`d * p` (`c ≥ 2`)**: for every `c ≥ 2` with `gcd(c, d * p) = 1`, `μ(F_c(χ, X)) = 0`. -/
theorem muInvariant_stickelbergerSeries_composite_eq_zero {p d : ℕ} [Fact p.Prime] [NeZero d]
    (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1)
    {c : ℕ} (hc_dp : Nat.Coprime c (d * p)) (hc2 : 2 ≤ c) :
    (stickelbergerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2).muInvariant = 0 :=
  muInvariant_stickelbergerSeries_composite_of_regularizer hp2 hd_cop hp hχ_odd hχd hc_dp
    (muInvariant_regularizerSeries_eq_zero_of_two_le hp2 hp χ
      (Nat.coprime_mul_iff_right.mp hc_dp).2 hc2)

/-- Canonical `c = 1 + d * p` specialization of composite-conductor odd-prime Ferrero–Washington. -/
theorem muInvariant_stickelbergerSeries_one_add_mul_prime_eq_zero {p d : ℕ} [Fact p.Prime]
    [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1) (hχd : charModD hd_cop χ ≠ 1) :
    (stickelbergerSeries hp2 hp χ (coprime_one_add_mul_prime d p)).muInvariant = 0 := by
  rw [muInvariant_stickelbergerSeries_one_add_mul_prime_eq_unreg hp2 hd_cop hp hχd]
  exact muInvariant_unregStickelbergerSeries_eq_zero hp2 hd_cop hp hχ_odd hχd

end OddPrimeFerreroWashington

/-! ### 3. Unified All-Prime (`p = 2` and `p ≥ 3`) Synthesis and Cyclotomic Growth -/

section AllPrimeSynthesisAndGrowth

/-- Transport of multiplicative characters along `h : M = N` via `ZMod.ringEquivCongr`. -/
def mulCharZModCongr {M N : ℕ} (h : M = N) {O : Type*} [CommRing O]
    (χ : MulChar (ZMod M) O) : MulChar (ZMod N) O where
  toFun x := χ (ZMod.ringEquivCongr h.symm x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_nonunit' x hx := by
    apply χ.map_nonunit
    intro hu
    apply hx
    have hu' := hu.map (ZMod.ringEquivCongr h.symm).symm
    rwa [RingEquiv.symm_apply_apply] at hu'

/-- `mulCharZModCongr` preserves oddness `χ(-1) = -1`. -/
theorem mulCharZModCongr_neg_one {M N : ℕ} (h : M = N) {O : Type*} [CommRing O]
    {χ : MulChar (ZMod M) O} (hχ : χ (-1) = -1) :
    (mulCharZModCongr h χ) (-1) = -1 := by
  change χ (ZMod.ringEquivCongr h.symm (-1)) = -1
  rw [map_neg, map_one, hχ]

/-- At `rfl : M = M`, `mulCharZModCongr rfl χ = χ`. -/
@[scoped simp]
theorem mulCharZModCongr_rfl {M : ℕ} {O : Type*} [CommRing O] (χ : MulChar (ZMod M) O) :
    mulCharZModCongr rfl χ = χ := by
  ext x
  change χ (ZMod.ringEquivCongr rfl x) = χ x
  rw [ZMod.ringEquivCongr_refl, RingEquiv.refl_apply]

/-- Composition law for `mulCharZModCongr` along `K = M` and `M = N`. -/
@[scoped simp]
theorem mulCharZModCongr_comp {K M N : ℕ} (h₁ : K = M) (h₂ : M = N)
    {O : Type*} [CommRing O] (χ : MulChar (ZMod K) O) :
    mulCharZModCongr h₂ (mulCharZModCongr h₁ χ) = mulCharZModCongr (h₁.trans h₂) χ := by
  subst h₁
  subst h₂
  rw [mulCharZModCongr_rfl, mulCharZModCongr_rfl]

/-- **Canonical all-prime fundamental-conductor Stickelberger power series** in `O⟦X⟧`: equals
`dyadicStickelbergerSeries` (`c = 3`) at `p = 2` and `stickelbergerSeries` (`c = 2`) at `p ≠ 2`. -/
noncomputable def primeConductorStickelbergerSeries (p : ℕ) [Fact p.Prime]
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (if p = 2 then 4 * 1 else 1 * p)) O) (hχ_odd : χ (-1) = -1) : O⟦X⟧ :=
  if hp2 : p = 2 then
    dyadicStickelbergerSeries O (by simpa only [hp2, Nat.cast_two] using hp) 1 odd_one
      (mulCharZModCongr (ite_eq_left hp2) χ) (mulCharZModCongr_neg_one (ite_eq_left hp2) hχ_odd)
      1 (by decide)
  else
    stickelbergerSeries hp2 hp (mulCharZModCongr (ite_eq_right hp2) χ) (coprime_two_of_ne_two hp2)

/-- Producer 1 for `primeConductorStickelbergerSeries`: dyadic branch (`p = 2`, `c = 3`). -/
@[scoped simp]
theorem primeConductorStickelbergerSeries_two {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (4 * 1)) O) (hχ_odd : χ (-1) = -1) :
    primeConductorStickelbergerSeries 2 hp χ hχ_odd =
      dyadicStickelbergerSeries O hp 1 odd_one χ hχ_odd 1 (by decide) := by
  rw [primeConductorStickelbergerSeries, dite_eq_left rfl]
  congr 1

/-- Producer 2 for `primeConductorStickelbergerSeries`: odd-prime branch (`p ≠ 2`, `c = 2`). -/
theorem primeConductorStickelbergerSeries_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (1 * p)) O) (hχ_odd : χ (-1) = -1) :
    primeConductorStickelbergerSeries p hp (mulCharZModCongr (ite_eq_right hp2).symm χ)
        (mulCharZModCongr_neg_one (ite_eq_right hp2).symm hχ_odd) =
      stickelbergerSeries hp2 hp χ (coprime_two_of_ne_two hp2) := by
  rw [primeConductorStickelbergerSeries, dite_eq_right hp2, mulCharZModCongr_comp,
    mulCharZModCongr_rfl]

/-- **Canonical all-prime odd `ℤ_[p]`-valued character** (`dyadicChiFour` at `p = 2`,
`teichmullerMulChar p` at `p ≠ 2`). -/
noncomputable def canonicalPrimeOddChar (p : ℕ) [Fact p.Prime] :
    MulChar (ZMod (if p = 2 then 4 * 1 else 1 * p)) ℤ_[p] :=
  if hp2 : p = 2 then mulCharZModCongr (ite_eq_left hp2).symm (dyadicChiFour ℤ_[p])
  else mulCharZModCongr (ite_eq_right hp2).symm (teichmullerMulChar p)

/-- For every prime `p`, `canonicalPrimeOddChar p` is odd (`χ(-1) = -1`). -/
@[scoped simp]
theorem canonicalPrimeOddChar_neg_one (p : ℕ) [Fact p.Prime] :
    canonicalPrimeOddChar p (-1) = -1 := by
  rw [canonicalPrimeOddChar]
  split_ifs with hp2
  · exact mulCharZModCongr_neg_one (ite_eq_left hp2).symm (dyadicChiFour_neg_one ℤ_[p])
  · exact mulCharZModCongr_neg_one (ite_eq_right hp2).symm (teichmullerMulChar_neg_one hp2)

/-- For every prime `p`, `canonicalPrimeOddChar p` is nontrivial (`≠ 1`). -/
theorem canonicalPrimeOddChar_ne_one (p : ℕ) [Fact p.Prime] :
    canonicalPrimeOddChar p ≠ 1 := by
  intro h1
  have hneg := congrArg (fun χ ↦ χ (-1)) h1
  rw [canonicalPrimeOddChar_neg_one p, MulChar.one_apply isUnit_one.neg] at hneg
  exact absurd hneg (by norm_num)

/-- Producer 1 for `canonicalPrimeOddChar`: `p = 2` gives `dyadicChiFour ℤ_[2]`. -/
@[scoped simp]
theorem canonicalPrimeOddChar_two : canonicalPrimeOddChar 2 = dyadicChiFour ℤ_[2] := by
  rw [canonicalPrimeOddChar, dite_eq_left rfl, mulCharZModCongr_rfl]

/-- Producer 2 for `canonicalPrimeOddChar`: `p = 3` gives `teichmullerMulChar 3`. -/
theorem canonicalPrimeOddChar_three : canonicalPrimeOddChar 3 = teichmullerMulChar 3 := by
  rw [canonicalPrimeOddChar, dite_eq_right (by decide : (3 : ℕ) ≠ 2), mulCharZModCongr_rfl]

/-- **All-Prime Fundamental-Conductor Ferrero–Washington Theorem (`p = 2` and `p ≥ 3`)**:
for **every** prime `p`, complete DVR `O` with `(p : O) ∈ maximalIdeal O`, and odd `χ`,
`(primeConductorStickelbergerSeries p hp χ hχ_odd).muInvariant = 0`. -/
theorem muInvariant_primeConductorStickelbergerSeries (p : ℕ) [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (if p = 2 then 4 * 1 else 1 * p)) O) (hχ_odd : χ (-1) = -1) :
    (primeConductorStickelbergerSeries p hp χ hχ_odd).muInvariant = 0 := by
  rw [primeConductorStickelbergerSeries]
  split_ifs with hp2
  · exact muInvariant_dyadicStickelbergerSeries_conductor_four O
      (by simpa only [hp2, Nat.cast_two] using hp)
      (mulCharZModCongr (ite_eq_left hp2) χ) (mulCharZModCongr_neg_one (ite_eq_left hp2) hχ_odd)
  · exact muInvariant_stickelbergerSeries_conductor_prime_two hp2 hp
      (mulCharZModCongr_neg_one (ite_eq_right hp2) hχ_odd)

/-- Non-vanishing of `primeConductorStickelbergerSeries` for every prime `p`. -/
theorem primeConductorStickelbergerSeries_ne_zero (p : ℕ) [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (if p = 2 then 4 * 1 else 1 * p)) O) (hχ_odd : χ (-1) = -1) :
    primeConductorStickelbergerSeries p hp χ hχ_odd ≠ 0 :=
  ne_zero_of_muInvariant_eq_zero (muInvariant_primeConductorStickelbergerSeries p hp χ hχ_odd)

/-- Universal `ℤ_[p]` instantiation of `muInvariant_primeConductorStickelbergerSeries`. -/
theorem muInvariant_primeConductorStickelbergerSeries_padicInt (p : ℕ) [Fact p.Prime] :
    (primeConductorStickelbergerSeries p (prime_mem_maximalIdeal_padicInt p)
      (canonicalPrimeOddChar p) (canonicalPrimeOddChar_neg_one p)).muInvariant = 0 :=
  muInvariant_primeConductorStickelbergerSeries p (prime_mem_maximalIdeal_padicInt p)
    (canonicalPrimeOddChar p) (canonicalPrimeOddChar_neg_one p)

/-- Whenever `d` is coprime to `p`, `d` is coprime to `if p = 2 then 4 else p`. -/
theorem coprime_fundamentalFactor {d p : ℕ} (hd_cop : Nat.Coprime d p) :
    Nat.Coprime d (if p = 2 then 4 else p) := by
  split_ifs with hp2
  · subst hp2
    exact hd_cop.pow_right 2
  · exact hd_cop

/-- At `p = 2`, nontriviality of `charModD` on `ZMod (d * 4)` implies nontriviality of
`dyadicCharOddPart` on `ZMod (4 * d)`. -/
theorem dyadicCharOddPart_ne_one_of_charModD {d : ℕ} [NeZero d] (hd_cop : Nat.Coprime d 2)
    {O : Type*} [CommRing O] {χ : MulChar (ZMod (d * 4)) O}
    (hχd : charModD (hd_cop.pow_right 2) χ ≠ 1) :
    dyadicCharOddPart d (Nat.coprime_two_right.mp hd_cop)
      (mulCharZModCongr (Nat.mul_comm d 4) χ) ≠ 1 := by
  set hd : Odd d := Nat.coprime_two_right.mp hd_cop
  set hd4 : Nat.Coprime d 4 := hd_cop.pow_right 2
  set h4d : Nat.Coprime 4 d := (Nat.coprime_two_left.mpr hd).pow_left 2
  have : NeZero (4 * d) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d)⟩
  have : NeZero (d * 4) := ⟨Nat.mul_ne_zero (NeZero.ne d) (by decide)⟩
  intro h1
  apply hχd
  refine MulChar.ext fun u ↦ ?_
  rw [charModD_unit_apply, MulChar.one_apply u.isUnit]
  have hu_eval := congrArg (fun ψ : MulChar (ZMod d) O ↦ ψ (u : ZMod d)) h1
  rw [MulChar.one_apply u.isUnit] at hu_eval
  set z : ZMod (4 * d) := (ZMod.chineseRemainder h4d).symm (1, (u : ZMod d))
  change χ (ZMod.ringEquivCongr (Nat.mul_comm 4 d) z) = 1 at hu_eval
  suffices hz_eq : (ZMod.chineseRemainder hd4).symm ((u : ZMod d), 1) =
      ZMod.ringEquivCongr (Nat.mul_comm 4 d) z by rwa [hz_eq]
  apply (ZMod.chineseRemainder hd4).injective
  rw [RingEquiv.apply_symm_apply]
  have hz_pair := (ZMod.chineseRemainder h4d).apply_symm_apply (1, (u : ZMod d))
  have hz_nat : z = ((z.val : ℕ) : ZMod (4 * d)) := (ZMod.natCast_zmod_val z).symm
  change ZMod.chineseRemainder h4d z = (1, (u : ZMod d)) at hz_pair
  rw [hz_nat, map_natCast (ZMod.chineseRemainder h4d)] at hz_pair
  rw [hz_nat, map_natCast (ZMod.ringEquivCongr (Nat.mul_comm 4 d)),
    map_natCast (ZMod.chineseRemainder hd4)]
  exact Prod.ext (Prod.mk.inj hz_pair).2.symm (Prod.mk.inj hz_pair).1.symm

/-- Transporting `charModD ≠ 1` across `hq : q₁ = q₂` on the second modulus factor `d * q`. -/
theorem charModD_mulCharZModCongr_ne_one {d q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (hd₁ : Nat.Coprime d q₁) (hd₂ : Nat.Coprime d q₂) {O : Type*} [CommRing O]
    {χ : MulChar (ZMod (d * q₁)) O} (hχd : charModD hd₁ χ ≠ 1) :
    charModD hd₂ (mulCharZModCongr (congrArg (d * ·) hq) χ) ≠ 1 := by
  subst hq
  have hd_eq : hd₁ = hd₂ := Subsingleton.elim _ _
  subst hd_eq
  rwa [mulCharZModCongr_rfl]

/-- **Unified all-prime composite-conductor unregularized Stickelberger power series** in `O⟦X⟧`:
equals `dyadicUnregStickelbergerSeries` at `p = 2` and `unregStickelbergerSeries` at `p ≠ 2`. -/
noncomputable def compositeUnregStickelbergerSeries (p : ℕ) {d : ℕ} [Fact p.Prime] [NeZero d]
    (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * (if p = 2 then 4 else p))) O} (hχ_odd : χ (-1) = -1)
    (hχd : charModD (coprime_fundamentalFactor hd_cop) χ ≠ 1) : O⟦X⟧ :=
  if hp2 : p = 2 then
    let heq2 : d * (if p = 2 then 4 else p) = d * 4 := congrArg (d * ·) (ite_eq_left hp2)
    have hnd2 : Nat.Coprime d 2 := hp2 ▸ hd_cop
    dyadicUnregStickelbergerSeries O (by simpa only [hp2, Nat.cast_two] using hp) d
      (Nat.coprime_two_right.mp hnd2)
      (mulCharZModCongr (heq2.trans (Nat.mul_comm d 4)) χ)
      (mulCharZModCongr_neg_one (heq2.trans (Nat.mul_comm d 4)) hχ_odd)
      (by
        rw [← mulCharZModCongr_comp heq2 (Nat.mul_comm d 4) χ]
        exact dyadicCharOddPart_ne_one_of_charModD hnd2
          (charModD_mulCharZModCongr_ne_one (ite_eq_left hp2)
            (coprime_fundamentalFactor hd_cop) (hnd2.pow_right 2) hχd))
  else
    unregStickelbergerSeries hp2 hd_cop hp
      (charModD_mulCharZModCongr_ne_one (ite_eq_right hp2)
        (coprime_fundamentalFactor hd_cop) hd_cop hχd)

/-- Producer 1 for `compositeUnregStickelbergerSeries`: dyadic branch at `p = 2`. -/
theorem compositeUnregStickelbergerSeries_two {d : ℕ} [NeZero d] (hd_cop : Nat.Coprime d 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * (if 2 = 2 then 4 else 2))) O} (hχ_odd : χ (-1) = -1)
    (hχd : charModD (coprime_fundamentalFactor hd_cop) χ ≠ 1) :
    compositeUnregStickelbergerSeries 2 hd_cop hp hχ_odd hχd =
      dyadicUnregStickelbergerSeries O hp d (Nat.coprime_two_right.mp hd_cop)
        (mulCharZModCongr (Nat.mul_comm d 4) χ)
        (mulCharZModCongr_neg_one (Nat.mul_comm d 4) hχ_odd)
        (dyadicCharOddPart_ne_one_of_charModD hd_cop hχd) := by
  rw [compositeUnregStickelbergerSeries, dite_eq_left rfl]

/-- Producer 2 for `compositeUnregStickelbergerSeries`: odd-prime branch (`p ≠ 2`). -/
theorem compositeUnregStickelbergerSeries_of_ne_two {p d : ℕ} [Fact p.Prime] [NeZero d]
    (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    (hp : (p : O) ∈ maximalIdeal O) {χ : MulChar (ZMod (d * p)) O} (hχ_odd : χ (-1) = -1)
    (hχd : charModD hd_cop χ ≠ 1) :
    compositeUnregStickelbergerSeries p hd_cop hp
        (mulCharZModCongr_neg_one (congrArg (d * ·) (ite_eq_right hp2).symm) hχ_odd)
        (charModD_mulCharZModCongr_ne_one (ite_eq_right hp2).symm
          hd_cop (coprime_fundamentalFactor hd_cop) hχd) =
      unregStickelbergerSeries hp2 hd_cop hp hχd := by
  rw [compositeUnregStickelbergerSeries, dite_eq_right hp2]
  let heq : d * (if p = 2 then 4 else p) = d * p :=
    congrArg (d * ·) (ite_eq_right hp2 : (if p = 2 then 4 else p) = p)
  have hχ_eq : mulCharZModCongr heq (mulCharZModCongr heq.symm χ) = χ := by
    rw [mulCharZModCongr_comp, mulCharZModCongr_rfl]
  have hcongr : ∀ (χ' : MulChar (ZMod (d * p)) O) (hχ' : charModD hd_cop χ' ≠ 1),
      χ' = χ → unregStickelbergerSeries hp2 hd_cop hp hχ' =
        unregStickelbergerSeries hp2 hd_cop hp hχd := by
    rintro _ _ rfl
    rfl
  exact hcongr _ _ hχ_eq

/-- **All-Prime Composite-Conductor Ferrero–Washington Theorem (`p = 2` and `p ≥ 3`)**:
for **every** prime `p`, `[NeZero d]` coprime to `p`, and odd `χ` with `charModD _ χ ≠ 1`,
`(compositeUnregStickelbergerSeries p hd_cop hp hχ_odd hχd).muInvariant = 0`. -/
theorem muInvariant_compositeUnregStickelbergerSeries (p : ℕ) {d : ℕ} [Fact p.Prime] [NeZero d]
    (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * (if p = 2 then 4 else p))) O} (hχ_odd : χ (-1) = -1)
    (hχd : charModD (coprime_fundamentalFactor hd_cop) χ ≠ 1) :
    (compositeUnregStickelbergerSeries p hd_cop hp hχ_odd hχd).muInvariant = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [compositeUnregStickelbergerSeries_two]
    exact muInvariant_dyadicUnregStickelbergerSeries O hp d _ _ _ _
  · rw [compositeUnregStickelbergerSeries, dite_eq_right hp2]
    exact muInvariant_unregStickelbergerSeries_eq_zero hp2 hd_cop hp
      (mulCharZModCongr_neg_one (congrArg (d * ·) (ite_eq_right hp2)) hχ_odd) _

/-- Non-vanishing of `compositeUnregStickelbergerSeries` for every prime `p`. -/
theorem compositeUnregStickelbergerSeries_ne_zero (p : ℕ) {d : ℕ} [Fact p.Prime] [NeZero d]
    (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * (if p = 2 then 4 else p))) O} (hχ_odd : χ (-1) = -1)
    (hχd : charModD (coprime_fundamentalFactor hd_cop) χ ≠ 1) :
    compositeUnregStickelbergerSeries p hd_cop hp hχ_odd hχd ≠ 0 :=
  ne_zero_of_muInvariant_eq_zero
    (muInvariant_compositeUnregStickelbergerSeries p hd_cop hp hχ_odd hχd)

/-- Cyclic Iwasawa module `μ = 0` for `primeConductorStickelbergerSeries` across all primes `p`. -/
theorem iwasawaMuInvariant_primeConductorStickelberger_eq_zero (p : ℕ) [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (if p = 2 then 4 * 1 else 1 * p)) O) (hχ_odd : χ (-1) = -1) :
    TauCeti.Iwasawa.muInvariant O
      (O⟦X⟧ ⧸ Ideal.span {primeConductorStickelbergerSeries p hp χ hχ_odd}) = 0 :=
  iwasawaMuInvariant_quotient_span_eq_zero
    (muInvariant_primeConductorStickelbergerSeries p hp χ hχ_odd)

/-- Cyclic Iwasawa module `μ = 0` for `compositeUnregStickelbergerSeries` across all primes `p`. -/
theorem iwasawaMuInvariant_compositeUnregStickelberger_eq_zero (p : ℕ) {d : ℕ} [Fact p.Prime]
    [NeZero d] (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * (if p = 2 then 4 else p))) O} (hχ_odd : χ (-1) = -1)
    (hχd : charModD (coprime_fundamentalFactor hd_cop) χ ≠ 1) :
    TauCeti.Iwasawa.muInvariant O
      (O⟦X⟧ ⧸ Ideal.span {compositeUnregStickelbergerSeries p hd_cop hp hχ_odd hχd}) = 0 :=
  iwasawaMuInvariant_quotient_span_eq_zero
    (muInvariant_compositeUnregStickelbergerSeries p hd_cop hp hχ_odd hχd)

/-- **Multi-character product Iwasawa module $\mu = 0$** (fundamental conductor, all primes `p`). -/
theorem iwasawaMuInvariant_pi_primeConductorStickelberger_eq_zero (p : ℕ) [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O) {ι : Type*} [Finite ι]
    (χ : ι → MulChar (ZMod (if p = 2 then 4 * 1 else 1 * p)) O)
    (hχ_odd : ∀ i, χ i (-1) = -1) :
    TauCeti.Iwasawa.muInvariant O
      (∀ i, O⟦X⟧ ⧸ Ideal.span {primeConductorStickelbergerSeries p hp (χ i) (hχ_odd i)}) = 0 :=
  iwasawaMuInvariant_pi_quotient_span_eq_zero _
    (fun i ↦ muInvariant_primeConductorStickelbergerSeries p hp (χ i) (hχ_odd i))

/-- **Multi-character product Iwasawa module $\mu = 0$** (varying composite conductors, all `p`). -/
theorem iwasawaMuInvariant_pi_compositeUnregStickelberger_eq_zero (p : ℕ) [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {ι : Type*} [Finite ι] (d : ι → ℕ) [∀ i, NeZero (d i)] (hd_cop : ∀ i, Nat.Coprime (d i) p)
    (χ : ∀ i, MulChar (ZMod (d i * (if p = 2 then 4 else p))) O) (hχ_odd : ∀ i, χ i (-1) = -1)
    (hχd : ∀ i, charModD (coprime_fundamentalFactor (hd_cop i)) (χ i) ≠ 1) :
    TauCeti.Iwasawa.muInvariant O (∀ i, O⟦X⟧ ⧸
      Ideal.span {compositeUnregStickelbergerSeries p (hd_cop i) hp (hχ_odd i) (hχd i)}) = 0 :=
  iwasawaMuInvariant_pi_quotient_span_eq_zero _
    (fun i ↦ muInvariant_compositeUnregStickelbergerSeries p (hd_cop i) hp (hχ_odd i) (hχd i))

/-- **Multi-character product Iwasawa module $\mu = 0$** for odd-prime `stickelbergerSeries` across
arbitrary auxiliary integers `c i ≥ 2` coprime to `p`. -/
theorem iwasawaMuInvariant_pi_odd_stickelbergerSeries_prime_eq_zero {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {ι : Type*} [Finite ι] (χ : ι → MulChar (ZMod (1 * p)) O) (hχ_odd : ∀ i, χ i (-1) = -1)
    (c : ι → ℕ) (hc : ∀ i, Nat.Coprime (c i) p) (hc2 : ∀ i, 2 ≤ c i) :
    TauCeti.Iwasawa.muInvariant O
      (∀ i, O⟦X⟧ ⧸ Ideal.span {stickelbergerSeries hp2 hp (χ i) (hc i)}) = 0 :=
  iwasawaMuInvariant_pi_quotient_span_eq_zero _
    (fun i ↦ muInvariant_stickelbergerSeries_conductor_prime hp2 hp (hχ_odd i) (hc i) (hc2 i))

/-- **Unconditional purely linear relative layer growth (`Iwasawa.nuSeries`)** for any finite
multi-character Stickelberger family across **all** primes `p` over a characteristic-`0` complete
DVR `O` with finite residue field. -/
theorem exists_linear_val_nuSeries_stickelberger_family (p : ℕ) [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    (hp : (p : O) ∈ maximalIdeal O) {ι : Type*} [Finite ι]
    (χ : ι → MulChar (ZMod (if p = 2 then 4 * 1 else 1 * p)) O) (hχ_odd : ∀ i, χ i (-1) = -1) :
    let M := ∀ i, O⟦X⟧ ⧸ Ideal.span {primeConductorStickelbergerSeries p hp (χ i) (hχ_odd i)}
    Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0 ∧
      ∃ (lam nu₀ n₀ N : ℕ), n₀ ≤ N ∧ ∀ k : ℕ,
        Finite (QuotSMulTop (Iwasawa.nuSeries p O n₀ (N + k)) M) ∧
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ (N + k)) M)) =
          lam * k + nu₀ :=
  @exists_linear_val_nuSeries_pi_quotient_span p _ O _ _ _ _ _ _ (charP_residueField hp) ι _
    (fun i ↦ primeConductorStickelbergerSeries p hp (χ i) (hχ_odd i))
    (fun i ↦ muInvariant_primeConductorStickelbergerSeries p hp (χ i) (hχ_odd i))

/-- **Purely linear full coinvariant valuation growth (`Iwasawa.omegaSeries`)** over any
characteristic-`0` complete DVR `O` with finite residue field. -/
theorem exists_linear_val_omegaSeries_stickelberger_quotient (p : ℕ) [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (if p = 2 then 4 * 1 else 1 * p)) O) (hχ_odd : χ (-1) = -1)
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n)
      (O⟦X⟧ ⧸ Ideal.span {primeConductorStickelbergerSeries p hp χ hχ_odd}))) :
    let M := O⟦X⟧ ⧸ Ideal.span {primeConductorStickelbergerSeries p hp χ hχ_odd}
    TauCeti.Iwasawa.muInvariant O M = 0 ∧
      ∃ (lam N : ℕ) (ν : ℤ), ∀ n ≥ N,
        0 < Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M) ∧
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) =
          (lam : ℤ) * (n : ℤ) + ν := by
  intro M
  have hμ : TauCeti.Iwasawa.muInvariant O M = 0 :=
    iwasawaMuInvariant_primeConductorStickelberger_eq_zero p hp χ hχ_odd
  exact ⟨hμ, @exists_linear_val_omegaSeries_of_mu_eq_zero p _ O _ _ _ _ _ _
    (charP_residueField hp) M _ _ _ hfin hμ⟩

/-- **Exact Iwasawa cyclotomic growth formula over `ℤ_[p]⟦X⟧` with $\mu = 0$**:
`v_p(|M / ω_{p, n} M|) = λ_{ℤ_p}(M) n + ν` for all `n ≥ N`, with zero exponential `p^n` term. -/
theorem exists_linear_val_omegaSeries_stickelberger_padicInt (p : ℕ) [Fact p.Prime]
    {F : ℤ_[p]⟦X⟧} (hF : F.muInvariant = 0)
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}))) :
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}
    Module.IsTorsion ℤ_[p]⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧
      ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
        0 < Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M) ∧
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) : ℤ) =
          (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ) + ν := by
  intro M
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 := iwasawaMuInvariant_quotient_span_eq_zero hF
  obtain ⟨htors, N, ν, hgrowth⟩ :=
    Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries_padicInt p (M := M) hfin
  refine ⟨htors, hμ, N, ν, fun n hn ↦ ?_⟩
  obtain ⟨hpos, hval⟩ := hgrowth n hn
  rw [hμ, Nat.cast_zero, zero_mul, zero_add] at hval
  exact ⟨hpos, hval⟩

end AllPrimeSynthesisAndGrowth

/-! ### 4. Explicit Multi-Prime Witnesses (`p = 2, 3, 5, 7`) and Sharpness Counterexamples -/

section ExplicitWitnessesAndSharpness

private lemma finite_quotSMulTop_of_isUnit {R : Type*} [CommRing R] {F : R} (hF : IsUnit F)
    (r : R) : Finite (QuotSMulTop r (R ⧸ Ideal.span {F})) := by
  have hsub : Subsingleton (R ⧸ Ideal.span {F}) := by
    rw [Ideal.span_singleton_eq_top.mpr hF]
    infer_instance
  have hq : Subsingleton (QuotSMulTop r (R ⧸ Ideal.span {F})) := by
    dsimp only [QuotSMulTop]
    infer_instance
  exact Finite.of_subsingleton

/-- **Concrete `p = 2` dyadic witness at conductors `4` and `12`** over `ℤ_[2]`. -/
theorem dyadic_conductor_four_and_twelve_witness :
    let F₄ := primeConductorStickelbergerSeries 2 padicTwo_mem_maximalIdeal
      (dyadicChiFour ℤ_[2]) (dyadicChiFour_neg_one ℤ_[2])
    let F₁₂ := dyadicUnregStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
      (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2])
      (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])
    F₄.muInvariant = 0 ∧ F₁₂.muInvariant = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[2] (ℤ_[2]⟦X⟧ ⧸ Ideal.span {F₄}) = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[2] (ℤ_[2]⟦X⟧ ⧸ Ideal.span {F₁₂}) = 0 ∧
      ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
        (padicValNat 2 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 2 ℤ_[2] n)
          (ℤ_[2]⟦X⟧ ⧸ Ideal.span {F₁₂}))) : ℤ) =
          (TauCeti.Iwasawa.lambdaInvariant ℤ_[2] (ℤ_[2]⟦X⟧ ⧸ Ideal.span {F₁₂}) : ℤ) *
            (n : ℤ) + ν := by
  intro F₄ F₁₂
  have hμ4 := muInvariant_primeConductorStickelbergerSeries 2 padicTwo_mem_maximalIdeal
    (dyadicChiFour ℤ_[2]) (dyadicChiFour_neg_one ℤ_[2])
  have hμ12 := muInvariant_dyadicUnregStickelbergerSeries_padicInt_chiTwelve
  have hfin12 : ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries 2 ℤ_[2] n) (ℤ_[2]⟦X⟧ ⧸ Ideal.span {F₁₂})) :=
    fun n ↦ finite_quotSMulTop_of_isUnit
      isUnit_dyadicUnregStickelbergerSeries_padicInt_chiTwelve (Iwasawa.omegaSeries 2 ℤ_[2] n)
  obtain ⟨_, hmod12, N, ν, hgrowth⟩ :=
    exists_linear_val_omegaSeries_stickelberger_padicInt 2 hμ12 hfin12
  exact ⟨hμ4, hμ12, iwasawaMuInvariant_quotient_span_eq_zero hμ4, hmod12,
    ⟨N, ν, fun n hn ↦ (hgrowth n hn).2⟩⟩

/-- **Concrete `p = 3` witness at prime conductor `3` and composite conductor `12 = 4 * 3`**. -/
theorem three_adic_conductors_three_and_twelve_witness :
    let hp3 := prime_mem_maximalIdeal_padicInt 3
    let F₃ := stickelbergerSeries (by decide : (3 : ℕ) ≠ 2) hp3 (teichmullerMulChar 3)
      (coprime_two_of_ne_two (by decide))
    let F₃' := stickelbergerSeries (by decide : (3 : ℕ) ≠ 2) hp3 (teichmullerMulChar 3)
      (coprime_one_add_mul_prime 1 3)
    let F₁₂ := stickelbergerSeries (by decide : (3 : ℕ) ≠ 2) hp3
      (modTwelveOddChar : MulChar (ZMod (4 * 3)) ℤ_[3])
      (Nat.coprime_mul_iff_right.mp (by decide : Nat.Coprime 5 (4 * 3))).2
    F₃.muInvariant = 0 ∧ F₃'.muInvariant = 0 ∧ F₁₂.muInvariant = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[3]
        (∀ i : Fin 2, ℤ_[3]⟦X⟧ ⧸ Ideal.span {(![F₃, F₁₂] i)}) = 0 ∧
      ∃ (lam nu₀ n₀ N : ℕ), n₀ ≤ N ∧ ∀ k : ℕ,
        padicValNat 3 (Nat.card (QuotSMulTop (Iwasawa.nuSeries 3 ℤ_[3] n₀ (N + k))
          (∀ i : Fin 2, ℤ_[3]⟦X⟧ ⧸ Ideal.span {(![F₃, F₁₂] i)}))) = lam * k + nu₀ := by
  intro hp3 F₃ F₃' F₁₂
  have hμ3 := muInvariant_stickelbergerSeries_conductor_prime_two (by decide) hp3
    (teichmullerMulChar_neg_one (by decide))
  have hμ3' := muInvariant_stickelbergerSeries_conductor_prime_one_add_mul (by decide) hp3
    (teichmullerMulChar_neg_one (by decide))
  have hχd : charModD (by decide : Nat.Coprime 4 3)
      (modTwelveOddChar : MulChar (ZMod (4 * 3)) ℤ_[3]) ≠ 1 := by
    rw [charModD_modTwelveOddChar]
    exact modFourOddChar_ne_one (PadicInt.isUnit_two (by decide : (3 : ℕ) ≠ 2)).ne_zero
  have hμ12 := muInvariant_stickelbergerSeries_composite_eq_zero (by decide) (by decide) hp3
    modTwelveOddChar_neg_one hχd (by decide : Nat.Coprime 5 (4 * 3)) (by decide : 2 ≤ 5)
  have hfam : ∀ i : Fin 2, (![F₃, F₁₂] i).muInvariant = 0 := fun i ↦ by
    fin_cases i
    · exact hμ3
    · exact hμ12
  obtain ⟨_, hμ_pi, lam, nu₀, n₀, N, hn₀, hnu⟩ :=
    exists_linear_val_nuSeries_pi_quotient_span (p := 3) (O := ℤ_[3]) ![F₃, F₁₂] hfam
  exact ⟨hμ3, hμ3', hμ12, hμ_pi, lam, nu₀, n₀, N, hn₀, fun k ↦ (hnu k).2⟩

/-- Local primality instance for `p = 5` in synthesis witnesses. -/
local instance instFactPrimeFiveLocal : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **Concrete `p = 5` cyclotomic odd character family witness (`ω_5` and `ω_5 ^ 3`)**. -/
theorem five_adic_cyclotomic_odd_family_witness :
    let hp5 := prime_mem_maximalIdeal_padicInt 5
    let hc2 := coprime_two_of_ne_two (by decide : (5 : ℕ) ≠ 2)
    let F₁ := stickelbergerSeries (by decide : (5 : ℕ) ≠ 2) hp5 (teichmullerMulChar 5) hc2
    let F₃ := stickelbergerSeries (by decide : (5 : ℕ) ≠ 2) hp5 (teichmullerMulChar 5 ^ 3) hc2
    F₁.muInvariant = 0 ∧ F₃.muInvariant = 0 ∧
      (stickelbergerSeries (by decide : (5 : ℕ) ≠ 2) hp5 (teichmullerMulChar 5 ^ 3)
        (coprime_one_add_mul_prime 1 5)).muInvariant = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[5]
        (∀ i : Fin 2, ℤ_[5]⟦X⟧ ⧸ Ideal.span {(![F₁, F₃] i)}) = 0 ∧
      ∃ (lam nu₀ n₀ N : ℕ), n₀ ≤ N ∧ ∀ k : ℕ,
        padicValNat 5 (Nat.card (QuotSMulTop (Iwasawa.nuSeries 5 ℤ_[5] n₀ (N + k))
          (∀ i : Fin 2, ℤ_[5]⟦X⟧ ⧸ Ideal.span {(![F₁, F₃] i)}))) = lam * k + nu₀ := by
  intro hp5 hc2 F₁ F₃
  have hodd1 : teichmullerMulChar 5 (-1) = -1 := teichmullerMulChar_neg_one (by decide)
  have hodd3 : (teichmullerMulChar 5 ^ 3) (-1) = -1 := by
    rw [MulChar.pow_apply' _ (by decide : 3 ≠ 0), hodd1]
    ring
  have hμ1 := muInvariant_stickelbergerSeries_conductor_prime_two (by decide) hp5 hodd1
  have hμ3 := muInvariant_stickelbergerSeries_conductor_prime_two (by decide) hp5 hodd3
  have hμ3_6 := muInvariant_stickelbergerSeries_conductor_prime_one_add_mul (by decide) hp5 hodd3
  have hfam : ∀ i : Fin 2, (![F₁, F₃] i).muInvariant = 0 := fun i ↦ by
    fin_cases i
    · exact hμ1
    · exact hμ3
  obtain ⟨_, hμ_pi, lam, nu₀, n₀, N, hn₀, hnu⟩ :=
    exists_linear_val_nuSeries_pi_quotient_span (p := 5) (O := ℤ_[5]) ![F₁, F₃] hfam
  exact ⟨hμ1, hμ3, hμ3_6, hμ_pi, lam, nu₀, n₀, N, hn₀, fun k ↦ (hnu k).2⟩

/-- **Primitive odd Dirichlet character of composite conductor `20 = 4 * 5` over `ℤ_[5]`**, with
Chinese remainder components `(modFourOddChar, ω_5 ^ 2)`. -/
noncomputable def primitiveTwentyOddChar : MulChar (ZMod (4 * 5)) ℤ_[5] :=
  MulChar.ofUnitHom
    (((modFourOddChar : MulChar (ZMod 4) ℤ_[5]).toUnitHom).comp
      (Units.map (ZMod.castHom (dvd_mul_right 4 5) (ZMod 4)).toMonoidHom)) *
    (MulChar.ofUnitHom
      ((teichmullerPadic 5).comp
        (Units.map (ZMod.castHom (dvd_mul_left 5 4) (ZMod 5)).toMonoidHom))) ^ 2

private lemma castHom_chineseRemainder_four_five (u : (ZMod 4)ˣ) (v : (ZMod 5)ˣ) :
    let w : (ZMod (4 * 5))ˣ :=
      Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 5)).symm.toMonoidHom
        (MulEquiv.prodUnits.symm (u, v))
    Units.map (ZMod.castHom (dvd_mul_right 4 5) (ZMod 4)).toMonoidHom w = u ∧
      Units.map (ZMod.castHom (dvd_mul_left 5 4) (ZMod 5)).toMonoidHom w = v := by
  intro w
  have hw :
      (ZMod.chineseRemainder (by decide : Nat.Coprime 4 5)).symm ((u : ZMod 4), (v : ZMod 5)) =
        (w : ZMod (4 * 5)) := rfl
  refine ⟨?_, ?_⟩
  · ext
    change ZMod.castHom (dvd_mul_right 4 5) (ZMod 4) (w : ZMod (4 * 5)) = u
    have h1 : ((ZMod.chineseRemainder (by decide : Nat.Coprime 4 5)) (w : ZMod (4 * 5))).1 =
        ZMod.castHom (dvd_mul_right 4 5) (ZMod 4) (w : ZMod (4 * 5)) := by
      change (ZMod.cast (w : ZMod (4 * 5)) : ZMod 4 × ZMod 5).1 = _
      rw [Prod.fst_zmod_cast, ZMod.castHom_apply]
    rw [← h1, ← hw, RingEquiv.apply_symm_apply]
  · ext
    change ZMod.castHom (dvd_mul_left 5 4) (ZMod 5) (w : ZMod (4 * 5)) = v
    have h2 : ((ZMod.chineseRemainder (by decide : Nat.Coprime 4 5)) (w : ZMod (4 * 5))).2 =
        ZMod.castHom (dvd_mul_left 5 4) (ZMod 5) (w : ZMod (4 * 5)) := by
      change (ZMod.cast (w : ZMod (4 * 5)) : ZMod 4 × ZMod 5).2 = _
      rw [Prod.snd_zmod_cast, ZMod.castHom_apply]
    rw [← h2, ← hw, RingEquiv.apply_symm_apply]

/-- The `ZMod 4`-component of `primitiveTwentyOddChar` is `modFourOddChar`. -/
@[scoped simp]
theorem charModD_primitiveTwentyOddChar :
    charModD (by decide : Nat.Coprime 4 5) primitiveTwentyOddChar = modFourOddChar := by
  refine MulChar.ext fun u ↦ ?_
  obtain ⟨hfst, hsnd⟩ := castHom_chineseRemainder_four_five u 1
  set w : (ZMod (4 * 5))ˣ :=
    Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 5)).symm.toMonoidHom
      (MulEquiv.prodUnits.symm (u, 1))
  have hw' : (ZMod.chineseRemainder (by decide : Nat.Coprime 4 5)).symm ((u : ZMod 4), 1) =
      (w : ZMod (4 * 5)) := rfl
  rw [charModD_unit_apply, hw', primitiveTwentyOddChar, MulChar.mul_apply,
    MulChar.pow_apply' _ two_ne_zero, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe,
    MonoidHom.comp_apply, MonoidHom.comp_apply, hfst, hsnd, map_one, Units.val_one, one_pow,
    mul_one, MulChar.coe_toUnitHom]

/-- The `ZMod 5`-component of `primitiveTwentyOddChar` is nontrivial (`= ω_5 ^ 2 ≠ 1`). -/
theorem charModP_primitiveTwentyOddChar :
    charModP (by decide : Nat.Coprime 4 5) primitiveTwentyOddChar ≠ 1 := by
  intro h1
  set v₂ : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hv := congrArg (fun ψ : MulChar (ZMod 5) ℤ_[5] ↦ ψ (v₂ : ZMod 5)) h1
  obtain ⟨hfst, hsnd⟩ := castHom_chineseRemainder_four_five 1 v₂
  set w : (ZMod (4 * 5))ˣ :=
    Units.map (ZMod.chineseRemainder (by decide : Nat.Coprime 4 5)).symm.toMonoidHom
      (MulEquiv.prodUnits.symm (1, v₂))
  have hw' : (ZMod.chineseRemainder (by decide : Nat.Coprime 4 5)).symm (1, (v₂ : ZMod 5)) =
      (w : ZMod (4 * 5)) := rfl
  rw [MulChar.one_apply v₂.isUnit, charModP_unit_apply, hw', primitiveTwentyOddChar,
    MulChar.mul_apply, MulChar.pow_apply' _ two_ne_zero, MulChar.ofUnitHom_coe,
    MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MonoidHom.comp_apply, hfst, hsnd, map_one,
    Units.val_one, one_mul, coe_teichmullerPadic_five_two_sq] at hv
  exact absurd hv (by norm_num)

/-- `primitiveTwentyOddChar` is odd (`χ_{20}(-1) = -1`). -/
@[scoped simp]
theorem primitiveTwentyOddChar_neg_one : primitiveTwentyOddChar (-1) = -1 := by
  have heq : (-1 : ZMod (4 * 5)) = ((-1 : (ZMod (4 * 5))ˣ) : ZMod (4 * 5)) := by simp
  have hmap4 : Units.map (ZMod.castHom (dvd_mul_right 4 5) (ZMod 4)).toMonoidHom
      (-1 : (ZMod (4 * 5))ˣ) = (-1 : (ZMod 4)ˣ) := by decide
  have hmap5 : Units.map (ZMod.castHom (dvd_mul_left 5 4) (ZMod 5)).toMonoidHom
      (-1 : (ZMod (4 * 5))ˣ) = (-1 : (ZMod 5)ˣ) := by decide
  rw [primitiveTwentyOddChar, MulChar.mul_apply, MulChar.pow_apply' _ two_ne_zero, heq,
    MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MonoidHom.comp_apply,
    hmap4, hmap5, MulChar.coe_toUnitHom, Units.val_neg, Units.val_one, modFourOddChar_neg_one,
    teichmullerPadic_neg_one (by decide : (5 : ℕ) ≠ 2), Units.val_neg, Units.val_one]
  ring

/-- **Concrete primitive composite-conductor `20 = 4 * 5` Ferrero–Washington witness over `ℤ_[5]`**.
-/
theorem twenty_composite_conductor_witness :
    let hp5 := prime_mem_maximalIdeal_padicInt 5
    ∃ hχd : charModD (by decide : Nat.Coprime 4 5) primitiveTwentyOddChar ≠ 1,
      charModP (by decide : Nat.Coprime 4 5) primitiveTwentyOddChar ≠ 1 ∧
      (unregStickelbergerSeries (by decide : (5 : ℕ) ≠ 2) (by decide : Nat.Coprime 4 5)
        hp5 hχd).muInvariant = 0 ∧
      (stickelbergerSeries (by decide : (5 : ℕ) ≠ 2) hp5 primitiveTwentyOddChar
        (Nat.coprime_mul_iff_right.mp (by decide : Nat.Coprime 3 (4 * 5))).2).muInvariant = 0 ∧
      (stickelbergerSeries (by decide : (5 : ℕ) ≠ 2) hp5 primitiveTwentyOddChar
        (coprime_one_add_mul_prime 4 5)).muInvariant = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[5]
        (ℤ_[5]⟦X⟧ ⧸ Ideal.span
          {unregStickelbergerSeries (by decide : (5 : ℕ) ≠ 2) (by decide : Nat.Coprime 4 5)
            hp5 hχd}) = 0 := by
  intro hp5
  have hχd : charModD (by decide : Nat.Coprime 4 5) primitiveTwentyOddChar ≠ 1 := by
    rw [charModD_primitiveTwentyOddChar]
    exact modFourOddChar_ne_one (PadicInt.isUnit_two (by decide : (5 : ℕ) ≠ 2)).ne_zero
  have hμ_unreg := muInvariant_unregStickelbergerSeries_eq_zero (by decide) (by decide) hp5
    primitiveTwentyOddChar_neg_one hχd
  exact ⟨hχd, charModP_primitiveTwentyOddChar, hμ_unreg,
    muInvariant_stickelbergerSeries_composite_eq_zero (by decide) (by decide) hp5
      primitiveTwentyOddChar_neg_one hχd (by decide : Nat.Coprime 3 (4 * 5)) (by decide : 2 ≤ 3),
    muInvariant_stickelbergerSeries_one_add_mul_prime_eq_zero (by decide) (by decide) hp5
      primitiveTwentyOddChar_neg_one hχd,
    iwasawaMuInvariant_quotient_span_eq_zero hμ_unreg⟩

/-- Local primality instance for `p = 7` in the Eisenstein rank-drop synthesis. -/
local instance instFactPrimeSevenLocal : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- **Failure of full half-system joint normality at `p = 7`**: because `1 + ω_7(2) - ω_7(3) = 0`
drops the $\mathbb{Z}$-rank of `halfSystem 7` from `3` to `2`, **no** `η : ℤ_[7]ˣ` makes
`fun i : Fin 3 ↦ (η : ℤ_[7]) * ω_7(![1, 2, 3] i)` jointly $7$-adic normal. -/
theorem not_exists_unit_multiple_isJointlyPadicNormal_halfSystem_seven :
    ¬ ∃ η : ℤ_[7]ˣ, WeylTorusEquidistribution.IsJointlyPadicNormal 7
      (fun i : Fin 3 ↦ (η : ℤ_[7]) *
        (teichmullerPadic 7
          (![1, ZMod.unitOfCoprime 2 (by decide),
            ZMod.unitOfCoprime 3 (by decide)] i) : ℤ_[7])) := by
  rw [WeylTorusEquidistribution.exists_unit_multiple_isJointlyPadicNormal_iff]
  exact not_linearIndependent_int_halfSystem_seven

/-- **`p = 7` Eisenstein-Rank-Drop Ferrero–Washington Synthesis**: despite
`1 + ω_7(2) - ω_7(3) = 0` and `finrank = 2 < 3 = (halfSystem 7).card`, free $\mathbb{Z}$-basis
extraction yields `muInvariant = 0` unconditionally for all three odd characters
`ω_7, ω_7 ^ 3, ω_7 ^ 5` of `(ℤ/7ℤ)ˣ` and linear `nuSeries` growth on their product module. -/
theorem seven_eisenstein_rank_drop_ferrero_washington_witness :
    let hp7 := prime_mem_maximalIdeal_padicInt 7
    let hc2 := coprime_two_of_ne_two (by decide : (7 : ℕ) ≠ 2)
    let F : Fin 3 → ℤ_[7]⟦X⟧ :=
      ![stickelbergerSeries (by decide : (7 : ℕ) ≠ 2) hp7 (teichmullerMulChar 7) hc2,
        stickelbergerSeries (by decide : (7 : ℕ) ≠ 2) hp7 (teichmullerMulChar 7 ^ 3) hc2,
        stickelbergerSeries (by decide : (7 : ℕ) ≠ 2) hp7 (teichmullerMulChar 7 ^ 5) hc2]
    ((1 : ℤ_[7]) + (teichmullerPadic 7 (ZMod.unitOfCoprime 2 (by decide)) : ℤ_[7]) -
        (teichmullerPadic 7 (ZMod.unitOfCoprime 3 (by decide)) : ℤ_[7]) = 0) ∧
      Module.finrank ℤ (teichmullerSpan 7) = 2 ∧ (halfSystem 7).card = 3 ∧
      (∀ i : Fin 3, (F i).muInvariant = 0) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[7] (∀ i : Fin 3, ℤ_[7]⟦X⟧ ⧸ Ideal.span {F i}) = 0 ∧
      ∃ (lam nu₀ n₀ N : ℕ), n₀ ≤ N ∧ ∀ k : ℕ,
        padicValNat 7 (Nat.card (QuotSMulTop (Iwasawa.nuSeries 7 ℤ_[7] n₀ (N + k))
          (∀ i : Fin 3, ℤ_[7]⟦X⟧ ⧸ Ideal.span {F i}))) = lam * k + nu₀ := by
  intro hp7 hc2 F
  have hodd1 : teichmullerMulChar 7 (-1) = -1 := teichmullerMulChar_neg_one (by decide)
  have hodd3 : (teichmullerMulChar 7 ^ 3) (-1) = -1 := by
    rw [MulChar.pow_apply' _ (by decide : 3 ≠ 0), hodd1]
    ring
  have hodd5 : (teichmullerMulChar 7 ^ 5) (-1) = -1 := by
    rw [MulChar.pow_apply' _ (by decide : 5 ≠ 0), hodd1]
    ring
  have hfam : ∀ i : Fin 3, (F i).muInvariant = 0 := fun i ↦ by
    fin_cases i
    · exact muInvariant_stickelbergerSeries_conductor_prime_two (by decide) hp7 hodd1
    · exact muInvariant_stickelbergerSeries_conductor_prime_two (by decide) hp7 hodd3
    · exact muInvariant_stickelbergerSeries_conductor_prime_two (by decide) hp7 hodd5
  obtain ⟨_, hμ_pi, lam, nu₀, n₀, N, hn₀, hnu⟩ :=
    exists_linear_val_nuSeries_pi_quotient_span (p := 7) (O := ℤ_[7]) F hfam
  exact ⟨coe_teichmullerPadic_seven_cyclotomic_rel, finrank_teichmullerSpan_seven,
    card_halfSystem_seven, hfam, hμ_pi, lam, nu₀, n₀, N, hn₀, fun k ↦ (hnu k).2⟩

/-- **Sharpness Counterexample 1 (Even-character collapse `χ (-1) = 1`)**. -/
theorem even_character_muInvariant_eq_top {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_even : χ (-1) = 1) {c : ℕ} (hc : Nat.Coprime c p) :
    stickelbergerSeries hp2 hp χ hc = 0 ∧
      (stickelbergerSeries hp2 hp χ hc).muInvariant = ⊤ ∧
      (stickelbergerSeries hp2 hp χ hc).muInvariant ≠ 0 := by
  have hzero := stickelbergerSeries_eq_zero_of_even hp2 hp hχ_even hc
  refine ⟨hzero, ?_, ?_⟩
  · rw [hzero, PowerSeries.muInvariant_zero]
  · rw [hzero, PowerSeries.muInvariant_zero]
    exact WithTop.top_ne_zero

/-- **Sharpness Counterexample 2 (Necessity of `2 ≤ c`)**: at `c = 1` and prime conductor `1 * p`,
both `regularizerSeries = 0` and `stickelbergerSeries = 0` have `muInvariant = ⊤ ≠ 0`. -/
theorem regularizer_and_stickelberger_at_one_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (1 * p)) O) :
    regularizerSeries hp2 hp χ (Nat.coprime_one_left p) = 0 ∧
      (regularizerSeries hp2 hp χ (Nat.coprime_one_left p)).muInvariant = ⊤ ∧
      stickelbergerSeries hp2 hp χ (Nat.coprime_one_left p) = 0 ∧
      (stickelbergerSeries hp2 hp χ (Nat.coprime_one_left p)).muInvariant = ⊤ := by
  have hR0 : regularizerSeries hp2 hp χ (Nat.coprime_one_left p) = 0 := by
    apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp
    ext n : 1
    rw [TauCeti.Iwasawa.iwasawaCoordinate_apply, map_zero, Pi.zero_apply,
      levelCoordinate_regularizerSeries, regularizerLevel_eq]
    have hu1 : ZMod.unitOfCoprime 1 ((Nat.coprime_one_left p).pow_right (n + 1)) = 1 := by
      ext
      rw [ZMod.coe_unitOfCoprime, Nat.cast_one, Units.val_one]
    simp only [hu1, map_one, Nat.cast_one, one_mul, MonoidAlgebra.one_def, sub_self]
  have hF0 : stickelbergerSeries hp2 hp χ (Nat.coprime_one_left p) = 0 := by
    apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp
    ext n : 1
    rw [TauCeti.Iwasawa.iwasawaCoordinate_apply, map_zero, Pi.zero_apply,
      levelCoordinate_stickelbergerSeries,
      stickelbergerLevel_conductor_prime_eq_sum_units hp2 hp χ (Nat.coprime_one_left p) n]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hlt :
        (((u : ZMod (p ^ (n + 1))).val : ℕ) : ZMod (1 * p ^ (n + 1))).val < 1 * p ^ (n + 1) :=
      ZMod.val_lt _
    have hw0 : regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (1 * p ^ (n + 1)) 1
        (((u : ZMod (p ^ (n + 1))).val : ℕ) : ZMod (1 * p ^ (n + 1))) = 0 := by
      apply (isUnit_two_of_mem_maximalIdeal hp2 hp).mul_left_cancel
      rw [mul_zero, two_mul_regBernoulliWeight, one_mul, Nat.div_eq_of_lt hlt,
        Nat.cast_zero, Nat.cast_one]
      ring
    rw [hw0, mul_zero, MonoidAlgebra.single_zero]
  exact ⟨hR0, by rw [hR0, PowerSeries.muInvariant_zero],
    hF0, by rw [hF0, PowerSeries.muInvariant_zero]⟩

/-- **Sharpness Counterexample 3 (Dyadic `c = 5` non-unit regularizer and vertical `μ = 1`
exponential growth)**. -/
theorem dyadic_and_vertical_growth_sharpness (p : ℕ) [Fact p.Prime] :
    let F_vert : ℤ_[p]⟦X⟧ := PowerSeries.C (p : ℤ_[p]) * (1 + PowerSeries.X)
    let M_vert := ℤ_[p]⟦X⟧ ⧸ Ideal.span {F_vert}
    IsUnit (dyadicUnregStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
      (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2])
      (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])) ∧
    ¬ IsUnit (dyadicStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
      (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2]) 2 (by decide)) ∧
    F_vert.muInvariant = 1 ∧ TauCeti.Iwasawa.muInvariant ℤ_[p] M_vert = 1 ∧
    (∀ n : ℕ, padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M_vert)) =
      p ^ n) ∧
    ¬ ∃ (lam N : ℕ) (ν : ℤ), ∀ n ≥ N,
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M_vert)) : ℤ) =
        (lam : ℤ) * (n : ℤ) + ν := by
  intro F_vert M_vert
  obtain ⟨_, hmu, _, hmu_M, hval_M, hnot_lin⟩ := padicInt_C_p_mul_one_add_X_counterexample p
  exact ⟨isUnit_dyadicUnregStickelbergerSeries_padicInt_chiTwelve,
    not_isUnit_dyadicStickelbergerSeries_padicInt_chiTwelve_five,
    hmu, hmu_M, hval_M, hnot_lin⟩

end ExplicitWitnessesAndSharpness

end Iwasawa.DigitMuVanishing
