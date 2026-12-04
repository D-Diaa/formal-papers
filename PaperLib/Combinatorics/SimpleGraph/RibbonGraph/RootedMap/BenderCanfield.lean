module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.GeneratingSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.Enumerations
import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.LowGenusSeries2
import PaperLib.Meta.Megatheorem

/-!
# Low-Genus Generating Functions and Bender–Canfield Asymptotics for Rooted Orientable Maps

Standard-axiom proofs of the exact low-genus generating functions in genera `0`, `1`, and `2`,
together with the canonical `megatheorem` pillar and `@[megatheorem_corollary]` consequences for
the general-genus asymptotic enumeration of rooted orientable maps:

1. **Low-genus radical generating series (standard axioms)**
   (`PaperLib.RootedMap.tutte_arques_canfield_rootedOrientableMapSeries`):
   the ordinary generating series `G_g(X) = ∑_{n ≥ 0} T_g(n) X^n ∈ ℚ⟦X⟧` for `g = 0, 1, 2`
   coincide with the rational expressions in `r = √(1 - 12 X)` proved by Tutte (1963),
   Bender–Canfield (1986, 1991), Arquès (1987), and Canfield (1990), formalized directly from
   Tutte's root-edge deletion functional equations and the quadratic method.
2. **Bender–Canfield–Garoufalidis–Lê–Mariño general-genus asymptotic formula**
   (`PaperLib.RootedMap.bender_canfield_rootedOrientableMapCount_asymptotic`):
   for every genus `g ≥ 0`,
   $$T_g(n) \sim t_g\, n^{5(g - 1)/2}\, 12^n \qquad (n \to \infty),$$
   where `t_g = orientableMapConst g = -b_g / (2 ^ (g - 2) * Γ((5g - 1) / 2))` is governed by the
   Garoufalidis–Lê–Mariño / Painlevé I quadratic convolutional recurrence `orientableMapB`.
3. **Standard-axiom companions**: low-edge coefficient matches with `planarMapSeries` (`n ≤ 2`),
   `toroidalMapSeries` (`n ≤ 3`), and `genusTwoMapSeries` (`n ≤ 4`), together with the
   universe-polymorphic non-degeneracy count `card_pointedTypeSetoid_two_four_eq` (`21` maps of
   genus `2` and `4` edges), derived directly from
   `PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.Enumerations` under standard Lean
   axioms.

## Main results

* Standard-axiom low-genus generating-series theorem and corollaries:
  * `PaperLib.RootedMap.tutte_arques_canfield_rootedOrientableMapSeries`
  * `PaperLib.RootedMap.rootedOrientableMapSeries_zero`,
    `PaperLib.RootedMap.rootedOrientableMapSeries_one`,
    `PaperLib.RootedMap.rootedOrientableMapSeries_two`
  * `PaperLib.RootedMap.rootedOrientableMapCount_zero_eq_coeff`,
    `PaperLib.RootedMap.rootedOrientableMapCount_one_eq_coeff`,
    `PaperLib.RootedMap.rootedOrientableMapCount_two_eq_coeff`
  * `PaperLib.RootedMap.rootedOrientableMapCount_zero_eq_div`,
    `PaperLib.RootedMap.rootedOrientableMapCount_zero_mul_factorial`
* Canonical `megatheorem` pillar and `@[megatheorem_corollary]` consequences:
  * `PaperLib.RootedMap.bender_canfield_rootedOrientableMapCount_asymptotic`
  * `PaperLib.RootedMap.tendsto_rootedOrientableMapCount_div`,
    `PaperLib.RootedMap.tendsto_card_pointedTypeSetoid_div`
  * `PaperLib.RootedMap.eventually_one_le_rootedOrientableMapCount`,
    `PaperLib.RootedMap.tendsto_rootedOrientableMapCount_div_of_gt_twelve`,
    `PaperLib.RootedMap.tendsto_rootedOrientableMapCount_div_of_lt_twelve`
* Unmarked standard-axiom companions:
  * `PaperLib.RootedMap.coeff_rootedOrientableMapSeries_zero_le_two`
  * `PaperLib.RootedMap.coeff_rootedOrientableMapSeries_one_le_three`
  * `PaperLib.RootedMap.coeff_rootedOrientableMapSeries_two_le_four`
  * `PaperLib.RootedMap.card_pointedTypeSetoid_two_four_eq`

## Implementation notes

Bibliographic annotations are in
`annotations/PaperLib/Combinatorics/SimpleGraph/RibbonGraph/RootedMap/BenderCanfield.jsonl`.

## References

* W. T. Tutte, "A Census of Planar Maps," *Canadian Journal of Mathematics* **15** (1963),
  249–271, DOI: `10.4153/cjm-1963-029-x`.
* E. A. Bender and E. R. Canfield, "The asymptotic number of rooted maps on a surface,"
  *Journal of Combinatorial Theory, Series A* **43** (1986), no. 2, 244–257,
  DOI: `10.1016/0097-3165(86)90065-8`.
* D. Arquès, "Relations fonctionnelles et dénombrement des cartes pointées sur le tore,"
  *Journal of Combinatorial Theory, Series B* **43** (1987), no. 3, 253–274,
  DOI: `10.1016/0095-8956(87)90002-5`.
* E. R. Canfield, "Calculating the number of rooted maps on a surface," *Congressus Numerantium*
  **76** (1990), 21–34.
* E. A. Bender and E. R. Canfield, "The number of rooted maps on an orientable surface,"
  *Journal of Combinatorial Theory, Series B* **53** (1991), no. 2, 293–299.
* S. Garoufalidis, T. T. Q. Lê, and M. Mariño, "Analyticity of the free energy of a closed
  3-manifold," *Symmetry, Integrability and Geometry: Methods and Applications (SIGMA)* **4**
  (2008), Paper 080, 20 pp., DOI: `10.3842/sigma.2008.080`.
* E. A. Bender, Z. Gao, and L. B. Richmond, "The map asymptotics constant $t_g$,"
  *The Electronic Journal of Combinatorics* **15** (2008), no. 1, Research Paper 51, 8 pp.,
  DOI: `10.37236/775`.
-/

public section

namespace PaperLib.RootedMap

open Filter
open scoped Nat PowerSeries Topology

universe u

/-! ### 1. Low-Genus Generating Series and Asymptotic Pillar -/

section MainTheorems

/-- **Tutte–Arquès–Bender–Canfield generating functions in genera `0`, `1`, and `2`**:
in `ℚ⟦X⟧`, the ordinary generating series `rootedOrientableMapSeries g` of rooted orientable maps
in genera `g = 0, 1, 2` equal `planarMapSeries`, `toroidalMapSeries`, and `genusTwoMapSeries`.

**References**: W. T. Tutte, "A Census of Planar Maps," *Canad. J. Math.* **15** (1963), 249–271,
DOI: `10.4153/cjm-1963-029-x`; E. A. Bender and E. R. Canfield, "The asymptotic number of rooted
maps on a surface," *J. Combin. Theory Ser. A* **43** (1986), no. 2, 244–257,
DOI: `10.1016/0097-3165(86)90065-8`; D. Arquès, "Relations fonctionnelles et dénombrement des cartes
pointées sur le tore," *J. Combin. Theory Ser. B* **43** (1987), no. 3, 253–274, Théorème 3,
DOI: `10.1016/0095-8956(87)90002-5`; E. R. Canfield, "Calculating the number of rooted maps on a
surface," *Congr. Numer.* **76** (1990), 21–34; E. A. Bender and E. R. Canfield, "The number of
rooted maps on an orientable surface," *J. Combin. Theory Ser. B* **53** (1991), no. 2, 293–299. -/
theorem tutte_arques_canfield_rootedOrientableMapSeries :
    rootedOrientableMapSeries 0 = planarMapSeries ∧
      rootedOrientableMapSeries 1 = toroidalMapSeries ∧
      rootedOrientableMapSeries 2 = genusTwoMapSeries :=
  tutte_arques_canfield_rootedOrientableMapSeries_proof

/-- **Bender–Canfield–Garoufalidis–Lê–Mariño asymptotic formula for rooted orientable maps**:
for every integer `g ≥ 0`, the number `rootedOrientableMapCount g n` of rooted orientable maps of
genus `g` with `n` edges satisfies
$$\lim_{n \to \infty} \frac{T_g(n)}{n^{5(g - 1)/2}\, 12^n} = t_g =
  \frac{-b_g}{2^{g - 2}\, \Gamma((5g - 1) / 2)}.$$

**References**: E. A. Bender and E. R. Canfield, "The asymptotic number of rooted maps on a
surface," *J. Combin. Theory Ser. A* **43** (1986), no. 2, 244–257,
DOI: `10.1016/0097-3165(86)90065-8`; S. Garoufalidis, T. T. Q. Lê, and M. Mariño, "Analyticity of
the free energy of a closed 3-manifold," *SIGMA* **4** (2008), Paper 080, Section 3.2,
DOI: `10.3842/sigma.2008.080`; E. A. Bender, Z. Gao, and L. B. Richmond, "The map asymptotics
constant $t_g$," *Electron. J. Combin.* **15** (2008), no. 1, Research Paper 51,
DOI: `10.37236/775`. -/
megatheorem bender_canfield_rootedOrientableMapCount_asymptotic :
    ∀ g : ℕ,
      Tendsto
        (fun n : ℕ ↦
          (rootedOrientableMapCount g n : ℝ) /
            ((n : ℝ) ^ (5 * ((g : ℝ) - 1) / 2) * (12 : ℝ) ^ n))
        atTop (𝓝 (orientableMapConst g))

end MainTheorems

/-! ### 2. Low-Genus and Asymptotic Corollaries -/

section Corollaries

/-- Tutte's planar rooted-map generating series identity `G_0(X) = planarMapSeries`. -/
theorem rootedOrientableMapSeries_zero :
    rootedOrientableMapSeries 0 = planarMapSeries :=
  tutte_arques_canfield_rootedOrientableMapSeries.1

/-- Arquès–Bender–Canfield toroidal rooted-map generating series identity
`G_1(X) = toroidalMapSeries`. -/
theorem rootedOrientableMapSeries_one :
    rootedOrientableMapSeries 1 = toroidalMapSeries :=
  tutte_arques_canfield_rootedOrientableMapSeries.2.1

/-- Bender–Canfield genus-`2` rooted-map generating series identity
`G_2(X) = genusTwoMapSeries`. -/
theorem rootedOrientableMapSeries_two :
    rootedOrientableMapSeries 2 = genusTwoMapSeries :=
  tutte_arques_canfield_rootedOrientableMapSeries.2.2

/-- Coefficient form of Tutte's planar generating-function theorem:
`(T_0(n) : ℚ) = [X^n] planarMapSeries` for every `n : ℕ`. -/
theorem rootedOrientableMapCount_zero_eq_coeff (n : ℕ) :
    (rootedOrientableMapCount 0 n : ℚ) = PowerSeries.coeff n planarMapSeries := by
  rw [← coeff_rootedOrientableMapSeries, rootedOrientableMapSeries_zero]

/-- Coefficient form of the toroidal generating-function theorem:
`(T_1(n) : ℚ) = [X^n] toroidalMapSeries` for every `n : ℕ`. -/
theorem rootedOrientableMapCount_one_eq_coeff (n : ℕ) :
    (rootedOrientableMapCount 1 n : ℚ) = PowerSeries.coeff n toroidalMapSeries := by
  rw [← coeff_rootedOrientableMapSeries, rootedOrientableMapSeries_one]

/-- Coefficient form of Canfield's genus-`2` generating-function theorem:
`(T_2(n) : ℚ) = [X^n] genusTwoMapSeries` for every `n : ℕ`. -/
theorem rootedOrientableMapCount_two_eq_coeff (n : ℕ) :
    (rootedOrientableMapCount 2 n : ℚ) = PowerSeries.coeff n genusTwoMapSeries := by
  rw [← coeff_rootedOrientableMapSeries, rootedOrientableMapSeries_two]

/-- **Tutte's closed formula for rooted planar maps (`ℚ`-form)**:
for every `n : ℕ`, `T_0(n) = 2 * 3 ^ n * (2n)! / (n! * (n + 2)!)`. -/
theorem rootedOrientableMapCount_zero_eq_div (n : ℕ) :
    (rootedOrientableMapCount 0 n : ℚ) =
      (2 * 3 ^ n * (2 * n)! : ℚ) / (n ! * (n + 2)! : ℚ) := by
  rw [rootedOrientableMapCount_zero_eq_coeff, coeff_planarMapSeries]

/-- **Tutte's closed formula for rooted planar maps (`ℕ`-cleared form)**:
`T_0(n) * (n! * (n + 2)!) = 2 * 3 ^ n * (2n)!` for every `n : ℕ`. -/
theorem rootedOrientableMapCount_zero_mul_factorial (n : ℕ) :
    rootedOrientableMapCount 0 n * (n ! * (n + 2)!) = 2 * 3 ^ n * (2 * n)! := by
  have hden : (n ! * (n + 2)! : ℚ) ≠ 0 := by positivity
  have hq := (div_eq_iff hden).mp (rootedOrientableMapCount_zero_eq_div n).symm
  exact_mod_cast hq.symm

/-- Ergonomic binder form of `bender_canfield_rootedOrientableMapCount_asymptotic` for genus `g`. -/
@[megatheorem_corollary]
theorem tendsto_rootedOrientableMapCount_div (g : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (rootedOrientableMapCount g n : ℝ) /
          ((n : ℝ) ^ (5 * ((g : ℝ) - 1) / 2) * (12 : ℝ) ^ n))
      atTop (𝓝 (orientableMapConst g)) :=
  bender_canfield_rootedOrientableMapCount_asymptotic g

/-- **Universe-polymorphic Bender–Canfield asymptotic** directly on isomorphism classes of
connected pointed `RibbonGraph.{u}` maps of genus `g` and `n` edges. -/
@[megatheorem_corollary]
theorem tendsto_card_pointedTypeSetoid_div (g : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Nat.card (Quotient (PointedRibbonGraph.pointedTypeSetoid.{u} g n)) : ℝ) /
          ((n : ℝ) ^ (5 * ((g : ℝ) - 1) / 2) * (12 : ℝ) ^ n))
      atTop (𝓝 (orientableMapConst g)) := by
  refine (tendsto_rootedOrientableMapCount_div g).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcard : Nat.card (Quotient (PointedRibbonGraph.pointedTypeSetoid.{u} g n)) =
      rootedOrientableMapCount g n := by
    rw [Nat.card_congr (PointedRibbonGraph.equivRootedOrientableMapClass g hn),
      rootedOrientableMapCount_def, Nat.card_eq_fintype_card]
  rw [hcard]

/-- **Eventual nonemptiness of genus-`g` rooted maps**: for every `g : ℕ`, `T_g(n) ≥ 1` for all
sufficiently large `n`. -/
@[megatheorem_corollary]
theorem eventually_one_le_rootedOrientableMapCount (g : ℕ) :
    ∀ᶠ n in atTop, 1 ≤ rootedOrientableMapCount g n := by
  have ht := (tendsto_rootedOrientableMapCount_div g).eventually
    (Ioi_mem_nhds (orientableMapConst_pos g))
  filter_upwards [ht, eventually_ge_atTop 1] with n hn hn1
  have hpos_den : 0 < (n : ℝ) ^ (5 * ((g : ℝ) - 1) / 2) * (12 : ℝ) ^ n := by
    have hn_pos : (0 : ℝ) < n := by positivity
    exact mul_pos (Real.rpow_pos_of_pos hn_pos _) (by positivity)
  have hcast_pos : 0 < (rootedOrientableMapCount g n : ℝ) := by
    have hdiv : 0 < (rootedOrientableMapCount g n : ℝ) /
        ((n : ℝ) ^ (5 * ((g : ℝ) - 1) / 2) * (12 : ℝ) ^ n) := hn
    exact (div_pos_iff_of_pos_right hpos_den).mp hdiv
  have hnat_pos : 0 < rootedOrientableMapCount g n := Nat.cast_pos.mp hcast_pos
  omega

/-- **Exponential growth-rate sharpness (`c > 12`)**: for every `g : ℕ` and `c > 12`,
`T_g(n) / (n ^ (5(g - 1) / 2) * c ^ n) → 0` as `n → ∞`. -/
@[megatheorem_corollary]
theorem tendsto_rootedOrientableMapCount_div_of_gt_twelve (g : ℕ) {c : ℝ} (hc : 12 < c) :
    Tendsto
      (fun n : ℕ ↦
        (rootedOrientableMapCount g n : ℝ) /
          ((n : ℝ) ^ (5 * ((g : ℝ) - 1) / 2) * c ^ n))
      atTop (𝓝 0) := by
  have hc0 : 0 < c := by linarith
  have hpow : Tendsto (fun n : ℕ ↦ (12 / c) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hc0).mpr hc)
  have hprod := (tendsto_rootedOrientableMapCount_div g).mul hpow
  rw [mul_zero] at hprod
  refine hprod.congr fun n ↦ ?_
  rw [div_pow, div_mul_div_comm, mul_right_comm _ ((12 : ℝ) ^ n) (c ^ n)]
  exact mul_div_mul_right _ _ (by positivity)

/-- **Exponential growth-rate sharpness (`0 < c < 12`)**: for every `g : ℕ` and `0 < c < 12`,
`T_g(n) / (n ^ (5(g - 1) / 2) * c ^ n) → +∞` as `n → ∞`. -/
@[megatheorem_corollary]
theorem tendsto_rootedOrientableMapCount_div_of_lt_twelve (g : ℕ) {c : ℝ}
    (hc0 : 0 < c) (hc : c < 12) :
    Tendsto
      (fun n : ℕ ↦
        (rootedOrientableMapCount g n : ℝ) /
          ((n : ℝ) ^ (5 * ((g : ℝ) - 1) / 2) * c ^ n))
      atTop atTop := by
  have hpow : Tendsto (fun n : ℕ ↦ (12 / c) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc0).mpr hc)
  have hprod := Filter.Tendsto.pos_mul_atTop (orientableMapConst_pos g)
    (tendsto_rootedOrientableMapCount_div g) hpow
  refine hprod.congr fun n ↦ ?_
  rw [div_pow, div_mul_div_comm, mul_right_comm _ ((12 : ℝ) ^ n) (c ^ n)]
  exact mul_div_mul_right _ _ (by positivity)

end Corollaries

/-! ### 3. Unmarked Standard-Axiom Low-Edge Comparisons and Non-Degeneracy -/

section StandardAxiomCompanions

private lemma coeff_mul_of_lt_eq_zero {A B : ℚ⟦X⟧} {a b : ℕ}
    (hA : ∀ i < a, PowerSeries.coeff i A = 0)
    (hB : ∀ j < b, PowerSeries.coeff j B = 0) :
    (∀ k < a + b, PowerSeries.coeff k (A * B) = 0) ∧
      PowerSeries.coeff (a + b) (A * B) = PowerSeries.coeff a A * PowerSeries.coeff b B := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpab : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    rcases lt_or_ge p.1 a with h1 | h1
    · rw [hA p.1 h1, zero_mul]
    · rw [hB p.2 (by omega), mul_zero]
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_single (a, b) (fun p hp hne ↦ ?_) (fun hnot ↦ ?_)
    · have hpab : p.1 + p.2 = a + b := Finset.mem_antidiagonal.mp hp
      rcases lt_trichotomy p.1 a with h1 | h1 | h1
      · rw [hA p.1 h1, zero_mul]
      · exact absurd (Prod.ext h1 (by omega)) hne
      · rw [hB p.2 (by omega), mul_zero]
    · exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma coeff_eq_zero_of_mul_coeff_lt_eq_zero {D F : ℚ⟦X⟧} {m : ℕ}
    (hD : PowerSeries.constantCoeff D ≠ 0)
    (hm : ∀ k < m, PowerSeries.coeff k (D * F) = 0) :
    ∀ k < m, PowerSeries.coeff k F = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hmul : PowerSeries.coeff k (D * F) =
        PowerSeries.constantCoeff D * PowerSeries.coeff k F := by
      have h0 : ∀ i < 0, PowerSeries.coeff i D = 0 := fun i hi ↦ (Nat.not_lt_zero i hi).elim
      have hF : ∀ j < k, PowerSeries.coeff j F = 0 := fun j hj ↦ ih j hj (hj.trans hk)
      have hres := (coeff_mul_of_lt_eq_zero h0 hF).2
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hres
    rw [hm k hk] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left hD

private lemma coeff_two_mapRadical : PowerSeries.coeff 2 mapRadical = -18 := by
  rw [mapRadical_def, PowerSeries.coeff_succ_posSqrt]
  have hc2 : PowerSeries.coeff 2 (1 - 12 * PowerSeries.X : ℚ⟦X⟧) = 0 := by
    simp [PowerSeries.coeff_X]
  have hIco : Finset.Ico 1 2 = {1} := rfl
  rw [hc2, hIco, Finset.sum_singleton]
  simp only [← mapRadical_def, coeff_one_mapRadical]
  norm_num

private lemma coeff_mapRadical_sub_one_sq :
    (∀ k < 2, PowerSeries.coeff k ((mapRadical - 1) ^ 2) = 0) ∧
      PowerSeries.coeff 2 ((mapRadical - 1) ^ 2) = 36 := by
  have hA : ∀ i < 1, PowerSeries.coeff i (mapRadical - 1) = 0 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  have hmul := coeff_mul_of_lt_eq_zero hA hA
  have hc1 : PowerSeries.coeff 1 (mapRadical - 1) = -6 := by simp
  rw [sq, hmul.2, hc1] at *
  refine ⟨fun k hk ↦ hmul.1 k hk, by norm_num⟩

/-- Unmarked standard-axiom specialization of Tutte's planar generating-series identity for
`n ≤ 2`: `T_0(0) = 1`, `T_0(1) = 2`, and `T_0(2) = 9` match `[X^n] planarMapSeries`. -/
theorem coeff_rootedOrientableMapSeries_zero_le_two :
    ∀ n ≤ 2,
      PowerSeries.coeff n (rootedOrientableMapSeries 0) = PowerSeries.coeff n planarMapSeries := by
  intro n hn
  rw [coeff_rootedOrientableMapSeries, coeff_planarMapSeries]
  interval_cases n
  · simp [rootedOrientableMapCount_zero_zero]
  · simp [rootedOrientableMapCount_zero_one]
    norm_num [Nat.factorial]
  · simp [rootedOrientableMapCount_zero_two]
    norm_num [Nat.factorial]

/-- Unmarked standard-axiom specialization of the Arquès–Bender–Canfield toroidal generating-series
identity for `n ≤ 3`: `T_1(0) = 0`, `T_1(1) = 0`, `T_1(2) = 1`, and `T_1(3) = 20` match
`[X^n] toroidalMapSeries`. -/
theorem coeff_rootedOrientableMapSeries_one_le_three :
    ∀ n ≤ 3,
      PowerSeries.coeff n (rootedOrientableMapSeries 1) =
        PowerSeries.coeff n toroidalMapSeries := by
  have hD0 : PowerSeries.constantCoeff (12 * mapRadical ^ 2 * (mapRadical + 2)) ≠ 0 := by
    rw [constantCoeff_toroidalMapDenom]
    norm_num
  have hlt2 : ∀ k < 2, PowerSeries.coeff k toroidalMapSeries = 0 := by
    refine coeff_eq_zero_of_mul_coeff_lt_eq_zero hD0 fun k hk ↦ ?_
    rw [toroidalMapDenom_mul_toroidalMapSeries]
    exact coeff_mapRadical_sub_one_sq.1 k hk
  have hc2 : PowerSeries.coeff 2 toroidalMapSeries = 1 := by
    have h0 : ∀ i < 0,
        PowerSeries.coeff i (12 * mapRadical ^ 2 * (mapRadical + 2)) = 0 :=
      fun i hi ↦ (Nat.not_lt_zero i hi).elim
    have hprod := (coeff_mul_of_lt_eq_zero h0 hlt2).2
    rw [zero_add, toroidalMapDenom_mul_toroidalMapSeries, coeff_mapRadical_sub_one_sq.2,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_toroidalMapDenom] at hprod
    linarith
  have hc3 : PowerSeries.coeff 3 toroidalMapSeries = 20 := by
    have hden : 12 * mapRadical ^ 2 * (mapRadical + 2) =
        12 * (mapRadical + 2) - 144 * (PowerSeries.X * (mapRadical + 2)) := by
      rw [mapRadical_sq]
      ring
    have hden0 : PowerSeries.coeff 0 (12 * mapRadical ^ 2 * (mapRadical + 2)) = 36 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_toroidalMapDenom]
    have hden1 : PowerSeries.coeff 1 (12 * mapRadical ^ 2 * (mapRadical + 2)) = -504 := by
      have hX1 : PowerSeries.coeff 1 (PowerSeries.X * (mapRadical + 2)) =
          PowerSeries.coeff 0 (mapRadical + 2) :=
        PowerSeries.coeff_succ_X_mul 0 (mapRadical + 2)
      rw [hden, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, hX1,
        ← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2]
      simp
      norm_num
    have had3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    have hmul3 : PowerSeries.coeff 3
        ((12 * mapRadical ^ 2 * (mapRadical + 2)) * toroidalMapSeries) =
        PowerSeries.coeff 0 (12 * mapRadical ^ 2 * (mapRadical + 2)) *
            PowerSeries.coeff 3 toroidalMapSeries +
          PowerSeries.coeff 1 (12 * mapRadical ^ 2 * (mapRadical + 2)) *
            PowerSeries.coeff 2 toroidalMapSeries := by
      rw [PowerSeries.coeff_mul, had3]
      simp [hlt2 0 (by decide), hlt2 1 (by decide)]
    have hrhs3 : PowerSeries.coeff 3 ((mapRadical - 1) ^ 2) = 216 := by
      rw [sq, PowerSeries.coeff_mul, had3]
      simp [coeff_two_mapRadical]
      norm_num
    rw [toroidalMapDenom_mul_toroidalMapSeries, hrhs3, hden0, hden1, hc2] at hmul3
    linarith
  intro n hn
  rw [coeff_rootedOrientableMapSeries]
  interval_cases n
  · simp [rootedOrientableMapCount_succ_zero 0, hlt2 0 (by decide)]
  · rw [rootedOrientableMapCount_one_one, hlt2 1 (by decide)]
    norm_num
  · simp [rootedOrientableMapCount_one_two, hc2]
  · simp [rootedOrientableMapCount_one_three, hc3]

/-- Unmarked standard-axiom specialization of Canfield's genus-`2` generating-series identity for
`n ≤ 4`: `T_2(n) = 0` for `n ≤ 3` and `T_2(4) = 21` match `[X^n] genusTwoMapSeries`. -/
theorem coeff_rootedOrientableMapSeries_two_le_four :
    ∀ n ≤ 4,
      PowerSeries.coeff n (rootedOrientableMapSeries 2) =
        PowerSeries.coeff n genusTwoMapSeries := by
  have hpow4 : (∀ k < 4, PowerSeries.coeff k ((mapRadical - 1) ^ 4) = 0) ∧
      PowerSeries.coeff 4 ((mapRadical - 1) ^ 4) = 1296 := by
    have hsq := coeff_mapRadical_sub_one_sq
    have hmul := coeff_mul_of_lt_eq_zero hsq.1 hsq.1
    rw [show (mapRadical - 1) ^ 4 = (mapRadical - 1) ^ 2 * (mapRadical - 1) ^ 2 by ring]
    exact ⟨fun k hk ↦ hmul.1 k hk, by rw [hmul.2, hsq.2]; norm_num⟩
  let M : ℚ⟦X⟧ := (mapRadical + 1) ^ 2 * Polynomial.aeval mapRadical genusTwoNumeratorPoly
  have hM0 : PowerSeries.coeff 0 M = 3024 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [M, map_mul, map_pow, map_add, constantCoeff_mapRadical, map_one,
      genusTwoNumeratorPoly_def, Polynomial.aeval_X, map_ofNat]
    norm_num
  have hrhs : (∀ k < 4, PowerSeries.coeff k ((mapRadical - 1) ^ 4 * M) = 0) ∧
      PowerSeries.coeff 4 ((mapRadical - 1) ^ 4 * M) = 3919104 := by
    have h0 : ∀ j < 0, PowerSeries.coeff j M = 0 := fun j hj ↦ (Nat.not_lt_zero j hj).elim
    have hmul := coeff_mul_of_lt_eq_zero hpow4.1 h0
    refine ⟨fun k hk ↦ hmul.1 k hk, ?_⟩
    rw [add_zero] at hmul
    rw [hmul.2, hpow4.2, hM0]
    norm_num
  have hD0 : PowerSeries.constantCoeff (2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4) ≠ 0 := by
    rw [constantCoeff_genusTwoMapDenom]
    norm_num
  have hlt4 : ∀ k < 4, PowerSeries.coeff k genusTwoMapSeries = 0 := by
    refine coeff_eq_zero_of_mul_coeff_lt_eq_zero hD0 fun k hk ↦ ?_
    rw [genusTwoMapDenom_mul_genusTwoMapSeries, mul_assoc]
    exact hrhs.1 k hk
  have hc4 : PowerSeries.coeff 4 genusTwoMapSeries = 21 := by
    have h0 : ∀ i < 0,
        PowerSeries.coeff i (2304 * mapRadical ^ 7 * (mapRadical + 2) ^ 4) = 0 :=
      fun i hi ↦ (Nat.not_lt_zero i hi).elim
    have hmul := (coeff_mul_of_lt_eq_zero h0 hlt4).2
    rw [zero_add, genusTwoMapDenom_mul_genusTwoMapSeries, mul_assoc, show (mapRadical + 1) ^ 2 *
      Polynomial.aeval mapRadical genusTwoNumeratorPoly = M from rfl, hrhs.2,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_genusTwoMapDenom] at hmul
    linarith
  intro n hn
  rw [coeff_rootedOrientableMapSeries]
  interval_cases n
  · simp [rootedOrientableMapCount_eq_zero_of_lt_two_mul (g := 2) (n := 0) (by decide),
      hlt4 0 (by decide)]
  · simp [rootedOrientableMapCount_eq_zero_of_lt_two_mul (g := 2) (n := 1) (by decide),
      hlt4 1 (by decide)]
  · simp [rootedOrientableMapCount_eq_zero_of_lt_two_mul (g := 2) (n := 2) (by decide),
      hlt4 2 (by decide)]
  · simp [rootedOrientableMapCount_eq_zero_of_lt_two_mul (g := 2) (n := 3) (by decide),
      hlt4 3 (by decide)]
  · simp [rootedOrientableMapCount_two_four, hc4]

/-- Universe-independent non-degeneracy witness at `(g, n) = (2, 4)`: in every type universe `u`,
there are exactly `21` isomorphism classes of connected pointed `RibbonGraph.{u}` maps of genus
`2` and `4` edges. -/
theorem card_pointedTypeSetoid_two_four_eq :
    Nat.card (Quotient (PointedRibbonGraph.pointedTypeSetoid.{u} 2 4)) = 21 := by
  rw [Nat.card_congr (PointedRibbonGraph.equivRootedOrientableMapClass 2 (by decide : 0 < 4)),
    Nat.card_eq_fintype_card, ← rootedOrientableMapCount_def, rootedOrientableMapCount_two_four]

end StandardAxiomCompanions

end PaperLib.RootedMap
