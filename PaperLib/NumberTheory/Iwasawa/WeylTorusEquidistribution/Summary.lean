module

public import PaperLib.NumberTheory.Iwasawa.WeylTorusEquidistribution.FourierTorus
public import PaperLib.NumberTheory.Iwasawa.WeylTorusEquidistribution.HaarNormality
public import PaperLib.NumberTheory.Iwasawa.WeylTorusEquidistribution.PadicDigits

/-!
# Joint $p$-Adic Normality, Digit-and-Tail Prescription, and Sector Wall-Crossing

This headline synthesis module unifies multi-dimensional harmonic analysis on `UnitAddTorus d`
(`FourierTorus`), canonical $p$-adic truncation and finite-level Weyl sum arithmetic
(`PadicDigits`), and normalized additive Haar measure / Borel--Cantelli normality on `ℤ_[p]`
(`HaarNormality`) to establish the complete normal-number engine of B. Ferrero and L. C. Washington
(*Ann. of Math.* (2) **109** (1979), 377--395, §2) and L. C. Washington (*Introduction to
Cyclotomic Fields*, 2nd ed., GTM 83, Springer, 1997, §7.5, Theorem 7.13 and Lemma 7.14), resting on
H. Weyl (*Math. Ann.* **77** (1916), 313--352) and L. Kuipers and H. Niederreiter (*Uniform
Distribution of Sequences*, Wiley-Interscience, 1974). All results are proved unconditionally under
standard Lean axioms.

## Main declarations

* `IsJointlyPadicNormal`, `isJointlyPadicNormal_iff_weylCesaro`,
  `isJointlyPadicNormal_iff_padicWeylCesaro1D`: joint $p$-adic normality via torus
  equidistribution of `padicTorusOrbit p α`, and multi- and one-dimensional Weyl Cesàro criteria.
* `IsJointlyPadicNormal.infinite_mem_of_isOpen`, `IsJointlyPadicNormal.denseRange_padicTorusOrbit`,
  `IsJointlyPadicNormal.linearIndependent_int`, `IsJointlyPadicNormal.map_intMatrix`,
  `IsJointlyPadicNormal.comp_injective`, `IsJointlyPadicNormal.single_coord`: topological density,
  necessity of $\mathbb{Z}$-linear independence, and integer-matrix / subtuple invariance.
* `ae_isJointlyPadicNormal_mul`, `exists_unit_multiple_isJointlyPadicNormal`,
  `exists_unit_multiple_isJointlyPadicNormal_iff`: Washington's Lemma 7.14 on Haar-a.e. and
  unit-multiple joint normality.
* `IsJointlyPadicNormal.infinite_digit_and_tail_approx`, `IsJointlyPadicNormal.infinite_digit_eq`,
  `IsJointlyPadicNormal.infinite_digit_word_eq`,
  `exists_unit_multiple_infinite_digit_and_tail_approx`: Washington's Theorem 7.13 on simultaneous
  digit, reverse-tail, and multi-step base-$p$ word prescription.
* `HasPadicSectorFloorCRT`, `exists_unit_and_levels_sector_wall_crossing`,
  `exists_unit_and_levels_nat_div_wall_crossing`, `exists_unit_and_levels_zmod_wall_crossing`:
  master non-collinear sector wall-crossing theorem for Ferrero--Washington.
* `isJointlyPadicNormal_fin_zero`, `exists_isJointlyPadicNormal_singleton`,
  `exists_isJointlyPadicNormal_two_dim`, `IsJointlyPadicNormal.coe_notMem_range_ratCast`,
  `not_isJointlyPadicNormal_zero`, `not_isJointlyPadicNormal_one`,
  `not_isJointlyPadicNormal_neg_one`, `not_exists_unit_multiple_isJointlyPadicNormal_one_two`:
  unconditional producers, irrationality of 1D normal $p$-adic integers, and sharpness results.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Iwasawa.WeylTorusEquidistribution

/-! ### 1. Joint $p$-Adic Normality, Weyl Characterizations, Density, and Linear Invariance -/

section JointPadicNormality

/-- A finite family `α : d → ℤ_[p]` of $p$-adic integers is **jointly $p$-adic normal** (Ferrero
and Washington 1979, §2, Washington GTM 83, §7.5) if its canonical $p$-adic truncation orbit
`padicTorusOrbit p α : ℕ → UnitAddTorus d` is equidistributed with respect to the normalized Haar
probability measure `torusHaar d` on `UnitAddTorus d`. -/
def IsJointlyPadicNormal (p : ℕ) [Fact p.Prime] {d : Type*} [Fintype d]
    (α : d → ℤ_[p]) : Prop :=
  IsEquidistributedOnTorus (padicTorusOrbit p α)

/-- Definitional expansion of `IsJointlyPadicNormal` as torus equidistribution of
`padicTorusOrbit p α`. -/
theorem isJointlyPadicNormal_def (p : ℕ) [Fact p.Prime] {d : Type*} [Fintype d]
    (α : d → ℤ_[p]) :
    IsJointlyPadicNormal p α ↔ IsEquidistributedOnTorus (padicTorusOrbit p α) :=
  Iff.rfl

/-- Real continuous test-function characterization of joint $p$-adic normality on
`UnitAddTorus d`. -/
theorem isJointlyPadicNormal_iff_continuousMap (p : ℕ) [Fact p.Prime] {d : Type*} [Fintype d]
    (α : d → ℤ_[p]) :
    IsJointlyPadicNormal p α ↔
      ∀ f : C(UnitAddTorus d, ℝ),
        Filter.Tendsto
          (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ n ∈ Finset.range (N + 1), f (padicTorusOrbit p α n))
          Filter.atTop
          (nhds (∫ u, f u ∂torusHaar d)) :=
  Iff.rfl

/-- Complex continuous test-function characterization of joint $p$-adic normality on
`UnitAddTorus d`. -/
theorem isJointlyPadicNormal_iff_complex (p : ℕ) [Fact p.Prime] {d : Type*} [Fintype d]
    (α : d → ℤ_[p]) :
    IsJointlyPadicNormal p α ↔
      ∀ g : C(UnitAddTorus d, ℂ),
        Filter.Tendsto
          (fun N : ℕ ↦ ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), g (padicTorusOrbit p α n))
          Filter.atTop
          (nhds (∫ u, g u ∂torusHaar d)) := by
  rw [isJointlyPadicNormal_def, isEquidistributedOnTorus_iff_complex]

/-- **Multivariate-to-1D Weyl Cesàro reduction**: at every character frequency `m : d → ℤ` and
horizon `N : ℕ`, the multi-dimensional torus Weyl average of `padicTorusOrbit p α` equals the
one-dimensional $p$-adic Weyl average `padicWeylCesaro1D p (∑ i, m i • α i) N`. -/
theorem weylCesaro_padicTorusOrbit_eq_padicWeylCesaro1D (p : ℕ) [Fact p.Prime]
    {d : Type*} [Fintype d] (α : d → ℤ_[p]) (m : d → ℤ) (N : ℕ) :
    weylCesaro (padicTorusOrbit p α) m N = padicWeylCesaro1D p (∑ i, m i • α i) N := by
  change ((N + 1 : ℂ))⁻¹ *
      (∑ n ∈ Finset.range (N + 1), UnitAddTorus.mFourier m (padicTorusOrbit p α n)) =
    padicWeylCesaro1D p (∑ i, m i • α i) N
  rw [padicWeylCesaro1D_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mFourier_padicTorusOrbit_eq_fourier_sum, padicFrac_def]

/-- **Multi-dimensional Weyl criterion for joint $p$-adic normality** (Weyl 1916, Washington
GTM 83, Proposition 7.12): `α : d → ℤ_[p]` is jointly $p$-adic normal if and only if
`weylCesaro (padicTorusOrbit p α) m` tends to `0` for every non-zero `m : d → ℤ`. -/
theorem isJointlyPadicNormal_iff_weylCesaro (p : ℕ) [Fact p.Prime] {d : Type*} [Fintype d]
    (α : d → ℤ_[p]) :
    IsJointlyPadicNormal p α ↔
      ∀ m : d → ℤ, m ≠ 0 →
        Filter.Tendsto (weylCesaro (padicTorusOrbit p α) m) Filter.atTop (nhds 0) := by
  rw [isJointlyPadicNormal_def, isEquidistributedOnTorus_iff_weylCesaro]

/-- **One-dimensional $p$-adic Weyl criterion for joint $p$-adic normality** (Ferrero and
Washington 1979, §2, Washington GTM 83, §7.5): `α : d → ℤ_[p]` is jointly $p$-adic normal if and
only if `padicWeylCesaro1D p (∑ i, m i • α i)` tends to `0` for every non-zero `m : d → ℤ`. -/
theorem isJointlyPadicNormal_iff_padicWeylCesaro1D (p : ℕ) [Fact p.Prime] {d : Type*} [Fintype d]
    (α : d → ℤ_[p]) :
    IsJointlyPadicNormal p α ↔
      ∀ m : d → ℤ, m ≠ 0 →
        Filter.Tendsto (padicWeylCesaro1D p (∑ i, m i • α i)) Filter.atTop (nhds 0) := by
  rw [isJointlyPadicNormal_iff_weylCesaro]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · rw [← funext (weylCesaro_padicTorusOrbit_eq_padicWeylCesaro1D p α m)]
    exact h m hm
  · rw [funext (weylCesaro_padicTorusOrbit_eq_padicWeylCesaro1D p α m)]
    exact h m hm

/-- The $p$-adic torus orbit of a jointly $p$-adic normal tuple visits every non-empty open subset
`U ⊆ UnitAddTorus d` infinitely often. -/
theorem IsJointlyPadicNormal.infinite_mem_of_isOpen {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α)
    {U : Set (UnitAddTorus d)} (hU : IsOpen U) (hne : U.Nonempty) :
    {n : ℕ | padicTorusOrbit p α n ∈ U}.Infinite :=
  IsEquidistributedOnTorus.infinite_mem_of_isOpen hα hU hne

/-- For every threshold `N₀ : ℕ` and every non-empty open set `U ⊆ UnitAddTorus d`, the orbit of a
jointly $p$-adic normal tuple visits `U` at some index `n ≥ N₀`. -/
theorem IsJointlyPadicNormal.exists_ge_mem_of_isOpen {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α)
    (N₀ : ℕ) {U : Set (UnitAddTorus d)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n : ℕ, N₀ ≤ n ∧ padicTorusOrbit p α n ∈ U := by
  have hinf : ({n : ℕ | padicTorusOrbit p α n ∈ U} \ (Finset.range N₀ : Set ℕ)).Infinite :=
    (hα.infinite_mem_of_isOpen hU hne).sdiff (Finset.finite_toSet (Finset.range N₀))
  obtain ⟨n, hn_mem, hn_not_lt⟩ := hinf.nonempty
  have hge : N₀ ≤ n := by
    by_contra hlt
    exact hn_not_lt (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
  exact ⟨n, hge, hn_mem⟩

/-- For every non-empty open set `U ⊆ UnitAddTorus d`, the orbit of a jointly $p$-adic normal tuple
visits `U` at some positive index `1 ≤ n`. -/
theorem IsJointlyPadicNormal.exists_pos_mem_of_isOpen {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α)
    {U : Set (UnitAddTorus d)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n : ℕ, 1 ≤ n ∧ padicTorusOrbit p α n ∈ U :=
  hα.exists_ge_mem_of_isOpen 1 hU hne

/-- The $p$-adic torus orbit of a jointly $p$-adic normal tuple is topologically dense in
`UnitAddTorus d`. -/
theorem IsJointlyPadicNormal.denseRange_padicTorusOrbit {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α) :
    DenseRange (padicTorusOrbit p α) :=
  IsEquidistributedOnTorus.denseRange hα

/-- **Necessity of $\mathbb{Z}$-linear independence** (arbitrary finite index type): every jointly
$p$-adic normal family `α : d → ℤ_[p]` is linearly independent over `ℤ`. -/
theorem IsJointlyPadicNormal.linearIndependent_int_fintype {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α) :
    LinearIndependent ℤ α := by
  rw [Fintype.linearIndependent_iff]
  intro m hm_zero
  by_contra hnot
  have hm_ne : m ≠ 0 := fun h0 ↦ hnot (fun i ↦ congrFun h0 i)
  have htend0 := (isJointlyPadicNormal_iff_padicWeylCesaro1D p α).mp hα m hm_ne
  rw [hm_zero] at htend0
  exact not_tendsto_padicWeylCesaro1D_zero p htend0

/-- **Necessity of $\mathbb{Z}$-linear independence** (`Fin r` specialization): every jointly
$p$-adic normal tuple `α : Fin r → ℤ_[p]` is linearly independent over `ℤ`. -/
theorem IsJointlyPadicNormal.linearIndependent_int {p r : ℕ} [Fact p.Prime]
    {α : Fin r → ℤ_[p]} (hα : IsJointlyPadicNormal p α) :
    LinearIndependent ℤ α :=
  hα.linearIndependent_int_fintype

/-- Every coordinate `α i` of a jointly $p$-adic normal family is non-zero in `ℤ_[p]`. -/
theorem IsJointlyPadicNormal.coord_ne_zero {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α) (i : d) :
    α i ≠ 0 :=
  hα.linearIndependent_int_fintype.ne_zero i

/-- Distinct coordinates of a jointly $p$-adic normal family are distinct elements of `ℤ_[p]`. -/
theorem IsJointlyPadicNormal.injective {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α) :
    Function.Injective α :=
  hα.linearIndependent_int_fintype.injective

/-- **Transpose-injective integer-matrix invariance**: if `α : d₂ → ℤ_[p]` is jointly $p$-adic
normal and `A : d₁ → d₂ → ℤ` is an integer matrix whose transpose
`m ↦ fun j ↦ ∑ i, m i * A i j` has trivial kernel, then the transformed tuple
`fun i ↦ ∑ j, A i j • α j` is jointly $p$-adic normal. -/
theorem IsJointlyPadicNormal.map_intMatrix {p : ℕ} [Fact p.Prime]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] {α : d₂ → ℤ_[p]}
    (hα : IsJointlyPadicNormal p α) (A : d₁ → d₂ → ℤ)
    (hA : ∀ m : d₁ → ℤ, (fun j : d₂ ↦ ∑ i : d₁, m i * A i j) = 0 → m = 0) :
    IsJointlyPadicNormal p (fun i : d₁ ↦ ∑ j : d₂, A i j • α j) := by
  rw [isJointlyPadicNormal_iff_padicWeylCesaro1D]
  intro m hm
  let m' : d₂ → ℤ := fun j ↦ ∑ i : d₁, m i * A i j
  have hm'_ne : m' ≠ 0 := fun h0 ↦ hm (hA m h0)
  have hcomb :
      (∑ i : d₁, m i • ∑ j : d₂, A i j • α j) = ∑ j : d₂, m' j • α j := by
    calc (∑ i : d₁, m i • ∑ j : d₂, A i j • α j)
        = ∑ i : d₁, ∑ j : d₂, (m i * A i j) • α j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul]
      _ = ∑ j : d₂, ∑ i : d₁, (m i * A i j) • α j := Finset.sum_comm
      _ = ∑ j : d₂, m' j • α j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact Finset.sum_smul.symm
  rw [hcomb]
  exact (isJointlyPadicNormal_iff_padicWeylCesaro1D p α).mp hα m' hm'_ne

/-- **Subtuple and permutation invariance**: precomposing a jointly $p$-adic normal family
`α : d₂ → ℤ_[p]` with any injective map `e : d₁ → d₂` preserves joint $p$-adic normality. -/
theorem IsJointlyPadicNormal.comp_injective {p : ℕ} [Fact p.Prime]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] {α : d₂ → ℤ_[p]}
    (hα : IsJointlyPadicNormal p α) {e : d₁ → d₂} (he : Function.Injective e) :
    IsJointlyPadicNormal p (α ∘ e) := by
  classical
  let A : d₁ → d₂ → ℤ := fun i j ↦ if e i = j then 1 else 0
  have hA_ker : ∀ m : d₁ → ℤ, (fun j : d₂ ↦ ∑ i : d₁, m i * A i j) = 0 → m = 0 := by
    intro m hm0
    ext i₀
    have eval_e := congrFun hm0 (e i₀)
    have hsum : (∑ i : d₁, m i * A i (e i₀)) = m i₀ := by
      have hterm : ∀ i : d₁, m i * A i (e i₀) = if i = i₀ then m i else 0 := by
        intro i
        dsimp only [A]
        rw [he.eq_iff]
        split_ifs
        · exact mul_one (m i)
        · exact mul_zero (m i)
      simp_rw [hterm]
      simp
    simpa [hsum] using eval_e
  have hmap := hα.map_intMatrix A hA_ker
  have heq : (fun i : d₁ ↦ ∑ j : d₂, A i j • α j) = α ∘ e := by
    ext i
    dsimp only [A, Function.comp_apply]
    have hterm : ∀ j : d₂, (if e i = j then (1 : ℤ) else 0) • α j =
        if e i = j then α j else 0 := by
      intro j
      split_ifs
      · exact one_smul ℤ (α j)
      · exact zero_smul ℤ (α j)
    simp_rw [hterm]
    simp
  rwa [heq] at hmap

/-- **Marginal 1D normality**: every individual coordinate `α i` of a jointly $p$-adic normal
family `α : d → ℤ_[p]` is $1$-dimensionally $p$-adic normal as the singleton tuple `![α i]`. -/
theorem IsJointlyPadicNormal.single_coord {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α) (i : d) :
    IsJointlyPadicNormal p ![(α i)] := by
  have he : Function.Injective (fun _ : Fin 1 ↦ i) :=
    fun x y _ ↦ Subsingleton.elim x y
  have hcomp := hα.comp_injective he
  have heq : α ∘ (fun _ : Fin 1 ↦ i) = ![(α i)] := by
    ext x
    fin_cases x
    rfl
  rwa [heq] at hcomp

/-- **Sign invariance**: negating a jointly $p$-adic normal family preserves joint $p$-adic
normality. -/
theorem IsJointlyPadicNormal.neg {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α) :
    IsJointlyPadicNormal p (-α) := by
  rw [isJointlyPadicNormal_iff_padicWeylCesaro1D]
  intro m hm
  have hneg_ne : -m ≠ 0 := neg_ne_zero.mpr hm
  have hsum : (∑ i : d, m i • (-α) i) = ∑ i : d, (-m) i • α i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.neg_apply, smul_neg, neg_smul]
  rw [hsum]
  exact (isJointlyPadicNormal_iff_padicWeylCesaro1D p α).mp hα (-m) hneg_ne

/-- **Non-zero integer scaling invariance**: scaling a jointly $p$-adic normal family by any
non-zero integer `k ≠ 0` preserves joint $p$-adic normality. -/
theorem IsJointlyPadicNormal.zsmul_of_ne_zero {p : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] {α : d → ℤ_[p]} (hα : IsJointlyPadicNormal p α)
    {k : ℤ} (hk : k ≠ 0) :
    IsJointlyPadicNormal p (k • α) := by
  rw [isJointlyPadicNormal_iff_padicWeylCesaro1D]
  intro m hm
  let m' : d → ℤ := fun i ↦ m i * k
  have hm'_ne : m' ≠ 0 := by
    rcases Function.ne_iff.mp hm with ⟨i₀, hi₀⟩
    intro h0
    exact mul_ne_zero hi₀ hk (congrFun h0 i₀)
  have hsum : (∑ i : d, m i • (k • α) i) = ∑ i : d, m' i • α i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Pi.smul_apply, m']
    rw [mul_smul]
  rw [hsum]
  exact (isJointlyPadicNormal_iff_padicWeylCesaro1D p α).mp hα m' hm'_ne

end JointPadicNormality

/-! ### 2. Washington's Lemma 7.14: Haar-a.e. and Unit-Multiple Joint $p$-Adic Normality -/

section HaarAndUnitMultiples

/-- **Washington's Lemma 7.14 (Haar-almost-everywhere joint normality)** (Ferrero and Washington
1979, §2, Washington GTM 83, §7.5, Lemma 7.14): for any $\mathbb{Z}$-linearly independent tuple
`β : Fin r → ℤ_[p]`, `fun j ↦ η * β j` is jointly $p$-adic normal for `padicIntHaar p`-almost
every `η ∈ ℤ_[p]`. -/
theorem ae_isJointlyPadicNormal_mul (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {r : ℕ}
    (β : Fin r → ℤ_[p]) (hβ : LinearIndependent ℤ β) :
    ∀ᵐ η ∂(padicIntHaar p), IsJointlyPadicNormal p (fun j ↦ η * β j) := by
  filter_upwards [ae_tendsto_padicWeylCesaro1D_linearCombination p β hβ] with η hη
  exact (isJointlyPadicNormal_iff_padicWeylCesaro1D p (fun j ↦ η * β j)).mpr hη

/-- For every non-zero `γ : ℤ_[p]`, the singleton `![η * γ]` is $1$-dimensionally $p$-adic normal
for `padicIntHaar p`-almost every `η ∈ ℤ_[p]`. -/
theorem ae_isJointlyPadicNormal_singleton_mul (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {γ : ℤ_[p]} (hγ : γ ≠ 0) :
    ∀ᵐ η ∂(padicIntHaar p), IsJointlyPadicNormal p ![η * γ] := by
  have hlin : LinearIndependent ℤ (![γ] : Fin 1 → ℤ_[p]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, zsmul_eq_mul] at hg
    have hg0 : g 0 = 0 := by
      rcases mul_eq_zero.mp hg with hcast | hγ0
      · exact Int.cast_eq_zero.mp hcast
      · exact False.elim (hγ hγ0)
    exact Subsingleton.elim i 0 ▸ hg0
  filter_upwards [ae_isJointlyPadicNormal_mul p ![γ] hlin] with η hη
  have heq : (fun j : Fin 1 ↦ η * (![γ] j)) = ![η * γ] := by
    ext j
    fin_cases j
    rfl
  rwa [heq] at hη

/-- **Borel's Normal Number Theorem in $\mathbb{Z}_p$**: `padicIntHaar p`-almost every $p$-adic
integer `η ∈ ℤ_[p]` is $1$-dimensionally $p$-adic normal. -/
theorem ae_isJointlyPadicNormal_singleton (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    ∀ᵐ η ∂(padicIntHaar p), IsJointlyPadicNormal p ![η] := by
  filter_upwards [ae_isJointlyPadicNormal_singleton_mul p (one_ne_zero : (1 : ℤ_[p]) ≠ 0)] with
    η hη
  simpa only [mul_one] using hη

/-- **Washington's Lemma 7.14 (Unit-multiple joint normality)** (Ferrero and Washington 1979, §2,
Washington GTM 83, §7.5): for every prime `p` and every $\mathbb{Z}$-linearly independent tuple
`β : Fin r → ℤ_[p]`, there exists a $p$-adic unit `η : ℤ_[p]ˣ` such that
`fun j ↦ (η : ℤ_[p]) * β j` is jointly $p$-adic normal. -/
theorem exists_unit_multiple_isJointlyPadicNormal (p : ℕ) [Fact p.Prime]
    {r : ℕ} (β : Fin r → ℤ_[p]) (hβ : LinearIndependent ℤ β) :
    ∃ η : ℤ_[p]ˣ, IsJointlyPadicNormal p (fun j ↦ (η : ℤ_[p]) * β j) := by
  obtain ⟨η, hη⟩ := exists_unit_multiple_padicWeylCesaro1D_tendsto_zero p β hβ
  exact ⟨η, (isJointlyPadicNormal_iff_padicWeylCesaro1D p _).mpr hη⟩

/-- Converse to `exists_unit_multiple_isJointlyPadicNormal`: if some unit multiple
`fun j ↦ (η : ℤ_[p]) * β j` is jointly $p$-adic normal, then `β` is linearly independent over
`ℤ`. -/
theorem linearIndependent_int_of_exists_unit_multiple_isJointlyPadicNormal (p : ℕ) [Fact p.Prime]
    {r : ℕ} {β : Fin r → ℤ_[p]}
    (h : ∃ η : ℤ_[p]ˣ, IsJointlyPadicNormal p (fun j ↦ (η : ℤ_[p]) * β j)) :
    LinearIndependent ℤ β := by
  obtain ⟨η, hη⟩ := h
  have hlin := hη.linearIndependent_int
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro g hg
  apply hlin g
  calc (∑ j : Fin r, g j • ((η : ℤ_[p]) * β j))
      = (η : ℤ_[p]) * ∑ j : Fin r, g j • β j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
    _ = 0 := by rw [hg, mul_zero]

/-- **Exact $\mathbb{Z}$-linear independence characterization of unit-multiple joint normality**:
a tuple `β : Fin r → ℤ_[p]` admits a unit `η : ℤ_[p]ˣ` making `fun j ↦ (η : ℤ_[p]) * β j` jointly
$p$-adic normal if and only if `β` is linearly independent over `ℤ`. -/
theorem exists_unit_multiple_isJointlyPadicNormal_iff (p : ℕ) [Fact p.Prime]
    {r : ℕ} (β : Fin r → ℤ_[p]) :
    (∃ η : ℤ_[p]ˣ, IsJointlyPadicNormal p (fun j ↦ (η : ℤ_[p]) * β j)) ↔
      LinearIndependent ℤ β :=
  ⟨linearIndependent_int_of_exists_unit_multiple_isJointlyPadicNormal p,
    exists_unit_multiple_isJointlyPadicNormal p β⟩

end HaarAndUnitMultiples

/-! ### 3. Washington's Theorem 7.13: Simultaneous Digit, Tail, and Word Prescription -/

section DigitAndTailPrescription

/-- **Washington's Theorem 7.13 (Simultaneous Digit and Fractional-Tail Approximation)**
(Washington GTM 83, §7.5, Theorem 7.13): if `α : Fin r → ℤ_[p]` is jointly $p$-adic normal, then
for any target base-$p$ digits `c : Fin r → ℕ` with `c j < p`, any tail targets `t : Fin r → ℝ` in
`(0, 1)`, and any tolerance `ε > 0` satisfying `0 < t j - ε` and `t j + ε < 1`, there are
infinitely many `n : ℕ` such that `(α j).digit n = c j` and `|padicTailFrac p (α j) n - t j| < ε`
hold simultaneously for all `j : Fin r`. -/
theorem IsJointlyPadicNormal.infinite_digit_and_tail_approx {p r : ℕ} [Fact p.Prime]
    {α : Fin r → ℤ_[p]} (hα : IsJointlyPadicNormal p α)
    (c : Fin r → ℕ) (hc : ∀ j, c j < p)
    (t : Fin r → ℝ) (ht : ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (ht_lo : ∀ j, 0 < t j - ε) (ht_hi : ∀ j, t j + ε < 1) :
    {n : ℕ | ∀ j : Fin r,
      (α j).digit n = c j ∧ |padicTailFrac p (α j) n - t j| < ε}.Infinite := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let W : Fin r → Set (AddCircle (1 : ℝ)) := fun j ↦
    QuotientAddGroup.mk '' Set.Ioo (((c j : ℝ) + t j - ε) / (p : ℝ))
      (((c j : ℝ) + t j + ε) / (p : ℝ))
  let U : Set (UnitAddTorus (Fin r)) := Set.pi Set.univ W
  have hU_open : IsOpen U :=
    isOpen_set_pi Set.finite_univ (fun j _ ↦ QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  have hU_ne : U.Nonempty := by
    refine ⟨fun j ↦ ((((c j : ℝ) + t j) / (p : ℝ) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    intro j _
    refine ⟨((c j : ℝ) + t j) / (p : ℝ), ?_, rfl⟩
    exact ⟨div_lt_div_of_pos_right (by linarith) hp_pos,
      div_lt_div_of_pos_right (by linarith) hp_pos⟩
  refine (hα.infinite_mem_of_isOpen hU_open hU_ne).mono ?_
  intro n hn j
  have hj : (padicFrac p (α j) n : AddCircle (1 : ℝ)) ∈ W j := hn j (Set.mem_univ j)
  exact digit_eq_and_abs_padicTailFrac_sub_lt_of_mem_image_Ioo p (α j) n (c j) (t j) ε
    (hc j) (ht j) hε (ht_lo j) (ht_hi j) hj

/-- Strengthening of `IsJointlyPadicNormal.infinite_digit_and_tail_approx` removing the margin
side-conditions `0 < t j - ε` and `t j + ε < 1`: any `ε > 0` suffices once `t j ∈ (0, 1)`. -/
theorem IsJointlyPadicNormal.infinite_digit_and_tail_approx_of_mem_Ioo {p r : ℕ} [Fact p.Prime]
    {α : Fin r → ℤ_[p]} (hα : IsJointlyPadicNormal p α)
    (c : Fin r → ℕ) (hc : ∀ j, c j < p)
    (t : Fin r → ℝ) (ht : ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ∀ j : Fin r,
      (α j).digit n = c j ∧ |padicTailFrac p (α j) n - t j| < ε}.Infinite := by
  rcases r with _ | m
  · exact hα.infinite_digit_and_tail_approx c hc t ht hε
      (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
  · let margin : Fin (m + 1) → ℝ := fun j ↦ min (t j / 2) ((1 - t j) / 2)
    have hmargin_pos : ∀ j : Fin (m + 1), 0 < margin j := by
      intro j
      exact lt_min (by linarith [(ht j).1]) (by linarith [(ht j).2])
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty margin
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _ ↦ hmargin_pos j)
    let ε' : ℝ := min ε δ
    have hε'_pos : 0 < ε' := lt_min hε hδ_pos
    have hε'_le_ε : ε' ≤ ε := min_le_left ε δ
    have hε'_le_margin : ∀ j : Fin (m + 1), ε' ≤ margin j := fun j ↦
      (min_le_right ε δ).trans (Finset.inf'_le margin (Finset.mem_univ j))
    have ht_lo : ∀ j : Fin (m + 1), 0 < t j - ε' := by
      intro j
      have h1 : ε' ≤ t j / 2 := (hε'_le_margin j).trans (min_le_left _ _)
      linarith [(ht j).1]
    have ht_hi : ∀ j : Fin (m + 1), t j + ε' < 1 := by
      intro j
      have h2 : ε' ≤ (1 - t j) / 2 := (hε'_le_margin j).trans (min_le_right _ _)
      linarith [(ht j).2]
    refine (hα.infinite_digit_and_tail_approx c hc t ht hε'_pos ht_lo ht_hi).mono ?_
    intro n hn j
    exact ⟨(hn j).1, (hn j).2.trans_le hε'_le_ε⟩

/-- **Simultaneous Base-$p$ Digit Prescription**: for any jointly $p$-adic normal tuple
`α : Fin r → ℤ_[p]` and any digit vector `c : Fin r → ℕ` with `∀ j, c j < p`, there exist
infinitely many `n : ℕ` such that `(α j).digit n = c j` for every `j : Fin r`. -/
theorem IsJointlyPadicNormal.infinite_digit_eq {p r : ℕ} [Fact p.Prime]
    {α : Fin r → ℤ_[p]} (hα : IsJointlyPadicNormal p α)
    (c : Fin r → ℕ) (hc : ∀ j, c j < p) :
    {n : ℕ | ∀ j : Fin r, (α j).digit n = c j}.Infinite := by
  have ht : ∀ _ : Fin r, (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have ht_lo : ∀ _ : Fin r, (0 : ℝ) < 1 / 2 - 1 / 4 := fun _ ↦ by norm_num
  have ht_hi : ∀ _ : Fin r, (1 / 2 : ℝ) + 1 / 4 < 1 := fun _ ↦ by norm_num
  refine (hα.infinite_digit_and_tail_approx c hc (fun _ ↦ 1 / 2) ht hε ht_lo ht_hi).mono ?_
  intro n hn j
  exact (hn j).1

private lemma base_p_word_val_lt (p : ℕ) [Fact p.Prime] :
    ∀ (L : ℕ) (w : Fin L → ℕ), (∀ m, w m < p) →
      (∑ m : Fin L, w m * p ^ m.1) < p ^ L
  | 0, _, _ => by simp
  | k + 1, w, hw => by
    rw [Fin.sum_univ_castSucc]
    have ih := base_p_word_val_lt p k (fun m ↦ w m.castSucc) (fun m ↦ hw m.castSucc)
    have hlast : w (Fin.last k) + 1 ≤ p := Nat.succ_le_of_lt (hw (Fin.last k))
    have hpow : p ^ (Fin.last k).1 = p ^ k := rfl
    rw [hpow, pow_succ']
    calc (∑ i : Fin k, w i.castSucc * p ^ (i.castSucc).1) + w (Fin.last k) * p ^ k
        < p ^ k + w (Fin.last k) * p ^ k := Nat.add_lt_add_right ih _
      _ = (w (Fin.last k) + 1) * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) hlast

private lemma base_p_word_eq_of_sum_eq (p : ℕ) [hp : Fact p.Prime] :
    ∀ (L : ℕ) (u v : Fin L → ℕ), (∀ m, u m < p) → (∀ m, v m < p) →
      (∑ m : Fin L, u m * p ^ m.1) = (∑ m : Fin L, v m * p ^ m.1) → u = v
  | 0, u, v, _, _, _ => funext (fun m ↦ Fin.elim0 m)
  | k + 1, u, v, hu, hv, hsum => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum
    have hp_pos : 0 < p ^ k := pow_pos hp.out.pos k
    have h_u_lt : (∑ i : Fin k, u i.castSucc * p ^ i.1) < p ^ k :=
      base_p_word_val_lt p k (fun i ↦ u i.castSucc) (fun i ↦ hu i.castSucc)
    have h_v_lt : (∑ i : Fin k, v i.castSucc * p ^ i.1) < p ^ k :=
      base_p_word_val_lt p k (fun i ↦ v i.castSucc) (fun i ↦ hv i.castSucc)
    have hlast_eq : u (Fin.last k) = v (Fin.last k) := by
      have hdiv_u :
          ((∑ i : Fin k, u i.castSucc * p ^ i.1) + u (Fin.last k) * p ^ k) / (p ^ k) =
            u (Fin.last k) := by
        rw [Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt h_u_lt, zero_add]
      have hdiv_v :
          ((∑ i : Fin k, v i.castSucc * p ^ i.1) + v (Fin.last k) * p ^ k) / (p ^ k) =
            v (Fin.last k) := by
        rw [Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt h_v_lt, zero_add]
      have hcongr := congrArg (· / (p ^ k)) hsum
      simpa only [Fin.val_castSucc, Fin.val_last, hdiv_u, hdiv_v] using hcongr
    have hinit_sum :
        (∑ i : Fin k, u i.castSucc * p ^ i.1) = ∑ i : Fin k, v i.castSucc * p ^ i.1 := by
      simp only [Fin.val_castSucc, Fin.val_last, hlast_eq] at hsum
      exact add_right_cancel hsum
    have hinit_eq := base_p_word_eq_of_sum_eq p k (fun i ↦ u i.castSucc) (fun i ↦ v i.castSucc)
      (fun i ↦ hu i.castSucc) (fun i ↦ hv i.castSucc) hinit_sum
    ext m
    rcases Fin.lastCases (motive := fun m ↦ u m = v m) hlast_eq
      (fun i ↦ congrFun hinit_eq i) m with h
    exact h

private lemma pow_mul_padicFrac_shift_eq (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    ∀ k : ℕ,
      (p : ℝ) ^ (k + 1) * padicFrac p α (n + k) =
        padicTailFrac p α n +
          ((∑ m : Fin (k + 1), α.digit (n + m.1) * p ^ m.1 : ℕ) : ℝ)
  | 0 => by
    rw [Fin.sum_univ_one]
    simp only [zero_add, pow_one, Fin.val_zero, pow_zero, mul_one]
    exact mul_padicFrac_eq_tail_add_digit p α n
  | k + 1 => by
    have ih := pow_mul_padicFrac_shift_eq p α n k
    have hstep := mul_padicFrac_eq_tail_add_digit p α (n + k + 1)
    rw [padicTailFrac_succ] at hstep
    rw [← add_assoc n k 1]
    calc (p : ℝ) ^ (k + 1 + 1) * padicFrac p α (n + k + 1)
        = (p : ℝ) ^ (k + 1) * ((p : ℝ) * padicFrac p α (n + k + 1)) := by
          rw [pow_succ']
          ring
      _ = (p : ℝ) ^ (k + 1) * (padicFrac p α (n + k) + (α.digit (n + k + 1) : ℝ)) := by
          rw [hstep]
      _ = (p : ℝ) ^ (k + 1) * padicFrac p α (n + k) +
            (α.digit (n + k + 1) : ℝ) * (p : ℝ) ^ (k + 1) := by ring
      _ = padicTailFrac p α n +
            ((∑ m : Fin (k + 1), α.digit (n + m.1) * p ^ m.1 : ℕ) : ℝ) +
            (α.digit (n + k + 1) : ℝ) * (p : ℝ) ^ (k + 1) := by rw [ih]
      _ = padicTailFrac p α n +
            ((∑ m : Fin (k + 1 + 1), α.digit (n + m.1) * p ^ m.1 : ℕ) : ℝ) := by
          have hsum_succ :
              (∑ m : Fin (k + 1 + 1), α.digit (n + m.1) * p ^ m.1) =
                (∑ m : Fin (k + 1), α.digit (n + m.1) * p ^ m.1) +
                  α.digit (n + k + 1) * p ^ (k + 1) := by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, ← add_assoc]
          rw [hsum_succ]
          push_cast
          ring

/-- **Simultaneous Multi-Step Base-$p$ Word Prescription** (Borel--Weyl normal word theorem on
`ℤ_[p]^r`): for any jointly $p$-adic normal tuple `α : Fin r → ℤ_[p]`, any word length `L : ℕ`,
and any block `w : Fin r → Fin L → ℕ` of base-$p$ digits (`∀ j m, w j m < p`), infinitely many
shifts `n : ℕ` realize `(α j).digit (n + m.1) = w j m` across all `j : Fin r` and `m : Fin L`. -/
theorem IsJointlyPadicNormal.infinite_digit_word_eq {p r : ℕ} [hp : Fact p.Prime]
    {α : Fin r → ℤ_[p]} (hα : IsJointlyPadicNormal p α)
    (L : ℕ) (w : Fin r → Fin L → ℕ) (hw : ∀ j m, w j m < p) :
    {n : ℕ | ∀ j : Fin r, ∀ m : Fin L, (α j).digit (n + m.1) = w j m}.Infinite := by
  rcases L with _ | k
  · have huniv : {n : ℕ | ∀ j : Fin r, ∀ m : Fin 0, (α j).digit (n + m.1) = w j m} = Set.univ :=
      Set.eq_univ_of_forall (fun _ _ m ↦ Fin.elim0 m)
    rw [huniv]
    exact Set.infinite_univ
  · let Q : ℝ := (p : ℝ) ^ (k + 1)
    have hQ_pos : 0 < Q := pow_pos (Nat.cast_pos.mpr hp.out.pos) (k + 1)
    let C : Fin r → ℕ := fun j ↦ ∑ m : Fin (k + 1), w j m * p ^ m.1
    have hC_lt : ∀ j : Fin r, C j < p ^ (k + 1) :=
      fun j ↦ base_p_word_val_lt p (k + 1) (w j) (hw j)
    let W : Fin r → Set (AddCircle (1 : ℝ)) := fun j ↦
      QuotientAddGroup.mk '' Set.Ioo (((C j : ℝ) + 1 / 4) / Q) (((C j : ℝ) + 3 / 4) / Q)
    let U : Set (UnitAddTorus (Fin r)) := Set.pi Set.univ W
    have hU_open : IsOpen U :=
      isOpen_set_pi Set.finite_univ (fun j _ ↦ QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
    have hU_ne : U.Nonempty := by
      refine ⟨fun j ↦ ((((C j : ℝ) + 1 / 2) / Q : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      intro j _
      exact ⟨((C j : ℝ) + 1 / 2) / Q, ⟨div_lt_div_of_pos_right (by linarith) hQ_pos,
        div_lt_div_of_pos_right (by linarith) hQ_pos⟩, rfl⟩
    let S : Set ℕ := {s : ℕ | padicTorusOrbit p α s ∈ U} \ (Finset.range k : Set ℕ)
    have hS_inf : S.Infinite :=
      (hα.infinite_mem_of_isOpen hU_open hU_ne).sdiff (Finset.finite_toSet (Finset.range k))
    have hinj : Set.InjOn (fun s : ℕ ↦ s - k) S := by
      intro s₁ hs₁ s₂ hs₂ heq
      change s₁ - k = s₂ - k at heq
      have hge₁ : k ≤ s₁ := by
        by_contra hlt
        exact hs₁.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
      have hge₂ : k ≤ s₂ := by
        by_contra hlt
        exact hs₂.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
      omega
    refine (hS_inf.image hinj).mono ?_
    rintro n ⟨s, ⟨hs_U, hs_not_lt⟩, rfl⟩ j
    have hge : k ≤ s := by
      by_contra hlt
      exact hs_not_lt (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
    have hsk : (s - k) + k = s := Nat.sub_add_cancel hge
    obtain ⟨y, hy_Ioo, hy_coe⟩ := hs_U j (Set.mem_univ j)
    have hy0 : 0 ≤ y := by
      have hC0 : (0 : ℝ) ≤ (C j : ℝ) := Nat.cast_nonneg (C j)
      have hlo0 : 0 < ((C j : ℝ) + 1 / 4) / Q := div_pos (by linarith) hQ_pos
      linarith [hy_Ioo.1]
    have hy1 : y < 1 := by
      have hC_le : (C j : ℝ) + 1 ≤ Q := by
        dsimp only [Q]
        exact_mod_cast Nat.succ_le_of_lt (hC_lt j)
      have hhi1 : ((C j : ℝ) + 3 / 4) / Q < 1 := (div_lt_one hQ_pos).mpr (by linarith)
      linarith [hy_Ioo.2]
    have hy_mem : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hy0, by linarith⟩
    have hf_mem : padicFrac p (α j) s ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact padicFrac_mem_Ico p (α j) s
    have hfy : padicFrac p (α j) s = y :=
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico hy_mem hf_mem).mp hy_coe).symm
    rw [← hfy, ← hsk] at hy_Ioo
    have hmul_lo : (C j : ℝ) + 1 / 4 < Q * padicFrac p (α j) (s - k + k) := by
      rw [mul_comm, ← div_lt_iff₀ hQ_pos]
      exact hy_Ioo.1
    have hmul_hi : Q * padicFrac p (α j) (s - k + k) < (C j : ℝ) + 3 / 4 := by
      rw [mul_comm, ← lt_div_iff₀ hQ_pos]
      exact hy_Ioo.2
    have hexp := pow_mul_padicFrac_shift_eq p (α j) (s - k) k
    change Q * padicFrac p (α j) (s - k + k) = _ at hexp
    rw [hexp] at hmul_lo hmul_hi
    have htail0 := padicTailFrac_nonneg p (α j) (s - k)
    have htail1 := padicTailFrac_lt_one p (α j) (s - k)
    set D : ℕ := ∑ m : Fin (k + 1), (α j).digit (s - k + m.1) * p ^ m.1
    have hlt_DC : D < C j + 1 := by
      have hr : (D : ℝ) < ((C j + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_lt.mp hr
    have hlt_CD : C j < D + 1 := by
      have hr : (C j : ℝ) < ((D + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_lt.mp hr
    have hDC_eq : D = C j := by omega
    have hword_eq := base_p_word_eq_of_sum_eq p (k + 1)
      (fun m ↦ (α j).digit (s - k + m.1)) (w j)
      (fun m ↦ PadicInt.digit_lt (α j) (s - k + m.1)) (hw j) hDC_eq
    exact fun m ↦ congrFun hword_eq m

/-- **Washington's Theorem 7.13 (Direct Unit-Multiple Form)**: for every $\mathbb{Z}$-linearly
independent tuple `β : Fin r → ℤ_[p]`, there exists a universal unit `η : ℤ_[p]ˣ` such that
`fun j ↦ (η : ℤ_[p]) * β j` is jointly $p$-adic normal and realizes every simultaneous digit vector
`c` (`c j < p`) and tail target `t` (`t j ∈ (0, 1)`) within any `ε > 0` infinitely often. -/
theorem exists_unit_multiple_infinite_digit_and_tail_approx (p : ℕ) [Fact p.Prime]
    {r : ℕ} (β : Fin r → ℤ_[p]) (hβ : LinearIndependent ℤ β) :
    ∃ η : ℤ_[p]ˣ,
      IsJointlyPadicNormal p (fun j ↦ (η : ℤ_[p]) * β j) ∧
        ∀ (c : Fin r → ℕ), (∀ j, c j < p) →
          ∀ (t : Fin r → ℝ), (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) →
            ∀ ε : ℝ, 0 < ε →
              {n : ℕ | ∀ j : Fin r,
                (((η : ℤ_[p]) * β j).digit n = c j) ∧
                  |padicTailFrac p ((η : ℤ_[p]) * β j) n - t j| < ε}.Infinite := by
  obtain ⟨η, hη⟩ := exists_unit_multiple_isJointlyPadicNormal p β hβ
  exact ⟨η, hη, fun c hc t ht _ hε ↦
    hη.infinite_digit_and_tail_approx_of_mem_Ioo c hc t ht hε⟩

/-- Direct unit-multiple multi-step word prescription for any $\mathbb{Z}$-linearly independent
tuple `β : Fin r → ℤ_[p]`. -/
theorem exists_unit_multiple_infinite_digit_word_eq (p : ℕ) [Fact p.Prime]
    {r : ℕ} (β : Fin r → ℤ_[p]) (hβ : LinearIndependent ℤ β) :
    ∃ η : ℤ_[p]ˣ,
      ∀ (L : ℕ) (w : Fin r → Fin L → ℕ), (∀ j m, w j m < p) →
        {n : ℕ | ∀ j : Fin r, ∀ m : Fin L,
          (((η : ℤ_[p]) * β j).digit (n + m.1) = w j m)}.Infinite := by
  obtain ⟨η, hη⟩ := exists_unit_multiple_isJointlyPadicNormal p β hβ
  exact ⟨η, fun L w hw ↦ hη.infinite_digit_word_eq L w hw⟩

end DigitAndTailPrescription

/-! ### 4. Master Non-Collinear Sector Wall-Crossing Theorem for Ferrero--Washington -/

section SectorWallCrossing

/-- A $p$-adic integer `z : ℤ_[p]` satisfies the **Ferrero--Washington discrete $M$-sector floor
and CRT law** of index `k` at truncation level `n + 1` (Ferrero and Washington 1979, §2,
Washington GTM 83, §7.5) if the natural-number quotient `(M * z.appr (n + 1)) / p ^ (n + 1)` equals
`k` and the scaled truncation `((M : ℤ_[p]) * z).appr (n + 1)` is congruent to `-k * p ^ (n + 1)`
in `ZMod M`. -/
def HasPadicSectorFloorCRT (p : ℕ) [Fact p.Prime] (M k : ℕ) (z : ℤ_[p]) (n : ℕ) : Prop :=
  (M * z.appr (n + 1)) / (p ^ (n + 1)) = k ∧
    (((M : ℤ_[p]) * z).appr (n + 1) : ZMod M) = -(k : ZMod M) * ((p : ZMod M) ^ (n + 1))

/-- Definitional expansion of `HasPadicSectorFloorCRT`. -/
theorem hasPadicSectorFloorCRT_def (p : ℕ) [Fact p.Prime] (M k : ℕ) (z : ℤ_[p]) (n : ℕ) :
    HasPadicSectorFloorCRT p M k z n ↔
      (M * z.appr (n + 1)) / (p ^ (n + 1)) = k ∧
        (((M : ℤ_[p]) * z).appr (n + 1) : ZMod M) = -(k : ZMod M) * ((p : ZMod M) ^ (n + 1)) :=
  Iff.rfl

/-- Natural-number sector floor component of `HasPadicSectorFloorCRT`. -/
theorem HasPadicSectorFloorCRT.nat_div_appr_eq {p : ℕ} [Fact p.Prime] {M k : ℕ}
    {z : ℤ_[p]} {n : ℕ} (h : HasPadicSectorFloorCRT p M k z n) :
    (M * z.appr (n + 1)) / (p ^ (n + 1)) = k := h.1

/-- `ZMod M` residue congruence component of `HasPadicSectorFloorCRT`. -/
theorem HasPadicSectorFloorCRT.appr_natCast_mul_zmod_eq {p : ℕ} [Fact p.Prime] {M k : ℕ}
    {z : ℤ_[p]} {n : ℕ} (h : HasPadicSectorFloorCRT p M k z n) :
    (((M : ℤ_[p]) * z).appr (n + 1) : ZMod M) = -(k : ZMod M) * ((p : ZMod M) ^ (n + 1)) := h.2

/-- Specialization of `HasPadicSectorFloorCRT` at sector `k = 0`: both the natural quotient and
the `ZMod M` residue of `((M : ℤ_[p]) * z).appr (n + 1)` vanish. -/
theorem HasPadicSectorFloorCRT.zero_sector {p : ℕ} [Fact p.Prime] {M : ℕ}
    {z : ℤ_[p]} {n : ℕ} (h : HasPadicSectorFloorCRT p M 0 z n) :
    (M * z.appr (n + 1)) / (p ^ (n + 1)) = 0 ∧ (((M : ℤ_[p]) * z).appr (n + 1) : ZMod M) = 0 :=
  ⟨h.1, by simpa using h.2⟩

/-- Specialization of `HasPadicSectorFloorCRT` at sector `k = 1`: the natural quotient equals `1`
and `(((M : ℤ_[p]) * z).appr (n + 1) : ZMod M) = -((p : ZMod M) ^ (n + 1))`. -/
theorem HasPadicSectorFloorCRT.one_sector {p : ℕ} [Fact p.Prime] {M : ℕ}
    {z : ℤ_[p]} {n : ℕ} (h : HasPadicSectorFloorCRT p M 1 z n) :
    (M * z.appr (n + 1)) / (p ^ (n + 1)) = 1 ∧
      (((M : ℤ_[p]) * z).appr (n + 1) : ZMod M) = -((p : ZMod M) ^ (n + 1)) :=
  ⟨h.1, by simpa using h.2⟩

/-- Evaluating an integer linear form `evalIntRow v` on `padicTorusOrbit p α n` produces the torus
coset `(padicFrac p (∑ j, v j • α j) n : AddCircle (1 : ℝ))`. -/
theorem evalIntRow_padicTorusOrbit (p : ℕ) [Fact p.Prime] {r : ℕ}
    (v : Fin r → ℤ) (α : Fin r → ℤ_[p]) (n : ℕ) :
    evalIntRow v (padicTorusOrbit p α n) =
      (padicFrac p (∑ j, v j • α j) n : AddCircle (1 : ℝ)) :=
  padicFrac_sum_zsmul_coe_addCircle p v α n

/-- **Torus-to-$p$-adic sector bridge**: if `k < M` and `(padicFrac p z n : AddCircle (1 : ℝ))`
belongs to `torusOpenSector M k`, then `HasPadicSectorFloorCRT p M k z n` holds. -/
theorem hasPadicSectorFloorCRT_of_mem_torusOpenSector (p : ℕ) [Fact p.Prime] {M k : ℕ}
    (hk : k < M) (z : ℤ_[p]) (n : ℕ)
    (hmem : (padicFrac p z n : AddCircle (1 : ℝ)) ∈ torusOpenSector M k) :
    HasPadicSectorFloorCRT p M k z n :=
  sector_floor_and_zmod_appr_of_padicFrac_mem_sector p hk z n hmem

/-- **Sector Wall-Crossing for Jointly $p$-Adic Normal Tuples**: if `α : Fin r → ℤ_[p]` is jointly
$p$-adic normal, `2 ≤ M`, `a₀ ∈ s`, `coord a₀ ≠ 0`, and no `coord a` (`a ∈ s`, `a ≠ a₀`) is
integer-collinear with `coord a₀`, then there exist positive levels `1 ≤ n₀ < n₁` and sector
indices `k : ι → ℕ` (`k a < M`) such that `∑ j, coord a₀ j • α j` transitions from sector `0` at
`n₀` to sector `1` at `n₁` while every other `∑ j, coord a j • α j` stays in sector `k a` at both
`n₀` and `n₁`. -/
theorem IsJointlyPadicNormal.exists_levels_sector_wall_crossing {p : ℕ} [Fact p.Prime]
    {ι : Type*} {r M : ℕ} (hM : 2 ≤ M) (s : Finset ι) {a₀ : ι} (ha₀ : a₀ ∈ s)
    {α : Fin r → ℤ_[p]} (hα : IsJointlyPadicNormal p α)
    (coord : ι → Fin r → ℤ) (hc₀ : coord a₀ ≠ 0)
    (hnc : ∀ a ∈ s, a ≠ a₀ → ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • coord a ≠ q₂ • coord a₀) :
    ∃ (n₀ n₁ : ℕ) (k : ι → ℕ), 1 ≤ n₀ ∧ n₀ < n₁ ∧ (∀ a ∈ s, a ≠ a₀ → k a < M) ∧
      HasPadicSectorFloorCRT p M 0 (∑ j, coord a₀ j • α j) n₀ ∧
      HasPadicSectorFloorCRT p M 1 (∑ j, coord a₀ j • α j) n₁ ∧
      (∀ a ∈ s, a ≠ a₀ →
        HasPadicSectorFloorCRT p M (k a) (∑ j, coord a j • α j) n₀ ∧
          HasPadicSectorFloorCRT p M (k a) (∑ j, coord a j • α j) n₁) := by
  obtain ⟨U₀, U₁, k, hU₀_open, hU₀_ne, hU₁_open, hU₁_ne, hk_lt, hU₀_sec, hU₁_sec⟩ :=
    exists_torus_open_wall_crossing hM s ha₀ coord hc₀ hnc
  obtain ⟨n₀, hn₀_pos, hn₀_mem⟩ := hα.exists_pos_mem_of_isOpen hU₀_open hU₀_ne
  obtain ⟨n₁, hn₁_ge, hn₁_mem⟩ := hα.exists_ge_mem_of_isOpen (n₀ + 1) hU₁_open hU₁_ne
  have hn₀_lt_n₁ : n₀ < n₁ := Nat.lt_of_succ_le hn₁_ge
  rcases hU₀_sec (padicTorusOrbit p α n₀) hn₀_mem with ⟨ha₀_0, hrest_0⟩
  rcases hU₁_sec (padicTorusOrbit p α n₁) hn₁_mem with ⟨ha₀_1, hrest_1⟩
  rw [evalIntRow_padicTorusOrbit] at ha₀_0 ha₀_1
  refine ⟨n₀, n₁, k, hn₀_pos, hn₀_lt_n₁, hk_lt,
    hasPadicSectorFloorCRT_of_mem_torusOpenSector p (by omega : 0 < M) _ n₀ ha₀_0,
    hasPadicSectorFloorCRT_of_mem_torusOpenSector p (by omega : 1 < M) _ n₁ ha₀_1, ?_⟩
  intro a has hne
  have hm₀ := hrest_0 a has hne
  have hm₁ := hrest_1 a has hne
  rw [evalIntRow_padicTorusOrbit] at hm₀ hm₁
  exact ⟨hasPadicSectorFloorCRT_of_mem_torusOpenSector p (hk_lt a has hne) _ n₀ hm₀,
    hasPadicSectorFloorCRT_of_mem_torusOpenSector p (hk_lt a has hne) _ n₁ hm₁⟩

private lemma sum_zsmul_mul_left {p r : ℕ} [Fact p.Prime] (u : ℤ_[p])
    (v : Fin r → ℤ) (β : Fin r → ℤ_[p]) :
    (∑ j : Fin r, v j • (u * β j)) = u * ∑ j : Fin r, v j • β j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]

/-- **Master Non-Collinear Sector Wall-Crossing Theorem for Ferrero--Washington** (Ferrero and
Washington 1979, §2, Washington GTM 83, §7.5): given any prime `p`, modulus `M ≥ 2`, finite index
set `s` containing `a₀`, $\mathbb{Z}$-linearly independent tuple `β : Fin r → ℤ_[p]`, and integer
coordinate vectors `coord : ι → Fin r → ℤ` with `coord a₀ ≠ 0` and no `coord a` (`a ∈ s`,
`a ≠ a₀`) integer-collinear with `coord a₀`, there exist a $p$-adic unit `η : ℤ_[p]ˣ`, positive
levels `1 ≤ n₀` and `1 ≤ n₁`, and sector indices `k : ι → ℕ` (`k a < M`) such that
`(η : ℤ_[p]) * ∑ j, coord a₀ j • β j` satisfies `HasPadicSectorFloorCRT` in sector `0` at `n₀` and
sector `1` at `n₁`, while every other `(η : ℤ_[p]) * ∑ j, coord a j • β j` stays in sector `k a` at
both `n₀` and `n₁`. -/
theorem exists_unit_and_levels_sector_wall_crossing (p : ℕ) [Fact p.Prime]
    {ι : Type*} {r M : ℕ} (hM : 2 ≤ M) (s : Finset ι) {a₀ : ι} (ha₀ : a₀ ∈ s)
    (β : Fin r → ℤ_[p]) (hβ : LinearIndependent ℤ β)
    (coord : ι → Fin r → ℤ) (hc₀ : coord a₀ ≠ 0)
    (hnc : ∀ a ∈ s, a ≠ a₀ → ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • coord a ≠ q₂ • coord a₀) :
    ∃ (η : ℤ_[p]ˣ) (n₀ n₁ : ℕ) (k : ι → ℕ), 1 ≤ n₀ ∧ 1 ≤ n₁ ∧ (∀ a ∈ s, a ≠ a₀ → k a < M) ∧
      HasPadicSectorFloorCRT p M 0 ((η : ℤ_[p]) * ∑ j, coord a₀ j • β j) n₀ ∧
      HasPadicSectorFloorCRT p M 1 ((η : ℤ_[p]) * ∑ j, coord a₀ j • β j) n₁ ∧
      (∀ a ∈ s, a ≠ a₀ →
        HasPadicSectorFloorCRT p M (k a) ((η : ℤ_[p]) * ∑ j, coord a j • β j) n₀ ∧
          HasPadicSectorFloorCRT p M (k a) ((η : ℤ_[p]) * ∑ j, coord a j • β j) n₁) := by
  obtain ⟨η, hη⟩ := exists_unit_multiple_isJointlyPadicNormal p β hβ
  obtain ⟨n₀, n₁, k, hn₀, hn₀_lt_n₁, hk_lt, ha₀_0, ha₀_1, hrest⟩ :=
    hη.exists_levels_sector_wall_crossing hM s ha₀ coord hc₀ hnc
  have hn₁ : 1 ≤ n₁ := hn₀.trans hn₀_lt_n₁.le
  rw [sum_zsmul_mul_left] at ha₀_0 ha₀_1
  refine ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha₀_0, ha₀_1, ?_⟩
  intro a has hne
  rcases hrest a has hne with ⟨h₀, h₁⟩
  rw [sum_zsmul_mul_left] at h₀ h₁
  exact ⟨h₀, h₁⟩

/-- Unpacked natural-number floor projection of `exists_unit_and_levels_sector_wall_crossing`: the
target quotient `(M * s_{n+1}(η ∑ coord a₀ j • β j)) / p^(n+1)` jumps from `0` at `n₀` to `1` at
`n₁` while every non-collinear quotient equals `k a` at both `n₀` and `n₁`. -/
theorem exists_unit_and_levels_nat_div_wall_crossing (p : ℕ) [Fact p.Prime]
    {ι : Type*} {r M : ℕ} (hM : 2 ≤ M) (s : Finset ι) {a₀ : ι} (ha₀ : a₀ ∈ s)
    (β : Fin r → ℤ_[p]) (hβ : LinearIndependent ℤ β)
    (coord : ι → Fin r → ℤ) (hc₀ : coord a₀ ≠ 0)
    (hnc : ∀ a ∈ s, a ≠ a₀ → ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • coord a ≠ q₂ • coord a₀) :
    ∃ (η : ℤ_[p]ˣ) (n₀ n₁ : ℕ) (k : ι → ℕ), 1 ≤ n₀ ∧ 1 ≤ n₁ ∧ (∀ a ∈ s, a ≠ a₀ → k a < M) ∧
      (M * (((η : ℤ_[p]) * ∑ j, coord a₀ j • β j).appr (n₀ + 1))) / (p ^ (n₀ + 1)) = 0 ∧
      (M * (((η : ℤ_[p]) * ∑ j, coord a₀ j • β j).appr (n₁ + 1))) / (p ^ (n₁ + 1)) = 1 ∧
      (∀ a ∈ s, a ≠ a₀ →
        (M * (((η : ℤ_[p]) * ∑ j, coord a j • β j).appr (n₀ + 1))) / (p ^ (n₀ + 1)) = k a ∧
          (M * (((η : ℤ_[p]) * ∑ j, coord a j • β j).appr (n₁ + 1))) / (p ^ (n₁ + 1)) = k a) := by
  obtain ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha₀_0, ha₀_1, hrest⟩ :=
    exists_unit_and_levels_sector_wall_crossing p hM s ha₀ β hβ coord hc₀ hnc
  exact ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha₀_0.zero_sector.1, ha₀_1.one_sector.1,
    fun a has hne ↦ ⟨(hrest a has hne).1.1, (hrest a has hne).2.1⟩⟩

/-- Unpacked `ZMod M` CRT residue projection of `exists_unit_and_levels_sector_wall_crossing`: the
scaled truncation `s_{n+1}(M η ∑ coord a₀ j • β j)` jumps modulo `M` from `0` at `n₀` to
`-p^(n₁ + 1)` at `n₁`, while every non-collinear form has residue `-k(a) * p^(n + 1)` at both `n₀`
and `n₁`. -/
theorem exists_unit_and_levels_zmod_wall_crossing (p : ℕ) [Fact p.Prime]
    {ι : Type*} {r M : ℕ} (hM : 2 ≤ M) (s : Finset ι) {a₀ : ι} (ha₀ : a₀ ∈ s)
    (β : Fin r → ℤ_[p]) (hβ : LinearIndependent ℤ β)
    (coord : ι → Fin r → ℤ) (hc₀ : coord a₀ ≠ 0)
    (hnc : ∀ a ∈ s, a ≠ a₀ → ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • coord a ≠ q₂ • coord a₀) :
    ∃ (η : ℤ_[p]ˣ) (n₀ n₁ : ℕ) (k : ι → ℕ), 1 ≤ n₀ ∧ 1 ≤ n₁ ∧ (∀ a ∈ s, a ≠ a₀ → k a < M) ∧
      ((((M : ℤ_[p]) * ((η : ℤ_[p]) * ∑ j, coord a₀ j • β j)).appr (n₀ + 1) : ZMod M) = 0) ∧
      ((((M : ℤ_[p]) * ((η : ℤ_[p]) * ∑ j, coord a₀ j • β j)).appr (n₁ + 1) : ZMod M) =
        -((p : ZMod M) ^ (n₁ + 1))) ∧
      (∀ a ∈ s, a ≠ a₀ →
        ((((M : ℤ_[p]) * ((η : ℤ_[p]) * ∑ j, coord a j • β j)).appr (n₀ + 1) : ZMod M) =
          -(k a : ZMod M) * ((p : ZMod M) ^ (n₀ + 1))) ∧
        ((((M : ℤ_[p]) * ((η : ℤ_[p]) * ∑ j, coord a j • β j)).appr (n₁ + 1) : ZMod M) =
          -(k a : ZMod M) * ((p : ZMod M) ^ (n₁ + 1)))) := by
  obtain ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha₀_0, ha₀_1, hrest⟩ :=
    exists_unit_and_levels_sector_wall_crossing p hM s ha₀ β hβ coord hc₀ hnc
  exact ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha₀_0.zero_sector.2, ha₀_1.one_sector.2,
    fun a has hne ↦ ⟨(hrest a has hne).1.2, (hrest a has hne).2.2⟩⟩

end SectorWallCrossing

/-! ### 5. Unconditional Producers, Irrationality, and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Producer 1 (Empty Index Type)**: when the coordinate type `d` is empty, every family
`α : d → ℤ_[p]` is unconditionally jointly $p$-adic normal. -/
theorem isJointlyPadicNormal_of_isEmpty (p : ℕ) [Fact p.Prime]
    {d : Type*} [Fintype d] [IsEmpty d] (α : d → ℤ_[p]) :
    IsJointlyPadicNormal p α :=
  isEquidistributedOnTorus_of_isEmpty (padicTorusOrbit p α)

/-- **Producer 1 (`Fin 0` Specialization)**: the empty tuple `α : Fin 0 → ℤ_[p]` is unconditionally
jointly $p$-adic normal. -/
theorem isJointlyPadicNormal_fin_zero (p : ℕ) [Fact p.Prime] (α : Fin 0 → ℤ_[p]) :
    IsJointlyPadicNormal p α :=
  isJointlyPadicNormal_of_isEmpty p α

/-- **Producer 2a (`Fin 1` Unit Normality)**: for every prime `p`, there exists a $p$-adic unit
`η : ℤ_[p]ˣ` such that `![(η : ℤ_[p])]` is $1$-dimensionally $p$-adic normal. -/
theorem exists_unit_isJointlyPadicNormal_fin_one (p : ℕ) [Fact p.Prime] :
    ∃ η : ℤ_[p]ˣ, IsJointlyPadicNormal p ![(η : ℤ_[p])] := by
  obtain ⟨η, hη⟩ := exists_unit_multiple_isJointlyPadicNormal p
    (![(1 : ℤ_[p])] : Fin 1 → ℤ_[p]) (linearIndependent_int_singleton_one p)
  refine ⟨η, ?_⟩
  have heq : (fun j : Fin 1 ↦ (η : ℤ_[p]) * (![(1 : ℤ_[p])] j)) = ![(η : ℤ_[p])] := by
    ext j
    fin_cases j
    simp
  rwa [heq] at hη

/-- **Producer 2b (Concrete 1D Witness on `![1]`)**: for every prime `p`, `![1]` admits a unit
multiple `η : ℤ_[p]ˣ` that is $1$-dimensionally $p$-adic normal. -/
theorem exists_isJointlyPadicNormal_singleton (p : ℕ) [Fact p.Prime] :
    ∃ η : ℤ_[p]ˣ,
      IsJointlyPadicNormal p (fun j : Fin 1 ↦ (η : ℤ_[p]) * (![(1 : ℤ_[p])] j)) :=
  exists_unit_multiple_isJointlyPadicNormal p
    (![(1 : ℤ_[p])] : Fin 1 → ℤ_[p]) (linearIndependent_int_singleton_one p)

/-- **Producer 2c (Concrete 2D Witness on `![1, PadicInt.lacunaryTriangular p]`)**: for every
prime `p`, the explicit rank-$2$ pair `![1, PadicInt.lacunaryTriangular p]` admits a $p$-adic unit
multiple `η : ℤ_[p]ˣ` that is jointly $p$-adic normal on `UnitAddTorus (Fin 2)`. -/
theorem exists_isJointlyPadicNormal_two_dim (p : ℕ) [Fact p.Prime] :
    ∃ η : ℤ_[p]ˣ,
      IsJointlyPadicNormal p
        (fun j : Fin 2 ↦ (η : ℤ_[p]) * (![(1 : ℤ_[p]), PadicInt.lacunaryTriangular p] j)) :=
  exists_unit_multiple_isJointlyPadicNormal p
    (![(1 : ℤ_[p]), PadicInt.lacunaryTriangular p] : Fin 2 → ℤ_[p])
    (linearIndependent_int_one_lacunaryTriangular p)

/-- At `z = 0`, `HasPadicSectorFloorCRT p M 0 0 n` holds unconditionally for all `M, n : ℕ`. -/
theorem hasPadicSectorFloorCRT_zero (p : ℕ) [Fact p.Prime] (M n : ℕ) :
    HasPadicSectorFloorCRT p M 0 0 n := by
  have h0 : (0 : ℤ_[p]).appr (n + 1) = 0 := by
    simpa using PadicInt.appr_natCast (p := p) 0 (n + 1)
  refine ⟨?_, ?_⟩
  · rw [h0, mul_zero, Nat.zero_div]
  · rw [mul_zero, h0, Nat.cast_zero, neg_zero, zero_mul]

/-- **Unconditional Producer 1 for `HasPadicSectorFloorCRT`**: whenever `0 < M` and
`M < p ^ (n + 1)`, the unit `1 : ℤ_[p]` lies in discrete $M$-sector `0` at level `n + 1`. -/
theorem hasPadicSectorFloorCRT_one_of_lt (p : ℕ) [Fact p.Prime] {M n : ℕ}
    (hM_lt : M < p ^ (n + 1)) :
    HasPadicSectorFloorCRT p M 0 1 n := by
  have h1_lt : 1 < p ^ (n + 1) :=
    Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt
  have happr1 : (1 : ℤ_[p]).appr (n + 1) = 1 := by
    have h := PadicInt.appr_natCast (p := p) 1 (n + 1)
    rwa [Nat.cast_one, Nat.mod_eq_of_lt h1_lt] at h
  have happrM : (((M : ℤ_[p]) * 1).appr (n + 1)) = M := by
    rw [mul_one]
    have h := PadicInt.appr_natCast (p := p) M (n + 1)
    rwa [Nat.mod_eq_of_lt hM_lt] at h
  refine ⟨?_, ?_⟩
  · rw [happr1, mul_one, Nat.div_eq_of_lt hM_lt]
  · rw [happrM, ZMod.natCast_self, Nat.cast_zero, neg_zero, zero_mul]

/-- **Unconditional Producer 2 for `HasPadicSectorFloorCRT`**: the irrational dyadic series
`PadicInt.lacunaryTriangular 2` lies in discrete $3$-sector `2` at level `n = 1` (`n + 1 = 2`),
with non-zero `ZMod 3` residue. -/
theorem hasPadicSectorFloorCRT_lacunaryTriangular_two :
    HasPadicSectorFloorCRT 2 3 2 (PadicInt.lacunaryTriangular 2) 1 := by
  have hmem : (padicFrac 2 (PadicInt.lacunaryTriangular 2) 1 : AddCircle (1 : ℝ)) ∈
      torusOpenSector 3 2 := by
    refine ⟨padicFrac 2 (PadicInt.lacunaryTriangular 2) 1, ?_, rfl⟩
    rw [padicFrac_lacunaryTriangular_one]
    exact ⟨by norm_num, by norm_num⟩
  exact hasPadicSectorFloorCRT_of_mem_torusOpenSector 2 (by decide : 2 < 3) _ 1 hmem

/-- **Concrete Planar Non-Vacuity Witness for `exists_unit_and_levels_sector_wall_crossing`**:
for every prime `p`, on `β = ![1, PadicInt.lacunaryTriangular p]` with `M = 3` and the
non-collinear forms `![1, 0]` and `![1, 1]`, there exist `η : ℤ_[p]ˣ`, `1 ≤ n₀`, `1 ≤ n₁`, and
`k : Fin 3` inhabiting all conclusions of `exists_unit_and_levels_sector_wall_crossing`. -/
theorem exists_planar_unit_sector_wall_crossing_witness (p : ℕ) [Fact p.Prime] :
    ∃ (η : ℤ_[p]ˣ) (n₀ n₁ : ℕ) (k : Fin 3),
      1 ≤ n₀ ∧
      1 ≤ n₁ ∧
      HasPadicSectorFloorCRT p 3 0 (η : ℤ_[p]) n₀ ∧
      HasPadicSectorFloorCRT p 3 1 (η : ℤ_[p]) n₁ ∧
      HasPadicSectorFloorCRT p 3 k.1
        ((η : ℤ_[p]) * (1 + PadicInt.lacunaryTriangular p)) n₀ ∧
      HasPadicSectorFloorCRT p 3 k.1
        ((η : ℤ_[p]) * (1 + PadicInt.lacunaryTriangular p)) n₁ := by
  let β : Fin 2 → ℤ_[p] := ![(1 : ℤ_[p]), PadicInt.lacunaryTriangular p]
  let coord : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![1, 1]]
  have hc0 : coord 0 ≠ 0 := by
    intro h0
    have h00 : coord 0 0 = 0 := congrFun h0 0
    simp [coord] at h00
  have hnc :
      ∀ a ∈ (Finset.univ : Finset (Fin 2)), a ≠ 0 →
        ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • coord a ≠ q₂ • coord 0 := by
    intro a _ ha q₁ q₂ hq hcol
    have ha1 : a = 1 := by omega
    subst ha1
    have hcoord1 : (q₁ • coord 1) 1 = (q₂ • coord 0) 1 := congrFun hcol 1
    have hcoord0 : (q₁ • coord 1) 0 = (q₂ • coord 0) 0 := congrFun hcol 0
    change q₁ * 1 = q₂ * 0 at hcoord1
    change q₁ * 1 = q₂ * 1 at hcoord0
    rcases hq with hq₁ | hq₂
    · exact hq₁ (by linarith)
    · exact hq₂ (by linarith)
  obtain ⟨η, n₀, n₁, k, hn₀, hn₁, hk_lt, ha0_0, ha0_1, hrest⟩ :=
    exists_unit_and_levels_sector_wall_crossing p (by decide : 2 ≤ 3) Finset.univ
      (Finset.mem_univ (0 : Fin 2)) β (linearIndependent_int_one_lacunaryTriangular p)
      coord hc0 hnc
  have hk1 : k 1 < 3 := hk_lt 1 (Finset.mem_univ 1) (by decide)
  rcases hrest 1 (Finset.mem_univ 1) (by decide) with ⟨h1_0, h1_1⟩
  have hsum0 : (∑ j : Fin 2, coord 0 j • β j) = 1 := by
    rw [Fin.sum_univ_two]
    simp [coord, β]
  have hsum1 : (∑ j : Fin 2, coord 1 j • β j) = 1 + PadicInt.lacunaryTriangular p := by
    rw [Fin.sum_univ_two]
    simp [coord, β]
  rw [hsum0, mul_one] at ha0_0 ha0_1
  rw [hsum1] at h1_0 h1_1
  exact ⟨η, n₀, n₁, ⟨k 1, hk1⟩, hn₀, hn₁, ha0_0, ha0_1, h1_0, h1_1⟩

private lemma appr_neg_natCast_of_pos_of_le (p : ℕ) [hp : Fact p.Prime]
    {d m : ℕ} (hd_pos : 0 < d) (hd_le : d ≤ p ^ m) :
    (-(d : ℤ_[p])).appr m = p ^ m - d := by
  let _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hz : PadicInt.toZModPow m (-(d : ℤ_[p])) = ((p ^ m - d : ℕ) : ZMod (p ^ m)) := by
    rw [map_neg, map_natCast, Nat.cast_sub hd_le, ZMod.natCast_self, zero_sub]
  rw [← PadicInt.val_toZModPow_eq_appr, hz,
    ZMod.val_natCast_of_lt (Nat.sub_lt (pow_pos hp.out.pos m) hd_pos)]

/-- For every rational integer `z : ℤ`, the one-dimensional $p$-adic Weyl Cesàro average of
`(z : ℤ_[p])` converges to `1` as `N → ∞`. -/
theorem tendsto_padicWeylCesaro1D_intCast (p : ℕ) [hp : Fact p.Prime] (z : ℤ) :
    Filter.Tendsto (padicWeylCesaro1D p (z : ℤ_[p])) Filter.atTop (nhds 1) := by
  rcases lt_or_ge z 0 with hz_neg | hz_nonneg
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, z = -((d + 1 : ℕ) : ℤ) :=
      ⟨(-z - 1).toNat, by omega⟩
    let m : ℕ := d + 1
    have hm_pos : 0 < m := Nat.succ_pos d
    let seq : ℕ → ℂ := fun n ↦
      fourier 1
        (((((-(m : ℤ_[p])).appr (n + 1) : ℝ) / ((p : ℝ) ^ (n + 1))) : ℝ) : AddCircle (1 : ℝ))
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1) := by
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ (m : ℝ) / ((p : ℝ) ^ (n + 1)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop_atTop_of_one_lt hp_gt1).comp (tendsto_add_atTop_nat 1))
      have hsub_one : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (m : ℝ) / ((p : ℝ) ^ (n + 1)))
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      have hcont : Continuous (fun t : ℝ ↦ fourier 1 (t : AddCircle (1 : ℝ))) :=
        (fourier 1).continuous.comp continuous_quotient_mk'
      have h1_eval : fourier 1 ((1 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
        rw [AddCircle.coe_period, fourier_eval_zero]
      have hlim_real : Filter.Tendsto
          (fun n : ℕ ↦ fourier 1 (((1 - (m : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) : AddCircle (1 : ℝ))))
          Filter.atTop (nhds 1) := by
        rw [← h1_eval]
        exact (hcont.tendsto 1).comp hsub_one
      refine hlim_real.congr' (Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
      have hm_lt : m < p ^ (n + 1) :=
        (Nat.lt_succ_of_le hn).trans (Nat.lt_pow_self hp.out.one_lt)
      have happr := appr_neg_natCast_of_pos_of_le p hm_pos hm_lt.le
      have hpn_ne : ((p : ℝ) ^ (n + 1)) ≠ 0 :=
        pow_ne_zero (n + 1) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      dsimp only [seq]
      rw [happr, Nat.cast_sub hm_lt.le, Nat.cast_pow, sub_div, div_self hpn_ne]
    have hcast : (((-((d + 1 : ℕ) : ℤ)) : ℤ) : ℤ_[p]) = -(m : ℤ_[p]) := by
      dsimp only [m]
      push_cast
      rfl
    rw [hcast]
    exact tendsto_cesaro_of_tendsto hseq_lim
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, z = (d : ℤ) := ⟨z.toNat, by omega⟩
    simpa only [Int.cast_natCast] using tendsto_padicWeylCesaro1D_natCast p d

/-- No rational integer `(z : ℤ_[p])` has vanishing one-dimensional $p$-adic Weyl Cesàro limit. -/
theorem not_tendsto_padicWeylCesaro1D_intCast_zero (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ¬ Filter.Tendsto (padicWeylCesaro1D p (z : ℤ_[p])) Filter.atTop (nhds 0) :=
  fun h0 ↦ one_ne_zero (tendsto_nhds_unique (tendsto_padicWeylCesaro1D_intCast p z) h0)

/-- **Irrationality of 1D $p$-Adic Normal Integers**: every $1$-dimensionally $p$-adic normal
element `γ : ℤ_[p]` is irrational over `ℚ` (outside `Set.range (Rat.cast : ℚ → ℚ_[p])`). -/
theorem IsJointlyPadicNormal.coe_notMem_range_ratCast {p : ℕ} [Fact p.Prime]
    {γ : ℤ_[p]} (hγ : IsJointlyPadicNormal p ![γ]) :
    ((γ : ℤ_[p]) : ℚ_[p]) ∉ Set.range (Rat.cast : ℚ → ℚ_[p]) := by
  rintro ⟨q, hq⟩
  let b : ℤ := (q.den : ℤ)
  let a : ℤ := q.num
  have hb_ne : b ≠ 0 := Int.natCast_ne_zero.mpr q.den_pos.ne'
  have hrel_qp : (((b • γ : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = ((a : ℤ_[p]) : ℚ_[p]) := by
    have hmul_q : ((q * (q.den : ℚ) : ℚ) : ℚ_[p]) = ((q.num : ℚ) : ℚ_[p]) :=
      congrArg (Rat.cast : ℚ → ℚ_[p]) (Rat.mul_den_eq_num q)
    rw [zsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_intCast, ← hq]
    dsimp only [b, a]
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at hmul_q
    rw [Int.cast_natCast, mul_comm]
    exact hmul_q
  have hrel_zp : b • γ = (a : ℤ_[p]) := PadicInt.coe_inj.mp hrel_qp
  have hm_ne : (![b] : Fin 1 → ℤ) ≠ 0 := fun h0 ↦ hb_ne (congrFun h0 0)
  have htend0 := (isJointlyPadicNormal_iff_padicWeylCesaro1D p ![γ]).mp hγ ![b] hm_ne
  rw [Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_zero, hrel_zp] at htend0
  exact not_tendsto_padicWeylCesaro1D_intCast_zero p a htend0

/-- Contrapositive of `IsJointlyPadicNormal.coe_notMem_range_ratCast`: no rational $p$-adic integer
`γ ∈ ℚ ∩ ℤ_[p]` is $1$-dimensionally $p$-adic normal. -/
theorem not_isJointlyPadicNormal_of_mem_range_ratCast (p : ℕ) [Fact p.Prime]
    {γ : ℤ_[p]} (hγ : ((γ : ℤ_[p]) : ℚ_[p]) ∈ Set.range (Rat.cast : ℚ → ℚ_[p])) :
    ¬ IsJointlyPadicNormal p ![γ] :=
  fun hnorm ↦ hnorm.coe_notMem_range_ratCast hγ

/-- **Sharpness Counterexample 1 (General Rational Integers)**: for every `z : ℤ`, the singleton
`![(z : ℤ_[p])]` is not $1$-dimensionally $p$-adic normal. -/
theorem not_isJointlyPadicNormal_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ¬ IsJointlyPadicNormal p ![(z : ℤ_[p])] :=
  not_isJointlyPadicNormal_of_mem_range_ratCast p ⟨(z : ℚ), by simp⟩

/-- **Sharpness Counterexample 1a (`0 : ℤ_[p]`)**: `![0]` is not 1D $p$-adic normal. -/
theorem not_isJointlyPadicNormal_zero (p : ℕ) [Fact p.Prime] :
    ¬ IsJointlyPadicNormal p ![(0 : ℤ_[p])] := by
  simpa using not_isJointlyPadicNormal_intCast p 0

/-- **Sharpness Counterexample 1b (`1 : ℤ_[p]`)**: `![1]` is not 1D $p$-adic normal, showing that
Washington's Lemma 7.14 cannot specialize the generic unit `η ∈ ℤ_[p]ˣ` to `η = 1`. -/
theorem not_isJointlyPadicNormal_one (p : ℕ) [Fact p.Prime] :
    ¬ IsJointlyPadicNormal p ![(1 : ℤ_[p])] := by
  simpa using not_isJointlyPadicNormal_intCast p 1

/-- **Sharpness Counterexample 1c (`-1 : ℤ_[p]`)**: `![-1]` is not 1D $p$-adic normal. -/
theorem not_isJointlyPadicNormal_neg_one (p : ℕ) [Fact p.Prime] :
    ¬ IsJointlyPadicNormal p ![(-1 : ℤ_[p])] := by
  simpa using not_isJointlyPadicNormal_intCast p (-1)

/-- **Sharpness Counterexample 2 ($\mathbb{Z}$-Dependent Pair `![1, 2]`)**: because `![1, 2]` is
linearly dependent over `ℤ`, *no* unit `η : ℤ_[p]ˣ` makes `fun j ↦ (η : ℤ_[p]) * (![1, 2] j)`
jointly $p$-adic normal. -/
theorem not_exists_unit_multiple_isJointlyPadicNormal_one_two (p : ℕ) [Fact p.Prime] :
    ¬ ∃ η : ℤ_[p]ˣ,
      IsJointlyPadicNormal p (fun j : Fin 2 ↦ (η : ℤ_[p]) * (![(1 : ℤ_[p]), (2 : ℤ_[p])] j)) := by
  rw [exists_unit_multiple_isJointlyPadicNormal_iff]
  exact not_linearIndependent_int_one_two p

/-- **Diagonal Failure of Joint $p$-Adic Normality**: for every `γ : ℤ_[p]`, the diagonal pair
`![γ, γ]` is not jointly $p$-adic normal on `UnitAddTorus (Fin 2)`. -/
theorem not_isJointlyPadicNormal_diagonal (p : ℕ) [Fact p.Prime] (γ : ℤ_[p]) :
    ¬ IsJointlyPadicNormal p ![γ, γ] := by
  intro hdiag
  have hrel : (∑ j : Fin 2, (![(1 : ℤ), (-1 : ℤ)] j) • (![γ, γ] j)) = 0 := by
    rw [Fin.sum_univ_two]
    simp
  have h0 := Fintype.linearIndependent_iff.mp hdiag.linearIndependent_int ![(1 : ℤ), (-1 : ℤ)]
    hrel 0
  simp at h0

/-- **Marginal Normality Does Not Imply Joint Normality**: for every prime `p`, there exists a
$p$-adic unit `η : ℤ_[p]ˣ` such that `![(η : ℤ_[p])]` is 1D $p$-adic normal while its diagonal
`![(η : ℤ_[p]), (η : ℤ_[p])]` fails 2D joint $p$-adic normality. -/
theorem exists_marginal_isJointlyPadicNormal_not_diagonal (p : ℕ) [Fact p.Prime] :
    ∃ η : ℤ_[p]ˣ, IsJointlyPadicNormal p ![(η : ℤ_[p])] ∧
      ¬ IsJointlyPadicNormal p ![(η : ℤ_[p]), (η : ℤ_[p])] := by
  obtain ⟨η, hη⟩ := exists_unit_isJointlyPadicNormal_fin_one p
  exact ⟨η, hη, not_isJointlyPadicNormal_diagonal p (η : ℤ_[p])⟩

/-- **Sharpness of Open Sector in `hasPadicSectorFloorCRT_of_mem_torusOpenSector`**: at the closed
upper endpoint `1 / 2` of `[0, 1 / 2]` (`p = 2, M = 2, k = 0, z = 2 : ℤ_[2], n = 1`),
`HasPadicSectorFloorCRT 2 2 0 (2 : ℤ_[2]) 1` is false. -/
theorem not_hasPadicSectorFloorCRT_upper_endpoint :
    (padicFrac 2 (2 : ℤ_[2]) 1 : AddCircle (1 : ℝ)) ∈
        QuotientAddGroup.mk '' Set.Icc ((0 : ℝ) / (2 : ℝ)) (((0 + 1 : ℕ) : ℝ) / (2 : ℝ)) ∧
      ¬ HasPadicSectorFloorCRT 2 2 0 (2 : ℤ_[2]) 1 := by
  obtain ⟨hmem, hne⟩ := sector_floor_upper_endpoint_ne
  exact ⟨hmem, fun hsec ↦ hne hsec.1⟩

/-- **Sharpness of Non-Collinearity (`hnc`) in `exists_unit_and_levels_sector_wall_crossing`**:
when `coord 0 = ![1]` and `coord 1 = ![1]` are collinear on `Fin 1`, no unit `η : ℤ_[p]ˣ`, levels
`n₀, n₁ : ℕ`, and sector index `k : ℕ` can jump `coord 0` from sector `0` to sector `1` while
holding `coord 1` inside sector `k` at both `n₀` and `n₁`. -/
theorem not_exists_sector_wall_crossing_collinear (p : ℕ) [Fact p.Prime] {M : ℕ} :
    ¬ ∃ (η : ℤ_[p]ˣ) (n₀ n₁ k : ℕ),
      HasPadicSectorFloorCRT p M 0 (η : ℤ_[p]) n₀ ∧
      HasPadicSectorFloorCRT p M 1 (η : ℤ_[p]) n₁ ∧
      HasPadicSectorFloorCRT p M k (η : ℤ_[p]) n₀ ∧
      HasPadicSectorFloorCRT p M k (η : ℤ_[p]) n₁ := by
  rintro ⟨η, n₀, n₁, k, h0, h1, hk0, hk1⟩
  have heq0 : k = 0 := hk0.1.symm.trans h0.1
  have heq1 : k = 1 := hk1.1.symm.trans h1.1
  omega

end WitnessesAndSharpness

end Iwasawa.WeylTorusEquidistribution
end
