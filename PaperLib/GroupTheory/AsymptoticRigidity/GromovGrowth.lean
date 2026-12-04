module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup
public import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Degree
public import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.LowerBound
public import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Theorem
public import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.UpperBound
public import PaperLib.GroupTheory.Growth.Nilpotent

import PaperLib.GroupTheory.Growth.VirtualNilpotence

/-!
# Gromov's Polynomial Growth Theorem, Shalom–Tao Thresholds, and Low-Degree Classification

This module establishes the full qualitative, quantitative, and degree-theoretic forms of Gromov's
polynomial growth theorem from the Breuillard–Green–Tao virtually nilpotent envelope theorem
(`Group.breuillardGreenTaoVirtualNilpotentEnvelope`), Wolf's polynomial growth theorem
(`Group.HasPolynomialGrowth.of_fg_isVirtuallyNilpotent`), and the (under standard Lean axioms)
Bass–Guivarc'h exact
degree formula (`Group.bassGuivarchDegree`):

1. **Under standard Lean axioms, bridges, obstructions, base cases, and sharpness
   counterexamples** (all unmarked,
   zero `.megatheoremAx` dependencies): Wolf's bridge to subset-level polynomial and weakly
   polynomial growth, the unconditional proof that no infinite simple group is virtually nilpotent,
   base-case witnesses on `Multiplicative ℤ`, `Fin d → Multiplicative ℤ`, and
   `TauCeti.HeisenbergGroup ℤ`, and hypothesis-sharpness counterexamples refuting the equivalence
   when polynomial growth, finite generation (`Multiplicative ℚ`), or generation of the ambient
   group (`{1}` in `FreeGroup (Fin 2)`) is dropped.
2. **Shalom–Tao quantitative single-scale and uniform index/step bounds, Gromov's TFAE, and
   infinite simple group superpolynomial growth** (unconditional consequences in Lean with standard
   axioms of
   `Group.breuillardGreenTaoVirtualNilpotentEnvelope`).
3. **Integrality, logarithmic growth limits, integer gaps, and low-degree classification**
   (unconditional consequences under standard Lean axioms combining Gromov's theorem with (under
   standard Lean axioms) Bass–Guivarc'h):
   `Group.polynomialGrowthDegree S ∈ ℕ`, convergence of `log (cayleyGrowth S n) / log n`, absence
   of fractional exponents, integer `(d, d + 1)` gaps, and exact low-degree virtual-$\mathbb{Z}^d$
   classification up to the sharp threshold $d \le 3$.

## Main declarations

* `Group.IsVirtuallyNilpotent.hasPolynomialGrowthSet`,
  `Group.IsVirtuallyNilpotent.hasWeaklyPolynomialGrowthSet`: Wolf's theorem bridged to subset-level
  polynomial and weakly polynomial growth.
* `Group.not_isVirtuallyNilpotent_of_infinite_of_isSimpleGroup`: unconditional proof in Lean with
  standard axioms that
  no infinite simple group is virtually nilpotent.
* `Group.heisenbergIntSymmGenSet`, `Group.isFiniteSymmGenSet_heisenbergIntSymmGenSet`,
  `Group.gromov_baseCase_int`, `Group.gromov_baseCase_freeAbelian`,
  `Group.gromov_baseCase_heisenberg_int`: proved under standard Lean axioms, abelian and
  non-abelian nilpotent base-case
  witnesses.
* `Group.gromov_sharpness_freeGroup_fin_two`, `Group.gromov_sharpness_not_fg_rat`,
  `Group.gromov_sharpness_not_generating_freeGroup_fin_two`: proved under standard Lean axioms,
  hypothesis-sharpness
  counterexamples.
* `Group.exists_singleScale_threshold_of_polynomial_growth`,
  `Group.exists_uniform_index_step_of_cayleyGrowth_le`, `Group.ShalomTaoQuantitativeGrowth`,
  `Group.shalomTaoQuantitativeGrowth`: Shalom–Tao quantitative single-scale threshold and uniform
  index/step bounds for polynomial growth.
* `Group.isVirtuallyNilpotent_of_hasWeaklyPolynomialGrowthSet`,
  `Group.gromov_polynomialGrowth_tfae`, `Group.isVirtuallyNilpotent_iff_hasPolynomialGrowthSet`,
  `Group.isVirtuallyNilpotent_iff_hasWeaklyPolynomialGrowthSet`,
  `Group.hasPolynomialGrowth_iff_isVirtuallyNilpotent`, `Group.GromovPolynomialGrowth`,
  `Group.gromovPolynomialGrowth`: Gromov's polynomial growth theorem in subset-level, weakly
  polynomial, TFAE, `Prop`-packaged, and group-level forms.
* `Group.exists_nat_polynomialGrowthDegree_of_hasPolynomialGrowthSet`,
  `Group.tendsto_log_cayleyGrowth_div_log_of_hasPolynomialGrowthSet`,
  `Group.not_asymp_rpow_of_not_nat`, `Group.add_one_le_polynomialGrowthDegree_of_lt`,
  `Group.two_le_polynomialGrowthDegree_of_one_lt`, `Group.virtually_pi_int_iff_of_le_three`,
  `Group.virtually_pi_int_iff_of_le_two`, `Group.degree_eq_one_iff_virtually_int`,
  `Group.degree_eq_two_iff_virtually_z2`, `Group.degree_eq_two_iff_virtually_prod`,
  `Group.degree_eq_three_iff_virtually_z3`: growth-degree integrality, logarithmic limit, absence
  of fractional exponents, integer degree gaps, and sharp low-degree ($d \le 3$) classification.
* `Group.not_hasWeaklyPolynomialGrowthSet_of_infinite_of_isSimpleGroup`,
  `Group.not_hasPolynomialGrowthSet_of_infinite_of_isSimpleGroup`,
  `Group.hasSuperpolynomialGrowthSet_of_infinite_of_isSimpleGroup`,
  `Group.not_hasPolynomialGrowth_of_infinite_of_isSimpleGroup`: superpolynomial growth and failure
  of polynomial growth for infinite simple groups.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Pointwise Topology

namespace Group

open PaperLib.Group

/-! ### Wolf's Theorem Bridged to Subset-Level Growth -/

section WolfSubsetBridge
variable {G : Type*} [Group G]

/-- **Wolf's Theorem (subset-level polynomial growth)**: every virtually nilpotent group has
polynomial subset growth with respect to any finite symmetric generating set containing `1`. -/
theorem IsVirtuallyNilpotent.hasPolynomialGrowthSet {S : Set G} (hS : IsFiniteSymmGenSet S)
    (hG : IsVirtuallyNilpotent G) : HasPolynomialGrowthSet S := by
  have : Group.FG G := hS.fg
  exact hS.hasPolynomialGrowthSet_iff_hasPolynomialGrowth.mpr
    (HasPolynomialGrowth.of_fg_isVirtuallyNilpotent hG)

/-- **Wolf's Theorem (subset-level weakly polynomial growth)**: every virtually nilpotent group has
weakly polynomial subset growth with respect to any finite symmetric generating set containing
`1`. -/
theorem IsVirtuallyNilpotent.hasWeaklyPolynomialGrowthSet {S : Set G} (hS : IsFiniteSymmGenSet S)
    (hG : IsVirtuallyNilpotent G) : HasWeaklyPolynomialGrowthSet S :=
  (hG.hasPolynomialGrowthSet hS).hasWeaklyPolynomialGrowthSet

end WolfSubsetBridge

/-! ### Unconditional Infinite Simple Group Obstruction -/

section InfiniteSimpleObstruction

/-- **No Infinite Simple Group Is Virtually Nilpotent** (under standard Lean axioms): every
infinite simple group
fails `Group.IsVirtuallyNilpotent`. -/
theorem not_isVirtuallyNilpotent_of_infinite_of_isSimpleGroup {G : Type*} [Group G]
    [Infinite G] [IsSimpleGroup G] : ¬ IsVirtuallyNilpotent G := by
  rintro ⟨Γ, hΓnil, hΓfi⟩
  let N : Subgroup G := Γ.normalCore
  have hNfi : N.FiniteIndex := inferInstance
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    have hfinG : Finite G :=
      Finite.of_equiv (G ⧸ N)
        ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot).toEquiv
    exact not_finite G
  have hN_eq_top : N = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_left hN_ne_bot
  obtain ⟨s, hs⟩ := (isNilpotent_iff_exists_isNilpotentOfStep Γ).mp hΓnil
  have hNstep : IsNilpotentOfStep N s :=
    (isNilpotentOfStep_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.normalCore_le Γ))).mp
      (hs.subgroup (N.subgroupOf Γ))
  have hGnil : Group.IsNilpotent G := by
    have hGstep : IsNilpotentOfStep G s :=
      (isNilpotentOfStep_congr
        ((MulEquiv.subgroupCongr hN_eq_top).trans Subgroup.topEquiv)).mp hNstep
    exact hGstep.isNilpotent
  have hZ_ne_bot : Subgroup.center G ≠ ⊥ := Group.IsNilpotent.center_ne_bot G
  have hZ_eq_top : Subgroup.center G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_left hZ_ne_bot
  have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦
    Subgroup.mem_center_iff.mp (hZ_eq_top ▸ Subgroup.mem_top y) x
  have hnormal : ∀ H : Subgroup G, H.Normal := fun H ↦
    ⟨fun n hn g ↦ by rw [hcomm g n, mul_inv_cancel_right]; exact hn⟩
  obtain ⟨g, hg1⟩ := exists_ne (1 : G)
  have hzpow_ne_bot : Subgroup.zpowers g ≠ ⊥ := fun hbot ↦
    hg1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers g))
  have hzpow_eq_top : Subgroup.zpowers g = ⊤ :=
    have : (Subgroup.zpowers g).Normal := hnormal (Subgroup.zpowers g)
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers g)).resolve_left hzpow_ne_bot
  have hg_fin : IsOfFinOrder g := by
    have : (Subgroup.zpowers (g ^ 2)).Normal := hnormal (Subgroup.zpowers (g ^ 2))
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers (g ^ 2)) with hbot | htop
    · have hg2 : g ^ 2 = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers (g ^ 2))
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hg2⟩
    · have hg_mem : g ∈ Subgroup.zpowers (g ^ 2) := htop ▸ Subgroup.mem_top g
      rcases Subgroup.mem_zpowers_iff.mp hg_mem with ⟨k, hk⟩
      have hzpow1 : g ^ (2 * k - 1 : ℤ) = 1 := by
        rw [zpow_sub, zpow_one, zpow_mul, show (g ^ (2 : ℤ)) = g ^ (2 : ℕ) from zpow_natCast g 2,
          hk, mul_inv_cancel]
      have hne : (2 * k - 1 : ℤ) ≠ 0 := by omega
      have hpow1 : g ^ (2 * k - 1 : ℤ).natAbs = 1 := by
        rcases le_or_gt 0 (2 * k - 1 : ℤ) with hpos | hneg
        · rwa [← zpow_natCast, Int.natAbs_of_nonneg hpos]
        · have hneg' : g ^ (-(2 * k - 1 : ℤ)) = 1 := by rw [zpow_neg, hzpow1, inv_one]
          rwa [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hneg.le]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨(2 * k - 1 : ℤ).natAbs, Int.natAbs_pos.mpr hne, hpow1⟩
  have hfinZpow : Finite (Subgroup.zpowers g) := finite_zpowers.mpr hg_fin
  have hfinG : Finite G :=
    Finite.of_equiv (Subgroup.zpowers g)
      ((MulEquiv.subgroupCongr hzpow_eq_top).trans Subgroup.topEquiv).toEquiv
  exact not_finite G

end InfiniteSimpleObstruction

/-! ### Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Under standard Lean axioms, rank-`1` abelian base case: `Multiplicative ℤ` is virtually
nilpotent with polynomial
subset growth on `Group.intSymmGenSet` and group-level polynomial growth. -/
theorem gromov_baseCase_int :
    IsVirtuallyNilpotent (Multiplicative ℤ) ∧
      HasPolynomialGrowthSet intSymmGenSet ∧
      HasPolynomialGrowth (Multiplicative ℤ) :=
  ⟨⟨⊤, inferInstance, inferInstance⟩, hasPolynomialGrowthSet_intSymmGenSet,
    isFiniteSymmGenSet_intSymmGenSet.hasPolynomialGrowthSet_iff_hasPolynomialGrowth.mp
      hasPolynomialGrowthSet_intSymmGenSet⟩

/-- Under standard Lean axioms, rank-`d` free abelian base case: `Fin d → Multiplicative ℤ` is
virtually nilpotent
and has polynomial word growth for every `d : ℕ`. -/
theorem gromov_baseCase_freeAbelian (d : ℕ) :
    IsVirtuallyNilpotent (Fin d → Multiplicative ℤ) ∧
      HasPolynomialGrowth (Fin d → Multiplicative ℤ) := by
  have hVN : IsVirtuallyNilpotent (Fin d → Multiplicative ℤ) := ⟨⊤, inferInstance, inferInstance⟩
  have : Group.FG (Fin d → Multiplicative ℤ) :=
    Group.fg_iff'.mpr ⟨(freeAbelianStdGenFinset d).card, freeAbelianStdGenFinset d, rfl,
      closure_freeAbelianStdGenFinset_eq_top d⟩
  exact ⟨hVN, HasPolynomialGrowth.of_fg_isVirtuallyNilpotent hVN⟩

/-- Standard finite symmetric generating set of the integer Heisenberg group
`TauCeti.HeisenbergGroup ℤ`, obtained by symmetrizing `TauCeti.HeisenbergGroup.stdGenFinset` with
the identity. -/
def heisenbergIntSymmGenSet : Set (TauCeti.HeisenbergGroup ℤ) :=
  symmUnit (TauCeti.HeisenbergGroup.stdGenFinset : Set (TauCeti.HeisenbergGroup ℤ))

/-- Unfolding identity for `Group.heisenbergIntSymmGenSet`. -/
theorem heisenbergIntSymmGenSet_def :
    heisenbergIntSymmGenSet =
      symmUnit (TauCeti.HeisenbergGroup.stdGenFinset : Set (TauCeti.HeisenbergGroup ℤ)) := rfl

/-- Membership in `Group.heisenbergIntSymmGenSet`: an element belongs to the generating set iff it
or its inverse lies in `TauCeti.HeisenbergGroup.stdGenFinset`, or it is `1`. -/
@[simp, grind =] theorem mem_heisenbergIntSymmGenSet_iff {g : TauCeti.HeisenbergGroup ℤ} :
    g ∈ heisenbergIntSymmGenSet ↔
      g ∈ TauCeti.HeisenbergGroup.stdGenFinset ∨
        g⁻¹ ∈ TauCeti.HeisenbergGroup.stdGenFinset ∨ g = 1 := by
  rw [heisenbergIntSymmGenSet_def, mem_symmUnit_iff, Finset.mem_coe, Finset.mem_coe]

/-- `Group.heisenbergIntSymmGenSet` is a finite symmetric generating set containing `1` of
`TauCeti.HeisenbergGroup ℤ`. -/
theorem isFiniteSymmGenSet_heisenbergIntSymmGenSet :
    IsFiniteSymmGenSet heisenbergIntSymmGenSet :=
  isFiniteSymmGenSet_symmUnit TauCeti.HeisenbergGroup.stdGenFinset.finite_toSet
    TauCeti.HeisenbergGroup.closure_stdGenFinset_eq_top

/-- Under standard Lean axioms, non-abelian nilpotent base case: `TauCeti.HeisenbergGroup ℤ` is
virtually nilpotent,
non-abelian, and has polynomial word growth and polynomial subset growth on
`Group.heisenbergIntSymmGenSet`. -/
theorem gromov_baseCase_heisenberg_int :
    IsVirtuallyNilpotent (TauCeti.HeisenbergGroup ℤ) ∧
      ¬ IsMulCommutative (TauCeti.HeisenbergGroup ℤ) ∧
      HasPolynomialGrowth (TauCeti.HeisenbergGroup ℤ) ∧
      HasPolynomialGrowthSet heisenbergIntSymmGenSet :=
  ⟨⟨⊤, inferInstance, inferInstance⟩, TauCeti.HeisenbergGroup.not_isMulCommutative_int,
    inferInstance,
    isFiniteSymmGenSet_heisenbergIntSymmGenSet.hasPolynomialGrowthSet_iff_hasPolynomialGrowth.mpr
      inferInstance⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping polynomial/weakly
polynomial growth):
the nonabelian free group `FreeGroup (Fin 2)` has a finite symmetric generating set with
exponential and superpolynomial growth, failing both weakly polynomial growth and virtual
nilpotence. -/
theorem gromov_sharpness_freeGroup_fin_two :
    IsFiniteSymmGenSet freeGroupFin2SymmGenSet ∧
      HasExponentialGrowthSet freeGroupFin2SymmGenSet ∧
      HasSuperpolynomialGrowthSet freeGroupFin2SymmGenSet ∧
      ¬ HasWeaklyPolynomialGrowthSet freeGroupFin2SymmGenSet ∧
      ¬ IsVirtuallyNilpotent (FreeGroup (Fin 2)) :=
  ⟨isFiniteSymmGenSet_freeGroupFin2SymmGenSet, hasExponentialGrowthSet_freeGroupFin2SymmGenSet,
    hasSuperpolynomialGrowthSet_freeGroupFin2SymmGenSet,
    not_hasWeaklyPolynomialGrowthSet_freeGroupFin2SymmGenSet,
    not_isVirtuallyNilpotent_freeGroup_fin_two⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping finite generation):
`Multiplicative ℚ`
is abelian (hence virtually nilpotent) yet not finitely generated, so it fails
`Group.HasPolynomialGrowth`. -/
theorem gromov_sharpness_not_fg_rat :
    IsVirtuallyNilpotent (Multiplicative ℚ) ∧
      ¬ Group.FG (Multiplicative ℚ) ∧
      ¬ HasPolynomialGrowth (Multiplicative ℚ) := by
  have hVN : IsVirtuallyNilpotent (Multiplicative ℚ) := ⟨⊤, inferInstance, inferInstance⟩
  have hnotFG : ¬ Group.FG (Multiplicative ℚ) := by
    intro hFG
    obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG
    let D : ℕ := ∏ q ∈ S, q.toAdd.den
    have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.toAdd.den_pos
    have hmem_int : ∀ x ∈ Subgroup.closure (S : Set (Multiplicative ℚ)),
        ∃ m : ℤ, (D : ℚ) * x.toAdd = (m : ℚ) := by
      intro x hx
      refine Subgroup.closure_induction (fun q hq ↦ ?_) ⟨0, by simp⟩
        (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ ↦
          ⟨ma + mb, by rw [toAdd_mul, mul_add, hma, hmb]; push_cast; rfl⟩)
        (fun a _ ⟨ma, hma⟩ ↦ ⟨-ma, by rw [toAdd_inv, mul_neg, hma]; push_cast; rfl⟩) hx
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : Multiplicative ℚ ↦ r.toAdd.den)
        (Finset.mem_coe.mp hq)
      refine ⟨(k : ℤ) * q.toAdd.num, ?_⟩
      have hDq : (D : ℚ) = (q.toAdd.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
      rw [hDq, mul_right_comm, Rat.den_mul_eq_num]
      push_cast
      ring
    have hhalf_mem : Multiplicative.ofAdd (1 / (2 * (D : ℚ))) ∈
        Subgroup.closure (S : Set (Multiplicative ℚ)) := hS ▸ Subgroup.mem_top _
    obtain ⟨m, hm⟩ := hmem_int _ hhalf_mem
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hm_eq : (2 : ℚ) * (m : ℚ) = 1 := by
      simp only [toAdd_ofAdd] at hm
      field_simp [hD_ne] at hm
      linarith
    have hm_int : 2 * m = 1 := by exact_mod_cast hm_eq
    omega
  exact ⟨hVN, hnotFG, fun hpoly ↦ hnotFG (hasPolynomialGrowth_iff.mp hpoly).1⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping generation
`Subgroup.closure S = ⊤`):
`{1}` in `FreeGroup (Fin 2)` is finite, symmetric, contains `1`, and has polynomial subset growth,
yet `FreeGroup (Fin 2)` is not virtually nilpotent. -/
theorem gromov_sharpness_not_generating_freeGroup_fin_two :
    ({(1 : FreeGroup (Fin 2))} : Set (FreeGroup (Fin 2))).Finite ∧
      (1 : FreeGroup (Fin 2)) ∈ ({(1 : FreeGroup (Fin 2))} : Set (FreeGroup (Fin 2))) ∧
      ({(1 : FreeGroup (Fin 2))} : Set (FreeGroup (Fin 2)))⁻¹ = {(1 : FreeGroup (Fin 2))} ∧
      HasPolynomialGrowthSet ({(1 : FreeGroup (Fin 2))} : Set (FreeGroup (Fin 2))) ∧
      ¬ IsVirtuallyNilpotent (FreeGroup (Fin 2)) := by
  refine ⟨Set.finite_singleton 1, Set.mem_singleton 1, by simp, ?_,
    not_isVirtuallyNilpotent_freeGroup_fin_two⟩
  refine ⟨1, zero_lt_one, 0, le_rfl, fun n _ ↦ ?_⟩
  rw [cayleyGrowth_def, Set.singleton_one, one_pow, ← Set.singleton_one, Set.ncard_singleton,
    Real.rpow_zero]
  norm_num

end BaseCasesAndSharpness

/-! ### Quantitative Ternary Scale Extraction and Centralizer Index Descent -/

section QuantitativeHelpers
variable {G : Type*} [Group G]

private lemma exists_tripling_index_of_pow_lt {S : Set G} (hSfin : S.Finite) (h1 : (1 : G) ∈ S)
    {M₀ t : ℕ} {K : ℝ} (hK : 0 ≤ K) (hlt : (cayleyGrowth S (M₀ * 3 ^ t) : ℝ) < K ^ t) :
    ∃ j : ℕ, j < t ∧
      (((S ^ (M₀ * 3 ^ j)) ^ 3).ncard : ℝ) ≤ K * ((S ^ (M₀ * 3 ^ j)).ncard : ℝ) := by
  by_contra! hcontra
  have hind : ∀ k : ℕ, k ≤ t →
      K ^ k * ((S ^ M₀).ncard : ℝ) ≤ ((S ^ (M₀ * 3 ^ k)).ncard : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < t := Nat.lt_of_succ_le hk
      have hstep := (hcontra k hklt).le
      have hpow : (S ^ (M₀ * 3 ^ k)) ^ 3 = S ^ (M₀ * 3 ^ (k + 1)) := by
        rw [← pow_mul, mul_assoc, ← pow_succ]
      rw [hpow] at hstep
      exact (by ring : K ^ (k + 1) * ((S ^ M₀).ncard : ℝ) =
        K * (K ^ k * ((S ^ M₀).ncard : ℝ))).le.trans
        ((mul_le_mul_of_nonneg_left (ih hklt.le) hK).trans hstep)
  have h1S : (1 : ℝ) ≤ ((S ^ M₀).ncard : ℝ) := by
    rw [← cayleyGrowth_def]; exact_mod_cast one_le_cayleyGrowth hSfin h1 M₀
  have hlow : K ^ t ≤ ((S ^ (M₀ * 3 ^ t)).ncard : ℝ) :=
    (mul_one (K ^ t)).symm.le.trans ((mul_le_mul_of_nonneg_left h1S (pow_nonneg hK t)).trans
      (hind t le_rfl))
  rw [cayleyGrowth_def] at hlt
  linarith

private lemma three_pow_mul_rpow_eq (d : ℝ) (t : ℕ) :
    (3 : ℝ) ^ t * ((3 : ℝ) ^ t) ^ d = ((3 : ℝ) ^ (d + 1)) ^ t := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, mul_pow,
    ← Real.rpow_natCast ((3 : ℝ) ^ d) t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_natCast (3 : ℝ) t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    mul_comm (t : ℝ) d, mul_comm]

private lemma exists_tripling_scale_of_single_scale_le {S : Set G}
    (hSfin : S.Finite) (h1 : (1 : G) ∈ S) (hinv : S⁻¹ = S) {M₀ t : ℕ} (hM₀ : 1 ≤ M₀)
    {d : ℝ} (hd : 0 ≤ d) {n₀ : ℕ} (hlo : M₀ * 3 ^ t ≤ n₀) (hhi : n₀ < M₀ * 3 ^ (t + 1))
    (hlt : (3 * (M₀ : ℝ)) ^ d < (3 : ℝ) ^ t)
    (hbound : (cayleyGrowth S n₀ : ℝ) ≤ (n₀ : ℝ) ^ d) :
    ∃ j : ℕ, j < t ∧
      let B := S ^ (M₀ * 3 ^ j)
      S ^ M₀ ⊆ B ∧ ((B ^ 3).ncard : ℝ) ≤ (3 : ℝ) ^ (d + 1) * (B.ncard : ℝ) ∧
      (B ^ 2).Finite ∧ IsApproximateSubgroup (((3 : ℝ) ^ (d + 1)) ^ 3) (B ^ 2) := by
  have hcap : (cayleyGrowth S (M₀ * 3 ^ t) : ℝ) < ((3 : ℝ) ^ (d + 1)) ^ t := by
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
    calc (cayleyGrowth S (M₀ * 3 ^ t) : ℝ)
        ≤ (cayleyGrowth S n₀ : ℝ) := by exact_mod_cast cayleyGrowth_mono hSfin h1 hlo
      _ ≤ (n₀ : ℝ) ^ d := hbound
      _ ≤ ((M₀ * 3 ^ (t + 1) : ℕ) : ℝ) ^ d :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hhi.le) hd
      _ = ((3 * (M₀ : ℝ)) * (3 : ℝ) ^ t) ^ d := by
          congr 1; push_cast; rw [pow_succ]; ring
      _ = (3 * (M₀ : ℝ)) ^ d * ((3 : ℝ) ^ t) ^ d :=
          Real.mul_rpow (by positivity) (by positivity)
      _ < (3 : ℝ) ^ t * ((3 : ℝ) ^ t) ^ d :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ((3 : ℝ) ^ (d + 1)) ^ t := three_pow_mul_rpow_eq d t
  obtain ⟨j, hjt, hB3⟩ := exists_tripling_index_of_pow_lt hSfin h1 (by positivity) hcap
  let B : Set G := S ^ (M₀ * 3 ^ j)
  have hBfin : B.Finite := by
    dsimp only [B]; rw [← cayleyBall_def]; exact finite_cayleyBall hSfin (M₀ * 3 ^ j)
  have hB1 : (1 : G) ∈ B := Set.one_mem_pow h1
  have hBsymm : B⁻¹ = B := by simp only [B]; rw [← inv_pow, hinv]
  refine ⟨j, hjt, Set.pow_subset_pow_right h1 (Nat.le_mul_of_pos_right M₀ (pow_pos (by decide) j)),
    hB3, cayleyBall_def B 2 ▸ finite_cayleyBall hBfin 2,
    isApproximateSubgroup_sq_of_ncard_pow_three_le hBfin hB1 hBsymm hB3⟩

end QuantitativeHelpers

/-! ### Shalom–Tao Quantitative Thresholds, Gromov's Theorem, and Simple Group Corollaries -/

section GromovAndShalomTao

/-- **Shalom–Tao Quantitative Single-Scale Polynomial Growth Threshold** (derived from
`Group.breuillardGreenTaoVirtualNilpotentEnvelope`): for every real exponent $d \ge 0$, there
exist uniform thresholds $N_0 \ge 1$ and $S_0 \le 6 \lfloor 3 (d + 1) \log_2 3 \rfloor + 7$
depending only on $d$ such that any group $G$ in universe `u` with a finite symmetric generating
set $S \ni 1$ satisfying $\gamma_{G, S}(n_0) \le n_0^d$ at a single scale $n_0 \ge N_0$ contains a
finite-index subgroup nilpotent of step at most $S_0$. -/
theorem exists_singleScale_threshold_of_polynomial_growth.{u} {d : ℝ} (hd : 0 ≤ d) :
    ∃ (N₀ S₀ : ℕ), 1 ≤ N₀ ∧ S₀ ≤ 6 * ⌊3 * (d + 1) * Real.logb 2 3⌋₊ + 7 ∧
      ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
        ∀ {n₀ : ℕ}, N₀ ≤ n₀ → (cayleyGrowth S n₀ : ℝ) ≤ (n₀ : ℝ) ^ d →
          ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ IsNilpotentOfStep Γ S₀ := by
  have hK1 : 1 ≤ (3 : ℝ) ^ (d + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨M, s, r, -, hslog, henv⟩ :=
    breuillardGreenTaoVirtualNilpotentEnvelope_iff.mp
      breuillardGreenTaoVirtualNilpotentEnvelope.{u} (one_le_pow₀ hK1 (n := 3))
  have hlog_eq : Real.logb 2 (((3 : ℝ) ^ (d + 1)) ^ 3) = 3 * (d + 1) * Real.logb 2 3 := by
    rw [Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 3)]
    push_cast; ring
  have hlog_nonneg : 0 ≤ 3 * (d + 1) * Real.logb 2 3 := by
    have : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
    positivity
  have hs_nat : s ≤ 6 * ⌊3 * (d + 1) * Real.logb 2 3⌋₊ + 6 := by
    rw [hlog_eq, ← Int.natCast_floor_eq_floor hlog_nonneg] at hslog
    exact_mod_cast hslog
  let M₀ : ℕ := max ⌈M⌉₊ 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right _ _
  have hMM₀ : M ≤ (M₀ : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast le_max_left ⌈M⌉₊ 1)
  obtain ⟨t₀, ht₀⟩ := exists_nat_gt ((3 * (M₀ : ℝ)) ^ d)
  have ht₀_lt : (3 * (M₀ : ℝ)) ^ d < (3 : ℝ) ^ t₀ :=
    ht₀.trans (by exact_mod_cast Nat.lt_pow_self (n := t₀) (by decide : 1 < 3))
  refine ⟨M₀ * 3 ^ t₀, s + 1, Nat.mul_le_mul hM₀_ge1 (Nat.one_le_pow _ 3 (by decide)),
    by omega, fun G _ S hS n₀ hn₀ hbound ↦ ?_⟩
  let t : ℕ := Nat.log 3 (n₀ / M₀)
  have hdiv_ge : 3 ^ t₀ ≤ n₀ / M₀ := (Nat.le_div_iff_mul_le hM₀_ge1).mpr (by rwa [mul_comm])
  have ht₀_le_t : t₀ ≤ t := Nat.le_log_of_pow_le (by decide : 1 < 3) hdiv_ge
  have hdiv_ne : n₀ / M₀ ≠ 0 := by
    have : 1 ≤ 3 ^ t₀ := Nat.one_le_pow _ 3 (by decide)
    omega
  have hlo : M₀ * 3 ^ t ≤ n₀ :=
    (Nat.mul_le_mul_left M₀ (Nat.pow_log_le_self 3 hdiv_ne)).trans (Nat.mul_div_le n₀ M₀)
  have hhi : n₀ < M₀ * 3 ^ (t + 1) :=
    (Nat.lt_mul_div_succ n₀ hM₀_ge1).trans_le
      (Nat.mul_le_mul_left M₀ (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (n₀ / M₀)))
  have hlt : (3 * (M₀ : ℝ)) ^ d < (3 : ℝ) ^ t :=
    ht₀_lt.trans_le (pow_le_pow_right₀ (by norm_num) ht₀_le_t)
  obtain ⟨j, -, hSM₀_sub, -, hAfin, hA⟩ :=
    exists_tripling_scale_of_single_scale_le hS.finite hS.one_mem hS.inv_eq_self hM₀_ge1 hd hlo hhi
      hlt hbound
  let B : Set G := S ^ (M₀ * 3 ^ j)
  obtain ⟨G₀, H, hHnorm, henv₀⟩ := henv G (B ^ 2) hAfin hA
  obtain ⟨-, hHfin, -, -, hnil, ⟨Z, hZfin, -, hZM, hZcov⟩⟩ :=
    (isVirtuallyNilpotentEnvelope_iff _ _ _ _ _ _).mp henv₀
  have hZM₀ : Z.ncard ≤ M₀ := Nat.cast_le.mp (hZM.trans hMM₀)
  have hB1 : (1 : G) ∈ B := Set.one_mem_pow hS.one_mem
  have hcov : S ^ M₀ ⊆ Z * (G₀ : Set G) :=
    hSM₀_sub.trans ((Set.subset_pow hB1 (by decide)).trans hZcov)
  have : G₀.FiniteIndex := finiteIndex_of_pow_subset_mul hS G₀ hZfin hZM₀ hcov
  exact exists_finiteIndex_isNilpotentOfStep_of_quotient G₀ H hHfin hnil

/-- **Uniform Index and Nilpotency Step Bounds for Polynomial Growth** (derived from
`Group.breuillardGreenTaoVirtualNilpotentEnvelope`): for every $C > 0$ and $d \ge 0$, there exist
uniform bounds $I_0, S_0 \in \mathbb{N}$ with $S_0 \le 6 \lfloor 3 (d + 1) \log_2 3 \rfloor + 7$
such that every group $G$ in universe `u` with a finite symmetric generating set $S \ni 1$
satisfying $\gamma_{G, S}(m) \le C m^d$ for all $m \ge 1$ contains a finite-index subgroup
$\Gamma \le G$ with $[G : \Gamma] \le I_0$ and nilpotency step at most $S_0$. -/
theorem exists_uniform_index_step_of_cayleyGrowth_le.{u} {C d : ℝ} (hC : 0 < C) (hd : 0 ≤ d) :
    ∃ (I₀ S₀ : ℕ), S₀ ≤ 6 * ⌊3 * (d + 1) * Real.logb 2 3⌋₊ + 7 ∧
      ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
        (∀ m : ℕ, 1 ≤ m → (cayleyGrowth S m : ℝ) ≤ C * (m : ℝ) ^ d) →
          ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ Γ.index ≤ I₀ ∧ IsNilpotentOfStep Γ S₀ := by
  have hK1 : 1 ≤ (3 : ℝ) ^ (d + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨M, s, r, -, hslog, henv⟩ :=
    breuillardGreenTaoVirtualNilpotentEnvelope_iff.mp
      breuillardGreenTaoVirtualNilpotentEnvelope.{u} (one_le_pow₀ hK1 (n := 3))
  have hlog_eq : Real.logb 2 (((3 : ℝ) ^ (d + 1)) ^ 3) = 3 * (d + 1) * Real.logb 2 3 := by
    rw [Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 3)]
    push_cast; ring
  have hlog_nonneg : 0 ≤ 3 * (d + 1) * Real.logb 2 3 := by
    have : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
    positivity
  have hs_nat : s ≤ 6 * ⌊3 * (d + 1) * Real.logb 2 3⌋₊ + 6 := by
    rw [hlog_eq, ← Int.natCast_floor_eq_floor hlog_nonneg] at hslog
    exact_mod_cast hslog
  let M₀ : ℕ := max ⌈M⌉₊ 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right _ _
  have hMM₀ : M ≤ (M₀ : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast le_max_left ⌈M⌉₊ 1)
  have hCM_pos : 0 < C * (M₀ : ℝ) ^ d := by positivity
  let t : ℕ := ⌊Real.logb 3 (C * (M₀ : ℝ) ^ d)⌋₊ + 1
  have ht_lt : C * (M₀ : ℝ) ^ d < (3 : ℝ) ^ t := by
    calc C * (M₀ : ℝ) ^ d
        = (3 : ℝ) ^ Real.logb 3 (C * (M₀ : ℝ) ^ d) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hCM_pos).symm
      _ < (3 : ℝ) ^ (t : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
            simpa only [t, Nat.cast_add, Nat.cast_one] using
              Nat.lt_floor_add_one (Real.logb 3 (C * (M₀ : ℝ) ^ d)))
      _ = (3 : ℝ) ^ t := Real.rpow_natCast 3 t
  let Hmax : ℕ := ⌊C * ((8 * M₀ * 3 ^ t : ℕ) : ℝ) ^ d⌋₊
  refine ⟨M₀ * Hmax.factorial, s + 1, by omega, fun G _ S hS hbound ↦ ?_⟩
  have hcap : (cayleyGrowth S (M₀ * 3 ^ t) : ℝ) < ((3 : ℝ) ^ (d + 1)) ^ t := by
    calc (cayleyGrowth S (M₀ * 3 ^ t) : ℝ)
        ≤ C * ((M₀ * 3 ^ t : ℕ) : ℝ) ^ d :=
          hbound (M₀ * 3 ^ t) (Nat.mul_le_mul hM₀_ge1 (Nat.one_le_pow _ 3 (by decide)))
      _ = C * (M₀ : ℝ) ^ d * ((3 : ℝ) ^ t) ^ d := by
          push_cast; rw [Real.mul_rpow (Nat.cast_nonneg M₀) (by positivity), mul_assoc]
      _ < (3 : ℝ) ^ t * ((3 : ℝ) ^ t) ^ d :=
          mul_lt_mul_of_pos_right ht_lt (by positivity)
      _ = ((3 : ℝ) ^ (d + 1)) ^ t := three_pow_mul_rpow_eq d t
  obtain ⟨j, hjt, hB3⟩ := exists_tripling_index_of_pow_lt hS.finite hS.one_mem (by positivity) hcap
  let B : Set G := S ^ (M₀ * 3 ^ j)
  have hBfin : B.Finite := by
    dsimp only [B]; rw [← cayleyBall_def]; exact finite_cayleyBall hS.finite (M₀ * 3 ^ j)
  have hB1 : (1 : G) ∈ B := Set.one_mem_pow hS.one_mem
  have hBsymm : B⁻¹ = B := by simp only [B]; rw [← inv_pow, hS.inv_eq_self]
  have hAfin : (B ^ 2).Finite := cayleyBall_def B 2 ▸ finite_cayleyBall hBfin 2
  have hA : IsApproximateSubgroup (((3 : ℝ) ^ (d + 1)) ^ 3) (B ^ 2) :=
    isApproximateSubgroup_sq_of_ncard_pow_three_le hBfin hB1 hBsymm hB3
  obtain ⟨G₀, H, hHnorm, henv₀⟩ := henv G (B ^ 2) hAfin hA
  obtain ⟨-, hHfin, hHA4, -, hnil, ⟨Z, hZfin, -, hZM, hZcov⟩⟩ :=
    (isVirtuallyNilpotentEnvelope_iff _ _ _ _ _ _).mp henv₀
  have hZM₀ : Z.ncard ≤ M₀ := Nat.cast_le.mp (hZM.trans hMM₀)
  have hcov : S ^ M₀ ⊆ Z * (G₀ : Set G) :=
    (Set.pow_subset_pow_right hS.one_mem (Nat.le_mul_of_pos_right M₀ (pow_pos (by decide) j))).trans
      ((Set.subset_pow hB1 (by decide)).trans hZcov)
  have : G₀.FiniteIndex := finiteIndex_of_pow_subset_mul hS G₀ hZfin hZM₀ hcov
  have hG₀_idx : G₀.index ≤ M₀ := (index_le_of_pow_subset_mul hS G₀ hZfin hZM₀ hcov).trans hZM₀
  have hA4_sub : (B ^ 2) ^ 4 ⊆ S ^ (8 * M₀ * 3 ^ t) := by
    have hpow8 : (B ^ 2) ^ 4 = S ^ (8 * M₀ * 3 ^ j) := by
      simp only [B, ← pow_mul]
      congr 1; ring
    rw [hpow8]
    exact Set.pow_subset_pow_right hS.one_mem
      (Nat.mul_le_mul_left (8 * M₀) (Nat.pow_le_pow_right (by decide) hjt.le))
  have hH_card_le : Nat.card H ≤ Hmax := by
    have hncard_le : Nat.card H ≤ cayleyGrowth S (8 * M₀ * 3 ^ t) := by
      have hcardH : Nat.card H = (H : Set G₀).ncard := Nat.card_coe_set_eq (H : Set G₀)
      rw [hcardH, ← Set.ncard_image_of_injective (H : Set G₀) Subtype.val_injective,
        cayleyGrowth_def]
      exact Set.ncard_le_ncard (hHA4.trans hA4_sub)
        (cayleyBall_def S _ ▸ finite_cayleyBall hS.finite _)
    have hpos8 : 1 ≤ 8 * M₀ * 3 ^ t :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 8) hM₀_ge1)
        (Nat.one_le_pow _ 3 (by decide))
    exact Nat.le_floor ((Nat.cast_le.mpr hncard_le).trans (hbound (8 * M₀ * 3 ^ t) hpos8))
  obtain ⟨Γ, hΓfi, hΓidx, hΓnil⟩ :=
    exists_finiteIndex_index_le_isNilpotentOfStep_of_quotient G₀ H hHfin hnil
  exact ⟨Γ, hΓfi, hΓidx.trans (Nat.mul_le_mul hG₀_idx (Nat.factorial_le hH_card_le)), hΓnil⟩

/-- **Weakly Polynomial Growth Implies Virtual Nilpotence** (via Shalom–Tao single-scale
threshold): if $S \subseteq G$ is a finite symmetric generating set containing `1` with weakly
polynomial growth (`Group.HasWeaklyPolynomialGrowthSet S`), then $G$ is virtually nilpotent. -/
theorem isVirtuallyNilpotent_of_hasWeaklyPolynomialGrowthSet.{u} {G : Type u} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (hweak : HasWeaklyPolynomialGrowthSet S) :
    IsVirtuallyNilpotent G := by
  obtain ⟨C, _, d, hd, u, hu_mono, _, hbound⟩ := hasWeaklyPolynomialGrowthSet_iff.mp hweak
  obtain ⟨N₀, S₀, -, -, hthresh⟩ :=
    exists_singleScale_threshold_of_polynomial_growth.{u} (d := d + 1) (by linarith)
  let k : ℕ := max N₀ (⌈C⌉₊ + 1)
  have hk_le : k ≤ u k := hu_mono.id_le k
  have hN₀_le : N₀ ≤ u k := (le_max_left _ _).trans hk_le
  have hC_le : C ≤ (u k : ℝ) :=
    (Nat.le_ceil C).trans
      (by exact_mod_cast (Nat.le_succ ⌈C⌉₊).trans ((le_max_right _ _).trans hk_le))
  have huk_pos : (0 : ℝ) < (u k : ℝ) := by
    have : 1 ≤ u k := (Nat.le_add_left 1 ⌈C⌉₊).trans ((le_max_right _ _).trans hk_le)
    exact_mod_cast this
  have hsingle : (cayleyGrowth S (u k) : ℝ) ≤ (u k : ℝ) ^ (d + 1) := by
    calc (cayleyGrowth S (u k) : ℝ)
        ≤ C * (u k : ℝ) ^ d := hbound k
      _ ≤ (u k : ℝ) * (u k : ℝ) ^ d := mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (u k : ℝ) ^ (d + 1) := by rw [Real.rpow_add_one huk_pos.ne', mul_comm]
  obtain ⟨Γ, hΓfi, hΓnil⟩ := hthresh G S hS hN₀_le hsingle
  exact (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mpr ⟨Γ, S₀, hΓfi, hΓnil⟩

/-- **Gromov's Polynomial Growth Theorem (Three-Way Equivalence)**: for any group $G$ in universe
`u` and finite symmetric generating set $S \ni 1$, virtual nilpotence of $G$, polynomial growth of
$S$, and weakly polynomial growth of $S$ are equivalent. -/
theorem gromov_polynomialGrowth_tfae.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    List.TFAE
      [IsVirtuallyNilpotent G, HasPolynomialGrowthSet S, HasWeaklyPolynomialGrowthSet S] := by
  tfae_have 1 → 2 := fun h ↦ h.hasPolynomialGrowthSet hS
  tfae_have 2 → 3 := HasPolynomialGrowthSet.hasWeaklyPolynomialGrowthSet
  tfae_have 3 → 1 := isVirtuallyNilpotent_of_hasWeaklyPolynomialGrowthSet hS
  tfae_finish

/-- **Gromov's Polynomial Growth Theorem (Subset Form)**: for any finite symmetric generating set
$S \ni 1$ of $G$, $G$ is virtually nilpotent if and only if $S$ has polynomial growth. -/
theorem isVirtuallyNilpotent_iff_hasPolynomialGrowthSet.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) : IsVirtuallyNilpotent G ↔ HasPolynomialGrowthSet S :=
  (gromov_polynomialGrowth_tfae hS).out 1 2

/-- **Gromov's Polynomial Growth Theorem (Weakly Polynomial Form)**: for any finite symmetric
generating set $S \ni 1$ of $G$, $G$ is virtually nilpotent if and only if $S$ has weakly
polynomial growth. -/
theorem isVirtuallyNilpotent_iff_hasWeaklyPolynomialGrowthSet.{u} {G : Type u} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) :
    IsVirtuallyNilpotent G ↔ HasWeaklyPolynomialGrowthSet S :=
  (gromov_polynomialGrowth_tfae hS).out 1 3

/-- **Gromov's Polynomial Growth Theorem (Group-Level Form)**: a finitely generated group $G$ has
polynomial word growth (`Group.HasPolynomialGrowth G`) if and only if $G$ is virtually nilpotent
(`Group.IsVirtuallyNilpotent G`). -/
theorem hasPolynomialGrowth_iff_isVirtuallyNilpotent.{u} (G : Type u) [Group G] [Group.FG G] :
    HasPolynomialGrowth G ↔ IsVirtuallyNilpotent G := by
  obtain ⟨S, hS⟩ := exists_isFiniteSymmGenSet G
  exact hS.hasPolynomialGrowthSet_iff_hasPolynomialGrowth.symm.trans
    (isVirtuallyNilpotent_iff_hasPolynomialGrowthSet hS).symm

/-- **No Infinite Simple Group Has Weakly Polynomial Subset Growth**: every infinite simple group
fails `Group.HasWeaklyPolynomialGrowthSet` with respect to every finite symmetric generating set
containing `1`. -/
theorem not_hasWeaklyPolynomialGrowthSet_of_infinite_of_isSimpleGroup.{u} {G : Type u} [Group G]
    [Infinite G] [IsSimpleGroup G] {S : Set G} (hS : IsFiniteSymmGenSet S) :
    ¬ HasWeaklyPolynomialGrowthSet S := fun hweak ↦
  not_isVirtuallyNilpotent_of_infinite_of_isSimpleGroup
    (isVirtuallyNilpotent_of_hasWeaklyPolynomialGrowthSet hS hweak)

/-- **No Infinite Simple Group Has Polynomial Subset Growth**: every infinite simple group fails
`Group.HasPolynomialGrowthSet` with respect to every finite symmetric generating set containing
`1`. -/
theorem not_hasPolynomialGrowthSet_of_infinite_of_isSimpleGroup.{u} {G : Type u} [Group G]
    [Infinite G] [IsSimpleGroup G] {S : Set G} (hS : IsFiniteSymmGenSet S) :
    ¬ HasPolynomialGrowthSet S := fun hpoly ↦
  not_hasWeaklyPolynomialGrowthSet_of_infinite_of_isSimpleGroup hS
    hpoly.hasWeaklyPolynomialGrowthSet

/-- **Superpolynomial Growth of Finitely Generated Infinite Simple Groups**: every infinite simple
group has superpolynomial subset growth with respect to every finite symmetric generating set
containing `1`. -/
theorem hasSuperpolynomialGrowthSet_of_infinite_of_isSimpleGroup.{u} {G : Type u} [Group G]
    [Infinite G] [IsSimpleGroup G] {S : Set G} (hS : IsFiniteSymmGenSet S) :
    HasSuperpolynomialGrowthSet S :=
  hasSuperpolynomialGrowthSet_iff_not_hasWeaklyPolynomialGrowthSet.mpr
    (not_hasWeaklyPolynomialGrowthSet_of_infinite_of_isSimpleGroup hS)

/-- **No Infinite Simple Group Has Polynomial Word Growth**: every infinite simple group fails
`Group.HasPolynomialGrowth`. -/
theorem not_hasPolynomialGrowth_of_infinite_of_isSimpleGroup.{u} (G : Type u) [Group G]
    [Infinite G] [IsSimpleGroup G] : ¬ HasPolynomialGrowth G := fun hpoly ↦ by
  have : Group.FG G := (hasPolynomialGrowth_iff.mp hpoly).1
  exact not_isVirtuallyNilpotent_of_infinite_of_isSimpleGroup
    ((hasPolynomialGrowth_iff_isVirtuallyNilpotent G).mp hpoly)

/-- `Prop` packaging of Gromov's polynomial growth theorem in universe `u`. -/
def GromovPolynomialGrowth.{u} : Prop :=
  ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
    (IsVirtuallyNilpotent G ↔ HasPolynomialGrowthSet S) ∧
      (HasPolynomialGrowthSet S ↔ HasWeaklyPolynomialGrowthSet S)

/-- Unfolding characterization of `Group.GromovPolynomialGrowth`. -/
@[simp, grind =]
theorem gromovPolynomialGrowth_iff.{u} :
    GromovPolynomialGrowth.{u} ↔
      ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
        (IsVirtuallyNilpotent G ↔ HasPolynomialGrowthSet S) ∧
          (HasPolynomialGrowthSet S ↔ HasWeaklyPolynomialGrowthSet S) :=
  Iff.rfl

/-- **Gromov's Polynomial Growth Theorem** (`Prop`-packaged form, derived unconditionally from
`Group.breuillardGreenTaoVirtualNilpotentEnvelope`). -/
theorem gromovPolynomialGrowth.{u} : GromovPolynomialGrowth.{u} :=
  fun _ _ _ hS ↦ ⟨(gromov_polynomialGrowth_tfae hS).out 1 2,
    (gromov_polynomialGrowth_tfae hS).out 2 3⟩

/-- `Prop` packaging of the Shalom–Tao single-scale quantitative polynomial growth threshold in
universe `u`. -/
def ShalomTaoQuantitativeGrowth.{u} : Prop :=
  ∀ (d : ℝ), 0 ≤ d →
    ∃ (N₀ S₀ : ℕ), 1 ≤ N₀ ∧
      ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
        ∀ n₀ : ℕ, N₀ ≤ n₀ → (cayleyGrowth S n₀ : ℝ) ≤ (n₀ : ℝ) ^ d →
          ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ IsNilpotentOfStep Γ S₀

/-- Unfolding characterization of `Group.ShalomTaoQuantitativeGrowth`. -/
@[simp, grind =]
theorem shalomTaoQuantitativeGrowth_iff.{u} :
    ShalomTaoQuantitativeGrowth.{u} ↔
      ∀ (d : ℝ), 0 ≤ d →
        ∃ (N₀ S₀ : ℕ), 1 ≤ N₀ ∧
          ∀ (G : Type u) [Group G] (S : Set G), IsFiniteSymmGenSet S →
            ∀ n₀ : ℕ, N₀ ≤ n₀ → (cayleyGrowth S n₀ : ℝ) ≤ (n₀ : ℝ) ^ d →
              ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ IsNilpotentOfStep Γ S₀ :=
  Iff.rfl

/-- **Shalom–Tao Quantitative Polynomial Growth Threshold** (`Prop`-packaged form, derived
unconditionally from `Group.breuillardGreenTaoVirtualNilpotentEnvelope`). -/
theorem shalomTaoQuantitativeGrowth.{u} : ShalomTaoQuantitativeGrowth.{u} := fun _ hd ↦ by
  obtain ⟨N₀, S₀, hN₀, _, h⟩ := exists_singleScale_threshold_of_polynomial_growth.{u} hd
  exact ⟨N₀, S₀, hN₀, h⟩

end GromovAndShalomTao

/-! ### Degree Integrality, Logarithmic Limits, Integer Gaps, and Low-Degree Classification -/

section DegreeIntegralityAndLowDegree

/-- **Integrality of the Polynomial Growth Exponent**: for every group `G` in universe `u` with a
finite symmetric generating set `S` (`1 ∈ S`) of polynomial growth, there exists `D : ℕ` such that
`polynomialGrowthDegree S = D`, `(polynomialGrowthDegree S).toReal = D`, and
`log (cayleyGrowth S n) / log n → D` as `n → ∞`. -/
theorem exists_nat_polynomialGrowthDegree_of_hasPolynomialGrowthSet.{u} {G : Type u} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (hpoly : HasPolynomialGrowthSet S) :
    ∃ D : ℕ, polynomialGrowthDegree S = (D : ℝ≥0∞) ∧
      (polynomialGrowthDegree S).toReal = (D : ℝ) ∧
      Tendsto (fun n : ℕ ↦ Real.log (cayleyGrowth S n : ℝ) / Real.log (n : ℝ)) atTop
        (nhds (D : ℝ)) := by
  have hvn : IsVirtuallyNilpotent G :=
    (isVirtuallyNilpotent_iff_hasPolynomialGrowthSet hS).mpr hpoly
  obtain ⟨Γ, s, hfin, hs⟩ := (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mp hvn
  have hdeg : polynomialGrowthDegree S = (bassGuivarchStepSum Γ s : ℝ≥0∞) :=
    polynomialGrowthDegree_eq_bassGuivarchStepSum hS Γ hs
  exact ⟨bassGuivarchStepSum Γ s, hdeg, by rw [hdeg, ENNReal.toReal_natCast],
    tendsto_log_cayleyGrowth_div_log_of_isNilpotentOfStep hS Γ hs⟩

/-- **Logarithmic Limit of Polynomial Growth**: for any finite symmetric generating set `S`
(`1 ∈ S`) of polynomial growth,
`log (cayleyGrowth S n) / log n → (polynomialGrowthDegree S).toReal`. -/
theorem tendsto_log_cayleyGrowth_div_log_of_hasPolynomialGrowthSet.{u} {G : Type u} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (hpoly : HasPolynomialGrowthSet S) :
    Tendsto (fun n : ℕ ↦ Real.log (cayleyGrowth S n : ℝ) / Real.log (n : ℝ)) atTop
      (nhds (polynomialGrowthDegree S).toReal) := by
  obtain ⟨D, _, htoReal, htend⟩ :=
    exists_nat_polynomialGrowthDegree_of_hasPolynomialGrowthSet hS hpoly
  rwa [htoReal]

/-- **Absence of Fractional Polynomial Growth Exponents**: no group `G` with finite symmetric
generating set `S` (`1 ∈ S`) satisfies two-sided bounds `c₁ * n ^ α ≤ cayleyGrowth S n ≤ c₂ * n ^ α`
(`c₁, c₂ > 0`) for a non-integer real exponent `α ∉ ℕ`. -/
theorem not_asymp_rpow_of_not_nat.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {α : ℝ} (hα : ∀ d : ℕ, α ≠ (d : ℝ)) :
    ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ α ≤ (cayleyGrowth S n : ℝ) ∧
          (cayleyGrowth S n : ℝ) ≤ c₂ * (n : ℝ) ^ α := by
  rintro ⟨c₁, c₂, hc₁, hc₂, hbounds⟩
  have hnonneg : 0 ≤ α := rpow_exponent_le_of_mul_rpow_le zero_lt_one fun n hn ↦ by
    rw [Real.rpow_zero, mul_one]
    exact (by exact_mod_cast one_le_cayleyGrowth hS.finite hS.one_mem n : (1 : ℝ) ≤ _).trans
      (hbounds n hn).2
  have hpoly : HasPolynomialGrowthSet S := ⟨c₂, hc₂, α, hnonneg, fun n hn ↦ (hbounds n hn).2⟩
  have hvn : IsVirtuallyNilpotent G :=
    (isVirtuallyNilpotent_iff_hasPolynomialGrowthSet hS).mpr hpoly
  obtain ⟨Γ, s, hfin, hs⟩ := (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mp hvn
  obtain ⟨b₁, b₂, hb₁, _, hbg⟩ := exists_cayleyGrowth_bounds_bassGuivarchStepSum hS Γ hs
  have hα_le : α ≤ (bassGuivarchStepSum Γ s : ℝ) :=
    rpow_exponent_le_of_mul_rpow_le hc₁ fun n hn ↦ by
      rw [Real.rpow_natCast]; exact (hbounds n hn).1.trans (hbg n hn).2
  have hD_le : (bassGuivarchStepSum Γ s : ℝ) ≤ α :=
    rpow_exponent_le_of_mul_rpow_le hb₁ fun n hn ↦ by
      rw [Real.rpow_natCast]; exact (hbg n hn).1.trans (hbounds n hn).2
  exact hα (bassGuivarchStepSum Γ s) (le_antisymm hα_le hD_le)

/-- **Integer Growth-Degree Gap**: for every `d : ℕ` and every finite symmetric generating set `S`
(`1 ∈ S`), `(d : ℝ≥0∞) < polynomialGrowthDegree S` implies `((d + 1 : ℕ) : ℝ≥0∞) ≤
polynomialGrowthDegree S`. -/
theorem add_one_le_polynomialGrowthDegree_of_lt.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {d : ℕ} (hlt : (d : ℝ≥0∞) < polynomialGrowthDegree S) :
    ((d + 1 : ℕ) : ℝ≥0∞) ≤ polynomialGrowthDegree S := by
  rcases eq_or_ne (polynomialGrowthDegree S) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · obtain ⟨D, hdeg, -, -⟩ := exists_nat_polynomialGrowthDegree_of_hasPolynomialGrowthSet hS
      (polynomialGrowthDegree_ne_top_iff.mp hne)
    rw [hdeg] at hlt ⊢
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))

/-- **Strict `(1, 2)` Growth-Degree Gap**: for every finite symmetric generating set `S` (`1 ∈ S`),
`1 < polynomialGrowthDegree S` implies `2 ≤ polynomialGrowthDegree S`. -/
theorem two_le_polynomialGrowthDegree_of_one_lt.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hlt : (1 : ℝ≥0∞) < polynomialGrowthDegree S) :
    (2 : ℝ≥0∞) ≤ polynomialGrowthDegree S := by
  simpa using add_one_le_polynomialGrowthDegree_of_lt hS (d := 1) (by simpa using hlt)

/-- **Sharp Low-Degree Classification (`d ≤ 3`)**: for `d ≤ 3` and any finite symmetric generating
set `S ⊆ G` (`1 ∈ S`), `polynomialGrowthDegree S = d` if and only if `G` contains a finite-index
subgroup isomorphic to `Fin d → Multiplicative ℤ`. (Sharp at `d = 4` via
`TauCeti.HeisenbergGroup ℤ`.) -/
theorem virtually_pi_int_iff_of_le_three.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {d : ℕ} (hd : d ≤ 3) :
    polynomialGrowthDegree S = (d : ℝ≥0∞) ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* (Fin d → Multiplicative ℤ)) := by
  have : Group.FG G := hS.fg
  constructor
  · intro hdeg
    have hpoly : HasPolynomialGrowthSet S :=
      polynomialGrowthDegree_ne_top_iff.mp (hdeg ▸ ENNReal.natCast_ne_top d)
    obtain ⟨Γ, s, hΓfin, hs⟩ := (isVirtuallyNilpotent_iff_exists_isNilpotentOfStep G).mp
      ((isVirtuallyNilpotent_iff_hasPolynomialGrowthSet hS).mpr hpoly)
    have hsum_d : bassGuivarchStepSum Γ s = d := Nat.cast_injective <|
      (polynomialGrowthDegree_eq_bassGuivarchStepSum hS Γ hs).symm.trans hdeg
    have : Group.FG Γ := inferInstance
    obtain ⟨H₀, hH₀fin, ⟨e₀⟩⟩ :=
      exists_finiteIndex_mulEquiv_pi_int_of_bassGuivarchStepSum_le_three hs (hsum_d ▸ hd)
    let H : Subgroup G := H₀.map Γ.subtype
    have hHfin : H.FiniteIndex := PaperLib.Subgroup.finiteIndex_map_subtype Γ H₀
    let eH : H ≃* (Fin d → Multiplicative ℤ) :=
      (Subgroup.equivMapOfInjective H₀ Γ.subtype Subtype.val_injective).symm.trans (hsum_d ▸ e₀)
    exact ⟨H, hHfin, ⟨eH⟩⟩
  · rintro ⟨H, hHfin, ⟨eH⟩⟩
    have hHstep : IsNilpotentOfStep H 1 :=
      (isNilpotentOfStep_congr eH).mpr
        (isNilpotentOfStep_one_of_commGroup (Fin d → Multiplicative ℤ))
    rw [polynomialGrowthDegree_eq_bassGuivarchStepSum hS H hHstep,
      bassGuivarchStepSum_congr eH 1, bassGuivarchStepSum_pi_multiplicative_int]

/-- **Low-Degree Classification (`d ≤ 2`)**: for `d ≤ 2` and any finite symmetric generating set
`S ⊆ G` (`1 ∈ S`), `polynomialGrowthDegree S = d` if and only if `G` contains a finite-index
subgroup isomorphic to `Fin d → Multiplicative ℤ`. -/
theorem virtually_pi_int_iff_of_le_two.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {d : ℕ} (hd : d ≤ 2) :
    polynomialGrowthDegree S = (d : ℝ≥0∞) ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* (Fin d → Multiplicative ℤ)) :=
  virtually_pi_int_iff_of_le_three hS (hd.trans (by decide))

/-- **Degree-`1` Classification**: `polynomialGrowthDegree S = 1` if and only if `G` is virtually
`Multiplicative ℤ`. -/
theorem degree_eq_one_iff_virtually_int.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    polynomialGrowthDegree S = 1 ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* Multiplicative ℤ) := by
  have heq : (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) := Nat.cast_one.symm
  rw [heq, virtually_pi_int_iff_of_le_two hS (by decide)]
  let e₁ : (Fin 1 → Multiplicative ℤ) ≃* Multiplicative ℤ :=
    MulEquiv.piUnique fun _ : Fin 1 ↦ Multiplicative ℤ
  exact ⟨fun ⟨H, hfin, ⟨e⟩⟩ ↦ ⟨H, hfin, ⟨e.trans e₁⟩⟩,
    fun ⟨H, hfin, ⟨e⟩⟩ ↦ ⟨H, hfin, ⟨e.trans e₁.symm⟩⟩⟩

/-- **Degree-`2` Classification (`Fin 2 → Multiplicative ℤ` Form)**: `polynomialGrowthDegree S = 2`
if and only if `G` contains a finite-index subgroup isomorphic to `Fin 2 → Multiplicative ℤ`. -/
theorem degree_eq_two_iff_virtually_z2.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    polynomialGrowthDegree S = 2 ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* (Fin 2 → Multiplicative ℤ)) := by
  simpa using virtually_pi_int_iff_of_le_two hS (d := 2) le_rfl

/-- **Degree-`2` Classification (`Multiplicative ℤ × Multiplicative ℤ` Product Form)**:
`polynomialGrowthDegree S = 2` if and only if `G` contains a finite-index subgroup isomorphic to
`Multiplicative ℤ × Multiplicative ℤ`. -/
theorem degree_eq_two_iff_virtually_prod.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    polynomialGrowthDegree S = 2 ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧
        Nonempty (H ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  rw [degree_eq_two_iff_virtually_z2 hS]
  let e₂ : (Fin 2 → Multiplicative ℤ) ≃* Multiplicative ℤ × Multiplicative ℤ :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ fun | 0 => p.1 | 1 => p.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun p ↦ Prod.ext rfl rfl
      map_mul' := fun _ _ ↦ Prod.ext rfl rfl }
  exact ⟨fun ⟨H, hfin, ⟨e⟩⟩ ↦ ⟨H, hfin, ⟨e.trans e₂⟩⟩,
    fun ⟨H, hfin, ⟨e⟩⟩ ↦ ⟨H, hfin, ⟨e.trans e₂.symm⟩⟩⟩

/-- **Degree-`3` Classification**: `polynomialGrowthDegree S = 3` if and only if `G` contains a
finite-index subgroup isomorphic to `Fin 3 → Multiplicative ℤ`. -/
theorem degree_eq_three_iff_virtually_z3.{u} {G : Type u} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    polynomialGrowthDegree S = 3 ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (H ≃* (Fin 3 → Multiplicative ℤ)) := by
  simpa using virtually_pi_int_iff_of_le_three hS (d := 3) le_rfl

end DegreeIntegralityAndLowDegree

end Group

end
