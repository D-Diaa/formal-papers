module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import TauCeti.NumberTheory.NumberField.Units.Balanced
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# Norm-Bounded Milnor Symbol Filtration and Dirichlet-Balanced Finite Generation

For an algebraic number field $F$ with ring of integers $\mathcal{O}_F$, we construct the
norm-bounded integer Milnor symbol filtration $\{\mathcal{F}_M(F)\}_{M \in \mathbb{N}}$ on
$K_2^{\mathrm{M}}(F)$ (`KTheory.NormFiltration.nfNormFiltration`), establish its boundary values at
$M = 0$ and $M = 1$, monotonicity, and global exhaustion
$\bigsqcup_{M \in \mathbb{N}} \mathcal{F}_M(F) = K_2^{\mathrm{M}}(F)$, and prove unconditionally
that every filtration step $\mathcal{F}_M(F)$ is a finitely generated abelian group
(`KTheory.NormFiltration.fg_nfNormFiltration`) via Dirichlet's fundamental system of units and
archimedean balanced representatives modulo units. We further establish finite generation of the
$S$-unit symbol subgroup $\Sigma_{2, S}(F)$ (`KTheory.NormFiltration.fg_sUnitSymbolSubgroup`) for
every finite set $S$ of height-one primes of $\mathcal{O}_F$, prove that finite unit subgroups
$U \le K^\times$ over any field $K$ generate $2$-torsion subgroups of $K_2^{\mathrm{M}}(K)$ of
cardinality at most $2$ that vanish whenever $\lvert U \rvert$ is odd or divisible by $4$, and
deduce the level-one cardinality dichotomy $\lvert \mathcal{F}_1(F) \rvert \in \{1, 2\}$ for
unit-rank-zero number fields with explicit sharpness witnesses $F = \mathbb{Q}$ and
$F = \mathbb{Q}(\zeta_4)$.

All declarations are proved from standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main declarations

- **Norm-bounded Milnor symbol filtration and basic properties**:
  `KTheory.NormFiltration.nfNormFiltration`, `KTheory.NormFiltration.nfNormFiltration_def`,
  `KTheory.NormFiltration.milnorSymbolTwo_mem_nfNormFiltration`,
  `KTheory.NormFiltration.one_le_natAbs_norm_int`,
  `KTheory.NormFiltration.isUnit_iff_natAbs_norm_int_eq_one`,
  `KTheory.NormFiltration.natAbs_norm_int_units`,
  `KTheory.NormFiltration.nfNormFiltration_zero`,
  `KTheory.NormFiltration.nfNormFiltration_mono`,
  `KTheory.NormFiltration.nfNormFiltration_one_eq_unitClosure`,
  `KTheory.NormFiltration.closure_milnorSymbolTwo_eq_top`,
  `KTheory.NormFiltration.iSup_nfNormFiltration`.
- **Dirichlet-balanced representatives and unconditional finite generation**:
  `KTheory.NormFiltration.balancedNormSet`, `KTheory.NormFiltration.balancedNormSet_def`,
  `KTheory.NormFiltration.finite_balancedNormSet`,
  `KTheory.NormFiltration.exists_unit_mul_mem_balancedNormSet`,
  `KTheory.NormFiltration.fg_nfNormFiltration`.
- **Unit-subgroup and $S$-unit Milnor symbol subgroups**:
  `KTheory.NormFiltration.unitSubgroupMilnorTwo`,
  `KTheory.NormFiltration.unitSubgroupMilnorTwo_def`,
  `KTheory.NormFiltration.milnorSymbolTwo_mem_unitSubgroupMilnorTwo`,
  `KTheory.NormFiltration.unitSubgroupMilnorTwo_mono`,
  `KTheory.NormFiltration.sUnitSymbolSubgroup`,
  `KTheory.NormFiltration.sUnitSymbolSubgroup_def`,
  `KTheory.NormFiltration.sUnitSymbolSubgroup_eq_unitSubgroupMilnorTwo`,
  `KTheory.NormFiltration.fg_unitSubgroupMilnorTwo`,
  `KTheory.NormFiltration.fg_sUnitSymbolSubgroup`,
  `KTheory.NormFiltration.sUnitSymbolSubgroup_mono`,
  `KTheory.NormFiltration.nfNormFiltration_one_eq_unitSubgroupMilnorTwo`,
  `KTheory.NormFiltration.sUnitSymbolSubgroup_empty_eq_nfNormFiltration_one`.
- **Cyclic unit subgroup $2$-torsion, parity vanishing, and rank-zero number fields**:
  `KTheory.NormFiltration.two_nsmul_eq_zero_of_mem_unitSubgroupMilnorTwo`,
  `KTheory.NormFiltration.finite_unitSubgroupMilnorTwo`,
  `KTheory.NormFiltration.natCard_unitSubgroupMilnorTwo_le_two`,
  `KTheory.NormFiltration.unitSubgroupMilnorTwo_eq_bot_of_odd_card`,
  `KTheory.NormFiltration.unitSubgroupMilnorTwo_eq_bot_of_four_dvd_card`,
  `KTheory.NormFiltration.unitSubgroupMilnorTwo_eq_bot_of_odd_or_four_dvd_card`,
  `KTheory.NormFiltration.finite_units_of_rank_eq_zero`,
  `KTheory.NormFiltration.finite_nfNormFiltration_one_of_rank_eq_zero`,
  `KTheory.NormFiltration.natCard_nfNormFiltration_one_le_two_of_rank_eq_zero`,
  `KTheory.NormFiltration.nfNormFiltration_one_eq_bot_of_four_dvd_torsionOrder`,
  `KTheory.NormFiltration.natCard_nfNormFiltration_one_eq_one_of_four_dvd_torsionOrder`,
  `KTheory.NormFiltration.rank_rat_eq_zero`,
  `KTheory.NormFiltration.nfNormFiltration_rat_one_ne_bot`,
  `KTheory.NormFiltration.natCard_nfNormFiltration_rat_one`,
  `KTheory.NormFiltration.rank_cyclotomicFour_eq_zero`,
  `KTheory.NormFiltration.four_dvd_torsionOrder_cyclotomicFour`,
  `KTheory.NormFiltration.nfNormFiltration_cyclotomicFour_one_eq_bot`,
  `KTheory.NormFiltration.natCard_nfNormFiltration_cyclotomicFour_one`.
-/

public section

open scoped NumberField

namespace PaperLib.NumberTheory.Iwasawa.TameKernelFinite.NormFiltration

/-! ### Bilinear Identities for Degree-$2$ Milnor Symbols -/

section MilnorSymbolTwoHelpers

variable {K : Type*} [Field K]

private lemma milnorSymbolTwo_one_left (b : Kˣ) :
    TauCeti.milnorSymbolTwo K 1 b = 0 := by
  refine add_left_cancel (a := TauCeti.milnorSymbolTwo K 1 b) ?_
  rw [← TauCeti.milnorSymbolTwo_mul_left, one_mul, add_zero]

private lemma milnorSymbolTwo_one_right (a : Kˣ) :
    TauCeti.milnorSymbolTwo K a 1 = 0 := by
  refine add_left_cancel (a := TauCeti.milnorSymbolTwo K a 1) ?_
  rw [← TauCeti.milnorSymbolTwo_mul_right, one_mul, add_zero]

private lemma milnorSymbolTwo_inv_left (a b : Kˣ) :
    TauCeti.milnorSymbolTwo K a⁻¹ b = -TauCeti.milnorSymbolTwo K a b := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← TauCeti.milnorSymbolTwo_mul_left, inv_mul_cancel, milnorSymbolTwo_one_left]

private lemma milnorSymbolTwo_inv_right (a b : Kˣ) :
    TauCeti.milnorSymbolTwo K a b⁻¹ = -TauCeti.milnorSymbolTwo K a b := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← TauCeti.milnorSymbolTwo_mul_right, inv_mul_cancel, milnorSymbolTwo_one_right]

private lemma milnorSymbolTwo_pow_left (a b : Kˣ) (n : ℕ) :
    TauCeti.milnorSymbolTwo K (a ^ n) b = n • TauCeti.milnorSymbolTwo K a b := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul, milnorSymbolTwo_one_left]
  | succ n ih =>
    rw [pow_succ, TauCeti.milnorSymbolTwo_mul_left, ih, succ_nsmul]

private lemma milnorSymbolTwo_pow_right (a b : Kˣ) (n : ℕ) :
    TauCeti.milnorSymbolTwo K a (b ^ n) = n • TauCeti.milnorSymbolTwo K a b := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul, milnorSymbolTwo_one_right]
  | succ n ih =>
    rw [pow_succ, TauCeti.milnorSymbolTwo_mul_right, ih, succ_nsmul]

private lemma milnorSymbolTwo_zpow_left (a b : Kˣ) (m : ℤ) :
    TauCeti.milnorSymbolTwo K (a ^ m) b = m • TauCeti.milnorSymbolTwo K a b := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, milnorSymbolTwo_pow_left]
  | negSucc n =>
    rw [zpow_negSucc, milnorSymbolTwo_inv_left, milnorSymbolTwo_pow_left, negSucc_zsmul]

private lemma milnorSymbolTwo_zpow_right (a b : Kˣ) (m : ℤ) :
    TauCeti.milnorSymbolTwo K a (b ^ m) = m • TauCeti.milnorSymbolTwo K a b := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, milnorSymbolTwo_pow_right]
  | negSucc n =>
    rw [zpow_negSucc, milnorSymbolTwo_inv_right, milnorSymbolTwo_pow_right, negSucc_zsmul]

private lemma two_nsmul_milnorSymbolTwo_self (a : Kˣ) :
    2 • TauCeti.milnorSymbolTwo K a a = 0 := by
  rw [two_nsmul]
  exact TauCeti.milnorSymbolTwo_add_swap K a a

end MilnorSymbolTwoHelpers

/-! ### Norm-Bounded Milnor Symbol Filtration on $K_2^{\mathrm{M}}(F)$ -/

section NormFiltrationBasic

private noncomputable def intElemUnit {F : Type*} [Field F] [NumberField F]
    {x : 𝓞 F} (hx : x ≠ 0) : Fˣ :=
  Units.mk0 (algebraMap (𝓞 F) F x)
    ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hx)

/-- The **norm-bounded Milnor symbol filtration** $\mathcal{F}_M(F) \le K_2^{\mathrm{M}}(F)$ of a
number field $F$ at level $M \in \mathbb{N}$, generated as an additive subgroup by all pure symbols
$\{x, y\}$ of nonzero algebraic integers $x, y \in \mathcal{O}_F$ with
$\lvert \mathrm{N}_{F/\mathbb{Q}}(x) \rvert \le M$ and
$\lvert \mathrm{N}_{F/\mathbb{Q}}(y) \rvert \le M$. -/
@[expose]
noncomputable def nfNormFiltration (F : Type*) [Field F] [NumberField F] (M : ℕ) :
    AddSubgroup (TauCeti.MilnorKGroup F 2) :=
  AddSubgroup.closure {z | ∃ (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0),
    (Algebra.norm ℤ x).natAbs ≤ M ∧ (Algebra.norm ℤ y).natAbs ≤ M ∧
      TauCeti.milnorSymbolTwo F
        (Units.mk0 (algebraMap (𝓞 F) F x)
          ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hx))
        (Units.mk0 (algebraMap (𝓞 F) F y)
          ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hy)) = z}

/-- Explicit additive-closure characterization of `nfNormFiltration`. -/
theorem nfNormFiltration_def (F : Type*) [Field F] [NumberField F] (M : ℕ) :
    nfNormFiltration F M =
      AddSubgroup.closure {z | ∃ (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0),
        (Algebra.norm ℤ x).natAbs ≤ M ∧ (Algebra.norm ℤ y).natAbs ≤ M ∧
          TauCeti.milnorSymbolTwo F
            (Units.mk0 (algebraMap (𝓞 F) F x)
              ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hx))
            (Units.mk0 (algebraMap (𝓞 F) F y)
              ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hy)) =
                z} :=
  rfl

/-- Every pure symbol $\{x, y\}$ of nonzero algebraic integers $x, y \in \mathcal{O}_F$ with
$\lvert \mathrm{N}_{F/\mathbb{Q}}(x) \rvert \le M$ and
$\lvert \mathrm{N}_{F/\mathbb{Q}}(y) \rvert \le M$ lies in `nfNormFiltration F M`. -/
theorem milnorSymbolTwo_mem_nfNormFiltration {F : Type*} [Field F] [NumberField F] {M : ℕ}
    {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hNx : (Algebra.norm ℤ x).natAbs ≤ M) (hNy : (Algebra.norm ℤ y).natAbs ≤ M)
    (hxF : algebraMap (𝓞 F) F x ≠ 0) (hyF : algebraMap (𝓞 F) F y ≠ 0) :
    TauCeti.milnorSymbolTwo F (Units.mk0 (algebraMap (𝓞 F) F x) hxF)
      (Units.mk0 (algebraMap (𝓞 F) F y) hyF) ∈ nfNormFiltration F M :=
  AddSubgroup.subset_closure ⟨x, y, hx, hy, hNx, hNy, rfl⟩

/-- Every nonzero algebraic integer $x \in \mathcal{O}_F$ has rational integer norm of absolute
value at least $1$. -/
theorem one_le_natAbs_norm_int {F : Type*} [Field F] [NumberField F] {x : 𝓞 F} (hx : x ≠ 0) :
    1 ≤ (Algebra.norm ℤ x).natAbs :=
  Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hx)

/-- An algebraic integer $x \in \mathcal{O}_F$ is a unit in $\mathcal{O}_F$ if and only if
$\lvert \mathrm{N}_{F/\mathbb{Q}}(x) \rvert = 1$. -/
theorem isUnit_iff_natAbs_norm_int_eq_one {F : Type*} [Field F] [NumberField F] {x : 𝓞 F} :
    IsUnit x ↔ (Algebra.norm ℤ x).natAbs = 1 := by
  rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm, ← Algebra.coe_norm_int]
  have hcast : |(Algebra.norm ℤ x : ℚ)| = ((Algebra.norm ℤ x).natAbs : ℚ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hcast, Nat.cast_eq_one]

/-- Every unit $u \in \mathcal{O}_F^\times$ satisfies
$\lvert \mathrm{N}_{F/\mathbb{Q}}(u) \rvert = 1$. -/
@[simp]
theorem natAbs_norm_int_units {F : Type*} [Field F] [NumberField F] (u : (𝓞 F)ˣ) :
    (Algebra.norm ℤ (u : 𝓞 F)).natAbs = 1 :=
  isUnit_iff_natAbs_norm_int_eq_one.mp u.isUnit

/-- At level $M = 0$, the norm-bounded symbol filtration is trivial:
`nfNormFiltration F 0 = ⊥`. -/
@[simp]
theorem nfNormFiltration_zero (F : Type*) [Field F] [NumberField F] :
    nfNormFiltration F 0 = ⊥ := by
  rw [nfNormFiltration_def, AddSubgroup.closure_eq_bot_iff]
  rintro z ⟨x, _, hx, _, hNx, _, _⟩
  have hpos : 1 ≤ (Algebra.norm ℤ x).natAbs := one_le_natAbs_norm_int hx
  omega

/-- Monotonicity of the norm-bounded symbol filtration: $M_1 \le M_2$ implies
`nfNormFiltration F M₁ ≤ nfNormFiltration F M₂`. -/
theorem nfNormFiltration_mono (F : Type*) [Field F] [NumberField F] :
    Monotone (nfNormFiltration F) := by
  intro M₁ M₂ hM
  refine AddSubgroup.closure_mono ?_
  rintro z ⟨x, y, hx, hy, hNx, hNy, rfl⟩
  exact ⟨x, y, hx, hy, hNx.trans hM, hNy.trans hM, rfl⟩

/-- At level $M = 1$, `nfNormFiltration F 1` coincides with the additive subgroup generated by pure
symbols $\{u, w\}$ of global integral units $u, w \in \mathcal{O}_F^\times$. -/
theorem nfNormFiltration_one_eq_unitClosure (F : Type*) [Field F] [NumberField F] :
    nfNormFiltration F 1 =
      AddSubgroup.closure {z | ∃ u w : (𝓞 F)ˣ,
        TauCeti.milnorSymbolTwo F (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
          (Units.map (algebraMap (𝓞 F) F).toMonoidHom w) = z} := by
  rw [nfNormFiltration_def]
  congr 1
  ext z
  constructor
  · rintro ⟨x, y, hx, hy, hNx, hNy, rfl⟩
    have hux : IsUnit x :=
      isUnit_iff_natAbs_norm_int_eq_one.mpr (le_antisymm hNx (one_le_natAbs_norm_int hx))
    have huy : IsUnit y :=
      isUnit_iff_natAbs_norm_int_eq_one.mpr (le_antisymm hNy (one_le_natAbs_norm_int hy))
    refine ⟨hux.unit, huy.unit, ?_⟩
    congr 1
    · ext
      exact congrArg (algebraMap (𝓞 F) F) hux.unit_spec
    · ext
      exact congrArg (algebraMap (𝓞 F) F) huy.unit_spec
  · rintro ⟨u, w, rfl⟩
    refine ⟨(u : 𝓞 F), (w : 𝓞 F), u.ne_zero, w.ne_zero,
      (natAbs_norm_int_units u).le, (natAbs_norm_int_units w).le, ?_⟩
    congr 1
    · ext
      rfl
    · ext
      rfl

/-- Over any field $K$, the pure symbols $\{a, b\}$ ($a, b \in K^\times$) generate
$K_2^{\mathrm{M}}(K)$ as an additive group. -/
theorem closure_milnorSymbolTwo_eq_top (K : Type*) [Field K] :
    AddSubgroup.closure {z | ∃ a b : Kˣ, TauCeti.milnorSymbolTwo K a b = z} = ⊤ := by
  let S : Set (TauCeti.MilnorKGroup K 2) :=
    {z | ∃ a b : Kˣ, TauCeti.milnorSymbolTwo K a b = z}
  let H : AddSubgroup (TauCeti.MilnorKGroup K 2) := AddSubgroup.closure S
  let Q := TauCeti.MilnorKGroup K 2 ⧸ H
  let q : TauCeti.MilnorKGroup K 2 →+ Additive (Multiplicative Q) :=
    AddMonoidHom.mk'
      (fun x ↦ Additive.ofMul (Multiplicative.ofAdd (QuotientAddGroup.mk' H x)))
      (fun x y ↦ by simp [ofAdd_add, ofMul_mul])
  have hq : q = 0 := by
    apply (TauCeti.milnorKTwoHomEquiv K (Multiplicative Q)).injective
    refine Subtype.ext (funext fun a ↦ funext fun b ↦ ?_)
    rw [TauCeti.milnorKTwoHomEquiv_apply, TauCeti.milnorKTwoHomEquiv_apply]
    have hmem : TauCeti.milnorSymbolTwo K a b ∈ H := AddSubgroup.subset_closure ⟨a, b, rfl⟩
    have hzero : QuotientAddGroup.mk' H (TauCeti.milnorSymbolTwo K a b) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hmem
    change Multiplicative.ofAdd (QuotientAddGroup.mk' H (TauCeti.milnorSymbolTwo K a b)) = 1
    rw [hzero, ofAdd_zero]
  rw [AddSubgroup.eq_top_iff']
  intro x
  have h1 : Additive.toMul (q x) = 1 := by
    rw [hq, AddMonoidHom.zero_apply, toMul_zero]
  have hqx : QuotientAddGroup.mk' H x = 0 :=
    Multiplicative.ofAdd.injective h1
  exact (QuotientAddGroup.eq_zero_iff x).mp hqx

/-- **Global Exhaustion of the Norm Filtration**: over any number field $F$, the ascending union
$\bigsqcup_{M \in \mathbb{N}} \mathcal{F}_M(F)$ equals the full group $K_2^{\mathrm{M}}(F)$. -/
theorem iSup_nfNormFiltration (F : Type*) [Field F] [NumberField F] :
    (⨆ M : ℕ, nfNormFiltration F M) = ⊤ := by
  rw [eq_top_iff, ← closure_milnorSymbolTwo_eq_top F, AddSubgroup.closure_le]
  rintro z ⟨a, b, rfl⟩
  obtain ⟨x₁, x₂, hx₂_nzd, ha⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
  obtain ⟨y₁, y₂, hy₂_nzd, hb⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (b : F)
  have hx₂ : x₂ ≠ 0 := nonZeroDivisors.ne_zero hx₂_nzd
  have hy₂ : y₂ ≠ 0 := nonZeroDivisors.ne_zero hy₂_nzd
  have hx₂F : algebraMap (𝓞 F) F x₂ ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hx₂
  have hy₂F : algebraMap (𝓞 F) F y₂ ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hy₂
  have hx₁ : x₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_div] at ha
    exact a.ne_zero ha.symm
  have hy₁ : y₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_div] at hb
    exact b.ne_zero hb.symm
  have ha_unit : a = intElemUnit hx₁ * (intElemUnit hx₂)⁻¹ := by
    ext
    simpa [intElemUnit, div_eq_mul_inv] using ha.symm
  have hb_unit : b = intElemUnit hy₁ * (intElemUnit hy₂)⁻¹ := by
    ext
    simpa [intElemUnit, div_eq_mul_inv] using hb.symm
  let M : ℕ :=
    max (max (Algebra.norm ℤ x₁).natAbs (Algebra.norm ℤ x₂).natAbs)
      (max (Algebra.norm ℤ y₁).natAbs (Algebra.norm ℤ y₂).natAbs)
  have h11 : TauCeti.milnorSymbolTwo F (intElemUnit hx₁) (intElemUnit hy₁) ∈
      nfNormFiltration F M :=
    milnorSymbolTwo_mem_nfNormFiltration hx₁ hy₁
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) _ _
  have h12 : TauCeti.milnorSymbolTwo F (intElemUnit hx₁) (intElemUnit hy₂) ∈
      nfNormFiltration F M :=
    milnorSymbolTwo_mem_nfNormFiltration hx₁ hy₂
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) _ _
  have h21 : TauCeti.milnorSymbolTwo F (intElemUnit hx₂) (intElemUnit hy₁) ∈
      nfNormFiltration F M :=
    milnorSymbolTwo_mem_nfNormFiltration hx₂ hy₁
      ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) hx₂F _
  have h22 : TauCeti.milnorSymbolTwo F (intElemUnit hx₂) (intElemUnit hy₂) ∈
      nfNormFiltration F M :=
    milnorSymbolTwo_mem_nfNormFiltration hx₂ hy₂
      ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hx₂F hy₂F
  have hexpand : TauCeti.milnorSymbolTwo F a b =
      (TauCeti.milnorSymbolTwo F (intElemUnit hx₁) (intElemUnit hy₁) +
        -TauCeti.milnorSymbolTwo F (intElemUnit hx₁) (intElemUnit hy₂)) +
      (-TauCeti.milnorSymbolTwo F (intElemUnit hx₂) (intElemUnit hy₁) +
        TauCeti.milnorSymbolTwo F (intElemUnit hx₂) (intElemUnit hy₂)) := by
    rw [ha_unit, hb_unit, TauCeti.milnorSymbolTwo_mul_left,
      TauCeti.milnorSymbolTwo_mul_right, TauCeti.milnorSymbolTwo_mul_right,
      milnorSymbolTwo_inv_left, milnorSymbolTwo_inv_left,
      milnorSymbolTwo_inv_right, milnorSymbolTwo_inv_right]
    abel
  have hmemM : TauCeti.milnorSymbolTwo F a b ∈ nfNormFiltration F M := by
    rw [hexpand]
    exact AddSubgroup.add_mem _
      (AddSubgroup.add_mem _ h11 (AddSubgroup.neg_mem _ h12))
      (AddSubgroup.add_mem _ (AddSubgroup.neg_mem _ h21) h22)
  exact AddSubgroup.mem_iSup_of_mem M hmemM

end NormFiltrationBasic

/-! ### Dirichlet-Balanced Representatives and Finite Generation of $\mathcal{F}_M(F)$ -/

section DirichletBalancedFG

/-- Set $\mathcal{B}_M(F) \subseteq \mathcal{O}_F$ of **Dirichlet-balanced nonzero algebraic
integers** of norm at most $M$, defined using Dirichlet's fundamental system
`NumberField.Units.fundSystem F`. -/
@[expose]
noncomputable def balancedNormSet (F : Type*) [Field F] [NumberField F] (M : ℕ) : Set (𝓞 F) :=
  {y : 𝓞 F | y ≠ 0 ∧ (Algebra.norm ℤ y).natAbs ≤ M ∧
    ∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F y)‖ ≤
      Real.exp ((NumberField.Units.rank F : ℝ) *
        ∑ j, ∑ w : NumberField.InfinitePlace F,
          (w.mult : ℝ) * |Real.log (w (NumberField.Units.fundSystem F j : F))|) *
        (M : ℝ) ^ (1 / (Module.finrank ℚ F : ℝ))}

/-- Definitional unfolding of `balancedNormSet`. -/
theorem balancedNormSet_def (F : Type*) [Field F] [NumberField F] (M : ℕ) :
    balancedNormSet F M =
      {y : 𝓞 F | y ≠ 0 ∧ (Algebra.norm ℤ y).natAbs ≤ M ∧
        ∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F y)‖ ≤
          Real.exp ((NumberField.Units.rank F : ℝ) *
            ∑ j, ∑ w : NumberField.InfinitePlace F,
              (w.mult : ℝ) * |Real.log (w (NumberField.Units.fundSystem F j : F))|) *
            (M : ℝ) ^ (1 / (Module.finrank ℚ F : ℝ))} :=
  rfl

/-- For every number field $F$ and bound $M \in \mathbb{N}$, the Dirichlet-balanced set
`balancedNormSet F M` is finite. -/
theorem finite_balancedNormSet (F : Type*) [Field F] [NumberField F] (M : ℕ) :
    (balancedNormSet F M).Finite := by
  set R : ℝ :=
    Real.exp ((NumberField.Units.rank F : ℝ) *
      ∑ j, ∑ w : NumberField.InfinitePlace F,
        (w.mult : ℝ) * |Real.log (w (NumberField.Units.fundSystem F j : F))|) *
      (M : ℝ) ^ (1 / (Module.finrank ℚ F : ℝ))
  refine ((NumberField.Embeddings.finite_of_norm_le F ℂ R).preimage
    NumberField.RingOfIntegers.coe_injective.injOn).subset ?_
  intro y hy
  exact ⟨y.isIntegral_coe, hy.2.2⟩

/-- Every nonzero algebraic integer $x \in \mathcal{O}_F$ with
$\lvert \mathrm{N}_{F/\mathbb{Q}}(x) \rvert \le M$ factors as $x = \eta y$ for some unit
$\eta \in \mathcal{O}_F^\times$ and balanced representative $y \in \mathcal{B}_M(F)$. -/
theorem exists_unit_mul_mem_balancedNormSet {F : Type*} [Field F] [NumberField F] {M : ℕ}
    {x : 𝓞 F} (hx : x ≠ 0) (hNx : (Algebra.norm ℤ x).natAbs ≤ M) :
    ∃ (η : (𝓞 F)ˣ) (y : 𝓞 F), y ∈ balancedNormSet F M ∧ x = (η : 𝓞 F) * y := by
  classical
  have hxF : (x : F) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hx
  obtain ⟨n, hn⟩ := TauCeti.NumberField.Units.exists_forall_norm_embedding_prod_zpow_mul_mem_Icc
    (NumberField.Units.isMaxRank_fundSystem F) hxF
  set ε : (𝓞 F)ˣ := ∏ j, NumberField.Units.fundSystem F j ^ n j
  have hlog_le : ∀ j : Fin (NumberField.Units.rank F),
      ‖NumberField.Units.logEmbedding F
        (Additive.ofMul (NumberField.Units.fundSystem F j))‖ ≤
      ∑ w : NumberField.InfinitePlace F,
        (w.mult : ℝ) * |Real.log (w (NumberField.Units.fundSystem F j : F))| := by
    intro j
    refine pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) |>.mpr ?_
    intro w'
    rw [Real.norm_eq_abs, NumberField.Units.dirichletUnitTheorem.logEmbedding_component,
      abs_mul, Nat.abs_cast]
    exact Finset.single_le_sum
      (f := fun w : NumberField.InfinitePlace F ↦
        (w.mult : ℝ) * |Real.log (w (NumberField.Units.fundSystem F j : F))|)
      (fun w _ ↦ mul_nonneg (Nat.cast_nonneg w.mult) (abs_nonneg _))
      (Finset.mem_univ w'.1)
  have hsum_le :
      ∑ j, ‖NumberField.Units.logEmbedding F
        (Additive.ofMul (NumberField.Units.fundSystem F j))‖ ≤
      ∑ j, ∑ w : NumberField.InfinitePlace F,
        (w.mult : ℝ) * |Real.log (w (NumberField.Units.fundSystem F j : F))| :=
    Finset.sum_le_sum fun j _ ↦ hlog_le j
  refine ⟨ε⁻¹, (ε : 𝓞 F) * x, ?_, ?_⟩
  · refine ⟨mul_ne_zero ε.ne_zero hx, ?_, ?_⟩
    · rw [map_mul, Int.natAbs_mul, natAbs_norm_int_units ε, one_mul]
      exact hNx
    · intro φ
      have hN_le : |(Algebra.norm ℚ (x : F) : ℝ)| ≤ (M : ℝ) := by
        rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
        exact Nat.cast_le.mpr hNx
      have hφ_eq : φ (algebraMap (𝓞 F) F ((ε : 𝓞 F) * x)) = φ ((ε : F) * (x : F)) := by
        rw [map_mul]
      rw [hφ_eq]
      exact (hn φ).2.trans (by gcongr)
  · rw [← mul_assoc, Units.inv_mul, one_mul]

private lemma mem_closure_unit_left {F : Type*} [Field F]
    {U₀ : Set (𝓞 F)ˣ} (hU₀ : Submonoid.closure U₀ = ⊤)
    {H : AddSubgroup (TauCeti.MilnorKGroup F 2)} {b : Fˣ}
    (hgen : ∀ g ∈ U₀,
      TauCeti.milnorSymbolTwo F (Units.map (algebraMap (𝓞 F) F).toMonoidHom g) b ∈ H)
    (η : (𝓞 F)ˣ) :
    TauCeti.milnorSymbolTwo F (Units.map (algebraMap (𝓞 F) F).toMonoidHom η) b ∈ H := by
  have hmem : η ∈ Submonoid.closure U₀ := by
    rw [hU₀]
    exact Submonoid.mem_top η
  refine Submonoid.closure_induction (hx := hmem)
    (fun g hg ↦ hgen g hg) ?_ ?_
  · rw [map_one, milnorSymbolTwo_one_left]
    exact H.zero_mem
  · intro u₁ u₂ _ _ ih₁ ih₂
    rw [map_mul, TauCeti.milnorSymbolTwo_mul_left]
    exact H.add_mem ih₁ ih₂

private lemma mem_closure_unit_right {F : Type*} [Field F]
    {U₀ : Set (𝓞 F)ˣ} (hU₀ : Submonoid.closure U₀ = ⊤)
    {H : AddSubgroup (TauCeti.MilnorKGroup F 2)} {a : Fˣ}
    (hgen : ∀ g ∈ U₀,
      TauCeti.milnorSymbolTwo F a (Units.map (algebraMap (𝓞 F) F).toMonoidHom g) ∈ H)
    (η : (𝓞 F)ˣ) :
    TauCeti.milnorSymbolTwo F a (Units.map (algebraMap (𝓞 F) F).toMonoidHom η) ∈ H := by
  have hmem : η ∈ Submonoid.closure U₀ := by
    rw [hU₀]
    exact Submonoid.mem_top η
  refine Submonoid.closure_induction (hx := hmem)
    (fun g hg ↦ hgen g hg) ?_ ?_
  · rw [map_one, milnorSymbolTwo_one_right]
    exact H.zero_mem
  · intro u₁ u₂ _ _ ih₁ ih₂
    rw [map_mul, TauCeti.milnorSymbolTwo_mul_right]
    exact H.add_mem ih₁ ih₂

/-- **Unconditional Finite Generation of Every Norm-Filtration Step**: for every number field $F$
and every bound $M \in \mathbb{N}$, the norm-bounded Milnor symbol subgroup
`nfNormFiltration F M` is finitely generated as an additive group. -/
theorem fg_nfNormFiltration (F : Type*) [Field F] [NumberField F] (M : ℕ) :
    AddGroup.FG (nfNormFiltration F M) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · refine AddSubgroup.isAddFG_iff_finite.mpr ⟨∅, Set.finite_empty, ?_⟩
    rw [AddSubgroup.closure_empty, nfNormFiltration_zero]
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    obtain ⟨U₀, hU_fin, hU₀_fin⟩ := (Submonoid.fg_iff (⊤ : Submonoid (𝓞 F)ˣ)).mp inferInstance
    let C : Set {c : 𝓞 F // c ≠ 0 ∧ (Algebra.norm ℤ c).natAbs ≤ M} :=
      (Set.range fun g : U₀ ↦
        (⟨(g.1 : 𝓞 F), g.1.ne_zero, (natAbs_norm_int_units g.1).trans_le hM1⟩ :
          {c : 𝓞 F // c ≠ 0 ∧ (Algebra.norm ℤ c).natAbs ≤ M})) ∪
      {c | c.1 ∈ balancedNormSet F M}
    have hC_fin : C.Finite := by
      have : Finite U₀ := hU₀_fin
      refine Set.Finite.union (Set.finite_range _) ?_
      exact ((finite_balancedNormSet F M).preimage Subtype.val_injective.injOn)
    let pairSym :
        {c : 𝓞 F // c ≠ 0 ∧ (Algebra.norm ℤ c).natAbs ≤ M} ×
          {c : 𝓞 F // c ≠ 0 ∧ (Algebra.norm ℤ c).natAbs ≤ M} →
          TauCeti.MilnorKGroup F 2 :=
      fun p ↦ TauCeti.milnorSymbolTwo F (intElemUnit p.1.2.1) (intElemUnit p.2.2.1)
    let G_M : Set (TauCeti.MilnorKGroup F 2) := pairSym '' (C ×ˢ C)
    have hGM_fin : G_M.Finite := (hC_fin.prod hC_fin).image pairSym
    refine AddSubgroup.isAddFG_iff_finite.mpr ⟨G_M, hGM_fin, ?_⟩
    refine le_antisymm ?_ ?_
    · rw [AddSubgroup.closure_le]
      rintro z ⟨⟨c₁, c₂⟩, -, rfl⟩
      exact milnorSymbolTwo_mem_nfNormFiltration c₁.2.1 c₂.2.1 c₁.2.2 c₂.2.2 _ _
    · rw [nfNormFiltration_def, AddSubgroup.closure_le]
      rintro z ⟨x, y, hx, hy, hNx, hNy, rfl⟩
      obtain ⟨η₁, x', hx'B, rfl⟩ := exists_unit_mul_mem_balancedNormSet hx hNx
      obtain ⟨η₂, y', hy'B, rfl⟩ := exists_unit_mul_mem_balancedNormSet hy hNy
      let cx : {c : 𝓞 F // c ≠ 0 ∧ (Algebra.norm ℤ c).natAbs ≤ M} :=
        ⟨x', hx'B.1, hx'B.2.1⟩
      let cy : {c : 𝓞 F // c ≠ 0 ∧ (Algebra.norm ℤ c).natAbs ≤ M} :=
        ⟨y', hy'B.1, hy'B.2.1⟩
      have hcx : cx ∈ C := Or.inr hx'B
      have hcy : cy ∈ C := Or.inr hy'B
      let ug : (𝓞 F)ˣ → Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom
      have hug_mem : ∀ (g : (𝓞 F)ˣ), g ∈ U₀ →
          (⟨(g : 𝓞 F), g.ne_zero, (natAbs_norm_int_units g).trans_le hM1⟩ :
            {c : 𝓞 F // c ≠ 0 ∧ (Algebra.norm ℤ c).natAbs ≤ M}) ∈ C :=
        fun g hg ↦ Or.inl ⟨⟨g, hg⟩, rfl⟩
      have hpair_mem : ∀ c₁ ∈ C, ∀ c₂ ∈ C,
          TauCeti.milnorSymbolTwo F (intElemUnit c₁.2.1) (intElemUnit c₂.2.1) ∈
            AddSubgroup.closure G_M :=
        fun c₁ hc₁ c₂ hc₂ ↦ AddSubgroup.subset_closure ⟨(c₁, c₂), ⟨hc₁, hc₂⟩, rfl⟩
      have hug_eq : ∀ g : (𝓞 F)ˣ,
          Units.map (algebraMap (𝓞 F) F).toMonoidHom g = intElemUnit g.ne_zero := by
        intro g
        ext
        rfl
      have h_xy' : TauCeti.milnorSymbolTwo F (intElemUnit cx.2.1) (intElemUnit cy.2.1) ∈
          AddSubgroup.closure G_M :=
        hpair_mem cx hcx cy hcy
      have h_u1_y' : TauCeti.milnorSymbolTwo F (ug η₁) (intElemUnit cy.2.1) ∈
          AddSubgroup.closure G_M := by
        refine mem_closure_unit_left hU_fin (fun g hg ↦ ?_) η₁
        rw [hug_eq g]
        exact hpair_mem _ (hug_mem g hg) cy hcy
      have h_x'_u2 : TauCeti.milnorSymbolTwo F (intElemUnit cx.2.1) (ug η₂) ∈
          AddSubgroup.closure G_M := by
        refine mem_closure_unit_right hU_fin (fun g hg ↦ ?_) η₂
        rw [hug_eq g]
        exact hpair_mem cx hcx _ (hug_mem g hg)
      have h_u1_u2 : TauCeti.milnorSymbolTwo F (ug η₁) (ug η₂) ∈
          AddSubgroup.closure G_M := by
        refine mem_closure_unit_left hU_fin (fun g₁ hg₁ ↦ ?_) η₁
        refine mem_closure_unit_right hU_fin (fun g₂ hg₂ ↦ ?_) η₂
        rw [hug_eq g₁, hug_eq g₂]
        exact hpair_mem _ (hug_mem g₁ hg₁) _ (hug_mem g₂ hg₂)
      have hux_split :
          Units.mk0 (algebraMap (𝓞 F) F ((η₁ : 𝓞 F) * x'))
            ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hx) =
            ug η₁ * intElemUnit cx.2.1 := by
        ext
        exact map_mul (algebraMap (𝓞 F) F) (η₁ : 𝓞 F) x'
      have huy_split :
          Units.mk0 (algebraMap (𝓞 F) F ((η₂ : 𝓞 F) * y'))
            ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hy) =
            ug η₂ * intElemUnit cy.2.1 := by
        ext
        exact map_mul (algebraMap (𝓞 F) F) (η₂ : 𝓞 F) y'
      rw [hux_split, huy_split, TauCeti.milnorSymbolTwo_mul_left,
        TauCeti.milnorSymbolTwo_mul_right, TauCeti.milnorSymbolTwo_mul_right]
      exact AddSubgroup.add_mem _
        (AddSubgroup.add_mem _ h_u1_u2 h_u1_y')
        (AddSubgroup.add_mem _ h_x'_u2 h_xy')

end DirichletBalancedFG

/-! ### Unit-Subgroup and $S$-Unit Milnor Symbol Subgroups -/

section SUnitSymbols

/-- Additive subgroup $\Sigma_2(K, U) \le K_2^{\mathrm{M}}(K)$ generated by pure symbols $\{u, w\}$
for elements $u, w$ of a multiplicative subgroup $U \le K^\times$. -/
@[expose]
noncomputable def unitSubgroupMilnorTwo (K : Type*) [Field K] (U : Subgroup Kˣ) :
    AddSubgroup (TauCeti.MilnorKGroup K 2) :=
  AddSubgroup.closure {z | ∃ u w : U, TauCeti.milnorSymbolTwo K u.1 w.1 = z}

/-- Explicit additive-closure characterization of
`unitSubgroupMilnorTwo`. -/
theorem unitSubgroupMilnorTwo_def (K : Type*) [Field K] (U : Subgroup Kˣ) :
    unitSubgroupMilnorTwo K U =
      AddSubgroup.closure {z | ∃ u w : U, TauCeti.milnorSymbolTwo K u.1 w.1 = z} :=
  rfl

/-- Every pure symbol $\{u, w\}$ with $u, w \in U$ belongs to `unitSubgroupMilnorTwo K U`. -/
theorem milnorSymbolTwo_mem_unitSubgroupMilnorTwo {K : Type*} [Field K] {U : Subgroup Kˣ}
    {u w : Kˣ} (hu : u ∈ U) (hw : w ∈ U) :
    TauCeti.milnorSymbolTwo K u w ∈ unitSubgroupMilnorTwo K U :=
  AddSubgroup.subset_closure ⟨⟨u, hu⟩, ⟨w, hw⟩, rfl⟩

/-- Monotonicity of `unitSubgroupMilnorTwo K` with respect to subgroup inclusion in $K^\times$. -/
theorem unitSubgroupMilnorTwo_mono {K : Type*} [Field K] {U₁ U₂ : Subgroup Kˣ} (h : U₁ ≤ U₂) :
    unitSubgroupMilnorTwo K U₁ ≤ unitSubgroupMilnorTwo K U₂ := by
  refine AddSubgroup.closure_mono ?_
  rintro z ⟨u, w, rfl⟩
  exact ⟨⟨u.1, h u.2⟩, ⟨w.1, h w.2⟩, rfl⟩

/-- The **$S$-unit Milnor symbol subgroup** $\Sigma_{2, S}(F) \le K_2^{\mathrm{M}}(F)$ of a number
field $F$ attached to a finite set $S$ of height-one primes of $\mathcal{O}_F$, generated by pure
symbols $\{u, w\}$ for $S$-units $u, w \in \mathcal{O}_{F, S}^\times$. -/
@[expose]
noncomputable def sUnitSymbolSubgroup (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    AddSubgroup (TauCeti.MilnorKGroup F 2) :=
  AddSubgroup.closure {z |
    ∃ u w : (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).unit F,
      TauCeti.milnorSymbolTwo F u.1 w.1 = z}

/-- Explicit additive-closure characterization of `sUnitSymbolSubgroup`. -/
theorem sUnitSymbolSubgroup_def (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    sUnitSymbolSubgroup F S =
      AddSubgroup.closure {z |
        ∃ u w : (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).unit F,
          TauCeti.milnorSymbolTwo F u.1 w.1 = z} :=
  rfl

/-- `sUnitSymbolSubgroup F S` equals `unitSubgroupMilnorTwo F` applied to the $S$-unit subgroup
`(S : Set _).unit F`. -/
theorem sUnitSymbolSubgroup_eq_unitSubgroupMilnorTwo (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    sUnitSymbolSubgroup F S =
      unitSubgroupMilnorTwo F ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).unit F) :=
  rfl

private lemma mem_closure_subgroup_left {K : Type*} [Field K] {U : Subgroup Kˣ}
    {T₀ : Set U} (hT : Submonoid.closure T₀ = ⊤)
    {H : AddSubgroup (TauCeti.MilnorKGroup K 2)} {b : Kˣ}
    (hgen : ∀ t ∈ T₀, TauCeti.milnorSymbolTwo K t.1 b ∈ H) (u : U) :
    TauCeti.milnorSymbolTwo K u.1 b ∈ H := by
  have hu : u ∈ Submonoid.closure T₀ := by
    rw [hT]
    exact Submonoid.mem_top u
  refine Submonoid.closure_induction (hx := hu) (fun t ht ↦ hgen t ht) ?_ ?_
  · change TauCeti.milnorSymbolTwo K 1 b ∈ H
    rw [milnorSymbolTwo_one_left]
    exact H.zero_mem
  · intro a₁ a₂ _ _ ih₁ ih₂
    change TauCeti.milnorSymbolTwo K (a₁.1 * a₂.1) b ∈ H
    rw [TauCeti.milnorSymbolTwo_mul_left]
    exact H.add_mem ih₁ ih₂

private lemma mem_closure_subgroup_right {K : Type*} [Field K] {U : Subgroup Kˣ}
    {T₀ : Set U} (hT : Submonoid.closure T₀ = ⊤)
    {H : AddSubgroup (TauCeti.MilnorKGroup K 2)} {a : Kˣ}
    (hgen : ∀ t ∈ T₀, TauCeti.milnorSymbolTwo K a t.1 ∈ H) (w : U) :
    TauCeti.milnorSymbolTwo K a w.1 ∈ H := by
  have hw : w ∈ Submonoid.closure T₀ := by
    rw [hT]
    exact Submonoid.mem_top w
  refine Submonoid.closure_induction (hx := hw) (fun t ht ↦ hgen t ht) ?_ ?_
  · change TauCeti.milnorSymbolTwo K a 1 ∈ H
    rw [milnorSymbolTwo_one_right]
    exact H.zero_mem
  · intro b₁ b₂ _ _ ih₁ ih₂
    change TauCeti.milnorSymbolTwo K a (b₁.1 * b₂.1) ∈ H
    rw [TauCeti.milnorSymbolTwo_mul_right]
    exact H.add_mem ih₁ ih₂

/-- If $U \le K^\times$ is a finitely generated multiplicative subgroup, then
`unitSubgroupMilnorTwo K U` is finitely generated as an additive group. -/
theorem fg_unitSubgroupMilnorTwo (K : Type*) [Field K] (U : Subgroup Kˣ) [Group.FG U] :
    AddGroup.FG (unitSubgroupMilnorTwo K U) := by
  have : IsMulFG U := Group.fg_iff_monoid_fg.mp ‹_›
  obtain ⟨T₀, hT, hT₀_fin⟩ := (Submonoid.fg_iff (⊤ : Submonoid U)).mp inferInstance
  let G_T : Set (TauCeti.MilnorKGroup K 2) :=
    (fun p : U × U ↦ TauCeti.milnorSymbolTwo K p.1.1 p.2.1) '' (T₀ ×ˢ T₀)
  refine AddSubgroup.isAddFG_iff_finite.mpr ⟨G_T, (hT₀_fin.prod hT₀_fin).image _, ?_⟩
  refine le_antisymm ?_ ?_
  · rw [AddSubgroup.closure_le]
    rintro z ⟨⟨u, w⟩, -, rfl⟩
    exact AddSubgroup.subset_closure ⟨u, w, rfl⟩
  · rw [unitSubgroupMilnorTwo_def, AddSubgroup.closure_le]
    rintro z ⟨u, w, rfl⟩
    refine mem_closure_subgroup_left hT (fun t₁ ht₁ ↦ ?_) u
    refine mem_closure_subgroup_right hT (fun t₂ ht₂ ↦ ?_) w
    exact AddSubgroup.subset_closure ⟨(t₁, t₂), ⟨ht₁, ht₂⟩, rfl⟩

/-- **Finite Generation of the $S$-Unit Symbol Subgroup**: for any number field $F$ and any finite
set $S$ of height-one primes of $\mathcal{O}_F$, `sUnitSymbolSubgroup F S` is finitely generated. -/
theorem fg_sUnitSymbolSubgroup (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    AddGroup.FG (sUnitSymbolSubgroup F S) := by
  rw [sUnitSymbolSubgroup_eq_unitSubgroupMilnorTwo]
  exact fg_unitSubgroupMilnorTwo F ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).unit F)

/-- Monotonicity of `sUnitSymbolSubgroup F` in the finite set of primes $S$. -/
theorem sUnitSymbolSubgroup_mono {F : Type*} [Field F] [NumberField F]
    {S₁ S₂ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))} (h : S₁ ⊆ S₂) :
    sUnitSymbolSubgroup F S₁ ≤ sUnitSymbolSubgroup F S₂ :=
  unitSubgroupMilnorTwo_mono (Set.unit_mono F (Finset.coe_subset.mpr h))

/-- Level $M = 1$ of the norm filtration equals `unitSubgroupMilnorTwo F` of the global integral
unit subgroup `(Units.map (algebraMap (𝓞 F) F).toMonoidHom).range`. -/
theorem nfNormFiltration_one_eq_unitSubgroupMilnorTwo (F : Type*) [Field F] [NumberField F] :
    nfNormFiltration F 1 =
      unitSubgroupMilnorTwo F (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := by
  rw [nfNormFiltration_one_eq_unitClosure, unitSubgroupMilnorTwo_def]
  congr 1
  ext z
  constructor
  · rintro ⟨u, w, rfl⟩
    exact ⟨⟨_, ⟨u, rfl⟩⟩, ⟨_, ⟨w, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨_, ⟨u, rfl⟩⟩, ⟨_, ⟨w, rfl⟩⟩, rfl⟩
    exact ⟨u, w, rfl⟩

/-- For $S = \emptyset$, the $S$-unit symbol subgroup coincides with `nfNormFiltration F 1`. -/
@[simp]
theorem sUnitSymbolSubgroup_empty_eq_nfNormFiltration_one (F : Type*) [Field F] [NumberField F] :
    sUnitSymbolSubgroup F ∅ = nfNormFiltration F 1 := by
  rw [sUnitSymbolSubgroup_eq_unitSubgroupMilnorTwo, nfNormFiltration_one_eq_unitSubgroupMilnorTwo]
  congr 1
  ext x
  rw [Finset.coe_empty, Set.mem_unit_empty_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    ext
    exact hu
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩

end SUnitSymbols

/-! ### Cyclic Unit Subgroup $2$-Torsion, Parity Vanishing, and Rank-Zero Number Fields -/

section CyclicUnitSubgroups

private lemma unitSubgroupMilnorTwo_eq_zmultiples_of_generator {K : Type*} [Field K]
    {U : Subgroup Kˣ} {g : U} (hg : ∀ u : U, u ∈ Subgroup.zpowers g) :
    unitSubgroupMilnorTwo K U = AddSubgroup.zmultiples (TauCeti.milnorSymbolTwo K g.1 g.1) := by
  refine le_antisymm ?_ ?_
  · rw [unitSubgroupMilnorTwo_def, AddSubgroup.closure_le]
    rintro z ⟨u, w, rfl⟩
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg w)
    change TauCeti.milnorSymbolTwo K (g.1 ^ a) (g.1 ^ b) ∈
      AddSubgroup.zmultiples (TauCeti.milnorSymbolTwo K g.1 g.1)
    rw [milnorSymbolTwo_zpow_left, milnorSymbolTwo_zpow_right, smul_smul]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨a * b, rfl⟩
  · rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.subset_closure ⟨g, g, rfl⟩

private lemma nsmul_eq_zero_or_self_of_two_nsmul_eq_zero {A : Type*} [AddCommGroup A]
    {z₀ : A} (hz₀ : 2 • z₀ = 0) (n : ℕ) :
    n • z₀ = 0 ∨ n • z₀ = z₀ := by
  induction n with
  | zero =>
    left
    exact zero_smul ℕ z₀
  | succ n ih =>
    rcases ih with hn0 | hn1
    · right
      rw [succ_nsmul, hn0, zero_add]
    · left
      rw [succ_nsmul, hn1, ← two_nsmul]
      exact hz₀

private lemma zsmul_eq_zero_or_self_of_two_nsmul_eq_zero {A : Type*} [AddCommGroup A]
    {z₀ : A} (hz₀ : 2 • z₀ = 0) (m : ℤ) :
    m • z₀ = 0 ∨ m • z₀ = z₀ := by
  have hneg : -z₀ = z₀ := by
    refine (eq_neg_of_add_eq_zero_left ?_).symm
    rwa [← two_nsmul]
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul]
    exact nsmul_eq_zero_or_self_of_two_nsmul_eq_zero hz₀ n
  | negSucc n =>
    rw [negSucc_zsmul]
    rcases nsmul_eq_zero_or_self_of_two_nsmul_eq_zero hz₀ (n + 1) with h0 | h1
    · left
      rw [h0, neg_zero]
    · right
      rw [h1, hneg]

private lemma surjective_bool_to_unitSubgroupMilnorTwo {K : Type*} [Field K]
    {U : Subgroup Kˣ} {g : U} (hg : ∀ u : U, u ∈ Subgroup.zpowers g) :
    Function.Surjective (fun b : Bool ↦
      (if b then
        ⟨TauCeti.milnorSymbolTwo K g.1 g.1, AddSubgroup.subset_closure ⟨g, g, rfl⟩⟩
      else
        ⟨0, AddSubgroup.zero_mem _⟩ : unitSubgroupMilnorTwo K U)) := by
  rintro ⟨z, hz⟩
  rw [unitSubgroupMilnorTwo_eq_zmultiples_of_generator hg, AddSubgroup.mem_zmultiples_iff] at hz
  obtain ⟨m, rfl⟩ := hz
  rcases zsmul_eq_zero_or_self_of_two_nsmul_eq_zero
      (two_nsmul_milnorSymbolTwo_self g.1) m with hm0 | hm1
  · exact ⟨false, Subtype.ext hm0.symm⟩
  · exact ⟨true, Subtype.ext hm1.symm⟩

/-- Every element of `unitSubgroupMilnorTwo K U` for a finite subgroup $U \le K^\times$ is
$2$-torsion: $2 \cdot z = 0$. -/
theorem two_nsmul_eq_zero_of_mem_unitSubgroupMilnorTwo (K : Type*) [Field K]
    (U : Subgroup Kˣ) [Finite U] {z : TauCeti.MilnorKGroup K 2}
    (hz : z ∈ unitSubgroupMilnorTwo K U) :
    2 • z = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := U)
  rw [unitSubgroupMilnorTwo_eq_zmultiples_of_generator hg, AddSubgroup.mem_zmultiples_iff] at hz
  obtain ⟨m, rfl⟩ := hz
  rcases zsmul_eq_zero_or_self_of_two_nsmul_eq_zero
      (two_nsmul_milnorSymbolTwo_self g.1) m with hm0 | hm1
  · rw [hm0, smul_zero]
  · rw [hm1, two_nsmul_milnorSymbolTwo_self]

/-- For every field $K$ and finite subgroup $U \le K^\times$, `unitSubgroupMilnorTwo K U` is
finite. -/
theorem finite_unitSubgroupMilnorTwo (K : Type*) [Field K] (U : Subgroup Kˣ) [Finite U] :
    Finite (unitSubgroupMilnorTwo K U) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := U)
  exact Finite.of_surjective _ (surjective_bool_to_unitSubgroupMilnorTwo hg)

/-- For every field $K$ and finite subgroup $U \le K^\times$,
`Nat.card (unitSubgroupMilnorTwo K U) ≤ 2`. -/
theorem natCard_unitSubgroupMilnorTwo_le_two (K : Type*) [Field K] (U : Subgroup Kˣ) [Finite U] :
    Nat.card (unitSubgroupMilnorTwo K U) ≤ 2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := U)
  have hle := Nat.card_le_card_of_surjective _ (surjective_bool_to_unitSubgroupMilnorTwo hg)
  have hbool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact hle.trans_eq hbool

/-- **Odd-Order Vanishing**: if $U \le K^\times$ is a finite subgroup of odd cardinality, then
`unitSubgroupMilnorTwo K U = ⊥`. -/
theorem unitSubgroupMilnorTwo_eq_bot_of_odd_card (K : Type*) [Field K]
    (U : Subgroup Kˣ) [Finite U] (hodd : Odd (Nat.card U)) :
    unitSubgroupMilnorTwo K U = ⊥ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := U)
  obtain ⟨k, hk⟩ := hodd
  have hpow : g ^ Nat.card U = 1 := pow_card_eq_one'
  have hpow_coe : g.1 ^ Nat.card U = 1 := congrArg Subtype.val hpow
  have hz0 : TauCeti.milnorSymbolTwo K g.1 g.1 = 0 := by
    have hcalc : TauCeti.milnorSymbolTwo K (g.1 ^ Nat.card U) g.1 = 0 := by
      rw [hpow_coe, milnorSymbolTwo_one_left]
    rw [milnorSymbolTwo_pow_left, hk, add_smul, one_smul, mul_comm 2 k, mul_smul,
      two_nsmul_milnorSymbolTwo_self, smul_zero, zero_add] at hcalc
    exact hcalc
  rw [unitSubgroupMilnorTwo_eq_zmultiples_of_generator hg, hz0, AddSubgroup.zmultiples_zero_eq_bot]

/-- **Doubly-Even-Order Vanishing**: if $U \le K^\times$ is a finite subgroup with
$4 \mid \lvert U \rvert$, then `unitSubgroupMilnorTwo K U = ⊥`. -/
theorem unitSubgroupMilnorTwo_eq_bot_of_four_dvd_card (K : Type*) [Field K]
    (U : Subgroup Kˣ) [Finite U] (h4 : 4 ∣ Nat.card U) :
    unitSubgroupMilnorTwo K U = ⊥ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := U)
  have hord : orderOf g = Nat.card U := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨k, hk⟩ := h4
  have hk_pos : 0 < k := by
    have hpos : 0 < Nat.card U := Nat.card_pos
    omega
  let h : U := g ^ (2 * k)
  have hh_ne_one : h ≠ 1 := by
    intro hh1
    have hdvd : orderOf g ∣ 2 * k := orderOf_dvd_iff_pow_eq_one.mpr hh1
    rw [hord, hk] at hdvd
    have hle : 4 * k ≤ 2 * k := Nat.le_of_dvd (by omega) hdvd
    omega
  have hh_sq : h ^ 2 = 1 := by
    change (g ^ (2 * k)) ^ 2 = 1
    rw [← pow_mul, show 2 * k * 2 = Nat.card U by omega, pow_card_eq_one']
  have hh_neg_one : h.1 = (-1 : Kˣ) := by
    have hval_sq : (h.1 : K) ^ 2 = 1 := by
      have h1 : ((h ^ 2 : U).1 : K) = 1 := by
        rw [hh_sq]
        rfl
      simpa using h1
    have hsub_ne : (h.1 : K) - 1 ≠ 0 := by
      intro hsub
      apply hh_ne_one
      ext
      exact sub_eq_zero.mp hsub
    have hfac : ((h.1 : K) - 1) * ((h.1 : K) + 1) = 0 := by
      linear_combination hval_sq
    have hadd_zero : (h.1 : K) + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hsub_ne
    ext
    exact eq_neg_of_add_eq_zero_left hadd_zero
  have hz0 : TauCeti.milnorSymbolTwo K g.1 g.1 = 0 := by
    rw [TauCeti.milnorSymbolTwo_self K g.1, ← hh_neg_one]
    change TauCeti.milnorSymbolTwo K g.1 (g.1 ^ (2 * k)) = 0
    rw [milnorSymbolTwo_pow_right, mul_comm 2 k, mul_smul,
      two_nsmul_milnorSymbolTwo_self, smul_zero]
  rw [unitSubgroupMilnorTwo_eq_zmultiples_of_generator hg, hz0, AddSubgroup.zmultiples_zero_eq_bot]

/-- Combined parity criterion: if $U \le K^\times$ is finite and either $\lvert U \rvert$ is odd or
$4 \mid \lvert U \rvert$, then `unitSubgroupMilnorTwo K U = ⊥`. -/
theorem unitSubgroupMilnorTwo_eq_bot_of_odd_or_four_dvd_card (K : Type*) [Field K]
    (U : Subgroup Kˣ) [Finite U] (h : Odd (Nat.card U) ∨ 4 ∣ Nat.card U) :
    unitSubgroupMilnorTwo K U = ⊥ := by
  rcases h with hodd | h4
  · exact unitSubgroupMilnorTwo_eq_bot_of_odd_card K U hodd
  · exact unitSubgroupMilnorTwo_eq_bot_of_four_dvd_card K U h4

private lemma torsion_eq_top_of_rank_eq_zero {F : Type*} [Field F] [NumberField F]
    (hr : NumberField.Units.rank F = 0) :
    NumberField.Units.torsion F = ⊤ := by
  have hempty : IsEmpty (Fin (NumberField.Units.rank F)) := by
    rw [hr]
    infer_instance
  have hrange : Set.range (NumberField.Units.fundSystem F) = ∅ := by
    ext x
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact hempty.false i
  have htop := NumberField.Units.closure_fundSystem_sup_torsion_eq_top F
  rwa [hrange, Subgroup.closure_empty, bot_sup_eq] at htop

/-- When a number field $F$ has unit rank $0$, its integral unit group $\mathcal{O}_F^\times$ is
finite. -/
theorem finite_units_of_rank_eq_zero {F : Type*} [Field F] [NumberField F]
    (hr : NumberField.Units.rank F = 0) :
    Finite (𝓞 F)ˣ := by
  have htop : (⊤ : Subgroup (𝓞 F)ˣ) = NumberField.Units.torsion F :=
    (torsion_eq_top_of_rank_eq_zero hr).symm
  let e : (𝓞 F)ˣ ≃ (⊤ : Subgroup (𝓞 F)ˣ) := Subgroup.topEquiv.symm.toEquiv
  have hfin_top : Finite (⊤ : Subgroup (𝓞 F)ˣ) := by
    rw [htop]
    infer_instance
  exact Finite.of_equiv _ e.symm

private lemma natCard_range_units_eq_torsionOrder_of_rank_eq_zero
    {F : Type*} [Field F] [NumberField F] (hr : NumberField.Units.rank F = 0) :
    Nat.card (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range =
      NumberField.Units.torsionOrder F := by
  have hinj : Function.Injective (Units.map (algebraMap (𝓞 F) F).toMonoidHom) :=
    Units.map_injective (IsFractionRing.injective (𝓞 F) F)
  let eRange : (𝓞 F)ˣ ≃ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range :=
    Equiv.ofBijective
      (Units.map (algebraMap (𝓞 F) F).toMonoidHom).rangeRestrict
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab),
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom).rangeRestrict_surjective⟩
  have htop : NumberField.Units.torsion F = ⊤ := torsion_eq_top_of_rank_eq_zero hr
  rw [NumberField.Units.torsionOrder, htop,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr eRange]

/-- When `NumberField.Units.rank F = 0`, the level-one norm subgroup `nfNormFiltration F 1` is
finite. -/
theorem finite_nfNormFiltration_one_of_rank_eq_zero {F : Type*} [Field F] [NumberField F]
    (hr : NumberField.Units.rank F = 0) :
    Finite (nfNormFiltration F 1) := by
  have : Finite (𝓞 F)ˣ := finite_units_of_rank_eq_zero hr
  have : Finite (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := Set.finite_range _
  rw [nfNormFiltration_one_eq_unitSubgroupMilnorTwo]
  exact finite_unitSubgroupMilnorTwo F _

/-- When `NumberField.Units.rank F = 0`, `Nat.card (nfNormFiltration F 1) ≤ 2`. -/
theorem natCard_nfNormFiltration_one_le_two_of_rank_eq_zero {F : Type*} [Field F] [NumberField F]
    (hr : NumberField.Units.rank F = 0) :
    Nat.card (nfNormFiltration F 1) ≤ 2 := by
  have : Finite (𝓞 F)ˣ := finite_units_of_rank_eq_zero hr
  have : Finite (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := Set.finite_range _
  rw [nfNormFiltration_one_eq_unitSubgroupMilnorTwo]
  exact natCard_unitSubgroupMilnorTwo_le_two F _

/-- When `NumberField.Units.rank F = 0` and $4 \mid w_F$, the level-one norm filtration vanishes:
`nfNormFiltration F 1 = ⊥`. -/
theorem nfNormFiltration_one_eq_bot_of_four_dvd_torsionOrder
    {F : Type*} [Field F] [NumberField F]
    (hr : NumberField.Units.rank F = 0) (h4 : 4 ∣ NumberField.Units.torsionOrder F) :
    nfNormFiltration F 1 = ⊥ := by
  have : Finite (𝓞 F)ˣ := finite_units_of_rank_eq_zero hr
  have : Finite (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := Set.finite_range _
  rw [nfNormFiltration_one_eq_unitSubgroupMilnorTwo]
  refine unitSubgroupMilnorTwo_eq_bot_of_four_dvd_card F _ ?_
  rwa [natCard_range_units_eq_torsionOrder_of_rank_eq_zero hr]

/-- When `NumberField.Units.rank F = 0` and $4 \mid w_F$,
`Nat.card (nfNormFiltration F 1) = 1`. -/
theorem natCard_nfNormFiltration_one_eq_one_of_four_dvd_torsionOrder
    {F : Type*} [Field F] [NumberField F]
    (hr : NumberField.Units.rank F = 0) (h4 : 4 ∣ NumberField.Units.torsionOrder F) :
    Nat.card (nfNormFiltration F 1) = 1 := by
  rw [nfNormFiltration_one_eq_bot_of_four_dvd_torsionOrder hr h4]
  exact Nat.card_unique

/-- The rational number field $\mathbb{Q}$ has unit rank $0$. -/
@[simp]
theorem rank_rat_eq_zero : NumberField.Units.rank ℚ = 0 := by
  simp [NumberField.Units.rank]

/-- Over $\mathbb{Q}$, the level-one norm subgroup `nfNormFiltration ℚ 1` is nontrivial
(witnessed by $\{-1, -1\} \neq 0$). -/
theorem nfNormFiltration_rat_one_ne_bot : nfNormFiltration ℚ 1 ≠ ⊥ := by
  intro hbot
  have hmem : TauCeti.milnorSymbolTwo ℚ (-1) (-1) ∈ nfNormFiltration ℚ 1 := by
    rw [nfNormFiltration_one_eq_unitClosure]
    refine AddSubgroup.subset_closure ⟨-1, -1, ?_⟩
    simp
  rw [hbot, AddSubgroup.mem_bot] at hmem
  have hsym : TauCeti.milnorSymbol ℚ (fun _ : Fin 2 ↦ (-1 : ℚˣ)) =
      TauCeti.milnorSymbolTwo ℚ (-1) (-1) :=
    TauCeti.milnorSymbol_fin_two ℚ (fun _ : Fin 2 ↦ (-1 : ℚˣ))
  exact TauCeti.milnorSymbol_neg_one_ne_zero 2 (hsym.trans hmem)

/-- **Sharpness over $\mathbb{Q}$**: `Nat.card (nfNormFiltration ℚ 1) = 2`. -/
theorem natCard_nfNormFiltration_rat_one : Nat.card (nfNormFiltration ℚ 1) = 2 := by
  have : Finite (nfNormFiltration ℚ 1) :=
    finite_nfNormFiltration_one_of_rank_eq_zero rank_rat_eq_zero
  have hle : Nat.card (nfNormFiltration ℚ 1) ≤ 2 :=
    natCard_nfNormFiltration_one_le_two_of_rank_eq_zero rank_rat_eq_zero
  have hgt : 1 < Nat.card (nfNormFiltration ℚ 1) := by
    rw [Finite.one_lt_card_iff_nontrivial]
    refine ⟨⟨0, ⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1), ?_⟩, ?_⟩⟩
    · rw [nfNormFiltration_one_eq_unitClosure]
      refine AddSubgroup.subset_closure ⟨-1, -1, ?_⟩
      simp
    · intro h0
      have hval : (0 : TauCeti.MilnorKGroup ℚ 2) = TauCeti.milnorSymbolTwo ℚ (-1) (-1) :=
        congrArg Subtype.val h0
      have hsym : TauCeti.milnorSymbol ℚ (fun _ : Fin 2 ↦ (-1 : ℚˣ)) =
          TauCeti.milnorSymbolTwo ℚ (-1) (-1) :=
        TauCeti.milnorSymbol_fin_two ℚ (fun _ : Fin 2 ↦ (-1 : ℚˣ))
      exact TauCeti.milnorSymbol_neg_one_ne_zero 2 (hsym.trans hval.symm)
  omega

private lemma isCyclotomicExtension_cyclotomicFour :
    IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
  have halg : CyclotomicField.algebra 4 ℚ =
      (inferInstance : Algebra ℚ (CyclotomicField 4 ℚ)) :=
    Subsingleton.elim _ _
  have hne : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact Eq.ndrec
    (motive := fun inst ↦ @IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) _ _ inst)
    (CyclotomicField.isCyclotomicExtension 4 ℚ) halg

/-- The Gaussian cyclotomic field $\mathbb{Q}(\zeta_4)$ has unit rank $0$. -/
theorem rank_cyclotomicFour_eq_zero :
    NumberField.Units.rank (CyclotomicField 4 ℚ) = 0 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    isCyclotomicExtension_cyclotomicFour
  have hreal : NumberField.InfinitePlace.nrRealPlaces (CyclotomicField 4 ℚ) = 0 :=
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 4) (CyclotomicField 4 ℚ) (by decide)
  have hcomp : NumberField.InfinitePlace.nrComplexPlaces (CyclotomicField 4 ℚ) =
      Nat.totient 4 / 2 :=
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 (CyclotomicField 4 ℚ)
  have htot : Nat.totient 4 = 2 := by decide
  have hcard : Fintype.card (NumberField.InfinitePlace (CyclotomicField 4 ℚ)) = 1 := by
    have hsum :=
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (CyclotomicField 4 ℚ)
    omega
  rw [NumberField.Units.rank, hcard]

/-- Four divides the root-of-unity order $w_{\mathbb{Q}(\zeta_4)}$ of $\mathbb{Q}(\zeta_4)$. -/
theorem four_dvd_torsionOrder_cyclotomicFour :
    4 ∣ NumberField.Units.torsionOrder (CyclotomicField 4 ℚ) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    isCyclotomicExtension_cyclotomicFour
  let ζ : CyclotomicField 4 ℚ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hint : IsIntegral ℤ ζ := hζ.isIntegral (by decide)
  have hint3 : IsIntegral ℤ (ζ ^ 3) := hint.pow 3
  have hmul : ζ * ζ ^ 3 = 1 := by
    rw [← pow_succ']
    exact hζ.pow_eq_one
  let z : 𝓞 (CyclotomicField 4 ℚ) := ⟨ζ, hint⟩
  let w : 𝓞 (CyclotomicField 4 ℚ) := ⟨ζ ^ 3, hint3⟩
  have hzw : z * w = 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul, map_one]
    exact hmul
  have hwz : w * z = 1 := by
    rw [mul_comm]
    exact hzw
  let uζ : (𝓞 (CyclotomicField 4 ℚ))ˣ := ⟨z, w, hzw, hwz⟩
  have huζ_prim : IsPrimitiveRoot uζ 4 := IsPrimitiveRoot.coe_coe_iff.mp hζ
  have huζ_tors : uζ ∈ NumberField.Units.torsion (CyclotomicField 4 ℚ) := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨4, by decide, huζ_prim.pow_eq_one⟩
  let tζ : NumberField.Units.torsion (CyclotomicField 4 ℚ) := ⟨uζ, huζ_tors⟩
  have hord : orderOf tζ = 4 := by
    rw [Subgroup.orderOf_mk]
    exact huζ_prim.eq_orderOf.symm
  have hdvd : orderOf tζ ∣ Nat.card (NumberField.Units.torsion (CyclotomicField 4 ℚ)) :=
    orderOf_dvd_natCard tζ
  rw [hord, ← NumberField.Units.torsionOrder] at hdvd
  exact hdvd

/-- Over $\mathbb{Q}(\zeta_4)$, the level-one norm subgroup vanishes:
`nfNormFiltration (CyclotomicField 4 ℚ) 1 = ⊥`. -/
@[simp]
theorem nfNormFiltration_cyclotomicFour_one_eq_bot :
    nfNormFiltration (CyclotomicField 4 ℚ) 1 = ⊥ :=
  nfNormFiltration_one_eq_bot_of_four_dvd_torsionOrder
    rank_cyclotomicFour_eq_zero four_dvd_torsionOrder_cyclotomicFour

/-- Over $\mathbb{Q}(\zeta_4)$, `Nat.card (nfNormFiltration (CyclotomicField 4 ℚ) 1) = 1`. -/
theorem natCard_nfNormFiltration_cyclotomicFour_one :
    Nat.card (nfNormFiltration (CyclotomicField 4 ℚ) 1) = 1 :=
  natCard_nfNormFiltration_one_eq_one_of_four_dvd_torsionOrder
    rank_cyclotomicFour_eq_zero four_dvd_torsionOrder_cyclotomicFour

end CyclicUnitSubgroups

end PaperLib.NumberTheory.Iwasawa.TameKernelFinite.NormFiltration
