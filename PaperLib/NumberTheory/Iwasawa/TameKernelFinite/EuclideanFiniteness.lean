module

public import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.SubUnitNorm
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Sub-Unit Archimedean Euclidean Tame-Kernel Finiteness and Triviality of the Gaussian Tame Kernel

Building on `PaperLib.NumberTheory.KTheory.TameKernelFinite.SubUnitNorm`, we construct the local
height-one tame residue homomorphisms and the global tame kernel $K_2^{\mathrm{tame}}(R)$ of a
Dedekind domain $R$, establish Bass and Tate's single-step norm reduction
(`z ∈ eucNormFiltration D M ∩ K_2^{\mathrm{tame}}(R) → z ∈ eucNormFiltration D (M - 1)` for all
`M ≥ 3`), deduce the complete filtration collapse `globalTameKernel R F = eucNormFiltration D 1`
together with finiteness (`Nat.card ≤ 2`) and vanishing whenever `4 ∣ Nat.card Rˣ` (Bass and Tate
1973, Chapter II), and prove both $|K_2^{\mathrm{tame}}(\mathbb{Z})| = 2$ and Tate's theorem
$K_2^{\mathrm{tame}}(\mathbb{Z}[i]) = 0$.

## Main declarations

- `KTheory.EuclideanFiniteness.heightOneTameHom`, `KTheory.EuclideanFiniteness.globalTameKernel`,
  `KTheory.EuclideanFiniteness.eucNormFiltration_one_le_globalTameKernel`: height-one tame residue
  homomorphisms, global tame kernel, and level-$1$ unit symbol inclusion.
- `KTheory.EuclideanFiniteness.mem_eucNormFiltration_sub_one_of_tame_zero`: single-step Bass--Tate
  Euclidean norm reduction for $M \ge 3$.
- `KTheory.EuclideanFiniteness.mem_eucNormFiltration_one_of_tame_zero`,
  `KTheory.EuclideanFiniteness.globalTameKernel_eq_eucNormFiltration_one`,
  `KTheory.EuclideanFiniteness.finite_globalTameKernel`,
  `KTheory.EuclideanFiniteness.card_globalTameKernel_le_two`,
  `KTheory.EuclideanFiniteness.globalTameKernel_eq_bot_of_four_dvd_card_units`: complete Euclidean
  tame-kernel collapse, finiteness, cardinality bound, and $4$-divisibility vanishing criterion.
- `KTheory.EuclideanFiniteness.card_globalTameKernel_int`,
  `KTheory.EuclideanFiniteness.globalTameKernel_gaussianInt_eq_bot`,
  `KTheory.EuclideanFiniteness.subsingleton_globalTameKernel_gaussianInt`,
  `KTheory.EuclideanFiniteness.card_globalTameKernel_gaussianInt`: sharpness witness
  $|K_2^{\mathrm{tame}}(\mathbb{Z})| = 2$ and Tate's theorem
  $K_2^{\mathrm{tame}}(\mathbb{Z}[i]) = 0$.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.TameKernelFinite.EuclideanFiniteness

open PaperLib.NumberTheory.Iwasawa.TameKernelFinite.SubUnitNorm

/-! ### Height-One Tame Homomorphisms and the Global Tame Kernel -/

section GlobalTameKernel

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Localization of a Dedekind domain `R` at a height-one prime `v` is a discrete valuation
ring. -/
noncomputable scoped instance instIsDVRAtPrimeHeightOne
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot
    (Localization.AtPrime v.asIdeal)

/-- Canonical `Localization.AtPrime v.asIdeal`-algebra structure on the fraction field `F`. -/
@[instance_reducible]
noncomputable scoped instance instAlgebraAtPrimeHeightOne
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    Algebra (Localization.AtPrime v.asIdeal) F :=
  RingHom.toAlgebra (IsLocalization.lift (M := v.asIdeal.primeCompl) (g := algebraMap R F)
    fun s ↦ isUnit_iff_ne_zero.mpr <|
      (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
        (nonZeroDivisors.ne_zero (v.asIdeal.primeCompl_le_nonZeroDivisors s.2)))

private local instance instScalarTowerAtPrimeHeightOne
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    @IsScalarTower R (Localization.AtPrime v.asIdeal) F
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq _ x).symm

/-- `F` is the fraction field of `Localization.AtPrime v.asIdeal` for every height-one prime `v`. -/
scoped instance instIsFractionRingAtPrimeHeightOne
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    IsFractionRing (Localization.AtPrime v.asIdeal) F :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    v.asIdeal.primeCompl (Localization.AtPrime v.asIdeal) F

/-- Milnor's tame residue homomorphism $\bar{\partial}_v : K_2^{\mathrm{M}}(F) \to
\mathrm{Add}(\kappa_v^\times)$ attached to a height-one prime `v` of a Dedekind domain `R`. -/
@[expose]
noncomputable def heightOneTameHom (v : IsDedekindDomain.HeightOneSpectrum R) :
    TauCeti.MilnorKGroup F 2 →+
      Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ :=
  TauCeti.milnorKTameHom (Localization.AtPrime v.asIdeal) F

theorem heightOneTameHom_def (v : IsDedekindDomain.HeightOneSpectrum R) :
    heightOneTameHom R F v = TauCeti.milnorKTameHom (Localization.AtPrime v.asIdeal) F :=
  rfl

/-- The **global tame kernel** $K_2^{\mathrm{tame}}(R) \le K_2^{\mathrm{M}}(F)$ of a Dedekind
domain `R` with fraction field `F`, defined as the intersection of the kernels of all height-one
tame residue homomorphisms. -/
@[expose]
noncomputable def globalTameKernel : AddSubgroup (TauCeti.MilnorKGroup F 2) :=
  ⨅ v : IsDedekindDomain.HeightOneSpectrum R, (heightOneTameHom R F v).ker

theorem mem_globalTameKernel_iff {z : TauCeti.MilnorKGroup F 2} :
    z ∈ globalTameKernel R F ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum R,
        TauCeti.milnorKTameHom (Localization.AtPrime v.asIdeal) F z = 0 := by
  simp [globalTameKernel, AddSubgroup.mem_iInf, heightOneTameHom_def]

end GlobalTameKernel

section TameInclusion

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- Every element of `eucNormFiltration D 1` lies in `globalTameKernel R F`. -/
theorem eucNormFiltration_one_le_globalTameKernel (D : SubUnitEuclideanNorm R F) :
    eucNormFiltration D 1 ≤ globalTameKernel R F := by
  rw [eucNormFiltration_le_iff]
  intro x y hx hy hx1 hy1
  rw [mem_globalTameKernel_iff]
  intro v
  obtain ⟨u, rfl⟩ :=
    D.normNat_eq_one_iff_isUnit.mp (le_antisymm hx1 (D.one_le_normNat_of_ne_zero hx))
  obtain ⟨w, rfl⟩ :=
    D.normNat_eq_one_iff_isUnit.mp (le_antisymm hy1 (D.one_le_normNat_of_ne_zero hy))
  let Rv := Localization.AtPrime v.asIdeal
  let u_v : Rvˣ := Units.map (algebraMap R Rv : R →* Rv) u
  let w_v : Rvˣ := Units.map (algebraMap R Rv : R →* Rv) w
  have huF : intUnit F u.ne_zero = Units.map (algebraMap Rv F : Rv →* F) u_v :=
    Units.ext <| by
      simp only [val_intUnit, u_v, Units.coe_map, MonoidHom.coe_ofClass]
      exact (IsLocalization.lift_eq _ (u : R)).symm
  have hwF : intUnit F w.ne_zero = Units.map (algebraMap Rv F : Rv →* F) w_v :=
    Units.ext <| by
      simp only [val_intUnit, w_v, Units.coe_map, MonoidHom.coe_ofClass]
      exact (IsLocalization.lift_eq _ (w : R)).symm
  rw [intMilnorSymbol_def, huF, hwF, TauCeti.milnorKTameHom_milnorSymbolTwo,
    TauCeti.tameSymbol_units_map]
  rfl

end TameInclusion

/-! ### Sub-Half Congruences and Single-Step Bass--Tate Norm Reduction -/

section SubHalfCongruences

variable {R : Type*} [CommRing R] [IsDomain R]
  {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

private lemma not_dvd_of_normNat_lt (D : SubUnitEuclideanNorm R F) {a π : R} (ha : a ≠ 0)
    (hlt : D.normNat a < D.normNat π) : ¬ π ∣ a := by
  rintro ⟨c, rfl⟩
  rw [D.normNat_mul] at hlt
  have hle := Nat.le_mul_of_pos_right (D.normNat π)
    (D.one_le_normNat_of_ne_zero (right_ne_zero_of_mul ha))
  omega

private lemma symbol_sub_mem_of_quot_rem (D : SubUnitEuclideanNorm R F) {M : ℕ} (hM : 3 ≤ M)
    {π x q r : R} (hπ0 : π ≠ 0) (hx0 : x ≠ 0) (hr0 : r ≠ 0) (hπ : D.normNat π = M)
    (hx_lt : D.normNat x < M) (hr_lt : D.normNat r < M) (hq_lt : D.normNat q < M)
    (heq : x = q * π + r) :
    intMilnorSymbol F hx0 hπ0 - intMilnorSymbol F hr0 hπ0 ∈ eucNormFiltration D (M - 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_mul, zero_add] at heq
    subst heq
    rw [sub_self]
    exact (eucNormFiltration D (M - 1)).zero_mem
  · have hst := intMilnorSymbol_add_eq_zero F (mul_ne_zero hq0 hπ0) hr0 hx0 heq.symm
    rw [intMilnorSymbol_mul_left F hq0 hπ0 hr0, intMilnorSymbol_mul_left F hq0 hπ0 hx0,
      intMilnorSymbol_swap F hr0 hπ0, intMilnorSymbol_swap F hx0 hπ0] at hst
    have hmem : ∀ {u v : R} (hu : u ≠ 0) (hv : v ≠ 0),
        D.normNat u < M → D.normNat v < M →
        intMilnorSymbol F hu hv ∈ eucNormFiltration D (M - 1) :=
      fun hu hv huM hvM ↦ intMilnorSymbol_mem_eucNormFiltration D hu hv (by omega) (by omega)
    have hneg1_lt : D.normNat (-1 : R) < M := by
      rw [D.normNat_neg_one]
      omega
    have hdiff : intMilnorSymbol F hx0 hπ0 - intMilnorSymbol F hr0 hπ0 =
        -(intMilnorSymbol F hq0 hr0 - intMilnorSymbol F hq0 hx0 +
          intMilnorSymbol F hr0 hx0 +
          intMilnorSymbol F (neg_ne_zero.mpr (one_ne_zero (α := R))) hx0) := by
      apply eq_neg_of_add_eq_zero_left
      abel_nf at hst ⊢
      exact hst
    rw [hdiff]
    let L := eucNormFiltration D (M - 1)
    exact L.neg_mem (L.add_mem (L.add_mem (L.sub_mem (hmem hq0 hr0 hq_lt hr_lt)
      (hmem hq0 hx0 hq_lt hx_lt)) (hmem hr0 hx0 hr_lt hx_lt))
      (hmem (neg_ne_zero.mpr (one_ne_zero (α := R))) hx0 hneg1_lt hx_lt))

private lemma symbol_congr_sub_half (D : SubUnitEuclideanNorm R F) {M : ℕ} (hM : 3 ≤ M)
    {π a b : R} (hπ0 : π ≠ 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hπ : D.normNat π = M)
    (ha : 2 * D.normNat a ≤ M) (hb : 2 * D.normNat b ≤ M) (hdvd : π ∣ a - b) :
    intMilnorSymbol F ha0 hπ0 - intMilnorSymbol F hb0 hπ0 ∈ eucNormFiltration D (M - 1) := by
  obtain ⟨q, hq_eq⟩ := hdvd
  have hsub : a - b = q * π := hq_eq.trans (mul_comm π q)
  have hq_le : D.normNat q ≤ 2 := D.normNat_quot_le_two_of_sub_eq hM hπ ha hb hsub
  exact symbol_sub_mem_of_quot_rem D hM hπ0 ha0 hb0 hπ (by omega) (by omega) (by omega)
    (eq_add_of_sub_eq hsub)

private lemma symbol_mem_of_dvd_sub_one (D : SubUnitEuclideanNorm R F) {M : ℕ} (hM : 3 ≤ M)
    {π a : R} (hπ0 : π ≠ 0) (ha0 : a ≠ 0) (hπ : D.normNat π = M)
    (ha : 2 * D.normNat a ≤ M) (hdvd : π ∣ a - 1) :
    intMilnorSymbol F ha0 hπ0 ∈ eucNormFiltration D (M - 1) := by
  have h1 : 2 * D.normNat (1 : R) ≤ M := by
    rw [D.normNat_one]
    omega
  have hdiff := symbol_congr_sub_half D hM hπ0 ha0 (one_ne_zero (α := R)) hπ ha h1 hdvd
  rwa [intMilnorSymbol_one_left, sub_zero] at hdiff

private lemma symbol_add_sub_rem_mem (D : SubUnitEuclideanNorm R F) {M : ℕ} (hM : 3 ≤ M)
    {π a b q r : R} (hπ0 : π ≠ 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hr0 : r ≠ 0)
    (hπ : D.normNat π = M) (ha : 2 * D.normNat a ≤ M) (hb : 2 * D.normNat b ≤ M)
    (hr : 2 * D.normNat r ≤ M) (heq : a * b = q * π + r) :
    intMilnorSymbol F ha0 hπ0 + intMilnorSymbol F hb0 hπ0 - intMilnorSymbol F hr0 hπ0 ∈
      eucNormFiltration D (M - 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_mul, zero_add] at heq
    have hmul_sym : intMilnorSymbol F ha0 hπ0 + intMilnorSymbol F hb0 hπ0 =
        intMilnorSymbol F hr0 hπ0 := by
      rw [← intMilnorSymbol_mul_left F ha0 hb0 hπ0]
      congr 1
    rw [hmul_sym, sub_self]
    exact (eucNormFiltration D (M - 1)).zero_mem
  · have hq_lt : D.normNat q < M := D.normNat_quot_lt_of_mul_sub_half hM hπ ha hb hr heq
    have hst := intMilnorSymbol_add_eq_zero F (mul_ne_zero hq0 hπ0) hr0 (mul_ne_zero ha0 hb0)
      heq.symm
    rw [intMilnorSymbol_mul_left F hq0 hπ0 hr0,
      intMilnorSymbol_mul_left F hq0 hπ0 (mul_ne_zero ha0 hb0),
      intMilnorSymbol_mul_right F hq0 ha0 hb0, intMilnorSymbol_mul_right F hπ0 ha0 hb0,
      intMilnorSymbol_mul_right F hr0 ha0 hb0,
      intMilnorSymbol_mul_right F (neg_ne_zero.mpr (one_ne_zero (α := R))) ha0 hb0,
      intMilnorSymbol_swap F hr0 hπ0, intMilnorSymbol_swap F ha0 hπ0,
      intMilnorSymbol_swap F hb0 hπ0] at hst
    have hmem : ∀ {u v : R} (hu : u ≠ 0) (hv : v ≠ 0),
        D.normNat u < M → D.normNat v < M →
        intMilnorSymbol F hu hv ∈ eucNormFiltration D (M - 1) :=
      fun hu hv huM hvM ↦ intMilnorSymbol_mem_eucNormFiltration D hu hv (by omega) (by omega)
    have hneg1_lt : D.normNat (-1 : R) < M := by
      rw [D.normNat_neg_one]
      omega
    have hcomb : intMilnorSymbol F ha0 hπ0 + intMilnorSymbol F hb0 hπ0 -
        intMilnorSymbol F hr0 hπ0 =
        -(intMilnorSymbol F hq0 hr0 - intMilnorSymbol F hq0 ha0 - intMilnorSymbol F hq0 hb0 +
          intMilnorSymbol F hr0 ha0 + intMilnorSymbol F hr0 hb0 +
          intMilnorSymbol F (neg_ne_zero.mpr (one_ne_zero (α := R))) ha0 +
          intMilnorSymbol F (neg_ne_zero.mpr (one_ne_zero (α := R))) hb0) := by
      apply eq_neg_of_add_eq_zero_left
      abel_nf at hst ⊢
      exact hst
    rw [hcomb]
    let L := eucNormFiltration D (M - 1)
    exact L.neg_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.sub_mem (L.sub_mem
      (hmem hq0 hr0 hq_lt (by omega)) (hmem hq0 ha0 hq_lt (by omega)))
      (hmem hq0 hb0 hq_lt (by omega))) (hmem hr0 ha0 (by omega) (by omega)))
      (hmem hr0 hb0 (by omega) (by omega))) (hmem _ ha0 hneg1_lt (by omega)))
      (hmem _ hb0 hneg1_lt (by omega)))

end SubHalfCongruences

section SingleStepReduction

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

private def hasNormGen (D : SubUnitEuclideanNorm R F) (M : ℕ)
    (v : IsDedekindDomain.HeightOneSpectrum R) : Prop :=
  ∃ π : R, v.asIdeal = Ideal.span {π} ∧ D.normNat π = M

private lemma finite_hasNormGen (D : SubUnitEuclideanNorm R F) (M : ℕ) :
    {v : IsDedekindDomain.HeightOneSpectrum R | hasNormGen D M v}.Finite := by
  have _ : Finite {x : R | D.normNat x ≤ M} := D.finite_normNat_le M
  refine Finite.of_injective
    (fun v : {v : IsDedekindDomain.HeightOneSpectrum R | hasNormGen D M v} ↦
      (⟨v.2.choose, le_of_eq v.2.choose_spec.2⟩ : {x : R | D.normNat x ≤ M})) ?_
  intro v₁ v₂ hv
  have hchoose : v₁.2.choose = v₂.2.choose := congrArg Subtype.val hv
  have hspan₁ : v₁.1.asIdeal = Ideal.span {v₁.2.choose} := v₁.2.choose_spec.1
  have hspan₂ : v₂.1.asIdeal = Ideal.span {v₂.2.choose} := v₂.2.choose_spec.1
  apply Subtype.ext
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [hspan₁, hspan₂, hchoose]

private lemma tame_zero_of_not_mem_asIdeal
    (v : IsDedekindDomain.HeightOneSpectrum R) {a b : R} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha_not : a ∉ v.asIdeal) (hb_not : b ∉ v.asIdeal) :
    TauCeti.milnorKTameHom (Localization.AtPrime v.asIdeal) F (intMilnorSymbol F ha0 hb0) = 0 := by
  let Rv := Localization.AtPrime v.asIdeal
  have ha_u : IsUnit (algebraMap R Rv a) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff Rv v.asIdeal a).mpr ha_not
  have hb_u : IsUnit (algebraMap R Rv b) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff Rv v.asIdeal b).mpr hb_not
  have huF : intUnit F ha0 = Units.map (algebraMap Rv F : Rv →* F) ha_u.unit :=
    Units.ext <| by
      simp only [val_intUnit, Units.coe_map, MonoidHom.coe_ofClass, ha_u.unit_spec]
      exact (IsLocalization.lift_eq _ a).symm
  have hvF : intUnit F hb0 = Units.map (algebraMap Rv F : Rv →* F) hb_u.unit :=
    Units.ext <| by
      simp only [val_intUnit, Units.coe_map, MonoidHom.coe_ofClass, hb_u.unit_spec]
      exact (IsLocalization.lift_eq _ b).symm
  rw [intMilnorSymbol_def, huF, hvF, TauCeti.milnorKTameHom_milnorSymbolTwo,
    TauCeti.tameSymbol_units_map]
  rfl

private lemma irreducible_algebraMap_atPrime_of_span
    (v : IsDedekindDomain.HeightOneSpectrum R) {π : R}
    (hspan : v.asIdeal = Ideal.span {π}) :
    Irreducible (algebraMap R (Localization.AtPrime v.asIdeal) π) := by
  let Rv := Localization.AtPrime v.asIdeal
  have hmax : Ideal.span {algebraMap R Rv π} = IsLocalRing.maximalIdeal Rv := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← hspan]
    exact Localization.AtPrime.map_eq_maximalIdeal
  have hϖ0 : algebraMap R Rv π ≠ 0 := fun h0 ↦ by
    have hbot : IsLocalRing.maximalIdeal Rv = ⊥ := by
      rw [← hmax, h0, Ideal.span_singleton_eq_bot]
    apply v.ne_bot
    ext x
    simp only [Ideal.mem_bot]
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Rv v.asIdeal x, hbot, Ideal.mem_bot]
    exact map_eq_zero_iff (algebraMap R Rv)
      (IsLocalization.injective Rv v.asIdeal.primeCompl_le_nonZeroDivisors)
  have hprime_ideal : (Ideal.span {algebraMap R Rv π}).IsPrime :=
    hmax.symm ▸ (IsLocalRing.maximalIdeal.isMaximal Rv).isPrime
  exact ((Ideal.span_singleton_prime hϖ0).mp hprime_ideal).irreducible

private lemma mem_asIdeal_sub_one_of_tame_unit_span
    (v : IsDedekindDomain.HeightOneSpectrum R) {r π : R} (hr0 : r ≠ 0) (hπ0 : π ≠ 0)
    (hr_not : r ∉ v.asIdeal) (hspan : v.asIdeal = Ideal.span {π})
    (htame0 : TauCeti.milnorKTameHom (Localization.AtPrime v.asIdeal) F
      (intMilnorSymbol F hr0 hπ0) = 0) :
    r - 1 ∈ v.asIdeal := by
  let Rv := Localization.AtPrime v.asIdeal
  have hr_u : IsUnit (algebraMap R Rv r) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff Rv v.asIdeal r).mpr hr_not
  have hϖ_irr : Irreducible (algebraMap R Rv π) :=
    irreducible_algebraMap_atPrime_of_span v hspan
  have hcomp : algebraMap Rv F (algebraMap R Rv π) = algebraMap R F π :=
    IsLocalization.lift_eq _ π
  have hπF0 : algebraMap Rv F (algebraMap R Rv π) ≠ 0 :=
    hcomp ▸ algebraMap_ne_zero_of_ne_zero F hπ0
  have huF : intUnit F hr0 = Units.map (algebraMap Rv F : Rv →* F) hr_u.unit :=
    Units.ext <| by
      simp only [val_intUnit, Units.coe_map, MonoidHom.coe_ofClass, hr_u.unit_spec]
      exact (IsLocalization.lift_eq _ r).symm
  have hπF : intUnit F hπ0 = Units.mk0 (algebraMap Rv F (algebraMap R Rv π)) hπF0 :=
    Units.ext <| by
      simp only [val_intUnit, Units.val_mk0]
      exact hcomp.symm
  rw [intMilnorSymbol_def, huF, hπF, TauCeti.milnorKTameHom_milnorSymbolTwo,
    TauCeti.tameSymbol_unit_irreducible Rv F hr_u.unit hϖ_irr hπF0] at htame0
  have hres_unit : Units.map (IsLocalRing.residue Rv : Rv →* IsLocalRing.ResidueField Rv)
      hr_u.unit = 1 := Additive.ofMul.injective htame0
  have hres_eq1 : IsLocalRing.residue Rv (algebraMap R Rv r) = 1 := by
    simpa [hr_u.unit_spec] using congrArg Units.val hres_unit
  have hres_sub0 : IsLocalRing.residue Rv (algebraMap R Rv (r - 1)) = 0 := by
    rw [map_sub, map_sub, hres_eq1, map_one, map_one, sub_self]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Rv v.asIdeal (r - 1)).mp
    ((IsLocalRing.residue_eq_zero_iff _).mp hres_sub0)

private noncomputable def cosetRepAddSubgroup (D : SubUnitEuclideanNorm R F) {M : ℕ} (hM : 3 ≤ M)
    (SM : Finset (IsDedekindDomain.HeightOneSpectrum R)) (πOf : ∀ v ∈ SM, R)
    (hπ_span : ∀ v (hv : v ∈ SM), v.asIdeal = Ideal.span {πOf v hv})
    (hπ_norm : ∀ v (hv : v ∈ SM), D.normNat (πOf v hv) = M)
    (hπ_ne : ∀ v (hv : v ∈ SM), πOf v hv ≠ 0) :
    AddSubgroup (TauCeti.MilnorKGroup F 2) where
  carrier := {y | ∃ (r : ∀ v ∈ SM, R) (hr0 : ∀ v hv, r v hv ≠ 0),
    (∀ v hv, 2 * D.normNat (r v hv) ≤ M) ∧
      y - ∑ v : SM, intMilnorSymbol F (hr0 v.1 v.2) (hπ_ne v.1 v.2) ∈
        eucNormFiltration D (M - 1)}
  zero_mem' := by
    have h1M : 2 * D.normNat (1 : R) ≤ M := by
      rw [D.normNat_one]
      omega
    refine ⟨fun _ _ ↦ 1, fun _ _ ↦ one_ne_zero, fun _ _ ↦ h1M, ?_⟩
    simp
  add_mem' := by
    rintro y₁ y₂ ⟨r₁, hr₁0, hr₁M, hy₁⟩ ⟨r₂, hr₂0, hr₂M, hy₂⟩
    have hex : ∀ v (hv : v ∈ SM), ∃ (c : R) (hc0 : c ≠ 0), 2 * D.normNat c ≤ M ∧
        intMilnorSymbol F (hr₁0 v hv) (hπ_ne v hv) +
          intMilnorSymbol F (hr₂0 v hv) (hπ_ne v hv) -
          intMilnorSymbol F hc0 (hπ_ne v hv) ∈ eucNormFiltration D (M - 1) := by
      intro v hv
      have hr₁_le := hr₁M v hv
      have hr₂_le := hr₂M v hv
      have hlt₁ : D.normNat (r₁ v hv) < D.normNat (πOf v hv) := by
        rw [hπ_norm v hv]
        omega
      have hlt₂ : D.normNat (r₂ v hv) < D.normNat (πOf v hv) := by
        rw [hπ_norm v hv]
        omega
      have hnd1 : ¬ πOf v hv ∣ r₁ v hv := not_dvd_of_normNat_lt D (hr₁0 v hv) hlt₁
      have hnd2 : ¬ πOf v hv ∣ r₂ v hv := not_dvd_of_normNat_lt D (hr₂0 v hv) hlt₂
      have hprime_π : Prime (πOf v hv) :=
        (Ideal.span_singleton_prime (hπ_ne v hv)).mp (hπ_span v hv ▸ v.isPrime)
      have hnd_mul : ¬ πOf v hv ∣ r₁ v hv * r₂ v hv :=
        fun hd ↦ (hprime_π.dvd_or_dvd hd).elim hnd1 hnd2
      obtain ⟨q, c, hqc, hcM⟩ :=
        D.exists_div_mod_sub_half (r₁ v hv * r₂ v hv) (πOf v hv) (hπ_ne v hv)
      rw [hπ_norm v hv] at hcM
      have hc0 : c ≠ 0 := fun hc0 ↦ by
        rw [hc0, add_zero] at hqc
        exact hnd_mul ⟨q, hqc.trans (mul_comm q (πOf v hv))⟩
      exact ⟨c, hc0, hcM, symbol_add_sub_rem_mem D hM (hπ_ne v hv) (hr₁0 v hv) (hr₂0 v hv) hc0
        (hπ_norm v hv) hr₁_le hr₂_le hcM hqc⟩
    let r₃ : ∀ v ∈ SM, R := fun v hv ↦ (hex v hv).choose
    have hr₃0 : ∀ v hv, r₃ v hv ≠ 0 := fun v hv ↦ (hex v hv).choose_spec.choose
    refine ⟨r₃, hr₃0, fun v hv ↦ (hex v hv).choose_spec.choose_spec.1, ?_⟩
    let Lprev := eucNormFiltration D (M - 1)
    have hsum_mem : ∑ v : SM, (intMilnorSymbol F (hr₁0 v.1 v.2) (hπ_ne v.1 v.2) +
        intMilnorSymbol F (hr₂0 v.1 v.2) (hπ_ne v.1 v.2) -
        intMilnorSymbol F (hr₃0 v.1 v.2) (hπ_ne v.1 v.2)) ∈ Lprev :=
      Lprev.sum_mem fun v _ ↦ (hex v.1 v.2).choose_spec.choose_spec.2
    have hrew : y₁ + y₂ - ∑ v : SM, intMilnorSymbol F (hr₃0 v.1 v.2) (hπ_ne v.1 v.2) =
        (y₁ - ∑ v : SM, intMilnorSymbol F (hr₁0 v.1 v.2) (hπ_ne v.1 v.2)) +
          (y₂ - ∑ v : SM, intMilnorSymbol F (hr₂0 v.1 v.2) (hπ_ne v.1 v.2)) +
          ∑ v : SM, (intMilnorSymbol F (hr₁0 v.1 v.2) (hπ_ne v.1 v.2) +
            intMilnorSymbol F (hr₂0 v.1 v.2) (hπ_ne v.1 v.2) -
            intMilnorSymbol F (hr₃0 v.1 v.2) (hπ_ne v.1 v.2)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    rw [hrew]
    exact Lprev.add_mem (Lprev.add_mem hy₁ hy₂) hsum_mem
  neg_mem' := by
    rintro y ⟨r₁, hr₁0, hr₁M, hy₁⟩
    have hex : ∀ v (hv : v ∈ SM), ∃ (b : R) (hb0 : b ≠ 0), 2 * D.normNat b ≤ M ∧
        intMilnorSymbol F (hr₁0 v hv) (hπ_ne v hv) +
          intMilnorSymbol F hb0 (hπ_ne v hv) ∈ eucNormFiltration D (M - 1) := by
      intro v hv
      have hr₁_le := hr₁M v hv
      have hπ_irr : Irreducible (πOf v hv) :=
        ((Ideal.span_singleton_prime (hπ_ne v hv)).mp (hπ_span v hv ▸ v.isPrime)).irreducible
      have hlt₁ : D.normNat (r₁ v hv) < D.normNat (πOf v hv) := by
        rw [hπ_norm v hv]
        omega
      have hnd1 : ¬ πOf v hv ∣ r₁ v hv := not_dvd_of_normNat_lt D (hr₁0 v hv) hlt₁
      obtain ⟨s, t, hst_bez⟩ := D.isCoprime_of_irreducible_of_not_dvd hπ_irr hnd1
      obtain ⟨q, b, hqb, hbM⟩ := D.exists_div_mod_sub_half t (πOf v hv) (hπ_ne v hv)
      rw [hπ_norm v hv] at hbM
      have hdvd_ab1 : πOf v hv ∣ r₁ v hv * b - 1 := by
        have hb_eq : b = t - q * πOf v hv := eq_sub_of_add_eq' hqb.symm
        have h1_eq : (1 : R) = s * πOf v hv + t * r₁ v hv := hst_bez.symm
        refine ⟨-(s + r₁ v hv * q), ?_⟩
        conv_lhs => rw [hb_eq, h1_eq]
        ring
      have hb0 : b ≠ 0 := fun hb0 ↦ by
        rw [hb0, mul_zero, zero_sub] at hdvd_ab1
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one (dvd_neg.mp hdvd_ab1))
      obtain ⟨q', c, hqc, hcM⟩ :=
        D.exists_div_mod_sub_half (r₁ v hv * b) (πOf v hv) (hπ_ne v hv)
      rw [hπ_norm v hv] at hcM
      have hdvd_c1 : πOf v hv ∣ c - 1 := by
        have hdiff_eq : c - 1 = (r₁ v hv * b - 1) - πOf v hv * q' := by
          linear_combination -hqc
        rw [hdiff_eq]
        exact dvd_sub hdvd_ab1 (dvd_mul_right _ _)
      have hc0 : c ≠ 0 := fun hc0 ↦ by
        rw [hc0, zero_sub] at hdvd_c1
        exact hπ_irr.not_isUnit (isUnit_of_dvd_one (dvd_neg.mp hdvd_c1))
      have hadd_sub := symbol_add_sub_rem_mem D hM (hπ_ne v hv) (hr₁0 v hv) hb0 hc0
        (hπ_norm v hv) hr₁_le hbM hcM hqc
      have hc_mem := symbol_mem_of_dvd_sub_one D hM (hπ_ne v hv) hc0 (hπ_norm v hv) hcM hdvd_c1
      have hsum_in := (eucNormFiltration D (M - 1)).add_mem hadd_sub hc_mem
      rw [sub_add_cancel] at hsum_in
      exact ⟨b, hb0, hbM, hsum_in⟩
    let r₂ : ∀ v ∈ SM, R := fun v hv ↦ (hex v hv).choose
    have hr₂0 : ∀ v hv, r₂ v hv ≠ 0 := fun v hv ↦ (hex v hv).choose_spec.choose
    refine ⟨r₂, hr₂0, fun v hv ↦ (hex v hv).choose_spec.choose_spec.1, ?_⟩
    let Lprev := eucNormFiltration D (M - 1)
    have hsum_mem : ∑ v : SM, (intMilnorSymbol F (hr₁0 v.1 v.2) (hπ_ne v.1 v.2) +
        intMilnorSymbol F (hr₂0 v.1 v.2) (hπ_ne v.1 v.2)) ∈ Lprev :=
      Lprev.sum_mem fun v _ ↦ (hex v.1 v.2).choose_spec.choose_spec.2
    have hrew : -y - ∑ v : SM, intMilnorSymbol F (hr₂0 v.1 v.2) (hπ_ne v.1 v.2) =
        -(y - ∑ v : SM, intMilnorSymbol F (hr₁0 v.1 v.2) (hπ_ne v.1 v.2)) -
          ∑ v : SM, (intMilnorSymbol F (hr₁0 v.1 v.2) (hπ_ne v.1 v.2) +
            intMilnorSymbol F (hr₂0 v.1 v.2) (hπ_ne v.1 v.2)) := by
      simp only [Finset.sum_add_distrib]
      abel
    rw [hrew]
    exact Lprev.sub_mem (Lprev.neg_mem hy₁) hsum_mem

/-- **Single-Step Bass--Tate Norm Reduction**: for any `M ≥ 3` and any
`z ∈ eucNormFiltration D M`, if every height-one tame homomorphism vanishes on `z`, then
`z ∈ eucNormFiltration D (M - 1)`. -/
theorem mem_eucNormFiltration_sub_one_of_tame_zero (D : SubUnitEuclideanNorm R F) {M : ℕ}
    (hM : 3 ≤ M) {z : TauCeti.MilnorKGroup F 2} (hz : z ∈ eucNormFiltration D M)
    (htame : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      TauCeti.milnorKTameHom (Localization.AtPrime v.asIdeal) F z = 0) :
    z ∈ eucNormFiltration D (M - 1) := by
  classical
  let SM : Finset (IsDedekindDomain.HeightOneSpectrum R) := (finite_hasNormGen D M).toFinset
  let πOf : ∀ v ∈ SM, R := fun v hv ↦ ((finite_hasNormGen D M).mem_toFinset.mp hv).choose
  have hπ_span : ∀ v (hv : v ∈ SM), v.asIdeal = Ideal.span {πOf v hv} :=
    fun v hv ↦ ((finite_hasNormGen D M).mem_toFinset.mp hv).choose_spec.1
  have hπ_norm : ∀ v (hv : v ∈ SM), D.normNat (πOf v hv) = M :=
    fun v hv ↦ ((finite_hasNormGen D M).mem_toFinset.mp hv).choose_spec.2
  have hπ_ne : ∀ v (hv : v ∈ SM), πOf v hv ≠ 0 := fun v hv h0 ↦ by
    have hn := hπ_norm v hv
    rw [h0, D.normNat_zero] at hn
    omega
  let Lprev := eucNormFiltration D (M - 1)
  let P := cosetRepAddSubgroup D hM SM πOf hπ_span hπ_norm hπ_ne
  have h1M : 2 * D.normNat (1 : R) ≤ M := by
    rw [D.normNat_one]
    omega
  have hLprev_le : Lprev ≤ P := fun y hy ↦
    ⟨fun _ _ ↦ 1, fun _ _ ↦ one_ne_zero, fun _ _ ↦ h1M, by simpa using hy⟩
  have hsingle_SM : ∀ {x : R} (hx0 : x ≠ 0), D.normNat x < M →
      ∀ v₀ (hv₀ : v₀ ∈ SM), intMilnorSymbol F hx0 (hπ_ne v₀ hv₀) ∈ P := by
    intro x hx0 hx_lt v₀ hv₀
    obtain ⟨q, r, hqr, hrM⟩ := D.exists_div_mod_sub_half x (πOf v₀ hv₀) (hπ_ne v₀ hv₀)
    rw [hπ_norm v₀ hv₀] at hrM
    have hlt_x : D.normNat x < D.normNat (πOf v₀ hv₀) := by
      rw [hπ_norm v₀ hv₀]
      exact hx_lt
    have hnd : ¬ πOf v₀ hv₀ ∣ x := not_dvd_of_normNat_lt D hx0 hlt_x
    have hr0 : r ≠ 0 := fun hr0 ↦ by
      rw [hr0, add_zero] at hqr
      exact hnd ⟨q, hqr.trans (mul_comm q (πOf v₀ hv₀))⟩
    have hq_le : D.normNat q ≤ 2 :=
      D.normNat_quot_le_two_of_sub_half hM (hπ_norm v₀ hv₀) (le_of_lt hx_lt) hrM hqr
    have hdiff := symbol_sub_mem_of_quot_rem D hM (hπ_ne v₀ hv₀) hx0 hr0
      (hπ_norm v₀ hv₀) hx_lt (by omega) (by omega) hqr
    let rFam : ∀ v ∈ SM, R := fun v _ ↦ if v = v₀ then r else 1
    have hrFam0 : ∀ v hv, rFam v hv ≠ 0 := fun v _ ↦ by
      dsimp only [rFam]
      split_ifs
      · exact hr0
      · exact one_ne_zero
    have hrFamM : ∀ v hv, 2 * D.normNat (rFam v hv) ≤ M := fun v _ ↦ by
      dsimp only [rFam]
      split_ifs
      · exact hrM
      · exact h1M
    refine ⟨rFam, hrFam0, hrFamM, ?_⟩
    have hsum_eq : ∑ v : SM, intMilnorSymbol F (hrFam0 v.1 v.2) (hπ_ne v.1 v.2) =
        intMilnorSymbol F hr0 (hπ_ne v₀ hv₀) := by
      rw [Finset.sum_eq_single (⟨v₀, hv₀⟩ : SM)]
      · dsimp only [rFam]
        congr 1
        simp
      · intro v _ hne
        have hv_ne : v.1 ≠ v₀ := fun heq ↦ hne (Subtype.ext heq)
        have hval : rFam v.1 v.2 = 1 := by
          dsimp only [rFam]
          simp [hv_ne]
        rw [show intMilnorSymbol F (hrFam0 v.1 v.2) (hπ_ne v.1 v.2) =
          intMilnorSymbol F (one_ne_zero (α := R)) (hπ_ne v.1 v.2) by congr 1,
          intMilnorSymbol_one_left]
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
    rwa [hsum_eq]
  have hsingle_irr : ∀ {x π : R} (hx0 : x ≠ 0) (hπ0 : π ≠ 0),
      D.normNat x < M → Irreducible π → D.normNat π = M → intMilnorSymbol F hx0 hπ0 ∈ P := by
    intro x π hx0 hπ0 hx_lt hπ_i hπM
    have hprime : Prime π := D.prime_of_irreducible hπ_i
    let vπ : IsDedekindDomain.HeightOneSpectrum R :=
      ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ0).mpr hprime,
        Ideal.span_singleton_eq_bot.not.mpr hπ0⟩
    have hvπ : vπ ∈ SM := (finite_hasNormGen D M).mem_toFinset.mpr ⟨π, rfl, hπM⟩
    obtain ⟨u, hu_eq⟩ := Ideal.span_singleton_eq_span_singleton.mp (hπ_span vπ hvπ).symm
    have hπ_eq : π = (u : R) * πOf vπ hvπ := hu_eq.symm.trans (mul_comm _ _)
    have hsym_eq : intMilnorSymbol F hx0 hπ0 =
        intMilnorSymbol F hx0 u.ne_zero + intMilnorSymbol F hx0 (hπ_ne vπ hvπ) := by
      conv_lhs =>
        rw [show intMilnorSymbol F hx0 hπ0 =
          intMilnorSymbol F hx0 (mul_ne_zero u.ne_zero (hπ_ne vπ hvπ)) by congr 1]
      exact intMilnorSymbol_mul_right F hx0 u.ne_zero (hπ_ne vπ hvπ)
    rw [hsym_eq]
    have hu_lt : D.normNat (u : R) < M := by
      rw [D.normNat_units u]
      omega
    exact P.add_mem
      (hLprev_le (intMilnorSymbol_mem_eucNormFiltration D hx0 u.ne_zero (by omega) (by omega)))
      (hsingle_SM hx0 hx_lt vπ hvπ)
  have htwo_irr : ∀ {π₁ π₂ : R} (hπ₁0 : π₁ ≠ 0) (hπ₂0 : π₂ ≠ 0),
      Irreducible π₁ → Irreducible π₂ → D.normNat π₁ = M → D.normNat π₂ = M →
      intMilnorSymbol F hπ₁0 hπ₂0 ∈ P := by
    intro π₁ π₂ hπ₁0 hπ₂0 hi₁ hi₂ hm₁ hm₂
    by_cases hdvd : π₂ ∣ π₁
    · obtain ⟨u_el, rfl⟩ := hdvd
      obtain ⟨u, rfl⟩ : IsUnit u_el :=
        (hi₁.isUnit_or_isUnit rfl).resolve_left hi₂.not_isUnit
      rw [intMilnorSymbol_mul_left F hπ₂0 u.ne_zero hπ₂0, intMilnorSymbol_self F hπ₂0]
      have hneg1_lt : D.normNat (-1 : R) < M := by
        rw [D.normNat_neg_one]
        omega
      have hu_lt : D.normNat (u : R) < M := by
        rw [D.normNat_units u]
        omega
      exact P.add_mem (hsingle_irr _ hπ₂0 hneg1_lt hi₂ hm₂)
        (hsingle_irr u.ne_zero hπ₂0 hu_lt hi₂ hm₂)
    · obtain ⟨q, r, hqr, hrM⟩ := D.exists_div_mod_sub_half π₁ π₂ hπ₂0
      rw [hm₂] at hrM
      have hr0 : r ≠ 0 := fun hr0 ↦ by
        rw [hr0, add_zero] at hqr
        exact hdvd ⟨q, hqr.trans (mul_comm q π₂)⟩
      have hq_le : D.normNat q ≤ 2 :=
        D.normNat_quot_le_two_of_sub_half hM hm₂ (le_of_eq hm₁) hrM hqr
      have hq0 : q ≠ 0 := fun hq0 ↦ by
        rw [hq0, zero_mul, zero_add] at hqr
        rw [hqr] at hm₁
        omega
      have hst := intMilnorSymbol_add_eq_zero F (mul_ne_zero hq0 hπ₂0) hr0 hπ₁0 hqr.symm
      rw [intMilnorSymbol_mul_left F hq0 hπ₂0 hr0, intMilnorSymbol_mul_left F hq0 hπ₂0 hπ₁0,
        intMilnorSymbol_swap F hr0 hπ₂0] at hst
      have hst_neg := neg_eq_zero.mpr hst
      have hπ₂₁ : intMilnorSymbol F hπ₂0 hπ₁0 =
          intMilnorSymbol F hq0 hr0 - intMilnorSymbol F hr0 hπ₂0 -
            intMilnorSymbol F hq0 hπ₁0 + intMilnorSymbol F hr0 hπ₁0 +
            intMilnorSymbol F (neg_ne_zero.mpr (one_ne_zero (α := R))) hπ₁0 := by
        apply eq_of_sub_eq_zero
        abel_nf at hst_neg ⊢
        exact hst_neg
      rw [intMilnorSymbol_swap F hπ₂0 hπ₁0, hπ₂₁]
      have hneg1_lt : D.normNat (-1 : R) < M := by
        rw [D.normNat_neg_one]
        omega
      exact P.neg_mem (P.add_mem (P.add_mem (P.sub_mem (P.sub_mem
        (hLprev_le (intMilnorSymbol_mem_eucNormFiltration D hq0 hr0 (by omega) (by omega)))
        (hsingle_irr hr0 hπ₂0 (by omega) hi₂ hm₂))
        (hsingle_irr hq0 hπ₁0 (by omega) hi₁ hm₁))
        (hsingle_irr hr0 hπ₁0 (by omega) hi₁ hm₁))
        (hsingle_irr _ hπ₁0 hneg1_lt hi₁ hm₁))
  have hfactor_M : ∀ {w : R}, D.normNat w = M → ¬ Irreducible w →
      ∃ (a b : R) (_ : a ≠ 0) (_ : b ≠ 0),
        w = a * b ∧ D.normNat a < M ∧ D.normNat b < M := by
    intro w hwM hni
    have hnu : ¬ IsUnit w := fun hu ↦ by
      have hw1 := D.normNat_eq_one_iff_isUnit.mpr hu
      omega
    rw [irreducible_iff, not_and_or] at hni
    have hfa := hni.resolve_left (not_not.mpr hnu)
    push Not at hfa
    obtain ⟨a, b, rfl, hna, hnb⟩ := hfa
    have ha0 : a ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, D.normNat_zero] at hwM
      omega
    have hb0 : b ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, D.normNat_zero] at hwM
      omega
    have ha_gt1 : 1 < D.normNat a := by
      have := D.one_le_normNat_of_ne_zero ha0
      have := mt D.normNat_eq_one_iff_isUnit.mp hna
      omega
    have hb_gt1 : 1 < D.normNat b := by
      have := D.one_le_normNat_of_ne_zero hb0
      have := mt D.normNat_eq_one_iff_isUnit.mp hnb
      omega
    rw [D.normNat_mul] at hwM
    exact ⟨a, b, ha0, hb0, rfl, by nlinarith, by nlinarith⟩
  have hlt_left_any : ∀ {x y : R} (hx0 : x ≠ 0) (hy0 : y ≠ 0),
      D.normNat x < M → D.normNat y ≤ M → intMilnorSymbol F hx0 hy0 ∈ P := by
    intro x y hx0 hy0 hx_lt hy_le
    rcases lt_or_eq_of_le hy_le with hy_lt | hy_eq
    · exact hLprev_le (intMilnorSymbol_mem_eucNormFiltration D hx0 hy0 (by omega) (by omega))
    · by_cases hy_i : Irreducible y
      · exact hsingle_irr hx0 hy0 hx_lt hy_i hy_eq
      · obtain ⟨b₁, b₂, hb₁0, hb₂0, rfl, hb₁_lt, hb₂_lt⟩ := hfactor_M hy_eq hy_i
        rw [intMilnorSymbol_mul_right F hx0 hb₁0 hb₂0]
        exact P.add_mem
          (hLprev_le (intMilnorSymbol_mem_eucNormFiltration D hx0 hb₁0 (by omega) (by omega)))
          (hLprev_le (intMilnorSymbol_mem_eucNormFiltration D hx0 hb₂0 (by omega) (by omega)))
  have hLM_le_P : eucNormFiltration D M ≤ P := by
    rw [eucNormFiltration_le_iff]
    intro x y hx0 hy0 hx_le hy_le
    rcases lt_or_eq_of_le hx_le with hx_lt | hx_eq
    · exact hlt_left_any hx0 hy0 hx_lt hy_le
    · by_cases hx_i : Irreducible x
      · rcases lt_or_eq_of_le hy_le with hy_lt | hy_eq
        · rw [intMilnorSymbol_swap F hy0 hx0]
          exact P.neg_mem (hsingle_irr hy0 hx0 hy_lt hx_i hx_eq)
        · by_cases hy_i : Irreducible y
          · exact htwo_irr hx0 hy0 hx_i hy_i hx_eq hy_eq
          · obtain ⟨b₁, b₂, hb₁0, hb₂0, rfl, hb₁_lt, hb₂_lt⟩ := hfactor_M hy_eq hy_i
            rw [intMilnorSymbol_mul_right F hx0 hb₁0 hb₂0,
              intMilnorSymbol_swap F hb₁0 hx0, intMilnorSymbol_swap F hb₂0 hx0]
            exact P.add_mem (P.neg_mem (hsingle_irr hb₁0 hx0 hb₁_lt hx_i hx_eq))
              (P.neg_mem (hsingle_irr hb₂0 hx0 hb₂_lt hx_i hx_eq))
      · obtain ⟨a₁, a₂, ha₁0, ha₂0, rfl, ha₁_lt, ha₂_lt⟩ := hfactor_M hx_eq hx_i
        rw [intMilnorSymbol_mul_left F ha₁0 ha₂0 hy0]
        exact P.add_mem (hlt_left_any ha₁0 hy0 ha₁_lt hy_le)
          (hlt_left_any ha₂0 hy0 ha₂_lt hy_le)
  obtain ⟨r, hr0, hrM, hz_sub⟩ := hLM_le_P hz
  have hterm_mem : ∀ v₀ : SM,
      intMilnorSymbol F (hr0 v₀.1 v₀.2) (hπ_ne v₀.1 v₀.2) ∈ Lprev := by
    intro v₀
    let Rv₀ := Localization.AtPrime v₀.1.asIdeal
    have htame_Lprev : ∀ w ∈ Lprev, TauCeti.milnorKTameHom Rv₀ F w = 0 := by
      intro w hw
      refine AddSubgroup.closure_induction
        (p := fun w _ ↦ TauCeti.milnorKTameHom Rv₀ F w = 0) ?_ (map_zero _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
        (fun _ _ h₁ ↦ by rw [map_neg, h₁, neg_zero]) hw
      rintro _ ⟨a, b, ha0, hb0, ha_le, hb_le, rfl⟩
      have hlt_a : D.normNat a < D.normNat (πOf v₀.1 v₀.2) := by
        rw [hπ_norm v₀.1 v₀.2]
        omega
      have hlt_b : D.normNat b < D.normNat (πOf v₀.1 v₀.2) := by
        rw [hπ_norm v₀.1 v₀.2]
        omega
      have ha_not : a ∉ v₀.1.asIdeal := by
        rw [hπ_span v₀.1 v₀.2, Ideal.mem_span_singleton]
        exact not_dvd_of_normNat_lt D ha0 hlt_a
      have hb_not : b ∉ v₀.1.asIdeal := by
        rw [hπ_span v₀.1 v₀.2, Ideal.mem_span_singleton]
        exact not_dvd_of_normNat_lt D hb0 hlt_b
      exact tame_zero_of_not_mem_asIdeal v₀.1 ha0 hb0 ha_not hb_not
    have hsub_tame0 := htame_Lprev _ hz_sub
    rw [map_sub, htame v₀.1, zero_sub, neg_eq_zero, map_sum, Finset.sum_eq_single v₀] at hsub_tame0
    · have hr_le0 := hrM v₀.1 v₀.2
      have hlt_r0 : D.normNat (r v₀.1 v₀.2) < D.normNat (πOf v₀.1 v₀.2) := by
        rw [hπ_norm v₀.1 v₀.2]
        omega
      have hr_not : r v₀.1 v₀.2 ∉ v₀.1.asIdeal := by
        rw [hπ_span v₀.1 v₀.2, Ideal.mem_span_singleton]
        exact not_dvd_of_normNat_lt D (hr0 v₀.1 v₀.2) hlt_r0
      have hmem_v0 := mem_asIdeal_sub_one_of_tame_unit_span v₀.1 (hr0 v₀.1 v₀.2)
        (hπ_ne v₀.1 v₀.2) hr_not (hπ_span v₀.1 v₀.2) hsub_tame0
      rw [hπ_span v₀.1 v₀.2, Ideal.mem_span_singleton] at hmem_v0
      exact symbol_mem_of_dvd_sub_one D hM (hπ_ne v₀.1 v₀.2) (hr0 v₀.1 v₀.2)
        (hπ_norm v₀.1 v₀.2) hr_le0 hmem_v0
    · intro v _ hv_ne
      have hrv_le := hrM v.1 v.2
      have hlt_rv : D.normNat (r v.1 v.2) < D.normNat (πOf v₀.1 v₀.2) := by
        rw [hπ_norm v₀.1 v₀.2]
        omega
      have hr_not : r v.1 v.2 ∉ v₀.1.asIdeal := by
        rw [hπ_span v₀.1 v₀.2, Ideal.mem_span_singleton]
        exact not_dvd_of_normNat_lt D (hr0 v.1 v.2) hlt_rv
      have hπ_not : πOf v.1 v.2 ∉ v₀.1.asIdeal := fun hmem ↦ by
        have hspan_le : v.1.asIdeal ≤ v₀.1.asIdeal := by
          rw [hπ_span v.1 v.2, Ideal.span_singleton_le_iff_mem]
          exact hmem
        exact hv_ne (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext
          (v.1.isMaximal.eq_of_le v₀.1.isPrime.ne_top hspan_le)))
      exact tame_zero_of_not_mem_asIdeal v₀.1 (hr0 v.1 v.2) (hπ_ne v.1 v.2) hr_not hπ_not
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
  let sSum : TauCeti.MilnorKGroup F 2 :=
    ∑ v : SM, intMilnorSymbol F (hr0 v.1 v.2) (hπ_ne v.1 v.2)
  have hsSum_mem : sSum ∈ Lprev := Lprev.sum_mem fun v _ ↦ hterm_mem v
  have hz_sub' : z - sSum ∈ Lprev := hz_sub
  have hz_eq : (z - sSum) + sSum ∈ Lprev := Lprev.add_mem hz_sub' hsSum_mem
  rwa [sub_add_cancel] at hz_eq

end SingleStepReduction

/-! ### Main Bass--Tate Euclidean Finiteness Theorem and Concrete Instantiations -/

section MainEuclideanFiniteness

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- Every element of `K₂ᴹ(F)` vanishing under all height-one tame homomorphisms lies in level `1`
of `eucNormFiltration D`. -/
theorem mem_eucNormFiltration_one_of_tame_zero (D : SubUnitEuclideanNorm R F)
    {z : TauCeti.MilnorKGroup F 2}
    (htame : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      TauCeti.milnorKTameHom (Localization.AtPrime v.asIdeal) F z = 0) :
    z ∈ eucNormFiltration D 1 := by
  have hz_top : z ∈ ⨆ M : ℕ, eucNormFiltration D M := by
    rw [iSup_eucNormFiltration D]
    trivial
  obtain ⟨M, hzM⟩ :=
    (AddSubgroup.mem_iSup_of_directed (eucNormFiltration_mono D).directed_le).mp hz_top
  have hind : ∀ k : ℕ, z ∈ eucNormFiltration D k → z ∈ eucNormFiltration D 1 := by
    intro k
    induction k with
    | zero => exact fun h0 ↦ eucNormFiltration_mono D (by omega) h0
    | succ m ih =>
      intro hm1
      by_cases hm2 : m + 1 ≤ 2
      · have hle2 := eucNormFiltration_mono D hm2 hm1
        rwa [eucNormFiltration_two_eq_one D] at hle2
      · have hm3 : 3 ≤ m + 1 := by omega
        have hstep : z ∈ eucNormFiltration D ((m + 1) - 1) :=
          mem_eucNormFiltration_sub_one_of_tame_zero (M := m + 1) D hm3 hm1 htame
        exact ih hstep
  exact hind M hzM

/-- **Bass--Tate Euclidean Tame-Kernel Theorem**: for any sub-unit Archimedean Euclidean norm
datum `D` on `(R, F)`, `globalTameKernel R F = eucNormFiltration D 1`. -/
theorem globalTameKernel_eq_eucNormFiltration_one (D : SubUnitEuclideanNorm R F) :
    globalTameKernel R F = eucNormFiltration D 1 :=
  le_antisymm
    (fun _ hz ↦ mem_eucNormFiltration_one_of_tame_zero D ((mem_globalTameKernel_iff R F).mp hz))
    (eucNormFiltration_one_le_globalTameKernel D)

/-- **Finiteness of Sub-Unit Archimedean Euclidean Tame Kernels**: `globalTameKernel R F` is
finite whenever `(R, F)` admits a `SubUnitEuclideanNorm`. -/
theorem finite_globalTameKernel (D : SubUnitEuclideanNorm R F) : Finite (globalTameKernel R F) := by
  rw [globalTameKernel_eq_eucNormFiltration_one D]
  exact finite_eucNormFiltration_one D

/-- For any sub-unit Archimedean Euclidean domain, `Nat.card (globalTameKernel R F) ≤ 2`. -/
theorem card_globalTameKernel_le_two (D : SubUnitEuclideanNorm R F) :
    Nat.card (globalTameKernel R F) ≤ 2 := by
  rw [globalTameKernel_eq_eucNormFiltration_one D]
  exact card_eucNormFiltration_one_le_two D

/-- If `4 ∣ Nat.card Rˣ` for a sub-unit Archimedean Euclidean domain, then
`globalTameKernel R F = ⊥`. -/
theorem globalTameKernel_eq_bot_of_four_dvd_card_units (D : SubUnitEuclideanNorm R F)
    (h4 : 4 ∣ Nat.card Rˣ) : globalTameKernel R F = ⊥ := by
  rw [globalTameKernel_eq_eucNormFiltration_one D]
  exact eucNormFiltration_one_eq_bot_of_four_dvd_card_units D h4

end MainEuclideanFiniteness

section ConcreteTameKernels

/-- Sharpness witness on `(ℤ, ℚ)`: `Nat.card (globalTameKernel ℤ ℚ) = 2`. -/
theorem card_globalTameKernel_int : Nat.card (globalTameKernel ℤ ℚ) = 2 := by
  have _ : Finite (globalTameKernel ℤ ℚ) := finite_globalTameKernel subUnitEuclideanNormInt
  have hle2 : Nat.card (globalTameKernel ℤ ℚ) ≤ 2 :=
    card_globalTameKernel_le_two subUnitEuclideanNormInt
  have hne0 : TauCeti.milnorSymbolTwo ℚ (-1) (-1) ≠ 0 := by
    have hfin2 := TauCeti.milnorSymbol_neg_one_ne_zero 2
    rwa [TauCeti.milnorSymbol_fin_two] at hfin2
  have hmem1 : TauCeti.milnorSymbolTwo ℚ (-1) (-1) ∈ globalTameKernel ℤ ℚ := by
    rw [globalTameKernel_eq_eucNormFiltration_one subUnitEuclideanNormInt]
    have hsym_eq : TauCeti.milnorSymbolTwo ℚ (-1) (-1) =
        intMilnorSymbol ℚ (neg_ne_zero.mpr (one_ne_zero (α := ℤ)))
          (neg_ne_zero.mpr (one_ne_zero (α := ℤ))) := by
      rw [intMilnorSymbol_def, intUnit_neg_one]
    rw [hsym_eq]
    exact intMilnorSymbol_mem_eucNormFiltration subUnitEuclideanNormInt _ _ (by decide) (by decide)
  have _ : Nontrivial (globalTameKernel ℤ ℚ) :=
    ⟨⟨⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1), hmem1⟩, 0, fun h ↦ hne0 (congrArg Subtype.val h)⟩⟩
  have hgt1 : 1 < Nat.card (globalTameKernel ℤ ℚ) := Finite.one_lt_card
  omega

/-- **Tate's Theorem for Gaussian Integers**: the global tame kernel of `ℤ[i]` is trivial
(`globalTameKernel GaussianInt (FractionRing GaussianInt) = ⊥`). -/
theorem globalTameKernel_gaussianInt_eq_bot :
    globalTameKernel GaussianInt (FractionRing GaussianInt) = ⊥ :=
  globalTameKernel_eq_bot_of_four_dvd_card_units subUnitEuclideanNormGaussianInt
    (by rw [card_units_gaussianInt])

/-- The global tame kernel of `GaussianInt` is a `Subsingleton`. -/
theorem subsingleton_globalTameKernel_gaussianInt :
    Subsingleton (globalTameKernel GaussianInt (FractionRing GaussianInt)) := by
  rw [globalTameKernel_gaussianInt_eq_bot]
  infer_instance

/-- The global tame kernel of `GaussianInt` has exact cardinality `1`. -/
theorem card_globalTameKernel_gaussianInt :
    Nat.card (globalTameKernel GaussianInt (FractionRing GaussianInt)) = 1 := by
  have _ : Subsingleton (globalTameKernel GaussianInt (FractionRing GaussianInt)) :=
    subsingleton_globalTameKernel_gaussianInt
  exact Nat.card_unique

end ConcreteTameKernels

end PaperLib.NumberTheory.Iwasawa.TameKernelFinite.EuclideanFiniteness
