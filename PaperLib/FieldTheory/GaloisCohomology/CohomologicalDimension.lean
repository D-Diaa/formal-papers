module

public import PaperLib.Algebra.BrauerGroup.Torsion
public import PaperLib.FieldTheory.Galois.PClosedField
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

import PaperLib.FieldTheory.GaloisCohomology.Additive
import PaperLib.FieldTheory.IsRealClosed.ArtinSchreier
import TauCeti.FieldTheory.GaloisCohomology.KummerCoeffProP
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialF2.CyclicTwo
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomFp
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Cohomological Dimension of Fields, Brauer Torsion, and Real Closed Rigidity

For a field $K$ with absolute Galois group $G_K = \mathrm{Gal}(K^{\mathrm{sep}} / K)$
(`TauCeti.AbsoluteGaloisGroup K`, canonically isomorphic to `Field.absoluteGaloisGroup K`), this
module establishes the Galois-cohomological dimension criteria:

1. **Zero cohomological dimension, separably $p$-closed, and separably closed fields**:
   $\mathrm{cd}_p(G_K) = 0$ iff $p \nmid [G_K : U]$ for all open $U \le_o G_K$ iff $p \nmid [L : K]$
   for all finite separable $L / K$; $K$ is separably $p$-closed iff $G_K$ is pro-$p$ iff (for
   prime $p$) $\mathrm{cd}_\ell(G_K) = 0$ for all primes $\ell \ne p$; and $K$ is separably closed
   iff $\mathrm{cd}(G_K) = 0$.
2. **Serre's Brauer criterion for $\mathrm{cd}_\ell(G_K) \le 1$**: for a prime $\ell$ invertible in
   $K$, $\mathrm{cd}_\ell(G_K) \le 1$ iff $H^2_{\mathrm{cont}}(H, (K^{\mathrm{sep}})^\times)[\ell]
   = 0$ for all closed $H \le G_K$ iff $\mathrm{Br}(L)\{\ell\} = \bot$ for all separable algebraic
   extensions $L / K$.
3. **Albert's $p$-torsion theorem in characteristic $p$**: over a perfect field $K$ of prime
   characteristic $p$, $u \mapsto u^p$ is a $G_K$-equivariant automorphism of
   $(K^{\mathrm{sep}})^\times$, multiplication by $p$ is bijective on
   $H^n_{\mathrm{cont}}(G_K, (K^{\mathrm{sep}})^\times)$ for all $n \ge 0$, $x \mapsto x^p$ is
   bijective on $\mathrm{Br}(K)$, and $\mathrm{Br}(K)\{p\} = \bot$.
4. **Real closed fields**: over a real closed field $R$, $\mathrm{cd}_p(G_R) = 0$ for every odd
   prime $p$, whereas $\mathrm{cd}_2(G_R) = \top$ and $\mathrm{cd}(G_R) = \top$.

## Main declarations

* `TauCeti.cohomologicalDimensionAt_eq_zero_iff_not_dvd_index`,
  `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_eq_zero_tfae`,
  `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_eq_zero_iff_forall_isSeparable`:
  open-subgroup and finite-separable-extension characterizations of $\mathrm{cd}_p = 0$.
* `TauCeti.isSepPClosed_iff_isProP_absoluteGaloisGroup`,
  `TauCeti.isProP_iff_forall_prime_ne_cohomologicalDimensionAt_eq_zero`,
  `TauCeti.isSepPClosed_iff_forall_cohomologicalDimensionAt_eq_zero`,
  `TauCeti.cohomologicalDimension_congr`,
  `TauCeti.isSepClosed_iff_cohomologicalDimension_absoluteGaloisGroup_eq_zero`:
  characterizations of `Field.IsSepPClosed` and `IsSepClosed`, and topological-group-isomorphism
  invariance of total cohomological dimension.
* `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_le_one_tfae`,
  `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_le_one_iff_forall_isClosed_H2`,
  `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_le_one_iff_primaryComponent`:
  Serre's Brauer criterion for $\mathrm{cd}_\ell(G_K) \le 1$.
* `TauCeti.unitsCoeffPowEquivOfPerfect`,
  `TauCeti.bijective_nsmul_continuousCohomology_unitsCoeff_of_perfectField`,
  `TauCeti.bijective_pow_brauerGroup_of_perfectField`,
  `TauCeti.brauerPrimaryComponent_eq_bot_of_charP_of_perfectField`:
  Albert's $p$-divisibility and $p$-torsion vanishing theorem in characteristic $p$.
* `TauCeti.cohomologicalDimensionAt_absoluteGaloisGroup_of_isRealClosed_of_ne_two`,
  `TauCeti.cohomologicalDimensionAt_two_absoluteGaloisGroup_of_isRealClosed`,
  `TauCeti.cohomologicalDimension_absoluteGaloisGroup_of_isRealClosed`:
  cohomological dimension of real closed fields and nontrivial witnesses on $\mathbb{C}$,
  $\mathbb{R}$, and $\mathbb{Z}/p\mathbb{Z}$.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology IntermediateField

universe u v

/-! ### 1. Zero Cohomological Dimension, Separably $p$-Closed Fields, and Separably Closed Fields -/

section ZeroCohomologicalDimension

/-- If $p \nmid [G : U]$ for every open subgroup $U$ of a profinite group $G$ ($p$ prime), then
$\mathrm{cd}_p(G) = 0$ in every coefficient universe `v`. -/
theorem cohomologicalDimensionAt_eq_zero_of_forall_not_dvd_index {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (h : ∀ U : OpenSubgroup G, ¬ p ∣ U.toSubgroup.index) :
    cohomologicalDimensionAt.{v} p G = 0 := by
  have hbot : IsClosed ((⊥ : Subgroup G) : Set G) :=
    Subgroup.coe_bot (G := G) ▸ isClosed_singleton
  have hle :
      cohomologicalDimensionAt.{v} p G ≤ cohomologicalDimensionAt.{v} p (⊥ : Subgroup G) :=
    cohomologicalDimensionAt_le_of_isClosed_of_forall_not_dvd_index Fact.out hbot fun V _ ↦ h V
  have h0 : cohomologicalDimensionAt.{v} p (⊥ : Subgroup G) = 0 := by
    rw [cohomologicalDimensionAt_eq_zero_iff]
    intro M _ _ _ _ _ _ i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    infer_instance
  exact nonpos_iff_eq_zero.mp (hle.trans_eq h0)

/-- For a profinite group $G$ and a prime $p$, $\mathrm{cd}_p(G) = 0$ if and only if
$p \nmid [G : U]$ for every open subgroup $U \le_o G$. -/
theorem cohomologicalDimensionAt_eq_zero_iff_not_dvd_index {p : ℕ} [Fact p.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] :
    cohomologicalDimensionAt.{u} p G = 0 ↔
      ∀ U : OpenSubgroup G, ¬ p ∣ U.toSubgroup.index := by
  refine ⟨fun hcd U ↦ ?_, cohomologicalDimensionAt_eq_zero_of_forall_not_dvd_index⟩
  obtain ⟨P, hP⟩ := exists_isProPSylow p G
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isClosed.isCompact
  have : TotallyDisconnectedSpace P := Subtype.totallyDisconnectedSpace
  have hPcd : cohomologicalDimensionAt.{u} p P ≤ (0 : ℕ) :=
    (hP.cohomologicalDimensionAt_eq.symm.trans hcd).le
  have : Subsingleton (cohomFp p P 1) :=
    (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 0).mp hPcd
  have hrk : topologicalGeneratorRank P = 0 :=
    hP.isProP.rank_cohomFp_one.symm.trans (rank_subsingleton' (ZMod p) (cohomFp p P 1))
  have : Subsingleton P := (topologicalGeneratorRank_eq_zero_iff (G := P)).mp hrk
  exact hP.not_dvd_index_of_le U (Subgroup.eq_bot_of_subsingleton P ▸ bot_le)

/-- The condition $p \nmid [G_K : U]$ for all open subgroups $U \le_o G_K$ is equivalent to
$p \nmid [E : K]$ for all finite intermediate extensions $E$ of $K^{\mathrm{sep}} / K$. -/
theorem forall_openSubgroup_not_dvd_index_iff_intermediateField {p : ℕ} (K : Type u) [Field K] :
    (∀ U : OpenSubgroup (AbsoluteGaloisGroup K), ¬ p ∣ U.toSubgroup.index) ↔
      ∀ E : IntermediateField K (SeparableClosure K), FiniteDimensional K E →
        ¬ p ∣ Module.finrank K E := by
  constructor
  · intro h E _
    have hU := h (galoisSubgroup K E E.val)
    rwa [galoisSubgroup_index K E E.val] at hU
  · intro h U
    let E : IntermediateField K (SeparableClosure K) := fixedField U.toSubgroup
    have hU : U.toSubgroup = E.fixingSubgroup := toSubgroup_eq_fixingSubgroup_of_fixedField_eq rfl
    have hidx : U.toSubgroup.index = Module.finrank K E := by
      rw [hU, ← finrank_eq_fixingSubgroup_index]
    exact hidx ▸ h E inferInstance

/-- Having prime-to-$p$ degree on all finite intermediate fields of $K^{\mathrm{sep}} / K$ is
equivalent to having prime-to-$p$ degree on all same-universe finite separable extensions
$L / K$. -/
theorem forall_intermediateField_not_dvd_finrank_iff_forall_isSeparable {p : ℕ} (K : Type u)
    [Field K] :
    (∀ E : IntermediateField K (SeparableClosure K), FiniteDimensional K E →
        ¬ p ∣ Module.finrank K E) ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L],
        ¬ p ∣ Module.finrank K L := by
  constructor
  · intro h L _ _ _ _
    let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
    let e : L ≃ₐ[K] σ.fieldRange := AlgEquiv.ofInjectiveField σ
    have : FiniteDimensional K σ.fieldRange := Module.Finite.equiv e.toLinearEquiv
    rw [e.toLinearEquiv.finrank_eq]
    exact h σ.fieldRange inferInstance
  · intro h E _
    have : Algebra.IsSeparable K E :=
      Algebra.isSeparable_tower_bot_of_isSeparable K E (SeparableClosure K)
    exact h E

/-- For a field $K$ and a prime $p$, $\mathrm{cd}_p(G_K) = 0$ if and only if $p \nmid [G_K : U]$
for every open subgroup $U \le_o G_K$. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_zero_iff_not_dvd_index (K : Type u)
    [Field K] (p : ℕ) [Fact p.Prime] :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) = 0 ↔
      ∀ U : OpenSubgroup (AbsoluteGaloisGroup K), ¬ p ∣ U.toSubgroup.index :=
  cohomologicalDimensionAt_eq_zero_iff_not_dvd_index

/-- For a field $K$ and a prime $p$, $\mathrm{cd}_p(G_K) = 0$ if and only if $p \nmid [E : K]$
for every finite intermediate field $E$ of $K^{\mathrm{sep}} / K$. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_zero_iff_intermediateField (K : Type u)
    [Field K] (p : ℕ) [Fact p.Prime] :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) = 0 ↔
      ∀ E : IntermediateField K (SeparableClosure K), FiniteDimensional K E →
        ¬ p ∣ Module.finrank K E :=
  cohomologicalDimensionAt_eq_zero_iff_not_dvd_index.trans
    (forall_openSubgroup_not_dvd_index_iff_intermediateField K)

/-- For a field $K$ and a prime $p$, $\mathrm{cd}_p(G_K) = 0$ if and only if $p \nmid [L : K]$
for every finite separable extension $L / K$. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_zero_iff_forall_isSeparable (K : Type u)
    [Field K] (p : ℕ) [Fact p.Prime] :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) = 0 ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L],
        ¬ p ∣ Module.finrank K L :=
  (cohomologicalDimensionAt_absoluteGaloisGroup_eq_zero_iff_intermediateField K p).trans
    (forall_intermediateField_not_dvd_finrank_iff_forall_isSeparable K)

/-- Companion characterization of $\mathrm{cd}_p(\mathrm{Gal}(\overline{K}/K)) = 0$ on
`Field.absoluteGaloisGroup K`. -/
theorem cohomologicalDimensionAt_fieldAbsoluteGaloisGroup_eq_zero_iff_forall_isSeparable
    (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] :
    cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup K) = 0 ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L],
        ¬ p ∣ Module.finrank K L := by
  rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv K)]
  exact cohomologicalDimensionAt_absoluteGaloisGroup_eq_zero_iff_forall_isSeparable K p

/-- Four-way `List.TFAE` for $\mathrm{cd}_p(G_K) = 0$ over a field $K$ and prime $p$:
1. $\mathrm{cd}_p(G_K) = 0$;
2. $p \nmid [G_K : U]$ for every open subgroup $U \le_o G_K$;
3. $p \nmid [E : K]$ for every finite intermediate field $E$ of $K^{\mathrm{sep}} / K$;
4. $p \nmid [L : K]$ for every same-universe finite separable extension $L / K$. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_zero_tfae (K : Type u) [Field K] (p : ℕ)
    [Fact p.Prime] :
    List.TFAE [
      cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) = 0,
      ∀ U : OpenSubgroup (AbsoluteGaloisGroup K), ¬ p ∣ U.toSubgroup.index,
      ∀ E : IntermediateField K (SeparableClosure K), FiniteDimensional K E →
        ¬ p ∣ Module.finrank K E,
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L],
        ¬ p ∣ Module.finrank K L ] := by
  tfae_have 1 ↔ 2 := cohomologicalDimensionAt_absoluteGaloisGroup_eq_zero_iff_not_dvd_index K p
  tfae_have 2 ↔ 3 := forall_openSubgroup_not_dvd_index_iff_intermediateField K
  tfae_have 3 ↔ 4 := forall_intermediateField_not_dvd_finrank_iff_forall_isSeparable K
  tfae_finish

/-! ### Separably $p$-closed fields and pro-$p$ absolute Galois groups -/

/-- A field $K$ is separably $p$-closed (`Field.IsSepPClosed p K`) if and only if its absolute
Galois group `AbsoluteGaloisGroup K` is a pro-$p$ group (`IsProP p`). -/
theorem isSepPClosed_iff_isProP_absoluteGaloisGroup (p : ℕ) (K : Type u) [Field K] :
    Field.IsSepPClosed p K ↔ IsProP p (AbsoluteGaloisGroup K) := by
  rw [Field.isSepPClosed_iff_open_normal, isProP_iff]
  exact ⟨fun h U ↦ h U.toSubgroup U.isOpen,
    fun h H _ hopen ↦ h ⟨⟨H, hopen⟩, inferInstance⟩⟩

/-- A field $K$ is separably $p$-closed if and only if `Field.absoluteGaloisGroup K` is a pro-$p$
group. -/
theorem isSepPClosed_iff_isProP_fieldAbsoluteGaloisGroup (p : ℕ) (K : Type u) [Field K] :
    Field.IsSepPClosed p K ↔ IsProP p (Field.absoluteGaloisGroup K) :=
  (isSepPClosed_iff_isProP_absoluteGaloisGroup p K).trans
    (isProP_congr (absoluteGaloisGroupRestrictEquiv K)).symm

/-- For a prime $p$, a compact topological group $G$ is pro-$p$ if and only if for every prime
$\ell \ne p$ and every open subgroup $U \le_o G$, $\ell \nmid [G : U]$. -/
theorem isProP_iff_forall_prime_ne_not_dvd_index {p : ℕ} [hp : Fact p.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    IsProP p G ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
        ∀ U : OpenSubgroup G, ¬ ℓ ∣ U.toSubgroup.index := by
  rw [isProP_iff]
  constructor
  · intro hG ℓ hℓ hℓp U hdvd
    have : Finite (G ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let N : OpenNormalSubgroup G :=
      { toSubgroup := U.toSubgroup.normalCore
        isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
          (Subgroup.normalCore_isClosed _ U.isClosed) }
    have : Finite (G ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG N)
    rw [← Subgroup.index_eq_card] at hk
    have hdvdN : U.toSubgroup.index ∣ N.toSubgroup.index :=
      Subgroup.index_dvd_of_le (Subgroup.normalCore_le _)
    have hℓ_pow : ℓ ∣ p ^ k := hk ▸ hdvd.trans hdvdN
    exact hℓp ((hp.out.dvd_iff_eq hℓ.ne_one).mp (hℓ.dvd_of_dvd_pow hℓ_pow)).symm
  · intro h U
    have : Finite (G ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    rw [IsPGroup.iff_card]
    refine ⟨(Nat.card (G ⧸ U.toSubgroup)).primeFactorsList.length,
      Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {ℓ} hℓ hdvd ↦ ?_⟩
    by_contra hℓp
    rw [← Subgroup.index_eq_card] at hdvd
    exact h ℓ hℓ hℓp U.toOpenSubgroup hdvd

/-- For a prime $p$, a profinite group $G$ is pro-$p$ if and only if $\mathrm{cd}_\ell(G) = 0$
for every prime $\ell \ne p$. -/
theorem isProP_iff_forall_prime_ne_cohomologicalDimensionAt_eq_zero {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] :
    IsProP p G ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → cohomologicalDimensionAt.{u} ℓ G = 0 := by
  rw [isProP_iff_forall_prime_ne_not_dvd_index (p := p) (G := G)]
  refine forall_congr' fun ℓ ↦ imp_congr_right fun hℓ ↦ imp_congr_right fun _ ↦ ?_
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact cohomologicalDimensionAt_eq_zero_iff_not_dvd_index.symm

/-- For a prime $p$, a field $K$ is separably $p$-closed if and only if
$\mathrm{cd}_\ell(G_K) = 0$ for every prime $\ell \ne p$. -/
theorem isSepPClosed_iff_forall_cohomologicalDimensionAt_eq_zero {p : ℕ} [Fact p.Prime]
    (K : Type u) [Field K] :
    Field.IsSepPClosed p K ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
        cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) = 0 :=
  (isSepPClosed_iff_isProP_absoluteGaloisGroup p K).trans
    isProP_iff_forall_prime_ne_cohomologicalDimensionAt_eq_zero

/-- Companion characterization of `Field.IsSepPClosed p K` via `Field.absoluteGaloisGroup K`. -/
theorem isSepPClosed_iff_forall_fieldCohomologicalDimensionAt_eq_zero {p : ℕ} [Fact p.Prime]
    (K : Type u) [Field K] :
    Field.IsSepPClosed p K ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
        cohomologicalDimensionAt.{u} ℓ (Field.absoluteGaloisGroup K) = 0 :=
  (isSepPClosed_iff_isProP_fieldAbsoluteGaloisGroup p K).trans
    isProP_iff_forall_prime_ne_cohomologicalDimensionAt_eq_zero

/-- Three-way `List.TFAE` for separably $p$-closed fields ($p$ prime):
1. `Field.IsSepPClosed p K`;
2. `IsProP p (AbsoluteGaloisGroup K)`;
3. $\mathrm{cd}_\ell(G_K) = 0$ for every prime $\ell \ne p$. -/
theorem isSepPClosed_tfae {p : ℕ} [Fact p.Prime] (K : Type u) [Field K] :
    List.TFAE [
      Field.IsSepPClosed p K,
      IsProP p (AbsoluteGaloisGroup K),
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
        cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) = 0 ] := by
  tfae_have 1 ↔ 2 := isSepPClosed_iff_isProP_absoluteGaloisGroup p K
  tfae_have 2 ↔ 3 := isProP_iff_forall_prime_ne_cohomologicalDimensionAt_eq_zero
  tfae_finish

/-! ### Separably closed fields and total cohomological dimension zero -/

/-- For any topological group $G$, $\mathrm{cd}(G) = 0$ if and only if $\mathrm{cd}_p(G) = 0$
for every prime $p$. -/
@[simp]
theorem cohomologicalDimension_eq_zero_iff_forall_prime (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    cohomologicalDimension.{v} G = 0 ↔
      ∀ p : ℕ, p.Prime → cohomologicalDimensionAt.{v} p G = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, cohomologicalDimension_le_iff]
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  rw [← cohomologicalDimensionAt_le_iff p G 0, Nat.cast_zero, nonpos_iff_eq_zero]

/-- Total cohomological dimension is invariant under topological group isomorphisms. -/
theorem cohomologicalDimension_congr {G H : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) :
    cohomologicalDimension.{v} G = cohomologicalDimension.{v} H := by
  have hle : ∀ {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (f : A ≃ₜ* B),
      cohomologicalDimension.{v} A ≤ cohomologicalDimension.{v} B := by
    intro A B _ _ _ _ _ _ f
    induction hcd : cohomologicalDimension.{v} B using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      exact (cohomologicalDimension_le_iff A n).mpr fun q hq ↦
        (((cohomologicalDimension_le_iff B n).mp hcd.le) q hq).of_continuousMulEquiv f
  exact (hle e).antisymm (hle e.symm)

/-- For a profinite group $G$, $\mathrm{cd}(G) = 0$ if and only if $G$ is trivial. -/
theorem cohomologicalDimension_eq_zero_iff_subsingleton {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    cohomologicalDimension.{u} G = 0 ↔ Subsingleton G := by
  rw [cohomologicalDimension_eq_zero_iff_forall_prime]
  constructor
  · intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hpro2 : IsProP 2 G :=
      (isProP_iff_forall_prime_ne_cohomologicalDimensionAt_eq_zero (p := 2) (G := G)).mpr
        fun ℓ hℓ _ ↦ h ℓ hℓ
    have hpro3 : IsProP 3 G :=
      (isProP_iff_forall_prime_ne_cohomologicalDimensionAt_eq_zero (p := 3) (G := G)).mpr
        fun ℓ hℓ _ ↦ h ℓ hℓ
    exact hpro2.subsingleton_of_ne hpro3 (by decide)
  · intro _ p _
    rw [cohomologicalDimensionAt_eq_zero_iff]
    intro M _ _ _ _ _ _ i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    infer_instance

/-- A field $K$ is separably closed if and only if `AbsoluteGaloisGroup K` is trivial. -/
theorem isSepClosed_iff_subsingleton_absoluteGaloisGroup (K : Type u) [Field K] :
    IsSepClosed K ↔ Subsingleton (AbsoluteGaloisGroup K) := by
  constructor
  · intro _
    infer_instance
  · intro _
    refine (IsSepClosed.separableClosure_eq_bot_iff K (AlgebraicClosure K)).mp ?_
    rw [eq_bot_iff]
    intro x hx
    let y : SeparableClosure K := ⟨x, hx⟩
    have hfix : ∀ σ : AbsoluteGaloisGroup K, σ y = y := fun σ ↦ by
      rw [Subsingleton.elim σ 1, AlgEquiv.one_apply]
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hfix
    exact IntermediateField.mem_bot.mpr ⟨a, congrArg Subtype.val ha⟩

/-- A field $K$ is separably closed if and only if $\mathrm{cd}(G_K) = 0$. -/
theorem isSepClosed_iff_cohomologicalDimension_absoluteGaloisGroup_eq_zero (K : Type u)
    [Field K] :
    IsSepClosed K ↔ cohomologicalDimension.{u} (AbsoluteGaloisGroup K) = 0 :=
  (isSepClosed_iff_subsingleton_absoluteGaloisGroup K).trans
    cohomologicalDimension_eq_zero_iff_subsingleton.symm

/-- Companion characterization of `IsSepClosed K` via `Field.absoluteGaloisGroup K`. -/
theorem isSepClosed_iff_cohomologicalDimension_fieldAbsoluteGaloisGroup_eq_zero (K : Type u)
    [Field K] :
    IsSepClosed K ↔ cohomologicalDimension.{u} (Field.absoluteGaloisGroup K) = 0 := by
  rw [cohomologicalDimension_congr (absoluteGaloisGroupRestrictEquiv K)]
  exact isSepClosed_iff_cohomologicalDimension_absoluteGaloisGroup_eq_zero K

/-- A field $K$ is separably closed if and only if $\mathrm{cd}_p(G_K) = 0$ for every prime $p$. -/
theorem isSepClosed_iff_forall_prime_cohomologicalDimensionAt_eq_zero (K : Type u) [Field K] :
    IsSepClosed K ↔
      ∀ p : ℕ, p.Prime → cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) = 0 :=
  (isSepClosed_iff_cohomologicalDimension_absoluteGaloisGroup_eq_zero K).trans
    (cohomologicalDimension_eq_zero_iff_forall_prime (AbsoluteGaloisGroup K))

/-- Four-way `List.TFAE` for separably closed fields:
1. `IsSepClosed K`;
2. `Subsingleton (AbsoluteGaloisGroup K)`;
3. `cohomologicalDimension.{u} (AbsoluteGaloisGroup K) = 0`;
4. `∀ p : ℕ, p.Prime → cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) = 0`. -/
theorem isSepClosed_absoluteGaloisGroup_tfae (K : Type u) [Field K] :
    List.TFAE [
      IsSepClosed K,
      Subsingleton (AbsoluteGaloisGroup K),
      cohomologicalDimension.{u} (AbsoluteGaloisGroup K) = 0,
      ∀ p : ℕ, p.Prime → cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) = 0 ] := by
  tfae_have 1 ↔ 2 := isSepClosed_iff_subsingleton_absoluteGaloisGroup K
  tfae_have 2 ↔ 3 := cohomologicalDimension_eq_zero_iff_subsingleton.symm
  tfae_have 3 ↔ 4 := cohomologicalDimension_eq_zero_iff_forall_prime (AbsoluteGaloisGroup K)
  tfae_finish

end ZeroCohomologicalDimension

/-! ### 2. Serre's Brauer Criterion for $\mathrm{cd}_\ell(G_K) \le 1$ -/

section SerreBrauerCriterion

private lemma brauerPrimaryComponent_eq_bot_of_cd_le_one {K : Type u} [Field K] {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : K))
    (hcd : cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) ≤ 1)
    (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L] :
    BrauerGroup.primaryComponent L ℓ = ⊥ := by
  have : LocallyCompactSpace (AbsoluteGaloisGroup L) :=
    locallyCompactSpace_gal L (SeparableClosure L)
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have hclosed : IsClosed (σ.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup K)) :=
    IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic σ.fieldRange
  have hcdL : cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup L) ≤ 1 := by
    rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupEquivFixingSubgroup K L σ)]
    exact (cohomologicalDimensionAt_le_of_isClosed hclosed).trans hcd
  have hcdL' : CohomologicalDimensionLE.{u} ℓ (AbsoluteGaloisGroup L) 1 :=
    (cohomologicalDimensionAt_le_iff ℓ (AbsoluteGaloisGroup L) 1).mp hcdL
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨k, hk⟩ := BrauerGroup.mem_primaryComponent_iff.mp hx
  have hℓL : IsUnit ((ℓ ^ k : ℕ) : L) := by
    have h1 : IsUnit (ℓ : L) := by simpa only [map_natCast] using hℓ.map (algebraMap K L)
    simpa only [Nat.cast_pow] using h1.pow k
  have hA : IsAddPGroup ℓ (KummerCoeff L (ℓ ^ k)) :=
    IsAddPGroup.of_card (natCard_kummerCoeff hℓL)
  have : Subsingleton (H2 (AbsoluteGaloisGroup L) (KummerCoeff L (ℓ ^ k))) :=
    hcdL'.subsingleton_H2 (KummerCoeff L (ℓ ^ k)) hA
  have : Subsingleton (continuousCohomology 2 (ClassFieldTheory.muNRep (ℓ ^ k) L)) :=
    (ClassFieldTheory.muNRepH2Equiv (ℓ ^ k) L).toEquiv.symm.subsingleton
  have : Subsingleton (BrauerGroup.torsion L (ℓ ^ k)) :=
    (ClassFieldTheory.torsionMulEquivH2MuN L hℓL).toEquiv.subsingleton
  have hx' : (⟨x, BrauerGroup.mem_torsion_iff.mpr hk⟩ : BrauerGroup.torsion L (ℓ ^ k)) = 1 :=
    Subsingleton.elim _ _
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx')

private lemma eq_zero_of_nsmul_H2_of_intermediateField_brauer {K : Type u} [Field K] {ℓ : ℕ}
    (hBr : ∀ E : IntermediateField K (SeparableClosure K),
      BrauerGroup.primaryComponent E ℓ = ⊥)
    (H : Subgroup (AbsoluteGaloisGroup K)) (hH : IsClosed (H : Set (AbsoluteGaloisGroup K)))
    (x : H2 H (UnitsCoeff K)) (hx : ℓ • x = 0) : x = 0 := by
  let E : IntermediateField K (SeparableClosure K) := fixedField H
  have hHE : E.val.fieldRange.fixingSubgroup = H := by
    rw [IntermediateField.fieldRange_val]
    exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩
  let φ0 : AbsoluteGaloisGroup E ≃ₜ* ↥E.val.fieldRange.fixingSubgroup :=
    absoluteGaloisGroupEquivFixingSubgroup K E E.val
  let eCoeff : UnitsCoeff K ≃+ UnitsCoeff E :=
    { toFun := unitsCoeffMap K E E.val
      invFun := unitsCoeffMapSymm K E E.val
      left_inv := unitsCoeffMapSymm_unitsCoeffMap K E E.val
      right_inv := unitsCoeffMap_unitsCoeffMapSymm K E E.val
      map_add' := map_add _ }
  let e1 :
      H2 ↥E.val.fieldRange.fixingSubgroup (UnitsCoeff K) ≃+
        H2 (AbsoluteGaloisGroup E) (UnitsCoeff E) :=
    explicitMap2Equiv ↥E.val.fieldRange.fixingSubgroup (UnitsCoeff K)
      (AbsoluteGaloisGroup E) (UnitsCoeff E) φ0 eCoeff
      continuous_of_discreteTopology continuous_of_discreteTopology
      (unitsCoeffMap_smul K E E.val)
  let e0 : H2 H (UnitsCoeff K) ≃+ H2 ↥E.val.fieldRange.fixingSubgroup (UnitsCoeff K) :=
    hHE ▸ AddEquiv.refl _
  let eBr : H2 H (UnitsCoeff K) ≃+ Additive (BrauerGroup.{u, u} E) :=
    (e0.trans e1).trans (brauerExplicitH2Equiv E).symm
  have hpow : (eBr x).toMul ^ (ℓ ^ 1) = 1 := by
    rw [pow_one, ← ofMul_eq_zero, ofMul_pow, ofMul_toMul, ← map_nsmul, hx, map_zero]
  have hmem : (eBr x).toMul ∈ BrauerGroup.primaryComponent E ℓ :=
    BrauerGroup.mem_primaryComponent_iff.mpr ⟨1, hpow⟩
  rw [hBr E, Subgroup.mem_bot] at hmem
  have heBr0 : eBr x = 0 := Additive.toMul.injective (hmem.trans toMul_zero.symm)
  exact (map_eq_zero_iff eBr eBr.injective).mp heBr0

private lemma cd_le_one_of_forall_isClosed_H2 {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K))
    (h2 : ∀ H : Subgroup (AbsoluteGaloisGroup K), IsClosed (H : Set (AbsoluteGaloisGroup K)) →
      ∀ x : H2 H (UnitsCoeff K), ℓ • x = 0 → x = 0) :
    cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) ≤ 1 := by
  have : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
    locallyCompactSpace_gal K (SeparableClosure K)
  obtain ⟨P, hP⟩ := exists_isProPSylow ℓ (AbsoluteGaloisGroup K)
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isClosed.isCompact
  have : LocallyCompactSpace P := hP.isClosed.locallyCompactSpace
  rw [hP.cohomologicalDimensionAt_eq]
  refine mod_cast (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 1).mpr ?_
  refine (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
    (KummerCoeff K ℓ) (natCard_kummerCoeff hℓ)
    (smul_kummerCoeff_eq_self_of_isProP hℓ hP.isProP) 2).mp ?_
  have : Subsingleton (H2 P (KummerCoeff K ℓ)) := by
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    let f := explicitCoeff2 P (KummerCoeff K ℓ)
      ((kummerShortExact K ℓ hℓ).restrict P).inclDistribMulActionHom
      continuous_of_discreteTopology
    have hf : Function.Injective f :=
      explicitCoeff2_kummerShortExact_restrict_incl_injective K hℓ P hP.isClosed
    have htor : ℓ • f y = 0 :=
      (mem_range_explicitCoeff2_kummerShortExact_restrict_incl_iff K hℓ P (f y)).mp ⟨y, rfl⟩
    exact hf ((h2 P hP.isClosed (f y) htor).trans (map_zero f).symm)
  exact (explicitH2AddEquivContinuousCohomology P (KummerCoeff K ℓ)).symm.injective.subsingleton

/-- **Serre's Brauer criterion (`List.TFAE`)**: for a field $K$ and a prime $\ell$ invertible in
$K$, the following are equivalent:
1. $\mathrm{cd}_\ell(G_K) \le 1$;
2. for every closed subgroup $H \le G_K$, `H2 H (UnitsCoeff K)` has trivial $\ell$-torsion;
3. for every intermediate field $E$ of $K^{\mathrm{sep}} / K$, $\mathrm{Br}(E)\{\ell\} = \bot$;
4. for every separable algebraic extension $L / K$ in `Type u`, $\mathrm{Br}(L)\{\ell\} = \bot$. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_tfae {K : Type u} [Field K] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    List.TFAE [
      cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) ≤ 1,
      ∀ H : Subgroup (AbsoluteGaloisGroup K), IsClosed (H : Set (AbsoluteGaloisGroup K)) →
        ∀ x : H2 H (UnitsCoeff K), ℓ • x = 0 → x = 0,
      ∀ E : IntermediateField K (SeparableClosure K), BrauerGroup.primaryComponent E ℓ = ⊥,
      ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L],
        BrauerGroup.primaryComponent L ℓ = ⊥ ] := by
  tfae_have 1 → 4 := fun hcd L _ _ _ ↦ brauerPrimaryComponent_eq_bot_of_cd_le_one hℓ hcd L
  tfae_have 4 → 3 := fun h E ↦ by
    have : Algebra.IsSeparable K E :=
      Algebra.isSeparable_tower_bot_of_isSeparable K E (SeparableClosure K)
    exact h E
  tfae_have 3 → 2 := eq_zero_of_nsmul_H2_of_intermediateField_brauer
  tfae_have 2 → 1 := cd_le_one_of_forall_isClosed_H2 hℓ
  tfae_finish

/-- For a prime $\ell$ invertible in $K$, $\mathrm{cd}_\ell(G_K) \le 1$ if and only if the
$\ell$-torsion of $H^2_{\mathrm{cont}}(H, (K^{\mathrm{sep}})^\times)$ vanishes for every closed
subgroup $H \le G_K$. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_iff_forall_isClosed_H2 {K : Type u}
    [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) ≤ 1 ↔
      ∀ H : Subgroup (AbsoluteGaloisGroup K), IsClosed (H : Set (AbsoluteGaloisGroup K)) →
        ∀ x : H2 H (UnitsCoeff K), ℓ • x = 0 → x = 0 :=
  (cohomologicalDimensionAt_absoluteGaloisGroup_le_one_tfae hℓ).out 1 2

/-- For a prime $\ell$ invertible in $K$, $\mathrm{cd}_\ell(G_K) \le 1$ if and only if
$\mathrm{Br}(E)\{\ell\} = \bot$ for every intermediate field $E$ of $K^{\mathrm{sep}} / K$. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_iff_intermediateField_brauer
    {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) ≤ 1 ↔
      ∀ E : IntermediateField K (SeparableClosure K), BrauerGroup.primaryComponent E ℓ = ⊥ :=
  (cohomologicalDimensionAt_absoluteGaloisGroup_le_one_tfae hℓ).out 1 3

/-- **Serre's Brauer criterion**: for a prime $\ell$ invertible in $K$,
$\mathrm{cd}_\ell(G_K) \le 1$ if and only if $\mathrm{Br}(L)\{\ell\} = \bot$ for every
separable algebraic extension $L / K$ in `Type u`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_iff_primaryComponent
    {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup K) ≤ 1 ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L],
        BrauerGroup.primaryComponent L ℓ = ⊥ :=
  (cohomologicalDimensionAt_absoluteGaloisGroup_le_one_tfae hℓ).out 1 4

/-- Companion form of Serre's Brauer criterion on `Field.absoluteGaloisGroup K`. -/
theorem cohomologicalDimensionAt_fieldAbsoluteGaloisGroup_le_one_iff_primaryComponent
    {K : Type u} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    cohomologicalDimensionAt.{u} ℓ (Field.absoluteGaloisGroup K) ≤ 1 ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L],
        BrauerGroup.primaryComponent L ℓ = ⊥ := by
  rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv K)]
  exact cohomologicalDimensionAt_absoluteGaloisGroup_le_one_iff_primaryComponent hℓ

end SerreBrauerCriterion

/-! ### 3. Albert's $p$-Torsion Theorem for Perfect Fields of Characteristic $p$ -/

section AlbertPerfectCharP

/-- Over a perfect field $K$ of prime characteristic $p$, raising to the $p$-th power defines an
additive automorphism of `UnitsCoeff K` ($(K^{\mathrm{sep}})^\times$ written additively). -/
def unitsCoeffPowEquivOfPerfect (K : Type u) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    [PerfectField K] :
    UnitsCoeff K ≃+ UnitsCoeff K :=
  have : CharP (SeparableClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective p
  have : ExpChar (SeparableClosure K) p := ExpChar.prime hp.out
  have : PerfectField (SeparableClosure K) := Algebra.IsAlgebraic.perfectField K
  (Units.mapEquiv (frobeniusEquiv (SeparableClosure K) p).toMulEquiv).toAdditive

/-- Evaluating `unitsCoeffPowEquivOfPerfect` agrees with `unitsCoeffPow K p` (`x ↦ p • x`). -/
@[simp, grind =]
theorem unitsCoeffPowEquivOfPerfect_apply (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K] (x : UnitsCoeff K) :
    unitsCoeffPowEquivOfPerfect K p x = unitsCoeffPow K p x := by
  refine Additive.toMul.injective ?_
  rw [toMul_unitsCoeffPow]
  ext
  simp [unitsCoeffPowEquivOfPerfect, frobenius_def]

/-- Over a perfect field $K$ of prime characteristic $p$, the $p$-th power map
`unitsCoeffPow K p : UnitsCoeff K →+ UnitsCoeff K` on $(K^{\mathrm{sep}})^\times$ is bijective. -/
theorem bijective_unitsCoeffPow_of_perfectField (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K] :
    Function.Bijective (unitsCoeffPow K p) := by
  have heq : ⇑(unitsCoeffPow K p) = ⇑(unitsCoeffPowEquivOfPerfect K p) :=
    funext fun x ↦ (unitsCoeffPowEquivOfPerfect_apply K p x).symm
  rw [heq]
  exact (unitsCoeffPowEquivOfPerfect K p).bijective

/-- `unitsCoeffPowEquivOfPerfect` is $G_K$-equivariant. -/
theorem unitsCoeffPowEquivOfPerfect_smul (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K] (g : AbsoluteGaloisGroup K) (x : UnitsCoeff K) :
    unitsCoeffPowEquivOfPerfect K p (g • x) = g • unitsCoeffPowEquivOfPerfect K p x := by
  simp only [unitsCoeffPowEquivOfPerfect_apply, unitsCoeffPow_equivariant]

/-- The inverse of `unitsCoeffPowEquivOfPerfect` is also $G_K$-equivariant. -/
@[simp, grind =]
theorem unitsCoeffPowEquivOfPerfect_symm_smul (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K] (g : AbsoluteGaloisGroup K) (x : UnitsCoeff K) :
    (unitsCoeffPowEquivOfPerfect K p).symm (g • x) =
      g • (unitsCoeffPowEquivOfPerfect K p).symm x := by
  apply (unitsCoeffPowEquivOfPerfect K p).injective
  rw [AddEquiv.apply_symm_apply, unitsCoeffPowEquivOfPerfect_smul, AddEquiv.apply_symm_apply]

/-- Over a perfect field $K$ of prime characteristic $p$, scalar multiplication by $p$ on canonical
continuous Galois cohomology $H^n_{\mathrm{cont}}(G_K, (K^{\mathrm{sep}})^\times)$ is bijective
in every degree $n \ge 0$. -/
theorem bijective_nsmul_continuousCohomology_unitsCoeff_of_perfectField (K : Type u) [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K] (n : ℕ) :
    Function.Bijective (fun x : continuousCohomology n
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K)) ↦ p • x) := by
  let e : UnitsCoeff K ≃ₗ[ℤ] UnitsCoeff K :=
    (unitsCoeffPowEquivOfPerfect K p).toIntLinearEquiv
  have he : ∀ (g : AbsoluteGaloisGroup K) (x : UnitsCoeff K), e (g • x) = g • e x :=
    unitsCoeffPowEquivOfPerfect_smul K p
  let isoObj : ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K) ≅
      ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K) :=
    ofDiscreteModuleIso e he
  have : IsIso (ContinuousCohomology.coeffMap isoObj.hom n) :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ (AbsoluteGaloisGroup K) n).map_isIso
      isoObj.hom
  have hbij_map : Function.Bijective (ContinuousCohomology.coeffMap isoObj.hom n).hom :=
    ConcreteCategory.bijective_of_isIso (ContinuousCohomology.coeffMap isoObj.hom n)
  let nsmulHom : ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K) ⟶
      ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K) :=
    ofDiscreteModuleMap (nsmulAddMonoidHom p : UnitsCoeff K →+ UnitsCoeff K).toIntLinearMap
      (fun (g : AbsoluteGaloisGroup K) (m : UnitsCoeff K) ↦ smul_comm p g m)
  have hhom : isoObj.hom = nsmulHom := by
    dsimp only [isoObj, nsmulHom]
    rw [ofDiscreteModuleIso_hom]
    have he_eq : e.toLinearMap =
        (nsmulAddMonoidHom p : UnitsCoeff K →+ UnitsCoeff K).toIntLinearMap :=
      LinearMap.ext fun x ↦ by
        change unitsCoeffPowEquivOfPerfect K p x = p • x
        rw [unitsCoeffPowEquivOfPerfect_apply, unitsCoeffPow_eq_nsmul]
    congr 1
  have hfun : ⇑(ContinuousCohomology.coeffMap nsmulHom n).hom = fun x ↦ p • x := by
    dsimp only [nsmulHom]
    rw [ContinuousCohomology.coeffMap_nsmulAddMonoidHom]
    funext x
    simp [TopModuleCat.hom_nsmul, TopModuleCat.hom_id]
  rwa [hhom, hfun] at hbij_map

/-- Over a perfect field $K$ of prime characteristic $p$, scalar multiplication by $p$ on explicit
degree-$2$ Galois cohomology `H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)` is bijective. -/
theorem bijective_nsmul_H2_unitsCoeff_of_perfectField (K : Type u) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectField K] :
    Function.Bijective (fun x : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K) ↦ p • x) := by
  have : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
    locallyCompactSpace_gal K (SeparableClosure K)
  let e := explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K) (UnitsCoeff K)
  have hcomp : (fun x : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K) ↦ p • x) =
      ⇑e.symm ∘ (fun y ↦ p • y) ∘ ⇑e := by
    funext x
    change p • x = e.symm (p • e x)
    rw [map_nsmul, e.symm_apply_apply]
  rw [hcomp]
  exact e.symm.bijective.comp
    ((bijective_nsmul_continuousCohomology_unitsCoeff_of_perfectField K p 2).comp e.bijective)

/-- Over a perfect field $K$ of prime characteristic $p$, scalar multiplication by $p$ on the
cohomological Brauer group `ClassFieldTheory.Br K` is bijective. -/
theorem bijective_nsmul_Br_of_perfectField (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K] :
    Function.Bijective (fun x : ClassFieldTheory.Br K ↦ p • x) := by
  let e := ClassFieldTheory.unitsRepH2Equiv K
  have hcomp :
      (fun x : ClassFieldTheory.Br K ↦ p • x) = ⇑e ∘ (fun y ↦ p • y) ∘ ⇑e.symm := by
    funext x
    exact ((e.toAddMonoidHom.map_nsmul p (e.symm x)).trans
      (congrArg (p • ·) (e.apply_symm_apply x))).symm
  rw [hcomp]
  exact e.bijective.comp ((bijective_nsmul_H2_unitsCoeff_of_perfectField K p).comp e.symm.bijective)

/-- Over a perfect field $K$ of prime characteristic $p$, the $p$-th power map $x \mapsto x^p$ on
`BrauerGroup K` is bijective. -/
theorem bijective_pow_brauerGroup_of_perfectField (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K] :
    Function.Bijective (fun x : BrauerGroup.{u, u} K ↦ x ^ p) := by
  let e := ClassFieldTheory.brauerGroupEquivBr K
  have hcomp : (fun x : BrauerGroup.{u, u} K ↦ x ^ p) =
      ⇑Additive.toMul ∘ ⇑e.symm ∘ (fun y ↦ p • y) ∘ ⇑e ∘ ⇑Additive.ofMul := by
    funext x
    change x ^ p = (e.symm (p • e (Additive.ofMul x))).toMul
    rw [← map_nsmul, e.symm_apply_apply, ← ofMul_pow, toMul_ofMul]
  rw [hcomp]
  exact Additive.toMul.bijective.comp <| e.symm.bijective.comp <|
    (bijective_nsmul_Br_of_perfectField K p).comp (e.bijective.comp Additive.ofMul.bijective)

/-- Over a perfect field $K$ of prime characteristic $p$, every $p^k$-torsion subgroup
`BrauerGroup.torsion K (p ^ k)` vanishes. -/
@[simp, grind =]
theorem brauerTorsion_pow_eq_bot_of_charP_of_perfectField (K : Type u) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectField K] (k : ℕ) :
    BrauerGroup.torsion K (p ^ k) = ⊥ := by
  have hinj : Function.Injective (fun x : BrauerGroup.{u, u} K ↦ x ^ p) :=
    (bijective_pow_brauerGroup_of_perfectField K p).injective
  have hinj_iter :
      ∀ m : ℕ, Function.Injective (fun x : BrauerGroup.{u, u} K ↦ x ^ p ^ m) := by
    intro m
    induction m with
    | zero =>
      intro a b hab
      simpa only [pow_zero, pow_one] using hab
    | succ m ih =>
      have hfn : (fun x : BrauerGroup.{u, u} K ↦ x ^ p ^ (m + 1)) =
          (fun x ↦ x ^ p) ∘ fun x ↦ x ^ p ^ m := by
        funext x
        rw [pow_succ, pow_mul, Function.comp_apply]
      rw [hfn]
      exact hinj.comp ih
  rw [eq_bot_iff]
  intro x hx
  have h1 : x ^ p ^ k = (1 : BrauerGroup.{u, u} K) ^ p ^ k := by
    rw [BrauerGroup.mem_torsion_iff.mp hx, one_pow]
  exact Subgroup.mem_bot.mpr (hinj_iter k h1)

/-- **Albert's $p$-torsion theorem for perfect fields**: over a perfect field $K$ of prime
characteristic $p$, the $p$-primary component $\mathrm{Br}(K)\{p\}$ of the Brauer group vanishes. -/
@[simp, grind =]
theorem brauerPrimaryComponent_eq_bot_of_charP_of_perfectField (K : Type u) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectField K] :
    BrauerGroup.primaryComponent K p = ⊥ := by
  rw [BrauerGroup.primaryComponent_def]
  exact iSup_eq_bot.mpr (brauerTorsion_pow_eq_bot_of_charP_of_perfectField K p)

end AlbertPerfectCharP

/-! ### 4. Real Closed Fields and Nontrivial Witnesses -/

section RealClosedDimension

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass continuousSMul_trivialFp

private lemma natCard_absoluteGaloisGroup_of_isRealClosed (R : Type u) [Field R] [IsRealClosed R] :
    Nat.card (AbsoluteGaloisGroup R) = 2 := by
  rw [← Nat.card_congr (absoluteGaloisGroupRestrictEquiv R).toEquiv]
  exact IsRealClosed.card_algEquiv_of_isAlgClosed (R := R) (C := AlgebraicClosure R)

/-- Over a real closed field $R$, the $p$-cohomological dimension $\mathrm{cd}_p(G_R)$ vanishes
for every odd prime $p$ ($p \ne 2$). -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_of_isRealClosed_of_ne_two (R : Type u)
    [Field R] [IsRealClosed R] {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    cohomologicalDimensionAt.{v} p (AbsoluteGaloisGroup R) = 0 := by
  have hcard : Nat.card (AbsoluteGaloisGroup R) = 2 :=
    natCard_absoluteGaloisGroup_of_isRealClosed R
  have : Finite (AbsoluteGaloisGroup R) := Nat.finite_of_card_ne_zero (by omega)
  refine cohomologicalDimensionAt_eq_zero_of_forall_not_dvd_index fun U hdvd ↦ ?_
  have hdvd2 : U.toSubgroup.index ∣ 2 := hcard ▸ Subgroup.index_dvd_card U.toSubgroup
  exact hp2 ((Nat.prime_two.dvd_iff_eq hp.out.ne_one).mp (hdvd.trans hdvd2)).symm

/-- Companion odd-prime vanishing on `Field.absoluteGaloisGroup R` for a real closed field $R$. -/
theorem cohomologicalDimensionAt_fieldAbsoluteGaloisGroup_of_isRealClosed_of_ne_two (R : Type u)
    [Field R] [IsRealClosed R] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    cohomologicalDimensionAt.{v} p (Field.absoluteGaloisGroup R) = 0 := by
  rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv R)]
  exact cohomologicalDimensionAt_absoluteGaloisGroup_of_isRealClosed_of_ne_two R hp2

/-- Over a real closed field $R$, the $2$-cohomological dimension of $G_R$ is infinite
($\mathrm{cd}_2(G_R) = \top$). -/
@[simp]
theorem cohomologicalDimensionAt_two_absoluteGaloisGroup_of_isRealClosed (R : Type u) [Field R]
    [IsRealClosed R] :
    cohomologicalDimensionAt.{u} 2 (AbsoluteGaloisGroup R) = ⊤ := by
  have hcard : Nat.card (AbsoluteGaloisGroup R) = 2 :=
    natCard_absoluteGaloisGroup_of_isRealClosed R
  have : Finite (AbsoluteGaloisGroup R) := Nat.finite_of_card_ne_zero (by omega)
  have : T2Space (AbsoluteGaloisGroup R) := krullTopology_t2
  have : DiscreteTopology (AbsoluteGaloisGroup R) := Finite.instDiscreteTopology
  refine ENat.eq_top_iff_forall_ge.mpr fun n ↦ ?_
  have hnontriv_F2 : Nontrivial (cohomF2 (AbsoluteGaloisGroup R) n) :=
    (cyclicTwoCohomLinearEquiv (AbsoluteGaloisGroup R) hcard n).toEquiv.symm.nontrivial
  have hnontriv_disc : Nontrivial
      (continuousCohomology n (ofDiscreteModule ℤ (AbsoluteGaloisGroup R)
        (trivialF2 (AbsoluteGaloisGroup R)).V)) := by
    rw [ofDiscreteModule_trivialF2]
    exact hnontriv_F2
  have hnontriv_Fp : Nontrivial (cohomFp 2 (AbsoluteGaloisGroup R) n) := by
    have : Nontrivial
        (continuousCohomology n
          (ofDiscreteModule ℤ (AbsoluteGaloisGroup R)
            (trivialFp 2 (AbsoluteGaloisGroup R)).V)) := by
      let eV : (trivialF2 (AbsoluteGaloisGroup R)).V ≃+ (trivialFp 2 (AbsoluteGaloisGroup R)).V :=
        (trivialF2Equiv (AbsoluteGaloisGroup R)).trans
          (trivialFpEquiv 2 (AbsoluteGaloisGroup R)).symm.toAddEquiv
      have heV : ∀ (g : AbsoluteGaloisGroup R) (x : (trivialF2 (AbsoluteGaloisGroup R)).V),
          eV (g • x) = g • eV x := fun _ _ ↦ by simp
      have hbij := ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
        (R := ℤ) (ContinuousMulEquiv.refl (AbsoluteGaloisGroup R))
        eV.toIntLinearEquiv heV n
      exact (Equiv.ofBijective _ hbij).symm.nontrivial
    exact (nontrivial_continuousCohomology_ofDiscreteModule_iff
      (trivialFp 2 (AbsoluteGaloisGroup R)) n).mp this
  exact le_cohomologicalDimensionAt_of_nontrivial_cohomFp hnontriv_Fp

/-- Companion infinite $2$-cohomological dimension on `Field.absoluteGaloisGroup R` for a real
closed field $R$. -/
@[simp]
theorem cohomologicalDimensionAt_two_fieldAbsoluteGaloisGroup_of_isRealClosed (R : Type u)
    [Field R] [IsRealClosed R] :
    cohomologicalDimensionAt.{u} 2 (Field.absoluteGaloisGroup R) = ⊤ := by
  rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv R)]
  exact cohomologicalDimensionAt_two_absoluteGaloisGroup_of_isRealClosed R

/-- Over a real closed field $R$, the total cohomological dimension of $G_R$ is infinite
($\mathrm{cd}(G_R) = \top$). -/
@[simp]
theorem cohomologicalDimension_absoluteGaloisGroup_of_isRealClosed (R : Type u) [Field R]
    [IsRealClosed R] :
    cohomologicalDimension.{u} (AbsoluteGaloisGroup R) = ⊤ :=
  eq_top_iff.mpr <|
    (cohomologicalDimensionAt_two_absoluteGaloisGroup_of_isRealClosed R).symm.le.trans
      (cohomologicalDimensionAt_le_cohomologicalDimension 2 (AbsoluteGaloisGroup R) Nat.prime_two)

/-- Companion infinite total cohomological dimension on `Field.absoluteGaloisGroup R` for a real
closed field $R$. -/
@[simp]
theorem cohomologicalDimension_fieldAbsoluteGaloisGroup_of_isRealClosed (R : Type u) [Field R]
    [IsRealClosed R] :
    cohomologicalDimension.{u} (Field.absoluteGaloisGroup R) = ⊤ := by
  rw [cohomologicalDimension_congr (absoluteGaloisGroupRestrictEquiv R)]
  exact cohomologicalDimension_absoluteGaloisGroup_of_isRealClosed R

/-! ### Concrete `[Nontrivial]` witnesses -/

/-- Active `[Nontrivial]` witness on $\mathbb{C}$: $\mathrm{cd}(G_{\mathbb{C}}) = 0$. -/
@[simp]
theorem cohomologicalDimension_complex :
    cohomologicalDimension.{0} (AbsoluteGaloisGroup ℂ) = 0 :=
  (isSepClosed_iff_cohomologicalDimension_absoluteGaloisGroup_eq_zero ℂ).mp inferInstance

/-- Active `[Nontrivial]` witness on $\mathbb{R}$ at $p = 2$:
$\mathrm{cd}_2(G_{\mathbb{R}}) = \top$. -/
theorem cohomologicalDimensionAt_two_real :
    cohomologicalDimensionAt.{0} 2 (AbsoluteGaloisGroup ℝ) = ⊤ :=
  cohomologicalDimensionAt_two_absoluteGaloisGroup_of_isRealClosed ℝ

/-- Active `[Nontrivial]` witness on $\mathbb{R}$ at the odd prime $p = 3$:
$\mathrm{cd}_3(G_{\mathbb{R}}) = 0$. -/
@[simp]
theorem cohomologicalDimensionAt_three_real :
    cohomologicalDimensionAt.{0} 3 (AbsoluteGaloisGroup ℝ) = 0 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  cohomologicalDimensionAt_absoluteGaloisGroup_of_isRealClosed_of_ne_two ℝ (by decide)

/-- Active `[Nontrivial]` witness on $\mathbb{R}$: $\mathrm{cd}(G_{\mathbb{R}}) = \top$. -/
theorem cohomologicalDimension_real :
    cohomologicalDimension.{0} (AbsoluteGaloisGroup ℝ) = ⊤ :=
  cohomologicalDimension_absoluteGaloisGroup_of_isRealClosed ℝ

/-- Active `[Nontrivial]` witness for Albert's $p$-torsion theorem on $\mathbb{F}_p$:
$\mathrm{Br}(\mathbb{F}_p)\{p\} = \bot$ for every prime $p$. -/
theorem brauerPrimaryComponent_zmod_self (p : ℕ) [Fact p.Prime] :
    BrauerGroup.primaryComponent (ZMod p) p = ⊥ :=
  brauerPrimaryComponent_eq_bot_of_charP_of_perfectField (ZMod p) p

end RealClosedDimension

end TauCeti
