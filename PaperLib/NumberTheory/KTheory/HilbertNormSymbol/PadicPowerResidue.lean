module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.NumberTheory.HilbertSymbol.Henselian
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.NumberTheory.HilbertSymbol.Henselian
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.RootsOfUnity.Henselian
public import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
public import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Tame $p$-adic Power Residue Symbols, Hensel Lifting, and Local Nondegeneracy

For a rational prime $p$ and a nonzero exponent $m \mid p - 1$, $\mathbb{Q}_p$ contains the full
group $\mu_m(\mathbb{Q}_p)$ of $m$-th roots of unity via Hensel's lemma over $\mathbb{Z}_p$.
Following J. Milnor (*Introduction to Algebraic K-Theory*, Princeton University Press, 1971, §11)
and C. C. Moore (*Publications Mathématiques de l'IHÉS* 35, 1968, 5–70, §2), we establish:

1. **Hensel Power Lifting and $\mu_m(\mathbb{Q}_p) \simeq \mu_m(\mathbb{Z}/p\mathbb{Z})$**:
   `exists_pow_eq_padicIntUnits_iff`, `padicRootsOfUnityEquiv`, `card_rootsOfUnity_padic`, and
   `card_rootsOfUnity_padic_eq_iff`.
2. **The $m$-th $p$-adic Hilbert Norm Residue Symbol and $K_2^{\mathrm{M}}(\mathbb{Q}_p)$**:
   `padicTameZMod`, `padicHilbertNormSymbol`, `isSteinbergSymbol_padicHilbertNormSymbol`,
   `padicHilbertK2Hom`, and `padicHilbertK2Hom_surjective`.
3. **Full Local Nondegeneracy and Kummer Power-Class Pairing**:
   `padicHilbertNormSymbol_eq_one_forall_iff_exists_pow`,
   `padicHilbertNormSymbol_eq_one_forall_left_iff_exists_pow`, `padicHilbertPowerPairing`, and
   `padicHilbertPowerPairing_injective`.
4. **Quadratic Compatibility ($m = 2$), Concrete Witnesses, and Sharpness**:
   `padicHilbertNormSymbol_two_eq_hilbertSymbol`, concrete witnesses at $(p, m) = (5, 4)$,
   $(7, 3)$, $(3, 2)$, and sharpness `subsingleton_rootsOfUnity_three_padic_five` at $(5, 3)$.

## References

- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies, No. 72,
  Princeton University Press, 1971, §11.
- C. C. Moore, Group extensions of $p$-adic and adelic linear groups, *Publications Mathématiques
  de l'IHÉS* 35 (1968), 5–70, §2.
-/

@[expose] public section

namespace NumberTheory.KTheory.PadicPowerResidue

/-! ### Section 1: Hensel Power Lifting and Roots of Unity in $\mathbb{Z}_p$ and $\mathbb{Q}_p$ -/

section HenselAndRootsOfUnity

/-- Every divisor $m$ of $p - 1$ for a prime $p$ is coprime to $p$
(`\label{lem:ppr-tame-invertibility}`). -/
theorem coprime_of_dvd_pred (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ∣ p - 1) :
    Nat.Coprime m p := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcp : Nat.Coprime (p - 1) p := by
    simpa using (Nat.coprime_self_sub_left hp).mpr (Nat.coprime_one_left p)
  exact hcp.coprime_dvd_left hm

/-- A divisor $m$ of $p - 1$ for a prime $p$ is not divisible by $p$
(`\label{lem:ppr-tame-invertibility}`). -/
theorem not_dvd_of_dvd_pred (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ∣ p - 1) :
    ¬ p ∣ m := by
  intro hpm
  have h1 : p ∣ 1 := by
    rw [← (coprime_of_dvd_pred p hm).gcd_eq_one]
    exact Nat.dvd_gcd hpm (dvd_refl p)
  exact (Fact.out : p.Prime).not_dvd_one h1

/-- If $m \mid p - 1$, then $(m : \mathbb{Z}/p\mathbb{Z}) \neq 0$
(`\label{lem:ppr-tame-invertibility}`). -/
theorem zmod_natCast_ne_zero_of_dvd_pred (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ∣ p - 1) :
    (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact not_dvd_of_dvd_pred p hm

/-- Every divisor $m$ of $p - 1$ has $p$-adic norm $1$ in $\mathbb{Z}_p$
(`\label{lem:ppr-tame-invertibility}`). -/
theorem norm_natCast_padicInt_eq_one (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ∣ p - 1) :
    ‖(m : ℤ_[p])‖ = 1 :=
  PadicInt.norm_natCast_eq_one_iff.mpr (coprime_of_dvd_pred p hm).symm

/-- Every divisor $m$ of $p - 1$ is a unit in $\mathbb{Z}_p$
(`\label{lem:ppr-tame-invertibility}`). -/
theorem isUnit_natCast_padicInt (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ∣ p - 1) :
    IsUnit (m : ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr (norm_natCast_padicInt_eq_one p hm)

/-- Compatibility of `PadicInt.residueField` with `IsLocalRing.residue` and `PadicInt.toZMod`
(`\label{lem:ppr-tame-invertibility}`). -/
theorem residueField_residue_eq_toZMod (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.residueField (IsLocalRing.residue ℤ_[p] x) = PadicInt.toZMod x :=
  rfl

/-- Compatibility of `PadicInt.residueField` on unit reductions from $\mathbb{Z}_p^\times$ to
$(\mathbb{Z}/p\mathbb{Z})^\times$ (`\label{lem:ppr-tame-invertibility}`). -/
theorem unitsMap_residueField_residue (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    Units.map (PadicInt.residueField (p := p)).toMonoidHom
      (Units.map (IsLocalRing.residue ℤ_[p] : ℤ_[p] →* IsLocalRing.ResidueField ℤ_[p]) u) =
      Units.map (PadicInt.toZMod (p := p)).toMonoidHom u :=
  Units.ext rfl

private lemma card_zmod_units (p : ℕ) [Fact p.Prime] :
    Nat.card (ZMod p)ˣ = p - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime)]

private lemma div_pos_of_dvd_pred (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ∣ p - 1) :
    0 < (p - 1) / m := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  obtain ⟨q, hq⟩ := hm
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp at hq
    omega
  · rw [hq, Nat.mul_div_cancel_left q hm_pos]
    by_contra hq0
    have hq_eq : q = 0 := by omega
    rw [hq_eq, mul_zero] at hq
    omega

private lemma exists_cyclic_generator_zmodUnits (p : ℕ) [Fact p.Prime] :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 ∧ ∀ x : (ZMod p)ˣ, ∃ k : ℤ, g ^ k = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr (fun x _ ↦ hg x)
  have hord : orderOf g = p - 1 := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, card_zmod_units]
  exact ⟨g, hord, fun x ↦ Subgroup.mem_zpowers_iff.mp (hg x)⟩

/-- **Euler's $m$-th power criterion in $(\mathbb{Z}/p\mathbb{Z})^\times$**
(`\label{thm:ppr-hensel-power-lift}`): for $m \mid p - 1$, a unit
$\bar{u} \in (\mathbb{Z}/p\mathbb{Z})^\times$ is an $m$-th power if and only if
$\bar{u}^{(p - 1)/m} = 1$. -/
theorem exists_pow_eq_zmodUnits_iff_pow_div_eq_one (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hm : m ∣ p - 1) (u : (ZMod p)ˣ) :
    (∃ c : (ZMod p)ˣ, c ^ m = u) ↔ u ^ ((p - 1) / m) = 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [← pow_mul, Nat.mul_div_cancel' hm]
    exact ZMod.units_pow_card_sub_one_eq_one p c
  · intro hpow
    obtain ⟨g, hord, hgen⟩ := exists_cyclic_generator_zmodUnits p
    obtain ⟨k, rfl⟩ := hgen u
    have hgk : g ^ (k * ((p - 1) / m : ℕ)) = 1 := by
      rw [zpow_mul, zpow_natCast]
      exact hpow
    have hdvd_ord : (orderOf g : ℤ) ∣ k * ((p - 1) / m : ℕ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hgk
    rw [hord] at hdvd_ord
    have hq_ne : (((p - 1) / m : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (div_pos_of_dvd_pred p hm).ne'
    have hmk_int : (m : ℤ) * ((p - 1) / m : ℕ) ∣ k * ((p - 1) / m : ℕ) := by
      have hp_eq : ((m * ((p - 1) / m) : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) :=
        congrArg Nat.cast (Nat.mul_div_cancel' hm)
      rw [Nat.cast_mul] at hp_eq
      rwa [hp_eq]
    obtain ⟨r, hr⟩ := Int.dvd_of_mul_dvd_mul_right hq_ne hmk_int
    refine ⟨g ^ r, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm r (m : ℤ), ← hr]

/-- **Hensel $m$-th power lifting criterion on $\mathbb{Z}_p^\times$ (coprime exponent)**
(`\label{thm:ppr-hensel-power-lift}`): when $p \nmid m$, a $p$-adic unit $u \in \mathbb{Z}_p^\times$
is an $m$-th power in $\mathbb{Z}_p^\times$ if and only if its mod-$p$ reduction is an $m$-th
power in $(\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem exists_pow_eq_padicIntUnits_iff_of_not_dvd (p : ℕ) [Fact p.Prime] {m : ℕ}
    (hmp : ¬ p ∣ m) (u : ℤ_[p]ˣ) :
    (∃ v : ℤ_[p]ˣ, v ^ m = u) ↔
      ∃ c : (ZMod p)ˣ, c ^ m = Units.map (PadicInt.toZMod (p := p)).toMonoidHom u := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hmp (dvd_zero p)
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨Units.map (PadicInt.toZMod (p := p)).toMonoidHom v, (map_pow _ v m).symm⟩
  · rintro ⟨c, hc⟩
    let c₀ : (IsLocalRing.ResidueField ℤ_[p])ˣ :=
      Units.map (PadicInt.residueField (p := p)).symm.toMonoidHom c
    obtain ⟨x₀, hx₀_res⟩ := IsLocalRing.residue_surjective (c₀ : IsLocalRing.ResidueField ℤ_[p])
    have hx₀_unit : IsUnit x₀ :=
      (IsLocalRing.residue_ne_zero_iff_isUnit x₀).mp (hx₀_res.symm ▸ c₀.ne_zero)
    have hres_pow : IsLocalRing.residue ℤ_[p] x₀ ^ m = IsLocalRing.residue ℤ_[p] (u : ℤ_[p]) := by
      apply (PadicInt.residueField (p := p)).injective
      rw [map_pow, hx₀_res, residueField_residue_eq_toZMod]
      have hc₀ : PadicInt.residueField (p := p) (c₀ : IsLocalRing.ResidueField ℤ_[p]) =
          (c : ZMod p) := (PadicInt.residueField (p := p)).apply_symm_apply (c : ZMod p)
      rw [hc₀]
      exact congrArg Units.val hc
    have hm_unit : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_natCast_iff.mpr hmp
    obtain ⟨x, hx_pow, -⟩ :=
      TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq hm_unit hx₀_unit hres_pow
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hx_mul : x * x ^ k = (u : ℤ_[p]) := by
      rw [← pow_succ', hx_pow]
    have hx_unit : IsUnit x :=
      isUnit_of_mul_isUnit_left (y := x ^ k) (hx_mul ▸ u.isUnit)
    refine ⟨hx_unit.unit, Units.ext ?_⟩
    simpa [IsUnit.unit_spec] using hx_pow

/-- **Hensel $m$-th power lifting criterion on $\mathbb{Z}_p^\times$**
(`\label{thm:ppr-hensel-power-lift}`): for $m \mid p - 1$, a $p$-adic unit
$u \in \mathbb{Z}_p^\times$ is an $m$-th power in $\mathbb{Z}_p^\times$ if and only if its mod-$p$
reduction is an $m$-th power in $(\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem exists_pow_eq_padicIntUnits_iff (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hm : m ∣ p - 1) (u : ℤ_[p]ˣ) :
    (∃ v : ℤ_[p]ˣ, v ^ m = u) ↔
      ∃ c : (ZMod p)ˣ, c ^ m = Units.map (PadicInt.toZMod (p := p)).toMonoidHom u :=
  exists_pow_eq_padicIntUnits_iff_of_not_dvd p (not_dvd_of_dvd_pred p hm) u

/-- Multiplicative isomorphism $\mu_m(\mathrm{ResidueField}(\mathbb{Z}_p)) \simeq_*
\mu_m(\mathbb{Z}/p\mathbb{Z})$ induced by `PadicInt.residueField`
(`\label{def:ppr-roots-equiv}`). -/
noncomputable def rootsOfUnityZModEquivResidueField (p : ℕ) [Fact p.Prime] (m : ℕ) :
    rootsOfUnity m (IsLocalRing.ResidueField ℤ_[p]) ≃* rootsOfUnity m (ZMod p) :=
  MulEquiv.restrictRootsOfUnity (PadicInt.residueField (p := p)).toMulEquiv m

/-- Unfolding theorem for `rootsOfUnityZModEquivResidueField`
(`\label{def:ppr-roots-equiv}`). -/
theorem rootsOfUnityZModEquivResidueField_def (p : ℕ) [Fact p.Prime] (m : ℕ) :
    rootsOfUnityZModEquivResidueField p m =
      MulEquiv.restrictRootsOfUnity (PadicInt.residueField (p := p)).toMulEquiv m :=
  rfl

/-- Evaluation of `rootsOfUnityZModEquivResidueField` in $\mathbb{Z}/p\mathbb{Z}$
(`\label{def:ppr-roots-equiv}`). -/
@[simp]
theorem coe_rootsOfUnityZModEquivResidueField (p : ℕ) [Fact p.Prime] (m : ℕ)
    (ζ : rootsOfUnity m (IsLocalRing.ResidueField ℤ_[p])) :
    ((rootsOfUnityZModEquivResidueField p m ζ : (ZMod p)ˣ) : ZMod p) =
      PadicInt.residueField ((ζ : (IsLocalRing.ResidueField ℤ_[p])ˣ) :
        IsLocalRing.ResidueField ℤ_[p]) :=
  rfl

/-- Hensel isomorphism $\mu_m(\mathbb{Q}_p) \simeq_* \mu_m(\mathbb{Z}/p\mathbb{Z})$ for any nonzero
exponent $m$ not divisible by $p$, routing through $\mu_m(\mathbb{Z}_p) \simeq_*
\mu_m(\mathbb{Q}_p)$ (`\label{def:ppr-roots-equiv}`). -/
noncomputable def padicRootsOfUnityEquivOfNotDvd (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hmp : ¬ p ∣ m) :
    rootsOfUnity m ℚ_[p] ≃* rootsOfUnity m (ZMod p) :=
  ((TauCeti.rootsOfUnityMulEquiv ℤ_[p] ℚ_[p] m).symm.trans
    (TauCeti.rootsOfUnityEquivResidueField (PadicInt.isUnit_natCast_iff.mpr hmp))).trans
    (rootsOfUnityZModEquivResidueField p m)

/-- Unfolding theorem for `padicRootsOfUnityEquivOfNotDvd` (`\label{def:ppr-roots-equiv}`). -/
theorem padicRootsOfUnityEquivOfNotDvd_def (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hmp : ¬ p ∣ m) :
    padicRootsOfUnityEquivOfNotDvd p m hmp =
      ((TauCeti.rootsOfUnityMulEquiv ℤ_[p] ℚ_[p] m).symm.trans
        (TauCeti.rootsOfUnityEquivResidueField (PadicInt.isUnit_natCast_iff.mpr hmp))).trans
        (rootsOfUnityZModEquivResidueField p m) :=
  rfl

/-- **Canonical Hensel--Teichmüller isomorphism on $m$-th roots of unity**
(`\label{def:ppr-roots-equiv}`): for $m \mid p - 1$, reduction modulo $p$ identifies
$\mu_m(\mathbb{Q}_p) \simeq_* \mu_m(\mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def padicRootsOfUnityEquiv (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    rootsOfUnity m ℚ_[p] ≃* rootsOfUnity m (ZMod p) :=
  padicRootsOfUnityEquivOfNotDvd p m (not_dvd_of_dvd_pred p hm)

/-- Unfolding theorem for `padicRootsOfUnityEquiv` (`\label{def:ppr-roots-equiv}`). -/
theorem padicRootsOfUnityEquiv_def (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1) :
    padicRootsOfUnityEquiv p m hm =
      padicRootsOfUnityEquivOfNotDvd p m (not_dvd_of_dvd_pred p hm) :=
  rfl

/-- **Uniqueness of Hensel lifts for $X^m - 1$** (`\label{thm:ppr-roots-card}`): when $p \nmid m$,
two $m$-th roots of unity in $\mathbb{Z}_p$ with equal reductions modulo $p$ are equal. -/
theorem eq_of_toZMod_eq_of_pow_eq_one (p : ℕ) [Fact p.Prime] {m : ℕ} (hmp : ¬ p ∣ m)
    {ζ₁ ζ₂ : ℤ_[p]} (h₁ : ζ₁ ^ m = 1) (h₂ : ζ₂ ^ m = 1)
    (hmod : PadicInt.toZMod ζ₁ = PadicInt.toZMod ζ₂) :
    ζ₁ = ζ₂ := by
  have hres : IsLocalRing.residue ℤ_[p] ζ₁ = IsLocalRing.residue ℤ_[p] ζ₂ :=
    (PadicInt.residueField (p := p)).injective hmod
  exact TauCeti.eq_of_residue_eq_of_pow_eq_one (PadicInt.isUnit_natCast_iff.mpr hmp) h₁ h₂ hres

/-- Every $m$-th root of unity in $\mathbb{Q}_p$ ($m \neq 0$) has $p$-adic norm $1$
(`\label{thm:ppr-roots-card}`). -/
theorem norm_coe_rootsOfUnity_padic (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (ζ : rootsOfUnity m ℚ_[p]) :
    ‖((ζ : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
  have hpow : ((ζ : ℚ_[p]ˣ) : ℚ_[p]) ^ m = 1 := (mem_rootsOfUnity' m _).mp ζ.2
  have hnorm_pow : ‖((ζ : ℚ_[p]ˣ) : ℚ_[p])‖ ^ m = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne m) |>.mp hnorm_pow

/-- Forward characterization of `padicRootsOfUnityEquiv`: if $\zeta \in \mu_m(\mathbb{Q}_p)$ comes
from $y \in \mathbb{Z}_p$, its image in $\mu_m(\mathbb{Z}/p\mathbb{Z})$ reduces $y$ modulo $p$
(`\label{thm:ppr-roots-card}`). -/
theorem coe_padicRootsOfUnityEquiv_of_coe_eq (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (ζ : rootsOfUnity m ℚ_[p]) {y : ℤ_[p]}
    (hy : (y : ℚ_[p]) = ((ζ : ℚ_[p]ˣ) : ℚ_[p])) :
    ((padicRootsOfUnityEquiv p m hm ζ : (ZMod p)ˣ) : ZMod p) = PadicInt.toZMod y := by
  rw [padicRootsOfUnityEquiv_def, padicRootsOfUnityEquivOfNotDvd_def]
  simp only [MulEquiv.trans_apply, coe_rootsOfUnityZModEquivResidueField,
    TauCeti.coe_rootsOfUnityEquivResidueField, residueField_residue_eq_toZMod]
  have heq : (((TauCeti.rootsOfUnityMulEquiv ℤ_[p] ℚ_[p] m).symm ζ : ℤ_[p]ˣ) : ℤ_[p]) = y := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [TauCeti.algebraMap_rootsOfUnityMulEquiv_symm_apply]
    exact hy.symm
  rw [heq]

private lemma exists_isPrimitiveRoot_zmodUnits (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hm : m ∣ p - 1) :
    ∃ η : (ZMod p)ˣ, IsPrimitiveRoot η m := by
  obtain ⟨g, hord, -⟩ := exists_cyclic_generator_zmodUnits p
  refine ⟨g ^ ((p - 1) / m), ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_pow, hord,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hm),
    Nat.div_div_self hm (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)]

/-- When $m \mid p - 1$, the group $\mu_m(\mathbb{Z}/p\mathbb{Z})$ has cardinality $m$
(`\label{thm:ppr-roots-card}`). -/
theorem card_rootsOfUnity_zmod (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1) :
    Nat.card (rootsOfUnity m (ZMod p)) = m := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_zmodUnits p m hm
  exact hη.natCard_rootsOfUnity_of_isCyclic

/-- **Exact cardinality of $\mu_m(\mathbb{Q}_p)$ in the tame case**
(`\label{thm:ppr-roots-card}`): when $m \mid p - 1$, $\mathbb{Q}_p$ contains all $m$ of the $m$-th
roots of unity (`Nat.card (rootsOfUnity m ℚ_[p]) = m`). -/
theorem card_rootsOfUnity_padic (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1) :
    Nat.card (rootsOfUnity m ℚ_[p]) = m := by
  rw [Nat.card_congr (padicRootsOfUnityEquiv p m hm).toEquiv]
  exact card_rootsOfUnity_zmod p m hm

/-- **Full tame criterion for $m$-th roots of unity in $\mathbb{Q}_p$**
(`\label{thm:ppr-roots-card}`): for $p \nmid m$, $\mathbb{Q}_p$ contains $m$ distinct $m$-th roots
of unity if and only if $m \mid p - 1$. -/
theorem card_rootsOfUnity_padic_eq_iff (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hmp : ¬ p ∣ m) :
    Nat.card (rootsOfUnity m ℚ_[p]) = m ↔ m ∣ p - 1 := by
  constructor
  · intro hcard
    have hcard_zmod : Nat.card (rootsOfUnity m (ZMod p)) = m := by
      rw [← Nat.card_congr (padicRootsOfUnityEquivOfNotDvd p m hmp).toEquiv]
      exact hcard
    have hdvd : Nat.card (rootsOfUnity m (ZMod p)) ∣ Nat.card (ZMod p)ˣ :=
      Subgroup.card_subgroup_dvd_card (rootsOfUnity m (ZMod p))
    rwa [hcard_zmod, card_zmod_units] at hdvd
  · exact card_rootsOfUnity_padic p m

end HenselAndRootsOfUnity

/-! ### Section 2: The $p$-adic Tame Symbol and the $m$-th Hilbert Norm Residue Symbol -/

section HilbertNormSymbolAndK2

/-- Inclusion $\mathbb{Z}_p^\times \to_* \mathbb{Q}_p^\times$ induced by
`algebraMap ℤ_[p] ℚ_[p]` (`\label{def:ppr-tame-symbol}`). -/
noncomputable def padicIntUnitToPadic (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ →* ℚ_[p]ˣ :=
  Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p])

/-- Unfolding theorem for `padicIntUnitToPadic` (`\label{def:ppr-tame-symbol}`). -/
theorem padicIntUnitToPadic_def (p : ℕ) [Fact p.Prime] :
    padicIntUnitToPadic p = Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) :=
  rfl

/-- Coercion of `padicIntUnitToPadic p u` to $\mathbb{Q}_p$ (`\label{def:ppr-tame-symbol}`). -/
@[simp]
theorem val_padicIntUnitToPadic (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    ((padicIntUnitToPadic p u : ℚ_[p]ˣ) : ℚ_[p]) = (u : ℤ_[p]) :=
  rfl

/-- The canonical uniformizer unit $p \in \mathbb{Q}_p^\times$ (`\label{def:ppr-tame-symbol}`). -/
noncomputable def padicPrimeUnit (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]))
    ((map_ne_zero_iff (algebraMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr
      PadicInt.irreducible_p.ne_zero)

/-- Unfolding theorem for `padicPrimeUnit` (`\label{def:ppr-tame-symbol}`). -/
theorem padicPrimeUnit_def (p : ℕ) [Fact p.Prime] :
    padicPrimeUnit p =
      Units.mk0 (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]))
        ((map_ne_zero_iff (algebraMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr
          PadicInt.irreducible_p.ne_zero) :=
  rfl

/-- Coercion of `padicPrimeUnit p` to $\mathbb{Q}_p$ equals $(p : \mathbb{Q}_p)$
(`\label{def:ppr-tame-symbol}`). -/
@[simp]
theorem val_padicPrimeUnit (p : ℕ) [Fact p.Prime] :
    ((padicPrimeUnit p : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) :=
  PadicInt.coe_natCast p

/-- **Normalized $p$-adic tame symbol** $\partial_p : \mathbb{Q}_p^\times \times \mathbb{Q}_p^\times
\to (\mathbb{Z}/p\mathbb{Z})^\times$, transporting `TauCeti.tameSymbol ℤ_[p] ℚ_[p]` along
`PadicInt.residueField` (`\label{def:ppr-tame-symbol}`). -/
noncomputable def padicTameZMod (p : ℕ) [Fact p.Prime] (a b : ℚ_[p]ˣ) : (ZMod p)ˣ :=
  Units.map (PadicInt.residueField (p := p)).toMonoidHom (TauCeti.tameSymbol ℤ_[p] ℚ_[p] a b)

/-- Unfolding theorem for `padicTameZMod` (`\label{def:ppr-tame-symbol}`). -/
theorem padicTameZMod_def (p : ℕ) [Fact p.Prime] (a b : ℚ_[p]ˣ) :
    padicTameZMod p a b =
      Units.map (PadicInt.residueField (p := p)).toMonoidHom
        (TauCeti.tameSymbol ℤ_[p] ℚ_[p] a b) :=
  rfl

/-- `padicTameZMod p` is a Steinberg symbol on $\mathbb{Q}_p^\times$
(`\label{prop:ppr-tame-properties}`). -/
theorem isSteinbergSymbol_padicTameZMod (p : ℕ) [Fact p.Prime] :
    TauCeti.IsSteinbergSymbol (padicTameZMod p) := by
  have hs := TauCeti.isSteinbergSymbol_tameSymbol ℤ_[p] ℚ_[p]
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ b
    rw [padicTameZMod_def, padicTameZMod_def, padicTameZMod_def, hs.map_mul_left, map_mul]
  · intro a b₁ b₂
    rw [padicTameZMod_def, padicTameZMod_def, padicTameZMod_def, hs.map_mul_right, map_mul]
  · intro a h
    rw [padicTameZMod_def, hs.map_steinberg a h, map_one]

/-- `padicTameZMod p` vanishes on pairs of $p$-adic units (`\label{prop:ppr-tame-properties}`). -/
@[simp]
theorem padicTameZMod_units (p : ℕ) [Fact p.Prime] (u w : ℤ_[p]ˣ) :
    padicTameZMod p (padicIntUnitToPadic p u) (padicIntUnitToPadic p w) = 1 := by
  rw [padicTameZMod_def, padicIntUnitToPadic_def, TauCeti.tameSymbol_units_map, map_one]

/-- Evaluation $\partial_p(u, p) = \bar{u}$ for $u \in \mathbb{Z}_p^\times$
(`\label{prop:ppr-tame-properties}`). -/
@[simp]
theorem padicTameZMod_unit_prime (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    padicTameZMod p (padicIntUnitToPadic p u) (padicPrimeUnit p) =
      Units.map (PadicInt.toZMod (p := p)).toMonoidHom u := by
  rw [padicTameZMod_def, padicIntUnitToPadic_def, padicPrimeUnit_def,
    TauCeti.tameSymbol_unit_irreducible ℤ_[p] ℚ_[p] u PadicInt.irreducible_p,
    unitsMap_residueField_residue]

/-- Evaluation $\partial_p(p, u) = \bar{u}^{-1}$ for $u \in \mathbb{Z}_p^\times$
(`\label{prop:ppr-tame-properties}`). -/
@[simp]
theorem padicTameZMod_prime_unit (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    padicTameZMod p (padicPrimeUnit p) (padicIntUnitToPadic p u) =
      (Units.map (PadicInt.toZMod (p := p)).toMonoidHom u)⁻¹ := by
  rw [padicTameZMod_def, padicIntUnitToPadic_def, padicPrimeUnit_def,
    TauCeti.tameSymbol_irreducible_unit ℤ_[p] ℚ_[p] PadicInt.irreducible_p _ u, map_inv,
    unitsMap_residueField_residue]

/-- Evaluation $\partial_p(p, p) = -1$ (`\label{prop:ppr-tame-properties}`). -/
@[simp]
theorem padicTameZMod_prime_self (p : ℕ) [Fact p.Prime] :
    padicTameZMod p (padicPrimeUnit p) (padicPrimeUnit p) = -1 := by
  rw [padicTameZMod_def, padicPrimeUnit_def,
    TauCeti.tameSymbol_irreducible_self ℤ_[p] ℚ_[p] PadicInt.irreducible_p]
  ext
  simp

/-- For $m \mid p - 1$, raising any $x \in (\mathbb{Z}/p\mathbb{Z})^\times$ to $(p - 1)/m$ lands in
$\mu_m(\mathbb{Z}/p\mathbb{Z})$ (`\label{def:ppr-hilbert-symbol}`). -/
theorem pow_div_mem_rootsOfUnity_zmod (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hm : m ∣ p - 1) (x : (ZMod p)ˣ) :
    x ^ ((p - 1) / m) ∈ rootsOfUnity m (ZMod p) := by
  rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel hm]
  exact ZMod.units_pow_card_sub_one_eq_one p x

/-- Tame power-residue projection $(\mathbb{Z}/p\mathbb{Z})^\times \to_*
\mu_m(\mathbb{Z}/p\mathbb{Z})$ given by $x \mapsto x^{(p - 1)/m}$ for $m \mid p - 1$
(`\label{def:ppr-hilbert-symbol}`). -/
def zmodUnitsToRootsOfUnity (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : m ∣ p - 1) :
    (ZMod p)ˣ →* rootsOfUnity m (ZMod p) :=
  MonoidHom.codRestrict (powMonoidHom ((p - 1) / m)) (rootsOfUnity m (ZMod p))
    (pow_div_mem_rootsOfUnity_zmod p m hm)

/-- Unfolding theorem for `zmodUnitsToRootsOfUnity` (`\label{def:ppr-hilbert-symbol}`). -/
theorem zmodUnitsToRootsOfUnity_def (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : m ∣ p - 1) :
    zmodUnitsToRootsOfUnity p m hm =
      MonoidHom.codRestrict (powMonoidHom ((p - 1) / m)) (rootsOfUnity m (ZMod p))
        (pow_div_mem_rootsOfUnity_zmod p m hm) :=
  rfl

/-- Underlying unit of `zmodUnitsToRootsOfUnity p m hm x` (`\label{def:ppr-hilbert-symbol}`). -/
@[simp]
theorem coe_zmodUnitsToRootsOfUnity (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : m ∣ p - 1)
    (x : (ZMod p)ˣ) :
    (zmodUnitsToRootsOfUnity p m hm x : (ZMod p)ˣ) = x ^ ((p - 1) / m) :=
  rfl

/-- Kernel characterization of `zmodUnitsToRootsOfUnity` via $m$-th powers
(`\label{def:ppr-hilbert-symbol}`). -/
theorem zmodUnitsToRootsOfUnity_eq_one_iff (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hm : m ∣ p - 1) (x : (ZMod p)ˣ) :
    zmodUnitsToRootsOfUnity p m hm x = 1 ↔ ∃ c : (ZMod p)ˣ, c ^ m = x := by
  rw [← Subtype.coe_inj, coe_zmodUnitsToRootsOfUnity, OneMemClass.coe_one,
    ← exists_pow_eq_zmodUnits_iff_pow_div_eq_one p m hm x]

/-- Surjectivity of `zmodUnitsToRootsOfUnity` onto $\mu_m(\mathbb{Z}/p\mathbb{Z})$
(`\label{def:ppr-hilbert-symbol}`). -/
theorem zmodUnitsToRootsOfUnity_surjective (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    Function.Surjective (zmodUnitsToRootsOfUnity p m hm) := by
  intro ζ
  obtain ⟨g, hord, -⟩ := exists_cyclic_generator_zmodUnits p
  have hprim : IsPrimitiveRoot (g ^ ((p - 1) / m)) m := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_pow, hord,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hm),
      Nat.div_div_self hm (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)]
  have hzpow : (ζ : (ZMod p)ˣ) ∈ Subgroup.zpowers (g ^ ((p - 1) / m)) := by
    rw [hprim.zpowers_eq_of_isCyclic]
    exact ζ.2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hzpow
  refine ⟨g ^ k, Subtype.ext ?_⟩
  rw [coe_zmodUnitsToRootsOfUnity, ← zpow_natCast (g ^ k), ← zpow_mul, mul_comm k,
    zpow_mul, zpow_natCast, hk]

/-- **The $m$-th $p$-adic Hilbert norm residue symbol** $(a, b)_{p, m} \in \mu_m(\mathbb{Q}_p)$
for $m \mid p - 1$ (Milnor §11, Moore §2, `\label{def:ppr-hilbert-symbol}`), obtained by raising
the $p$-adic tame symbol $\partial_p(a, b) \in (\mathbb{Z}/p\mathbb{Z})^\times$ to $(p - 1)/m$ and
lifting canonically via `(padicRootsOfUnityEquiv p m hm).symm`. -/
noncomputable def padicHilbertNormSymbol (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) : rootsOfUnity m ℚ_[p] :=
  (padicRootsOfUnityEquiv p m hm).symm (zmodUnitsToRootsOfUnity p m hm (padicTameZMod p a b))

/-- Unfolding theorem for `padicHilbertNormSymbol` (`\label{def:ppr-hilbert-symbol}`). -/
theorem padicHilbertNormSymbol_def (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1)
    (a b : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm a b =
      (padicRootsOfUnityEquiv p m hm).symm
        (zmodUnitsToRootsOfUnity p m hm (padicTameZMod p a b)) :=
  rfl

/-- Applying `padicRootsOfUnityEquiv` to `padicHilbertNormSymbol` recovers
$\partial_p(a, b)^{(p - 1)/m}$ (`\label{def:ppr-hilbert-symbol}`). -/
@[simp]
theorem padicRootsOfUnityEquiv_padicHilbertNormSymbol (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) :
    padicRootsOfUnityEquiv p m hm (padicHilbertNormSymbol p m hm a b) =
      zmodUnitsToRootsOfUnity p m hm (padicTameZMod p a b) :=
  (padicRootsOfUnityEquiv p m hm).apply_symm_apply _

/-- **Steinberg symbol theorem for `padicHilbertNormSymbol`** (`\label{thm:ppr-steinberg-k2}`):
for $m \mid p - 1$, $(a, b)_{p, m}$ is a Steinberg symbol $\mathbb{Q}_p^\times \times
\mathbb{Q}_p^\times \to \mu_m(\mathbb{Q}_p)$. -/
theorem isSteinbergSymbol_padicHilbertNormSymbol (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    TauCeti.IsSteinbergSymbol (padicHilbertNormSymbol p m hm) := by
  have hs := isSteinbergSymbol_padicTameZMod p
  let φ : (ZMod p)ˣ →* rootsOfUnity m ℚ_[p] :=
    (padicRootsOfUnityEquiv p m hm).symm.toMonoidHom.comp (zmodUnitsToRootsOfUnity p m hm)
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ b
    change φ (padicTameZMod p (a₁ * a₂) b) = φ (padicTameZMod p a₁ b) * φ (padicTameZMod p a₂ b)
    rw [hs.map_mul_left, map_mul]
  · intro a b₁ b₂
    change φ (padicTameZMod p a (b₁ * b₂)) = φ (padicTameZMod p a b₁) * φ (padicTameZMod p a b₂)
    rw [hs.map_mul_right, map_mul]
  · intro a h
    change φ (padicTameZMod p a (Units.mk0 (1 - a) h)) = 1
    rw [hs.map_steinberg a h, map_one]

/-- Left multiplicativity of `padicHilbertNormSymbol` (`\label{thm:ppr-steinberg-k2}`). -/
@[simp]
theorem padicHilbertNormSymbol_mul_left (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a₁ a₂ b : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm (a₁ * a₂) b =
      padicHilbertNormSymbol p m hm a₁ b * padicHilbertNormSymbol p m hm a₂ b :=
  (isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_mul_left a₁ a₂ b

/-- Right multiplicativity of `padicHilbertNormSymbol` (`\label{thm:ppr-steinberg-k2}`). -/
@[simp]
theorem padicHilbertNormSymbol_mul_right (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b₁ b₂ : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm a (b₁ * b₂) =
      padicHilbertNormSymbol p m hm a b₁ * padicHilbertNormSymbol p m hm a b₂ :=
  (isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_mul_right a b₁ b₂

/-- Left identity $(1, b)_{p, m} = 1$ (`\label{thm:ppr-steinberg-k2}`). -/
@[simp]
theorem padicHilbertNormSymbol_one_left (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (b : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm 1 b = 1 :=
  (isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_one_left b

/-- Right identity $(a, 1)_{p, m} = 1$ (`\label{thm:ppr-steinberg-k2}`). -/
@[simp]
theorem padicHilbertNormSymbol_one_right (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm a 1 = 1 :=
  (isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_one_right a

/-- Steinberg identity $(a, 1 - a)_{p, m} = 1$ for $1 - a \neq 0$
(`\label{thm:ppr-steinberg-k2}`). -/
theorem padicHilbertNormSymbol_steinberg (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a : ℚ_[p]ˣ) (h : (1 : ℚ_[p]) - a ≠ 0) :
    padicHilbertNormSymbol p m hm a (Units.mk0 (1 - a) h) = 1 :=
  (isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_steinberg a h

/-- Skew-symmetry $(b, a)_{p, m} = (a, b)_{p, m}^{-1}$ (`\label{thm:ppr-steinberg-k2}`). -/
theorem padicHilbertNormSymbol_symm (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm b a = (padicHilbertNormSymbol p m hm a b)⁻¹ :=
  (isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_symm a b

/-- Anti-diagonal identity $(a, -a)_{p, m} = 1$ (`\label{thm:ppr-steinberg-k2}`). -/
@[simp]
theorem padicHilbertNormSymbol_neg_self (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm a (-a) = 1 :=
  (isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_neg_self a

/-- Diagonal identity $(a, a)_{p, m} = (a, -1)_{p, m}$ (`\label{thm:ppr-steinberg-k2}`). -/
theorem padicHilbertNormSymbol_self (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm a a = padicHilbertNormSymbol p m hm a (-1) :=
  (isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_self a

/-- Vanishing on $m$-th powers in the first argument: $(a^m, b)_{p, m} = 1$
(`\label{thm:ppr-steinberg-k2}`). -/
@[simp]
theorem padicHilbertNormSymbol_pow_left_self (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm (a ^ m) b = 1 := by
  rw [(isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_pow_left]
  exact Subtype.ext ((mem_rootsOfUnity m _).mp (padicHilbertNormSymbol p m hm a b).2)

/-- Vanishing on $m$-th powers in the second argument: $(a, b^m)_{p, m} = 1$
(`\label{thm:ppr-steinberg-k2}`). -/
@[simp]
theorem padicHilbertNormSymbol_pow_right_self (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p m hm a (b ^ m) = 1 := by
  rw [(isSteinbergSymbol_padicHilbertNormSymbol p m hm).map_pow_right]
  exact Subtype.ext ((mem_rootsOfUnity m _).mp (padicHilbertNormSymbol p m hm a b).2)

/-- **Induced Milnor $K_2$ homomorphism** $\mathrm{Multiplicative}(K_2^{\mathrm{M}}(\mathbb{Q}_p))
\to_* \mu_m(\mathbb{Q}_p)$ descending `padicHilbertNormSymbol` via
`MilnorKTheory.steinbergSymbolEquiv` (`\label{thm:ppr-steinberg-k2}`). -/
noncomputable def padicHilbertK2Hom (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    Multiplicative (MilnorKTheory.MilnorKGroup ℚ_[p] 2) →* rootsOfUnity m ℚ_[p] :=
  (MilnorKTheory.steinbergSymbolEquiv ℚ_[p] (rootsOfUnity m ℚ_[p])).symm
    ⟨padicHilbertNormSymbol p m hm, isSteinbergSymbol_padicHilbertNormSymbol p m hm⟩

/-- Unfolding theorem for `padicHilbertK2Hom` (`\label{thm:ppr-steinberg-k2}`). -/
theorem padicHilbertK2Hom_def (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1) :
    padicHilbertK2Hom p m hm =
      (MilnorKTheory.steinbergSymbolEquiv ℚ_[p] (rootsOfUnity m ℚ_[p])).symm
        ⟨padicHilbertNormSymbol p m hm, isSteinbergSymbol_padicHilbertNormSymbol p m hm⟩ :=
  rfl

/-- Evaluation of `padicHilbertK2Hom` on `MilnorKTheory.symbol₂ a b`
(`\label{thm:ppr-steinberg-k2}`). -/
@[simp]
theorem padicHilbertK2Hom_ofAdd_symbol₂ (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (a b : ℚ_[p]ˣ) :
    padicHilbertK2Hom p m hm (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) =
      padicHilbertNormSymbol p m hm a b :=
  MilnorKTheory.steinbergSymbolEquiv_symm_apply_symbol₂ ℚ_[p] (rootsOfUnity m ℚ_[p])
    ⟨padicHilbertNormSymbol p m hm, isSteinbergSymbol_padicHilbertNormSymbol p m hm⟩ a b

private lemma units_map_toZMod_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (Units.map (PadicInt.toZMod (p := p)).toMonoidHom) := by
  intro bar_u
  let r_u : (IsLocalRing.ResidueField ℤ_[p])ˣ :=
    Units.map (PadicInt.residueField (p := p)).symm.toMonoidHom bar_u
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (b := (r_u : IsLocalRing.ResidueField ℤ_[p]))
  have hr_unit : IsUnit r :=
    (IsLocalRing.residue_ne_zero_iff_isUnit r).mp (hr.symm ▸ r_u.ne_zero)
  refine ⟨hr_unit.unit, Units.ext ?_⟩
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, IsUnit.unit_spec]
  rw [← residueField_residue_eq_toZMod, hr]
  exact (PadicInt.residueField (p := p)).apply_symm_apply (bar_u : ZMod p)

/-- **Surjectivity of `padicHilbertK2Hom`** (`\label{thm:ppr-steinberg-k2}`): for $m \mid p - 1$,
the tame local Hilbert homomorphism $K_2^{\mathrm{M}}(\mathbb{Q}_p) \to \mu_m(\mathbb{Q}_p)$ is
surjective. -/
theorem padicHilbertK2Hom_surjective (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    Function.Surjective (padicHilbertK2Hom p m hm) := by
  intro ζ
  obtain ⟨bar_u, hbar_u⟩ :=
    zmodUnitsToRootsOfUnity_surjective p m hm (padicRootsOfUnityEquiv p m hm ζ)
  obtain ⟨u, hu⟩ := units_map_toZMod_surjective p bar_u
  refine ⟨Multiplicative.ofAdd
    (MilnorKTheory.symbol₂ (padicIntUnitToPadic p u) (padicPrimeUnit p)), ?_⟩
  rw [padicHilbertK2Hom_ofAdd_symbol₂, padicHilbertNormSymbol_def, padicTameZMod_unit_prime, hu,
    hbar_u, MulEquiv.symm_apply_apply]

end HilbertNormSymbolAndK2

/-! ### Section 3: Full Local Nondegeneracy and Kummer Power-Class Duality -/

section LocalNondegeneracy

/-- Every unit $a \in \mathbb{Q}_p^\times$ factors as $p^k u$ for an integer $k \in \mathbb{Z}$ and
a $p$-adic unit $u \in \mathbb{Z}_p^\times$ (`\label{thm:ppr-local-nondegeneracy}`). -/
theorem exists_padicUnits_eq_prime_zpow_mul_unit (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) :
    ∃ (k : ℤ) (u : ℤ_[p]ˣ), a = padicPrimeUnit p ^ k * padicIntUnitToPadic p u := by
  obtain ⟨u, hu⟩ := Padic.exists_eq_zpow_valuation_mul a.ne_zero
  refine ⟨(a : ℚ_[p]).valuation, u, Units.ext ?_⟩
  simpa [Units.val_mul, Units.val_zpow_eq_zpow_val] using hu

/-- **Full local nondegeneracy of `padicHilbertNormSymbol` (left radical)**
(`\label{thm:ppr-local-nondegeneracy}`): for $m \mid p - 1$ and $a \in \mathbb{Q}_p^\times$,
$(a, b)_{p, m} = 1$ for all $b \in \mathbb{Q}_p^\times$ iff $a \in (\mathbb{Q}_p^\times)^m$. -/
theorem padicHilbertNormSymbol_eq_one_forall_iff_exists_pow (p : ℕ) [Fact p.Prime]
    (m : ℕ) [NeZero m] (hm : m ∣ p - 1) (a : ℚ_[p]ˣ) :
    (∀ b : ℚ_[p]ˣ, padicHilbertNormSymbol p m hm a b = 1) ↔ ∃ c : ℚ_[p]ˣ, c ^ m = a := by
  constructor
  · intro hall
    obtain ⟨k, u, rfl⟩ := exists_padicUnits_eq_prime_zpow_mul_unit p a
    have hs := isSteinbergSymbol_padicTameZMod p
    obtain ⟨g, hord, -⟩ := exists_cyclic_generator_zmodUnits p
    obtain ⟨w, hw⟩ := units_map_toZMod_surjective p g⁻¹
    have hunit_test := congrArg (padicRootsOfUnityEquiv p m hm) (hall (padicIntUnitToPadic p w))
    rw [padicRootsOfUnityEquiv_padicHilbertNormSymbol, map_one] at hunit_test
    have htame_w : padicTameZMod p (padicPrimeUnit p ^ k * padicIntUnitToPadic p u)
        (padicIntUnitToPadic p w) = g ^ k := by
      rw [hs.map_mul_left, hs.map_zpow_left, padicTameZMod_prime_unit, padicTameZMod_units,
        mul_one, hw, inv_inv]
    have hg_pow : g ^ (k * ((p - 1) / m : ℕ)) = 1 := by
      have hc := congrArg Subtype.val hunit_test
      rw [coe_zmodUnitsToRootsOfUnity, OneMemClass.coe_one, htame_w] at hc
      rw [zpow_mul, zpow_natCast]
      exact hc
    have hdvd_int : (orderOf g : ℤ) ∣ k * ((p - 1) / m : ℕ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hg_pow
    rw [hord] at hdvd_int
    have hq_ne : (((p - 1) / m : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (div_pos_of_dvd_pred p hm).ne'
    have hmk_int : (m : ℤ) * ((p - 1) / m : ℕ) ∣ k * ((p - 1) / m : ℕ) := by
      have hp_eq : ((m * ((p - 1) / m) : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) :=
        congrArg Nat.cast (Nat.mul_div_cancel' hm)
      rw [Nat.cast_mul] at hp_eq
      rwa [hp_eq]
    obtain ⟨r, hr⟩ := Int.dvd_of_mul_dvd_mul_right hq_ne hmk_int
    have hp_pow_m : padicPrimeUnit p ^ k = (padicPrimeUnit p ^ r) ^ m := by
      rw [hr, mul_comm, zpow_mul, zpow_natCast]
    have hu_prime : padicHilbertNormSymbol p m hm (padicIntUnitToPadic p u) (padicPrimeUnit p) =
        1 := by
      have hp_test := hall (padicPrimeUnit p)
      rw [hp_pow_m, padicHilbertNormSymbol_mul_left, padicHilbertNormSymbol_pow_left_self,
        one_mul] at hp_test
      exact hp_test
    have hu_zmod := congrArg (padicRootsOfUnityEquiv p m hm) hu_prime
    rw [padicRootsOfUnityEquiv_padicHilbertNormSymbol, map_one, padicTameZMod_unit_prime,
      zmodUnitsToRootsOfUnity_eq_one_iff] at hu_zmod
    obtain ⟨v, rfl⟩ := (exists_pow_eq_padicIntUnits_iff p m hm u).mpr hu_zmod
    refine ⟨padicPrimeUnit p ^ r * padicIntUnitToPadic p v, ?_⟩
    rw [mul_pow, ← hp_pow_m, map_pow]
  · rintro ⟨c, rfl⟩ b
    exact padicHilbertNormSymbol_pow_left_self p m hm c b

/-- **Symmetric right local nondegeneracy of `padicHilbertNormSymbol`**
(`\label{thm:ppr-local-nondegeneracy}`): for $m \mid p - 1$ and $b \in \mathbb{Q}_p^\times$,
$(a, b)_{p, m} = 1$ for all $a \in \mathbb{Q}_p^\times$ iff $b \in (\mathbb{Q}_p^\times)^m$. -/
theorem padicHilbertNormSymbol_eq_one_forall_left_iff_exists_pow (p : ℕ) [Fact p.Prime]
    (m : ℕ) [NeZero m] (hm : m ∣ p - 1) (b : ℚ_[p]ˣ) :
    (∀ a : ℚ_[p]ˣ, padicHilbertNormSymbol p m hm a b = 1) ↔ ∃ c : ℚ_[p]ˣ, c ^ m = b := by
  rw [← padicHilbertNormSymbol_eq_one_forall_iff_exists_pow p m hm b]
  constructor
  · intro h a
    rw [padicHilbertNormSymbol_symm, h a, inv_one]
  · intro h a
    rw [padicHilbertNormSymbol_symm, h a, inv_one]

/-- Curried bimultiplicative homomorphism $\mathbb{Q}_p^\times \to_* (\mathbb{Q}_p^\times \to_*
\mu_m(\mathbb{Q}_p))$ associated to `padicHilbertNormSymbol`
(`\label{def:ppr-kummer-pairing}`). -/
noncomputable def padicHilbertBilinHom (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    ℚ_[p]ˣ →* (ℚ_[p]ˣ →* rootsOfUnity m ℚ_[p]) :=
  { toFun := fun a ↦
      { toFun := fun b ↦ padicHilbertNormSymbol p m hm a b
        map_one' := padicHilbertNormSymbol_one_right p m hm a
        map_mul' := padicHilbertNormSymbol_mul_right p m hm a }
    map_one' := MonoidHom.ext (padicHilbertNormSymbol_one_left p m hm)
    map_mul' := fun a₁ a₂ ↦ MonoidHom.ext (padicHilbertNormSymbol_mul_left p m hm a₁ a₂) }

/-- Evaluation of `padicHilbertBilinHom` (`\label{def:ppr-kummer-pairing}`). -/
@[simp]
theorem padicHilbertBilinHom_apply (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1)
    (a b : ℚ_[p]ˣ) :
    padicHilbertBilinHom p m hm a b = padicHilbertNormSymbol p m hm a b :=
  rfl

/-- `padicHilbertBilinHom` vanishes on the subgroup $(\mathbb{Q}_p^\times)^m$
(`\label{def:ppr-kummer-pairing}`). -/
theorem padicHilbertBilinHom_pow_left (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    TauCeti.powerSubgroup ℚ_[p]ˣ m ≤ (padicHilbertBilinHom p m hm).ker := by
  intro a ha
  rw [MonoidHom.mem_ker]
  obtain ⟨c, rfl⟩ := (TauCeti.mem_powerSubgroup_iff m).mp ha
  exact MonoidHom.ext (padicHilbertNormSymbol_pow_left_self p m hm c)

/-- Left-quotient descent of `padicHilbertBilinHom` to $\mathbb{Q}_p^\times /
(\mathbb{Q}_p^\times)^m$ (`\label{def:ppr-kummer-pairing}`). -/
noncomputable def padicHilbertLeftQuotient (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    TauCeti.powerClassQuotient ℚ_[p]ˣ m →* (ℚ_[p]ˣ →* rootsOfUnity m ℚ_[p]) :=
  QuotientGroup.lift (TauCeti.powerSubgroup ℚ_[p]ˣ m)
    (padicHilbertBilinHom p m hm)
    (padicHilbertBilinHom_pow_left p m hm)

/-- Unfolding theorem for `padicHilbertLeftQuotient` (`\label{def:ppr-kummer-pairing}`). -/
theorem padicHilbertLeftQuotient_def (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    padicHilbertLeftQuotient p m hm =
      QuotientGroup.lift (TauCeti.powerSubgroup ℚ_[p]ˣ m)
        (padicHilbertBilinHom p m hm)
        (padicHilbertBilinHom_pow_left p m hm) :=
  rfl

/-- Evaluation of `padicHilbertLeftQuotient` on a quotient class
(`\label{def:ppr-kummer-pairing}`). -/
@[simp]
theorem padicHilbertLeftQuotient_mk (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1)
    (a b : ℚ_[p]ˣ) :
    padicHilbertLeftQuotient p m hm (QuotientGroup.mk a) b =
      padicHilbertNormSymbol p m hm a b := by
  rw [padicHilbertLeftQuotient_def, QuotientGroup.lift_mk, padicHilbertBilinHom_apply]

/-- Right-argument $m$-th power vanishing for `padicHilbertLeftQuotient`
(`\label{def:ppr-kummer-pairing}`). -/
theorem padicHilbertLeftQuotient_pow_right (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    TauCeti.powerSubgroup ℚ_[p]ˣ m ≤ (padicHilbertLeftQuotient p m hm).flip.ker := by
  intro b hb
  rw [MonoidHom.mem_ker]
  obtain ⟨c, rfl⟩ := (TauCeti.mem_powerSubgroup_iff m).mp hb
  apply MonoidHom.ext
  intro q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [MonoidHom.flip_apply, padicHilbertLeftQuotient_mk, MonoidHom.one_apply,
    padicHilbertNormSymbol_pow_right_self]

/-- **Induced Kummer power-class pairing** on $\mathbb{Q}_p^\times / (\mathbb{Q}_p^\times)^m$ into
$\mu_m(\mathbb{Q}_p)$ (`\label{def:ppr-kummer-pairing}`). -/
noncomputable def padicHilbertPowerPairing (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    TauCeti.powerClassQuotient ℚ_[p]ˣ m →*
      TauCeti.powerClassQuotient ℚ_[p]ˣ m →* rootsOfUnity m ℚ_[p] :=
  (QuotientGroup.lift (TauCeti.powerSubgroup ℚ_[p]ˣ m)
    (padicHilbertLeftQuotient p m hm).flip
    (padicHilbertLeftQuotient_pow_right p m hm)).flip

/-- Unfolding theorem for `padicHilbertPowerPairing` (`\label{def:ppr-kummer-pairing}`). -/
theorem padicHilbertPowerPairing_def (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1) :
    padicHilbertPowerPairing p m hm =
      (QuotientGroup.lift (TauCeti.powerSubgroup ℚ_[p]ˣ m)
        (padicHilbertLeftQuotient p m hm).flip
        (padicHilbertLeftQuotient_pow_right p m hm)).flip :=
  rfl

/-- Evaluation of `padicHilbertPowerPairing` on quotient classes
(`\label{def:ppr-kummer-pairing}`). -/
@[simp]
theorem padicHilbertPowerPairing_mk (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] (hm : m ∣ p - 1)
    (a b : ℚ_[p]ˣ) :
    padicHilbertPowerPairing p m hm (QuotientGroup.mk a) (QuotientGroup.mk b) =
      padicHilbertNormSymbol p m hm a b := by
  rw [padicHilbertPowerPairing_def, MonoidHom.flip_apply, QuotientGroup.lift_mk,
    MonoidHom.flip_apply, padicHilbertLeftQuotient_mk]

/-- Left nondegeneracy of `padicHilbertPowerPairing` on $\mathbb{Q}_p^\times /
(\mathbb{Q}_p^\times)^m$ (`\label{thm:ppr-kummer-nondegeneracy}`). -/
theorem padicHilbertPowerPairing_eq_one_forall_iff (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (x : TauCeti.powerClassQuotient ℚ_[p]ˣ m) :
    (∀ y : TauCeti.powerClassQuotient ℚ_[p]ˣ m, padicHilbertPowerPairing p m hm x y = 1) ↔
      x = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [QuotientGroup.eq_one_iff, TauCeti.mem_powerSubgroup_iff,
    ← padicHilbertNormSymbol_eq_one_forall_iff_exists_pow p m hm a]
  constructor
  · intro h b
    rw [← padicHilbertPowerPairing_mk]
    exact h (QuotientGroup.mk b)
  · intro h y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [padicHilbertPowerPairing_mk]
    exact h b

/-- Right nondegeneracy of `padicHilbertPowerPairing` on $\mathbb{Q}_p^\times /
(\mathbb{Q}_p^\times)^m$ (`\label{thm:ppr-kummer-nondegeneracy}`). -/
theorem padicHilbertPowerPairing_eq_one_forall_left_iff (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) (y : TauCeti.powerClassQuotient ℚ_[p]ˣ m) :
    (∀ x : TauCeti.powerClassQuotient ℚ_[p]ˣ m, padicHilbertPowerPairing p m hm x y = 1) ↔
      y = 1 := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [QuotientGroup.eq_one_iff, TauCeti.mem_powerSubgroup_iff,
    ← padicHilbertNormSymbol_eq_one_forall_left_iff_exists_pow p m hm b]
  constructor
  · intro h a
    rw [← padicHilbertPowerPairing_mk]
    exact h (QuotientGroup.mk a)
  · intro h x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [padicHilbertPowerPairing_mk]
    exact h a

/-- Injectivity of `padicHilbertPowerPairing` into the character group of
$\mathbb{Q}_p^\times / (\mathbb{Q}_p^\times)^m$ (`\label{thm:ppr-kummer-nondegeneracy}`). -/
theorem padicHilbertPowerPairing_injective (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    Function.Injective (padicHilbertPowerPairing p m hm) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [MonoidHom.mem_ker, MonoidHom.ext_iff] at hx
  exact Subgroup.mem_bot.mpr ((padicHilbertPowerPairing_eq_one_forall_iff p m hm x).mp hx)

/-- Injectivity of the flipped Kummer power-class pairing
(`\label{thm:ppr-kummer-nondegeneracy}`). -/
theorem padicHilbertPowerPairing_flip_injective (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hm : m ∣ p - 1) :
    Function.Injective (padicHilbertPowerPairing p m hm).flip := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro y hy
  rw [MonoidHom.mem_ker, MonoidHom.ext_iff] at hy
  exact Subgroup.mem_bot.mpr ((padicHilbertPowerPairing_eq_one_forall_left_iff p m hm y).mp hy)

end LocalNondegeneracy

/-! ### Section 4: Compatibility at $m = 2$, Concrete Arithmetic Witnesses, and Sharpness -/

section QuadraticCompatibility

/-- For any odd prime $p$, $2$ divides $p - 1$ (`\label{thm:ppr-quadratic-compatibility}`). -/
theorem two_dvd_pred_of_prime_ne_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    2 ∣ p - 1 := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  exact ⟨k, by omega⟩

/-- Every integer unit $\varepsilon \in \mathbb{Z}^\times$ maps into $\mu_2(\mathbb{Q}_p)$
(`\label{thm:ppr-quadratic-compatibility}`). -/
theorem intUnits_mem_rootsOfUnity_two (p : ℕ) [Fact p.Prime] (ε : ℤˣ) :
    Units.map (Int.castRingHom ℚ_[p]).toMonoidHom ε ∈ rootsOfUnity 2 ℚ_[p] := by
  rw [mem_rootsOfUnity, ← map_pow]
  have hsq : ε ^ 2 = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · rfl
  rw [hsq, map_one]

/-- Bijectivity of the sign map $\mathbb{Z}^\times \to \mu_2(\mathbb{Q}_p)$
(`\label{thm:ppr-quadratic-compatibility}`). -/
theorem intUnitsToRootsOfUnityTwo_bijective (p : ℕ) [Fact p.Prime] :
    Function.Bijective
      (MonoidHom.codRestrict (Units.map (Int.castRingHom ℚ_[p]).toMonoidHom)
        (rootsOfUnity 2 ℚ_[p]) (intUnits_mem_rootsOfUnity_two p)) := by
  refine ⟨?_, ?_⟩
  · intro ε₁ ε₂ h
    have hval := congrArg (fun ζ : rootsOfUnity 2 ℚ_[p] ↦ ((ζ : ℚ_[p]ˣ) : ℚ_[p])) h
    exact Units.ext (Int.cast_injective hval)
  · intro ζ
    rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity ζ with rfl | rfl
    · refine ⟨1, ?_⟩
      ext
      simp
    · refine ⟨-1, ?_⟩
      ext
      simp

/-- Canonical multiplicative isomorphism $\mathbb{Z}^\times \simeq_* \mu_2(\mathbb{Q}_p)$ sending
$\pm 1 \mapsto \pm 1$ (`\label{thm:ppr-quadratic-compatibility}`). -/
noncomputable def intUnitsToRootsOfUnityTwo (p : ℕ) [Fact p.Prime] :
    ℤˣ ≃* rootsOfUnity 2 ℚ_[p] :=
  MulEquiv.ofBijective
    (MonoidHom.codRestrict (Units.map (Int.castRingHom ℚ_[p]).toMonoidHom)
      (rootsOfUnity 2 ℚ_[p]) (intUnits_mem_rootsOfUnity_two p))
    (intUnitsToRootsOfUnityTwo_bijective p)

/-- Unfolding theorem for `intUnitsToRootsOfUnityTwo`
(`\label{thm:ppr-quadratic-compatibility}`). -/
theorem intUnitsToRootsOfUnityTwo_def (p : ℕ) [Fact p.Prime] :
    intUnitsToRootsOfUnityTwo p =
      MulEquiv.ofBijective
        (MonoidHom.codRestrict (Units.map (Int.castRingHom ℚ_[p]).toMonoidHom)
          (rootsOfUnity 2 ℚ_[p]) (intUnits_mem_rootsOfUnity_two p))
        (intUnitsToRootsOfUnityTwo_bijective p) :=
  rfl

/-- Coercion of `intUnitsToRootsOfUnityTwo p ε` to $\mathbb{Q}_p$
(`\label{thm:ppr-quadratic-compatibility}`). -/
@[simp]
theorem coe_intUnitsToRootsOfUnityTwo (p : ℕ) [Fact p.Prime] (ε : ℤˣ) :
    (((intUnitsToRootsOfUnityTwo p ε : rootsOfUnity 2 ℚ_[p]) : ℚ_[p]ˣ) : ℚ_[p]) =
      ((ε : ℤ) : ℚ_[p]) :=
  rfl

private lemma rootsOfUnity_two_eq_iff_eq_one {p : ℕ} [Fact p.Prime]
    {ζ₁ ζ₂ : rootsOfUnity 2 ℚ_[p]} (h : ζ₁ = 1 ↔ ζ₂ = 1) :
    ζ₁ = ζ₂ := by
  have hne : (TauCeti.negOneRootsOfUnity : rootsOfUnity 2 ℚ_[p]) ≠ 1 :=
    TauCeti.negOneRootsOfUnity_ne_one two_ne_zero
  rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity ζ₁ with rfl | rfl
  · exact (h.mp rfl).symm
  · rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity ζ₂ with rfl | rfl
    · exact False.elim (hne (h.mpr rfl))
    · rfl

private lemma padicHilbert_two_unit_irreducible_eq_one_iff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (u w : ℤ_[p]ˣ) :
    padicHilbertNormSymbol p 2 (two_dvd_pred_of_prime_ne_two p hp)
        (padicIntUnitToPadic p u) (padicIntUnitToPadic p w * padicPrimeUnit p) = 1 ↔
      TauCeti.hilbertSymbol (padicIntUnitToPadic p u)
        (padicIntUnitToPadic p w * padicPrimeUnit p) = 1 := by
  have h2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_two hp
  let ϖ : ℤ_[p] := (w : ℤ_[p]) * (p : ℤ_[p])
  have hassoc : Associated (p : ℤ_[p]) ϖ := ⟨w, mul_comm _ _⟩
  have hϖ : Irreducible ϖ := hassoc.irreducible PadicInt.irreducible_p
  have hπ : algebraMap ℤ_[p] ℚ_[p] ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℤ_[p] ℚ_[p]) (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr
      hϖ.ne_zero
  have hwp : padicIntUnitToPadic p w * padicPrimeUnit p =
      Units.mk0 (algebraMap ℤ_[p] ℚ_[p] ϖ) hπ := by
    ext
    simp [ϖ]
  rw [padicHilbertNormSymbol_mul_right,
    show padicHilbertNormSymbol p 2 (two_dvd_pred_of_prime_ne_two p hp)
      (padicIntUnitToPadic p u) (padicIntUnitToPadic p w) = 1 by
      apply (padicRootsOfUnityEquiv p 2 (two_dvd_pred_of_prime_ne_two p hp)).injective
      simp,
    one_mul]
  rw [← (padicRootsOfUnityEquiv p 2 (two_dvd_pred_of_prime_ne_two p hp)).apply_eq_iff_eq,
    padicRootsOfUnityEquiv_padicHilbertNormSymbol, map_one, padicTameZMod_unit_prime,
    zmodUnitsToRootsOfUnity_eq_one_iff]
  rw [hwp, padicIntUnitToPadic_def,
    TauCeti.hilbertSymbol_unit_irreducible_eq_one_iff h2 u hϖ hπ]
  have heq_sq : IsSquare (Units.map (IsLocalRing.residue ℤ_[p] :
      ℤ_[p] →* IsLocalRing.ResidueField ℤ_[p]) u) ↔
      IsSquare (Units.map (PadicInt.toZMod (p := p)).toMonoidHom u) := by
    rw [← unitsMap_residueField_residue]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨Units.map (PadicInt.residueField (p := p)).toMonoidHom s, by rw [← map_mul, hs]⟩
    · rintro ⟨s, hs⟩
      refine ⟨Units.map (PadicInt.residueField (p := p)).symm.toMonoidHom s, ?_⟩
      apply Units.map_injective (f := (PadicInt.residueField (p := p)).toMonoidHom)
        (PadicInt.residueField (p := p)).injective
      rw [map_mul]
      have hsymm : Units.map (PadicInt.residueField (p := p)).toMonoidHom
          (Units.map (PadicInt.residueField (p := p)).symm.toMonoidHom s) = s := by
        ext
        exact (PadicInt.residueField (p := p)).apply_symm_apply _
      rw [hsymm, ← hs]
  rw [heq_sq]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc, sq]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [sq, hc]⟩

private lemma exists_sq_rep_padicUnits (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) :
    ∃ (u : ℤ_[p]ˣ) (c : ℚ_[p]ˣ),
      a = padicIntUnitToPadic p u * c ^ 2 ∨
        a = (padicIntUnitToPadic p u * padicPrimeUnit p) * c ^ 2 := by
  obtain ⟨k, u, rfl⟩ := exists_padicUnits_eq_prime_zpow_mul_unit p a
  rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨u, padicPrimeUnit p ^ q, Or.inl ?_⟩
    rw [← zpow_natCast (padicPrimeUnit p ^ q) 2, ← zpow_mul, show q * (2 : ℕ) = q + q by ring,
      mul_comm]
  · refine ⟨u, padicPrimeUnit p ^ q, Or.inr ?_⟩
    rw [← zpow_natCast (padicPrimeUnit p ^ q) 2, ← zpow_mul, zpow_add, zpow_one,
      show 2 * q = q * (2 : ℕ) by ring]
    simp only [mul_assoc, mul_left_comm, mul_comm]

/-- **Compatibility of `padicHilbertNormSymbol` at $m = 2$ with `TauCeti.hilbertSymbol`**
(`\label{thm:ppr-quadratic-compatibility}`): for every odd prime $p$ and all
$a, b \in \mathbb{Q}_p^\times$, $(a, b)_{p, 2}$ agrees with the norm-equation quadratic Hilbert
symbol $(a, b)_{\mathbb{Q}_p} \in \mathbb{Z}^\times$ under `intUnitsToRootsOfUnityTwo p`. -/
theorem padicHilbertNormSymbol_two_eq_hilbertSymbol (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (a b : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p 2 (two_dvd_pred_of_prime_ne_two p hp) a b =
      intUnitsToRootsOfUnityTwo p (TauCeti.hilbertSymbol a b) := by
  let hm := two_dvd_pred_of_prime_ne_two p hp
  let _ : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
  have h2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_two hp
  refine rootsOfUnity_two_eq_iff_eq_one ?_
  rw [map_eq_one_iff _ (intUnitsToRootsOfUnityTwo p).injective]
  obtain ⟨u, c, rfl | rfl⟩ := exists_sq_rep_padicUnits p a
  · obtain ⟨w, d, rfl | rfl⟩ := exists_sq_rep_padicUnits p b
    · rw [padicHilbertNormSymbol_mul_left, padicHilbertNormSymbol_pow_left_self, mul_one,
        padicHilbertNormSymbol_mul_right, padicHilbertNormSymbol_pow_right_self, mul_one,
        TauCeti.hilbertSymbol_mul_sq_left, TauCeti.hilbertSymbol_mul_sq_right]
      have hL : padicHilbertNormSymbol p 2 hm (padicIntUnitToPadic p u)
          (padicIntUnitToPadic p w) = 1 := by
        apply (padicRootsOfUnityEquiv p 2 hm).injective
        simp
      have hR : TauCeti.hilbertSymbol (padicIntUnitToPadic p u) (padicIntUnitToPadic p w) = 1 :=
        TauCeti.hilbertSymbol_units_map_eq_one h2 u w
      exact iff_of_true hL hR
    · rw [padicHilbertNormSymbol_mul_left, padicHilbertNormSymbol_pow_left_self, mul_one,
        padicHilbertNormSymbol_mul_right, padicHilbertNormSymbol_pow_right_self, mul_one,
        TauCeti.hilbertSymbol_mul_sq_left, TauCeti.hilbertSymbol_mul_sq_right]
      exact padicHilbert_two_unit_irreducible_eq_one_iff p hp u w
  · obtain ⟨w, d, rfl | rfl⟩ := exists_sq_rep_padicUnits p b
    · rw [padicHilbertNormSymbol_mul_left, padicHilbertNormSymbol_pow_left_self, mul_one,
        padicHilbertNormSymbol_mul_right, padicHilbertNormSymbol_pow_right_self, mul_one,
        TauCeti.hilbertSymbol_mul_sq_left, TauCeti.hilbertSymbol_mul_sq_right,
        padicHilbertNormSymbol_symm, inv_eq_one, TauCeti.hilbertSymbol_comm]
      exact padicHilbert_two_unit_irreducible_eq_one_iff p hp w u
    · rw [padicHilbertNormSymbol_mul_left, padicHilbertNormSymbol_pow_left_self, mul_one,
        padicHilbertNormSymbol_mul_right, padicHilbertNormSymbol_pow_right_self, mul_one,
        TauCeti.hilbertSymbol_mul_sq_left, TauCeti.hilbertSymbol_mul_sq_right]
      set πu := padicIntUnitToPadic p u * padicPrimeUnit p
      let v : ℤ_[p]ˣ := u⁻¹ * w
      have hrew : padicIntUnitToPadic p w * padicPrimeUnit p =
          πu * padicIntUnitToPadic p v := by
        have huw : padicIntUnitToPadic p w =
            padicIntUnitToPadic p u * padicIntUnitToPadic p v := by
          rw [← map_mul, mul_inv_cancel_left]
        rw [huw]
        simp only [πu, mul_left_comm, mul_comm]
      have hneg_map : -padicIntUnitToPadic p v = padicIntUnitToPadic p (-v) := by
        apply Units.ext
        change -algebraMap ℤ_[p] ℚ_[p] (v : ℤ_[p]) =
          algebraMap ℤ_[p] ℚ_[p] ((-v : ℤ_[p]ˣ) : ℤ_[p])
        rw [Units.val_neg, map_neg]
      have hself_mul : padicHilbertNormSymbol p 2 hm πu
          (πu * padicIntUnitToPadic p v) =
          padicHilbertNormSymbol p 2 hm πu (-padicIntUnitToPadic p v) := by
        rw [padicHilbertNormSymbol_mul_right, padicHilbertNormSymbol_self,
          ← padicHilbertNormSymbol_mul_right,
          show (-1 : ℚ_[p]ˣ) * padicIntUnitToPadic p v =
            -padicIntUnitToPadic p v from
            Units.ext (by simp only [Units.val_neg, neg_one_mul])]
      rw [hrew, hself_mul, TauCeti.hilbertSymbol_self_mul, hneg_map,
        padicHilbertNormSymbol_symm, inv_eq_one, TauCeti.hilbertSymbol_comm]
      exact padicHilbert_two_unit_irreducible_eq_one_iff p hp (-v) u

/-- Triviality equivalence $(a, b)_{p, 2} = 1 \iff (a, b)_{\mathbb{Q}_p} = 1$ for odd primes $p$
(`\label{thm:ppr-quadratic-compatibility}`). -/
theorem padicHilbertNormSymbol_two_eq_one_iff_hilbertSymbol (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (a b : ℚ_[p]ˣ) :
    padicHilbertNormSymbol p 2 (two_dvd_pred_of_prime_ne_two p hp) a b = 1 ↔
      TauCeti.hilbertSymbol a b = 1 := by
  rw [padicHilbertNormSymbol_two_eq_hilbertSymbol p hp a b]
  exact map_eq_one_iff _ (intUnitsToRootsOfUnityTwo p).injective

/-- For every odd prime $p$, the norm-equation Hilbert symbol `TauCeti.hilbertSymbol` on
$\mathbb{Q}_p^\times$ is a Steinberg symbol (`\label{thm:ppr-quadratic-compatibility}`). -/
theorem isSteinbergSymbol_hilbertSymbol_padic_of_ne_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    TauCeti.IsSteinbergSymbol (TauCeti.hilbertSymbol (K := ℚ_[p])) := by
  have hs := isSteinbergSymbol_padicHilbertNormSymbol p 2 (two_dvd_pred_of_prime_ne_two p hp)
  have heq : ∀ a b : ℚ_[p]ˣ, TauCeti.hilbertSymbol a b =
      (intUnitsToRootsOfUnityTwo p).symm
        (padicHilbertNormSymbol p 2 (two_dvd_pred_of_prime_ne_two p hp) a b) := by
    intro a b
    rw [padicHilbertNormSymbol_two_eq_hilbertSymbol p hp a b, MulEquiv.symm_apply_apply]
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ b
    rw [heq (a₁ * a₂) b, heq a₁ b, heq a₂ b, hs.map_mul_left, map_mul]
  · intro a b₁ b₂
    rw [heq a (b₁ * b₂), heq a b₁, heq a b₂, hs.map_mul_right, map_mul]
  · intro a h
    rw [heq a (Units.mk0 (1 - a) h), hs.map_steinberg a h, map_one]

end QuadraticCompatibility

section ConcreteWitnessesAndSharpness

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Concrete witness $(p, m) = (5, 4)$: $\mathbb{Q}_5$ contains all $4$ fourth roots of unity
(`\label{prop:ppr-concrete-witnesses}`). -/
theorem card_rootsOfUnity_four_padic_five :
    Nat.card (rootsOfUnity 4 ℚ_[5]) = 4 :=
  card_rootsOfUnity_padic 5 4 (by decide)

/-- Concrete witness $(p, m) = (5, 4)$: $K_2^{\mathrm{M}}(\mathbb{Q}_5) \to \mu_4(\mathbb{Q}_5)$ is
surjective (`\label{prop:ppr-concrete-witnesses}`). -/
theorem padicHilbertK2Hom_five_four_surjective :
    Function.Surjective (padicHilbertK2Hom 5 4 (by decide)) :=
  padicHilbertK2Hom_surjective 5 4 (by decide)

/-- Concrete witness $(p, m) = (5, 4)$: $(5, 2)_{5, 4} \neq 1$ in $\mu_4(\mathbb{Q}_5)$
(`\label{prop:ppr-concrete-witnesses}`). -/
theorem padicHilbertNormSymbol_five_four_prime_two_ne_one :
    padicHilbertNormSymbol 5 4 (by decide) (padicPrimeUnit 5)
      (Units.mk0 (2 : ℚ_[5]) two_ne_zero) ≠ 1 := by
  have hu2 : IsUnit (2 : ℤ_[5]) := PadicInt.isUnit_two (by decide)
  have hmk : Units.mk0 (2 : ℚ_[5]) two_ne_zero = padicIntUnitToPadic 5 hu2.unit := by
    apply Units.ext
    change (2 : ℚ_[5]) = algebraMap ℤ_[5] ℚ_[5] (hu2.unit : ℤ_[5])
    rw [IsUnit.unit_spec, map_ofNat]
  intro h1
  have hmod := congrArg (padicRootsOfUnityEquiv 5 4 (by decide)) h1
  rw [padicRootsOfUnityEquiv_padicHilbertNormSymbol, map_one, hmk, padicTameZMod_prime_unit] at hmod
  have hu_eq := congrArg Subtype.val hmod
  simp only [coe_zmodUnitsToRootsOfUnity, OneMemClass.coe_one, inv_pow, inv_eq_one] at hu_eq
  have hval := congrArg Units.val hu_eq
  simp only [Units.val_pow_eq_pow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, IsUnit.unit_spec, map_ofNat, Units.val_one] at hval
  revert hval
  decide

/-- Concrete non-fourth-power witness: $5 \in \mathbb{Q}_5^\times$ is not a fourth power in
$\mathbb{Q}_5^\times$, detected by `padicHilbertNormSymbol 5 4`
(`\label{prop:ppr-concrete-witnesses}`). -/
theorem not_exists_pow_four_eq_five_padic :
    ¬ ∃ c : ℚ_[5]ˣ, c ^ 4 = padicPrimeUnit 5 := by
  rw [← padicHilbertNormSymbol_eq_one_forall_iff_exists_pow 5 4 (by decide) (padicPrimeUnit 5)]
  intro hall
  exact padicHilbertNormSymbol_five_four_prime_two_ne_one (hall (Units.mk0 (2 : ℚ_[5]) two_ne_zero))

/-- Concrete $K_2$ torsion witness: $2 \cdot \{5, 2\} \neq 0$ in $K_2^{\mathrm{M}}(\mathbb{Q}_5)$
(`\label{prop:ppr-concrete-witnesses}`). -/
theorem two_nsmul_symbol₂_five_two_ne_zero :
    2 • MilnorKTheory.symbol₂ (padicPrimeUnit 5) (Units.mk0 (2 : ℚ_[5]) two_ne_zero) ≠ 0 := by
  have hu2 : IsUnit (2 : ℤ_[5]) := PadicInt.isUnit_two (by decide)
  have hmk : Units.mk0 (2 : ℚ_[5]) two_ne_zero = padicIntUnitToPadic 5 hu2.unit := by
    apply Units.ext
    change (2 : ℚ_[5]) = algebraMap ℤ_[5] ℚ_[5] (hu2.unit : ℤ_[5])
    rw [IsUnit.unit_spec, map_ofNat]
  intro h0
  have hmap := congrArg (fun x ↦ padicRootsOfUnityEquiv 5 4 (by decide)
    (padicHilbertK2Hom 5 4 (by decide) (Multiplicative.ofAdd x))) h0
  rw [ofAdd_nsmul, map_pow, map_pow, padicHilbertK2Hom_ofAdd_symbol₂,
    padicRootsOfUnityEquiv_padicHilbertNormSymbol, hmk, padicTameZMod_prime_unit, ofAdd_zero,
    map_one, map_one] at hmap
  have hu_eq := congrArg Subtype.val hmap
  simp only [Subgroup.coe_pow, coe_zmodUnitsToRootsOfUnity, OneMemClass.coe_one, inv_pow,
    inv_eq_one] at hu_eq
  have hval := congrArg Units.val hu_eq
  simp only [Units.val_pow_eq_pow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, IsUnit.unit_spec, map_ofNat, Units.val_one] at hval
  revert hval
  decide

/-- Concrete witness $(p, m) = (7, 3)$: $\mathbb{Q}_7$ contains all $3$ cube roots of unity
(`\label{prop:ppr-concrete-witnesses}`). -/
theorem card_rootsOfUnity_three_padic_seven :
    Nat.card (rootsOfUnity 3 ℚ_[7]) = 3 :=
  card_rootsOfUnity_padic 7 3 (by decide)

/-- Concrete witness $(p, m) = (7, 3)$: $K_2^{\mathrm{M}}(\mathbb{Q}_7) \to \mu_3(\mathbb{Q}_7)$ is
surjective (`\label{prop:ppr-concrete-witnesses}`). -/
theorem padicHilbertK2Hom_seven_three_surjective :
    Function.Surjective (padicHilbertK2Hom 7 3 (by decide)) :=
  padicHilbertK2Hom_surjective 7 3 (by decide)

/-- Concrete witness $(p, m) = (7, 3)$: $(7, 3)_{7, 3} \neq 1$ in $\mu_3(\mathbb{Q}_7)$
(`\label{prop:ppr-concrete-witnesses}`). -/
theorem padicHilbertNormSymbol_seven_three_prime_three_ne_one :
    padicHilbertNormSymbol 7 3 (by decide) (padicPrimeUnit 7)
      (Units.mk0 (3 : ℚ_[7]) (by norm_num)) ≠ 1 := by
  have hu3 : IsUnit (3 : ℤ_[7]) := PadicInt.isUnit_natCast_iff.mpr (by decide)
  have hmk : Units.mk0 (3 : ℚ_[7]) (by norm_num) = padicIntUnitToPadic 7 hu3.unit := by
    apply Units.ext
    change (3 : ℚ_[7]) = algebraMap ℤ_[7] ℚ_[7] (hu3.unit : ℤ_[7])
    rw [IsUnit.unit_spec, map_ofNat]
  intro h1
  have hmod := congrArg (padicRootsOfUnityEquiv 7 3 (by decide)) h1
  rw [padicRootsOfUnityEquiv_padicHilbertNormSymbol, map_one, hmk, padicTameZMod_prime_unit] at hmod
  have hu_eq := congrArg Subtype.val hmod
  simp only [coe_zmodUnitsToRootsOfUnity, OneMemClass.coe_one, inv_pow, inv_eq_one] at hu_eq
  have hval := congrArg Units.val hu_eq
  simp only [Units.val_pow_eq_pow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, IsUnit.unit_spec, map_ofNat, Units.val_one] at hval
  revert hval
  decide

/-- Concrete non-cube witness: $7 \in \mathbb{Q}_7^\times$ is not a cube in $\mathbb{Q}_7^\times$,
detected by `padicHilbertNormSymbol 7 3` (`\label{prop:ppr-concrete-witnesses}`). -/
theorem not_exists_pow_three_eq_seven_padic :
    ¬ ∃ c : ℚ_[7]ˣ, c ^ 3 = padicPrimeUnit 7 := by
  rw [← padicHilbertNormSymbol_eq_one_forall_iff_exists_pow 7 3 (by decide) (padicPrimeUnit 7)]
  intro hall
  exact padicHilbertNormSymbol_seven_three_prime_three_ne_one
    (hall (Units.mk0 (3 : ℚ_[7]) (by norm_num)))

/-- Concrete witness $(p, m) = (3, 2)$: $|\mu_2(\mathbb{Q}_3)| = 2$
(`\label{prop:ppr-concrete-witnesses}`). -/
theorem card_rootsOfUnity_two_padic_three :
    Nat.card (rootsOfUnity 2 ℚ_[3]) = 2 :=
  card_rootsOfUnity_padic 3 2 (by decide)

/-- Concrete witness $(p, m) = (3, 2)$: $K_2^{\mathrm{M}}(\mathbb{Q}_3) \to \mu_2(\mathbb{Q}_3)$ is
surjective (`\label{prop:ppr-concrete-witnesses}`). -/
theorem padicHilbertK2Hom_three_two_surjective :
    Function.Surjective (padicHilbertK2Hom 3 2 (by decide)) :=
  padicHilbertK2Hom_surjective 3 2 (by decide)

/-- Concrete witness $(p, m) = (3, 2)$: $(-1, 3)_{3, 2} = -1$ in $\mu_2(\mathbb{Q}_3)$
(`\label{prop:ppr-concrete-witnesses}`). -/
theorem padicHilbertNormSymbol_three_two_neg_one_prime :
    padicHilbertNormSymbol 3 2 (by decide) (-1 : ℚ_[3]ˣ) (padicPrimeUnit 3) =
      TauCeti.negOneRootsOfUnity := by
  have hneg : (-1 : ℚ_[3]ˣ) = padicIntUnitToPadic 3 (-1 : ℤ_[3]ˣ) := by
    ext
    simp
  apply (padicRootsOfUnityEquiv 3 2 (by decide)).injective
  rw [padicRootsOfUnityEquiv_padicHilbertNormSymbol, hneg, padicTameZMod_unit_prime]
  apply Subtype.ext
  apply Units.ext
  have hc := coe_padicRootsOfUnityEquiv_of_coe_eq 3 2 (by decide)
    (TauCeti.negOneRootsOfUnity : rootsOfUnity 2 ℚ_[3]) (y := (-1 : ℤ_[3])) (by simp)
  rw [hc]
  simp

/-- Concrete quadratic compatibility witness at $p = 3$: $(-1, 3)_{\mathbb{Q}_3} = -1$
(`\label{prop:ppr-concrete-witnesses}`). -/
theorem hilbertSymbol_padic_three_neg_one_prime :
    TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) (padicPrimeUnit 3) = -1 := by
  apply (intUnitsToRootsOfUnityTwo 3).injective
  have hcompat := padicHilbertNormSymbol_two_eq_hilbertSymbol 3 (by decide)
    (-1 : ℚ_[3]ˣ) (padicPrimeUnit 3)
  have h1 : padicHilbertNormSymbol 3 2 (two_dvd_pred_of_prime_ne_two 3 (by decide))
      (-1 : ℚ_[3]ˣ) (padicPrimeUnit 3) = TauCeti.negOneRootsOfUnity :=
    padicHilbertNormSymbol_three_two_neg_one_prime
  rw [← hcompat, h1]
  ext
  simp

/-- **General tame sharpness theorem** (`\label{prop:ppr-tame-sharpness}`): if $p \nmid m$ and
$\gcd(m, p - 1) = 1$, then $\mu_m(\mathbb{Q}_p)$ is a subsingleton (contains only $1$). -/
theorem subsingleton_rootsOfUnity_padic_of_coprime (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hmp : ¬ p ∣ m) (hcop : Nat.Coprime m (p - 1)) :
    Subsingleton (rootsOfUnity m ℚ_[p]) := by
  have hsub_zmod : Subsingleton (rootsOfUnity m (ZMod p)) := by
    refine ⟨fun η₁ η₂ ↦ ?_⟩
    have heq1 : ∀ η : rootsOfUnity m (ZMod p), η = 1 := by
      intro η
      have hm_pow : (η : (ZMod p)ˣ) ^ m = 1 := (mem_rootsOfUnity m _).mp η.2
      have hp_pow : (η : (ZMod p)ˣ) ^ (p - 1) = 1 :=
        ZMod.units_pow_card_sub_one_eq_one p (η : (ZMod p)ˣ)
      have hord_dvd : orderOf (η : (ZMod p)ˣ) ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hm_pow)
          (orderOf_dvd_iff_pow_eq_one.mpr hp_pow)
      exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd))
    rw [heq1 η₁, heq1 η₂]
  exact (padicRootsOfUnityEquivOfNotDvd p m hmp).toEquiv.subsingleton

/-- Under $p \nmid m$ and $\gcd(m, p - 1) = 1$, $|\mu_m(\mathbb{Q}_p)| = 1$
(`\label{prop:ppr-tame-sharpness}`). -/
theorem card_rootsOfUnity_padic_eq_one_of_coprime (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]
    (hmp : ¬ p ∣ m) (hcop : Nat.Coprime m (p - 1)) :
    Nat.card (rootsOfUnity m ℚ_[p]) = 1 := by
  let _ : Subsingleton (rootsOfUnity m ℚ_[p]) :=
    subsingleton_rootsOfUnity_padic_of_coprime p m hmp hcop
  exact Nat.card_unique

/-- Sharpness witness: $3 \nmid 5 - 1$ (`\label{prop:ppr-tame-sharpness}`). -/
theorem not_three_dvd_five_sub_one : ¬ 3 ∣ 5 - 1 := by
  decide

/-- **Sharpness at $(p, m) = (5, 3)$** (`\label{prop:ppr-tame-sharpness}`): since $3 \nmid 5 - 1$,
$\mu_3(\mathbb{Q}_5)$ is a `Subsingleton` containing only $1$. -/
theorem subsingleton_rootsOfUnity_three_padic_five :
    Subsingleton (rootsOfUnity 3 ℚ_[5]) :=
  subsingleton_rootsOfUnity_padic_of_coprime 5 3 (by decide) (by decide)

/-- Sharpness cardinality at $(p, m) = (5, 3)$: $|\mu_3(\mathbb{Q}_5)| = 1$
(`\label{prop:ppr-tame-sharpness}`). -/
theorem card_rootsOfUnity_three_padic_five :
    Nat.card (rootsOfUnity 3 ℚ_[5]) = 1 :=
  card_rootsOfUnity_padic_eq_one_of_coprime 5 3 (by decide) (by decide)

end ConcreteWitnessesAndSharpness

end NumberTheory.KTheory.PadicPowerResidue
end
