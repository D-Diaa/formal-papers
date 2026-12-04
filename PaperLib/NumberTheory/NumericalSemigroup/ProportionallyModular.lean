module

public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Proportionally Modular Numerical Semigroups and Toms Decompositions

This module develops quotient numerical semigroups `S / n`, proportionally modular and modular
numerical semigroups `S(a, b, c) = {x ∈ ℕ | (a * x) % b ≤ c * x}`, the Rosales–Urbano-Blanco
characterization of proportionally modular semigroups as quotients `⟨α₁, α₂⟩ / n` of two-generator
numerical semigroups, systems of proportionally modular numerical semigroups (finite intersections),
and the Rosales–García-Sánchez theorem identifying systems of proportionally modular semigroups with
Toms decompositions `(⨅ i, ⟨α₁ i, α₂ i⟩) / n` having pairwise coprime parameters, together with the
benchmarks `S(5, 8, 2) = ⟨2, 5⟩` and `¬ (⟨6, 21, 28⟩).IsSystemPropModular`.

## Main declarations

- `AddSubmonoid.quotientNat`, `AddSubmonoid.mem_quotientNat_iff`, `AddSubmonoid.quotientNat_iInf`,
  `AddSubmonoid.quotientNat_mul`, `AddSubmonoid.IsNumericalSemigroup.quotientNat`: quotient `S / n`
  via preimage under left multiplication, lattice compatibility, and finite-complement preservation.
- `AddSubmonoid.propModSemigroup`, `AddSubmonoid.mem_propModSemigroup_iff_exists_nat`,
  `AddSubmonoid.IsProportionallyModular`, `AddSubmonoid.isProportionallyModular_and_ne_top_iff`,
  `AddSubmonoid.IsModularNumerical`, `AddSubmonoid.isModularNumerical_and_ne_top_iff`:
  proportionally modular submonoids `S(a, b, c)`, lattice-cone characterization, and reduced
  parameters `0 < c < a < b` for proper proportionally modular and modular numerical semigroups.
- `AddSubmonoid.mem_quotientNat_closure_pair_iff_exists_nat`,
  `AddSubmonoid.isProportionallyModular_quotientNat_closure_pair`,
  `AddSubmonoid.exists_toms_block_of_lt`,
  `AddSubmonoid.isProportionallyModular_iff_exists_quotient_closure_pair`,
  `AddSubmonoid.isProportionallyModular_iff_exists_pairwise_coprime_quotient`: lattice-cone
  characterization of `⟨q₁, q₂⟩ / (p₂ q₁ - p₁ q₂)`, uniform-prime pairwise-coprime quotient
  representation for proper `S(a, b, c)`, and the Rosales–Urbano-Blanco equivalence.
- `AddSubmonoid.IsSystemPropModular`, `AddSubmonoid.HasTomsDecomposition`,
  `AddSubmonoid.IsSystemPropModular.exists_toms_decomposition_two_le`,
  `AddSubmonoid.isSystemPropModular_iff_hasTomsDecomposition`: systems of proportionally modular
  semigroups, Toms decompositions, and the Rosales–García-Sánchez theorem.
- `AddSubmonoid.propModSemigroup_five_eight_two`,
  `AddSubmonoid.isProportionallyModular_closure_two_five`,
  `AddSubmonoid.mem_37_of_isProportionallyModular_of_subset`,
  `AddSubmonoid.not_isSystemPropModular_closure_six_twentyOne_twentyEight`: explicit evaluation
  `S(5, 8, 2) = ⟨2, 5⟩` and obstruction proving `⟨6, 21, 28⟩` is not an SPM semigroup.

## References

- J. C. Rosales, P. A. García-Sánchez, J. I. García-García, and J. M. Urbano-Blanco,
  *Proportionally modular Diophantine inequalities*, J. Number Theory **103** (2003), 281–294.
- J. C. Rosales and J. M. Urbano-Blanco, *Proportionally modular Diophantine inequalities and full
  semigroups*, Semigroup Forum **72** (2006), 362–374.
- A. S. Toms, *Strongly perforated K₀-groups of simple C\*-algebras*, Canad. Math. Bull. **46**
  (2003), 457–472.
- J. C. Rosales and P. A. García-Sánchez, *Numerical semigroups having a Toms decomposition*,
  Canad. Math. Bull. **51** (2008), no. 1, 134–139.
- M. Delgado, P. A. García-Sánchez, J. C. Rosales, and J. M. Urbano-Blanco, *Systems of
  proportionally modular Diophantine inequalities*, Semigroup Forum **76** (2008), 469–488.
-/

@[expose] public section

namespace AddSubmonoid

/-! ### 1. Quotient Numerical Semigroups -/

section QuotientNat

/-- The quotient `S / n = {ℓ ∈ ℕ | n * ℓ ∈ S}` of `S : AddSubmonoid ℕ` by `n : ℕ`. -/
def quotientNat (S : AddSubmonoid ℕ) (n : ℕ) : AddSubmonoid ℕ := S.comap (AddMonoidHom.mulLeft n)

/-- Unfolding identity for `AddSubmonoid.quotientNat`. -/
theorem quotientNat_def (S : AddSubmonoid ℕ) (n : ℕ) :
    S.quotientNat n = S.comap (AddMonoidHom.mulLeft n) := rfl

/-- Membership in `S.quotientNat n`: `ℓ ∈ S.quotientNat n ↔ n * ℓ ∈ S`. -/
@[simp, grind =] theorem mem_quotientNat_iff {S : AddSubmonoid ℕ} {n ℓ : ℕ} :
    ℓ ∈ S.quotientNat n ↔ n * ℓ ∈ S := Iff.rfl

/-- Taking the quotient by `1` leaves any additive submonoid of `ℕ` unchanged. -/
@[simp] theorem quotientNat_one (S : AddSubmonoid ℕ) : S.quotientNat 1 = S := by ext x; simp

/-- The quotient of the full submonoid `⊤` by any `n : ℕ` is `⊤`. -/
@[simp] theorem quotientNat_top (n : ℕ) : (⊤ : AddSubmonoid ℕ).quotientNat n = ⊤ := by ext x; simp

/-- Because `0 ∈ S` for every `S : AddSubmonoid ℕ`, the quotient by `0` is `⊤`. -/
@[simp] theorem quotientNat_zero_of_zero_mem (S : AddSubmonoid ℕ) : S.quotientNat 0 = ⊤ := by
  ext x; simp

/-- Taking the quotient by `n` is monotone with respect to inclusion of submonoids. -/
theorem quotientNat_mono {S T : AddSubmonoid ℕ} (h : S ≤ T) (n : ℕ) :
    S.quotientNat n ≤ T.quotientNat n := fun _ hx ↦ h hx

/-- Quotient by `n` distributes over binary intersection of submonoids of `ℕ`. -/
theorem quotientNat_inf (S T : AddSubmonoid ℕ) (n : ℕ) :
    (S ⊓ T).quotientNat n = S.quotientNat n ⊓ T.quotientNat n := rfl

/-- Quotient by `n` commutes with arbitrary indexed intersections of submonoids of `ℕ`. -/
theorem quotientNat_iInf {ι : Sort*} (S : ι → AddSubmonoid ℕ) (n : ℕ) :
    (⨅ i, S i).quotientNat n = ⨅ i, (S i).quotientNat n := by ext x; simp

/-- Iterated quotients satisfy `S / (m * n) = (S / m) / n`. -/
theorem quotientNat_mul (S : AddSubmonoid ℕ) (m n : ℕ) :
    S.quotientNat (m * n) = (S.quotientNat m).quotientNat n := by ext x; simp [mul_assoc]

/-- The binary intersection of two numerical semigroups is a numerical semigroup. -/
theorem IsNumericalSemigroup.inf {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hT : T.IsNumericalSemigroup) : (S ⊓ T).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def, AddSubmonoid.coe_inf, Set.compl_inter]
  exact ((isNumericalSemigroup_def S).mp hS).union ((isNumericalSemigroup_def T).mp hT)

/-- Any finite indexed intersection of numerical semigroups is a numerical semigroup. -/
theorem IsNumericalSemigroup.iInf {ι : Sort*} [Finite ι] {S : ι → AddSubmonoid ℕ}
    (hS : ∀ i, (S i).IsNumericalSemigroup) : (⨅ i, S i).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def, AddSubmonoid.coe_iInf, Set.compl_iInter]
  exact Set.finite_iUnion fun i ↦ (isNumericalSemigroup_def (S i)).mp (hS i)

/-- For every numerical semigroup `S` and `0 < n`, `S.quotientNat n` is a numerical semigroup. -/
theorem IsNumericalSemigroup.quotientNat {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {n : ℕ} (hn : 0 < n) : (S.quotientNat n).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_iff_exists_bound] at hS ⊢; rcases hS with ⟨c, hc⟩
  exact ⟨c, fun ℓ hℓ ↦ hc (n * ℓ) (le_trans (by omega : c ≤ 1 * ℓ) (Nat.mul_le_mul_right ℓ hn))⟩

end QuotientNat

/-! ### 2. Proportionally Modular and Modular Numerical Semigroups -/

section PropModSemigroup

private lemma eq_top_iff_one_mem (S : AddSubmonoid ℕ) : S = ⊤ ↔ 1 ∈ S :=
  ⟨fun h ↦ h ▸ mem_top 1, fun h1 ↦ top_unique fun x _ ↦ by simpa using nsmul_mem h1 x⟩

/-- The proportionally modular additive submonoid `S(a, b, c) = {x ∈ ℕ | (a * x) % b ≤ c * x}`. -/
def propModSemigroup (a b c : ℕ) : AddSubmonoid ℕ where
  carrier := {x : ℕ | (a * x) % b ≤ c * x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (a * x) % b ≤ c * x at hx; change (a * y) % b ≤ c * y at hy
    calc
      (a * (x + y)) % b = ((a * x) % b + (a * y) % b) % b := by rw [mul_add, Nat.add_mod]
      _ ≤ (a * x) % b + (a * y) % b := Nat.mod_le _ _
      _ ≤ c * (x + y) := by rw [mul_add]; exact add_le_add hx hy

/-- Carrier characterization of `AddSubmonoid.propModSemigroup`. -/
theorem propModSemigroup_def (a b c : ℕ) :
    (propModSemigroup a b c : Set ℕ) = {x : ℕ | (a * x) % b ≤ c * x} := rfl

/-- Membership in `propModSemigroup a b c`: `x ∈ propModSemigroup a b c ↔ (a * x) % b ≤ c * x`. -/
@[simp, grind =]
theorem mem_propModSemigroup_iff {a b c x : ℕ} :
    x ∈ propModSemigroup a b c ↔ (a * x) % b ≤ c * x := Iff.rfl

/-- Reducing `a` modulo `b` leaves `propModSemigroup a b c` unchanged. -/
theorem propModSemigroup_mod_left (a b c : ℕ) :
    propModSemigroup (a % b) b c = propModSemigroup a b c := by ext x; simp [Nat.mod_mul_mod]

/-- When `0 < b` and `0 < c`, `propModSemigroup a b c` has finite complement in `ℕ`. -/
theorem isNumericalSemigroup_propModSemigroup {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    (propModSemigroup a b c).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_iff_exists_bound]
  refine ⟨b, fun x hx ↦ ?_⟩
  have hlt : (a * x) % b < b := Nat.mod_lt (a * x) hb
  exact le_trans (by omega : (a * x) % b ≤ 1 * x) (Nat.mul_le_mul_right x hc)

/-- For `0 < b`, `propModSemigroup a b c` equals `⊤` if and only if `a % b ≤ c`. -/
theorem propModSemigroup_eq_top_iff {a b c : ℕ} (hb : 0 < b) :
    propModSemigroup a b c = ⊤ ↔ a % b ≤ c := by
  rw [← propModSemigroup_mod_left a b c, eq_top_iff_one_mem, mem_propModSemigroup_iff,
    mul_one, mul_one, Nat.mod_eq_of_lt (Nat.mod_lt a hb)]

/-- When `c < a < b`, `1` does not belong to `propModSemigroup a b c`. -/
theorem one_notMem_propModSemigroup_of_lt {a b c : ℕ} (hca : c < a) (hab : a < b) :
    1 ∉ propModSemigroup a b c := by
  rw [mem_propModSemigroup_iff, mul_one, mul_one, Nat.mod_eq_of_lt hab]; omega

/-- When `c < a < b`, `propModSemigroup a b c` is a proper submonoid of `ℕ`. -/
theorem propModSemigroup_ne_top_of_lt {a b c : ℕ} (hca : c < a) (hab : a < b) :
    propModSemigroup a b c ≠ ⊤ :=
  fun h ↦ one_notMem_propModSemigroup_of_lt hca hab (h ▸ mem_top 1)

/-- Two-sided lattice-cone characterization of `propModSemigroup a b c` when `c ≤ a` and `0 < b`:
`x ∈ S(a, b, c)` if and only if there exists `y : ℕ` with `(a - c) * x ≤ b * y ≤ a * x`. -/
theorem mem_propModSemigroup_iff_exists_nat {a b c x : ℕ} (hca : c ≤ a) (hb : 0 < b) :
    x ∈ propModSemigroup a b c ↔ ∃ y : ℕ, (a - c) * x ≤ b * y ∧ b * y ≤ a * x := by
  rw [mem_propModSemigroup_iff]
  have hdiv : b * ((a * x) / b) + (a * x) % b = a * x := Nat.div_add_mod (a * x) b
  have hsub : (a - c) * x + c * x = a * x := by rw [← add_mul, Nat.sub_add_cancel hca]
  refine ⟨fun hx ↦ ⟨(a * x) / b, by omega, by omega⟩, fun ⟨y, hy₁, hy₂⟩ ↦ ?_⟩
  have hy_le : b * y ≤ b * ((a * x) / b) :=
    Nat.mul_le_mul_left b ((Nat.le_div_iff_mul_le hb).mpr (by linarith))
  omega

/-- `S : AddSubmonoid ℕ` is *proportionally modular* if `S = S(a, b, c)` for `0 < a, b, c`. -/
def IsProportionallyModular (S : AddSubmonoid ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ S = propModSemigroup a b c

/-- Unfolding identity for `AddSubmonoid.IsProportionallyModular`. -/
theorem isProportionallyModular_def (S : AddSubmonoid ℕ) :
    S.IsProportionallyModular =
      (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ S = propModSemigroup a b c) := rfl

/-- Equivalence unfolding `AddSubmonoid.IsProportionallyModular`. -/
@[grind =] theorem isProportionallyModular_iff {S : AddSubmonoid ℕ} :
    S.IsProportionallyModular ↔
      ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ S = propModSemigroup a b c := Iff.rfl

/-- Every proportionally modular submonoid of `ℕ` is a numerical semigroup. -/
theorem IsProportionallyModular.isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsProportionallyModular) : S.IsNumericalSemigroup := by
  rcases hS with ⟨_, _, _, -, hb, hc, rfl⟩; exact isNumericalSemigroup_propModSemigroup hb hc

/-- The full submonoid `⊤` is proportionally modular (`⊤ = propModSemigroup 1 1 1`). -/
@[simp] theorem isProportionallyModular_top : (⊤ : AddSubmonoid ℕ).IsProportionallyModular :=
  ⟨1, 1, 1, Nat.one_pos, Nat.one_pos, Nat.one_pos,
    ((propModSemigroup_eq_top_iff Nat.one_pos).mpr (by omega)).symm⟩

/-- Whenever `0 < b` and `0 < c`, `propModSemigroup a b c` is proportionally modular. -/
theorem isProportionallyModular_propModSemigroup {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    (propModSemigroup a b c).IsProportionallyModular := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [(propModSemigroup_eq_top_iff hb).mpr (by rw [Nat.zero_mod]; omega)]
    exact isProportionallyModular_top
  · exact ⟨a, b, c, ha, hb, hc, rfl⟩

/-- Proper proportionally modular numerical semigroups are precisely `propModSemigroup a b c` with
`0 < c < a < b`. -/
theorem isProportionallyModular_and_ne_top_iff {S : AddSubmonoid ℕ} :
    (S.IsProportionallyModular ∧ S ≠ ⊤) ↔
      ∃ a b c : ℕ, 0 < c ∧ c < a ∧ a < b ∧ S = propModSemigroup a b c := by
  refine ⟨?_, fun ⟨a, b, c, hc, hca, hab, hS⟩ ↦
    hS ▸ ⟨⟨a, b, c, by omega, by omega, hc, rfl⟩, propModSemigroup_ne_top_of_lt hca hab⟩⟩
  rintro ⟨⟨a, b, c, -, hb, hc, rfl⟩, hne⟩
  have hnot : ¬ a % b ≤ c := mt (propModSemigroup_eq_top_iff hb).mpr hne
  exact ⟨a % b, b, c, hc, by omega, Nat.mod_lt a hb, (propModSemigroup_mod_left a b c).symm⟩

/-- `S : AddSubmonoid ℕ` is *modular* if `S = S(a, b, 1)` for some `0 < a` and `0 < b`. -/
def IsModularNumerical (S : AddSubmonoid ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ S = propModSemigroup a b 1

/-- Unfolding identity for `AddSubmonoid.IsModularNumerical`. -/
theorem isModularNumerical_def (S : AddSubmonoid ℕ) :
    S.IsModularNumerical = (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ S = propModSemigroup a b 1) := rfl

/-- Equivalence unfolding `AddSubmonoid.IsModularNumerical`. -/
@[grind =] theorem isModularNumerical_iff {S : AddSubmonoid ℕ} :
    S.IsModularNumerical ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ S = propModSemigroup a b 1 := Iff.rfl

/-- Every modular numerical semigroup is proportionally modular. -/
theorem IsModularNumerical.isProportionallyModular {S : AddSubmonoid ℕ}
    (hS : S.IsModularNumerical) : S.IsProportionallyModular := by
  rcases hS with ⟨a, b, ha, hb, rfl⟩; exact ⟨a, b, 1, ha, hb, Nat.one_pos, rfl⟩

/-- Every modular numerical semigroup has finite complement in `ℕ`. -/
theorem IsModularNumerical.isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsModularNumerical) : S.IsNumericalSemigroup :=
  hS.isProportionallyModular.isNumericalSemigroup

/-- The full submonoid `⊤` is modular (`⊤ = propModSemigroup 1 1 1`). -/
@[simp] theorem isModularNumerical_top : (⊤ : AddSubmonoid ℕ).IsModularNumerical :=
  ⟨1, 1, Nat.one_pos, Nat.one_pos,
    ((propModSemigroup_eq_top_iff Nat.one_pos).mpr (by omega)).symm⟩

/-- Proper modular numerical semigroups are precisely `propModSemigroup a b 1` with `1 < a < b`. -/
theorem isModularNumerical_and_ne_top_iff {S : AddSubmonoid ℕ} :
    (S.IsModularNumerical ∧ S ≠ ⊤) ↔
      ∃ a b : ℕ, 1 < a ∧ a < b ∧ S = propModSemigroup a b 1 := by
  refine ⟨?_, fun ⟨a, b, ha, hab, hS⟩ ↦
    hS ▸ ⟨⟨a, b, by omega, by omega, rfl⟩, propModSemigroup_ne_top_of_lt ha hab⟩⟩
  rintro ⟨⟨a, b, -, hb, rfl⟩, hne⟩
  have hnot : ¬ a % b ≤ 1 := mt (propModSemigroup_eq_top_iff hb).mpr hne
  exact ⟨a % b, b, by omega, Nat.mod_lt a hb, (propModSemigroup_mod_left a b 1).symm⟩

end PropModSemigroup

/-! ### 3. Rosales–Urbano-Blanco Quotient Characterization -/

section RosalesUrbanoBlanco

/-- Lattice-cone characterization of a quotient of a coprime two-generator submonoid: for
`0 < q₁`, `0 < q₂` with `Nat.Coprime q₁ q₂` and `p₁ * q₂ < p₂ * q₁`, an element `x : ℕ` lies in
`(closure {q₁, q₂}).quotientNat (p₂ * q₁ - p₁ * q₂)` if and only if there exists `y : ℕ` with
`p₁ * x ≤ q₁ * y` and `q₂ * y ≤ p₂ * x`. -/
theorem mem_quotientNat_closure_pair_iff_exists_nat {p₁ p₂ q₁ q₂ x : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) (hdet : p₁ * q₂ < p₂ * q₁) :
    x ∈ (closure ({q₁, q₂} : Set ℕ)).quotientNat (p₂ * q₁ - p₁ * q₂) ↔
      ∃ y : ℕ, p₁ * x ≤ q₁ * y ∧ q₂ * y ≤ p₂ * x := by
  rw [mem_quotientNat_iff, mem_closure_pair]
  constructor
  · rintro ⟨k₁, k₂, hk⟩
    simp only [smul_eq_mul] at hk
    have hk₁ : k₁ ≤ p₂ * x := by
      refine Nat.le_of_mul_le_mul_right ?_ hq₁
      calc
        k₁ * q₁ ≤ (p₂ * q₁ - p₁ * q₂) * x := by omega
        _ ≤ (p₂ * q₁) * x := Nat.mul_le_mul_right x (Nat.sub_le _ _)
        _ = (p₂ * x) * q₁ := by ring
    have h_eq : q₁ * (p₂ * x - k₁) = q₂ * (p₁ * x + k₂) := by
      zify [hk₁, hdet.le] at hk ⊢; linarith
    have hdvd : q₂ ∣ p₂ * x - k₁ := hcop.symm.dvd_of_dvd_mul_left ⟨p₁ * x + k₂, h_eq⟩
    have hy_mul : q₂ * ((p₂ * x - k₁) / q₂) = p₂ * x - k₁ := Nat.mul_div_cancel' hdvd
    refine ⟨(p₂ * x - k₁) / q₂, ?_, by omega⟩
    have hq₁_eq : q₁ * ((p₂ * x - k₁) / q₂) = p₁ * x + k₂ := by
      refine Nat.eq_of_mul_eq_mul_left hq₂ ?_
      calc
        q₂ * (q₁ * ((p₂ * x - k₁) / q₂)) = q₁ * (q₂ * ((p₂ * x - k₁) / q₂)) := by ring
        _ = q₂ * (p₁ * x + k₂) := by rw [hy_mul, h_eq]
    omega
  · rintro ⟨y, hy₁, hy₂⟩
    refine ⟨p₂ * x - q₂ * y, q₁ * y - p₁ * x, ?_⟩
    simp only [smul_eq_mul]; zify [hy₁, hy₂, hdet.le]; ring

private lemma exists_pos_mul_mod_eq_one {α₁ α₂ : ℕ} (hα₁ : 2 ≤ α₁) (hcop : Nat.Coprime α₁ α₂) :
    ∃ u : ℕ, 0 < u ∧ (u * α₂) % α₁ = 1 := by
  have hbez : (α₁ : ℤ) * Int.gcdA α₁ α₂ + (α₂ : ℤ) * Int.gcdB α₁ α₂ = 1 := by
    have h := Int.gcd_eq_gcd_ab α₁ α₂
    simp only [Int.gcd_natCast_natCast, hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let u₀ : ℤ := Int.gcdB α₁ α₂ % (α₁ : ℤ)
  let u : ℕ := u₀.toNat
  have hu_cast : (u : ℤ) = u₀ := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hmod_int : ((u : ℤ) * (α₂ : ℤ)) % (α₁ : ℤ) = 1 := by
    have hdiv := (Int.mul_ediv_add_emod (Int.gcdB α₁ α₂) (α₁ : ℤ)).symm
    have hcong : (u : ℤ) * (α₂ : ℤ) =
        1 + (α₁ : ℤ) * (-Int.gcdA α₁ α₂ - (α₂ : ℤ) * (Int.gcdB α₁ α₂ / (α₁ : ℤ))) := by
      rw [hu_cast]; linear_combination hbez - (α₂ : ℤ) * hdiv
    rw [hcong, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hmod_nat : (u * α₂) % α₁ = 1 := by exact_mod_cast hmod_int
  rcases Nat.eq_zero_or_pos u with hu0 | hpos
  · rw [hu0] at hmod_nat; simp at hmod_nat
  · exact ⟨u, hpos, hmod_nat⟩

/-- Rosales–Urbano-Blanco converse direction: for coprime `0 < α₁`, `0 < α₂` and any `0 < n`, the
quotient `(closure {α₁, α₂}).quotientNat n` is proportionally modular. -/
theorem isProportionallyModular_quotientNat_closure_pair {α₁ α₂ n : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hn : 0 < n) (hcop : Nat.Coprime α₁ α₂) :
    ((closure ({α₁, α₂} : Set ℕ)).quotientNat n).IsProportionallyModular := by
  by_cases h1 : α₁ = 1
  · subst h1
    rw [(eq_top_iff_one_mem _).mpr (subset_closure (by simp)), quotientNat_top]
    exact isProportionallyModular_top
  by_cases h2 : α₂ = 1
  · subst h2
    rw [(eq_top_iff_one_mem _).mpr (subset_closure (by simp)), quotientNat_top]
    exact isProportionallyModular_top
  obtain ⟨u, hu_pos, hu_mod⟩ := exists_pos_mul_mod_eq_one (by omega) hcop
  refine ⟨u * α₂ * n, α₁ * α₂, n, by positivity, by positivity, hn, ?_⟩
  ext x
  rw [mem_quotientNat_iff, mem_propModSemigroup_iff]
  set m : ℕ := n * x
  set r : ℕ := (u * m) % α₁
  rw [show (u * α₂ * n * x) % (α₁ * α₂) = α₂ * r by
    rw [show u * α₂ * n * x = α₂ * (u * m) by ring, mul_comm α₁ α₂, Nat.mul_mod_mul_left],
    mem_closure_pair]
  constructor
  · rintro ⟨k₁, k₂, hk⟩
    simp only [smul_eq_mul] at hk
    let q : ℕ := k₂ / α₁
    let r' : ℕ := k₂ % α₁
    have hm_eq : m = r' * α₂ + (k₁ + q * α₂) * α₁ := by
      rw [← hk, (Nat.mod_add_div k₂ α₁).symm]; ring
    have hr_eq : r = r' := by
      calc
        r = (u * α₂ * r' + u * (k₁ + q * α₂) * α₁) % α₁ := by
          dsimp only [r]; congr 1; rw [hm_eq]; ring
        _ = (((u * α₂) % α₁) * (r' % α₁)) % α₁ := by rw [Nat.add_mul_mod_self_right, Nat.mul_mod]
        _ = r' := by rw [hu_mod, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt k₂ hα₁)]
    rw [hr_eq, hm_eq, mul_comm α₂ r']; exact Nat.le_add_right _ _
  · intro hle
    have hr_mod : (α₂ * r) % α₁ = m % α₁ := by
      calc
        (α₂ * r) % α₁ = (α₂ * (u * m)) % α₁ := Nat.mul_mod_mod _ _ _
        _ = (((u * α₂) % α₁) * (m % α₁)) % α₁ := by rw [← mul_assoc, mul_comm α₂ u, Nat.mul_mod]
        _ = m % α₁ := by rw [hu_mod, one_mul, Nat.mod_mod]
    have hdvd : α₁ ∣ m - α₂ * r := by
      have h1_div := Nat.div_add_mod m α₁
      have h2_div := Nat.div_add_mod (α₂ * r) α₁
      have hq_le : (α₂ * r) / α₁ ≤ m / α₁ := Nat.div_le_div_right hle
      exact ⟨m / α₁ - (α₂ * r) / α₁, by rw [Nat.mul_sub_left_distrib]; omega⟩
    refine ⟨(m - α₂ * r) / α₁, r, ?_⟩
    simp only [smul_eq_mul]; rw [Nat.div_mul_cancel hdvd, mul_comm r α₂]
    exact Nat.sub_add_cancel hle

private lemma propModSemigroup_eq_quotientNat_of_cone_bounds {a b c P d₁ p₁ q₁ α₂ p₂N : ℕ}
    (hc : 0 < c) (hca : c < a) (hb : 0 < b) (hd₁ : 0 < d₁)
    (hq₁_pos : 0 < q₁) (hα₂_pos : 0 < α₂) (hP_pos : 0 < P)
    (hq₁_mul : q₁ * d₁ = b) (hp₁_mul : p₁ * d₁ = a - c)
    (hcop : Nat.Coprime q₁ α₂) (hdet_nat : p₂N * q₁ = p₁ * α₂ + P)
    (hlow_mul : P * b ^ 2 < q₁ * (b * c + 1) * α₂) (hhigh_mul : q₁ * c * α₂ ≤ P * b) :
    propModSemigroup a b c = (closure ({q₁, α₂} : Set ℕ)).quotientNat P := by
  have hdet_lt : p₁ * α₂ < p₂N * q₁ := by omega
  have hdet_sub : p₂N * q₁ - p₁ * α₂ = P := by omega
  have hac : (a - c) + c = a := Nat.sub_add_cancel hca.le
  have hbp₂_q₁ : (b * p₂N) * q₁ = q₁ * (a - c) * α₂ + P * b := by
    have hbp₁ : b * p₁ = q₁ * (a - c) := by rw [← hq₁_mul, ← hp₁_mul]; ring
    calc
      (b * p₂N) * q₁ = b * (p₁ * α₂ + P) := by rw [← hdet_nat]; ring
      _ = q₁ * (a - c) * α₂ + P * b := by rw [← hbp₁]; ring
  have ha_α₂_le : a * α₂ ≤ b * p₂N := by
    refine Nat.le_of_mul_le_mul_right ?_ hq₁_pos
    have hsplit : (a * α₂) * q₁ = q₁ * (a - c) * α₂ + q₁ * c * α₂ := by
      calc
        (a * α₂) * q₁ = ((a - c + c) * α₂) * q₁ := by rw [hac]
        _ = q₁ * (a - c) * α₂ + q₁ * c * α₂ := by ring
    rw [hsplit, hbp₂_q₁]; exact Nat.add_le_add_left hhigh_mul _
  rw [← hdet_sub]
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy₁, hy₂⟩ := (mem_propModSemigroup_iff_exists_nat hca.le hb).mp hx
    rw [mem_quotientNat_closure_pair_iff_exists_nat hq₁_pos hα₂_pos hcop hdet_lt]
    refine ⟨y, Nat.le_of_mul_le_mul_right ?_ hd₁, Nat.le_of_mul_le_mul_left ?_ hb⟩
    · calc
        (p₁ * x) * d₁ = (a - c) * x := by rw [← hp₁_mul]; ring
        _ ≤ b * y := hy₁
        _ = (q₁ * y) * d₁ := by rw [← hq₁_mul]; ring
    · calc
        b * (α₂ * y) = α₂ * (b * y) := by ring
        _ ≤ (a * α₂) * x := by rw [mul_comm a α₂, mul_assoc]; exact Nat.mul_le_mul_left α₂ hy₂
        _ ≤ b * (p₂N * x) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right x ha_α₂_le
  · intro hx
    by_cases hxb : b ≤ x
    · rw [mem_propModSemigroup_iff]
      have hlt : (a * x) % b < b := Nat.mod_lt (a * x) hb
      exact le_trans (by omega : (a * x) % b ≤ 1 * x) (Nat.mul_le_mul_right x hc)
    · obtain ⟨y, hy₁, hy₂⟩ :=
        (mem_quotientNat_closure_pair_iff_exists_nat hq₁_pos hα₂_pos hcop hdet_lt).mp hx
      rw [mem_propModSemigroup_iff_exists_nat hca.le hb]
      refine ⟨y, ?_, ?_⟩
      · calc
          (a - c) * x = (p₁ * x) * d₁ := by rw [← hp₁_mul]; ring
          _ ≤ (q₁ * y) * d₁ := Nat.mul_le_mul_right d₁ hy₁
          _ = b * y := by rw [← hq₁_mul]; ring
      · by_contra hgt
        have hby : a * x + 1 ≤ b * y := by omega
        have hstep₁ : (a * x + 1) * α₂ * q₁ ≤ (q₁ * (a - c) * α₂ + P * b) * x := by
          calc
            (a * x + 1) * α₂ * q₁ ≤ b * (α₂ * y) * q₁ := by
              rw [show b * (α₂ * y) * q₁ = (b * y) * α₂ * q₁ by ring]
              exact Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_right α₂ hby)
            _ ≤ b * (p₂N * x) * q₁ := Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left b hy₂)
            _ = (q₁ * (a - c) * α₂ + P * b) * x := by rw [← hbp₂_q₁]; ring
        have hbx : x ≤ b := by omega
        zify [hca.le, hbx] at hstep₁ hhigh_mul hlow_mul
        have hremZ : (0 : ℤ) ≤ ((b : ℤ) - x) * ((P : ℤ) * b - q₁ * c * α₂) :=
          mul_nonneg (by linarith) (by linarith)
        linarith

/-- Uniform-prime quotient representation of a proper proportionally modular semigroup: given
`0 < c < a < b` and any prime `P > 2 * b ^ 3 * c * (b * c + 1) + b + 2`, there exist `α₁, α₂ ≥ 2`
such that `(P, α₁, α₂)` are pairwise coprime and `propModSemigroup a b c = ⟨α₁, α₂⟩ / P`. -/
theorem exists_toms_block_of_lt {a b c P : ℕ} (hc : 0 < c) (hca : c < a) (hab : a < b)
    (hP : Nat.Prime P) (hP_gt : 2 * b ^ 3 * c * (b * c + 1) + b + 2 < P) :
    ∃ α₁ α₂ : ℕ, 2 ≤ α₁ ∧ 2 ≤ α₂ ∧ Nat.Coprime α₁ α₂ ∧ Nat.Coprime P α₁ ∧ Nat.Coprime P α₂ ∧
      propModSemigroup a b c = (closure ({α₁, α₂} : Set ℕ)).quotientNat P := by
  have hb : 0 < b := by omega
  let d₁ : ℕ := Nat.gcd b (a - c)
  have hd₁ : 0 < d₁ := Nat.gcd_pos_of_pos_left (a - c) hb
  let q₁ : ℕ := b / d₁
  let p₁ : ℕ := (a - c) / d₁
  have hq₁_mul : q₁ * d₁ = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b (a - c))
  have hp₁_mul : p₁ * d₁ = a - c := Nat.div_mul_cancel (Nat.gcd_dvd_right b (a - c))
  have hp₁_pos : 1 ≤ p₁ := by
    rcases Nat.eq_zero_or_pos p₁ with hpz | hpos
    · rw [hpz, zero_mul] at hp₁_mul; omega
    · exact hpos
  have hp₁_lt_q₁ : p₁ < q₁ := by
    by_contra hge; have := Nat.mul_le_mul_right d₁ (by omega : q₁ ≤ p₁); omega
  have hq₁_two : 2 ≤ q₁ := by omega
  have hq₁_le_b : q₁ ≤ b := Nat.div_le_self b d₁
  have hcop_q₁_p₁ : Nat.Coprime q₁ p₁ := Nat.coprime_div_gcd_div_gcd hd₁
  have hcop_P_q₁ : Nat.Coprime P q₁ :=
    hP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  let u₀ : ℤ := Int.gcdA q₁ p₁; let v₀ : ℤ := -Int.gcdB q₁ p₁
  have hbez : u₀ * (q₁ : ℤ) - v₀ * (p₁ : ℤ) = 1 := by
    have h := Int.gcd_eq_gcd_ab q₁ p₁
    simp only [Int.gcd_natCast_natCast, hcop_q₁_p₁.gcd_eq_one, Nat.cast_one] at h
    dsimp only [u₀, v₀]; linarith
  let aP : ℤ := Int.gcdA P q₁; let bP : ℤ := Int.gcdB P q₁
  have hbezP : (P : ℤ) * aP + (q₁ : ℤ) * bP = 1 := by
    have h := Int.gcd_eq_gcd_ab P q₁
    simp only [Int.gcd_natCast_natCast, hcop_P_q₁.gcd_eq_one, Nat.cast_one] at h
    dsimp only [aP, bP]; linarith
  let q₂Z : ℤ → ℤ := fun t ↦ (P : ℤ) * v₀ + t * (q₁ : ℤ)
  let p₂Z : ℤ → ℤ := fun t ↦ (P : ℤ) * u₀ + t * (p₁ : ℤ)
  have hdetZ (t : ℤ) : p₂Z t * (q₁ : ℤ) - (p₁ : ℤ) * q₂Z t = (P : ℤ) := by
    dsimp only [p₂Z, q₂Z]; linear_combination (P : ℤ) * hbez
  have hisCoprimeZ (t : ℤ) : IsCoprime (q₁ : ℤ) (q₂Z t) := by
    refine ⟨u₀ * ((P : ℤ) * aP + (q₁ : ℤ) * bP) - v₀ * (p₁ : ℤ) * bP + (p₁ : ℤ) * aP * t,
      -(p₁ : ℤ) * aP, ?_⟩
    dsimp only [q₂Z]; linear_combination ((u₀ * (q₁ : ℤ) - v₀ * (p₁ : ℤ)) * hbezP) + hbez
  let D₁ : ℕ := q₁ * (b * c + 1)
  have hD₁_pos : 0 < D₁ := by positivity
  let A_low : ℕ := (P * b ^ 2) / D₁ + 1; let A_high : ℕ := (P * b) / (q₁ * c)
  have hA_low_two : 2 ≤ A_low := by
    have hb_cube : 0 < 2 * b ^ 3 * c := by positivity
    have hbc_lt_P : b * c + 1 ≤ P := by nlinarith only [hb_cube, hP_gt]
    have hb_sq : b ≤ b ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right b hb
    have hD₁_le : D₁ ≤ P * b ^ 2 := by
      calc
        D₁ ≤ b * P := le_trans (Nat.mul_le_mul_right _ hq₁_le_b) (Nat.mul_le_mul_left b hbc_lt_P)
        _ ≤ P * b ^ 2 := by rw [mul_comm b P]; exact Nat.mul_le_mul_left P hb_sq
    have := (Nat.le_div_iff_mul_le hD₁_pos).mpr (by linarith : 1 * D₁ ≤ P * b ^ 2); omega
  have hA_low_gt : P * b ^ 2 < D₁ * A_low := by
    have := Nat.div_add_mod (P * b ^ 2) D₁; have := Nat.mod_lt (P * b ^ 2) hD₁_pos
    dsimp only [A_low]; linarith
  have hgap : A_low + 2 * q₁ - 1 ≤ A_high := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < q₁ * c)]
    refine Nat.le_of_mul_le_mul_right ?_ hD₁_pos
    rw [show A_low + 2 * q₁ - 1 = (P * b ^ 2) / D₁ + 2 * q₁ by dsimp only [A_low]; omega]
    have hq₁_sq : q₁ ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hq₁_le_b 2
    have h2q₁_le_P : 2 * q₁ ^ 2 * c * (b * c + 1) ≤ P := by
      calc
        2 * q₁ ^ 2 * c * (b * c + 1) ≤ 2 * b ^ 2 * c * (b * c + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq₁_sq))
        _ ≤ 2 * b ^ 2 * c * (b * c + 1) * b := Nat.le_mul_of_pos_right _ hb
        _ = 2 * b ^ 3 * c * (b * c + 1) := by ring
        _ ≤ P := by omega
    have hq₁_cube : 2 * q₁ ^ 3 * c * (b * c + 1) ≤ P * b * q₁ := by
      calc
        2 * q₁ ^ 3 * c * (b * c + 1) = (2 * q₁ ^ 2 * c * (b * c + 1)) * q₁ := by ring
        _ ≤ (P * b) * q₁ := Nat.mul_le_mul_right q₁
          (le_trans h2q₁_le_P (Nat.le_mul_of_pos_right P hb))
    calc
      ((P * b ^ 2) / D₁ + 2 * q₁) * (q₁ * c) * D₁
        = (((P * b ^ 2) / D₁) * D₁) * (q₁ * c) + 2 * q₁ ^ 3 * c * (b * c + 1) := by
          dsimp only [D₁]; ring
      _ ≤ (P * b ^ 2) * (q₁ * c) + P * b * q₁ :=
        add_le_add (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) hq₁_cube
      _ = (P * b) * D₁ := by dsimp only [D₁]; ring
  let X : ℤ := (A_low : ℤ) - (P : ℤ) * v₀; let t₀ : ℤ := (X + (q₁ : ℤ) - 1) / (q₁ : ℤ)
  have hq₁Z_pos : (0 : ℤ) < q₁ := by positivity
  have ht₀_bounds : (A_low : ℤ) ≤ q₂Z t₀ ∧ q₂Z t₀ ≤ (A_low : ℤ) + (q₁ : ℤ) - 1 := by
    have hediv := Int.mul_ediv_add_emod (X + (q₁ : ℤ) - 1) (q₁ : ℤ); rw [mul_comm (q₁ : ℤ)] at hediv
    have := Int.emod_nonneg (X + (q₁ : ℤ) - 1) (by positivity : (q₁ : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (X + (q₁ : ℤ) - 1) hq₁Z_pos
    dsimp only [q₂Z, t₀, X] at hediv ⊢; constructor <;> linarith
  have hstep_t₀ : q₂Z (t₀ + 1) = q₂Z t₀ + (q₁ : ℤ) := by dsimp only [q₂Z]; ring
  have hgapZ : (A_low : ℤ) + 2 * (q₁ : ℤ) - 1 ≤ (A_high : ℤ) := by
    have h1 : 1 ≤ A_low + 2 * q₁ := by omega
    zify [h1] at hgap; linarith
  have hex_t : ∃ t : ℤ, (A_low : ℤ) ≤ q₂Z t ∧ q₂Z t ≤ (A_high : ℤ) ∧ ¬ ((P : ℤ) ∣ q₂Z t) := by
    by_cases hd₀ : (P : ℤ) ∣ q₂Z t₀
    · refine ⟨t₀ + 1, by linarith, by linarith, fun hd₁_div ↦ ?_⟩
      have hdvdZ : (P : ℤ) ∣ (q₁ : ℤ) := (show q₂Z (t₀ + 1) - q₂Z t₀ = q₁ by linarith) ▸
        dvd_sub hd₁_div hd₀
      exact (hP.coprime_iff_not_dvd.mp hcop_P_q₁) (Int.ofNat_dvd.mp hdvdZ)
    · exact ⟨t₀, ht₀_bounds.1, by linarith, hd₀⟩
  obtain ⟨t, ht_low, ht_high, ht_ndvd⟩ := hex_t
  have hq₂_nonneg : 0 ≤ q₂Z t := by omega
  let α₂ : ℕ := (q₂Z t).toNat
  have hα₂_cast : (α₂ : ℤ) = q₂Z t := Int.toNat_of_nonneg hq₂_nonneg
  have hα₂_low : A_low ≤ α₂ := by omega
  have hα₂_high : α₂ ≤ A_high := by omega
  have hp₂_nonneg : 0 ≤ p₂Z t := by
    by_contra! hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le hq₁Z_pos.le
    have := mul_nonneg (by positivity : (0 : ℤ) ≤ p₁) hq₂_nonneg
    have : (0 : ℤ) < P := by exact_mod_cast hP.pos
    linarith [hdetZ t]
  let p₂N : ℕ := (p₂Z t).toNat
  have hdet_nat : p₂N * q₁ = p₁ * α₂ + P := by
    exact_mod_cast (show (p₂N : ℤ) * q₁ = p₁ * α₂ + P by
      rw [Int.toNat_of_nonneg hp₂_nonneg, hα₂_cast]; linarith [hdetZ t])
  have hcop_q₁_α₂ : Nat.Coprime q₁ α₂ :=
    Nat.isCoprime_iff_coprime.mp (by rw [hα₂_cast]; exact hisCoprimeZ t)
  have hcop_P_α₂ : Nat.Coprime P α₂ :=
    hP.coprime_iff_not_dvd.mpr fun hdvd ↦ ht_ndvd (hα₂_cast ▸ Int.ofNat_dvd.mpr hdvd)
  exact ⟨q₁, α₂, hq₁_two, le_trans hA_low_two hα₂_low, hcop_q₁_α₂, hcop_P_q₁, hcop_P_α₂,
    propModSemigroup_eq_quotientNat_of_cone_bounds hc hca hb hd₁ (by omega) (by omega) hP.pos
      hq₁_mul hp₁_mul hcop_q₁_α₂ hdet_nat
      (lt_of_lt_of_le hA_low_gt (Nat.mul_le_mul_left D₁ hα₂_low))
      (le_trans (Nat.mul_le_mul_left _ hα₂_high) (Nat.mul_div_le (P * b) (q₁ * c)))⟩

private lemma quotientNat_closure_two_three_five :
    (closure ({2, 3} : Set ℕ)).quotientNat 5 = ⊤ := by
  rw [eq_top_iff_one_mem, mem_quotientNat_iff, mul_one, mem_closure_pair]; exact ⟨1, 1, rfl⟩

/-- **Rosales–Urbano-Blanco Theorem** (pairwise-coprime form): `S` is proportionally modular if and
only if `S = (closure {α₁, α₂}).quotientNat n` for pairwise coprime `0 < α₁, α₂, n`. -/
theorem isProportionallyModular_iff_exists_pairwise_coprime_quotient {S : AddSubmonoid ℕ} :
    S.IsProportionallyModular ↔
      ∃ α₁ α₂ n : ℕ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < n ∧ Nat.Coprime α₁ α₂ ∧ Nat.Coprime n α₁ ∧
        Nat.Coprime n α₂ ∧ S = (closure ({α₁, α₂} : Set ℕ)).quotientNat n := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · by_cases htop : S = ⊤
    · subst htop
      exact ⟨2, 3, 5, by omega, by omega, by omega, by decide, by decide, by decide,
        quotientNat_closure_two_three_five.symm⟩
    · obtain ⟨a, b, c, hc, hca, hab, rfl⟩ := isProportionallyModular_and_ne_top_iff.mp ⟨hS, htop⟩
      obtain ⟨P, hP_ge, hP⟩ := Nat.exists_infinite_primes (2 * b ^ 3 * c * (b * c + 1) + b + 3)
      obtain ⟨α₁, α₂, hα₁, hα₂, hcop₁₂, hcopP₁, hcopP₂, h_eq⟩ :=
        exists_toms_block_of_lt hc hca hab hP (by omega)
      exact ⟨α₁, α₂, P, by omega, by omega, hP.pos, hcop₁₂, hcopP₁, hcopP₂, h_eq⟩
  · rintro ⟨α₁, α₂, n, hα₁, hα₂, hn, hcop, -, -, rfl⟩
    exact isProportionallyModular_quotientNat_closure_pair hα₁ hα₂ hn hcop

/-- **Rosales–Urbano-Blanco Theorem**: `S` is proportionally modular if and only if `S` is a
quotient `(closure {α₁, α₂}).quotientNat n` of a two-generator numerical semigroup (`0 < α₁, α₂`,
`Nat.Coprime α₁ α₂`) by `0 < n`. -/
theorem isProportionallyModular_iff_exists_quotient_closure_pair {S : AddSubmonoid ℕ} :
    S.IsProportionallyModular ↔
      ∃ α₁ α₂ n : ℕ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < n ∧ Nat.Coprime α₁ α₂ ∧
        S = (closure ({α₁, α₂} : Set ℕ)).quotientNat n := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨α₁, α₂, n, hα₁, hα₂, hn, hcop, -, -, h_eq⟩ :=
      isProportionallyModular_iff_exists_pairwise_coprime_quotient.mp hS
    exact ⟨α₁, α₂, n, hα₁, hα₂, hn, hcop, h_eq⟩
  · rintro ⟨α₁, α₂, n, hα₁, hα₂, hn, hcop, rfl⟩
    exact isProportionallyModular_quotientNat_closure_pair hα₁ hα₂ hn hcop

end RosalesUrbanoBlanco

/-! ### 4. Systems of Proportionally Modular Semigroups and Toms Decompositions -/

section SystemsAndToms

/-- `S : AddSubmonoid ℕ` is a *system of proportionally modular numerical semigroups* (SPM) if
`S = ⨅ i : Fin r, propModSemigroup (a i) (b i) (c i)` with `0 < a i, b i, c i`. -/
def IsSystemPropModular (S : AddSubmonoid ℕ) : Prop :=
  ∃ (r : ℕ) (a b c : Fin r → ℕ),
    (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i) ∧ S = ⨅ i, propModSemigroup (a i) (b i) (c i)

/-- Unfolding identity for `AddSubmonoid.IsSystemPropModular`. -/
theorem isSystemPropModular_def (S : AddSubmonoid ℕ) :
    S.IsSystemPropModular =
      (∃ (r : ℕ) (a b c : Fin r → ℕ),
        (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i) ∧ S = ⨅ i, propModSemigroup (a i) (b i) (c i)) := rfl

/-- Equivalence unfolding `AddSubmonoid.IsSystemPropModular`. -/
@[grind =] theorem isSystemPropModular_iff {S : AddSubmonoid ℕ} :
    S.IsSystemPropModular ↔ ∃ (r : ℕ) (a b c : Fin r → ℕ),
      (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i) ∧ S = ⨅ i, propModSemigroup (a i) (b i) (c i) := Iff.rfl

/-- Every proportionally modular semigroup is a system of proportionally modular semigroups. -/
theorem IsProportionallyModular.isSystemPropModular {S : AddSubmonoid ℕ}
    (hS : S.IsProportionallyModular) : S.IsSystemPropModular := by
  rcases hS with ⟨a, b, c, ha, hb, hc, rfl⟩
  exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ c, fun _ ↦ ⟨ha, hb, hc⟩, by simp⟩

/-- Every system of proportionally modular semigroups is a numerical semigroup. -/
theorem IsSystemPropModular.isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsSystemPropModular) : S.IsNumericalSemigroup := by
  rcases hS with ⟨_, _, _, _, habc, rfl⟩
  exact IsNumericalSemigroup.iInf fun i ↦
    isNumericalSemigroup_propModSemigroup (habc i).2.1 (habc i).2.2

/-- The full submonoid `⊤` is a system of proportionally modular semigroups. -/
@[simp] theorem isSystemPropModular_top : (⊤ : AddSubmonoid ℕ).IsSystemPropModular :=
  isProportionallyModular_top.isSystemPropModular

/-- Systems of proportionally modular semigroups are closed under binary intersection. -/
theorem IsSystemPropModular.inf {S T : AddSubmonoid ℕ} (hS : S.IsSystemPropModular)
    (hT : T.IsSystemPropModular) : (S ⊓ T).IsSystemPropModular := by
  rcases hS with ⟨r₁, a₁, b₁, c₁, h₁, rfl⟩; rcases hT with ⟨r₂, a₂, b₂, c₂, h₂, rfl⟩
  let e := finSumFinEquiv (m := r₁) (n := r₂)
  refine ⟨r₁ + r₂, Sum.elim a₁ a₂ ∘ e.symm, Sum.elim b₁ b₂ ∘ e.symm, Sum.elim c₁ c₂ ∘ e.symm,
    fun k ↦ ?_, ?_⟩
  · simp only [Function.comp_apply]; rcases e.symm k with i | j; exacts [h₁ i, h₂ j]
  · ext x; simp only [mem_inf, mem_iInf, Function.comp_apply]
    refine ⟨fun ⟨hx₁, hx₂⟩ k ↦ ?_, fun hx ↦
      ⟨fun i ↦ by simpa using hx (e (Sum.inl i)), fun j ↦ by simpa using hx (e (Sum.inr j))⟩⟩
    rcases e.symm k with i | j; exacts [hx₁ i, hx₂ j]

/-- `S` is an SPM semigroup if and only if `S` is a nonempty finite intersection of proportionally
modular semigroups. -/
theorem isSystemPropModular_iff_exists_pm_iInf {S : AddSubmonoid ℕ} :
    S.IsSystemPropModular ↔ ∃ (r : ℕ) (P : Fin r → AddSubmonoid ℕ),
      0 < r ∧ (∀ i, (P i).IsProportionallyModular) ∧ S = ⨅ i, P i := by
  constructor
  · rintro ⟨r, a, b, c, habc, rfl⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact ⟨1, fun _ ↦ ⊤, Nat.one_pos, fun _ ↦ isProportionallyModular_top, by simp⟩
    · exact ⟨r, fun i ↦ propModSemigroup (a i) (b i) (c i), hr,
        fun i ↦ ⟨a i, b i, c i, (habc i).1, (habc i).2.1, (habc i).2.2, rfl⟩, rfl⟩
  · rintro ⟨r, P, -, hP, rfl⟩
    choose a b c habc using hP
    exact ⟨r, a, b, c, fun i ↦ ⟨(habc i).1, (habc i).2.1, (habc i).2.2.1⟩,
      iInf_congr fun i ↦ (habc i).2.2.2⟩

/-- Proper SPM semigroups are precisely nonempty finite intersections
`⨅ i : Fin r, propModSemigroup (a i) (b i) (c i)` with `0 < c i < a i < b i` for every `i`. -/
theorem isSystemPropModular_and_ne_top_iff {S : AddSubmonoid ℕ} :
    (S.IsSystemPropModular ∧ S ≠ ⊤) ↔ ∃ (r : ℕ) (a b c : Fin r → ℕ),
      0 < r ∧ (∀ i, 0 < c i ∧ c i < a i ∧ a i < b i) ∧
        S = ⨅ i, propModSemigroup (a i) (b i) (c i) := by
  constructor
  · rintro ⟨⟨r₀, a₀, b₀, c₀, habc₀, rfl⟩, hne⟩
    classical
    let P : Fin r₀ → AddSubmonoid ℕ := fun i ↦ propModSemigroup (a₀ i) (b₀ i) (c₀ i)
    let I := {i : Fin r₀ // P i ≠ ⊤}
    let r : ℕ := Fintype.card I; let e : Fin r ≃ I := (Fintype.equivFin I).symm
    have hiInf_eq : (⨅ i, P i) = ⨅ j : Fin r, P (e j).1 := by
      ext x; simp only [mem_iInf]
      refine ⟨fun hx j ↦ hx (e j).1, fun hx i ↦ ?_⟩
      by_cases hi : P i = ⊤ <;> [simp [hi]; simpa using hx (e.symm ⟨i, hi⟩)]
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hpos
      · exfalso; apply hne; rw [hiInf_eq]
        have : IsEmpty (Fin r) := hr0 ▸ Fin.isEmpty; simp
      · exact hpos
    have hproper : ∀ j : Fin r,
        ∃ a b c : ℕ, 0 < c ∧ c < a ∧ a < b ∧ P (e j).1 = propModSemigroup a b c := fun j ↦
      isProportionallyModular_and_ne_top_iff.mp
        ⟨⟨a₀ (e j).1, b₀ (e j).1, c₀ (e j).1,
          (habc₀ (e j).1).1, (habc₀ (e j).1).2.1, (habc₀ (e j).1).2.2, rfl⟩, (e j).2⟩
    choose a b c habc using hproper
    refine ⟨r, a, b, c, hr, fun j ↦ ⟨(habc j).1, (habc j).2.1, (habc j).2.2.1⟩, ?_⟩
    rw [hiInf_eq]; exact iInf_congr fun j ↦ (habc j).2.2.2
  · rintro ⟨r, a, b, c, hr, habc, rfl⟩
    refine ⟨⟨r, a, b, c, fun i ↦ ⟨by have := habc i; omega, by have := habc i; omega,
      (habc i).1⟩, rfl⟩, fun htop ↦ ?_⟩
    have h1 : 1 ∈ ⨅ i, propModSemigroup (a i) (b i) (c i) := htop ▸ mem_top 1
    rw [mem_iInf] at h1
    exact one_notMem_propModSemigroup_of_lt (habc ⟨0, hr⟩).2.1 (habc ⟨0, hr⟩).2.2 (h1 ⟨0, hr⟩)

/-- `S : AddSubmonoid ℕ` admits a *Toms decomposition* if there exist `0 < r`, `0 < n`, and
`0 < α₁ i, α₂ i` (`i : Fin r`) such that `(n, α₁ i, α₂ i)` are pairwise coprime for all `i` and
`S = (⨅ i, closure {α₁ i, α₂ i}).quotientNat n`. -/
def HasTomsDecomposition (S : AddSubmonoid ℕ) : Prop :=
  ∃ (r : ℕ) (n : ℕ) (α₁ α₂ : Fin r → ℕ), 0 < r ∧ 0 < n ∧
    (∀ i, 0 < α₁ i ∧ 0 < α₂ i ∧ Nat.Coprime (α₁ i) (α₂ i) ∧
      Nat.Coprime n (α₁ i) ∧ Nat.Coprime n (α₂ i)) ∧
    S = (⨅ i, closure ({α₁ i, α₂ i} : Set ℕ)).quotientNat n

/-- Unfolding identity for `AddSubmonoid.HasTomsDecomposition`. -/
theorem hasTomsDecomposition_def (S : AddSubmonoid ℕ) :
    S.HasTomsDecomposition =
      (∃ (r : ℕ) (n : ℕ) (α₁ α₂ : Fin r → ℕ), 0 < r ∧ 0 < n ∧
        (∀ i, 0 < α₁ i ∧ 0 < α₂ i ∧ Nat.Coprime (α₁ i) (α₂ i) ∧
          Nat.Coprime n (α₁ i) ∧ Nat.Coprime n (α₂ i)) ∧
        S = (⨅ i, closure ({α₁ i, α₂ i} : Set ℕ)).quotientNat n) := rfl

/-- Equivalence unfolding `AddSubmonoid.HasTomsDecomposition`. -/
@[grind =] theorem hasTomsDecomposition_iff {S : AddSubmonoid ℕ} :
    S.HasTomsDecomposition ↔ ∃ (r : ℕ) (n : ℕ) (α₁ α₂ : Fin r → ℕ), 0 < r ∧ 0 < n ∧
      (∀ i, 0 < α₁ i ∧ 0 < α₂ i ∧ Nat.Coprime (α₁ i) (α₂ i) ∧
        Nat.Coprime n (α₁ i) ∧ Nat.Coprime n (α₂ i)) ∧
      S = (⨅ i, closure ({α₁ i, α₂ i} : Set ℕ)).quotientNat n := Iff.rfl

/-- Every submonoid admitting a Toms decomposition is an SPM numerical semigroup. -/
theorem HasTomsDecomposition.isSystemPropModular {S : AddSubmonoid ℕ}
    (hS : S.HasTomsDecomposition) : S.IsSystemPropModular := by
  rcases hS with ⟨r, n, α₁, α₂, hr, hn, hα, rfl⟩
  rw [quotientNat_iInf, isSystemPropModular_iff_exists_pm_iInf]
  exact ⟨r, fun i ↦ (closure ({α₁ i, α₂ i} : Set ℕ)).quotientNat n, hr,
    fun i ↦ isProportionallyModular_quotientNat_closure_pair
      (hα i).1 (hα i).2.1 hn (hα i).2.2.1, rfl⟩

/-- Every submonoid admitting a Toms decomposition is a numerical semigroup. -/
theorem HasTomsDecomposition.isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.HasTomsDecomposition) : S.IsNumericalSemigroup :=
  hS.isSystemPropModular.isNumericalSemigroup

/-- **Rosales–García-Sánchez Theorem** (with generators `≥ 2`): every SPM semigroup admits a Toms
decomposition `(⨅ i, closure {α₁ i, α₂ i}).quotientNat n` with `2 ≤ α₁ i, α₂ i` for all `i`. -/
theorem IsSystemPropModular.exists_toms_decomposition_two_le {S : AddSubmonoid ℕ}
    (hS : S.IsSystemPropModular) :
    ∃ (r : ℕ) (n : ℕ) (α₁ α₂ : Fin r → ℕ), 0 < r ∧ 0 < n ∧
      (∀ i, 2 ≤ α₁ i ∧ 2 ≤ α₂ i ∧ Nat.Coprime (α₁ i) (α₂ i) ∧
        Nat.Coprime n (α₁ i) ∧ Nat.Coprime n (α₂ i)) ∧
      S = (⨅ i, closure ({α₁ i, α₂ i} : Set ℕ)).quotientNat n := by
  by_cases htop : S = ⊤
  · subst htop
    have hc23 : Nat.Coprime 2 3 := by decide
    have hc52 : Nat.Coprime 5 2 := by decide
    have hc53 : Nat.Coprime 5 3 := by decide
    exact ⟨1, 5, fun _ ↦ 2, fun _ ↦ 3, Nat.one_pos, by omega,
      fun _ ↦ ⟨le_rfl, Nat.le_succ 2, hc23, hc52, hc53⟩,
      by simp [quotientNat_closure_two_three_five]⟩
  · obtain ⟨r, a, b, c, hr, habc, rfl⟩ := isSystemPropModular_and_ne_top_iff.mp ⟨hS, htop⟩
    let B : ℕ := ∑ i : Fin r, (2 * (b i) ^ 3 * (c i) * (b i * c i + 1) + b i + 2)
    obtain ⟨P, hP_ge, hP⟩ := Nat.exists_infinite_primes (B + 1)
    have hblock : ∀ i : Fin r,
        ∃ α₁ α₂ : ℕ, 2 ≤ α₁ ∧ 2 ≤ α₂ ∧ Nat.Coprime α₁ α₂ ∧ Nat.Coprime P α₁ ∧
          Nat.Coprime P α₂ ∧
          propModSemigroup (a i) (b i) (c i) = (closure ({α₁, α₂} : Set ℕ)).quotientNat P := by
      intro i
      have hi_le : 2 * (b i) ^ 3 * (c i) * (b i * c i + 1) + b i + 2 ≤ B :=
        Finset.single_le_sum
          (f := fun j : Fin r ↦ 2 * (b j) ^ 3 * (c j) * (b j * c j + 1) + b j + 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact exists_toms_block_of_lt (habc i).1 (habc i).2.1 (habc i).2.2 hP (by omega)
    choose α₁ α₂ hα using hblock
    refine ⟨r, P, α₁, α₂, hr, hP.pos,
      fun i ↦ ⟨(hα i).1, (hα i).2.1, (hα i).2.2.1, (hα i).2.2.2.1, (hα i).2.2.2.2.1⟩, ?_⟩
    rw [quotientNat_iInf]; exact iInf_congr fun i ↦ (hα i).2.2.2.2.2

/-- Every system of proportionally modular numerical semigroups admits a Toms decomposition. -/
theorem IsSystemPropModular.hasTomsDecomposition {S : AddSubmonoid ℕ}
    (hS : S.IsSystemPropModular) : S.HasTomsDecomposition := by
  obtain ⟨r, n, α₁, α₂, hr, hn, hα, h_eq⟩ := hS.exists_toms_decomposition_two_le
  refine ⟨r, n, α₁, α₂, hr, hn, fun i ↦ ?_, h_eq⟩
  rcases hα i with ⟨h1, h2, hc1, hc2, hc3⟩; exact ⟨by omega, by omega, hc1, hc2, hc3⟩

/-- The full submonoid `⊤` admits a Toms decomposition. -/
@[simp] theorem hasTomsDecomposition_top : (⊤ : AddSubmonoid ℕ).HasTomsDecomposition :=
  isSystemPropModular_top.hasTomsDecomposition

/-- **Rosales–García-Sánchez Theorem**: an additive submonoid of `ℕ` is a system of proportionally
modular numerical semigroups if and only if it admits a Toms decomposition. -/
theorem isSystemPropModular_iff_hasTomsDecomposition {S : AddSubmonoid ℕ} :
    S.IsSystemPropModular ↔ S.HasTomsDecomposition :=
  ⟨IsSystemPropModular.hasTomsDecomposition, HasTomsDecomposition.isSystemPropModular⟩

end SystemsAndToms

/-! ### 5. Positive and Negative Benchmark Witnesses -/

section Benchmarks

/-- Explicit evaluation `propModSemigroup 5 8 2 = closure {2, 5}`. -/
theorem propModSemigroup_five_eight_two :
    propModSemigroup 5 8 2 = closure ({2, 5} : Set ℕ) := by
  ext x; rw [mem_propModSemigroup_iff, mem_closure_pair]; simp only [smul_eq_mul]
  by_cases hx : x < 5
  · interval_cases x
    · exact ⟨fun _ ↦ ⟨0, 0, rfl⟩, fun _ ↦ by omega⟩
    · exact ⟨by omega, fun ⟨m, n, h⟩ ↦ by omega⟩
    · exact ⟨fun _ ↦ ⟨1, 0, rfl⟩, fun _ ↦ by omega⟩
    · exact ⟨by omega, fun ⟨m, n, h⟩ ↦ by omega⟩
    · exact ⟨fun _ ↦ ⟨2, 0, rfl⟩, fun _ ↦ by omega⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ by have := Nat.mod_lt (5 * x) (by omega : 0 < 8); omega⟩
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · exact ⟨x / 2, 0, by omega⟩
    · exact ⟨(x - 5) / 2, 1, by omega⟩

/-- The two-generator numerical semigroup `closure {2, 5}` is proportionally modular. -/
theorem isProportionallyModular_closure_two_five :
    (closure ({2, 5} : Set ℕ)).IsProportionallyModular :=
  ⟨5, 8, 2, by omega, by omega, by omega, propModSemigroup_five_eight_two.symm⟩

private lemma mem_closure_triple_iff {a b c n : ℕ} :
    n ∈ closure ({a, b, c} : Set ℕ) ↔ ∃ x y z : ℕ, x * a + y * b + z * c = n := by
  constructor
  · intro hn
    let M : AddSubmonoid ℕ :=
      { carrier := {k : ℕ | ∃ x y z : ℕ, x * a + y * b + z * c = k}
        zero_mem' := ⟨0, 0, 0, by simp⟩
        add_mem' := fun ⟨x₁, y₁, z₁, h₁⟩ ⟨x₂, y₂, z₂, h₂⟩ ↦
          ⟨x₁ + x₂, y₁ + y₂, z₁ + z₂, by subst h₁ h₂; ring⟩ }
    refine (closure_le (S := M)).mpr (fun k hk ↦ ?_) hn
    rcases hk with rfl | rfl | rfl <;>
      [exact ⟨1, 0, 0, by ring⟩; exact ⟨0, 1, 0, by ring⟩; exact ⟨0, 0, 1, by ring⟩]
  · rintro ⟨x, y, z, rfl⟩
    have ha : a ∈ closure ({a, b, c} : Set ℕ) := subset_closure (by simp)
    have hb : b ∈ closure ({a, b, c} : Set ℕ) := subset_closure (by simp)
    have hc : c ∈ closure ({a, b, c} : Set ℕ) := subset_closure (by simp)
    simpa [smul_eq_mul] using add_mem (add_mem (nsmul_mem ha x) (nsmul_mem hb y)) (nsmul_mem hc z)

/-- The submonoid `closure {6, 21, 28}` has finite complement in `ℕ` (`48, 49 ∈ ⟨6, 21, 28⟩`). -/
theorem isNumericalSemigroup_closure_six_twentyOne_twentyEight :
    (closure ({6, 21, 28} : Set ℕ)).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_iff_setGcd]
  have hd48 := Nat.setGcd_dvd_of_mem (mem_closure_triple_iff.mpr ⟨8, 0, 0, rfl⟩ :
    48 ∈ closure ({6, 21, 28} : Set ℕ))
  have hd49 : Nat.setGcd (closure ({6, 21, 28} : Set ℕ) : Set ℕ) ∣ 48 + 1 :=
    Nat.setGcd_dvd_of_mem (mem_closure_triple_iff.mpr ⟨0, 1, 1, rfl⟩)
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hd48).mpr hd49)

/-- `37` is a gap of the numerical semigroup `closure {6, 21, 28}`. -/
theorem thirtySeven_notMem_closure_six_twentyOne_twentyEight :
    37 ∉ closure ({6, 21, 28} : Set ℕ) := by
  rw [mem_closure_triple_iff]; rintro ⟨x, y, z, hxyz⟩; omega

/-- Every proportionally modular semigroup `P` containing `{6, 21, 28}` must also contain `37`. -/
theorem mem_37_of_isProportionallyModular_of_subset {P : AddSubmonoid ℕ}
    (hP : P.IsProportionallyModular) (hsub : ({6, 21, 28} : Set ℕ) ⊆ (P : Set ℕ)) : 37 ∈ P := by
  by_cases htop : P = ⊤
  · exact htop ▸ mem_top 37
  · obtain ⟨a, b, c, hc, hca, hab, rfl⟩ := isProportionallyModular_and_ne_top_iff.mp ⟨hP, htop⟩
    have hb : 0 < b := by omega
    by_cases hbc : b ≤ 37 * c
    · rw [mem_propModSemigroup_iff]; have := Nat.mod_lt (a * 37) hb; omega
    · have h37c : 37 * c < b := by omega
      obtain ⟨y₆, hy₆_lo, hy₆_hi⟩ :=
        (mem_propModSemigroup_iff_exists_nat hca.le hb).mp (hsub (by simp) : 6 ∈ _)
      obtain ⟨y₂₁, hy₂₁_lo, hy₂₁_hi⟩ :=
        (mem_propModSemigroup_iff_exists_nat hca.le hb).mp (hsub (by simp) : 21 ∈ _)
      obtain ⟨y₂₈, hy₂₈_lo, hy₂₈_hi⟩ :=
        (mem_propModSemigroup_iff_exists_nat hca.le hb).mp (hsub (by simp) : 28 ∈ _)
      rw [mem_propModSemigroup_iff_exists_nat hca.le hb]
      have hy₆_pos : 1 ≤ y₆ := by
        rcases Nat.eq_zero_or_pos y₆ with rfl | hpos <;> [omega; exact hpos]
      have hy₆_lt : y₆ < 6 :=
        lt_of_mul_lt_mul_left' (show b * y₆ < b * 6 by nlinarith only [hab, hy₆_hi])
      have hc1 : 21 * y₆ < 6 * y₂₁ + 4 := by
        apply lt_of_mul_lt_mul_left' (a := b); zify [hca.le] at hy₆_hi hy₂₁_lo h37c ⊢; linarith
      have hc2 : 6 * y₂₁ < 21 * y₆ + 4 := by
        apply lt_of_mul_lt_mul_left' (a := b); zify [hca.le] at hy₂₁_hi hy₆_lo h37c ⊢; linarith
      have hc3 : 28 * y₆ < 6 * y₂₈ + 5 := by
        apply lt_of_mul_lt_mul_left' (a := b); zify [hca.le] at hy₆_hi hy₂₈_lo h37c ⊢; linarith
      have hc4 : 6 * y₂₈ < 28 * y₆ + 5 := by
        apply lt_of_mul_lt_mul_left' (a := b); zify [hca.le] at hy₂₈_hi hy₆_lo h37c ⊢; linarith
      have hc5 : 28 * y₂₁ < 21 * y₂₈ + 16 := by
        apply lt_of_mul_lt_mul_left' (a := b); zify [hca.le] at hy₂₁_hi hy₂₈_lo h37c ⊢; linarith
      have hc6 : 21 * y₂₈ < 28 * y₂₁ + 16 := by
        apply lt_of_mul_lt_mul_left' (a := b); zify [hca.le] at hy₂₈_hi hy₂₁_lo h37c ⊢; linarith
      interval_cases y₆
      · rcases (by omega : y₂₁ = 3 ∨ y₂₁ = 4) with rfl | rfl
        · rcases (by omega : y₂₈ = 4) with rfl; exact ⟨6, by omega⟩
        · rcases (by omega : y₂₈ = 5) with rfl; exact ⟨7, by omega⟩
      · obtain rfl : y₂₁ = 7 := by omega
        rcases (by omega : y₂₈ = 9 ∨ y₂₈ = 10) with rfl | rfl <;>
          [exact ⟨12, by omega⟩; exact ⟨13, by omega⟩]
      · obtain rfl : y₂₈ = 14 := by omega
        rcases (by omega : y₂₁ = 10 ∨ y₂₁ = 11) with rfl | rfl <;>
          [exact ⟨18, by omega⟩; exact ⟨19, by omega⟩]
      · obtain rfl : y₂₁ = 14 := by omega
        rcases (by omega : y₂₈ = 18 ∨ y₂₈ = 19) with rfl | rfl <;>
          [exact ⟨24, by omega⟩; exact ⟨25, by omega⟩]
      · rcases (by omega : y₂₁ = 17 ∨ y₂₁ = 18) with rfl | rfl
        · rcases (by omega : y₂₈ = 23) with rfl; exact ⟨30, by omega⟩
        · rcases (by omega : y₂₈ = 24) with rfl; exact ⟨31, by omega⟩

/-- The numerical semigroup `closure {6, 21, 28}` is not a system of proportionally modular
numerical semigroups. -/
theorem not_isSystemPropModular_closure_six_twentyOne_twentyEight :
    ¬ (closure ({6, 21, 28} : Set ℕ)).IsSystemPropModular := by
  intro hS
  obtain ⟨r, P, -, hP, h_eq⟩ := isSystemPropModular_iff_exists_pm_iInf.mp hS
  have h37 : 37 ∈ closure ({6, 21, 28} : Set ℕ) := by
    rw [h_eq, mem_iInf]; intro i
    apply mem_37_of_isProportionallyModular_of_subset (hP i)
    calc
      ({6, 21, 28} : Set ℕ) ⊆ (closure ({6, 21, 28} : Set ℕ) : Set ℕ) := subset_closure
      _ = ⋂ j, (P j : Set ℕ) := by rw [h_eq, AddSubmonoid.coe_iInf]
      _ ⊆ (P i : Set ℕ) := Set.iInter_subset _ i
  exact thirtySeven_notMem_closure_six_twentyOne_twentyEight h37

/-- The numerical semigroup `closure {6, 21, 28}` is not proportionally modular. -/
theorem not_isProportionallyModular_closure_six_twentyOne_twentyEight :
    ¬ (closure ({6, 21, 28} : Set ℕ)).IsProportionallyModular :=
  fun h ↦ not_isSystemPropModular_closure_six_twentyOne_twentyEight h.isSystemPropModular

/-- The numerical semigroup `closure {6, 21, 28}` admits no Toms decomposition. -/
theorem not_hasTomsDecomposition_closure_six_twentyOne_twentyEight :
    ¬ (closure ({6, 21, 28} : Set ℕ)).HasTomsDecomposition :=
  fun h ↦ not_isSystemPropModular_closure_six_twentyOne_twentyEight h.isSystemPropModular

end Benchmarks

end AddSubmonoid
