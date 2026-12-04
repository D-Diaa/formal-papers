module

public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Chevalley's Congruence Subgroup Theorem for Number Field Units

This module develops principal congruence subgroups and congruence subgroups of the unit group
$\mathcal{O}_K^\times$ of an algebraic number field $K$, and gives an unconditional proof of
Chevalley's congruence subgroup theorem (1951): every finite-index subgroup of
$\mathcal{O}_K^\times$ is a congruence subgroup.

## Main declarations

- `NumberField.Units.principalCongruenceSubgroup`: the principal congruence subgroup
  $E(\mathfrak{a}) = \{u \in \mathcal{O}_K^\times : u \equiv 1 \pmod{\mathfrak{a}}\}$ attached to
  an ideal $\mathfrak{a} \subseteq \mathcal{O}_K$, defined as the kernel of
  $\mathcal{O}_K^\times \to (\mathcal{O}_K / \mathfrak{a})^\times$.
- `NumberField.Units.mem_principalCongruenceSubgroup`,
  `NumberField.Units.principalCongruenceSubgroup_eq_unitsCongruenceSubgroup`,
  `NumberField.Units.principalCongruenceSubgroup_top`,
  `NumberField.Units.principalCongruenceSubgroup_bot`,
  `NumberField.Units.principalCongruenceSubgroup_mono`,
  `NumberField.Units.principalCongruenceSubgroup_antitone_dvd`,
  `NumberField.Units.principalCongruenceSubgroup_inf`,
  `NumberField.Units.principalCongruenceSubgroup_mul_le`,
  `NumberField.Units.finiteIndex_principalCongruenceSubgroup`: basic API, bridge to
  `TauCeti.GlobalNumberFields.unitsCongruenceSubgroup`, lattice properties, and finite index for
  every nonzero ideal.
- `NumberField.Units.IsCongruenceSubgroup`: predicate asserting that a subgroup
  $U \le \mathcal{O}_K^\times$ contains `principalCongruenceSubgroup 𝔞` for some nonzero ideal
  $\mathfrak{a} \ne \bot$, together with `IsCongruenceSubgroup.of_principal`,
  `IsCongruenceSubgroup.top`, `IsCongruenceSubgroup.mono`, `IsCongruenceSubgroup.inf`, and
  `IsCongruenceSubgroup.finiteIndex`.
- `NumberField.Units.isCongruenceSubgroup_pow`: for every nonzero $n \in \mathbb{N}$, the $n$-th
  power subgroup $(\mathcal{O}_K^\times)^n$ is a congruence subgroup.
- `NumberField.Units.isCongruenceSubgroup_of_finiteIndex`,
  `NumberField.Units.isCongruenceSubgroup_iff_finiteIndex`: Chevalley's theorem characterizing
  congruence subgroups of $\mathcal{O}_K^\times$ as precisely the subgroups of finite index.
- `NumberField.Units.principalCongruenceSubgroup_rat_span_three`,
  `NumberField.Units.not_finiteIndex_principalCongruenceSubgroup_bot_of_infinite`,
  `NumberField.Units.not_isCongruenceSubgroup_bot_of_infinite`,
  `NumberField.Units.infinite_units_sqrtTwo`,
  `NumberField.Units.not_finiteIndex_principalCongruenceSubgroup_bot_sqrtTwo`,
  `NumberField.Units.not_isCongruenceSubgroup_bot_sqrtTwo`: concrete positive and sharpness
  witnesses on $\mathbb{Q}$ and $\mathbb{Q}(\sqrt{2})$.
-/

public section

open Polynomial
open scoped NumberField

namespace NumberField.Units

/-! ### Principal congruence subgroups and congruence subgroups of `(𝓞 K)ˣ` -/

section BasicField

variable {K : Type*} [Field K]

/-- The principal congruence subgroup of `(𝓞 K)ˣ` of level `𝔞 : Ideal (𝓞 K)`, defined as the
kernel of the reduction homomorphism `(𝓞 K)ˣ →* (𝓞 K ⧸ 𝔞)ˣ`. -/
def principalCongruenceSubgroup (𝔞 : Ideal (𝓞 K)) : Subgroup (𝓞 K)ˣ :=
  (Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom).ker

/-- `principalCongruenceSubgroup 𝔞` is the kernel of reduction modulo `𝔞`. -/
theorem principalCongruenceSubgroup_def (𝔞 : Ideal (𝓞 K)) :
    principalCongruenceSubgroup 𝔞 = (Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom).ker := by
  rfl

/-- A unit `u : (𝓞 K)ˣ` lies in `principalCongruenceSubgroup 𝔞` if and only if
`(u : 𝓞 K) - 1 ∈ 𝔞`. -/
@[simp, grind =]
theorem mem_principalCongruenceSubgroup {𝔞 : Ideal (𝓞 K)} {u : (𝓞 K)ˣ} :
    u ∈ principalCongruenceSubgroup 𝔞 ↔ (u : 𝓞 K) - 1 ∈ 𝔞 := by
  rw [principalCongruenceSubgroup_def, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map,
    Units.val_one]
  exact Ideal.Quotient.mk_eq_one_iff_sub_mem (u : 𝓞 K)

/-- The principal congruence subgroup at the unit ideal `⊤` is the entire unit group. -/
@[simp]
theorem principalCongruenceSubgroup_top :
    principalCongruenceSubgroup (⊤ : Ideal (𝓞 K)) = ⊤ := by
  ext u
  simp

/-- The principal congruence subgroup at the zero ideal `⊥` is the trivial subgroup. -/
@[simp]
theorem principalCongruenceSubgroup_bot :
    principalCongruenceSubgroup (⊥ : Ideal (𝓞 K)) = ⊥ := by
  ext u
  rw [mem_principalCongruenceSubgroup, Ideal.mem_bot, sub_eq_zero, Subgroup.mem_bot, Units.ext_iff,
    Units.val_one]

/-- `principalCongruenceSubgroup` is monotone with respect to ideal inclusion: if `𝔞 ≤ 𝔟`, then
every unit congruent to `1` modulo `𝔞` is also congruent to `1` modulo `𝔟`. -/
theorem principalCongruenceSubgroup_mono {𝔞 𝔟 : Ideal (𝓞 K)} (h : 𝔞 ≤ 𝔟) :
    principalCongruenceSubgroup 𝔞 ≤ principalCongruenceSubgroup 𝔟 :=
  fun _ hu ↦ mem_principalCongruenceSubgroup.mpr (h (mem_principalCongruenceSubgroup.mp hu))

/-- `principalCongruenceSubgroup` is antitone with respect to ideal divisibility: if `𝔞 ∣ 𝔟`, then
`principalCongruenceSubgroup 𝔟 ≤ principalCongruenceSubgroup 𝔞`. -/
theorem principalCongruenceSubgroup_antitone_dvd {𝔞 𝔟 : Ideal (𝓞 K)} (h : 𝔞 ∣ 𝔟) :
    principalCongruenceSubgroup 𝔟 ≤ principalCongruenceSubgroup 𝔞 :=
  principalCongruenceSubgroup_mono (Ideal.le_of_dvd h)

/-- Principal congruence subgroups preserve binary intersections of ideals. -/
theorem principalCongruenceSubgroup_inf (𝔞 𝔟 : Ideal (𝓞 K)) :
    principalCongruenceSubgroup (𝔞 ⊓ 𝔟) =
      principalCongruenceSubgroup 𝔞 ⊓ principalCongruenceSubgroup 𝔟 := by
  ext u
  simp

/-- The principal congruence subgroup of a product of ideals is contained in the intersection of
their principal congruence subgroups. -/
theorem principalCongruenceSubgroup_mul_le (𝔞 𝔟 : Ideal (𝓞 K)) :
    principalCongruenceSubgroup (𝔞 * 𝔟) ≤
      principalCongruenceSubgroup 𝔞 ⊓ principalCongruenceSubgroup 𝔟 := by
  rw [← principalCongruenceSubgroup_inf]
  exact principalCongruenceSubgroup_mono Ideal.mul_le_inf

/-- A subgroup `U` of `(𝓞 K)ˣ` is a congruence subgroup if it contains
`principalCongruenceSubgroup 𝔞` for some nonzero ideal `𝔞` of `𝓞 K`. -/
def IsCongruenceSubgroup (U : Subgroup (𝓞 K)ˣ) : Prop :=
  ∃ 𝔞 : Ideal (𝓞 K), 𝔞 ≠ ⊥ ∧ principalCongruenceSubgroup 𝔞 ≤ U

/-- Unfolded characterization of `IsCongruenceSubgroup`. -/
@[simp, grind =]
theorem isCongruenceSubgroup_iff {U : Subgroup (𝓞 K)ˣ} :
    IsCongruenceSubgroup U ↔ ∃ 𝔞 : Ideal (𝓞 K), 𝔞 ≠ ⊥ ∧ principalCongruenceSubgroup 𝔞 ≤ U := by
  rfl

/-- Every principal congruence subgroup of a nonzero ideal is a congruence subgroup. -/
theorem IsCongruenceSubgroup.of_principal {𝔞 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) :
    IsCongruenceSubgroup (principalCongruenceSubgroup 𝔞) :=
  ⟨𝔞, h𝔞, le_rfl⟩

/-- The full unit group `⊤` is a congruence subgroup. -/
theorem IsCongruenceSubgroup.top : IsCongruenceSubgroup (⊤ : Subgroup (𝓞 K)ˣ) :=
  ⟨⊤, top_ne_bot, le_top⟩

/-- Any subgroup of `(𝓞 K)ˣ` containing a congruence subgroup is itself a congruence subgroup. -/
theorem IsCongruenceSubgroup.mono {U V : Subgroup (𝓞 K)ˣ}
    (hU : IsCongruenceSubgroup U) (hUV : U ≤ V) : IsCongruenceSubgroup V :=
  let ⟨𝔞, h𝔞, hle⟩ := hU
  ⟨𝔞, h𝔞, hle.trans hUV⟩

/-- The intersection of two congruence subgroups of `(𝓞 K)ˣ` is a congruence subgroup. -/
theorem IsCongruenceSubgroup.inf {U V : Subgroup (𝓞 K)ˣ}
    (hU : IsCongruenceSubgroup U) (hV : IsCongruenceSubgroup V) :
    IsCongruenceSubgroup (U ⊓ V) := by
  obtain ⟨𝔞, h𝔞, hle𝔞⟩ := hU
  obtain ⟨𝔟, h𝔟, hle𝔟⟩ := hV
  refine ⟨𝔞 * 𝔟, ?_, (principalCongruenceSubgroup_mul_le 𝔞 𝔟).trans (inf_le_inf hle𝔞 hle𝔟)⟩
  rw [← Submodule.zero_eq_bot] at h𝔞 h𝔟 ⊢
  exact mul_ne_zero h𝔞 h𝔟

end BasicField

section BasicNumberField

variable {K : Type*} [Field K] [NumberField K]

/-- For a nonzero ideal `𝔞` of `𝓞 K`, `principalCongruenceSubgroup 𝔞` coincides with the unit
congruence subgroup attached to the finite modulus `⟨𝔞, h𝔞, ∅⟩`. -/
theorem principalCongruenceSubgroup_eq_unitsCongruenceSubgroup
    {𝔞 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) :
    principalCongruenceSubgroup 𝔞 =
      TauCeti.GlobalNumberFields.unitsCongruenceSubgroup ⟨𝔞, h𝔞, ∅⟩ := by
  ext u
  rw [TauCeti.GlobalNumberFields.mem_unitsCongruenceSubgroup,
    TauCeti.GlobalNumberFields.isCongrOne_iff_mem_congruenceSubgroup_and_pos]
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  have hker := Ideal.comap_congruenceSubgroup_eq_ker 𝔞 K h𝔞
  have hmem : u ∈ (Ideal.congruenceSubgroup 𝔞 K h𝔞).comap
      (Units.map (algebraMap (𝓞 K) K)) ↔ u ∈ principalCongruenceSubgroup 𝔞 := by
    rw [hker, principalCongruenceSubgroup_def]
  exact hmem.symm

/-- For every nonzero ideal `𝔞` of `𝓞 K`, `principalCongruenceSubgroup 𝔞` has finite index in
`(𝓞 K)ˣ`. -/
theorem finiteIndex_principalCongruenceSubgroup {𝔞 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) :
    (principalCongruenceSubgroup 𝔞).FiniteIndex := by
  have : Finite (𝓞 K ⧸ 𝔞) := Ideal.finiteQuotientOfFreeOfNeBot 𝔞 h𝔞
  have : Finite (𝓞 K ⧸ 𝔞)ˣ := Finite.of_injective _ Units.val_injective
  exact Subgroup.finiteIndex_ker (Units.map (Ideal.Quotient.mk 𝔞).toMonoidHom)

/-- Every congruence subgroup of `(𝓞 K)ˣ` has finite index. -/
theorem IsCongruenceSubgroup.finiteIndex {U : Subgroup (𝓞 K)ˣ}
    (hU : IsCongruenceSubgroup U) : U.FiniteIndex := by
  obtain ⟨𝔞, h𝔞, hle⟩ := hU
  have : (principalCongruenceSubgroup 𝔞).FiniteIndex :=
    finiteIndex_principalCongruenceSubgroup h𝔞
  exact Subgroup.finiteIndex_of_le hle

end BasicNumberField

/-! ### Private algebraic, Kummer, and Frobenius helpers for Chevalley's theorem -/

section Helpers

private lemma finiteIndex_powMonoidHom_range_units {F : Type*} [Field F] [NumberField F]
    {m : ℕ} (hm : m ≠ 0) :
    ((powMonoidHom m : (𝓞 F)ˣ →* (𝓞 F)ˣ).range).FiniteIndex := by
  classical
  set P : Subgroup (𝓞 F)ˣ := (powMonoidHom m : (𝓞 F)ˣ →* (𝓞 F)ˣ).range
  let ψ : NumberField.Units.torsion F × (Fin (NumberField.Units.rank F) → Fin m) → (𝓞 F)ˣ ⧸ P :=
    fun p ↦ QuotientGroup.mk
      ((p.1 : (𝓞 F)ˣ) * ∏ i, (NumberField.Units.fundSystem F i) ^ (p.2 i : ℕ))
  have hsurj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨⟨ζ, e⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod F u
    have hm_posZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
    let r : Fin (NumberField.Units.rank F) → Fin m := fun i ↦
      ⟨(e i % (m : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos (e i) hm_posZ
        have hnn := Int.emod_nonneg (e i) hm_posZ.ne'
        omega⟩
    refine ⟨(ζ, r), QuotientGroup.eq.mpr ?_⟩
    refine ⟨∏ i, (NumberField.Units.fundSystem F i) ^ (e i / (m : ℤ)), ?_⟩
    change (∏ i, (NumberField.Units.fundSystem F i) ^ (e i / (m : ℤ))) ^ m =
      ((ζ : (𝓞 F)ˣ) * ∏ i, (NumberField.Units.fundSystem F i) ^ (r i : ℕ))⁻¹ * u
    dsimp only at hu
    rw [hu, ← Finset.prod_pow, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hr_val : ((r i : ℕ) : ℤ) = e i % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (e i) hm_posZ.ne')
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_neg, ← zpow_add, hr_val]
    congr 1
    have hdiv := Int.mul_ediv_add_emod (e i) (m : ℤ)
    linarith
  have : Finite ((𝓞 F)ˣ ⧸ P) := Finite.of_surjective ψ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma finite_primes_containing_natCast {F : Type*} [Field F] [NumberField F]
    {m : ℕ} (hm : m ≠ 0) :
    {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | (m : 𝓞 F) ∈ 𝔭.asIdeal}.Finite := by
  have hm_ne : (Ideal.span {(m : 𝓞 F)} : Ideal (𝓞 F)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hm
  have hset : {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | (m : 𝓞 F) ∈ 𝔭.asIdeal} =
      {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F) |
        𝔭.asIdeal ∣ Ideal.span {(m : 𝓞 F)}} := by
    ext 𝔭
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  rw [hset]
  exact Ideal.finite_factors hm_ne

private lemma isPrimitiveRoot_quotient_mk_injective
    {R : Type*} [CommRing R] [IsDomain R] {P : Ideal R} {m : ℕ} [NeZero m]
    {ω : R} (hω : IsPrimitiveRoot ω m) (hmP : (m : R) ∉ P) :
    Function.Injective (fun j : Fin m ↦ Ideal.Quotient.mk P (ω ^ (j : ℕ))) := by
  intro i j hij
  wlog hle : (i : ℕ) ≤ (j : ℕ) generalizing i j
  · exact (this hij.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
  have hsub : ω ^ (j : ℕ) - ω ^ (i : ℕ) ∈ P := Ideal.Quotient.eq.mp hij.symm
  have hfac : ω ^ (i : ℕ) * (ω ^ ((j : ℕ) - (i : ℕ)) - 1) ∈ P := by
    rwa [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hle]
  have hunit : IsUnit (ω ^ (i : ℕ)) := (hω.isUnit (NeZero.ne m)).pow (i : ℕ)
  have hmem : 1 - ω ^ ((j : ℕ) - (i : ℕ)) ∈ P := by
    have h1 : ω ^ ((j : ℕ) - (i : ℕ)) - 1 ∈ P :=
      (Ideal.mul_unit_mem_iff_mem P hunit).mp (by rwa [mul_comm])
    simpa [neg_sub] using P.neg_mem h1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hlt).ne'
  have hr_mem : r ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hprod : ∏ k ∈ Finset.range n, (1 - ω ^ (k + 1)) = ((n + 1 : ℕ) : R) := by
    simpa using hω.prod_one_sub_pow_eq_order
  have hdvd : (1 - ω ^ (r + 1)) ∣ ((n + 1 : ℕ) : R) := hprod ▸ Finset.dvd_prod_of_mem _ hr_mem
  rw [hr] at hmem
  exact hmP (P.mem_of_dvd hdvd hmem)

private lemma exists_pow_eq_of_isPrimitiveRoot_of_pow_eq_one
    {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} [NeZero m]
    {f : Fin m → R} (hf_inj : Function.Injective f) (hf_pow : ∀ j, f j ^ m = 1)
    {b : R} (hb : b ^ m = 1) :
    ∃ j : Fin m, b = f j := by
  classical
  let S : Finset R := Finset.univ.image f
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let p : R[X] := X ^ m - C 1
  have hp_ne : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (NeZero.pos m) (1 : R)
  have hp_deg : p.natDegree ≤ m := by
    have h1 : (X ^ m - C (1 : R) : R[X]).natDegree = m := Polynomial.natDegree_X_pow_sub_C (1 : R)
    exact h1.le
  have hroot : ∀ x : R, x ^ m = 1 → x ∈ p.roots := fun x hx ↦ by
    rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp [p, hx]
  by_contra hnot
  push Not at hnot
  have hbS : b ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j hj ↦ hnot j hj.symm
  have hsub : insert b S ⊆ p.roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset]
    rcases Finset.mem_insert.mp hx with hxb | hxS
    · rw [hxb]; exact hroot b hb
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxS
      exact hroot (f j) (hf_pow j)
  have hcard_le : (insert b S).card ≤ p.roots.card :=
    (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  have hcard_roots : p.roots.card ≤ m := (Polynomial.card_roots' p).trans hp_deg
  rw [Finset.card_insert_of_notMem hbS, hScard] at hcard_le
  omega

private lemma units_of_pow_eq_ringOfIntegers {F : Type*} [Field F]
    {m : ℕ} (hm : 0 < m) {u : (𝓞 F)ˣ} {y : F} (hy : y ^ m = (u : F)) :
    ∃ v : (𝓞 F)ˣ, v ^ m = u := by
  have hy_int : IsIntegral ℤ y :=
    IsIntegral.of_pow hm (by rw [hy]; exact NumberField.RingOfIntegers.isIntegral_coe (u : 𝓞 F))
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hm.ne'] at hy
    exact (Units.map (algebraMap (𝓞 F) F).toMonoidHom u).ne_zero hy.symm
  have hmul : ((u : 𝓞 F) : F) * ((u⁻¹ : (𝓞 F)ˣ) : F) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hyinv_pow : (y⁻¹) ^ m = (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) := by
    rw [inv_pow, hy]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hyinv_int : IsIntegral ℤ y⁻¹ :=
    IsIntegral.of_pow hm
      (by rw [hyinv_pow]; exact NumberField.RingOfIntegers.isIntegral_coe ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F))
  let v : (𝓞 F)ˣ :=
    { val := ⟨y, hy_int⟩
      inv := ⟨y⁻¹, hyinv_int⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hy_ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ hy_ne) }
  refine ⟨v, Units.ext (NumberField.RingOfIntegers.coe_injective ?_)⟩
  rw [Units.val_pow_eq_pow_val, map_pow]
  exact hy

private lemma mem_bot_of_fix_generator {L K : Type*} [Field L] [Field K] [Algebra L K]
    [FiniteDimensional L K] [IsGalois L K] {σ : K ≃ₐ[L] K} (hgen : Subgroup.zpowers σ = ⊤)
    {x : K} (hfix : σ x = x) : x ∈ (⊥ : IntermediateField L K) := by
  have hfix_all : ∀ τ : K ≃ₐ[L] K, τ x = x := fun τ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen.symm ▸ Subgroup.mem_top τ)
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix, ih]
    | pred n ih =>
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have hinv : σ⁻¹ x = x := by
          apply σ.injective
          rw [show σ (σ⁻¹ x) = (σ * σ⁻¹) x from rfl, mul_inv_cancel, AlgEquiv.one_apply, hfix]
        rw [hinv, ih]
  have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[L] K)) :=
    fun ⟨τ, _⟩ ↦ hfix_all τ
  rwa [IsGalois.fixedField_top] at hmem

private lemma isCongruenceSubgroup_pow_of_hasEnoughRootsOfUnity
    {F : Type*} [Field F] [NumberField F] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity F m] :
    IsCongruenceSubgroup ((powMonoidHom m : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) := by
  classical
  let E := AlgebraicClosure F
  let ι : (𝓞 F)ˣ →* Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom
  let P : Subgroup Fˣ := (powMonoidHom m : Fˣ →* Fˣ).range
  let Δ : Subgroup Fˣ := ι.range ⊔ P
  have hrel : P.IsFiniteRelIndex Δ := by
    have : ((powMonoidHom m : (𝓞 F)ˣ →* (𝓞 F)ˣ).range).FiniteIndex :=
      finiteIndex_powMonoidHom_range_units (NeZero.ne m)
    have hle : (powMonoidHom m : (𝓞 F)ˣ →* (𝓞 F)ˣ).range ≤ P.comap ι := by
      rintro _ ⟨v, rfl⟩
      exact ⟨ι v, by simp [powMonoidHom]⟩
    have hfinComap : (P.comap ι).FiniteIndex := Subgroup.finiteIndex_of_le hle
    refine ⟨?_⟩
    rw [show Δ = ι.range ⊔ P from rfl, Subgroup.relIndex_sup_right, ← Subgroup.map_top ι,
      ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    exact hfinComap.index_ne_zero
  let L := TauCeti.kummerField E m Δ
  have : FiniteDimensional F L := TauCeti.finiteDimensional_kummerField
  have : NumberField L := NumberField.of_module_finite (K := F) (L := L)
  have : IsAbelianGalois F L := TauCeti.isAbelianGalois_kummerField
  have hbad_fin := finite_primes_containing_natCast (F := F) (NeZero.ne m)
  have hex : ∀ σ : L ≃ₐ[F] L,
      ∃ (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
        (Q : 𝔭.asIdeal.primesOver (𝓞 L)),
        (m : 𝓞 F) ∉ 𝔭.asIdeal ∧ IsArithFrobAt (𝓞 F) σ Q.1 := fun σ ↦ by
    obtain ⟨𝔭, h𝔭Frob, h𝔭m⟩ :=
      ((NumberField.Chebotarev.infinite_frobeniusPrimeSet F L (ConjClasses.mk σ)).sdiff
        hbad_fin).nonempty
    obtain ⟨Q, hQ⟩ :=
      NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭Frob
    exact ⟨𝔭, Q, h𝔭m, hQ⟩
  choose 𝔭 Q hm𝔭 hFrob using hex
  let _ : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite (L ≃ₐ[F] L)
  let 𝔞 : Ideal (𝓞 F) := ∏ σ : L ≃ₐ[F] L, (𝔭 σ).asIdeal
  have h𝔞_ne : 𝔞 ≠ ⊥ := by
    rw [← Submodule.zero_eq_bot]
    refine Finset.prod_induction (fun τ : L ≃ₐ[F] L ↦ (𝔭 τ).asIdeal) (fun I : Ideal (𝓞 F) ↦ I ≠ 0)
      (fun _ _ ha hb ↦ mul_ne_zero ha hb) (by rw [Ideal.one_eq_top]; exact top_ne_bot) ?_
    intro σ _
    rw [Submodule.zero_eq_bot]
    exact (𝔭 σ).ne_bot
  obtain ⟨ωF, hωF⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F m
  have hω_int : IsIntegral ℤ ωF :=
    IsIntegral.of_pow (NeZero.pos m) (by rw [hωF.pow_eq_one]; exact isIntegral_one)
  let ω : 𝓞 F := ⟨ωF, hω_int⟩
  have hω : IsPrimitiveRoot ω m :=
    (show IsPrimitiveRoot (algebraMap (𝓞 F) F ω) m from hωF).of_map_of_injective
      NumberField.RingOfIntegers.coe_injective
  refine ⟨𝔞, h𝔞_ne, fun u hu ↦ ?_⟩
  rw [mem_principalCongruenceSubgroup] at hu
  obtain ⟨αE, hαE⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F E (ι u : F)) (NeZero.pos m)
  let α : L := ⟨αE, TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_sup_left ⟨u, rfl⟩) hαE⟩
  have hα_pow : α ^ m = algebraMap F L (u : F) := Subtype.ext (by simpa [α, ι] using hαE)
  have hα_int : IsIntegral ℤ α :=
    IsIntegral.of_pow (NeZero.pos m)
      (by rw [hα_pow]; exact (NumberField.RingOfIntegers.isIntegral_coe (u : 𝓞 F)).algebraMap)
  let β : 𝓞 L := ⟨α, hα_int⟩
  have hβ_val : algebraMap (𝓞 L) L β = α := NumberField.RingOfIntegers.map_mk _ _
  have hβ_pow : β ^ m = algebraMap (𝓞 F) (𝓞 L) (u : 𝓞 F) :=
    NumberField.RingOfIntegers.coe_injective (by rw [map_pow, hβ_val, hα_pow]; rfl)
  have hfix : ∀ σ : L ≃ₐ[F] L, σ α = α := fun σ ↦ by
    obtain ⟨z, hz⟩ := σ.exists_apply_eq_algebraMap_mul_of_pow_eq hα_pow
    have hz_pow : (z : F) ^ m = 1 := by
      have h1 : (algebraMap F L (z : F)) ^ m * α ^ m = α ^ m := by
        calc (algebraMap F L (z : F)) ^ m * α ^ m
            = (algebraMap F L (z : F) * α) ^ m := (mul_pow _ _ _).symm
          _ = (σ α) ^ m := by rw [hz]
          _ = σ (α ^ m) := (map_pow σ α m).symm
          _ = α ^ m := by rw [hα_pow, σ.commutes]
      have hα_ne : α ^ m ≠ 0 := hα_pow ▸ (map_ne_zero (algebraMap F L)).mpr (ι u).ne_zero
      have h2 : (algebraMap F L (z : F)) ^ m = 1 := mul_right_cancel₀ hα_ne (by simpa using h1)
      exact (algebraMap F L).injective (by simpa using h2)
    have hz_int : IsIntegral ℤ (z : F) :=
      IsIntegral.of_pow (NeZero.pos m) (by rw [hz_pow]; exact isIntegral_one)
    let ζ : 𝓞 F := ⟨(z : F), hz_int⟩
    have hζ_val : algebraMap (𝓞 F) F ζ = (z : F) := NumberField.RingOfIntegers.map_mk _ _
    have hζ_pow : ζ ^ m = 1 :=
      NumberField.RingOfIntegers.coe_injective (by rw [map_pow, map_one, hζ_val]; exact hz_pow)
    have hσβ : σ • β = algebraMap (𝓞 F) (𝓞 L) ζ * β := by
      apply NumberField.RingOfIntegers.coe_injective
      rw [NumberField.algebraMap_smul_eq_apply, map_mul]
      change σ α = algebraMap F L (z : F) * α
      exact hz
    let 𝔭σ := 𝔭 σ
    let Qσ := (Q σ).1
    have hQσ_prime : Qσ.IsPrime := (Q σ).2.1
    have hunder : Qσ.under (𝓞 F) = 𝔭σ.asIdeal := (Q σ).2.2.over.symm
    have hu_mem : (u : 𝓞 F) - 1 ∈ 𝔭σ.asIdeal :=
      Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun τ : L ≃ₐ[F] L ↦ (𝔭 τ).asIdeal)
        (Finset.mem_univ σ)) hu
    have : 𝔭σ.asIdeal.IsMaximal := 𝔭σ.isMaximal
    let _ : Field (𝓞 F ⧸ 𝔭σ.asIdeal) := Ideal.Quotient.field 𝔭σ.asIdeal
    have : Finite (𝓞 F ⧸ 𝔭σ.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭σ.asIdeal 𝔭σ.ne_bot
    let _ : Fintype (𝓞 F ⧸ 𝔭σ.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ 𝔭σ.asIdeal)
    have : Nontrivial (𝓞 L ⧸ Qσ) := Ideal.Quotient.nontrivial_iff.mpr hQσ_prime.ne_top
    let f : (𝓞 F ⧸ 𝔭σ.asIdeal) →+* (𝓞 L ⧸ Qσ) :=
      Ideal.quotientMap Qσ (algebraMap (𝓞 F) (𝓞 L)) (fun _ hx ↦ by rw [← hunder] at hx; exact hx)
    have hf_inj : Function.Injective f := RingHom.injective f
    have hc_inj := isPrimitiveRoot_quotient_mk_injective hω (hm𝔭 σ)
    let b : 𝓞 L ⧸ Qσ := Ideal.Quotient.mk Qσ β
    have hb_pow : b ^ m = 1 := by
      change (Ideal.Quotient.mk Qσ β) ^ m = 1
      rw [← map_pow, hβ_pow]
      have hsub : algebraMap (𝓞 F) (𝓞 L) ((u : 𝓞 F) - 1) ∈ Qσ := by
        rw [← hunder] at hu_mem; exact hu_mem
      rw [map_sub, map_one] at hsub
      exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hsub
    obtain ⟨j, hj⟩ := exists_pow_eq_of_isPrimitiveRoot_of_pow_eq_one
      (f := fun j : Fin m ↦ f (Ideal.Quotient.mk 𝔭σ.asIdeal (ω ^ (j : ℕ))))
      (hf_inj.comp hc_inj)
      (fun j ↦ by
        rw [← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow,
          map_one, map_one])
      hb_pow
    have hb_frob : b ^ Nat.card (𝓞 F ⧸ Qσ.under (𝓞 F)) = b := by
      rw [hunder, Nat.card_eq_fintype_card, hj, ← map_pow, FiniteField.pow_card]
    have hmk_σβ : Ideal.Quotient.mk Qσ (σ • β) = b := by
      have h1 := (hFrob σ).mk_apply β
      change Ideal.Quotient.mk Qσ (σ • β) = b ^ Nat.card (𝓞 F ⧸ Qσ.under (𝓞 F)) at h1
      rw [h1, hb_frob]
    have hmul_eq : f (Ideal.Quotient.mk 𝔭σ.asIdeal ζ) * b = 1 * b := by
      calc f (Ideal.Quotient.mk 𝔭σ.asIdeal ζ) * b
          = Ideal.Quotient.mk Qσ (algebraMap (𝓞 F) (𝓞 L) ζ * β) := by rw [map_mul]; rfl
        _ = Ideal.Quotient.mk Qσ (σ • β) := by rw [hσβ]
        _ = 1 * b := by rw [hmk_σβ, one_mul]
    have hb_ne : b ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (NeZero.ne m)] at hb_pow
      exact zero_ne_one hb_pow
    have hζ_mk : Ideal.Quotient.mk 𝔭σ.asIdeal ζ = Ideal.Quotient.mk 𝔭σ.asIdeal (ω ^ 0) := by
      have hfζ : f (Ideal.Quotient.mk 𝔭σ.asIdeal ζ) = f 1 := by
        rw [map_one]; exact mul_right_cancel₀ hb_ne hmul_eq
      simpa using hf_inj hfζ
    obtain ⟨r, hr_lt, hr_eq⟩ := hω.eq_pow_of_pow_eq_one hζ_pow
    have hr0 : r = 0 := congrArg Fin.val (hc_inj (by simpa [hr_eq] using hζ_mk :
      Ideal.Quotient.mk 𝔭σ.asIdeal (ω ^ (⟨r, hr_lt⟩ : Fin m).1) =
        Ideal.Quotient.mk 𝔭σ.asIdeal (ω ^ (⟨0, NeZero.pos m⟩ : Fin m).1)))
    have hζ1 : ζ = 1 := by rw [← hr_eq, hr0, pow_zero]
    have hz1 : (z : F) = 1 := congrArg Subtype.val hζ1
    rw [hz, hz1, map_one, one_mul]
  have hmem_fixed : α ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) :=
    fun ⟨σ, _⟩ ↦ hfix σ
  rw [IsGalois.fixedField_top] at hmem_fixed
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hmem_fixed
  have hy_pow : y ^ m = (u : F) :=
    (algebraMap F L).injective (by rw [map_pow, hy, hα_pow])
  exact units_of_pow_eq_ringOfIntegers (NeZero.pos m) hy_pow

private lemma comap_ne_bot_ringOfIntegers {E F : Type*} [Field E] [NumberField E]
    [Field F] [NumberField F] [Algebra E F] {𝔅 : Ideal (𝓞 F)} (h𝔅 : 𝔅 ≠ ⊥) :
    𝔅.comap (algebraMap (𝓞 E) (𝓞 F)) ≠ ⊥ := by
  obtain ⟨b, hb_mem, hb_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔅
  have hnorm_ne : (Algebra.norm ℤ b).natAbs ≠ 0 := by
    have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ (b : F) : ℝ)| :=
      NumberField.RingOfIntegers.one_le_abs_norm hb_ne
    intro h0
    have hq0 : Algebra.norm ℚ (b : F) = 0 := by
      rw [← Algebra.coe_norm_int, Int.natAbs_eq_zero.mp h0, Int.cast_zero]
    rw [hq0, Rat.cast_zero, abs_zero] at h1
    linarith
  have hmemE : ((Algebra.norm ℤ b).natAbs : 𝓞 E) ∈ 𝔅.comap (algebraMap (𝓞 E) (𝓞 F)) := by
    rw [Ideal.mem_comap, map_natCast]
    exact 𝔅.mem_of_dvd (NumberField.RingOfIntegers.dvd_natAbs_norm b) hb_mem
  intro hbot
  rw [hbot, Ideal.mem_bot] at hmemE
  exact hnorm_ne (Nat.cast_eq_zero.mp hmemE)

private lemma prime_kummer_cyclic_setup
    {L E : Type*} [Field L] [Field E] [Algebra L E] {p : ℕ} (hp : p.Prime)
    [HasEnoughRootsOfUnity L p] {ω : L} (hω : ω ≠ 0) {ζ : E}
    (hζ : ζ ^ p = algebraMap L E ω) (hnot : ζ ∉ (⊥ : IntermediateField L E)) :
    let u₀ : Lˣ := Units.mk0 ω hω
    let Kkum : IntermediateField L E := TauCeti.kummerField E p (Subgroup.zpowers u₀)
    Kkum = IntermediateField.adjoin L {ζ} ∧
      FiniteDimensional L Kkum ∧
      Module.finrank L Kkum = p ∧
      IsGalois L Kkum ∧
      ∃ σ : Kkum ≃ₐ[L] Kkum, Subgroup.zpowers σ = ⊤ ∧ σ ^ p = 1 ∧
        σ ⟨ζ, TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers u₀) hζ⟩ ≠
          ⟨ζ, TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers u₀) hζ⟩ := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let u₀ : Lˣ := Units.mk0 ω hω
  let Δ : Subgroup Lˣ := Subgroup.zpowers u₀
  let P : Subgroup Lˣ := (powMonoidHom p : Lˣ →* Lˣ).range
  let Kkum : IntermediateField L E := TauCeti.kummerField E p Δ
  have hzpow_map : ∀ r : ℤ, algebraMap L E (u₀ ^ r : Lˣ) = algebraMap L E ω ^ r := fun r ↦ by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀]; rfl
  have heq : Kkum = IntermediateField.adjoin L {ζ} := by
    refine le_antisymm (TauCeti.kummerField_le_iff.mpr fun a ha x hx ↦ ?_)
      (IntermediateField.adjoin_le_iff.mpr fun _ h ↦ by
        rcases Set.mem_singleton_iff.mp h with rfl
        exact TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers u₀) hζ)
    obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hpow : x ^ p = (ζ ^ r) ^ p := by
      rw [hx, hzpow_map, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ]
    obtain ⟨c, hc⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := L) hpow
    rw [hc]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (zpow_mem (IntermediateField.subset_adjoin L {ζ} (Set.mem_singleton ζ)) r)
  have hu₀_not_P : u₀ ∉ P := fun ⟨c, hc⟩ ↦ by
    have hpow : ζ ^ p = (algebraMap L E c) ^ p := by
      rw [hζ, ← map_pow]; exact congrArg (algebraMap L E) (congrArg Units.val hc).symm
    obtain ⟨d, hd⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := L) hpow
    exact hnot (IntermediateField.mem_bot.mpr ⟨(d : L) * (c : L), by rw [map_mul, ← hd]⟩)
  let f : ZMod p → Δ ⧸ P.subgroupOf Δ :=
    fun r ↦ QuotientGroup.mk ⟨u₀ ^ (r.val : ℤ), Subgroup.zpow_mem_zpowers u₀ _⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ hEq
      have hmem : u₀ ^ ((r₁.val : ℤ) - (r₂.val : ℤ)) ∈ P := by
        have h1 : (⟨u₀ ^ (r₂.val : ℤ), Subgroup.zpow_mem_zpowers u₀ _⟩ : Δ)⁻¹ *
            ⟨u₀ ^ (r₁.val : ℤ), Subgroup.zpow_mem_zpowers u₀ _⟩ ∈ P.subgroupOf Δ :=
          QuotientGroup.eq.mp hEq.symm
        simpa [Subgroup.mem_subgroupOf, zpow_sub, mul_comm] using h1
      by_contra hne
      have hdvd_not : ¬ ((p : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ)) := fun hd ↦ by
        have hcast : (r₁.val : ZMod p) = (r₂.val : ZMod p) := by
          rw [← sub_eq_zero, ← Int.cast_natCast r₁.val, ← Int.cast_natCast r₂.val,
            ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hd
        exact hne (by simpa [ZMod.natCast_zmod_val] using hcast)
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      obtain ⟨a, b, hab⟩ := (hpZ.coprime_iff_not_dvd.mpr hdvd_not).symm
      obtain ⟨c, hc⟩ := hmem
      refine hu₀_not_P ⟨c ^ a * u₀ ^ b, ?_⟩
      change (c ^ a * u₀ ^ b) ^ p = u₀
      rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm a p, zpow_mul, zpow_natCast,
        show c ^ p = u₀ ^ ((r₁.val : ℤ) - (r₂.val : ℤ)) from hc, ← zpow_mul, ← zpow_natCast,
        ← zpow_mul, ← zpow_add,
        show ((r₁.val : ℤ) - (r₂.val : ℤ)) * a + b * (p : ℤ) = 1 by linarith, zpow_one]
    · intro q
      obtain ⟨⟨d, hd⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hd
      have hp_posZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
      have hrem_nn : 0 ≤ t % (p : ℤ) := Int.emod_nonneg t hp_posZ.ne'
      have hrem_lt : t % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos t hp_posZ
      let r : ZMod p := ((t % (p : ℤ)).toNat : ZMod p)
      have hr_val : (r.val : ℤ) = t % (p : ℤ) := by
        rw [ZMod.val_natCast_of_lt (by omega : (t % (p : ℤ)).toNat < p),
          Int.toNat_of_nonneg hrem_nn]
      refine ⟨r, QuotientGroup.eq.mpr ?_⟩
      change (u₀ ^ (r.val : ℤ))⁻¹ * u₀ ^ t ∈ P
      rw [hr_val, ← zpow_neg, ← zpow_add]
      have hdiv : -(t % (p : ℤ)) + t = (t / (p : ℤ)) * (p : ℤ) := by
        have := Int.mul_ediv_add_emod t (p : ℤ)
        linarith
      rw [hdiv, zpow_mul, zpow_natCast]
      exact ⟨u₀ ^ (t / (p : ℤ)), rfl⟩
  have hrel_eq : P.relIndex Δ = p := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card,
      ← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_zmod]
  have : P.IsFiniteRelIndex Δ := ⟨by rw [hrel_eq]; exact hp.ne_zero⟩
  have hfd : FiniteDimensional L Kkum := TauCeti.finiteDimensional_kummerField
  have hab : IsAbelianGalois L Kkum := TauCeti.isAbelianGalois_kummerField
  have hroots : ∀ a ∈ Δ, ∃ x : E, x ^ p = algebraMap L E a := fun a ha ↦ by
    obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    refine ⟨ζ ^ r, ?_⟩
    rw [hzpow_map, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ]
  have hfinrank : Module.finrank L Kkum = p := by
    rw [TauCeti.finrank_kummerField hroots, hrel_eq]
  have hcard_gal : Nat.card (Kkum ≃ₐ[L] Kkum) = p := by
    rw [IsGalois.card_aut_eq_finrank, hfinrank]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hσ_gen⟩ := (isCyclic_of_prime_card hcard_gal).exists_generator
  have hσ_zpow : Subgroup.zpowers σ = ⊤ := eq_top_iff.mpr fun τ _ ↦ hσ_gen τ
  have hσ_pow : σ ^ p = 1 := by
    let _ : Fintype (Kkum ≃ₐ[L] Kkum) := Fintype.ofFinite _
    rw [← hcard_gal, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  let ζ' : Kkum := ⟨ζ, TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers u₀) hζ⟩
  have hσ_ne : σ ζ' ≠ ζ' := fun hfix ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (mem_bot_of_fix_generator hσ_zpow hfix)
    exact hnot (IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩)
  exact ⟨heq, hfd, hfinrank, inferInstance, σ, hσ_zpow, hσ_pow, hσ_ne⟩

private lemma geom_sum_mod_sq_prime {p k c : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hk2 : p = 2 → 2 ≤ k) :
    (∑ j ∈ Finset.range p, (1 + c * p ^ k) ^ j) ≡ p [MOD p ^ 2] := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨t, ht⟩ := show 4 ∣ 2 ^ k by simpa using Nat.pow_dvd_pow 2 (hk2 rfl)
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, ht]
    have h1 : 1 + (1 + c * (4 * t)) = 2 + 4 * (c * t) := by ring
    rw [h1, Nat.ModEq]
    omega
  · obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    have hpow : ∀ j : ℕ, (1 + c * p ^ k) ^ j ≡ 1 + j * (c * p ^ k) [MOD p ^ 2] := fun j ↦ by
      induction j with
      | zero => simp [Nat.ModEq]
      | succ j ih =>
          rw [pow_succ]
          have hstep := ih.mul_right (1 + c * p ^ k)
          have hsq : p ^ 2 ∣ j * (c * p ^ k) * (c * p ^ k) := by
            have hd1 : p ∣ p ^ k := dvd_pow_self p (by omega)
            rw [show j * (c * p ^ k) * (c * p ^ k) = (j * c * c) * (p ^ k * p ^ k) by ring, sq]
            exact dvd_mul_of_dvd_right (mul_dvd_mul hd1 hd1) _
          rw [show (1 + j * (c * p ^ k)) * (1 + c * p ^ k) =
            (1 + (j + 1) * (c * p ^ k)) + j * (c * p ^ k) * (c * p ^ k) by ring] at hstep
          have hzero : j * (c * p ^ k) * (c * p ^ k) ≡ 0 [MOD p ^ 2] :=
            Nat.modEq_zero_iff_dvd.mpr hsq
          exact hstep.trans
            (by simpa using Nat.ModEq.add_left (1 + (j + 1) * (c * p ^ k)) hzero)
    have hsum_all : ∀ s : Finset ℕ,
        (∑ j ∈ s, (1 + c * p ^ k) ^ j) ≡ ∑ j ∈ s, (1 + j * (c * p ^ k)) [MOD p ^ 2] := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [Nat.ModEq]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (hpow a).add ih
    have hsum := hsum_all (Finset.range p)
    have hcalc : ∑ j ∈ Finset.range p, (1 + j * (c * p ^ k)) =
        p + (∑ j ∈ Finset.range p, j) * (c * p ^ k) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        ← Finset.sum_mul]
    have htri : ∑ j ∈ Finset.range p, j = p * m := by
      rw [Finset.sum_range_id, hm, Nat.add_sub_cancel]
      have h2 : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
      rw [h2, Nat.mul_div_right _ (by decide)]
    have hdvd_tri : p ^ 2 ∣ (∑ j ∈ Finset.range p, j) * (c * p ^ k) := by
      rw [htri, show p * m * (c * p ^ k) = (m * c) * (p * p ^ k) by ring, sq]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left p (dvd_pow_self p (by omega))) _
    rw [hcalc] at hsum
    exact hsum.trans (by simpa using Nat.ModEq.add_left p (Nat.modEq_zero_iff_dvd.mpr hdvd_tri))

private lemma coboundary_pow_prime_eq_one
    {L K : Type*} [Field L] [Field K] [Algebra L K]
    {p k e : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hk2 : p = 2 → 2 ≤ k) (hke : k + 1 ≤ e)
    {ω : L} (hω : IsPrimitiveRoot ω (p ^ k)) {σ : K ≃ₐ[L] K} (hσ_pow : σ ^ p = 1)
    {yu : Kˣ} (hη_pow_pe : (Units.map σ.toMonoidHom yu / yu) ^ (p ^ e) = 1) :
    (Units.map σ.toMonoidHom yu / yu) ^ p = 1 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let η : Kˣ := Units.map σ.toMonoidHom yu / yu
  have hη_mem : η ∈ rootsOfUnity (p ^ e) K := by
    rw [mem_rootsOfUnity]; exact hη_pow_pe
  obtain ⟨g, hg⟩ := (rootsOfUnity.isCyclic K (p ^ e)).exists_generator
  have hσ_mu : ∀ u : rootsOfUnity (p ^ e) K,
      Units.map σ.toMonoidHom u.1 ∈ rootsOfUnity (p ^ e) K := fun u ↦ by
    have hu : u.1 ^ (p ^ e) = 1 := (mem_rootsOfUnity _ _).mp u.2
    rw [mem_rootsOfUnity, ← map_pow, hu, map_one]
  obtain ⟨a₀, ha₀⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨Units.map σ.toMonoidHom g.1, hσ_mu g⟩)
  let a : ℕ := (a₀ % ((p ^ e : ℕ) : ℤ)).toNat
  have ha_g : Units.map σ.toMonoidHom g.1 = g.1 ^ a := by
    have h1 : Units.map σ.toMonoidHom g.1 = g.1 ^ a₀ := congrArg Subtype.val ha₀.symm
    have hg_pow : g.1 ^ (p ^ e) = 1 := (mem_rootsOfUnity _ _).mp g.2
    have hpe_posZ : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := Int.natCast_pos.mpr (pow_pos hp.pos e)
    have hrem_nn : 0 ≤ a₀ % ((p ^ e : ℕ) : ℤ) := Int.emod_nonneg a₀ hpe_posZ.ne'
    have hmod : g.1 ^ a₀ = g.1 ^ (a₀ % ((p ^ e : ℕ) : ℤ)) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod a₀ ((p ^ e : ℕ) : ℤ)]
      rw [zpow_add, zpow_mul, zpow_natCast, hg_pow, one_zpow, one_mul]
    rw [h1, hmod, ← zpow_natCast, Int.toNat_of_nonneg hrem_nn]
  have hσ_act : ∀ u : rootsOfUnity (p ^ e) K, Units.map σ.toMonoidHom u.1 = u.1 ^ a := fun u ↦ by
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hu_eq : u.1 = g.1 ^ t := by simpa using congrArg Subtype.val ht.symm
    rw [hu_eq, map_zpow, ha_g, ← zpow_natCast, ← zpow_mul, mul_comm (a : ℤ) t, zpow_mul,
      zpow_natCast]
  have hω_ne : ω ≠ 0 := hω.ne_zero (pow_ne_zero k hp.ne_zero)
  let ωu : Kˣ := Units.map (algebraMap L K).toMonoidHom (Units.mk0 ω hω_ne)
  have hωu_mem : ωu ∈ rootsOfUnity (p ^ e) K := by
    rw [mem_rootsOfUnity]
    apply Units.ext
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p (by omega : k ≤ e)
    simp only [ωu, Units.val_pow_eq_pow_val, Units.coe_map, Units.val_mk0,
      Units.val_one, ← map_pow, hq, pow_mul, hω.pow_eq_one, one_pow, map_one]
  have hωu_fix : ωu ^ a = ωu := by
    rw [← hσ_act ⟨ωu, hωu_mem⟩]
    exact Units.ext (by simp [ωu])
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    rw [h0, pow_zero] at hωu_fix
    have hω1 : ω = 1 :=
      (algebraMap L K).injective (by simpa [ωu] using congrArg Units.val hωu_fix.symm)
    exact (hω.ne_one (one_lt_pow₀ hp.one_lt (by omega))) hω1
  have hω_pow_sub : ω ^ (a - 1) = 1 := by
    apply (algebraMap L K).injective
    have h1 : (algebraMap L K ω) ^ a = algebraMap L K ω := by
      simpa [ωu] using congrArg Units.val hωu_fix
    have h2 : (algebraMap L K ω) ^ (a - 1) * algebraMap L K ω = 1 * algebraMap L K ω := by
      rw [← pow_succ, Nat.sub_add_cancel ha_pos, h1, one_mul]
    rw [map_pow, map_one]
    exact mul_right_cancel₀ ((map_ne_zero (algebraMap L K)).mpr hω_ne) h2
  obtain ⟨c, hc⟩ := hω.dvd_of_pow_eq_one (a - 1) hω_pow_sub
  have ha_eq : a = 1 + c * p ^ k := by rw [mul_comm] at hc; omega
  have htelescope : ∀ n : ℕ,
      Units.map (σ ^ n).toMonoidHom yu / yu = η ^ (∑ j ∈ Finset.range n, a ^ j) := fun n ↦ by
    induction n with
    | zero =>
        apply Units.ext
        simp
    | succ n ih =>
        have hstep : Units.map (σ ^ (n + 1)).toMonoidHom yu / yu =
            Units.map σ.toMonoidHom (Units.map (σ ^ n).toMonoidHom yu / yu) * η := by
          apply Units.ext
          rw [pow_succ']
          simp only [η, Units.val_div_eq_div_val, Units.val_mul, Units.coe_map]
          change σ ((σ ^ n) (yu : K)) / (yu : K) =
            σ ((σ ^ n) (yu : K) / (yu : K)) * (σ (yu : K) / (yu : K))
          rw [map_div₀]
          have hσy_ne : σ (yu : K) ≠ 0 := (map_ne_zero σ).mpr yu.ne_zero
          field_simp [hσy_ne, yu.ne_zero]
        rw [hstep, ih, hσ_act ⟨_, Subgroup.pow_mem _ hη_mem _⟩, ← pow_mul, ← pow_succ,
          Finset.sum_range_succ']
        congr 1
        rw [mul_comm, Finset.mul_sum]
        simp only [pow_succ', add_comm, pow_zero]
  let S : ℕ := ∑ j ∈ Finset.range p, a ^ j
  have hη_S : η ^ S = 1 := by
    have h1 := htelescope p
    rw [hσ_pow] at h1
    have htriv : Units.map (1 : K ≃ₐ[L] K).toMonoidHom yu / yu = 1 := Units.ext (by simp)
    rw [htriv] at h1
    exact h1.symm
  have hS_mod : S ≡ p [MOD p ^ 2] := by simpa [S, ha_eq] using geom_sum_mod_sq_prime hp hk hk2
  have hp_dvd_S : p ∣ S := by
    have h1 : S % p = p % p := hS_mod.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
    rw [Nat.mod_self] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  obtain ⟨uS, huS⟩ := hp_dvd_S
  have huS_cop_p : Nat.Coprime uS p := (hp.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦ by
    have h0 : S % p ^ 2 = 0 := Nat.mod_eq_zero_of_dvd ⟨t, by rw [huS, ht]; ring⟩
    have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
    have hmod : S % p ^ 2 = p % p ^ 2 := hS_mod
    rw [h0, Nat.mod_eq_of_lt hlt] at hmod
    exact hp.ne_zero hmod.symm).symm
  have h1 : (η ^ p) ^ uS = 1 := by rw [← pow_mul, ← huS, hη_S]
  have h2 : (η ^ p) ^ (p ^ (e - 1)) = 1 := by
    rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e), hη_pow_pe]
  have hd_gcd : orderOf (η ^ p) ∣ 1 := by
    rw [← (huS_cop_p.pow_right (e - 1)).gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd_gcd)

private lemma prime_power_step_descent
    {L E : Type*} [Field L] [Field E] [Algebra L E]
    {p k e : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hk2 : p = 2 → 2 ≤ k) (hke : k + 1 ≤ e)
    {ω : L} (hω : IsPrimitiveRoot ω (p ^ k)) {ζ : E} (hζ : ζ ^ p = algebraMap L E ω)
    {x : L} {y : E} (hy_mem : y ∈ IntermediateField.adjoin L {ζ})
    (hy_pow : y ^ (p ^ e) = algebraMap L E x) :
    ∃ z : L, z ^ (p ^ e) = x := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have : NeZero (p ^ e) := ⟨hpe_ne⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, zero_pow hpe_ne]⟩
  by_cases hζ_bot : ζ ∈ (⊥ : IntermediateField L E)
  · have hle : IntermediateField.adjoin L {ζ} ≤ ⊥ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hζ_bot)
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp (hle hy_mem)
    exact ⟨z, (algebraMap L E).injective (by rw [map_pow, hz, hy_pow])⟩
  have : HasEnoughRootsOfUnity L (p ^ k) := ⟨⟨ω, hω⟩, rootsOfUnity.isCyclic L (p ^ k)⟩
  have : HasEnoughRootsOfUnity L p :=
    HasEnoughRootsOfUnity.of_dvd L (n := p ^ k) (dvd_pow_self p (by omega))
  have hω_ne : ω ≠ 0 := hω.ne_zero (pow_ne_zero k hp.ne_zero)
  let u₀ : Lˣ := Units.mk0 ω hω_ne
  let Kkum : IntermediateField L E := TauCeti.kummerField E p (Subgroup.zpowers u₀)
  obtain ⟨hKeq, hfd, _, hGal, σ, hσ_zpow, hσ_pow, hσ_ne⟩ :=
    prime_kummer_cyclic_setup hp hω_ne hζ hζ_bot
  let ζ' : Kkum := ⟨ζ, TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers u₀) hζ⟩
  have hy_Kkum : y ∈ Kkum := by
    change y ∈ TauCeti.kummerField E p (Subgroup.zpowers (Units.mk0 ω hω_ne))
    rwa [hKeq]
  let y' : Kkum := ⟨y, hy_Kkum⟩
  have hy'_pow : y' ^ (p ^ e) = algebraMap L Kkum x := Subtype.ext (by simpa [y'] using hy_pow)
  have hy'_ne : y' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hpe_ne] at hy'_pow
    exact ((map_ne_zero (algebraMap L Kkum)).mpr hx0) hy'_pow.symm
  have hζ'_pow : ζ' ^ p = algebraMap L Kkum ω := Subtype.ext (by simpa [ζ'] using hζ)
  have hζ'_ne : ζ' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hp.ne_zero] at hζ'_pow
    exact ((map_ne_zero (algebraMap L Kkum)).mpr hω_ne) hζ'_pow.symm
  let ε : Kkum := σ ζ' / ζ'
  have hε_pow : ε ^ p = 1 := by
    rw [div_pow, ← map_pow, hζ'_pow, σ.commutes,
      div_self ((map_ne_zero (algebraMap L Kkum)).mpr hω_ne)]
  have hε_prim : IsPrimitiveRoot ε p := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hε_pow, fun l hl ↦ ?_⟩
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hε_pow) with h1 | hp_ord
    · exact (hσ_ne ((div_eq_one_iff_eq hζ'_ne).mp (orderOf_eq_one_iff.mp h1))).elim
    · exact hp_ord ▸ orderOf_dvd_of_pow_eq_one hl
  let yu : Kkumˣ := Units.mk0 y' hy'_ne
  let η : Kkumˣ := Units.map σ.toMonoidHom yu / yu
  have hη_val : (η : Kkum) = σ y' / y' := by simp [η, yu]
  have hη_pow_pe : η ^ (p ^ e) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hη_val, Units.val_one, div_pow, ← map_pow, hy'_pow, σ.commutes,
      div_self ((map_ne_zero (algebraMap L Kkum)).mpr hx0)]
  have hηp_one : η ^ p = 1 :=
    coboundary_pow_prime_eq_one hp hk hk2 hke hω hσ_pow hη_pow_pe
  obtain ⟨r, _, hr_eq⟩ := hε_prim.eq_pow_of_pow_eq_one
    (show (η : Kkum) ^ p = 1 by simpa using congrArg Units.val hηp_one)
  let z' : Kkum := y' * (ζ' ^ r)⁻¹
  have hσ_z' : σ z' = z' := by
    have hσy : σ y' = (η : Kkum) * y' := by rw [hη_val, div_mul_cancel₀ _ hy'_ne]
    have hσζ : σ ζ' = ε * ζ' := (div_mul_cancel₀ _ hζ'_ne).symm
    calc σ z'
        = σ y' * ((σ ζ') ^ r)⁻¹ := by simp [z', map_mul, map_inv₀, map_pow]
      _ = (ε ^ r * y') * ((ε ^ r)⁻¹ * (ζ' ^ r)⁻¹) := by
          rw [hσy, ← hr_eq, hσζ, mul_pow, mul_inv]
      _ = y' * (ζ' ^ r)⁻¹ := by
          have hε_ne0 : ε ^ r ≠ 0 := pow_ne_zero r (hε_prim.ne_zero hp.ne_zero)
          field_simp [hε_ne0]
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp (mem_bot_of_fix_generator hσ_zpow hσ_z')
  refine ⟨z, (algebraMap L Kkum).injective ?_⟩
  rw [map_pow, hz]
  have hζ'_pe : ζ' ^ (p ^ e) = 1 := by
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p hke
    rw [hq, pow_mul, pow_succ', pow_mul, hζ'_pow, ← map_pow, hω.pow_eq_one, map_one, one_pow]
  calc z' ^ (p ^ e)
      = y' ^ (p ^ e) * ((ζ' ^ (p ^ e)) ^ r)⁻¹ := by
          rw [mul_pow, inv_pow, ← pow_mul, mul_comm r (p ^ e), pow_mul]
    _ = algebraMap L Kkum x := by rw [hy'_pow, hζ'_pe, one_pow, inv_one, mul_one]

private lemma odd_prime_base_descent
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    {p e : ℕ} (hp : p.Prime) {ζ₁ : E} (hζ₁ : IsPrimitiveRoot ζ₁ p)
    {x : F} (hx_ne : x ≠ 0) {y : E} (hy_mem : y ∈ IntermediateField.adjoin F {ζ₁})
    (hy_pow : y ^ (p ^ e) = algebraMap F E x) :
    ∃ y₀ : F, y₀ ^ (p ^ e) = x := by
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have hζ₁_int : IsIntegral F ζ₁ :=
    IsIntegral.of_pow hp.pos (by rw [hζ₁.pow_eq_one]; exact isIntegral_one)
  have hM1_fd : FiniteDimensional F (IntermediateField.adjoin F {ζ₁}) :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl; exact hζ₁_int
  let d := Module.finrank F (IntermediateField.adjoin F {ζ₁})
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_lt : d < p := by
    have hfin : d = (minpoly F ζ₁).natDegree := IntermediateField.adjoin.finrank hζ₁_int
    let g : F[X] := ∑ j ∈ Finset.range p, X ^ j
    have hg_ne : g ≠ 0 := fun h0 ↦ by
      have hev : Polynomial.evalRingHom (0 : F) g = 0 := by rw [h0, map_zero]
      rw [map_sum] at hev
      rw [Finset.sum_eq_single 0] at hev
      · simp at hev
      · intro b _ hb; simp [zero_pow hb]
      · intro hmem; exact (hmem (Finset.mem_range.mpr hp.pos)).elim
    have hg_eval : Polynomial.aeval ζ₁ g = 0 := by
      have hmul0 : Polynomial.aeval ζ₁ g * (ζ₁ - 1) = 0 := by
        rw [show Polynomial.aeval ζ₁ g = ∑ j ∈ Finset.range p, ζ₁ ^ j by simp [g],
          geom_sum_mul, hζ₁.pow_eq_one, sub_self]
      exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr (hζ₁.ne_one hp.one_lt))
    have hmin_le := Polynomial.natDegree_le_of_dvd (minpoly.dvd F ζ₁ hg_eval) hg_ne
    have hg_deg : g.natDegree ≤ p - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
      change (X ^ j : F[X]).natDegree ≤ p - 1
      rw [Polynomial.natDegree_X_pow]
      have := Finset.mem_range.mp hj
      omega
    omega
  have hd_cop : Nat.Coprime d (p ^ e) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm.pow_right e
  let y1 : IntermediateField.adjoin F {ζ₁} := ⟨y, hy_mem⟩
  have hy1_pow : y1 ^ (p ^ e) = algebraMap F (IntermediateField.adjoin F {ζ₁}) x :=
    Subtype.ext (by simpa [y1] using hy_pow)
  have hnorm : (Algebra.norm F y1) ^ (p ^ e) = x ^ d := by
    rw [← map_pow, hy1_pow, Algebra.norm_algebraMap]
  have hnorm_ne : Algebra.norm F y1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hpe_ne] at hnorm
    exact (pow_ne_zero d hx_ne) hnorm.symm
  let xu : Fˣ := Units.mk0 x hx_ne
  let nu : Fˣ := Units.mk0 (Algebra.norm F y1) hnorm_ne
  have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d (p ^ e) + ((p ^ e : ℕ) : ℤ) * Nat.gcdB d (p ^ e) := by
    have h1 := Nat.gcd_eq_gcd_ab d (p ^ e)
    rw [hd_cop.gcd_eq_one, Nat.cast_one] at h1
    exact h1
  have hnorm_u : nu ^ (p ^ e) = xu ^ d := Units.ext (by simpa [nu, xu] using hnorm)
  refine ⟨((nu ^ Nat.gcdA d (p ^ e) * xu ^ Nat.gcdB d (p ^ e) : Fˣ) : F), ?_⟩
  have hpow_u : (nu ^ Nat.gcdA d (p ^ e) * xu ^ Nat.gcdB d (p ^ e)) ^ (p ^ e) = xu := by
    rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (Nat.gcdA d (p ^ e)) ((p ^ e : ℕ) : ℤ),
      zpow_mul, zpow_natCast, hnorm_u, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      mul_comm (Nat.gcdB d (p ^ e)) ((p ^ e : ℕ) : ℤ), ← zpow_add, ← hbez, zpow_one]
  simpa [xu] using congrArg Units.val hpow_u

private lemma prime_power_descent_of_hasEnoughRootsOfUnity_four
    {F : Type*} [Field F] [NumberField F] [HasEnoughRootsOfUnity F 4]
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    IsCongruenceSubgroup ((powMonoidHom (p ^ e) : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have : NeZero (p ^ e) := ⟨hpe_ne⟩
  by_cases hp2_small : p = 2 ∧ e ≤ 2
  · obtain ⟨rfl, he2⟩ := hp2_small
    have : HasEnoughRootsOfUnity F (2 ^ e) :=
      HasEnoughRootsOfUnity.of_dvd F (n := 4) (by interval_cases e <;> decide)
    exact isCongruenceSubgroup_pow_of_hasEnoughRootsOfUnity
  let E := AlgebraicClosure F
  have : NeZero ((p ^ e : ℕ) : E) := ⟨Nat.cast_ne_zero.mpr hpe_ne⟩
  obtain ⟨ζe, hζe⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (p ^ e)
  let ζ : ℕ → E := fun k ↦ ζe ^ (p ^ (e - k))
  let M : ℕ → IntermediateField F E := fun k ↦ IntermediateField.adjoin F {ζ k}
  have hζ_prim : ∀ k ≤ e, IsPrimitiveRoot (ζ k) (p ^ k) := fun k hk ↦
    hζe.pow (Nat.pos_of_ne_zero hpe_ne) (by rw [mul_comm, ← pow_add, Nat.add_sub_of_le hk])
  have hζ_step : ∀ k, k + 1 ≤ e → ζ (k + 1) ^ p = ζ k := fun k hk ↦ by
    simp only [ζ, ← pow_mul, ← pow_succ]; congr 2; omega
  have hMe_fd : FiniteDimensional F (M e) :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact IsIntegral.of_pow (Nat.pos_of_ne_zero hpe_ne)
        (by rw [(hζ_prim e le_rfl).pow_eq_one]; exact isIntegral_one)
  have : NumberField (M e) := NumberField.of_module_finite (K := F) (L := M e)
  have hζe_mem : ζ e ∈ M e := IntermediateField.subset_adjoin F {ζ e} (Set.mem_singleton _)
  have hMe_prim : IsPrimitiveRoot (⟨ζ e, hζe_mem⟩ : M e) (p ^ e) :=
    (show IsPrimitiveRoot (algebraMap (M e) E ⟨ζ e, hζe_mem⟩) (p ^ e) from
      hζ_prim e le_rfl).of_map_of_injective Subtype.val_injective
  have : HasEnoughRootsOfUnity (M e) (p ^ e) :=
    ⟨⟨⟨ζ e, hζe_mem⟩, hMe_prim⟩, rootsOfUnity.isCyclic (M e) (p ^ e)⟩
  obtain ⟨𝔅, h𝔅_ne, h𝔅_le⟩ :=
    isCongruenceSubgroup_pow_of_hasEnoughRootsOfUnity (F := M e) (m := p ^ e)
  let 𝔞 : Ideal (𝓞 F) := 𝔅.comap (algebraMap (𝓞 F) (𝓞 (M e)))
  let k₀ : ℕ := if p = 2 then 2 else 1
  have hk₀_le : k₀ ≤ e := by
    by_cases hp2 : p = 2
    · simp only [k₀, hp2, ↓reduceIte]; by_contra hlt; exact hp2_small ⟨hp2, by omega⟩
    · simp only [k₀, hp2, ↓reduceIte]; exact he
  have hdown : ∀ (d k : ℕ), k₀ ≤ k → k + d = e →
      ∀ x : F, (∃ y ∈ M e, y ^ (p ^ e) = algebraMap F E x) →
        ∃ y ∈ M k, y ^ (p ^ e) = algebraMap F E x := fun d ↦ by
    induction d with
    | zero =>
        intro k _ hke x h
        rw [add_zero] at hke
        subst hke
        exact h
    | succ d ih =>
        intro k hk₀ hkde x h
        have hke_succ : k + 1 ≤ e := by omega
        obtain ⟨y, hy_mem, hy_pow⟩ := ih (k + 1) (by omega) (by omega) x h
        let ωk : M k := ⟨ζ k, IntermediateField.subset_adjoin F {ζ k} (Set.mem_singleton _)⟩
        have hωk_prim : IsPrimitiveRoot ωk (p ^ k) :=
          (show IsPrimitiveRoot (algebraMap (M k) E ωk) (p ^ k) from
            hζ_prim k (by omega)).of_map_of_injective Subtype.val_injective
        have hy_adjoin : y ∈ IntermediateField.adjoin (M k) {ζ (k + 1)} := by
          let S : IntermediateField F E :=
            (IntermediateField.adjoin (M k) {ζ (k + 1)}).restrictScalars F
          have hsub : M (k + 1) ≤ S := IntermediateField.adjoin_le_iff.mpr fun _ hz ↦ by
            rcases Set.mem_singleton_iff.mp hz with rfl
            exact IntermediateField.subset_adjoin (M k) {ζ (k + 1)} (Set.mem_singleton _)
          exact hsub hy_mem
        have hk1 : 1 ≤ k := by
          by_cases hp2 : p = 2 <;> simp only [k₀, hp2, ↓reduceIte] at hk₀ <;> omega
        have hk2 : p = 2 → 2 ≤ k := fun hp2 ↦ by simp only [k₀, hp2, ↓reduceIte] at hk₀; exact hk₀
        have hy_pow_mk : y ^ (p ^ e) = algebraMap (M k) E (algebraMap F (M k) x) := hy_pow
        obtain ⟨z, hz⟩ := prime_power_step_descent (L := M k) (E := E) hp hk1 hk2 hke_succ
          hωk_prim (hζ_step k hke_succ) hy_adjoin hy_pow_mk
        exact ⟨z.1, z.2, by simpa using congrArg Subtype.val hz⟩
  refine ⟨𝔞, comap_ne_bot_ringOfIntegers h𝔅_ne, fun u hu ↦ ?_⟩
  have hu_Me : Units.map (algebraMap (𝓞 F) (𝓞 (M e))).toMonoidHom u ∈
      principalCongruenceSubgroup 𝔅 := by
    rw [mem_principalCongruenceSubgroup] at hu ⊢
    simpa [𝔞, map_sub, map_one] using hu
  obtain ⟨w, hw⟩ := h𝔅_le hu_Me
  have hMe_pow : ((w : 𝓞 (M e)) : M e).1 ^ (p ^ e) = algebraMap F E (u : F) := by
    have h1 : ((w : 𝓞 (M e)) : M e) ^ (p ^ e) = algebraMap F (M e) (u : F) := by
      have h2 := congrArg (fun t : (𝓞 (M e))ˣ ↦ ((t : 𝓞 (M e)) : M e)) hw
      have h2' : ((w : 𝓞 (M e)) : M e) ^ (p ^ e) =
          algebraMap (𝓞 (M e)) (M e) (algebraMap (𝓞 F) (𝓞 (M e)) (u : 𝓞 F)) := by
        simpa [powMonoidHom] using h2
      rw [h2', ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 (M e)) (M e),
        IsScalarTower.algebraMap_apply (𝓞 F) F (M e)]
    simpa using congrArg Subtype.val h1
  obtain ⟨y, hy_mem, hy_pow⟩ := hdown (e - k₀) k₀ le_rfl (Nat.add_sub_of_le hk₀_le) (u : F)
    ⟨_, ((w : 𝓞 (M e)) : M e).2, hMe_pow⟩
  have hex_F : ∃ y₀ : F, y₀ ^ (p ^ e) = (u : F) := by
    by_cases hp2 : p = 2
    · subst hp2
      rw [show k₀ = 2 by simp [k₀]] at hy_mem
      obtain ⟨i₀, hi₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F 4
      obtain ⟨r, _, hr⟩ :=
        (hi₀.map_of_injective (algebraMap F E).injective).eq_pow_of_pow_eq_one
          (by simpa using (hζ_prim 2 (by omega)).pow_eq_one)
      have hM2_bot : M 2 ≤ ⊥ := IntermediateField.adjoin_le_iff.mpr fun _ hz ↦ by
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact IntermediateField.mem_bot.mpr ⟨i₀ ^ r, by rw [map_pow, hr]⟩
      obtain ⟨y₀, hy₀⟩ := IntermediateField.mem_bot.mp (hM2_bot hy_mem)
      exact ⟨y₀, (algebraMap F E).injective (by rw [map_pow, hy₀, hy_pow])⟩
    · rw [show k₀ = 1 by simp [k₀, hp2]] at hy_mem
      exact odd_prime_base_descent hp (by simpa using hζ_prim 1 he)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom u).ne_zero hy_mem hy_pow
  obtain ⟨y₀, hy₀⟩ := hex_F
  exact units_of_pow_eq_ringOfIntegers (Nat.pos_of_ne_zero hpe_ne) hy₀

private lemma isCongruenceSubgroup_pow_of_hasEnoughRootsOfUnity_four
    {F : Type*} [Field F] [NumberField F] [HasEnoughRootsOfUnity F 4] :
    ∀ n : ℕ, n ≠ 0 → IsCongruenceSubgroup ((powMonoidHom n : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        have htop : (powMonoidHom 1 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range = ⊤ :=
          eq_top_iff.mpr fun u _ ↦ ⟨u, by simp [powMonoidHom]⟩
        rw [htop]
        exact IsCongruenceSubgroup.top
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      let e := n.factorization p
      have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        ((Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hp, Nat.minFac_dvd n⟩))
      let a := p ^ e
      let b := n / a
      have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
      have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
      have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp hn).pow_left e
      have hb_ne : b ≠ 0 := fun h0 ↦ hn (by rw [← hab, h0, mul_zero])
      have hb_lt : b < n := by
        rw [← hab]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hb_ne) (one_lt_pow₀ hp.one_lt (by omega))
      have hA : IsCongruenceSubgroup ((powMonoidHom a : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) :=
        prime_power_descent_of_hasEnoughRootsOfUnity_four hp he
      have hB : IsCongruenceSubgroup ((powMonoidHom b : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) :=
        ih b hb_lt hb_ne
      refine (hA.inf hB).mono ?_
      rintro x ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      change u ^ a = x at hu
      change v ^ b = x at hv
      have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
        have := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one] at this; simpa using this
      refine ⟨v ^ Nat.gcdA a b * u ^ Nat.gcdB a b, ?_⟩
      change (v ^ Nat.gcdA a b * u ^ Nat.gcdB a b) ^ n = x
      rw [← hab, mul_pow]
      have h1 : (v ^ Nat.gcdA a b) ^ (a * b) = x ^ ((a : ℤ) * Nat.gcdA a b) := by
        rw [← zpow_natCast, ← zpow_mul,
          show Nat.gcdA a b * ((a * b : ℕ) : ℤ) = (b : ℤ) * ((a : ℤ) * Nat.gcdA a b) by
            push_cast; ring,
          zpow_mul, zpow_natCast, hv]
      have h2 : (u ^ Nat.gcdB a b) ^ (a * b) = x ^ ((b : ℤ) * Nat.gcdB a b) := by
        rw [← zpow_natCast, ← zpow_mul,
          show Nat.gcdB a b * ((a * b : ℕ) : ℤ) = (a : ℤ) * ((b : ℤ) * Nat.gcdB a b) by
            push_cast; ring,
          zpow_mul, zpow_natCast, hu]
      rw [h1, h2, ← zpow_add, ← hbez, zpow_one]

private lemma not_neg_sq_congr_one_mod_inert_prime
    {K K₁ : Type*} [Field K] [NumberField K] [Field K₁] [Algebra K K₁]
    {𝔭₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (h2_not : (2 : 𝓞 K) ∉ 𝔭₀.asIdeal)
    {Q₀ : 𝔭₀.asIdeal.primesOver (𝓞 K₁)} {τ : K₁ ≃ₐ[K] K₁}
    (hQ₀_frob : IsArithFrobAt (𝓞 K) τ Q₀.1) {iInt : 𝓞 K₁}
    (hi_sq : iInt ^ 2 = -1) (hτ_i : τ • iInt = -iInt)
    {c : 𝓞 K} (hc : c ^ 2 + 1 ∈ 𝔭₀.asIdeal) : False := by
  have hQ₀_prime : Q₀.1.IsPrime := Q₀.2.1
  have hunder : Q₀.1.under (𝓞 K) = 𝔭₀.asIdeal := Q₀.2.2.over.symm
  have hprod_mem : (algebraMap (𝓞 K) (𝓞 K₁) c - iInt) *
      (algebraMap (𝓞 K) (𝓞 K₁) c + iInt) ∈ Q₀.1 := by
    have hfac : (algebraMap (𝓞 K) (𝓞 K₁) c - iInt) *
        (algebraMap (𝓞 K) (𝓞 K₁) c + iInt) = algebraMap (𝓞 K) (𝓞 K₁) (c ^ 2 + 1) := by
      rw [map_add, map_pow, map_one]; linear_combination -hi_sq
    rw [hfac]
    rw [← hunder] at hc
    exact hc
  have : 𝔭₀.asIdeal.IsMaximal := 𝔭₀.isMaximal
  let _ : Field (𝓞 K ⧸ 𝔭₀.asIdeal) := Ideal.Quotient.field 𝔭₀.asIdeal
  have : Finite (𝓞 K ⧸ 𝔭₀.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭₀.asIdeal 𝔭₀.ne_bot
  let _ : Fintype (𝓞 K ⧸ 𝔭₀.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ 𝔭₀.asIdeal)
  let f : (𝓞 K ⧸ 𝔭₀.asIdeal) →+* (𝓞 K₁ ⧸ Q₀.1) :=
    Ideal.quotientMap Q₀.1 (algebraMap (𝓞 K) (𝓞 K₁)) (fun _ hx ↦ by rw [← hunder] at hx; exact hx)
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 K ⧸ 𝔭₀.asIdeal, Ideal.Quotient.mk Q₀.1 iInt = f t := by
    rcases hQ₀_prime.mem_or_mem hprod_mem with h1 | h2
    · exact ⟨Ideal.Quotient.mk 𝔭₀.asIdeal c, (Ideal.Quotient.eq.mpr h1).symm⟩
    · refine ⟨Ideal.Quotient.mk 𝔭₀.asIdeal (-c), Ideal.Quotient.eq.mpr ?_⟩
      simpa [map_neg, sub_neg_eq_add, add_comm] using h2
  have hmk_τ : Ideal.Quotient.mk Q₀.1 (τ • iInt) = Ideal.Quotient.mk Q₀.1 iInt := by
    have h1 := hQ₀_frob.mk_apply iInt
    change Ideal.Quotient.mk Q₀.1 (τ • iInt) =
      (Ideal.Quotient.mk Q₀.1 iInt) ^ Nat.card (𝓞 K ⧸ Q₀.1.under (𝓞 K)) at h1
    rw [h1, hunder, Nat.card_eq_fintype_card, ht, ← map_pow, FiniteField.pow_card]
  rw [hτ_i] at hmk_τ
  have h2i : (2 : 𝓞 K₁) * iInt ∈ Q₀.1 := by
    simpa [sub_neg_eq_add, two_mul] using Ideal.Quotient.eq.mp hmk_τ.symm
  have h2_mem : (2 : 𝓞 K₁) ∈ Q₀.1 := by
    have h1 := Q₀.1.mul_mem_right iInt h2i
    rw [show (2 : 𝓞 K₁) * iInt * iInt = -(2 : 𝓞 K₁) by rw [mul_assoc, ← sq, hi_sq, mul_neg_one]]
      at h1
    simpa using Q₀.1.neg_mem h1
  have h2_in : (2 : 𝓞 K) ∈ Q₀.1.under (𝓞 K) := by
    change algebraMap (𝓞 K) (𝓞 K₁) 2 ∈ Q₀.1
    rw [map_ofNat]
    exact h2_mem
  rw [hunder] at h2_in
  exact h2_not h2_in

end Helpers

/-! ### Chevalley's congruence subgroup theorem -/

section Chevalley

variable {K : Type*} [Field K] [NumberField K]

/-- For every nonzero natural number `n`, the subgroup of `n`-th powers of units in `(𝓞 K)ˣ` is a
congruence subgroup. -/
theorem isCongruenceSubgroup_pow {n : ℕ} (hn : n ≠ 0) :
    IsCongruenceSubgroup ((powMonoidHom n : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := by
  classical
  let E := AlgebraicClosure K
  have : NeZero ((4 : ℕ) : E) := ⟨by norm_num⟩
  obtain ⟨i₄, hi₄⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E 4
  have hi₄_sq : i₄ ^ 2 = -1 := by
    rcases sq_eq_one_iff.mp (show (i₄ ^ 2) ^ 2 = 1 by rw [← pow_mul]; exact hi₄.pow_eq_one) with
      h1 | hm1
    · exact ((hi₄.pow_ne_one_of_pos_of_lt (by decide) (by decide)) h1).elim
    · exact hm1
  by_cases hi₄_bot : i₄ ∈ (⊥ : IntermediateField K E)
  · obtain ⟨iK, hiK⟩ := IntermediateField.mem_bot.mp hi₄_bot
    have hiK_prim : IsPrimitiveRoot iK 4 :=
      (show IsPrimitiveRoot (algebraMap K E iK) 4 by rwa [hiK]).of_map_of_injective
        (algebraMap K E).injective
    have : HasEnoughRootsOfUnity K 4 := ⟨⟨iK, hiK_prim⟩, rootsOfUnity.isCyclic K 4⟩
    exact isCongruenceSubgroup_pow_of_hasEnoughRootsOfUnity_four n hn
  have h2_prim : IsPrimitiveRoot (-1 : K) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hodd : Odd l := Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp fun h0 ↦
      hndvd (Nat.dvd_of_mod_eq_zero h0))
    rw [hodd.neg_one_pow] at hl
    have : (2 : K) = 0 := by linear_combination -hl
    norm_num at this
  have : HasEnoughRootsOfUnity K 2 := ⟨⟨-1, h2_prim⟩, rootsOfUnity.isCyclic K 2⟩
  have hneg1_ne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hi₄_pow2 : i₄ ^ 2 = algebraMap K E (-1 : K) := by rw [hi₄_sq, map_neg, map_one]
  let u₀ : Kˣ := Units.mk0 (-1 : K) hneg1_ne
  let K₁ : IntermediateField K E := TauCeti.kummerField E 2 (Subgroup.zpowers u₀)
  obtain ⟨_, hK1_fd, hK1_finrank, hK1_gal, τ, _, _, hτ_ne⟩ :=
    prime_kummer_cyclic_setup Nat.prime_two hneg1_ne hi₄_pow2 hi₄_bot
  have : NumberField K₁ := NumberField.of_module_finite (K := K) (L := K₁)
  let i₄' : K₁ := ⟨i₄, TauCeti.mem_kummerField_of_pow_eq (Subgroup.mem_zpowers u₀) hi₄_pow2⟩
  have hi₄'_sq : i₄' ^ 2 = -1 := Subtype.ext (by simpa [i₄'] using hi₄_sq)
  have hi₄'_prim : IsPrimitiveRoot i₄' 4 :=
    (show IsPrimitiveRoot (algebraMap K₁ E i₄') 4 from hi₄).of_map_of_injective
      Subtype.val_injective
  have : HasEnoughRootsOfUnity K₁ 4 := ⟨⟨i₄', hi₄'_prim⟩, rootsOfUnity.isCyclic K₁ 4⟩
  have hτ_i₄' : τ i₄' = -i₄' :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hi₄'_sq, map_neg, map_one])).resolve_left hτ_ne
  obtain ⟨𝔅, h𝔅_ne, h𝔅_le⟩ :=
    isCongruenceSubgroup_pow_of_hasEnoughRootsOfUnity_four (F := K₁) (2 * n)
      (mul_ne_zero two_ne_zero hn)
  obtain ⟨𝔭₀, h𝔭₀_frob, h2_not_mem⟩ :=
    ((NumberField.Chebotarev.infinite_frobeniusPrimeSet K K₁ (ConjClasses.mk τ)).sdiff
      (finite_primes_containing_natCast (F := K) two_ne_zero)).nonempty
  obtain ⟨Q₀, hQ₀_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭₀_frob
  let 𝔞₁ : Ideal (𝓞 K) := 𝔅.comap (algebraMap (𝓞 K) (𝓞 K₁))
  have h𝔞₁_ne : 𝔞₁ ≠ ⊥ := comap_ne_bot_ringOfIntegers h𝔅_ne
  let 𝔞 : Ideal (𝓞 K) := 𝔞₁ * 𝔭₀.asIdeal
  have h𝔞_ne : 𝔞 ≠ ⊥ := by
    rw [← Submodule.zero_eq_bot] at h𝔞₁_ne ⊢
    exact mul_ne_zero h𝔞₁_ne (by rw [Submodule.zero_eq_bot]; exact 𝔭₀.ne_bot)
  have hi₄'_int : IsIntegral ℤ i₄' :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [hi₄'_sq]; exact isIntegral_one.neg)
  let iInt : 𝓞 K₁ := ⟨i₄', hi₄'_int⟩
  have hiInt_val : algebraMap (𝓞 K₁) K₁ iInt = i₄' := NumberField.RingOfIntegers.map_mk _ _
  have hiInt_sq : iInt ^ 2 = -1 :=
    NumberField.RingOfIntegers.coe_injective
      (by rw [map_pow, map_neg, map_one, hiInt_val]; exact hi₄'_sq)
  have hτ_iInt : τ • iInt = -iInt := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [NumberField.algebraMap_smul_eq_apply, map_neg]
    change τ i₄' = -i₄'
    exact hτ_i₄'
  refine ⟨𝔞, h𝔞_ne, fun u hu ↦ ?_⟩
  rw [mem_principalCongruenceSubgroup] at hu
  have hu_K1 : Units.map (algebraMap (𝓞 K) (𝓞 K₁)).toMonoidHom u ∈
      principalCongruenceSubgroup 𝔅 := by
    rw [mem_principalCongruenceSubgroup]
    simpa [𝔞₁, map_sub, map_one] using Ideal.mul_le_left hu
  obtain ⟨w, hw⟩ := h𝔅_le hu_K1
  let η : (𝓞 K)ˣ := Units.map (NumberField.RingOfIntegers.norm K) w
  have hnorm_eq : (η ^ n : (𝓞 K)ˣ) ^ 2 = u ^ 2 := by
    have h2 : η ^ (2 * n) = Units.map (NumberField.RingOfIntegers.norm K)
        (Units.map (algebraMap (𝓞 K) (𝓞 K₁)).toMonoidHom u) := by
      simpa [η, powMonoidHom, map_pow] using
        congrArg (Units.map (NumberField.RingOfIntegers.norm K)) hw
    apply Units.ext
    have h3 := congrArg Units.val h2
    simp only [Units.val_pow_eq_pow_val, Units.coe_map] at h3
    change (NumberField.RingOfIntegers.norm K (w : 𝓞 K₁)) ^ (2 * n) =
      NumberField.RingOfIntegers.norm K (algebraMap (𝓞 K) (𝓞 K₁) (u : 𝓞 K)) at h3
    rw [NumberField.RingOfIntegers.norm_algebraMap, hK1_finrank] at h3
    simpa [η, pow_mul, mul_comm 2 n] using h3
  have hsq : ((u : 𝓞 K)) ^ 2 = ((η ^ n : (𝓞 K)ˣ) : 𝓞 K) ^ 2 := by
    simpa using (congrArg Units.val hnorm_eq).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact ⟨η, Units.ext hpos.symm⟩
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · exfalso
      let c : 𝓞 K := (η ^ k : (𝓞 K)ˣ)
      have hc_sq : c ^ 2 + 1 ∈ 𝔭₀.asIdeal := by
        have hu₀ : (u : 𝓞 K) - 1 ∈ 𝔭₀.asIdeal := Ideal.mul_le_right hu
        have hu_eq : (u : 𝓞 K) = -(c ^ 2) := by rw [hneg, pow_add, Units.val_mul, sq]
        rw [hu_eq] at hu₀
        simpa [neg_add_rev, sub_eq_add_neg, add_comm] using 𝔭₀.asIdeal.neg_mem hu₀
      exact not_neg_sq_congr_one_mod_inert_prime h2_not_mem hQ₀_frob hiInt_sq hτ_iInt hc_sq
    · refine ⟨-η, Units.ext ?_⟩
      change ((-η : (𝓞 K)ˣ) : 𝓞 K) ^ n = (u : 𝓞 K)
      rw [Units.val_neg, hodd.neg_pow, hneg]
      simp

/-- **Chevalley's congruence subgroup theorem (1951).** Every finite-index subgroup of the unit
group `(𝓞 K)ˣ` of an algebraic number field `K` is a congruence subgroup. -/
theorem isCongruenceSubgroup_of_finiteIndex {U : Subgroup (𝓞 K)ˣ} [U.FiniteIndex] :
    IsCongruenceSubgroup U := by
  have hn : U.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  refine (isCongruenceSubgroup_pow hn).mono ?_
  rintro _ ⟨u, rfl⟩
  exact Subgroup.pow_index_mem U u

/-- **Chevalley's characterization of congruence subgroups of `(𝓞 K)ˣ`.** A subgroup of `(𝓞 K)ˣ`
is a congruence subgroup if and only if it has finite index. -/
theorem isCongruenceSubgroup_iff_finiteIndex {U : Subgroup (𝓞 K)ˣ} :
    IsCongruenceSubgroup U ↔ U.FiniteIndex :=
  ⟨fun h ↦ h.finiteIndex, fun h ↦ @isCongruenceSubgroup_of_finiteIndex K _ _ U h⟩

end Chevalley

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness on `ℚ`: the principal congruence subgroup of `(𝓞 ℚ)ˣ` modulo `(3)` is
trivial and has index `2`. -/
theorem principalCongruenceSubgroup_rat_span_three :
    principalCongruenceSubgroup (Ideal.span {(3 : 𝓞 ℚ)}) = ⊥ ∧
      (principalCongruenceSubgroup (Ideal.span {(3 : 𝓞 ℚ)})).index = 2 := by
  have heq : principalCongruenceSubgroup (Ideal.span {(3 : 𝓞 ℚ)}) = ⊥ := by
    ext u
    simp only [mem_principalCongruenceSubgroup, Subgroup.mem_bot]
    constructor
    · intro hu
      let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
      rcases Int.units_eq_one_or (Units.map e.toMonoidHom u) with h1 | hm1
      · exact Units.ext (e.injective (by simpa [e] using congrArg Units.val h1))
      · exfalso
        have hu_neg : e (u : 𝓞 ℚ) = -1 := by simpa [e] using congrArg Units.val hm1
        obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hu
        have hk_int := congrArg e hk
        rw [map_sub, map_one, map_mul, map_ofNat, hu_neg] at hk_int
        have hdvd : (3 : ℤ) ∣ (-2 : ℤ) := ⟨e k, by linarith⟩
        norm_num at hdvd
    · rintro rfl
      simp
  refine ⟨heq, ?_⟩
  rw [heq, Subgroup.index_bot,
    Nat.card_congr (Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv).toEquiv]
  exact Nat.card_eq_fintype_card.trans (by decide)

/-- Sharpness of the nonzero-ideal hypothesis: whenever `(𝓞 K)ˣ` is infinite, the principal
congruence subgroup of the zero ideal `⊥` does not have finite index. -/
theorem not_finiteIndex_principalCongruenceSubgroup_bot_of_infinite
    (K : Type*) [Field K] [Infinite (𝓞 K)ˣ] :
    ¬ (principalCongruenceSubgroup (⊥ : Ideal (𝓞 K))).FiniteIndex := by
  rw [principalCongruenceSubgroup_bot]
  intro hfin
  exact hfin.index_ne_zero (by rw [Subgroup.index_bot]; exact Nat.card_eq_zero_of_infinite)

/-- Whenever `(𝓞 K)ˣ` is infinite, the trivial subgroup `⊥` is not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_bot_of_infinite
    (K : Type*) [Field K] [NumberField K] [Infinite (𝓞 K)ˣ] :
    ¬ IsCongruenceSubgroup (⊥ : Subgroup (𝓞 K)ˣ) := fun h ↦ by
  have hfin := h.finiteIndex
  rw [← principalCongruenceSubgroup_bot] at hfin
  exact not_finiteIndex_principalCongruenceSubgroup_bot_of_infinite K hfin

/-- The integer `2` is not a square in `ℤ`. -/
scoped instance instFactNotIsSquareTwoInt : Fact (¬ IsSquare (2 : ℤ)) :=
  ⟨(Int.prime_iff_natAbs_prime.mpr (by decide)).not_isSquare⟩

/-- The rational `2` is not a square in `ℚ`, endowing `QuadraticAlgebra ℚ 2 0` with its canonical
`Field` and `NumberField` instances. -/
scoped instance instFactNotIsSquareTwoRat : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨by simpa using (Rat.isSquare_intCast_iff (z := 2)).not.mpr instFactNotIsSquareTwoInt.out⟩

/-- The unit group of `QuadraticAlgebra ℚ 2 0` (`ℚ(√2)`) is infinite, witnessed by powers of the
fundamental unit `1 + √2`. -/
theorem infinite_units_sqrtTwo :
    Infinite (𝓞 (QuadraticAlgebra ℚ 2 0))ˣ := by
  let ω : QuadraticAlgebra ℚ 2 0 := ⟨0, 1⟩
  have hω_sq : ω ^ 2 = 2 := by ext <;> simp [ω, sq]
  have hω_int : IsIntegral ℤ ω :=
    IsIntegral.of_pow (by decide : 0 < 2)
      (by rw [hω_sq, show (2 : QuadraticAlgebra ℚ 2 0) = 1 + 1 by norm_num]
          exact isIntegral_one.add isIntegral_one)
  let a : 𝓞 (QuadraticAlgebra ℚ 2 0) := ⟨1 + ω, isIntegral_one.add hω_int⟩
  let b : 𝓞 (QuadraticAlgebra ℚ 2 0) := ⟨ω - 1, hω_int.sub isIntegral_one⟩
  let ι : 𝓞 (QuadraticAlgebra ℚ 2 0) →+* QuadraticAlgebra ℚ 2 0 :=
    algebraMap (𝓞 (QuadraticAlgebra ℚ 2 0)) (QuadraticAlgebra ℚ 2 0)
  have ha : ι a = 1 + ω := NumberField.RingOfIntegers.map_mk _ _
  have hb : ι b = ω - 1 := NumberField.RingOfIntegers.map_mk _ _
  let u₀ : (𝓞 (QuadraticAlgebra ℚ 2 0))ˣ :=
    { val := a
      inv := b
      val_inv := NumberField.RingOfIntegers.coe_injective (by
        change ι (a * b) = ι 1
        rw [map_mul, map_one, ha, hb]
        ext <;> simp [ω, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num)
      inv_val := NumberField.RingOfIntegers.coe_injective (by
        change ι (b * a) = ι 1
        rw [map_mul, map_one, ha, hb]
        ext <;> simp [ω, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num) }
  have hre0 : (ι (u₀ : 𝓞 (QuadraticAlgebra ℚ 2 0))).re = 1 := by
    change (ι a).re = 1
    rw [ha]
    simp [ω, QuadraticAlgebra.re_one]
  have him0 : (ι (u₀ : 𝓞 (QuadraticAlgebra ℚ 2 0))).im = 1 := by
    change (ι a).im = 1
    rw [ha]
    simp [ω, QuadraticAlgebra.im_one]
  have hpos : ∀ n : ℕ,
      1 ≤ (ι ((u₀ ^ n : (𝓞 (QuadraticAlgebra ℚ 2 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ 2 0))).re ∧
      0 ≤ (ι ((u₀ ^ n : (𝓞 (QuadraticAlgebra ℚ 2 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ 2 0))).im :=
    fun n ↦ by
      induction n with
      | zero =>
          simp only [pow_zero, Units.val_one, map_one, QuadraticAlgebra.re_one,
            QuadraticAlgebra.im_one]
          norm_num
      | succ n ih =>
          rw [pow_succ, Units.val_mul, map_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            hre0, him0]
          constructor <;> linarith
  have hstrict : StrictMono (fun n : ℕ ↦
      (ι ((u₀ ^ n : (𝓞 (QuadraticAlgebra ℚ 2 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ 2 0))).im) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have ⟨hre, him⟩ := hpos n
    rw [pow_succ, Units.val_mul, map_mul, QuadraticAlgebra.im_mul, hre0, him0]
    linarith
  exact Infinite.of_injective (fun n : ℕ ↦ u₀ ^ n) fun m n hmn ↦
    hstrict.injective (congrArg (fun x : (𝓞 (QuadraticAlgebra ℚ 2 0))ˣ ↦
      (ι (x : 𝓞 (QuadraticAlgebra ℚ 2 0))).im) hmn)

/-- Concrete sharpness witness on `ℚ(√2)`: `principalCongruenceSubgroup ⊥` does not have finite
index in `(𝓞 (QuadraticAlgebra ℚ 2 0))ˣ`. -/
theorem not_finiteIndex_principalCongruenceSubgroup_bot_sqrtTwo :
    ¬ (principalCongruenceSubgroup (⊥ : Ideal (𝓞 (QuadraticAlgebra ℚ 2 0)))).FiniteIndex := by
  have : Infinite (𝓞 (QuadraticAlgebra ℚ 2 0))ˣ := infinite_units_sqrtTwo
  exact not_finiteIndex_principalCongruenceSubgroup_bot_of_infinite (QuadraticAlgebra ℚ 2 0)

/-- Concrete sharpness witness on `ℚ(√2)`: the trivial subgroup `⊥` of
`(𝓞 (QuadraticAlgebra ℚ 2 0))ˣ` is not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_bot_sqrtTwo :
    ¬ IsCongruenceSubgroup (⊥ : Subgroup (𝓞 (QuadraticAlgebra ℚ 2 0))ˣ) := by
  have : Infinite (𝓞 (QuadraticAlgebra ℚ 2 0))ˣ := infinite_units_sqrtTwo
  exact not_isCongruenceSubgroup_bot_of_infinite (QuadraticAlgebra ℚ 2 0)

end Witnesses

end NumberField.Units
