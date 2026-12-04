module

/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic
public import TauCeti.NumberTheory.NumberField.FixedField
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RingTheory.DedekindDomain.Discriminant.Basic
public import TauCeti.RingTheory.Ideal.RamificationGroup

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.LocalField.Herbrand.ArtinConductor
import TauCeti.NumberTheory.LocalField.LowerIndex
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.NumberTheory.NumberField.LocalGlobal.Discriminant
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.RepresentationTheory.CharacterTable.Kernel
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.CharacterTable.Values

/-!
# Global Artin Conductors of Galois Representations

For a finite Galois extension `L / F` of number fields with Galois group `G = Gal(L / F)`, a
function `χ : G → ℂ`, and a height-one prime `𝔭` of `𝓞 F`, this file defines the local Artin
conductor exponent `artinConductorRatExp F L χ 𝔭` via Serre's lower ramification group formula

`f(χ, 𝔭) = |G_0|⁻¹ ∑_{i ≥ 0} ∑_{σ ∈ G_i} (Re(χ(1)) - Re(χ(σ)))`,

where `G_i = w.asIdeal.ramificationGroup Gal(L / F) i` for a prime `w` of `𝓞 L` above `𝔭`, and the
global Artin conductor norm `q(χ) = ∏_{𝔭} (N 𝔭) ^ f(χ, 𝔭)`.

## Main definitions

* `TauCeti.LFunctions.irreducibleCharactersFinset`: the finite set of irreducible characters of a
  finite group over an algebraically closed field of characteristic zero.
* `TauCeti.LFunctions.artinConductorRatExpAt`, `TauCeti.LFunctions.artinConductorRatExp`: the local
  Artin conductor exponent at a prime `w` of `𝓞 L` or `𝔭` of `𝓞 F`.
* `TauCeti.LFunctions.artinConductor`: the global Artin conductor norm `q(χ)`.

## Main results

* `artinConductorRatExp_eq_artinConductorRatExpAt`: independence of `w ∣ 𝔭` for class functions.
* `artinConductorRatExp_nonneg_of_character`, `one_le_artinConductor_of_character`: nonnegativity
  and `1 ≤ q(χ)` for representation characters and nonnegative combinations of irreducibles.
* `artinConductorRatExp_add`, `artinConductor_add`, `artinConductor_one`,
  `artinConductorRatExp_eq_zero_of_notMem_ramifiedPrimes`: additivity, normalization on `1`, and
  vanishing outside `ramifiedPrimes F L`.
* `artinConductorRatExp_comp_restrictNormalHom`, `artinConductor_comp_restrictNormalHom`:
  inflation invariance in Galois towers and for fixed fields of normal subgroups.
* `sum_irreducibleCharactersFinset_mul_artinConductorRatExp_eq_multiplicity_relDiscr`,
  `prod_artinConductor_pow_floor_eq_natAbs_discr`: prime-by-prime and global conductor–discriminant
  formulas.
* `artinConductor_rpow_re_one_le_natAbs_discr`, `log_artinConductor_le_log_natAbs_discr`: upper
  bound `q(χ)^{χ(1)} ≤ |d_K|` for irreducible characters.
* `natAbs_discr_le_artinConductor_pow_card_of_injective`,
  `card_inv_mul_log_natAbs_discr_le_log_artinConductor_of_injective`: Cho–Lemke Oliver–Zaman
  faithful discriminant–conductor bound (`|d_K| ≤ q(χ)^{|G|}`) for faithful characters.
* `artinConductorRatExp_eq_exponent_abelianConductor`,
  `artinConductor_eq_absNorm_abelianConductor`: agreement with `abelianConductor` for linear
  characters of abelian extensions.

## References

* J.-P. Serre, *Corps Locaux*, Chapter IV and Chapter VI, §§2–3.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §11.
* P. J. Cho, R. J. Lemke Oliver, and A. Zaman, *Effective Chebotarev density theorem*.
-/

public noncomputable section

open Complex Ideal IsDedekindDomain NumberField TauCeti
open scoped AdicCompletionExtension NumberField Pointwise

namespace TauCeti.LFunctions

/-! ### Irreducible character finset and regular character identity -/

section IrreducibleCharactersFinset

variable (k : Type*) (G : Type*) [Field k] [Group G] [Finite G] [IsAlgClosed k] [CharZero k]

/-- **The finite set of irreducible characters** of a finite group `G` over an algebraically closed
field `k` of characteristic zero. -/
def irreducibleCharactersFinset : Finset (G → k) := by
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (Set.toFinite (TauCeti.irreducibleCharacters k G)).toFinset

/-- Definitional expansion of `irreducibleCharactersFinset k G`. -/
theorem irreducibleCharactersFinset_def :
    let _ : Invertible (Nat.card G : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    irreducibleCharactersFinset k G = (Set.toFinite (TauCeti.irreducibleCharacters k G)).toFinset :=
  (rfl)

variable {k G}

/-- Membership in `irreducibleCharactersFinset k G` is membership in
`TauCeti.irreducibleCharacters k G`. -/
@[simp]
theorem mem_irreducibleCharactersFinset {χ : G → k} :
    χ ∈ irreducibleCharactersFinset k G ↔ χ ∈ TauCeti.irreducibleCharacters k G := by
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [irreducibleCharactersFinset_def, Set.Finite.mem_toFinset]

end IrreducibleCharactersFinset

section ComplexCharacters

variable {G : Type*} [Group G] [Finite G]

/-- Every irreducible complex character takes a positive natural number value at `1`. -/
theorem exists_nat_pos_apply_one_of_mem_irreducibleCharacters {χ : G → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) : ∃ d : ℕ, 0 < d ∧ χ 1 = (d : ℂ) := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hχ
  exact ⟨TauCeti.characterDegree ℂ i, TauCeti.characterDegree_pos ℂ i,
    TauCeti.irreducibleCharacter_one ℂ i⟩

/-- For an irreducible complex character `χ`, `Nat.floor (χ 1).re` casts back to `(χ 1).re`. -/
theorem natCast_floor_re_apply_one_of_mem_irreducibleCharacters {χ : G → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) : ((Nat.floor (χ 1).re : ℕ) : ℝ) = (χ 1).re := by
  obtain ⟨d, -, hd⟩ := exists_nat_pos_apply_one_of_mem_irreducibleCharacters hχ
  rw [hd, Complex.natCast_re, Nat.floor_natCast]

/-- For an irreducible complex character `χ`, `1 ≤ (χ 1).re`. -/
theorem one_le_re_apply_one_of_mem_irreducibleCharacters {χ : G → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) : 1 ≤ (χ 1).re := by
  obtain ⟨d, hdpos, hd⟩ := exists_nat_pos_apply_one_of_mem_irreducibleCharacters hχ
  rw [hd, Complex.natCast_re]; exact_mod_cast hdpos

/-- **Regular character evaluation via irreducible characters**:
`∑_{χ ∈ Irr(G)} Re(χ(1)) · (Re(χ(1)) - Re(χ(σ)))` equals `0` at `σ = 1` and `|G|` for `σ ≠ 1`. -/
theorem sum_irreducibleCharactersFinset_re_sub_re [DecidableEq G] (σ : G) :
    ∑ χ ∈ irreducibleCharactersFinset ℂ G, (χ 1).re * ((χ 1).re - (χ σ).re) =
      if σ = 1 then 0 else (Nat.card G : ℝ) := by
  classical
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hreg (g : G) : ∑ χ ∈ irreducibleCharactersFinset ℂ G, (χ 1).re * (χ g).re =
      if g = 1 then (Nat.card G : ℝ) else 0 := by
    have hbij : ∑ χ ∈ irreducibleCharactersFinset ℂ G, χ 1 * χ g =
        ∑ i : Fin (Nat.card (ConjClasses G)),
          TauCeti.characterTable ℂ G i (ConjClasses.mk 1) *
            TauCeti.characterTable ℂ G i (ConjClasses.mk (g⁻¹)⁻¹) :=
      (Finset.sum_nbij (fun i ↦ TauCeti.irreducibleCharacter ℂ i)
        (fun i _ ↦ mem_irreducibleCharactersFinset.mpr (TauCeti.irreducibleCharacter_mem ℂ i))
        (fun _ _ _ _ h ↦ TauCeti.irreducibleCharacter_injective ℂ h)
        (fun χ hχ ↦ by
          obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
            (mem_irreducibleCharactersFinset.mp hχ)
          exact ⟨i, Finset.mem_univ i, rfl⟩)
        (fun i _ ↦ by simp)).symm
    have horth := TauCeti.sum_characterTable_mul_characterTable_inv (k := ℂ) (1 : G) g⁻¹
    have hcard1 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨⟨1, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩,
        fun ⟨x, hx⟩ ↦ Subtype.ext (isConj_one_left.mp
          (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hx)))⟩
    have hconj1 : IsConj (1 : G) g⁻¹ ↔ g = 1 := by rw [isConj_one_right, inv_eq_one]
    rw [hcard1, Nat.cast_one, div_one, hconj1] at horth
    have hre := congrArg Complex.re (hbij.trans horth)
    rw [Complex.re_sum] at hre
    have hterm : ∑ χ ∈ irreducibleCharactersFinset ℂ G, (χ 1 * χ g).re =
        ∑ χ ∈ irreducibleCharactersFinset ℂ G, (χ 1).re * (χ g).re :=
      Finset.sum_congr rfl fun χ hχ ↦ by
        obtain ⟨d, -, hd⟩ := exists_nat_pos_apply_one_of_mem_irreducibleCharacters
          (mem_irreducibleCharactersFinset.mp hχ)
        rw [hd, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rw [hterm] at hre
    split_ifs at hre ⊢ <;> simpa using hre
  have hsplit : ∑ χ ∈ irreducibleCharactersFinset ℂ G, (χ 1).re * ((χ 1).re - (χ σ).re) =
      (∑ χ ∈ irreducibleCharactersFinset ℂ G, (χ 1).re * (χ 1).re) -
        (∑ χ ∈ irreducibleCharactersFinset ℂ G, (χ 1).re * (χ σ).re) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  rw [hsplit, hreg 1, hreg σ, ite_eq_left rfl]; split_ifs <;> ring

end ComplexCharacters

/-! ### Definitions of local Artin conductor exponent and global Artin conductor -/

section Definitions

variable (F L : Type*) [Field F] [Field L] [Algebra F L]

/-- **Local Artin conductor exponent at a prime `w` of `𝓞 L`**, via Serre's lower ramification
group formula `|G_0|⁻¹ ∑_{i ≥ 0} ∑_{σ ∈ G_i} (Re(χ(1)) - Re(χ(σ)))`. -/
def artinConductorRatExpAt (χ : (L ≃ₐ[F] L) → ℂ) (w : HeightOneSpectrum (𝓞 L)) : ℝ :=
  (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ)⁻¹ *
    ∑ᶠ i : ℕ, ∑ᶠ σ : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i, ((χ 1).re - (χ σ.1).re)

/-- Definitional expansion of `artinConductorRatExpAt`. -/
theorem artinConductorRatExpAt_def (χ : (L ≃ₐ[F] L) → ℂ) (w : HeightOneSpectrum (𝓞 L)) :
    artinConductorRatExpAt F L χ w =
      (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ)⁻¹ *
        ∑ᶠ i : ℕ, ∑ᶠ σ : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i, ((χ 1).re - (χ σ.1).re) :=
  (rfl)

/-- **Local Artin conductor exponent at `𝔭 : HeightOneSpectrum (𝓞 F)`**, evaluated at a prime `w`
of `𝓞 L` above `𝔭`. For class functions of a Galois extension, this is independent of `w`. -/
def artinConductorRatExp (χ : (L ≃ₐ[F] L) → ℂ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : ℝ :=
  artinConductorRatExpAt F L χ (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose

/-- Definitional expansion of `artinConductorRatExp`. -/
theorem artinConductorRatExp_def (χ : (L ≃ₐ[F] L) → ℂ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinConductorRatExp F L χ 𝔭 =
      artinConductorRatExpAt F L χ (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose :=
  (rfl)

/-- **Global Artin conductor norm** `q(χ) = ∏_{𝔭} (N 𝔭) ^ f(χ, 𝔭)`. -/
def artinConductor [NumberField F] (χ : (L ≃ₐ[F] L) → ℂ) : ℝ :=
  ∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 F),
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (artinConductorRatExp F L χ 𝔭)

/-- Definitional expansion of `artinConductor`. -/
theorem artinConductor_def [NumberField F] (χ : (L ≃ₐ[F] L) → ℂ) :
    artinConductor F L χ =
      ∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 F),
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (artinConductorRatExp F L χ 𝔭) :=
  (rfl)

@[simp]
theorem artinConductorRatExpAt_zero (w : HeightOneSpectrum (𝓞 L)) :
    artinConductorRatExpAt F L 0 w = 0 := by simp [artinConductorRatExpAt_def]

@[simp]
theorem artinConductorRatExpAt_const (c : ℂ) (w : HeightOneSpectrum (𝓞 L)) :
    artinConductorRatExpAt F L (fun _ ↦ c) w = 0 := by simp [artinConductorRatExpAt_def]

end Definitions

/-! ### Basic properties: independence of prime above, vanishing, additivity, positivity -/

section BasicProperties

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem two_le_absNorm_heightOneSpectrum (𝔭 : HeightOneSpectrum (𝓞 F)) :
    2 ≤ Ideal.absNorm 𝔭.asIdeal := by
  have h0 : Ideal.absNorm 𝔭.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot
  have h1 : Ideal.absNorm 𝔭.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr 𝔭.isPrime.ne_top
  omega

private theorem absNorm_heightOneSpectrum_pos (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (0 : ℝ) < (Ideal.absNorm 𝔭.asIdeal : ℝ) :=
  Nat.cast_pos.mpr (by linarith [two_le_absNorm_heightOneSpectrum 𝔭])

private theorem exists_forall_ramificationGroup_eq_bot (w : HeightOneSpectrum (𝓞 L)) :
    ∃ M : ℕ, ∀ i : ℕ, M ≤ i → w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i = ⊥ := by
  let _ : FaithfulSMul (L ≃ₐ[F] L) (𝓞 L) :=
    ⟨fun h ↦ AlgEquiv.ext fun x ↦ by
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
      have ha := congrArg (algebraMap (𝓞 L) L) (h a)
      have hb := congrArg (algebraMap (𝓞 L) L) (h b)
      simp only [NumberField.algebraMap_smul_eq_apply] at ha hb
      rw [map_div₀, map_div₀, ha, hb]⟩
  exact Ideal.exists_forall_ramificationGroup_eq_bot (G := L ≃ₐ[F] L) w.isPrime.ne_top

omit [NumberField F] [NumberField L] in
private theorem support_ramificationGroup_sum_subset (χ : (L ≃ₐ[F] L) → ℂ)
    (w : HeightOneSpectrum (𝓞 L)) {M : ℕ}
    (hM : ∀ i : ℕ, M ≤ i → w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i = ⊥) :
    (Function.support fun i : ℕ ↦
      ∑ᶠ σ : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i, ((χ 1).re - (χ σ.1).re)) ⊆
      (Finset.range M : Set ℕ) := fun i hi ↦ by
  simp only [Finset.coe_range, Set.mem_Iio]
  refine by_contra fun hge ↦ hi (finsum_eq_zero_of_forall_eq_zero fun σ ↦ ?_)
  have h1 : σ.1 = 1 := Subgroup.mem_bot.mp (hM i (Nat.le_of_not_lt hge) ▸ σ.2)
  rw [h1, sub_self]

omit [NumberField F] [NumberField L] in
private theorem support_card_ramificationGroup_sub_one_subset (w : HeightOneSpectrum (𝓞 L)) {M : ℕ}
    (hM : ∀ i : ℕ, M ≤ i → w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i = ⊥) :
    (Function.support fun i : ℕ ↦ Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) - 1) ⊆
      (Finset.range M : Set ℕ) := fun i hi ↦ by
  simp only [Finset.coe_range, Set.mem_Iio]
  refine by_contra fun hge ↦ ?_
  rw [Function.mem_support, hM i (Nat.le_of_not_lt hge), Nat.card_unique] at hi
  exact hi rfl

private theorem hasFiniteSupport_ramificationGroup_sum (χ : (L ≃ₐ[F] L) → ℂ)
    (w : HeightOneSpectrum (𝓞 L)) :
    Function.HasFiniteSupport (fun i : ℕ ↦
      ∑ᶠ σ : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i, ((χ 1).re - (χ σ.1).re)) := by
  obtain ⟨M, hM⟩ := exists_forall_ramificationGroup_eq_bot (F := F) w
  exact (Finset.range M).finite_toSet.subset (support_ramificationGroup_sum_subset χ w hM)

/-- **Independence of the choice of prime above `𝔭`** for class functions of a Galois extension. -/
theorem artinConductorRatExpAt_eq_of_liesOver [IsGalois F L] {χ : (L ≃ₐ[F] L) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ (L ≃ₐ[F] L))
    {𝔭 : HeightOneSpectrum (𝓞 F)} (w₁ w₂ : HeightOneSpectrum (𝓞 L))
    [Ideal.LiesOver w₁.asIdeal 𝔭.asIdeal] [Ideal.LiesOver w₂.asIdeal 𝔭.asIdeal] :
    artinConductorRatExpAt F L χ w₁ = artinConductorRatExpAt F L χ w₂ := by
  have hw₂ : w₂.asIdeal ∈ 𝔭.asIdeal.primesOver (𝓞 L) := ⟨w₂.isPrime, inferInstance⟩
  rw [← Algebra.IsInvariant.orbit_eq_primesOver (𝓞 F) (𝓞 L) (L ≃ₐ[F] L) 𝔭.asIdeal w₁.asIdeal]
    at hw₂
  obtain ⟨g, hg⟩ := hw₂
  have hmap (i : ℕ) : w₂.asIdeal.ramificationGroup (L ≃ₐ[F] L) i =
      (w₁.asIdeal.ramificationGroup (L ≃ₐ[F] L) i).map (MulAut.conj g) := by
    rw [← hg, Ideal.ramificationGroup_smul]
  let heq (i : ℕ) : w₁.asIdeal.ramificationGroup (L ≃ₐ[F] L) i ≃
      w₂.asIdeal.ramificationGroup (L ≃ₐ[F] L) i :=
    ((Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective).trans
      (MulEquiv.subgroupCongr (hmap i).symm)).toEquiv
  rw [artinConductorRatExpAt_def, artinConductorRatExpAt_def, Nat.card_congr (heq 0)]
  refine congrArg _ (finsum_congr fun i ↦ ?_)
  rw [← finsum_comp_equiv (heq i)]
  refine finsum_congr fun σ ↦ ?_
  have hval : ((heq i σ : w₂.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) : L ≃ₐ[F] L) =
      g * σ.1 * g⁻¹ := by simp [heq, MulAut.conj_apply]
  rw [hval, TauCeti.ClassFunction.mem_iff.mp hχ σ.1 g]

/-- **Evaluation of `artinConductorRatExp` at any prime `w` above `𝔭`** for a class function `χ`. -/
theorem artinConductorRatExp_eq_artinConductorRatExpAt [IsGalois F L] {χ : (L ≃ₐ[F] L) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ (L ≃ₐ[F] L))
    (𝔭 : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver 𝔭.asIdeal] :
    artinConductorRatExp F L χ 𝔭 = artinConductorRatExpAt F L χ w := by
  let w₀ := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose
  have hw₀ : w₀.under (𝓞 F) = 𝔭 := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose_spec
  have _ : w₀.asIdeal.LiesOver 𝔭.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw₀).symm⟩
  exact artinConductorRatExpAt_eq_of_liesOver (𝔭 := 𝔭) hχ w₀ w

/-- **Vanishing at unramified primes (prime in `𝓞 L` form)**. -/
theorem artinConductorRatExpAt_eq_zero_of_isUnramifiedAt [IsGalois F L] (χ : (L ≃ₐ[F] L) → ℂ)
    (w : HeightOneSpectrum (𝓞 L)) [Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal] :
    artinConductorRatExpAt F L χ w = 0 := by
  let v := w.under (𝓞 F)
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hbot0 : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0 = ⊥ := Subgroup.card_eq_one.mp <| by
    rw [HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup v w 0,
      Nat.cast_zero, TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero,
      HeightOneSpectrum.ramificationIndex_adicCompletion v w]
    exact Ideal.ramificationIdx_eq_one_iff.mpr inferInstance
  have hbot (i : ℕ) : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i = ⊥ :=
    le_bot_iff.mp ((Ideal.ramificationGroup_antitone (L ≃ₐ[F] L) w.asIdeal (Nat.zero_le i)).trans
      hbot0.le)
  rw [artinConductorRatExpAt_def, finsum_eq_zero_of_forall_eq_zero fun i ↦
    finsum_eq_zero_of_forall_eq_zero fun σ ↦ by
      have h1 : σ.1 = 1 := Subgroup.mem_bot.mp (hbot i ▸ σ.2)
      rw [h1, sub_self], mul_zero]

/-- **Vanishing outside `ramifiedPrimes F L`**. -/
theorem artinConductorRatExp_eq_zero_of_notMem_ramifiedPrimes [IsGalois F L] (χ : (L ≃ₐ[F] L) → ℂ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes F L) :
    artinConductorRatExp F L χ 𝔭 = 0 := by
  rw [artinConductorRatExp_def]
  let w₀ := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose
  have hw₀ : w₀.under (𝓞 F) = 𝔭 := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose_spec
  have _ : Algebra.IsUnramifiedAt (𝓞 F) w₀.asIdeal :=
    (NumberField.Chebotarev.under_notMem_ramifiedPrimes_iff_isUnramifiedAt w₀).mp (hw₀.symm ▸ h𝔭)
  exact artinConductorRatExpAt_eq_zero_of_isUnramifiedAt χ w₀

/-- **Finite product formula for `artinConductor`** over `NumberField.Chebotarev.ramifiedPrimes`. -/
theorem artinConductor_eq_prod_ramifiedPrimes [IsGalois F L] (χ : (L ≃ₐ[F] L) → ℂ) :
    artinConductor F L χ =
      ∏ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L,
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (artinConductorRatExp F L χ 𝔭) := by
  rw [artinConductor_def]
  refine finprod_eq_prod_of_mulSupport_subset _ fun 𝔭 h𝔭 ↦ by_contra fun hnot ↦ ?_
  rw [Function.mem_mulSupport, artinConductorRatExp_eq_zero_of_notMem_ramifiedPrimes χ hnot,
    Real.rpow_zero] at h𝔭
  exact h𝔭 rfl

omit [NumberField F] [NumberField L] in
@[simp]
theorem artinConductorRatExp_zero (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinConductorRatExp F L 0 𝔭 = 0 := artinConductorRatExpAt_zero _ _ _

omit [NumberField F] [NumberField L] in
@[simp]
theorem artinConductorRatExp_const (c : ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinConductorRatExp F L (fun _ ↦ c) 𝔭 = 0 := artinConductorRatExpAt_const _ _ c _

omit [NumberField F] [NumberField L] in
@[simp]
theorem artinConductorRatExp_one (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinConductorRatExp F L (1 : (L ≃ₐ[F] L) → ℂ) 𝔭 = 0 := artinConductorRatExp_const 1 𝔭

omit [NumberField L] in
@[simp]
theorem artinConductor_const (c : ℂ) : artinConductor F L (fun _ ↦ c) = 1 := by
  simp [artinConductor_def]

omit [NumberField L] in
@[simp]
theorem artinConductor_one : artinConductor F L (1 : (L ≃ₐ[F] L) → ℂ) = 1 :=
  artinConductor_const 1

/-- **Additivity of `artinConductorRatExpAt`**. -/
theorem artinConductorRatExpAt_add (χ₁ χ₂ : (L ≃ₐ[F] L) → ℂ) (w : HeightOneSpectrum (𝓞 L)) :
    artinConductorRatExpAt F L (χ₁ + χ₂) w =
      artinConductorRatExpAt F L χ₁ w + artinConductorRatExpAt F L χ₂ w := by
  rw [artinConductorRatExpAt_def, artinConductorRatExpAt_def, artinConductorRatExpAt_def,
    ← mul_add, ← finsum_add_distrib (hasFiniteSupport_ramificationGroup_sum χ₁ w)
      (hasFiniteSupport_ramificationGroup_sum χ₂ w)]
  refine congrArg _ (finsum_congr fun i ↦ ?_)
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr fun σ ↦ by simp only [Pi.add_apply, Complex.add_re]; ring

/-- **Additivity of `artinConductorRatExp`**. -/
theorem artinConductorRatExp_add (χ₁ χ₂ : (L ≃ₐ[F] L) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinConductorRatExp F L (χ₁ + χ₂) 𝔭 =
      artinConductorRatExp F L χ₁ 𝔭 + artinConductorRatExp F L χ₂ 𝔭 :=
  artinConductorRatExpAt_add χ₁ χ₂ _

/-- **Multiplicativity of `artinConductor`** under character addition:
`q(χ₁ + χ₂) = q(χ₁) · q(χ₂)`. -/
theorem artinConductor_add [IsGalois F L] (χ₁ χ₂ : (L ≃ₐ[F] L) → ℂ) :
    artinConductor F L (χ₁ + χ₂) = artinConductor F L χ₁ * artinConductor F L χ₂ := by
  rw [artinConductor_eq_prod_ramifiedPrimes, artinConductor_eq_prod_ramifiedPrimes,
    artinConductor_eq_prod_ramifiedPrimes, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ by
    rw [artinConductorRatExp_add, Real.rpow_add (absNorm_heightOneSpectrum_pos 𝔭)]

/-- **Real scalar homogeneity of `artinConductorRatExp`**. -/
theorem artinConductorRatExp_smul_real (c : ℝ) (χ : (L ≃ₐ[F] L) → ℂ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinConductorRatExp F L (fun g ↦ (c : ℂ) * χ g) 𝔭 = c * artinConductorRatExp F L χ 𝔭 := by
  let w := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose
  obtain ⟨M, hM⟩ := exists_forall_ramificationGroup_eq_bot (F := F) w
  rw [artinConductorRatExp_def, artinConductorRatExp_def, artinConductorRatExpAt_def,
    artinConductorRatExpAt_def, mul_left_comm]
  refine congrArg ((Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ)⁻¹ * ·) ?_
  rw [finsum_eq_sum_of_support_subset _
      (support_ramificationGroup_sum_subset (fun g ↦ (c : ℂ) * χ g) w hM),
    finsum_eq_sum_of_support_subset _ (support_ramificationGroup_sum_subset χ w hM),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let _ : Fintype (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- The global Artin conductor is strictly positive. -/
theorem artinConductor_pos [IsGalois F L] (χ : (L ≃ₐ[F] L) → ℂ) : 0 < artinConductor F L χ := by
  rw [artinConductor_eq_prod_ramifiedPrimes]
  exact Finset.prod_pos fun 𝔭 _ ↦ Real.rpow_pos_of_pos (absNorm_heightOneSpectrum_pos 𝔭) _

/-- Factorization of `Ideal.absNorm I` over `ramifiedPrimes F L` when all prime factors of `I`
lie in `ramifiedPrimes F L`. -/
private theorem absNorm_eq_prod_ramifiedPrimes {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (hzero : ∀ 𝔭 : HeightOneSpectrum (𝓞 F),
      𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes F L → multiplicity 𝔭.asIdeal I = 0) :
    (Ideal.absNorm I : ℝ) = ∏ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L,
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (multiplicity 𝔭.asIdeal I : ℝ) := by
  have hfin : (Function.mulSupport fun 𝔭 : HeightOneSpectrum (𝓞 F) ↦
      𝔭.asIdeal ^ multiplicity 𝔭.asIdeal I).Finite :=
    (NumberField.Chebotarev.ramifiedPrimes F L).finite_toSet.subset fun 𝔭 h𝔭 ↦
      by_contra fun hnot ↦ by
        rw [Function.mem_mulSupport, hzero 𝔭 hnot, pow_zero] at h𝔭; exact h𝔭 rfl
  have hnat : Ideal.absNorm I = ∏ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L,
      Ideal.absNorm 𝔭.asIdeal ^ multiplicity 𝔭.asIdeal I := by
    conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
    rw [map_finprod Ideal.absNorm hfin, finprod_eq_prod_of_mulSupport_subset _ (fun 𝔭 h𝔭 ↦
      by_contra fun hnot ↦ by
        rw [Function.mem_mulSupport, hzero 𝔭 hnot, pow_zero, map_one] at h𝔭; exact h𝔭 rfl)]
    exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm _ _
  rw [hnat, Nat.cast_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ by rw [Real.rpow_natCast, Nat.cast_pow]

end BasicProperties

/-! ### Nonnegativity for true characters -/

section Nonnegativity

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem sub_re_nonneg_of_character {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (σ : G) :
    0 ≤ (ρ.character 1).re - (ρ.character σ).re := by
  have hnorm : ‖ρ.character σ‖ ≤ Module.finrank ℂ V :=
    Representation.norm_char_le_finrank ρ Nat.card_pos.ne' (pow_card_eq_one' (x := σ))
  have h1 : (ρ.character 1).re = (Module.finrank ℂ V : ℝ) := by
    rw [Representation.char_one, Complex.natCast_re]
  linarith [Complex.re_le_norm (ρ.character σ)]

/-- **Nonnegativity of `artinConductorRatExp`** for any complex representation character. -/
theorem artinConductorRatExp_nonneg_of_character {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[F] L) V)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : 0 ≤ artinConductorRatExp F L ρ.character 𝔭 := by
  rw [artinConductorRatExp_def, artinConductorRatExpAt_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (finsum_nonneg fun _ ↦ finsum_nonneg fun σ ↦ sub_re_nonneg_of_character ρ σ.1)

/-- **Nonnegativity of `artinConductorRatExp`** for any irreducible complex character. -/
theorem artinConductorRatExp_nonneg_of_mem_irreducibleCharacters {χ : (L ≃ₐ[F] L) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ (L ≃ₐ[F] L)) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    0 ≤ artinConductorRatExp F L χ 𝔭 := by
  obtain ⟨_, ρ, -, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  exact artinConductorRatExp_nonneg_of_character ρ 𝔭

/-- If every local exponent of `χ` is nonnegative, then `1 ≤ artinConductor F L χ`. -/
theorem one_le_artinConductor_of_forall_nonneg [IsGalois F L] {χ : (L ≃ₐ[F] L) → ℂ}
    (h : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 0 ≤ artinConductorRatExp F L χ 𝔭) :
    1 ≤ artinConductor F L χ := by
  rw [artinConductor_eq_prod_ramifiedPrimes]
  refine Finset.one_le_prod₀ fun 𝔭 _ ↦ Real.one_le_rpow ?_ (h 𝔭)
  exact_mod_cast (by linarith [two_le_absNorm_heightOneSpectrum 𝔭] : 1 ≤ Ideal.absNorm 𝔭.asIdeal)

/-- **`1 ≤ q(χ)`** for every finite-dimensional complex representation character. -/
theorem one_le_artinConductor_of_character [IsGalois F L] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[F] L) V) :
    1 ≤ artinConductor F L ρ.character :=
  one_le_artinConductor_of_forall_nonneg (artinConductorRatExp_nonneg_of_character ρ)

/-- **`1 ≤ q(χ)`** for every irreducible complex character. -/
theorem one_le_artinConductor_of_mem_irreducibleCharacters [IsGalois F L] {χ : (L ≃ₐ[F] L) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ (L ≃ₐ[F] L)) : 1 ≤ artinConductor F L χ :=
  one_le_artinConductor_of_forall_nonneg
    (artinConductorRatExp_nonneg_of_mem_irreducibleCharacters hχ)

/-- **Nonnegativity for nonnegative linear combinations of irreducible characters**. -/
theorem artinConductorRatExp_nonneg_of_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (χ : ι → (L ≃ₐ[F] L) → ℂ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hχ : ∀ i ∈ s, χ i ∈ TauCeti.irreducibleCharacters ℂ (L ≃ₐ[F] L))
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    0 ≤ artinConductorRatExp F L (∑ i ∈ s, fun g ↦ (c i : ℂ) * χ i g) 𝔭 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, artinConductorRatExp_add, artinConductorRatExp_smul_real]
    exact add_nonneg
      (mul_nonneg (hc a (Finset.mem_cons_self a s))
        (artinConductorRatExp_nonneg_of_mem_irreducibleCharacters
          (hχ a (Finset.mem_cons_self a s)) 𝔭))
      (ih (fun i hi ↦ hc i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hχ i (Finset.mem_cons_of_mem hi)))

/-- **`1 ≤ q(χ)`** for nonnegative linear combinations of irreducible characters. -/
theorem one_le_artinConductor_of_sum_smul [IsGalois F L] {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (χ : ι → (L ≃ₐ[F] L) → ℂ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hχ : ∀ i ∈ s, χ i ∈ TauCeti.irreducibleCharacters ℂ (L ≃ₐ[F] L)) :
    1 ≤ artinConductor F L (∑ i ∈ s, fun g ↦ (c i : ℂ) * χ i g) :=
  one_le_artinConductor_of_forall_nonneg fun 𝔭 ↦
    artinConductorRatExp_nonneg_of_sum_smul s c χ hc hχ 𝔭

end Nonnegativity

/-! ### Inflation invariance in Galois towers -/

section InflationInvariance

open TauCeti.LocalFieldsRamification

private abbrev valInt (K : Type*) [Field K] [ValuativeRel K] := (ValuativeRel.valuation K).integer

private theorem finsum_lowerRamificationGroup_eq_sum_lowerIndex
    {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    [Fintype (L ≃ₐ[K] L)] (g : (L ≃ₐ[K] L) → ℝ) (hg1 : g 1 = 0) :
    (∑ᶠ i : ℕ, ∑ᶠ σ : lowerRamificationGroup K L i, g σ.1) =
      ∑ σ : L ≃ₐ[K] L, ((TauCeti.IsLocalRing.lowerIndex (valInt L) σ).toNat : ℝ) * g σ := by
  classical
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hsupp : (Function.support fun i : ℕ ↦ ∑ᶠ σ : lowerRamificationGroup K L i, g σ.1) ⊆
      (Finset.range N : Set ℕ) := fun i hi ↦ by
    simp only [Finset.coe_range, Set.mem_Iio]
    refine by_contra fun hge ↦ hi (finsum_eq_zero_of_forall_eq_zero fun σ ↦ ?_)
    have h1 : σ.1 = 1 := Subgroup.mem_bot.mp (hN i (Nat.le_of_not_lt hge) ▸ σ.2)
    rw [h1, hg1]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hinner (i : ℕ) : (∑ᶠ σ : lowerRamificationGroup K L i, g σ.1) =
      ∑ σ : L ≃ₐ[K] L, if σ ∈ lowerRamificationGroup K L i then g σ else 0 := by
    let _ : Fintype (lowerRamificationGroup K L i) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (· ∈ lowerRamificationGroup K L i))
      (fun _ ↦ by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)) g).symm
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ1 : σ = 1
  · subst hσ1; simp [hg1]
  · have hne : TauCeti.IsLocalRing.lowerIndex (valInt L) σ ≠ ⊤ :=
      mt TauCeti.IsLocalRing.lowerIndex_eq_top_iff.mp hσ1
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    have hkN : k ≤ N := by_contra fun hgt ↦ hσ1 <| Subgroup.mem_bot.mp <| hN N le_rfl ▸ by
      rw [mem_lowerRamificationGroup_iff_le_lowerIndex, ← hk]
      exact_mod_cast (by omega : N + 1 ≤ k)
    have hfilt : (Finset.range N).filter (fun i : ℕ ↦ σ ∈ lowerRamificationGroup K L (i : ℤ)) =
        Finset.range k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, mem_lowerRamificationGroup_iff_le_lowerIndex,
        ← hk]
      have hiff : ((i : ℤ) + 1).toNat ≤ k ↔ i < k := by omega
      exact ⟨fun ⟨_, hle⟩ ↦ hiff.mp (by exact_mod_cast hle),
        fun hi ↦ ⟨by omega, by exact_mod_cast hiff.mpr hi⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hk,
      ENat.toNat_natCast]

private theorem local_artinConductorRatExp_comp_restrictNormal
    {K E L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K E] [ValuativeExtension K E] [Module.Finite K E] [IsGalois K E]
    [Algebra E L] [ValuativeExtension E L] [Module.Finite E L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [IsGalois K L]
    [IsScalarTower K E L] (f : (E ≃ₐ[K] E) → ℝ) (hf1 : f 1 = 0) :
    (Nat.card (lowerRamificationGroup K L 0) : ℝ)⁻¹ *
        ∑ᶠ i : ℕ, ∑ᶠ σ : lowerRamificationGroup K L i, f (σ.1.restrictNormal E) =
      (Nat.card (lowerRamificationGroup K E 0) : ℝ)⁻¹ *
        ∑ᶠ j : ℕ, ∑ᶠ τ : lowerRamificationGroup K E j, f τ.1 := by
  classical
  have _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  have _ : Fintype (E ≃ₐ[K] E) := Fintype.ofFinite _
  have h1 : f ((1 : L ≃ₐ[K] L).restrictNormal E) = 0 := by
    rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K E L, map_one, hf1]
  rw [finsum_lowerRamificationGroup_eq_sum_lowerIndex (fun σ ↦ f (σ.restrictNormal E)) h1,
    finsum_lowerRamificationGroup_eq_sum_lowerIndex f hf1]
  have hfiber :
      ∑ σ : L ≃ₐ[K] L, ((TauCeti.IsLocalRing.lowerIndex (valInt L) σ).toNat : ℝ) *
          f (σ.restrictNormal E) =
        (TauCeti.ramificationIndex E L : ℝ) *
          ∑ τ : E ≃ₐ[K] E, ((TauCeti.IsLocalRing.lowerIndex (valInt E) τ).toNat : ℝ) * f τ := by
    rw [Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := fun σ : L ≃ₐ[K] L ↦ σ.restrictNormal E)
        (t := (Finset.univ : Finset (E ≃ₐ[K] E))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ1 : τ = 1
    · subst hτ1; rw [hf1, mul_zero, mul_zero]
      exact Finset.sum_eq_zero fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2, hf1, mul_zero]
    · have hserre := ramificationIndex_mul_lowerIndex_eq_sum (K := K) (L := E) (M := L) τ
      have hne_E : TauCeti.IsLocalRing.lowerIndex (valInt E) τ ≠ ⊤ :=
        mt TauCeti.IsLocalRing.lowerIndex_eq_top_iff.mp hτ1
      have hne_L : ∀ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ σ.restrictNormal E = τ),
          TauCeti.IsLocalRing.lowerIndex (valInt L) σ ≠ ⊤ := fun σ hσ htop ↦ by
        have hτ' := (Finset.mem_filter.mp hσ).2
        rw [TauCeti.IsLocalRing.lowerIndex_eq_top_iff.mp htop,
          ← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K E L, map_one] at hτ'
        exact hτ1 hτ'.symm
      have hnat :
          TauCeti.ramificationIndex E L * (TauCeti.IsLocalRing.lowerIndex (valInt E) τ).toNat =
          ∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ σ.restrictNormal E = τ),
            (TauCeti.IsLocalRing.lowerIndex (valInt L) σ).toNat := by
        have hcast : ((TauCeti.ramificationIndex E L *
            (TauCeti.IsLocalRing.lowerIndex (valInt E) τ).toNat : ℕ) : ℕ∞) =
            ((∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ σ.restrictNormal E = τ),
              (TauCeti.IsLocalRing.lowerIndex (valInt L) σ).toNat : ℕ) : ℕ∞) := by
          rw [Nat.cast_mul, ENat.natCast_toNat hne_E, hserre, Nat.cast_sum]
          exact Finset.sum_congr (by ext; simp) fun σ hσ ↦
            (ENat.natCast_toNat (hne_L σ (by simpa using hσ))).symm
        exact_mod_cast hcast
      have hreal : (∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ σ.restrictNormal E = τ),
          ((TauCeti.IsLocalRing.lowerIndex (valInt L) σ).toNat : ℝ)) =
          (TauCeti.ramificationIndex E L : ℝ) *
            ((TauCeti.IsLocalRing.lowerIndex (valInt E) τ).toNat : ℝ) := by exact_mod_cast hnat.symm
      calc
        ∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ σ.restrictNormal E = τ),
            ((TauCeti.IsLocalRing.lowerIndex (valInt L) σ).toNat : ℝ) * f (σ.restrictNormal E)
            = (∑ σ ∈ Finset.univ.filter (fun σ : L ≃ₐ[K] L ↦ σ.restrictNormal E = τ),
                ((TauCeti.IsLocalRing.lowerIndex (valInt L) σ).toNat : ℝ)) * f τ := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
        _ = (TauCeti.ramificationIndex E L : ℝ) *
              (((TauCeti.IsLocalRing.lowerIndex (valInt E) τ).toNat : ℝ) * f τ) := by
              rw [hreal, mul_assoc]
  rw [hfiber, natCard_lowerRamificationGroup_zero, natCard_lowerRamificationGroup_zero,
    TauCeti.ramificationIndex_tower (K := K) (L := E) L]
  have he : (TauCeti.ramificationIndex E L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.ramificationIndex_pos (K := E) (L := L)).ne'
  push_cast; field_simp [he]

private theorem restrictNormal_decompositionHom
    {F E L : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [Normal F E]
    (v : HeightOneSpectrum (𝓞 F)) (u : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 L))
    [Ideal.LiesOver u.asIdeal v.asIdeal] [Ideal.LiesOver w.asIdeal u.asIdeal]
    [Ideal.LiesOver w.asIdeal v.asIdeal]
    [IsScalarTower (v.adicCompletion F) (u.adicCompletion E) (w.adicCompletion L)]
    [Normal (v.adicCompletion F) (u.adicCompletion E)]
    (τ : MulAction.stabilizer (L ≃ₐ[F] L) w.asIdeal)
    (hτu : τ.1.restrictNormal E ∈ MulAction.stabilizer (E ≃ₐ[F] E) u.asIdeal) :
    (HeightOneSpectrum.decompositionHom v w τ).restrictNormal (u.adicCompletion E) =
      HeightOneSpectrum.decompositionHom v u ⟨τ.1.restrictNormal E, hτu⟩ := by
  have hcont1 : Continuous (fun y : u.adicCompletion E ↦ HeightOneSpectrum.decompositionHom v w τ
      (algebraMap (u.adicCompletion E) (w.adicCompletion L) y)) := by
    rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom]
    exact (HeightOneSpectrum.continuous_decompositionHom (v := v) τ).comp
      (HeightOneSpectrum.continuous_completionAlgHom u w)
  have hcont2 : Continuous (fun y : u.adicCompletion E ↦
      algebraMap (u.adicCompletion E) (w.adicCompletion L)
        (HeightOneSpectrum.decompositionHom v u ⟨τ.1.restrictNormal E, hτu⟩ y)) := by
    rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom]
    exact (HeightOneSpectrum.continuous_completionAlgHom u w).comp
      (HeightOneSpectrum.continuous_decompositionHom (v := v) ⟨τ.1.restrictNormal E, hτu⟩)
  have hsq (a : E) : algebraMap (u.adicCompletion E) (w.adicCompletion L)
      (algebraMap E (u.adicCompletion E) a) =
      algebraMap L (w.adicCompletion L) (algebraMap E L a) := by
    rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom]
    exact (HeightOneSpectrum.completionAlgHom u w).commutes a
  have hagree : ∀ x : E,
      HeightOneSpectrum.decompositionHom v w τ
        (algebraMap (u.adicCompletion E) (w.adicCompletion L)
          (algebraMap E (u.adicCompletion E) x)) =
      algebraMap (u.adicCompletion E) (w.adicCompletion L)
        (HeightOneSpectrum.decompositionHom v u ⟨τ.1.restrictNormal E, hτu⟩
          (algebraMap E (u.adicCompletion E) x)) := fun x ↦ by
    rw [hsq x, HeightOneSpectrum.decompositionHom_algebraMap,
      HeightOneSpectrum.decompositionHom_algebraMap, hsq,
      ← AlgEquiv.restrictNormal_commutes τ.1 E x]
  have hall := congrFun ((HeightOneSpectrum.denseRange_algebraMap (K := E) u).equalizer hcont1
    hcont2 (funext hagree))
  refine AlgEquiv.ext fun y ↦ (algebraMap (u.adicCompletion E) (w.adicCompletion L)).injective ?_
  rw [AlgEquiv.restrictNormal_commutes]; exact hall y

private theorem artinConductorRatExpAt_eq_local
    {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (χ : (L ≃ₐ[F] L) → ℂ) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    artinConductorRatExpAt F L χ w =
      (Nat.card (lowerRamificationGroup (v.adicCompletion F) (w.adicCompletion L) 0) : ℝ)⁻¹ *
        ∑ᶠ i : ℕ, ∑ᶠ σ : lowerRamificationGroup (v.adicCompletion F) (w.adicCompletion L) i,
          ((χ 1).re - (χ ((HeightOneSpectrum.decompositionEquiv v w).symm σ.1).1).re) := by
  have _ : IsGalois (v.adicCompletion F) (w.adicCompletion L) :=
    HeightOneSpectrum.isGalois_adicCompletion v w
  rw [artinConductorRatExpAt_def,
    HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup v w 0, Nat.cast_zero]
  refine congrArg _ (finsum_congr fun i ↦ ?_)
  let eq_i : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i ≃
      lowerRamificationGroup (v.adicCompletion F) (w.adicCompletion L) i :=
    ((Subgroup.subgroupOfEquivOfLe (w.asIdeal.ramificationGroup_le_stabilizer i)).symm.trans
      ((MulEquiv.subgroupCongr (Ideal.ramificationGroup_subgroupOf w.asIdeal i _)).trans
        ((Subgroup.equivMapOfInjective _ _ (HeightOneSpectrum.decompositionHom_injective v w)).trans
          (MulEquiv.subgroupCongr
            (HeightOneSpectrum.map_ramificationGroup_decompositionHom v w i))))).toEquiv
  rw [← finsum_comp_equiv eq_i]
  refine finsum_congr fun σ ↦ ?_
  have hstab : σ.1 ∈ MulAction.stabilizer (L ≃ₐ[F] L) w.asIdeal :=
    w.asIdeal.ramificationGroup_le_stabilizer i σ.2
  have hval : (eq_i σ).1 = HeightOneSpectrum.decompositionEquiv v w ⟨σ.1, hstab⟩ := by
    simp [eq_i, HeightOneSpectrum.coe_decompositionEquiv]; rfl
  rw [hval, MulEquiv.symm_apply_apply]

/-- **Inflation invariance of the local Artin conductor exponent** in a Galois tower `F ⊆ E ⊆ L`. -/
theorem artinConductorRatExp_comp_restrictNormalHom
    {F E L : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [IsGalois F E] [IsGalois F L]
    {χ : (E ≃ₐ[F] E) → ℂ} (hχ : χ ∈ TauCeti.ClassFunction ℂ (E ≃ₐ[F] E))
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinConductorRatExp F L (χ ∘ AlgEquiv.restrictNormalHom E) 𝔭 =
      artinConductorRatExp F E χ 𝔭 := by
  have hχ_inf : (χ ∘ AlgEquiv.restrictNormalHom (F := F) (K₁ := L) E) ∈
      TauCeti.ClassFunction ℂ (L ≃ₐ[F] L) := TauCeti.ClassFunction.mem_iff.mpr fun _ _ ↦ by
    simp only [Function.comp_apply, map_mul, map_inv]
    exact TauCeti.ClassFunction.mem_iff.mp hχ _ _
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭
  let u : HeightOneSpectrum (𝓞 E) := w.under (𝓞 E)
  have _ : w.asIdeal.LiesOver 𝔭.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
  have _ : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have _ : u.asIdeal.LiesOver 𝔭.asIdeal := ⟨by
    rw [show u.asIdeal = w.asIdeal.under (𝓞 E) from rfl, Ideal.under_under,
      ← HeightOneSpectrum.under_asIdeal, hw]⟩
  rw [artinConductorRatExp_eq_artinConductorRatExpAt hχ_inf 𝔭 w,
    artinConductorRatExp_eq_artinConductorRatExpAt hχ 𝔭 u,
    artinConductorRatExpAt_eq_local _ 𝔭 w, artinConductorRatExpAt_eq_local _ 𝔭 u]
  have _ : IsScalarTower (𝔭.adicCompletion F) (u.adicCompletion E) (w.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom,
        HeightOneSpectrum.algebraMap_eq_completionAlgHom,
        HeightOneSpectrum.algebraMap_eq_completionAlgHom,
        ← HeightOneSpectrum.completionAlgHom_comp 𝔭 u w]; rfl
  have _ : IsGalois (𝔭.adicCompletion F) (u.adicCompletion E) :=
    HeightOneSpectrum.isGalois_adicCompletion 𝔭 u
  have _ : IsGalois (𝔭.adicCompletion F) (w.adicCompletion L) :=
    HeightOneSpectrum.isGalois_adicCompletion 𝔭 w
  let eL := HeightOneSpectrum.decompositionEquiv 𝔭 w
  let eE := HeightOneSpectrum.decompositionEquiv 𝔭 u
  let f : (u.adicCompletion E ≃ₐ[𝔭.adicCompletion F] u.adicCompletion E) → ℝ :=
    fun τ ↦ (χ 1).re - (χ (eE.symm τ).1).re
  rw [← local_artinConductorRatExp_comp_restrictNormal (K := 𝔭.adicCompletion F)
    (E := u.adicCompletion E) (L := w.adicCompletion L) f (by simp [f])]
  refine congrArg _ (finsum_congr fun i ↦ finsum_congr fun σ ↦ ?_)
  set τ := eL.symm σ.1
  have hstab_u : τ.1.restrictNormal E ∈ MulAction.stabilizer (E ≃ₐ[F] E) u.asIdeal := by
    rw [MulAction.mem_stabilizer_iff]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    change algebraMap (𝓞 E) (𝓞 L) ((τ.1.restrictNormal E)⁻¹ • x) ∈ w.asIdeal ↔
      algebraMap (𝓞 E) (𝓞 L) x ∈ w.asIdeal
    have hinv : (τ.1.restrictNormal E)⁻¹ = τ.1⁻¹.restrictNormal E := by
      rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal F E L,
        ← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal F E L, map_inv]
    have hcomm : algebraMap (𝓞 E) (𝓞 L) ((τ.1.restrictNormal E)⁻¹ • x) =
        τ.1⁻¹ • algebraMap (𝓞 E) (𝓞 L) x := by
      apply NumberField.RingOfIntegers.ext
      rw [hinv]; simp only [NumberField.algebraMap_smul_eq_apply]
      exact AlgEquiv.restrictNormal_commutes τ.1⁻¹ E (x : E)
    have hτw : τ.1 • w.asIdeal = w.asIdeal := MulAction.mem_stabilizer_iff.mp τ.2
    rw [hcomm, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hτw]
  have hres := restrictNormal_decompositionHom 𝔭 u w τ hstab_u
  have hσ_eq : σ.1 = HeightOneSpectrum.decompositionHom 𝔭 w τ := by
    rw [← HeightOneSpectrum.coe_decompositionEquiv, eL.apply_symm_apply]
  have heE_eq :
      eE.symm (σ.1.restrictNormal (u.adicCompletion E)) = ⟨τ.1.restrictNormal E, hstab_u⟩ := by
    rw [hσ_eq, hres, ← HeightOneSpectrum.coe_decompositionEquiv, eE.symm_apply_apply]
  simp only [Function.comp_apply, map_one, f, heE_eq]; rfl

/-- **Inflation invariance of the global Artin conductor** in a Galois tower `F ⊆ E ⊆ L`. -/
theorem artinConductor_comp_restrictNormalHom
    {F E L : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [IsGalois F E] [IsGalois F L]
    {χ : (E ≃ₐ[F] E) → ℂ} (hχ : χ ∈ TauCeti.ClassFunction ℂ (E ≃ₐ[F] E)) :
    artinConductor F L (χ ∘ AlgEquiv.restrictNormalHom E) = artinConductor F E χ := by
  rw [artinConductor_def, artinConductor_def]
  exact finprod_congr fun 𝔭 ↦ by rw [artinConductorRatExp_comp_restrictNormalHom hχ 𝔭]

/-- **Inflation invariance of `artinConductorRatExp`** for the fixed field of `N ⊴ Gal(L / F)`. -/
theorem artinConductorRatExp_comp_restrictNormalHom_fixedField
    {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (N : Subgroup (L ≃ₐ[F] L)) [N.Normal]
    {χ : (IntermediateField.fixedField N ≃ₐ[F] IntermediateField.fixedField N) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ
      (IntermediateField.fixedField N ≃ₐ[F] IntermediateField.fixedField N))
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinConductorRatExp F L (χ ∘ AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) 𝔭 =
      artinConductorRatExp F (IntermediateField.fixedField N) χ 𝔭 :=
  artinConductorRatExp_comp_restrictNormalHom hχ 𝔭

/-- **Inflation invariance of `artinConductor`** for the fixed field of `N ⊴ Gal(L / F)`. -/
theorem artinConductor_comp_restrictNormalHom_fixedField
    {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (N : Subgroup (L ≃ₐ[F] L)) [N.Normal]
    {χ : (IntermediateField.fixedField N ≃ₐ[F] IntermediateField.fixedField N) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ
      (IntermediateField.fixedField N ≃ₐ[F] IntermediateField.fixedField N)) :
    artinConductor F L (χ ∘ AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) =
      artinConductor F (IntermediateField.fixedField N) χ :=
  artinConductor_comp_restrictNormalHom hχ

end InflationInvariance

/-! ### Conductor–discriminant formula and irreducible upper bound -/

section ConductorDiscriminant

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]

private theorem card_ramificationGroup_zero_mul_multiplicity_relDiscr
    (𝔭 : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver 𝔭.asIdeal] :
    Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) *
        multiplicity 𝔭.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) =
      Nat.card (L ≃ₐ[F] L) *
        ∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) - 1) := by
  have _ : IsGalois (𝔭.adicCompletion F) (w.adicCompletion L) :=
    HeightOneSpectrum.isGalois_adicCompletion 𝔭 w
  have hcardD : Nat.card (MulAction.stabilizer (L ≃ₐ[F] L) w.asIdeal) =
      Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) * w.asIdeal.inertiaDeg (𝓞 F) := by
    rw [Nat.card_congr (HeightOneSpectrum.decompositionEquiv 𝔭 w).toEquiv,
      IsGalois.card_aut_eq_finrank, ← TauCeti.ramificationIndex_mul_inertiaDegree,
      ← TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero, ← Nat.cast_zero,
      ← HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup 𝔭 w 0,
      TauCeti.inertiaDegree_def, HeightOneSpectrum.finrank_residueField_adicCompletion]
  have hcardG : Nat.card (L ≃ₐ[F] L) =
      (MulAction.stabilizer (L ≃ₐ[F] L) w.asIdeal).index *
        (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) * w.asIdeal.inertiaDeg (𝓞 F)) := by
    rw [← hcardD, Subgroup.index_mul_card]
  rw [HeightOneSpectrum.multiplicity_relDiscr_eq_index_mul_discriminantExponent 𝔭 w,
    HeightOneSpectrum.discriminantExponent_adicCompletion 𝔭 w,
    w.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one (K := F), hcardG]
  ring

/-- **Prime-by-prime relative conductor–discriminant formula**:
`∑_{χ ∈ Irr(Gal(L/F))} Re(χ(1)) · f(χ, 𝔭) = v_𝔭(𝔡_{L/F})`. -/
theorem sum_irreducibleCharactersFinset_mul_artinConductorRatExp_eq_multiplicity_relDiscr
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    ∑ χ ∈ irreducibleCharactersFinset ℂ (L ≃ₐ[F] L),
        (χ 1).re * artinConductorRatExp F L χ 𝔭 =
      (multiplicity 𝔭.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) : ℝ) := by
  classical
  let w := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose
  have hw : w.under (𝓞 F) = 𝔭 := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose_spec
  have _ : w.asIdeal.LiesOver 𝔭.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
  obtain ⟨M, hM⟩ := exists_forall_ramificationGroup_eq_bot (F := F) w
  have hstep1 :
      ∑ χ ∈ irreducibleCharactersFinset ℂ (L ≃ₐ[F] L),
          (χ 1).re * artinConductorRatExp F L χ 𝔭 =
        (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ)⁻¹ *
          ∑ i ∈ Finset.range M,
            ((Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) - 1 : ℕ) : ℝ) *
              (Nat.card (L ≃ₐ[F] L) : ℝ) := by
    have hexpand :
        ∑ χ ∈ irreducibleCharactersFinset ℂ (L ≃ₐ[F] L),
            (χ 1).re * artinConductorRatExp F L χ 𝔭 =
          (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ)⁻¹ *
            ∑ χ ∈ irreducibleCharactersFinset ℂ (L ≃ₐ[F] L),
              ∑ i ∈ Finset.range M,
                ∑ᶠ σ : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i,
                  (χ 1).re * ((χ 1).re - (χ σ.1).re) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [artinConductorRatExp_def, artinConductorRatExpAt_def,
        finsum_eq_sum_of_support_subset _ (support_ramificationGroup_sum_subset χ w hM),
        mul_left_comm, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ mul_finsum (f := _) _)
    rw [hexpand, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    let _ : Fintype (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) := Fintype.ofFinite _
    simp_rw [finsum_eq_sum_of_fintype]
    rw [Finset.sum_comm]
    simp_rw [sum_irreducibleCharactersFinset_re_sub_re]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.univ.filter
        (fun σ : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i ↦ ¬ σ.1 = 1)) = Finset.univ.erase 1 := by
      ext σ; rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (congrArg Subtype.val h), h1⟩,
        fun ⟨h2, h1⟩ ↦ ⟨h1, fun h ↦ h2 (Subtype.ext h)⟩⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.card_eq_fintype_card]
  rw [hstep1, ← Finset.sum_mul, ← Nat.cast_sum,
    ← finsum_eq_sum_of_support_subset _ (support_card_ramificationGroup_sub_one_subset w hM),
    mul_comm _ (Nat.card (L ≃ₐ[F] L) : ℝ), ← Nat.cast_mul,
    ← card_ramificationGroup_zero_mul_multiplicity_relDiscr 𝔭 w, Nat.cast_mul]
  have h0 : (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp [h0]

private theorem multiplicity_relDiscr_eq_zero_of_notMem_ramifiedPrimes
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hnot : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes F L) :
    multiplicity 𝔭.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) = 0 := by
  have hsum := sum_irreducibleCharactersFinset_mul_artinConductorRatExp_eq_multiplicity_relDiscr
    (F := F) (L := L) 𝔭
  have h0 : ∑ χ ∈ irreducibleCharactersFinset ℂ (L ≃ₐ[F] L),
      (χ 1).re * artinConductorRatExp F L χ 𝔭 = 0 :=
    Finset.sum_eq_zero fun χ _ ↦ by
      rw [artinConductorRatExp_eq_zero_of_notMem_ramifiedPrimes χ hnot, mul_zero]
  rw [h0] at hsum; exact_mod_cast hsum.symm

/-- **Global relative conductor–discriminant formula**:
`∏_{χ ∈ Irr(Gal(L/F))} q(χ)^{⌊Re(χ(1))⌋} = N(𝔡_{L/F})`. -/
theorem prod_artinConductor_pow_floor_eq_absNorm_relDiscr :
    ∏ χ ∈ irreducibleCharactersFinset ℂ (L ≃ₐ[F] L),
        (artinConductor F L χ) ^ (Nat.floor (χ 1).re) =
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 L)) : ℝ) := by
  rw [absNorm_eq_prod_ramifiedPrimes (F := F) (L := L)
    (TauCeti.relDiscr_ne_bot (A := 𝓞 F) (B := 𝓞 L))
    (fun _ h ↦ multiplicity_relDiscr_eq_zero_of_notMem_ramifiedPrimes h)]
  calc
    ∏ χ ∈ irreducibleCharactersFinset ℂ (L ≃ₐ[F] L),
        (artinConductor F L χ) ^ (Nat.floor (χ 1).re)
        = ∏ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L,
            ∏ χ ∈ irreducibleCharactersFinset ℂ (L ≃ₐ[F] L),
              (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((χ 1).re * artinConductorRatExp F L χ 𝔭) := by
          simp_rw [artinConductor_eq_prod_ramifiedPrimes, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun 𝔭 _ ↦ Finset.prod_congr rfl fun χ hχ ↦ ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (absNorm_heightOneSpectrum_pos 𝔭).le,
            natCast_floor_re_apply_one_of_mem_irreducibleCharacters
              (mem_irreducibleCharactersFinset.mp hχ), mul_comm]
    _ = ∏ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L,
          (Ideal.absNorm 𝔭.asIdeal : ℝ) ^
            (multiplicity 𝔭.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) : ℝ) :=
          Finset.prod_congr rfl fun 𝔭 _ ↦ by
            rw [← Real.rpow_sum_of_pos (absNorm_heightOneSpectrum_pos 𝔭),
              sum_irreducibleCharactersFinset_mul_artinConductorRatExp_eq_multiplicity_relDiscr]

private theorem absNorm_relDiscr_rat_eq_natAbs_discr (K : Type*) [Field K] [NumberField K] :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) = (NumberField.discr K).natAbs := by
  rw [TauCeti.relDiscr_def, Ideal.absNorm_relNorm, TauCeti.differentIdeal_ringOfIntegers_rat_eq_int,
    NumberField.absNorm_differentIdeal K (𝓞 K)]

private theorem multiplicity_relDiscr_rat_eq_multiplicity_natAbs_discr
    (K : Type*) [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    multiplicity 𝔭.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) =
      multiplicity (Ideal.absNorm 𝔭.asIdeal) (NumberField.discr K).natAbs := by
  have hI : TauCeti.relDiscr (𝓞 ℚ) (𝓞 K) = Ideal.span {((NumberField.discr K).natAbs : 𝓞 ℚ)} := by
    rw [← absNorm_relDiscr_rat_eq_natAbs_discr K, Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
  have hP : 𝔭.asIdeal = Ideal.span {((Ideal.absNorm 𝔭.asIdeal : ℕ) : 𝓞 ℚ)} :=
    (Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔭.asIdeal).symm
  have hdvd (k : ℕ) : (𝔭.asIdeal ^ k ∣ TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) ↔
      Ideal.absNorm 𝔭.asIdeal ^ k ∣ (NumberField.discr K).natAbs := by
    conv_lhs => rw [hI, hP]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      ← map_dvd_iff Rat.ringOfIntegersEquiv, map_pow, map_natCast, map_natCast,
      ← Nat.cast_pow, Int.natCast_dvd_natCast]
  have hfin_I : FiniteMultiplicity 𝔭.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) :=
    FiniteMultiplicity.of_prime_left 𝔭.prime (TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ))
  have hfin_N : FiniteMultiplicity (Ideal.absNorm 𝔭.asIdeal) (NumberField.discr K).natAbs :=
    FiniteMultiplicity.of_prime_left
      (by simpa [Rat.HeightOneSpectrum.absNorm_asIdeal] using
        (Rat.HeightOneSpectrum.prime_natGenerator 𝔭).prime)
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)).ne'
  exact le_antisymm
    (hfin_N.le_multiplicity_of_pow_dvd ((hdvd _).mp (pow_multiplicity_dvd _ _)))
    (hfin_I.le_multiplicity_of_pow_dvd ((hdvd _).mpr (pow_multiplicity_dvd _ _)))

/-- **Prime-by-prime conductor–discriminant formula over `ℚ`**:
`∑_{χ ∈ Irr(Gal(K/ℚ))} Re(χ(1)) · f(χ, 𝔭) = v_p(|d_K|)` where `p = Ideal.absNorm 𝔭.asIdeal`. -/
theorem sum_irreducibleCharactersFinset_mul_artinConductorRatExp_eq_multiplicity_discr
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    ∑ χ ∈ irreducibleCharactersFinset ℂ (K ≃ₐ[ℚ] K),
        (χ 1).re * artinConductorRatExp ℚ K χ 𝔭 =
      (multiplicity (Ideal.absNorm 𝔭.asIdeal) (NumberField.discr K).natAbs : ℝ) := by
  rw [sum_irreducibleCharactersFinset_mul_artinConductorRatExp_eq_multiplicity_relDiscr,
    multiplicity_relDiscr_rat_eq_multiplicity_natAbs_discr]

/-- **Global conductor–discriminant formula over `ℚ`**:
`∏_{χ ∈ Irr(Gal(K/ℚ))} q(χ)^{⌊Re(χ(1))⌋} = |d_K|`. -/
theorem prod_artinConductor_pow_floor_eq_natAbs_discr
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] :
    ∏ χ ∈ irreducibleCharactersFinset ℂ (K ≃ₐ[ℚ] K),
        (artinConductor ℚ K χ) ^ (Nat.floor (χ 1).re) =
      ((NumberField.discr K).natAbs : ℝ) := by
  rw [prod_artinConductor_pow_floor_eq_absNorm_relDiscr, absNorm_relDiscr_rat_eq_natAbs_discr]

/-- **Irreducible Artin conductor upper bound**: `q(χ)^{Re(χ(1))} ≤ |d_K|`. -/
theorem artinConductor_rpow_re_one_le_natAbs_discr
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {χ : (K ≃ₐ[ℚ] K) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ (K ≃ₐ[ℚ] K)) :
    (artinConductor ℚ K χ) ^ (χ 1).re ≤ ((NumberField.discr K).natAbs : ℝ) := by
  classical
  rw [← natCast_floor_re_apply_one_of_mem_irreducibleCharacters hχ, Real.rpow_natCast,
    ← prod_artinConductor_pow_floor_eq_natAbs_discr,
    ← Finset.mul_prod_erase _ _ (mem_irreducibleCharactersFinset.mpr hχ)]
  refine le_mul_of_one_le_right (pow_nonneg (artinConductor_pos χ).le _)
    (Finset.one_le_prod₀ fun ψ hψ ↦ one_le_pow₀
      (one_le_artinConductor_of_mem_irreducibleCharacters
        (mem_irreducibleCharactersFinset.mp (Finset.mem_of_mem_erase hψ))))

/-- **Logarithmic upper bound for irreducible Artin conductors**: `log q(χ) ≤ log |d_K|`. -/
theorem log_artinConductor_le_log_natAbs_discr
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {χ : (K ≃ₐ[ℚ] K) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ (K ≃ₐ[ℚ] K)) :
    Real.log (artinConductor ℚ K χ) ≤ Real.log ((NumberField.discr K).natAbs : ℝ) := by
  have hle : artinConductor ℚ K χ ≤ ((NumberField.discr K).natAbs : ℝ) := calc
    artinConductor ℚ K χ = (artinConductor ℚ K χ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (artinConductor ℚ K χ) ^ (χ 1).re := Real.rpow_le_rpow_of_exponent_le
        (one_le_artinConductor_of_mem_irreducibleCharacters hχ)
        (one_le_re_apply_one_of_mem_irreducibleCharacters hχ)
    _ ≤ ((NumberField.discr K).natAbs : ℝ) := artinConductor_rpow_re_one_le_natAbs_discr hχ
  exact Real.log_le_log (artinConductor_pos χ) hle

end ConductorDiscriminant

/-! ### Cho–Lemke Oliver–Zaman faithful conductor lower bound -/

section FaithfulLowerBound

private theorem card_sub_one_le_finsum_sub_re_of_injective
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : Function.Injective ρ) (H : Subgroup G) :
    ((Nat.card H - 1 : ℕ) : ℝ) ≤ ∑ᶠ σ : H, ((ρ.character 1).re - (ρ.character σ.1).re) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [finsum_eq_sum_of_fintype]
  by_cases hH : H = ⊥
  · rw [Subgroup.card_eq_one.mpr hH, Nat.sub_self, Nat.cast_zero]
    exact Finset.sum_nonneg fun σ _ ↦ sub_re_nonneg_of_character ρ σ.1
  · let _ : Invertible (Nat.card H : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let ρH : Representation ℂ H V := ρ.comp H.subtype
    let trivH : Representation ℂ H ℂ := Representation.trivial ℂ H ℂ
    have hpair := TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank ρH trivH
    rw [TauCeti.ClassFunction.characterPairing_ofCharacter] at hpair
    have htriv (σ : H) : trivH.character σ⁻¹ = 1 := by
      rw [Representation.char_trivial, Module.finrank_self, Nat.cast_one]
    simp_rw [htriv, mul_one] at hpair
    set m : ℕ := Module.finrank ℂ (Representation.IntertwiningMap trivH ρH)
    have hsumC : ∑ σ : H, ρ.character σ.1 = (Nat.card H : ℂ) * (m : ℂ) := by
      have h' : (Nat.card H : ℂ)⁻¹ * ∑ σ : H, ρ.character σ.1 = (m : ℂ) := by
        simpa [ρH, Representation.character] using hpair
      rwa [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h'
    have hsumR : ∑ σ : H, (ρ.character σ.1).re = (Nat.card H : ℝ) * (m : ℝ) := by
      have hre := congrArg Complex.re hsumC
      rwa [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero] at hre
    set d : ℕ := Module.finrank ℂ V
    have hchar1 : (ρ.character 1).re = (d : ℝ) := by
      rw [Representation.char_one, Complex.natCast_re]
    have hdiff : ∑ σ : H, ((ρ.character 1).re - (ρ.character σ.1).re) =
        (Nat.card H : ℝ) * ((d : ℝ) - (m : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        nsmul_eq_mul, hchar1, hsumR, ← mul_sub]
    have hm_lt : m < d := by
      have hm_le : m ≤ d := by
        have hnn : (0 : ℝ) ≤ (Nat.card H : ℝ) * ((d : ℝ) - (m : ℝ)) :=
          hdiff ▸ Finset.sum_nonneg fun σ _ ↦ sub_re_nonneg_of_character ρ σ.1
        have hdm : (0 : ℝ) ≤ (d : ℝ) - (m : ℝ) :=
          nonneg_of_mul_nonneg_right hnn (Nat.cast_pos.mpr Nat.card_pos)
        exact_mod_cast sub_nonneg.mp hdm
      refine lt_of_le_of_ne hm_le fun hmd ↦ hH ((Subgroup.eq_bot_iff_forall H).mpr fun g hg ↦ ?_)
      have hsum0 : ∑ σ : H, ((ρ.character 1).re - (ρ.character σ.1).re) = 0 := by
        rw [hdiff, hmd, sub_self, mul_zero]
      have hre_eq : (ρ.character g).re = (d : ℝ) := by
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun σ _ ↦ sub_re_nonneg_of_character ρ σ.1)).mp hsum0 ⟨g, hg⟩ (Finset.mem_univ _)
        linarith [hchar1]
      have hnorm : ‖ρ.character g‖ ≤ (d : ℝ) :=
        Representation.norm_char_le_finrank ρ Nat.card_pos.ne' (pow_card_eq_one' (x := g))
      have him0 : (ρ.character g).im = 0 := by
        have hsq : (ρ.character g).re * (ρ.character g).re +
            (ρ.character g).im * (ρ.character g).im ≤ (d : ℝ) ^ 2 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        rw [hre_eq] at hsq; nlinarith [sq_nonneg (ρ.character g).im]
      have hker : g ∈ ρ.ker :=
        (Representation.mem_ker_iff_char_eq ρ (isOfFinOrder_of_finite g)).mpr <|
          Complex.ext (by rw [hre_eq, hchar1]) (by rw [him0, Representation.char_one,
            Complex.natCast_im])
      exact hρ (by rw [MonoidHom.mem_ker.mp hker, map_one])
    have h1_le : (1 : ℝ) ≤ (d : ℝ) - (m : ℝ) := by
      have : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (hm_lt : m + 1 ≤ d)
      linarith
    rw [hdiff]
    calc
      ((Nat.card H - 1 : ℕ) : ℝ) ≤ (Nat.card H : ℝ) * 1 := by
        rw [mul_one]; exact_mod_cast Nat.sub_le (Nat.card H) 1
      _ ≤ (Nat.card H : ℝ) * ((d : ℝ) - (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg _)

/-- **Prime-by-prime Cho–Lemke Oliver–Zaman bound** for a faithful complex representation `ρ`:
`v_𝔭(𝔡_{L/F}) ≤ |Gal(L / F)| · f(χ_ρ, 𝔭)`. -/
theorem multiplicity_relDiscr_le_card_mul_artinConductorRatExp_of_injective
    {F L V : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[F] L) V) (hρ : Function.Injective ρ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (multiplicity 𝔭.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) : ℝ) ≤
      (Nat.card (L ≃ₐ[F] L) : ℝ) * artinConductorRatExp F L ρ.character 𝔭 := by
  let w := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose
  have hw : w.under (𝓞 F) = 𝔭 := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose_spec
  have _ : w.asIdeal.LiesOver 𝔭.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
  obtain ⟨M, hM⟩ := exists_forall_ramificationGroup_eq_bot (F := F) w
  have h0_pos : (0 : ℝ) < (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hmul : (multiplicity 𝔭.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) : ℝ) =
      (Nat.card (L ≃ₐ[F] L) : ℝ) *
        ((Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ)⁻¹ *
          ((∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) - 1) : ℕ) : ℝ)) := by
    have hnat : ((Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ) *
        (multiplicity 𝔭.asIdeal (TauCeti.relDiscr (𝓞 F) (𝓞 L)) : ℝ)) =
        (Nat.card (L ≃ₐ[F] L) : ℝ) *
          ((∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) - 1) : ℕ) : ℝ) := by
      exact_mod_cast card_ramificationGroup_zero_mul_multiplicity_relDiscr 𝔭 w
    rw [← mul_left_comm, ← hnat, inv_mul_cancel_left₀ h0_pos.ne']
  rw [hmul, artinConductorRatExp_def, artinConductorRatExpAt_def,
    finsum_eq_sum_of_support_subset _ (support_card_ramificationGroup_sub_one_subset w hM),
    finsum_eq_sum_of_support_subset _ (support_ramificationGroup_sum_subset ρ.character w hM),
    Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ card_sub_one_le_finsum_sub_re_of_injective ρ hρ _)
      (inv_nonneg.mpr h0_pos.le))
    (Nat.cast_nonneg _)

/-- **Cho–Lemke Oliver–Zaman faithful bound (global)**: `|d_K| ≤ q(χ_ρ)^{|Gal(K / ℚ)|}`. -/
theorem natAbs_discr_le_artinConductor_pow_card_of_injective
    {K V : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V) (hρ : Function.Injective ρ) :
    ((NumberField.discr K).natAbs : ℝ) ≤
      (artinConductor ℚ K ρ.character) ^ (Nat.card (K ≃ₐ[ℚ] K)) := by
  rw [← absNorm_relDiscr_rat_eq_natAbs_discr K,
    absNorm_eq_prod_ramifiedPrimes (F := ℚ) (L := K)
      (TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ) (B := 𝓞 K))
      (fun _ h ↦ multiplicity_relDiscr_eq_zero_of_notMem_ramifiedPrimes h),
    artinConductor_eq_prod_ramifiedPrimes, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun 𝔭 _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun 𝔭 _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (absNorm_heightOneSpectrum_pos 𝔭).le, mul_comm]
  refine Real.rpow_le_rpow_of_exponent_le ?_
    (multiplicity_relDiscr_le_card_mul_artinConductorRatExp_of_injective ρ hρ 𝔭)
  exact_mod_cast (by linarith [two_le_absNorm_heightOneSpectrum 𝔭] : 1 ≤ Ideal.absNorm 𝔭.asIdeal)

/-- **Cho–Lemke Oliver–Zaman faithful bound (logarithmic)**:
`|Gal(K / ℚ)|⁻¹ · log |d_K| ≤ log q(χ_ρ)`. -/
theorem card_inv_mul_log_natAbs_discr_le_log_artinConductor_of_injective
    {K V : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V) (hρ : Function.Injective ρ) :
    (Nat.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ * Real.log ((NumberField.discr K).natAbs : ℝ) ≤
      Real.log (artinConductor ℚ K ρ.character) := by
  have hlog := Real.log_le_log
    (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)))
    (natAbs_discr_le_artinConductor_pow_card_of_injective ρ hρ)
  rw [Real.log_pow] at hlog
  rwa [inv_mul_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)]

/-- **Cho–Lemke Oliver–Zaman faithful bound** for a faithful irreducible character `χ`:
`|d_K| ≤ q(χ)^{|Gal(K / ℚ)|}`. -/
theorem natAbs_discr_le_artinConductor_pow_card_of_faithful_irreducible
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {χ : (K ≃ₐ[ℚ] K) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ (K ≃ₐ[ℚ] K))
    (hfaith : ∀ g : K ≃ₐ[ℚ] K, χ g = χ 1 → g = 1) :
    ((NumberField.discr K).natAbs : ℝ) ≤
      (artinConductor ℚ K χ) ^ (Nat.card (K ≃ₐ[ℚ] K)) := by
  obtain ⟨_, ρ, -, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  exact natAbs_discr_le_artinConductor_pow_card_of_injective ρ <| (MonoidHom.ker_eq_bot_iff ρ).mp <|
    (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦
      hfaith g ((Representation.mem_ker_iff_char_eq ρ (isOfFinOrder_of_finite g)).mp hg)

/-- **Cho–Lemke Oliver–Zaman faithful bound (logarithmic)** for a faithful irreducible character:
`|Gal(K / ℚ)|⁻¹ · log |d_K| ≤ log q(χ)`. -/
theorem card_inv_mul_log_natAbs_discr_le_log_artinConductor_of_faithful_irreducible
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {χ : (K ≃ₐ[ℚ] K) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ (K ≃ₐ[ℚ] K))
    (hfaith : ∀ g : K ≃ₐ[ℚ] K, χ g = χ 1 → g = 1) :
    (Nat.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ * Real.log ((NumberField.discr K).natAbs : ℝ) ≤
      Real.log (artinConductor ℚ K χ) := by
  obtain ⟨_, ρ, -, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  exact card_inv_mul_log_natAbs_discr_le_log_artinConductor_of_injective ρ <|
    (MonoidHom.ker_eq_bot_iff ρ).mp <| (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦
      hfaith g ((Representation.mem_ker_iff_char_eq ρ (isOfFinOrder_of_finite g)).mp hg)

end FaithfulLowerBound

/-! ### Agreement with class-field `abelianConductor` for linear characters -/

section AbelianAgreement

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LocalFieldsRamification

private theorem finsum_one_sub_re_monoidHom_units
    {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (H : Subgroup G)
    [Decidable (H ≤ χ.ker)] :
    (∑ᶠ σ : H, ((1 : ℝ) - ((χ σ.1 : ℂ)).re)) =
      if H ≤ χ.ker then 0 else (Nat.card H : ℝ) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hle
  · exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [MonoidHom.mem_ker.mp (hle σ.2), Units.val_one, Complex.one_re, sub_self]
  · obtain ⟨τ, hτH, hτker⟩ := IsConcreteLE.not_le_iff_exists.mp hle
    have hτ1 : (χ τ : ℂ) ≠ 1 := fun h ↦ hτker (MonoidHom.mem_ker.mpr (Units.ext h))
    have hsum0 : ∑ σ : H, (χ σ.1 : ℂ) = 0 := by
      have hshift : (χ τ : ℂ) * ∑ σ : H, (χ σ.1 : ℂ) = ∑ σ : H, (χ σ.1 : ℂ) := by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft (⟨τ, hτH⟩ : H)) _ _ fun σ ↦ by
          simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, Units.val_mul]
      exact (mul_eq_zero.mp (by linear_combination hshift :
        ((χ τ : ℂ) - 1) * ∑ σ : H, (χ σ.1 : ℂ) = 0)).resolve_left (sub_ne_zero.mpr hτ1)
    have hsum_re : ∑ σ : H, ((χ σ.1 : ℂ)).re = 0 := by
      have := congrArg Complex.re hsum0; rwa [Complex.re_sum, Complex.zero_re] at this
    rw [Finset.sum_sub_distrib, hsum_re, sub_zero, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]

/-- **Local abelian agreement**: for a finite abelian extension `L / F` and linear character
`χ : Gal(L / F) →* ℂˣ`, `artinConductorRatExp` equals the exponent of
`abelianConductor F (IntermediateField.fixedField χ.ker)`. -/
theorem artinConductorRatExp_eq_exponent_abelianConductor
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsAbelianGalois F L]
    (χ : (L ≃ₐ[F] L) →* ℂˣ) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinConductorRatExp F L (fun g ↦ (χ g : ℂ)) 𝔭 =
      ((abelianConductor F (IntermediateField.fixedField χ.ker)).exponent 𝔭 : ℝ) := by
  classical
  set w := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose with hw_def
  have hw : w.under (𝓞 F) = 𝔭 := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose_spec
  have _ : w.asIdeal.LiesOver 𝔭.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
  have _ : IsAbelianGalois (𝔭.adicCompletion F) (w.adicCompletion L) :=
    HeightOneSpectrum.isAbelianGalois_adicCompletion 𝔭 w
  set χloc := χ.comp ((MulAction.stabilizer (L ≃ₐ[F] L) w.asIdeal).subtype.comp
    (HeightOneSpectrum.decompositionEquiv 𝔭 w).symm.toMonoidHom)
  have hle_iff (i : ℕ) :
      lowerRamificationGroup (𝔭.adicCompletion F) (w.adicCompletion L) i ≤ χloc.ker ↔
        w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i ≤ χ.ker := by
    rw [← HeightOneSpectrum.map_ramificationGroup_decompositionHom 𝔭 w i,
      Subgroup.map_le_iff_le_comap]
    refine ⟨fun h σ hσ ↦ ?_, fun h σ hσ ↦ ?_⟩
    · have hker := h (by rw [← Ideal.ramificationGroup_subgroupOf]; exact hσ :
        (⟨σ, w.asIdeal.ramificationGroup_le_stabilizer i hσ⟩ :
          MulAction.stabilizer (L ≃ₐ[F] L) w.asIdeal) ∈ _)
      simpa only [Subgroup.mem_comap, MonoidHom.mem_ker, χloc, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
        ← HeightOneSpectrum.coe_decompositionEquiv, MulEquiv.symm_apply_apply] using hker
    · simp only [Subgroup.mem_comap, MonoidHom.mem_ker, χloc, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
        ← HeightOneSpectrum.coe_decompositionEquiv, MulEquiv.symm_apply_apply]
      rw [← Ideal.ramificationGroup_subgroupOf] at hσ
      exact MonoidHom.mem_ker.mp (h hσ)
  have hsum_nat :
      (abelianConductor F (IntermediateField.fixedField χ.ker)).exponent 𝔭 *
          Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) =
        ∑ᶠ i : ℕ, if w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i ≤ χ.ker then 0
          else Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) := by
    rw [exponent_abelianConductor_fixedField_ker 𝔭 w χ,
      HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup 𝔭 w 0, Nat.cast_zero,
      artinConductorExponent_mul_card_lowerRamificationGroup_zero
        (𝔭.adicCompletion F) (w.adicCompletion L) χloc]
    simp only [finsum_eq_if, ite_not]
    exact finsum_congr fun i ↦ by
      rw [hle_iff i, HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup 𝔭 w i]
  obtain ⟨M, hM⟩ := exists_forall_ramificationGroup_eq_bot (F := F) w
  have hsupp_nat :
      (Function.support fun i : ℕ ↦
        if w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i ≤ χ.ker then 0
        else Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i)) ⊆
        (Finset.range M : Set ℕ) := fun i hi ↦ by
    simp only [Finset.coe_range, Set.mem_Iio]
    refine by_contra fun hge ↦ ?_
    rw [Function.mem_support, hM i (Nat.le_of_not_lt hge), ite_eq_left bot_le] at hi
    exact hi rfl
  have hterm (i : ℕ) :
      (∑ᶠ σ : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i, (((χ 1 : ℂ)).re - ((χ σ.1 : ℂ)).re)) =
        ((if w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i ≤ χ.ker then 0
          else Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i) : ℕ) : ℝ) := by
    rw [map_one, Units.val_one, Complex.one_re, finsum_one_sub_re_monoidHom_units]
    split_ifs <;> simp
  have hsum_real :
      ∑ᶠ i : ℕ, ∑ᶠ σ : w.asIdeal.ramificationGroup (L ≃ₐ[F] L) i,
          (((χ 1 : ℂ)).re - ((χ σ.1 : ℂ)).re) =
        ((abelianConductor F (IntermediateField.fixedField χ.ker)).exponent 𝔭 : ℝ) *
          (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ) := by
    rw [finsum_eq_sum_of_support_subset _
      (support_ramificationGroup_sum_subset (fun g ↦ (χ g : ℂ)) w hM)]
    simp_rw [hterm]
    rw [← Nat.cast_sum, ← finsum_eq_sum_of_support_subset _ hsupp_nat, ← hsum_nat, Nat.cast_mul]
  rw [artinConductorRatExp_def, ← hw_def, artinConductorRatExpAt_def, hsum_real]
  have h0 : (Nat.card (w.asIdeal.ramificationGroup (L ≃ₐ[F] L) 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp [h0]

/-- **Global abelian agreement**: for a finite abelian extension `L / F` and linear character
`χ : Gal(L / F) →* ℂˣ`, `artinConductor` equals the absolute norm of the finite part of
`abelianConductor F (IntermediateField.fixedField χ.ker)`. -/
theorem artinConductor_eq_absNorm_abelianConductor
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsAbelianGalois F L] (χ : (L ≃ₐ[F] L) →* ℂˣ) :
    artinConductor F L (fun g ↦ (χ g : ℂ)) =
      (Ideal.absNorm
        (abelianConductor F (IntermediateField.fixedField χ.ker)).finitePart : ℝ) := by
  set 𝔪 := abelianConductor F (IntermediateField.fixedField χ.ker)
  rw [artinConductor_eq_prod_ramifiedPrimes,
    absNorm_eq_prod_ramifiedPrimes (F := F) (L := L) (Modulus.finitePart_ne_zero 𝔪)
      (fun 𝔭 hnot ↦ by
        have h := artinConductorRatExp_eq_exponent_abelianConductor χ 𝔭
        rw [artinConductorRatExp_eq_zero_of_notMem_ramifiedPrimes _ hnot,
          Modulus.exponent_eq_multiplicity] at h
        exact_mod_cast h.symm)]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ by
    rw [artinConductorRatExp_eq_exponent_abelianConductor, Modulus.exponent_eq_multiplicity]

end AbelianAgreement

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- **Trivial witness over `ℚ / ℚ`**: the trivial character has Artin conductor `1`. -/
theorem artinConductor_rat_self_one : artinConductor ℚ ℚ (fun _ ↦ 1) = 1 :=
  artinConductor_const 1

/-- **Trivial character witness on `CyclotomicField 4 ℚ / ℚ`**: conductor equals `1`. -/
theorem artinConductor_cyclotomicFour_one :
    artinConductor ℚ (CyclotomicField 4 ℚ) (fun _ ↦ 1) = 1 :=
  artinConductor_const 1

/-- **Nontrivial character witness on `CyclotomicField 4 ℚ / ℚ`**: there exists a nontrivial
faithful character `χ : Gal(ℚ(ζ₄) / ℚ) →* ℂˣ` whose global Artin conductor equals `4`. -/
theorem exists_nontrivial_artinConductor_cyclotomicFour_eq_four :
    ∃ χ : (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) →* ℂˣ,
      χ ≠ 1 ∧ Function.Injective χ ∧
      artinConductor ℚ (CyclotomicField 4 ℚ) (fun g ↦ (χ g : ℂ)) = 4 := by
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have _ : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
  obtain ⟨χ, -, hinj, -, -, hne1, hcond, -⟩ :=
    TauCeti.ClassFieldTheory.exists_artinHeckeCharacter_cyclotomicFour_conductor_eq_ratModulus
      (CyclotomicField 4 ℚ)
  have hχne1 : χ ≠ 1 := fun h ↦
    hne1 ((TauCeti.ClassFieldTheory.artinHeckeCharacter_eq_one_iff ℚ (CyclotomicField 4 ℚ)).mpr h)
  have hab : TauCeti.ClassFieldTheory.abelianConductor ℚ (IntermediateField.fixedField χ.ker) =
      TauCeti.GlobalNumberFields.ratModulus 4 four_ne_zero := by
    rw [← TauCeti.ClassFieldTheory.conductor_artinHeckeCharacter χ
      (TauCeti.ClassFieldTheory.isFiniteOrder_artinHeckeCharacter ℚ (CyclotomicField 4 ℚ) χ)]
    exact hcond
  have hnorm4 : Ideal.absNorm
      (TauCeti.GlobalNumberFields.ratModulus 4 four_ne_zero).finitePart = 4 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_congr
        (TauCeti.GlobalNumberFields.ratModulusResidueEquiv 4 four_ne_zero).toEquiv,
      Nat.card_zmod]
  refine ⟨χ, hχne1, hinj, ?_⟩
  rw [artinConductor_eq_absNorm_abelianConductor, hab, hnorm4]; norm_num

end Witnesses

end TauCeti.LFunctions
