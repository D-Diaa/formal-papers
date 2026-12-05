module

public import PaperLib.NumberTheory.LocalField.KummerDiscriminant
public import TauCeti.NumberTheory.LocalField.MassFormula.Main
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Ramification.Dictionary

import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Local Quadratic Power-Class Mass Formula

For a nonarchimedean local field $K$ with $(2 : K) \neq 0$, residue cardinality $q = |k_K|$, and
dyadic valuation $e = v_K(2)$, Kummer theory identifies each square class
$x = [\gamma] \in K^\times / (K^\times)^2$ with its separable subextension
$K(\sqrt{\gamma}) \subseteq K^{\mathrm{sep}}$ (`TauCeti.quadKummerExtension`) of relative
discriminant valuation $\delta_K(x)$ (`TauCeti.localQuadDiscrExp`). Combining Hecke's local Kummer
discriminant theorem at $\ell = 2$ with Serre's local mass formula yields the exact generating sum
$\sum_x q^{-\delta_K(x)} = 2(1 + q^{-1})$ and average $(q + 1)/(2 q^{e + 1})$, together with a
two-to-one descent along $H_K = (\mathcal{O}_K / 4\mathcal{O}_K)^\times / (\dots)^2$ of
cardinality $q^e$ governing global quadratic discriminant asymptotics.

## Main declarations

* `TauCeti.quadKummerExtension`, `TauCeti.localQuadDiscrExp`: quadratic Kummer subextension and
  relative discriminant exponent on `MultiplicativeSquareClassGroup K`.
* `TauCeti.finsum_inv_pow_localQuadDiscrExp`, `TauCeti.finsum_average_inv_pow_localQuadDiscrExp`:
  local quadratic mass generating sum and average over `K^× / (K^×)^2`.
* `TauCeti.modFourSquareClassGroup`, `TauCeti.localQuadDiscrExpModFour`,
  `TauCeti.finsum_local_density_localQuadDiscrExpModFour`: modulo-`4` unit square-class descent
  and local quadratic density identity.
* `TauCeti.triadic_quadratic_power_class_mass_witness`,
  `TauCeti.dyadic_quadratic_power_class_mass_witness`: witnesses over `ℚ_[3]` and `ℚ_[2]`.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped IntermediateField

namespace TauCeti

section LocalQuadDiscrExp

private theorem exists_sq_eq_algebraMap {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : K) :
    ∃ y : SeparableClosure K, y ^ 2 = algebraMap K (SeparableClosure K) a := by
  have : NeZero (2 : K) := ⟨h2⟩
  have : NeZero ((2 : ℕ) : SeparableClosure K) :=
    NeZero.nat_of_injective (algebraMap K (SeparableClosure K)).injective
  exact IsSepClosed.exists_pow_nat_eq (algebraMap K (SeparableClosure K) a) 2

/-- Quadratic Kummer subextension `K(√γ)` inside `SeparableClosure K`. -/
@[expose] def quadKummerExtension (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (x : MultiplicativeSquareClassGroup K) : IntermediateField K (SeparableClosure K) :=
  have : NeZero (2 : K) := ⟨h2⟩
  have : NeZero ((2 : ℕ) : SeparableClosure K) :=
    NeZero.nat_of_injective (algebraMap K (SeparableClosure K)).injective
  Quotient.liftOn' x
    (fun a ↦ K⟮(IsSepClosed.exists_pow_nat_eq
      (algebraMap K (SeparableClosure K) (a : K)) 2).choose⟯)
    fun a b hab ↦ by
      obtain ⟨c, hc⟩ := Subgroup.mem_square.mp (QuotientGroup.leftRel_apply.mp hab)
      have hsq : IsSquare ((a : K) * (b : K)) := ⟨(a : K) * (c : K), by
        rw [eq_mul_of_inv_mul_eq hc]; push_cast; ring⟩
      exact TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul
        (IsSepClosed.exists_pow_nat_eq (algebraMap K (SeparableClosure K) (a : K)) 2).choose_spec
        (IsSepClosed.exists_pow_nat_eq (algebraMap K (SeparableClosure K) (b : K)) 2).choose_spec
        a.ne_zero b.ne_zero hsq

theorem quadKummerExtension_mk_eq_adjoin {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a : Kˣ}
    {y : SeparableClosure K} (hy : y ^ 2 = algebraMap K (SeparableClosure K) (a : K)) :
    quadKummerExtension K h2 (QuotientGroup.mk a) = K⟮y⟯ := by
  have : NeZero (2 : K) := ⟨h2⟩
  have : NeZero ((2 : ℕ) : SeparableClosure K) :=
    NeZero.nat_of_injective (algebraMap K (SeparableClosure K)).injective
  exact TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul
    (IsSepClosed.exists_pow_nat_eq (algebraMap K (SeparableClosure K) (a : K)) 2).choose_spec
    hy a.ne_zero a.ne_zero ⟨a, rfl⟩

@[simp, grind =]
theorem quadKummerExtension_one (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    quadKummerExtension K h2 1 = ⊥ := by
  simpa using quadKummerExtension_mk_eq_adjoin (K := K) h2 (a := 1) (y := 1) (by simp)

@[simp]
theorem quadKummerExtension_eq_bot_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {x : MultiplicativeSquareClassGroup K} :
    quadKummerExtension K h2 x = ⊥ ↔ x = 1 := by
  refine ⟨fun hbot ↦ ?_, fun hx ↦ hx ▸ quadKummerExtension_one K h2⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, hy⟩ := exists_sq_eq_algebraMap h2 (a : K)
  rw [quadKummerExtension_mk_eq_adjoin h2 hy, IntermediateField.adjoin_simple_eq_bot_iff,
    IntermediateField.mem_bot] at hbot
  obtain ⟨c, rfl⟩ := hbot
  have hc0 : c ≠ 0 := fun hc0 ↦ a.ne_zero <| FaithfulSMul.algebraMap_injective K
    (SeparableClosure K) (by simpa [hc0] using hy.symm)
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_square]
  exact ⟨Units.mk0 c hc0, Units.ext <| FaithfulSMul.algebraMap_injective K
    (SeparableClosure K) (by simpa [sq] using hy.symm)⟩

theorem finrank_quadKummerExtension_of_ne_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {x : MultiplicativeSquareClassGroup K} (hx : x ≠ 1) :
    Module.finrank K (quadKummerExtension K h2 x) = 2 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, hy⟩ := exists_sq_eq_algebraMap h2 (a : K)
  have hnsq : ¬ IsSquare (a : K) := fun ⟨c, hc⟩ ↦ hx <| by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_square]
    have hc0 : c ≠ 0 := fun h0 ↦ a.ne_zero (by simp [hc, h0])
    exact ⟨Units.mk0 c hc0, Units.ext (by simpa using hc)⟩
  rw [quadKummerExtension_mk_eq_adjoin h2 hy]
  exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hy hnsq

theorem quadKummerExtension_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (quadKummerExtension K h2) := by
  have : NeZero (2 : K) := ⟨h2⟩
  intro x₁ x₂ heq
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x₁
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x₂
  obtain ⟨ya, hya⟩ := exists_sq_eq_algebraMap h2 (a : K)
  obtain ⟨yb, hyb⟩ := exists_sq_eq_algebraMap h2 (b : K)
  rw [quadKummerExtension_mk_eq_adjoin h2 hya, quadKummerExtension_mk_eq_adjoin h2 hyb] at heq
  obtain ⟨c, hc⟩ := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hya hyb heq
  have hc0 : c ≠ 0 := fun h0 ↦ mul_ne_zero a.ne_zero b.ne_zero (by simp [hc, h0])
  rw [QuotientGroup.eq, Subgroup.mem_square]
  refine ⟨a⁻¹ * Units.mk0 c hc0, Units.ext ?_⟩
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  have ha0 := a.ne_zero
  field_simp
  linear_combination hc

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Relative discriminant valuation `δ_K(x)` of `quadKummerExtension`. -/
@[expose] def localQuadDiscrExp (h2 : (2 : K) ≠ 0) (x : MultiplicativeSquareClassGroup K) : ℕ :=
  (quadKummerExtension K h2 x).discriminantExponent

theorem localQuadDiscrExp_def (h2 : (2 : K) ≠ 0) (x : MultiplicativeSquareClassGroup K) :
    localQuadDiscrExp K h2 x = (quadKummerExtension K h2 x).discriminantExponent := rfl

@[simp, grind =]
theorem localQuadDiscrExp_one (h2 : (2 : K) ≠ 0) :
    localQuadDiscrExp K h2 1 = 0 := by
  rw [localQuadDiscrExp_def, quadKummerExtension_one, IntermediateField.discriminantExponent_bot]

variable {K}

theorem isSquare_integerUnits_iff_isSquare_unitsMap (u : 𝒪[K]ˣ) :
    IsSquare u ↔ IsSquare (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) := by
  refine ⟨fun h ↦ h.map _, fun ⟨x, hx⟩ ↦ ?_⟩
  have hcoe : ((u : 𝒪[K]) : K) = (x : K) * (x : K) := congrArg (fun z : Kˣ ↦ (z : K)) hx
  have hval2 : valuation K ((x : K) ^ 2) = 1 := by
    rw [sq, ← hcoe]
    exact (Valuation.integer.integers (valuation K)).valuation_unit u
  have hval : valuation K (x : K) = 1 := by
    rw [map_pow] at hval2
    rcases lt_trichotomy (valuation K (x : K)) 1 with hlt | heq | hgt
    · exact absurd hval2 (pow_lt_one₀ zero_le hlt two_ne_zero).ne
    · exact heq
    · exact absurd hval2 (one_lt_pow₀ hgt two_ne_zero).ne'
  obtain ⟨c, -, hc⟩ := mem_unitFiltration_iff_exists.mp ((mem_unitFiltration_zero x).mpr hval)
  exact ⟨c, Units.ext (Subtype.ext (by simpa [hc] using hcoe))⟩

private theorem exists_pow_two_mul_integerUnit_of_even {γ : Kˣ} {π : 𝒪[K]}
    (hπ : Irreducible π) {k : ℤ} (hk : (normalizedValuation K γ).toAdd = k + k) :
    ∃ u : 𝒪[K]ˣ, (γ : K) = (π : K) ^ (2 * k) * (u : K) := by
  have hπ0 : (π : K) ≠ 0 := by simpa using hπ.ne_zero
  let πK : Kˣ := Units.mk0 (π : K) hπ0
  have hπu : IsUniformizer K πK :=
    (isUniformizer_iff_exists_irreducible K πK).mpr ⟨π, hπ, rfl⟩
  obtain ⟨u, -, hu⟩ := mem_unitFiltration_iff_exists.mp
    (mul_zpow_neg_mem_unitFiltration_zero ((isUniformizer_def πK).mp hπu) γ)
  refine ⟨u, ?_⟩
  have h1 : ((u : 𝒪[K]) : K) = (γ : K) * (π : K) ^ (-(2 * k)) := by
    simpa [πK, hk, two_mul] using hu
  rw [h1, mul_comm ((γ : K)) _, ← mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero,
    one_mul]

private theorem hecke_quadKummerExtension (h2 : (2 : K) ≠ 0) {γ : Kˣ} (hnsq : ¬ IsSquare γ)
    {π : 𝒪[K]} (hπ : Irreducible π) :
    let M := quadKummerExtension K h2 (QuotientGroup.mk γ)
    (¬ (2 : ℤ) ∣ (normalizedValuation K γ).toAdd →
      M ∈ totallyRamifiedOfDegree K 2 ∧
        localQuadDiscrExp K h2 (QuotientGroup.mk γ) = 2 * natCastValuation K 2 h2 + 1) ∧
    (∀ (k : ℤ) (u : 𝒪[K]ˣ), (γ : K) = (π : K) ^ (2 * k) * (u : K) →
      (kummerDefect K 2 h2 u = 2 * natCastValuation K 2 h2 →
        localQuadDiscrExp K h2 (QuotientGroup.mk γ) = 0) ∧
      (kummerDefect K 2 h2 u < 2 * natCastValuation K 2 h2 →
        M ∈ totallyRamifiedOfDegree K 2 ∧
          localQuadDiscrExp K h2 (QuotientGroup.mk γ) =
            2 * natCastValuation K 2 h2 - kummerDefect K 2 h2 u + 1)) := by
  intro M
  have hx1 : (QuotientGroup.mk γ : MultiplicativeSquareClassGroup K) ≠ 1 := by
    rwa [ne_eq, QuotientGroup.eq_one_iff, Subgroup.mem_square]
  have hfin : Module.finrank K M = 2 := finrank_quadKummerExtension_of_ne_one h2 hx1
  have : Module.Finite K M := FiniteDimensional.of_finrank_pos (by omega)
  let instVal := finiteIntermediateFieldValuativeRel K (SeparableClosure K) M
  let instTop := finiteIntermediateFieldTopology K (SeparableClosure K) M
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) M
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) M
  obtain ⟨y, hy⟩ := exists_sq_eq_algebraMap h2 (γ : K)
  have hM_eq : M = K⟮y⟯ := quadKummerExtension_mk_eq_adjoin h2 hy
  let α : M := ⟨y, hM_eq ▸ IntermediateField.mem_adjoin_simple_self K y⟩
  have hα : α ^ 2 = algebraMap K M (γ : K) := Subtype.ext hy
  have hnsqK : ¬ IsSquare (γ : K) := fun h ↦ hnsq (Units.isSquare_coe_iff.mp h)
  have hgen : K⟮α⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top <| by
    rw [IntermediateField.finrank_top', hfin]
    exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hα hnsqK
  have : Algebra.IsSeparable K M := isSeparable_of_pow_eq_of_adjoin_eq_top h2 hα hgen
  have hhecke := hecke_kummer_discriminantExponent Nat.prime_two h2 hfin γ.ne_zero hα hgen
    (IsPrimitiveRoot.neg_one_of_two_ne_zero h2) hπ
  have hdisc_eq : localQuadDiscrExp K h2 (QuotientGroup.mk γ) = TauCeti.discriminantExponent K M :=
    IntermediateField.discriminantExponent_eq M
  refine ⟨fun hndvd ↦ ?_, fun k u hγ_eq ↦ ⟨fun hs ↦ ?_, fun hlt ↦ ?_⟩⟩
  · have h1 := hhecke.1 (by simpa using hndvd)
    exact ⟨mem_totallyRamifiedOfDegree_iff.mpr
        ⟨hfin, (IntermediateField.isTotallyRamified_iff M).mpr h1.1⟩,
      by simp [hdisc_eq, h1.2]⟩
  · rw [hdisc_eq, ((hhecke.2 k u (by simpa using hγ_eq)).1 (by simpa using hs)).2]
  · have h2lt := (hhecke.2 k u (by simpa using hγ_eq)).2 (by simpa using hlt)
    exact ⟨mem_totallyRamifiedOfDegree_iff.mpr
        ⟨hfin, (IntermediateField.isTotallyRamified_iff M).mpr h2lt.1⟩,
      by simp [hdisc_eq, h2lt.2]⟩

theorem localQuadDiscrExp_of_odd (h2 : (2 : K) ≠ 0) {γ : Kˣ}
    (hodd : Odd (normalizedValuation K γ).toAdd) :
    quadKummerExtension K h2 (QuotientGroup.mk γ) ∈ totallyRamifiedOfDegree K 2 ∧
      localQuadDiscrExp K h2 (QuotientGroup.mk γ) = 2 * natCastValuation K 2 h2 + 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hnsq : ¬ IsSquare γ := fun hsq ↦
    (Int.not_even_iff_odd.mpr hodd) (even_toAdd_normalizedValuation_of_isSquare hsq)
  have hndvd : ¬ (2 : ℤ) ∣ (normalizedValuation K γ).toAdd := fun hdvd ↦
    (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  exact (hecke_quadKummerExtension h2 hnsq hπ).1 hndvd

theorem localQuadDiscrExp_of_pow_mul_eq_of_kummerDefect_eq (h2 : (2 : K) ≠ 0) {γ : Kˣ}
    {π : 𝒪[K]} (hπ : Irreducible π) {k : ℤ} {u : 𝒪[K]ˣ}
    (hγ : (γ : K) = (π : K) ^ (2 * k) * (u : K))
    (hs : kummerDefect K 2 h2 u = 2 * natCastValuation K 2 h2) :
    localQuadDiscrExp K h2 (QuotientGroup.mk γ) = 0 := by
  by_cases hsq : IsSquare γ
  · have hmk : (QuotientGroup.mk γ : MultiplicativeSquareClassGroup K) = 1 := by
      rwa [QuotientGroup.eq_one_iff, Subgroup.mem_square]
    rw [hmk, localQuadDiscrExp_one]
  · exact ((hecke_quadKummerExtension h2 hsq hπ).2 k u hγ).1 hs

theorem localQuadDiscrExp_of_pow_mul_eq_of_kummerDefect_lt (h2 : (2 : K) ≠ 0) {γ : Kˣ}
    {π : 𝒪[K]} (hπ : Irreducible π) {k : ℤ} {u : 𝒪[K]ˣ}
    (hγ : (γ : K) = (π : K) ^ (2 * k) * (u : K))
    (hlt : kummerDefect K 2 h2 u < 2 * natCastValuation K 2 h2) :
    quadKummerExtension K h2 (QuotientGroup.mk γ) ∈ totallyRamifiedOfDegree K 2 ∧
      localQuadDiscrExp K h2 (QuotientGroup.mk γ) =
        2 * natCastValuation K 2 h2 - kummerDefect K 2 h2 u + 1 := by
  have hnsq : ¬ IsSquare γ := by
    intro hsq
    have hπ0 : (π : K) ≠ 0 := by simpa using hπ.ne_zero
    let πK : Kˣ := Units.mk0 (π : K) hπ0
    have hγu : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u = γ * (πK ^ (-k)) ^ 2 := by
      apply Units.ext
      have h1 : ((π : K) ^ (2 * k) * (u : K)) * ((π : K) ^ (-k)) ^ 2 = (u : K) := by
        rw [sq, ← zpow_add₀ hπ0, show -k + -k = -(2 * k) by omega,
          mul_comm ((π : K) ^ (2 * k)), mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero,
          mul_one]
      simp only [πK, hγ, Units.coe_map, MonoidHom.coe_ofClass, Subring.coe_subtype, Units.val_mul,
        Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      exact h1.symm
    obtain ⟨c, rfl⟩ := (isSquare_integerUnits_iff_isSquare_unitsMap u).mpr
      (hγu ▸ hsq.mul (IsSquare.sq _))
    have hdef : kummerDefect K 2 h2 (c * c) = 2 * natCastValuation K 2 h2 := by
      have h1 : kummerDefect K 2 h2 (1 * c ^ 2) = kummerDefect K 2 h2 1 :=
        kummerDefect_mul_pow h2 1 c
      rw [one_mul, sq] at h1
      refine h1.trans (le_antisymm (by simpa using kummerDefect_le 2 h2 1) ?_)
      exact (le_kummerDefect_iff h2).mpr ⟨by simp, 1, by simp⟩
    exact hlt.ne hdef
  exact ((hecke_quadKummerExtension h2 hnsq hπ).2 k u hγ).2 hlt

theorem localQuadDiscrExp_integerUnit_of_kummerDefect_eq (h2 : (2 : K) ≠ 0) {u : 𝒪[K]ˣ}
    (hs : kummerDefect K 2 h2 u = 2 * natCastValuation K 2 h2) :
    localQuadDiscrExp K h2
      (QuotientGroup.mk (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u)) = 0 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  exact localQuadDiscrExp_of_pow_mul_eq_of_kummerDefect_eq h2 hπ (k := 0) (by simp) hs

theorem localQuadDiscrExp_integerUnit_of_kummerDefect_lt (h2 : (2 : K) ≠ 0) {u : 𝒪[K]ˣ}
    (hlt : kummerDefect K 2 h2 u < 2 * natCastValuation K 2 h2) :
    localQuadDiscrExp K h2
      (QuotientGroup.mk (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u)) =
        2 * natCastValuation K 2 h2 - kummerDefect K 2 h2 u + 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  exact (localQuadDiscrExp_of_pow_mul_eq_of_kummerDefect_lt h2 hπ (k := 0) (by simp) hlt).2

theorem localQuadDiscrExp_eq_discriminantExponent {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsSeparable K L] (h2 : (2 : K) ≠ 0) (hfin : Module.finrank K L = 2)
    {α : L} {γ : Kˣ} (hα : α ^ 2 = algebraMap K L (γ : K)) (hgen : K⟮α⟯ = ⊤) :
    localQuadDiscrExp K h2 (QuotientGroup.mk γ) = discriminantExponent K L := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
  have hhecke := hecke_kummer_discriminantExponent Nat.prime_two h2 hfin γ.ne_zero hα hgen
    (IsPrimitiveRoot.neg_one_of_two_ne_zero h2) hπ
  rcases Int.even_or_odd (normalizedValuation K γ).toAdd with ⟨k, hk⟩ | hodd
  · obtain ⟨u, hγ⟩ := exists_pow_two_mul_integerUnit_of_even hπ hk
    rcases lt_or_eq_of_le (by simpa using kummerDefect_le 2 h2 u :
        kummerDefect K 2 h2 u ≤ 2 * natCastValuation K 2 h2) with hlt | heq
    · rw [(localQuadDiscrExp_of_pow_mul_eq_of_kummerDefect_lt h2 hπ hγ hlt).2,
        ((hhecke.2 k u (by simpa using hγ)).2 (by simpa using hlt)).2]
      simp
    · rw [localQuadDiscrExp_of_pow_mul_eq_of_kummerDefect_eq h2 hπ hγ heq,
        ((hhecke.2 k u (by simpa using hγ)).1 (by simpa using heq)).2]
  · have hndvd : ¬ (2 : ℤ) ∣ (normalizedValuation K (Units.mk0 (γ : K) γ.ne_zero)).toAdd :=
      fun hdvd ↦ (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by simpa using hdvd))
    rw [(localQuadDiscrExp_of_odd h2 hodd).2, (hhecke.1 hndvd).2]
    simp

variable (K)

/-- The canonical isomorphism between `𝒪[K]ˣ / (𝒪[K]ˣ)^2` and unit square classes
`unitSquareClasses K`. -/
@[expose] def integerUnitSquareClassEquiv :
    (𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) ≃* unitSquareClasses K := by
  let φ : 𝒪[K]ˣ →* Kˣ ⧸ Subgroup.square Kˣ :=
    (QuotientGroup.mk' (Subgroup.square Kˣ)).comp
      (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K))
  have hker : φ.ker = Subgroup.square 𝒪[K]ˣ := by
    ext u
    simp only [φ, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_square]
    exact (isSquare_integerUnits_iff_isSquare_unitsMap u).symm
  have hrange : φ.range = unitSquareClasses K :=
    Subgroup.ext fun c ↦ (mem_unitSquareClasses_iff K c).symm
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))

@[simp]
theorem coe_integerUnitSquareClassEquiv_mk (u : 𝒪[K]ˣ) :
    ((integerUnitSquareClassEquiv K (QuotientGroup.mk u) : unitSquareClasses K) :
      MultiplicativeSquareClassGroup K) =
        QuotientGroup.mk (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) := by
  simp [integerUnitSquareClassEquiv]

end LocalQuadDiscrExp

section SquareClassMass

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem finite_multiplicativeSquareClassGroup (h2 : (2 : K) ≠ 0) :
    Finite (MultiplicativeSquareClassGroup K) :=
  Nat.finite_of_card_ne_zero <| by
    rw [card_squareClass h2]
    exact mul_ne_zero (by decide) (pow_ne_zero _ Nat.card_pos.ne')

instance instFiniteMultiplicativeSquareClassGroup [NeZero (2 : K)] :
    Finite (MultiplicativeSquareClassGroup K) :=
  finite_multiplicativeSquareClassGroup K (NeZero.ne (2 : K))

variable {K}

private theorem finite_totallyRamifiedOfDegree_two (h2 : (2 : K) ≠ 0) :
    (totallyRamifiedOfDegree K 2).Finite := by
  rw [← Set.not_infinite, infinite_totallyRamifiedOfDegree_iff two_pos]
  rintro ⟨hchar, hdvd⟩
  rw [← hchar] at hdvd
  exact h2 (by exact_mod_cast (ringChar.spec K 2).mpr hdvd)

private theorem kummerDefect_two_eq_iff_exists_mul_sq_mem_unitFiltration (h2 : (2 : K) ≠ 0)
    (u : 𝒪[K]ˣ) :
    kummerDefect K 2 h2 u = 2 * natCastValuation K 2 h2 ↔
      ∃ c : 𝒪[K]ˣ,
        Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) (u * (c ^ 2)⁻¹) ∈
          unitFiltration K (2 * natCastValuation K 2 h2) := by
  have hle_max : kummerDefect K 2 h2 u ≤ 2 * natCastValuation K 2 h2 := by
    simpa using kummerDefect_le 2 h2 u
  have hmem_iff : ∀ c : 𝒪[K]ˣ,
      (u : 𝒪[K]) - (c : 𝒪[K]) ^ 2 ∈ 𝓂[K] ^ (2 * natCastValuation K 2 h2) ↔
        ((u * (c ^ 2)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) - 1 ∈
          𝓂[K] ^ (2 * natCastValuation K 2 h2) := by
    intro c
    have hmul : (c : 𝒪[K]) ^ 2 * (((u * (c ^ 2)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) - 1) =
        (u : 𝒪[K]) - (c : 𝒪[K]) ^ 2 := by
      have h1 : (c : 𝒪[K]) ^ 2 * ((u * (c ^ 2)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = (u : 𝒪[K]) := by
        exact_mod_cast (show c ^ 2 * (u * (c ^ 2)⁻¹) = u by
          rw [mul_comm u (c ^ 2)⁻¹, mul_inv_cancel_left])
      linear_combination h1
    rw [← hmul, Ideal.unit_mul_mem_iff_mem _ (c.isUnit.pow 2)]
  refine ⟨fun hs ↦ ?_, fun ⟨c, hc⟩ ↦ le_antisymm hle_max ?_⟩
  · obtain ⟨c, hc⟩ := exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect 2 h2 u
    rw [hs, hmem_iff] at hc
    exact ⟨c, mem_unitFiltration_iff_exists.mpr ⟨u * (c ^ 2)⁻¹, hc, rfl⟩⟩
  · obtain ⟨w, hw, hwu⟩ := mem_unitFiltration_iff_exists.mp hc
    have hweq : w = u * (c ^ 2)⁻¹ := Units.ext (Subtype.ext hwu)
    rw [hweq, ← hmem_iff] at hw
    exact (le_kummerDefect_iff h2).mpr ⟨by simp, c, hw⟩

private theorem exists_maximal_kummerDefect_pair (h2 : (2 : K) ≠ 0) :
    ∃ y₀ : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ, y₀ ≠ 1 ∧
      ∀ u : 𝒪[K]ˣ, kummerDefect K 2 h2 u = 2 * natCastValuation K 2 h2 ↔
        (QuotientGroup.mk u : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) = 1 ∨
          QuotientGroup.mk u = y₀ := by
  let φ : 𝒪[K]ˣ →* Kˣ := Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)
  obtain ⟨uK, huK, hnsq⟩ := exists_mem_unitFiltration_not_isSquare h2
  obtain ⟨u₀, hu₀_mem, hu₀_coe⟩ := mem_unitFiltration_iff_exists.mp huK
  have hu₀_eq : φ u₀ = uK := Units.ext hu₀_coe
  let y₀ : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ := QuotientGroup.mk u₀
  have hy₀_ne : y₀ ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff, Subgroup.mem_square,
      isSquare_integerUnits_iff_isSquare_unitsMap]
    exact hu₀_eq.symm ▸ hnsq
  have hu₀_def : kummerDefect K 2 h2 u₀ = 2 * natCastValuation K 2 h2 :=
    le_antisymm (by simpa using kummerDefect_le 2 h2 u₀)
      ((le_kummerDefect_iff h2).mpr ⟨by simp, 1, by simpa using hu₀_mem⟩)
  refine ⟨y₀, hy₀_ne, fun u ↦ ⟨fun hu_def ↦ ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := (kummerDefect_two_eq_iff_exists_mul_sq_mem_unitFiltration h2 u).mp hu_def
    set vK : Kˣ := φ (u * (c ^ 2)⁻¹)
    by_cases hvsq : IsSquare vK
    · left
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_square,
        isSquare_integerUnits_iff_isSquare_unitsMap]
      have hmap : φ u = vK * φ c ^ 2 := by simp [vK, φ, mul_assoc]
      exact hmap ▸ hvsq.mul (IsSquare.sq _)
    · right
      obtain ⟨s, hs⟩ := isSquare_mul_of_mem_unitFiltration_two_mul_dyadicLevel h2
        (by simpa [dyadicLevel_def] using hc) (by simpa [dyadicLevel_def] using huK) hvsq hnsq
      rw [QuotientGroup.eq, Subgroup.mem_square, isSquare_integerUnits_iff_isSquare_unitsMap]
      have hvU : vK * φ c ^ 2 = φ u := by simp [vK, φ, inv_mul_cancel_right]
      have hUu : φ u * uK = (s * φ c) * (s * φ c) := by
        calc φ u * uK = vK * φ c ^ 2 * uK := by rw [hvU]
          _ = (vK * uK) * (φ c * φ c) := by
              rw [sq, mul_assoc, mul_comm (φ c * φ c) uK, ← mul_assoc]
          _ = (s * s) * (φ c * φ c) := by rw [hs]
          _ = (s * φ c) * (s * φ c) := mul_mul_mul_comm s s (φ c) (φ c)
      refine ⟨(φ u)⁻¹ * (s * φ c), ?_⟩
      calc φ (u⁻¹ * u₀) = (φ u)⁻¹ * (φ u)⁻¹ * (φ u * uK) := by
            rw [map_mul, map_inv, hu₀_eq, mul_assoc, inv_mul_cancel_left]
        _ = ((φ u)⁻¹ * (s * φ c)) * ((φ u)⁻¹ * (s * φ c)) := by
            rw [hUu, mul_mul_mul_comm]
  · rintro (h1 | hy)
    · rw [QuotientGroup.eq_one_iff, Subgroup.mem_square] at h1
      obtain ⟨c, hc⟩ := h1
      have huc : u = 1 * c ^ 2 := by rw [one_mul, sq, hc]
      rw [huc, kummerDefect_mul_pow]
      exact le_antisymm (by simpa using kummerDefect_le 2 h2 1)
        ((le_kummerDefect_iff h2).mpr ⟨by simp, 1, by simp⟩)
    · rw [QuotientGroup.eq, Subgroup.mem_square] at hy
      obtain ⟨c, hc⟩ := hy
      have huc : u = u₀ * (c⁻¹) ^ 2 := by
        calc u = u₀ * (u⁻¹ * u₀)⁻¹ := by group
          _ = u₀ * (c⁻¹) ^ 2 := by rw [hc, mul_inv_rev, sq]
      rw [huc, kummerDefect_mul_pow, hu₀_def]

private def nonzeroLocalQuadDiscrExpEquiv (h2 : (2 : K) ≠ 0) :
    {x : MultiplicativeSquareClassGroup K // localQuadDiscrExp K h2 x ≠ 0} ≃
      totallyRamifiedOfDegree K 2 := by
  have hmem : ∀ x : MultiplicativeSquareClassGroup K, localQuadDiscrExp K h2 x ≠ 0 →
      quadKummerExtension K h2 x ∈ totallyRamifiedOfDegree K 2 := by
    intro x hx0
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
    rcases Int.even_or_odd (normalizedValuation K γ).toAdd with ⟨k, hk⟩ | hodd
    · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[K])
      obtain ⟨u, hγ⟩ := exists_pow_two_mul_integerUnit_of_even hπ hk
      rcases lt_or_eq_of_le (by simpa using kummerDefect_le 2 h2 u :
          kummerDefect K 2 h2 u ≤ 2 * natCastValuation K 2 h2) with hlt | heq
      · exact (localQuadDiscrExp_of_pow_mul_eq_of_kummerDefect_lt h2 hπ hγ hlt).1
      · exact absurd (localQuadDiscrExp_of_pow_mul_eq_of_kummerDefect_eq h2 hπ hγ heq) hx0
    · exact (localQuadDiscrExp_of_odd h2 hodd).1
  refine Equiv.ofBijective (fun x ↦ ⟨quadKummerExtension K h2 x.1, hmem x.1 x.2⟩) ⟨?_, ?_⟩
  · exact fun x₁ x₂ h ↦
      Subtype.ext (quadKummerExtension_injective h2 (congrArg Subtype.val h))
  · rintro ⟨L, hL⟩
    have : NeZero (2 : K) := ⟨h2⟩
    have : NeZero ((2 : ℕ) : SeparableClosure K) :=
      NeZero.nat_of_injective (algebraMap K (SeparableClosure K)).injective
    obtain ⟨z, -, hzb, ⟨a, hz⟩, hLz⟩ :=
      TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two
        (mem_totallyRamifiedOfDegree_iff.mp hL).1
    have ha : a ≠ 0 := fun ha0 ↦ hzb ((by simpa [ha0] using hz : z = 0) ▸ zero_mem _)
    let x : MultiplicativeSquareClassGroup K := QuotientGroup.mk (Units.mk0 a ha)
    have hxL : quadKummerExtension K h2 x = L :=
      (quadKummerExtension_mk_eq_adjoin h2 hz).trans hLz
    have hx0 : localQuadDiscrExp K h2 x ≠ 0 := by
      rw [localQuadDiscrExp_def, hxL]
      have hge1 := IntermediateField.sub_one_le_discriminantExponent hL
      omega
    exact ⟨⟨x, hx0⟩, Subtype.ext hxL⟩

private theorem exists_zero_localQuadDiscrExp_pair (h2 : (2 : K) ≠ 0) :
    ∃ x₀ : MultiplicativeSquareClassGroup K, x₀ ≠ 1 ∧
      ∀ x : MultiplicativeSquareClassGroup K,
        localQuadDiscrExp K h2 x = 0 ↔ x = 1 ∨ x = x₀ := by
  obtain ⟨y₀, hy₀, hpair⟩ := exists_maximal_kummerDefect_pair h2
  let x₀ : MultiplicativeSquareClassGroup K := (integerUnitSquareClassEquiv K y₀).1
  have hinj : Function.Injective (fun y ↦ (integerUnitSquareClassEquiv K y).1) :=
    Subtype.val_injective.comp (integerUnitSquareClassEquiv K).injective
  have hx₀1 : x₀ ≠ 1 := fun h1 ↦ hy₀ (hinj (h1.trans (by simp)))
  refine ⟨x₀, hx₀1, fun x ↦ ?_⟩
  by_cases hx_mem : x ∈ unitSquareClasses K
  · obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective
      ((integerUnitSquareClassEquiv K).symm ⟨x, hx_mem⟩)
    have hx_eq : (integerUnitSquareClassEquiv K (QuotientGroup.mk u)).1 = x := by
      rw [hu, MulEquiv.apply_symm_apply]
    have hzero_def : localQuadDiscrExp K h2 x = 0 ↔
        kummerDefect K 2 h2 u = 2 * natCastValuation K 2 h2 := by
      rw [← hx_eq, coe_integerUnitSquareClassEquiv_mk]
      rcases lt_or_eq_of_le (by simpa using kummerDefect_le 2 h2 u :
          kummerDefect K 2 h2 u ≤ 2 * natCastValuation K 2 h2) with hlt | heq
      · rw [localQuadDiscrExp_integerUnit_of_kummerDefect_lt h2 hlt]
        omega
      · exact ⟨fun _ ↦ heq,
          fun _ ↦ localQuadDiscrExp_integerUnit_of_kummerDefect_eq h2 heq⟩
    rw [hzero_def, hpair u]
    exact ⟨fun h ↦ h.imp (fun h1 ↦ by rw [← hx_eq, h1, map_one, OneMemClass.coe_one])
        (fun hy ↦ by rw [← hx_eq, hy]),
      fun h ↦ h.imp
        (fun h1 ↦ hinj (by dsimp only; rw [hx_eq, h1, map_one, OneMemClass.coe_one]))
        (fun hx ↦ hinj (by dsimp only; rw [hx_eq, hx]))⟩
  · obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
    have hodd : Odd (normalizedValuation K γ).toAdd :=
      Int.not_even_iff_odd.mp ((mk_mem_unitSquareClasses_iff K γ).not.mp hx_mem)
    rw [(localQuadDiscrExp_of_odd h2 hodd).2]
    refine ⟨by omega, ?_⟩
    rintro (h1 | hx₀)
    · exact False.elim (hx_mem (h1 ▸ (unitSquareClasses K).one_mem))
    · exact False.elim (hx_mem (hx₀ ▸ (integerUnitSquareClassEquiv K y₀).2))

variable (K)

theorem sum_inv_pow_localQuadDiscrExp (h2 : (2 : K) ≠ 0)
    [Fintype (MultiplicativeSquareClassGroup K)] :
    ∑ x : MultiplicativeSquareClassGroup K,
      (Nat.card 𝓀[K] : ℝ)⁻¹ ^ localQuadDiscrExp K h2 x =
        2 * (1 + (Nat.card 𝓀[K] : ℝ)⁻¹) := by
  classical
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  obtain ⟨x₀, hx₀1, hzero_iff⟩ := exists_zero_localQuadDiscrExp_pair h2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : MultiplicativeSquareClassGroup K ↦ localQuadDiscrExp K h2 x = 0)]
  have hfilt0 : Finset.univ.filter
      (fun x : MultiplicativeSquareClassGroup K ↦ localQuadDiscrExp K h2 x = 0) = {1, x₀} := by
    ext x
    simp [hzero_iff]
  have hsum0 : ∑ x ∈ Finset.univ.filter
      (fun x : MultiplicativeSquareClassGroup K ↦ localQuadDiscrExp K h2 x = 0),
        q⁻¹ ^ localQuadDiscrExp K h2 x = 2 := by
    rw [hfilt0, Finset.sum_pair hx₀1.symm, localQuadDiscrExp_one,
      (hzero_iff x₀).mpr (Or.inr rfl), pow_zero]
    norm_num
  have htr_fin : Finite (totallyRamifiedOfDegree K 2) :=
    (finite_totallyRamifiedOfDegree_two h2).to_subtype
  let instFinTR : Fintype (totallyRamifiedOfDegree K 2) := Fintype.ofFinite _
  have hserre : ∑ L : totallyRamifiedOfDegree K 2, 1 / q ^ L.1.wildExponent = 2 := by
    simpa [q] using (hasSum_fintype (fun L : totallyRamifiedOfDegree K 2 ↦
      1 / (Nat.card 𝓀[K] : ℝ) ^ L.1.wildExponent)).unique
      (hasSum_one_div_natCard_residueField_pow_wildExponent (K := K) (n := 2))
  have hsum1 : ∑ x ∈ Finset.univ.filter
      (fun x : MultiplicativeSquareClassGroup K ↦ ¬ localQuadDiscrExp K h2 x = 0),
        q⁻¹ ^ localQuadDiscrExp K h2 x = 2 * q⁻¹ := by
    rw [Finset.sum_subtype (p := fun x ↦ localQuadDiscrExp K h2 x ≠ 0) _ (fun x ↦ by simp),
      ← Equiv.sum_comp (nonzeroLocalQuadDiscrExpEquiv h2).symm]
    have hterm : ∀ L : totallyRamifiedOfDegree K 2,
        q⁻¹ ^ localQuadDiscrExp K h2 ((nonzeroLocalQuadDiscrExpEquiv h2).symm L).1 =
          q⁻¹ * (1 / q ^ L.1.wildExponent) := by
      intro L
      have happ : quadKummerExtension K h2 ((nonzeroLocalQuadDiscrExpEquiv h2).symm L).1 = L.1 :=
        congrArg Subtype.val ((nonzeroLocalQuadDiscrExpEquiv h2).apply_symm_apply L)
      have hwild := IntermediateField.wildExponent_add_eq_discriminantExponent_add_one L.2
      rw [localQuadDiscrExp_def, happ,
        show L.1.discriminantExponent = L.1.wildExponent + 1 by omega,
        pow_succ', inv_pow, one_div]
    simp_rw [hterm, ← Finset.mul_sum, hserre]
    ring
  rw [hsum0, hsum1]
  ring

theorem finsum_inv_pow_localQuadDiscrExp (h2 : (2 : K) ≠ 0) :
    (∑ᶠ x : MultiplicativeSquareClassGroup K,
      (Nat.card 𝓀[K] : ℝ)⁻¹ ^ localQuadDiscrExp K h2 x) =
        2 * (1 + (Nat.card 𝓀[K] : ℝ)⁻¹) := by
  have := finite_multiplicativeSquareClassGroup K h2
  let instFin : Fintype (MultiplicativeSquareClassGroup K) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  exact sum_inv_pow_localQuadDiscrExp K h2

theorem average_inv_pow_localQuadDiscrExp (h2 : (2 : K) ≠ 0)
    [Fintype (MultiplicativeSquareClassGroup K)] :
    (∑ x : MultiplicativeSquareClassGroup K,
      (Nat.card 𝓀[K] : ℝ)⁻¹ ^ localQuadDiscrExp K h2 x) /
        Nat.card (MultiplicativeSquareClassGroup K) =
      ((Nat.card 𝓀[K] : ℝ) + 1) /
        (2 * (Nat.card 𝓀[K] : ℝ) ^ (natCastValuation K 2 h2 + 1)) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [sum_inv_pow_localQuadDiscrExp K h2, card_squareClass h2]
  push_cast
  rw [pow_succ]
  field_simp
  norm_num

theorem finsum_average_inv_pow_localQuadDiscrExp (h2 : (2 : K) ≠ 0) :
    (∑ᶠ x : MultiplicativeSquareClassGroup K,
      (Nat.card 𝓀[K] : ℝ)⁻¹ ^ localQuadDiscrExp K h2 x) /
        Nat.card (MultiplicativeSquareClassGroup K) =
      ((Nat.card 𝓀[K] : ℝ) + 1) /
        (2 * (Nat.card 𝓀[K] : ℝ) ^ (natCastValuation K 2 h2 + 1)) := by
  have := finite_multiplicativeSquareClassGroup K h2
  let instFin : Fintype (MultiplicativeSquareClassGroup K) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  exact average_inv_pow_localQuadDiscrExp K h2

end SquareClassMass

section ModFourDescent

instance instNormalSquareUnitsQuotient {R : Type*} [CommRing R] (I : Ideal R) :
    (Subgroup.square (R ⧸ I)ˣ).Normal :=
  ⟨fun x hx g ↦ by rwa [mul_comm g x, mul_assoc, mul_inv_cancel, mul_one]⟩

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Unit square-class quotient `(𝒪_K / 𝔪_K^(2 e))^× / (…)^2` modulo `4`. -/
abbrev modFourSquareClassGroup (h2 : (2 : K) ≠ 0) : Type _ :=
  (𝒪[K] ⧸ 𝓂[K] ^ (2 * natCastValuation K 2 h2))ˣ ⧸
    Subgroup.square (𝒪[K] ⧸ 𝓂[K] ^ (2 * natCastValuation K 2 h2))ˣ

/-- The unit square-class quotient group of `𝒪[K] ⧸ Ideal.span {(4 : 𝒪[K])}`. -/
abbrev spanFourSquareClassGroup : Type _ :=
  (𝒪[K] ⧸ Ideal.span {(4 : 𝒪[K])})ˣ ⧸
    Subgroup.square (𝒪[K] ⧸ Ideal.span {(4 : 𝒪[K])})ˣ

/-- The canonical isomorphism between `spanFourSquareClassGroup K` and `modFourSquareClassGroup K
h2`. -/
@[expose] def spanFourSquareClassEquiv (h2 : (2 : K) ≠ 0) :
    spanFourSquareClassGroup K ≃* modFourSquareClassGroup K h2 :=
  let eqv := Units.mapEquiv (Ideal.quotEquivOfEq (span_four_eq_maximalIdeal_pow h2)).toMulEquiv
  QuotientGroup.congr (Subgroup.square _) (Subgroup.square _) eqv <| by
    ext y
    simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, Subgroup.mem_square]
    exact ⟨fun ⟨x, ⟨c, hc⟩, hxy⟩ ↦ ⟨eqv c, by rw [← hxy, hc, map_mul]⟩,
      fun ⟨c, hc⟩ ↦ ⟨eqv.symm c * eqv.symm c, ⟨eqv.symm c, rfl⟩, by simp [hc]⟩⟩

@[simp]
theorem spanFourSquareClassEquiv_mk (h2 : (2 : K) ≠ 0)
    (u : (𝒪[K] ⧸ Ideal.span {(4 : 𝒪[K])})ˣ) :
    spanFourSquareClassEquiv K h2 (QuotientGroup.mk u) =
      QuotientGroup.mk (Units.mapEquiv
        (Ideal.quotEquivOfEq (span_four_eq_maximalIdeal_pow h2)).toMulEquiv u) := rfl

instance instFiniteModFourSquareClassGroup (h2 : (2 : K) ≠ 0) :
    Finite (modFourSquareClassGroup K h2) := by
  have hne : 𝓂[K] ^ (2 * natCastValuation K 2 h2) ≠ ⊥ :=
    pow_ne_zero _ (IsDiscreteValuationRing.not_a_field 𝒪[K])
  have : Finite (𝒪[K] ⧸ 𝓂[K] ^ (2 * natCastValuation K 2 h2)) :=
    Ring.HasFiniteQuotients.finiteQuotient hne
  exact Quotient.finite _

theorem finite_spanFourSquareClassGroup (h2 : (2 : K) ≠ 0) :
    Finite (spanFourSquareClassGroup K) :=
  Finite.of_equiv (modFourSquareClassGroup K h2) (spanFourSquareClassEquiv K h2).symm.toEquiv

/-- The quotient homomorphism from `𝒪[K]ˣ / (𝒪[K]ˣ)^2` to `modFourSquareClassGroup K h2`. -/
@[expose] def quotientModFourSquareMap (h2 : (2 : K) ≠ 0) :
    (𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) →* modFourSquareClassGroup K h2 :=
  QuotientGroup.map (Subgroup.square 𝒪[K]ˣ)
    (Subgroup.square (𝒪[K] ⧸ 𝓂[K] ^ (2 * natCastValuation K 2 h2))ˣ)
    (Units.map (Ideal.Quotient.mk (𝓂[K] ^ (2 * natCastValuation K 2 h2))).toMonoidHom)
    (MonoidHom.square_le_comap _)

theorem quotientModFourSquareMap_def (h2 : (2 : K) ≠ 0) :
    quotientModFourSquareMap K h2 =
      QuotientGroup.map (Subgroup.square 𝒪[K]ˣ)
        (Subgroup.square (𝒪[K] ⧸ 𝓂[K] ^ (2 * natCastValuation K 2 h2))ˣ)
        (Units.map (Ideal.Quotient.mk (𝓂[K] ^ (2 * natCastValuation K 2 h2))).toMonoidHom)
        (MonoidHom.square_le_comap _) := rfl

@[simp, grind =]
theorem quotientModFourSquareMap_mk (h2 : (2 : K) ≠ 0) (u : 𝒪[K]ˣ) :
    quotientModFourSquareMap K h2 (QuotientGroup.mk u) =
      QuotientGroup.mk
        (Units.map (Ideal.Quotient.mk (𝓂[K] ^ (2 * natCastValuation K 2 h2))).toMonoidHom u) :=
  QuotientGroup.map_mk _ _ _ _ u

/-- The quotient homomorphism from `𝒪[K]ˣ / (𝒪[K]ˣ)^2` to `spanFourSquareClassGroup K`. -/
@[expose] def quotientSpanFourSquareMap :
    (𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) →* spanFourSquareClassGroup K :=
  QuotientGroup.map (Subgroup.square 𝒪[K]ˣ)
    (Subgroup.square (𝒪[K] ⧸ Ideal.span {(4 : 𝒪[K])})ˣ)
    (Units.map (Ideal.Quotient.mk (Ideal.span {(4 : 𝒪[K])})).toMonoidHom)
    (MonoidHom.square_le_comap _)

@[simp]
theorem spanFourSquareClassEquiv_quotientSpanFourSquareMap (h2 : (2 : K) ≠ 0)
    (x : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) :
    spanFourSquareClassEquiv K h2 (quotientSpanFourSquareMap K x) =
      quotientModFourSquareMap K h2 x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [quotientSpanFourSquareMap, QuotientGroup.map_mk, spanFourSquareClassEquiv_mk,
    quotientModFourSquareMap_mk]
  congr 1

variable {K}

private theorem units_map_quotient_maximalIdeal_pow_surjective (m : ℕ) :
    Function.Surjective
      (Units.map (Ideal.Quotient.mk (𝓂[K] ^ m)).toMonoidHom :
        𝒪[K]ˣ →* (𝒪[K] ⧸ 𝓂[K] ^ m)ˣ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · intro y
    have : Subsingleton (𝒪[K] ⧸ 𝓂[K] ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      infer_instance
    exact ⟨1, Subsingleton.elim _ _⟩
  · intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y : 𝒪[K] ⧸ 𝓂[K] ^ m)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      ((y⁻¹ : (𝒪[K] ⧸ 𝓂[K] ^ m)ˣ) : 𝒪[K] ⧸ 𝓂[K] ^ m)
    have hab : a * b - 1 ∈ 𝓂[K] ^ m := by
      rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, map_mul, ha, hb, Units.mul_inv, map_one]
    have ha_unit : IsUnit a := by
      by_contra hna
      have ha_mem : a ∈ 𝓂[K] := (IsLocalRing.mem_maximalIdeal _).mpr hna
      have h1_mem : (1 : 𝒪[K]) ∈ 𝓂[K] := by
        have hsub : a * b - (a * b - 1) ∈ 𝓂[K] :=
          Ideal.sub_mem _ (Ideal.mul_mem_right b _ ha_mem) (Ideal.pow_le_self hm hab)
        rwa [sub_sub_cancel] at hsub
      exact (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    exact ⟨ha_unit.unit, Units.ext (by simpa [ha_unit.unit_spec] using ha)⟩

private theorem mk_mem_ker_quotientModFourSquareMap_iff (h2 : (2 : K) ≠ 0) (u : 𝒪[K]ˣ) :
    QuotientGroup.mk u ∈ (quotientModFourSquareMap K h2).ker ↔
      kummerDefect K 2 h2 u = 2 * natCastValuation K 2 h2 := by
  rw [MonoidHom.mem_ker, quotientModFourSquareMap_mk, QuotientGroup.eq_one_iff,
    Subgroup.mem_square]
  have hsurj :=
    units_map_quotient_maximalIdeal_pow_surjective (K := K) (2 * natCastValuation K 2 h2)
  have hle_max : kummerDefect K 2 h2 u ≤ 2 * natCastValuation K 2 h2 := by
    simpa using kummerDefect_le 2 h2 u
  refine ⟨fun ⟨y, hy⟩ ↦ le_antisymm hle_max ?_, fun hs ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := hsurj y
    refine (le_kummerDefect_iff h2).mpr ⟨by simp, c, ?_⟩
    have hval := congrArg (fun z : (𝒪[K] ⧸ 𝓂[K] ^ (2 * natCastValuation K 2 h2))ˣ ↦
      (z : 𝒪[K] ⧸ 𝓂[K] ^ (2 * natCastValuation K 2 h2))) hy
    simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass] at hval
    rw [← sq, ← map_pow] at hval
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hval
  · obtain ⟨c, hc⟩ := exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect 2 h2 u
    rw [hs] at hc
    refine ⟨Units.map (Ideal.Quotient.mk (𝓂[K] ^ (2 * natCastValuation K 2 h2))).toMonoidHom c,
      Units.ext ?_⟩
    simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rw [← sq, ← map_pow]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hc

private theorem card_ker_quotientModFourSquareMap (h2 : (2 : K) ≠ 0) :
    Nat.card (quotientModFourSquareMap K h2).ker = 2 := by
  obtain ⟨y₀, hy₀_ne, hpair⟩ := exists_maximal_kummerDefect_pair h2
  have hker_iff : ∀ y : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ,
      y ∈ (quotientModFourSquareMap K h2).ker ↔ y = 1 ∨ y = y₀ := fun y ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
    rw [mk_mem_ker_quotientModFourSquareMap_iff, hpair u]
  have : Finite (MultiplicativeSquareClassGroup K) := finite_multiplicativeSquareClassGroup K h2
  have : Finite (𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) :=
    Finite.of_equiv (unitSquareClasses K) (integerUnitSquareClassEquiv K).symm.toEquiv
  classical
  let instFinU : Fintype (𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) := Fintype.ofFinite _
  let instFinK : Fintype (quotientModFourSquareMap K h2).ker := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hbij : (Finset.univ : Finset (quotientModFourSquareMap K h2).ker).map
      (Function.Embedding.subtype _) = ({1, y₀} : Finset _) := by
    ext y
    simp [hker_iff]
  have hcard := congrArg Finset.card hbij
  rw [Finset.card_map, Finset.card_univ, Finset.card_pair hy₀_ne.symm] at hcard
  exact hcard

variable (K)

theorem quotientModFourSquareMap_surjective_two_to_one (h2 : (2 : K) ≠ 0) :
    Function.Surjective (quotientModFourSquareMap K h2) ∧
      ∀ h : modFourSquareClassGroup K h2,
        Nat.card {u : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ //
          quotientModFourSquareMap K h2 u = h} = 2 := by
  have hsurj : Function.Surjective (quotientModFourSquareMap K h2) := fun h ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective h
    obtain ⟨u, rfl⟩ := units_map_quotient_maximalIdeal_pow_surjective
      (2 * natCastValuation K 2 h2) y
    exact ⟨QuotientGroup.mk u, quotientModFourSquareMap_mk K h2 u⟩
  refine ⟨hsurj, fun h ↦ ?_⟩
  obtain ⟨u₀, rfl⟩ := hsurj h
  let eqv : (quotientModFourSquareMap K h2).ker ≃
      {u : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ //
        quotientModFourSquareMap K h2 u = quotientModFourSquareMap K h2 u₀} :=
    { toFun := fun k ↦ ⟨u₀ * k.1, by rw [map_mul, MonoidHom.mem_ker.mp k.2, mul_one]⟩
      invFun := fun u ↦ ⟨u₀⁻¹ * u.1, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, u.2, inv_mul_cancel]⟩
      left_inv := fun k ↦ Subtype.ext (by group)
      right_inv := fun u ↦ Subtype.ext (by group) }
  rw [← Nat.card_congr eqv, card_ker_quotientModFourSquareMap h2]

@[simp]
theorem card_quotientModFour_squareClasses (h2 : (2 : K) ≠ 0) :
    Nat.card (modFourSquareClassGroup K h2) = Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  have hsurj := (quotientModFourSquareMap_surjective_two_to_one K h2).1
  have hdom : Nat.card (𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) =
      2 * Nat.card 𝓀[K] ^ natCastValuation K 2 h2 :=
    (Nat.card_congr (integerUnitSquareClassEquiv K).toEquiv).trans (card_unitSquareClasses K h2)
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (quotientModFourSquareMap K h2).ker
  have hquot :
      Nat.card ((𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) ⧸ (quotientModFourSquareMap K h2).ker) =
        Nat.card (modFourSquareClassGroup K h2) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
  rw [hdom, hquot, card_ker_quotientModFourSquareMap h2, mul_comm _ 2] at hlag
  exact Nat.eq_of_mul_eq_mul_left two_pos hlag.symm

@[simp]
theorem card_spanFour_squareClasses (h2 : (2 : K) ≠ 0) :
    Nat.card (spanFourSquareClassGroup K) = Nat.card 𝓀[K] ^ natCastValuation K 2 h2 :=
  (Nat.card_congr (spanFourSquareClassEquiv K h2).toEquiv).trans
    (card_quotientModFour_squareClasses K h2)

private theorem localQuadDiscrExp_eq_of_quotientModFourSquareMap_eq (h2 : (2 : K) ≠ 0)
    {x₁ x₂ : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ}
    (heq : quotientModFourSquareMap K h2 x₁ = quotientModFourSquareMap K h2 x₂) :
    localQuadDiscrExp K h2 (integerUnitSquareClassEquiv K x₁).1 =
      localQuadDiscrExp K h2 (integerUnitSquareClassEquiv K x₂).1 := by
  obtain ⟨u₁, rfl⟩ := QuotientGroup.mk_surjective x₁
  obtain ⟨u₂, rfl⟩ := QuotientGroup.mk_surjective x₂
  have hker : QuotientGroup.mk (u₁ * u₂⁻¹) ∈ (quotientModFourSquareMap K h2).ker := by
    rw [MonoidHom.mem_ker, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, heq,
      mul_inv_cancel]
  rw [mk_mem_ker_quotientModFourSquareMap_iff] at hker
  obtain ⟨c, hc⟩ :=
    exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect 2 h2 (u₁ * u₂⁻¹)
  rw [hker] at hc
  have hdef_eq : kummerDefect K 2 h2 u₁ = kummerDefect K 2 h2 u₂ := by
    rw [← kummerDefect_mul_pow h2 u₂ c]
    have hdiff : (u₁ : 𝒪[K]) - ((u₂ * c ^ 2 : 𝒪[K]ˣ) : 𝒪[K]) ∈
        𝓂[K] ^ (2 * natCastValuation K 2 h2) := by
      have hu₂_inv : (((u₂⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) * (u₂ : 𝒪[K]) = 1 := by
        exact_mod_cast Units.inv_mul u₂
      have hid : (u₁ : 𝒪[K]) - ((u₂ * c ^ 2 : 𝒪[K]ˣ) : 𝒪[K]) =
          (u₂ : 𝒪[K]) * (((u₁ * u₂⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) - (c : 𝒪[K]) ^ 2) := by
        push_cast at hu₂_inv ⊢
        linear_combination -(u₁ : 𝒪[K]) * hu₂_inv
      exact hid ▸ Ideal.mul_mem_left _ _ hc
    apply le_antisymm <;> rw [le_kummerDefect_iff h2]
    · obtain ⟨d, hd⟩ := exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect 2 h2 u₁
      have hle := kummerDefect_le 2 h2 u₁
      refine ⟨hle, d, ?_⟩
      simpa [sub_sub_sub_cancel_left] using Ideal.sub_mem _ hd
        (Ideal.pow_le_pow_right (by simpa using hle) hdiff)
    · obtain ⟨d, hd⟩ :=
        exists_unit_sub_pow_mem_maximalIdeal_pow_kummerDefect 2 h2 (u₂ * c ^ 2)
      have hle := kummerDefect_le 2 h2 (u₂ * c ^ 2)
      refine ⟨hle, d, ?_⟩
      simpa [sub_add_sub_cancel] using Ideal.add_mem _
        (Ideal.pow_le_pow_right (by simpa using hle) hdiff) hd
  simp only [coe_integerUnitSquareClassEquiv_mk]
  rcases lt_or_eq_of_le (by simpa using kummerDefect_le 2 h2 u₁ :
      kummerDefect K 2 h2 u₁ ≤ 2 * natCastValuation K 2 h2) with hlt | hs
  · rw [localQuadDiscrExp_integerUnit_of_kummerDefect_lt h2 hlt,
      localQuadDiscrExp_integerUnit_of_kummerDefect_lt h2 (hdef_eq ▸ hlt), hdef_eq]
  · rw [localQuadDiscrExp_integerUnit_of_kummerDefect_eq h2 hs,
      localQuadDiscrExp_integerUnit_of_kummerDefect_eq h2 (hdef_eq ▸ hs)]

/-- Descent of `localQuadDiscrExp` to `modFourSquareClassGroup K h2`. -/
@[expose] def localQuadDiscrExpModFour (h2 : (2 : K) ≠ 0)
    (h : modFourSquareClassGroup K h2) : ℕ :=
  localQuadDiscrExp K h2
    (integerUnitSquareClassEquiv K
      ((quotientModFourSquareMap_surjective_two_to_one K h2).1 h).choose).1

theorem localQuadDiscrExpModFour_def (h2 : (2 : K) ≠ 0) (h : modFourSquareClassGroup K h2) :
    localQuadDiscrExpModFour K h2 h =
      localQuadDiscrExp K h2
        (integerUnitSquareClassEquiv K
          ((quotientModFourSquareMap_surjective_two_to_one K h2).1 h).choose).1 := rfl

@[simp, grind =]
theorem localQuadDiscrExpModFour_quotientModFourSquareMap (h2 : (2 : K) ≠ 0)
    (x : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) :
    localQuadDiscrExpModFour K h2 (quotientModFourSquareMap K h2 x) =
      localQuadDiscrExp K h2 (integerUnitSquareClassEquiv K x).1 :=
  localQuadDiscrExp_eq_of_quotientModFourSquareMap_eq K h2
    ((quotientModFourSquareMap_surjective_two_to_one K h2).1
      (quotientModFourSquareMap K h2 x)).choose_spec

@[simp, grind =]
theorem localQuadDiscrExpModFour_one (h2 : (2 : K) ≠ 0) :
    localQuadDiscrExpModFour K h2 1 = 0 := by
  rw [← map_one (quotientModFourSquareMap K h2),
    localQuadDiscrExpModFour_quotientModFourSquareMap, map_one, OneMemClass.coe_one,
    localQuadDiscrExp_one]

theorem local_density_sum_localQuadDiscrExpModFour (h2 : (2 : K) ≠ 0)
    [Fintype (modFourSquareClassGroup K h2)] :
    (1 / 2 : ℝ) * (Nat.card 𝓀[K] : ℝ)⁻¹ ^ (2 * natCastValuation K 2 h2 + 1) +
      (1 / 2 : ℝ) *
        ((∑ h : modFourSquareClassGroup K h2,
            (Nat.card 𝓀[K] : ℝ)⁻¹ ^ localQuadDiscrExpModFour K h2 h) /
          Nat.card (modFourSquareClassGroup K h2)) =
      ((Nat.card 𝓀[K] : ℝ) + 1) /
        (2 * (Nat.card 𝓀[K] : ℝ) ^ (natCastValuation K 2 h2 + 1)) := by
  classical
  have : Finite (MultiplicativeSquareClassGroup K) := finite_multiplicativeSquareClassGroup K h2
  have : Finite (𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) :=
    Finite.of_equiv (unitSquareClasses K) (integerUnitSquareClassEquiv K).symm.toEquiv
  let instFinM : Fintype (MultiplicativeSquareClassGroup K) := Fintype.ofFinite _
  let instFinS : Fintype (unitSquareClasses K) := Fintype.ofFinite _
  let instFinU : Fintype (𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ) := Fintype.ofFinite _
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  set e : ℕ := natCastValuation K 2 h2
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hQ0 : q ^ e ≠ 0 := pow_ne_zero e hq0
  have havg := average_inv_pow_localQuadDiscrExp K h2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : MultiplicativeSquareClassGroup K ↦ x ∈ unitSquareClasses K)] at havg
  have hodd_val : ∀ x ∈ Finset.univ.filter
      (fun x : MultiplicativeSquareClassGroup K ↦ x ∉ unitSquareClasses K),
        q⁻¹ ^ localQuadDiscrExp K h2 x = q⁻¹ ^ (2 * e + 1) := by
    intro x hx
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
    have hodd : Odd (normalizedValuation K γ).toAdd := Int.not_even_iff_odd.mp
      ((mk_mem_unitSquareClasses_iff K γ).not.mp (Finset.mem_filter.mp hx).2)
    rw [(localQuadDiscrExp_of_odd h2 hodd).2]
  have hcard_even : (Finset.univ.filter
      (fun x : MultiplicativeSquareClassGroup K ↦ x ∈ unitSquareClasses K)).card =
        2 * Nat.card 𝓀[K] ^ e := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_unitSquareClasses K h2]
  have hcard_odd : (Finset.univ.filter
      (fun x : MultiplicativeSquareClassGroup K ↦ x ∉ unitSquareClasses K)).card =
        2 * Nat.card 𝓀[K] ^ e := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (MultiplicativeSquareClassGroup K))) (· ∈ unitSquareClasses K)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_squareClass h2,
      show natCastValuation K 2 h2 = e from rfl, hcard_even] at htot
    omega
  have hsum_odd : ∑ x ∈ Finset.univ.filter
      (fun x : MultiplicativeSquareClassGroup K ↦ x ∉ unitSquareClasses K),
        q⁻¹ ^ localQuadDiscrExp K h2 x = (2 * q ^ e) * q⁻¹ ^ (2 * e + 1) := by
    rw [Finset.sum_congr rfl hodd_val, Finset.sum_const, hcard_odd, nsmul_eq_mul]
    push_cast [q]
    rfl
  have hsum_even : ∑ x ∈ Finset.univ.filter
      (fun x : MultiplicativeSquareClassGroup K ↦ x ∈ unitSquareClasses K),
        q⁻¹ ^ localQuadDiscrExp K h2 x =
          2 * ∑ h : modFourSquareClassGroup K h2, q⁻¹ ^ localQuadDiscrExpModFour K h2 h := by
    rw [Finset.sum_subtype (p := (· ∈ unitSquareClasses K)) _ (fun x ↦ by simp),
      ← Equiv.sum_comp (integerUnitSquareClassEquiv K).toEquiv]
    have hdesc : ∑ u : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ,
        q⁻¹ ^ localQuadDiscrExp K h2 ((integerUnitSquareClassEquiv K).toEquiv u).1 =
      ∑ u : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ,
        q⁻¹ ^ localQuadDiscrExpModFour K h2 (quotientModFourSquareMap K h2 u) :=
      Fintype.sum_congr _ _ fun u ↦ by
        simp [← localQuadDiscrExpModFour_quotientModFourSquareMap]
    rw [hdesc, ← Finset.sum_fiberwise_of_maps_to
      (g := quotientModFourSquareMap K h2) (t := Finset.univ) (fun u _ ↦ Finset.mem_univ _)]
    have hfib : ∀ h ∈ (Finset.univ : Finset (modFourSquareClassGroup K h2)),
        ∑ u ∈ Finset.univ.filter (fun u ↦ quotientModFourSquareMap K h2 u = h),
          q⁻¹ ^ localQuadDiscrExpModFour K h2 (quotientModFourSquareMap K h2 u) =
            2 * q⁻¹ ^ localQuadDiscrExpModFour K h2 h := by
      intro h _
      have hcongr : ∀ u ∈ Finset.univ.filter (fun u ↦ quotientModFourSquareMap K h2 u = h),
          q⁻¹ ^ localQuadDiscrExpModFour K h2 (quotientModFourSquareMap K h2 u) =
            q⁻¹ ^ localQuadDiscrExpModFour K h2 h := fun u hu ↦ by
        rw [(Finset.mem_filter.mp hu).2]
      let instFinFib : Fintype {u : 𝒪[K]ˣ ⧸ Subgroup.square 𝒪[K]ˣ //
        quotientModFourSquareMap K h2 u = h} := Fintype.ofFinite _
      have hfcard :
          (Finset.univ.filter (fun u ↦ quotientModFourSquareMap K h2 u = h)).card = 2 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          (quotientModFourSquareMap_surjective_two_to_one K h2).2 h]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfcard, nsmul_eq_mul]
      norm_num
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  rw [hsum_even, hsum_odd] at havg
  have hcardK : (Nat.card (MultiplicativeSquareClassGroup K) : ℝ) = 4 * q ^ e := by
    rw [card_squareClass h2]; push_cast [q, e]; rfl
  have hcardH : (Nat.card (modFourSquareClassGroup K h2) : ℝ) = q ^ e := by
    rw [card_quotientModFour_squareClasses K h2]; push_cast [q, e]; rfl
  rw [hcardK] at havg
  rw [hcardH, ← havg]
  field_simp [hQ0]
  ring

/-- Local quadratic density identity summed over `modFourSquareClassGroup K h2`. -/
theorem finsum_local_density_localQuadDiscrExpModFour (h2 : (2 : K) ≠ 0) :
    (1 / 2 : ℝ) * (Nat.card 𝓀[K] : ℝ)⁻¹ ^ (2 * natCastValuation K 2 h2 + 1) +
      (1 / 2 : ℝ) *
        ((∑ᶠ h : modFourSquareClassGroup K h2,
            (Nat.card 𝓀[K] : ℝ)⁻¹ ^ localQuadDiscrExpModFour K h2 h) /
          Nat.card (modFourSquareClassGroup K h2)) =
      ((Nat.card 𝓀[K] : ℝ) + 1) /
        (2 * (Nat.card 𝓀[K] : ℝ) ^ (natCastValuation K 2 h2 + 1)) := by
  let instFin : Fintype (modFourSquareClassGroup K h2) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  exact local_density_sum_localQuadDiscrExpModFour K h2

end ModFourDescent

section ConcreteWitnesses

local instance instFactPrimeTwoQuadMass : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeQuadMass : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

instance instNontrivialMultiplicativeSquareClassGroupPadicThree :
    Nontrivial (MultiplicativeSquareClassGroup ℚ_[3]) := by
  have := finite_multiplicativeSquareClassGroup ℚ_[3] two_ne_zero
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [card_squareClass two_ne_zero, _root_.Padic.natCard_residueField,
    _root_.Padic.natCastValuation_two 3 (by decide)]
  norm_num

instance instNontrivialModFourSquareClassGroupPadicTwo :
    Nontrivial (modFourSquareClassGroup ℚ_[2] two_ne_zero) := by
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [card_quotientModFour_squareClasses ℚ_[2] two_ne_zero, _root_.Padic.natCard_residueField,
    _root_.Padic.natCastValuation_self 2]
  norm_num

theorem triadic_quadratic_power_class_mass_witness :
    Nat.card 𝓀[ℚ_[3]] = 3 ∧
      natCastValuation ℚ_[3] 2 two_ne_zero = 0 ∧
      Nat.card (modFourSquareClassGroup ℚ_[3] two_ne_zero) = 1 ∧
      (∑ᶠ x : MultiplicativeSquareClassGroup ℚ_[3],
        (3 : ℝ)⁻¹ ^ localQuadDiscrExp ℚ_[3] two_ne_zero x) = 8 / 3 ∧
      (∑ᶠ x : MultiplicativeSquareClassGroup ℚ_[3],
        (3 : ℝ)⁻¹ ^ localQuadDiscrExp ℚ_[3] two_ne_zero x) /
          Nat.card (MultiplicativeSquareClassGroup ℚ_[3]) = 2 / 3 ∧
      (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ 1 +
        (1 / 2 : ℝ) *
          ((∑ᶠ h : modFourSquareClassGroup ℚ_[3] two_ne_zero,
              (3 : ℝ)⁻¹ ^ localQuadDiscrExpModFour ℚ_[3] two_ne_zero h) /
            Nat.card (modFourSquareClassGroup ℚ_[3] two_ne_zero)) = 2 / 3 := by
  have hq : Nat.card 𝓀[ℚ_[3]] = 3 := _root_.Padic.natCard_residueField 3
  have he : natCastValuation ℚ_[3] 2 two_ne_zero = 0 :=
    _root_.Padic.natCastValuation_two 3 (by decide)
  refine ⟨hq, he, by rw [card_quotientModFour_squareClasses, hq, he, pow_zero], ?_, ?_, ?_⟩
  · have h := finsum_inv_pow_localQuadDiscrExp ℚ_[3] two_ne_zero
    rw [hq] at h
    norm_num at h ⊢
    exact h
  · have h := finsum_average_inv_pow_localQuadDiscrExp ℚ_[3] two_ne_zero
    rw [hq, he] at h
    norm_num at h ⊢
    exact h
  · have h := finsum_local_density_localQuadDiscrExpModFour ℚ_[3] two_ne_zero
    rw [hq, he] at h
    norm_num at h ⊢
    exact h

theorem dyadic_quadratic_power_class_mass_witness :
    Nat.card 𝓀[ℚ_[2]] = 2 ∧
      natCastValuation ℚ_[2] 2 two_ne_zero = 1 ∧
      Nat.card (modFourSquareClassGroup ℚ_[2] two_ne_zero) = 2 ∧
      (∑ᶠ x : MultiplicativeSquareClassGroup ℚ_[2],
        (2 : ℝ)⁻¹ ^ localQuadDiscrExp ℚ_[2] two_ne_zero x) = 3 ∧
      (∑ᶠ x : MultiplicativeSquareClassGroup ℚ_[2],
        (2 : ℝ)⁻¹ ^ localQuadDiscrExp ℚ_[2] two_ne_zero x) /
          Nat.card (MultiplicativeSquareClassGroup ℚ_[2]) = 3 / 8 ∧
      (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ 3 +
        (1 / 2 : ℝ) *
          ((∑ᶠ h : modFourSquareClassGroup ℚ_[2] two_ne_zero,
              (2 : ℝ)⁻¹ ^ localQuadDiscrExpModFour ℚ_[2] two_ne_zero h) /
            Nat.card (modFourSquareClassGroup ℚ_[2] two_ne_zero)) = 3 / 8 := by
  have hq : Nat.card 𝓀[ℚ_[2]] = 2 := _root_.Padic.natCard_residueField 2
  have he : natCastValuation ℚ_[2] 2 two_ne_zero = 1 :=
    _root_.Padic.natCastValuation_self 2
  refine ⟨hq, he, by rw [card_quotientModFour_squareClasses, hq, he, pow_one], ?_, ?_, ?_⟩
  · have h := finsum_inv_pow_localQuadDiscrExp ℚ_[2] two_ne_zero
    rw [hq] at h
    norm_num at h ⊢
    exact h
  · have h := finsum_average_inv_pow_localQuadDiscrExp ℚ_[2] two_ne_zero
    rw [hq, he] at h
    norm_num at h ⊢
    exact h
  · have h := finsum_local_density_localQuadDiscrExpModFour ℚ_[2] two_ne_zero
    rw [hq, he] at h
    norm_num at h ⊢
    exact h

end ConcreteWitnesses

end TauCeti
