module

public import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.BrauerArtin
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.RepresentationTheory.CharacterTable.Pairing

import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.BrauerArtin

import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.Analysis.Meromorphic.Continuation
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.DecompositionOrbits
import TauCeti.RepresentationTheory.Induction.Brauer.Induction

/-!
# Global Non-Abelian Artin `L`-Functions and Leading Laurent Coefficients

Construction (under standard Lean axioms) of `artinLFunction`, `artinLeadingCoeff`,
`artinFrobAvgPow`
/ `artinFrobAvg`,
and `artinLocalLog` / `artinLocalFactor` on top of `BrauerArtin` and `HeckeZeroExplicit`. -/

public noncomputable section
open Complex Filter IsDedekindDomain _root_.NumberField Set
open scoped BigOperators NumberField Pointwise Topology
namespace TauCeti.LFunctions

section LocalFrob
variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]
private def chosenPrimeOver (𝔭 : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 L) :=
  let h := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) 𝔭.asIdeal ⊥ (by simp)
  ⟨h.choose, h.choose_spec.2.1, fun hb ↦
    𝔭.ne_bot (by rw [← h.choose_spec.2.2, hb, Ideal.under_bot])⟩
omit [NumberField F] in
private instance chosenPrimeOver_liesOver (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (chosenPrimeOver F L 𝔭).asIdeal.LiesOver 𝔭.asIdeal :=
  ⟨(Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
    𝔭.asIdeal ⊥ (by simp)).choose_spec.2.2.symm⟩
private def chosenFrobLift (𝔭 : HeightOneSpectrum (𝓞 F)) : Gal(L/F) :=
  (NumberField.exists_isArithFrobAt F (chosenPrimeOver F L 𝔭).asIdeal
    (chosenPrimeOver F L 𝔭).ne_bot).choose
omit [NumberField F] in
private theorem chosenFrobLift_spec (𝔭 : HeightOneSpectrum (𝓞 F)) :
    IsArithFrobAt (𝓞 F) (chosenFrobLift F L 𝔭) (chosenPrimeOver F L 𝔭).asIdeal :=
  (NumberField.exists_isArithFrobAt F (chosenPrimeOver F L 𝔭).asIdeal
    (chosenPrimeOver F L 𝔭).ne_bot).choose_spec
private theorem tsum_pow_succ_div_succ_eq_neg_log {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' m : ℕ, w ^ (m + 1) / ((m : ℂ) + 1)) = -Complex.log (1 - w) := by
  have h := Complex.hasSum_taylorSeries_neg_log hw
  have h0 := h.summable.tsum_eq_zero_add; rw [h.tsum_eq] at h0; simpa using h0.symm
private theorem natCard_cast_ne_zero (α : Type*) [Finite α] [Nonempty α] :
    (Nat.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
private theorem one_div_finrank_pos (K : Type) [Field K] [NumberField K] :
    (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := by
  have : 0 < Module.finrank ℚ K := Module.finrank_pos; positivity
omit [NumberField F] [NumberField L] [IsGalois F L] in
private theorem mem_inertia_of_stabilizerHom_eq_one {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    {g : MulAction.stabilizer Gal(L/F) Q}
    (hg : let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
          let _ : Field (𝓞 F ⧸ Q.under (𝓞 F)) := Ideal.Quotient.field (Q.under (𝓞 F))
          Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 F)) Gal(L/F) g = 1) :
    g.1 ∈ Q.inertia Gal(L/F) := by
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let _ : Field (𝓞 F ⧸ Q.under (𝓞 F)) := Ideal.Quotient.field (Q.under (𝓞 F))
  rw [Ideal.mem_inertia]; intro x; rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have h1 := AlgEquiv.congr_fun hg (Ideal.Quotient.mk Q x)
  rwa [Ideal.Quotient.stabilizerHom_apply, AlgEquiv.one_apply] at h1
omit [IsGalois F L] in
private theorem frob_pow_inv_mul_mem_inertia {Q : Ideal (𝓞 L)} [Q.IsPrime] {φ₁ φ₂ : Gal(L/F)}
    (h₁ : IsArithFrobAt (𝓞 F) φ₁ Q) (h₂ : IsArithFrobAt (𝓞 F) φ₂ Q) (m : ℕ) :
    (φ₁ ^ m)⁻¹ * φ₂ ^ m ∈ Q.inertia Gal(L/F) := by
  have : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal h₁.ne_bot
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let _ : Field (𝓞 F ⧸ Q.under (𝓞 F)) := Ideal.Quotient.field (Q.under (𝓞 F))
  exact mem_inertia_of_stabilizerHom_eq_one F L
    (g := ((⟨φ₁, h₁.mem_stabilizer⟩ : MulAction.stabilizer Gal(L/F) Q) ^ m)⁻¹ *
      ⟨φ₂, h₂.mem_stabilizer⟩ ^ m)
    (by rw [map_mul, map_inv, map_pow, map_pow,
      Ideal.stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic Q h₁,
      Ideal.stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic Q h₂, inv_mul_cancel])
private theorem sum_comp_of_surjective {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (π : G →* H) (hπ : Function.Surjective π) (f : H → ℂ) :
    (∑ g : G, f (π g)) = (Nat.card π.ker : ℂ) * ∑ h : H, f h := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
    (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_; obtain ⟨g₀, rfl⟩ := hπ h
  have hcard : (Finset.univ.filter fun g : G ↦ π g = π g₀).card = Nat.card π.ker := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_bij (fun g hg ↦ ⟨g₀⁻¹ * g, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp hg).2, inv_mul_cancel]⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ mul_left_cancel (congrArg Subtype.val h))
      (fun k _ ↦ ⟨g₀ * k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, MonoidHom.mem_ker.mp k.2, mul_one]⟩, by ext; simp⟩)
  rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2],
    Finset.sum_const, nsmul_eq_mul, hcard]
private theorem avg_comp_of_surjective {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (π : G →* H) (hπ : Function.Surjective π) (f : H → ℂ) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, f (π g) = (Nat.card H : ℂ)⁻¹ * ∑ h : H, f h := by
  have hcard : (Nat.card G : ℂ) = (Nat.card π.ker : ℂ) * (Nat.card H : ℂ) := by
    simpa [← Nat.card_eq_fintype_card] using sum_comp_of_surjective π hπ (fun _ ↦ (1 : ℂ))
  rw [sum_comp_of_surjective π hπ f, hcard, mul_inv, mul_comm _ (Nat.card H : ℂ)⁻¹, mul_assoc,
    inv_mul_cancel_left₀ (natCard_cast_ne_zero π.ker)]
/-- Inertia-averaged `m`-th Frobenius trace `(|I_Q| : ℂ)⁻¹ * ∑ j : I_Q, χ (φ ^ m * j)`. -/
def artinFrobAvgPow (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) : ℂ :=
  let _ : Fintype ((chosenPrimeOver F L 𝔭).asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
  (Nat.card ((chosenPrimeOver F L 𝔭).asIdeal.inertia Gal(L/F)) : ℂ)⁻¹ *
    ∑ j : (chosenPrimeOver F L 𝔭).asIdeal.inertia Gal(L/F), χ ((chosenFrobLift F L 𝔭) ^ m * j.1)
/-- Inertia-averaged Frobenius trace `artinFrobAvgPow F L χ 𝔭 1`. -/
def artinFrobAvg (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) : ℂ := artinFrobAvgPow F L χ 𝔭 1
@[simp] theorem artinFrobAvg_def (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    artinFrobAvg F L χ 𝔭 = artinFrobAvgPow F L χ 𝔭 1 := (rfl)
/-- Well-definedness of `artinFrobAvgPow`: independent of `Q ∣ 𝔭` and lift `φ`. -/
theorem artinFrobAvgPow_eq_of_isArithFrobAt {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ Gal(L/F)) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (Q : HeightOneSpectrum (𝓞 L)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    {φ : Gal(L/F)} (hφ : IsArithFrobAt (𝓞 F) φ Q.asIdeal) (m : ℕ) :
    let _ : Fintype (Q.asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
    artinFrobAvgPow F L χ 𝔭 m = (Nat.card (Q.asIdeal.inertia Gal(L/F)) : ℂ)⁻¹ *
      ∑ j : Q.asIdeal.inertia Gal(L/F), χ (φ ^ m * j.1) := by
  let Q₀ := chosenPrimeOver F L 𝔭; let φ₀ := chosenFrobLift F L 𝔭
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : Q₀.asIdeal.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q₀.asIdeal 𝔭.asIdeal
  have : Q.asIdeal.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q.asIdeal 𝔭.asIdeal
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup 𝔭.asIdeal Q₀.asIdeal Q.asIdeal Gal(L/F)
  let eConj : Q₀.asIdeal.inertia Gal(L/F) ≃ Q.asIdeal.inertia Gal(L/F) :=
    { toFun := fun j ↦ ⟨τ * j.1 * τ⁻¹, by
        rw [← hτ, Ideal.mem_inertia_pointwise_smul_iff]; simp [mul_assoc, j.2]⟩,
      invFun := fun ⟨g, hg⟩ ↦ ⟨τ⁻¹ * g * τ, Ideal.mem_inertia_pointwise_smul_iff.mp (hτ ▸ hg)⟩,
      left_inv := fun j ↦ by ext; simp [mul_assoc], right_inv := fun j ↦ by ext; simp [mul_assoc] }
  let eShift : Equiv.Perm (Q.asIdeal.inertia Gal(L/F)) := Equiv.mulLeft
    ⟨(φ ^ m)⁻¹ * (τ * φ₀ * τ⁻¹) ^ m,
      frob_pow_inv_mul_mem_inertia F L hφ (hτ ▸ (chosenFrobLift_spec F L 𝔭).conj τ) m⟩
  let _ : Fintype (Q₀.asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
  let _ : Fintype (Q.asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
  dsimp only [artinFrobAvgPow]; rw [Nat.card_congr eConj]; congr 1
  refine Fintype.sum_equiv (eConj.trans eShift) _ _ fun j ↦ ?_
  change χ (φ₀ ^ m * j.1) = _; rw [← (TauCeti.ClassFunction.mem_iff.mp hχ) (φ₀ ^ m * j.1) τ]
  congr 1; change τ * (φ₀ ^ m * j.1) * τ⁻¹ =
    φ ^ m * (((φ ^ m)⁻¹ * (τ * φ₀ * τ⁻¹) ^ m) * (τ * j.1 * τ⁻¹)); rw [conj_pow]; group
/-- At an unramified prime `𝔭`, `artinFrobAvg F L χ 𝔭 = χ σ` for Frobenius `σ`. -/
theorem artinFrobAvg_eq_apply_of_notMem_ramifiedPrimes {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ Gal(L/F)) {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes F L) (Q : HeightOneSpectrum (𝓞 L))
    [Q.asIdeal.LiesOver 𝔭.asIdeal] {σ : Gal(L/F)} (hσ : IsArithFrobAt (𝓞 F) σ Q.asIdeal) :
    artinFrobAvg F L χ 𝔭 = χ σ := by
  have hbot := (Ideal.isUnramifiedAt_iff_inertia_eq_bot Q.asIdeal).mp
    (by rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at h𝔭; exact h𝔭 Q.asIdeal)
  have heq := artinFrobAvgPow_eq_of_isArithFrobAt F L hχ (𝔭 := 𝔭) Q hσ 1
  let _ : Unique (Q.asIdeal.inertia Gal(L/F)) :=
    ⟨⟨1⟩, fun j ↦ Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ j.2))⟩
  dsimp only at heq; rw [artinFrobAvg_def, heq]
  simp only [Nat.card_unique, Nat.cast_one, inv_one, one_mul, pow_one, Fintype.sum_unique]
  change χ (σ * 1) = χ σ; rw [mul_one]
@[simp] theorem artinFrobAvgPow_zero (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    artinFrobAvgPow F L 0 𝔭 m = 0 := by simp [artinFrobAvgPow]
@[simp] theorem artinFrobAvgPow_one (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    artinFrobAvgPow F L (fun _ ↦ 1) 𝔭 m = 1 := by
  let _ : Fintype ((chosenPrimeOver F L 𝔭).asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
  simp only [artinFrobAvgPow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]; exact inv_mul_cancel₀ (natCard_cast_ne_zero _)
theorem artinFrobAvgPow_add (χ₁ χ₂ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    artinFrobAvgPow F L (χ₁ + χ₂) 𝔭 m =
      artinFrobAvgPow F L χ₁ 𝔭 m + artinFrobAvgPow F L χ₂ 𝔭 m := by
  simp [artinFrobAvgPow, Finset.sum_add_distrib, mul_add]
theorem artinFrobAvgPow_smul (a : ℂ) (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    artinFrobAvgPow F L (a • χ) 𝔭 m = a * artinFrobAvgPow F L χ 𝔭 m := by
  simp only [artinFrobAvgPow, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
/-- Uniform bound: if `‖χ g‖ ≤ M` for all `g`, then `‖artinFrobAvgPow F L χ 𝔭 m‖ ≤ M`. -/
theorem norm_artinFrobAvgPow_le {χ : Gal(L/F) → ℂ} {M : ℝ} (hM : ∀ g, ‖χ g‖ ≤ M)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) : ‖artinFrobAvgPow F L χ 𝔭 m‖ ≤ M := by
  let _ : Fintype ((chosenPrimeOver F L 𝔭).asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
  dsimp only [artinFrobAvgPow]; rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ hM _))
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
/-- Local logarithmic Artin Euler factor `log L_𝔭(s, χ)`. -/
def artinLocalLog (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  ∑' m : ℕ, artinFrobAvgPow F L χ 𝔭 (m + 1) / ((m : ℂ) + 1) *
    ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1)
theorem artinLocalLog_def (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    artinLocalLog F L χ 𝔭 s = ∑' m : ℕ, artinFrobAvgPow F L χ 𝔭 (m + 1) /
      ((m : ℂ) + 1) * ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := (rfl)
/-- Local Artin Euler factor `L_𝔭(s, χ) = exp (artinLocalLog F L χ 𝔭 s)`. -/
def artinLocalFactor (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  Complex.exp (artinLocalLog F L χ 𝔭 s)
theorem artinLocalFactor_def (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    artinLocalFactor F L χ 𝔭 s = Complex.exp (artinLocalLog F L χ 𝔭 s) := (rfl)
theorem artinLocalFactor_ne_zero (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    artinLocalFactor F L χ 𝔭 s ≠ 0 := Complex.exp_ne_zero _
private theorem one_le_norm_natCast_add_one (n : ℕ) : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
  rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  exact_mod_cast Nat.succ_pos n
theorem summable_artinLocalLog_term (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F))
    {s : ℂ} (hs : 0 < s.re) : Summable fun m : ℕ ↦ artinFrobAvgPow F L χ 𝔭 (m + 1) /
      ((m : ℂ) + 1) * ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
  let _ : Fintype Gal(L/F) := Fintype.ofFinite _
  let M : ℝ := (Finset.univ : Finset Gal(L/F)).sup' Finset.univ_nonempty (fun g ↦ ‖χ g‖)
  have hM : ∀ g, ‖χ g‖ ≤ M := fun g ↦ Finset.le_sup' (fun g ↦ ‖χ g‖) (Finset.mem_univ g)
  have hr := norm_absNorm_cpow_neg_lt_one 𝔭 hs
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left M).of_norm_bounded fun m ↦ ?_
  rw [norm_mul, norm_div, norm_pow]
  exact (mul_le_mul_of_nonneg_right ((div_le_self (norm_nonneg _)
      (one_le_norm_natCast_add_one m)).trans (norm_artinFrobAvgPow_le F L hM 𝔭 (m + 1)))
      (pow_nonneg (norm_nonneg _) _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hr.le (Nat.le_succ m))
      ((norm_nonneg _).trans (hM 1)))
/-- Quadratic tail estimate at `s = 1`. -/
theorem norm_artinLocalLog_sub_div_le {χ : Gal(L/F) → ℂ} {M : ℝ} (hM : ∀ g, ‖χ g‖ ≤ M)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : ‖artinLocalLog F L χ 𝔭 1 -
      artinFrobAvg F L χ 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ)‖ ≤
      2 * M / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hN2 : (2 : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have hsum := summable_artinLocalLog_term F L χ 𝔭 (s := 1) (by norm_num)
  rw [artinLocalLog_def, hsum.tsum_eq_zero_add, show artinFrobAvgPow F L χ 𝔭 1 /
      (((0 : ℕ) : ℂ) + 1) * ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(1 : ℂ))) ^ 1 =
      artinFrobAvg F L χ 𝔭 / (Ideal.absNorm 𝔭.asIdeal : ℂ) by
        rw [Complex.cpow_neg_one]; simp [div_eq_mul_inv], add_sub_cancel_left]
  set r : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ)⁻¹; have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_le : r ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hN2
  have hterm (m : ℕ) : ‖artinFrobAvgPow F L χ 𝔭 (m + 2) / (((m + 1 : ℕ) : ℂ) + 1) *
      ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(1 : ℂ))) ^ (m + 2)‖ ≤ (M * r ^ 2) * r ^ m := by
    rw [Complex.cpow_neg_one, norm_mul, norm_div, norm_pow, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right ((div_le_self (norm_nonneg _)
      (one_le_norm_natCast_add_one (m + 1))).trans (norm_artinFrobAvgPow_le F L hM 𝔭 (m + 2)))
      (pow_nonneg hr_pos.le _)).trans (by rw [pow_add]; ring_nf; rfl)
  calc _ ≤ ∑' m : ℕ, (M * r ^ 2) * r ^ m :=
        (norm_tsum_le_tsum_norm (hsum.comp_injective Nat.succ_injective).norm).trans
          (Summable.tsum_le_tsum hterm (hsum.comp_injective Nat.succ_injective).norm
            ((summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left (M * r ^ 2)))
    _ = (M * r ^ 2) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (by linarith)]
    _ ≤ (M * r ^ 2) * 2 := by
        gcongr; simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
          (by linarith : 1 / 2 ≤ 1 - r)
    _ = 2 * M / (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ 2 := by simp [r, div_eq_mul_inv]; ring
@[simp] theorem artinLocalLog_zero (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    artinLocalLog F L 0 𝔭 s = 0 := by simp [artinLocalLog]
theorem artinLocalLog_add (χ₁ χ₂ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F))
    {s : ℂ} (hs : 0 < s.re) : artinLocalLog F L (χ₁ + χ₂) 𝔭 s =
      artinLocalLog F L χ₁ 𝔭 s + artinLocalLog F L χ₂ 𝔭 s := by
  simp only [artinLocalLog, artinFrobAvgPow_add, add_div, add_mul]
  exact (summable_artinLocalLog_term F L χ₁ 𝔭 hs).tsum_add
    (summable_artinLocalLog_term F L χ₂ 𝔭 hs)
theorem artinLocalLog_smul (a : ℂ) (χ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    artinLocalLog F L (a • χ) 𝔭 s = a * artinLocalLog F L χ 𝔭 s := by
  simp only [artinLocalLog, artinFrobAvgPow_smul, mul_div_assoc, mul_assoc, tsum_mul_left]
private theorem artinLocalLog_finsetSum {ι : Type*} (t : Finset ι) (f : ι → Gal(L/F) → ℂ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) {s : ℂ} (hs : 0 < s.re) :
    artinLocalLog F L (∑ i ∈ t, f i) 𝔭 s = ∑ i ∈ t, artinLocalLog F L (f i) 𝔭 s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, artinLocalLog_add F L _ _ 𝔭 hs, ih]
@[simp] theorem artinLocalFactor_zero (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    artinLocalFactor F L 0 𝔭 s = 1 := by simp [artinLocalFactor]
theorem artinLocalFactor_add (χ₁ χ₂ : Gal(L/F) → ℂ) (𝔭 : HeightOneSpectrum (𝓞 F))
    {s : ℂ} (hs : 0 < s.re) : artinLocalFactor F L (χ₁ + χ₂) 𝔭 s =
      artinLocalFactor F L χ₁ 𝔭 s * artinLocalFactor F L χ₂ 𝔭 s := by
  simp [artinLocalFactor, artinLocalLog_add F L χ₁ χ₂ 𝔭 hs, Complex.exp_add]
private theorem map_inertia_restrictNormalHom (N : Subgroup Gal(L/F)) [N.Normal]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    let _ : IsScalarTower F (IntermediateField.fixedField N) L :=
      (IntermediateField.fixedField N).isScalarTower_mid'
    let _ : IsGalois F (IntermediateField.fixedField N) := IsGalois.of_fixedField_normal_subgroup N
    (Q.inertia Gal(L/F)).map (AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) =
      (Q.under (𝓞 ↥(IntermediateField.fixedField N))).inertia
        Gal(IntermediateField.fixedField N/F) := by
  let E := IntermediateField.fixedField N; let _ : IsScalarTower F E L := E.isScalarTower_mid'
  let _ : IsGalois F E := IsGalois.of_fixedField_normal_subgroup N
  let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := L) E
  have hle : (Q.inertia Gal(L/F)).map π ≤ (Q.under (𝓞 E)).inertia Gal(E/F) := by
    rintro _ ⟨j, hj, rfl⟩; rw [Ideal.mem_inertia]; intro x
    rw [Ideal.under_def, Ideal.mem_comap, map_sub,
      show algebraMap (𝓞 E) (𝓞 L) (π j • x) = j • algebraMap (𝓞 E) (𝓞 L) x from
        Subtype.ext (AlgEquiv.restrictNormal_commutes j E x.1)]
    exact Ideal.mem_inertia.mp hj (algebraMap (𝓞 E) (𝓞 L) x)
  let πI : Q.inertia Gal(L/F) →* (Q.inertia Gal(L/F)).map π :=
    (π.comp (Q.inertia Gal(L/F)).subtype).codRestrict _ fun j ↦ ⟨j.1, j.2, rfl⟩
  have hker_card : Nat.card πI.ker = Nat.card (Q.inertia Gal(L/F) ⊓ N : Subgroup Gal(L/F)) :=
    Nat.card_congr
      { toFun := fun j ↦ ⟨j.1.1, Subgroup.mem_inf.mpr ⟨j.1.2, by
          rw [← IntermediateField.fixingSubgroup_fixedField N]; intro ⟨y, hy⟩
          have h1 : π j.1.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp j.2)
          simpa [π, AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormal_commutes] using
            congrArg (algebraMap E L) (AlgEquiv.congr_fun h1 ⟨y, hy⟩)⟩⟩,
        invFun := fun j ↦ ⟨⟨j.1, (Subgroup.mem_inf.mp j.2).1⟩,
          MonoidHom.mem_ker.mpr (Subtype.ext (AlgEquiv.ext fun ⟨y, hy⟩ ↦ Subtype.ext <| by
            have hN : j.1 ∈ E.fixingSubgroup := by
              rw [IntermediateField.fixingSubgroup_fixedField]; exact (Subgroup.mem_inf.mp j.2).2
            exact (AlgEquiv.restrictNormal_commutes j.1 E ⟨y, hy⟩).trans (hN ⟨y, hy⟩)))⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup πI.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πI
    (fun ⟨_, j, hj, h⟩ ↦ ⟨⟨j, hj⟩, Subtype.ext h⟩)).toEquiv, hker_card] at hlag
  have hram := Ideal.ramificationIdx_under_fixedField_mul_card_inf (K := F) (L := L) Q N
  rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) Gal(L/F) Q,
    ← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) Gal(E/F) (Q.under (𝓞 E))] at hram
  exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp (Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (Q.inertia Gal(L/F) ⊓ N : Subgroup _)))
      (by rw [← hlag, hram]))))
/-- Inflation invariance of `artinFrobAvgPow` at every prime (ramified or unramified). -/
theorem artinFrobAvgPow_inflate (N : Subgroup Gal(L/F)) [N.Normal]
    {χ : Gal(IntermediateField.fixedField N/F) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ Gal(IntermediateField.fixedField N/F))
    (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    artinFrobAvgPow F L (χ ∘ AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) 𝔭 m =
      artinFrobAvgPow F (IntermediateField.fixedField N) χ 𝔭 m := by
  let E := IntermediateField.fixedField N; let _ : IsScalarTower F E L := E.isScalarTower_mid'
  let _ : IsGalois F E := IsGalois.of_fixedField_normal_subgroup N
  let Q := chosenPrimeOver F L 𝔭; let φ := chosenFrobLift F L 𝔭
  let QE : HeightOneSpectrum (𝓞 E) :=
    ⟨Q.asIdeal.under (𝓞 E), inferInstance, Ideal.under_ne_bot _ Q.ne_bot⟩
  have : QE.asIdeal.LiesOver 𝔭.asIdeal := ⟨by
    simp only [QE, Ideal.under_under]; exact (chosenPrimeOver_liesOver F L 𝔭).over⟩
  have hres := artinFrobAvgPow_eq_of_isArithFrobAt F E hχ (𝔭 := 𝔭) QE
    (chosenFrobLift_spec F L 𝔭).restrictNormal m
  have hmap : (Q.asIdeal.inertia Gal(L/F)).map (AlgEquiv.restrictNormalHom E) =
      QE.asIdeal.inertia Gal(E/F) := map_inertia_restrictNormalHom F L N Q.asIdeal
  let πI : Q.asIdeal.inertia Gal(L/F) →* QE.asIdeal.inertia Gal(E/F) :=
    { toFun := fun j ↦ ⟨AlgEquiv.restrictNormalHom E j.1, hmap ▸ ⟨j.1, j.2, rfl⟩⟩,
      map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp }
  let _ : Fintype (Q.asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
  let _ : Fintype (QE.asIdeal.inertia Gal(E/F)) := Fintype.ofFinite _
  dsimp only at hres; rw [hres]; dsimp only [artinFrobAvgPow]
  rw [show ∑ j : Q.asIdeal.inertia Gal(L/F), (χ ∘ AlgEquiv.restrictNormalHom E) (φ ^ m * j.1) =
      ∑ j : Q.asIdeal.inertia Gal(L/F), χ ((φ.restrictNormal E) ^ m * (πI j).1) from
    Finset.sum_congr rfl fun j _ ↦ by simp only [Function.comp_apply, map_mul, map_pow, πI]; rfl]
  exact avg_comp_of_surjective πI (fun k ↦ by
    obtain ⟨j, hj, h⟩ := Subgroup.mem_map.mp (hmap.symm.le k.2); exact ⟨⟨j, hj⟩, Subtype.ext h⟩)
    (fun k : QE.asIdeal.inertia Gal(E/F) ↦ χ ((φ.restrictNormal E) ^ m * k.1))
/-- Inflation invariance of `artinLocalLog`. -/
theorem artinLocalLog_inflate (N : Subgroup Gal(L/F)) [N.Normal]
    {χ : Gal(IntermediateField.fixedField N/F) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ Gal(IntermediateField.fixedField N/F))
    (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    artinLocalLog F L (χ ∘ AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) 𝔭 s =
      artinLocalLog F (IntermediateField.fixedField N) χ 𝔭 s := by
  simp only [artinLocalLog, artinFrobAvgPow_inflate F L N hχ]
/-- Ideal weight attached to `(H, ψ)` over the fixed field `L^H`. -/
def subCharWeight' (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) :
    Ideal (𝓞 ↥(IntermediateField.fixedField H)) → ℂ := subCharWeight F L H ψ
private theorem inertia_subCharField_le_ker_iff (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ)
    {Q : Ideal (𝓞 L)} [Q.IsPrime] :
    (Q.under (𝓞 ↥(subCharField F L H ψ))).inertia
        Gal(↥(subCharField F L H ψ)/↥(IntermediateField.fixedField H)) ≤
      (subCharDescend F L H ψ).ker ↔ Q.inertia Gal(L/F) ⊓ H ≤ ψ.ker.map H.subtype := by
  let _ : IsScalarTower F (IntermediateField.fixedField H) L :=
    (IntermediateField.fixedField H).isScalarTower_mid'
  let _ : IsScalarTower (IntermediateField.fixedField H) (subCharField F L H ψ) L :=
    (subCharField F L H ψ).isScalarTower_mid'
  have hmap : (Q.inertia Gal(L/↥(IntermediateField.fixedField H))).map
      (AlgEquiv.restrictNormalHom (subCharField F L H ψ)) =
      (Q.under (𝓞 ↥(subCharField F L H ψ))).inertia
        Gal(↥(subCharField F L H ψ)/↥(IntermediateField.fixedField H)) :=
    map_inertia_restrictNormalHom (IntermediateField.fixedField H) L (subCharLift F L H ψ).ker Q
  rw [← hmap, Subgroup.map_le_iff_le_comap]; constructor
  · intro hle g hg; obtain ⟨hgI, hgH⟩ := Subgroup.mem_inf.mp hg
    have hker := Subgroup.mem_comap.mp (hle (Ideal.mem_inertia.mpr fun x ↦
      Ideal.mem_inertia.mp hgI x : IntermediateField.subgroupEquivAlgEquiv H ⟨g, hgH⟩ ∈ _))
    rw [MonoidHom.mem_ker, subCharDescend_restrictNormalHom, subCharLift, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hker; exact ⟨⟨g, hgH⟩, hker, rfl⟩
  · intro hle τ hτI; rw [Subgroup.mem_comap, MonoidHom.mem_ker, subCharDescend_restrictNormalHom]
    have hgH : τ.restrictScalars F ∈ H :=
      (le_of_eq (IntermediateField.fixingSubgroup_fixedField H)) fun y ↦ τ.commutes y
    rcases hle (Subgroup.mem_inf.mpr ⟨Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp hτI x,
      hgH⟩) with ⟨⟨k, hkH⟩, hkψ, hkg⟩
    rw [subCharLift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, show
      (IntermediateField.subgroupEquivAlgEquiv H).symm τ = ⟨k, hkH⟩ from Subtype.ext hkg.symm]
    exact hkψ
omit [IsGalois F L] in
private theorem pow_frob_inv_mul_lift_mem_inertia (H : Subgroup Gal(L/F))
    {Q : Ideal (𝓞 L)} [Q.IsPrime] {φ : Gal(L/F)} (hφ : IsArithFrobAt (𝓞 F) φ Q)
    {τ : Gal(L/↥(IntermediateField.fixedField H))}
    (hτ : IsArithFrobAt (𝓞 ↥(IntermediateField.fixedField H)) τ Q) (r : ℕ) :
    (φ ^ ((Q.under (𝓞 ↥(IntermediateField.fixedField H))).inertiaDeg (𝓞 F) * r))⁻¹ *
      (τ.restrictScalars F) ^ r ∈ Q.inertia Gal(L/F) := by
  let _ : IsScalarTower F (IntermediateField.fixedField H) L :=
    (IntermediateField.fixedField H).isScalarTower_mid'
  let 𝔮 := Q.under (𝓞 ↥(IntermediateField.fixedField H)); let f := 𝔮.inertiaDeg (𝓞 F)
  have : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hφ.ne_bot
  have : 𝔮.IsMaximal := (inferInstance : 𝔮.IsPrime).isMaximal (Ideal.under_ne_bot _ hφ.ne_bot)
  have : (Q.under (𝓞 F)).IsMaximal :=
    (inferInstance : (Q.under (𝓞 F)).IsPrime).isMaximal (Ideal.under_ne_bot _ hφ.ne_bot)
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let _ : Field (𝓞 ↥(IntermediateField.fixedField H) ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  let _ : Field (𝓞 F ⧸ Q.under (𝓞 F)) := Ideal.Quotient.field (Q.under (𝓞 F))
  have hSτ : τ.restrictScalars F ∈ MulAction.stabilizer Gal(L/F) Q :=
    MulAction.mem_stabilizer_iff.mpr (MulAction.mem_stabilizer_iff.mp hτ.mem_stabilizer)
  have hcard : Nat.card (𝓞 ↥(IntermediateField.fixedField H) ⧸ 𝔮) =
      Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ^ f := by
    have : 𝔮.LiesOver (Q.under (𝓞 F)) := ⟨(Ideal.under_under Q).symm⟩
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, f] using
      (Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 F)) 𝔮).symm
  let sφf : MulAction.stabilizer Gal(L/F) Q := ⟨φ, hφ.mem_stabilizer⟩ ^ f
  have hstab_eq : Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 F)) Gal(L/F) sφf =
      Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 F)) Gal(L/F) ⟨τ.restrictScalars F, hSτ⟩ := by
    ext x; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hLHS : Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 F)) Gal(L/F) sφf
        (Ideal.Quotient.mk Q x) =
        (Ideal.Quotient.mk Q x) ^ (Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ^ f) := by
      dsimp only [sφf]; rw [map_pow]; induction f with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ, pow_mul, ← map_pow]
        simpa [MulAction.subgroup_smul_def, MulSemiringAction.toAlgHom_apply, pow_mul] using
          (Ideal.Quotient.stabilizerHom_apply Q (Q.under (𝓞 F)) Gal(L/F)
            ⟨φ, hφ.mem_stabilizer⟩ (x ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ^ k)).trans (hφ.mk_apply _)
    rw [hLHS, Ideal.Quotient.stabilizerHom_apply, ← hcard]; exact (hτ.mk_apply x).symm
  have hmem := mem_inertia_of_stabilizerHom_eq_one F L
    (g := (sφf ^ r)⁻¹ * ⟨τ.restrictScalars F, hSτ⟩ ^ r)
    (by rw [map_mul, map_inv, map_pow, hstab_eq, map_pow, inv_mul_cancel])
  simpa only [sφf, f, 𝔮, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, ← pow_mul]
    using hmem
omit [IsGalois F L] in
private theorem inertiaDeg_dvd_of_frob_pow_mul_inertia_mem (H : Subgroup Gal(L/F))
    {Q : Ideal (𝓞 L)} [Q.IsPrime] {φ : Gal(L/F)} (hφ : IsArithFrobAt (𝓞 F) φ Q)
    {m : ℕ} {j : Gal(L/F)} (hjI : j ∈ Q.inertia Gal(L/F)) (hmem : φ ^ m * j ∈ H) :
    (Q.under (𝓞 ↥(IntermediateField.fixedField H))).inertiaDeg (𝓞 F) ∣ m := by
  let _ : IsScalarTower F (IntermediateField.fixedField H) L :=
    (IntermediateField.fixedField H).isScalarTower_mid'
  let 𝔮 := Q.under (𝓞 ↥(IntermediateField.fixedField H)); let f := 𝔮.inertiaDeg (𝓞 F)
  have : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hφ.ne_bot
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let _ : Field (𝓞 F ⧸ Q.under (𝓞 F)) := Ideal.Quotient.field (Q.under (𝓞 F))
  let D := MulAction.stabilizer Gal(L/F) Q
  let π := Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 F)) Gal(L/F)
  let g := π ⟨φ, hφ.mem_stabilizer⟩; let K := (H.comap D.subtype).map π
  have hI_ker (b : Gal(L/F)) (hb : b ∈ Q.inertia Gal(L/F)) :
      π ⟨b, Q.inertia_le_stabilizer hb⟩ = 1 := by
    ext x; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.stabilizerHom_apply, AlgEquiv.one_apply, Ideal.Quotient.eq]
    exact Ideal.mem_inertia.mp hb x
  have hgmK : g ^ m ∈ K := ⟨⟨φ ^ m * j, D.mul_mem (D.pow_mem hφ.mem_stabilizer m)
      (Q.inertia_le_stabilizer hjI)⟩, hmem, by
    change π (⟨φ, hφ.mem_stabilizer⟩ ^ m * ⟨j, Q.inertia_le_stabilizer hjI⟩) = g ^ m
    rw [map_mul, map_pow, hI_ker j hjI, mul_one]⟩
  have hKle : K ≤ Subgroup.zpowers g := by
    rintro _ ⟨d, _, rfl⟩
    have hsup : Subgroup.zpowers φ ⊔ Q.inertia Gal(L/F) ≤
        ((Subgroup.zpowers g).comap π).map D.subtype :=
      sup_le (Subgroup.zpowers_le.mpr ⟨⟨φ, hφ.mem_stabilizer⟩, Subgroup.mem_zpowers g, rfl⟩)
        fun b hb ↦ ⟨⟨b, Q.inertia_le_stabilizer hb⟩,
          Subgroup.mem_comap.mpr (by rw [hI_ker b hb]; exact Subgroup.one_mem _), rfl⟩
    rw [Ideal.zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt Q hφ] at hsup
    rcases hsup d.2 with ⟨d', hd', hdd'⟩; exact (Subtype.ext hdd'.symm : d = d') ▸ hd'
  have hcard_K : Nat.card K * Nat.card (Q.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)) =
      Nat.card (D ⊓ H : Subgroup Gal(L/F)) := by
    let ψK : (D ⊓ H : Subgroup Gal(L/F)) →* K :=
      (π.comp (Subgroup.inclusion inf_le_left)).codRestrict K
        fun x ↦ ⟨⟨x.1, (Subgroup.mem_inf.mp x.2).1⟩, (Subgroup.mem_inf.mp x.2).2, rfl⟩
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ψK.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψK fun ⟨_, d, hdH, h⟩ ↦
        ⟨⟨d.1, Subgroup.mem_inf.mpr ⟨d.2, hdH⟩⟩, Subtype.ext h⟩).toEquiv,
      Nat.card_congr (show ψK.ker ≃ (Q.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)) from
        { toFun := fun x ↦ ⟨x.1.1, Subgroup.mem_inf.mpr ⟨mem_inertia_of_stabilizerHom_eq_one
            F L (g := ⟨x.1.1, (Subgroup.mem_inf.mp x.1.2).1⟩)
            (congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)), (Subgroup.mem_inf.mp x.1.2).2⟩⟩,
          invFun := fun x ↦ ⟨⟨x.1, Subgroup.mem_inf.mpr ⟨Q.inertia_le_stabilizer
            (Subgroup.mem_inf.mp x.2).1, (Subgroup.mem_inf.mp x.2).2⟩⟩,
            MonoidHom.mem_ker.mpr (Subtype.ext (hI_ker x.1 (Subgroup.mem_inf.mp x.2).1))⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })] at hlag; exact hlag.symm
  have hrel : K.relIndex (Subgroup.zpowers g) = f := by
    have hcard_z : K.relIndex (Subgroup.zpowers g) * Nat.card K = Q.inertiaDeg (𝓞 F) := by
      have h := Subgroup.relIndex_inf_mul_relIndex ⊥ K (Subgroup.zpowers g)
      simp only [Subgroup.relIndex_bot_left, bot_inf_eq, inf_eq_left.mpr hKle,
        Nat.card_zpowers] at h
      rw [mul_comm, h]; exact Ideal.orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q hφ
    have hpos : 0 < 𝔮.ramificationIdx (𝓞 F) * Nat.card K *
        Nat.card (Q.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)) :=
      mul_pos (mul_pos (Ideal.ramificationIdx_pos (R := 𝓞 F) (q := 𝔮)) Nat.card_pos) Nat.card_pos
    have heq1 : 𝔮.ramificationIdx (𝓞 F) * f * (Nat.card K *
        Nat.card (Q.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F))) =
        𝔮.ramificationIdx (𝓞 F) * Nat.card (Q.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)) *
          (K.relIndex (Subgroup.zpowers g) * Nat.card K) := by
      rw [hcard_K, Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_mul_card_inf Q H,
        Ideal.ramificationIdx_under_fixedField_mul_card_inf Q H, hcard_z]
    exact (Nat.eq_of_mul_eq_mul_right hpos (by linarith)).symm
  have : K.IsFiniteRelIndex (Subgroup.zpowers g) := ⟨Subgroup.index_ne_zero_of_finite⟩
  have hleast : IsLeast {n : ℕ | 0 < n ∧ g ^ n ∈ K} f :=
    hrel ▸ Subgroup.isLeast_pow_mem_relIndex_zpowers g K
  by_contra hndvd
  have hrem : g ^ (m % f) ∈ K := by
    rw [show g ^ (m % f) = (g ^ (f * (m / f)))⁻¹ * g ^ m from by
      rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.div_add_mod]]
    exact K.mul_mem (K.inv_mem (by rw [pow_mul]; exact K.pow_mem hleast.1.2 _)) hgmK
  exact absurd (hleast.2 ⟨Nat.pos_of_ne_zero fun h0 ↦
    hndvd (Nat.dvd_of_mod_eq_zero h0), hrem⟩) (not_le.mpr (Nat.mod_lt m hleast.1.1))
/-- **Ramified + unramified local induction identity** for `H ≤ Gal(L/F)`, `ψ : H →* ℂˣ`,
any prime `𝔭` of `𝓞 F`, and `m ≥ 1`. -/
theorem artinFrobAvgPow_ind (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : 1 ≤ m) :
    artinFrobAvgPow F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) 𝔭 m =
      ∑ 𝔮 ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 ↥(IntermediateField.fixedField H)),
        if 𝔮.inertiaDeg (𝓞 F) ∣ m then (𝔮.inertiaDeg (𝓞 F) : ℂ) *
          (subCharWeight' F L H ψ 𝔮) ^ (m / 𝔮.inertiaDeg (𝓞 F)) else 0 := by
  classical
  let K_H := IntermediateField.fixedField H
  let _ : IsScalarTower F K_H L := K_H.isScalarTower_mid'
  let Q₀ := chosenPrimeOver F L 𝔭; let φ := chosenFrobLift F L 𝔭
  have hφ := chosenFrobLift_spec F L 𝔭; have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : Q₀.asIdeal.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q₀.asIdeal 𝔭.asIdeal
  let _ : Fintype (Q₀.asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
  let _ : Fintype (Gal(L/F) ⧸ H) := Fintype.ofFinite _
  let _ : Fintype (𝔭.asIdeal.primesOver (𝓞 K_H)) := Fintype.ofFinite _
  let Φ := Ideal.primesOverOfCoset 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H)
  dsimp only [artinFrobAvgPow]; simp only [Subgroup.indClassFun_apply]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ) (g := Φ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber (𝔮 : 𝔭.asIdeal.primesOver (𝓞 K_H)) :
      ∑ t ∈ Finset.univ.filter (fun t ↦ Φ t = 𝔮),
        (Nat.card (Q₀.asIdeal.inertia Gal(L/F)) : ℂ)⁻¹ * ∑ j : Q₀.asIdeal.inertia Gal(L/F),
          (if h : (Quotient.out t)⁻¹ * (φ ^ m * j.1) * Quotient.out t ∈ H then
            (ψ ⟨(Quotient.out t)⁻¹ * (φ ^ m * j.1) * Quotient.out t, h⟩ : ℂ) else 0) =
      if 𝔮.1.inertiaDeg (𝓞 F) ∣ m then (𝔮.1.inertiaDeg (𝓞 F) : ℂ) *
        (subCharWeight' F L H ψ 𝔮.1) ^ (m / 𝔮.1.inertiaDeg (𝓞 F)) else 0 := by
    have : 𝔮.1.IsPrime := 𝔮.2.1; have : 𝔮.1.LiesOver 𝔭.asIdeal := 𝔮.2.2
    have h𝔮ne : 𝔮.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot 𝔮.1
    obtain ⟨t₀, ht₀⟩ := Ideal.primesOverOfCoset_surjective 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) 𝔮
    have hcard_fib : (Finset.univ.filter (fun t ↦ Φ t = 𝔮)).card =
        𝔮.1.ramificationIdx (𝓞 F) * 𝔮.1.inertiaDeg (𝓞 F) := by
      have hset : (Finset.univ.filter (fun t ↦ Φ t = 𝔮) : Set (Gal(L/F) ⧸ H)) =
          MulAction.orbit (MulAction.stabilizer Gal(L/F) Q₀.asIdeal) t₀ := by
        ext t; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, ← ht₀]
        exact Ideal.primesOverOfCoset_eq_iff 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) t t₀
      have hnc := Ideal.card_orbit_stabilizer_coset 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) t₀
      rwa [ht₀, ← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hnc
    have hterm (t : Gal(L/F) ⧸ H) (ht : t ∈ Finset.univ.filter (fun t ↦ Φ t = 𝔮)) :
        (Nat.card (Q₀.asIdeal.inertia Gal(L/F)) : ℂ)⁻¹ * ∑ j : Q₀.asIdeal.inertia Gal(L/F),
          (if h : (Quotient.out t)⁻¹ * (φ ^ m * j.1) * Quotient.out t ∈ H then
            (ψ ⟨(Quotient.out t)⁻¹ * (φ ^ m * j.1) * Quotient.out t, h⟩ : ℂ) else 0) =
        if 𝔮.1.inertiaDeg (𝓞 F) ∣ m then (𝔮.1.ramificationIdx (𝓞 F) : ℂ)⁻¹ *
          (subCharWeight' F L H ψ 𝔮.1) ^ (m / 𝔮.1.inertiaDeg (𝓞 F)) else 0 := by
      set x := Quotient.out t; set Qx : Ideal (𝓞 L) := x⁻¹ • Q₀.asIdeal
      have hQx_ne : Qx ≠ ⊥ := fun hb ↦ Q₀.ne_bot <|
        (smul_inv_smul x Q₀.asIdeal).symm.trans <|
          (congrArg (x • ·) hb).trans (by rw [Ideal.pointwise_smul_def, Ideal.map_bot])
      have hQx_under : Qx.under (𝓞 K_H) = 𝔮.1 := by
        rw [← (Finset.mem_filter.mp ht).2, ← Quotient.out_eq t]
        exact (Ideal.coe_primesOverOfCoset_mk 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) x).symm
      have : Qx.LiesOver 𝔮.1 := ⟨hQx_under.symm⟩; set φx : Gal(L/F) := x⁻¹ * φ * x
      have hφx : IsArithFrobAt (𝓞 F) φx Qx := by simpa only [φx, Qx, inv_inv] using hφ.conj x⁻¹
      let eI : Q₀.asIdeal.inertia Gal(L/F) ≃ Qx.inertia Gal(L/F) :=
        { toFun := fun j ↦ ⟨x⁻¹ * j.1 * x,
            Ideal.mem_inertia_pointwise_smul_iff.mpr (by simp [mul_assoc])⟩,
          invFun := fun j ↦ ⟨x * j.1 * x⁻¹, by
            simpa [inv_inv] using Ideal.mem_inertia_pointwise_smul_iff.mp j.2⟩,
          left_inv := fun j ↦ by ext; simp [mul_assoc],
          right_inv := fun j ↦ by ext; simp [mul_assoc] }
      let _ : Fintype (Qx.inertia Gal(L/F)) := Fintype.ofFinite _
      rw [Nat.card_congr eI, show ∑ j : Q₀.asIdeal.inertia Gal(L/F),
          (if h : x⁻¹ * (φ ^ m * j.1) * x ∈ H then (ψ ⟨_, h⟩ : ℂ) else 0) =
          ∑ j : Qx.inertia Gal(L/F), (if h : φx ^ m * j.1 ∈ H then (ψ ⟨_, h⟩ : ℂ) else 0) from
        Fintype.sum_equiv eI _ _ fun j ↦ by
          have hconj : x⁻¹ * (φ ^ m * j.1) * x = φx ^ m * (eI j).1 := by
            simp only [φx, eI, Equiv.coe_fn_mk, show (x⁻¹ * φ * x) ^ m = x⁻¹ * φ ^ m * x by
              simpa [inv_inv] using conj_pow (a := x⁻¹) (b := φ) (i := m)]; group
          simp only [hconj]]
      by_cases hdvd : 𝔮.1.inertiaDeg (𝓞 F) ∣ m
      · rw [ite_eq_left hdvd]; set f := 𝔮.1.inertiaDeg (𝓞 F); set r := m / f
        have hmr : f * r = m := Nat.mul_div_cancel' hdvd
        have hrpos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, mul_zero] at hmr; omega
        obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt K_H Qx hQx_ne
        set h₀ : Gal(L/F) := τ.restrictScalars F
        have hh₀H : h₀ ∈ H :=
          (le_of_eq (IntermediateField.fixingSubgroup_fixedField H)) fun y ↦ τ.commutes y
        have hj₀ : (φx ^ m)⁻¹ * h₀ ^ r ∈ Qx.inertia Gal(L/F) := by
          have h := pow_frob_inv_mul_lift_mem_inertia F L H hφx hτ r
          rwa [hQx_under, show 𝔮.1.inertiaDeg (𝓞 F) * r = m from hmr] at h
        let eShift := Equiv.mulLeft (⟨(φx ^ m)⁻¹ * h₀ ^ r, hj₀⟩ : Qx.inertia Gal(L/F))
        have hshift : ∑ j : Qx.inertia Gal(L/F),
            (if h : φx ^ m * j.1 ∈ H then (ψ ⟨φx ^ m * j.1, h⟩ : ℂ) else 0) =
            (ψ ⟨h₀, hh₀H⟩ : ℂ) ^ r * ∑ j : Qx.inertia Gal(L/F),
              (if h : j.1 ∈ H then (ψ ⟨j.1, h⟩ : ℂ) else 0) := by
          rw [Finset.mul_sum]; refine (Fintype.sum_equiv eShift _ _ fun j ↦ ?_).symm
          have hmul : φx ^ m * (eShift j).1 = h₀ ^ r * j.1 := by
            change φx ^ m * (((φx ^ m)⁻¹ * h₀ ^ r) * j.1) = h₀ ^ r * j.1; group
          simp only [hmul]; by_cases hjH : j.1 ∈ H
          · have htot : h₀ ^ r * j.1 ∈ H := H.mul_mem (H.pow_mem hh₀H r) hjH
            rw [dite_eq_left hjH, dite_eq_left htot, show (⟨h₀ ^ r * j.1, htot⟩ : H) =
                ⟨h₀, hh₀H⟩ ^ r * ⟨j.1, hjH⟩ by ext; simp,
              map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
          · have hnot : h₀ ^ r * j.1 ∉ H := fun htot ↦ hjH (by
              simpa [mul_assoc] using H.mul_mem (H.inv_mem (H.pow_mem hh₀H r)) htot)
            rw [dite_eq_right hjH, dite_eq_right hnot, mul_zero]
        let _ : Fintype (Qx.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)) := Fintype.ofFinite _
        have hinf_sum : ∑ j : Qx.inertia Gal(L/F),
            (if h : j.1 ∈ H then (ψ ⟨j.1, h⟩ : ℂ) else 0) =
            ∑ k : (Qx.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)),
              (ψ ⟨k.1, (Subgroup.mem_inf.mp k.2).2⟩ : ℂ) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Qx.inertia _ ↦ j.1 ∈ H),
            Finset.sum_eq_zero (fun j hj ↦ dite_eq_right (Finset.mem_filter.mp hj).2), add_zero]
          exact Finset.sum_bij (fun j hj ↦ ⟨j.1, Subgroup.mem_inf.mpr ⟨j.2,
              (Finset.mem_filter.mp hj).2⟩⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun k _ ↦ ⟨⟨k.1, (Subgroup.mem_inf.mp k.2).1⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Subgroup.mem_inf.mp k.2).2⟩, rfl⟩)
            (fun j hj ↦ dite_eq_left (Finset.mem_filter.mp hj).2)
        rw [hshift, hinf_sum]
        let E := subCharField F L H ψ; let _ : IsScalarTower K_H E L := E.isScalarTower_mid'
        let 𝔮P : HeightOneSpectrum (𝓞 K_H) := ⟨𝔮.1, inferInstance, h𝔮ne⟩
        let QE : HeightOneSpectrum (𝓞 E) :=
          ⟨Qx.under (𝓞 E), inferInstance, Ideal.under_ne_bot _ hQx_ne⟩
        have : QE.asIdeal.LiesOver 𝔮P.asIdeal := ⟨by simp [QE, 𝔮P, Ideal.under_under, hQx_under]⟩
        by_cases hle : Qx.inertia Gal(L/F) ⊓ H ≤ ψ.ker.map H.subtype
        · have hw : subCharWeight' F L H ψ 𝔮.1 = (ψ ⟨h₀, hh₀H⟩ : ℂ) := by
            rw [subCharWeight', subCharWeight_eq]
            have h1 := ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_inertia_le
              (K := K_H) (L := E) (subCharDescend F L H ψ) (𝔭 := 𝔮P) QE
              ((inertia_subCharField_le_ker_iff F L H ψ).mpr hle) hτ.restrictNormal
            change (ClassFieldTheory.primitiveArtinCharacter K_H E
              (subCharDescend F L H ψ)).character.toMultiplicativeIdealWeight 𝔮P.asIdeal = _
            rw [h1]; change (subCharDescend F L H ψ (AlgEquiv.restrictNormalHom E τ) : ℂ) = _
            rw [subCharDescend_restrictNormalHom, subCharLift, MonoidHom.comp_apply,
              MulEquiv.coe_toMonoidHom]; congr 2
          have htriv : ∑ k : (Qx.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)),
              (ψ ⟨k.1, (Subgroup.mem_inf.mp k.2).2⟩ : ℂ) =
              (Nat.card (Qx.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)) : ℂ) := by
            have h1 (k : (Qx.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F))) :
                (ψ ⟨k.1, (Subgroup.mem_inf.mp k.2).2⟩ : ℂ) = 1 := by
              rcases hle k.2 with ⟨⟨y, hyH⟩, hyker, hyk⟩
              rw [show (⟨k.1, (Subgroup.mem_inf.mp k.2).2⟩ : H) = ⟨y, hyH⟩ from
                Subtype.ext hyk.symm, MonoidHom.mem_ker.mp hyker, Units.val_one]
            simp [h1, ← Nat.card_eq_fintype_card]
          have hram := Ideal.ramificationIdx_under_fixedField_mul_card_inf (K := F) (L := L) Qx H
          rw [hQx_under, ← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) Gal(L/F) Qx] at hram
          have hramC : (𝔮.1.ramificationIdx (𝓞 F) : ℂ) *
              (Nat.card (Qx.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)) : ℂ) =
              (Nat.card (Qx.inertia Gal(L/F)) : ℂ) := by exact_mod_cast hram
          rw [hw, htriv, ← hramC, mul_inv, mul_assoc, mul_left_comm _ ((ψ ⟨h₀, hh₀H⟩ : ℂ) ^ r),
            mul_comm _ (Nat.card (Qx.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)) : ℂ),
            mul_inv_cancel₀ (natCard_cast_ne_zero _), mul_one]
        · have hw0 : subCharWeight' F L H ψ 𝔮.1 = 0 := by
            rw [subCharWeight', subCharWeight_eq]
            exact ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_not_inertia_le
              (K := K_H) (L := E) (subCharDescend F L H ψ) (𝔭 := 𝔮P) QE
              (mt (inertia_subCharField_le_ker_iff F L H ψ).mp hle)
          have h0 : ∑ k : (Qx.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)),
              (ψ ⟨k.1, (Subgroup.mem_inf.mp k.2).2⟩ : ℂ) = 0 :=
            sum_monoidHom_units_eq_zero_of_ne_one (χ := ψ.comp (Subgroup.inclusion
              (inf_le_right : (Qx.inertia Gal(L/F) ⊓ H : Subgroup Gal(L/F)) ≤ H))) fun h1 ↦
              hle fun g hg ↦ ⟨⟨g, (Subgroup.mem_inf.mp hg).2⟩,
                MonoidHom.mem_ker.mpr (DFunLike.congr_fun h1 ⟨g, hg⟩), rfl⟩
          rw [hw0, zero_pow (by omega), mul_zero, h0, mul_zero, mul_zero]
      · rw [ite_eq_right hdvd, Finset.sum_eq_zero fun j _ ↦ dite_eq_right (fun hmem ↦
          hdvd (hQx_under ▸ inertiaDeg_dvd_of_frob_pow_mul_inertia_mem F L H hφx j.2 hmem)),
          mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_fib, nsmul_eq_mul]
    split_ifs with hdvd
    · have he_ne : (𝔮.1.ramificationIdx (𝓞 F) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.ramificationIdx_pos (R := 𝓞 F) (q := 𝔮.1)).ne'
      push_cast; field_simp [he_ne]
    · simp
  rw [Finset.sum_congr rfl fun 𝔮 _ ↦ hfiber 𝔮]
  exact Finset.sum_bij (fun 𝔮 _ ↦ 𝔮.1)
    (fun 𝔮 _ ↦ (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mpr 𝔮.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun 𝔮 h𝔮 ↦ ⟨⟨𝔮, (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mp h𝔮⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
/-- Local Artin log of an induced character equals the sum of local Hecke logs over `𝔮 ∣ 𝔭`. -/
theorem artinLocalLog_ind (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) {s : ℂ} (hs : 0 < s.re) :
    artinLocalLog F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) 𝔭 s =
      ∑ 𝔮 ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 ↥(IntermediateField.fixedField H)),
        -Complex.log (1 - subCharWeight' F L H ψ 𝔮 / (Ideal.absNorm 𝔮 : ℂ) ^ s) := by
  classical
  let K_H := IntermediateField.fixedField H
  let _ : IsScalarTower F K_H L := K_H.isScalarTower_mid'
  let q : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
  have hq : ‖q‖ < 1 := norm_absNorm_cpow_neg_lt_one 𝔭 hs
  have hterm (m : ℕ) : artinFrobAvgPow F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) 𝔭 (m + 1) /
      ((m : ℂ) + 1) * q ^ (m + 1) =
      ∑ 𝔮 ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 K_H),
        if 𝔮.inertiaDeg (𝓞 F) ∣ (m + 1) then (𝔮.inertiaDeg (𝓞 F) : ℂ) *
          (subCharWeight' F L H ψ 𝔮) ^ ((m + 1) / 𝔮.inertiaDeg (𝓞 F)) /
            ((m : ℂ) + 1) * q ^ (m + 1) else 0 := by
    rw [artinFrobAvgPow_ind F L H ψ 𝔭 (Nat.succ_pos m), Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun 𝔮 _ ↦ by split_ifs <;> simp
  have hsumm (𝔮 : Ideal (𝓞 K_H)) : Summable fun m : ℕ ↦
      if 𝔮.inertiaDeg (𝓞 F) ∣ (m + 1) then (𝔮.inertiaDeg (𝓞 F) : ℂ) *
        (subCharWeight' F L H ψ 𝔮) ^ ((m + 1) / 𝔮.inertiaDeg (𝓞 F)) /
          ((m : ℂ) + 1) * q ^ (m + 1) else 0 := by
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left
      (𝔮.inertiaDeg (𝓞 F) : ℝ)).of_norm_bounded fun m ↦ ?_
    split_ifs
    · have hm1 := one_le_norm_natCast_add_one m
      have hw1 : ‖subCharWeight' F L H ψ 𝔮‖ ^ ((m + 1) / 𝔮.inertiaDeg (𝓞 F)) ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) ((subCharUnitaryWeight F L H ψ).norm_le_one 𝔮)
      have hq1 := pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_succ m)
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      calc (𝔮.inertiaDeg (𝓞 F) : ℝ) * ‖subCharWeight' F L H ψ 𝔮‖ ^ _ / ‖(m : ℂ) + 1‖ * ‖q‖ ^ (m + 1)
          ≤ (𝔮.inertiaDeg (𝓞 F) : ℝ) * 1 / 1 * ‖q‖ ^ m := by gcongr
        _ = (𝔮.inertiaDeg (𝓞 F) : ℝ) * ‖q‖ ^ m := by ring
    · simp only [norm_zero]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _)
  rw [artinLocalLog_def]; simp_rw [show ∀ m, artinFrobAvgPow F L (H.indClassFun fun h ↦ ↑(ψ h)) 𝔭
      (m + 1) / ((m : ℂ) + 1) * ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1) = _ from hterm,
    Summable.tsum_finsetSum (fun 𝔮 _ ↦ hsumm 𝔮)]
  refine Finset.sum_congr rfl fun 𝔮 h𝔮 ↦ ?_
  have h𝔮P := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mp h𝔮
  have : 𝔮.IsPrime := h𝔮P.1; have : 𝔮.LiesOver 𝔭.asIdeal := h𝔮P.2
  have h𝔮ne : 𝔮 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot 𝔮
  set f := 𝔮.inertiaDeg (𝓞 F); have hfpos : 0 < f := Ideal.inertiaDeg_pos (R := 𝓞 F) (q := 𝔮)
  let emb : ℕ → ℕ := fun r ↦ f * (r + 1) - 1
  have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦ by
    have : 0 < f * (r₁ + 1) := Nat.mul_pos hfpos (Nat.succ_pos r₁)
    have : 0 < f * (r₂ + 1) := Nat.mul_pos hfpos (Nat.succ_pos r₂)
    have hmul : f * (r₁ + 1) = f * (r₂ + 1) := by dsimp only [emb] at h; omega
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hfpos hmul)
  have hsupp : Function.support (fun m : ℕ ↦ if f ∣ (m + 1) then
      (f : ℂ) * (subCharWeight' F L H ψ 𝔮) ^ ((m + 1) / f) / ((m : ℂ) + 1) * q ^ (m + 1)
      else 0) ⊆ Set.range emb := fun m hm ↦ by
    have hd : f ∣ (m + 1) := by by_contra hnd; exact Function.mem_support.mp hm (by simp [hnd])
    exact ⟨(m + 1) / f - 1, by
      dsimp only [emb]
      rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hd) hfpos),
        Nat.mul_div_cancel' hd, Nat.add_sub_cancel]⟩
  rw [← hemb_inj.tsum_eq hsupp]
  have habsNorm : (Ideal.absNorm 𝔮 : ℂ) ^ (-s) = q ^ f := by
    rw [← Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal 𝔮, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  have hz_eq (r : ℕ) : (if f ∣ (emb r + 1) then
      (f : ℂ) * (subCharWeight' F L H ψ 𝔮) ^ ((emb r + 1) / f) /
        ((emb r : ℂ) + 1) * q ^ (emb r + 1) else 0) =
      (subCharWeight' F L H ψ 𝔮 / (Ideal.absNorm 𝔮 : ℂ) ^ s) ^ (r + 1) / ((r : ℂ) + 1) := by
    have he1 : emb r + 1 = f * (r + 1) := Nat.sub_add_cancel (Nat.mul_pos hfpos (Nat.succ_pos r))
    simp only [he1, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hfpos]
    have hcast : ((emb r : ℂ) + 1) = (f : ℂ) * ((r : ℂ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := ℂ)) he1
    rw [hcast, pow_mul, ← habsNorm, Complex.cpow_neg, div_pow, inv_pow]
    field_simp [Nat.cast_ne_zero.mpr hfpos.ne']
  simp_rw [hz_eq]
  have hlt := norm_absNorm_cpow_neg_lt_one (⟨𝔮, h𝔮P.1, h𝔮ne⟩ : HeightOneSpectrum (𝓞 K_H)) hs
  exact tsum_pow_succ_div_succ_eq_neg_log (by
    rw [div_eq_mul_inv, ← Complex.cpow_neg, norm_mul]
    exact (mul_le_mul_of_nonneg_right ((subCharUnitaryWeight F L H ψ).norm_le_one 𝔮)
      (norm_nonneg _)).trans_lt (by simpa using hlt))
/-- Global Euler product for induced characters on `{1 < s.re}` (including ramified primes). -/
theorem exp_tsum_artinLocalLog_ind (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun 𝔭 : HeightOneSpectrum (𝓞 F) ↦
      artinLocalLog F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) 𝔭 s) ∧
    Complex.exp (∑' 𝔭 : HeightOneSpectrum (𝓞 F),
      artinLocalLog F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) 𝔭 s) = subCharL F L H ψ s := by
  classical
  let K_H := IntermediateField.fixedField H
  let _ : IsScalarTower F K_H L := K_H.isScalarTower_mid'
  let wu := subCharUnitaryWeight F L H ψ; let w := wu.1
  have hsum_w : Summable (TauCeti.idealTerm K_H w.toIdealArithmeticFunction s) := by
    simpa [w, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
      TauCeti.summable_idealTerm_of_unitary_of_one_lt_re wu hs
  let e : (Σ 𝔭 : HeightOneSpectrum (𝓞 F),
      {I : Ideal (𝓞 K_H) // I ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 K_H)}) ≃
      HeightOneSpectrum (𝓞 K_H) := Equiv.ofBijective
    (fun p ↦
      have hmem := (IsDedekindDomain.mem_primesOverFinset_iff p.1.ne_bot (𝓞 K_H)).mp p.2.2
      have : p.2.1.LiesOver p.1.asIdeal := hmem.2
      ⟨p.2.1, hmem.1, Ideal.ne_bot_of_liesOver_of_ne_bot p.1.ne_bot p.2.1⟩)
    ⟨fun ⟨𝔭₁, I₁, hI₁⟩ ⟨𝔭₂, I₂, hI₂⟩ h ↦ by
      obtain rfl : I₁ = I₂ := congrArg HeightOneSpectrum.asIdeal h
      have hm₁ := ((IsDedekindDomain.mem_primesOverFinset_iff 𝔭₁.ne_bot _).mp hI₁).2.over
      have hm₂ := ((IsDedekindDomain.mem_primesOverFinset_iff 𝔭₂.ne_bot _).mp hI₂).2.over
      obtain rfl : 𝔭₁ = 𝔭₂ := HeightOneSpectrum.ext (hm₁.trans hm₂.symm); rfl,
     fun P ↦ ⟨⟨P.under (𝓞 F), P.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff
       (P.under (𝓞 F)).ne_bot (𝓞 K_H)).mpr ⟨P.isPrime, inferInstance⟩⟩, HeightOneSpectrum.ext rfl⟩⟩
  have hHasSum : HasSum (fun 𝔭 : HeightOneSpectrum (𝓞 F) ↦
      artinLocalLog F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) 𝔭 s)
      (∑' P : HeightOneSpectrum (𝓞 K_H),
        -Complex.log (1 - w P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)) :=
    ((e.hasSum_iff.mpr (w.summable_neg_log_one_sub hsum_w).hasSum).sigma
      fun _ ↦ hasSum_fintype _).congr_fun fun 𝔭 ↦ by
        rw [artinLocalLog_ind F L H ψ 𝔭 (by linarith), ← Finset.sum_coe_sort]; rfl
  refine ⟨hHasSum.summable, ?_⟩
  rw [hHasSum.tsum_eq, w.exp_tsum_neg_log_one_sub_eq_LSeries hsum_w]
  exact (subCharL_eq_LSeries F L heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.1
    H ψ hs).symm
/-- Product of `subCharL` `zpow` powers equals `exp (∑' 𝔭, artinLocalLog ...)` on `{1 < re}`. -/
theorem prod_subCharL_zpow_eq_exp_tsum_artinLocalLog
    (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun 𝔭 : HeightOneSpectrum (𝓞 F) ↦
      artinLocalLog F L (monomialIndHom Gal(L/F) c) 𝔭 s) ∧
    ∏ p ∈ c.support, (subCharL F L p.1 p.2 s) ^ (c p) =
      Complex.exp (∑' 𝔭 : HeightOneSpectrum (𝓞 F),
        artinLocalLog F L (monomialIndHom Gal(L/F) c) 𝔭 s) := by
  classical
  have hE (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :=
    exp_tsum_artinLocalLog_ind F L p.1 p.2 hs
  have hpt (𝔭 : HeightOneSpectrum (𝓞 F)) :
      artinLocalLog F L (monomialIndHom Gal(L/F) c) 𝔭 s = ∑ p ∈ c.support,
        (c p : ℂ) * artinLocalLog F L (p.1.indClassFun (fun h ↦ (p.2 h : ℂ))) 𝔭 s := by
    rw [show monomialIndHom Gal(L/F) c = ∑ p ∈ c.support,
        (c p : ℂ) • p.1.indClassFun (fun h ↦ (p.2 h : ℂ)) from
        funext fun g ↦ by simp [monomialIndHom_apply],
      artinLocalLog_finsetSum F L _ _ 𝔭 (by linarith)]
    exact Finset.sum_congr rfl fun p _ ↦ artinLocalLog_smul F L (c p : ℂ) _ 𝔭 s
  refine ⟨(summable_sum fun p (_ : p ∈ c.support) ↦ (hE p).1.mul_left (c p : ℂ)).congr
    fun 𝔭 ↦ (hpt 𝔭).symm, ?_⟩
  rw [tsum_congr hpt, Summable.tsum_finsetSum fun p _ ↦ (hE p).1.mul_left (c p : ℂ),
    Complex.exp_sum]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [tsum_mul_left, Complex.exp_int_mul, (hE p).2]
end LocalFrob

/-! ### 3. Global Artin `L`-Function `artinLFunction` -/

section GlobalArtinL
variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]

private theorem indClassFun_top_eq {G : Type} [Group G] (ψ : G →* ℂˣ) :
    (⊤ : Subgroup G).indClassFun (fun h ↦ (ψ h.1 : ℂ)) = fun g ↦ (ψ g : ℂ) := by
  ext g; let _ : Unique (G ⧸ (⊤ : Subgroup G)) := ⟨⟨1⟩, fun x ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  simp [Subgroup.indClassFun_apply]
private theorem linear_mem_virtualCharacters {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ) :
    (fun g : G ↦ (ψ g : ℂ)) ∈ TauCeti.virtualCharacters ℂ G :=
  indClassFun_top_eq ψ ▸
    indClassFun_linear_mem_virtualCharacters (G := G) ⊤ (ψ.comp (⊤ : Subgroup G).subtype)
omit [IsGalois F L] in
private theorem monomialIndHom_mem_virtualCharacters (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) :
    monomialIndHom Gal(L/F) c ∈ TauCeti.virtualCharacters ℂ Gal(L/F) := by
  rw [show monomialIndHom Gal(L/F) c =
      ∑ p ∈ c.support, (c p) • p.1.indClassFun (fun h ↦ (p.2 h : ℂ)) from by
        ext g; simp [monomialIndHom_apply, zsmul_eq_mul]]
  exact AddSubgroup.sum_mem _ fun p _ ↦
    AddSubgroup.zsmul_mem _ (indClassFun_linear_mem_virtualCharacters p.1 p.2) _
private theorem analyticOnNhd_subCharL_compl_one (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) :
    AnalyticOnNhd ℂ (subCharL F L H ψ) {(1 : ℂ)}ᶜ :=
  subCharL_analyticOnNhd F L heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.1
    (fun hne ↦ heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.1 hne) H ψ
private theorem meromorphicNFOn_subCharL (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) :
    MeromorphicNFOn (subCharL F L H ψ) Set.univ := by
  change MeromorphicNFOn (abelianHeckeL _ _ _) Set.univ
  rw [abelianHeckeL_def]; exact meromorphicNFOn_heckeLFunctionC _

private theorem subCharL_eqOn_continued (H : Subgroup Gal(L/F)) {ψ : H →* ℂˣ} (hψ : ψ ≠ 1) :
    EqOn (subCharL F L H ψ) (continuedLFunctionOfWeight
      (ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField H)
        (subCharField F L H ψ) (subCharDescend F L H ψ)).character.toUnitaryIdealWeight)
      {z : ℂ | 1 - 1 / (Module.finrank ℚ (IntermediateField.fixedField H) : ℝ) < z.re} := by
  have hdesc : subCharDescend F L H ψ ≠ 1 := mt (subCharDescend_eq_one_iff F L H ψ).mp hψ
  have hne := mt (ClassFieldTheory.character_primitiveArtinCharacter_eq_one_iff _ _).mp hdesc
  have hdiff : Differentiable ℂ (subCharL F L H ψ) := by
    change Differentiable ℂ (abelianHeckeL _ _ _)
    rw [abelianHeckeL_def]; exact heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.1 hne
  exact eqOn_continuedLFunctionOfWeight_of_differentiableOn
    (ClassFieldTheory.hasCancellation_primitiveArtinCharacter hdesc) hdiff.differentiableOn
    fun z hz ↦ by
      change abelianHeckeL _ _ _ z = _; rw [abelianHeckeL_def]
      exact heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.1 _ hz
private theorem subCharL_ne_zero_of_one_le_re (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ)
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : subCharL F L H ψ s ≠ 0 := by
  by_cases hψ : ψ = 1
  · subst hψ; rw [subCharL_one]
    by_cases hgt : 1 < s.re
    · have h0 := exp_tsum_artinLocalLog_ind F L H 1 hgt
      rw [subCharL_one] at h0; rw [← h0.2]; exact Complex.exp_ne_zero _
    · exact TauCeti.ne_zero_of_eqOn_dedekindZeta (le_antisymm (le_of_not_gt hgt) hs) hs1
        (heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.1 _ s hs1).differentiableAt
        fun z hz ↦ heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.1 _ hz
  · have hpos := one_div_finrank_pos (IntermediateField.fixedField H)
    rw [subCharL_eqOn_continued F L H hψ (by change 1 - _ < s.re; linarith)]
    exact ClassFieldTheory.continuedLFunctionOfWeight_primitiveArtinCharacter_ne_zero
      (mt (subCharDescend_eq_one_iff F L H ψ).mp hψ) hs
private theorem subCharL_one_ne_zero_of_ne_one (H : Subgroup Gal(L/F)) {ψ : H →* ℂˣ}
    (hψ : ψ ≠ 1) : subCharL F L H ψ 1 ≠ 0 := by
  have hpos := one_div_finrank_pos (IntermediateField.fixedField H)
  rw [subCharL_eqOn_continued F L H hψ
    (by change 1 - _ < (1 : ℂ).re; rw [Complex.one_re]; linarith)]
  exact ClassFieldTheory.continuedLFunctionOfWeight_primitiveArtinCharacter_one_ne_zero
    (mt (subCharDescend_eq_one_iff F L H ψ).mp hψ)
private theorem meromorphic_prod_subCharL_zpow (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) :
    Meromorphic (fun z : ℂ ↦ ∏ p ∈ c.support, (subCharL F L p.1 p.2 z) ^ (c p)) := by
  classical
  intro z; induction c.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact ((meromorphicNFOn_subCharL F L a.1 a.2 (Set.mem_univ z)).meromorphicAt.zpow (c a)).mul ih
private theorem analyticAt_prod_subCharL_zpow (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ)
    {z : ℂ} (hz1 : z ≠ 1) (hneg : ∀ p ∈ c.support, c p < 0 → subCharL F L p.1 p.2 z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∏ p ∈ c.support, (subCharL F L p.1 p.2 w) ^ (c p)) z := by
  refine Finset.analyticAt_fun_prod c.support fun p hp ↦ ?_
  have ha := analyticOnNhd_subCharL_compl_one F L p.1 p.2 z hz1
  cases hk : c p with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact ha.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (ha.pow (n + 1)).inv (pow_ne_zero (n + 1) (hneg p hp (hk ▸ Int.negSucc_lt_zero n)))

/-- Global independence of Brauer decomposition in meromorphic normal form on all of `ℂ`. -/
theorem toMeromorphicNFOn_prod_subCharL_zpow_eq_of_monomialIndHom_eq
    {c₁ c₂ : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ}
    (hc : monomialIndHom Gal(L/F) c₁ = monomialIndHom Gal(L/F) c₂) :
    toMeromorphicNFOn (fun z ↦ ∏ p ∈ c₁.support, (subCharL F L p.1 p.2 z) ^ (c₁ p)) Set.univ =
      toMeromorphicNFOn
        (fun z ↦ ∏ p ∈ c₂.support, (subCharL F L p.1 p.2 z) ^ (c₂ p)) Set.univ := by
  refine TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := 1)
    (meromorphicNFOn_toMeromorphicNFOn _ Set.univ) (meromorphicNFOn_toMeromorphicNFOn _ Set.univ)
    fun s hs ↦ ?_
  have hs1 : s ≠ 1 := fun h ↦ by subst h; norm_num at hs
  rw [TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_prod_subCharL_zpow F L c₁)
      (analyticAt_prod_subCharL_zpow F L c₁ hs1
        fun p _ _ ↦ subCharL_ne_zero_of_one_le_re F L p.1 p.2 hs.le hs1),
    TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_prod_subCharL_zpow F L c₂)
      (analyticAt_prod_subCharL_zpow F L c₂ hs1
        fun p _ _ ↦ subCharL_ne_zero_of_one_le_re F L p.1 p.2 hs.le hs1),
    (prod_subCharL_zpow_eq_exp_tsum_artinLocalLog F L c₁ hs).2,
    (prod_subCharL_zpow_eq_exp_tsum_artinLocalLog F L c₂ hs).2, hc]
/-- **Global non-abelian Artin `L`-function** `L(s, χ)` in meromorphic normal form on `ℂ`. -/
def artinLFunction (χ : Gal(L/F) → ℂ) (s : ℂ) : ℂ := by
  classical
  exact if hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F) then
    let c := (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose
    toMeromorphicNFOn (fun z ↦ ∏ p ∈ c.support, (subCharL F L p.1 p.2 z) ^ (c p)) Set.univ s
  else 1
theorem artinLFunction_eq_toMeromorphicNFOn_of_monomialIndHom_eq {χ : Gal(L/F) → ℂ}
    {c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ} (hc : monomialIndHom Gal(L/F) c = χ) :
    artinLFunction F L χ =
      toMeromorphicNFOn (fun z ↦ ∏ p ∈ c.support, (subCharL F L p.1 p.2 z) ^ (c p)) Set.univ := by
  have hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F) :=
    hc ▸ monomialIndHom_mem_virtualCharacters F L c
  ext s; dsimp only [artinLFunction]; rw [dite_eq_left hχ]
  exact congrFun (toMeromorphicNFOn_prod_subCharL_zpow_eq_of_monomialIndHom_eq F L
    ((mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose_spec.trans hc.symm)) s
theorem artinLFunction_eventuallyEq_prod_of_monomialIndHom_eq {χ : Gal(L/F) → ℂ}
    {c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ} (hc : monomialIndHom Gal(L/F) c = χ) (s : ℂ) :
    artinLFunction F L χ =ᶠ[𝓝[≠] s]
      fun z ↦ ∏ p ∈ c.support, (subCharL F L p.1 p.2 z) ^ (c p) := by
  rw [artinLFunction_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L hc]
  exact (meromorphic_prod_subCharL_zpow F L c).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ s)
/-- Independence of Brauer decomposition at `s ≠ 1` when negative-weight factors don't vanish. -/
theorem artinLFunction_eq_prod_of_monomialIndHom_eq {χ : Gal(L/F) → ℂ}
    {c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ} (hc : monomialIndHom Gal(L/F) c = χ)
    {s : ℂ} (hs1 : s ≠ 1) (hneg : ∀ p ∈ c.support, c p < 0 → subCharL F L p.1 p.2 s ≠ 0) :
    artinLFunction F L χ s = ∏ p ∈ c.support, (subCharL F L p.1 p.2 s) ^ (c p) := by
  rw [artinLFunction_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L hc]
  exact TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_prod_subCharL_zpow F L c)
    (analyticAt_prod_subCharL_zpow F L c hs1 hneg)
theorem artinLFunction_eq_prod_of_one_le_re {χ : Gal(L/F) → ℂ}
    {c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ} (hc : monomialIndHom Gal(L/F) c = χ)
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    artinLFunction F L χ s = ∏ p ∈ c.support, (subCharL F L p.1 p.2 s) ^ (c p) :=
  artinLFunction_eq_prod_of_monomialIndHom_eq F L hc hs1
    fun p _ _ ↦ subCharL_ne_zero_of_one_le_re F L p.1 p.2 hs hs1
/-- Global Euler product identity on `{1 < s.re}` for every virtual character `χ`. -/
theorem artinLFunction_eq_exp_tsum_artinLocalLog {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun 𝔭 : HeightOneSpectrum (𝓞 F) ↦ artinLocalLog F L χ 𝔭 s) ∧
    artinLFunction F L χ s =
      Complex.exp (∑' 𝔭 : HeightOneSpectrum (𝓞 F), artinLocalLog F L χ 𝔭 s) := by
  obtain ⟨c, hc⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ
  have hs1 : s ≠ 1 := fun h ↦ by subst h; norm_num at hs
  obtain ⟨hsumm, hexp⟩ := prod_subCharL_zpow_eq_exp_tsum_artinLocalLog F L c hs
  rw [hc] at hsumm hexp
  exact ⟨hsumm, (artinLFunction_eq_prod_of_one_le_re F L hc hs.le hs1).trans hexp⟩
theorem artinLFunction_meromorphicNFOn (χ : Gal(L/F) → ℂ) :
    MeromorphicNFOn (artinLFunction F L χ) Set.univ := by
  by_cases hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)
  · obtain ⟨c, hc⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ
    rw [artinLFunction_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L hc]
    exact meromorphicNFOn_toMeromorphicNFOn _ Set.univ
  · rw [show artinLFunction F L χ = fun _ ↦ 1 from by ext s; simp [artinLFunction, hχ]]
    exact (analyticOnNhd_const (v := (1 : ℂ))).meromorphicNFOn
theorem artinLFunction_analyticAt_of_one_le_re {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F))
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : AnalyticAt ℂ (artinLFunction F L χ) s := by
  obtain ⟨c, hc⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ
  have hana := analyticAt_prod_subCharL_zpow F L c hs1
    fun p _ _ ↦ subCharL_ne_zero_of_one_le_re F L p.1 p.2 hs hs1
  have hev : artinLFunction F L χ =ᶠ[𝓝 s]
      fun z ↦ ∏ p ∈ c.support, (subCharL F L p.1 p.2 z) ^ (c p) := by
    rw [artinLFunction_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L hc]
    have h1 := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds
      (meromorphic_prod_subCharL_zpow F L c).meromorphicOn (Set.mem_univ s)
    rwa [toMeromorphicNFAt_eq_self.mpr hana.meromorphicNFAt] at h1
  exact hana.congr hev.symm
@[simp] theorem artinLFunction_zero (s : ℂ) : artinLFunction F L 0 s = 1 := by
  rw [artinLFunction_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L (c := 0) (map_zero _)]
  simp [toMeromorphicNFOn_eq_self.mpr analyticOnNhd_const.meromorphicNFOn]
@[simp] theorem artinLFunction_one (s : ℂ) :
    artinLFunction F L (fun _ ↦ 1) s = dedekindZetaC F s := by
  refine congrFun (TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := 1)
    (artinLFunction_meromorphicNFOn F L (fun _ ↦ 1)) (meromorphicNFOn_dedekindZetaC F)
    fun z hz ↦ ?_) s
  have hz' : 1 < z.re := hz
  rw [(artinLFunction_eq_exp_tsum_artinLocalLog F L (χ := fun _ ↦ 1)
      TauCeti.one_mem_virtualCharacters hz').2,
    heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.1 F hz',
    TauCeti.dedekindZeta_eq_LSeries_normCoeff_one F z]
  let w1 : TauCeti.MultiplicativeIdealWeight F := (1 : TauCeti.UnitaryIdealWeight F).1
  have hsum1 : Summable (TauCeti.idealTerm F w1.toIdealArithmeticFunction z) := by
    simpa [w1, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
      TauCeti.summable_idealTerm_of_unitary_of_one_lt_re (1 : TauCeti.UnitaryIdealWeight F) hz'
  have hw1_one : w1 = 1 := TauCeti.UnitaryIdealWeight.val_one
  rw [← TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_one (K := F), ← hw1_one,
    ← w1.exp_tsum_neg_log_one_sub_eq_LSeries hsum1]
  congr 1; refine tsum_congr fun 𝔭 ↦ ?_
  have hts := tsum_pow_succ_div_succ_eq_neg_log (norm_absNorm_cpow_neg_lt_one 𝔭 (by linarith))
  simp only [artinLocalLog, artinFrobAvgPow_one, hw1_one,
    TauCeti.MultiplicativeIdealWeight.one_apply, 𝔭.ne_bot, ↓reduceIte,
    div_eq_mul_inv, Complex.cpow_neg] at hts ⊢
  simpa [mul_comm, mul_left_comm, mul_assoc] using hts
theorem artinLFunction_ind (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) (s : ℂ) :
    artinLFunction F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) s = subCharL F L H ψ s := by
  let c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ := Finsupp.single ⟨H, ψ⟩ 1
  rw [artinLFunction_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L (c := c)
      (by ext g; simp [c, monomialIndHom_single]),
    show (fun z : ℂ ↦ ∏ p ∈ c.support, (subCharL F L p.1 p.2 z) ^ (c p)) =
      subCharL F L H ψ from by ext z; simp [c],
    toMeromorphicNFOn_eq_self.mpr (meromorphicNFOn_subCharL F L H ψ)]
theorem artinLFunction_inflate (N : Subgroup Gal(L/F)) [N.Normal]
    {χ : Gal(IntermediateField.fixedField N/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(IntermediateField.fixedField N/F)) (s : ℂ) :
    artinLFunction F L (χ ∘ AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) s =
      artinLFunction F (IntermediateField.fixedField N) χ s := by
  let _ : IsScalarTower F (IntermediateField.fixedField N) L :=
    (IntermediateField.fixedField N).isScalarTower_mid'
  let _ : IsGalois F (IntermediateField.fixedField N) := IsGalois.of_fixedField_normal_subgroup N
  have hχ_inf := TauCeti.comp_mem_virtualCharacters
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := L) (IntermediateField.fixedField N)) hχ
  exact congrFun (TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := 1)
    (artinLFunction_meromorphicNFOn F L _)
    (artinLFunction_meromorphicNFOn F (IntermediateField.fixedField N) χ) fun z hz ↦ by
      rw [(artinLFunction_eq_exp_tsum_artinLocalLog F L hχ_inf hz).2,
        (artinLFunction_eq_exp_tsum_artinLocalLog F (IntermediateField.fixedField N) hχ hz).2]
      congr 1; exact tsum_congr fun 𝔭 ↦
        artinLocalLog_inflate F L N (TauCeti.virtualCharacters_le_classFunction hχ) 𝔭 z) s
theorem artinLFunction_add_eventuallyEq {χ₁ χ₂ : Gal(L/F) → ℂ}
    (hχ₁ : χ₁ ∈ TauCeti.virtualCharacters ℂ Gal(L/F))
    (hχ₂ : χ₂ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) (s : ℂ) :
    artinLFunction F L (χ₁ + χ₂) =ᶠ[𝓝[≠] s]
      fun z ↦ artinLFunction F L χ₁ z * artinLFunction F L χ₂ z := by
  have hm : Meromorphic (fun z ↦ artinLFunction F L χ₁ z * artinLFunction F L χ₂ z) :=
    fun z ↦ (artinLFunction_meromorphicNFOn F L χ₁ (Set.mem_univ z)).meromorphicAt.mul
      (artinLFunction_meromorphicNFOn F L χ₂ (Set.mem_univ z)).meromorphicAt
  have hprod_eq : artinLFunction F L (χ₁ + χ₂) = toMeromorphicNFOn
      (fun z ↦ artinLFunction F L χ₁ z * artinLFunction F L χ₂ z) Set.univ := by
    refine TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := 1)
      (artinLFunction_meromorphicNFOn F L (χ₁ + χ₂))
      (meromorphicNFOn_toMeromorphicNFOn _ Set.univ) fun z hz ↦ ?_
    have hz' : 1 < z.re := hz; have hz1 : z ≠ 1 := fun h ↦ by subst h; norm_num at hz'
    rw [TauCeti.toMeromorphicNFOn_apply_of_analyticAt hm
      ((artinLFunction_analyticAt_of_one_le_re F L hχ₁ hz'.le hz1).mul
        (artinLFunction_analyticAt_of_one_le_re F L hχ₂ hz'.le hz1))]
    obtain ⟨hs1, he1⟩ := artinLFunction_eq_exp_tsum_artinLocalLog F L hχ₁ hz'
    obtain ⟨hs2, he2⟩ := artinLFunction_eq_exp_tsum_artinLocalLog F L hχ₂ hz'
    obtain ⟨_, he12⟩ :=
      artinLFunction_eq_exp_tsum_artinLocalLog F L (AddSubgroup.add_mem _ hχ₁ hχ₂) hz'
    rw [he12, he1, he2, ← Complex.exp_add, ← hs1.tsum_add hs2]
    congr 1; exact tsum_congr fun 𝔭 ↦ artinLocalLog_add F L χ₁ χ₂ 𝔭 (by linarith)
  rw [hprod_eq]; exact hm.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ s)
theorem artinLFunction_add {χ₁ χ₂ : Gal(L/F) → ℂ}
    (hχ₁ : χ₁ ∈ TauCeti.virtualCharacters ℂ Gal(L/F))
    (hχ₂ : χ₂ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    artinLFunction F L (χ₁ + χ₂) s = artinLFunction F L χ₁ s * artinLFunction F L χ₂ s :=
  tendsto_nhds_unique ((artinLFunction_analyticAt_of_one_le_re F L
      (AddSubgroup.add_mem _ hχ₁ hχ₂) hs hs1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((((artinLFunction_analyticAt_of_one_le_re F L hχ₁ hs hs1).mul
      (artinLFunction_analyticAt_of_one_le_re F L hχ₂ hs hs1)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (artinLFunction_add_eventuallyEq F L hχ₁ hχ₂ s).symm)
end GlobalArtinL

section AbelianLinear
variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsAbelianGalois F L]

/-- For an abelian Galois extension `L / F`, `artinLFunction F L ψ s = abelianHeckeL F L ψ s`. -/
theorem artinLFunction_linear (ψ : Gal(L/F) →* ℂˣ) (s : ℂ) :
    artinLFunction F L (fun g ↦ (ψ g : ℂ)) s = abelianHeckeL F L ψ s := by
  have hMab : MeromorphicNFOn (abelianHeckeL F L ψ) Set.univ := by
    rw [abelianHeckeL_def]; exact meromorphicNFOn_heckeLFunctionC _
  refine congrFun (TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := 1)
    (artinLFunction_meromorphicNFOn F L (fun g ↦ (ψ g : ℂ))) hMab fun z hz ↦ ?_) s
  have hz' : 1 < z.re := hz
  rw [(artinLFunction_eq_exp_tsum_artinLocalLog F L (linear_mem_virtualCharacters ψ) hz').2,
    abelianHeckeL_def, heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.1 _ hz']
  let wu := (ClassFieldTheory.primitiveArtinCharacter F L ψ).character.toUnitaryIdealWeight
  let w := wu.1
  have hw_eq : w = (ClassFieldTheory.primitiveArtinCharacter F L
      ψ).character.toMultiplicativeIdealWeight :=
    GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight _
  have hsum_w : Summable (TauCeti.idealTerm F w.toIdealArithmeticFunction z) := by
    simpa [w, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
      TauCeti.summable_idealTerm_of_unitary_of_one_lt_re wu hz'
  rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    ← w.exp_tsum_neg_log_one_sub_eq_LSeries hsum_w]
  congr 1; refine tsum_congr fun 𝔭 ↦ ?_
  let Q := chosenPrimeOver F L 𝔭; let φ := chosenFrobLift F L 𝔭
  have hfavg (m : ℕ) : artinFrobAvgPow F L (fun g ↦ (ψ g : ℂ)) 𝔭 (m + 1) =
      (w 𝔭.asIdeal) ^ (m + 1) := by
    let _ : Fintype (Q.asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
    dsimp only [artinFrobAvgPow]
    rw [show ∑ j : Q.asIdeal.inertia Gal(L/F), (ψ (φ ^ (m + 1) * j.1) : ℂ) =
        (ψ φ : ℂ) ^ (m + 1) * ∑ j : Q.asIdeal.inertia Gal(L/F), (ψ j.1 : ℂ) from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]]
    by_cases hI : Q.asIdeal.inertia Gal(L/F) ≤ ψ.ker
    · have hw : w 𝔭.asIdeal = (ψ φ : ℂ) := hw_eq ▸
        ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_inertia_le ψ Q hI
          (chosenFrobLift_spec F L 𝔭)
      have htriv : ∑ j : Q.asIdeal.inertia Gal(L/F), (ψ j.1 : ℂ) =
          (Nat.card (Q.asIdeal.inertia Gal(L/F)) : ℂ) := by
        simp [fun j : Q.asIdeal.inertia Gal(L/F) ↦ show (ψ j.1 : ℂ) = 1 by
          rw [MonoidHom.mem_ker.mp (hI j.2), Units.val_one], ← Nat.card_eq_fintype_card]
      rw [hw, htriv]; dsimp only [Q]
      rw [mul_left_comm, inv_mul_cancel₀ (natCard_cast_ne_zero _), mul_one]
    · have hw0 : w 𝔭.asIdeal = 0 := hw_eq ▸
        ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_not_inertia_le ψ Q hI
      have h0 : ∑ j : Q.asIdeal.inertia Gal(L/F), (ψ j.1 : ℂ) = 0 :=
        sum_monoidHom_units_eq_zero_of_ne_one (χ := ψ.comp (Q.asIdeal.inertia Gal(L/F)).subtype)
          fun h1 ↦ hI fun g hg ↦ MonoidHom.mem_ker.mpr (DFunLike.congr_fun h1 ⟨g, hg⟩)
      rw [hw0, zero_pow (Nat.succ_ne_zero m), h0, mul_zero, mul_zero]
  have hz_lt : ‖w 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ z‖ < 1 := by
    rw [div_eq_mul_inv, ← Complex.cpow_neg, norm_mul]
    exact (mul_le_mul_of_nonneg_right (wu.norm_le_one _) (norm_nonneg _)).trans_lt
      (by simpa using norm_absNorm_cpow_neg_lt_one 𝔭 (by linarith))
  rw [artinLocalLog_def, ← tsum_pow_succ_div_succ_eq_neg_log hz_lt]
  exact tsum_congr fun m ↦ by rw [hfavg m, div_pow, Complex.cpow_neg, inv_pow]; ring
end AbelianLinear

/-! ### 4. Leading Laurent Coefficient `artinLeadingCoeff` at `s = 1` -/

section LeadingCoeff
variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]

/-- Trivial-character multiplicity `⟨χ, 1⟩ = |G|⁻¹ ∑ g, χ g` of `χ`. -/
def artinTrivInner (χ : Gal(L/F) → ℂ) : ℂ :=
  let _ : Fintype Gal(L/F) := Fintype.ofFinite _
  (Nat.card Gal(L/F) : ℂ)⁻¹ * ∑ g : Gal(L/F), χ g
omit [IsGalois F L] in
theorem artinTrivInner_eq_characterPairing [Fintype Gal(L/F)]
    (χ : TauCeti.ClassFunction ℂ Gal(L/F)) : artinTrivInner F L χ.1 =
      TauCeti.ClassFunction.characterPairing χ
        ⟨fun _ ↦ 1, TauCeti.ClassFunction.mem_iff.mpr fun _ _ ↦ rfl⟩ := by
  dsimp only [artinTrivInner]; rw [TauCeti.ClassFunction.characterPairing_apply]
  congr 1; exact Finset.sum_congr (by ext; simp) fun g _ ↦ by simp
/-- Leading Laurent coefficient `κ(χ)` of `artinLFunction F L χ` at `s = 1`. -/
def artinLeadingCoeff (χ : Gal(L/F) → ℂ) : ℂ := by
  classical
  exact if hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F) then
    let c := (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose
    ∏ p ∈ c.support, (if p.2 = 1 then
      (NumberField.dedekindZeta_residue (IntermediateField.fixedField p.1) : ℂ)
    else subCharL F L p.1 p.2 1) ^ (c p)
  else 1
private def trivMult {G : Type} [Group G] (c : (Σ H : Subgroup G, H →* ℂˣ) →₀ ℤ) : ℤ :=
  ∑ p ∈ c.support, if @Decidable.decide (p.2 = 1) (Classical.propDecidable _) then c p else 0
private def lcProd (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) : ℂ :=
  ∏ p ∈ c.support, (if @Decidable.decide (p.2 = 1) (Classical.propDecidable _) then
    (NumberField.dedekindZeta_residue (IntermediateField.fixedField p.1) : ℂ)
  else subCharL F L p.1 p.2 1) ^ (c p)
private theorem tendsto_sub_one_mul_dedekindZetaC (K : Type) [Field K] [NumberField K] :
    Tendsto (fun s : ℂ ↦ (s - 1) * dedekindZetaC K s) (𝓝[≠] 1)
      (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
  obtain ⟨G, hG_diff, hG_eq⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
  set c : ℝ := 1 - 1 / (Module.finrank ℚ K : ℝ); set U : Set ℂ := {z | c < z.re}
  have hc : c < 1 := by have := one_div_finrank_pos K; linarith
  have hUc : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    change c < _; rw [hre]; have : c < x.re := hx; have : c < y.re := hy
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have h1U : (1 : ℂ) ∈ U := by simpa [U] using hc
  have hG_ana : AnalyticOnNhd ℂ
      (fun s : ℂ ↦ (s - 1) * G s + (NumberField.dedekindZeta_residue K : ℂ)) U :=
    (((differentiableOn_id.sub (differentiableOn_const 1)).mul hG_diff).add
      (differentiableOn_const _)).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hM : MeromorphicOn (fun s : ℂ ↦ (s - 1) * dedekindZetaC K s) U := fun z _ ↦
    (analyticAt_id.sub analyticAt_const).meromorphicAt.mul
      (meromorphicNFOn_dedekindZetaC K (Set.mem_univ z)).meromorphicAt
  have hev2 : (fun s : ℂ ↦ (s - 1) * dedekindZetaC K s) =ᶠ[𝓝[≠] (2 : ℂ)]
      (fun s : ℂ ↦ (s - 1) * G s + (NumberField.dedekindZeta_residue K : ℂ)) := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; norm_num at hz
    rw [heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.1 K hz, hG_eq z hz]
    field_simp [hz1]; ring
  exact (show Tendsto (fun s : ℂ ↦ (s - 1) * G s + (NumberField.dedekindZeta_residue K : ℂ))
      (𝓝[≠] 1) (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) by
    simpa using (hG_ana 1 h1U).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (hM.eventuallyEq_of_isPreconnected hG_ana.meromorphicOn hUc.isPreconnected
      (show (2 : ℂ) ∈ U by simp [U]; linarith) h1U hev2).symm
private theorem tendsto_finsetProd {ι : Type*} {l : Filter ℂ} (s : Finset ι)
    (f : ι → ℂ → ℂ) (a : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun z ↦ ∏ i ∈ s, f i z) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem zpow_finsetSum₀ {ι : Type*} {a : ℂ} (ha : a ≠ 0) (s : Finset ι)
    (f : ι → ℤ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ ha, ih]
omit [IsGalois F L] in
private theorem artinTrivInner_indClassFun (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) :
    artinTrivInner F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) =
      if @Decidable.decide (ψ = 1) (Classical.propDecidable _) then 1 else 0 := by
  classical
  let _ : Fintype Gal(L/F) := Fintype.ofFinite _
  let _ : Fintype H := Fintype.ofFinite _; let _ : Fintype (Gal(L/F) ⧸ H) := Fintype.ofFinite _
  dsimp only [artinTrivInner]; simp only [Subgroup.indClassFun_apply]; rw [Finset.sum_comm]
  have hrow (y : Gal(L/F) ⧸ H) :
      ∑ x : Gal(L/F), (if h : (Quotient.out y)⁻¹ * x * Quotient.out y ∈ H then
        (ψ ⟨(Quotient.out y)⁻¹ * x * Quotient.out y, h⟩ : ℂ) else 0) = ∑ h : H, (ψ h : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Gal(L/F) ↦ (Quotient.out y)⁻¹ * x * Quotient.out y ∈ H),
      Finset.sum_eq_zero (fun x hx ↦ dite_eq_right (Finset.mem_filter.mp hx).2), add_zero]
    exact Finset.sum_bij (fun x hx ↦ ⟨_, (Finset.mem_filter.mp hx).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ mul_left_cancel (mul_right_cancel (congrArg Subtype.val hab)))
      (fun h _ ↦ ⟨Quotient.out y * h.1 * (Quotient.out y)⁻¹,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mul_assoc, h.2]⟩,
        by ext; simp [mul_assoc]⟩) (fun x hx ↦ dite_eq_left (Finset.mem_filter.mp hx).2)
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hlag : (Nat.card Gal(L/F) : ℂ) = (Nat.card (Gal(L/F) ⧸ H) : ℂ) * (Nat.card H : ℂ) := by
    exact_mod_cast Subgroup.card_eq_card_quotient_mul_card_subgroup H
  by_cases hψ : ψ = 1
  · subst hψ; simp [← Nat.card_eq_fintype_card, ← hlag,
      inv_mul_cancel₀ (natCard_cast_ne_zero Gal(L/F))]
  · simp [hψ, sum_monoidHom_units_eq_zero_of_ne_one hψ]
omit [IsGalois F L] in
private theorem artinTrivInner_monomialIndHom (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) :
    artinTrivInner F L (monomialIndHom Gal(L/F) c) = (trivMult c : ℂ) := by
  classical
  let _ : Fintype Gal(L/F) := Fintype.ofFinite _
  dsimp only [artinTrivInner, trivMult]; simp only [monomialIndHom_apply]
  rw [Finset.sum_comm, Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.mul_sum, mul_left_comm]
  have h1 := artinTrivInner_indClassFun F L p.1 p.2
  dsimp only [artinTrivInner] at h1; rw [h1]; by_cases hp : p.2 = 1 <;> simp [hp]
private theorem tendsto_sub_one_pow_mul_artinLFunction_aux
    (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) : Tendsto
      (fun s : ℂ ↦ (s - 1) ^ trivMult c * artinLFunction F L (monomialIndHom Gal(L/F) c) s)
      (𝓝[≠] 1) (𝓝 (lcProd F L c)) := by
  classical
  have hfac (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :
      Tendsto (fun s : ℂ ↦
        (if @Decidable.decide (p.2 = 1) (Classical.propDecidable _) then
          ((s - 1) * subCharL F L p.1 p.2 s) ^ (c p) else (subCharL F L p.1 p.2 s) ^ (c p)))
        (𝓝[≠] 1) (𝓝 ((if @Decidable.decide (p.2 = 1) (Classical.propDecidable _) then
          (NumberField.dedekindZeta_residue (IntermediateField.fixedField p.1) : ℂ)
        else subCharL F L p.1 p.2 1) ^ (c p))) := by
    by_cases hp : p.2 = 1
    · simp only [hp, decide_true, ↓reduceIte, subCharL_one]
      exact (tendsto_sub_one_mul_dedekindZetaC (IntermediateField.fixedField p.1)).zpow₀ (c p)
        (Or.inl (Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_pos _).ne'))
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hdiff : Differentiable ℂ (subCharL F L p.1 p.2) := by
        change Differentiable ℂ (abelianHeckeL _ _ _); rw [abelianHeckeL_def]
        exact heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.1
          (mt (ClassFieldTheory.character_primitiveArtinCharacter_eq_one_iff _ _).mp
            (mt (subCharDescend_eq_one_iff F L p.1 p.2).mp hp))
      exact (hdiff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).zpow₀ (c p)
        (Or.inl (subCharL_one_ne_zero_of_ne_one F L p.1 hp))
  refine (tendsto_finsetProd c.support _ _ fun p _ ↦ hfac p).congr' ?_
  filter_upwards [artinLFunction_eventuallyEq_prod_of_monomialIndHom_eq F L rfl 1,
    self_mem_nhdsWithin] with s hs_eq hs_ne
  rw [hs_eq, trivMult, zpow_finsetSum₀ (sub_ne_zero.mpr hs_ne) c.support, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by by_cases hp : p.2 = 1 <;> simp [hp, mul_zpow]
/-- **Laurent leading-term limit at `s = 1`** for virtual characters `χ`. -/
theorem tendsto_sub_one_pow_mul_artinLFunction {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) {m : ℤ}
    (hm : (m : ℂ) = artinTrivInner F L χ) :
    Tendsto (fun s : ℂ ↦ (s - 1) ^ m * artinLFunction F L χ s) (𝓝[≠] 1)
      (𝓝 (artinLeadingCoeff F L χ)) := by
  classical
  let c := (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose
  have hc := (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose_spec
  have hm_eq : m = trivMult c := Int.cast_injective (α := ℂ) (by
    have h1 := artinTrivInner_monomialIndHom F L c; rwa [hc, ← hm] at h1)
  have hres := tendsto_sub_one_pow_mul_artinLFunction_aux F L c; rw [hc, ← hm_eq] at hres
  have hlc : artinLeadingCoeff F L χ = lcProd F L c := by
    dsimp only [artinLeadingCoeff, lcProd]; rw [dite_eq_left hχ]
    exact Finset.prod_congr rfl fun p _ ↦ by by_cases hp : p.2 = 1 <;> simp [c, hp]
  rwa [← hlc] at hres
/-- Uniqueness of `artinLeadingCoeff` across all Brauer decompositions of `χ`. -/
theorem artinLeadingCoeff_eq_of_monomialIndHom_eq {χ : Gal(L/F) → ℂ}
    {c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ} (hc : monomialIndHom Gal(L/F) c = χ) :
    artinLeadingCoeff F L χ = ∏ p ∈ c.support,
      (if @Decidable.decide (p.2 = 1) (Classical.propDecidable _) then
        (NumberField.dedekindZeta_residue (IntermediateField.fixedField p.1) : ℂ)
      else subCharL F L p.1 p.2 1) ^ (c p) :=
  tendsto_nhds_unique (tendsto_sub_one_pow_mul_artinLFunction F L
      (hc ▸ monomialIndHom_mem_virtualCharacters F L c)
      (by rw [← hc, artinTrivInner_monomialIndHom]))
    (hc ▸ tendsto_sub_one_pow_mul_artinLFunction_aux F L c)
theorem artinLeadingCoeff_ne_zero (χ : Gal(L/F) → ℂ) : artinLeadingCoeff F L χ ≠ 0 := by
  by_cases hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)
  · obtain ⟨c, hc⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ
    rw [artinLeadingCoeff_eq_of_monomialIndHom_eq F L hc]
    refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ zpow_ne_zero (c p) ?_
    split_ifs with hp
    · exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_pos _).ne'
    · exact subCharL_one_ne_zero_of_ne_one F L p.1 fun h ↦ by simp [h] at hp
  · simp [artinLeadingCoeff, hχ]
@[simp] theorem artinLeadingCoeff_zero : artinLeadingCoeff F L 0 = 1 := by
  rw [artinLeadingCoeff_eq_of_monomialIndHom_eq F L (c := 0) (map_zero _)]; simp
@[simp] theorem artinLeadingCoeff_one :
    artinLeadingCoeff F L (fun _ ↦ 1) = (NumberField.dedekindZeta_residue F : ℂ) := by
  have hm : ((1 : ℤ) : ℂ) = artinTrivInner F L (fun _ ↦ 1) := by
    let _ : Fintype Gal(L/F) := Fintype.ofFinite _
    simp [artinTrivInner, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ (natCard_cast_ne_zero _)]
  exact tendsto_nhds_unique (tendsto_sub_one_pow_mul_artinLFunction F L (χ := fun _ ↦ 1)
      TauCeti.one_mem_virtualCharacters hm)
    ((tendsto_sub_one_mul_dedekindZetaC F).congr fun s ↦ by simp)
theorem artinLeadingCoeff_add {χ₁ χ₂ : Gal(L/F) → ℂ}
    (hχ₁ : χ₁ ∈ TauCeti.virtualCharacters ℂ Gal(L/F))
    (hχ₂ : χ₂ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) :
    artinLeadingCoeff F L (χ₁ + χ₂) = artinLeadingCoeff F L χ₁ * artinLeadingCoeff F L χ₂ := by
  obtain ⟨c₁, hc₁⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ₁
  obtain ⟨c₂, hc₂⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ₂
  have hm₁ : (trivMult c₁ : ℂ) = artinTrivInner F L χ₁ :=
    hc₁ ▸ (artinTrivInner_monomialIndHom F L c₁).symm
  have hm₂ : (trivMult c₂ : ℂ) = artinTrivInner F L χ₂ :=
    hc₂ ▸ (artinTrivInner_monomialIndHom F L c₂).symm
  have hm12 : ((trivMult c₁ + trivMult c₂ : ℤ) : ℂ) = artinTrivInner F L (χ₁ + χ₂) := by
    let _ : Fintype Gal(L/F) := Fintype.ofFinite _
    rw [Int.cast_add, hm₁, hm₂]; simp [artinTrivInner, Finset.sum_add_distrib, mul_add]
  refine tendsto_nhds_unique
    (tendsto_sub_one_pow_mul_artinLFunction F L (AddSubgroup.add_mem _ hχ₁ hχ₂) hm12)
    (((tendsto_sub_one_pow_mul_artinLFunction F L hχ₁ hm₁).mul
      (tendsto_sub_one_pow_mul_artinLFunction F L hχ₂ hm₂)).congr' ?_)
  filter_upwards [artinLFunction_add_eventuallyEq F L hχ₁ hχ₂ 1, self_mem_nhdsWithin] with s hs h1
  rw [hs, zpow_add₀ (sub_ne_zero.mpr h1)]; ring
/-- When `artinTrivInner F L χ = 0`, `artinLFunction F L χ 1 = artinLeadingCoeff F L χ`. -/
theorem artinLeadingCoeff_eq_artinLFunction_one {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) (h0 : artinTrivInner F L χ = 0) :
    artinLFunction F L χ 1 = artinLeadingCoeff F L χ := by
  have ht : Tendsto (artinLFunction F L χ) (𝓝[≠] 1) (𝓝 (artinLeadingCoeff F L χ)) := by
    simpa using tendsto_sub_one_pow_mul_artinLFunction F L hχ (m := 0) (by simp [h0])
  have hnonneg : 0 ≤ meromorphicOrderAt (artinLFunction F L χ) 1 := by
    by_contra hlt; exact not_tendsto_nhds_of_tendsto_atTop (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hlt))) _ ht.norm
  exact tendsto_nhds_unique (((artinLFunction_meromorphicNFOn F L χ
    (Set.mem_univ 1)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    hnonneg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
/-- Inflation invariance of `artinLeadingCoeff`. -/
theorem artinLeadingCoeff_inflate (N : Subgroup Gal(L/F)) [N.Normal]
    {χ : Gal(IntermediateField.fixedField N/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(IntermediateField.fixedField N/F)) :
    artinLeadingCoeff F L (χ ∘ AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) =
      artinLeadingCoeff F (IntermediateField.fixedField N) χ := by
  let _ : IsScalarTower F (IntermediateField.fixedField N) L :=
    (IntermediateField.fixedField N).isScalarTower_mid'
  let _ : IsGalois F (IntermediateField.fixedField N) := IsGalois.of_fixedField_normal_subgroup N
  have hχ_inf := TauCeti.comp_mem_virtualCharacters
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := L) (IntermediateField.fixedField N)) hχ
  obtain ⟨c, hc⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ
  have hmE : (trivMult c : ℂ) = artinTrivInner F (IntermediateField.fixedField N) χ :=
    hc ▸ (artinTrivInner_monomialIndHom F _ c).symm
  have hmL : (trivMult c : ℂ) =
      artinTrivInner F L (χ ∘ AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)) := by
    rw [hmE]; let _ : Fintype Gal(L/F) := Fintype.ofFinite _
    let _ : Fintype Gal(IntermediateField.fixedField N/F) := Fintype.ofFinite _
    exact (avg_comp_of_surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := L)
      (IntermediateField.fixedField N)) (AlgEquiv.restrictNormalHom_surjective L) χ).symm
  exact tendsto_nhds_unique (tendsto_sub_one_pow_mul_artinLFunction F L hχ_inf hmL)
    ((tendsto_sub_one_pow_mul_artinLFunction F (IntermediateField.fixedField N) hχ hmE).congr
      fun s ↦ by rw [artinLFunction_inflate F L N hχ])
/-- Induction invariance of `artinLeadingCoeff`: `κ(Ind_H^G ψ) = κ(ψ)`. -/
theorem artinLeadingCoeff_ind (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) :
    artinLeadingCoeff F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) =
      artinLeadingCoeff (IntermediateField.fixedField H) L
        (fun τ ↦ (ψ ((IntermediateField.subgroupEquivAlgEquiv H).symm τ) : ℂ)) := by
  let _ : IsScalarTower F (IntermediateField.fixedField H) L :=
    (IntermediateField.fixedField H).isScalarTower_mid'
  let c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ := Finsupp.single ⟨H, ψ⟩ 1
  rw [artinLeadingCoeff_eq_of_monomialIndHom_eq F L (c := c)
    (by ext g; simp [c, monomialIndHom_single])]
  simp only [c, Finsupp.support_single (a := (⟨H, ψ⟩ : Σ H : Subgroup Gal(L/F), H →* ℂˣ))
    (one_ne_zero : (1 : ℤ) ≠ 0), Finset.prod_singleton, Finsupp.single_eq_same, zpow_one]
  by_cases hψ : ψ = 1
  · subst hψ; simp [artinLeadingCoeff_one]
  · simp only [hψ, decide_false, Bool.false_eq_true, ↓reduceIte]
    let _ : IsScalarTower (IntermediateField.fixedField H) (subCharField F L H ψ) L :=
      (subCharField F L H ψ).isScalarTower_mid'
    let _ : IsGalois (IntermediateField.fixedField H) (subCharField F L H ψ) :=
      IsGalois.of_fixedField_normal_subgroup (subCharLift F L H ψ).ker
    have hmemE := linear_mem_virtualCharacters (subCharDescend F L H ψ)
    have hinner0 : artinTrivInner (IntermediateField.fixedField H) (subCharField F L H ψ)
        (fun σ ↦ (subCharDescend F L H ψ σ : ℂ)) = 0 := by
      let _ : Fintype Gal(↥(subCharField F L H ψ)/↥(IntermediateField.fixedField H)) :=
        Fintype.ofFinite _
      simp [artinTrivInner, sum_monoidHom_units_eq_zero_of_ne_one
        (mt (subCharDescend_eq_one_iff F L H ψ).mp hψ)]
    rw [show (fun τ : Gal(L/↥(IntermediateField.fixedField H)) ↦
        (ψ ((IntermediateField.subgroupEquivAlgEquiv H).symm τ) : ℂ)) =
        (fun σ ↦ (subCharDescend F L H ψ σ : ℂ)) ∘
          AlgEquiv.restrictNormalHom (subCharField F L H ψ) from funext fun τ ↦ by
        simp [subCharDescend_restrictNormalHom, subCharLift]]
    exact (by rw [← artinLeadingCoeff_eq_artinLFunction_one _ _ hmemE hinner0,
      artinLFunction_linear _ _ (subCharDescend F L H ψ) 1]; rfl :
      subCharL F L H ψ 1 = artinLeadingCoeff (IntermediateField.fixedField H)
        (subCharField F L H ψ) (fun σ ↦ (subCharDescend F L H ψ σ : ℂ))).trans
      (artinLeadingCoeff_inflate (IntermediateField.fixedField H) L
        (subCharLift F L H ψ).ker hmemE).symm
end LeadingCoeff

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Over `ℚ / ℚ`, the leading Laurent coefficient of the trivial Artin character is `1`. -/
theorem artinLeadingCoeff_rat_one : artinLeadingCoeff ℚ ℚ (fun _ ↦ 1) = 1 := by
  rw [artinLeadingCoeff_one, EulerProduct.dedekindZeta_residue_rat, Complex.ofReal_one]

/-- Over `ℚ(i) / ℚ`, the nontrivial character has nonzero `artinLeadingCoeff`, takes
`artinFrobAvg = -1` at `p = 3`, and takes `artinFrobAvg = 1` at `p = 5`. -/
theorem exists_cyclotomicFour_artinGlobal_witness :
    have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    let _ : IsGalois ℚ (CyclotomicField 4 ℚ) :=
      IsCyclotomicExtension.isGalois {4} ℚ (CyclotomicField 4 ℚ)
    ∃ (χ : Gal(CyclotomicField 4 ℚ/ℚ) →* ℂˣ) (𝔭₃ 𝔭₅ : HeightOneSpectrum (𝓞 ℚ)),
      χ ≠ 1 ∧ Ideal.absNorm 𝔭₃.asIdeal = 3 ∧ Ideal.absNorm 𝔭₅.asIdeal = 5 ∧
      artinLeadingCoeff ℚ (CyclotomicField 4 ℚ) (fun g ↦ (χ g : ℂ)) ≠ 0 ∧
      artinFrobAvg ℚ (CyclotomicField 4 ℚ) (fun g ↦ (χ g : ℂ)) 𝔭₃ = -1 ∧
      artinFrobAvg ℚ (CyclotomicField 4 ℚ) (fun g ↦ (χ g : ℂ)) 𝔭₅ = 1 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let _ : IsGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isGalois {4} ℚ (CyclotomicField 4 ℚ)
  obtain ⟨χ, hχ_ne, _⟩ := ClassFieldTheory.exists_primitiveArtinCharacter_cyclotomicFour
  obtain ⟨𝔭₃, hN₃⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (by decide : Nat.Prime 3)
  obtain ⟨𝔭₅, hN₅⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (by decide : Nat.Prime 5)
  let e := IsCyclotomicExtension.Rat.galEquivZMod 4 (CyclotomicField 4 ℚ)
  have hχ_cls : (fun g : Gal(CyclotomicField 4 ℚ/ℚ) ↦ (χ g : ℂ)) ∈
      TauCeti.ClassFunction ℂ Gal(CyclotomicField 4 ℚ/ℚ) :=
    TauCeti.ClassFunction.mem_iff.mpr fun g x ↦ by
      rw [show x * g * x⁻¹ = g from e.injective (by simp [map_mul, map_inv, mul_comm])]
  have hval (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (u : (ZMod 4)ˣ)
      (hN : (Ideal.absNorm 𝔭.asIdeal : ZMod 4) = u) :
      artinFrobAvg ℚ (CyclotomicField 4 ℚ) (fun g ↦ (χ g : ℂ)) 𝔭 = (χ (e.symm u) : ℂ) := by
    have hm : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ (CyclotomicField 4 ℚ)
        (ConjClasses.mk (e.symm u)) := by
      rw [NumberField.Chebotarev.frobeniusPrimeSet_galEquivZMod_symm_eq_setOf_natCast_absNorm_eq
        (CyclotomicField 4 ℚ) 4 (by decide) u, Set.mem_ofPred_eq]; exact hN
    obtain ⟨Q, hσ⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hm
    have : Q.1.IsPrime := Q.2.1; have : Q.1.LiesOver 𝔭.asIdeal := Q.2.2
    exact artinFrobAvg_eq_apply_of_notMem_ramifiedPrimes ℚ (CyclotomicField 4 ℚ) hχ_cls
      (NumberField.Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes _ hm)
      ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q.1⟩ hσ
  let a₃ : (ZMod 4)ˣ := Units.mkOfMulEqOne (3 : ZMod 4) 3 (by decide)
  refine ⟨χ, 𝔭₃, 𝔭₅, hχ_ne, hN₃, hN₅, artinLeadingCoeff_ne_zero _ _ _, ?_, ?_⟩
  · rw [hval 𝔭₃ a₃ (by rw [hN₃]; decide)]
    have hsq : (χ (e.symm a₃) : ℂ) ^ 2 = 1 := by
      have h2 : (e.symm a₃) ^ 2 = 1 :=
        e.injective (by rw [map_pow, e.apply_symm_apply, map_one]; ext; decide)
      rw [← Units.val_pow_eq_pow_val, ← map_pow, h2, map_one, Units.val_one]
    have hχne1 : (χ (e.symm a₃) : ℂ) ≠ 1 := fun h1 ↦ hχ_ne (by
      ext g; have ha : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = a₃ := by decide
      rcases ha (e g) with hg1 | hg3
      · simp [e.injective (by simpa using hg1)]
      · rw [show g = e.symm a₃ from e.injective (by rw [hg3, e.apply_symm_apply]),
          MonoidHom.one_apply, Units.val_one]; exact h1)
    exact (sq_eq_one_iff.mp hsq).resolve_left hχne1
  · rw [hval 𝔭₅ 1 (by rw [hN₅]; decide), map_one, map_one, Units.val_one]
end Witnesses

end TauCeti.LFunctions
