module

public import PaperLib.NumberTheory.Frobenian.Defs
public import PaperLib.NumberTheory.Frobenian.PrimeAsymptoticsAbel
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.BrauerArtin
import PaperLib.NumberTheory.Frobenian.PrimeAsymptoticsSubgroup
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

/-!
# Effective Prime Asymptotics, Mertens Sums, and Mertens Products for Frobenian Functions

This module proves the four classical prime-asymptotic theorems for any Frobenian function
`ρ : ℕ → ℂ` (`NumberTheory.IsFrobenian ρ`):

* `NumberTheory.exists_abs_frob_chebotarev_log_sub_le`:
  `∑_{p ≤ x} ρ(p) log p = m(ρ) x + O(x exp(-c √(log x)))` for `x ≥ 2`, via character-table
  expansion (`TauCeti.basisIrreducibleCharacter`), Brauer monomial induction
  (`TauCeti.LFunctions.mem_range_monomialIndHom_of_mem_virtualCharacters`), and
  `NumberTheory.exists_abs_indClassFun_prime_sum_sub_le`.
* `NumberTheory.exists_abs_frob_chebotarev_primeCounting_sub_le`:
  `∑_{p ≤ x} ρ(p) = m(ρ) ∫_2^x (log t)⁻¹ dt + O(x exp(-c √(log x)))` for `x ≥ 2`, via
  `NumberTheory.abel_primeCounting_of_primeLog_sub_le`.
* `NumberTheory.exists_abs_frob_mertensSum_sub_le`:
  `∑_{p ≤ x} ρ(p) / p = m(ρ) log(log x) + C_ρ + O((log x)⁻¹)` for `x ≥ 2`, with `C_ρ.im = 0`
  whenever `ρ` is real-valued on primes, via `NumberTheory.abel_mertensSum_of_primeLog_sub_le`.
* `NumberTheory.tendsto_frob_mertensProduct`:
  `∏_{p ≤ x, ‖ρ(p)‖ < p} (1 + ρ(p) / p) / (log x)^{m(ρ)} → C'_ρ` as `x → ∞` with `C'_ρ ≠ 0`,
  and `C'_ρ.im = 0 ∧ 0 < C'_ρ.re` whenever `ρ` is real-valued on primes.
-/

public noncomputable section

open Complex Filter IsDedekindDomain NumberField Set
open TauCeti TauCeti.LFunctions
open scoped BigOperators NumberField Topology

namespace NumberTheory

private lemma indClassFun_avg_eq {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H →* ℂˣ) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, Subgroup.indClassFun H (fun h ↦ (ψ h : ℂ)) g =
      ({1} : Set (H →* ℂˣ)).indicator (fun _ ↦ (1 : ℂ)) ψ := by
  classical
  let instFintypeH : Fintype H := Fintype.ofFinite _
  let instFintypeQuot : Fintype (G ⧸ H) := Fintype.ofFinite _
  simp only [Subgroup.indClassFun_apply]
  rw [Finset.sum_comm]
  have hrow (y : G ⧸ H) :
      ∑ x : G, (if h : (Quotient.out y)⁻¹ * x * Quotient.out y ∈ H then
        (ψ ⟨(Quotient.out y)⁻¹ * x * Quotient.out y, h⟩ : ℂ) else 0) = ∑ h : H, (ψ h : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : G ↦ (Quotient.out y)⁻¹ * x * Quotient.out y ∈ H),
      Finset.sum_eq_zero (fun x hx ↦ dite_eq_right (Finset.mem_filter.mp hx).2), add_zero]
    exact Finset.sum_bij (fun x hx ↦ ⟨_, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ mul_left_cancel (mul_right_cancel (congrArg Subtype.val hab)))
      (fun h _ ↦ ⟨Quotient.out y * h.1 * (Quotient.out y)⁻¹,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mul_assoc, h.2]⟩,
        by ext; simp [mul_assoc]⟩) (fun x hx ↦ dite_eq_left (Finset.mem_filter.mp hx).2)
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hlag : (Nat.card G : ℂ) = (Nat.card (G ⧸ H) : ℂ) * (Nat.card H : ℂ) := by
    exact_mod_cast Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  by_cases hψ : ψ = 1
  · subst hψ
    rw [Set.indicator_of_mem (Set.mem_singleton (1 : H →* ℂˣ))]
    simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    rw [← hlag, inv_mul_cancel₀ hGne]
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hψ),
      sum_monoidHom_units_eq_zero_of_ne_one hψ, mul_zero, mul_zero]

private lemma exists_finset_linear_comb_exp_sqrt_log {ι : Type*} (T : Finset ι)
    (a : ι → ℂ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ T, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖f i x‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖∑ i ∈ T, a i * f i x‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, 1, one_pos, one_pos, fun x hx ↦ by
      simp only [Finset.sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (by linarith)) (Real.exp_pos _).le⟩
  | @insert j T hj ih =>
    obtain ⟨cj, Cj, hcj, hCj, hfj⟩ := hf j (Finset.mem_insert_self j T)
    obtain ⟨cT, CT, hcT, hCT, hfT⟩ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    set c : ℝ := min cj cT
    set C : ℝ := ‖a j‖ * Cj + CT
    have hc : 0 < c := lt_min hcj hcT
    have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) hCj.le) hCT
    refine ⟨c, C, hc, hC, fun x hx ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hexp_j : Real.exp (-cj * Real.sqrt (Real.log x)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x), min_le_left cj cT])
    have hexp_T : Real.exp (-cT * Real.sqrt (Real.log x)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x), min_le_right cj cT])
    rw [Finset.sum_insert hj]
    calc ‖a j * f j x + ∑ i ∈ T, a i * f i x‖
        ≤ ‖a j‖ * ‖f j x‖ + ‖∑ i ∈ T, a i * f i x‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ ‖a j‖ * (Cj * x * Real.exp (-cj * Real.sqrt (Real.log x))) +
            CT * x * Real.exp (-cT * Real.sqrt (Real.log x)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hfj x hx) (norm_nonneg _)) (hfT x hx)
      _ ≤ ‖a j‖ * (Cj * x * Real.exp (-c * Real.sqrt (Real.log x))) +
            CT * x * Real.exp (-c * Real.sqrt (Real.log x)) := by gcongr
      _ = C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by dsimp only [C]; ring

/-- **Effective Chebotarev prime-logarithm asymptotic for Frobenian functions**:
for any Frobenian function `ρ : ℕ → ℂ`, there exist `c > 0` and `C > 0` such that
`‖∑_{p ≤ x} ρ(p) log p - m(ρ) x‖ ≤ C x exp(-c √(log x))` for all `x ≥ 2`. -/
theorem exists_abs_frob_chebotarev_log_sub_le {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p * (Real.log p : ℂ)) -
        frobenianMean ρ * (x : ℂ)‖ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  obtain ⟨K, hNF, hGal, S, φ, hφ_conj, hram, hρ_eq⟩ := hρ.exists_galois
  let G := (↥K ≃ₐ[ℚ] ↥K)
  have hfrob_ex : ∀ p : ℕ, p.Prime → p ∉ S →
      ∃ γ : G, ∃ 𝔭 : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm 𝔭.asIdeal = p ∧
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk γ) := by
    intro p hp hpS
    obtain ⟨𝔭, h𝔭⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    have hunr : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes ℚ K :=
      fun hr ↦ hpS (h𝔭 ▸ hram 𝔭 hr)
    have hmem_un : 𝔭 ∈ (↑(NumberField.Chebotarev.ramifiedPrimes ℚ K) :
        Set (HeightOneSpectrum (𝓞 ℚ)))ᶜ := by simpa using hunr
    rw [← NumberField.Chebotarev.iUnion_frobeniusPrimeSet ℚ K, Set.mem_iUnion] at hmem_un
    obtain ⟨C, hC⟩ := hmem_un
    obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective C
    exact ⟨γ, 𝔭, h𝔭, hC⟩
  let frob : ℕ → G := fun p ↦
    if h : p.Prime ∧ p ∉ S then (hfrob_ex p h.1 h.2).choose else 1
  have hfrob : ∀ p : ℕ, p.Prime → p ∉ S →
      ∃ 𝔭 : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm 𝔭.asIdeal = p ∧
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K (ConjClasses.mk (frob p)) := by
    intro p hp hpS
    dsimp only [frob]
    rw [dite_eq_left ⟨hp, hpS⟩]
    exact (hfrob_ex p hp hpS).choose_spec
  have hρ_frob : ∀ p : ℕ, p.Prime → p ∉ S → ρ p = φ (frob p) := by
    intro p hp hpS
    obtain ⟨𝔭, h𝔭_norm, hmem⟩ := hfrob p hp hpS
    have hnotS : Ideal.absNorm 𝔭.asIdeal ∉ S := h𝔭_norm ▸ hpS
    simpa only [h𝔭_norm] using hρ_eq 𝔭 (frob p) hnotS hmem
  let instInv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let φ_cf : TauCeti.ClassFunction ℂ G :=
    ⟨φ, TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ hφ_conj h g⟩
  let b := TauCeti.basisIrreducibleCharacter ℂ G
  have hbrauer : ∀ i : Fin (Nat.card (ConjClasses G)),
      ∃ ci : (Σ H : Subgroup G, H →* ℂˣ) →₀ ℤ,
        TauCeti.LFunctions.monomialIndHom G ci = TauCeti.irreducibleCharacter ℂ i := fun i ↦
    TauCeti.LFunctions.mem_range_monomialIndHom_of_mem_virtualCharacters
      (TauCeti.irreducibleCharacter_mem_virtualCharacters (k := ℂ) i)
  choose ci hci using hbrauer
  have hφ_expand (γ : G) : φ γ = ∑ i : Fin (Nat.card (ConjClasses G)),
      b.repr φ_cf i * ∑ q ∈ (ci i).support,
        (ci i q : ℂ) * Subgroup.indClassFun q.1 (fun h ↦ (q.2 h : ℂ)) γ := by
    have h1 := congrArg (fun f : TauCeti.ClassFunction ℂ G ↦ f.1 γ) (b.sum_repr φ_cf)
    dsimp only [b, φ_cf] at h1
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, TauCeti.basisIrreducibleCharacter_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hi := congrFun (hci i) γ
    rw [TauCeti.LFunctions.monomialIndHom_apply] at hi
    exact hi.symm
  have hmean_expand : frobenianMean ρ = ∑ i : Fin (Nat.card (ConjClasses G)),
      b.repr φ_cf i * ∑ q ∈ (ci i).support,
        (ci i q : ℂ) * ({1} : Set (q.1 →* ℂˣ)).indicator (fun _ ↦ (1 : ℂ)) q.2 := by
    rw [frobenianMean_eq_of_galois (↥K) S φ hφ_conj hρ_eq, div_eq_inv_mul]
    simp_rw [hφ_expand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    exact indClassFun_avg_eq q.1 q.2
  let T := (Finset.univ : Finset (Fin (Nat.card (ConjClasses G)))).sigma fun i ↦ (ci i).support
  let coeff : (Σ i : Fin (Nat.card (ConjClasses G)), Σ H : Subgroup G, H →* ℂˣ) → ℂ :=
    fun p ↦ b.repr φ_cf p.1 * (ci p.1 p.2 : ℂ)
  let errTerm : (Σ i : Fin (Nat.card (ConjClasses G)), Σ H : Subgroup G, H →* ℂˣ) → ℝ → ℂ :=
    fun p x ↦ (∑ pr ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun pr ↦ pr.Prime ∧ pr ∉ S),
      Subgroup.indClassFun p.2.1 (fun h ↦ (p.2.2 h : ℂ)) (frob pr) * (Real.log pr : ℂ)) -
      ({1} : Set (p.2.1 →* ℂˣ)).indicator (fun _ ↦ (x : ℂ)) p.2.2
  have hT_err : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ x : ℝ, 2 ≤ x →
      ‖∑ p ∈ T, coeff p * errTerm p x‖ ≤ C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
    exists_finset_linear_comb_exp_sqrt_log T coeff errTerm fun p _ ↦
      exists_abs_indClassFun_prime_sum_sub_le (↥K) p.2.1 p.2.2 S frob hfrob
  obtain ⟨c₁, C₁, hc₁, hC₁, hcomb⟩ := hT_err
  set B_ram : ℝ := ∑ p ∈ S, ‖ρ p * (Real.log p : ℂ)‖
  have hB_ram_nn : 0 ≤ B_ram := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set C : ℝ := C₁ + B_ram * Real.exp (c₁ ^ 2 / 2) + 1
  refine ⟨c₁, C, hc₁, by positivity, fun x hx ↦ ?_⟩
  set I := Finset.Icc 1 ⌊x⌋₊
  set I_unram := I.filter fun p ↦ p.Prime ∧ p ∉ S
  set I_ram := I.filter fun p ↦ p.Prime ∧ p ∈ S
  have hsplit : ∑ p ∈ I.filter Nat.Prime, ρ p * (Real.log p : ℂ) =
      (∑ p ∈ I_unram, ρ p * (Real.log p : ℂ)) + ∑ p ∈ I_ram, ρ p * (Real.log p : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (I.filter Nat.Prime) (fun p ↦ p ∉ S)]
    congr 1
    · congr 1; ext p; simp [I_unram, Finset.mem_filter, and_assoc]
    · congr 1; ext p; simp [I_ram, Finset.mem_filter, and_assoc]
  have hunram_eq : (∑ p ∈ I_unram, ρ p * (Real.log p : ℂ)) - frobenianMean ρ * (x : ℂ) =
      ∑ p ∈ T, coeff p * errTerm p x := by
    have hsum1 : ∑ p ∈ I_unram, ρ p * (Real.log p : ℂ) =
        ∑ p ∈ I_unram, φ (frob p) * (Real.log p : ℂ) :=
      Finset.sum_congr rfl fun p hp ↦ by
        obtain ⟨_, hp_prime, hp_notS⟩ := Finset.mem_filter.mp hp
        rw [hρ_frob p hp_prime hp_notS]
    have hsum2 : ∑ p ∈ I_unram, φ (frob p) * (Real.log p : ℂ) =
        ∑ p ∈ T, coeff p * ∑ pr ∈ I_unram,
          Subgroup.indClassFun p.2.1 (fun h ↦ (p.2.2 h : ℂ)) (frob pr) *
            (Real.log pr : ℂ) := by
      dsimp only [T, coeff]
      rw [Finset.sum_sigma]
      simp_rw [hφ_expand, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun pr _ ↦ ?_
      ring
    have hmean2 : frobenianMean ρ * (x : ℂ) =
        ∑ p ∈ T, coeff p * ({1} : Set (p.2.1 →* ℂˣ)).indicator (fun _ ↦ (x : ℂ)) p.2.2 := by
      dsimp only [T, coeff]
      rw [hmean_expand, Finset.sum_sigma, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q.2 = 1
      · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hq)]; simp [hq, mul_assoc]
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hq)]; simp [hq]
    rw [hsum1, hsum2, hmean2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [errTerm]; ring
  have hram_bd : ‖∑ p ∈ I_ram, ρ p * (Real.log p : ℂ)‖ ≤
      B_ram * Real.exp (c₁ ^ 2 / 2) * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    have hsum_ram : ‖∑ p ∈ I_ram, ρ p * (Real.log p : ℂ)‖ ≤ B_ram :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.2) fun _ _ _ ↦ norm_nonneg _)
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h1_le : 1 ≤ Real.exp (c₁ ^ 2 / 2) * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (c₁ ^ 2 / 2 + Real.log x - c₁ * Real.sqrt (Real.log x)) :=
            Real.exp_le_exp.mpr (by
              nlinarith [sq_nonneg (Real.sqrt (Real.log x) - c₁), Real.sq_sqrt hlog_nn])
        _ = Real.exp (c₁ ^ 2 / 2) * Real.exp (Real.log x) *
              Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, neg_mul]
        _ = Real.exp (c₁ ^ 2 / 2) * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
            rw [Real.exp_log hx_pos]
    calc ‖∑ p ∈ I_ram, ρ p * (Real.log p : ℂ)‖ ≤ B_ram := hsum_ram
      _ = B_ram * 1 := (mul_one B_ram).symm
      _ ≤ B_ram * (Real.exp (c₁ ^ 2 / 2) * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left h1_le hB_ram_nn
      _ = _ := by ring
  rw [hsplit, add_sub_right_comm, hunram_eq]
  have hx_pos : 0 < x := by linarith
  calc ‖(∑ p ∈ T, coeff p * errTerm p x) + ∑ p ∈ I_ram, ρ p * (Real.log p : ℂ)‖
      ≤ ‖∑ p ∈ T, coeff p * errTerm p x‖ + ‖∑ p ∈ I_ram, ρ p * (Real.log p : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) +
          B_ram * Real.exp (c₁ ^ 2 / 2) * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
        add_le_add (hcomb x hx) hram_bd
    _ ≤ C * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
        dsimp only [C]
        nlinarith [mul_nonneg hx_pos.le (Real.exp_pos (-c₁ * Real.sqrt (Real.log x))).le]

/-- **Effective Chebotarev prime-counting asymptotic for Frobenian functions**:
for any Frobenian function `ρ : ℕ → ℂ`, there exist `c > 0` and `C > 0` such that
`‖∑_{p ≤ x} ρ(p) - m(ρ) ∫_2^x (log t)⁻¹ dt‖ ≤ C x exp(-c √(log x))` for all `x ≥ 2`. -/
theorem exists_abs_frob_chebotarev_primeCounting_sub_le {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p) -
        frobenianMean ρ * ((∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ : ℝ) : ℂ)‖ ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨_, _, hc₁, hC₁, hlog⟩ := exists_abs_frob_chebotarev_log_sub_le hρ
  exact abel_primeCounting_of_primeLog_sub_le ρ (frobenianMean ρ) hc₁ hC₁ hlog

/-- **Frobenian Mertens harmonic sum**: for any Frobenian function `ρ : ℕ → ℂ`, there exist
`C_ρ : ℂ` and `M > 0` (with `C_ρ.im = 0` whenever `ρ` is real-valued on primes) such that
`‖∑_{p ≤ x} ρ(p) / p - (m(ρ) log(log x) + C_ρ)‖ ≤ M / log x` for all `x ≥ 2`. -/
theorem exists_abs_frob_mertensSum_sub_le {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) :
    ∃ (C_ρ : ℂ) (M : ℝ), 0 < M ∧
      ((∀ p : ℕ, p.Prime → (ρ p).im = 0) → C_ρ.im = 0) ∧
      ∀ x : ℝ, 2 ≤ x →
        ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p / (p : ℂ)) -
          (frobenianMean ρ * (Real.log (Real.log x) : ℂ) + C_ρ)‖ ≤ M / Real.log x := by
  obtain ⟨_, _, hc₁, hC₁, hlog⟩ := exists_abs_frob_chebotarev_log_sub_le hρ
  exact abel_mertensSum_of_primeLog_sub_le ρ (frobenianMean ρ)
    (fun hreal ↦
      frobenianMean_im_eq_zero_of_cofinite_im_eq_zero hρ (Filter.Eventually.of_forall hreal))
    hc₁ hC₁ hlog

/-- **Frobenian Mertens product**: for any Frobenian function `ρ : ℕ → ℂ`, there exists `C'_ρ ≠ 0`
(with `C'_ρ.im = 0` and `0 < C'_ρ.re` whenever `ρ` is real-valued on primes) such that
`∏_{p ≤ x, ‖ρ(p)‖ < p} (1 + ρ(p) / p) / (log x)^{m(ρ)} → C'_ρ` as `x → ∞`. -/
theorem tendsto_frob_mertensProduct {ρ : ℕ → ℂ} (hρ : IsFrobenian ρ) :
    ∃ C'_ρ : ℂ, C'_ρ ≠ 0 ∧
      ((∀ p : ℕ, p.Prime → (ρ p).im = 0) → C'_ρ.im = 0 ∧ 0 < C'_ρ.re) ∧
      Tendsto (fun x : ℝ ↦
        (∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ ‖ρ p‖ < (p : ℝ)),
            (1 + ρ p / (p : ℂ))) /
          ((Real.log x : ℂ) ^ frobenianMean ρ)) atTop (𝓝 C'_ρ) := by
  classical
  obtain ⟨B, hB_nn, hB⟩ := hρ.exists_norm_prime_le
  obtain ⟨C_ρ, M, _, hC_real, hsum⟩ := exists_abs_frob_mertensSum_sub_le hρ
  set P₀ : ℕ := 2 * (Nat.ceil B + 1) + 2
  have hP₀_ge2 : 2 ≤ P₀ := by dsimp only [P₀]; omega
  have hB_lt_half (p : ℕ) (hp : P₀ ≤ p) : B < (p : ℝ) / 2 := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (2 * (Nat.ceil B + 1) + 2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hnorm_half (p : ℕ) (hp_pr : p.Prime) (hp_ge : P₀ ≤ p) :
      ‖ρ p / (p : ℂ)‖ ≤ 1 / 2 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right ((hB p hp_pr).trans (hB_lt_half p hp_ge).le) hp_pos.le).trans
      (by field_simp [hp_pos.ne']; norm_num)
  have hlt_p (p : ℕ) (hp_pr : p.Prime) (hp_ge : P₀ ≤ p) : ‖ρ p‖ < (p : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    exact (hB p hp_pr).trans_lt (by linarith [hB_lt_half p hp_ge])
  let corr : ℕ → ℂ := fun p ↦
    if P₀ ≤ p ∧ p.Prime then Complex.log (1 + ρ p / (p : ℂ)) - ρ p / (p : ℂ) else 0
  have hcorr_bd : ∀ p : ℕ, ‖corr p‖ ≤ B ^ 2 * (p : ℝ) ^ (-(2 : ℝ)) := fun p ↦ by
    dsimp only [corr]
    split_ifs with h
    · obtain ⟨hp_ge, hp_pr⟩ := h
      have hhalf := hnorm_half p hp_pr hp_ge
      have hlt1 : ‖ρ p / (p : ℂ)‖ < 1 := hhalf.trans_lt (by norm_num)
      have h1_inv : (1 - ‖ρ p / (p : ℂ)‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (sub_pos.mpr hlt1) two_pos]; linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hlog_bd := Complex.norm_log_one_add_sub_self_le hlt1
      have hdiv_bd : ‖ρ p / (p : ℂ)‖ ^ 2 ≤ B ^ 2 * (p : ℝ) ^ (-(2 : ℝ)) := by
        rw [norm_div, Complex.norm_natCast, div_pow, Real.rpow_neg hp_pos.le, Real.rpow_two,
          ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB p hp_pr) 2)
          (by positivity)
      calc ‖Complex.log (1 + ρ p / (p : ℂ)) - ρ p / (p : ℂ)‖
          ≤ ‖ρ p / (p : ℂ)‖ ^ 2 * (1 - ‖ρ p / (p : ℂ)‖)⁻¹ / 2 := hlog_bd
        _ ≤ (B ^ 2 * (p : ℝ) ^ (-(2 : ℝ))) * 2 / 2 := by gcongr
        _ = B ^ 2 * (p : ℝ) ^ (-(2 : ℝ)) := by ring
    · rw [norm_zero]; exact mul_nonneg (sq_nonneg B) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hcorr_summable : Summable corr := by
    have hnat : Summable (fun p : ℕ ↦ B ^ 2 * (p : ℝ) ^ (-(2 : ℝ))) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr
        (fun p ↦ by simp [Real.rpow_neg (Nat.cast_nonneg p)]) |>.mul_left (B ^ 2)
    exact Summable.of_norm_bounded hnat hcorr_bd
  set S_corr : ℂ := ∑' p : ℕ, corr p
  set F₀ : ℂ := ∏ p ∈ (Finset.Icc 1 (P₀ - 1)).filter (fun p ↦ p.Prime ∧ ‖ρ p‖ < (p : ℝ)),
    (1 + ρ p / (p : ℂ))
  set S_lo : ℂ := ∑ p ∈ (Finset.Icc 1 (P₀ - 1)).filter Nat.Prime, ρ p / (p : ℂ)
  set L_tail : ℂ := C_ρ - S_lo + S_corr
  set C'_ρ : ℂ := F₀ * Complex.exp L_tail
  have hF₀_ne : F₀ ≠ 0 := by
    dsimp only [F₀]
    rw [Finset.prod_ne_zero_iff]
    intro p hp h0
    obtain ⟨_, hp_pr, hp_lt⟩ := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    have hlt1 : ‖ρ p / (p : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_natCast, div_lt_one hp_pos]; exact hp_lt
    have hneg1 : ρ p / (p : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hneg1, norm_neg, norm_one] at hlt1
    exact lt_irrefl _ hlt1
  have hC'_ne : C'_ρ ≠ 0 := mul_ne_zero hF₀_ne (Complex.exp_ne_zero L_tail)
  refine ⟨C'_ρ, hC'_ne, ?_, ?_⟩
  · intro hreal
    have hCρ_im : C_ρ.im = 0 := hC_real hreal
    have hS_lo_im : S_lo.im = 0 := by
      dsimp only [S_lo]; rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hp_eq : ρ p / (p : ℂ) = (((ρ p).re / (p : ℝ) : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [hreal p hp_pr])
      rw [hp_eq, Complex.ofReal_im]
    have hcorr_im : ∀ p : ℕ, (corr p).im = 0 := fun p ↦ by
      dsimp only [corr]
      split_ifs with h
      · obtain ⟨hp_ge, hp_pr⟩ := h
        have hhalf := hnorm_half p hp_pr hp_ge
        have hpos_re : 0 < 1 + (ρ p).re / (p : ℝ) := by
          have hre_le : |(ρ p).re / (p : ℝ)| ≤ 1 / 2 := by
            have heq : (ρ p / (p : ℂ)) = (((ρ p).re / (p : ℝ) : ℝ) : ℂ) :=
              Complex.ext (by simp) (by simp [hreal p hp_pr])
            simpa only [heq, Complex.norm_real, Real.norm_eq_abs] using hhalf
          linarith [(abs_le.mp hre_le).1]
        have harg_eq : 1 + ρ p / (p : ℂ) = ((1 + (ρ p).re / (p : ℝ) : ℝ) : ℂ) :=
          Complex.ext (by simp) (by simp [hreal p hp_pr])
        rw [harg_eq, ← Complex.ofReal_log hpos_re.le]
        simp [hreal p hp_pr]
      · simp
    have hS_corr_im : S_corr.im = 0 := by
      have hcomm := Complex.imCLM.map_tsum hcorr_summable
      change Complex.imCLM S_corr = ∑' p : ℕ, Complex.imCLM (corr p) at hcomm
      dsimp only [Complex.imCLM_apply] at hcomm
      rw [hcomm]; exact (hasSum_single 0 fun b _ ↦ hcorr_im b).tsum_eq.trans (hcorr_im 0)
    have hL_im : L_tail.im = 0 := by dsimp only [L_tail]; simp [hCρ_im, hS_lo_im, hS_corr_im]
    have hL_eq : L_tail = (L_tail.re : ℂ) := Complex.ext rfl (by simp [hL_im])
    have hexp_im : (Complex.exp L_tail).im = 0 := by
      rw [hL_eq, ← Complex.ofReal_exp, Complex.ofReal_im]
    have hexp_pos : 0 < (Complex.exp L_tail).re := by
      rw [hL_eq, ← Complex.ofReal_exp, Complex.ofReal_re]; exact Real.exp_pos _
    have hF₀_eq : F₀ =
        ((∏ p ∈ (Finset.Icc 1 (P₀ - 1)).filter (fun p ↦ p.Prime ∧ ‖ρ p‖ < (p : ℝ)),
          (1 + (ρ p).re / (p : ℝ)) : ℝ) : ℂ) := by
      dsimp only [F₀]; push_cast
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pr := (Finset.mem_filter.mp hp).2.1
      exact Complex.ext (by simp) (by simp [hreal p hp_pr])
    have hF₀_pos : 0 < ∏ p ∈ (Finset.Icc 1 (P₀ - 1)).filter
        (fun p ↦ p.Prime ∧ ‖ρ p‖ < (p : ℝ)), (1 + (ρ p).re / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp ↦ ?_
      obtain ⟨_, hp_pr, hp_lt⟩ := Finset.mem_filter.mp hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hre_lt : |(ρ p).re| < (p : ℝ) :=
        (Complex.abs_re_le_norm (ρ p)).trans_lt hp_lt
      have h1 : -(p : ℝ) < (ρ p).re := (abs_lt.mp hre_lt).1
      rw [← mul_lt_mul_iff_left₀ hp_pos, add_mul, one_mul, div_mul_cancel₀ _ hp_pos.ne']
      linarith
    have hF₀_im : F₀.im = 0 := by rw [hF₀_eq, Complex.ofReal_im]
    have hF₀_re : 0 < F₀.re := by rw [hF₀_eq, Complex.ofReal_re]; exact hF₀_pos
    dsimp only [C'_ρ]
    exact ⟨by simp [Complex.mul_im, hF₀_im, hexp_im],
      by simp only [Complex.mul_re, hF₀_im, hexp_im, mul_zero, sub_zero]
         exact mul_pos hF₀_re hexp_pos⟩
  · have h_log_tendsto : Tendsto (fun x : ℝ ↦
        (∑ p ∈ (Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime, Complex.log (1 + ρ p / (p : ℂ))) -
          frobenianMean ρ * (Real.log (Real.log x) : ℂ)) atTop (𝓝 L_tail) := by
      have h1 : Tendsto (fun x : ℝ ↦
          (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p / (p : ℂ)) -
            (frobenianMean ρ * (Real.log (Real.log x) : ℂ) + C_ρ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_ge_atTop (2 : ℝ) |>.mono fun x hx ↦ hsum x hx) ?_
        simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
          (tendsto_const_nhds (x := M)).mul (Real.tendsto_log_atTop.inv_tendsto_atTop)
      have h2 : Tendsto (fun x : ℝ ↦
          ∑ p ∈ Finset.range (⌊x⌋₊ + 1), corr p) atTop (𝓝 S_corr) :=
        hcorr_summable.hasSum.tendsto_sum_nat.comp
          ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
      have h3 := (h1.add_const C_ρ).sub_const S_lo |>.add h2
      have hL_simpl : (0 + C_ρ) - S_lo + S_corr = L_tail := by dsimp only [L_tail]; ring
      rw [hL_simpl] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop (P₀ : ℝ)] with x hx
      have hP₀_le : P₀ ≤ ⌊x⌋₊ := Nat.le_floor hx
      have h1P : 1 ≤ P₀ := by omega
      have hIcc_split : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
          (Finset.Icc 1 (P₀ - 1)).filter Nat.Prime ∪ (Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime := by
        ext p
        by_cases hp_pr : p.Prime <;>
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
            hp_pr, and_true, and_false, or_self, iff_self]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (P₀ - 1)).filter Nat.Prime)
          ((Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime) :=
        Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2; omega
      have hsum_hi : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p / (p : ℂ) - S_lo =
          ∑ p ∈ (Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime, ρ p / (p : ℂ) := by
        dsimp only [S_lo]; rw [hIcc_split, Finset.sum_union hdisj]; ring
      have hcorr_part : ∑ p ∈ Finset.range (⌊x⌋₊ + 1), corr p =
          ∑ p ∈ (Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime,
            (Complex.log (1 + ρ p / (p : ℂ)) - ρ p / (p : ℂ)) := by
        have hsub : (Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime ⊆ Finset.range (⌊x⌋₊ + 1) := by
          intro p hp; rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        rw [← Finset.sum_subset hsub fun p hp hnot ↦ by
          rw [Finset.mem_range] at hp
          simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
          dsimp only [corr]; split_ifs with h
          · exact absurd h.2 (hnot ⟨h.1, Nat.lt_succ_iff.mp hp⟩)
          · rfl]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
        have hcond : P₀ ≤ p ∧ p.Prime := ⟨(Finset.mem_Icc.mp hp_icc).1, hp_pr⟩
        dsimp only [corr]; simp only [hcond, and_self, ↓reduceIte]
      rw [← sub_sub, sub_add_cancel, sub_right_comm, hsum_hi, hcorr_part, sub_add_eq_add_sub]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    have hexp_tendsto : Tendsto (fun x : ℝ ↦
        F₀ * Complex.exp
          ((∑ p ∈ (Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime, Complex.log (1 + ρ p / (p : ℂ))) -
            frobenianMean ρ * (Real.log (Real.log x) : ℂ))) atTop (𝓝 C'_ρ) :=
      tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp h_log_tendsto)
    refine hexp_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop (max (P₀ : ℝ) 3)] with x hx
    have hxP₀ : (P₀ : ℝ) ≤ x := (le_max_left _ _).trans hx
    have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogx_c0 : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx_pos.ne'
    have hprod_split : (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ ‖ρ p‖ < (p : ℝ)) =
        (Finset.Icc 1 (P₀ - 1)).filter (fun p ↦ p.Prime ∧ ‖ρ p‖ < (p : ℝ)) ∪
          (Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp1, hpx⟩, hp_pr, hlt⟩
        by_cases hpP : p ≤ P₀ - 1
        · exact Or.inl ⟨⟨hp1, hpP⟩, hp_pr, hlt⟩
        · exact Or.inr ⟨⟨by omega, hpx⟩, hp_pr⟩
      · rintro (⟨⟨hp1, hpP⟩, hp_pr, hlt⟩ | ⟨⟨hpP, hpx⟩, hp_pr⟩)
        · have hP₀_le_floor : P₀ - 1 ≤ ⌊x⌋₊ :=
            Nat.le_floor (le_trans (by exact_mod_cast (by omega : P₀ - 1 ≤ P₀)) hxP₀)
          exact ⟨⟨hp1, le_trans hpP hP₀_le_floor⟩, hp_pr, hlt⟩
        · exact ⟨⟨by omega, hpx⟩, hp_pr, hlt_p p hp_pr hpP⟩
    have hdisj : Disjoint ((Finset.Icc 1 (P₀ - 1)).filter (fun p ↦ p.Prime ∧ ‖ρ p‖ < (p : ℝ)))
        ((Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2; omega
    have hexp_prod : Complex.exp (∑ p ∈ (Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime,
          Complex.log (1 + ρ p / (p : ℂ))) =
        ∏ p ∈ (Finset.Icc P₀ ⌊x⌋₊).filter Nat.Prime, (1 + ρ p / (p : ℂ)) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun p hp ↦ Complex.exp_log ?_
      obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
      have hhalf := hnorm_half p hp_pr (Finset.mem_Icc.mp hp_icc).1
      intro h0
      have hneg1 : ρ p / (p : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hneg1, norm_neg, norm_one] at hhalf; linarith
    have hexp_pow : Complex.exp (frobenianMean ρ * (Real.log (Real.log x) : ℂ)) =
        (Real.log x : ℂ) ^ frobenianMean ρ := by
      rw [Complex.ofReal_log hlogx_pos.le, Complex.cpow_def_of_ne_zero hlogx_c0, mul_comm]
    rw [Complex.exp_sub, hexp_prod, hexp_pow, hprod_split, Finset.prod_union hdisj,
      mul_div_assoc]

end NumberTheory
