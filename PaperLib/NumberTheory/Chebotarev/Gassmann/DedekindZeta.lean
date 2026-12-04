module

public import PaperLib.NumberTheory.Chebotarev.Gassmann.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.NumberField.SplittingField

import PaperLib.NumberTheory.Chebotarev.Gassmann.Equivalence
import Mathlib.NumberTheory.LSeries.Injectivity
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta

/-!
# Perlis's Dedekind Zeta Characterization and Non-Vacuity Witnesses

This module proves Perlis's Dedekind zeta characterization of arithmetic equivalence: over an
arbitrary base number field $K$, arithmetic equivalence induces an absolute-norm-preserving
bijection on height-one prime spectra, equality of integral ideal norm counts, equality of Dedekind
zeta functions $\zeta_{E_1} = \zeta_{E_2}$, and equality of residues at $s = 1$; over $\mathbb{Q}$,
arithmetic equivalence is equivalent to agreement of Dedekind zeta functions on
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1\}$ or on all of $\mathbb{C}$, yielding Dedekind zeta
rigidity for Galois subextensions. It also supplies `[Nontrivial]` positive and negative witnesses
in the $S_3$-splitting field of $X^3 - 2$ over $\mathbb{Q}$.

## Main declarations

* `NumberField.Chebotarev.AreArithmeticallyEquivalent.exists_equiv_heightOneSpectrum`,
  `NumberField.Chebotarev.AreArithmeticallyEquivalent.natCard_ideal_absNorm_eq`,
  `NumberField.Chebotarev.AreArithmeticallyEquivalent.dedekindZeta_eq`,
  `NumberField.Chebotarev.AreArithmeticallyEquivalent.dedekindZeta_residue_eq`:
  prime-spectrum, ideal-norm-count, Dedekind zeta, and residue invariance under arithmetic
  equivalence over arbitrary base number fields.
* `NumberField.Chebotarev.areArithmeticallyEquivalent_rat_of_eqOn_dedekindZeta`,
  `NumberField.Chebotarev.areArithmeticallyEquivalent_rat_tfae`,
  `NumberField.Chebotarev.areArithmeticallyEquivalent_rat_iff_eqOn_dedekindZeta`,
  `NumberField.Chebotarev.areArithmeticallyEquivalent_rat_iff_dedekindZeta_eq`:
  Perlis's 3-way Dedekind zeta characterization of arithmetic equivalence over $\mathbb{Q}$.
* `NumberField.Chebotarev.dedekindZeta_eq_iff_eq_of_normal_rat`,
  `NumberField.Chebotarev.eqOn_dedekindZeta_iff_eq_of_normal_rat`:
  Dedekind zeta rigidity for Galois subextensions over $\mathbb{Q}$.
* `NumberField.Chebotarev.exists_ne_areArithmeticallyEquivalent_rat`,
  `NumberField.Chebotarev.not_areArithmeticallyEquivalent_rat_splittingField_cubic`:
  positive and negative `[Nontrivial]` witnesses for arithmetic equivalence and Dedekind zeta
  equality over $\mathbb{Q}$.
-/

public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField.Chebotarev

/-! ### Perlis's Dedekind zeta characterization of arithmetic equivalence -/

section DedekindZeta

open UniqueFactorizationMonoid Polynomial

private lemma exists_equiv_of_multiset_map_univ_eq {α β γ : Type*} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ e : α ≃ β, ∀ a : α, g (e a) = f a := by
  classical
  have hfib (c : γ) : Fintype.card {a : α // f a = c} = Fintype.card {b : β // g b = c} := by
    have hc := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.filter_val,
      Finset.card_val, Finset.card_val] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun a : α ↦ f a = c) =
        (Finset.univ.filter fun a : α ↦ c = f a) :=
      Finset.filter_congr fun _ _ ↦ eq_comm
    have h2 : (Finset.univ.filter fun b : β ↦ g b = c) =
        (Finset.univ.filter fun b : β ↦ c = g b) :=
      Finset.filter_congr fun _ _ ↦ eq_comm
    rw [h1, h2, hc]
  let efib (c : γ) : {a : α // f a = c} ≃ {b : β // g b = c} :=
    Fintype.equivOfCardEq (hfib c)
  let e : α ≃ β :=
    (Equiv.sigmaFiberEquiv f).symm.trans <|
      (Equiv.sigmaCongrRight efib).trans (Equiv.sigmaFiberEquiv g)
  exact ⟨e, fun a ↦ (efib (f a) ⟨a, rfl⟩).2⟩

private noncomputable def heightOneFactorizationEquiv {R : Type*} [CommRing R]
    [IsDedekindDomain R] :
    {I : Ideal R // I ≠ 0} ≃ (HeightOneSpectrum R →₀ ℕ) := by
  classical
  let toF (I : {I : Ideal R // I ≠ 0}) : HeightOneSpectrum R →₀ ℕ :=
    { support := (Ideal.finite_factors I.2).toFinset
      toFun := fun v ↦ Multiset.count v.asIdeal (normalizedFactors I.1)
      mem_support_toFun := fun v ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq, Multiset.count_eq_zero,
          not_not, mem_normalizedFactors_iff I.2]
        exact ⟨fun h ↦ ⟨v.prime, h⟩, fun h ↦ h.2⟩ }
  let invF (f : HeightOneSpectrum R →₀ ℕ) : {I : Ideal R // I ≠ 0} :=
    ⟨f.prod (fun v e ↦ v.asIdeal ^ e), by
      rw [Finsupp.prod, Finset.prod_ne_zero_iff]
      intro v _
      exact pow_ne_zero _ v.ne_bot⟩
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun I ↦ Subtype.ext ?_
      right_inv := fun f ↦ ?_ }
  · dsimp only [invF, toF]
    rw [Finsupp.prod]
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization I.2]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := (Ideal.finite_factors I.2).toFinset)]
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      exact (v.maxPowDividing_eq_pow_multiset_count I.2).symm
    · intro v hv
      rw [Function.mem_mulSupport, v.maxPowDividing_eq_pow_multiset_count I.2] at hv
      have hc : Multiset.count v.asIdeal (normalizedFactors I.1) ≠ 0 :=
        fun h0 ↦ hv (by rw [h0, pow_zero])
      exact (Set.Finite.mem_toFinset _).mpr
        ((mem_normalizedFactors_iff I.2).mp (Multiset.count_ne_zero.mp hc)).2
  · ext v
    dsimp only [toF, invF]
    have hdvd : v.asIdeal ^ f v ∣ f.prod (fun w e ↦ w.asIdeal ^ e) := by
      by_cases hv : v ∈ f.support
      · rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hv]
        exact dvd_mul_right _ _
      · rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
        exact one_dvd _
    have hnot_dvd_erase (s : Finset (HeightOneSpectrum R)) (hvs : v ∉ s) :
        ¬ v.asIdeal ∣ ∏ w ∈ s, w.asIdeal ^ f w := fun hcontr ↦ by
      obtain ⟨w, hw, hvw⟩ := Prime.exists_mem_finset_dvd v.prime hcontr
      have hvw' := (Prime.dvd_prime_iff_associated v.prime w.prime).mp
        (Prime.dvd_of_dvd_pow v.prime hvw)
      exact hvs (HeightOneSpectrum.ext (associated_iff_eq.mp hvw') ▸ hw)
    have hndvd : ¬ v.asIdeal ^ (f v + 1) ∣ f.prod (fun w e ↦ w.asIdeal ^ e) := by
      by_cases hv : v ∈ f.support
      · rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hv, pow_add, pow_one,
          mul_dvd_mul_iff_left (pow_ne_zero _ v.ne_bot)]
        exact hnot_dvd_erase _ (Finset.notMem_erase v f.support)
      · rw [Finsupp.notMem_support_iff.mp hv, zero_add, pow_one, Finsupp.prod]
        exact hnot_dvd_erase _ hv
    exact count_normalizedFactors_eq v.prime.irreducible (normalize_eq v.asIdeal) hdvd hndvd

private lemma absNorm_heightOneFactorizationEquiv_symm (K : Type*) [Field K] [NumberField K]
    (f : HeightOneSpectrum (𝓞 K) →₀ ℕ) :
    Ideal.absNorm (heightOneFactorizationEquiv.symm f).1 =
      f.prod (fun v e ↦ Ideal.absNorm v.asIdeal ^ e) := by
  change Ideal.absNorm (f.prod (fun v e ↦ v.asIdeal ^ e)) = _
  rw [Finsupp.prod, Finsupp.prod, map_prod]
  exact Finset.prod_congr rfl fun v _ ↦ map_pow _ _ _

private def heightOneSpectrumOverEquiv {K E : Type*} [Field K] [Field E] [Algebra K E] :
    HeightOneSpectrum (𝓞 E) ≃ Σ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭.asIdeal.primesOver (𝓞 E) where
  toFun P := ⟨P.under (𝓞 K), ⟨P.asIdeal, P.isPrime, ⟨HeightOneSpectrum.under_asIdeal (𝓞 K) P⟩⟩⟩
  invFun q := ⟨q.2.1, q.2.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot q.1.ne_bot q.2.1⟩
  left_inv P := by
    apply HeightOneSpectrum.ext
    rfl
  right_inv := by
    rintro ⟨𝔭, ⟨Q, hQ, hlo⟩⟩
    have hunder : (⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q⟩ :
        HeightOneSpectrum (𝓞 E)).under (𝓞 K) = 𝔭 :=
      HeightOneSpectrum.under_eq_iff_liesOver.mpr hlo
    dsimp only
    refine Sigma.ext hunder ((Subtype.heq_iff_coe_eq fun J ↦ ?_).mpr rfl)
    change J ∈ (HeightOneSpectrum.under (𝓞 K)
        (⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q⟩ :
          HeightOneSpectrum (𝓞 E))).asIdeal.primesOver (𝓞 E) ↔
      J ∈ 𝔭.asIdeal.primesOver (𝓞 E)
    rw [hunder]

private lemma natCard_ideal_absNorm_eq_nonzero {R : Type*} [CommRing R] [IsDedekindDomain R]
    {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal R // Ideal.absNorm I = n} =
      Nat.card {I : {I : Ideal R // I ≠ 0} // Ideal.absNorm I.1 = n} :=
  Nat.card_congr
    { toFun := fun I ↦ ⟨⟨I.1, fun h0 ↦ hn (I.2.symm.trans (by simp [h0]))⟩, I.2⟩
      invFun := fun I ↦ ⟨I.1.1, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

namespace AreArithmeticallyEquivalent

section OverNumberField

variable {K E₁ E₂ : Type*} [Field K] [NumberField K]
  [Field E₁] [NumberField E₁] [Algebra K E₁]
  [Field E₂] [NumberField E₂] [Algebra K E₂]

/-- Arithmetic equivalence over a number field $K$ induces an absolute-norm-preserving bijection
between the height-one prime spectra of $\mathcal{O}_{E_1}$ and $\mathcal{O}_{E_2}$. -/
theorem exists_equiv_heightOneSpectrum (h : AreArithmeticallyEquivalent K E₁ E₂) :
    ∃ Φ : HeightOneSpectrum (𝓞 E₁) ≃ HeightOneSpectrum (𝓞 E₂),
      ∀ P : HeightOneSpectrum (𝓞 E₁),
        Ideal.absNorm (Φ P).asIdeal = Ideal.absNorm P.asIdeal := by
  classical
  have : Module.Finite ℤ (𝓞 E₁) := Module.IsNoetherian.finite ℤ (𝓞 E₁)
  have : Module.Finite (𝓞 K) (𝓞 E₁) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 E₁)
  have : Module.Finite ℤ (𝓞 E₂) := Module.IsNoetherian.finite ℤ (𝓞 E₂)
  have : Module.Finite (𝓞 K) (𝓞 E₂) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 E₂)
  have hfib (𝔭 : HeightOneSpectrum (𝓞 K)) :
      ∃ e : 𝔭.asIdeal.primesOver (𝓞 E₁) ≃ 𝔭.asIdeal.primesOver (𝓞 E₂),
        ∀ P : 𝔭.asIdeal.primesOver (𝓞 E₁),
          (e P).1.inertiaDeg (𝓞 K) = P.1.inertiaDeg (𝓞 K) := by
    have hst := (areArithmeticallyEquivalent_iff K E₁ E₂).mp h 𝔭
    rw [splittingType_def, splittingType_def] at hst
    exact exists_equiv_of_multiset_map_univ_eq hst
  choose efib hefib using hfib
  let Φ : HeightOneSpectrum (𝓞 E₁) ≃ HeightOneSpectrum (𝓞 E₂) :=
    heightOneSpectrumOverEquiv.trans <|
      (Equiv.sigmaCongrRight efib).trans heightOneSpectrumOverEquiv.symm
  refine ⟨Φ, fun P ↦ ?_⟩
  let 𝔭 := P.under (𝓞 K)
  let P₁ : 𝔭.asIdeal.primesOver (𝓞 E₁) :=
    ⟨P.asIdeal, P.isPrime, ⟨HeightOneSpectrum.under_asIdeal (𝓞 K) P⟩⟩
  have : P₁.1.IsPrime := P₁.2.1
  have : P₁.1.LiesOver 𝔭.asIdeal := P₁.2.2
  have : (efib 𝔭 P₁).1.IsPrime := (efib 𝔭 P₁).2.1
  have : (efib 𝔭 P₁).1.LiesOver 𝔭.asIdeal := (efib 𝔭 P₁).2.2
  change Ideal.absNorm (efib 𝔭 P₁).1 = Ideal.absNorm P₁.1
  rw [← Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal (efib 𝔭 P₁).1,
    ← Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal P₁.1, hefib 𝔭 P₁]

/-- Arithmetically equivalent number fields over $K$ have equally many integral ideals of every
absolute norm $n \ge 0$. -/
theorem natCard_ideal_absNorm_eq (h : AreArithmeticallyEquivalent K E₁ E₂) (n : ℕ) :
    Nat.card {I : Ideal (𝓞 E₁) // Ideal.absNorm I = n} =
      Nat.card {I : Ideal (𝓞 E₂) // Ideal.absNorm I = n} := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Ideal.absNorm_eq_zero_iff]
  · obtain ⟨Φ, hΦ⟩ := h.exists_equiv_heightOneSpectrum
    let Ψ_f : (HeightOneSpectrum (𝓞 E₁) →₀ ℕ) ≃ (HeightOneSpectrum (𝓞 E₂) →₀ ℕ) :=
      (Finsupp.domCongr Φ).toEquiv
    let Ψ_nz : {I : Ideal (𝓞 E₁) // I ≠ 0} ≃ {I : Ideal (𝓞 E₂) // I ≠ 0} :=
      heightOneFactorizationEquiv.trans (Ψ_f.trans heightOneFactorizationEquiv.symm)
    have hΨ_norm (I : {I : Ideal (𝓞 E₁) // I ≠ 0}) :
        Ideal.absNorm (Ψ_nz I).1 = Ideal.absNorm I.1 := by
      set f := heightOneFactorizationEquiv I
      have hI : I = heightOneFactorizationEquiv.symm f :=
        (heightOneFactorizationEquiv.symm_apply_apply I).symm
      change Ideal.absNorm (heightOneFactorizationEquiv.symm (Ψ_f f)).1 = Ideal.absNorm I.1
      rw [hI, absNorm_heightOneFactorizationEquiv_symm, absNorm_heightOneFactorizationEquiv_symm,
        Finsupp.prod, Finsupp.prod]
      refine Finset.prod_bij (fun v _ ↦ Φ.symm v)
        (fun v hv ↦ by simpa [Ψ_f] using hv)
        (fun _ _ _ _ h ↦ Φ.symm.injective h)
        (fun w hw ↦ ⟨Φ w, by simpa [Ψ_f] using hw, Φ.symm_apply_apply w⟩)
        (fun v _ ↦ ?_)
      have hval : Ψ_f f v = f (Φ.symm v) := by
        simp [Ψ_f]
      have hv : Ideal.absNorm v.asIdeal = Ideal.absNorm (Φ.symm v).asIdeal := by
        simpa only [Φ.apply_symm_apply] using hΦ (Φ.symm v)
      rw [hval, hv]
    rw [natCard_ideal_absNorm_eq_nonzero (R := 𝓞 E₁) hn,
      natCard_ideal_absNorm_eq_nonzero (R := 𝓞 E₂) hn]
    exact Nat.card_congr (Ψ_nz.subtypeEquiv fun I ↦ by rw [hΨ_norm I])

/-- Arithmetically equivalent number fields over $K$ have identical Dedekind zeta functions
$\zeta_{E_1} = \zeta_{E_2}$ on all of $\mathbb{C}$. -/
theorem dedekindZeta_eq (h : AreArithmeticallyEquivalent K E₁ E₂) :
    NumberField.dedekindZeta E₁ = NumberField.dedekindZeta E₂ := by
  funext s
  rw [NumberField.dedekindZeta, NumberField.dedekindZeta]
  exact LSeries_congr (fun {n} _ ↦ by rw [h.natCard_ideal_absNorm_eq n]) s

/-- Arithmetically equivalent number fields over $K$ have equal Dedekind zeta residues at
$s = 1$. -/
theorem dedekindZeta_residue_eq (h : AreArithmeticallyEquivalent K E₁ E₂) :
    NumberField.dedekindZeta_residue E₁ = NumberField.dedekindZeta_residue E₂ := by
  have h1 := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT E₁
  have h2 := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT E₂
  rw [h.dedekindZeta_eq] at h1
  exact Complex.ofReal_injective (tendsto_nhds_unique h1 h2)

end OverNumberField

end AreArithmeticallyEquivalent

private lemma primeVonMangoldtCoeff_univ_rat_prime_pow (E : Type*) [Field E] [NumberField E]
    (𝔭 : HeightOneSpectrum (𝓞 ℚ)) {k : ℕ} (hk : 0 < k) :
    TauCeti.primeVonMangoldtCoeff E Set.univ (Ideal.absNorm 𝔭.asIdeal ^ k) =
      ((∑ d ∈ k.divisors, d * (splittingType ℚ E 𝔭).count d : ℕ) : ℝ) *
        Real.log (Ideal.absNorm 𝔭.asIdeal) := by
  classical
  rw [splittingType_def, Nat.cast_sum]
  have hp : (Ideal.absNorm 𝔭.asIdeal).Prime := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭
  set p := Ideal.absNorm 𝔭.asIdeal
  have hM : Module.Finite ℤ (𝓞 E) := Module.IsNoetherian.finite ℤ (𝓞 E)
  have hMOQ : Module.Finite (𝓞 ℚ) (𝓞 E) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 ℚ) (𝓞 E)
  let S : Finset (𝔭.asIdeal.primesOver (𝓞 E)) :=
    Finset.univ.filter (fun P ↦ P.1.inertiaDeg (𝓞 ℚ) ∈ k.divisors)
  let g (P : 𝔭.asIdeal.primesOver (𝓞 E)) : (Ideal (𝓞 E))⁰ :=
    ⟨P.1 ^ (k / P.1.inertiaDeg (𝓞 ℚ)),
      mem_nonZeroDivisors_of_ne_zero
        (pow_ne_zero _ (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot P.1))⟩
  have hg_mem : ∀ P ∈ S, g P ∈ TauCeti.normFiber E (p ^ k) := by
    intro P hP
    have hdvd : P.1.inertiaDeg (𝓞 ℚ) ∣ k :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hP).2
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver 𝔭.asIdeal := P.2.2
    rw [TauCeti.mem_normFiber]
    change Ideal.absNorm (P.1 ^ (k / P.1.inertiaDeg (𝓞 ℚ))) = p ^ k
    rw [map_pow, ← Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal P.1, ← pow_mul,
      Nat.mul_div_cancel' hdvd]
  have hg_inj : Set.InjOn g S := by
    intro P₁ hP₁ P₂ hP₂ hg
    have hdvd₁ : P₁.1.inertiaDeg (𝓞 ℚ) ∣ k :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hP₁).2
    have hr₁_pos : 0 < k / P₁.1.inertiaDeg (𝓞 ℚ) :=
      Nat.div_pos (Nat.le_of_dvd hk hdvd₁) (by
        have : P₁.1.IsPrime := P₁.2.1
        exact Ideal.inertiaDeg_pos P₁.1 (𝓞 ℚ))
    have hP₁_ne : P₁.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot P₁.1
    have hP₂_ne : P₂.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot P₂.1
    have hpow : P₁.1 ^ (k / P₁.1.inertiaDeg (𝓞 ℚ)) = P₂.1 ^ (k / P₂.1.inertiaDeg (𝓞 ℚ)) :=
      congrArg Subtype.val hg
    exact Subtype.ext (eq_of_prime_pow_eq (Ideal.prime_of_isPrime hP₁_ne P₁.2.1)
      (Ideal.prime_of_isPrime hP₂_ne P₂.2.1) hr₁_pos hpow)
  have hg_val : ∀ P ∈ S, TauCeti.primeVonMangoldtWeight E Set.univ (g P) =
      (P.1.inertiaDeg (𝓞 ℚ) : ℝ) * Real.log p := by
    intro P hP
    have hdvd : P.1.inertiaDeg (𝓞 ℚ) ∣ k :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hP).2
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver 𝔭.asIdeal := P.2.2
    have hP_ne : P.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot P.1
    have hr_pos : 0 < k / P.1.inertiaDeg (𝓞 ℚ) :=
      Nat.div_pos (Nat.le_of_dvd hk hdvd) (Ideal.inertiaDeg_pos P.1 (𝓞 ℚ))
    let P_hos : HeightOneSpectrum (𝓞 E) := ⟨P.1, P.2.1, hP_ne⟩
    rw [TauCeti.primeVonMangoldtWeight_of_pow_of_mem (𝔭 := P_hos) (Set.mem_univ _) hr_pos rfl]
    change Real.log (Ideal.absNorm P.1) = (P.1.inertiaDeg (𝓞 ℚ) : ℝ) * Real.log p
    rw [← Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal P.1, Nat.cast_pow, Real.log_pow]
  have hother : ∀ I ∈ TauCeti.normFiber E (p ^ k), I ∉ S.image g →
      TauCeti.primeVonMangoldtWeight E Set.univ I = 0 := by
    intro I hI hnot
    by_cases hpp : IsPrimePow (I : Ideal (𝓞 E))
    · exfalso
      obtain ⟨Q, r, hQprime, hr_pos, hQr⟩ := hpp
      have hQ_isPrime : Q.IsPrime := Ideal.isPrime_of_prime hQprime
      have hQ_ne : Q ≠ ⊥ := hQprime.ne_zero
      let Q_hos : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ_isPrime, hQ_ne⟩
      let 𝔮 : HeightOneSpectrum (𝓞 ℚ) := Q_hos.under (𝓞 ℚ)
      have hQ_lo : Q.LiesOver 𝔮.asIdeal := ⟨HeightOneSpectrum.under_asIdeal (𝓞 ℚ) Q_hos⟩
      have hq_prime : (Ideal.absNorm 𝔮.asIdeal).Prime := by
        rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact Rat.HeightOneSpectrum.prime_natGenerator 𝔮
      have hnorm : (Ideal.absNorm 𝔮.asIdeal) ^ (Q.inertiaDeg (𝓞 ℚ) * r) = p ^ k := by
        rw [pow_mul, Ideal.absNorm_pow_inertiaDeg 𝔮.asIdeal Q, ← map_pow, hQr]
        exact (TauCeti.mem_normFiber E).mp hI
      have hfr_pos : 0 < Q.inertiaDeg (𝓞 ℚ) * r :=
        Nat.mul_pos (Ideal.inertiaDeg_pos Q (𝓞 ℚ)) hr_pos
      have hqp : Ideal.absNorm 𝔮.asIdeal = p := by
        have hdvd_p : Ideal.absNorm 𝔮.asIdeal ∣ p ^ k :=
          ⟨(Ideal.absNorm 𝔮.asIdeal) ^ (Q.inertiaDeg (𝓞 ℚ) * r - 1), by
            rw [← pow_succ', Nat.sub_add_cancel hfr_pos, hnorm]⟩
        exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hdvd_p)
      have h𝔮𝔭 : 𝔮 = 𝔭 := by
        apply HeightOneSpectrum.ext
        rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔮.asIdeal,
          ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔭.asIdeal, hqp]
      have hQ_lo_𝔭 : Q.LiesOver 𝔭.asIdeal := h𝔮𝔭 ▸ hQ_lo
      let P : 𝔭.asIdeal.primesOver (𝓞 E) := ⟨Q, hQ_isPrime, hQ_lo_𝔭⟩
      have hfr_eq : P.1.inertiaDeg (𝓞 ℚ) * r = k := by
        rw [hqp] at hnorm
        exact Nat.pow_right_injective hp.two_le hnorm
      have hP_mem : P ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ P,
        Nat.mem_divisors.mpr ⟨⟨r, hfr_eq.symm⟩, hk.ne'⟩⟩
      have hr_div : k / P.1.inertiaDeg (𝓞 ℚ) = r := by
        rw [← hfr_eq, Nat.mul_div_cancel_left _ (Ideal.inertiaDeg_pos P.1 (𝓞 ℚ))]
      refine hnot (Finset.mem_image.mpr ⟨P, hP_mem, Subtype.ext ?_⟩)
      change P.1 ^ (k / P.1.inertiaDeg (𝓞 ℚ)) = (I : Ideal (𝓞 E))
      rw [hr_div, hQr]
    · exact TauCeti.primeVonMangoldtWeight_eq_zero_of_not_isPrimePow hpp
  rw [TauCeti.primeVonMangoldtCoeff_apply,
    ← Finset.sum_subset (Finset.image_subset_iff.mpr hg_mem) hother,
    Finset.sum_image hg_inj, Finset.sum_congr rfl hg_val, ← Finset.sum_mul]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : 𝔭.asIdeal.primesOver (𝓞 E) ↦
    P.1.inertiaDeg (𝓞 ℚ)) (fun P hP ↦ (Finset.mem_filter.mp hP).2)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.filter_filter, Multiset.count_map]
  have hfilt : (Finset.univ.filter fun P : 𝔭.asIdeal.primesOver (𝓞 E) ↦
      P.1.inertiaDeg (𝓞 ℚ) ∈ k.divisors ∧ P.1.inertiaDeg (𝓞 ℚ) = d) =
      Finset.univ.filter (fun P : 𝔭.asIdeal.primesOver (𝓞 E) ↦ d = P.1.inertiaDeg (𝓞 ℚ)) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hd, h.symm⟩⟩
  rw [hfilt, Finset.sum_congr rfl fun P hP ↦ by
      rw [← (Finset.mem_filter.mp hP).2],
    Finset.sum_const, nsmul_eq_mul, mul_comm, ← Finset.filter_val, ← Finset.card_val,
    Nat.cast_mul]

/-- If $\zeta_{E_1}(s) = \zeta_{E_2}(s)$ on the open half-plane $\{s \in \mathbb{C} \mid
\mathrm{Re}(s) > 1\}$, then $E_1$ and $E_2$ are arithmetically equivalent over $\mathbb{Q}$. -/
theorem areArithmeticallyEquivalent_rat_of_eqOn_dedekindZeta
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (hζ : Set.EqOn (NumberField.dedekindZeta E₁) (NumberField.dedekindZeta E₂)
      {s : ℂ | 1 < s.re}) :
    AreArithmeticallyEquivalent ℚ E₁ E₂ := by
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hderiv_eq : ∀ s : ℂ, 1 < s.re →
      deriv (NumberField.dedekindZeta E₁) s = deriv (NumberField.dedekindZeta E₂) s := by
    intro s hs
    rw [← derivWithin_of_isOpen hopen hs, ← derivWithin_of_isOpen hopen hs]
    exact derivWithin_congr hζ (hζ hs)
  let f₁ : ℕ → ℂ := fun n ↦ (TauCeti.primeVonMangoldtCoeff E₁ Set.univ n : ℂ)
  let f₂ : ℕ → ℂ := fun n ↦ (TauCeti.primeVonMangoldtCoeff E₂ Set.univ n : ℂ)
  have habs₁ : LSeries.abscissaOfAbsConv f₁ < ⊤ :=
    (TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := E₁) (s := 2)
      (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have habs₂ : LSeries.abscissaOfAbsConv f₂ < ⊤ :=
    (TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := E₂) (s := 2)
      (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hev : (fun x : ℝ ↦ LSeries f₁ x) =ᶠ[Filter.atTop] fun x : ℝ ↦ LSeries f₂ x := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [TauCeti.LSeries_primeVonMangoldtCoeff_univ_eq_deriv_dedekindZeta_div hx',
      TauCeti.LSeries_primeVonMangoldtCoeff_univ_eq_deriv_dedekindZeta_div hx',
      hderiv_eq x hx', hζ hx']
  have hcoeff (n : ℕ) (hn : n ≠ 0) :
      TauCeti.primeVonMangoldtCoeff E₁ Set.univ n =
        TauCeti.primeVonMangoldtCoeff E₂ Set.univ n :=
    Complex.ofReal_injective (LSeries.eq_of_LSeries_eventually_eq habs₁ habs₂ hev hn)
  rw [areArithmeticallyEquivalent_iff]
  intro 𝔭
  refine Multiset.eq_of_zero_notMem_of_forall_sum_divisors_mul_count_eq
    (zero_notMem_splittingType 𝔭) (zero_notMem_splittingType 𝔭) fun k hk ↦ ?_
  have hp : (Ideal.absNorm 𝔭.asIdeal).Prime := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭
  have hpk_ne : Ideal.absNorm 𝔭.asIdeal ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have heq := hcoeff (Ideal.absNorm 𝔭.asIdeal ^ k) hpk_ne
  rw [primeVonMangoldtCoeff_univ_rat_prime_pow E₁ 𝔭 hk,
    primeVonMangoldtCoeff_univ_rat_prime_pow E₂ 𝔭 hk] at heq
  have hlog_pos : 0 < Real.log (Ideal.absNorm 𝔭.asIdeal) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hlog_pos.ne' heq)

/-- **Perlis's Dedekind Zeta Characterization over $\mathbb{Q}$ (3-way TFAE).** Two arbitrary
number fields $E_1$ and $E_2$ are arithmetically equivalent over $\mathbb{Q}$ if and only if their
Dedekind zeta functions agree on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1\}$, if and only if
$\zeta_{E_1} = \zeta_{E_2}$ on all of $\mathbb{C}$. -/
theorem areArithmeticallyEquivalent_rat_tfae (E₁ E₂ : Type*)
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂] :
    List.TFAE [
      AreArithmeticallyEquivalent ℚ E₁ E₂,
      Set.EqOn (NumberField.dedekindZeta E₁) (NumberField.dedekindZeta E₂) {s : ℂ | 1 < s.re},
      NumberField.dedekindZeta E₁ = NumberField.dedekindZeta E₂] := by
  tfae_have 1 → 3 := AreArithmeticallyEquivalent.dedekindZeta_eq
  tfae_have 3 → 2 := fun h s _ ↦ congrFun h s
  tfae_have 2 → 1 := areArithmeticallyEquivalent_rat_of_eqOn_dedekindZeta
  tfae_finish

/-- Over $\mathbb{Q}$, arithmetic equivalence is equivalent to equality of Dedekind zeta functions
on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1\}$. -/
theorem areArithmeticallyEquivalent_rat_iff_eqOn_dedekindZeta
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂] :
    AreArithmeticallyEquivalent ℚ E₁ E₂ ↔
      Set.EqOn (NumberField.dedekindZeta E₁) (NumberField.dedekindZeta E₂) {s : ℂ | 1 < s.re} :=
  (areArithmeticallyEquivalent_rat_tfae E₁ E₂).out 1 2

/-- Over $\mathbb{Q}$, arithmetic equivalence is equivalent to global equality of Dedekind zeta
functions $\zeta_{E_1} = \zeta_{E_2}$. -/
theorem areArithmeticallyEquivalent_rat_iff_dedekindZeta_eq
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂] :
    AreArithmeticallyEquivalent ℚ E₁ E₂ ↔
      NumberField.dedekindZeta E₁ = NumberField.dedekindZeta E₂ :=
  (areArithmeticallyEquivalent_rat_tfae E₁ E₂).out 1 3

/-- **Dedekind zeta rigidity for Galois subextensions over $\mathbb{Q}$.** Inside a finite Galois
extension $M / \mathbb{Q}$, if $E_1 / \mathbb{Q}$ is normal, then $\zeta_{E_1} = \zeta_{E_2}$ if
and only if $E_1 = E_2$. -/
theorem dedekindZeta_eq_iff_eq_of_normal_rat {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {E₁ E₂ : IntermediateField ℚ M} [Normal ℚ E₁] :
    NumberField.dedekindZeta E₁ = NumberField.dedekindZeta E₂ ↔ E₁ = E₂ :=
  areArithmeticallyEquivalent_rat_iff_dedekindZeta_eq.symm.trans
    areArithmeticallyEquivalent_iff_eq_of_normal

/-- Over $\mathbb{Q}$, inside a finite Galois extension $M / \mathbb{Q}$ with $E_1 / \mathbb{Q}$
normal, agreement of Dedekind zeta functions on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1\}$
implies $E_1 = E_2$. -/
theorem eqOn_dedekindZeta_iff_eq_of_normal_rat {M : Type*} [Field M] [NumberField M]
    [IsGalois ℚ M] {E₁ E₂ : IntermediateField ℚ M} [Normal ℚ E₁] :
    Set.EqOn (NumberField.dedekindZeta E₁) (NumberField.dedekindZeta E₂) {s : ℂ | 1 < s.re} ↔
      E₁ = E₂ :=
  areArithmeticallyEquivalent_rat_iff_eqOn_dedekindZeta.symm.trans
    areArithmeticallyEquivalent_iff_eq_of_normal

end DedekindZeta

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

open Polynomial

private lemma finrank_splittingField_X_pow_three_sub_two :
    Module.finrank ℚ (X ^ 3 - 2 : ℚ[X]).SplittingField = 6 := by
  let _ : IsGalois ℚ (X ^ 3 - 2 : ℚ[X]).SplittingField :=
    IsGalois.of_separable_splitting_field TauCeti.irreducible_X_pow_three_sub_two.separable
  rw [← IsGalois.card_aut_eq_finrank]
  exact TauCeti.natCard_gal_X_pow_three_sub_two

/-- **Positive `[Nontrivial]` witness for arithmetic equivalence:** in the $S_3$-splitting field
$M$ of $X^3 - 2$ over $\mathbb{Q}$, there exist distinct conjugate cubic intermediate fields
$E_1 \neq E_2$ that are arithmetically equivalent over $\mathbb{Q}$ and share the same Dedekind
zeta function. -/
theorem exists_ne_areArithmeticallyEquivalent_rat :
    ∃ E₁ E₂ : IntermediateField ℚ (X ^ 3 - 2 : ℚ[X]).SplittingField,
      E₁ ≠ E₂ ∧ AreArithmeticallyEquivalent ℚ E₁ E₂ ∧
      NumberField.dedekindZeta E₁ = NumberField.dedekindZeta E₂ := by
  classical
  set f : ℚ[X] := X ^ 3 - 2
  let M := f.SplittingField
  let _ : IsGalois ℚ M :=
    IsGalois.of_separable_splitting_field TauCeti.irreducible_X_pow_three_sub_two.separable
  have hdeg_f : f.natDegree = 3 := by change (X ^ 3 - 2 : ℚ[X]).natDegree = 3; compute_degree!
  have hcard : Fintype.card (f.rootSet M) = 3 :=
    (Polynomial.card_rootSet_eq_natDegree TauCeti.irreducible_X_pow_three_sub_two.separable
      (SplittingField.splits f)).trans hdeg_f
  obtain ⟨⟨b, hb⟩⟩ := Fintype.card_pos_iff.mp (by rw [hcard]; norm_num)
  have hb_min : minpoly ℚ b = f :=
    (minpoly.eq_of_irreducible_of_monic TauCeti.irreducible_X_pow_three_sub_two
      (Polynomial.mem_rootSet.mp hb).2 (by monicity; norm_num)).symm
  let E₁ : IntermediateField ℚ M := IntermediateField.adjoin ℚ {b}
  have hdegE₁ : Module.finrank ℚ E₁ = 3 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral b), hb_min, hdeg_f]
  have hnot_norm : ¬ Normal ℚ E₁ := fun hnorm ↦ by
    let b' : E₁ := ⟨b, IntermediateField.mem_adjoin_simple_self ℚ b⟩
    have hspE := hnorm.splits b'
    have hmin_eq : minpoly ℚ b' = f := by
      rw [← minpoly.algHom_eq E₁.val E₁.val.injective]; exact hb_min
    rw [hmin_eq] at hspE
    have htop : E₁ = ⊤ := by
      rw [eq_top_iff, ← (isSplittingField_iff_intermediateField.mp
        (inferInstance : f.IsSplittingField ℚ M)).2, IntermediateField.adjoin_le_iff,
        ← hspE.image_rootSet E₁.val]
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have h6 : Module.finrank ℚ E₁ = 6 := by
      rw [htop]
      exact (IntermediateField.topEquiv (F := ℚ) (E := M)).toLinearEquiv.finrank_eq.trans
        finrank_splittingField_X_pow_three_sub_two
    omega
  rw [IntermediateField.normal_iff_forall_map_eq'] at hnot_norm
  push Not at hnot_norm
  obtain ⟨σ, hσ⟩ := hnot_norm
  have hAE : AreArithmeticallyEquivalent ℚ E₁ (E₁.map σ.toAlgHom) :=
    AreArithmeticallyEquivalent.of_algEquiv (IntermediateField.intermediateFieldMap σ E₁)
  exact ⟨E₁, E₁.map σ.toAlgHom, Ne.symm hσ, hAE, hAE.dedekindZeta_eq⟩

/-- **Negative `[Nontrivial]` witness for arithmetic equivalence:** $\mathbb{Q}$ and the
$S_3$-splitting field of $X^3 - 2$ over $\mathbb{Q}$ are **not** arithmetically equivalent over
$\mathbb{Q}$ and have distinct Dedekind zeta functions. -/
theorem not_areArithmeticallyEquivalent_rat_splittingField_cubic :
    ¬ AreArithmeticallyEquivalent ℚ ℚ (X ^ 3 - 2 : ℚ[X]).SplittingField ∧
      NumberField.dedekindZeta ℚ ≠
        NumberField.dedekindZeta (X ^ 3 - 2 : ℚ[X]).SplittingField := by
  have hnot : ¬ AreArithmeticallyEquivalent ℚ ℚ (X ^ 3 - 2 : ℚ[X]).SplittingField := fun h ↦ by
    have hdeg := h.finrank_eq
    rw [Module.finrank_self, finrank_splittingField_X_pow_three_sub_two] at hdeg
    omega
  exact ⟨hnot, fun hζ ↦ hnot (areArithmeticallyEquivalent_rat_iff_dedekindZeta_eq.mpr hζ)⟩

end Witnesses

end NumberField.Chebotarev
