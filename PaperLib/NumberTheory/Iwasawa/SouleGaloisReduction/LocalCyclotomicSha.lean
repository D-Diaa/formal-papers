module

public import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ModularShaDuality

import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerBrauerDescent
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic

/-!
# Local Cyclotomic Invariants and Minimal-Locus Shafarevich Cardinality Bounds

For an odd prime $r \ne 2$, a higher integer weight $i \ge 2$, and a base-universe number field
$F : \mathrm{Type}$, this module establishes under standard Lean axioms (`0` megatheorems) local
cyclotomic fixed-point vanishing and divisible Tate–Shafarevich cardinality bounds at the minimal
$r$-adic prime locus $S_r(F)$:

1. **Local cyclotomic fixed-point vanishing (`subsingleton_localFixed_large`)**: proves that
   $H^0(G_{F_v}, \mathbb{Q}_r / \mathbb{Z}_r(1 - i)) = 0$ for every $v \in S_r(F)$ whenever
   $r > [F : \mathbb{Q}] \cdot i + 2$, and bounds its cardinality by $r^{[F : \mathbb{Q}] + i}$
   for all odd primes $r \ne 2$ via $r$-adic binomial valuation lifting along the local cyclotomic
   tower.
2. **Minimal-locus divisible Shafarevich bounds (`card_outsideSha_le`, `ratThree_outsideSha_le`)**:
   combines finite-level Poitou–Tate Shafarevich bounds (`ModularShaDuality.card_modSha_le`) with
   divisible Bockstein pullback and integral-to-modular $H^2$ surjectivity to bound
   $\#\Sha^1(\mathcal{O}_{F, S_r}, \mathbb{Q}_r / \mathbb{Z}_r(1 - i))$, together with an
   unconditional closed $3$-adic cardinality bound over $\mathbb{Q}$.

## Main declarations

* `NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha.subsingleton_localFixed_large`
* `NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha.card_outsideSha_le`
* `NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha.ratThree_outsideSha_le`
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology ValuativeRel
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ModularShaDuality
open scoped AdicCompletionExtension BigOperators PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.EtaleSelmer NumberField
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open scoped PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl
open scoped PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement Pointwise Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSubsingletonZero
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instModulePadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG

/-! ### 2. Local Cyclotomic Fixed-Point Vanishing and Torsion Bounds -/

section LocalCyclotomicInvariants

private theorem surjective_algebraMap_int_ratIntegers :
    Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := fun x ↦ by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp x.2
  exact ⟨m, RingOfIntegers.ext hm⟩

private theorem rat_prime_eq_of_mem {r : ℕ} [hr : Fact r.Prime]
    (p₁ p₂ : HeightOneSpectrum (𝓞 ℚ)) (h₁ : (r : 𝓞 ℚ) ∈ p₁.asIdeal)
    (h₂ : (r : 𝓞 ℚ) ∈ p₂.asIdeal) : p₁ = p₂ := by
  have hcomap : ∀ p : HeightOneSpectrum (𝓞 ℚ), (r : 𝓞 ℚ) ∈ p.asIdeal →
      p.asIdeal.comap (algebraMap ℤ (𝓞 ℚ)) = Ideal.span {(r : ℤ)} := fun p hp ↦ by
    have hpr : (p.asIdeal.comap (algebraMap ℤ (𝓞 ℚ))).IsPrime :=
      p.asIdeal.comap_isPrime (algebraMap ℤ (𝓞 ℚ))
    refine ((Int.ideal_span_isMaximal_of_prime r).eq_of_le hpr.ne_top ?_).symm
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using hp
  apply HeightOneSpectrum.ext
  rw [← Ideal.map_comap_of_surjective _ surjective_algebraMap_int_ratIntegers p₁.asIdeal,
    ← Ideal.map_comap_of_surjective _ surjective_algebraMap_int_ratIntegers p₂.asIdeal,
    hcomap p₁ h₁, hcomap p₂ h₂]

private theorem card_primesAbove_le {r : ℕ} [Fact r.Prime] (F : Type) [Field F] [NumberField F] :
    Nat.card (primesAboveSet F r) ≤ Module.finrank ℚ F := by
  obtain ⟨v₀, hv₀⟩ := nonempty_primesAboveSet (ℓ := r) F
  let p_r : HeightOneSpectrum (𝓞 ℚ) := v₀.under (𝓞 ℚ)
  have hp_r : (r : 𝓞 ℚ) ∈ p_r.asIdeal := by
    rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap, map_natCast]
    exact mem_primesAboveSet_iff.mp hv₀
  let toLies : primesAboveSet F r →
      {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver p_r.asIdeal} :=
    fun v ↦ ⟨v.1, ⟨by
      have hv_r : (r : 𝓞 ℚ) ∈ (v.1.under (𝓞 ℚ)).asIdeal := by
        rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap, map_natCast]
        exact mem_primesAboveSet_iff.mp v.2
      exact congrArg HeightOneSpectrum.asIdeal (rat_prime_eq_of_mem _ _ hp_r hv_r)⟩⟩
  have hinj : Function.Injective toLies := fun v₁ v₂ h ↦ by
    have hval : (toLies v₁).1 = (toLies v₂).1 := congrArg Subtype.val h
    exact Subtype.ext hval
  let _ : Fintype {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver p_r.asIdeal} :=
    Fintype.ofFinite _
  have hle_card : Nat.card (primesAboveSet F r) ≤
      Fintype.card {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver p_r.asIdeal} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective toLies hinj
  have hcard_sum : Fintype.card {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver p_r.asIdeal} ≤
      ∑ w : {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver p_r.asIdeal},
        Module.finrank (p_r.adicCompletion ℚ) (w.1.adicCompletion F) := by
    calc Fintype.card {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver p_r.asIdeal}
        = ∑ _ : {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver p_r.asIdeal}, 1 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ ≤ ∑ w : {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver p_r.asIdeal},
            Module.finrank (p_r.adicCompletion ℚ) (w.1.adicCompletion F) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have _ : w.1.asIdeal.LiesOver p_r.asIdeal := w.2
          exact Module.finrank_pos
  exact (hle_card.trans hcard_sum).trans_eq
    (p_r.sum_finrank_adicCompletion_of_finite (K := ℚ) (B := 𝓞 F) (L := F))

private theorem adicCompletion_finrank_mul {K M L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L] [Algebra K M] [Algebra K L]
    [Algebra M L] [IsScalarTower K M L]
    (p : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 M)) (w : HeightOneSpectrum (𝓞 L))
    (hu : u.asIdeal.LiesOver p.asIdeal) (hwu : w.asIdeal.LiesOver u.asIdeal) :
    have _ : u.asIdeal.LiesOver p.asIdeal := hu
    have _ : w.asIdeal.LiesOver u.asIdeal := hwu
    have _ : w.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.trans w.asIdeal u.asIdeal p.asIdeal
    Module.finrank (p.adicCompletion K) (u.adicCompletion M) *
      Module.finrank (u.adicCompletion M) (w.adicCompletion L) =
      Module.finrank (p.adicCompletion K) (w.adicCompletion L) := by
  intro _ _ _
  have _ : IsScalarTower (p.adicCompletion K) (u.adicCompletion M) (w.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom p w,
        HeightOneSpectrum.algebraMap_eq_completionAlgHom u w,
        HeightOneSpectrum.algebraMap_eq_completionAlgHom p u]
      exact (AlgHom.congr_fun (HeightOneSpectrum.completionAlgHom_comp p u w) z).symm
  have _ : Module.Free (u.adicCompletion M) (w.adicCompletion L) := Module.Free.of_divisionRing _ _
  exact Module.finrank_mul_finrank (p.adicCompletion K) (u.adicCompletion M) (w.adicCompletion L)

private theorem le_mul_card_stabilizer_cyclotomic {r : ℕ} [hr : Fact r.Prime]
    (F : Type) [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesAboveSet F r) (k : ℕ) :
    let ζbar : AlgebraicClosure F := (primRootTower r F (k + 1)).1
    let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζbar}
    have _ : FiniteDimensional F E :=
      IntermediateField.adjoin.finiteDimensional
        (((primRootTower r F (k + 1)).2.isIntegral (pow_pos hr.out.pos (k + 1))).tower_top)
    have _ : NumberField E := NumberField.of_module_finite F E
    ∃ (w : HeightOneSpectrum (𝓞 E)), w.asIdeal.LiesOver v.asIdeal ∧
      r ^ k * (r - 1) ≤
        Module.finrank ℚ F * Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal) := by
  intro ζbar E _ _
  have hζbar : IsPrimitiveRoot ζbar (r ^ (k + 1)) := (primRootTower r F (k + 1)).2
  have _ : NeZero (r ^ (k + 1)) := ⟨(pow_pos hr.out.pos (k + 1)).ne'⟩
  have _ : IsCyclotomicExtension {r ^ (k + 1)} F E :=
    hζbar.intermediateField_adjoin_isCyclotomicExtension F
  have _ : IsGalois F E := IsCyclotomicExtension.isGalois {r ^ (k + 1)} F E
  obtain ⟨w, hw_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) v
  have hw_lies : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw_under.symm⟩
  have _ : w.asIdeal.LiesOver v.asIdeal := hw_lies
  refine ⟨w, hw_lies, ?_⟩
  let ζ_E : E := ⟨ζbar, IntermediateField.mem_adjoin_simple_self F ζbar⟩
  have hζ_E : IsPrimitiveRoot ζ_E (r ^ (k + 1)) := by
    refine IsPrimitiveRoot.of_map_of_injective ?_ E.val.injective
    exact hζbar
  let K₀ : IntermediateField ℚ E := IntermediateField.adjoin ℚ {ζ_E}
  have _ : FiniteDimensional ℚ K₀ :=
    IntermediateField.adjoin.finiteDimensional
      ((hζ_E.isIntegral (pow_pos hr.out.pos (k + 1))).tower_top)
  let _ : NumberField K₀ := ⟨⟩
  have hK₀ : IsCyclotomicExtension {r ^ (k + 1)} ℚ K₀ :=
    hζ_E.intermediateField_adjoin_isCyclotomicExtension ℚ
  let incK₀ : K₀ →ₐ[ℚ] E := K₀.val
  let _ : Algebra K₀ E := incK₀.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra (𝓞 K₀) (𝓞 E) := NumberField.inst_ringOfIntegersAlgebra K₀ E
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K₀) (𝓞 E) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      RingOfIntegers.ext (IsScalarTower.algebraMap_apply ℚ K₀ E (x : ℚ))
  let p_r : HeightOneSpectrum (𝓞 ℚ) := v.under (𝓞 ℚ)
  have _ : v.asIdeal.LiesOver p_r.asIdeal := ⟨rfl⟩
  have hp_r_mem : (r : 𝓞 ℚ) ∈ p_r.asIdeal := by
    rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap, map_natCast]
    exact mem_primesAboveSet_iff.mp hv
  let u : HeightOneSpectrum (𝓞 K₀) := w.under (𝓞 K₀)
  have _ : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have hw_pr : w.asIdeal.LiesOver p_r.asIdeal := Ideal.LiesOver.trans w.asIdeal v.asIdeal _
  have _ : w.asIdeal.LiesOver p_r.asIdeal := hw_pr
  have hu_lies_pr : u.asIdeal.LiesOver p_r.asIdeal := ⟨by
    change p_r.asIdeal = Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 K₀))
      (Ideal.comap (algebraMap (𝓞 K₀) (𝓞 E)) w.asIdeal)
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 ℚ) (𝓞 K₀) (𝓞 E)]
    exact hw_pr.over⟩
  have _ : u.asIdeal.LiesOver p_r.asIdeal := hu_lies_pr
  have hsub_u : Subsingleton {u' : HeightOneSpectrum (𝓞 K₀) // u'.asIdeal.LiesOver p_r.asIdeal} :=
    ⟨fun u₁ u₂ ↦ Subtype.ext <| HeightOneSpectrum.ext <| by
      have hlies_int : ∀ u' : {u' : HeightOneSpectrum (𝓞 K₀) // u'.asIdeal.LiesOver p_r.asIdeal},
          u'.1.asIdeal.LiesOver (Ideal.span {(r : ℤ)}) := fun u' ↦ ⟨by
        have hpr : (u'.1.asIdeal.comap (algebraMap ℤ (𝓞 K₀))).IsPrime :=
          u'.1.asIdeal.comap_isPrime _
        refine (Int.ideal_span_isMaximal_of_prime r).eq_of_le hpr.ne_top ?_
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
          show algebraMap ℤ (𝓞 K₀) (r : ℤ) = algebraMap (𝓞 ℚ) (𝓞 K₀) (r : 𝓞 ℚ) by simp]
        have hm : (r : 𝓞 ℚ) ∈ Ideal.under (𝓞 ℚ) u'.1.asIdeal := by
          rw [← u'.2.over]
          exact hp_r_mem
        exact Ideal.mem_comap.mp hm⟩
      have h1 := @IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver r k hr K₀ _ _
        hK₀ _ hK₀.zeta_spec u₁.1.asIdeal u₁.1.isPrime (hlies_int u₁)
      have h2 := @IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver r k hr K₀ _ _
        hK₀ _ hK₀.zeta_spec u₂.1.asIdeal u₂.1.isPrime (hlies_int u₂)
      exact h1.trans h2.symm⟩
  have hdeg_K₀ : Module.finrank (p_r.adicCompletion ℚ) (u.adicCompletion K₀) =
      r ^ k * (r - 1) := by
    let _ : Fintype {u' : HeightOneSpectrum (𝓞 K₀) // u'.asIdeal.LiesOver p_r.asIdeal} :=
      Fintype.ofFinite _
    have hsum := p_r.sum_finrank_adicCompletion_of_finite (K := ℚ) (B := 𝓞 K₀) (L := K₀)
    rw [Fintype.sum_subsingleton _ ⟨u, hu_lies_pr⟩] at hsum
    have hfin_K₀ : Module.finrank ℚ K₀ = r ^ k * (r - 1) := by
      rw [IsCyclotomicExtension.finrank K₀
        (Polynomial.cyclotomic.irreducible_rat (pow_pos hr.out.pos (k + 1))),
        Nat.totient_prime_pow_succ hr.out]
    exact hsum.trans hfin_K₀
  have hle_left : r ^ k * (r - 1) ≤
      Module.finrank (p_r.adicCompletion ℚ) (w.adicCompletion E) := by
    rw [← adicCompletion_finrank_mul p_r u w hu_lies_pr ⟨rfl⟩, hdeg_K₀]
    have : Module.IsTorsionFree (u.adicCompletion K₀) (w.adicCompletion E) :=
      Module.IsTorsionFree.of_smul_eq_zero fun a x h ↦ by
        rwa [Algebra.smul_def, mul_eq_zero, map_eq_zero] at h
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hdeg_Fv : Module.finrank (p_r.adicCompletion ℚ) (v.adicCompletion F) ≤
      Module.finrank ℚ F := by
    let _ : Fintype {v' : HeightOneSpectrum (𝓞 F) // v'.asIdeal.LiesOver p_r.asIdeal} :=
      Fintype.ofFinite _
    rw [← p_r.sum_finrank_adicCompletion_of_finite (K := ℚ) (B := 𝓞 F) (L := F)]
    exact Finset.single_le_sum (f := fun v' : {v' : HeightOneSpectrum (𝓞 F) //
        v'.asIdeal.LiesOver p_r.asIdeal} ↦
        Module.finrank (p_r.adicCompletion ℚ) (v'.1.adicCompletion F))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨v, ⟨rfl⟩⟩)
  rw [← adicCompletion_finrank_mul p_r v w ⟨rfl⟩ hw_lies] at hle_left
  rw [← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w] at hle_left
  exact hle_left.trans (Nat.mul_le_mul_right _ hdeg_Fv)

private theorem isUnit_padicInt_of_not_dvd {r : ℕ} [Fact r.Prime] {x : ℤ_[r]}
    (h : ¬ ((r : ℤ_[r]) ∣ x)) : IsUnit x := by
  by_contra hnu
  have hm : x ∈ IsLocalRing.maximalIdeal ℤ_[r] :=
    (IsLocalRing.mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr hnu)
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  exact h hm

/-- **Large-prime local cyclotomic fixed-point vanishing**:
for every prime `r > Module.finrank ℚ F * i + 2`, place `v ∈ primesAboveSet F r`, and weight
`2 ≤ i`, the local invariant group
`H0 (Field.absoluteGaloisGroup (v.adicCompletion F)) (DivisiblePadicTateTwist χ_v (1 - i))`
is a subsingleton. -/
theorem subsingleton_localFixed_large {r : ℕ} [hr : Fact r.Prime]
    (F : Type) [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesAboveSet F r) {i : ℕ} (hi : 2 ≤ i)
    (hr_large : Module.finrank ℚ F * i + 2 < r) :
    Subsingleton (H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter r (v.adicCompletion F))
        (1 - (i : ℤ)))) := by
  let K := v.adicCompletion F
  let d := Module.finrank ℚ F
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have _ : NeZero r := ⟨hr.out.ne_zero⟩
  have _ : NeZero (r ^ 1) := ⟨pow_ne_zero 1 hr.out.ne_zero⟩
  let ζbar : AlgebraicClosure F := (primRootTower r F 1).1
  have hζbar : IsPrimitiveRoot ζbar (r ^ 1) := (primRootTower r F 1).2
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζbar}
  have _ : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional
      ((hζbar.isIntegral (pow_pos hr.out.pos 1)).tower_top)
  let _ : NumberField E := NumberField.of_module_finite F E
  have _ : IsCyclotomicExtension {r ^ 1} F E :=
    hζbar.intermediateField_adjoin_isCyclotomicExtension F
  have _ : IsGalois F E := IsCyclotomicExtension.isGalois {r ^ 1} F E
  obtain ⟨w, hw_lies, hstab_le⟩ := le_mul_card_stabilizer_cyclotomic F hv 0
  have _ : w.asIdeal.LiesOver v.asIdeal := hw_lies
  let Stab := MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal
  have hi_lt_stab : i - 1 < Nat.card Stab := by
    rw [pow_zero, one_mul] at hstab_le
    have hmul : d * (i - 1) < r - 1 := by
      have hsub : d * (i - 1) + d = d * i := by
        calc d * (i - 1) + d = d * ((i - 1) + 1) := (Nat.mul_add_one d (i - 1)).symm
          _ = d * i := by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
      have hr_d : d * i + 2 < r := hr_large
      omega
    exact Nat.lt_of_mul_lt_mul_left (hmul.trans_le hstab_le)
  let κ_w : w.adicCompletion E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (w.adicCompletion E) (AlgebraicClosure K) := κ_w.toRingHom.toAlgebra
  have _ : IsScalarTower K (w.adicCompletion E) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (κ_w.commutes x).symm
  let ζ_E : E := ⟨ζbar, IntermediateField.mem_adjoin_simple_self F ζbar⟩
  have hζ_E_pow : ζ_E ^ r ^ 1 = 1 := Subtype.ext hζbar.pow_eq_one
  let z_K : AlgebraicClosure K := κ_w (algebraMap E (w.adicCompletion E) ζ_E)
  have hz_K_pow : z_K ^ r ^ 1 = 1 := by
    dsimp only [z_K]
    rw [← map_pow, ← map_pow, hζ_E_pow, map_one, map_one]
  let liftD (τ : Stab) : Field.absoluteGaloisGroup K :=
    ((HeightOneSpectrum.decompositionHom v w τ).liftNormal (AlgebraicClosure K)).restrictScalars K
  let toUnitZMod (τ : Stab) : (ZMod r)ˣ :=
    Units.map (ZMod.ringEquivCongr (pow_one r)).toMulEquiv.toMonoidHom
      (Units.map (PadicInt.toZModPow 1).toMonoidHom (localCyclotomicCharacter r K (liftD τ)))
  have hinj : Function.Injective toUnitZMod := fun τ₁ τ₂ heq ↦ by
    have heq1 : (((localCyclotomicCharacter r K (liftD τ₁) : ℤ_[r]ˣ) : ℤ_[r]).toZModPow 1).val =
        (((localCyclotomicCharacter r K (liftD τ₂) : ℤ_[r]ˣ) : ℤ_[r]).toZModPow 1).val := by
      have hmap := (Units.map_injective (MulEquiv.injective
        (ZMod.ringEquivCongr (pow_one r)).toMulEquiv)) heq
      exact congrArg ZMod.val (congrArg Units.val hmap)
    have hz_act : ∀ τ : Stab,
        κ_w (algebraMap E (w.adicCompletion E) (τ.1 ζ_E)) =
          z_K ^ (((localCyclotomicCharacter r K (liftD τ) : ℤ_[r]ˣ) : ℤ_[r]).toZModPow 1).val :=
      fun τ ↦ ((AlgEquiv.liftNormal_commutes _ _ _).trans
        (congrArg κ_w (HeightOneSpectrum.decompositionHom_algebraMap (v := v) τ ζ_E))).symm.trans
        (by
          rw [localCyclotomicCharacter_apply]
          exact cyclotomicCharacter.spec r (galAut (liftD τ)).toRingEquiv z_K hz_K_pow)
    have hζ_eq : τ₁.1 ζ_E = τ₂.1 ζ_E := (algebraMap E (w.adicCompletion E)).injective
      (κ_w.injective ((hz_act τ₁).trans (heq1 ▸ (hz_act τ₂).symm)))
    refine Subtype.ext (AlgEquiv.ext fun x ↦ ?_)
    let eqField : IntermediateField F E :=
      { τ₁.1.toAlgHom.equalizer τ₂.1.toAlgHom with
        inv_mem' := fun y hy ↦ by simp [map_inv₀, show τ₁.1 y = τ₂.1 y from hy] }
    have hle : E ≤ eqField.map E.val :=
      (IntermediateField.adjoin_le_iff.trans Set.singleton_subset_iff).mpr ⟨ζ_E, hζ_eq, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  have hex_τ : ∃ τ : Stab, toUnitZMod τ ^ (i - 1) ≠ 1 := by
    by_contra h_all
    push Not at h_all
    let P : Polynomial (ZMod r) := Polynomial.X ^ (i - 1) - Polynomial.C 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      omega
    let _ : Fintype Stab := Fintype.ofFinite _
    let imgSet : Finset (ZMod r) := Finset.univ.image (fun τ : Stab ↦ (toUnitZMod τ : ZMod r))
    have himg_card : imgSet.card = Nat.card Stab := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hinj (Units.ext h)), Finset.card_univ,
        Nat.card_eq_fintype_card]
    have hsub_roots : imgSet.val ≤ P.roots := by
      rw [Multiset.le_iff_subset imgSet.nodup]
      intro a ha
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp ha
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← Units.val_pow_eq_pow_val,
        h_all τ, Units.val_one, sub_self]
    have hcard_le : imgSet.card ≤ i - 1 :=
      (Multiset.card_le_card hsub_roots).trans
        ((Polynomial.card_roots' P).trans (by rw [Polynomial.natDegree_X_pow_sub_C]))
    rw [himg_card] at hcard_le
    exact (not_le_of_gt hi_lt_stab) hcard_le
  obtain ⟨τ, hτ_ne⟩ := hex_τ
  let h := liftD τ
  let u : ℤ_[r]ˣ := continuousLocalCyclotomicCharacter r K h ^ (1 - (i : ℤ))
  have hc_unit : IsUnit ((u : ℤ_[r]) - 1) := by
    apply isUnit_padicInt_of_not_dvd
    intro hdvd
    have hker : (u : ℤ_[r]) - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
      exact hdvd
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_one] at hker
    have hu1 : Units.map (PadicInt.toZModPow 1).toMonoidHom u = 1 := Units.ext hker
    have hu_eq : u = (continuousLocalCyclotomicCharacter r K h ^ (i - 1))⁻¹ := by
      dsimp only [u]
      rw [← zpow_natCast, ← zpow_neg]
      congr 1
      omega
    have hinv1 : Units.map (PadicInt.toZModPow 1).toMonoidHom
        (continuousLocalCyclotomicCharacter r K h ^ (i - 1)) = 1 := by
      have hmap := congrArg (Units.map (PadicInt.toZModPow 1).toMonoidHom) hu_eq
      rw [hu1, map_inv, eq_comm, inv_eq_one] at hmap
      exact hmap
    apply hτ_ne
    dsimp only [toUnitZMod]
    rw [← map_pow, ← map_pow, ← continuousLocalCyclotomicCharacter_apply, hinv1, map_one]
  obtain ⟨u_c, hu_c⟩ := hc_unit
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  suffices h0 : ∀ z : H0 (Field.absoluteGaloisGroup K)
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter r K) (1 - (i : ℤ))), z = 0 by
    rw [h0 z₁, h0 z₂]
  intro z
  apply Subtype.ext
  apply DivisiblePadicTateTwist.ext
  have hz_fix : (h • z.1).val = z.1.val := congrArg DivisiblePadicTateTwist.val
    ((FixedPoints.mem_addSubgroup (Field.absoluteGaloisGroup K) _ z.1).mp z.2 h)
  rw [DivisiblePadicTateTwist.val_smul] at hz_fix
  have hkill : ((u : ℤ_[r]) - 1) • z.1.val = 0 := by
    rw [sub_smul, one_smul, hz_fix, sub_self]
  rw [← hu_c] at hkill
  change z.1.val = 0
  calc z.1.val = ((u_c⁻¹ * u_c : ℤ_[r]ˣ) : ℤ_[r]) • z.1.val := by
        rw [inv_mul_cancel, Units.val_one, one_smul]
    _ = ((u_c⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) • ((u_c : ℤ_[r]) • z.1.val) := by rw [Units.val_mul, mul_smul]
    _ = 0 := by rw [hkill, smul_zero]

private theorem pow_coprime_not_dvd_sub_one {r : ℕ} [hr : Fact r.Prime] {y : ℤ_[r]}
    (hy : (r : ℤ_[r]) ∣ y) {m : ℕ} (hndvd : ¬ ((r : ℤ_[r]) ^ m ∣ y))
    {q : ℕ} (hcop : Nat.Coprime r q) :
    (r : ℤ_[r]) ∣ ((1 + y) ^ q - 1) ∧ ¬ ((r : ℤ_[r]) ^ m ∣ ((1 + y) ^ q - 1)) := by
  have hgeom : (1 + y) ^ q - 1 = y * ∑ j ∈ Finset.range q, (1 + y) ^ j := by
    have h1 := geom_sum_mul (1 + y) q
    rw [add_sub_cancel_left] at h1
    rw [← h1, mul_comm]
  let S_q : ℤ_[r] := ∑ j ∈ Finset.range q, (1 + y) ^ j
  have hS_unit : IsUnit S_q := by
    apply isUnit_padicInt_of_not_dvd
    intro hdvd_S
    have _ : NeZero (r ^ 1) := ⟨pow_ne_zero 1 hr.out.ne_zero⟩
    have hy0 : PadicInt.toZModPow 1 y = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
      exact hy
    have hS0 : PadicInt.toZModPow 1 S_q = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
      exact hdvd_S
    have hSq : PadicInt.toZModPow 1 S_q = (q : ZMod (r ^ 1)) := by
      dsimp only [S_q]
      rw [map_sum]
      have h1 : ∀ j ∈ Finset.range q, PadicInt.toZModPow 1 ((1 + y) ^ j) = 1 := fun j _ ↦ by
        rw [map_pow, map_add, map_one, hy0, add_zero, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_one]
    rw [hSq, pow_one] at hS0
    have hdvd_q : r ∣ q := (ZMod.natCast_eq_zero_iff q r).mp hS0
    exact hr.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ( dvd_refl r ) hdvd_q)
  rw [hgeom]
  refine ⟨dvd_mul_of_dvd_left hy S_q, fun hdvd ↦ hndvd ?_⟩
  obtain ⟨u, hu⟩ := hS_unit
  change (r : ℤ_[r]) ^ m ∣ y * S_q at hdvd
  rw [← hu] at hdvd
  obtain ⟨t, ht⟩ := hdvd
  exact ⟨t * ((u⁻¹ : ℤ_[r]ˣ) : ℤ_[r]), by
    calc y = y * ((u * u⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) := by rw [mul_inv_cancel, Units.val_one, mul_one]
      _ = (y * (u : ℤ_[r])) * ((u⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) := by rw [Units.val_mul, mul_assoc]
      _ = (r : ℤ_[r]) ^ m * (t * ((u⁻¹ : ℤ_[r]ˣ) : ℤ_[r])) := by rw [ht, mul_assoc]⟩

private theorem pow_prime_not_dvd_sub_one {r : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2)
    {y : ℤ_[r]} (hy : (r : ℤ_[r]) ∣ y) {m : ℕ} (hndvd : ¬ ((r : ℤ_[r]) ^ m ∣ y)) :
    (r : ℤ_[r]) ∣ ((1 + y) ^ r - 1) ∧ ¬ ((r : ℤ_[r]) ^ (m + 1) ∣ ((1 + y) ^ r - 1)) := by
  have hr3 : 3 ≤ r := by
    have h2 := hr.out.two_le
    omega
  have hsum : (1 + y) ^ r - 1 - (r : ℤ_[r]) * y =
      ∑ k ∈ (Finset.range (r + 1)).filter (2 ≤ ·), (r.choose k : ℤ_[r]) * y ^ k := by
    rw [add_comm 1 y, add_pow]
    have h1 : ∀ k ∈ Finset.range (r + 1),
        y ^ k * (1 : ℤ_[r]) ^ (r - k) * (r.choose k : ℤ_[r]) =
          (r.choose k : ℤ_[r]) * y ^ k := fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
    rw [Finset.sum_congr rfl h1]
    have hsplit : Finset.range (r + 1) =
        insert 0 (insert 1 ((Finset.range (r + 1)).filter (2 ≤ ·))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
      omega
    have h0_nin : 0 ∉ insert 1 ((Finset.range (r + 1)).filter (2 ≤ ·)) := by simp
    have h1_nin : 1 ∉ (Finset.range (r + 1)).filter (2 ≤ ·) := by simp
    conv_lhs => rw [hsplit, Finset.sum_insert h0_nin, Finset.sum_insert h1_nin]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    ring
  have hdvd_rem : (r : ℤ_[r]) * y ^ 2 ∣ (1 + y) ^ r - 1 - (r : ℤ_[r]) * y := by
    rw [hsum]
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hk_mem := Finset.mem_filter.mp hk
    have hk_lt : k < r + 1 := Finset.mem_range.mp hk_mem.1
    have hk_ge : 2 ≤ k := hk_mem.2
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hlt_r | hk_eq
    · obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hr.out (by omega : k ≠ 0) hlt_r
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
      rw [hc, Nat.cast_mul, pow_add]
      exact ⟨(c : ℤ_[r]) * y ^ d, by ring⟩
    · rw [hk_eq, Nat.choose_self, Nat.cast_one, one_mul]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr3
      obtain ⟨t, ht⟩ := hy
      have hexp : y ^ r = y ^ (2 + (1 + d)) := congrArg (y ^ ·) (by omega)
      rw [hexp, pow_add, pow_add, pow_one, ht]
      exact ⟨t * ((r : ℤ_[r]) * t) ^ d, by ring⟩
  obtain ⟨t, ht⟩ := hdvd_rem
  have hfac : (1 + y) ^ r - 1 = (r : ℤ_[r]) * y * (1 + y * t) := by
    have h1 := eq_add_of_sub_eq ht
    rw [h1]
    ring
  have hu : IsUnit (1 + y * t) := by
    apply isUnit_padicInt_of_not_dvd
    intro hdvd_u
    have hdvd_1 : (r : ℤ_[r]) ∣ 1 := by
      have hsub : (1 : ℤ_[r]) = (1 + y * t) - y * t := by ring
      rw [hsub]
      exact dvd_sub hdvd_u (dvd_mul_of_dvd_left hy t)
    obtain ⟨v_inv, hv_inv⟩ := hdvd_1
    have hnorm := congrArg norm hv_inv
    rw [norm_one, norm_mul] at hnorm
    have hle : ‖(r : ℤ_[r])‖ * ‖v_inv‖ ≤ ‖(r : ℤ_[r])‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one v_inv)
    exact (not_lt_of_ge (hnorm.le.trans hle)) PadicInt.norm_p_lt_one
  rw [hfac]
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_right (r : ℤ_[r]) y) _, fun hdvd ↦ hndvd ?_⟩
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq] at hdvd
  obtain ⟨s, hs⟩ := hdvd
  have hry : (r : ℤ_[r]) * y = (r : ℤ_[r]) ^ (m + 1) * (s * ((u⁻¹ : ℤ_[r]ˣ) : ℤ_[r])) := by
    calc (r : ℤ_[r]) * y = ((r : ℤ_[r]) * y) * ((u * u⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) := by
          rw [mul_inv_cancel, Units.val_one, mul_one]
      _ = ((r : ℤ_[r]) * y * (u : ℤ_[r])) * ((u⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) := by
          rw [Units.val_mul]
          ring
      _ = (r : ℤ_[r]) ^ (m + 1) * (s * ((u⁻¹ : ℤ_[r]ˣ) : ℤ_[r])) := by rw [hs, mul_assoc]
  rw [pow_succ', mul_assoc] at hry
  have hr_ne : (r : ℤ_[r]) ≠ 0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  exact ⟨s * ((u⁻¹ : ℤ_[r]ˣ) : ℤ_[r]), mul_left_cancel₀ hr_ne hry⟩

private theorem pow_prime_iter_not_dvd_sub_one {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    ∀ (b : ℕ) {y : ℤ_[r]} (_ : (r : ℤ_[r]) ∣ y) {m : ℕ} (_ : ¬ ((r : ℤ_[r]) ^ m ∣ y)),
      ¬ ((r : ℤ_[r]) ^ (m + b) ∣ ((1 + y) ^ (r ^ b) - 1))
  | 0, y, _, m, hndvd => by
    rw [pow_zero, pow_one, add_sub_cancel_left, add_zero]
    exact hndvd
  | b + 1, y, hy, m, hndvd => by
    obtain ⟨hy', hndvd'⟩ := pow_prime_not_dvd_sub_one hr2 hy hndvd
    have hstep := pow_prime_iter_not_dvd_sub_one hr2 b hy' hndvd'
    have hpow : (1 + y) ^ (r ^ (b + 1)) = (1 + ((1 + y) ^ r - 1)) ^ (r ^ b) := by
      have hbase : 1 + ((1 + y) ^ r - 1) = (1 + y) ^ r := by ring
      rw [hbase, ← pow_mul, ← pow_succ']
    rw [hpow, show m + (b + 1) = (m + 1) + b by omega]
    exact hstep

private theorem exists_pow_coprime_decomp {r : ℕ} (hr : r.Prime) :
    ∀ {m : ℕ}, 0 < m → ∃ b q : ℕ, m = r ^ b * q ∧ Nat.Coprime r q := fun {m} ↦ by
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro hm
  by_cases hdvd : r ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hm
    obtain ⟨b, q, hk_eq, hcop⟩ := ih k (lt_mul_of_one_lt_left hk_pos hr.one_lt) hk_pos
    exact ⟨b + 1, q, by rw [hk_eq, pow_succ', mul_assoc], hcop⟩
  · exact ⟨0, m, (one_mul m).symm, hr.coprime_iff_not_dvd.mpr hdvd⟩

private theorem finite_and_card_localFixed_le {r : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2)
    (F : Type) [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesAboveSet F r) {i : ℕ} (hi : 2 ≤ i) :
    Finite (H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter r (v.adicCompletion F))
        (1 - (i : ℤ)))) ∧
    Nat.card (H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter r (v.adicCompletion F))
        (1 - (i : ℤ)))) ≤ r ^ (Module.finrank ℚ F + i) := by
  let K := v.adicCompletion F
  let d := Module.finrank ℚ F
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hr3 : 3 ≤ r := by
    have h2 := hr.out.two_le
    omega
  have _ : NeZero r := ⟨hr.out.ne_zero⟩
  have _ : NeZero (r ^ 1) := ⟨pow_ne_zero 1 hr.out.ne_zero⟩
  have _ : NeZero (r ^ (d + 1)) := ⟨pow_ne_zero (d + 1) hr.out.ne_zero⟩
  let ζbar : AlgebraicClosure F := (primRootTower r F (d + 1)).1
  have hζbar : IsPrimitiveRoot ζbar (r ^ (d + 1)) := (primRootTower r F (d + 1)).2
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζbar}
  have _ : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional
      ((hζbar.isIntegral (pow_pos hr.out.pos (d + 1))).tower_top)
  let _ : NumberField E := NumberField.of_module_finite F E
  have _ : IsCyclotomicExtension {r ^ (d + 1)} F E :=
    hζbar.intermediateField_adjoin_isCyclotomicExtension F
  have _ : IsGalois F E := IsCyclotomicExtension.isGalois {r ^ (d + 1)} F E
  obtain ⟨w, hw_lies, hstab_le⟩ := le_mul_card_stabilizer_cyclotomic F hv d
  have _ : w.asIdeal.LiesOver v.asIdeal := hw_lies
  let Stab := MulAction.stabilizer (E ≃ₐ[F] E) w.asIdeal
  have hr_lt_stab : r - 1 < Nat.card Stab := by
    have hd_lt_pow : d < r ^ d :=
      (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ r) d)
    have hmul : d * (r - 1) < r ^ d * (r - 1) :=
      Nat.mul_lt_mul_of_pos_right hd_lt_pow (by omega : 0 < r - 1)
    exact Nat.lt_of_mul_lt_mul_left (hmul.trans_le hstab_le)
  let κ_w : w.adicCompletion E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (w.adicCompletion E) (AlgebraicClosure K) := κ_w.toRingHom.toAlgebra
  have _ : IsScalarTower K (w.adicCompletion E) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (κ_w.commutes x).symm
  let ζ_E : E := ⟨ζbar, IntermediateField.mem_adjoin_simple_self F ζbar⟩
  have hζ_E_pow : ζ_E ^ r ^ (d + 1) = 1 := Subtype.ext hζbar.pow_eq_one
  let z_K : AlgebraicClosure K := κ_w (algebraMap E (w.adicCompletion E) ζ_E)
  have hz_K : IsPrimitiveRoot z_K (r ^ (d + 1)) := by
    have hζ_prim : IsPrimitiveRoot ζ_E (r ^ (d + 1)) :=
      IsPrimitiveRoot.of_map_of_injective hζbar E.val.injective
    exact (hζ_prim.map_of_injective (algebraMap E (w.adicCompletion E)).injective).map_of_injective
      κ_w.injective
  let liftD (τ : Stab) : Field.absoluteGaloisGroup K :=
    ((HeightOneSpectrum.decompositionHom v w τ).liftNormal (AlgebraicClosure K)).restrictScalars K
  let toMod1 (τ : Stab) : (ZMod r)ˣ :=
    Units.map (ZMod.ringEquivCongr (pow_one r)).toMulEquiv.toMonoidHom
      (Units.map (PadicInt.toZModPow 1).toMonoidHom (localCyclotomicCharacter r K (liftD τ)))
  have hnot_inj : ¬ Function.Injective toMod1 := fun hinj ↦ by
    have hcard_u : Nat.card (ZMod r)ˣ = r - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
    exact (not_le_of_gt hr_lt_stab)
      ((Nat.card_le_card_of_injective toMod1 hinj).trans_eq hcard_u)
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨τ₁, τ₂, hmod1_eq, hτ_ne⟩ := hnot_inj
  let h : Field.absoluteGaloisGroup K := liftD τ₁ * (liftD τ₂)⁻¹
  let u : ℤ_[r]ˣ := continuousLocalCyclotomicCharacter r K h
  let y : ℤ_[r] := (u : ℤ_[r]) - 1
  have hy_dvd : (r : ℤ_[r]) ∣ y := by
    have hmap1 : Units.map (PadicInt.toZModPow 1).toMonoidHom
        (localCyclotomicCharacter r K (liftD τ₁)) =
        Units.map (PadicInt.toZModPow 1).toMonoidHom
          (localCyclotomicCharacter r K (liftD τ₂)) :=
      Units.map_injective (MulEquiv.injective (ZMod.ringEquivCongr (pow_one r)).toMulEquiv)
        hmod1_eq
    have hu1 : Units.map (PadicInt.toZModPow 1).toMonoidHom u = 1 := by
      dsimp only [u, h]
      rw [map_mul, map_inv, continuousLocalCyclotomicCharacter_apply,
        continuousLocalCyclotomicCharacter_apply, map_mul, map_inv, hmap1, mul_inv_cancel]
    have hker : y ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
      exact congrArg Units.val hu1
    rwa [PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton] at hker
  have hy_ndvd : ¬ ((r : ℤ_[r]) ^ (d + 1) ∣ y) := fun hdvd ↦ hτ_ne <| by
    have hker : y ∈ RingHom.ker (PadicInt.toZModPow (d + 1)) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact hdvd
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hker
    have hu_eq : Units.map (PadicInt.toZModPow (d + 1)).toMonoidHom u = 1 := Units.ext hker
    have h12 : Units.map (PadicInt.toZModPow (d + 1)).toMonoidHom
        (localCyclotomicCharacter r K (liftD τ₁)) =
        Units.map (PadicInt.toZModPow (d + 1)).toMonoidHom
          (localCyclotomicCharacter r K (liftD τ₂)) := by
      dsimp only [u, h] at hu_eq
      rw [map_mul, map_inv, continuousLocalCyclotomicCharacter_apply,
        continuousLocalCyclotomicCharacter_apply, map_mul, map_inv, mul_inv_eq_one] at hu_eq
      exact hu_eq
    have hval12 : (((localCyclotomicCharacter r K (liftD τ₁) : ℤ_[r]ˣ) : ℤ_[r]).toZModPow
        (d + 1)).val =
        (((localCyclotomicCharacter r K (liftD τ₂) : ℤ_[r]ˣ) : ℤ_[r]).toZModPow (d + 1)).val :=
      congrArg ZMod.val (congrArg Units.val h12)
    have hz_act : ∀ τ : Stab,
        κ_w (algebraMap E (w.adicCompletion E) (τ.1 ζ_E)) =
          z_K ^ (((localCyclotomicCharacter r K (liftD τ) : ℤ_[r]ˣ) :
            ℤ_[r]).toZModPow (d + 1)).val :=
      fun τ ↦ ((AlgEquiv.liftNormal_commutes _ _ _).trans
        (congrArg κ_w (HeightOneSpectrum.decompositionHom_algebraMap (v := v) τ ζ_E))).symm.trans
        (by
          rw [localCyclotomicCharacter_apply]
          exact cyclotomicCharacter.spec r (galAut (liftD τ)).toRingEquiv z_K hz_K.pow_eq_one)
    have hζ_eq : τ₁.1 ζ_E = τ₂.1 ζ_E := (algebraMap E (w.adicCompletion E)).injective
      (κ_w.injective ((hz_act τ₁).trans (hval12 ▸ (hz_act τ₂).symm)))
    refine Subtype.ext (AlgEquiv.ext fun x ↦ ?_)
    let eqField : IntermediateField F E :=
      { τ₁.1.toAlgHom.equalizer τ₂.1.toAlgHom with
        inv_mem' := fun a ha ↦ by simp [map_inv₀, show τ₁.1 a = τ₂.1 a from ha] }
    have hle : E ≤ eqField.map E.val :=
      (IntermediateField.adjoin_le_iff.trans Set.singleton_subset_iff).mpr ⟨ζ_E, hζ_eq, rfl⟩
    obtain ⟨a, ha, hax⟩ := hle x.2
    exact (Subtype.ext hax : a = x) ▸ ha
  obtain ⟨b, q, hbq_eq, hcop_q⟩ := exists_pow_coprime_decomp hr.out (by omega : 0 < i - 1)
  have hb_lt : b < i := by
    have hrb_le : r ^ b ≤ i - 1 := by
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hbq_eq; omega
      calc r ^ b = r ^ b * 1 := (mul_one _).symm
        _ ≤ r ^ b * q := Nat.mul_le_mul_left _ hq_pos
        _ = i - 1 := hbq_eq.symm
    exact (Nat.lt_pow_self hr.out.one_lt).trans_le (hrb_le.trans (by omega))
  obtain ⟨hyq_dvd, hyq_ndvd⟩ := pow_coprime_not_dvd_sub_one hy_dvd hy_ndvd hcop_q
  have hpow_ndvd : ¬ ((r : ℤ_[r]) ^ (d + 1 + b) ∣ ((u : ℤ_[r]) ^ (i - 1) - 1)) := by
    have hu_y : (u : ℤ_[r]) = 1 + y := by dsimp only [y]; ring
    have hpow_eq : (1 + y) ^ (i - 1) = (1 + ((1 + y) ^ q - 1)) ^ (r ^ b) := by
      have hbase : 1 + ((1 + y) ^ q - 1) = (1 + y) ^ q := by ring
      rw [hbase, ← pow_mul, mul_comm q (r ^ b), ← hbq_eq]
    rw [hu_y, hpow_eq]
    exact pow_prime_iter_not_dvd_sub_one hr2 b hyq_dvd hyq_ndvd
  let c : ℤ_[r] := ((u ^ (1 - (i : ℤ)) : ℤ_[r]ˣ) : ℤ_[r]) - 1
  have hc_ndvd : ¬ ((r : ℤ_[r]) ^ (d + i + 1) ∣ c) := fun hdvd ↦ hpow_ndvd <| by
    have hexp : u ^ (1 - (i : ℤ)) = (u ^ (i - 1))⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      congr 1
      omega
    have hc_rel : ((u : ℤ_[r]) ^ (i - 1) - 1) = -((u ^ (i - 1) : ℤ_[r]ˣ) : ℤ_[r]) * c := by
      dsimp only [c]
      rw [hexp]
      calc ((u : ℤ_[r]) ^ (i - 1) - 1)
          = ((u ^ (i - 1) : ℤ_[r]ˣ) : ℤ_[r]) -
              ((u ^ (i - 1) * (u ^ (i - 1))⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) := by
              rw [mul_inv_cancel, Units.val_one, Units.val_pow_eq_pow_val]
        _ = -((u ^ (i - 1) : ℤ_[r]ˣ) : ℤ_[r]) *
              ((((u ^ (i - 1))⁻¹ : ℤ_[r]ˣ) : ℤ_[r]) - 1) := by
              rw [Units.val_mul]
              ring
    have hdvd_le : (r : ℤ_[r]) ^ (d + 1 + b) ∣ (r : ℤ_[r]) ^ (d + i + 1) :=
      pow_dvd_pow _ (by omega)
    rw [hc_rel]
    exact dvd_mul_of_dvd_right (hdvd_le.trans hdvd) _
  have hc_ne : c ≠ 0 := fun h0 ↦ hc_ndvd (h0 ▸ dvd_zero _)
  have hval_le : c.valuation ≤ d + i := by
    by_contra hgt
    have hle : d + i + 1 ≤ c.valuation := by omega
    have hdvd_val : (r : ℤ_[r]) ^ c.valuation ∣ c :=
      ⟨↑(PadicInt.unitCoeff hc_ne), (PadicInt.unitCoeff_spec hc_ne).trans (mul_comm _ _)⟩
    exact hc_ndvd ((pow_dvd_pow (r : ℤ_[r]) hle).trans hdvd_val)
  obtain ⟨q_val, hq_val⟩ := PadicInt.dvd_pow_valuation hc_ne
  have hkill_all : ∀ z : H0 (Field.absoluteGaloisGroup K)
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter r K) (1 - (i : ℤ))),
      (r ^ (d + i)) • z = 0 := fun z ↦ by
    have hz_fix : (h • z.1).val = z.1.val := congrArg DivisiblePadicTateTwist.val
      ((FixedPoints.mem_addSubgroup (Field.absoluteGaloisGroup K) _ z.1).mp z.2 h)
    rw [DivisiblePadicTateTwist.val_smul] at hz_fix
    have hc_kill : c • z.1.val = 0 := by
      dsimp only [c, u]
      rw [sub_smul, one_smul, hz_fix, sub_self]
    have hcv_kill : (r ^ c.valuation) • z.1.val = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[r], Nat.cast_pow, hq_val, mul_comm c q_val, mul_smul,
        hc_kill, smul_zero]
    apply Subtype.ext
    apply DivisiblePadicTateTwist.ext
    change (r ^ (d + i)) • z.1.val = 0
    rw [← Nat.sub_add_cancel hval_le, pow_add, mul_nsmul', hcv_kill, nsmul_zero]
  let χ_v := continuousLocalCyclotomicCharacter r K
  let incl := divisibleModInclHom χ_v (d + i) (1 - (i : ℤ))
  have hincl_inj : Function.Injective incl := by
    have _ : NeZero (r ^ (d + i)) := ⟨pow_ne_zero (d + i) hr.out.ne_zero⟩
    have hrn_ne : ((r ^ (d + i) : ℕ) : ℚ_[r]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero (d + i) hr.out.ne_zero)
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 := congrArg DivisiblePadicTateTwist.val ha
    change Submodule.Quotient.mk _ = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
    obtain ⟨z, hz⟩ := h0
    have hz_int : ((a.val.val : ℕ) : ℤ_[r]) = (r : ℤ_[r]) ^ (d + i) * z := Subtype.ext <| by
      rw [Algebra.smul_def, mul_one] at hz
      have hmul : (z : ℚ_[r]) * ((r ^ (d + i) : ℕ) : ℚ_[r]) = ((a.val.val : ℕ) : ℚ_[r]) := by
        change (z : ℚ_[r]) = _ at hz
        rw [hz, div_mul_cancel₀ _ hrn_ne]
      rw [PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
        ← hmul, Nat.cast_pow, mul_comm]
    have hker : ((a.val.val : ℕ) : ℤ_[r]) ∈ RingHom.ker (PadicInt.toZModPow (d + i)) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact ⟨z, hz_int⟩
    rw [RingHom.mem_ker, map_natCast] at hker
    exact ModPadicTateTwist.ext (by rwa [ZMod.natCast_zmod_val] at hker)
  have hex_pre : ∀ z : H0 (Field.absoluteGaloisGroup K) (DivisiblePadicTateTwist χ_v (1 - (i : ℤ))),
      ∃ a : ZMod (r ^ (d + i)), incl ⟨a⟩ = z.1 := fun z ↦ by
    have hrn_ne : ((r ^ (d + i) : ℕ) : ℚ_[r]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero (d + i) hr.out.ne_zero)
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ z.1.val
    have h0 : (r ^ (d + i)) • z.1.val = 0 := congrArg (fun x : H0 _ _ ↦ x.1.val) (hkill_all z)
    rw [← hq, ← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, nsmul_eq_mul,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
    obtain ⟨w_z, hw_z⟩ := h0
    let rNat : ℕ := (w_z.toZModPow (d + i)).val
    have hker : w_z - (rNat : ℤ_[r]) ∈ RingHom.ker (PadicInt.toZModPow (d + i)) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    obtain ⟨t, ht⟩ := hker
    refine ⟨w_z.toZModPow (d + i), DivisiblePadicTateTwist.ext ?_⟩
    rw [← hq, val_divisibleModInclHom, Submodule.Quotient.eq, Submodule.mem_span_singleton]
    refine ⟨-t, ?_⟩
    rw [Algebra.smul_def, mul_one] at hw_z ⊢
    have hw_q : (w_z : ℚ_[r]) = ((r ^ (d + i) : ℕ) : ℚ_[r]) * q := hw_z
    have ht_q : ((rNat : ℕ) : ℚ_[r]) =
        (w_z : ℚ_[r]) - ((r ^ (d + i) : ℕ) : ℚ_[r]) * (t : ℚ_[r]) := by
      have h1 := congrArg (Subtype.val : ℤ_[r] → ℚ_[r]) ht
      rw [PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_natCast, ← Nat.cast_pow] at h1
      exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h1).symm)
    change ((-t : ℤ_[r]) : ℚ_[r]) = ((rNat : ℕ) : ℚ_[r]) / ((r ^ (d + i) : ℕ) : ℚ_[r]) - q
    rw [PadicInt.coe_neg, ht_q, hw_q, sub_div, mul_div_cancel_left₀ _ hrn_ne,
      mul_div_cancel_left₀ _ hrn_ne]
    ring
  choose preOf hpreOf using hex_pre
  have hpre_inj : Function.Injective preOf := fun z₁ z₂ h ↦ Subtype.ext <| by
    rw [← hpreOf z₁, ← hpreOf z₂, h]
  have _ : NeZero (r ^ (d + i)) := ⟨pow_ne_zero (d + i) hr.out.ne_zero⟩
  exact ⟨Finite.of_injective preOf hpre_inj,
    (Nat.card_le_card_of_injective preOf hpre_inj).trans_eq (Nat.card_zmod _)⟩

end LocalCyclotomicInvariants

/-! ### 3. Divisible Shafarevich Pullback and Prime-Locus Cardinality Bounds -/

section DivisibleShaPullback

private def divisibleShortExact {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (n : ℕ) (j : ℤ) :
    DiscreteShortExact G (ModPadicTateTwist χ n j)
      (DivisiblePadicTateTwist χ j) (DivisiblePadicTateTwist χ j) where
  incl := (divisibleModInclHom χ n j).toAddMonoidHom
  proj := nsmulAddMonoidHom (ℓ ^ n)
  incl_equivariant g a := (divisibleModInclHom χ n j).map_smul g a
  proj_equivariant g z := smul_comm (ℓ ^ n) g z
  incl_injective := by
    have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
    have hln_ne : ((ℓ ^ n : ℕ) : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero)
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 := congrArg DivisiblePadicTateTwist.val ha
    change Submodule.Quotient.mk _ = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
    obtain ⟨z, hz⟩ := h0
    have hz_int : ((a.val.val : ℕ) : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) ^ n * z := Subtype.ext <| by
      rw [Algebra.smul_def, mul_one] at hz
      have hmul : (z : ℚ_[ℓ]) * ((ℓ ^ n : ℕ) : ℚ_[ℓ]) = ((a.val.val : ℕ) : ℚ_[ℓ]) := by
        change (z : ℚ_[ℓ]) = _ at hz
        rw [hz, div_mul_cancel₀ _ hln_ne]
      rw [PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
        ← hmul, Nat.cast_pow, mul_comm]
    have hker : ((a.val.val : ℕ) : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact ⟨z, hz_int⟩
    rw [RingHom.mem_ker, map_natCast] at hker
    exact ModPadicTateTwist.ext (by rwa [ZMod.natCast_zmod_val] at hker)
  proj_surjective z := by
    have hln_ne : ((ℓ ^ n : ℕ) : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero)
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ z.val
    refine ⟨⟨Submodule.Quotient.mk (q / ((ℓ ^ n : ℕ) : ℚ_[ℓ]))⟩, DivisiblePadicTateTwist.ext ?_⟩
    change (ℓ ^ n) • Submodule.Quotient.mk (q / ((ℓ ^ n : ℕ) : ℚ_[ℓ])) = z.val
    rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, nsmul_eq_mul,
      mul_div_cancel₀ _ hln_ne, hq]
  exact z := by
    have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
    have hln_ne : ((ℓ ^ n : ℕ) : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero n hℓ.out.ne_zero)
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ z.val
      have h0 : (ℓ ^ n) • z.val = 0 := congrArg DivisiblePadicTateTwist.val hz
      rw [← hq, ← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, nsmul_eq_mul,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
      obtain ⟨w, hw⟩ := h0
      let rNat : ℕ := (w.toZModPow n).val
      have hker : w - (rNat : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
      obtain ⟨t, ht⟩ := hker
      refine ⟨⟨w.toZModPow n⟩, DivisiblePadicTateTwist.ext ?_⟩
      rw [← hq]
      change Submodule.Quotient.mk (((rNat : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ])) =
        Submodule.Quotient.mk q
      rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
      refine ⟨-t, ?_⟩
      rw [Algebra.smul_def, mul_one] at hw ⊢
      have hw_q : (w : ℚ_[ℓ]) = ((ℓ ^ n : ℕ) : ℚ_[ℓ]) * q := hw
      have ht_q : ((rNat : ℕ) : ℚ_[ℓ]) = (w : ℚ_[ℓ]) - ((ℓ ^ n : ℕ) : ℚ_[ℓ]) * (t : ℚ_[ℓ]) := by
        have h1 := congrArg (Subtype.val : ℤ_[ℓ] → ℚ_[ℓ]) ht
        rw [PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow,
          PadicInt.coe_natCast, ← Nat.cast_pow] at h1
        exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h1).symm)
      change ((-t : ℤ_[ℓ]) : ℚ_[ℓ]) = ((rNat : ℕ) : ℚ_[ℓ]) / ((ℓ ^ n : ℕ) : ℚ_[ℓ]) - q
      rw [PadicInt.coe_neg, ht_q, hw_q, sub_div, mul_div_cancel_left₀ _ hln_ne,
        mul_div_cancel_left₀ _ hln_ne]
      ring
    · rintro ⟨a, rfl⟩
      apply DivisiblePadicTateTwist.ext
      change (ℓ ^ n) • Submodule.Quotient.mk _ = 0
      rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, nsmul_eq_mul,
        mul_div_cancel₀ _ hln_ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      refine ⟨((a.val.val : ℕ) : ℤ_[ℓ]), ?_⟩
      rw [Algebra.smul_def, mul_one]
      exact PadicInt.coe_natCast _

private theorem exists_pow_kill_divisibleH1 {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (y : H1 G (DivisiblePadicTateTwist χ j)) :
    ∃ n : ℕ, (ℓ ^ n) • y = 0 := by
  classical
  have hpt : ∀ z : DivisiblePadicTateTwist χ j, ∃ k : ℕ, (ℓ ^ k) • z = 0 := fun z ↦ by
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ z.val
    obtain ⟨k, hk⟩ := exists_nat_gt ‖q‖
    have hpow : (k : ℝ) < (ℓ : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self hℓ.out.one_lt
    have hlk_pos : (0 : ℝ) < (ℓ : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hℓ.out.pos) k
    let x : ℚ_[ℓ] := ((ℓ ^ k : ℕ) : ℚ_[ℓ]) * q
    have hx_norm : ‖x‖ ≤ 1 := by
      dsimp only [x]
      rw [Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p, inv_pow]
      exact (inv_mul_cancel₀ hlk_pos.ne' ▸
        mul_lt_mul_of_pos_left (hk.trans hpow) (inv_pos.mpr hlk_pos)).le
    refine ⟨k, DivisiblePadicTateTwist.ext ?_⟩
    change (ℓ ^ k) • z.val = 0
    rw [← hq, ← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, nsmul_eq_mul,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    let z_int : ℤ_[ℓ] := Padic.lift x hx_norm
    exact ⟨z_int, by change (z_int : ℚ_[ℓ]) * 1 = x; simp [z_int]⟩
  induction y using QuotientAddGroup.induction_on with
  | _ c =>
    have hfin : (Set.range c.1).Finite :=
      (isCompact_range (mem_Z1_iff.mp c.2).1).finite_of_discrete
    choose kOf hkOf using hpt
    let n : ℕ := ∑ z ∈ hfin.toFinset, kOf z
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul]
    have hc0 : (ℓ ^ n) • c = 0 := Subtype.ext <| funext fun g ↦ by
      have hk_le : kOf (c.1 g) ≤ n :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.mpr ⟨g, rfl⟩)
      have hval : (((ℓ ^ n) • c : Z1 G _).1 g) = (ℓ ^ n) • c.1 g :=
        congrFun ((AddSubgroup.subtype (Z1 G _)).map_nsmul (ℓ ^ n) c) g
      rw [hval, ← Nat.sub_add_cancel hk_le, pow_add, mul_nsmul', hkOf (c.1 g), nsmul_zero]
      rfl
    rw [hc0, QuotientAddGroup.mk_zero]

private theorem explicitCoeff1_explicitMap1_comm
    {G₁ M₁ M₂ G₂ N₁ N₂ : Type*} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁] [DistribMulAction G₁ M₁]
    [ContinuousSMul G₁ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂] [DistribMulAction G₁ M₂]
    [ContinuousSMul G₁ M₂]
    [AddCommGroup N₁] [TopologicalSpace N₁] [DiscreteTopology N₁] [DistribMulAction G₂ N₁]
    [ContinuousSMul G₂ N₁]
    [AddCommGroup N₂] [TopologicalSpace N₂] [DiscreteTopology N₂] [DistribMulAction G₂ N₂]
    [ContinuousSMul G₂ N₂]
    (φ : G₂ →ₜ* G₁) (f₁ : M₁ →+ N₁)
    (heq₁ : ∀ (h : G₂) (m : M₁), f₁ (φ h • m) = h • f₁ m)
    (g₁ : M₁ →+[G₁] M₂) (g₂ : N₁ →+[G₂] N₂) (f₂ : M₂ →+ N₂)
    (heq₂ : ∀ (h : G₂) (m : M₂), f₂ (φ h • m) = h • f₂ m)
    (hcomm : ∀ m : M₁, g₂ (f₁ m) = f₂ (g₁ m)) (x : H1 G₁ M₁) :
    explicitCoeff1 G₂ N₁ g₂ continuous_of_discreteTopology
      (explicitMap1 G₁ M₁ G₂ N₁ φ f₁ continuous_of_discreteTopology heq₁ x) =
    explicitMap1 G₁ M₂ G₂ N₂ φ f₂ continuous_of_discreteTopology heq₂
      (explicitCoeff1 G₁ M₁ g₁ continuous_of_discreteTopology x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ cx =>
    rw [explicitMap1_mk, explicitCoeff1_mk, explicitCoeff1_mk, explicitMap1_mk]
    refine congrArg (H1pi G₂ N₂) (Subtype.ext (funext fun h ↦ ?_))
    have hl1 := cocyclesMap1_apply G₂ N₁ G₂ N₂ (ContinuousMonoidHom.id G₂) g₂.toAddMonoidHom
      continuous_of_discreteTopology (fun u n ↦ g₂.map_smul u n)
      (cocyclesMap1 G₁ M₁ G₂ N₁ φ f₁ continuous_of_discreteTopology heq₁ cx) h
    have hl2 := cocyclesMap1_apply G₁ M₁ G₂ N₁ φ f₁ continuous_of_discreteTopology heq₁ cx h
    have hr1 := cocyclesMap1_apply G₁ M₂ G₂ N₂ φ f₂ continuous_of_discreteTopology heq₂
      (cocyclesMap1 G₁ M₁ G₁ M₂ (ContinuousMonoidHom.id G₁) g₁.toAddMonoidHom
        continuous_of_discreteTopology (fun u m ↦ g₁.map_smul u m) cx) h
    have hr2 := cocyclesMap1_apply G₁ M₁ G₁ M₂ (ContinuousMonoidHom.id G₁) g₁.toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ g₁.map_smul u m) cx (φ h)
    exact (hl1.trans (congrArg g₂.toAddMonoidHom hl2)).trans
      ((hcomm (cx.1 (φ h))).trans ((congrArg f₂ hr2).symm.trans hr1.symm))

private theorem card_sha_le_modSha_mul_localFixed {r : ℕ} [Fact r.Prime]
    (F : Type) [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSr : primesAboveSet F r ⊆ S) (j : ℤ)
    (hfin_sha : Finite (unramifiedOutsideTateShafarevich r F S hSr j))
    (hfin_loc : ∀ v : S, Finite (H0 (Field.absoluteGaloisGroup (v.1.adicCompletion F))
      (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter r (v.1.adicCompletion F)) j))) :
    ∃ N : ℕ,
      Nat.card (unramifiedOutsideTateShafarevich r F S hSr j) ≤
        Nat.card (unramifiedOutsideModTateShafarevich r F S hSr N j) *
          ∏ v ∈ hSfin.toFinset,
            Nat.card (H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
              (DivisiblePadicTateTwist
                (continuousLocalCyclotomicCharacter r (v.adicCompletion F)) j)) := by
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar r F S hSr
  let Sha := unramifiedOutsideTateShafarevich r F S hSr j
  have _ : Finite Sha := hfin_sha
  let _ : Fintype Sha := Fintype.ofFinite Sha
  choose nOf hnOf using fun y : Sha ↦ exists_pow_kill_divisibleH1 χ j y.1
  let N : ℕ := 1 + ∑ y : Sha, nOf y
  have hkill_N : ∀ y : Sha, (r ^ N) • y.1 = 0 := fun y ↦ by
    have hle : nOf y ≤ N :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)).trans
        (Nat.le_add_left _ 1)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_nsmul', hnOf y, nsmul_zero]
  let ses := divisibleShortExact χ N j
  let ι_N := explicitCoeff1 G (ModPadicTateTwist χ N j) ses.inclDistribMulActionHom
    continuous_of_discreteTopology
  let P_N : AddSubgroup (H1 G (ModPadicTateTwist χ N j)) := Sha.comap ι_N
  have _ : Finite (H1 G (ModPadicTateTwist χ N j)) := finite_H1_modPadicTateTwist r hSfin hSr N j
  have _ : Finite P_N := Subtype.finite
  let π_Sha : P_N →+ Sha :=
    { toFun := fun x ↦ ⟨ι_N x.1, x.2⟩
      map_zero' := Subtype.ext (map_zero ι_N)
      map_add' := fun x y ↦ Subtype.ext (map_add ι_N x.1 y.1) }
  have hsurj_π : Function.Surjective π_Sha := fun y ↦ by
    have hy_ker : y.1 ∈ (explicitCoeff1 G _ ses.projDistribMulActionHom
        continuous_of_discreteTopology).ker := by
      rw [AddMonoidHom.mem_ker]
      have hproj_nsmul : explicitCoeff1 G _ ses.projDistribMulActionHom
          continuous_of_discreteTopology y.1 = (r ^ N) • y.1 := by
        induction y.1 using QuotientAddGroup.induction_on with
        | _ cy =>
          rw [explicitCoeff1_mk, ← QuotientAddGroup.mk_nsmul]
          refine congrArg (H1pi G _) (Subtype.ext (funext fun g ↦ ?_))
          have hc := cocyclesMap1_apply G (DivisiblePadicTateTwist χ j) G
            (DivisiblePadicTateTwist χ j) (ContinuousMonoidHom.id G)
            ses.projDistribMulActionHom.toAddMonoidHom continuous_of_discreteTopology
            (fun u z ↦ ses.projDistribMulActionHom.map_smul u z) cy g
          have hproj_cy : ses.projDistribMulActionHom.toAddMonoidHom
              (cy.1 ((ContinuousMonoidHom.id G) g)) = (r ^ N) • cy.1 g :=
            ses.projDistribMulActionHom_apply (cy.1 g)
          exact hc.trans (hproj_cy.trans
            (congrFun ((AddSubgroup.subtype (Z1 G _)).map_nsmul (r ^ N) cy) g).symm)
      exact hproj_nsmul.trans (hkill_N y)
    rw [← ses.explicitLongExact_H1B] at hy_ker
    obtain ⟨x₀, hx₀⟩ := hy_ker
    have hx₀_mem : x₀ ∈ P_N := by
      change ι_N x₀ ∈ Sha
      rw [hx₀]
      exact y.2
    exact ⟨⟨x₀, hx₀_mem⟩, Subtype.ext hx₀⟩
  let G_v (v : S) := Field.absoluteGaloisGroup (v.1.adicCompletion F)
  let χ_v (v : S) := continuousLocalCyclotomicCharacter r (v.1.adicCompletion F)
  let ses_v (v : S) := divisibleShortExact (χ_v v) N j
  let resMod (v : S) := (unramifiedOutsideModTateShafarevichStructure r F S hSr N j).localization v
  have hloc_mem : ∀ (x : P_N) (v : S), resMod v x.1 ∈ (ses_v v).explicitDelta0.range :=
    fun x v ↦ by
      rw [(ses_v v).explicitLongExact_H1A, AddMonoidHom.mem_ker]
      have hsha_v := (mem_unramifiedOutsideTateShafarevich_iff r F S hSr j (ι_N x.1)).mp x.2 v
      dsimp only [resMod]
      rw [SelmerStructure.localization_eq_explicitMap1]
      exact (explicitCoeff1_explicitMap1_comm _ _ _ ses.inclDistribMulActionHom
        (ses_v v).inclDistribMulActionHom _ _
        (fun m ↦ by
          rw [(ses_v v).inclDistribMulActionHom_apply, ses.inclDistribMulActionHom_apply]
          rfl) x.1).trans hsha_v
  let locHom : P_N →+ ∀ v : S, (ses_v v).explicitDelta0.range :=
    { toFun := fun x v ↦ ⟨resMod v x.1, hloc_mem x v⟩
      map_zero' := funext fun v ↦ Subtype.ext (map_zero (resMod v))
      map_add' := fun x y ↦ funext fun v ↦ Subtype.ext (map_add (resMod v) x.1 y.1) }
  let kerToShaMod : locHom.ker → unramifiedOutsideModTateShafarevich r F S hSr N j :=
    fun x ↦ ⟨x.1.1, (SelmerStructure.mem_selmerGroup_iff _).mpr fun v ↦
      (AddSubgroup.mem_bot.mpr (congrArg Subtype.val (congrFun x.2 v)))⟩
  have hker_inj : Function.Injective kerToShaMod := fun x₁ x₂ h ↦
    Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : unramifiedOutsideModTateShafarevich r F S hSr N j → _) h))
  have _ : Finite S := hSfin
  have _ : ∀ v : S, Finite ((ses_v v).explicitDelta0.range) := fun v ↦ by
    have _ := hfin_loc v
    exact Finite.of_surjective _ (ses_v v).explicitDelta0.rangeRestrict_surjective
  have _ : Finite (∀ v : S, (ses_v v).explicitDelta0.range) := Pi.finite
  have hquot_le : Nat.card (P_N ⧸ locHom.ker) ≤
      ∏ v ∈ hSfin.toFinset,
        Nat.card (H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
          (DivisiblePadicTateTwist
            (continuousLocalCyclotomicCharacter r (v.adicCompletion F)) j)) := by
    have hq1 : Nat.card (P_N ⧸ locHom.ker) ≤ Nat.card (∀ v : S, (ses_v v).explicitDelta0.range) :=
      by
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange locHom).toEquiv]
        exact Nat.card_le_card_of_injective locHom.range.subtype Subtype.val_injective
    let eFin : S ≃ hSfin.toFinset :=
      { toFun := fun v ↦ ⟨v.1, hSfin.mem_toFinset.mpr v.2⟩
        invFun := fun v ↦ ⟨v.1, hSfin.mem_toFinset.mp v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let _ : Fintype S := Fintype.ofEquiv _ eFin.symm
    have hpi : Nat.card (∀ v : S, (ses_v v).explicitDelta0.range) =
        ∏ v ∈ hSfin.toFinset,
          Nat.card (divisibleShortExact
            (continuousLocalCyclotomicCharacter r (v.adicCompletion F)) N j).explicitDelta0.range :=
      by
        rw [Nat.card_pi]
        exact (Equiv.prod_comp eFin (fun v : hSfin.toFinset ↦
          Nat.card (divisibleShortExact
            (continuousLocalCyclotomicCharacter r (v.1.adicCompletion F)) N
              j).explicitDelta0.range)).trans
          (Finset.prod_coe_sort hSfin.toFinset fun v ↦
            Nat.card (divisibleShortExact
              (continuousLocalCyclotomicCharacter r (v.adicCompletion F)) N j).explicitDelta0.range)
    refine hq1.trans (hpi.trans_le (Finset.prod_le_prod fun v hv ↦ ?_))
    have _ : Finite (H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
        (DivisiblePadicTateTwist
          (continuousLocalCyclotomicCharacter r (v.adicCompletion F)) j)) :=
      hfin_loc ⟨v, hSfin.mem_toFinset.mp hv⟩
    exact Nat.card_le_card_of_surjective _
      ((divisibleShortExact (continuousLocalCyclotomicCharacter r (v.adicCompletion F)) N j)
        |>.explicitDelta0.rangeRestrict_surjective)
  refine ⟨N, (Nat.card_le_card_of_surjective π_Sha hsurj_π).trans ?_⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup locHom.ker, mul_comm]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective kerToShaMod hker_inj) hquot_le

/-- **Minimal-locus divisible Shafarevich cardinality bounds**:
for every odd prime `r ≠ 2`, base-universe number field `F : Type`, and weight `2 ≤ i`, assuming
`Finite (H2 (G_{F, S_r(F)}) (PadicTateTwist χ_r i))`:
1. when `Module.finrank ℚ F * i + 2 < r`,
   `#Sha¹(𝓞_{F, S_r}, ℚ_r/ℤ_r(1 - i)) ≤ #H²_cont(G_{F, S_r}, ℤ_r(i))`;
2. unconditionally for all `r ≠ 2`,
   `#Sha¹(𝓞_{F, S_r}, ℚ_r/ℤ_r(1 - i)) ≤ #H²_cont(G_{F, S_r}, ℤ_r(i)) * r ^ (d * (d + i))`
   with `d = Module.finrank ℚ F`. -/
theorem card_outsideSha_le {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (F : Type) [Field F] [NumberField F] {i : ℕ} (hi : 2 ≤ i)
    (hfin_h2 : Finite (H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F r))
      (PadicTateTwist
        (unramifiedOutsideCyclotomicChar r F (primesAboveSet F r) Set.Subset.rfl) (i : ℤ)))) :
    (Module.finrank ℚ F * i + 2 < r →
      Nat.card (unramifiedOutsideTateShafarevich r F (primesAboveSet F r) Set.Subset.rfl
        (1 - (i : ℤ))) ≤
        Nat.card (H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F r))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar r F (primesAboveSet F r) Set.Subset.rfl) (i : ℤ)))) ∧
    Nat.card (unramifiedOutsideTateShafarevich r F (primesAboveSet F r) Set.Subset.rfl
      (1 - (i : ℤ))) ≤
      Nat.card (H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F r))
        (PadicTateTwist
          (unramifiedOutsideCyclotomicChar r F (primesAboveSet F r) Set.Subset.rfl) (i : ℤ))) *
        r ^ (Module.finrank ℚ F * (Module.finrank ℚ F + i)) := by
  let S_r := primesAboveSet F r
  have hSfin : S_r.Finite := (EtaleSelmer.nonempty_and_finite_primesAboveSet F r).2
  have hfin_sha : Finite (unramifiedOutsideTateShafarevich r F S_r Set.Subset.rfl
      (1 - (i : ℤ))) :=
    finite_unramifiedOutsideTateShafarevich_of_finite_h2 hr2 hSfin Set.Subset.rfl
      (by exact_mod_cast hi) hfin_h2
  have hloc_all : ∀ v : S_r,
      Finite (H0 (Field.absoluteGaloisGroup (v.1.adicCompletion F))
        (DivisiblePadicTateTwist
          (continuousLocalCyclotomicCharacter r (v.1.adicCompletion F)) (1 - (i : ℤ)))) :=
    fun v ↦ (finite_and_card_localFixed_le hr2 F v.2 hi).1
  obtain ⟨N, hN_le⟩ := card_sha_le_modSha_mul_localFixed F hSfin Set.Subset.rfl (1 - (i : ℤ))
    hfin_sha hloc_all
  have _ : Finite (H2 (unramifiedOutsideGaloisGroup F S_r)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar r F S_r Set.Subset.rfl) (i : ℤ))) := hfin_h2
  have hmod_le_padic : Nat.card (unramifiedOutsideModTateShafarevich r F S_r Set.Subset.rfl N
      (1 - (i : ℤ))) ≤
      Nat.card (H2 (unramifiedOutsideGaloisGroup F S_r)
        (PadicTateTwist (unramifiedOutsideCyclotomicChar r F S_r Set.Subset.rfl) (i : ℤ))) :=
    (card_modSha_le hr2 F hSfin Set.Subset.rfl N (i : ℤ)).trans
      (Nat.card_le_card_of_surjective _
        (surjective_toModHom_h2_padicTateTwist hr2 F S_r Set.Subset.rfl N (i : ℤ)))
  refine ⟨fun hr_large ↦ ?_, ?_⟩
  · have hprod1 : (∏ v ∈ hSfin.toFinset,
        Nat.card (H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
          (DivisiblePadicTateTwist
            (continuousLocalCyclotomicCharacter r (v.adicCompletion F)) (1 - (i : ℤ))))) = 1 :=
      Finset.prod_eq_one fun v hv ↦
        @Nat.card_unique _ ⟨0⟩
          (subsingleton_localFixed_large F (hSfin.mem_toFinset.mp hv) hi hr_large)
    rw [hprod1, mul_one] at hN_le
    exact hN_le.trans hmod_le_padic
  · have hprod_le : (∏ v ∈ hSfin.toFinset,
        Nat.card (H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
          (DivisiblePadicTateTwist
            (continuousLocalCyclotomicCharacter r (v.adicCompletion F)) (1 - (i : ℤ))))) ≤
        r ^ (Module.finrank ℚ F * (Module.finrank ℚ F + i)) := by
      have hcard_fin : hSfin.toFinset.card ≤ Module.finrank ℚ F := by
        have hce : hSfin.toFinset.card = Nat.card S_r := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          exact (Nat.card_congr
            { toFun := fun v : hSfin.toFinset ↦ ⟨v.1, hSfin.mem_toFinset.mp v.2⟩
              invFun := fun v : S_r ↦ ⟨v.1, hSfin.mem_toFinset.mpr v.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl })
        exact hce.trans_le (card_primesAbove_le F)
      calc (∏ v ∈ hSfin.toFinset,
            Nat.card (H0 (Field.absoluteGaloisGroup (v.adicCompletion F))
              (DivisiblePadicTateTwist
                (continuousLocalCyclotomicCharacter r (v.adicCompletion F)) (1 - (i : ℤ)))))
          ≤ ∏ _ ∈ hSfin.toFinset, r ^ (Module.finrank ℚ F + i) :=
            Finset.prod_le_prod fun v hv ↦
              (finite_and_card_localFixed_le hr2 F (hSfin.mem_toFinset.mp hv) hi).2
        _ = (r ^ (Module.finrank ℚ F + i)) ^ hSfin.toFinset.card := Finset.prod_const _
        _ = r ^ ((Module.finrank ℚ F + i) * hSfin.toFinset.card) := (pow_mul _ _ _).symm
        _ ≤ r ^ (Module.finrank ℚ F * (Module.finrank ℚ F + i)) :=
            Nat.pow_le_pow_right (Fact.out : r.Prime).pos
              ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ hcard_fin))
    exact hN_le.trans (Nat.mul_le_mul hmod_le_padic hprod_le)

end DivisibleShaPullback


/-- **Unconditional $3$-adic minimal-locus Shafarevich cardinality bound over $\mathbb{Q}$**:
`Nat.card (unramifiedOutsideTateShafarevich 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl (-1)) ≤ 27`. -/
theorem ratThree_outsideSha_le :
    Nat.card (unramifiedOutsideTateShafarevich 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl (-1)) ≤
      27 := by
  have hfin_min := ratThree_enlarge_finite (S := primesAboveSet ℚ 3)
    (EtaleSelmer.nonempty_and_finite_primesAboveSet ℚ 3).2 Set.Subset.rfl (i := 2)
    (by decide)
  have hM : unramifiedOutsideMaximalField ℚ (primesAboveSet ℚ 3) =
      EtaleSelmer.maximalUnramifiedField ℚ (primesAboveSet ℚ 3) :=
    (Iwasawa.unramifiedOutsideMaximalField_def ℚ _).trans
      (EtaleSelmer.unramifiedOutsideMaximalField_eq_sSup ℚ _).symm
  let eG : unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3) ≃ₜ*
      EtaleSelmer.sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3) :=
    { toFun := subextResHom hM.symm.le
      invFun := subextResHom hM.le
      left_inv := fun g ↦ by
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) g
        simp only [subextResHom_restrictNormal]
      right_inv := fun g ↦ by
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) g
        simp only [subextResHom_restrictNormal]
      map_mul' := map_mul (subextResHom hM.symm.le)
      continuous_toFun := (subextResHom hM.symm.le).continuous
      continuous_invFun := (subextResHom hM.le).continuous }
  have hχ : ∀ g₂ : EtaleSelmer.sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3),
      unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl (eG.symm g₂) =
        EtaleSelmer.sRamifiedCyclotomicChar 3 ℚ _ Set.Subset.rfl g₂ := fun g₂ ↦ by
    obtain ⟨σ, rfl⟩ := EtaleSelmer.surjective_sRamifiedMk ℚ _ g₂
    let σG : Gal(AlgebraicClosure ℚ/ℚ) := σ
    have hs : eG.symm (EtaleSelmer.sRamifiedMk ℚ _ σ) =
        AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField ℚ (primesAboveSet ℚ 3)) σG := by
      rw [EtaleSelmer.sRamifiedMk_apply]
      exact subextResHom_restrictNormal hM.le σG
    rw [hs, unramifiedOutsideChar_mk, EtaleSelmer.sRamifiedCyclotomicChar_mk]
  let eC : PadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2 ≃+
      PadicTateTwist (EtaleSelmer.sRamifiedCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2 :=
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let e2 := explicitMap2Equiv _ _ _ _ eG.symm eC
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    (fun g₂ x ↦ PadicTateTwist.ext <| by
      change (eG.symm g₂ • x).val = (g₂ • (⟨x.val⟩ : PadicTateTwist _ 2)).val
      rw [PadicTateTwist.val_smul, PadicTateTwist.val_smul, hχ g₂])
  have _ : Subsingleton (H2 (EtaleSelmer.sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3))
      (PadicTateTwist (EtaleSelmer.sRamifiedCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2)) :=
    (EtaleSelmer.subsingleton_and_finite_h2_padicTateTwist_rat_three 2).1
  have hsub2 : Subsingleton (H2 (unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3))
      (PadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2)) :=
    e2.injective.subsingleton
  have h1 : Nat.card (unramifiedOutsideTateShafarevich 3 ℚ (primesAboveSet ℚ 3)
      Set.Subset.rfl (-1)) ≤
      Nat.card (H2 (unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3))
        (PadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2)) *
        3 ^ (Module.finrank ℚ ℚ * (Module.finrank ℚ ℚ + 2)) :=
    (card_outsideSha_le (r := 3) (by decide) ℚ (i := 2) (by decide) hfin_min.1).2
  have hcard1 : Nat.card (H2 (unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3))
      (PadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2)) = 1 :=
    @Nat.card_unique _ ⟨0⟩ hsub2
  rw [hcard1, one_mul, Module.finrank_self] at h1
  exact h1

end PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha

end
