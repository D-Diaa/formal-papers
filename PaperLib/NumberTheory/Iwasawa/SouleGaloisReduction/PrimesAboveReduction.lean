module

public import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha

import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerBrauerDescent
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.Normal.Closure

/-!
# Universe-Polymorphic Minimal-Locus Reduction for Soulé Étale Cohomology Bounds

For an odd prime $\ell \ne 2$, a higher integer weight $i \ge 2$, and any algebraic number field
$F : \mathrm{Type}\;u$, this module completes under standard Lean axioms (`0` megatheorems) the
universe-polymorphic reduction of all four clauses of the Soulé étale Tate-twist cohomology and
Tate–Shafarevich bound to minimal-locus bounds at $S = S_\ell(F_0)$ over base-universe number
fields $F_0 : \mathrm{Type}$:

1. **Master minimal-locus reduction (`souleBound_of_locus`)**: combines uniform base-universe
   descent, finite-locus enlargement (`LocusEnlargement.enlargeLocus_finite`), $S$-enlargement
   invariance of $\Sha^1$, minimal-locus Shafarevich bounds
   (`LocalCyclotomicSha.card_outsideSha_le`), and small-prime local $H^0$ envelope absorption into
   `nfCellBound` to deduce all four clauses across `Type u`.
2. **Chern-surjection minimal-locus reduction (`souleBound_of_chern`)**: reduces multi-prime sums
   over odd primes $r > M$ to a single torsion group `K₀` via prime-primary decomposition and
   `IsSouleChern M ch`, together with an unconditional closed $5$-adic Shafarevich vanishing
   realization over $\mathbb{Q}$ across all finite prime sets $S \supseteq S_5(\mathbb{Q})$
   (`ratFive_sha_subsingleton`).

## Main declarations

* `NumberTheory.Iwasawa.SouleGaloisReduction.PrimesAboveReduction.souleBound_of_locus`
* `NumberTheory.Iwasawa.SouleGaloisReduction.PrimesAboveReduction.souleBound_of_chern`
* `NumberTheory.Iwasawa.SouleGaloisReduction.PrimesAboveReduction.ratFive_sha_subsingleton`
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology ValuativeRel
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.BorelSerreCompact
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha
open scoped AdicCompletionExtension BigOperators PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.EtaleSelmer NumberField
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open scoped PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl
open scoped PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement Pointwise Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.PrimesAboveReduction

local instance instFactNatPrimes (r : Nat.Primes) : Fact r.1.Prime :=
  ⟨r.2⟩

universe u

private theorem isUnit_padicInt_of_not_dvd {r : ℕ} [Fact r.Prime] {x : ℤ_[r]}
    (h : ¬ ((r : ℤ_[r]) ∣ x)) : IsUnit x := by
  by_contra hnu
  have hm : x ∈ IsLocalRing.maximalIdeal ℤ_[r] :=
    (IsLocalRing.mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr hnu)
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  exact h hm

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

private def padicMulAddHom {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (a : ℤ_[p]) :
    PadicTateTwist χ j →+ PadicTateTwist χ j where
  toFun z := ⟨a * z.val⟩
  map_zero' := PadicTateTwist.ext (mul_zero a)
  map_add' x y := PadicTateTwist.ext (mul_add a x.val y.val)

private theorem padicMulAddHom_smul {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (a : ℤ_[p]) (g : G)
    (z : PadicTateTwist χ j) :
    padicMulAddHom χ j a ((ContinuousMonoidHom.id G) g • z) =
      g • padicMulAddHom χ j a z :=
  PadicTateTwist.ext <| by
    change a * (((χ g ^ j : ℤ_[p]ˣ) : ℤ_[p]) * z.val) =
      ((χ g ^ j : ℤ_[p]ˣ) : ℤ_[p]) * (a * z.val)
    ring

private theorem continuous_padicMulAddHom {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ) (a : ℤ_[p]) :
    Continuous (padicMulAddHom χ j a) :=
  (PadicTateTwist.isInducing_val χ j).continuous_iff.mpr
    (continuous_const.mul (PadicTateTwist.isInducing_val χ j).continuous)

private theorem isPrimePrimary_h2_padic {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[p]ˣ) (j : ℤ)
    [Finite (H2 G (PadicTateTwist χ j))] :
    IsPrimePrimary (H2 G (PadicTateTwist χ j)) p := by
  refine ⟨hp.out, fun y ↦ ?_⟩
  obtain ⟨b, q, hbq_eq, hcop_q⟩ :=
    exists_pow_coprime_decomp hp.out (Nat.card_pos (α := H2 G (PadicTateTwist χ j)))
  have hcard_kill : Nat.card (H2 G (PadicTateTwist χ j)) • y = 0 := by
    let _ : Fintype (H2 G (PadicTateTwist χ j)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact card_nsmul_eq_zero
  have hunit_q : IsUnit (q : ℤ_[p]) := by
    apply isUnit_padicInt_of_not_dvd
    intro hdvd
    have _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
    have h0 : PadicInt.toZModPow 1 (q : ℤ_[p]) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton]
      exact hdvd
    rw [map_natCast, pow_one] at h0
    exact hp.out.not_dvd_one
      (hcop_q.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) ((ZMod.natCast_eq_zero_iff q p).mp h0))
  obtain ⟨uq, huq⟩ := hunit_q
  let endH2 (a : ℤ_[p]) : H2 G (PadicTateTwist χ j) →+ H2 G (PadicTateTwist χ j) :=
    explicitMap2 G _ G _ (ContinuousMonoidHom.id G) (padicMulAddHom χ j a)
      (continuous_padicMulAddHom χ j a) (padicMulAddHom_smul χ j a)
  have hsmul_padic : ∀ (m : ℕ) (w : H2 G (PadicTateTwist χ j)),
      m • w = endH2 (m : ℤ_[p]) w := fun m w ↦ by
    induction w using QuotientAddGroup.induction_on with
    | _ cw =>
      dsimp only [endH2]
      rw [explicitMap2_mk, ← QuotientAddGroup.mk_nsmul]
      refine congrArg (H2pi G _) (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
      rw [cocyclesMap2_apply]
      exact PadicTateTwist.ext
        ((PadicTateTwist.val_nsmul χ j m (cw.1 (g₁, g₂))).trans (nsmul_eq_mul m _))
  have hq_inj : ∀ w : H2 G (PadicTateTwist χ j), q • w = 0 → w = 0 := fun w hw ↦ by
    let aInv : ℤ_[p] := ((uq⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    have hid : endH2 aInv (q • w) = w := by
      rw [hsmul_padic q w]
      induction w using QuotientAddGroup.induction_on with
      | _ cw =>
        dsimp only [endH2]
        rw [explicitMap2_mk, explicitMap2_mk]
        refine congrArg (H2pi G _) (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
        rw [cocyclesMap2_apply, cocyclesMap2_apply]
        exact PadicTateTwist.ext (by
          change aInv * ((q : ℤ_[p]) * (cw.1 (g₁, g₂)).val) = (cw.1 (g₁, g₂)).val
          dsimp only [aInv]
          rw [← mul_assoc, ← huq, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul])
    rw [← hid, hw, map_zero]
  refine ⟨b, hq_inj ((p ^ b) • y) ?_⟩
  rw [← mul_nsmul', mul_comm, ← hbq_eq]
  exact hcard_kill

/-! ### 4. Master Universe-Polymorphic Soulé Minimal-Locus Reduction -/

section MasterSouleReduction

private theorem exists_local_conj_of_ringEquiv {F₀ : Type*} [Field F₀] [NumberField F₀]
    {F : Type*} [Field F] [NumberField F] (eF : F₀ ≃+* F)
    (eBar : AlgebraicClosure F₀ ≃+* AlgebraicClosure F)
    (heBar : ∀ c : F₀, eBar (algebraMap F₀ (AlgebraicClosure F₀) c) =
      algebraMap F (AlgebraicClosure F) (eF c))
    {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} {S : Set (HeightOneSpectrum (𝓞 F))}
    (eG : unramifiedOutsideGaloisGroup F₀ S₀ ≃ₜ* unramifiedOutsideGaloisGroup F S)
    (hlift_abs : ∀ σ₀ : Field.absoluteGaloisGroup F₀, ∃ σ : Field.absoluteGaloisGroup F,
      (∀ z : AlgebraicClosure F₀, eBar ((galAut σ₀) z) = (galAut σ) (eBar z)) ∧
      unramifiedOutsideMk F S σ = eG (unramifiedOutsideMk F₀ S₀ σ₀))
    (v₀ : HeightOneSpectrum (𝓞 F₀)) :
    ∃ g_conj : unramifiedOutsideGaloisGroup F S,
      ∀ h₀ : Field.absoluteGaloisGroup (v₀.adicCompletion F₀),
        ∃ h : Field.absoluteGaloisGroup ((comapPlaceOfRingEquiv eF.symm v₀).adicCompletion F),
          eG (unramifiedOutsideMk F₀ S₀
            (Field.absoluteGaloisGroup.map (algebraMap F₀ (v₀.adicCompletion F₀)) h₀)) =
            g_conj⁻¹ * unramifiedOutsideMk F S
              (Field.absoluteGaloisGroup.map
                (algebraMap F ((comapPlaceOfRingEquiv eF.symm v₀).adicCompletion F)) h) *
                g_conj := by
  let v : HeightOneSpectrum (𝓞 F) := comapPlaceOfRingEquiv eF.symm v₀
  have hval_eq : ∀ a₀ : F₀, v.valuation F (eF a₀) = v₀.valuation F₀ a₀ := fun a₀ ↦ by
    have hring : (IsFractionRing.ringEquivOfRingEquiv (RingOfIntegers.mapRingEquiv eF) :
        F₀ ≃+* F) = eF := by
      apply RingEquiv.toRingHom_injective
      refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 F₀)) (S := F₀) (RingHom.ext fun _ ↦ ?_)
      simp
    have hideal : v.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv eF) v₀.asIdeal := by
      ext r
      rw [Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv eF).surjective]
      change (RingOfIntegers.mapRingEquiv eF.symm) r ∈ v₀.asIdeal ↔ _
      refine ⟨fun hm ↦ ⟨(RingOfIntegers.mapRingEquiv eF.symm) r, hm,
        RingOfIntegers.ext (eF.apply_symm_apply r.1)⟩, ?_⟩
      rintro ⟨r₀, hr₀, rfl⟩
      rwa [show (RingOfIntegers.mapRingEquiv eF.symm)
        ((RingOfIntegers.mapRingEquiv eF) r₀) = r₀ from
          RingOfIntegers.ext (eF.symm_apply_apply r₀.1)]
    rw [← valuation_ringEquivOfRingEquiv (K := F₀) (K' := F)
      (RingOfIntegers.mapRingEquiv eF) hideal a₀, hring]
  let eComp : v₀.adicCompletion F₀ ≃+* v.adicCompletion F := adicCompletionCongr v₀ v eF hval_eq
  let _ : Algebra (v₀.adicCompletion F₀) (AlgebraicClosure (v.adicCompletion F)) :=
    ((algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))).comp
      eComp.toRingHom).toAlgebra
  have _ : Algebra.IsAlgebraic (v₀.adicCompletion F₀) (AlgebraicClosure (v.adicCompletion F)) :=
    ⟨fun z ↦ by
      obtain ⟨p, hp_ne, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := v.adicCompletion F) z
      refine ⟨p.map eComp.symm.toRingHom,
        (Polynomial.map_ne_zero_iff eComp.symm.injective).mpr hp_ne, ?_⟩
      have hmap : (p.map eComp.symm.toRingHom).map
          (algebraMap (v₀.adicCompletion F₀) (AlgebraicClosure (v.adicCompletion F))) =
          p.map (algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))) := by
        rw [Polynomial.map_map]
        ext k
        simp only [Polynomial.coeff_map, RingHom.comp_apply]
        change algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))
          (eComp (eComp.symm (p.coeff k))) = _
        rw [eComp.apply_symm_apply]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap,
        ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hpz⟩
  have _ : IsAlgClosure (v₀.adicCompletion F₀) (AlgebraicClosure (v.adicCompletion F)) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  let eBarComp := (IsAlgClosure.equiv (v₀.adicCompletion F₀)
    (AlgebraicClosure (v₀.adicCompletion F₀)) (AlgebraicClosure (v.adicCompletion F))).toRingEquiv
  have heComp_alg : ∀ a₀ : F₀, eComp (algebraMap F₀ (v₀.adicCompletion F₀) a₀) =
      algebraMap F (v.adicCompletion F) (eF a₀) := fun a₀ ↦ by simp [eComp, v]
  have heBarComp : ∀ z : v₀.adicCompletion F₀,
      eBarComp (algebraMap (v₀.adicCompletion F₀) (AlgebraicClosure (v₀.adicCompletion F₀)) z) =
        algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)) (eComp z) :=
    fun z ↦ (IsAlgClosure.equiv _ _ _).commutes z
  obtain ⟨j₀, hj₀_alg, hj₀_comm⟩ :=
    exists_algClosure_lift_map (algebraMap F₀ (v₀.adicCompletion F₀))
  obtain ⟨j₁, hj₁_alg, hj₁_comm⟩ := exists_algClosure_lift_map (algebraMap F (v.adicCompletion F))
  let _ : Algebra F₀ (AlgebraicClosure (v.adicCompletion F)) :=
    ((algebraMap F (AlgebraicClosure (v.adicCompletion F))).comp eF.toRingHom).toAlgebra
  let φ₁ : AlgebraicClosure F₀ →ₐ[F₀] AlgebraicClosure (v.adicCompletion F) :=
    { toRingHom := eBarComp.toRingHom.comp j₀
      commutes' := fun c₀ ↦ by
        change eBarComp (j₀ (algebraMap F₀ (AlgebraicClosure F₀) c₀)) =
          algebraMap F (AlgebraicClosure (v.adicCompletion F)) (eF c₀)
        rw [hj₀_alg, heBarComp, heComp_alg, ← IsScalarTower.algebraMap_apply F (v.adicCompletion F)
          (AlgebraicClosure (v.adicCompletion F))] }
  let φ₂ : AlgebraicClosure F₀ →ₐ[F₀] AlgebraicClosure (v.adicCompletion F) :=
    { toRingHom := j₁.comp eBar.toRingHom
      commutes' := fun c₀ ↦ by
        change j₁ (eBar (algebraMap F₀ (AlgebraicClosure F₀) c₀)) =
          algebraMap F (AlgebraicClosure (v.adicCompletion F)) (eF c₀)
        rw [heBar, hj₁_alg, ← IsScalarTower.algebraMap_apply F (v.adicCompletion F)
          (AlgebraicClosure (v.adicCompletion F))] }
  obtain ⟨γ₀, hγ₀⟩ := AlgHom.exists_comp_eq_of_normal φ₂ φ₁
  let γ₀_abs : Field.absoluteGaloisGroup F₀ := γ₀
  let g_conj := eG (unramifiedOutsideMk F₀ S₀ γ₀_abs)
  refine ⟨g_conj, fun h₀ ↦ ?_⟩
  let h : Field.absoluteGaloisGroup (v.adicCompletion F) :=
    { eBarComp.symm.trans ((galAut h₀).toRingEquiv.trans eBarComp) with
      commutes' := fun c ↦ by
        change eBarComp ((galAut h₀) (eBarComp.symm
          (algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)) c))) = _
        have hc0 : eBarComp.symm (algebraMap (v.adicCompletion F)
            (AlgebraicClosure (v.adicCompletion F)) c) =
            algebraMap (v₀.adicCompletion F₀) (AlgebraicClosure (v₀.adicCompletion F₀))
              (eComp.symm c) := eBarComp.injective (by
          rw [eBarComp.apply_symm_apply, heBarComp, eComp.apply_symm_apply])
        rw [hc0, (galAut h₀).commutes, heBarComp, eComp.apply_symm_apply] }
  let σ₀ := Field.absoluteGaloisGroup.map (algebraMap F₀ (v₀.adicCompletion F₀)) h₀
  let σ_h := Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) h
  obtain ⟨σ_lhs, hσ_lhs_comm, hσ_lhs_mk⟩ := hlift_abs (γ₀_abs * σ₀)
  obtain ⟨σ_γ, hσ_γ_comm, hσ_γ_mk⟩ := hlift_abs γ₀_abs
  have hσ_eq : σ_lhs = σ_h * σ_γ := AlgEquiv.ext fun w ↦ j₁.injective <| by
    obtain ⟨z, rfl⟩ := eBar.surjective w
    have hφ_eq : ∀ u : AlgebraicClosure F₀, j₁ (eBar (γ₀ u)) = eBarComp (j₀ u) :=
      fun u ↦ DFunLike.congr_fun hγ₀ u
    have hlhs : j₁ ((galAut σ_lhs) (eBar z)) = eBarComp ((galAut h₀) (j₀ z)) := by
      rw [← hσ_lhs_comm z]
      change j₁ (eBar (γ₀ ((galAut σ₀) z))) = _
      rw [hφ_eq, hj₀_comm h₀ z]
    have hrhs : j₁ ((galAut (σ_h * σ_γ)) (eBar z)) = eBarComp ((galAut h₀) (j₀ z)) := by
      change j₁ ((galAut σ_h) ((galAut σ_γ) (eBar z))) = _
      rw [← hσ_γ_comm z, hj₁_comm h (eBar ((galAut γ₀_abs) z))]
      change eBarComp ((galAut h₀) (eBarComp.symm (j₁ (eBar (γ₀ z))))) = _
      rw [hφ_eq z, eBarComp.symm_apply_apply]
    exact hlhs.trans hrhs.symm
  refine ⟨h, ?_⟩
  rw [mul_assoc]
  refine eq_inv_mul_of_mul_eq ?_
  dsimp only [g_conj]
  rw [← map_mul, ← map_mul, ← hσ_lhs_mk, hσ_eq, map_mul, hσ_γ_mk]

private theorem mem_divisibleSha_shrink_pullback {ℓ : ℕ} [Fact ℓ.Prime] {F₀ : Type*} [Field F₀]
    [NumberField F₀] {F : Type*} [Field F] [NumberField F] (eF : F₀ ≃+* F)
    (eBar : AlgebraicClosure F₀ ≃+* AlgebraicClosure F)
    (heBar : ∀ c : F₀, eBar (algebraMap F₀ (AlgebraicClosure F₀) c) =
      algebraMap F (AlgebraicClosure F) (eF c))
    {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (hS_bwd : ∀ v₀ : HeightOneSpectrum (𝓞 F₀), v₀ ∈ S₀ ↔ comapPlaceOfRingEquiv eF.symm v₀ ∈ S)
    (eG : unramifiedOutsideGaloisGroup F₀ S₀ ≃ₜ* unramifiedOutsideGaloisGroup F S)
    (hlift_abs : ∀ σ₀ : Field.absoluteGaloisGroup F₀, ∃ σ : Field.absoluteGaloisGroup F,
      (∀ z : AlgebraicClosure F₀, eBar ((galAut σ₀) z) = (galAut σ) (eBar z)) ∧
      unramifiedOutsideMk F S σ = eG (unramifiedOutsideMk F₀ S₀ σ₀))
    (hχ_eq : ∀ g₀ : unramifiedOutsideGaloisGroup F₀ S₀,
      unramifiedOutsideCyclotomicChar ℓ F S hSℓ (eG g₀) =
        unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ g₀) (j : ℤ)
    {x : H1 (unramifiedOutsideGaloisGroup F S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) j)}
    (hx : x ∈ unramifiedOutsideTateShafarevich ℓ F S hSℓ j) :
    explicitMap1 (unramifiedOutsideGaloisGroup F S) _ (unramifiedOutsideGaloisGroup F₀ S₀) _
      (eG : unramifiedOutsideGaloisGroup F₀ S₀ →ₜ* unramifiedOutsideGaloisGroup F S)
      ({ toFun := fun a ↦ ⟨a.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) j →+
          DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) j)
      continuous_of_discreteTopology
      (fun g₀ a ↦ DivisiblePadicTateTwist.ext <| by
        change (eG g₀ • a).val = (g₀ • (⟨a.val⟩ : DivisiblePadicTateTwist _ j)).val
        rw [DivisiblePadicTateTwist.val_smul, DivisiblePadicTateTwist.val_smul, hχ_eq g₀]) x ∈
      unramifiedOutsideTateShafarevich ℓ F₀ S₀ hS₀ℓ j := by
  let fDivInv : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) j →+
      DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) j :=
    { toFun := fun a ↦ ⟨a.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  rw [mem_unramifiedOutsideTateShafarevich_iff]
  intro ⟨v₀, hv₀⟩
  let v : HeightOneSpectrum (𝓞 F) := comapPlaceOfRingEquiv eF.symm v₀
  obtain ⟨g_conj, hconj_map⟩ := exists_local_conj_of_ringEquiv eF eBar heBar eG hlift_abs v₀
  have hsha_v :=
    (mem_unramifiedOutsideTateShafarevich_iff ℓ F S hSℓ j x).mp hx ⟨v, (hS_bwd v₀).mp hv₀⟩
  induction x using QuotientAddGroup.induction_on with
  | _ cx =>
    rw [explicitMap1_mk, explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff]
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hsha_v
    obtain ⟨a_v, ha_v⟩ := hsha_v
    have hcx_mul : ∀ g₁ g₂ : G, cx.1 (g₁ * g₂) = cx.1 g₁ + g₁ • cx.1 g₂ := fun g₁ g₂ ↦
      ((mem_Z1_iff.mp cx.2).2 g₁ g₂).trans (add_comm _ _)
    have hcx_inv : ∀ g : G, cx.1 g⁻¹ = -(g⁻¹ • cx.1 g) := fun g ↦ by
      have h1 : cx.1 1 = 0 := by
        have h11 := hcx_mul 1 1
        rw [mul_one, one_smul] at h11
        exact add_eq_left.mp h11.symm
      have h2 := hcx_mul g⁻¹ g
      rw [inv_mul_cancel, h1] at h2
      exact eq_neg_of_add_eq_zero_left h2.symm
    let a_F : DivisiblePadicTateTwist χ j := ⟨a_v.val⟩
    let b_F : DivisiblePadicTateTwist χ j := g_conj⁻¹ • (a_F + cx.1 g_conj)
    refine ⟨⟨b_F.val⟩, fun h₀ ↦ ?_⟩
    obtain ⟨h, hconj_eq⟩ := hconj_map h₀
    let σ₀ := Field.absoluteGaloisGroup.map (algebraMap F₀ (v₀.adicCompletion F₀)) h₀
    let σ_h := Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) h
    let ψ₀_h₀ : G := eG (unramifiedOutsideMk F₀ S₀ σ₀)
    let ψ_h : G := unramifiedOutsideMk F S σ_h
    have ha_F_eq : cx.1 ψ_h = ψ_h • a_F - a_F := DivisiblePadicTateTwist.ext <| by
      have hh := congrArg DivisiblePadicTateTwist.val (ha_v h)
      rw [cocyclesMap1_apply] at hh
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hh
      have hh' : (cx.1 ψ_h).val = (h • a_v - a_v).val := hh.symm
      rw [hh']
      change (h • a_v).val - a_v.val = (ψ_h • a_F).val - a_F.val
      rw [DivisiblePadicTateTwist.val_smul, DivisiblePadicTateTwist.val_smul]
      dsimp only [ψ_h, σ_h, a_F, χ]
      rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map,
        continuousLocalCyclotomicCharacter_apply]
    have hcomm_inv : g_conj⁻¹ * ψ_h = ψ₀_h₀ * g_conj⁻¹ := by
      dsimp only [ψ₀_h₀, ψ_h, σ₀, σ_h]
      rw [hconj_eq, mul_assoc, mul_inv_cancel, mul_one]
    have hcx_ψ₀ : cx.1 ψ₀_h₀ = ψ₀_h₀ • b_F - b_F := by
      conv_lhs =>
        dsimp only [ψ₀_h₀, σ₀]
        rw [hconj_eq]
      rw [mul_assoc, hcx_mul, hcx_inv, hcx_mul, ha_F_eq, smul_add, smul_sub,
        ← mul_smul, ← mul_smul, hcomm_inv, mul_smul]
      dsimp only [b_F]
      rw [smul_add, smul_add, mul_smul]
      abel
    refine DivisiblePadicTateTwist.ext ?_
    let b_loc : DivisiblePadicTateTwist
        (continuousLocalCyclotomicCharacter ℓ (v₀.adicCompletion F₀)) j := ⟨b_F.val⟩
    change (h₀ • b_loc - b_loc).val = _
    rw [cocyclesMap1_apply, cocyclesMap1_apply]
    dsimp only [fDivInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMonoidHom.coe_comp,
      Function.comp_apply]
    change (h₀ • b_loc - b_loc).val = (cx.1 ψ₀_h₀).val
    rw [congrArg DivisiblePadicTateTwist.val hcx_ψ₀]
    change (h₀ • b_loc).val - b_loc.val = (ψ₀_h₀ • b_F).val - b_F.val
    rw [DivisiblePadicTateTwist.val_smul _ j h₀ b_loc,
      DivisiblePadicTateTwist.val_smul χ j ψ₀_h₀ b_F]
    dsimp only [ψ₀_h₀, σ₀, b_loc, χ]
    rw [hχ_eq, unramifiedOutsideCyclotomicChar_mk,
      localCyclotomicCharacter_map, continuousLocalCyclotomicCharacter_apply]

private theorem algClosure_equiv_of_ringEquiv {K : Type*} {L : Type*} [Field K] [Field L]
    (eF : K ≃+* L) :
    ∃ eBar : AlgebraicClosure K ≃+* AlgebraicClosure L,
      ∀ c : K, eBar (algebraMap K (AlgebraicClosure K) c) =
        algebraMap L (AlgebraicClosure L) (eF c) := by
  have aux : ∀ [Algebra K L], Function.Surjective (algebraMap K L) →
      (∀ c : K, algebraMap K L c = eF c) →
      ∃ eBar : AlgebraicClosure K ≃+* AlgebraicClosure L,
        ∀ c : K, eBar (algebraMap K (AlgebraicClosure K) c) =
          algebraMap L (AlgebraicClosure L) (eF c) := fun hsurj hc ↦ by
    have _ : Algebra.IsAlgebraic K L :=
      ⟨fun y ↦ by
        obtain ⟨c, rfl⟩ := hsurj y
        exact isAlgebraic_algebraMap c⟩
    have _ : Algebra.IsAlgebraic K (AlgebraicClosure L) :=
      Algebra.IsAlgebraic.trans K L (AlgebraicClosure L)
    have _ : IsAlgClosure K (AlgebraicClosure L) := ⟨inferInstance, inferInstance⟩
    let eAlg : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
      IsAlgClosure.equiv K (AlgebraicClosure K) (AlgebraicClosure L)
    refine ⟨eAlg.toRingEquiv, fun c ↦ ?_⟩
    exact (eAlg.commutes c).trans
      ((IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) c).trans
        (congrArg (algebraMap L (AlgebraicClosure L)) (hc c)))
  let algKL : Algebra K L := eF.toRingHom.toAlgebra
  exact @aux algKL eF.surjective fun _ ↦ rfl

private theorem exists_shrink_galois_equiv {F₀ : Type} [Field F₀] [NumberField F₀]
    {F : Type u} [Field F] [NumberField F] (eF : F₀ ≃+* F)
    (eBar : AlgebraicClosure F₀ ≃+* AlgebraicClosure F)
    (heBar : ∀ c : F₀, eBar (algebraMap F₀ (AlgebraicClosure F₀) c) =
      algebraMap F (AlgebraicClosure F) (eF c))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ eG : unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ ℓ) ≃ₜ*
        unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ),
      (∀ σ₀ : Field.absoluteGaloisGroup F₀, ∃ σ : Field.absoluteGaloisGroup F,
        (∀ z : AlgebraicClosure F₀, eBar ((galAut σ₀) z) = (galAut σ) (eBar z)) ∧
        unramifiedOutsideMk F (primesAboveSet F ℓ) σ =
          eG (unramifiedOutsideMk F₀ (primesAboveSet F₀ ℓ) σ₀)) ∧
      (∀ g₀ : unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ ℓ),
        unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl (eG g₀) =
          unramifiedOutsideCyclotomicChar ℓ F₀ (primesAboveSet F₀ ℓ) Set.Subset.rfl g₀) := by
  have heBar_symm : ∀ c : F, eBar.symm (algebraMap F (AlgebraicClosure F) c) =
      algebraMap F₀ (AlgebraicClosure F₀) (eF.symm c) := fun c ↦
    eBar.injective (by rw [eBar.apply_symm_apply, heBar, eF.apply_symm_apply])
  let S₀ := primesAboveSet F₀ ℓ
  let S := primesAboveSet F ℓ
  have hS_fwd : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ S ↔ comapPlaceOfRingEquiv eF v ∈ S₀ := fun v ↦ by
    simp only [S, S₀, mem_primesAboveSet_iff]
    change (ℓ : 𝓞 F) ∈ v.asIdeal ↔ (RingOfIntegers.mapRingEquiv eF) (ℓ : 𝓞 F₀) ∈ v.asIdeal
    rw [map_natCast]
  have hS_bwd : ∀ v₀ : HeightOneSpectrum (𝓞 F₀), v₀ ∈ S₀ ↔ comapPlaceOfRingEquiv eF.symm v₀ ∈ S :=
    fun v₀ ↦ by
      simp only [S, S₀, mem_primesAboveSet_iff]
      change (ℓ : 𝓞 F₀) ∈ v₀.asIdeal ↔ (RingOfIntegers.mapRingEquiv eF.symm) (ℓ : 𝓞 F) ∈ v₀.asIdeal
      rw [map_natCast]
  let eClos : ↥(unramifiedOutsideMaximalField F₀ S₀) ≃+* ↥(unramifiedOutsideMaximalField F S) :=
    { toFun := fun z ↦ ⟨eBar z.1, Iwasawa.mem_unramifiedOutside_ringEquiv eF eBar heBar hS_fwd z.2⟩
      invFun := fun y ↦ ⟨eBar.symm y.1,
        Iwasawa.mem_unramifiedOutside_ringEquiv eF.symm eBar.symm heBar_symm hS_bwd y.2⟩
      left_inv := fun z ↦ Subtype.ext (eBar.symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext (eBar.apply_symm_apply y.1)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (eBar.map_mul z₁.1 z₂.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (eBar.map_add z₁.1 z₂.1) }
  let G₀ := unramifiedOutsideGaloisGroup F₀ S₀
  let G := unramifiedOutsideGaloisGroup F S
  let mulEq : G₀ ≃* G :=
    { toFun := fun g₀ ↦
        { eClos.symm.trans (g₀.toRingEquiv.trans eClos) with
          commutes' := fun c ↦ Subtype.ext <| by
            change eBar (g₀ ⟨eBar.symm (algebraMap F (AlgebraicClosure F) c), _⟩).1 = _
            have hc0 : (⟨eBar.symm (algebraMap F (AlgebraicClosure F) c),
                Iwasawa.mem_unramifiedOutside_ringEquiv eF.symm eBar.symm heBar_symm hS_bwd
                  ((unramifiedOutsideMaximalField F S).algebraMap_mem c)⟩ :
                ↥(unramifiedOutsideMaximalField F₀ S₀)) =
                algebraMap F₀ _ (eF.symm c) := Subtype.ext (heBar_symm c)
            rw [hc0, g₀.commutes (eF.symm c)]
            exact (heBar (eF.symm c)).trans (congrArg _ (eF.apply_symm_apply c)) }
      invFun := fun g ↦
        { eClos.trans (g.toRingEquiv.trans eClos.symm) with
          commutes' := fun c₀ ↦ Subtype.ext <| by
            change eBar.symm (g ⟨eBar (algebraMap F₀ (AlgebraicClosure F₀) c₀), _⟩).1 = _
            have hc : (⟨eBar (algebraMap F₀ (AlgebraicClosure F₀) c₀),
                Iwasawa.mem_unramifiedOutside_ringEquiv eF eBar heBar hS_fwd
                  ((unramifiedOutsideMaximalField F₀ S₀).algebraMap_mem c₀)⟩ :
                ↥(unramifiedOutsideMaximalField F S)) =
                algebraMap F _ (eF c₀) := Subtype.ext (heBar c₀)
            rw [hc, g.commutes (eF c₀)]
            exact (heBar_symm (eF c₀)).trans (congrArg _ (eF.symm_apply_apply c₀)) }
      left_inv := fun g₀ ↦ AlgEquiv.ext fun z ↦ Subtype.ext <| by
        change eBar.symm (eBar (g₀ ⟨eBar.symm (eBar z.1), _⟩).1) = (g₀ z).1
        rw [eBar.symm_apply_apply]
        exact congrArg (fun u : ↥(unramifiedOutsideMaximalField F₀ S₀) ↦ (g₀ u).1)
          (Subtype.ext (eBar.symm_apply_apply z.1))
      right_inv := fun g ↦ AlgEquiv.ext fun y ↦ Subtype.ext <| by
        change eBar (eBar.symm (g ⟨eBar (eBar.symm y.1), _⟩).1) = (g y).1
        rw [eBar.apply_symm_apply]
        exact congrArg (fun u : ↥(unramifiedOutsideMaximalField F S) ↦ (g u).1)
          (Subtype.ext (eBar.apply_symm_apply y.1))
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun y ↦ Subtype.ext <| by
        change eBar (g₁ (g₂ ⟨eBar.symm y.1, _⟩)).1 =
          eBar (g₁ ⟨eBar.symm (eBar (g₂ ⟨eBar.symm y.1, _⟩).1), _⟩).1
        exact congrArg (fun u : ↥(unramifiedOutsideMaximalField F₀ S₀) ↦ eBar (g₁ u).1)
          (Subtype.ext (eBar.symm_apply_apply _).symm) }
  have hcont : Continuous mulEq := by
    refine continuous_of_continuousAt_one mulEq.toMonoidHom
      (continuousAt_def.mpr fun N hN ↦ ?_)
    rw [map_one, krullTopology_mem_nhds_one_iff] at hN
    obtain ⟨M_sub, hM_fin, hMN⟩ := hN
    let _ := hM_fin
    have _ : FiniteDimensional ℚ M_sub := Module.Finite.trans F M_sub
    let bQ := Module.finBasis ℚ M_sub
    let t : Set M_sub := Set.range bQ
    have ht_fin : t.Finite := Set.finite_range bQ
    rw [krullTopology_mem_nhds_one_iff]
    let t₀ : Set ↥(unramifiedOutsideMaximalField F₀ S₀) :=
      (fun x : M_sub ↦ eClos.symm (x : ↥(unramifiedOutsideMaximalField F S))) '' t
    have _ : Finite t₀ := (ht_fin.image _).to_subtype
    refine ⟨IntermediateField.adjoin F₀ t₀,
      IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y,
      fun g₀ hg₀ ↦ hMN fun y ↦ ?_⟩
    have hfix_t : ∀ x ∈ t, mulEq g₀ (x : ↥(unramifiedOutsideMaximalField F S)) = x := fun x hx ↦ by
      have hg₀x : g₀ (eClos.symm x) = eClos.symm x :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg₀ _
          (IntermediateField.subset_adjoin F₀ t₀ ⟨x, hx, rfl⟩)
      change eClos (g₀ (eClos.symm x)) = x
      rw [hg₀x, eClos.apply_symm_apply]
    have hy_alg : y ∈ Algebra.adjoin ℚ t :=
      (Submodule.span_le (p := (Algebra.adjoin ℚ t).toSubmodule)).mpr
        Algebra.subset_adjoin (bQ.mem_span y)
    have hy_fix :
        ∀ x ∈ Algebra.adjoin ℚ t, mulEq g₀ (x : ↥(unramifiedOutsideMaximalField F S)) = x :=
      fun x hx ↦ by
        induction hx using Algebra.adjoin_induction with
        | mem b hb => exact hfix_t b hb
        | algebraMap q =>
          change mulEq g₀
            (algebraMap F ↥(unramifiedOutsideMaximalField F S) (algebraMap ℚ F q)) = _
          exact (mulEq g₀).commutes _
        | add a b _ _ ha hb =>
          change mulEq g₀ ((a : ↥(unramifiedOutsideMaximalField F S)) + b) = a + b
          rw [map_add, ha, hb]
        | mul a b _ _ ha hb =>
          change mulEq g₀ ((a : ↥(unramifiedOutsideMaximalField F S)) * b) = a * b
          rw [map_mul, ha, hb]
    exact hy_fix y hy_alg
  have _ : T2Space G := krullTopology_t2
  let eG : G₀ ≃ₜ* G :=
    { toMulEquiv := mulEq
      continuous_toFun := hcont
      continuous_invFun :=
        (Continuous.homeoOfEquivCompactToT2 (f := mulEq.toEquiv) hcont).symm.continuous }
  have hlift_abs : ∀ σ₀ : Field.absoluteGaloisGroup F₀, ∃ σ : Field.absoluteGaloisGroup F,
      (∀ z : AlgebraicClosure F₀, eBar ((galAut σ₀) z) = (galAut σ) (eBar z)) ∧
      unramifiedOutsideMk F S σ = eG (unramifiedOutsideMk F₀ S₀ σ₀) := fun σ₀ ↦ by
    let σ₀G : Gal(AlgebraicClosure F₀/F₀) := σ₀
    let σG : Gal(AlgebraicClosure F/F) :=
      { eBar.symm.trans (σ₀G.toRingEquiv.trans eBar) with
        commutes' := fun c ↦ by
          change eBar (σ₀G (eBar.symm (algebraMap F (AlgebraicClosure F) c))) = _
          rw [heBar_symm c, σ₀G.commutes (eF.symm c), heBar, eF.apply_symm_apply] }
    let σ : Field.absoluteGaloisGroup F := σG
    refine ⟨σ, fun z ↦ by
      change eBar (σ₀G z) = eBar (σ₀G (eBar.symm (eBar z)))
      rw [eBar.symm_apply_apply], ?_⟩
    ext y
    have h1 : ((unramifiedOutsideMk F S σ y : ↥(unramifiedOutsideMaximalField F S)) :
        AlgebraicClosure F) = σG y.1 := by
      rw [unramifiedOutsideMk_apply]
      exact σG.restrictNormal_commutes _ y
    have h2 : eBar ((unramifiedOutsideMk F₀ S₀ σ₀ (eClos.symm y) :
        ↥(unramifiedOutsideMaximalField F₀ S₀)) : AlgebraicClosure F₀) =
        eBar (σ₀G (eBar.symm y.1)) := by
      rw [unramifiedOutsideMk_apply]
      exact congrArg eBar (σ₀G.restrictNormal_commutes _ (eClos.symm y))
    exact h1.trans h2.symm
  have hχ_eq : ∀ g₀ : G₀,
      unramifiedOutsideCyclotomicChar ℓ F S Set.Subset.rfl (eG g₀) =
        unramifiedOutsideCyclotomicChar ℓ F₀ S₀ Set.Subset.rfl g₀ := fun g₀ ↦ by
    obtain ⟨σ₀, rfl⟩ := surjective_unramifiedOutsideMk F₀ S₀ g₀
    obtain ⟨σ, hσ_comm, hmk⟩ := hlift_abs σ₀
    rw [← hmk, unramifiedOutsideCyclotomicChar_mk, unramifiedOutsideCyclotomicChar_mk,
      localCyclotomicCharacter_apply, localCyclotomicCharacter_apply]
    apply Units.ext
    refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | _
    · exact ZMod.val_injective (ℓ ^ 0)
        ((Nat.lt_one_iff.mp (pow_zero ℓ ▸ ZMod.val_lt _)).trans
          (Nat.lt_one_iff.mp (pow_zero ℓ ▸ ZMod.val_lt _)).symm)
    · have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
      obtain ⟨ζ₀, hζ₀⟩ :=
        HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F₀) (ℓ ^ n)
      have hζF : IsPrimitiveRoot (eBar ζ₀) (ℓ ^ n) := hζ₀.map_of_injective eBar.injective
      let c₀ := ((cyclotomicCharacter (AlgebraicClosure F₀) ℓ
        (galAut σ₀).toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n
      let cF := ((cyclotomicCharacter (AlgebraicClosure F) ℓ
        (galAut σ).toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n
      have hs₀ := cyclotomicCharacter.spec ℓ (galAut σ₀).toRingEquiv ζ₀ hζ₀.pow_eq_one
      have hsF := cyclotomicCharacter.spec ℓ (galAut σ).toRingEquiv (eBar ζ₀) hζF.pow_eq_one
      have hpow : (eBar ζ₀) ^ cF.val = (eBar ζ₀) ^ c₀.val :=
        hsF.symm.trans ((hσ_comm ζ₀).symm.trans ((congrArg eBar hs₀).trans (map_pow eBar ζ₀ _)))
      exact ZMod.val_injective (ℓ ^ n) (hζF.pow_inj (ZMod.val_lt cF) (ZMod.val_lt c₀) hpow)
  exact ⟨eG, hlift_abs, hχ_eq⟩

private theorem exists_uniform_shrink_model (F : Type u) [Field F] [NumberField F] :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀),
      Module.finrank ℚ F₀ = Module.finrank ℚ F ∧
      NumberField.discr F₀ = NumberField.discr F ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ),
        Nonempty (H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ ℓ))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar ℓ F₀ (primesAboveSet F₀ ℓ) Set.Subset.rfl) i) ≃+
          H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
            (PadicTateTwist
              (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) i)) ∧
        Nonempty (unramifiedOutsideTateShafarevich ℓ F₀ (primesAboveSet F₀ ℓ) Set.Subset.rfl i ≃+
          unramifiedOutsideTateShafarevich ℓ F (primesAboveSet F ℓ) Set.Subset.rfl i)) := by
  have _ : Small.{0} F := small_of_injective (Module.finBasis ℚ F).repr.injective
  let F₀ : Type := Shrink.{0} F
  let eFAlg : F₀ ≃ₐ[ℚ] F := Shrink.algEquiv ℚ F
  let eF : F₀ ≃+* F := eFAlg.toRingEquiv
  have _ : FiniteDimensional ℚ F₀ := Module.Finite.equiv eFAlg.symm.toLinearEquiv
  have _ : CharZero F₀ :=
    ⟨fun a b hab ↦ Nat.cast_injective (R := F) <| by
      rw [← map_natCast eF.toRingHom a, ← map_natCast eF.toRingHom b, hab]⟩
  have instNF₀ : NumberField F₀ := {}
  have hdeg : Module.finrank ℚ F₀ = Module.finrank ℚ F := eFAlg.toLinearEquiv.finrank_eq
  have hdiscr : NumberField.discr F₀ = NumberField.discr F :=
    NumberField.discr_eq_discr_of_algEquiv F₀ eFAlg
  obtain ⟨eBar, heBar⟩ := algClosure_equiv_of_ringEquiv eF
  refine ⟨F₀, inferInstance, instNF₀, hdeg, hdiscr, fun ℓ _ i ↦ ?_⟩
  let S₀ := primesAboveSet F₀ ℓ
  let S := primesAboveSet F ℓ
  have hS_bwd : ∀ v₀ : HeightOneSpectrum (𝓞 F₀), v₀ ∈ S₀ ↔ comapPlaceOfRingEquiv eF.symm v₀ ∈ S :=
    fun v₀ ↦ by
      rw [mem_primesAboveSet_iff, mem_primesAboveSet_iff]
      change (ℓ : 𝓞 F₀) ∈ v₀.asIdeal ↔ (RingOfIntegers.mapRingEquiv eF.symm) (ℓ : 𝓞 F) ∈ v₀.asIdeal
      rw [map_natCast]
  have hS_fwd : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ S ↔ comapPlaceOfRingEquiv eF v ∈ S₀ :=
    fun v ↦ by
      rw [mem_primesAboveSet_iff, mem_primesAboveSet_iff]
      change (ℓ : 𝓞 F) ∈ v.asIdeal ↔ (RingOfIntegers.mapRingEquiv eF) (ℓ : 𝓞 F₀) ∈ v.asIdeal
      rw [map_natCast]
  obtain ⟨eG, hlift_abs, hχ_eq⟩ := exists_shrink_galois_equiv eF eBar heBar ℓ
  let χ₀ := unramifiedOutsideCyclotomicChar ℓ F₀ S₀ Set.Subset.rfl
  let χ := unramifiedOutsideCyclotomicChar ℓ F S Set.Subset.rfl
  let eCoeff2 : PadicTateTwist χ₀ i ≃+ PadicTateTwist χ i :=
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eH2 := explicitMap2Equiv _ _ _ _ eG.symm eCoeff2
    ((PadicTateTwist.isInducing_val χ i).continuous_iff.mpr
      (PadicTateTwist.isInducing_val χ₀ i).continuous)
    ((PadicTateTwist.isInducing_val χ₀ i).continuous_iff.mpr
      (PadicTateTwist.isInducing_val χ i).continuous)
    (fun g x ↦ PadicTateTwist.ext <| by
      change (eG.symm g • x).val = (g • (⟨x.val⟩ : PadicTateTwist χ i)).val
      rw [PadicTateTwist.val_smul, PadicTateTwist.val_smul, ← hχ_eq (eG.symm g),
        eG.apply_symm_apply])
  let eDiv : DivisiblePadicTateTwist χ i ≃+ DivisiblePadicTateTwist χ₀ i :=
    { toFun := fun a ↦ ⟨a.val⟩, invFun := fun b ↦ ⟨b.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eH1 := explicitMap1Equiv _ _ _ _ eG eDiv
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun g₀ a ↦ DivisiblePadicTateTwist.ext <| by
      change (⟨(eG g₀ • a).val⟩ : DivisiblePadicTateTwist χ₀ i).val =
        (g₀ • (⟨a.val⟩ : DivisiblePadicTateTwist χ₀ i)).val
      rw [DivisiblePadicTateTwist.val_smul, DivisiblePadicTateTwist.val_smul, hχ_eq g₀])
  have hsha_bwd : ∀ x : H1 _ (DivisiblePadicTateTwist χ i),
      x ∈ unramifiedOutsideTateShafarevich ℓ F S Set.Subset.rfl i →
      eH1 x ∈ unramifiedOutsideTateShafarevich ℓ F₀ S₀ Set.Subset.rfl i := fun x hx ↦ by
    rw [explicitMap1Equiv_apply]
    exact mem_divisibleSha_shrink_pullback eF eBar heBar Set.Subset.rfl Set.Subset.rfl hS_bwd eG
      hlift_abs hχ_eq i hx
  have hlift_symm : ∀ σ : Field.absoluteGaloisGroup F, ∃ σ₀ : Field.absoluteGaloisGroup F₀,
      (∀ w : AlgebraicClosure F, eBar.symm ((galAut σ) w) = (galAut σ₀) (eBar.symm w)) ∧
      unramifiedOutsideMk F₀ S₀ σ₀ = eG.symm (unramifiedOutsideMk F S σ) := fun σ ↦ by
    let σ₀ : Field.absoluteGaloisGroup F₀ :=
      { eBar.trans ((galAut σ).toRingEquiv.trans eBar.symm) with
        commutes' := fun c₀ ↦ by
          change eBar.symm ((galAut σ) (eBar (algebraMap F₀ (AlgebraicClosure F₀) c₀))) = _
          rw [heBar, (galAut σ).commutes, ← heBar, eBar.symm_apply_apply] }
    refine ⟨σ₀, fun w ↦ by
      change eBar.symm ((galAut σ) w) = eBar.symm ((galAut σ) (eBar (eBar.symm w)))
      rw [eBar.apply_symm_apply], ?_⟩
    obtain ⟨σ', hσ'_comm, hσ'_mk⟩ := hlift_abs σ₀
    have hσ_eq : σ' = σ := AlgEquiv.ext fun w ↦ by
      obtain ⟨z, rfl⟩ := eBar.surjective w
      have h1 := hσ'_comm z
      change eBar (eBar.symm ((galAut σ) (eBar z))) = (galAut σ') (eBar z) at h1
      rw [eBar.apply_symm_apply] at h1
      exact h1.symm
    rw [← hσ_eq, hσ'_mk, eG.symm_apply_apply]
  have hsha_fwd : ∀ y : H1 _ (DivisiblePadicTateTwist χ₀ i),
      y ∈ unramifiedOutsideTateShafarevich ℓ F₀ S₀ Set.Subset.rfl i →
      eH1.symm y ∈ unramifiedOutsideTateShafarevich ℓ F S Set.Subset.rfl i := fun y hy ↦ by
    rw [explicitMap1Equiv_symm_apply]
    exact mem_divisibleSha_shrink_pullback eF.symm eBar.symm
      (fun c ↦ eBar.injective (by rw [eBar.apply_symm_apply, heBar, eF.apply_symm_apply]))
      Set.Subset.rfl Set.Subset.rfl hS_fwd eG.symm hlift_symm
      (fun g ↦ (hχ_eq (eG.symm g)).symm.trans (congrArg χ (eG.apply_symm_apply g))) i hy
  let eSha : unramifiedOutsideTateShafarevich ℓ F₀ S₀ Set.Subset.rfl i ≃+
      unramifiedOutsideTateShafarevich ℓ F S Set.Subset.rfl i :=
    { toFun := fun y ↦ ⟨eH1.symm y.1, hsha_fwd y.1 y.2⟩
      invFun := fun x ↦ ⟨eH1 x.1, hsha_bwd x.1 x.2⟩
      left_inv := fun y ↦ Subtype.ext (eH1.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (eH1.symm_apply_apply x.1)
      map_add' := fun y₁ y₂ ↦ Subtype.ext (eH1.symm.map_add y₁.1 y₂.1) }
  exact ⟨⟨eH2⟩, ⟨eSha⟩⟩

private theorem natCard_outsideSha_enlarge_eq (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {j : ℤ} (hj : j ≠ 0) :
    Nat.card (unramifiedOutsideTateShafarevich ℓ F S hSℓ j) =
      Nat.card (unramifiedOutsideTateShafarevich ℓ F (primesAboveSet F ℓ) Set.Subset.rfl j) := by
  have hSha_char : ∀ (T : Set (HeightOneSpectrum (𝓞 F))) (hTℓ : primesAboveSet F ℓ ⊆ T)
      (x : H1 (unramifiedOutsideGaloisGroup F T)
        (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F T hTℓ) j)),
      x ∈ unramifiedOutsideTateShafarevich ℓ F T hTℓ j ↔
        ∀ v : T, ramifiedLocalRes (unramifiedOutsideCyclotomicChar ℓ F T hTℓ)
          (unramifiedOutsideChar_mk ℓ F T hTℓ) j v.1 x = 0 := fun T hTℓ x ↦ by
    rw [mem_unramifiedOutsideTateShafarevich_iff]
    refine forall_congr' fun v ↦ ?_
    have hmap_eq : ∀ (φ ψ : Field.absoluteGaloisGroup (v.1.adicCompletion F) →ₜ*
        unramifiedOutsideGaloisGroup F T)
        (hφ : ∀ (h : Field.absoluteGaloisGroup (v.1.adicCompletion F))
          (m : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F T hTℓ) j),
          ({ toFun := fun y : DivisiblePadicTateTwist
              (unramifiedOutsideCyclotomicChar ℓ F T hTℓ) j ↦
              (⟨y.val⟩ : DivisiblePadicTateTwist
                (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F)) j)
             map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : _ →+ _) (φ h • m) =
            h • ⟨m.val⟩)
        (hψ : ∀ (h : Field.absoluteGaloisGroup (v.1.adicCompletion F))
          (m : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F T hTℓ) j),
          ({ toFun := fun y : DivisiblePadicTateTwist
              (unramifiedOutsideCyclotomicChar ℓ F T hTℓ) j ↦
              (⟨y.val⟩ : DivisiblePadicTateTwist
                (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F)) j)
             map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : _ →+ _) (ψ h • m) =
            h • ⟨m.val⟩),
        φ = ψ →
        explicitMap1 (unramifiedOutsideGaloisGroup F T) _ _ _ φ _ continuous_of_discreteTopology
          hφ x =
          explicitMap1 (unramifiedOutsideGaloisGroup F T) _ _ _ ψ _ continuous_of_discreteTopology
            hψ x := by
      rintro _ _ _ _ rfl
      rfl
    exact Eq.to_iff (congrArg (· = 0) (hmap_eq _ _ _ _ (ContinuousMonoidHom.ext fun h ↦
      unramifiedOutsideMk_apply F T
        (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h))))
  exact (finite_natCard_outsideEnlarge ℓ F (S₁ := primesAboveSet F ℓ) (S₂ := S)
    Set.Subset.rfl hSℓ hj (Iwasawa.unramifiedOutsideMaximalField_def F _)
    (Iwasawa.unramifiedOutsideMaximalField_def F _) (hSha_char _ _) (hSha_char _ _)).2.1.symm

private theorem half_le_log_two_mul_discr (F₀ : Type) [Field F₀] [NumberField F₀] :
    (1 : ℝ) / 2 ≤ Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ)) := by
  have hexp_lt : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at hneg
    have hpos : (0 : ℝ) < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp ((1 : ℝ) / 2) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp ((1 : ℝ) / 2)
          = (-(1 / 2 : ℝ) + 1) * Real.exp ((1 : ℝ) / 2) := by ring
        _ ≤ (Real.exp ((1 : ℝ) / 2))⁻¹ * Real.exp ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hneg hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have h1 : (1 : ℝ) ≤ ((NumberField.discr F₀).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F₀)
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_lt
    |>.trans (Real.log_le_log (by norm_num) (by linarith))

private theorem poly_err_le_nfCellBound (F₀ : Type) [Field F₀] [NumberField F₀]
    {i : ℕ} (hi : 2 ≤ i) :
    (((Module.finrank ℚ F₀ * i + 2) *
      (Module.finrank ℚ F₀ * (Module.finrank ℚ F₀ + i)) *
      (Module.finrank ℚ F₀ * i + 2) : ℕ) : ℝ) ≤ nfCellBound F₀ 64 4 i := by
  let d := Module.finrank ℚ F₀
  have hd : 1 ≤ d := Module.finrank_pos
  have hdi1 : d ≤ d * i := Nat.le_mul_of_pos_right d (by omega)
  have hdi2 : i ≤ d * i := Nat.le_mul_of_pos_left i hd
  have hdi_ge : 2 ≤ d * i := by nlinarith
  have h1 : d * i + 2 ≤ 2 * (d * i) := by omega
  have h2 : d * (d + i) ≤ 2 * (d * i) ^ 2 := by nlinarith
  have hprod_nat : (d * i + 2) * (d * (d + i)) * (d * i + 2) ≤ 8 * (d * i) ^ 4 := by
    calc (d * i + 2) * (d * (d + i)) * (d * i + 2)
        ≤ (2 * (d * i)) * (2 * (d * i) ^ 2) * (2 * (d * i)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h1
      _ = 8 * (d * i) ^ 4 := by ring
  have hlog2_gt := half_le_log_two_mul_discr F₀
  rw [nfCellBound_eq]
  have hcast_le : (((d * i + 2) * (d * (d + i)) * (d * i + 2) : ℕ) : ℝ) ≤
      64 * ((d * i : ℕ) : ℝ) ^ 4 * Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ)) := by
    have hnat_r : (((d * i + 2) * (d * (d + i)) * (d * i + 2) : ℕ) : ℝ) ≤
        8 * ((d * i : ℕ) : ℝ) ^ 4 := by exact_mod_cast hprod_nat
    have hpow_pos : (0 : ℝ) ≤ ((d * i : ℕ) : ℝ) ^ 4 := by positivity
    nlinarith
  exact hcast_le.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

/-- **Master universe-polymorphic Soulé minimal-locus reduction (`souleBound_of_locus`)**:
if minimal-locus étale Tate-twist cohomology `H2 (G_{F₀, S_ℓ(F₀)}) (PadicTateTwist χ_ℓ i)` over
base-universe number fields `F₀ : Type` is finite and satisfies single-prime and multi-prime
`nfCellBound F₀ C₁ B₁ i` bounds, then all four clauses of
`Iwasawa.soule_voronoi_etaleTateTwistCohomology_bound` hold unconditionally across `Type u`. -/
theorem souleBound_of_locus {C₁ : ℝ} {B₁ : ℕ} (hC₁ : 1 ≤ C₁) (hB₁ : 1 ≤ B₁)
    (hfin₀ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
      ∀ (F₀ : Type) [Field F₀] [NumberField F₀] {i : ℕ}, 2 ≤ i →
        Finite (H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ ℓ))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar ℓ F₀ (primesAboveSet F₀ ℓ) Set.Subset.rfl)
            (i : ℤ))))
    (hcard₀ : ∀ (F₀ : Type) [Field F₀] [NumberField F₀] {i : ℕ}, 2 ≤ i →
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
        Real.log (Nat.card (H2
          (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ ℓ))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar ℓ F₀ (primesAboveSet F₀ ℓ) Set.Subset.rfl)
            (i : ℤ))) : ℝ) ≤ nfCellBound F₀ C₁ B₁ i) ∧
      (∀ (L : Finset Nat.Primes), (∀ r ∈ L, r.1 ≠ 2) →
        (∑ r ∈ L,
          Real.log (Nat.card (H2
            (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
            (PadicTateTwist
              (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
              (i : ℤ))) : ℝ)) ≤ nfCellBound F₀ C₁ B₁ i)) :
    ∃ (C₀ : ℝ) (B₀ : ℕ), 1 ≤ C₀ ∧ 1 ≤ B₀ ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
        ∀ (F : Type u) [Field F] [NumberField F]
          {S : Set (HeightOneSpectrum (𝓞 F))}, S.Finite →
          ∀ (hSℓ : primesAboveSet F ℓ ⊆ S) {i : ℕ}, 2 ≤ i →
            Finite (TauCeti.ContCohomology.H2 (unramifiedOutsideGaloisGroup F S)
              (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) (i : ℤ))) ∧
            Finite (unramifiedOutsideTateShafarevich ℓ F S hSℓ (1 - (i : ℤ)))) ∧
      (∀ (F : Type u) [Field F] [NumberField F] {i : ℕ}, 2 ≤ i →
        (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
          Real.log (Nat.card (TauCeti.ContCohomology.H2
            (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
            (PadicTateTwist
              (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl)
              (i : ℤ))) : ℝ) ≤
            Real.exp (C₀ * ((Module.finrank ℚ F * i : ℕ) : ℝ) ^ B₀ *
              Real.log (2 * ((NumberField.discr F).natAbs : ℝ)))) ∧
        (∀ (L : Finset Nat.Primes), (∀ r ∈ L, r.1 ≠ 2) →
          ∀ (SOf : Nat.Primes → Set (HeightOneSpectrum (𝓞 F))),
            (∀ r ∈ L, (SOf r).Finite) →
            ∀ (hSℓOf : ∀ r : Nat.Primes, primesAboveSet F r.1 ⊆ SOf r),
              (∑ r ∈ L,
                Real.log (Nat.card
                  (unramifiedOutsideTateShafarevich r.1 F (SOf r) (hSℓOf r)
                    (1 - (i : ℤ))) : ℝ)) ≤
                Real.exp (C₀ * ((Module.finrank ℚ F * i : ℕ) : ℝ) ^ B₀ *
                  Real.log (2 * ((NumberField.discr F).natAbs : ℝ))))) := by
  let C₀ : ℝ := C₁ + 65
  let B₀ : ℕ := max B₁ 4
  refine ⟨C₀, B₀, by linarith, le_trans hB₁ (le_max_left B₁ 4), ?_, ?_⟩
  · intro ℓ _ hℓ2 F _ _ S hSfin hSℓ i hi
    exact enlargeLocus_finite hℓ2 hi (fun E _ _ ↦ hfin₀ ℓ hℓ2 E hi) F hSfin hSℓ
  · intro F _ _ i hi
    obtain ⟨F₀, _, _, hdeg, hdiscr, hequiv⟩ := exists_uniform_shrink_model F
    have hnf_eq : nfCellBound F₀ C₀ B₀ i =
        Real.exp (C₀ * ((Module.finrank ℚ F * i : ℕ) : ℝ) ^ B₀ *
          Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) := by
      rw [nfCellBound_eq, hdeg, hdiscr]
    refine ⟨fun ℓ _ hℓ2 ↦ ?_, fun L hL2 SOf _ hSℓOf ↦ ?_⟩
    · obtain ⟨⟨eH2⟩, _⟩ := hequiv ℓ (i : ℤ)
      rw [← Nat.card_congr eH2.toEquiv, ← hnf_eq]
      exact ((hcard₀ F₀ hi).1 ℓ hℓ2).trans
        (nfCellBound_mono F₀ (by linarith) (by dsimp [C₀]; linarith) (le_max_left B₁ 4)
          (by omega) le_rfl)
    · rw [← hnf_eq]
      have hcard_sha_eq : ∀ r : Nat.Primes,
          Nat.card (unramifiedOutsideTateShafarevich r.1 F (SOf r) (hSℓOf r) (1 - (i : ℤ))) =
            Nat.card (unramifiedOutsideTateShafarevich r.1 F₀ (primesAboveSet F₀ r.1)
              Set.Subset.rfl (1 - (i : ℤ))) := fun r ↦ by
        let _ : Fact r.1.Prime := ⟨r.2⟩
        obtain ⟨_, ⟨eSha⟩⟩ := hequiv r.1 (1 - (i : ℤ))
        exact (natCard_outsideSha_enlarge_eq r.1 F (hSℓOf r) (by omega)).trans
          (Nat.card_congr eSha.symm.toEquiv)
      have hsum_eq : (∑ r ∈ L, Real.log (Nat.card
          (unramifiedOutsideTateShafarevich r.1 F (SOf r) (hSℓOf r) (1 - (i : ℤ))) : ℝ)) =
          ∑ r ∈ L, Real.log (Nat.card (unramifiedOutsideTateShafarevich r.1 F₀
            (primesAboveSet F₀ r.1) Set.Subset.rfl (1 - (i : ℤ))) : ℝ) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hcard_sha_eq r]
      rw [hsum_eq]
      let d := Module.finrank ℚ F₀
      have hterm_le : ∀ r ∈ L,
          Real.log (Nat.card (unramifiedOutsideTateShafarevich r.1 F₀
            (primesAboveSet F₀ r.1) Set.Subset.rfl (1 - (i : ℤ))) : ℝ) ≤
            Real.log (Nat.card (H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
              (PadicTateTwist
                (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
                (i : ℤ))) : ℝ) +
              (if r.1 ≤ d * i + 2 then
                ((d * (d + i) * (d * i + 2) : ℕ) : ℝ) else 0) := fun r hrL ↦ by
        let _ : Fact r.1.Prime := ⟨r.2⟩
        have hr2 : r.1 ≠ 2 := hL2 r hrL
        have hfin_r := hfin₀ r.1 hr2 F₀ hi
        have _ := hfin_r
        have hbounds := card_outsideSha_le hr2 F₀ hi hfin_r
        by_cases hsm : r.1 ≤ d * i + 2
        · simp only [hsm, ↓reduceIte]
          have hpos_h2 : (0 : ℝ) < Nat.card (H2
              (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
              (PadicTateTwist
                (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
                (i : ℤ))) := Nat.cast_pos.mpr (@Nat.card_pos _ ⟨0⟩ _)
          have hpos_sha : (0 : ℝ) < Nat.card (unramifiedOutsideTateShafarevich r.1 F₀
              (primesAboveSet F₀ r.1) Set.Subset.rfl (1 - (i : ℤ))) := by
            have _ := finite_unramifiedOutsideTateShafarevich_of_finite_h2 hr2
              (EtaleSelmer.nonempty_and_finite_primesAboveSet F₀ r.1).2 Set.Subset.rfl
              (by exact_mod_cast hi) hfin_r
            exact Nat.cast_pos.mpr (@Nat.card_pos _ ⟨0⟩ _)
          have hlog_mul : Real.log (Nat.card (unramifiedOutsideTateShafarevich r.1 F₀
              (primesAboveSet F₀ r.1) Set.Subset.rfl (1 - (i : ℤ))) : ℝ) ≤
              Real.log (Nat.card (H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
                (PadicTateTwist
                  (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
                  (i : ℤ))) : ℝ) +
                ((d * (d + i) : ℕ) : ℝ) * Real.log (r.1 : ℝ) := by
            have hle_nat : (Nat.card (unramifiedOutsideTateShafarevich r.1 F₀
                (primesAboveSet F₀ r.1) Set.Subset.rfl (1 - (i : ℤ))) : ℝ) ≤
                (Nat.card (H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
                  (PadicTateTwist
                    (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
                    (i : ℤ))) : ℝ) * ((r.1 : ℝ) ^ (d * (d + i))) := by
              exact_mod_cast hbounds.2
            have hr_pos : (0 : ℝ) < (r.1 : ℝ) ^ (d * (d + i)) :=
              pow_pos (Nat.cast_pos.mpr r.2.pos) _
            calc Real.log (Nat.card (unramifiedOutsideTateShafarevich r.1 F₀
                  (primesAboveSet F₀ r.1) Set.Subset.rfl (1 - (i : ℤ))) : ℝ)
                ≤ Real.log (_ * ((r.1 : ℝ) ^ (d * (d + i)))) := Real.log_le_log hpos_sha hle_nat
              _ = Real.log _ + Real.log ((r.1 : ℝ) ^ (d * (d + i))) :=
                  Real.log_mul hpos_h2.ne' hr_pos.ne'
              _ = Real.log _ + ((d * (d + i) : ℕ) : ℝ) * Real.log (r.1 : ℝ) := by
                  rw [Real.log_pow]
          have hlog_r : Real.log (r.1 : ℝ) ≤ ((d * i + 2 : ℕ) : ℝ) := by
            have hr_le : (r.1 : ℝ) ≤ ((d * i + 2 : ℕ) : ℝ) := by exact_mod_cast hsm
            exact (Real.log_le_self (Nat.cast_nonneg r.1)).trans hr_le
          have hprod_le : ((d * (d + i) : ℕ) : ℝ) * Real.log (r.1 : ℝ) ≤
              ((d * (d + i) * (d * i + 2) : ℕ) : ℝ) := by
            rw [Nat.cast_mul (d * (d + i)) (d * i + 2)]
            exact mul_le_mul_of_nonneg_left hlog_r (Nat.cast_nonneg _)
          linarith
        · simp only [hsm, ↓reduceIte, add_zero]
          have hgt : d * i + 2 < r.1 := Nat.lt_of_not_ge hsm
          have hpos_sha : (0 : ℝ) < Nat.card (unramifiedOutsideTateShafarevich r.1 F₀
              (primesAboveSet F₀ r.1) Set.Subset.rfl (1 - (i : ℤ))) := by
            have _ := finite_unramifiedOutsideTateShafarevich_of_finite_h2 hr2
              (EtaleSelmer.nonempty_and_finite_primesAboveSet F₀ r.1).2 Set.Subset.rfl
              (by exact_mod_cast hi) hfin_r
            exact Nat.cast_pos.mpr (@Nat.card_pos _ ⟨0⟩ _)
          exact Real.log_le_log hpos_sha (by exact_mod_cast hbounds.1 hgt)
      have hsum_err : (∑ r ∈ L, (if r.1 ≤ d * i + 2 then
          ((d * (d + i) * (d * i + 2) : ℕ) : ℝ) else 0)) ≤ nfCellBound F₀ 64 4 i := by
        classical
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_sm : ((L.filter fun r : Nat.Primes ↦ r.1 ≤ d * i + 2).card : ℝ) ≤
            ((d * i + 2 : ℕ) : ℝ) := by
          exact_mod_cast card_small_primes_le L (d * i + 2)
        have hmul_sm : ((L.filter fun r : Nat.Primes ↦ r.1 ≤ d * i + 2).card : ℝ) *
            ((d * (d + i) * (d * i + 2) : ℕ) : ℝ) ≤
            (((d * i + 2) * (d * (d + i)) * (d * i + 2) : ℕ) : ℝ) := by
          calc ((L.filter fun r : Nat.Primes ↦ r.1 ≤ d * i + 2).card : ℝ) *
                ((d * (d + i) * (d * i + 2) : ℕ) : ℝ)
              ≤ ((d * i + 2 : ℕ) : ℝ) * ((d * (d + i) * (d * i + 2) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hcard_sm (Nat.cast_nonneg _)
            _ = (((d * i + 2) * (d * (d + i)) * (d * i + 2) : ℕ) : ℝ) := by
                push_cast
                ring
        exact hmul_sm.trans (poly_err_le_nfCellBound F₀ hi)
      calc (∑ r ∈ L, Real.log (Nat.card (unramifiedOutsideTateShafarevich r.1 F₀
            (primesAboveSet F₀ r.1) Set.Subset.rfl (1 - (i : ℤ))) : ℝ))
          ≤ (∑ r ∈ L, Real.log (Nat.card (H2
              (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
              (PadicTateTwist
                (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
                (i : ℤ))) : ℝ)) +
              ∑ r ∈ L, (if r.1 ≤ d * i + 2 then
                ((d * (d + i) * (d * i + 2) : ℕ) : ℝ) else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum hterm_le
        _ ≤ nfCellBound F₀ C₁ B₁ i + nfCellBound F₀ 64 4 i :=
            add_le_add ((hcard₀ F₀ hi).2 L hL2) hsum_err
        _ ≤ nfCellBound F₀ (C₁ + 64 + 1) (max B₁ 4) i :=
            nfCellBound_add_le F₀ (by linarith) (by norm_num) B₁ 4 (by omega)
        _ = nfCellBound F₀ C₀ B₀ i := by
            dsimp only [C₀, B₀]
            ring_nf

/-- **Chern-surjection minimal-locus Soulé reduction (`souleBound_of_chern`)**:
derives all four clauses of `Iwasawa.soule_voronoi_etaleTateTwistCohomology_bound` across `Type u`
from single-prime `nfCellBound` control of `H2 (G_{F₀, S_ℓ}) (PadicTateTwist χ_ℓ i)` together with,
for each `(F₀, i)`, a finite abelian group `K₀` (`log |K₀| ≤ nfCellBound F₀ C₁ B₁ i`) admitting a
Soulé Chern map of factorial exponent `(M)!` into `H2 (G_{F₀, S_r}) (PadicTateTwist χ_r i)` for all
odd primes `r > M`, where `M ≤ C₂ * (Module.finrank ℚ F₀ * i) ^ B₂`. -/
theorem souleBound_of_chern {C₁ : ℝ} {B₁ C₂ B₂ : ℕ} (hC₁ : 1 ≤ C₁) (hB₁ : 1 ≤ B₁)
    (hfin₀ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
      ∀ (F₀ : Type) [Field F₀] [NumberField F₀] {i : ℕ}, 2 ≤ i →
        Finite (H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ ℓ))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar ℓ F₀ (primesAboveSet F₀ ℓ) Set.Subset.rfl)
            (i : ℤ))))
    (hsingle₀ : ∀ (F₀ : Type) [Field F₀] [NumberField F₀] {i : ℕ}, 2 ≤ i →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
        Real.log (Nat.card (H2
          (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ ℓ))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar ℓ F₀ (primesAboveSet F₀ ℓ) Set.Subset.rfl)
            (i : ℤ))) : ℝ) ≤ nfCellBound F₀ C₁ B₁ i)
    (hchern₀ : ∀ (F₀ : Type) [Field F₀] [NumberField F₀] {i : ℕ}, 2 ≤ i →
      ∃ (K₀ : Type) (_ : AddCommGroup K₀) (_ : Finite K₀) (M : ℕ),
        M ≤ C₂ * (Module.finrank ℚ F₀ * i) ^ B₂ ∧
        Real.log (Nat.card K₀ : ℝ) ≤ nfCellBound F₀ C₁ B₁ i ∧
        ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → M < r →
          ∃ ch : K₀ →+ H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r))
            (PadicTateTwist
              (unramifiedOutsideCyclotomicChar r F₀ (primesAboveSet F₀ r) Set.Subset.rfl)
              (i : ℤ)),
            IsSouleChern M ch) :
    ∃ (C₀ : ℝ) (B₀ : ℕ), 1 ≤ C₀ ∧ 1 ≤ B₀ ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
        ∀ (F : Type u) [Field F] [NumberField F]
          {S : Set (HeightOneSpectrum (𝓞 F))}, S.Finite →
          ∀ (hSℓ : primesAboveSet F ℓ ⊆ S) {i : ℕ}, 2 ≤ i →
            Finite (TauCeti.ContCohomology.H2 (unramifiedOutsideGaloisGroup F S)
              (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) (i : ℤ))) ∧
            Finite (unramifiedOutsideTateShafarevich ℓ F S hSℓ (1 - (i : ℤ)))) ∧
      (∀ (F : Type u) [Field F] [NumberField F] {i : ℕ}, 2 ≤ i →
        (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
          Real.log (Nat.card (TauCeti.ContCohomology.H2
            (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
            (PadicTateTwist
              (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl)
              (i : ℤ))) : ℝ) ≤
            Real.exp (C₀ * ((Module.finrank ℚ F * i : ℕ) : ℝ) ^ B₀ *
              Real.log (2 * ((NumberField.discr F).natAbs : ℝ)))) ∧
        (∀ (L : Finset Nat.Primes), (∀ r ∈ L, r.1 ≠ 2) →
          ∀ (SOf : Nat.Primes → Set (HeightOneSpectrum (𝓞 F))),
            (∀ r ∈ L, (SOf r).Finite) →
            ∀ (hSℓOf : ∀ r : Nat.Primes, primesAboveSet F r.1 ⊆ SOf r),
              (∑ r ∈ L,
                Real.log (Nat.card
                  (unramifiedOutsideTateShafarevich r.1 F (SOf r) (hSℓOf r)
                    (1 - (i : ℤ))) : ℝ)) ≤
                Real.exp (C₀ * ((Module.finrank ℚ F * i : ℕ) : ℝ) ^ B₀ *
                  Real.log (2 * ((NumberField.discr F).natAbs : ℝ))))) := by
  let C_m : ℝ := C₁ + 2 * (C₂ : ℝ) + 3
  let B_m : ℕ := max B₁ (B₂ + 1)
  refine souleBound_of_locus (C₁ := C_m) (B₁ := B_m)
    (by have hc2 : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg C₂; dsimp [C_m]; linarith)
    (le_trans hB₁ (le_max_left _ _)) hfin₀ fun F₀ _ _ i hi ↦ ⟨fun ℓ _ hℓ2 ↦ ?_, fun L hL2 ↦ ?_⟩
  · exact (hsingle₀ F₀ hi ℓ hℓ2).trans
      (nfCellBound_mono F₀ (by linarith)
        (by have hc2 : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg C₂; dsimp [C_m]; linarith)
        (le_max_left _ _) (by omega) le_rfl)
  · classical
    obtain ⟨K₀, _, _, M, hM_le, hK₀_log, hch⟩ := hchern₀ F₀ hi
    have hsplit : (∑ r ∈ L, Real.log (Nat.card (H2
        (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
        (PadicTateTwist
          (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
          (i : ℤ))) : ℝ)) =
        (∑ r ∈ L.filter (fun r : Nat.Primes ↦ r.1 ≤ M), Real.log (Nat.card (H2
          (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
            (i : ℤ))) : ℝ)) +
        (∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ M), Real.log (Nat.card (H2
          (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
            (i : ℤ))) : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not L (fun r : Nat.Primes ↦ r.1 ≤ M) _).symm
    have hsm_le : (∑ r ∈ L.filter (fun r : Nat.Primes ↦ r.1 ≤ M), Real.log (Nat.card (H2
        (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
        (PadicTateTwist
          (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
          (i : ℤ))) : ℝ)) ≤ (M : ℝ) * nfCellBound F₀ C₁ B₁ i := by
      calc (∑ r ∈ L.filter (fun r : Nat.Primes ↦ r.1 ≤ M), Real.log (Nat.card (H2
            (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
            (PadicTateTwist
              (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
              (i : ℤ))) : ℝ))
          ≤ ∑ _ ∈ L.filter (fun r : Nat.Primes ↦ r.1 ≤ M), nfCellBound F₀ C₁ B₁ i :=
            Finset.sum_le_sum fun r hr ↦ by
              let _ : Fact r.1.Prime := ⟨r.2⟩
              exact hsingle₀ F₀ hi r.1 (hL2 r (Finset.mem_filter.mp hr).1)
        _ = ((L.filter (fun r : Nat.Primes ↦ r.1 ≤ M)).card : ℝ) * nfCellBound F₀ C₁ B₁ i := by
            simp
        _ ≤ (M : ℝ) * nfCellBound F₀ C₁ B₁ i :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_small_primes_le L M)
              (nfCellBound_pos F₀ C₁ B₁ i).le
    have hlg_le : (∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ M), Real.log (Nat.card (H2
        (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
        (PadicTateTwist
          (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
          (i : ℤ))) : ℝ)) ≤ nfCellBound F₀ C₁ B₁ i := by
      have hstep1 : (∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ M), Real.log (Nat.card (H2
          (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
            (i : ℤ))) : ℝ)) ≤
          ∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ M),
            Real.log (Nat.card (primeTors K₀ r.1) : ℝ) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        let _ : Fact r.1.Prime := ⟨r.2⟩
        have hr2 : r.1 ≠ 2 := hL2 r (Finset.mem_filter.mp hr).1
        have hgt : M < r.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2
        have hfin_r := hfin₀ r.1 hr2 F₀ hi
        have _ := hfin_r
        have hprim : IsPrimePrimary
            (H2 (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
              (PadicTateTwist
                (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
                (i : ℤ))) r.1 :=
          isPrimePrimary_h2_padic
            (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl) (i : ℤ)
        obtain ⟨ch, hch_r⟩ := hch r.1 hr2 hgt
        exact log_le_primeTors_chern hprim hch_r hgt
      have hstep2 : (∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ M),
          Real.log (Nat.card (primeTors K₀ r.1) : ℝ)) ≤
          Real.log (Nat.card (Submodule.torsion ℤ K₀) : ℝ) :=
        sum_log_primeTors_le K₀ _
      have hstep3 : Real.log (Nat.card (Submodule.torsion ℤ K₀) : ℝ) ≤
          Real.log (Nat.card K₀ : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.card_pos)
          (by
            exact_mod_cast Nat.card_le_card_of_injective (Submodule.torsion ℤ K₀).subtype
              Subtype.val_injective)
      exact ((hstep1.trans hstep2).trans hstep3).trans hK₀_log
    have hM_bound : (M : ℝ) + 1 ≤ nfCellBound F₀ (2 * (C₂ : ℝ) + 2) (B₂ + 1) i := by
      let d := Module.finrank ℚ F₀
      have hd : 1 ≤ d := Module.finrank_pos
      have hdi : (1 : ℝ) ≤ ((d * i : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd (by omega)
      have hM_r : (M : ℝ) + 1 ≤ ((C₂ : ℝ) + 1) * ((d * i : ℕ) : ℝ) ^ B₂ := by
        have h1 : (M : ℝ) ≤ (C₂ : ℝ) * ((d * i : ℕ) : ℝ) ^ B₂ := by exact_mod_cast hM_le
        have h2 : (1 : ℝ) ≤ ((d * i : ℕ) : ℝ) ^ B₂ := one_le_pow₀ hdi
        linarith
      have hlog2_gt := half_le_log_two_mul_discr F₀
      rw [nfCellBound_eq]
      have hv : (M : ℝ) + 1 ≤
          (2 * (C₂ : ℝ) + 2) * ((d * i : ℕ) : ℝ) ^ (B₂ + 1) *
            Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ)) := by
        have hpow_le : ((d * i : ℕ) : ℝ) ^ B₂ ≤ ((d * i : ℕ) : ℝ) ^ (B₂ + 1) :=
          pow_le_pow_right₀ hdi (Nat.le_succ B₂)
        have hc0 : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg C₂
        calc (M : ℝ) + 1
            ≤ ((C₂ : ℝ) + 1) * ((d * i : ℕ) : ℝ) ^ B₂ := hM_r
          _ ≤ ((C₂ : ℝ) + 1) * ((d * i : ℕ) : ℝ) ^ (B₂ + 1) :=
              mul_le_mul_of_nonneg_left hpow_le (by linarith)
          _ = (2 * (C₂ : ℝ) + 2) * ((d * i : ℕ) : ℝ) ^ (B₂ + 1) * ((1 : ℝ) / 2) := by ring
          _ ≤ (2 * (C₂ : ℝ) + 2) * ((d * i : ℕ) : ℝ) ^ (B₂ + 1) *
                Real.log (2 * ((NumberField.discr F₀).natAbs : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog2_gt (by positivity)
      exact hv.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc (∑ r ∈ L, Real.log (Nat.card (H2
          (unramifiedOutsideGaloisGroup F₀ (primesAboveSet F₀ r.1))
          (PadicTateTwist
            (unramifiedOutsideCyclotomicChar r.1 F₀ (primesAboveSet F₀ r.1) Set.Subset.rfl)
            (i : ℤ))) : ℝ))
        ≤ (M : ℝ) * nfCellBound F₀ C₁ B₁ i + nfCellBound F₀ C₁ B₁ i := by
          rw [hsplit]
          exact add_le_add hsm_le hlg_le
      _ = ((M : ℝ) + 1) * nfCellBound F₀ C₁ B₁ i := by ring
      _ ≤ nfCellBound F₀ (2 * (C₂ : ℝ) + 2) (B₂ + 1) i * nfCellBound F₀ C₁ B₁ i :=
          mul_le_mul_of_nonneg_right hM_bound (nfCellBound_pos F₀ C₁ B₁ i).le
      _ = nfCellBound F₀ C₁ B₁ i * nfCellBound F₀ (2 * (C₂ : ℝ) + 2) (B₂ + 1) i := mul_comm _ _
      _ ≤ nfCellBound F₀ (C₁ + (2 * (C₂ : ℝ) + 2)) (max B₁ (B₂ + 1)) i :=
          nfCellBound_mul_le F₀ (by linarith) (by positivity) B₁ (B₂ + 1) (by omega)
      _ ≤ nfCellBound F₀ C_m B_m i :=
          nfCellBound_mono F₀ (by positivity)
            (by have hc2 : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg C₂; dsimp [C_m]; linarith)
            le_rfl (by omega) le_rfl

/-- **Unconditional $5$-adic Shafarevich vanishing over $\mathbb{Q}$ across all finite prime sets**:
for every finite set $S \supseteq S_5(\mathbb{Q})$ of rational primes,
`unramifiedOutsideTateShafarevich 5 ℚ S hS₅ (-1)` is a subsingleton. -/
theorem ratFive_sha_subsingleton {S : Set (HeightOneSpectrum (𝓞 ℚ))} (hSfin : S.Finite)
    (hS₅ : primesAboveSet ℚ 5 ⊆ S) :
    Subsingleton (unramifiedOutsideTateShafarevich 5 ℚ S hS₅ (-1)) := by
  have hfin_pair := ratFive_enlarge_finite (S := S) hSfin hS₅ (i := 2) (by decide)
  have hfin_min := ratFive_enlarge_finite (S := primesAboveSet ℚ 5)
    (EtaleSelmer.nonempty_and_finite_primesAboveSet ℚ 5).2 Set.Subset.rfl (i := 2)
    (by decide)
  have hM : unramifiedOutsideMaximalField ℚ (primesAboveSet ℚ 5) =
      EtaleSelmer.maximalUnramifiedField ℚ (primesAboveSet ℚ 5) :=
    (Iwasawa.unramifiedOutsideMaximalField_def ℚ _).trans
      (EtaleSelmer.unramifiedOutsideMaximalField_eq_sSup ℚ _).symm
  let eG : unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 5) ≃ₜ*
      EtaleSelmer.sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 5) :=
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
  have hχ : ∀ g₂ : EtaleSelmer.sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 5),
      unramifiedOutsideCyclotomicChar 5 ℚ _ Set.Subset.rfl (eG.symm g₂) =
        EtaleSelmer.sRamifiedCyclotomicChar 5 ℚ _ Set.Subset.rfl g₂ := fun g₂ ↦ by
    obtain ⟨σ, rfl⟩ := EtaleSelmer.surjective_sRamifiedMk ℚ _ g₂
    let σG : Gal(AlgebraicClosure ℚ/ℚ) := σ
    have hs : eG.symm (EtaleSelmer.sRamifiedMk ℚ _ σ) =
        AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField ℚ (primesAboveSet ℚ 5)) σG := by
      rw [EtaleSelmer.sRamifiedMk_apply]
      exact subextResHom_restrictNormal hM.le σG
    rw [hs, unramifiedOutsideChar_mk, EtaleSelmer.sRamifiedCyclotomicChar_mk]
  let eC : PadicTateTwist (unramifiedOutsideCyclotomicChar 5 ℚ _ Set.Subset.rfl) 2 ≃+
      PadicTateTwist (EtaleSelmer.sRamifiedCyclotomicChar 5 ℚ _ Set.Subset.rfl) 2 :=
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
  have _ : Subsingleton (H2 (EtaleSelmer.sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 5))
      (PadicTateTwist (EtaleSelmer.sRamifiedCyclotomicChar 5 ℚ _ Set.Subset.rfl) 2)) :=
    (EtaleSelmer.subsingleton_and_finite_h2_padicTateTwist_rat_five 2).1
  have hsub2 : Subsingleton (H2 (unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 5))
      (PadicTateTwist (unramifiedOutsideCyclotomicChar 5 ℚ _ Set.Subset.rfl) 2)) :=
    e2.injective.subsingleton
  have hlarge : Module.finrank ℚ ℚ * 2 + 2 < 5 := by
    rw [Module.finrank_self]
    decide
  have hcard_min_le : Nat.card (unramifiedOutsideTateShafarevich 5 ℚ (primesAboveSet ℚ 5)
      Set.Subset.rfl (1 - (2 : ℤ))) ≤ 1 :=
    ((card_outsideSha_le (r := 5) (by decide) ℚ (i := 2) (by decide) hfin_min.1).1 hlarge).trans_eq
      (@Nat.card_unique _ ⟨0⟩ hsub2)
  have hcard_S : Nat.card (unramifiedOutsideTateShafarevich 5 ℚ S hS₅ (-1)) ≤ 1 := by
    have heq := natCard_outsideSha_enlarge_eq 5 ℚ hS₅ (j := -1) (by decide)
    rw [heq]
    exact hcard_min_le
  have _ : Finite (unramifiedOutsideTateShafarevich 5 ℚ S hS₅ (-1)) := hfin_pair.2
  exact Finite.card_le_one_iff_subsingleton.mp hcard_S

end MasterSouleReduction

end PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.PrimesAboveReduction

end
