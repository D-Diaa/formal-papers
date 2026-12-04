module

public import PaperLib.NumberTheory.Chebotarev.Gassmann.Basic

import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.IntermediateRing
import TauCeti.RepresentationTheory.OfMulAction.QuotientToInvariants

/-!
# The Gassmann--Perlis Theorem and Klein-Four Separation

This module establishes the 5-way Gassmann--Perlis characterization of arithmetic equivalence for
intermediate fields of a finite Galois extension of number fields (including ramified primes via
inertia-orbit descent), derives normal-closure invariance and Galois rigidity, and constructs the
Klein-four separation showing that global cycle-type distributions alone do not force
almost-conjugacy.

## Main declarations

* `NumberField.Chebotarev.areArithmeticallyEquivalent_of_almostConjugate`,
  `NumberField.Chebotarev.almostConjugate_of_hasDirichletDensity_disagreement_zero`:
  the ramified/unramified local-global and Chebotarev density bridges between almost-conjugacy and
  arithmetic equivalence.
* `NumberField.Chebotarev.almostConjugate_tfae`,
  `NumberField.Chebotarev.areArithmeticallyEquivalent_iff_almostConjugate`,
  `NumberField.Chebotarev.areArithmeticallyEquivalent_iff_finite_disagreement`,
  `NumberField.Chebotarev.areArithmeticallyEquivalent_iff_hasNaturalDensity_zero`,
  `NumberField.Chebotarev.areArithmeticallyEquivalent_iff_hasDirichletDensity_zero`:
  the 5-way Gassmann--Perlis equivalence for intermediate fields of a finite Galois extension.
* `NumberField.Chebotarev.AreArithmeticallyEquivalent.normalClosure_eq`,
  `NumberField.Chebotarev.areArithmeticallyEquivalent_iff_eq_of_normal`:
  normal-closure invariance and Galois rigidity under arithmetic equivalence.
* `NumberField.Chebotarev.exists_kleinFour_not_almostConjugate_same_fullCycleType_dist`:
  Klein-four separation of global cycle-type distributions from almost-conjugacy.
-/

public section

open scoped NumberField Pointwise
open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField.Chebotarev

/-! ### The Gassmann--Perlis theorem on arithmetic equivalence -/

section GassmannPerlis

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra K M] [IsGalois K M]

/-- Local-global splitting-type formula at an arbitrary prime (possibly ramified): for a finite
Galois extension $M / K$, a subgroup $H \le \mathrm{Gal}(M / K)$, a maximal ideal $Q$ of
$\mathcal{O}_M$ above $\mathfrak{p}$ with decomposition group $D = D(Q)$ and inertia subgroup
$I = I(Q) \trianglelefteq D$, and any arithmetic Frobenius $\sigma$ at $Q$, the full cycle type of
the residual Frobenius coset $\bar{\sigma} \in D / I$ acting on the $I$-orbit space
$I \backslash (\mathrm{Gal}(M / K) / H)$ equals the splitting type
$\mathrm{st}_{M^H / K}(\mathfrak{p})$. -/
private theorem fullCycleType_residualFrob_eq_splittingType_fixedField
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) [Q.IsMaximal] [Q.LiesOver 𝔭.asIdeal]
    (H : Subgroup (M ≃ₐ[K] M)) {σ : M ≃ₐ[K] M} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    [(Q.inertia (MulAction.stabilizer (M ≃ₐ[K] M) Q)).Normal]
    [Fintype (MulAction.orbitRel.Quotient (Q.inertia (MulAction.stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ H))]
    [DecidableEq (MulAction.orbitRel.Quotient (Q.inertia (MulAction.stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ H))] :
    (MulAction.toPerm
      (QuotientGroup.mk (s := Q.inertia (MulAction.stabilizer (M ≃ₐ[K] M) Q))
        ⟨σ, hσ.mem_stabilizer⟩) :
      Equiv.Perm (MulAction.orbitRel.Quotient (Q.inertia (MulAction.stabilizer (M ≃ₐ[K] M) Q))
        ((M ≃ₐ[K] M) ⧸ H))).fullCycleType =
      splittingType K ↥(IntermediateField.fixedField H) 𝔭 := by
  classical
  let G := M ≃ₐ[K] M
  let D := MulAction.stabilizer G Q
  let I := Q.inertia D
  let σD : D := ⟨σ, hσ.mem_stabilizer⟩
  let σbar : D ⧸ I := QuotientGroup.mk σD
  let X := G ⧸ H
  let Y := MulAction.orbitRel.Quotient I X
  let C_ring := 𝓞 ↥(IntermediateField.fixedField H)
  have : Module.Finite ℤ (𝓞 M) := Module.IsNoetherian.finite ℤ (𝓞 M)
  have : Module.Finite (𝓞 K) (𝓞 M) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 M)
  have : Module.Finite ℤ C_ring := Module.IsNoetherian.finite ℤ C_ring
  have : Module.Finite (𝓞 K) C_ring := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) C_ring
  have : IsGaloisGroup G (𝓞 K) (𝓞 M) := inferInstance
  have : IsGaloisGroup H C_ring (𝓞 M) := inferInstance
  have : FaithfulSMul C_ring (𝓞 M) := inferInstance
  have hQunder : Q.under (𝓞 K) = 𝔭.asIdeal := (Q.over_def 𝔭.asIdeal).symm
  have hI_map : (Q.inertia (MulAction.stabilizer G Q)).map (MulAction.stabilizer G Q).subtype =
      Q.inertia G := by
    rw [← Ideal.Quotient.ker_stabilizerHom (P := Q) (p := Q.under (𝓞 K)) (G := G),
      Ideal.Quotient.map_ker_stabilizer_subtype]
  have hzpow_top : Subgroup.zpowers σbar = ⊤ := by
    rw [eq_top_iff]
    intro xbar _
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective xbar
    have hd : d ∈ (Subgroup.zpowers σD : Set D) * (I : Set D) := by
      dsimp only [I, D, σD]
      rw [← Subgroup.mul_normal, Ideal.zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ]
      exact Subgroup.mem_top d
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hd
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    change QuotientGroup.mk (σD ^ n * z) ∈ Subgroup.zpowers σbar
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz, mul_one, QuotientGroup.mk_zpow]
    exact Subgroup.zpow_mem_zpowers σbar n
  let πX : X → 𝔭.asIdeal.primesOver C_ring := Ideal.primesOverOfCoset 𝔭.asIdeal Q H C_ring
  let πY : Y → 𝔭.asIdeal.primesOver C_ring :=
    Quotient.lift πX fun x₁ x₂ hx ↦ by
      rw [Ideal.primesOverOfCoset_eq_iff, MulAction.mem_orbit_iff]
      obtain ⟨i, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hx)
      exact ⟨i.1, rfl⟩
  have hsame (y₁ y₂ : Y) : (MulAction.toPerm σbar : Equiv.Perm Y).SameCycle y₁ y₂ ↔
      πY y₁ = πY y₂ := by
    induction y₁ using Quotient.inductionOn with | h x₁ => ?_
    induction y₂ using Quotient.inductionOn with | h x₂ => ?_
    change (MulAction.toPerm σbar).SameCycle ⟦x₁⟧ ⟦x₂⟧ ↔ πX x₁ = πX x₂
    rw [eq_comm (a := πX x₁), Ideal.primesOverOfCoset_eq_iff,
      Equiv.Perm.sameCycle_iff_mem_orbit_zpowers]
    constructor
    · rintro ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
      have hsmul : (σbar ^ k) • (⟦x₁⟧ : Y) = ⟦x₂⟧ := by
        change ((MulAction.toPerm σbar) ^ k) ⟦x₁⟧ = ⟦x₂⟧ at hk
        rwa [← MulAction.toPermHom_apply (G := D ⧸ I) (α := Y), ← map_zpow,
          MulAction.toPermHom_apply, MulAction.toPerm_apply] at hk
      have hsmul' : (⟦(σD ^ k) • x₁⟧ : Y) = ⟦x₂⟧ := by
        rwa [← QuotientGroup.mk_zpow] at hsmul
      obtain ⟨i, hi⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact hsmul'))
      refine ⟨i.1⁻¹ * σD ^ k, ?_⟩
      change (i.1⁻¹ * σD ^ k) • x₁ = x₂
      rw [mul_smul, ← hi]
      exact inv_smul_smul i x₂
    · rintro ⟨d, rfl⟩
      have hd_zpow : (QuotientGroup.mk d : D ⧸ I) ∈ Subgroup.zpowers σbar := by
        rw [hzpow_top]; exact Subgroup.mem_top _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hd_zpow
      refine ⟨⟨(MulAction.toPerm σbar) ^ k, Subgroup.zpow_mem_zpowers _ k⟩, ?_⟩
      change ((MulAction.toPerm σbar) ^ k) ⟦x₁⟧ = ⟦d • x₁⟧
      rw [← MulAction.toPermHom_apply, ← map_zpow, MulAction.toPermHom_apply,
        MulAction.toPerm_apply, hk]
      rfl
  have hπY_surj : Function.Surjective πY := fun P ↦ by
    obtain ⟨x, hx⟩ := Ideal.primesOverOfCoset_surjective 𝔭.asIdeal Q H C_ring P
    exact ⟨⟦x⟧, hx⟩
  have hsep : Algebra.IsSeparable (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 M ⧸ Q) := by
    have : (Q.under (𝓞 K)).IsMaximal := hQunder ▸ 𝔭.isMaximal
    let _ : Field (𝓞 K ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
    let _ : Field (𝓞 M ⧸ Q) := Ideal.Quotient.field Q
    have hne : Q.under (𝓞 K) ≠ ⊥ := hQunder ▸ 𝔭.ne_bot
    have : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := Ring.HasFiniteQuotients.finiteQuotient hne
    have : Module.Finite (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 M ⧸ Q) :=
      Module.Finite.of_restrictScalars_finite (𝓞 K) (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 M ⧸ Q)
    exact inferInstance
  have hI_card (x : X) :
      Nat.card (MulAction.orbit I x) = (πX x).1.ramificationIdx (𝓞 K) := by
    induction x using QuotientGroup.induction_on with | H ρ => ?_
    have horb_eq : MulAction.orbit I (ρ : G ⧸ H) = MulAction.orbit (Q.inertia G) (ρ : G ⧸ H) := by
      rw [← hI_map]
      ext z
      simp only [MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i.1.1, i.1, i.2, rfl⟩, rfl⟩
      · rintro ⟨⟨g, d, hd, rfl⟩, rfl⟩
        exact ⟨⟨d, hd⟩, rfl⟩
    rw [horb_eq, Subgroup.card_orbit_quotientGroup_mk, Ideal.coe_primesOverOfCoset_mk,
      Q.ramificationIdx_under_smul_eq_relIndex_inertia H C_ring ρ⁻¹]
  have hfib_card (P : 𝔭.asIdeal.primesOver C_ring) :
      (Finset.univ.filter fun y : Y ↦ πY y = P).card = P.1.inertiaDeg (𝓞 K) := by
    obtain ⟨x₀, hx₀⟩ := Ideal.primesOverOfCoset_surjective 𝔭.asIdeal Q H C_ring P
    have hX_card : (Finset.univ.filter fun x : X ↦ πX x = P).card =
        P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) := by
      have hset : (Finset.univ.filter fun x : X ↦ πX x = P) =
          (MulAction.orbit D x₀).toFinset := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
        rw [← hx₀, Ideal.primesOverOfCoset_eq_iff]
      rw [hset, Set.toFinset_card, ← Nat.card_eq_fintype_card,
        Ideal.card_orbit_stabilizer_coset 𝔭.asIdeal Q H C_ring x₀, hx₀]
    have hpart : (Finset.univ.filter fun x : X ↦ πX x = P).card =
        (Finset.univ.filter fun y : Y ↦ πY y = P).card * P.1.ramificationIdx (𝓞 K) := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := fun x : X ↦ (⟦x⟧ : Y))
          (t := Finset.univ.filter fun y : Y ↦ πY y = P) (fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx)]
      have hconst : ∀ y ∈ Finset.univ.filter (fun y : Y ↦ πY y = P),
          (∑ x ∈ (Finset.univ.filter fun x : X ↦ πX x = P) with (⟦x⟧ : Y) = y, 1) =
            P.1.ramificationIdx (𝓞 K) := by
        intro y hy
        have hyP : πY y = P := (Finset.mem_filter.mp hy).2
        rw [Finset.filter_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hfilt : (Finset.univ.filter fun x : X ↦ πX x = P ∧ (⟦x⟧ : Y) = y) =
            Finset.univ.filter (fun x : X ↦ (⟦x⟧ : Y) = y) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by change πY ⟦x⟧ = P; rw [h, hyP], h⟩⟩
        have hcard_y : (Finset.univ.filter fun x : X ↦ (⟦x⟧ : Y) = y).card = Nat.card y.orbit := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
          simp [MulAction.orbitRel.Quotient.mem_orbit]
        rw [hfilt, hcard_y]
        induction y using Quotient.inductionOn with | h x => ?_
        rw [MulAction.orbitRel.Quotient.orbit_mk, hI_card x]
        change (πY ⟦x⟧).1.ramificationIdx (𝓞 K) = P.1.ramificationIdx (𝓞 K)
        rw [hyP]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have he_pos : 0 < P.1.ramificationIdx (𝓞 K) := by
      have : P.1.IsPrime := P.2.1
      have : P.1.LiesOver 𝔭.asIdeal := P.2.2
      exact Ideal.ramificationIdx_pos_of_isDedekindDomain' P.1 𝔭.ne_bot
    nlinarith
  have hfull := Equiv.Perm.fullCycleType_eq_map_card_filter
    (MulAction.toPerm σbar : Equiv.Perm Y) πY hsame
  rw [splittingType_def]
  refine hfull.trans (Multiset.map_congr ?_ fun P _ ↦ ?_)
  · refine ((Finset.nodup _).ext (Finset.nodup _)).mpr fun P ↦ ?_
    simp only [Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hπY_surj P
  · rw [← hfib_card P]
    congr 1
    exact Finset.filter_congr_decidable _ _ _

/-- Almost-conjugate fixing subgroups imply arithmetic equivalence over $K$ at **every** prime
ideal $\mathfrak{p}$ of $\mathcal{O}_K$, including ramified primes. -/
theorem areArithmeticallyEquivalent_of_almostConjugate {E₁ E₂ : IntermediateField K M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    AreArithmeticallyEquivalent K E₁ E₂ := by
  rw [areArithmeticallyEquivalent_iff]
  intro 𝔭
  classical
  obtain ⟨Q, hQmax, hQlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) 𝔭.asIdeal
  have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ 𝔭.ne_bot <| by
    rw [hQlo.over, Ideal.under_def, hbot,
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ_ne_bot
  let G := M ≃ₐ[K] M
  let D := MulAction.stabilizer G Q
  let I := Q.inertia D
  have hInorm : (Q.inertia (MulAction.stabilizer (M ≃ₐ[K] M) Q)).Normal := by
    rw [← Ideal.Quotient.ker_stabilizerHom (P := Q) (p := Q.under (𝓞 K)) (G := M ≃ₐ[K] M)]
    exact MonoidHom.normal_ker _
  let σbar : D ⧸ I := QuotientGroup.mk ⟨σ, hσ.mem_stabilizer⟩
  have hE (E : IntermediateField K M) :
      splittingType K E 𝔭 = splittingType K ↥(IntermediateField.fixedField E.fixingSubgroup) 𝔭 :=
    congrArg (fun F : IntermediateField K M ↦ splittingType K ↥F 𝔭)
      (IsGalois.fixedField_fixingSubgroup E).symm
  rw [hE E₁, hE E₂,
    ← fullCycleType_residualFrob_eq_splittingType_fixedField 𝔭 Q E₁.fixingSubgroup hσ,
    ← fullCycleType_residualFrob_eq_splittingType_fixedField 𝔭 Q E₂.fixingSubgroup hσ]
  rw [Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq]
  intro m _
  have hfixD : ∀ d : D, Nat.card (MulAction.fixedBy (G ⧸ E₁.fixingSubgroup) d) =
      Nat.card (MulAction.fixedBy (G ⧸ E₂.fixingSubgroup) d) :=
    fun d ↦ Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.mp h d.1
  have hfixQ := TauCeti.natCard_fixedBy_orbitRelQuotient_eq hfixD I (σbar ^ m)
  have hpow (H : Subgroup G) :
      MulAction.fixedBy (MulAction.orbitRel.Quotient I (G ⧸ H))
          ((MulAction.toPerm σbar : Equiv.Perm (MulAction.orbitRel.Quotient I (G ⧸ H))) ^ m) =
        MulAction.fixedBy (MulAction.orbitRel.Quotient I (G ⧸ H)) (σbar ^ m) := by
    ext y
    change ((MulAction.toPerm σbar) ^ m) y = y ↔ (σbar ^ m) • y = y
    rw [← MulAction.toPermHom_apply, ← map_pow, MulAction.toPermHom_apply, MulAction.toPerm_apply]
  rw [hpow E₁.fixingSubgroup, hpow E₂.fixingSubgroup]
  exact hfixQ

/-- If the disagreement set of prime splitting types between $E_1$ and $E_2$ has Dirichlet density
zero, then their fixing subgroups are almost conjugate in $\mathrm{Gal}(M / K)$. -/
theorem almostConjugate_of_hasDirichletDensity_disagreement_zero {E₁ E₂ : IntermediateField K M}
    (h : NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} 0) :
    E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup := by
  classical
  rw [Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq]
  intro g
  let G := M ≃ₐ[K] M
  let C : ConjClasses G := ConjClasses.mk g
  have hC := hasDirichletDensity_frobeniusPrimeSet K M C
  have hC_ne : (Nat.card C.carrier : ℝ) / (Nat.card G : ℝ) ≠ 0 :=
    C.card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hnot_sub : ¬ (frobeniusPrimeSet K M C ⊆
      {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭}) :=
    fun hsub ↦ hC_ne (hC.unique (h.zero_of_subset hsub))
  obtain ⟨𝔭, h𝔭C, h𝔭eq⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_ofPred_eq, not_ne_iff] at h𝔭eq
  have h1 := map_inertiaDeg_eq_fullCycleType_of_mem_frobeniusPrimeSet K M E₁ h𝔭C
  have h2 := map_inertiaDeg_eq_fullCycleType_of_mem_frobeniusPrimeSet K M E₂ h𝔭C
  rw [← splittingType_def K E₁ 𝔭] at h1
  rw [← splittingType_def K E₂ 𝔭] at h2
  have hfull : (MulAction.toPerm g : Equiv.Perm (G ⧸ E₁.fixingSubgroup)).fullCycleType =
      (MulAction.toPerm g : Equiv.Perm (G ⧸ E₂.fixingSubgroup)).fullCycleType :=
    h1.symm.trans (h𝔭eq.trans h2)
  have hpow1 := (Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq _ _).mp hfull 1
    zero_lt_one
  simpa only [pow_one, MulAction.fixedBy, MulAction.toPerm_apply, Equiv.Perm.smul_def] using hpow1

/-- **The Gassmann--Perlis Theorem (5-way equivalence).** For intermediate fields $E_1, E_2$ of a
finite Galois extension $M / K$ of number fields, almost-conjugacy of their fixing subgroups,
arithmetic equivalence at all primes (including ramified primes), finiteness of the splitting-type
disagreement set, vanishing natural density of the disagreement set, and vanishing Dirichlet
density of the disagreement set are mutually equivalent. -/
theorem almostConjugate_tfae (E₁ E₂ : IntermediateField K M) :
    List.TFAE [
      E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup,
      AreArithmeticallyEquivalent K E₁ E₂,
      {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭}.Finite,
      NumberField.Set.HasNaturalDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} 0,
      NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} 0] := by
  tfae_have 1 → 2 := areArithmeticallyEquivalent_of_almostConjugate
  tfae_have 2 → 3 := fun h ↦ by
    have hempty : {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} =
        ∅ := by
      ext 𝔭
      simp [(areArithmeticallyEquivalent_iff K E₁ E₂).mp h 𝔭]
    rw [hempty]
    exact Set.finite_empty
  tfae_have 3 → 4 := NumberField.Set.hasNaturalDensity_of_finite
  tfae_have 4 → 5 := NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
  tfae_have 5 → 1 := almostConjugate_of_hasDirichletDensity_disagreement_zero
  tfae_finish

/-- Arithmetic equivalence over $K$ of intermediate fields $E_1, E_2$ of a finite Galois extension
$M / K$ is equivalent to almost-conjugacy of their fixing subgroups in $\mathrm{Gal}(M / K)$. -/
theorem areArithmeticallyEquivalent_iff_almostConjugate {E₁ E₂ : IntermediateField K M} :
    AreArithmeticallyEquivalent K E₁ E₂ ↔
      E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup :=
  (almostConjugate_tfae E₁ E₂).out 2 1

/-- Arithmetic equivalence over $K$ of intermediate fields $E_1, E_2$ of $M / K$ is equivalent to
finiteness of their splitting-type disagreement set. -/
theorem areArithmeticallyEquivalent_iff_finite_disagreement {E₁ E₂ : IntermediateField K M} :
    AreArithmeticallyEquivalent K E₁ E₂ ↔
      {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭}.Finite :=
  (almostConjugate_tfae E₁ E₂).out 2 3

/-- Arithmetic equivalence over $K$ of intermediate fields $E_1, E_2$ of $M / K$ is equivalent to
the splitting-type disagreement set having natural density zero. -/
theorem areArithmeticallyEquivalent_iff_hasNaturalDensity_zero
    {E₁ E₂ : IntermediateField K M} :
    AreArithmeticallyEquivalent K E₁ E₂ ↔
      NumberField.Set.HasNaturalDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} 0 :=
  (almostConjugate_tfae E₁ E₂).out 2 4

/-- Arithmetic equivalence over $K$ of intermediate fields $E_1, E_2$ of $M / K$ is equivalent to
the splitting-type disagreement set having Dirichlet density zero. -/
theorem areArithmeticallyEquivalent_iff_hasDirichletDensity_zero
    {E₁ E₂ : IntermediateField K M} :
    AreArithmeticallyEquivalent K E₁ E₂ ↔
      NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} 0 :=
  (almostConjugate_tfae E₁ E₂).out 2 5

/-- The fixing subgroup of the normal closure of an intermediate field $E$ in a finite Galois
extension $M / K$ is the normal core of the fixing subgroup of $E$. -/
private theorem fixingSubgroup_normalClosure_eq_normalCore (E : IntermediateField K M) :
    (IntermediateField.normalClosure K E M).fixingSubgroup = E.fixingSubgroup.normalCore := by
  let e := IsGalois.intermediateFieldEquivSubgroup (F := K) (E := M)
  have hmap (σ : M ≃ₐ[K] M) : (E.map σ.toAlgHom).fixingSubgroup =
      E.fixingSubgroup.map (MulAut.conj σ) := by
    ext τ
    rw [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_map]
    simp only [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, AlgEquiv.coe_toAlgHom]
    refine ⟨fun h ↦ ⟨σ⁻¹ * τ * σ, fun x hx ↦ ?_, ?_⟩,
      fun ⟨ρ, hρ, hτ⟩ x hx ↦ ?_⟩
    · simp only [AlgEquiv.mul_apply]
      calc (σ⁻¹ : M ≃ₐ[K] M) (τ (σ x)) = (σ⁻¹ : M ≃ₐ[K] M) (σ x) := congrArg _ (h x hx)
        _ = x := by rw [← AlgEquiv.mul_apply σ⁻¹ σ x, inv_mul_cancel, AlgEquiv.one_apply]
    · change σ * (σ⁻¹ * τ * σ) * σ⁻¹ = τ
      group
    · have hτ' : σ * ρ * σ⁻¹ = τ := hτ
      rw [← hτ']
      simp only [AlgEquiv.mul_apply]
      calc σ (ρ ((σ⁻¹ : M ≃ₐ[K] M) (σ x))) = σ (ρ x) := by
            rw [← AlgEquiv.mul_apply σ⁻¹ σ x, inv_mul_cancel, AlgEquiv.one_apply]
        _ = σ x := congrArg σ (hρ x hx)
  have hiSup : e (IntermediateField.normalClosure K E M) = OrderDual.toDual (⨅ σ : M ≃ₐ[K] M,
      (E.map σ.toAlgHom).fixingSubgroup) := by
    rw [IntermediateField.normalClosure_def'', map_iSup]
    rfl
  have hval : (IntermediateField.normalClosure K E M).fixingSubgroup =
      ⨅ σ : M ≃ₐ[K] M, (E.map σ.toAlgHom).fixingSubgroup :=
    congrArg OrderDual.ofDual hiSup
  rw [hval, Subgroup.normalCore_eq_iInf_map_conj]
  exact iInf_congr hmap

/-- Arithmetically equivalent intermediate fields of a finite Galois extension $M / K$ have the
same normal closure $\widetilde{E}_1 = \widetilde{E}_2$ in $M$. -/
theorem AreArithmeticallyEquivalent.normalClosure_eq {E₁ E₂ : IntermediateField K M}
    (h : AreArithmeticallyEquivalent K E₁ E₂) :
    IntermediateField.normalClosure K E₁ M = IntermediateField.normalClosure K E₂ M := by
  have hAC := areArithmeticallyEquivalent_iff_almostConjugate.mp h
  apply (IsGalois.intermediateFieldEquivSubgroup (F := K) (E := M)).injective
  ext σ
  change σ ∈ (IntermediateField.normalClosure K E₁ M).fixingSubgroup ↔
    σ ∈ (IntermediateField.normalClosure K E₂ M).fixingSubgroup
  rw [fixingSubgroup_normalClosure_eq_normalCore, fixingSubgroup_normalClosure_eq_normalCore,
    hAC.normalCore_eq]

/-- If $E_1 / K$ is normal inside a finite Galois extension $M / K$, then $E_1$ and $E_2$ are
arithmetically equivalent over $K$ if and only if $E_1 = E_2$. -/
theorem areArithmeticallyEquivalent_iff_eq_of_normal {E₁ E₂ : IntermediateField K M}
    [Normal K E₁] :
    AreArithmeticallyEquivalent K E₁ E₂ ↔ E₁ = E₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ AreArithmeticallyEquivalent.refl K E₁⟩
  have hle : E₂ ≤ E₁ := by
    calc E₂ ≤ IntermediateField.normalClosure K E₂ M := IntermediateField.le_normalClosure E₂
      _ = IntermediateField.normalClosure K E₁ M := h.normalClosure_eq.symm
      _ = E₁ := IntermediateField.normalClosure_of_normal E₁
  exact (IntermediateField.eq_of_le_of_finrank_le hle h.finrank_eq.le).symm

end GassmannPerlis

/-! ### Klein-four separation of global cycle-type distributions from almost-conjugacy -/

section KleinFourSeparation

/-- **Insufficiency of global cycle-type distributions alone.** In the Klein four-group
$G = C_2 \times C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, there exist distinct subgroups $H_1 \neq H_2$
that are **not** almost conjugate in $G$, yet induce identical full-cycle-type counts across $G$
for every multiset $\mu$. -/
theorem exists_kleinFour_not_almostConjugate_same_fullCycleType_dist :
    let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    ∃ (H₁ H₂ : Subgroup G) (_ : DecidablePred (· ∈ H₁)) (_ : DecidablePred (· ∈ H₂)),
      H₁ ≠ H₂ ∧
      ¬ H₁.AlmostConjugate H₂ ∧
      ∀ μ : Multiset ℕ,
        Nat.card {g : G // (MulAction.toPerm g : Equiv.Perm (G ⧸ H₁)).fullCycleType = μ} =
          Nat.card {g : G // (MulAction.toPerm g : Equiv.Perm (G ⧸ H₂)).fullCycleType = μ} := by
  classical
  let A := Multiplicative (ZMod 2)
  let G := A × A
  let H₁ : Subgroup G := MonoidHom.ker (MonoidHom.snd A A)
  let H₂ : Subgroup G := MonoidHom.ker (MonoidHom.fst A A)
  have hne : H₁ ≠ H₂ := by
    intro heq
    let a : A := Multiplicative.ofAdd (1 : ZMod 2)
    have ha : a ≠ 1 := by decide
    have hmem₁ : (a, (1 : A)) ∈ H₁ := rfl
    have hmem₂ : (a, (1 : A)) ∈ H₂ := heq ▸ hmem₁
    exact ha hmem₂
  have hnotAC : ¬ H₁.AlmostConjugate H₂ := by
    rw [Subgroup.almostConjugate_iff_eq_of_normal]
    exact hne
  let swapG : G ≃* G := MulEquiv.prodComm
  have hmap : H₁.map (swapG : G →* G) = H₂ := by
    ext ⟨x, y⟩
    rw [Subgroup.mem_map]
    change (∃ p : G, p.2 = 1 ∧ swapG p = (x, y)) ↔ x = 1
    exact ⟨fun ⟨⟨a, b⟩, hb, hxy⟩ ↦ (Prod.mk.inj hxy).1 ▸ hb,
      fun hx ↦ ⟨(y, x), hx, rfl⟩⟩
  let eCoset : G ⧸ H₁ ≃ G ⧸ H₂ :=
    (QuotientGroup.congr H₁ H₂ swapG hmap).toEquiv
  have hperm (g : G) :
      MulAction.toPerm (swapG g) = eCoset.permCongr (MulAction.toPerm g) := by
    ext q
    obtain ⟨x, rfl⟩ := eCoset.surjective q
    induction x using QuotientGroup.induction_on with | H z => ?_
    simp [eCoset, Equiv.permCongr_apply, MulAction.Quotient.smul_mk, smul_eq_mul]
  refine ⟨H₁, H₂, inferInstance, inferInstance, hne, hnotAC, fun μ ↦ ?_⟩
  refine Nat.card_congr (swapG.toEquiv.subtypeEquiv fun g ↦ ?_)
  change (MulAction.toPerm g).fullCycleType = μ ↔ (MulAction.toPerm (swapG g)).fullCycleType = μ
  rw [hperm g, Equiv.Perm.fullCycleType_permCongr]

end KleinFourSeparation

end NumberField.Chebotarev
