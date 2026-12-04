module

import Mathlib.RingTheory.Norm.Basic
import TauCeti.RingTheory.Norm.Cokernel
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.CyclotomicTwistValuation

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.CyclotomicGrowth
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.Iwasawa.VerticalBlock
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.Support

/-!
# Wild Cyclotomic Twist Avoidance and Asymptotic Growth of Torsion Iwasawa Modules

Over a complete mixed-characteristic $(0, p)$ discrete valuation ring $(\mathcal{O}, \mathfrak{m})$
with finite residue field $k = \mathcal{O} / \mathfrak{m}$ ($q = p^f$) and absolute ramification
index $e = v_{\mathcal{O}}(p)$, twisting an $\mathcal{O}\llbracket X \rrbracket$-module $M$ by
powers of a non-torsion principal unit $u \in U^{(1)}(\mathcal{O})$ preserves all structural Iwasawa
invariants while avoiding cyclotomic zeros of horizontal Weierstrass factors outside an explicit
finite set of exceptional twists (Soulé 1999, §1.4 and §2.1–2.3, and Neukirch–Schmidt–Wingberg
2008, Ch. V §5.3 and Ch. XI Theorem 11.1.8 and Corollary 11.3.5).
-/

@[expose] public section

open IsLocalRing Polynomial PowerSeries
open scoped Pointwise Polynomial PowerSeries

namespace EtaleCohomology.TowerDescent

/-! ### 1. Twist-Invariance of Pseudo-Isomorphisms and Structural Invariants $(\mu, \lambda)$ -/

section ModuleInvariants

section CompleteLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  (v : principalUnits O) (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M]

private theorem isPseudoNull_cyclotomicTwist_of_isPseudoNull
    (hM : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ M) :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (CyclotomicTwist v M) := by
  have hfin : Module.Finite O⟦X⟧ M := hM.finite
  rw [TauCeti.Iwasawa.isPseudoNull_iff_annihilator] at hM ⊢
  intro 𝔭 h𝔭
  rw [annihilator_cyclotomicTwist] at h𝔭
  let σe : O⟦X⟧ ≃+* O⟦X⟧ := (twistAlgEquiv v).toRingEquiv
  have hle : Module.annihilator O⟦X⟧ M ≤ 𝔭.asIdeal.comap σe.symm := fun f hf ↦ by
    rw [Ideal.mem_comap]
    apply h𝔭
    rw [Ideal.mem_comap]
    change twistAlgEquiv v (twistAlgEquiv v⁻¹ f) ∈ Module.annihilator O⟦X⟧ M
    rwa [twistAlgEquiv_apply_inv_self]
  have hht := hM ⟨𝔭.asIdeal.comap σe.symm, Ideal.IsPrime.comap _⟩ hle
  dsimp only at hht
  rwa [σe.symm.height_comap] at hht

/-- `CyclotomicTwist v M` is pseudo-null over $\mathcal{O}\llbracket X \rrbracket$ iff $M$ is. -/
theorem isPseudoNull_cyclotomicTwist_iff :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (CyclotomicTwist v M) ↔
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ M := by
  refine ⟨fun h ↦ ?_, isPseudoNull_cyclotomicTwist_of_isPseudoNull v M⟩
  have h2 := isPseudoNull_cyclotomicTwist_of_isPseudoNull v⁻¹ (CyclotomicTwist v M) h
  let heq : CyclotomicTwist v⁻¹ (CyclotomicTwist v M) ≃ₗ[O⟦X⟧] M :=
    cyclotomicTwistMulEquiv M v v⁻¹ ≪≫ₗ
      cyclotomicTwistCongr M (mul_inv_cancel v) ≪≫ₗ cyclotomicTwistOneEquiv M
  exact h2.of_surjective heq.toLinearMap heq.surjective

/-- Functorial preservation of pseudo-isomorphisms under `cyclotomicTwistMap v`. -/
theorem isPseudoIsomorphism_cyclotomicTwist {M₁ M₂ : Type*} [AddCommGroup M₁] [Module O⟦X⟧ M₁]
    [AddCommGroup M₂] [Module O⟦X⟧ M₂] {f : M₁ →ₗ[O⟦X⟧] M₂}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    TauCeti.Iwasawa.IsPseudoIsomorphism (cyclotomicTwistMap v M₁ f) := by
  refine ⟨?_, ?_⟩
  · let hker : LinearMap.ker (cyclotomicTwistMap v M₁ f) ≃ₗ[O⟦X⟧]
        CyclotomicTwist v (LinearMap.ker f) :=
      { toFun := fun x ↦ ⟨⟨x.1.ofTwist, congrArg CyclotomicTwist.ofTwist x.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.ofTwist.1⟩, CyclotomicTwist.ext y.ofTwist.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact ((isPseudoNull_cyclotomicTwist_iff v (LinearMap.ker f)).mpr hf.isPseudoNull_ker
      ).of_surjective hker.symm.toLinearMap hker.symm.surjective
  · let toCoker : CyclotomicTwist v (M₂ ⧸ LinearMap.range f) →ₗ[O⟦X⟧]
        (CyclotomicTwist v M₂ ⧸ LinearMap.range (cyclotomicTwistMap v M₁ f)) :=
      { toFun := fun y ↦ QuotientAddGroup.lift (LinearMap.range f).toAddSubgroup
          ((Submodule.mkQ (LinearMap.range (cyclotomicTwistMap v M₁ f))).toAddMonoidHom.comp
            { toFun := fun n ↦ (⟨n⟩ : CyclotomicTwist v M₂)
              map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
          (fun n hn ↦ by
            obtain ⟨m, rfl⟩ := hn
            change Submodule.Quotient.mk (p := LinearMap.range (cyclotomicTwistMap v M₁ f))
              ⟨f m⟩ = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨⟨m⟩, rfl⟩) y.ofTwist
        map_add' := fun x y ↦ by
          obtain ⟨nx, hx⟩ := Submodule.Quotient.mk_surjective _ x.ofTwist
          obtain ⟨ny, hy⟩ := Submodule.Quotient.mk_surjective _ y.ofTwist
          rw [show (x + y).ofTwist = x.ofTwist + y.ofTwist from rfl, ← hx, ← hy]
          rfl
        map_smul' := fun g x ↦ by
          obtain ⟨nx, hx⟩ := Submodule.Quotient.mk_surjective _ x.ofTwist
          rw [RingHom.id_apply, ofTwist_smul, ← hx, ← Submodule.Quotient.mk_smul]
          rfl }
    have hsurj : Function.Surjective toCoker := fun q ↦ by
      obtain ⟨⟨n⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨⟨Submodule.Quotient.mk n⟩, rfl⟩
    exact ((isPseudoNull_cyclotomicTwist_iff v _).mpr hf.isPseudoNull_coker).of_surjective
      toCoker hsurj

end CompleteLocalRing

section CompleteDVR

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] (v : principalUnits O) (M : Type*)
  [AddCommGroup M] [Module O⟦X⟧ M]

private noncomputable def torsionCyclotomicTwistSemilinearEquiv :
    @LinearEquiv O⟦X⟧ O⟦X⟧ _ _ (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧)
      (twistAlgEquiv v⁻¹ : O⟦X⟧ →+* O⟦X⟧) (ringHomInvPair_twistAlgEquiv v)
      (ringHomInvPair_twistAlgEquiv_symm v)
      (Submodule.torsion O⟦X⟧ (CyclotomicTwist v M)) (Submodule.torsion O⟦X⟧ M)
      inferInstance inferInstance inferInstance inferInstance :=
  @LinearEquiv.mk O⟦X⟧ O⟦X⟧ _ _ (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧)
    (twistAlgEquiv v⁻¹ : O⟦X⟧ →+* O⟦X⟧) (ringHomInvPair_twistAlgEquiv v)
    (ringHomInvPair_twistAlgEquiv_symm v)
    (Submodule.torsion O⟦X⟧ (CyclotomicTwist v M)) (Submodule.torsion O⟦X⟧ M)
    inferInstance inferInstance inferInstance inferInstance
    { toFun := fun x ↦ ⟨x.1.ofTwist, by
        obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x.1).mp x.2
        refine (Submodule.mem_torsion_iff _).mpr
          ⟨⟨twistAlgEquiv v a, twistAlgEquiv_mem_nonZeroDivisors v ha⟩, ?_⟩
        simpa [Submonoid.smul_def] using congrArg CyclotomicTwist.ofTwist hax⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun f x ↦ Subtype.ext (ofTwist_smul v f x.1) }
    (fun y ↦ ⟨⟨y.1⟩, by
      obtain ⟨⟨a, ha⟩, hay⟩ := (Submodule.mem_torsion_iff y.1).mp y.2
      refine (Submodule.mem_torsion_iff _).mpr
        ⟨⟨twistAlgEquiv v⁻¹ a, twistAlgEquiv_mem_nonZeroDivisors v⁻¹ ha⟩, CyclotomicTwist.ext ?_⟩
      change twistAlgEquiv v (twistAlgEquiv v⁻¹ a) • y.1 = 0
      rw [twistAlgEquiv_apply_inv_self]
      simpa [Submonoid.smul_def] using hay⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem charDivisor_torsion_cyclotomicTwist_comap (𝔮 : PrimeSpectrum O⟦X⟧) :
    TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ (CyclotomicTwist v M))
        (PrimeSpectrum.comap (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧) 𝔮) =
      TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ M) 𝔮 :=
  @LinearEquiv.charDivisor_apply_comap O⟦X⟧ O⟦X⟧ _ _ _ _ _ _ _ _
    (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧) (twistAlgEquiv v⁻¹ : O⟦X⟧ →+* O⟦X⟧)
    (ringHomInvPair_twistAlgEquiv v) (ringHomInvPair_twistAlgEquiv_symm v)
    (torsionCyclotomicTwistSemilinearEquiv v M) 𝔮

private theorem comap_twistAlgEquiv_span_C (a : O) :
    (Ideal.span {(PowerSeries.C a : O⟦X⟧)}).comap (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧) =
      Ideal.span {PowerSeries.C a} := by
  ext f
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  change PowerSeries.C a ∣ twistAlgEquiv v f ↔ PowerSeries.C a ∣ f
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨twistAlgEquiv v⁻¹ q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨twistAlgEquiv v q, ?_⟩⟩
  · have h := congrArg (twistAlgEquiv v⁻¹) hq
    rwa [twistAlgEquiv_inv_apply_self, map_mul, twistAlgEquiv_C] at h
  · have h := congrArg (twistAlgEquiv v) hq
    rwa [map_mul, twistAlgEquiv_C] at h

/-- **Twist-invariance of the Iwasawa $\mu$-invariant:**
$\mu_{\mathcal{O}}(M^{(v)}) = \mu_{\mathcal{O}}(M)$. -/
theorem muInvariant_cyclotomicTwist :
    TauCeti.Iwasawa.muInvariant O (CyclotomicTwist v M) = TauCeti.Iwasawa.muInvariant O M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hvert : PrimeSpectrum.comap (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧)
      (TauCeti.Iwasawa.verticalPrime O) = TauCeti.Iwasawa.verticalPrime O := by
    refine PrimeSpectrum.ext ?_
    rw [PrimeSpectrum.comap_asIdeal, TauCeti.Iwasawa.verticalPrime_asIdeal_eq_span hϖ,
      comap_twistAlgEquiv_span_C]
  rw [TauCeti.Iwasawa.muInvariant_def, TauCeti.Iwasawa.muInvariant_def]
  nth_rw 1 [← hvert]
  exact charDivisor_torsion_cyclotomicTwist_comap v M _

/-- **Characteristic polynomial transformation:**
$\mathrm{charPoly}_{\mathcal{O}}(M^{(v)}) = (\mathrm{charPoly}_{\mathcal{O}}(M))^{[v^{-1}]}$. -/
theorem charPoly_cyclotomicTwist :
    TauCeti.Iwasawa.charPoly O (CyclotomicTwist v M) =
      twistDistinguishedPoly v⁻¹.1 (TauCeti.Iwasawa.charPoly O M) := by
  classical
  let σ : O⟦X⟧ →+* O⟦X⟧ := (twistAlgEquiv v : O⟦X⟧ →+* O⟦X⟧)
  let σinv : O⟦X⟧ →+* O⟦X⟧ := (twistAlgEquiv v⁻¹ : O⟦X⟧ →+* O⟦X⟧)
  let E : PrimeSpectrum O⟦X⟧ ≃ PrimeSpectrum O⟦X⟧ :=
    { toFun := PrimeSpectrum.comap σ, invFun := PrimeSpectrum.comap σinv
      left_inv := fun 𝔭 ↦ PrimeSpectrum.ext (by
        ext f
        change twistAlgEquiv v (twistAlgEquiv v⁻¹ f) ∈ 𝔭.asIdeal ↔ f ∈ 𝔭.asIdeal
        rw [twistAlgEquiv_apply_inv_self])
      right_inv := fun 𝔭 ↦ PrimeSpectrum.ext (by
        ext f
        change twistAlgEquiv v⁻¹ (twistAlgEquiv v f) ∈ 𝔭.asIdeal ↔ f ∈ 𝔭.asIdeal
        rw [twistAlgEquiv_inv_apply_self]) }
  set d := TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ M)
  have hd : TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ (CyclotomicTwist v M)) =
      d.equivMapDomain E := by
    ext 𝔭
    rw [Finsupp.equivMapDomain_apply]
    nth_rw 1 [← E.apply_symm_apply 𝔭]
    exact charDivisor_torsion_cyclotomicTwist_comap v M (E.symm 𝔭)
  rw [TauCeti.Iwasawa.charPoly_def, TauCeti.Iwasawa.charPoly_def, hd, Finsupp.prod_equivMapDomain,
    Finsupp.prod, Finsupp.prod, twistDistinguishedPoly_prod v⁻¹.1 _ _ fun 𝔮 _ ↦
      (𝔮.isDistinguishedAt_distinguishedGenerator.pow (d 𝔮)).monic]
  refine Finset.prod_congr rfl fun 𝔮 h𝔮 ↦ ?_
  rw [twistDistinguishedPoly_pow v⁻¹.1 𝔮.isDistinguishedAt_distinguishedGenerator.monic]
  congr 1
  have hht : 𝔮.asIdeal.height = 1 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp h𝔮 (TauCeti.Iwasawa.charDivisor_apply_of_height_ne_one hne)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases hv : 𝔮.asIdeal = Ideal.span {PowerSeries.C ϖ}
  · have hE : (E 𝔮).asIdeal = Ideal.span {PowerSeries.C ϖ} := by
      change 𝔮.asIdeal.comap σ = Ideal.span {PowerSeries.C ϖ}
      rw [hv, comap_twistAlgEquiv_span_C]
    rw [PrimeSpectrum.distinguishedGenerator_eq_one_of_asIdeal_eq_span_C hv,
      PrimeSpectrum.distinguishedGenerator_eq_one_of_asIdeal_eq_span_C hE,
      twistDistinguishedPoly_one]
  · have hspan := PrimeSpectrum.span_distinguishedGenerator hϖ hht hv
    set F := 𝔮.distinguishedGenerator
    have hF : F.IsDistinguishedAt (maximalIdeal O) := 𝔮.isDistinguishedAt_distinguishedGenerator
    have hEspan : (E 𝔮).asIdeal =
        Ideal.span {((twistDistinguishedPoly v⁻¹.1 F : O[X]) : O⟦X⟧)} := by
      rw [span_twistDistinguishedPoly]
      ext f
      change twistAlgEquiv v f ∈ 𝔮.asIdeal ↔ f ∈ Ideal.span {twistAlgEquiv v⁻¹ (F : O⟦X⟧)}
      rw [← hspan, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨twistAlgEquiv v⁻¹ q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨twistAlgEquiv v q, ?_⟩⟩
      · have h := congrArg (twistAlgEquiv v⁻¹) hq
        rwa [twistAlgEquiv_inv_apply_self, map_mul] at h
      · have h := congrArg (twistAlgEquiv v) hq
        rwa [map_mul, twistAlgEquiv_apply_inv_self] at h
    exact PrimeSpectrum.distinguishedGenerator_eq (isDistinguishedAt_twistDistinguishedPoly v⁻¹ hF)
      hEspan

/-- **Twist-invariance of the Iwasawa $\lambda$-invariant:**
$\lambda_{\mathcal{O}}(M^{(v)}) = \lambda_{\mathcal{O}}(M)$. -/
theorem lambdaInvariant_cyclotomicTwist :
    TauCeti.Iwasawa.lambdaInvariant O (CyclotomicTwist v M) =
      TauCeti.Iwasawa.lambdaInvariant O M := by
  rw [TauCeti.Iwasawa.lambdaInvariant_def, TauCeti.Iwasawa.lambdaInvariant_def,
    charPoly_cyclotomicTwist,
    natDegree_twistDistinguishedPoly v⁻¹.1 TauCeti.Iwasawa.monic_charPoly]

/-- Integer-twist invariance $\mu_{\mathcal{O}}(M^{(u, i)}) = \mu_{\mathcal{O}}(M)$. -/
theorem muInvariant_tateTwistModule (u : principalUnits O) (i : ℤ) :
    TauCeti.Iwasawa.muInvariant O (TateTwistModule u i M) = TauCeti.Iwasawa.muInvariant O M :=
  muInvariant_cyclotomicTwist (u ^ i) M

/-- Integer-twist invariance $\lambda_{\mathcal{O}}(M^{(u, i)}) = \lambda_{\mathcal{O}}(M)$. -/
theorem lambdaInvariant_tateTwistModule (u : principalUnits O) (i : ℤ) :
    TauCeti.Iwasawa.lambdaInvariant O (TateTwistModule u i M) =
      TauCeti.Iwasawa.lambdaInvariant O M :=
  lambdaInvariant_cyclotomicTwist (u ^ i) M

end CompleteDVR

end ModuleInvariants

/-! ### 2. Soulé's Twist Avoidance Principle -/

section SouleTwistAvoidance

private lemma finite_quotSMulTop_of_dvd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : R} (hdvd : a ∣ b) (hfin : Finite (QuotSMulTop b M)) :
    Finite (QuotSMulTop a M) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hle : (a * q) • (⊤ : Submodule R M) ≤ a • (⊤ : Submodule R M) := by
    intro m hm
    rw [Submodule.mem_smul_pointwise_iff_exists] at hm
    obtain ⟨y, _, rfl⟩ := hm
    rw [mul_smul]
    exact Submodule.smul_mem_pointwise_smul (q • y) a ⊤ Submodule.mem_top
  exact Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

private lemma exists_preimage_finset_of_injective {α β : Type*} {ψ : α → β}
    (hψ : Function.Injective ψ) (S : Finset β) :
    ∃ E : Finset α, E.card ≤ S.card ∧ ∀ a : α, ψ a ∈ S → a ∈ E := by
  classical
  let E : Finset α := S.biUnion fun y ↦
    if h : ∃ a : α, ψ a = y then {Classical.choose h} else ∅
  refine ⟨E, ?_, fun a ha ↦ ?_⟩
  · have hsum : (∑ _ ∈ S, (1 : ℕ)) = S.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun y _ ↦ ?_).trans_eq hsum)
    split_ifs
    · exact (Finset.card_singleton _).le
    · exact Nat.zero_le 1
  · refine Finset.mem_biUnion.mpr ⟨ψ a, ha, ?_⟩
    split_ifs with hex
    · exact Finset.mem_singleton.mpr (hψ (Classical.choose_spec hex)).symm
    · exact absurd ⟨a, rfl⟩ hex

private lemma exists_common_root_of_not_isCoprime {L : Type*} [Field L] [IsAlgClosed L]
    {P Q : L[X]} (hncop : ¬ IsCoprime P Q) :
    ∃ α : L, P.eval α = 0 ∧ Q.eval α = 0 := by
  classical
  set D := EuclideanDomain.gcd P Q
  have hdvdP : D ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hdvdQ : D ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hnotunit : ¬ IsUnit D := by
    intro ⟨u, hu⟩
    apply hncop
    refine ⟨(u⁻¹ : L[X]ˣ) * EuclideanDomain.gcdA P Q,
      (u⁻¹ : L[X]ˣ) * EuclideanDomain.gcdB P Q, ?_⟩
    have hbez : D = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    calc (u⁻¹ : L[X]ˣ) * EuclideanDomain.gcdA P Q * P +
          (u⁻¹ : L[X]ˣ) * EuclideanDomain.gcdB P Q * Q
        = (u⁻¹ : L[X]ˣ) * (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) := by ring
      _ = (u⁻¹ : L[X]ˣ) * u := by rw [← hbez, ← hu]
      _ = 1 := Units.inv_mul u
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root D
    (Polynomial.isUnit_iff_degree_eq_zero.not.mp hnotunit)
  exact ⟨α, Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvdP hα,
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvdQ hα⟩

section MixedCharDVR

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [CharP (ResidueField O) p]

/-- **Single-level finiteness threshold for horizontal Weierstrass quotients.** -/
theorem forall_finite_quotSMulTop_omegaSeries_iff_single_level {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) {n₀ : ℕ}
    (hn₀ : G.natDegree * Iwasawa.ramificationIndex p O < n₀) :
    (∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n)
      (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)}))) ↔
    Finite (QuotSMulTop (Iwasawa.omegaSeries p O n₀) (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)})) := by
  refine ⟨fun h ↦ h n₀, fun hfin₀ n ↦ ?_⟩
  rcases le_or_gt n₀ n with hge | hlt
  · exact Iwasawa.finite_quotSMulTop_omegaSeries_quotient_span hG hn₀ hfin₀ hge
  · exact finite_quotSMulTop_of_dvd (Iwasawa.omegaSeries_dvd_omegaSeries p O hlt.le) hfin₀

/-- **Soulé's twist avoidance for distinguished Weierstrass quotients.** Outside a finite set
$E \subset \mathbb{Z}$ with $\lvert E \rvert \le d \, p^{d e + 1}$, every twisted coinvariant
quotient $(\mathcal{O}\llbracket X \rrbracket / (G))^{(u, i)} / \omega_{p, n}$ is finite. -/
theorem soule_twist_avoidance_distinguished_poly {G : O[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal O)) {u : principalUnits O}
    (hinj : Function.Injective (fun i : ℤ ↦ (u ^ i).1)) :
    ∃ (E : Finset ℤ) (B : ℕ),
      E.card ≤ G.natDegree * p ^ (G.natDegree * Iwasawa.ramificationIndex p O + 1) ∧
      (∀ i : ℤ, B < i.natAbs → i ∉ E) ∧
      ∀ i : ℤ, i ∉ E → ∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.omegaSeries p O n)
          (TateTwistModule u i (O⟦X⟧ ⧸ Ideal.span {(G : O⟦X⟧)}))) := by
  classical
  set d := G.natDegree
  set e := Iwasawa.ramificationIndex p O
  set n₀ := d * e + 1
  set ω₀ := Iwasawa.omegaPoly p O n₀
  let L := AlgebraicClosure (FractionRing O)
  let φ : O →+* L := (algebraMap (FractionRing O) L).comp (algebraMap O (FractionRing O))
  have hφ : Function.Injective φ :=
    (RingHom.injective (algebraMap (FractionRing O) L)).comp
      (IsFractionRing.injective O (FractionRing O))
  let ψ : ℤ → L := fun i ↦ φ (((u ^ i).1 : O))
  have hψ : Function.Injective ψ := fun i j hij ↦ hinj (Units.ext (hφ hij))
  have hω_mon : (ω₀.map φ).Monic := (Iwasawa.monic_omegaPoly p O n₀).map φ
  have hG_mon : (G.map φ).Monic := hG.monic.map φ
  let Rω : Finset L := (ω₀.map φ).roots.toFinset
  let RG : Finset L := (G.map φ).roots.toFinset
  let S : Finset L := (Rω ×ˢ RG).image fun ab ↦ (1 + ab.1) * (ab.2 + 1)⁻¹
  have hS_card : S.card ≤ d * p ^ n₀ := by
    have hRω : Rω.card ≤ p ^ n₀ :=
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans_eq
          ((Polynomial.natDegree_map_eq_of_injective hφ ω₀).trans
            (Iwasawa.natDegree_omegaPoly p O n₀)))
    have hRG : RG.card ≤ d :=
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans_eq (Polynomial.natDegree_map_eq_of_injective hφ G))
    calc S.card ≤ (Rω ×ˢ RG).card := Finset.card_image_le
      _ = Rω.card * RG.card := Finset.card_product Rω RG
      _ ≤ p ^ n₀ * d := Nat.mul_le_mul hRω hRG
      _ = d * p ^ n₀ := mul_comm _ _
  obtain ⟨E, hE_card, hE_mem⟩ := exists_preimage_finset_of_injective hψ S
  let B : ℕ := E.sup Int.natAbs
  refine ⟨E, B, hE_card.trans hS_card,
    fun i hi hmem ↦ not_le_of_gt hi (Finset.le_sup (f := Int.natAbs) hmem), fun i hi n ↦ ?_⟩
  set v := u ^ i
  set Gv := twistDistinguishedPoly v⁻¹.1 G
  have hGv : Gv.IsDistinguishedAt (maximalIdeal O) :=
    isDistinguishedAt_twistDistinguishedPoly v⁻¹ hG
  have hGv_deg : Gv.natDegree * e < n₀ := by
    rw [natDegree_twistDistinguishedPoly v⁻¹.1 hG.monic]
    exact Nat.lt_succ_self (d * e)
  let eqv := QuotSMulTop.congr (Iwasawa.omegaSeries p O n)
    (cyclotomicTwistQuotientSpanEquiv v (G : O⟦X⟧) ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (span_twistDistinguishedPoly v⁻¹ G).symm)
  have hfin_Gv : Finite (QuotSMulTop (Iwasawa.omegaSeries p O n)
      (O⟦X⟧ ⧸ Ideal.span {(Gv : O⟦X⟧)})) := by
    refine (forall_finite_quotSMulTop_omegaSeries_iff_single_level hGv hGv_deg).mpr ?_ n
    by_contra hinf
    have Hv := hGv.isWeierstrassFactorizationAt
    have hnorm0 : Algebra.norm O
        (Ideal.Quotient.mk (Ideal.span {(Gv : O⟦X⟧)}) (Iwasawa.omegaSeries p O n₀)) = 0 := by
      by_contra hne
      exact hinf ((Hv.finite_quotSMulTop_iff _).mpr hne)
    rw [Iwasawa.omegaSeries_def, Hv.norm_mk_coe_eq_resultant] at hnorm0
    have hresL : (Gv.map φ).resultant (ω₀.map φ) = 0 := by
      rw [Polynomial.natDegree_map_eq_of_injective hφ,
        Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.resultant_map_map, hnorm0,
        map_zero]
    obtain ⟨α, hGv_α, hω_α⟩ := exists_common_root_of_not_isCoprime
      (Polynomial.resultant_eq_zero_iff.mp hresL).2
    have hα_mem : α ∈ Rω :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hω_mon.ne_zero).mpr hω_α)
    have h1α_pow : (1 + α) ^ p ^ n₀ = 1 := by
      have hev : (ω₀.map φ).eval α = (1 + α) ^ p ^ n₀ - 1 := by
        rw [show ω₀ = Iwasawa.omegaPoly p O n₀ from rfl, Iwasawa.omegaPoly_def]
        simp
      exact sub_eq_zero.mp (hev ▸ hω_α)
    have h1α_ne : 1 + α ≠ 0 := fun h0 ↦
      one_ne_zero (h1α_pow.symm.trans
        (by rw [h0, zero_pow (pow_ne_zero n₀ (Fact.out : p.Prime).ne_zero)]))
    set β : L := φ ((v⁻¹.1 : O)) * (1 + α) - 1
    have hv_mul_inv : φ (v.1 : O) * φ ((v⁻¹.1 : O)) = 1 := by
      rw [← map_mul, Subgroup.coe_inv, Units.mul_inv, map_one]
    have hv_ne : φ (v.1 : O) ≠ 0 := left_ne_zero_of_mul_eq_one hv_mul_inv
    have hvinv_ne : φ ((v⁻¹.1 : O)) ≠ 0 := right_ne_zero_of_mul_eq_one hv_mul_inv
    have hG_β : (G.map φ).eval β = 0 := by
      have hev : (Gv.map φ).eval α = φ (v.1 : O) ^ d * (G.map φ).eval β := by
        have hv_inv2 : ((v⁻¹.1⁻¹ : Oˣ) : O) = (v.1 : O) := by simp
        rw [show Gv = twistDistinguishedPoly v⁻¹.1 G from rfl, twistDistinguishedPoly_def,
          hv_inv2, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_comp,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_comp]
        congr 2
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
          Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_C, Polynomial.eval_X, map_sub, map_one]
        dsimp only [β]
        ring
      exact (mul_eq_zero.mp (hev ▸ hGv_α)).resolve_left (pow_ne_zero d hv_ne)
    have hβ_mem : β ∈ RG :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_mon.ne_zero).mpr hG_β)
    have hβ1 : β + 1 = φ ((v⁻¹.1 : O)) * (1 + α) := sub_add_cancel _ _
    have hβ1_ne : β + 1 ≠ 0 := hβ1 ▸ mul_ne_zero hvinv_ne h1α_ne
    have hψi : ψ i = (1 + α) * (β + 1)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hβ1_ne]
      change φ (v.1 : O) * (β + 1) = 1 + α
      rw [hβ1, ← mul_assoc, hv_mul_inv, one_mul]
    exact hi (hE_mem i (Finset.mem_image.mpr ⟨(α, β), Finset.mem_product.mpr ⟨hα_mem, hβ_mem⟩,
      hψi.symm⟩))
  exact Finite.of_equiv _ eqv.symm.toEquiv

omit [CharZero O] [Finite (ResidueField O)] in
/-- **Soulé–Strassmann zero avoidance for formal power series.** For $F \neq 0$, at most
$\lambda(F)$ integers $i \in \mathbb{Z}$ satisfy $(\tau_{u^i}(F))(0) = 0$. -/
theorem soule_zero_avoidance_powerSeries {F : O⟦X⟧} (hF : F ≠ 0) {u : principalUnits O}
    (hinj : Function.Injective (fun i : ℤ ↦ (u ^ i).1)) :
    ∃ E₀ : Finset ℤ,
      E₀.card ≤ F.lambdaInvariant ∧
      ∀ i : ℤ, i ∉ E₀ → PowerSeries.constantCoeff (twistAlgEquiv (u ^ i) F) ≠ 0 := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, P, uF, _, hPdeg, hPdist, rfl⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hπ hF
  have hπm_ne : π ^ m ≠ 0 := pow_ne_zero m hπ.ne_zero
  let K := FractionRing O
  let φ : O →+* K := algebraMap O K
  have hφ : Function.Injective φ := IsFractionRing.injective O K
  let ψ : ℤ → K := fun i ↦ φ (((u ^ i).1 : O)) - 1
  have hψ : Function.Injective ψ := fun i j hij ↦ hinj (Units.ext (hφ (sub_left_injective hij)))
  have hP_mon : (P.map φ).Monic := hPdist.monic.map φ
  let RP : Finset K := (P.map φ).roots.toFinset
  have hRP_card : RP.card ≤ (PowerSeries.C (π ^ m) * (uF : O⟦X⟧) * (P : O⟦X⟧)).lambdaInvariant :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans_eq
        ((Polynomial.natDegree_map_eq_of_injective hφ P).trans hPdeg))
  obtain ⟨E₀, hE₀_card, hE₀_mem⟩ := exists_preimage_finset_of_injective hψ RP
  refine ⟨E₀, hE₀_card.trans hRP_card, fun i hi h0 ↦ hi (hE₀_mem i ?_)⟩
  simp only [map_mul, twistAlgEquiv_C, PowerSeries.constantCoeff_C] at h0
  have hu_ne : PowerSeries.constantCoeff (twistAlgEquiv (u ^ i) (uF : O⟦X⟧)) ≠ 0 :=
    ((PowerSeries.isUnit_iff_constantCoeff.mp (uF.isUnit.map (twistAlgEquiv (u ^ i))))).ne_zero
  have hP0 : PowerSeries.constantCoeff (twistAlgEquiv (u ^ i) (P : O⟦X⟧)) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hπm_ne hu_ne)
  rw [twistAlgEquiv_coe, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp] at hP0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, add_zero] at hP0
  have hevK : (P.map φ).eval (ψ i) = 0 := by
    have hψ_eq : ψ i = φ (((u ^ i).1 : O) - 1) := by simp only [ψ, map_sub, map_one]
    rw [hψ_eq, Polynomial.eval_map_apply, hP0, map_zero]
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_mon.ne_zero).mpr hevK)

end MixedCharDVR

section GeneralTorsionAvoidance

private lemma exists_elementary_torsion {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ (a b : ℕ) (m : Fin a → ℕ) (F : Fin b → O[X]) (k : Fin b → ℕ),
      (∀ i, m i ≠ 0) ∧
      (∀ j, (F j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F j) ∧ k j ≠ 0) ∧
      TauCeti.Iwasawa.muInvariant O M = ∑ i, m i ∧
      TauCeti.Iwasawa.lambdaInvariant O M = ∑ j, k j * (F j).natDegree ∧
      ∃ f : M →ₗ[O⟦X⟧]
          ((∀ i, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ×
           (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)})),
        TauCeti.Iwasawa.IsPseudoIsomorphism f := by
  obtain ⟨r, a, b, m, F, k, hm, hFk, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) hϖ
  have hcoker_tors : Module.IsTorsion O⟦X⟧
      (TauCeti.Iwasawa.Elementary O ϖ r m F k ⧸ LinearMap.range f) :=
    hf.isPseudoNull_coker.isTorsion
  have hE_tors : Module.IsTorsion O⟦X⟧ (TauCeti.Iwasawa.Elementary O ϖ r m F k) := by
    intro y
    obtain ⟨c₁, hc₁⟩ := @hcoker_tors (Submodule.Quotient.mk y)
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc₁
    obtain ⟨x, hx⟩ := hc₁
    obtain ⟨c₂, hc₂⟩ := @hM x
    refine ⟨c₂ * c₁, ?_⟩
    rw [mul_smul, Submonoid.smul_def c₁, ← hx, Submonoid.smul_def, ← map_smul,
      ← Submonoid.smul_def, hc₂, map_zero]
  have hr0 : r = 0 := by
    by_contra hr
    have i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hfst : Function.Surjective
        (LinearMap.fst O⟦X⟧ (Fin r → O⟦X⟧)
          ((∀ i, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ×
            (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)}))) := Prod.fst_surjective
    have h1_tors : Module.IsTorsion O⟦X⟧ O⟦X⟧ :=
      (hE_tors.of_surjective hfst).of_surjective (LinearMap.proj_surjective i₀)
    obtain ⟨⟨s, hs⟩, hs1⟩ := @h1_tors 1
    exact nonZeroDivisors.ne_zero hs (by simpa [Submonoid.smul_def] using hs1)
  subst hr0
  let eProj : TauCeti.Iwasawa.Elementary O ϖ 0 m F k ≃ₗ[O⟦X⟧]
      ((∀ i, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ×
       (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)})) := LinearEquiv.uniqueProd
  exact ⟨a, b, m, F, k, hm, hFk, hf.muInvariant_eq_sum hϖ fun j ↦ (hFk j).1.monic,
    hf.lambdaInvariant_eq_sum hϖ (fun j ↦ (hFk j).1) (fun j ↦ (hFk j).2.1),
    eProj.toLinearMap ∘ₗ f,
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective eProj.bijective).comp hf⟩

/-- **Soulé's twist avoidance principle for general torsion Iwasawa modules.** Outside a finite set
$E \subset \mathbb{Z}$ with $\lvert E \rvert \le \lambda_{\mathcal{O}}(M) \,
p^{\lambda_{\mathcal{O}}(M) e + 1}$, every $M^{(u, i)} / \omega_{p, n} M^{(u, i)}$ is finite. -/
theorem soule_twist_avoidance_torsion_module {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CharP (ResidueField O) p] {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {u : principalUnits O}
    (hinj : Function.Injective (fun i : ℤ ↦ (u ^ i).1)) :
    ∃ (E : Finset ℤ) (B : ℕ),
      E.card ≤ TauCeti.Iwasawa.lambdaInvariant O M *
        p ^ (TauCeti.Iwasawa.lambdaInvariant O M * Iwasawa.ramificationIndex p O + 1) ∧
      (∀ i : ℤ, B < i.natAbs → i ∉ E) ∧
      ∀ i : ℤ, i ∉ E → ∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨a, b, m, F, k, _, hFk, _, hlam, f, hf⟩ := exists_elementary_torsion hM hϖ
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  set e := Iwasawa.ramificationIndex p O
  set l := TauCeti.Iwasawa.lambdaInvariant O M
  let G : Fin b → O[X] := fun j ↦ F j ^ k j
  have hG : ∀ j : Fin b, (G j).IsDistinguishedAt (maximalIdeal O) := fun j ↦ (hFk j).1.pow (k j)
  have hG_deg : ∀ j : Fin b, (G j).natDegree = k j * (F j).natDegree :=
    fun j ↦ (hFk j).1.monic.natDegree_pow (k j)
  have hhex : ∀ j : Fin b, ∃ Ej : Finset ℤ,
      Ej.card ≤ (G j).natDegree * p ^ ((G j).natDegree * e + 1) ∧
      ∀ i ∉ Ej, ∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.omegaSeries p O n)
          (TateTwistModule u i (O⟦X⟧ ⧸ Ideal.span {((G j : O[X]) : O⟦X⟧)}))) := by
    intro j
    obtain ⟨Ej, _, hcard, _, hfin⟩ := soule_twist_avoidance_distinguished_poly (p := p) (hG j) hinj
    exact ⟨Ej, hcard, hfin⟩
  choose Ej hEj_card hEj_fin using hhex
  let E : Finset ℤ := Finset.univ.biUnion Ej
  have hE_card : E.card ≤ l * p ^ (l * e + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ j : Fin b, (Ej j).card ≤ (k j * (F j).natDegree) * p ^ (l * e + 1) := by
      intro j
      have hle_l : (G j).natDegree ≤ l := by
        rw [hG_deg j, hlam]
        exact Finset.single_le_sum (f := fun j ↦ k j * (F j).natDegree)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hpow : p ^ ((G j).natDegree * e + 1) ≤ p ^ (l * e + 1) :=
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos
          (Nat.add_le_add_right (Nat.mul_le_mul_right e hle_l) 1)
      calc (Ej j).card ≤ (G j).natDegree * p ^ ((G j).natDegree * e + 1) := hEj_card j
        _ ≤ (G j).natDegree * p ^ (l * e + 1) := Nat.mul_le_mul_left _ hpow
        _ = (k j * (F j).natDegree) * p ^ (l * e + 1) := by rw [hG_deg j]
    calc ∑ j : Fin b, (Ej j).card
        ≤ ∑ j : Fin b, (k j * (F j).natDegree) * p ^ (l * e + 1) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = l * p ^ (l * e + 1) := by rw [← Finset.sum_mul, ← hlam]
  let B : ℕ := E.sup Int.natAbs
  refine ⟨E, B, hE_card, fun i hi hm ↦ not_le_of_gt hi (Finset.le_sup (f := Int.natAbs) hm),
    fun i hi n ↦ ?_⟩
  let V := fun r : Fin a ↦ O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m r)}
  let H := fun j : Fin b ↦ O⟦X⟧ ⧸ Ideal.span {((G j : O[X]) : O⟦X⟧)}
  rw [(isPseudoIsomorphism_cyclotomicTwist (u ^ i) hf).finite_quotSMulTop_iff hdim]
  let r_n := Iwasawa.omegaSeries p O n
  let eStruct := cyclotomicTwistProdEquiv (u ^ i) (∀ r, V r) (∀ j, H j) ≪≫ₗ
    (cyclotomicTwistPiEquiv (u ^ i) V).prodCongr (cyclotomicTwistPiEquiv (u ^ i) H)
  let eQuot := QuotSMulTop.congr r_n eStruct ≪≫ₗ
    (QuotSMulTop.equivQuotTensor r_n _ ≪≫ₗ
      TensorProduct.prodRight O⟦X⟧ O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {r_n}) _ _ ≪≫ₗ
      (QuotSMulTop.equivQuotTensor r_n _).symm.prodCongr
        (QuotSMulTop.equivQuotTensor r_n _).symm)
  have hV_fin : ∀ r : Fin a, Finite (QuotSMulTop r_n (TateTwistModule u i (V r))) := fun r ↦ by
    refine Nat.finite_of_card_ne_zero ?_
    rw [natCard_quotSMulTop_tateTwist_verticalBlock hϖ u i (m r) n]
    exact pow_ne_zero _ Nat.card_pos.ne'
  have hH_fin : ∀ j : Fin b, Finite (QuotSMulTop r_n (TateTwistModule u i (H j))) := fun j ↦
    hEj_fin j i (fun hj ↦ hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)) n
  let ePiV : QuotSMulTop r_n (∀ r, TateTwistModule u i (V r)) ≃ₗ[O⟦X⟧]
      ∀ r, QuotSMulTop r_n (TateTwistModule u i (V r)) :=
    QuotSMulTop.equivQuotTensor r_n _ ≪≫ₗ
      TensorProduct.piRight O⟦X⟧ O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {r_n}) _ ≪≫ₗ
      LinearEquiv.piCongrRight fun r ↦ (QuotSMulTop.equivQuotTensor r_n _).symm
  let ePiH : QuotSMulTop r_n (∀ j, TateTwistModule u i (H j)) ≃ₗ[O⟦X⟧]
      ∀ j, QuotSMulTop r_n (TateTwistModule u i (H j)) :=
    QuotSMulTop.equivQuotTensor r_n _ ≪≫ₗ
      TensorProduct.piRight O⟦X⟧ O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {r_n}) _ ≪≫ₗ
      LinearEquiv.piCongrRight fun j ↦ (QuotSMulTop.equivQuotTensor r_n _).symm
  have hPiV : Finite (QuotSMulTop r_n (∀ r, TateTwistModule u i (V r))) :=
    Finite.of_equiv _ ePiV.symm.toEquiv
  have hPiH : Finite (QuotSMulTop r_n (∀ j, TateTwistModule u i (H j))) :=
    Finite.of_equiv _ ePiH.symm.toEquiv
  exact Finite.of_equiv _ eQuot.symm.toEquiv

end GeneralTorsionAvoidance

/-- **Soulé's twist avoidance for power-series quotients over $\mathbb{Z}_p$.** For any
$F \in \mathbb{Z}_p\llbracket X \rrbracket \setminus \{0\}$ and non-torsion principal unit $u$,
outside $E \subset \mathbb{Z}$ ($\lvert E \rvert \le \lambda(F) p^{\lambda(F) + 1}$) all twisted
level-$n$ coinvariants are finite. -/
theorem soule_twist_avoidance_powerSeries_padicInt {p : ℕ} [Fact p.Prime] {f₀ : ℕ}
    (hf₀ : 1 ≤ f₀) (hf₂ : p = 2 → 2 ≤ f₀) {u₀ : ℤ_[p]ˣ}
    (hu₀ : u₀ ∈ TauCeti.unitsPrincipal p f₀) (hu1 : u₀ ≠ 1) {F : ℤ_[p]⟦X⟧} (hF : F ≠ 0) :
    let u := ofPadicUnitsPrincipal hf₀ u₀ hu₀
    ∃ (E : Finset ℤ) (B : ℕ),
      E.card ≤ F.lambdaInvariant * p ^ (F.lambdaInvariant + 1) ∧
      (∀ i : ℤ, B < i.natAbs → i ∉ E) ∧
      ∀ i : ℤ, i ∉ E → ∀ n : ℕ,
        Finite (QuotSMulTop
          (PowerSeries.C (((u₀ ^ i : ℤ_[p]ˣ) : ℤ_[p]) ^ p ^ n) * (1 + PowerSeries.X) ^ p ^ n - 1)
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F})) ∧
        Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {twistAlgEquiv (u ^ (-i)) F})) := by
  intro u
  have hinj : Function.Injective (fun i : ℤ ↦ (u ^ i).1) := by
    have h0 := zpow_injective_of_mem_unitsPrincipal hf₀ hf₂ hu₀ hu1
    intro i j hij
    dsimp only at hij
    rw [Subgroup.coe_zpow, Subgroup.coe_zpow] at hij
    exact h0 hij
  obtain ⟨m, P, uF, _, hPdeg, hPdist, rfl⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit PadicInt.irreducible_p hF
  set F_tot : ℤ_[p]⟦X⟧ := PowerSeries.C ((p : ℤ_[p]) ^ m) * (uF : ℤ_[p]⟦X⟧) * (P : ℤ_[p]⟦X⟧)
  have htors : Module.IsTorsion ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F_tot}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hF)
  have hlamM : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F_tot}) =
      F_tot.lambdaInvariant := by
    have hspan_eq : Ideal.span {F_tot} =
        Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ m) * (P : ℤ_[p]⟦X⟧)} := by
      have hassoc : F_tot =
          (PowerSeries.C ((p : ℤ_[p]) ^ m) * (P : ℤ_[p]⟦X⟧)) * (uF : ℤ_[p]⟦X⟧) := by
        dsimp only [F_tot]
        ring
      rw [hassoc, Ideal.span_singleton_mul_right_unit uF.isUnit]
    have hpm : PowerSeries.C ((p : ℤ_[p]) ^ m) ∈ nonZeroDivisors ℤ_[p]⟦X⟧ :=
      mem_nonZeroDivisors_of_ne_zero
        ((map_ne_zero_iff _ PowerSeries.C_injective).mpr
          (pow_ne_zero m PadicInt.irreducible_p.ne_zero))
    have hPnzd : (P : ℤ_[p]⟦X⟧) ∈ nonZeroDivisors ℤ_[p]⟦X⟧ :=
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
        have hc := congrArg (PowerSeries.coeff P.natDegree) h0
        rw [Polynomial.coeff_coe, hPdist.monic.coeff_natDegree, map_zero] at hc
        exact one_ne_zero hc
    let N := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ m) * (P : ℤ_[p]⟦X⟧)}
    let N₁ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ m)}
    let N₂ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[p]⟦X⟧)}
    have htN : Module.IsTorsion ℤ_[p]⟦X⟧ N :=
      Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _) (mul_mem hpm hPnzd)
    have ht1 : Module.IsTorsion ℤ_[p]⟦X⟧ N₁ :=
      Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _) hpm
    have ht2 : Module.IsTorsion ℤ_[p]⟦X⟧ N₂ :=
      Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _) hPnzd
    have hcp : TauCeti.Iwasawa.charPoly ℤ_[p] N = TauCeti.Iwasawa.charPoly ℤ_[p] N₂ := by
      have hmul : TauCeti.Iwasawa.charPoly ℤ_[p] N =
          TauCeti.Iwasawa.charPoly ℤ_[p] N₁ * TauCeti.Iwasawa.charPoly ℤ_[p] N₂ := by
        rw [TauCeti.Iwasawa.charPoly_eq_prod_charDivisor htN,
          TauCeti.Iwasawa.charDivisor_quotient_span_singleton_mul hpm hPnzd,
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ ↦ pow_add _,
          ← TauCeti.Iwasawa.charPoly_eq_prod_charDivisor ht1,
          ← TauCeti.Iwasawa.charPoly_eq_prod_charDivisor ht2]
      rw [hmul, TauCeti.Iwasawa.charPoly_quotient_span_C_pow PadicInt.irreducible_p m, one_mul]
    rw [(Submodule.quotEquivOfEq _ _ hspan_eq).lambdaInvariant_eq,
      TauCeti.Iwasawa.lambdaInvariant_def, hcp, ← TauCeti.Iwasawa.lambdaInvariant_def]
    have hHP := hPdist.isWeierstrassFactorizationAt
    have hfinP : Module.Finite ℤ_[p] N₂ := hHP.finite_quotient
    have hfreeP : Module.Free ℤ_[p] N₂ := hHP.free_quotient
    obtain ⟨htP, hmuP⟩ :=
      (Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero (M := N₂)).mp hfinP
    have hfr := Iwasawa.finrank_tensorProduct_fractionRing_eq_lambdaInvariant htP hmuP
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hHP.finrank_quotient] at hfr
    exact hfr.symm.trans hPdeg
  obtain ⟨E, B, hE_card, hB, hfin⟩ := soule_twist_avoidance_torsion_module (p := p) htors hinj
  rw [hlamM, Iwasawa.ramificationIndex_padicInt p, mul_one] at hE_card
  refine ⟨E, B, hE_card, hB, fun i hi n ↦ ?_⟩
  have htw := hfin i hi n
  let e1 := quotSMulTopTateTwistOmegaEquiv (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F_tot}) p u i n
  let e2 := quotSMulTopTateTwistQuotientSpanEquiv p u i F_tot n
  have h1 : Finite (QuotSMulTop
      (PowerSeries.C ((((u ^ i).1 : ℤ_[p])) ^ p ^ n) * (1 + PowerSeries.X) ^ p ^ n - 1)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F_tot})) := Finite.of_equiv _ e1.toEquiv
  rw [Subgroup.coe_zpow, coe_ofPadicUnitsPrincipal] at h1
  exact ⟨h1, Finite.of_equiv _ e2.toEquiv⟩

end SouleTwistAvoidance

/-! ### 3. Wild $\ell = p$ Iwasawa Asymptotic Growth and $\mu = 0$ Linear Bounds -/

section WildGrowthAndLinearBounds

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [CharP (ResidueField O) p]

/-- **Wild $\ell = p$ Iwasawa asymptotic valuation growth for twisted modules.** -/
theorem exists_padicValNat_tateTwist_omegaSeries {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (u : principalUnits O) (i : ℤ)
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M))) :
    Module.IsTorsion O⟦X⟧ M ∧
      ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
        0 < Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)) ∧
        (padicValNat p
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M))) : ℤ) =
          (Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O M : ℤ) * (p : ℤ) ^ n +
            (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
              (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) + ν := by
  have htors_tw : Module.IsTorsion O⟦X⟧ (TateTwistModule u i M) :=
    Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries hfin
  refine ⟨(isTorsion_cyclotomicTwist_iff (u ^ i) M).mp htors_tw, ?_⟩
  obtain ⟨N, ν, hN⟩ :=
    Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries (M := TateTwistModule u i M) hfin
  rw [muInvariant_tateTwistModule M u i, lambdaInvariant_tateTwistModule M u i] at hN
  exact ⟨N, ν, hN⟩

/-- **Wild $\ell = p$ twisted valuation growth over $\mathbb{Z}_p\llbracket X \rrbracket$.** -/
theorem exists_padicValNat_tateTwist_omegaSeries_padicInt {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] (u : principalUnits ℤ_[p]) (i : ℤ)
    (hfin : ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (TateTwistModule u i M))) :
    Module.IsTorsion ℤ_[p]⟦X⟧ M ∧
      ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
        0 < Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (TateTwistModule u i M)) ∧
        (padicValNat p
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (TateTwistModule u i M))) : ℤ) =
          (TauCeti.Iwasawa.muInvariant ℤ_[p] M : ℤ) * (p : ℤ) ^ n +
            (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ) + ν := by
  obtain ⟨htors, N, ν, hN⟩ :=
    exists_padicValNat_tateTwist_omegaSeries (p := p) (O := ℤ_[p]) u i hfin
  refine ⟨htors, N, ν, fun n hn ↦ ?_⟩
  simpa only [Iwasawa.residueDegree_padicInt p, Iwasawa.ramificationIndex_padicInt p, Nat.cast_one,
    one_mul] using hN n hn

/-- **Soulé's generic wild growth theorem over $\mathbb{Z}_p\llbracket X \rrbracket$.** -/
theorem soule_generic_wild_growth_padicInt {f₀ : ℕ} (hf₀ : 1 ≤ f₀) (hf₂ : p = 2 → 2 ≤ f₀)
    {u₀ : ℤ_[p]ˣ} (hu₀ : u₀ ∈ TauCeti.unitsPrincipal p f₀) (hu1 : u₀ ≠ 1)
    {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) :
    let u := ofPadicUnitsPrincipal hf₀ u₀ hu₀
    ∃ E : Finset ℤ,
      E.card ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M *
        p ^ (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M + 1) ∧
      ∀ i : ℤ, i ∉ E →
        (∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (TateTwistModule u i M))) ∧
        ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
          (padicValNat p
            (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (TateTwistModule u i M))) : ℤ) =
            (TauCeti.Iwasawa.muInvariant ℤ_[p] M : ℤ) * (p : ℤ) ^ n +
              (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ) + ν := by
  intro u
  have hinj : Function.Injective (fun i : ℤ ↦ (u ^ i).1) := by
    have h0 := zpow_injective_of_mem_unitsPrincipal hf₀ hf₂ hu₀ hu1
    intro i j hij
    dsimp only at hij
    rw [Subgroup.coe_zpow, Subgroup.coe_zpow] at hij
    exact h0 hij
  obtain ⟨E, _, hE_card, _, hfin⟩ := soule_twist_avoidance_torsion_module (p := p) hM hinj
  rw [Iwasawa.ramificationIndex_padicInt p, mul_one] at hE_card
  refine ⟨E, hE_card, fun i hi ↦ ⟨hfin i hi, ?_⟩⟩
  obtain ⟨_, N, ν, hN⟩ := exists_padicValNat_tateTwist_omegaSeries_padicInt u i (hfin i hi)
  exact ⟨N, ν, fun n hn ↦ (hN n hn).2⟩

/-- **Linear valuation growth under the $\mu = 0$ criterion (`Module.Finite O M`).** -/
theorem linear_growth_tateTwist_of_moduleFinite {M : Type*} [AddCommGroup M] [Module O M]
    [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O M] (u : principalUnits O) (i : ℤ)
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M))) :
    TauCeti.Iwasawa.muInvariant O M = 0 ∧
      ∃ (N : ℕ) (ν C : ℤ),
        (∀ n ≥ N,
          (padicValNat p
            (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M))) : ℤ) =
            (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
              (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) + ν) ∧
        (∀ n : ℕ,
          (padicValNat p
            (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M))) : ℤ) ≤
            (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
              (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) + C) := by
  have hfin_Λ : Module.Finite O⟦X⟧ M := Module.Finite.of_restrictScalars_finite O O⟦X⟧ M
  obtain ⟨_, hmu⟩ :=
    (Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero (O := O) (M := M)).mp inferInstance
  obtain ⟨_, N, ν, hN⟩ := exists_padicValNat_tateTwist_omegaSeries (p := p) u i hfin
  let valAt : ℕ → ℤ := fun k ↦
    (padicValNat p
      (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O k) (TateTwistModule u i M))) : ℤ)
  let initMax : ℕ := (Finset.range (N + 1)).sup fun k ↦
    padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O k) (TateTwistModule u i M)))
  let C : ℤ := max ν (initMax : ℤ)
  refine ⟨hmu, N, ν, C, fun n hn ↦ by simpa [hmu] using (hN n hn).2, fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hlt
  · have h := (hN n hn).2
    rw [hmu, Nat.cast_zero, mul_zero, zero_mul, zero_add] at h
    rw [h]
    exact add_le_add_right (le_max_left ν _) _
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle_init : valAt n ≤ (initMax : ℤ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun k ↦ padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O k) (TateTwistModule u i M)))) hmem)
    have hnonneg : (0 : ℤ) ≤ (Iwasawa.residueDegree p O : ℤ) *
        (Iwasawa.ramificationIndex p O : ℤ) *
        (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) := by positivity
    linarith [le_max_right ν (initMax : ℤ)]

/-- **Linear valuation growth over $\mathbb{Z}_p\llbracket X \rrbracket$ when
`Module.Finite ℤ_[p] M` ($\mu = 0$).** -/
theorem linear_growth_tateTwist_of_moduleFinite_padicInt {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p] M]
    (u : principalUnits ℤ_[p]) (i : ℤ)
    (hfin : ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (TateTwistModule u i M))) :
    TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧
      ∃ (N : ℕ) (ν C : ℤ),
        (∀ n ≥ N,
          (padicValNat p
            (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (TateTwistModule u i M))) : ℤ) =
            (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ) + ν) ∧
        (∀ n : ℕ,
          (padicValNat p
            (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (TateTwistModule u i M))) : ℤ) ≤
            (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ) + C) := by
  simpa only [Iwasawa.residueDegree_padicInt p, Iwasawa.ramificationIndex_padicInt p, Nat.cast_one,
    one_mul] using linear_growth_tateTwist_of_moduleFinite (p := p) (O := ℤ_[p]) u i hfin

end WildGrowthAndLinearBounds

/-! ### 4. Concrete Non-Vacuity Witnesses and Exceptional-Twist Sharpness Counterexample -/

section ConcreteWitnessesAndSharpness

/-- **Concrete Witness 1 (Eisenstein horizontal twist avoidance and exact linear growth over
$\mathbb{Z}_3\llbracket X \rrbracket$).** For $F(X) = X^2 + 3X + 3 = \Phi_3(1 + X)$ and $u = 4$,
$M = \mathbb{Z}_3\llbracket X \rrbracket / (F)$ has $(\mu, \lambda) = (0, 2)$, infinite untwisted
$M / \omega_{3, 1} M$, finite twists for $i \neq 0$, and exact order $3^{2n + 2}$ ($n \ge 1$). -/
theorem padicInt3_eisenstein_twist_linear_growth_witness :
    let F : ℤ_[3][X] := Polynomial.X ^ 2 + Polynomial.C (3 : ℤ_[3]) * Polynomial.X +
      Polynomial.C (3 : ℤ_[3])
    let M := ℤ_[3]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[3]⟦X⟧)}
    let u := padicPrincipalUnitOneAddPow 3 le_rfl
    TauCeti.Iwasawa.muInvariant ℤ_[3] M = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[3] M = 2 ∧
      Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] 1) M) ∧
      (∀ i : ℤ, i ≠ 0 → ∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u i M))) ∧
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] 0) (TateTwistModule u 1 M)) = 3 ∧
      ∀ n ≥ 1,
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u 1 M)) =
          3 ^ (2 * n + 2) ∧
        padicValNat 3
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u 1 M))) =
          2 * n + 2 := by
  intro F M u
  have hp3 : (3 : ℤ_[3]) ∈ maximalIdeal ℤ_[3] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hE : F.IsEisensteinAt (maximalIdeal ℤ_[3]) :=
    TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible hp3 PadicInt.irreducible_p le_rfl
  have hdeg : F.natDegree = 2 := Polynomial.natDegree_X_pow_add_C_mul_X_add_C _ _ le_rfl
  have hmon : F.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [F]
  have hF : F.IsDistinguishedAt (maximalIdeal ℤ_[3]) := ⟨hE.isWeaklyEisensteinAt, hmon⟩
  have hdeg_pos : 0 < F.natDegree := by omega
  have hirr : Irreducible F :=
    hE.irreducible (maximalIdeal.isMaximal _).isPrime hmon.isPrimitive hdeg_pos
  have H := hF.isWeierstrassFactorizationAt
  have hfin_O : Module.Finite ℤ_[3] M := H.finite_quotient
  have hfree_O : Module.Free ℤ_[3] M := H.free_quotient
  have hrank : Module.finrank ℤ_[3] M = 2 := H.finrank_quotient.trans hdeg
  obtain ⟨_, hmu⟩ :=
    (Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero (M := M)).mp hfin_O
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[3] M = 2 := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hF hirr 1
    rwa [pow_one, one_mul, hdeg] at h1
  have hω1_eq : Iwasawa.omegaPoly 3 ℤ_[3] 1 = Polynomial.X * F := by
    rw [Iwasawa.omegaPoly_def]
    dsimp only [F]
    simp only [map_ofNat]
    ring
  have hmk_ω1 : Ideal.Quotient.mk (Ideal.span {(F : ℤ_[3]⟦X⟧)})
      (Iwasawa.omegaSeries 3 ℤ_[3] 1) = 0 := by
    rw [Iwasawa.omegaSeries_def, hω1_eq, Polynomial.coe_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (F : ℤ_[3]⟦X⟧)), mul_zero]
  have hinf1 : Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] 1) M) := by
    have hposM : 0 < Module.finrank ℤ_[3] M := by
      rw [hrank]
      decide
    have : Nontrivial M := Module.nontrivial_of_finrank_pos hposM
    refine TauCeti.Algebra.infinite_quotSMulTop_of_norm_eq_zero (A := ℤ_[3]) ?_
    change Algebra.norm ℤ_[3] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[3]⟦X⟧)})
      (Iwasawa.omegaSeries 3 ℤ_[3] 1)) = 0
    rw [hmk_ω1, Algebra.norm_zero]
  set t : M := Ideal.Quotient.mk (Ideal.span {(F : ℤ_[3]⟦X⟧)}) PowerSeries.X
  have ht_cube : (1 + t) ^ 3 = 1 := by
    refine sub_eq_zero.mp ?_
    rw [← hmk_ω1, Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, pow_one, map_sub, map_pow,
      map_add, map_one]
  have ht_pow : ∀ n ≥ 1, (1 + t) ^ 3 ^ n = 1 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 m, pow_succ', pow_mul, ht_cube, one_pow]
  have hinj_u : Function.Injective (fun i : ℤ ↦ u.1 ^ i) :=
    zpow_injective_of_odd_mem_unitsPrincipal_one (by decide)
      (padicPrincipalUnitOneAddPow_mem_unitsPrincipal 3 le_rfl)
      (padicPrincipalUnitOneAddPow_ne_one 3 le_rfl)
  have hmk_tw : ∀ (i : ℤ) {n : ℕ}, 1 ≤ n →
      Ideal.Quotient.mk (Ideal.span {(F : ℤ_[3]⟦X⟧)})
        (PowerSeries.C ((((u ^ i).1 : ℤ_[3])) ^ 3 ^ n) * (1 + PowerSeries.X) ^ 3 ^ n - 1) =
      algebraMap ℤ_[3] M (((((u ^ i).1 : ℤ_[3])) ^ 3 ^ n) - 1) := fun i {n} hn ↦ by
    simp only [map_sub, map_mul, map_pow, map_add, map_one,
      show Ideal.Quotient.mk (Ideal.span {(F : ℤ_[3]⟦X⟧)}) PowerSeries.X = t from rfl,
      ht_pow n hn, mul_one]
    rfl
  have hfin_nz : ∀ i : ℤ, i ≠ 0 → ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u i M)) := by
    intro i hi
    have hfin_ge1 : ∀ {n : ℕ}, 1 ≤ n →
        Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u i M)) := by
      intro n hn
      let e1 := quotSMulTopTateTwistOmegaEquiv M 3 u i n
      have hfinM : Finite (QuotSMulTop
          (PowerSeries.C ((((u ^ i).1 : ℤ_[3])) ^ 3 ^ n) * (1 + PowerSeries.X) ^ 3 ^ n - 1) M) := by
        refine (H.finite_quotSMulTop_iff _).mpr ?_
        rw [hmk_tw i hn, Algebra.norm_algebraMap, hrank]
        refine pow_ne_zero 2 (sub_ne_zero.mpr fun heq1 ↦ ?_)
        have hu_eq : u.1 ^ (i * ((3 ^ n : ℕ) : ℤ)) = u.1 ^ (0 : ℤ) := by
          rw [zpow_zero, zpow_mul, zpow_natCast, Units.ext_iff, Units.val_pow_eq_pow_val,
            ← Subgroup.coe_zpow, Units.val_one]
          exact heq1
        exact mul_ne_zero hi (Nat.cast_ne_zero.mpr (pow_ne_zero n (by decide))) (hinj_u hu_eq)
      exact Finite.of_equiv _ e1.symm.toEquiv
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact finite_quotSMulTop_of_dvd (Iwasawa.omegaSeries_dvd_omegaSeries 3 ℤ_[3] (Nat.zero_le 1))
        (hfin_ge1 le_rfl)
    · exact hfin_ge1 hpos
  have hcard0 : Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] 0) (TateTwistModule u 1 M)) =
      3 := by
    let e0 := quotSMulTopTateTwistOmegaEquiv M 3 u 1 0
    rw [Nat.card_congr e0.toEquiv]
    set w : ℤ_[3]ˣ := u.1
    have hw_val : (w : ℤ_[3]) = 4 := by
      change (((padicPrincipalUnitOneAddPow 3 le_rfl).1 : ℤ_[3]ˣ) : ℤ_[3]) = 4
      rw [val_padicPrincipalUnitOneAddPow]
      norm_num
    set r : ℤ_[3] := -3 * ((w⁻¹ : ℤ_[3]ˣ) : ℤ_[3])
    have hw_r : (w : ℤ_[3]) * r = -3 := by
      dsimp only [r]
      rw [mul_comm (-3 : ℤ_[3]), ← mul_assoc, Units.mul_inv, one_mul]
    have hpoly_eq : PowerSeries.C ((((u ^ (1 : ℤ)).1 : ℤ_[3])) ^ 3 ^ 0) *
        (1 + PowerSeries.X) ^ 3 ^ 0 - 1 =
        ((Polynomial.C (w : ℤ_[3]) * (Polynomial.X - Polynomial.C r) : ℤ_[3][X]) : ℤ_[3]⟦X⟧) := by
      rw [zpow_one, pow_zero, pow_one, pow_one, Polynomial.coe_mul, Polynomial.coe_sub,
        Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_C, mul_sub, ← map_mul, hw_r, hw_val]
      simp only [map_neg, map_ofNat]
      ring
    have hres21 : Algebra.norm ℤ_[3] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[3]⟦X⟧)})
        ((Polynomial.C (w : ℤ_[3]) * (Polynomial.X - Polynomial.C r) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)) =
        (21 : ℤ_[3]) := by
      have hdeg_lin : (Polynomial.C (w : ℤ_[3]) * (Polynomial.X - Polynomial.C r)).natDegree =
          1 := by
        refine le_antisymm
          ((Polynomial.natDegree_C_mul_le _ _).trans_eq (Polynomial.natDegree_X_sub_C r)) ?_
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_one,
          Polynomial.coeff_C_succ, sub_zero, mul_one, hw_val]
        norm_num
      rw [H.norm_mk_coe_eq_resultant]
      change F.resultant (Polynomial.C (w : ℤ_[3]) * (Polynomial.X - Polynomial.C r))
        F.natDegree _ = 21
      rw [hdeg_lin, hdeg, Polynomial.resultant_C_mul_right, Polynomial.resultant_comm,
        Polynomial.resultant_X_sub_C_left _ _ _ (by rw [hdeg])]
      dsimp only [F]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]
      calc (w : ℤ_[3]) ^ 2 * ((-1) ^ (1 * 2) * (r ^ 2 + 3 * r + 3))
          = ((w : ℤ_[3]) * r) ^ 2 + 3 * (w : ℤ_[3]) * ((w : ℤ_[3]) * r) + 3 * (w : ℤ_[3]) ^ 2 := by
            ring
        _ = 21 := by
            rw [hw_r, hw_val]
            norm_num
    rw [hpoly_eq, H.natCard_quotSMulTop (hres21 ▸ by norm_num), hres21]
    have hu7 : IsUnit (7 : ℤ_[3]) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro h7
      have h6 : (6 : ℤ_[3]) ∈ maximalIdeal ℤ_[3] := by
        rw [show (6 : ℤ_[3]) = 2 * (3 : ℤ_[3]) by norm_num]
        exact Ideal.mul_mem_left _ _ hp3
      have h1 : (1 : ℤ_[3]) ∈ maximalIdeal ℤ_[3] := by
        rw [show (1 : ℤ_[3]) = 7 - 6 by norm_num]
        exact (maximalIdeal ℤ_[3]).sub_mem h7 h6
      exact (maximalIdeal.isMaximal ℤ_[3]).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hspan21 : Ideal.span {(21 : ℤ_[3])} = Ideal.span {((3 : ℕ) : ℤ_[3])} := by
      rw [show (21 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) * 7 by norm_num]
      exact Ideal.span_singleton_mul_right_unit hu7 ((3 : ℕ) : ℤ_[3])
    rw [hspan21, ← PadicInt.maximalIdeal_eq_span_p, ← pow_one (maximalIdeal ℤ_[3]),
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
      PadicInt.card_residueField, pow_one]
  refine ⟨hmu, hlam, hinf1, hfin_nz, hcard0, fun n hn ↦ ?_⟩
  let en := quotSMulTopTateTwistOmegaEquiv M 3 u 1 n
  obtain ⟨hcn_ne, hcn_val, _⟩ := valuation_pow_prime_pow_sub_one_of_odd (p := 3) (by decide)
    Nat.one_pos (padicPrincipalUnitOneAddPow_mem_unitsPrincipal 3 le_rfl)
    (padicPrincipalUnitOneAddPow_notMem_succ 3 le_rfl) n
  set cn : ℤ_[3] := ((u.1 ^ 3 ^ n : ℤ_[3]ˣ) : ℤ_[3]) - 1
  have hnorm_cn : Algebra.norm ℤ_[3] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[3]⟦X⟧)})
      (PowerSeries.C ((((u ^ (1 : ℤ)).1 : ℤ_[3])) ^ 3 ^ n) * (1 + PowerSeries.X) ^ 3 ^ n - 1)) =
      cn ^ 2 := by
    rw [hmk_tw 1 hn, zpow_one, Algebra.norm_algebraMap, hrank]
    rfl
  have hspan_cn2 : Ideal.span {cn ^ 2} = maximalIdeal ℤ_[3] ^ (2 * n + 2) := by
    have hspan1 := PadicInt.span_singleton_eq_span_pow_valuation hcn_ne
    rw [hcn_val, add_comm 1 n] at hspan1
    rw [← Ideal.span_singleton_pow, hspan1, ← Ideal.span_singleton_pow,
      ← PadicInt.maximalIdeal_eq_span_p, ← pow_mul, mul_comm (n + 1) 2, mul_add, mul_one]
  have hcard_n : Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u 1 M)) =
      3 ^ (2 * n + 2) := by
    rw [Nat.card_congr en.toEquiv, H.natCard_quotSMulTop (hnorm_cn ▸ pow_ne_zero 2 hcn_ne),
      hnorm_cn, hspan_cn2, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
      PadicInt.card_residueField]
  exact ⟨hcard_n, by rw [hcard_n, Nat.padicValNat_def, multiplicity_base_pow (by decide : 1 < 3)]⟩

/-- **Concrete Witness 2 (Mixed vertical + horizontal module over $\mathbb{Z}_p$ for $p \ge 5$).**
For $M = (\mathbb{Z}_p\llbracket X \rrbracket / (p)) \times
(\mathbb{Z}_p\llbracket X \rrbracket / (X^2 + p))$, $(\mu, \lambda) = (1, 2)$ and
$\lvert M / \omega_{p, n} M \rvert = p^{p^n + 2n + 1}$ for every $n \in \mathbb{N}$. -/
theorem padicInt_mixed_vertical_horizontal_growth_witness (p : ℕ) [hp_inst : Fact p.Prime]
    (hp : 5 ≤ p) :
    let V := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])}
    let H := ℤ_[p]⟦X⟧ ⧸ Ideal.span
      {((Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}
    TauCeti.Iwasawa.muInvariant ℤ_[p] (V × H) = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (V × H) = 2 ∧
      ∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (V × H)) ∧
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (V × H)) =
          p ^ (p ^ n + 2 * n + 1) ∧
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (V × H))) =
          p ^ n + 2 * n + 1 := by
  intro V H
  obtain ⟨_, _, hmuV, hlamV, hV_all⟩ := Iwasawa.padicInt_vertical_growth_witness p
  let F : ℤ_[p][X] := Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p])
  have hFeq : F = Polynomial.X ^ 2 - Polynomial.C (-(p : ℤ_[p])) := by simp [F, sub_neg_eq_add]
  have hassoc_neg : Associated (p : ℤ_[p]) (-(p : ℤ_[p])) := ⟨-1, by simp⟩
  have hirr_neg : Irreducible (-(p : ℤ_[p])) :=
    hassoc_neg.irreducible_iff.mp PadicInt.irreducible_p
  have hE : F.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    rw [hFeq]
    exact TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible hirr_neg (by decide : 0 < 2)
  have hdeg : F.natDegree = 2 := by
    rw [hFeq]
    exact Polynomial.natDegree_X_pow_sub_C (-(p : ℤ_[p]))
  have hmon : F.Monic := by
    rw [hFeq]
    exact Polynomial.monic_X_pow_sub_C _ (by decide)
  have hF : F.IsDistinguishedAt (maximalIdeal ℤ_[p]) := ⟨hE.isWeaklyEisensteinAt, hmon⟩
  have hdeg_pos : 0 < F.natDegree := by omega
  have hirr : Irreducible F :=
    hE.irreducible (maximalIdeal.isMaximal _).isPrime hmon.isPrimitive hdeg_pos
  have HW := hF.isWeierstrassFactorizationAt
  have hfinH : Module.Finite ℤ_[p] H := HW.finite_quotient
  have hfreeH : Module.Free ℤ_[p] H := HW.free_quotient
  have hrankH : Module.finrank ℤ_[p] H = 2 := HW.finrank_quotient.trans hdeg
  obtain ⟨_, hmuH⟩ :=
    (Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero (M := H)).mp hfinH
  have hlamH : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] H = 2 := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hF hirr 1
    rwa [pow_one, one_mul, hdeg] at h1
  let mkF := Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})
  let t : H := mkF PowerSeries.X
  have hp_alg : algebraMap ℤ_[p] H (p : ℤ_[p]) = (p : H) := map_natCast (algebraMap ℤ_[p] H) p
  have ht2 : t ^ 2 = -(p : H) := by
    refine eq_neg_of_add_eq_zero_left ?_
    have hF_coe : (F : ℤ_[p]⟦X⟧) = PowerSeries.X ^ 2 + (p : ℤ_[p]⟦X⟧) := by
      dsimp only [F]
      rw [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C,
        map_natCast PowerSeries.C p]
    have hmk : mkF (PowerSeries.X ^ 2 + (p : ℤ_[p]⟦X⟧)) = 0 :=
      (congrArg mkF hF_coe).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    rwa [map_add, map_pow, map_natCast] at hmk
  have h1_add_p : ∀ w : H, IsUnit (1 + (p : H) * w) := by
    intro w
    obtain ⟨w₀, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hu0 : IsUnit (1 + (p : ℤ_[p]⟦X⟧) * w₀) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, map_one, map_natCast,
        ← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have hpc : (p : ℤ_[p]) * PowerSeries.constantCoeff w₀ ∈ maximalIdeal ℤ_[p] := by
        rw [PadicInt.maximalIdeal_eq_span_p, mul_comm]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      have h1 : (1 : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
        rw [show (1 : ℤ_[p]) = (1 + (p : ℤ_[p]) * PowerSeries.constantCoeff w₀) -
          (p : ℤ_[p]) * PowerSeries.constantCoeff w₀ by ring]
        exact (maximalIdeal ℤ_[p]).sub_mem hmem hpc
      exact (maximalIdeal.isMaximal ℤ_[p]).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hmap := hu0.map (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)}))
    rwa [map_add, map_one, map_mul, map_natCast] at hmap
  have hnorm0 : Associated
      (Algebra.norm ℤ_[p] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})
        (Iwasawa.omegaSeries p ℤ_[p] 0))) (p : ℤ_[p]) := by
    rw [Iwasawa.omegaSeries_def, HW.norm_mk_coe_eq_resultant, Iwasawa.omegaPoly_zero]
    have hr := Polynomial.resultant_X_pow_right F F.natDegree 1 le_rfl
    rw [hdeg, pow_one, mul_one, even_two.neg_one_pow, one_mul, pow_one] at hr
    change Associated (F.resultant Polynomial.X F.natDegree Polynomial.X.natDegree) (p : ℤ_[p])
    have hc0 : F.coeff 0 = (p : ℤ_[p]) := by simp [F]
    rw [Polynomial.natDegree_X, hdeg, hr, hc0]
  have hdvd_p2_ω1 : (p : H) ^ 2 ∣ (1 + t) ^ p - 1 - (p : H) * t := by
    have hexp : (1 + t) ^ p = ∑ j ∈ Finset.range (p + 1), (p.choose j : H) * t ^ j := by
      rw [add_comm 1 t, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    have hrange : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range (by omega)
    have hsum1 : ∑ j ∈ Finset.range p, (p.choose (j + 1) : H) * t ^ (j + 1) =
        (∑ k ∈ Finset.range (p - 1), (p.choose (k + 2) : H) * t ^ (k + 2)) + (p : H) * t := by
      rw [hrange, Finset.sum_range_succ', Nat.choose_one_right, pow_one]
    rw [hexp, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      hsum1]
    have hring : ((∑ k ∈ Finset.range (p - 1), (p.choose (k + 2) : H) * t ^ (k + 2)) +
        (p : H) * t + 1) - 1 - (p : H) * t =
        ∑ k ∈ Finset.range (p - 1), (p.choose (k + 2) : H) * t ^ (k + 2) := by ring
    rw [hring]
    refine Finset.dvd_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    by_cases hkp : k + 2 < p
    · have hd1 : (p : H) ∣ (p.choose (k + 2) : H) :=
        Nat.cast_dvd_cast (Nat.Prime.dvd_choose_self hp_inst.out (by omega) hkp)
      have hd2 : (p : H) ∣ t ^ (k + 2) := by
        rw [pow_add t k 2, mul_comm (t ^ k), ht2]
        exact ⟨-t ^ k, by ring⟩
      rw [sq (p : H)]
      exact mul_dvd_mul hd1 hd2
    · have hchoose1 : p.choose (k + 2) = 1 := by
        rw [show k + 2 = p by omega, Nat.choose_self]
      have htp : t ^ (k + 2) = (t ^ 2) ^ 2 * t ^ (k - 2) := by
        rw [← pow_mul, ← pow_add, show 2 * 2 + (k - 2) = k + 2 by omega]
      rw [hchoose1, Nat.cast_one, one_mul, htp, ht2]
      exact ⟨t ^ (k - 2), by ring⟩
  obtain ⟨w₁, hw₁⟩ := hdvd_p2_ω1
  have hω1_fac : (1 + t) ^ p - 1 = (p : H) * t * (1 - t * w₁) := by
    have hp_neg_t2 : (p : H) = -t ^ 2 := by linear_combination ht2
    calc (1 + t) ^ p - 1
        = (p : H) * t + ((1 + t) ^ p - 1 - (p : H) * t) := by ring
      _ = (p : H) * t + (p : H) * (p : H) * w₁ := by
          rw [hw₁]
          ring
      _ = (p : H) * t * (1 - t * w₁) := by
          nth_rw 3 [hp_neg_t2]
          ring
  have hu_tw1 : IsUnit (1 - t * w₁) := by
    have hmul_u : (1 - t * w₁) * (1 + t * w₁) = 1 + (p : H) * w₁ ^ 2 := by
      calc (1 - t * w₁) * (1 + t * w₁) = 1 - t ^ 2 * w₁ ^ 2 := by ring
        _ = 1 + (p : H) * w₁ ^ 2 := by
            rw [ht2]
            ring
    exact isUnit_of_mul_isUnit_left (hmul_u ▸ h1_add_p (w₁ ^ 2))
  have hnorm_t : Associated (Algebra.norm ℤ_[p] t) (p : ℤ_[p]) := by
    simpa only [Iwasawa.omegaSeries_zero] using hnorm0
  have hnorm1 : Associated
      (Algebra.norm ℤ_[p] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})
        (Iwasawa.omegaSeries p ℤ_[p] 1))) ((p : ℤ_[p]) ^ 3) := by
    have hmk1 : Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)}) (Iwasawa.omegaSeries p ℤ_[p] 1) =
        algebraMap ℤ_[p] H (p : ℤ_[p]) * t * (hu_tw1.unit : H) := by
      rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, pow_one, map_sub, map_pow, map_add,
        map_one, show Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)}) PowerSeries.X = t from rfl,
        hω1_fac, IsUnit.unit_spec, hp_alg]
    rw [hmk1, map_mul, map_mul, Algebra.norm_algebraMap, hrankH,
      show (p : ℤ_[p]) ^ 3 = (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) by ring]
    exact (associated_mul_unit_left _ _ (hu_tw1.unit.isUnit.map _)).trans
      ((Associated.refl ((p : ℤ_[p]) ^ 2)).mul_mul hnorm_t)
  have hp_odd : Odd p := hp_inst.out.odd_of_ne_two (by omega)
  have hstep_ge1 : ∀ k ≥ 1, Associated
      (Algebra.norm ℤ_[p] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})
        (((Polynomial.cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (Polynomial.X + 1) : ℤ_[p][X]) :
          ℤ_[p]⟦X⟧)))
      ((p : ℤ_[p]) ^ 2) := by
    intro k hk
    have hdvd_ξ : (p : H) ^ 2 ∣
        ((Polynomial.cyclotomic (p ^ (k + 1)) H).comp (Polynomial.X + 1)).eval t - (p : H) := by
      rcases eq_or_lt_of_le hk with rfl | hgt1
      · set z₁ : H := t * (1 - t * w₁)
        have hz₁ : (1 + t) ^ p = 1 + (p : H) * z₁ := by
          dsimp only [z₁]
          linear_combination hω1_fac
        have hlin_i : ∀ i : ℕ,
            (p : H) ^ 2 ∣ (1 + (p : H) * z₁) ^ i - 1 - (i : H) * (p : H) * z₁ := by
          intro i
          induction i with
          | zero => simp
          | succ i ihi =>
            have hid : (1 + (p : H) * z₁) ^ (i + 1) - 1 - ((i + 1 : ℕ) : H) * (p : H) * z₁ =
                ((1 + (p : H) * z₁) ^ i - 1 - (i : H) * (p : H) * z₁) * (1 + (p : H) * z₁) +
                  (p : H) ^ 2 * ((i : H) * z₁ ^ 2) := by
              push_cast
              ring
            rw [hid]
            exact dvd_add (ihi.mul_right _) (dvd_mul_right _ _)
        have hsum_ξ : ((Polynomial.cyclotomic (p ^ (1 + 1)) H).comp (Polynomial.X + 1)).eval t -
            (p : H) = ∑ i ∈ Finset.range p, ((1 + (p : H) * z₁) ^ i - 1) := by
          rw [Polynomial.cyclotomic_prime_pow_comp_X_add_one_eq_sum p 1, pow_one,
            ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_one]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_one, Polynomial.eval_X, mul_comm i p, pow_mul, hz₁]
        have h2dvd : 2 ∣ p - 1 := by
          obtain ⟨m, hm⟩ := hp_odd
          exact ⟨m, by omega⟩
        have hsum_id : (∑ i ∈ Finset.range p, (i : H)) * (p : H) * z₁ =
            (p : H) ^ 2 * (((p - 1) / 2 : ℕ) * z₁) := by
          have hnat : ∑ i ∈ Finset.range p, i = p * ((p - 1) / 2) := by
            rw [Finset.sum_range_id, Nat.mul_div_assoc p h2dvd]
          rw [← Nat.cast_sum, hnat, Nat.cast_mul]
          ring
        have hsplit : (∑ i ∈ Finset.range p, ((1 + (p : H) * z₁) ^ i - 1)) =
            (∑ i ∈ Finset.range p, ((1 + (p : H) * z₁) ^ i - 1 - (i : H) * (p : H) * z₁)) +
              (∑ i ∈ Finset.range p, (i : H)) * (p : H) * z₁ := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hsum_ξ, hsplit, hsum_id]
        exact dvd_add (Finset.dvd_sum fun i _ ↦ hlin_i i) (dvd_mul_right _ _)
      · have hdvd_tp : (p : H) ∣ t ^ p ^ 1 := by
          rw [pow_one]
          have h1 : (p : H) ∣ t ^ 2 := ⟨-1, by linear_combination ht2⟩
          exact h1.trans (pow_dvd_pow t (by omega))
        exact Polynomial.sq_dvd_eval_cyclotomic_prime_pow_comp_X_add_one_sub p hdvd_tp hgt1
    obtain ⟨cH, hcH⟩ := hdvd_ξ
    have hmk_ξ : Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})
        (((Polynomial.cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (Polynomial.X + 1) : ℤ_[p][X]) :
          ℤ_[p]⟦X⟧) = ((Polynomial.cyclotomic (p ^ (k + 1)) H).comp (Polynomial.X + 1)).eval t := by
      have h1 := PowerSeries.algHom_coe_eq_aeval
        (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {(F : ℤ_[p]⟦X⟧)}))
        ((Polynomial.cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (Polynomial.X + 1))
      rwa [Ideal.Quotient.mkₐ_eq_mk, show Ideal.Quotient.mk _ PowerSeries.X = t from rfl,
        Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_comp,
        Polynomial.map_cyclotomic, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one] at h1
    have hu_c : IsUnit (1 + (p : H) * cH) := h1_add_p cH
    have hfac_ξ : ((Polynomial.cyclotomic (p ^ (k + 1)) H).comp (Polynomial.X + 1)).eval t =
        algebraMap ℤ_[p] H (p : ℤ_[p]) * (hu_c.unit : H) := by
      rw [IsUnit.unit_spec, hp_alg]
      linear_combination hcH
    rw [hmk_ξ, hfac_ξ, map_mul, Algebra.norm_algebraMap, hrankH]
    exact associated_mul_unit_left _ _ (hu_c.unit.isUnit.map _)
  have hnorm_n : ∀ n : ℕ, Associated
      (Algebra.norm ℤ_[p] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})
        (Iwasawa.omegaSeries p ℤ_[p] n))) ((p : ℤ_[p]) ^ (2 * n + 1)) := by
    intro n
    rcases n with _ | m
    · simpa using hnorm0
    · induction m with
      | zero => simpa using hnorm1
      | succ k ih =>
        rw [Iwasawa.omegaSeries_succ p ℤ_[p] (k + 1), map_mul, map_mul,
          show 2 * (k + 1 + 1) + 1 = 2 + (2 * (k + 1) + 1) by omega,
          pow_add (p : ℤ_[p]) 2 (2 * (k + 1) + 1)]
        exact (hstep_ge1 (k + 1) (Nat.le_add_left 1 k)).mul_mul ih
  have hmu_prod : TauCeti.Iwasawa.muInvariant ℤ_[p] (V × H) = 1 := by
    rw [TauCeti.Iwasawa.muInvariant_prod, hmuV, hmuH, add_zero]
  have hlam_prod : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (V × H) = 2 := by
    rw [TauCeti.Iwasawa.lambdaInvariant_prod, hlamV, hlamH, zero_add]
  refine ⟨hmu_prod, hlam_prod, fun n ↦ ?_⟩
  have hp_ne : (p : ℤ_[p]) ^ (2 * n + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_inst.out.ne_zero)
  have hδn_ne : Algebra.norm ℤ_[p]
      (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)}) (Iwasawa.omegaSeries p ℤ_[p] n)) ≠ 0 :=
    (hnorm_n n).ne_zero_iff.mpr hp_ne
  have hH_fin : Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) H) :=
    (HW.finite_quotSMulTop_iff _).mpr hδn_ne
  have hH_card : Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) H) = p ^ (2 * n + 1) := by
    rw [HW.natCard_quotSMulTop hδn_ne, Ideal.span_singleton_eq_span_singleton.mpr (hnorm_n n),
      ← Ideal.span_singleton_pow, ← PadicInt.maximalIdeal_eq_span_p,
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
      PadicInt.card_residueField]
  obtain ⟨hV_fin, hV_card, _⟩ := hV_all n
  let r_n := Iwasawa.omegaSeries p ℤ_[p] n
  let eProd : QuotSMulTop r_n (V × H) ≃ₗ[ℤ_[p]⟦X⟧] QuotSMulTop r_n V × QuotSMulTop r_n H :=
    QuotSMulTop.equivQuotTensor r_n (V × H) ≪≫ₗ
      TensorProduct.prodRight ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {r_n}) V H ≪≫ₗ
      (QuotSMulTop.equivQuotTensor r_n V).symm.prodCongr
        (QuotSMulTop.equivQuotTensor r_n H).symm
  have hVH_card : Nat.card (QuotSMulTop r_n (V × H)) = p ^ (p ^ n + 2 * n + 1) := by
    rw [Nat.card_congr eProd.toEquiv, Nat.card_prod]
    change Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) V) *
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) H) = _
    rw [hV_card, hH_card, ← pow_add, add_assoc]
  exact ⟨Finite.of_equiv _ eProd.symm.toEquiv, hVH_card,
    by rw [hVH_card, Nat.padicValNat_def, multiplicity_base_pow hp_inst.out.one_lt]⟩

/-- **Sharpness Counterexample (Nonempty exceptional twist set hitting a cyclotomic zero).**
For $F(X) = (1 + X) - 4 \in \mathbb{Z}_3[X]$ and $u = 4$, untwisted $M = \mathbb{Z}_3\llbracket X
\rrbracket / (F)$ has finite coinvariants of order $3^{n + 1}$, yet $F^{[4]}(X) = X$ makes
$\mathbb{Z}_3\llbracket X \rrbracket / (\tau_4(F), \omega_{3, n}) \simeq
M^{(u, -1)} / \omega_{3, n} M^{(u, -1)}$ infinite for all $n \ge 0$. -/
theorem padicInt3_exceptional_twist_infinite_counterexample :
    let F : ℤ_[3][X] := (1 + Polynomial.X) - Polynomial.C (4 : ℤ_[3])
    let M := ℤ_[3]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[3]⟦X⟧)}
    let u := padicPrincipalUnitOneAddPow 3 le_rfl
    (∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) M) ∧
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) M) = 3 ^ (n + 1)) ∧
    twistDistinguishedPoly u.1 F = Polynomial.X ∧
    Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] 0)
      (ℤ_[3]⟦X⟧ ⧸ Ideal.span {twistAlgEquiv u (F : ℤ_[3]⟦X⟧)})) ∧
    ∀ n : ℕ,
      Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u (-1) M)) ∧
      ¬ Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u (-1) M)) := by
  intro F M u
  have hFeq : F = Polynomial.X - Polynomial.C (3 : ℤ_[3]) := by
    dsimp only [F]
    simp only [map_ofNat]
    ring
  obtain ⟨_, _, _, _, hhor⟩ := Iwasawa.padicInt_horizontal_growth_witness 3 (by decide)
  have huntwist : ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) M) ∧
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) M) = 3 ^ (n + 1) := fun n ↦ by
    obtain ⟨hf, hc, _⟩ := hhor n
    dsimp only [M]
    rw [hFeq]
    exact ⟨hf, hc⟩
  have hu_val : (u.1 : ℤ_[3]) = 4 := by
    change (((padicPrincipalUnitOneAddPow 3 le_rfl).1 : ℤ_[3]ˣ) : ℤ_[3]) = 4
    rw [val_padicPrincipalUnitOneAddPow]
    norm_num
  have hshift : twistDistinguishedPoly u.1 F = Polynomial.X := by
    rw [hFeq, twistDistinguishedPoly_def, Polynomial.natDegree_X_sub_C, pow_one,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, hu_val]
    have h4sub : (4 : ℤ_[3]) - 1 = 3 := by norm_num
    rw [h4sub, add_sub_cancel_left, ← mul_assoc, ← Polynomial.C_mul,
      show ((u.1⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * 4 = 1 by rw [← hu_val, Units.inv_mul],
      Polynomial.C_1, one_mul]
  obtain ⟨_, _, _, _, haug, _⟩ := Iwasawa.padicInt_augmentation_nu_growth_witness 3
  have hspan_tw : Ideal.span {twistAlgEquiv u (F : ℤ_[3]⟦X⟧)} =
      Ideal.span {((Polynomial.X : ℤ_[3][X]) : ℤ_[3]⟦X⟧)} := by
    rw [← span_twistDistinguishedPoly u F, hshift]
  let eqvX := fun n : ℕ ↦ QuotSMulTop.congr (Iwasawa.omegaSeries 3 ℤ_[3] n)
    (Submodule.quotEquivOfEq _ _ hspan_tw)
  have hinf0 : Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] 0)
      (ℤ_[3]⟦X⟧ ⧸ Ideal.span {twistAlgEquiv u (F : ℤ_[3]⟦X⟧)})) := by
    have h0 := (haug 0).1
    exact Infinite.of_injective (eqvX 0).symm (eqvX 0).symm.injective
  refine ⟨huntwist, hshift, hinf0, fun n ↦ ?_⟩
  let eqvM := quotSMulTopTateTwistQuotientSpanEquiv 3 u (-1) (F : ℤ_[3]⟦X⟧) n ≪≫ₗ
    QuotSMulTop.congr (Iwasawa.omegaSeries 3 ℤ_[3] n)
      (Submodule.quotEquivOfEq _ _ (by rw [neg_neg, zpow_one])) ≪≫ₗ
    eqvX n
  have hinf_n : Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n)
      (TateTwistModule u (-1) M)) := by
    have hn_inf := (haug n).1
    exact Infinite.of_injective eqvM.symm eqvM.symm.injective
  exact ⟨hinf_n, not_finite_iff_infinite.mpr hinf_n⟩

end ConcreteWitnessesAndSharpness

end EtaleCohomology.TowerDescent
