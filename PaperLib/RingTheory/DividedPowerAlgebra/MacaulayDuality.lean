module

public import PaperLib.RingTheory.Artinian.GorensteinSocle
public import PaperLib.RingTheory.DividedPowerAlgebra.Contraction
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Macaulay Inverse System Correspondence and Artinian Gorenstein Duality

Kronecker duality between homogeneous polynomials and divided powers, Macaulay's inverse system
Galois correspondence for homogeneous ideals and contraction-stable graded submodules, and Artinian
Gorenstein duality for homogeneous form annihilators (Iarrobino–Kanev, Appendix A).

## Main declarations

- `DividedPowerAlgebra.homogeneousContractPairing`,
  `DividedPowerAlgebra.homogeneousContractDualEquiv`,
  `DividedPowerAlgebra.inverseSystemHomogeneousDualEquiv`,
  `DividedPowerAlgebra.finrank_quotientPiece_eq_finrank_inverseSystem`,
  `DividedPowerAlgebra.annihilatorIdeal_inverseSystem`,
  `DividedPowerAlgebra.inverseSystem_annihilatorIdeal`,
  `DividedPowerAlgebra.finiteDimensional_quotient_iff`: Kronecker and Macaulay correspondence.
- `DividedPowerAlgebra.quotientPieceFormAnnihilatorEquiv`,
  `DividedPowerAlgebra.finrank_quotientPiece_formAnnihilator_eq_span`,
  `DividedPowerAlgebra.quotientPieceFormAnnihilatorTopEquiv`,
  `DividedPowerAlgebra.formAnnihilatorPairingEquiv`,
  `DividedPowerAlgebra.finrank_quotientPiece_formAnnihilator_symm`,
  `DividedPowerAlgebra.socle_quotient_formAnnihilator`,
  `DividedPowerAlgebra.isGorensteinArtin_quotient_formAnnihilator`,
  `DividedPowerAlgebra.exists_eq_formAnnihilator_of_finrank_socle_eq_one`,
  `DividedPowerAlgebra.formAnnihilator_eq_iff_exists_units_smul`: Artinian Gorenstein duality.
-/

public section
open Module
namespace DividedPowerAlgebra

section KroneckerAndMacaulay
section Pairing
variable {σ R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private lemma eq_zero_of_degree_eq_zero {α : σ →₀ ℕ} (hα : α.degree = 0) : α = 0 := by
  classical
  by_contra h; obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h
  have hle : α i ≤ α.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi); omega

/-- Degree-`t` contraction pairing between homogeneous polynomials and divided power elements. -/
@[expose] noncomputable def homogeneousContractPairing (b : Module.Basis σ R M) (t : ℕ) :
    MvPolynomial.homogeneousSubmodule σ R t →ₗ[R]
      homogeneousSubmodule (R := R) (M := M) t →ₗ[R] R :=
  LinearMap.mk₂ R (fun f F ↦ augmentation R M (mvContract b.coord f.1 F.1))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

theorem homogeneousContractPairing_def (b : Module.Basis σ R M) (t : ℕ) :
    homogeneousContractPairing b t = LinearMap.mk₂ R
      (fun f F ↦ augmentation R M (mvContract b.coord f.1 F.1))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := rfl

@[simp, grind =] theorem homogeneousContractPairing_apply (b : Module.Basis σ R M) (t : ℕ)
    (f : MvPolynomial.homogeneousSubmodule σ R t) (F : homogeneousSubmodule (R := R) (M := M) t) :
    homogeneousContractPairing b t f F = augmentation R M (mvContract b.coord f.1 F.1) := rfl

/-- Exact Kronecker duality between `TauCeti.homogeneousMonomialBasis t` and
`DividedPowerAlgebra.homogeneousBasis b t`. -/
theorem homogeneousContractPairing_monomialBasis_homogeneousBasis [DecidableEq σ]
    (b : Module.Basis σ R M) (t : ℕ) (α β : {s : σ →₀ ℕ // s.degree = t}) :
    homogeneousContractPairing b t (TauCeti.homogeneousMonomialBasis t α)
        (homogeneousBasis b t β) = if α = β then 1 else 0 := by
  rw [homogeneousContractPairing_apply, TauCeti.coe_homogeneousMonomialBasis,
    coe_homogeneousBasis_apply, mvContract_monomial_dpMonomial]
  by_cases hαβ : α = β
  · subst hαβ; simp
  · have hnot : ¬ α.1 ≤ β.1 := fun hle ↦ hαβ <| Subtype.ext <| by
      have hdeg : (β.1 - α.1).degree + α.1.degree = β.1.degree := by
        rw [← map_add Finsupp.degree, tsub_add_cancel_of_le hle]
      have hsub0 : (β.1 - α.1).degree = 0 := by rw [α.2, β.2] at hdeg; omega
      rw [← tsub_add_cancel_of_le hle, eq_zero_of_degree_eq_zero hsub0, zero_add]
    simp only [hαβ, hnot, ↓reduceIte, map_zero]

/-- Characteristic-free degree-`t` duality equivalence
`Γ^t_R(M) ≃ₗ[R] (R[X_σ]_t)*` for a finite basis `b`. -/
@[expose] noncomputable def homogeneousContractDualEquiv [Finite σ] (b : Module.Basis σ R M)
    (t : ℕ) : homogeneousSubmodule (R := R) (M := M) t ≃ₗ[R]
      Module.Dual R (MvPolynomial.homogeneousSubmodule σ R t) := by
  classical
  let _ : Finite {s : σ →₀ ℕ // s.degree = t} := (Finsupp.finite_of_degree_eq t).to_subtype
  let _ : Fintype {s : σ →₀ ℕ // s.degree = t} := Fintype.ofFinite _
  let B₁ := homogeneousBasis b t; let B₂ := TauCeti.homogeneousMonomialBasis (σ := σ) (R := R) t
  let L := (homogeneousContractPairing b t).flip
  have hL : ∀ β, L (B₁ β) = B₂.dualBasis β := fun β ↦ B₂.ext fun α ↦ by
    change homogeneousContractPairing b t (B₂ α) (B₁ β) = B₂.dualBasis β (B₂ α)
    rw [homogeneousContractPairing_monomialBasis_homogeneousBasis,
      Module.Basis.dualBasis_apply_self, eq_comm]
  exact LinearEquiv.ofLinearMap L (B₂.dualBasis.constr R B₁)
    (B₂.dualBasis.ext fun β ↦ by simp [hL]) (B₁.ext fun β ↦ by simp [hL])

@[simp, grind =] theorem homogeneousContractDualEquiv_apply [Finite σ] (b : Module.Basis σ R M)
    (t : ℕ) (F : homogeneousSubmodule (R := R) (M := M) t)
    (f : MvPolynomial.homogeneousSubmodule σ R t) :
    homogeneousContractDualEquiv b t F f = augmentation R M (mvContract b.coord f.1 F.1) := rfl

/-- Nondegeneracy of the degree-`t` contraction pairing on `homogeneousSubmodule t`. -/
theorem eq_zero_of_forall_homogeneousContractPairing_eq_zero [Finite σ]
    (b : Module.Basis σ R M) {t : ℕ} {F : DividedPowerAlgebra R M}
    (hF : F ∈ homogeneousSubmodule (R := R) (M := M) t)
    (hpair : ∀ f ∈ MvPolynomial.homogeneousSubmodule σ R t,
      augmentation R M (mvContract b.coord f F) = 0) : F = 0 := by
  have h0 : homogeneousContractDualEquiv b t ⟨F, hF⟩ = 0 := by ext ⟨f, hf⟩; exact hpair f hf
  exact congrArg Subtype.val ((homogeneousContractDualEquiv b t).map_eq_zero_iff.mp h0)

private lemma eq_zero_iff_augmentation_eq_zero_of_mem_zero {z : DividedPowerAlgebra R M}
    (hz : z ∈ homogeneousSubmodule (R := R) (M := M) 0) : z = 0 ↔ augmentation R M z = 0 := by
  have hdec := coe_decompose_apply_zero z; rw [DirectSum.decompose_of_mem_same _ hz] at hdec
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ by rw [hdec, h, map_zero]⟩

end Pairing

section HomogeneousMacaulay
variable {σ K M : Type*} [Field K] [AddCommGroup M] [Module K M] (b : Module.Basis σ K M)

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma range_mkₐ_comp_subtype (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    LinearMap.range ((Ideal.Quotient.mkₐ K I).toLinearMap.comp
        (MvPolynomial.homogeneousSubmodule σ K t).subtype) =
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I t := by
  rw [TauCeti.GradedAlgebra.quotientPiece_def, LinearMap.range_comp, Submodule.range_subtype]

private lemma finiteDimensional_quotientPiece [Finite σ] (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    FiniteDimensional K
      (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I t) := by
  rw [TauCeti.GradedAlgebra.quotientPiece_def]; exact Module.Finite.map _ _

private noncomputable def quotKerEquiv_of_ker_eq {B : Type*} [AddCommGroup B] [Module K B]
    (I : Ideal (MvPolynomial σ K)) (t : ℕ)
    (φ : MvPolynomial.homogeneousSubmodule σ K t →ₗ[K] B) {S : Submodule K B}
    (hker : LinearMap.ker ((Ideal.Quotient.mkₐ K I).toLinearMap.comp
      (MvPolynomial.homogeneousSubmodule σ K t).subtype) = LinearMap.ker φ)
    (hrange : LinearMap.range φ = S) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I t ≃ₗ[K] S :=
  (LinearEquiv.ofEq _ _ (range_mkₐ_comp_subtype I t).symm).trans
    ((((Ideal.Quotient.mkₐ K I).toLinearMap.comp
        (MvPolynomial.homogeneousSubmodule σ K t).subtype).quotKerEquivRange).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans
        (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))))

private lemma mem_inverseSystem_of_homogeneous_of_pairing [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) {t : ℕ}
    {F : DividedPowerAlgebra K M} (hF : F ∈ homogeneousSubmodule (R := K) (M := M) t)
    (hpair : ∀ f ∈ MvPolynomial.homogeneousSubmodule σ K t, f ∈ I →
      augmentation K M (mvContract b.coord f F) = 0) : F ∈ inverseSystem b I := by
  rw [mem_inverseSystem_iff]; intro g hg
  rw [← MvPolynomial.sum_homogeneousComponent g, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hn_mem := MvPolynomial.homogeneousComponent_mem (σ := σ) (R := K) n g
  have hn_I := MvPolynomial.homogeneousComponent_mem_of_mem hI hg n
  rcases lt_trichotomy n t with hnt | rfl | htn
  · refine eq_zero_of_forall_homogeneousContractPairing_eq_zero b
      (mvContract_mem_homogeneousSubmodule b.coord hn_mem hF hnt.le) fun h hh ↦ ?_
    rw [← mvContract_mul]
    have hmul := MvPolynomial.homogeneousSubmodule_mul (t - n) n (Submodule.mul_mem_mul hh hn_mem)
    rw [Nat.sub_add_cancel hnt.le] at hmul; exact hpair _ hmul (I.mul_mem_left h hn_I)
  · exact (eq_zero_iff_augmentation_eq_zero_of_mem_zero
      (by simpa using mvContract_mem_homogeneousSubmodule b.coord hn_mem hF le_rfl)).mpr
      (hpair _ hn_mem hn_I)
  · exact mvContract_eq_zero_of_lt b.coord hn_mem hF htn

private lemma homogeneousContractDualEquiv_symm_pairing [Finite σ] (t : ℕ)
    (φ : Module.Dual K (MvPolynomial.homogeneousSubmodule σ K t))
    (g : MvPolynomial σ K) (hg : g ∈ MvPolynomial.homogeneousSubmodule σ K t) :
    augmentation K M (mvContract b.coord g ((homogeneousContractDualEquiv b t).symm φ).1) =
      φ ⟨g, hg⟩ := by
  have heq := DFunLike.congr_fun ((homogeneousContractDualEquiv b t).apply_symm_apply φ) ⟨g, hg⟩
  rwa [homogeneousContractDualEquiv_apply] at heq

/-- For a homogeneous ideal `I`, the degree-`t` piece of `inverseSystem b I` is canonically
`K`-linearly isomorphic to `Dual K (quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I t)`. -/
noncomputable def inverseSystemHomogeneousDualEquiv [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) (t : ℕ) :
    ↥(inverseSystem b I ⊓ homogeneousSubmodule (R := K) (M := M) t) ≃ₗ[K]
      Module.Dual K
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I t) := by
  let H := MvPolynomial.homogeneousSubmodule σ K t
  let qMap : H →ₗ[K] MvPolynomial σ K ⧸ I := (Ideal.Quotient.mkₐ K I).toLinearMap.comp H.subtype
  let eQuot := qMap.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (range_mkₐ_comp_subtype I t))
  let toAnn : ↥(inverseSystem b I ⊓ homogeneousSubmodule (R := K) (M := M) t) →ₗ[K]
      ↥(LinearMap.ker qMap).dualAnnihilator :=
    (((homogeneousContractDualEquiv b t).toLinearMap.comp
      (Submodule.inclusion inf_le_right)).codRestrict (LinearMap.ker qMap).dualAnnihilator)
      fun F ↦ (Submodule.mem_dualAnnihilator _).mpr fun f hf ↦ by
        have hfI : f.1 ∈ I := by
          simpa [qMap, LinearMap.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using hf
        rw [LinearMap.comp_apply, Submodule.inclusion_apply, LinearEquiv.coe_coe,
          homogeneousContractDualEquiv_apply, (mem_inverseSystem_iff b).mp F.2.1 f.1 hfI, map_zero]
  refine (LinearEquiv.ofBijective toAnn ⟨fun x y hxy ↦ ?_, fun φ ↦ ?_⟩).trans
    ((Submodule.dualQuotEquivDualAnnihilator (LinearMap.ker qMap)).symm.trans eQuot.symm.dualMap)
  · exact Submodule.inclusion_injective inf_le_right
      ((homogeneousContractDualEquiv b t).injective (congrArg Subtype.val hxy))
  · refine ⟨⟨((homogeneousContractDualEquiv b t).symm φ.1).1,
      ⟨mem_inverseSystem_of_homogeneous_of_pairing b hI
          ((homogeneousContractDualEquiv b t).symm φ.1).2 fun f hf hfI ↦ ?_,
       ((homogeneousContractDualEquiv b t).symm φ.1).2⟩⟩, Subtype.ext ?_⟩
    · rw [homogeneousContractDualEquiv_symm_pairing b t φ.1 f hf]
      exact (Submodule.mem_dualAnnihilator _).mp φ.2 ⟨f, hf⟩
        (by simpa [qMap, LinearMap.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using hfI)
    · exact (homogeneousContractDualEquiv b t).apply_symm_apply φ.1

/-- **Hilbert function equality**:
`finrank K (quotientPiece ... I t) = finrank K (inverseSystem b I ⊓ homogeneousSubmodule t)`. -/
theorem finrank_quotientPiece_eq_finrank_inverseSystem [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) (t : ℕ) :
    Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I t) =
      Module.finrank K ↥(inverseSystem b I ⊓ homogeneousSubmodule (R := K) (M := M) t) :=
  Subspace.dual_finrank_eq.symm.trans (inverseSystemHomogeneousDualEquiv b hI t).finrank_eq.symm

/-- **Macaulay double-annihilator theorem on ideals**:
`annihilatorIdeal b (inverseSystem b I) = I`. -/
theorem annihilatorIdeal_inverseSystem [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) :
    annihilatorIdeal b (inverseSystem b I) = I := by
  refine le_antisymm (fun f hf ↦ ?_) ((inverseSystem_le_iff_le_annihilatorIdeal b).mp le_rfl)
  rw [MvPolynomial.mem_iff_homogeneousComponent_mem hI]; intro t
  have hcomp_ann := MvPolynomial.homogeneousComponent_mem_of_mem
    (isHomogeneous_annihilatorIdeal b fun s _ hF ↦ isHomogeneous_inverseSystem b hI s hF) hf t
  let H := MvPolynomial.homogeneousSubmodule σ K t
  let It : Submodule K H := (I.restrictScalars K).comap H.subtype
  have hmem : (⟨MvPolynomial.homogeneousComponent t f,
      MvPolynomial.homogeneousComponent_mem t f⟩ : H) ∈ It.dualAnnihilator.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]; intro φ hφ
    let F := (homogeneousContractDualEquiv b t).symm φ
    have hF_inv : F.1 ∈ inverseSystem b I :=
      mem_inverseSystem_of_homogeneous_of_pairing b hI F.2 fun g hg hgI ↦ by
        rw [homogeneousContractDualEquiv_symm_pairing b t φ g hg]
        exact (Submodule.mem_dualAnnihilator _).mp hφ ⟨g, hg⟩ hgI
    rw [← homogeneousContractDualEquiv_symm_pairing b t φ (MvPolynomial.homogeneousComponent t f)
      (MvPolynomial.homogeneousComponent_mem t f),
      (mem_annihilatorIdeal_iff b).mp hcomp_ann F.1 hF_inv, map_zero]
  rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hmem

/-- **Macaulay double-annihilator theorem on submodules**:
`inverseSystem b (annihilatorIdeal b N) = N` for homogeneous contraction-stable `N`. -/
theorem inverseSystem_annihilatorIdeal [Finite σ] {N : Submodule K (DividedPowerAlgebra K M)}
    (hN_hom : ∀ t : ℕ, ∀ F ∈ N, (homogeneousProj K M t F : DividedPowerAlgebra K M) ∈ N)
    (hN_stable : ∀ g : MvPolynomial σ K, ∀ F ∈ N, mvContract b.coord g F ∈ N) :
    inverseSystem b (annihilatorIdeal b N) = N := by
  classical
  refine le_antisymm (fun F hF ↦ ?_) ((inverseSystem_le_iff_le_annihilatorIdeal b).mpr le_rfl)
  conv_rhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (R := K) (M := M)) F]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  let Ft := DirectSum.decompose (homogeneousSubmodule (R := K) (M := M)) F t
  have hFt_inv : Ft.1 ∈ inverseSystem b (annihilatorIdeal b N) :=
    by simpa [homogeneousProj_apply] using
      isHomogeneous_inverseSystem b (isHomogeneous_annihilatorIdeal b hN_hom) t hF
  let Ht := homogeneousSubmodule (R := K) (M := M) t; let Nt : Submodule K Ht := N.comap Ht.subtype
  have hFt_coann : Ft ∈ Nt.dualAnnihilator.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]; intro φ hφ
    let f := (Module.evalEquiv K (MvPolynomial.homogeneousSubmodule σ K t)).symm
      ((homogeneousContractDualEquiv b t).symm.dualMap φ)
    have hf_eval : ∀ G : Ht, augmentation K M (mvContract b.coord f.1 G.1) = φ G := fun G ↦ by
      change homogeneousContractDualEquiv b t G f = φ G; rw [Module.apply_evalEquiv_symm_apply]
      exact congrArg φ ((homogeneousContractDualEquiv b t).symm_apply_apply G)
    have hf_ann : f.1 ∈ annihilatorIdeal b N := (mem_annihilatorIdeal_iff b).mpr fun G hG ↦ by
      rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (R := K) (M := M)) G, map_sum]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      let Gd := DirectSum.decompose (homogeneousSubmodule (R := K) (M := M)) G d
      have hGd_N : Gd.1 ∈ N := by simpa [homogeneousProj_apply] using hN_hom d G hG
      rcases lt_trichotomy d t with hdt | rfl | htd
      · exact mvContract_eq_zero_of_lt b.coord f.2 Gd.2 hdt
      · rw [eq_zero_iff_augmentation_eq_zero_of_mem_zero
          (by simpa using mvContract_mem_homogeneousSubmodule b.coord f.2 Gd.2 le_rfl), hf_eval Gd]
        exact (Submodule.mem_dualAnnihilator _).mp hφ Gd hGd_N
      · refine eq_zero_of_forall_homogeneousContractPairing_eq_zero b
          (mvContract_mem_homogeneousSubmodule b.coord f.2 Gd.2 htd.le) fun g hg ↦ ?_
        rw [← mvContract_mul, mul_comm, mvContract_mul]
        let Y : Ht := ⟨mvContract b.coord g Gd.1, by
          simpa [Nat.sub_sub_self htd.le] using
            mvContract_mem_homogeneousSubmodule b.coord hg Gd.2 (Nat.sub_le d t)⟩
        rw [hf_eval Y]; exact (Submodule.mem_dualAnnihilator _).mp hφ Y (hN_stable g Gd.1 hGd_N)
    rw [← hf_eval Ft, (mem_inverseSystem_iff b).mp hFt_inv f.1 hf_ann, map_zero]
  rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hFt_coann

private lemma vanish_of_finiteDimensional {V : Type*} [AddCommGroup V] [Module K V]
    (P : ℕ → Submodule K V) [DirectSum.Decomposition P] {W : Submodule K V}
    (hfin : FiniteDimensional K W) : ∃ N : ℕ, ∀ t ≥ N, W ⊓ P t = ⊥ := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := K) (M := W)
  let N := (Finset.univ.sup fun i : Fin n ↦
    (DirectSum.decompose P (s i : V)).support.sup (fun d : ℕ ↦ d)) + 1
  refine ⟨N, fun t ht ↦ (Submodule.eq_bot_iff _).mpr fun x ⟨hxW, hxP⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (by rw [hs]; trivial : (⟨x, hxW⟩ : W) ∈ Submodule.span K (Set.range s))
  have hcomp : (DirectSum.decompose P x t : V) = 0 := by
    rw [show x = ∑ i, c i • (s i : V) by simpa using congrArg Subtype.val hc.symm,
      DirectSum.decompose_sum, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]
    have hnt : t ∉ (DirectSum.decompose P (s i : V)).support := fun hm ↦ by
      have := Finset.le_sup (f := fun d : ℕ ↦ d) hm
      have := Finset.le_sup (f := fun j : Fin n ↦
        (DirectSum.decompose P (s j : V)).support.sup (fun d : ℕ ↦ d)) (Finset.mem_univ i)
      dsimp only [N] at ht; omega
    rw [DFinsupp.notMem_support_iff.mp hnt, ZeroMemClass.coe_zero, smul_zero]
  rwa [DirectSum.decompose_of_mem_same _ hxP] at hcomp

private lemma vanish_quotientGrading_of_finiteDimensional
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ K))
    (hfin : FiniteDimensional K (MvPolynomial σ K ⧸ J.toIdeal)) :
    ∃ N : ℕ, ∀ t ≥ N, J.quotientGrading t = ⊥ := by
  obtain ⟨N, hN⟩ := vanish_of_finiteDimensional J.quotientGrading
    (W := (⊤ : Submodule K (MvPolynomial σ K ⧸ J.toIdeal))) inferInstance
  exact ⟨N, fun t ht ↦ by simpa using hN t ht⟩

private lemma finiteDimensional_quotient_of_bounded [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) {d : ℕ}
    (hbound : ∀ t, d < t →
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I t = ⊥) :
    FiniteDimensional K (MvPolynomial σ K ⧸ I) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ K
  have : ∀ t, FiniteDimensional K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I t) :=
    fun t ↦ finiteDimensional_quotientPiece I t
  have htop : (Finset.range (d + 1)).sup (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) = ⊤ := by
    rw [Finset.sup_eq_iSup,
      ← (TauCeti.GradedAlgebra.isInternal_quotientPiece 𝒜 I hI).submodule_iSup_eq_top]
    refine le_antisymm (iSup₂_le fun t _ ↦ le_iSup _ t) (iSup_le fun t ↦ ?_)
    by_cases ht : t < d + 1
    · exact le_biSup _ (Finset.mem_range.mpr ht)
    · rw [hbound t (by omega)]; exact bot_le
  exact Module.Finite.equiv (LinearEquiv.ofTop _ htop)

/-- A homogeneous quotient `MvPolynomial σ K ⧸ I` is finite-dimensional over `K` if and only if
its Macaulay inverse system `inverseSystem b I` is finite-dimensional over `K`. -/
theorem finiteDimensional_quotient_iff [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) :
    FiniteDimensional K (MvPolynomial σ K ⧸ I) ↔ FiniteDimensional K (inverseSystem b I) := by
  classical
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
  · obtain ⟨N, hN⟩ := vanish_quotientGrading_of_finiteDimensional ⟨I, hI⟩ hfin
    let S := (Finset.range N).sup fun t ↦
      inverseSystem b I ⊓ homogeneousSubmodule (R := K) (M := M) t
    have : Module.Free K M := Module.Free.of_basis b
    have : Module.Finite K M := Module.Finite.of_basis b
    have : ∀ t, FiniteDimensional K
        ↥(inverseSystem b I ⊓ homogeneousSubmodule (R := K) (M := M) t) := fun t ↦
      Module.Finite.of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective inf_le_right)
    have hle : inverseSystem b I ≤ S := fun F hF ↦ by
      rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (R := K) (M := M)) F]
      refine Submodule.sum_mem _ fun t _ ↦ ?_
      have ht_mem : ((DirectSum.decompose (homogeneousSubmodule (R := K) (M := M)) F t :
          homogeneousSubmodule (R := K) (M := M) t) : DividedPowerAlgebra K M) ∈
          inverseSystem b I ⊓ homogeneousSubmodule (R := K) (M := M) t :=
        ⟨by simpa [homogeneousProj_apply] using isHomogeneous_inverseSystem b hI t hF,
          (DirectSum.decompose _ F t).2⟩
      by_cases ht : t < N
      · exact (Finset.le_sup (f := fun k ↦ inverseSystem b I ⊓
          homogeneousSubmodule (R := K) (M := M) k) (Finset.mem_range.mpr ht)) ht_mem
      · have h0 : inverseSystem b I ⊓ homogeneousSubmodule (R := K) (M := M) t = ⊥ := by
          rw [← Submodule.finrank_eq_zero, ← finrank_quotientPiece_eq_finrank_inverseSystem b hI t,
            Submodule.finrank_eq_zero]
          exact hN t (not_lt.mp ht)
        rw [h0, Submodule.mem_bot] at ht_mem; rw [ht_mem]; exact S.zero_mem
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · obtain ⟨N, hN⟩ := vanish_of_finiteDimensional (homogeneousSubmodule (R := K) (M := M)) hfin
    refine finiteDimensional_quotient_of_bounded hI (d := N) fun t ht ↦ ?_
    rw [← Submodule.finrank_eq_zero, finrank_quotientPiece_eq_finrank_inverseSystem b hI t,
      Submodule.finrank_eq_zero]
    exact hN t ht.le

/-- For `F ∈ homogeneousSubmodule d` and `t > d`, the degree-`t` piece of
`MvPolynomial σ K ⧸ formAnnihilator b F` vanishes. -/
theorem quotientPiece_formAnnihilator_eq_bot_of_lt {d t : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hdt : d < t) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K)
      (formAnnihilator b F) t = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  change Ideal.Quotient.mk (formAnnihilator b F) f = 0; rw [Ideal.Quotient.eq_zero_iff_mem]
  exact homogeneousSubmodule_le_formAnnihilator_of_lt b hF hdt hf

/-- For `F ∈ homogeneousSubmodule d`, `MvPolynomial σ K ⧸ formAnnihilator b F` is
finite-dimensional over `K`. -/
theorem finiteDimensional_quotient_formAnnihilator [Finite σ] {d : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) :
    FiniteDimensional K (MvPolynomial σ K ⧸ formAnnihilator b F) :=
  finiteDimensional_quotient_of_bounded (isHomogeneous_formAnnihilator b hF)
    fun _ ht ↦ quotientPiece_formAnnihilator_eq_bot_of_lt b hF ht

/-- For `F ∈ homogeneousSubmodule d`, `MvPolynomial σ K ⧸ formAnnihilator b F` is Artinian. -/
theorem isArtinianRing_quotient_formAnnihilator [Finite σ] {d : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) :
    IsArtinianRing (MvPolynomial σ K ⧸ formAnnihilator b F) := by
  have := finiteDimensional_quotient_formAnnihilator b hF
  exact IsArtinianRing.of_finite K (MvPolynomial σ K ⧸ formAnnihilator b F)

private lemma quotient_zero_piece_subset_bot (I : Ideal (MvPolynomial σ K)) :
    ∀ x ∈ TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I 0,
      x ∈ (⊥ : Subalgebra K (MvPolynomial σ K ⧸ I)) := by
  intro x hx; obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  have hfC : f = MvPolynomial.C (f.coeff 0) := by
    conv_lhs => rw [f.as_sum]
    rw [Finset.sum_eq_single 0 (fun α hα hne ↦ absurd (eq_zero_of_degree_eq_zero
      (by rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hα))) hne)
      (fun hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, map_zero]), MvPolynomial.C_apply]
  rw [hfC, ← MvPolynomial.algebraMap_eq]; exact Algebra.mem_bot.mpr ⟨f.coeff 0, rfl⟩

private lemma decompose_mul_eq_of_mem_graded
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ K)) {d t : ℕ} (htd : t ≤ d)
    {z x q : MvPolynomial σ K ⧸ J.toIdeal} (hz : z ∈ J.quotientGrading d)
    (hx : x ∈ J.quotientGrading t) (hzq : z = q * x) :
    z = (DirectSum.decompose J.quotientGrading q (d - t) : MvPolynomial σ K ⧸ J.toIdeal) * x := by
  classical
  have hd := congrArg (fun w ↦
    (DirectSum.decompose J.quotientGrading w d : MvPolynomial σ K ⧸ J.toIdeal))
    (show z = ∑ s ∈ (DirectSum.decompose J.quotientGrading q).support,
        (DirectSum.decompose J.quotientGrading q s : MvPolynomial σ K ⧸ J.toIdeal) * x by
      rw [hzq, ← Finset.sum_mul, DirectSum.sum_support_decompose J.quotientGrading q])
  rw [DirectSum.decompose_of_mem_same _ hz, DirectSum.decompose_sum, DirectSum.sum_apply,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single (d - t)
      (fun s _ _ ↦ by
        have hm := SetLike.mul_mem_graded (DirectSum.decompose J.quotientGrading q s).2 hx
        rw [DirectSum.decompose_of_mem_ne _ hm (by omega : s + t ≠ d)])
      (fun hnot ↦ by
        rw [DFinsupp.notMem_support_iff.mp hnot, ZeroMemClass.coe_zero, zero_mul,
          DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero])] at hd
  have hm : (DirectSum.decompose J.quotientGrading q (d - t) : _) * x ∈ J.quotientGrading d := by
    have := SetLike.mul_mem_graded (DirectSum.decompose J.quotientGrading q (d - t)).2 hx
    rwa [Nat.sub_add_cancel htd] at this
  rwa [DirectSum.decompose_of_mem_same _ hm] at hd

private lemma isNilpotent_of_mem_irrelevant
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ K)) {d : ℕ}
    (hbound : ∀ t, d < t → I.quotientGrading t = ⊥) {y : MvPolynomial σ K ⧸ I.toIdeal}
    (hy : y ∈ HomogeneousIdeal.irrelevant I.quotientGrading) : IsNilpotent y := by
  classical
  have hstep : ∀ n : ℕ, ∀ i < n,
      (DirectSum.decompose I.quotientGrading (y ^ n) i : MvPolynomial σ K ⧸ I.toIdeal) = 0 := by
    intro n; induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi; rw [pow_succ']
      nth_rw 1 [← DirectSum.sum_support_decompose I.quotientGrading y]
      nth_rw 1 [← DirectSum.sum_support_decompose I.quotientGrading (y ^ n)]
      rw [Finset.sum_mul, DirectSum.decompose_sum, DirectSum.sum_apply,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mul_sum, DirectSum.decompose_sum, DirectSum.sum_apply,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0; have hy0 := (HomogeneousIdeal.mem_irrelevant_iff I.quotientGrading y).mp hy
        rw [GradedRing.proj_apply] at hy0; exact (DFinsupp.mem_support_iff.mp hj) (Subtype.ext hy0)
      have hkn : n ≤ k := by
        by_contra hlt; exact (DFinsupp.mem_support_iff.mp hk) (Subtype.ext (ih k (not_le.mp hlt)))
      have hmul := SetLike.mul_mem_graded (DirectSum.decompose I.quotientGrading y j).2
        (DirectSum.decompose I.quotientGrading (y ^ n) k).2
      rw [DirectSum.decompose_of_mem_ne _ hmul (by omega : j + k ≠ i)]
  refine ⟨d + 1, ?_⟩; rw [← DirectSum.sum_support_decompose I.quotientGrading (y ^ (d + 1))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i < d + 1
  · exact hstep (d + 1) i hi
  · exact (Submodule.eq_bot_iff _).mp (hbound i (by omega)) _
      (DirectSum.decompose I.quotientGrading (y ^ (d + 1)) i).2

private lemma isLocalRing_quotientGrading
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ K)) {d : ℕ}
    (hbound : ∀ t, d < t → J.quotientGrading t = ⊥)
    [Nontrivial (MvPolynomial σ K ⧸ J.toIdeal)] : IsLocalRing (MvPolynomial σ K ⧸ J.toIdeal) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  obtain ⟨c, hc⟩ := TauCeti.GradedAlgebra.exists_sub_algebraMap_mem_irrelevant J.quotientGrading
    (quotient_zero_piece_subset_bot J.toIdeal) x
  have hnil := isNilpotent_of_mem_irrelevant J hbound hc
  by_cases hc0 : c = 0
  · subst hc0; simp only [map_zero, sub_zero] at hnil; exact Or.inr hnil.isUnit_one_sub
  · left; rw [show x = algebraMap K (MvPolynomial σ K ⧸ J.toIdeal) c +
      (x - algebraMap K (MvPolynomial σ K ⧸ J.toIdeal) c) by ring]
    exact hnil.isUnit_add_left_of_commute ((Ne.isUnit hc0).map _) (Commute.all _ _)

/-- A bounded homogeneous quotient over a field is a local ring when nontrivial. -/
theorem isLocalRing_quotient_of_bounded {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) {d : ℕ}
    (hbound : ∀ t, d < t →
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I t = ⊥)
    [Nontrivial (MvPolynomial σ K ⧸ I)] : IsLocalRing (MvPolynomial σ K ⧸ I) :=
  isLocalRing_quotientGrading ⟨I, hI⟩ hbound

/-- For nonzero `F ∈ homogeneousSubmodule d`, `MvPolynomial σ K ⧸ formAnnihilator b F` is local. -/
theorem isLocalRing_quotient_formAnnihilator {d : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) :
    IsLocalRing (MvPolynomial σ K ⧸ formAnnihilator b F) := by
  have : Nontrivial (MvPolynomial σ K ⧸ formAnnihilator b F) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ hF0 <| by
      have h1 : (1 : MvPolynomial σ K) ∈ formAnnihilator b F := by rw [htop]; trivial
      simpa using h1
  exact isLocalRing_quotient_of_bounded (isHomogeneous_formAnnihilator b hF)
    fun _ ht ↦ quotientPiece_formAnnihilator_eq_bot_of_lt b hF ht

private lemma maximalIdeal_eq_irrelevant
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ K))
    [IsLocalRing (MvPolynomial σ K ⧸ J.toIdeal)] :
    IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ J.toIdeal) =
      (HomogeneousIdeal.irrelevant J.quotientGrading).toIdeal :=
  (IsLocalRing.eq_maximalIdeal (TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant
    J.quotientGrading (quotient_zero_piece_subset_bot J.toIdeal))).symm

/-- The maximal ideal of `MvPolynomial σ K ⧸ formAnnihilator b F` is the irrelevant ideal. -/
theorem maximalIdeal_quotient_formAnnihilator {d : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) :
    @IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ formAnnihilator b F) _
        (isLocalRing_quotient_formAnnihilator b hF hF0) =
      (HomogeneousIdeal.irrelevant (homogeneousFormAnnihilator b hF).quotientGrading).toIdeal := by
  have : IsLocalRing (MvPolynomial σ K ⧸ (homogeneousFormAnnihilator b hF).toIdeal) :=
    isLocalRing_quotient_formAnnihilator b hF hF0
  exact maximalIdeal_eq_irrelevant (homogeneousFormAnnihilator b hF)

/-- Linear equivalence between `quotientPiece ... (formAnnihilator b F) t` and the contraction
span `span K { mvContract b.coord (monomial α 1) F | α.degree = t }`. -/
noncomputable def quotientPieceFormAnnihilatorEquiv (t : ℕ) (F : DividedPowerAlgebra K M) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K)
        (formAnnihilator b F) t ≃ₗ[K]
      Submodule.span K {G : DividedPowerAlgebra K M |
        ∃ α : σ →₀ ℕ, α.degree = t ∧ G = mvContract b.coord (MvPolynomial.monomial α 1) F} := by
  let act : MvPolynomial.homogeneousSubmodule σ K t →ₗ[K] DividedPowerAlgebra K M :=
    { toFun := fun f ↦ mvContract b.coord f.1 F, map_add' := by simp, map_smul' := by simp }
  refine quotKerEquiv_of_ker_eq (formAnnihilator b F) t act
    (by ext ⟨f, hf⟩; simp [act, LinearMap.mem_ker, Ideal.Quotient.eq_zero_iff_mem]) ?_
  rw [← Submodule.map_top, ← (TauCeti.homogeneousMonomialBasis (σ := σ) (R := K) t).span_eq,
    Submodule.map_span]
  congr 1; ext G; simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨_, ⟨α, rfl⟩, rfl⟩; exact ⟨α.1, α.2, by simp [act]⟩,
    by rintro ⟨α, hα, rfl⟩
       exact ⟨TauCeti.homogeneousMonomialBasis t ⟨α, hα⟩, ⟨⟨α, hα⟩, rfl⟩, by simp [act]⟩⟩

/-- Contraction dimension formula:
`finrank K (quotientPiece ... (formAnnihilator b F) t) = finrank K (span K { ... })`. -/
theorem finrank_quotientPiece_formAnnihilator_eq_span (t : ℕ) (F : DividedPowerAlgebra K M) :
    Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule σ K) (formAnnihilator b F) t) =
      Module.finrank K (Submodule.span K {G : DividedPowerAlgebra K M |
        ∃ α : σ →₀ ℕ, α.degree = t ∧ G = mvContract b.coord (MvPolynomial.monomial α 1) F}) :=
  (quotientPieceFormAnnihilatorEquiv b t F).finrank_eq

/-- Top-degree `K`-linear equivalence `quotientPiece ... (formAnnihilator b F) d ≃ₗ[K] K` for a
nonzero degree-`d` form `F`. -/
noncomputable def quotientPieceFormAnnihilatorTopEquiv [Finite σ] {d : ℕ}
    {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K)
      (formAnnihilator b F) d ≃ₗ[K] K := by
  let φ : MvPolynomial.homogeneousSubmodule σ K d →ₗ[K] K :=
    { toFun := fun f ↦ augmentation K M (mvContract b.coord f.1 F)
      map_add' := by simp, map_smul' := by simp }
  refine (quotKerEquiv_of_ker_eq (formAnnihilator b F) d φ (S := ⊤)
    (by ext ⟨f, hf⟩
        have hm : mvContract b.coord f F ∈ homogeneousSubmodule (R := K) (M := M) 0 := by
          simpa using mvContract_mem_homogeneousSubmodule b.coord hf hF le_rfl
        simp [φ, LinearMap.mem_ker, Ideal.Quotient.eq_zero_iff_mem,
          eq_zero_iff_augmentation_eq_zero_of_mem_zero hm]) ?_).trans Submodule.topEquiv
  rw [eq_top_iff]; intro c _; by_contra hc
  refine hF0 (eq_zero_of_forall_homogeneousContractPairing_eq_zero b hF fun f hf ↦ ?_)
  by_contra hne; exact hc ⟨(c / φ ⟨f, hf⟩) • ⟨f, hf⟩, by simp [φ, div_mul_cancel₀ _ hne]⟩

/-- Top-degree piece of `MvPolynomial σ K ⧸ formAnnihilator b F` has dimension `1`. -/
theorem finrank_quotientPiece_formAnnihilator_top [Finite σ] {d : ℕ}
    {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) :
    Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule σ K) (formAnnihilator b F) d) = 1 := by
  rw [(quotientPieceFormAnnihilatorTopEquiv b hF hF0).finrank_eq, Module.finrank_self]

private noncomputable def formAnnihilatorPairing [Finite σ] {d : ℕ}
    {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) {t : ℕ} (htd : t ≤ d) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K)
        (formAnnihilator b F) t →ₗ[K]
      Module.Dual K (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule σ K) (formAnnihilator b F) (d - t)) :=
  let top := quotientPieceFormAnnihilatorTopEquiv b hF hF0
  LinearMap.mk₂ K (fun x y ↦ top ⟨x.1 * y.1, by
      have hm := SetLike.mul_mem_graded
        (A := (homogeneousFormAnnihilator b hF).quotientGrading) x.2 y.2
      rwa [Nat.add_sub_of_le htd] at hm⟩)
    (fun x₁ x₂ y ↦ by rw [← map_add]; exact congrArg top (Subtype.ext (add_mul x₁.1 x₂.1 y.1)))
    (fun r x y ↦ by rw [← map_smul]; exact congrArg top (Subtype.ext (smul_mul_assoc r x.1 y.1)))
    (fun x y₁ y₂ ↦ by rw [← map_add]; exact congrArg top (Subtype.ext (mul_add x.1 y₁.1 y₂.1)))
    (fun r x y ↦ by rw [← map_smul]; exact congrArg top (Subtype.ext (mul_smul_comm r x.1 y.1)))

private lemma formAnnihilatorPairing_injective [Finite σ] {d : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) {t : ℕ} (htd : t ≤ d) :
    Function.Injective (formAnnihilatorPairing b hF hF0 htd) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨f, hf, hfx⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp x.2
  apply Subtype.ext; change _ = (0 : MvPolynomial σ K ⧸ formAnnihilator b F)
  rw [← hfx]; change Ideal.Quotient.mk (formAnnihilator b F) f = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_formAnnihilator_iff]
  refine eq_zero_of_forall_homogeneousContractPairing_eq_zero b
    (mvContract_mem_homogeneousSubmodule b.coord hf hF htd) fun g hg ↦ ?_
  let y : TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K)
      (formAnnihilator b F) (d - t) :=
    ⟨Ideal.Quotient.mk (formAnnihilator b F) g,
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨g, hg, rfl⟩⟩
  have hy0 : (quotientPieceFormAnnihilatorTopEquiv b hF hF0) ⟨x.1 * y.1, _⟩ = 0 :=
    DFunLike.congr_fun hx y
  have hxy0 : x.1 * y.1 = 0 := by
    simpa [Subtype.ext_iff] using
      (quotientPieceFormAnnihilatorTopEquiv b hF hF0).map_eq_zero_iff.mp hy0
  rw [← hfx] at hxy0
  change Ideal.Quotient.mk (formAnnihilator b F) f * Ideal.Quotient.mk (formAnnihilator b F) g = 0
    at hxy0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_formAnnihilator_iff, mul_comm, mvContract_mul]
    at hxy0
  rw [hxy0, map_zero]

/-- **Artinian Gorenstein Poincaré duality** in degree `t ≤ d`:
`quotientPiece ... t ≃ₗ[K] Dual K (quotientPiece ... (d - t))`. -/
noncomputable def formAnnihilatorPairingEquiv [Finite σ] {d : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) {t : ℕ} (htd : t ≤ d) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K)
        (formAnnihilator b F) t ≃ₗ[K]
      Module.Dual K (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule σ K) (formAnnihilator b F) (d - t)) := by
  have := finiteDimensional_quotientPiece (formAnnihilator b F) t
  have := finiteDimensional_quotientPiece (formAnnihilator b F) (d - t)
  have hinj := formAnnihilatorPairing_injective b hF hF0 htd
  have hinj₁ := LinearMap.finrank_le_finrank_of_injective hinj
  have hinj₂ := LinearMap.finrank_le_finrank_of_injective
    (formAnnihilatorPairing_injective b hF hF0 (Nat.sub_le d t))
  rw [Subspace.dual_finrank_eq] at hinj₁ hinj₂; rw [Nat.sub_sub_self htd] at hinj₂
  have hfin : Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule σ K) (formAnnihilator b F) t) =
      Module.finrank K (Module.Dual K (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule σ K) (formAnnihilator b F) (d - t))) := by
    rw [Subspace.dual_finrank_eq]; exact le_antisymm hinj₁ hinj₂
  exact LinearEquiv.ofBijective (formAnnihilatorPairing b hF hF0 htd)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Symmetry of Hilbert function:
`finrank (quotientPiece t) = finrank (quotientPiece (d - t))`. -/
theorem finrank_quotientPiece_formAnnihilator_symm [Finite σ] {d : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) {t : ℕ} (htd : t ≤ d) :
    Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule σ K) (formAnnihilator b F) t) =
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule σ K) (formAnnihilator b F) (d - t)) := by
  rw [(formAnnihilatorPairingEquiv b hF hF0 htd).finrank_eq, Subspace.dual_finrank_eq]

/-- Degree-zero piece of `MvPolynomial σ K ⧸ formAnnihilator b F` has dimension `1`. -/
theorem finrank_quotientPiece_formAnnihilator_zero [Finite σ] {d : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) :
    Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule σ K) (formAnnihilator b F) 0) = 1 := by
  rw [finrank_quotientPiece_formAnnihilator_symm b hF hF0 (Nat.zero_le d), Nat.sub_zero,
    finrank_quotientPiece_formAnnihilator_top b hF hF0]

private lemma quotientGrading_top_le_socle
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ K)) {d : ℕ}
    (hbound : ∀ t, d < t → J.quotientGrading t = ⊥)
    [IsLocalRing (MvPolynomial σ K ⧸ J.toIdeal)] :
    J.quotientGrading d ≤
      ((IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ J.toIdeal)).socle
        (MvPolynomial σ K ⧸ J.toIdeal)).restrictScalars K := by
  classical
  intro x hx; change x ∈ (IsLocalRing.maximalIdeal _).socle _
  rw [Ideal.mem_socle_iff, maximalIdeal_eq_irrelevant J]; intro a ha
  rw [← DirectSum.sum_support_decompose J.quotientGrading a, Finset.sum_smul]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; have ha0 := (HomogeneousIdeal.mem_irrelevant_iff J.quotientGrading a).mp ha
    rw [GradedRing.proj_apply] at ha0; exact (DFinsupp.mem_support_iff.mp ht) (Subtype.ext ha0)
  have hmul : (DirectSum.decompose J.quotientGrading a t : _) • x ∈ J.quotientGrading (t + d) :=
    SetLike.mul_mem_graded (DirectSum.decompose J.quotientGrading a t).2 hx
  rwa [hbound (t + d) (by omega), Submodule.mem_bot] at hmul

/-- The socle of `MvPolynomial σ K ⧸ formAnnihilator b F` equals its top-degree piece
`quotientPiece ... (formAnnihilator b F) d`. -/
theorem socle_quotient_formAnnihilator [Finite σ] {d : ℕ} {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) :
    ((@IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ formAnnihilator b F) _
          (isLocalRing_quotient_formAnnihilator b hF hF0)).socle
        (MvPolynomial σ K ⧸ formAnnihilator b F)).restrictScalars K =
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K)
        (formAnnihilator b F) d := by
  classical
  have : IsLocalRing (MvPolynomial σ K ⧸ formAnnihilator b F) :=
    isLocalRing_quotient_formAnnihilator b hF hF0
  have : IsLocalRing (MvPolynomial σ K ⧸ (homogeneousFormAnnihilator b hF).toIdeal) := this
  refine le_antisymm ?_ (quotientGrading_top_le_socle (homogeneousFormAnnihilator b hF)
    fun _ ht ↦ quotientPiece_formAnnihilator_eq_bot_of_lt b hF ht)
  intro x hx
  rw [Submodule.restrictScalars_mem, Ideal.mem_socle_iff,
    maximalIdeal_quotient_formAnnihilator b hF hF0] at hx
  suffices hmem : ∀ x : MvPolynomial σ K ⧸ (homogeneousFormAnnihilator b hF).toIdeal,
      (∀ a ∈ (HomogeneousIdeal.irrelevant
        (homogeneousFormAnnihilator b hF).quotientGrading).toIdeal, a • x = 0) →
      x ∈ (homogeneousFormAnnihilator b hF).quotientGrading d from hmem x hx
  clear x hx; intro x hx
  rw [← DirectSum.sum_support_decompose (homogeneousFormAnnihilator b hF).quotientGrading x]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  rcases lt_trichotomy t d with htd | rfl | hdt
  · let xt : (homogeneousFormAnnihilator b hF).quotientGrading t :=
      DirectSum.decompose (homogeneousFormAnnihilator b hF).quotientGrading x t
    have hzero_map : formAnnihilatorPairing b hF hF0 htd.le xt = 0 := by
      ext y; let y' : (homogeneousFormAnnihilator b hF).quotientGrading (d - t) := y
      change (quotientPieceFormAnnihilatorTopEquiv b hF hF0) ⟨xt.1 * y'.1, _⟩ = 0
      rw [LinearEquiv.map_eq_zero_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
      have hy_irr :
          y'.1 ∈ (HomogeneousIdeal.irrelevant
            (homogeneousFormAnnihilator b hF).quotientGrading).toIdeal := by
        rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff,
          GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _ y'.2 (by omega)]
      have hyx : x * y'.1 = 0 := by rw [mul_comm]; exact hx y'.1 hy_irr
      have hdec := decompose_mul_eq_of_mem_graded (homogeneousFormAnnihilator b hF) (Nat.sub_le d t)
        (0 : (homogeneousFormAnnihilator b hF).quotientGrading d).2 y'.2 hyx.symm
      rw [Nat.sub_sub_self htd.le] at hdec; exact hdec.symm
    have hxt_zero := congrArg Subtype.val
      ((injective_iff_map_eq_zero _).mp (formAnnihilatorPairing_injective b hF hF0 htd.le)
        xt hzero_map)
    change xt.1 ∈ _; rw [hxt_zero]; exact Submodule.zero_mem _
  · exact (DirectSum.decompose (homogeneousFormAnnihilator b hF).quotientGrading x t).2
  · rw [(Submodule.eq_bot_iff _).mp (quotientPiece_formAnnihilator_eq_bot_of_lt b hF hdt) _
      (DirectSum.decompose (homogeneousFormAnnihilator b hF).quotientGrading x t).2]
    exact Submodule.zero_mem _

/-- For any nonzero homogeneous element `F`, `MvPolynomial σ K ⧸ formAnnihilator b F` is a
Gorenstein Artinian local ring. -/
theorem isGorensteinArtin_quotient_formAnnihilator [Finite σ] {d : ℕ}
    {F : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d) (hF0 : F ≠ 0) :
    @IsLocalRing.IsGorensteinArtin (MvPolynomial σ K ⧸ formAnnihilator b F) _
      (isLocalRing_quotient_formAnnihilator b hF hF0) := by
  let Q := MvPolynomial σ K ⧸ formAnnihilator b F
  have : IsLocalRing Q := isLocalRing_quotient_formAnnihilator b hF hF0
  have := isArtinianRing_quotient_formAnnihilator b hF
  let S := (IsLocalRing.maximalIdeal Q).socle Q
  have hfin1 : Module.finrank K (S.restrictScalars K) = 1 := by
    rw [socle_quotient_formAnnihilator b hF hF0]
    exact finrank_quotientPiece_formAnnihilator_top b hF hF0
  have : Nontrivial S := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton (S.restrictScalars K) := hsub
    rw [Module.finrank_zero_of_subsingleton] at hfin1; exact one_ne_zero hfin1.symm
  rw [IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle, isSimpleModule_iff]
  refine { eq_bot_or_eq_top := fun U ↦ ?_ }
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · right; obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    rw [eq_top_iff]; intro v _
    have hu0' : (⟨u.1, u.2⟩ : S.restrictScalars K) ≠ 0 :=
      fun h0 ↦ hu0 (Subtype.ext (congrArg Subtype.val h0))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hu0').mp hfin1 ⟨v.1, v.2⟩
    rw [show v = algebraMap K Q c • u from
      Subtype.ext (by simpa [Algebra.smul_def] using congrArg Subtype.val hc.symm)]
    exact U.smul_mem _ huU

/-- Nontriviality of `MvPolynomial σ K ⧸ I` when `quotientPiece ... I d ≠ ⊥`. -/
theorem nontrivial_of_quotientPiece_ne_bot {I : Ideal (MvPolynomial σ K)} {d : ℕ}
    (hne : TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I d ≠ ⊥) :
    Nontrivial (MvPolynomial σ K ⧸ I) := by
  rw [Submodule.ne_bot_iff] at hne; obtain ⟨x, _, hx0⟩ := hne; exact ⟨⟨x, 0, hx0⟩⟩

private lemma exists_eq_formAnnihilator_of_quotientGrading [Finite σ]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ K)) {d : ℕ}
    (hne : J.quotientGrading d ≠ ⊥) (hbound : ∀ t, d < t → J.quotientGrading t = ⊥)
    [IsLocalRing (MvPolynomial σ K ⧸ J.toIdeal)]
    (hsoc : Module.finrank K (((IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ J.toIdeal)).socle
        (MvPolynomial σ K ⧸ J.toIdeal)).restrictScalars K) = 1) :
    ∃ F ∈ homogeneousSubmodule (R := K) (M := M) d, F ≠ 0 ∧ J.toIdeal = formAnnihilator b F := by
  classical
  let Q := MvPolynomial σ K ⧸ J.toIdeal
  have : FiniteDimensional K Q := finiteDimensional_quotient_of_bounded J.isHomogeneous hbound
  have : IsArtinianRing Q := IsArtinianRing.of_finite K Q
  have htop_le_soc := quotientGrading_top_le_socle J hbound
  have hfin_d : Module.finrank K (J.quotientGrading d) = 1 := by
    have h1 : 1 ≤ Module.finrank K (J.quotientGrading d) := by
      rw [Nat.succ_le_iff, Module.finrank_pos_iff]
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨⟨⟨x, hx⟩, 0, by simpa using hx0⟩⟩
    have h2 := Submodule.finrank_mono htop_le_soc; omega
  have htop_eq_soc := Submodule.eq_of_le_of_finrank_eq htop_le_soc (hfin_d.trans hsoc.symm)
  have hinv_fin : Module.finrank K
      ↥(inverseSystem b J.toIdeal ⊓ homogeneousSubmodule (R := K) (M := M) d) = 1 := by
    rw [← finrank_quotientPiece_eq_finrank_inverseSystem b J.isHomogeneous d]; exact hfin_d
  have : Nontrivial ↥(inverseSystem b J.toIdeal ⊓ homogeneousSubmodule (R := K) (M := M) d) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    rw [Module.finrank_zero_of_subsingleton] at hinv_fin; exact one_ne_zero hinv_fin.symm
  obtain ⟨⟨F, hF_inv, hF_hom⟩, hF0'⟩ :=
    exists_ne (0 : ↥(inverseSystem b J.toIdeal ⊓ homogeneousSubmodule d))
  have hF0 : F ≠ 0 := fun h0 ↦ hF0' (Subtype.ext h0)
  refine ⟨F, hF_hom, hF0, le_antisymm
    (fun f hf ↦ (mem_formAnnihilator_iff b).mpr ((mem_inverseSystem_iff b).mp hF_inv f hf))
    fun f hf ↦ ?_⟩
  rw [MvPolynomial.mem_iff_homogeneousComponent_mem J.isHomogeneous]; intro t
  have hft := MvPolynomial.homogeneousComponent_mem_of_mem (isHomogeneous_formAnnihilator b hF_hom)
    hf t
  rcases lt_or_ge d t with hdt | htd
  · have hmem : Ideal.Quotient.mk J.toIdeal (MvPolynomial.homogeneousComponent t f) ∈
        J.quotientGrading t := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
      ⟨_, MvPolynomial.homogeneousComponent_mem t f, rfl⟩
    rw [hbound t hdt, Submodule.mem_bot] at hmem; exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  · by_contra hnot
    let x : Q := Ideal.Quotient.mk J.toIdeal (MvPolynomial.homogeneousComponent t f)
    have hspan_ne : Ideal.span ({x} : Set Q) ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨x, Ideal.mem_span_singleton_self x, fun h ↦ hnot (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩
    obtain ⟨z, ⟨hz_span, hz_soc⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.inf_socle_maximalIdeal_ne_bot (R := Q) (M := Q) hspan_ne)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hz_span
    have hq_comp := decompose_mul_eq_of_mem_graded J htd (htop_eq_soc ▸ hz_soc)
      ((TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
        ⟨_, MvPolynomial.homogeneousComponent_mem t f, rfl⟩) (hq.trans (mul_comm x q))
    obtain ⟨g, hg, hgq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp
      (DirectSum.decompose J.quotientGrading q (d - t)).2
    have hgf_mem : g * MvPolynomial.homogeneousComponent t f ∈
        MvPolynomial.homogeneousSubmodule σ K d := by
      have hm := MvPolynomial.homogeneousSubmodule_mul (d - t) t
        (Submodule.mul_mem_mul hg (MvPolynomial.homogeneousComponent_mem t f))
      rwa [Nat.sub_add_cancel htd] at hm
    let qI := (Ideal.Quotient.mkₐ K J.toIdeal).toLinearMap.comp
      (MvPolynomial.homogeneousSubmodule σ K d).subtype
    let qF := (Ideal.Quotient.mkₐ K (formAnnihilator b F)).toLinearMap.comp
      (MvPolynomial.homogeneousSubmodule σ K d).subtype
    have hker_le : LinearMap.ker qI ≤ LinearMap.ker qF := fun a ha ↦ by
      simp only [qI, qF, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Submodule.coe_subtype, Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
      exact (mem_formAnnihilator_iff b).mpr ((mem_inverseSystem_iff b).mp hF_inv a ha)
    have hkerI := qI.finrank_range_add_finrank_ker; have hkerF := qF.finrank_range_add_finrank_ker
    rw [range_mkₐ_comp_subtype J.toIdeal d, show Module.finrank K
      (TauCeti.GradedAlgebra.quotientPiece _ J.toIdeal d) = 1 from hfin_d] at hkerI
    rw [range_mkₐ_comp_subtype (formAnnihilator b F) d,
      finrank_quotientPiece_formAnnihilator_top b hF_hom hF0] at hkerF
    have hker_eq := Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
    have hgf_ker : (⟨g * MvPolynomial.homogeneousComponent t f, hgf_mem⟩ :
        MvPolynomial.homogeneousSubmodule σ K d) ∈ LinearMap.ker qF := by
      simp only [qF, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Submodule.coe_subtype, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ g hft
    rw [← hker_eq] at hgf_ker
    simp only [qI, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, Submodule.coe_subtype] at hgf_ker
    apply hz0; rw [hq_comp, ← hgq]; change Ideal.Quotient.mk J.toIdeal g * _ = 0; rwa [← map_mul]

/-- Converse to `isGorensteinArtin_quotient_formAnnihilator`: any homogeneous Artinian graded
quotient of top degree `d` with one-dimensional socle is the quotient by `formAnnihilator b F` for
some nonzero `F ∈ homogeneousSubmodule d`. -/
theorem exists_eq_formAnnihilator_of_finrank_socle_eq_one [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) {d : ℕ}
    (hne : TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I d ≠ ⊥)
    (hbound : ∀ t, d < t →
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I t = ⊥)
    (hsoc : Module.finrank K (((@IsLocalRing.maximalIdeal (MvPolynomial σ K ⧸ I) _
        (@isLocalRing_quotient_of_bounded σ K _ I hI d hbound
          (nontrivial_of_quotientPiece_ne_bot hne))).socle
        (MvPolynomial σ K ⧸ I)).restrictScalars K) = 1) :
    ∃ F ∈ homogeneousSubmodule (R := K) (M := M) d, F ≠ 0 ∧ I = formAnnihilator b F := by
  have : Nontrivial (MvPolynomial σ K ⧸ I) := nontrivial_of_quotientPiece_ne_bot hne
  have : IsLocalRing (MvPolynomial σ K ⧸ I) := isLocalRing_quotient_of_bounded hI hbound
  exact exists_eq_formAnnihilator_of_quotientGrading b ⟨I, hI⟩ hne hbound hsoc

/-- Two homogeneous elements of degree `d` have the same form annihilator if and only if they
differ by a nonzero scalar multiple. -/
theorem formAnnihilator_eq_iff_exists_units_smul [Finite σ] {d : ℕ}
    {F G : DividedPowerAlgebra K M}
    (hF : F ∈ homogeneousSubmodule (R := K) (M := M) d)
    (hG : G ∈ homogeneousSubmodule (R := K) (M := M) d) :
    formAnnihilator b F = formAnnihilator b G ↔ ∃ c : Kˣ, F = (c : K) • G := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ formAnnihilator_smul_of_isUnit b c.isUnit G⟩
  by_cases hF0 : F = 0
  · subst hF0
    have h1 : (1 : MvPolynomial σ K) ∈ formAnnihilator b G := by
      rw [← heq, formAnnihilator_zero]; trivial
    have hG0 : G = 0 := by simpa using h1
    subst hG0; exact ⟨1, by simp⟩
  · have hG0 : G ≠ 0 := fun h0 ↦ hF0 <| by
      have h1 : (1 : MvPolynomial σ K) ∈ formAnnihilator b F := by
        rw [heq, h0, formAnnihilator_zero]; trivial
      simpa using h1
    let S := ↥(inverseSystem b (formAnnihilator b F) ⊓
      homogeneousSubmodule (R := K) (M := M) d)
    have hinv_fin : Module.finrank K S = 1 := by
      rw [← finrank_quotientPiece_eq_finrank_inverseSystem b (isHomogeneous_formAnnihilator b hF) d,
        finrank_quotientPiece_formAnnihilator_top b hF hF0]
    let G' : S := ⟨G, ⟨(mem_inverseSystem_iff b).mpr fun f hf ↦
      (mem_formAnnihilator_iff b).mp (heq ▸ hf), hG⟩⟩
    let F' : S := ⟨F, ⟨(mem_inverseSystem_iff b).mpr fun _ hf ↦
      (mem_formAnnihilator_iff b).mp hf, hF⟩⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' G'
      (fun h0 ↦ hG0 (congrArg Subtype.val h0))).mp hinv_fin F'
    have hc0 : c ≠ 0 := fun h0 ↦ hF0 (by simpa [F', G', h0] using congrArg Subtype.val hc.symm)
    exact ⟨Units.mk0 c hc0, congrArg Subtype.val hc.symm⟩

end HomogeneousMacaulay
end KroneckerAndMacaulay
end DividedPowerAlgebra
