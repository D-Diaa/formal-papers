/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Homological.CohomologicalSupport.LocalizationExactness
public import PaperLib.RingTheory.Homological.CohomologicalSupport.MinimalSemifreeResolution
public import PaperLib.RingTheory.Homological.CohomologicalSupport.PresentationEquivalence
public import PaperLib.RingTheory.Homological.CohomologicalSupport.QuotientParameterBound
public import PaperLib.RingTheory.Homological.CohomologicalSupport.RegularPresentation
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import PaperLib.RingTheory.Homological.CohomologicalSupport.DeterminantalMatrix
import PaperLib.RingTheory.Homological.CohomologicalSupport.DeterminantalSupport
import PaperLib.RingTheory.Homological.CohomologicalSupport.EvenGradedModule
import PaperLib.RingTheory.Homological.CohomologicalSupport.HilbertComplexity
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Localization Monotonicity of Cohomological Support Dimension

This module proves that the cohomological support dimension is non-increasing under localization at
a prime ideal in the local setting under standard Lean axioms:

1. **Localized module and quotient bounds**: Base-changing the minimal semifree resolution from
   `MinimalSemifreeResolution` along `Q →+* Q_q` via `LocalizationExactness` preserves finite cell
   counts, giving `cohomologicalSupportDim Q_q f_q κ(q) M_q ≤ cohomologicalSupportDim Q f ρ M`
   (`cohomologicalSupportDim_localizedModule_le`,
   `cohomologicalSupportDim_localizedModule_le_of_isRegularLocalRing`,
   `cohomologicalSupportDim_localization_quotient_le`).
2. **Localization monotonicity (`cohomologicalSupportDim_localization_le`)**: For any local regular
   presentation `π : Q →+* A` with `ker π = (f)` and prime `p` of `A` (`q := p.comap π`),
   comparing `A_p` with `LocalizedModule q.primeCompl A`, quotienting out parameters in
   `𝔪_{Q_q} \ 𝔪_{Q_q}^2` via `QuotientParameterBound`, and extracting minimal generators via
   `PresentationEquivalence` yields `cohomologicalSupportDim_localization_baseChange_le` and a
   minimal local regular presentation `π' : Q' →+* A_p` with `ker π' = (f')` and
   `cohomologicalSupportDim Q' f' κ(Q') A_p ≤ cohomologicalSupportDim Q f κ(Q) A`, plus a strict
   drop witness `0 < 2` over `(ZMod 2)⟦Y⟧⟦X⟧ ⧸ (X^2, X * C Y)`.

## Main declarations

* `PaperLib.CohomologicalSupport.cohomologicalSupportDim_localizedModule_le`,
  `PaperLib.CohomologicalSupport.cohomologicalSupportDim_localizedModule_le_of_isRegularLocalRing`,
  `PaperLib.CohomologicalSupport.cohomologicalSupportDim_localization_quotient_le`,
  `PaperLib.CohomologicalSupport.cohomologicalSupportDim_localization_baseChange_le`,
  `PaperLib.CohomologicalSupport.cohomologicalSupportDim_localization_le`.

## References

* L. L. Avramov, *Infinite free resolutions*, Six lectures on commutative algebra, Mod. Birkhäuser
  Class., Birkhäuser, Basel (2010), 1–118, doi:10.1007/978-3-0346-0329-4_1.
* L. L. Avramov and R.-O. Buchweitz, *Support varieties and cohomology over complete intersections*,
  Invent. Math. 142 (2000), no. 2, 285–318, doi:10.1007/s002220000090.
* B. Briggs, E. Grifo, and J. Pollitz, *Bounds on cohomological support varieties*, Trans. Amer.
  Math. Soc. Ser. B 11 (2024), no. 21, doi:10.1090/btran/182.
* B. Briggs, E. Grifo, and J. Pollitz, *The embedded deformation problem for monomial ideals*,
  arXiv:2506.10827 (2025).
* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press (1998), ISBN 0-521-56674-6.
* T. H. Gulliksen, *A change of ring theorem with applications to Poincaré series and intersection
  multiplicity*, Math. Scand. 34 (1974), 167–183, doi:10.7146/math.scand.a-11518.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  ISBN 9781139171762, doi:10.1017/CBO9781139171762.
* J. Pollitz, *Cohomological supports over derived complete intersections and local rings*,
  Math. Z. 299 (2021), no. 3–4, 2063–2101, doi:10.1007/s00209-021-02738-2.
* J. Shamash, *The Poincaré series of a local ring*, J. Algebra 12 (1969), 453–470.
* D. K. Taylor, *Ideals generated by monomials in an R-sequence*, Ph.D. thesis, University of
  Chicago (1966), MR2611561.
-/

public section

namespace PaperLib.CohomologicalSupport

open TauCeti

/-! ### 1. Localization Monotonicity for Modules and Local Regular Presentations -/

section LocalizationMonotonicity

universe u v w

private lemma supportDim_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (σ : R ≃+* S) (e : M ≃+ N) (he : ∀ (r : R) (x : M), e (r • x) = σ r • e x) :
    Module.supportDim R M = Module.supportDim S N := by
  let iso : Module.support R M ≃o Module.support S N :=
    { toFun p := ⟨PrimeSpectrum.comap σ.symm.toRingHom p.1, by
        rw [Module.mem_support_iff']; obtain ⟨m, hm⟩ := Module.mem_support_iff'.mp p.2
        refine ⟨e m, fun s hs hsm ↦ hm (σ.symm s) (by simpa using hs) (e.injective ?_)⟩
        rw [he, σ.apply_symm_apply, hsm, map_zero]⟩
      invFun q := ⟨PrimeSpectrum.comap σ.toRingHom q.1, by
        rw [Module.mem_support_iff']; obtain ⟨n, hn⟩ := Module.mem_support_iff'.mp q.2
        refine ⟨e.symm n, fun r hr hrn ↦ hn (σ r) (by simpa using hr) ?_⟩
        have h0 := congrArg e hrn; rwa [he, e.apply_symm_apply, map_zero] at h0⟩
      left_inv p := Subtype.ext (PrimeSpectrum.ext (by ext x; simp))
      right_inv q := Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun y ↦ by
        change σ (σ.symm y) ∈ q.1.asIdeal ↔ y ∈ q.1.asIdeal
        rw [σ.apply_symm_apply]))
      map_rel_iff' {p₁ p₂} := ⟨fun h x hx ↦
          by simpa using h (show σ x ∈ p₁.1.asIdeal.comap σ.symm.toRingHom by simpa using hx),
        fun h ↦ Ideal.comap_mono h⟩ }
  exact Order.krullDim_eq_of_orderIso iso

private lemma cohomologicalSupportDim_congr_hom {Q : Type u} [CommRing Q] {n : ℕ}
    (f : Fin n → Q) {k : Type w} [Field k] {ρ₁ ρ₂ : Q →+* k} (h : ρ₁ = ρ₂)
    (hρ₁ : ∀ i, ρ₁ (f i) = 0) (hρ₂ : ∀ i, ρ₂ (f i) = 0)
    (M : Type v) [AddCommGroup M] [Module Q M] :
    cohomologicalSupportDim Q f ρ₁ M hρ₁ = cohomologicalSupportDim Q f ρ₂ M hρ₂ := by
  subst h; rfl

private lemma cohomologicalSupportDim_comp_fieldEquiv {Q : Type u} [CommRing Q] {n : ℕ}
    (f : Fin n → Q) {k₁ k₂ : Type*} [Field k₁] [Field k₂] (σ : k₁ ≃+* k₂)
    (ρ₁ : Q →+* k₁) (hρ₁ : ∀ i, ρ₁ (f i) = 0)
    (M : Type v) [AddCommGroup M] [Module Q M] (hfM : ∀ i (v : M), f i • v = 0) :
    cohomologicalSupportDim Q f (σ.toRingHom.comp ρ₁) M (fun i ↦ by simp [hρ₁ i]) =
      cohomologicalSupportDim Q f ρ₁ M hρ₁ := by
  let ρ₂ := σ.toRingHom.comp ρ₁; have hρ₂ : ∀ i, ρ₂ (f i) = 0 := fun i ↦ by simp [ρ₂, hρ₁ i]
  let mc := canonicalSemifreeCocycle Q f M
  let _ := koszulExtModule ρ₁ mc hρ₁; let _ := koszulExtModule ρ₂ mc hρ₂
  let _ := canonicalKoszulExtModule Q f ρ₁ M hρ₁; let _ := canonicalKoszulExtModule Q f ρ₂ M hρ₂
  have hres := isSemifreeResolution_canonical hfM
  let e1 := canonicalKoszulExtSumEquivOfIsSemifreeResolution hρ₁ hfM hres
  let e2 := canonicalKoszulExtSumEquivOfIsSemifreeResolution hρ₂ hfM hres
  let dualEq (q : ℕ) : SemifreeDualCochain ρ₁ mc q →ₛₗ[σ.toRingHom] SemifreeDualCochain ρ₂ mc q :=
    { toFun φ := ⟨fun x ↦ σ (φ x)⟩
      map_add' _ _ := SemifreeDualCochain.ext fun _ ↦ map_add σ _ _
      map_smul' c _ := SemifreeDualCochain.ext fun _ ↦ map_mul σ c _ }
  let dualInv (q : ℕ) :
      SemifreeDualCochain ρ₂ mc q →ₛₗ[σ.symm.toRingHom] SemifreeDualCochain ρ₁ mc q :=
    { toFun φ := ⟨fun x ↦ σ.symm (φ x)⟩
      map_add' _ _ := SemifreeDualCochain.ext fun _ ↦ map_add σ.symm _ _
      map_smul' c _ := SemifreeDualCochain.ext fun _ ↦ map_mul σ.symm c _ }
  have hres_eq : ∀ a, koszulResidueHom ρ₂ n a = σ (koszulResidueHom ρ₁ n a) := fun a ↦ by
    rw [koszulResidueHom_apply, koszulResidueHom_apply]; rfl
  have hdiff_eq (q : ℕ) (φ : SemifreeDualCochain ρ₁ mc q) :
      semifreeDualDiff ρ₂ mc q (dualEq q φ) = dualEq (q + 1) (semifreeDualDiff ρ₁ mc q φ) := by
    ext y
    change (semifreeDualDiff ρ₂ mc q (dualEq q φ)) y = σ ((semifreeDualDiff ρ₁ mc q φ) y)
    rw [dualDiff_apply, dualDiff_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · rw [map_mul, hres_eq]; rfl
    · rw [map_zero]
  have hchi_eq (i : Fin n) (q : ℕ) (φ : SemifreeDualCochain ρ₁ mc q) :
      dualChi ρ₂ mc q i (dualEq q φ) = dualEq (q + 2) (dualChi ρ₁ mc q i φ) := by
    ext y
    change (dualChi ρ₂ mc q i (dualEq q φ)) y = σ ((dualChi ρ₁ mc q i φ) y)
    rw [dualChi_apply, dualChi_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · rw [map_mul, hres_eq]; rfl
    · rw [map_zero]
  let toKer (q : ℕ) :
      LinearMap.ker (semifreeDualDiff ρ₁ mc q) →ₛₗ[σ.toRingHom]
        LinearMap.ker (semifreeDualDiff ρ₂ mc q) :=
    { toFun φ := ⟨dualEq q φ.1, by
        rw [LinearMap.mem_ker, hdiff_eq, LinearMap.mem_ker.mp φ.2, map_zero]⟩
      map_add' _ _ := Subtype.ext (map_add (dualEq q) _ _)
      map_smul' c _ := Subtype.ext (map_smulₛₗ (dualEq q) c _) }
  let invKer (q : ℕ) :
      LinearMap.ker (semifreeDualDiff ρ₂ mc q) →ₛₗ[σ.symm.toRingHom]
        LinearMap.ker (semifreeDualDiff ρ₁ mc q) :=
    { toFun φ := ⟨dualInv q φ.1, by
        rw [LinearMap.mem_ker]; refine SemifreeDualCochain.ext fun x ↦ σ.injective ?_
        have h0 := (hdiff_eq q (dualInv q φ.1)).symm
        have hcancel : dualEq q (dualInv q φ.1) = φ.1 :=
          SemifreeDualCochain.ext fun _ ↦ σ.apply_symm_apply _
        rw [hcancel, LinearMap.mem_ker.mp φ.2] at h0
        rw [SemifreeDualCochain.zero_apply, map_zero]
        exact (congrArg (· x) h0).trans (SemifreeDualCochain.zero_apply x)⟩
      map_add' _ _ := Subtype.ext (map_add (dualInv q) _ _)
      map_smul' c _ := Subtype.ext (map_smulₛₗ (dualInv q) c _) }
  let toExt (q : ℕ) : koszulExt ρ₁ mc q →+ koszulExt ρ₂ mc q :=
    (((dualIncoming ρ₁ mc q).comap _).mapQ ((dualIncoming ρ₂ mc q).comap _)
        (toKer q) fun ⟨φ, _⟩ hφ ↦ by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hφ ⊢
      change (dualEq q φ) ∈ dualIncoming ρ₂ mc q
      cases q with
      | zero =>
        rw [dualIncoming_zero, Submodule.mem_bot] at hφ ⊢
        rw [hφ, map_zero]
      | succ r =>
        rw [dualIncoming_succ] at hφ ⊢; obtain ⟨ψ, hψ⟩ := hφ; rw [← hψ, ← hdiff_eq]
        exact LinearMap.mem_range_self _ _).toAddMonoidHom
  let invExt (q : ℕ) : koszulExt ρ₂ mc q →+ koszulExt ρ₁ mc q :=
    (((dualIncoming ρ₂ mc q).comap _).mapQ ((dualIncoming ρ₁ mc q).comap _)
        (invKer q) fun ⟨φ, _⟩ hφ ↦ by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hφ ⊢
      change (dualInv q φ) ∈ dualIncoming ρ₁ mc q
      cases q with
      | zero =>
        rw [dualIncoming_zero, Submodule.mem_bot] at hφ ⊢
        rw [hφ, map_zero]
      | succ r =>
        rw [dualIncoming_succ] at hφ ⊢; obtain ⟨ψ, hψ⟩ := hφ
        have heq : dualInv (r + 1) φ = semifreeDualDiff ρ₁ mc r (dualInv r ψ) :=
          SemifreeDualCochain.ext fun y ↦ σ.injective (by
            have h0 := congrArg (· y) (hdiff_eq r (dualInv r ψ))
            have h1 : dualEq r (dualInv r ψ) = ψ :=
              SemifreeDualCochain.ext fun _ ↦ σ.apply_symm_apply _
            rw [h1, hψ] at h0
            exact (σ.apply_symm_apply (φ y)).trans h0)
        rw [heq]; exact LinearMap.mem_range_self _ _).toAddMonoidHom
  let extEq (q : ℕ) : koszulExt ρ₁ mc q ≃+ koszulExt ρ₂ mc q :=
    { toFun := toExt q
      invFun := invExt q
      left_inv z := by
        induction z using koszulExt_induction_on with | h _ =>
        exact congrArg (koszulExtMk ρ₁ mc q)
          (Subtype.ext (SemifreeDualCochain.ext fun _ ↦ σ.symm_apply_apply _))
      right_inv z := by
        induction z using koszulExt_induction_on with | h _ =>
        exact congrArg (koszulExtMk ρ₂ mc q)
          (Subtype.ext (SemifreeDualCochain.ext fun _ ↦ σ.apply_symm_apply _))
      map_add' := map_add (toExt q) }
  have hext_mk : ∀ (q : ℕ) (φ : LinearMap.ker (semifreeDualDiff ρ₁ mc q)),
      extEq q (koszulExtMk ρ₁ mc q φ) = koszulExtMk ρ₂ mc q (toKer q φ) := fun _ _ ↦ rfl
  have hext_smul : ∀ (q : ℕ) (c : k₁) (z : koszulExt ρ₁ mc q),
      extEq q (c • z) = σ c • extEq q z := fun q c z ↦ by
    induction z using koszulExt_induction_on with | h _ =>
    exact congrArg (koszulExtMk ρ₂ mc q)
      (Subtype.ext (SemifreeDualCochain.ext fun _ ↦ map_mul σ c _))
  let eSum : koszulExtSum ρ₁ mc ≃+ koszulExtSum ρ₂ mc := DirectSum.congrAddEquiv extEq
  have heSum_smul : ∀ (P : MvPolynomial (Fin n) k₁) (z : koszulExtSum ρ₁ mc),
      eSum (P • z) = (MvPolynomial.map σ.toRingHom P) • eSum z := fun P z ↦ by
    induction P using MvPolynomial.induction_on generalizing z with
    | C c =>
      rw [MvPolynomial.map_C, koszulExtModule_smul_C, koszulExtModule_smul_C]
      induction z using DirectSum.induction_on with
      | zero => simp
      | of q y =>
        rw [← DirectSum.lof_eq_of k₁ ℕ (koszulExt ρ₁ mc) q,
          ← (DirectSum.lof k₁ ℕ (koszulExt ρ₁ mc) q).map_smul c y, DirectSum.lof_eq_of,
          DirectSum.lof_eq_of k₁ ℕ (koszulExt ρ₁ mc) q y]
        dsimp only [eSum]
        simp_rw [← AddEquiv.coe_toAddMonoidHom, DirectSum.coe_congrAddEquiv]
        rw [DirectSum.map_of, DirectSum.map_of]
        change DirectSum.of (koszulExt ρ₂ mc) q (extEq q (c • y)) =
          σ c • DirectSum.of (koszulExt ρ₂ mc) q (extEq q y)
        rw [hext_smul, ← DirectSum.lof_eq_of k₂ ℕ (koszulExt ρ₂ mc) q (σ c • extEq q y),
          ← DirectSum.lof_eq_of k₂ ℕ (koszulExt ρ₂ mc) q (extEq q y), LinearMap.map_smul]
      | add _ _ hx hy => simp only [smul_add, map_add, hx, hy]
    | add _ _ h₁ h₂ => rw [map_add, add_smul, add_smul, map_add, h₁, h₂]
    | mul_X P i hP =>
      rw [map_mul, MvPolynomial.map_X, mul_smul, mul_smul, hP]; congr 1
      induction z using DirectSum.induction_on with
      | zero => simp
      | of q y =>
        rw [koszulExtModule_smul_X, extChiSum_of]; dsimp only [eSum]
        simp_rw [← AddEquiv.coe_toAddMonoidHom, DirectSum.coe_congrAddEquiv]
        rw [DirectSum.map_of, DirectSum.map_of, koszulExtModule_smul_X, extChiSum_of]; congr 1
        induction y using koszulExt_induction_on with | h φ =>
        change extEq (q + 2) (extChi ρ₁ mc hρ₁ i q (koszulExtMk ρ₁ mc q φ)) =
          extChi ρ₂ mc hρ₂ i q (extEq q (koszulExtMk ρ₁ mc q φ))
        rw [extChi_mk, hext_mk, hext_mk, extChi_mk]
        exact congrArg (koszulExtMk ρ₂ mc (q + 2)) (Subtype.ext (hchi_eq i q φ.1).symm)
      | add _ _ hx hy => simp only [smul_add, map_add, hx, hy]
  let g : canonicalKoszulExtSum Q f ρ₁ M ≃+ canonicalKoszulExtSum Q f ρ₂ M :=
    e1.toAddEquiv.trans (eSum.trans e2.symm.toAddEquiv)
  have hg_smul : ∀ (P : MvPolynomial (Fin n) k₁) (z : canonicalKoszulExtSum Q f ρ₁ M),
      g (P • z) = (MvPolynomial.map σ.toRingHom P) • g z := fun P z ↦ by
    change e2.symm (eSum (e1 (P • z))) = MvPolynomial.map σ.toRingHom P • e2.symm (eSum (e1 z))
    rw [e1.map_smul, heSum_smul, ← e2.symm.map_smul]
  rw [cohomologicalSupportDim_def, cohomologicalSupportDim_def]
  exact (supportDim_eq_of_ringEquiv (MvPolynomial.mapEquiv (Fin n) σ) g hg_smul).symm

/-- **Localized module dimension bound**: over a Noetherian local ring `(Q, 𝔪_Q)`, for any prime
ideal `q` containing all `f i` and any finitely generated `Q`-module `M` annihilated by `f`,
`cohomologicalSupportDim Q_q (algebraMap Q Q_q ∘ f) (IsLocalRing.residue Q_q)
(LocalizedModule q.primeCompl M) ≤ cohomologicalSupportDim Q f ρ M` whenever both total Ext modules
are finitely generated over their polynomial operator rings. -/
theorem cohomologicalSupportDim_localizedModule_le
    {Q : Type u} [CommRing Q] [IsLocalRing Q] [IsNoetherianRing Q]
    (q : Ideal Q) [q.IsPrime] {n : ℕ} (f : Fin n → Q) (hfq : ∀ i, f i ∈ q)
    {k : Type*} [Field k] (ρ : Q →+* k) (hρ : ∀ i, ρ (f i) = 0)
    (hρmax : ∀ x ∈ IsLocalRing.maximalIdeal Q, ρ x = 0)
    (M : Type v) [AddCommGroup M] [Module Q M] [Module.Finite Q M]
    (hfM : ∀ i (v : M), f i • v = 0)
    (hfin :
      let _ := canonicalKoszulExtModule Q f ρ M hρ
      Module.Finite (MvPolynomial (Fin n) k) (canonicalKoszulExtSum Q f ρ M))
    (hfinq :
      let Qq := Localization.AtPrime q
      let fq := algebraMap Q Qq ∘ f
      let ρq := IsLocalRing.residue Qq
      let Mq := LocalizedModule q.primeCompl M
      let _ := canonicalKoszulExtModule Qq fq ρq Mq (fun i ↦ by
        change IsLocalRing.residue Qq (algebraMap Q Qq (f i)) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q (f i)).mpr (hfq i))
      Module.Finite (MvPolynomial (Fin n) (IsLocalRing.ResidueField Qq))
        (canonicalKoszulExtSum Qq fq ρq Mq)) :
    let Qq := Localization.AtPrime q
    let fq := algebraMap Q Qq ∘ f
    let ρq := IsLocalRing.residue Qq
    let Mq := LocalizedModule q.primeCompl M
    cohomologicalSupportDim Qq fq ρq Mq (fun i ↦ by
      change IsLocalRing.residue Qq (algebraMap Q Qq (f i)) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q (f i)).mpr (hfq i)) ≤
      cohomologicalSupportDim Q f ρ M hρ := by
  intro Qq fq ρq Mq; let kq := IsLocalRing.ResidueField Qq
  have hρq : ∀ i, ρq (fq i) = 0 := fun i ↦ by
    change IsLocalRing.residue Qq (algebraMap Q Qq (f i)) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q (f i)).mpr (hfq i)
  have hfMq : ∀ i (v : Mq), fq i • v = 0 := fun i v ↦ by
    induction v using LocalizedModule.induction_on with | h v s =>
    change algebraMap Q Qq (f i) • LocalizedModule.mk v s = 0
    rw [IsScalarTower.algebraMap_smul Qq, LocalizedModule.smul'_mk, hfM i v,
      LocalizedModule.zero_mk]
  let m := minimalSemifreeCocycle Q f M; let mq := m.mapRingHom (algebraMap Q Qq)
  have hresq := isSemifreeResolution_mapRingHom q (isSemifreeResolution_minimal hfM)
  have hbetti : ∀ r : ℕ, Module.finrank kq (canonicalKoszulExt Qq fq ρq Mq r) ≤
      Module.finrank k (canonicalKoszulExt Q f ρ M r) := fun r ↦ by
    rw [finrank_canonicalKoszulExt_eq_of_isSemifreeResolution hρq hfMq hresq r,
      finrank_canonicalKoszulExt_eq_minimalCellCard f ρ hρ hρmax M hfM r]
    let eIdx : { x : minimalSemifreeIndex Q f M // minimalSemifreeDeg Q f M x = r } ≃
        Fin (minimalCellCount Q f M r) :=
      { toFun x := Fin.cast (congrArg (minimalCellCount Q f M)
          ((minimalSemifreeDeg_mk x.1.1 x.1.2).symm.trans x.2)) x.1.2
        invFun i := ⟨⟨r, i⟩, minimalSemifreeDeg_mk r i⟩
        left_inv := by rintro ⟨⟨d, i⟩, hx⟩; rw [minimalSemifreeDeg_mk] at hx; subst hx; rfl
        right_inv _ := rfl }
    let eDual : SemifreeDualCochain ρq mq r ≃ₗ[kq] (Fin (minimalCellCount Q f M r) → kq) :=
      { toFun φ := fun i ↦ φ (eIdx.symm i)
        invFun g := ⟨fun x ↦ g (eIdx x)⟩
        left_inv φ := SemifreeDualCochain.ext fun x ↦ by simp
        right_inv g := funext fun i ↦ by simp
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have _ : Module.Finite kq (SemifreeDualCochain ρq mq r) := Module.Finite.equiv eDual.symm
    have _ : Module.Finite kq (LinearMap.ker (semifreeDualDiff ρq mq r)) :=
      Module.Finite.of_fg (Submodule.FG.of_le Module.Finite.fg_top le_top)
    calc Module.finrank kq (koszulExt ρq mq r)
      _ ≤ Module.finrank kq (LinearMap.ker (semifreeDualDiff ρq mq r)) :=
        Submodule.finrank_quotient_le _
      _ ≤ Module.finrank kq (SemifreeDualCochain ρq mq r) := Submodule.finrank_le _
      _ = minimalCellCount Q f M r := by rw [eDual.finrank_eq, Module.finrank_fin_fun]
  let _ := canonicalKoszulExtModule Qq fq ρq Mq hρq
  let _ := canonicalKoszulExtModule Q f ρ M hρ
  have hevenq := isEvenGradedMvModule_canonicalKoszulExt Qq fq ρq Mq hρq
  have heven := isEvenGradedMvModule_canonicalKoszulExt Q f ρ M hρ
  have _ : Module.Finite (MvPolynomial (Fin n) kq) (canonicalKoszulExtSum Qq fq ρq Mq) := hfinq
  have _ : Module.Finite (MvPolynomial (Fin n) k) (canonicalKoszulExtSum Q f ρ M) := hfin
  rw [cohomologicalSupportDim_def, cohomologicalSupportDim_def]
  by_cases hsubq : Subsingleton (canonicalKoszulExtSum Qq fq ρq Mq)
  · rw [Module.supportDim_eq_bot_of_subsingleton]; exact bot_le
  · have _ : Nontrivial (canonicalKoszulExtSum Qq fq ρq Mq) :=
      not_subsingleton_iff_nontrivial.mp hsubq
    have _ : Nontrivial (canonicalKoszulExtSum Q f ρ M) := not_subsingleton_iff_nontrivial.mp
      fun _ ↦ hsubq ⟨fun a b ↦ DirectSum.ext fun r ↦ by
        have _ : Subsingleton (canonicalKoszulExt Q f ρ M r) := ⟨fun x y ↦ by
          have := congrArg (· r) (Subsingleton.elim
            (DirectSum.of (canonicalKoszulExt Q f ρ M) r x)
            (DirectSum.of (canonicalKoszulExt Q f ρ M) r y))
          simpa [DirectSum.of_eq_same] using this⟩
        have _ : Module.Finite kq (canonicalKoszulExt Qq fq ρq Mq r) := hevenq.finite_grade r
        have _ : Module.IsTorsionFree kq (canonicalKoszulExt Qq fq ρq Mq r) :=
          Module.IsTorsionFree.of_smul_eq_zero fun _ _ h ↦ smul_eq_zero.mp h
        have hsubr := Module.finrank_zero_iff.mp
          (Nat.eq_zero_of_le_zero ((hbetti r).trans_eq Module.finrank_zero_of_subsingleton))
        exact @Subsingleton.elim _ hsubr (a r) (b r)⟩
    rw [IsEvenGradedMvModule.supportDim_eq_gradedComplexity (H := canonicalKoszulExt Qq fq ρq Mq),
      IsEvenGradedMvModule.supportDim_eq_gradedComplexity (H := canonicalKoszulExt Q f ρ M)]
    exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr
      (gradedComplexity_le_of_eventually_le ⟨n, heven.hasGradedGrowthBound_finrank⟩
        ⟨0, fun r _ ↦ hbetti r⟩))

/-- **Regular-local-ring localized module dimension bound**: drops the finite-Ext hypotheses of
`cohomologicalSupportDim_localizedModule_le` when `Q` is a regular local ring. -/
theorem cohomologicalSupportDim_localizedModule_le_of_isRegularLocalRing
    {Q : Type u} [CommRing Q] [IsRegularLocalRing Q]
    (q : Ideal Q) [q.IsPrime] {n : ℕ} (f : Fin n → Q) (hfq : ∀ i, f i ∈ q)
    {k : Type*} [Field k] (ρ : Q →+* k) (hρ : ∀ i, ρ (f i) = 0)
    (hρmax : ∀ x ∈ IsLocalRing.maximalIdeal Q, ρ x = 0)
    (M : Type v) [AddCommGroup M] [Module Q M] [Module.Finite Q M]
    (hfM : ∀ i (v : M), f i • v = 0) :
    let Qq := Localization.AtPrime q
    let fq := algebraMap Q Qq ∘ f
    let ρq := IsLocalRing.residue Qq
    let Mq := LocalizedModule q.primeCompl M
    cohomologicalSupportDim Qq fq ρq Mq (fun i ↦ by
      change IsLocalRing.residue Qq (algebraMap Q Qq (f i)) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q (f i)).mpr (hfq i)) ≤
      cohomologicalSupportDim Q f ρ M hρ := by
  intro Qq fq ρq Mq
  have _ : IsRegularLocalRing Qq := IsRegularRing.isRegularLocalRing_localization q
  have _ : Module.Finite Qq Mq := inferInstance
  have hρq : ∀ i, ρq (fq i) = 0 := fun i ↦ by
    change IsLocalRing.residue Qq (algebraMap Q Qq (f i)) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q (f i)).mpr (hfq i)
  have hfMq : ∀ i (v : Mq), fq i • v = 0 := fun i v ↦ by
    induction v using LocalizedModule.induction_on with | h v s =>
    change algebraMap Q Qq (f i) • LocalizedModule.mk v s = 0
    rw [IsScalarTower.algebraMap_smul Qq, LocalizedModule.smul'_mk, hfM i v,
      LocalizedModule.zero_mk]
  exact cohomologicalSupportDim_localizedModule_le q f hfq ρ hρ hρmax M hfM
    (finite_canonicalKoszulExtSum_of_isRegularLocalRing f ρ hρ hfM)
    (finite_canonicalKoszulExtSum_of_isRegularLocalRing fq ρq hρq hfMq)

private noncomputable def localizedModuleEquivAtPrime
    {Q : Type u} {A : Type v} [CommRing Q] [CommRing A] [Algebra Q A]
    (π : Q →+* A) (hAlg : algebraMap Q A = π) (hπ : Function.Surjective π)
    (p : Ideal A) [p.IsPrime] :
    let q := p.comap π
    let _ : Algebra (Localization.AtPrime q) (Localization.AtPrime p) :=
      (Localization.localRingHom q p π rfl).toAlgebra
    LocalizedModule q.primeCompl A ≃ₗ[Localization.AtPrime q] Localization.AtPrime p := by
  intro q _
  let Qq := Localization.AtPrime q
  let Ap := Localization.AtPrime p
  have _ : IsScalarTower Q Qq Ap := ⟨fun r z y ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    change (Localization.localRingHom q p π rfl) (algebraMap Q Qq r) *
      (algebraMap Qq Ap z * y) = r • z • y
    rw [Localization.localRingHom_to_map, ← DFunLike.congr_fun hAlg r,
      ← Algebra.smul_def, ← Algebra.smul_def, IsScalarTower.algebraMap_smul A]⟩
  let g : A →ₗ[Q] Ap := (IsScalarTower.toAlgHom Q A Ap).toLinearMap
  have hg : IsLocalizedModule q.primeCompl g :=
    { map_units := fun s ↦ by
        rw [Module.End.isUnit_iff]
        have hu := IsLocalization.map_units Ap (⟨π s.1, s.2⟩ : p.primeCompl)
        refine ⟨fun x y hxy ↦ hu.mul_left_cancel ?_,
          fun y ↦ ⟨((hu.unit⁻¹ : Apˣ) : Ap) * y, ?_⟩⟩
        · change (s : Q) • x = (s : Q) • y at hxy
          have hs_eq (z : Ap) : (s : Q) • z = algebraMap A Ap (π s.1) * z := by
            rw [← IsScalarTower.algebraMap_smul A (s : Q) z, Algebra.smul_def, hAlg]
          change algebraMap A Ap (π s.1) * x = algebraMap A Ap (π s.1) * y
          rw [← hs_eq x, ← hs_eq y]
          exact hxy
        · change s • (((hu.unit⁻¹ : Apˣ) : Ap) * y) = y
          rw [Submonoid.smul_def, ← IsScalarTower.algebraMap_smul A, Algebra.smul_def, hAlg,
            ← mul_assoc]
          exact (congrArg (· * y) hu.mul_val_inv).trans (one_mul y)
      surj := fun y ↦ by
        obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj p.primeCompl y
        obtain ⟨s, hs⟩ := hπ t.1
        refine ⟨⟨a, (⟨s, fun hsq ↦ t.2 (hs ▸ Ideal.mem_comap.mp hsq)⟩ : q.primeCompl)⟩, ?_⟩
        change (⟨s, fun hsq ↦ t.2 (hs ▸ Ideal.mem_comap.mp hsq)⟩ : q.primeCompl) • y =
          algebraMap A Ap a
        rw [Submonoid.smul_def, ← IsScalarTower.algebraMap_smul A, Algebra.smul_def, hAlg, hs,
          mul_comm]
        exact ht
      exists_of_eq := fun {a₁ a₂} h ↦ by
        obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists p.primeCompl Ap).mp h
        obtain ⟨c, hc⟩ := hπ t.1
        exact ⟨(⟨c, fun hcq ↦ t.2 (hc ▸ Ideal.mem_comap.mp hcq)⟩ : q.primeCompl), by
          rw [Submonoid.smul_def, Submonoid.smul_def, Algebra.smul_def, Algebra.smul_def,
            hAlg, hc]
          exact ht⟩ }
  let _ : IsLocalizedModule q.primeCompl g := hg
  let e0 : LocalizedModule q.primeCompl A ≃ₗ[Q] Ap := IsLocalizedModule.iso q.primeCompl g
  exact
    { toAddEquiv := e0.toAddEquiv
      map_smul' := fun z x ↦ by
        obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
        have hmul : algebraMap Q Qq (s : Q) * IsLocalization.mk' Qq r s = algebraMap Q Qq r := by
          rw [IsLocalization.mk'_eq_mul_mk'_one, mul_left_comm,
            ← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_self', mul_one]
        have hs_eq : s • e0 (IsLocalization.mk' Qq r s • x) =
            s • (IsLocalization.mk' Qq r s • e0 x) := by
          rw [Submonoid.smul_def, Submonoid.smul_def, ← e0.map_smul,
            ← IsScalarTower.algebraMap_smul Qq, smul_smul, hmul,
            IsScalarTower.algebraMap_smul Qq, e0.map_smul,
            ← IsScalarTower.algebraMap_smul Qq (s : Q), smul_smul, hmul,
            IsScalarTower.algebraMap_smul Qq]
        exact IsLocalizedModule.smul_injective g s hs_eq }

/-- **Fixed-base-change localization bound for local regular presentations**: for any
`IsLocalRegularPresentation Q A π` with `RingHom.ker π = Ideal.span (Set.range f)` and any prime
ideal `p` of `A`, base-changing to `Q_q` (`q := p.comap π`) satisfies
`cohomologicalSupportDim Q_q (algebraMap Q Q_q ∘ f) (IsLocalRing.residue Q_q) A_p ≤
cohomologicalSupportDim Q f (IsLocalRing.residue Q) A`. -/
theorem cohomologicalSupportDim_localization_baseChange_le
    {Q : Type u} {A : Type v} [CommRing Q] [IsRegularLocalRing Q] [CommRing A] [IsLocalRing A]
    (π : Q →+* A) (hpres : IsLocalRegularPresentation Q A π)
    {n : ℕ} (f : Fin n → Q) (hker : RingHom.ker π = Ideal.span (Set.range f))
    (p : Ideal A) [p.IsPrime] :
    let q := p.comap π
    let Qq := Localization.AtPrime q
    let fq := algebraMap Q Qq ∘ f
    let ρq := IsLocalRing.residue Qq
    let Ap := Localization.AtPrime p
    let _ : Module Q A := π.toAlgebra.toModule
    let _ : Module Qq Ap := (Localization.localRingHom q p π rfl).toAlgebra.toModule
    have hfq : ∀ i, f i ∈ q := fun i ↦ by
      change π (f i) ∈ p
      have hfi : f i ∈ RingHom.ker π := hker ▸ Ideal.subset_span ⟨i, rfl⟩
      rw [RingHom.mem_ker.mp hfi]; exact p.zero_mem
    have hρQ : ∀ i, IsLocalRing.residue Q (f i) = 0 := fun i ↦
      (IsLocalRing.residue_eq_zero_iff _).mpr
        (Ideal.pow_le_self (by omega : 2 ≠ 0) (hpres.ker_le_sq (hker ▸ Ideal.subset_span ⟨i, rfl⟩)))
    have hρq : ∀ i, ρq (fq i) = 0 := fun i ↦ by
      change IsLocalRing.residue Qq (algebraMap Q Qq (f i)) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q (f i)).mpr (hfq i)
    cohomologicalSupportDim Qq fq ρq Ap hρq ≤
      cohomologicalSupportDim Q f (IsLocalRing.residue Q) A hρQ := by
  intro q Qq fq ρq Ap _ _ hfq hρQ hρq
  let _ : Algebra Q A := π.toAlgebra
  let _ : Algebra Qq Ap := (Localization.localRingHom q p π rfl).toAlgebra
  have _ : Module.Finite Q A :=
    Module.Finite.of_surjective (Algebra.linearMap Q A) hpres.surjective
  have hfA : ∀ i (a : A), f i • a = 0 := fun i a ↦ by
    change π (f i) * a = 0
    have hfi : f i ∈ RingHom.ker π := hker ▸ Ideal.subset_span ⟨i, rfl⟩
    rw [RingHom.mem_ker.mp hfi, zero_mul]
  have hfAp : ∀ i (a : Ap), fq i • a = 0 := fun i a ↦ by
    dsimp only [fq]
    rw [Algebra.smul_def]
    change (Localization.localRingHom q p π rfl) (algebraMap Q Qq (f i)) * a = 0
    rw [Localization.localRingHom_to_map]
    have hfi : f i ∈ RingHom.ker π := hker ▸ Ideal.subset_span ⟨i, rfl⟩
    rw [RingHom.mem_ker.mp hfi, map_zero, zero_mul]
  let eQA := localizedModuleEquivAtPrime π rfl hpres.surjective p
  rw [cohomologicalSupportDim_eq_of_linearEquiv fq ρq hρq hfAp eQA.symm]
  exact cohomologicalSupportDim_localizedModule_le_of_isRegularLocalRing q f hfq
    (IsLocalRing.residue Q) hρQ (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx) A hfA

/-- **Quotient-ring localization dimension bound**: over a regular local ring `Q`, for
`A = Q ⧸ Ideal.span (Set.range f)` and any prime `p` of `A` (`q := p.comap (Ideal.Quotient.mk _)`),
`cohomologicalSupportDim Q_q (algebraMap Q Q_q ∘ f) (IsLocalRing.residue Q_q) A_p ≤
cohomologicalSupportDim Q f (IsLocalRing.residue Q) A`. -/
theorem cohomologicalSupportDim_localization_quotient_le
    {Q : Type u} [CommRing Q] [IsRegularLocalRing Q] {n : ℕ} (f : Fin n → Q)
    (hf_mem : ∀ i, f i ∈ IsLocalRing.maximalIdeal Q)
    (p : Ideal (Q ⧸ Ideal.span (Set.range f))) [p.IsPrime] :
    let I := Ideal.span (Set.range f)
    let A := Q ⧸ I
    let q := p.comap (Ideal.Quotient.mk I)
    let Qq := Localization.AtPrime q
    let fq := algebraMap Q Qq ∘ f
    let ρq := IsLocalRing.residue Qq
    let Ap := Localization.AtPrime p
    let _ : Module Qq Ap :=
      (Localization.localRingHom q p (Ideal.Quotient.mk I) rfl).toAlgebra.toModule
    have hfq : ∀ i, f i ∈ q := fun i ↦ by
      change Ideal.Quotient.mk I (f i) ∈ p
      have hfi : f i ∈ I := Ideal.subset_span ⟨i, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hfi]; exact p.zero_mem
    have hρQ : ∀ i, IsLocalRing.residue Q (f i) = 0 := fun i ↦
      (IsLocalRing.residue_eq_zero_iff _).mpr (hf_mem i)
    have hρq : ∀ i, ρq (fq i) = 0 := fun i ↦ by
      change IsLocalRing.residue Qq (algebraMap Q Qq (f i)) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q (f i)).mpr (hfq i)
    cohomologicalSupportDim Qq fq ρq Ap hρq ≤
      cohomologicalSupportDim Q f (IsLocalRing.residue Q) A hρQ := by
  intro I A q Qq fq ρq Ap _ hfq hρQ hρq
  let _ : Algebra Qq Ap := (Localization.localRingHom q p (Ideal.Quotient.mk I) rfl).toAlgebra
  have _ : Module.Finite Q A :=
    Module.Finite.of_surjective (Submodule.mkQ I) (Submodule.mkQ_surjective I)
  have hfA : ∀ i (a : A), f i • a = 0 := fun i a ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hfAp : ∀ i (a : Ap), fq i • a = 0 := fun i a ↦ by
    dsimp only [fq]
    rw [Algebra.smul_def]
    change (Localization.localRingHom q p (Ideal.Quotient.mk I) rfl)
      (algebraMap Q Qq (f i)) * a = 0
    rw [Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.mpr (show f i ∈ I from Ideal.subset_span ⟨i, rfl⟩),
      map_zero, zero_mul]
  let eQA := localizedModuleEquivAtPrime (Ideal.Quotient.mk I)
    (Ideal.Quotient.algebraMap_eq I) Ideal.Quotient.mk_surjective p
  rw [cohomologicalSupportDim_eq_of_linearEquiv fq ρq hρq hfAp eQA.symm]
  exact cohomologicalSupportDim_localizedModule_le_of_isRegularLocalRing q f hfq
    (IsLocalRing.residue Q) hρQ (fun _ hx ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hx) A hfA

private lemma reduce_local_regular_presentation_step (B : Type v) [CommRing B] [IsLocalRing B]
    {k : ℕ} (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (η : R →+* B) (hη : Function.Surjective η)
    (g : Fin (k + 1) → R) (hg : RingHom.ker η = Ideal.span (Set.range g))
    {i₀ : Fin (k + 1)} (hi₀ : g i₀ ∉ IsLocalRing.maximalIdeal R ^ 2) :
    ∃ (Rbar : Type u) (_ : CommRing Rbar) (_ : IsRegularLocalRing Rbar)
      (ηbar : Rbar →+* B) (gbar : Fin k → Rbar)
      (hρbar : ∀ j, IsLocalRing.residue Rbar (gbar j) = 0),
      Function.Surjective ηbar ∧
      RingHom.ker ηbar = Ideal.span (Set.range gbar) ∧
      (let _ : Module Rbar B := ηbar.toAlgebra.toModule
       let _ : Module R B := η.toAlgebra.toModule
       have hρ : ∀ i, IsLocalRing.residue R (g i) = 0 := fun i ↦
         (IsLocalRing.residue_eq_zero_iff _).mpr
           (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top η)
             (hg ▸ Ideal.subset_span ⟨i, rfl⟩))
       cohomologicalSupportDim Rbar gbar (IsLocalRing.residue Rbar) B hρbar ≤
         cohomologicalSupportDim R g (IsLocalRing.residue R) B hρ) := by
  have hρ : ∀ i, IsLocalRing.residue R (g i) = 0 := fun i ↦
    (IsLocalRing.residue_eq_zero_iff _).mpr
      (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top η) (hg ▸ Ideal.subset_span ⟨i, rfl⟩))
  let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap i₀ (Fin.last k)
  let g₁ : Fin (k + 1) → R := g ∘ e
  let x := g₁ (Fin.last k)
  have hx_eq : x = g i₀ := by simp [x, g₁, e]
  have hx_ker : x ∈ RingHom.ker η := by rw [hx_eq, hg]; exact Ideal.subset_span ⟨i₀, rfl⟩
  have hxm : x ∈ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top η) hx_ker
  have hx2 : x ∉ IsLocalRing.maximalIdeal R ^ 2 := hx_eq ▸ hi₀
  let Rbar := R ⧸ Ideal.span {x}
  have _ : IsRegularLocalRing Rbar :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
  let ηbar : Rbar →+* B := Ideal.Quotient.lift (Ideal.span {x}) η fun _ ha ↦
    RingHom.mem_ker.mp ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_ker)) ha)
  have hηbar : Function.Surjective ηbar := fun b ↦ by
    obtain ⟨r, rfl⟩ := hη b; exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.lift_mk _ _ _⟩
  let gbar : Fin k → Rbar := Ideal.Quotient.mk (Ideal.span {x}) ∘ Fin.init g₁
  have hgbar : RingHom.ker ηbar = Ideal.span (Set.range gbar) := by
    apply le_antisymm
    · intro a ha
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      dsimp only [ηbar] at ha
      rw [RingHom.mem_ker, Ideal.Quotient.lift_mk, ← RingHom.mem_ker, hg] at ha
      have hr1 : r ∈ Ideal.span (Set.range g₁) := by
        rwa [Set.range_comp, e.surjective.range_eq, Set.image_univ]
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr1
      rw [Fin.sum_univ_castSucc] at hc
      have ha_eq : Ideal.Quotient.mk (Ideal.span {x}) r =
          ∑ j : Fin k, Ideal.Quotient.mk (Ideal.span {x}) (c j.castSucc) * gbar j := by
        rw [← hc, map_add, map_sum]
        have hx0 : Ideal.Quotient.mk (Ideal.span {x}) (c (Fin.last k) * g₁ (Fin.last k)) =
            0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)
        rw [hx0, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]; rfl
      rw [ha_eq]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
      dsimp only [gbar, ηbar]
      rw [SetLike.mem_coe, RingHom.mem_ker, Function.comp_apply, Ideal.Quotient.lift_mk,
        ← RingHom.mem_ker, hg]
      exact Ideal.subset_span ⟨e j.castSucc, rfl⟩
  have hρbar_res : ∀ j, IsLocalRing.residue Rbar (gbar j) = 0 := fun j ↦
    (IsLocalRing.residue_eq_zero_iff _).mpr
      (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ηbar) (hgbar ▸ Ideal.subset_span ⟨j, rfl⟩))
  refine ⟨Rbar, inferInstance, ‹_›, ηbar, gbar, hρbar_res, hηbar, hgbar, ?_⟩
  dsimp only
  let _ : Algebra R B := η.toAlgebra
  let _ : Algebra Rbar B := ηbar.toAlgebra
  have _ : IsScalarTower R Rbar B := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ by
    change η r = ηbar (Ideal.Quotient.mk (Ideal.span {x}) r)
    rw [Ideal.Quotient.lift_mk])
  have _ : Module.Finite R B := Module.Finite.of_surjective (Algebra.linearMap R B) hη
  have hρ₁ : ∀ i, IsLocalRing.residue R (g₁ i) = 0 := fun i ↦ hρ (e i)
  have hfB : ∀ i (b : B), g₁ i • b = 0 := fun i b ↦ by
    change η (g₁ i) * b = 0
    have hgi : g₁ i ∈ RingHom.ker η := by rw [hg]; exact Ideal.subset_span ⟨e i, rfl⟩
    rw [RingHom.mem_ker.mp hgi, zero_mul]
  have hfbarB : ∀ i (b : B), gbar i • b = 0 := fun i b ↦ by
    change ηbar (gbar i) * b = 0
    have hgi : gbar i ∈ RingHom.ker ηbar := by rw [hgbar]; exact Ideal.subset_span ⟨i, rfl⟩
    rw [RingHom.mem_ker.mp hgi, zero_mul]
  let ρbar : Rbar →+* IsLocalRing.ResidueField R :=
    Ideal.Quotient.lift (Ideal.span {x}) (IsLocalRing.residue R) fun _ ha ↦
      (Ideal.mem_span_singleton.mp ha).elim fun _ hr ↦ by
        rw [hr, map_mul, hρ₁ (Fin.last k), zero_mul]
  have hρbar_surj : Function.Surjective ρbar := fun y ↦ by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.lift_mk _ _ _⟩
  let σ : IsLocalRing.ResidueField Rbar ≃+* IsLocalRing.ResidueField R :=
    (Ideal.quotEquivOfEq (IsLocalRing.ker_eq_maximalIdeal ρbar hρbar_surj).symm).trans
      (RingHom.quotientKerEquivOfSurjective hρbar_surj)
  have hσ_comp : σ.toRingHom.comp (IsLocalRing.residue Rbar) = ρbar := RingHom.ext fun r ↦ by
    change ((Ideal.quotEquivOfEq (IsLocalRing.ker_eq_maximalIdeal ρbar hρbar_surj).symm).trans
      (RingHom.quotientKerEquivOfSurjective hρbar_surj))
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Rbar) r) = ρbar r
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  have hq := cohomologicalSupportDim_quotient_last_le (Q := R) (f := g₁)
    hxm hx2 (IsLocalRing.residue R) hρ₁ (fun _ hy ↦ (IsLocalRing.residue_eq_zero_iff _).mpr hy)
    B hfB
  have heq_field :=
    cohomologicalSupportDim_comp_fieldEquiv gbar σ (IsLocalRing.residue Rbar) hρbar_res
      B hfbarB
  have hρbar_map : ∀ i, ρbar (gbar i) = 0 := fun i ↦ by
    change ρbar (Ideal.Quotient.mk (Ideal.span {x}) (Fin.init g₁ i)) = 0
    rw [Ideal.Quotient.lift_mk]; exact hρ₁ i.castSucc
  have heq_hom := cohomologicalSupportDim_congr_hom gbar hσ_comp
    (fun i ↦ by simp [hρbar_res i]) hρbar_map B
  have hperm := cohomologicalSupportDim_comp_equiv e g (IsLocalRing.residue R) hρ (fun i b ↦ by
    change η (g i) * b = 0
    have hgi : g i ∈ RingHom.ker η := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    rw [RingHom.mem_ker.mp hgi, zero_mul])
  calc cohomologicalSupportDim Rbar gbar (IsLocalRing.residue Rbar) B hρbar_res
    _ = cohomologicalSupportDim Rbar gbar ρbar B hρbar_map := by rw [← heq_field, heq_hom]
    _ ≤ cohomologicalSupportDim R g₁ (IsLocalRing.residue R) B hρ₁ := hq
    _ = cohomologicalSupportDim R g (IsLocalRing.residue R) B hρ := hperm

private lemma reduce_local_regular_presentation (B : Type v) [CommRing B] [IsLocalRing B] :
    ∀ (m : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
      (η : R →+* B) (_ : Function.Surjective η)
      (g : Fin m → R) (hg : RingHom.ker η = Ideal.span (Set.range g)),
      ∃ (m' : ℕ) (R' : Type u) (_ : CommRing R') (_ : IsRegularLocalRing R')
        (η' : R' →+* B) (g' : Fin m' → R')
        (hρ' : ∀ i, IsLocalRing.residue R' (g' i) = 0),
        Function.Surjective η' ∧
        RingHom.ker η' = Ideal.span (Set.range g') ∧
        (∀ i, g' i ∈ IsLocalRing.maximalIdeal R' ^ 2) ∧
        (let _ : Module R' B := η'.toAlgebra.toModule
         let _ : Module R B := η.toAlgebra.toModule
         have hρ : ∀ i, IsLocalRing.residue R (g i) = 0 := fun i ↦
           (IsLocalRing.residue_eq_zero_iff _).mpr
             (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top η)
               (hg ▸ Ideal.subset_span ⟨i, rfl⟩))
         cohomologicalSupportDim R' g' (IsLocalRing.residue R') B hρ' ≤
           cohomologicalSupportDim R g (IsLocalRing.residue R) B hρ) := by
  intro m
  induction m with
  | zero =>
    intro R instCR instReg η hη g hg
    exact ⟨0, R, instCR, instReg, η, g, (fun i ↦ Fin.elim0 i), hη, hg,
      (fun i ↦ Fin.elim0 i), le_rfl⟩
  | succ k ih =>
    intro R instCR instReg η hη g hg
    have hρ : ∀ i, IsLocalRing.residue R (g i) = 0 := fun i ↦
      (IsLocalRing.residue_eq_zero_iff _).mpr
        (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top η) (hg ▸ Ideal.subset_span ⟨i, rfl⟩))
    by_cases hsq : ∀ i : Fin (k + 1), g i ∈ IsLocalRing.maximalIdeal R ^ 2
    · exact ⟨k + 1, R, instCR, instReg, η, g, hρ, hη, hg, hsq, le_rfl⟩
    · push Not at hsq
      obtain ⟨i₀, hi₀⟩ := hsq
      obtain ⟨Rbar, instCRbar, instRegbar, ηbar, gbar, _, hηbar, hgbar, hdim_step⟩ :=
        reduce_local_regular_presentation_step B R η hη g hg hi₀
      obtain ⟨m', R', instCR', instReg', η', g', hρ', hη', hg', hsq', hdim_ih⟩ :=
        ih Rbar ηbar hηbar gbar hgbar
      refine ⟨m', R', instCR', instReg', η', g', hρ', hη', hg', hsq', ?_⟩
      dsimp only at hdim_ih hdim_step ⊢
      exact le_trans hdim_ih hdim_step

private lemma extract_minimal_generators {R' : Type u} [CommRing R'] [IsLocalRing R']
    [IsNoetherianRing R'] {m' : ℕ} (g' : Fin m' → R') :
    ∃ (m₀ : ℕ) (ι : Fin m₀ ↪ Fin m'),
      Ideal.span (Set.range (g' ∘ ι)) = Ideal.span (Set.range g') ∧
      ∀ i : Fin m₀, (g' ∘ ι) i ∉ Ideal.span ((g' ∘ ι) '' {j | j ≠ i}) := by
  classical
  let I : Ideal R' := Ideal.span (Set.range g')
  let _ : Module (IsLocalRing.ResidueField R')
      (↥I ⧸ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I))) :=
    inferInstanceAs (Module (R' ⧸ IsLocalRing.maximalIdeal R') _)
  let _ : IsScalarTower R' (IsLocalRing.ResidueField R')
      (↥I ⧸ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I))) :=
    inferInstanceAs (IsScalarTower R' (R' ⧸ IsLocalRing.maximalIdeal R') _)
  let v : Fin m' → ↥I := fun j ↦ ⟨g' j, Ideal.subset_span ⟨j, rfl⟩⟩
  let vbar : Fin m' → (↥I ⧸ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I))) :=
    fun j ↦ Submodule.Quotient.mk (v j)
  obtain ⟨κ, a, ha_inj, hspan_k, hli⟩ :=
    exists_linearIndependent' (IsLocalRing.ResidueField R') vbar
  have _ : Finite κ := Finite.of_injective a ha_inj
  let _ := Fintype.ofFinite κ
  let m₀ := Fintype.card κ
  let eκ : Fin m₀ ≃ κ := (Fintype.equivFin κ).symm
  let ι : Fin m₀ ↪ Fin m' := ⟨a ∘ eκ, ha_inj.comp eκ.injective⟩
  let v' : Fin m₀ → ↥I := v ∘ ι
  have hli' :
      let _ : Module (IsLocalRing.ResidueField R')
          (↥I ⧸ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I))) :=
        inferInstanceAs (Module (R' ⧸ IsLocalRing.maximalIdeal R') _)
      LinearIndependent (IsLocalRing.ResidueField R')
        (fun i : Fin m₀ ↦ (Submodule.Quotient.mk (v' i) :
          ↥I ⧸ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I)))) := by
    have : (fun i : Fin m₀ ↦ (Submodule.Quotient.mk (v' i) :
        ↥I ⧸ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I)))) = (vbar ∘ a) ∘ eκ := rfl
    rw [this]; exact hli.comp eκ eκ.injective
  have hv_span : Submodule.span R' (Set.range v) = ⊤ := by
    refine eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    rw [show (⟨x, hx⟩ : I) = ∑ j : Fin m', c j • v j from
      Subtype.ext (by simpa [smul_eq_mul] using hc.symm)]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have _ : Module.Finite R' ↥I :=
    Module.Finite.of_fg (Submodule.FG.of_le Module.Finite.fg_top le_top)
  have hv'_span : Submodule.span R' (Set.range v') = ⊤ := by
    refine eq_top_iff.mpr (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (IsLocalRing.ringJacobson_eq_maximalIdeal R').ge ?_)
    nth_rw 1 [← hv_span]; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hmem_ι : vbar j ∈
        Submodule.span (IsLocalRing.ResidueField R') (Set.range (fun i : Fin m₀ ↦ vbar (ι i))) := by
      rw [show Set.range (fun i : Fin m₀ ↦ vbar (ι i)) = Set.range (vbar ∘ a) by
        change Set.range ((vbar ∘ a) ∘ eκ) = Set.range (vbar ∘ a)
        rw [Set.range_comp, eκ.surjective.range_eq, Set.image_univ], hspan_k]
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨d, hd⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (IsLocalRing.ResidueField R')).mp hmem_ι
    choose q hq using fun i : Fin m₀ ↦ IsLocalRing.residue_surjective (d i)
    have hmk_eq : (Submodule.Quotient.mk (∑ i : Fin m₀, q i • v' i) :
        ↥I ⧸ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I))) = vbar j := by
      rw [← Submodule.mkQ_apply, map_sum]
      have ht : ∀ i : Fin m₀,
          Submodule.mkQ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I)) (q i • v' i) =
            d i • vbar (ι i) := fun i ↦ by
        have hsmul : IsLocalRing.residue R' (q i) •
            (Submodule.Quotient.mk (v' i) :
              ↥I ⧸ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I))) =
            q i • (Submodule.Quotient.mk (v' i) :
              ↥I ⧸ (IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I))) := by
          rw [← IsLocalRing.ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, ← hsmul, hq i]; rfl
      simp_rw [ht]; exact hd
    have hdiff : v j - ∑ i : Fin m₀, q i • v' i ∈
        IsLocalRing.maximalIdeal R' • (⊤ : Submodule R' ↥I) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hmk_eq]; exact sub_self _
    have hsum : (∑ i : Fin m₀, q i • v' i) ∈ Submodule.span R' (Set.range v') :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact Submodule.mem_sup.mpr ⟨_, hsum, _, hdiff, add_sub_cancel _ _⟩
  refine ⟨m₀, ι, le_antisymm (Ideal.span_le.mpr fun _ ⟨i, h⟩ ↦ h ▸ Ideal.subset_span ⟨ι i, rfl⟩)
      (Ideal.span_le.mpr fun _ ⟨j, h⟩ ↦ ?_), fun i hmem ↦ ?_⟩
  · have hvj : v j ∈ Submodule.span R' (Set.range v') := by rw [hv'_span]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R').mp hvj
    have hval : g' j = ∑ i : Fin m₀, c i * (g' ∘ ι) i := by
      have h0 := congrArg Subtype.val hc.symm
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, smul_eq_mul] at h0
      exact h0
    rw [← h, hval]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · have hle : Ideal.span ((g' ∘ ι) '' {j | j ≠ i}) ≤
        Ideal.span (Set.range fun j : Fin m₀ ↦ if j = i then 0 else (g' ∘ ι) j) :=
      Ideal.span_le.mpr fun _ ⟨j, hj, h⟩ ↦
        h ▸ Ideal.subset_span ⟨j, ite_eq_right_iff.mpr fun hji ↦ absurd hji hj⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hle hmem)
    let d : Fin m₀ → R' := fun j ↦ if j = i then -1 else c j
    have hsum0 : ∑ j : Fin m₀, d j • v' j = 0 := by
      apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
        Submodule.coe_zero, smul_eq_mul]
      change ∑ j : Fin m₀, d j * (g' ∘ ι) j = 0
      have hsplit : ∑ j : Fin m₀, d j * (g' ∘ ι) j =
          -(g' ∘ ι) i + ∑ j : Fin m₀, c j * (if j = i then 0 else (g' ∘ ι) j) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ d j * (g' ∘ ι) j) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ c j * (if j = i then 0 else (g' ∘ ι) j))
            (Finset.mem_univ i)]
        simp only [d, ↓reduceIte, neg_one_mul, mul_zero, zero_add]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji]
      rw [hsplit, hc, neg_add_cancel]
    have h1 : (-1 : R') ∈ IsLocalRing.maximalIdeal R' := by
      simpa [d] using mem_maximalIdeal_of_sum_smul_eq_zero hli' hsum0 i
    exact (IsLocalRing.maximalIdeal.isMaximal R').ne_top
      ((Ideal.eq_top_iff_one _).mpr (neg_mem_iff.mp h1))

/-- **Localization Monotonicity**: given a local regular presentation
`π : Q →+* A` with `RingHom.ker π = Ideal.span (Set.range f)` and any prime ideal `p` of `A`,
there exist a regular local ring `Q'` (`Type u`), a minimal local regular presentation
`π' : Q' →+* Localization.AtPrime p`, and a minimal generating tuple `f' : Fin m → Q'` of
`RingHom.ker π'` such that `cohomologicalSupportDim Q' f' (IsLocalRing.residue Q')
(Localization.AtPrime p) ≤ cohomologicalSupportDim Q f (IsLocalRing.residue Q) A`. -/
theorem cohomologicalSupportDim_localization_le
    {Q : Type u} {A : Type v} [CommRing Q] [IsRegularLocalRing Q] [CommRing A] [IsLocalRing A]
    (π : Q →+* A) (hpres : IsLocalRegularPresentation Q A π)
    {n : ℕ} (f : Fin n → Q) (hker : RingHom.ker π = Ideal.span (Set.range f))
    (p : Ideal A) [p.IsPrime] :
    ∃ (m : ℕ) (Q' : Type u) (_ : CommRing Q') (_ : IsRegularLocalRing Q')
      (π' : Q' →+* Localization.AtPrime p) (f' : Fin m → Q')
      (hρ' : ∀ i, IsLocalRing.residue Q' (f' i) = 0),
      let _ : Module Q' (Localization.AtPrime p) := π'.toAlgebra.toModule
      let _ : Module Q A := π.toAlgebra.toModule
      have hρQ : ∀ i, IsLocalRing.residue Q (f i) = 0 := fun i ↦
        (IsLocalRing.residue_eq_zero_iff _).mpr
          (Ideal.pow_le_self (by omega : 2 ≠
            0) (hpres.ker_le_sq (hker ▸ Ideal.subset_span ⟨i, rfl⟩)))
      IsLocalRegularPresentation Q' (Localization.AtPrime p) π' ∧
      RingHom.ker π' = Ideal.span (Set.range f') ∧
      (∀ i, f' i ∉ Ideal.span (f' '' {j | j ≠ i})) ∧
      cohomologicalSupportDim Q' f' (IsLocalRing.residue Q') (Localization.AtPrime p) hρ' ≤
        cohomologicalSupportDim Q f (IsLocalRing.residue Q) A hρQ := by
  let q := p.comap π
  let Qq := Localization.AtPrime q
  let Ap := Localization.AtPrime p
  let fq := algebraMap Q Qq ∘ f
  let πq := Localization.localRingHom q p π rfl
  have _ : IsRegularLocalRing Qq := IsRegularRing.isRegularLocalRing_localization q
  have hπq_surj : Function.Surjective πq := fun y ↦ by
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
    obtain ⟨r, rfl⟩ := hpres.surjective a
    obtain ⟨s, hs⟩ := hpres.surjective t.1
    refine ⟨IsLocalization.mk' Qq r
      (⟨s, fun hsq ↦ t.2 (hs ▸ Ideal.mem_comap.mp hsq)⟩ : q.primeCompl), ?_⟩
    change πq (IsLocalization.mk' Qq r ⟨s, _⟩) = IsLocalization.mk' Ap (π r) t
    rw [Localization.localRingHom_mk']; congr 1; exact Subtype.ext hs
  have hπq_ker : RingHom.ker πq = Ideal.span (Set.range fq) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      rw [RingHom.mem_ker] at hz
      change πq (IsLocalization.mk' Qq r s) = 0 at hz
      rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz
      obtain ⟨t, ht⟩ := hz
      obtain ⟨c, hc⟩ := hpres.surjective t.1
      have hcr : π (c * r) = 0 := by rw [map_mul, hc]; exact ht
      have hmap : algebraMap Q Qq (c * r) ∈ Ideal.span (Set.range fq) := by
        have hsub : Ideal.map (algebraMap Q Qq) (Ideal.span (Set.range f)) =
            Ideal.span (Set.range fq) := by rw [Ideal.map_span, ← Set.range_comp]
        rw [← hsub]; exact Ideal.mem_map_of_mem _ (hker ▸ hcr)
      let c' : q.primeCompl := ⟨c, fun hcq ↦ t.2 (hc ▸ Ideal.mem_comap.mp hcq)⟩
      have hz_eq : IsLocalization.mk' Qq r s =
          IsLocalization.mk' Qq 1 (c' * s) * algebraMap Q Qq (c * r) := by
        rw [← IsLocalization.mk'_cancel r s c', IsLocalization.mk'_eq_mul_mk'_one,
          mul_comm (IsLocalization.mk' Qq 1 (c' * s)), mul_comm s c', mul_comm r (c' : Q)]
      change IsLocalization.mk' Qq r s ∈ Ideal.span (Set.range fq)
      rw [hz_eq]; exact Ideal.mul_mem_left _ _ hmap
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      dsimp only [fq]
      rw [SetLike.mem_coe, RingHom.mem_ker, Function.comp_apply, Localization.localRingHom_to_map]
      have hfi : π (f i) = 0 := RingHom.mem_ker.mp (hker ▸ Ideal.subset_span ⟨i, rfl⟩)
      rw [hfi, map_zero]
  obtain ⟨m', R', instCR', instReg', η', g', hρg', hη'_surj, hg'_ker, hsq', hred_dim⟩ :=
    reduce_local_regular_presentation Ap n Qq πq hπq_surj fq hπq_ker
  obtain ⟨m₀, ι, hspan_min, hmin_gen⟩ := extract_minimal_generators g'
  let f' := g' ∘ ι
  let _ : Algebra R' Ap := η'.toAlgebra
  have _ : Module.Finite R' Ap :=
    Module.Finite.of_surjective (Algebra.linearMap R' Ap) hη'_surj
  have hf'Ap : ∀ i (a : Ap), g' i • a = 0 := fun i a ↦ by
    change η' (g' i) * a = 0
    have hgi : g' i ∈ RingHom.ker η' := hg'_ker ▸ Ideal.subset_span ⟨i, rfl⟩
    rw [RingHom.mem_ker.mp hgi, zero_mul]
  have hpres' : IsLocalRegularPresentation R' Ap η' :=
    { surjective := hη'_surj
      ker_le_sq := by rw [hg'_ker, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hsq' i }
  have hker' : RingHom.ker η' = Ideal.span (Set.range f') := hg'_ker.trans hspan_min.symm
  have hρ' : ∀ i, IsLocalRing.residue R' (f' i) = 0 := fun i ↦ hρg' (ι i)
  have hbase := cohomologicalSupportDim_localization_baseChange_le π hpres f hker p
  have hdrop := cohomologicalSupportDim_le_of_injective ι g'
    (IsLocalRing.residue R') hρg' hf'Ap
  refine ⟨m₀, R', instCR', instReg', η', f', hρ', hpres', hker', hmin_gen, ?_⟩
  dsimp only [q, Qq, Ap, fq, πq, f'] at hred_dim hbase ⊢
  exact le_trans hdrop (le_trans hred_dim hbase)

end LocalizationMonotonicity

/-! ### 2. Concrete `[Nontrivial]` Strict-Drop Witness -/

section Witnesses

private lemma zmodTwo_powerSeries_isPermutableWeaklyRegular :
    let R := PowerSeries (ZMod 2)
    let Q := PowerSeries R
    let x : Fin 2 → Q := ![PowerSeries.X, PowerSeries.C PowerSeries.X]
    IsPermutableWeaklyRegular Q x := by
  intro R Q x
  have hxm : ∀ v : Fin 2, x v ∈ IsLocalRing.maximalIdeal Q := fun v ↦ by
    fin_cases v
    · exact TauCeti.PowerSeries.X_mem_maximalIdeal (R := R)
    · change PowerSeries.C (PowerSeries.X : R) ∈ IsLocalRing.maximalIdeal Q
      rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
        PowerSeries.constantCoeff_C]
      exact TauCeti.PowerSeries.X_mem_maximalIdeal (R := ZMod 2)
  have hreg : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn x) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
      RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨fun _ _ h ↦ mul_left_cancel₀ PowerSeries.X_ne_zero h, fun u₁ u₂ hu ↦ ?_⟩
    rw [← sub_eq_zero, ← smul_sub] at hu
    suffices h0 : u₁ - u₂ = 0 from sub_eq_zero.mp h0
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (u₁ - u₂)
    rw [← hg, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      ← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top,
      Ideal.mem_span_singleton] at hu
    change PowerSeries.X ∣ PowerSeries.C PowerSeries.X * g at hu
    rw [PowerSeries.X_dvd_iff, map_mul, PowerSeries.constantCoeff_C] at hu
    have hc : PowerSeries.constantCoeff g = 0 :=
      (mul_eq_zero.mp hu).resolve_left PowerSeries.X_ne_zero
    rw [← hg, Submodule.Quotient.mk_eq_zero, ← Submodule.ideal_span_singleton_smul, smul_eq_mul,
      Ideal.mul_top, Ideal.mem_span_singleton]
    change PowerSeries.X ∣ g
    rw [PowerSeries.X_dvd_iff]
    exact hc
  exact IsPermutableWeaklyRegular.of_isLocalRing hxm hreg

private lemma zmodTwo_strict_witness_taylorMinors_eq_bot :
    let Q := PowerSeries (PowerSeries (ZMod 2))
    let e : Fin 2 → Fin 2 → ℕ := ![ ![2, 0], ![1, 1] ]
    taylorOpMinorsIdeal (IsLocalRing.ResidueField Q) e = ⊥ := by
  intro Q e
  have hT_col : ∀ τ σ, σ ≠ ∅ →
      taylorOpMatrix (IsLocalRing.ResidueField Q) e τ σ = 0 := fun τ σ hσ ↦ by
    rw [taylorOpMatrix_def]
    have h1 : (∑ i : Fin 2, if i ∉ σ ∧ τ = insert i σ ∧ gcdExp (e i) (lcmExp e σ) = 0 then
        (taylorSign σ i : MvPolynomial (Fin 2) (IsLocalRing.ResidueField Q)) * MvPolynomial.X i
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs with hc
      · exfalso; obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hσ
        have h0 := congrFun hc.2.2 0
        have hle' := lcmExp_mono e (Finset.singleton_subset_iff.mpr hj) 0
        rw [lcmExp_singleton] at hle'
        have hle : 1 ≤ lcmExp e σ 0 := (by fin_cases j <;> decide : 1 ≤ e j 0).trans hle'
        have hei : 1 ≤ e i 0 := by fin_cases i <;> decide
        simp only [gcdExp_def, Pi.inf_apply, Pi.zero_apply] at h0; omega
      · rfl
    have h2 : (∑ j ∈ σ, if τ = σ.erase j ∧ e j ≤ lcmExp e (σ.erase j) then
        (taylorSign (σ.erase j) j : MvPolynomial (Fin 2) (IsLocalRing.ResidueField Q)) else 0) =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs with hc
      · exfalso; fin_cases j
        · have h1 := hc.2 0; have he00 : e 0 0 = 2 := by decide
          have hle : lcmExp e (σ.erase 0) 0 ≤ 1 := by
            rw [lcmExp_def, Finset.sup_apply]
            exact Finset.sup_le fun k hk ↦ by
              have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
              fin_cases k
              · exact absurd rfl hne
              · decide
          change e 0 0 ≤ lcmExp e (σ.erase 0) 0 at h1; omega
        · have h2 := hc.2 1; have he11 : e 1 1 = 1 := by decide
          have hle : lcmExp e (σ.erase 1) 1 ≤ 0 := by
            rw [lcmExp_def, Finset.sup_apply]
            exact Finset.sup_le fun k hk ↦ by
              have hne : k ≠ 1 := (Finset.mem_erase.mp hk).1
              fin_cases k
              · decide
              · exact absurd rfl hne
          change e 1 1 ≤ lcmExp e (σ.erase 1) 1 at h2; omega
      · rfl
    rw [h1, h2, add_zero]
  rw [taylorOpMinorsIdeal_def, matrixMinorsIdeal_def, Ideal.span_eq_bot]
  rintro _ ⟨row, col, rfl⟩
  rw [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply]
  by_cases h0 : col 0 = ∅
  · by_cases h1 : col 1 = ∅
    · rw [h0, h1, mul_comm (taylorOpMatrix (IsLocalRing.ResidueField Q) e (row 0) ∅) _, sub_self]
    · rw [hT_col (row 1) (col 1) h1, hT_col (row 0) (col 1) h1, mul_zero, zero_mul, sub_zero]
  · rw [hT_col (row 0) (col 0) h0, hT_col (row 1) (col 0) h0, zero_mul, mul_zero, sub_zero]

private lemma zmodTwo_strict_witness_isField_localization
    (f : Fin 2 → PowerSeries (PowerSeries (ZMod 2)))
    (hf1 : f 1 = PowerSeries.X * PowerSeries.C PowerSeries.X)
    (hI_le_X : Ideal.span (Set.range f) ≤
      Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries (ZMod 2)))})
    (hp : (Ideal.span {Ideal.Quotient.mk (Ideal.span (Set.range f)) PowerSeries.X}).IsPrime) :
    let I := Ideal.span (Set.range f)
    let p : Ideal (PowerSeries (PowerSeries (ZMod 2)) ⧸ I) :=
      Ideal.span {Ideal.Quotient.mk I PowerSeries.X}
    IsField (Localization.AtPrime p) := by
  intro I p
  let _ : p.IsPrime := hp
  rw [IsLocalRing.isField_iff_maximalIdeal_eq,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
    Ideal.map_eq_bot_iff_le_ker]
  intro a ha
  rw [Ideal.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p)]
  refine ⟨⟨Ideal.Quotient.mk I (PowerSeries.C PowerSeries.X), fun hmem ↦ ?_⟩, ?_⟩
  · have hcom : PowerSeries.C (PowerSeries.X : PowerSeries (ZMod 2)) ∈
        p.comap (Ideal.Quotient.mk I) := hmem
    have hcom_le : p.comap (Ideal.Quotient.mk I) ≤
        Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries (ZMod 2)))} := by
      intro g hg
      have hg_mem : Ideal.Quotient.mk I g ∈ p := hg
      rw [Ideal.mem_span_singleton] at hg_mem
      obtain ⟨u, hu⟩ := hg_mem
      obtain ⟨u₀, rfl⟩ := Ideal.Quotient.mk_surjective u
      have hsub : g - PowerSeries.X * u₀ ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hu, map_mul]; exact sub_self _
      rw [← sub_add_cancel g (PowerSeries.X * u₀)]
      exact Ideal.add_mem _ (hI_le_X hsub)
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have hcX := hcom_le hcom
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_C] at hcX
    exact PowerSeries.X_ne_zero hcX
  · obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk I (PowerSeries.C PowerSeries.X) *
      (Ideal.Quotient.mk I PowerSeries.X * Ideal.Quotient.mk I b₀) = 0
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, by rw [hf1, mul_comm]⟩)

example :
    let R := PowerSeries (ZMod 2)
    let Q := PowerSeries R
    let x : Fin 2 → Q := ![PowerSeries.X, PowerSeries.C PowerSeries.X]
    let e : Fin 2 → Fin 2 → ℕ := ![ ![2, 0], ![1, 1] ]
    let f : Fin 2 → Q := fun i ↦ monomialVal x (e i)
    let I := Ideal.span (Set.range f)
    let A := Q ⧸ I
    let ρ := IsLocalRing.residue Q
    let p : Ideal A := Ideal.span {Ideal.Quotient.mk I PowerSeries.X}
    Nontrivial A ∧
      ∃ (_ : IsLocalRing A),
        IsLocalRegularPresentation Q A (Ideal.Quotient.mk I) ∧
        ∃ (hp : p.IsPrime),
          Nontrivial (Localization.AtPrime p) ∧
          ∃ (m : ℕ) (Q' : Type) (_ : CommRing Q') (_ : IsRegularLocalRing Q')
            (π' : Q' →+* Localization.AtPrime p) (f' : Fin m → Q')
            (hρ' : ∀ i, IsLocalRing.residue Q' (f' i) = 0),
            let _ : Module Q' (Localization.AtPrime p) := π'.toAlgebra.toModule
            let _ : Module Q A := (Ideal.Quotient.mk I).toAlgebra.toModule
            have hρQ : ∀ i, ρ (f i) = 0 := fun i ↦ by
              rw [IsLocalRing.residue_eq_zero_iff]
              have hf0 : f 0 = PowerSeries.X ^ 2 := by
                simp only [f, monomialVal_def, Fin.prod_univ_two, x, e,
                  Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one]
              have hf1 : f 1 = PowerSeries.X * PowerSeries.C PowerSeries.X := by
                simp only [f, monomialVal_def, Fin.prod_univ_two, x, e,
                  Matrix.cons_val_one, Matrix.cons_val_zero, pow_one]
              have hX : (PowerSeries.X : Q) ∈ IsLocalRing.maximalIdeal Q :=
                TauCeti.PowerSeries.X_mem_maximalIdeal (R := R)
              fin_cases i
              · dsimp; rw [hf0, pow_two]; exact Ideal.mul_mem_left _ _ hX
              · dsimp; rw [hf1]; exact Ideal.mul_mem_right _ _ hX
            IsLocalRegularPresentation Q' (Localization.AtPrime p) π' ∧
            RingHom.ker π' = Ideal.span (Set.range f') ∧
            (∀ i, f' i ∉ Ideal.span (f' '' {j | j ≠ i})) ∧
            m = 0 ∧
            cohomologicalSupportDim Q f ρ A hρQ = 2 ∧
            cohomologicalSupportDim Q' f' (IsLocalRing.residue Q') (Localization.AtPrime p) hρ' =
              0 ∧
            cohomologicalSupportDim Q' f' (IsLocalRing.residue Q') (Localization.AtPrime p) hρ' <
              cohomologicalSupportDim Q f ρ A hρQ := by
  intro R Q x e f I A ρ p
  have hf0 : f 0 = PowerSeries.X ^ 2 := by
    simp only [f, monomialVal_def, Fin.prod_univ_two, x, e,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one]
  have hf1 : f 1 = PowerSeries.X * PowerSeries.C PowerSeries.X := by
    simp only [f, monomialVal_def, Fin.prod_univ_two, x, e,
      Matrix.cons_val_one, Matrix.cons_val_zero, pow_one]
  have hX : (PowerSeries.X : Q) ∈ IsLocalRing.maximalIdeal Q :=
    TauCeti.PowerSeries.X_mem_maximalIdeal (R := R)
  have hC : PowerSeries.C (PowerSeries.X : R) ∈ IsLocalRing.maximalIdeal Q := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      PowerSeries.constantCoeff_C]
    exact TauCeti.PowerSeries.X_mem_maximalIdeal (R := ZMod 2)
  have hI_le : I ≤ IsLocalRing.maximalIdeal Q ^ 2 := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · dsimp; rw [hf0, pow_two, pow_two]; exact Ideal.mul_mem_mul hX hX
    · dsimp; rw [hf1, pow_two]; exact Ideal.mul_mem_mul hX hC
  have hntA : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal Q).ne_top
      (top_le_iff.mp (htop ▸ le_trans hI_le (Ideal.pow_le_self (by omega : 2 ≠ 0))))
  have instLocA : IsLocalRing A :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hpres : IsLocalRegularPresentation Q A (Ideal.Quotient.mk I) :=
    { surjective := Ideal.Quotient.mk_surjective
      ker_le_sq := by rw [Ideal.mk_ker]; exact hI_le }
  have hI_le_X : I ≤ Ideal.span {(PowerSeries.X : Q)} := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · dsimp; rw [hf0, pow_two]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · dsimp; rw [hf1]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hp_map : (Ideal.span {(PowerSeries.X : Q)}).map (Ideal.Quotient.mk I) = p := by
    rw [Ideal.map_span, Set.image_singleton]
  have _ : (Ideal.span {(PowerSeries.X : Q)}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime PowerSeries.prime_X
  have hp : p.IsPrime := hp_map ▸ Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hI_le_X)
  let _ := hp
  have hntAp : Nontrivial (Localization.AtPrime p) :=
    IsLocalization.AtPrime.nontrivial (Localization.AtPrime p) p
  have hx_reg := zmodTwo_powerSeries_isPermutableWeaklyRegular
  have hx0 : ∀ v : Fin 2, ρ (x v) = 0 := fun v ↦ by
    rw [IsLocalRing.residue_eq_zero_iff]
    fin_cases v
    · exact hX
    · exact hC
  have hρQ : ∀ i, ρ (f i) = 0 := fun i ↦ by
    rw [IsLocalRing.residue_eq_zero_iff]; exact Ideal.pow_le_self (by omega : 2 ≠ 0)
      (hI_le (Ideal.subset_span ⟨i, rfl⟩))
  have hmin0 : taylorOpMinorsIdeal (IsLocalRing.ResidueField Q) e = ⊥ :=
    zmodTwo_strict_witness_taylorMinors_eq_bot
  have hdim2 :
      (let _ : Module Q A := (Ideal.Quotient.mk I).toAlgebra.toModule
       cohomologicalSupportDim Q f ρ A hρQ) = 2 := by
    dsimp only
    have hkr2 : ringKrullDim (MvPolynomial (Fin 2) (IsLocalRing.ResidueField Q) ⧸
        (⊥ : Ideal (MvPolynomial (Fin 2) (IsLocalRing.ResidueField Q)))) = 2 := by
      rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field (IsLocalRing.ResidueField Q), zero_add]
      norm_num
    rw [hpres.cohomologicalSupportDim_eq_quotient f Ideal.mk_ker ρ hρQ,
      cohomologicalSupportDim_quotient_monomial_eq ρ hx_reg hx0 hρQ, hmin0,
      Ideal.radical_bot_of_isReduced, hkr2]
  obtain ⟨m, Q', instCR', instReg', π', f', hρ', hpres', hker', hmin_gen, hdim_le⟩ :=
    cohomologicalSupportDim_localization_le (Ideal.Quotient.mk I) hpres f Ideal.mk_ker p
  have hAp_field : IsField (Localization.AtPrime p) :=
    zmodTwo_strict_witness_isField_localization f hf1 hI_le_X hp
  have hker'_bot : RingHom.ker π' = ⊥ := by
    let _ : Field (Localization.AtPrime p) := hAp_field.toField
    rw [IsLocalRing.ker_eq_maximalIdeal π' hpres'.surjective]
    refine eq_bot_iff.mpr (Submodule.le_of_le_smul_of_le_jacobson
      (Submodule.FG.of_le ⟨{1}, by simp⟩ le_top)
      (IsLocalRing.ringJacobson_eq_maximalIdeal Q').ge ?_)
    calc IsLocalRing.maximalIdeal Q'
      _ = RingHom.ker π' := (IsLocalRing.ker_eq_maximalIdeal π' hpres'.surjective).symm
      _ ≤ IsLocalRing.maximalIdeal Q' ^ 2 := hpres'.ker_le_sq
      _ ≤ ⊥ ⊔ IsLocalRing.maximalIdeal Q' • IsLocalRing.maximalIdeal Q' := by
        rw [pow_two, ← smul_eq_mul]; exact le_sup_right
  have hm0 : m = 0 := by
    by_contra hm_ne
    let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm_ne⟩
    have h0 : f' i₀ = 0 := by
      rw [← Ideal.mem_bot, ← hker'_bot, hker']; exact Ideal.subset_span ⟨i₀, rfl⟩
    exact hmin_gen i₀ (h0 ▸ zero_mem _)
  let _ : Module Q' (Localization.AtPrime p) := π'.toAlgebra.toModule
  have hdim0 : cohomologicalSupportDim Q' f' (IsLocalRing.residue Q')
      (Localization.AtPrime p) hρ' = 0 := by
    rw [hpres'.cohomologicalSupportDim_eq_quotient f' hker' (IsLocalRing.residue Q') hρ']
    clear hpres' hker' hmin_gen hdim_le
    subst hm0
    exact cohomologicalSupportDim_quotient_eq_zero_of_isWeaklyRegular f'
      (IsLocalRing.residue Q')
      (by rw [List.ofFn_zero]; exact RingTheory.Sequence.IsWeaklyRegular.nil Q' Q') hρ'
  refine ⟨hntA, instLocA, hpres, hp, hntAp, m, Q', instCR', instReg', π', f', hρ', hpres', hker',
    hmin_gen, hm0, ?_, ?_, ?_⟩
  · dsimp only [A, f, ρ, I] at hdim2 ⊢; exact hdim2
  · dsimp only [p] at hdim0 ⊢; exact hdim0
  · dsimp only [A, f, ρ, I, p] at hdim0 hdim2 ⊢
    rw [hdim0, hdim2]; exact WithBot.coe_lt_coe.mpr (by norm_cast)

end Witnesses

end PaperLib.CohomologicalSupport
