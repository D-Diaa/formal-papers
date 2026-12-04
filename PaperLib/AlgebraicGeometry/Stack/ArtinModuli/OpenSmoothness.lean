module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support

import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.NatInt

/-!
# Zariski Openness of Cokernel Surjectivity and Principal-Open Propagation of Universal Injectivity

In Artin's representability and openness-of-versality theorems, propagating formal smoothness from a
point `p ∈ Spec(B)` to an open neighborhood reduces to two constructibility principles for finitely
presented tangent-obstruction modules over `B`:
1. For any `B`-linear map `u : P →ₗ[B] Q` into a finitely generated `B`-module `Q`, the stalk
   surjectivity locus `u.surjectiveLocus ⊆ Spec(B)` equals `(Module.support B (Q ⧸ range u))ᶜ`, is
   Zariski open, and propagates from `p` to universal tensor surjectivity of `u.rTensor M` over all
   `Localization.Away f`-modules `M` for some `f ∉ p.asIdeal`.
2. For any `B`-linear map `v : Q' →ₗ[B] N` from a finitely generated `B`-module `Q'` into a flat
   finitely presented `B`-module `N`, universal tensor injectivity of `v.rTensor M` over all
   `Localization.AtPrime p.asIdeal`-modules `M` implies flatness and projectivity of `coker(v_p)`,
   producing a `B_p`-linear retraction that spreads out to a `Localization.Away f`-linear retraction
   and universal tensor injectivity over all `Localization.Away f`-modules `M`.

## Main declarations

* `LinearMap.surjectiveLocus`, `LinearMap.surjectiveLocus_eq_compl_support_coker`,
  `LinearMap.isOpen_surjectiveLocus`, `LinearMap.exists_away_surjective_of_mem_surjectiveLocus`,
  `LinearMap.localizedTensorEquiv`, and
  `LinearMap.exists_away_surjective_rTensor_of_mem_surjectiveLocus`.
* `LinearMap.exists_retraction_away_of_retraction_atPrime`,
  `LinearMap.exists_away_injective_rTensor_of_retraction_atPrime`,
  `LinearMap.flat_of_exact_of_forall_rTensor_injective`,
  `LinearMap.exists_retraction_of_flat_of_finitePresentation`, and
  `LinearMap.exists_away_injective_rTensor_of_forall_atPrime_injective`.
* `AlgebraicGeometry.isUnit_two_mul_X_quotient_X_sq_sub_one`,
  `AlgebraicGeometry.nontrivial_primeSpectrum_quotient_X_sq_sub_one`,
  `AlgebraicGeometry.surjectiveLocus_two_mul_X_quotient_X_sq_sub_one_eq_univ`, and
  `AlgebraicGeometry.nonempty_and_ne_univ_surjectiveLocus_int_quotient_X_sq_sub_one`.
-/

public section

open scoped Polynomial TensorProduct

universe u v w

namespace LinearMap

section OpennessOfCokernelAndSplitInjectivity

variable {B : Type u} [CommRing B]
  {P : Type v} [AddCommGroup P] [Module B P]
  {Q : Type w} [AddCommGroup Q] [Module B Q]

/-- Locus `U_surj(u) ⊆ Spec(B)` of primes `p` at which the localized map
`u_p : P_p → Q_p` is surjective. -/
@[expose]
def surjectiveLocus (u : P →ₗ[B] Q) : Set (PrimeSpectrum B) :=
  {p : PrimeSpectrum B | Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl u)}

/-- Explicit formula for `LinearMap.surjectiveLocus`. -/
theorem surjectiveLocus_def (u : P →ₗ[B] Q) :
    u.surjectiveLocus =
      {p : PrimeSpectrum B | Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl u)} :=
  rfl

/-- Membership characterization of `u.surjectiveLocus`: a prime `p` lies in `u.surjectiveLocus`
if and only if the localized map `LocalizedModule.map p.asIdeal.primeCompl u` is surjective. -/
@[simp, grind =]
theorem mem_surjectiveLocus_iff (u : P →ₗ[B] Q) (p : PrimeSpectrum B) :
    p ∈ u.surjectiveLocus ↔ Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl u) :=
  Iff.rfl

/-- `u.surjectiveLocus` is the exact complement of `Module.support B (Q ⧸ LinearMap.range u)`. -/
theorem surjectiveLocus_eq_compl_support_coker (u : P →ₗ[B] Q) :
    u.surjectiveLocus = (Module.support B (Q ⧸ LinearMap.range u))ᶜ := by
  ext p
  change Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl u) ↔
    p ∉ Module.support B (Q ⧸ LinearMap.range u)
  rw [Module.notMem_support_iff]
  let S := p.asIdeal.primeCompl
  constructor
  · intro hsurj
    have hzero : ∀ c : LocalizedModule S (Q ⧸ LinearMap.range u), c = 0 := by
      intro c
      refine LocalizedModule.induction_on (fun cq s ↦ ?_) c
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range u) cq
      obtain ⟨x, hx⟩ := hsurj (LocalizedModule.mk q s)
      refine LocalizedModule.induction_on (fun p₀ t ↦ ?_) x hx
      intro hxt
      rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hxt
      obtain ⟨r, hr⟩ := hxt
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
      refine ⟨r * t, ?_⟩
      simp only [smul_zero, one_smul, mul_smul, Submonoid.smul_def] at hr ⊢
      have hquot : Submodule.Quotient.mk (p := LinearMap.range u) (u p₀) = 0 :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range u)).mpr ⟨p₀, rfl⟩
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← hr,
        Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hquot, smul_zero, smul_zero]
    exact ⟨fun c₁ c₂ ↦ (hzero c₁).trans (hzero c₂).symm⟩
  · intro hsub y
    refine LocalizedModule.induction_on (fun q s ↦ ?_) y
    have h0 : LocalizedModule.mk (Submodule.Quotient.mk (p := LinearMap.range u) q) s =
        LocalizedModule.mk 0 (1 : S) := hsub.elim _ _
    rw [LocalizedModule.mk_eq] at h0
    obtain ⟨t, ht⟩ := h0
    simp only [smul_zero, one_smul, Submonoid.smul_def,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ht
    obtain ⟨p₀, hp₀⟩ := ht
    refine ⟨LocalizedModule.mk p₀ (t * s), ?_⟩
    rw [LocalizedModule.map_mk, hp₀, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp [Submonoid.smul_def, mul_smul, mul_comm]

/-- When `Q` is a finitely generated `B`-module, `u.surjectiveLocus` is Zariski open in
`PrimeSpectrum B`. -/
theorem isOpen_surjectiveLocus [Module.Finite B Q] (u : P →ₗ[B] Q) :
    IsOpen u.surjectiveLocus := by
  rw [surjectiveLocus_eq_compl_support_coker, Module.support_eq_zeroLocus]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- Principal-open propagation of cokernel surjectivity: if `Q`
is finitely generated over `B` and `p ∈ u.surjectiveLocus`, there exists `f ∉ p.asIdeal` such that
`LocalizedModule.map (Submonoid.powers f) u` is surjective and `PrimeSpectrum.basicOpen f` is
contained in `u.surjectiveLocus`. -/
theorem exists_away_surjective_of_mem_surjectiveLocus [Module.Finite B Q]
    (u : P →ₗ[B] Q) {p : PrimeSpectrum B} (hp : p ∈ u.surjectiveLocus) :
    ∃ f : B, f ∉ p.asIdeal ∧
      Function.Surjective (LocalizedModule.map (Submonoid.powers f) u) ∧
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum B)) ⊆ u.surjectiveLocus := by
  have hp_not : p ∉ Module.support B (Q ⧸ LinearMap.range u) := by
    rwa [surjectiveLocus_eq_compl_support_coker] at hp
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hp_not
  obtain ⟨f, hf_ann_coe, hfp⟩ := hp_not
  have hf_ann := Module.mem_annihilator.mp hf_ann_coe
  refine ⟨f, hfp, ?_, ?_⟩
  · let Sf := Submonoid.powers f
    intro y
    refine LocalizedModule.induction_on (fun q s ↦ ?_) y
    have hfq : Submodule.Quotient.mk (p := LinearMap.range u) (f • q) = 0 := by
      rw [Submodule.Quotient.mk_smul, hf_ann]
    rw [Submodule.Quotient.mk_eq_zero] at hfq
    obtain ⟨x, hx⟩ := hfq
    have hfs : f * (s : B) ∈ Sf := Submonoid.mul_mem Sf (Submonoid.mem_powers f) s.2
    refine ⟨LocalizedModule.mk x ⟨f * s, hfs⟩, ?_⟩
    rw [LocalizedModule.map_mk, hx, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def]
    rw [smul_comm, mul_smul]
  · intro q hq
    rw [surjectiveLocus_eq_compl_support_coker, Set.mem_compl_iff,
      Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]
    intro hsub
    exact hq (hsub hf_ann_coe)

/-- Canonical `B`-linear isomorphism identifying `LocalizedModule S P ⊗[Localization S] M` with
`P ⊗[B] M` for any `Localization S`-module `M`. -/
noncomputable def localizedTensorEquiv (S : Submonoid B)
    (M : Type*) [AddCommGroup M] [Module B M] [Module (Localization S) M]
    [IsScalarTower B (Localization S) M] :
    (LocalizedModule S P ⊗[Localization S] M) ≃ₗ[B] (P ⊗[B] M) :=
  ((((LocalizedModule.equivTensorProduct S P).rTensor M).trans
      (TensorProduct.comm (Localization S) (Localization S ⊗[B] P) M)).restrictScalars B).trans <|
    (((TensorProduct.AlgebraTensorModule.assoc B (Localization S) (Localization S)
        M (Localization S) P).symm.trans
      (TensorProduct.AlgebraTensorModule.congr
        (TensorProduct.rid (Localization S) M) (LinearEquiv.refl B P))).restrictScalars B).trans
    (TensorProduct.comm B M P)

/-- Action of `localizedTensorEquiv S M` on a pure tensor `LocalizedModule.mk x s ⊗ₜ m`. -/
@[simp, grind =]
theorem localizedTensorEquiv_mk_tmul (S : Submonoid B)
    (M : Type*) [AddCommGroup M] [Module B M] [Module (Localization S) M]
    [IsScalarTower B (Localization S) M] (x : P) (s : S) (m : M) :
    localizedTensorEquiv (P := P) S M (LocalizedModule.mk x s ⊗ₜ[Localization S] m) =
      x ⊗ₜ[B] (Localization.mk 1 s • m) := by
  simp [localizedTensorEquiv]

/-- Action of `(localizedTensorEquiv S M).symm` on a pure tensor `x ⊗ₜ[B] m`. -/
@[simp, grind =]
theorem localizedTensorEquiv_symm_tmul (S : Submonoid B)
    (M : Type*) [AddCommGroup M] [Module B M] [Module (Localization S) M]
    [IsScalarTower B (Localization S) M] (x : P) (m : M) :
    (localizedTensorEquiv (P := P) S M).symm (x ⊗ₜ[B] m) =
      LocalizedModule.mk x 1 ⊗ₜ[Localization S] m := by
  apply (localizedTensorEquiv (P := P) S M).injective
  rw [LinearEquiv.apply_symm_apply, localizedTensorEquiv_mk_tmul, Localization.mk_one, one_smul]

/-- Naturality of `localizedTensorEquiv` with respect to `LocalizedModule.map S u` and
`u.rTensor M`. -/
theorem localizedTensorEquiv_rTensor_comm (S : Submonoid B) (u : P →ₗ[B] Q)
    (M : Type*) [AddCommGroup M] [Module B M] [Module (Localization S) M]
    [IsScalarTower B (Localization S) M]
    (z : LocalizedModule S P ⊗[Localization S] M) :
    localizedTensorEquiv S M (((LocalizedModule.map S u).rTensor M) z) =
      u.rTensor M (localizedTensorEquiv S M z) := by
  refine TensorProduct.inductionOn z
    (fun lp m ↦ LocalizedModule.induction_on (fun x s ↦ ?_) lp)
    (fun z₁ z₂ hz₁ hz₂ ↦ by rw [map_add, map_add, map_add, map_add, hz₁, hz₂])
  rw [LinearMap.rTensor_tmul, LocalizedModule.map_mk, localizedTensorEquiv_mk_tmul,
    localizedTensorEquiv_mk_tmul, LinearMap.rTensor_tmul]

/-- Universal tensor surjectivity over `Localization S`-modules:
if `LocalizedModule.map S u` is surjective, then `u.rTensor M : P ⊗[B] M → Q ⊗[B] M` is surjective
for every `Localization S`-module `M`. -/
theorem surjective_rTensor_of_localizedMap_surjective (S : Submonoid B) (u : P →ₗ[B] Q)
    (hu : Function.Surjective (LocalizedModule.map S u))
    (M : Type*) [AddCommGroup M] [Module B M] [Module (Localization S) M]
    [IsScalarTower B (Localization S) M] :
    Function.Surjective (u.rTensor M) := by
  intro w
  obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective M hu ((localizedTensorEquiv S M).symm w)
  exact ⟨localizedTensorEquiv S M z, by
    rw [← localizedTensorEquiv_rTensor_comm, hz, LinearEquiv.apply_symm_apply]⟩

/-- If `Q` is finitely generated over `B` and `p ∈ u.surjectiveLocus`, there exists `f ∉ p.asIdeal`
such that `u.rTensor M : P ⊗[B] M → Q ⊗[B] M` is surjective for every `Localization.Away f`-module
`M` and `PrimeSpectrum.basicOpen f ⊆ u.surjectiveLocus`. -/
theorem exists_away_surjective_rTensor_of_mem_surjectiveLocus [Module.Finite B Q]
    (u : P →ₗ[B] Q) {p : PrimeSpectrum B} (hp : p ∈ u.surjectiveLocus) :
    ∃ f : B, f ∉ p.asIdeal ∧
      (∀ (M : Type*) [AddCommGroup M] [Module B M] [Module (Localization.Away f) M]
        [IsScalarTower B (Localization.Away f) M], Function.Surjective (u.rTensor M)) ∧
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum B)) ⊆ u.surjectiveLocus := by
  obtain ⟨f, hfp, hsurj, hopen⟩ := u.exists_away_surjective_of_mem_surjectiveLocus hp
  exact ⟨f, hfp, fun M _ _ _ _ ↦
    u.surjective_rTensor_of_localizedMap_surjective (Submonoid.powers f) hsurj M, hopen⟩

/-- Principal-open propagation of split-injective linear maps:
if `Q'` is finitely generated, `N` is finitely presented over `B`, and `v : Q' →ₗ[B] N` admits a
`Localization.AtPrime p.asIdeal`-linear retraction at `p`, then there exists `f ∉ p.asIdeal` and a
`Localization.Away f`-linear retraction of `LocalizedModule.map (Submonoid.powers f) v`. -/
theorem exists_retraction_away_of_retraction_atPrime
    {Q' N : Type*} [AddCommGroup Q'] [Module B Q'] [Module.Finite B Q']
    [AddCommGroup N] [Module B N] [Module.FinitePresentation B N]
    (v : Q' →ₗ[B] N) (p : PrimeSpectrum B)
    (r : LocalizedModule p.asIdeal.primeCompl N →ₗ[Localization.AtPrime p.asIdeal]
      LocalizedModule p.asIdeal.primeCompl Q')
    (hr : r.comp (LocalizedModule.map p.asIdeal.primeCompl v) = LinearMap.id) :
    ∃ f : B, f ∉ p.asIdeal ∧
      ∃ rf : LocalizedModule (Submonoid.powers f) N →ₗ[Localization.Away f]
        LocalizedModule (Submonoid.powers f) Q',
        rf.comp (LocalizedModule.map (Submonoid.powers f) v) = LinearMap.id := by
  let S := p.asIdeal.primeCompl
  let mkQ' := LocalizedModule.mkLinearMap S Q'
  let mkN := LocalizedModule.mkLinearMap S N
  obtain ⟨h, s₁, hh⟩ :=
    Module.FinitePresentation.exists_lift_of_isLocalizedModule S mkQ'
      ((r.restrictScalars B).comp mkN)
  have hcomp : mkQ' ∘ₗ (h ∘ₗ v) = mkQ' ∘ₗ (s₁ • LinearMap.id) := by
    ext q
    have h1 := LinearMap.congr_fun hh (v q)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
      LinearMap.coe_restrictScalars, LinearMap.id_apply] at h1 ⊢
    rw [h1]
    have h2 : mkN (v q) = (LocalizedModule.map S v) (mkQ' q) := by simp [mkN, mkQ']
    have h3 := LinearMap.congr_fun hr (mkQ' q)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at h3
    rw [h2, h3, LinearMap.map_smul_of_tower]
  obtain ⟨s₂, hs₂⟩ :=
    Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S mkQ'
      (h ∘ₗ v) (s₁ • LinearMap.id) hcomp
  let s : S := s₂ * s₁
  have hs_eq : ((s₂ : B) • h) ∘ₗ v = (s : B) • LinearMap.id := by
    ext q
    simpa [Submonoid.smul_def, mul_smul, s] using LinearMap.congr_fun hs₂ q
  refine ⟨(s : B), s.2, ?_⟩
  let Sf := Submonoid.powers (s : B)
  let u_unit : (Localization.Away (s : B))ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (s : B)) (s : B)).unit
  let rf : LocalizedModule Sf N →ₗ[Localization.Away (s : B)] LocalizedModule Sf Q' :=
    (↑u_unit⁻¹ : Localization.Away (s : B)) • LocalizedModule.map Sf ((s₂ : B) • h)
  refine ⟨rf, LinearMap.restrictScalars_injective B ?_⟩
  apply IsLocalizedModule.linearMap_ext Sf
    (LocalizedModule.mkLinearMap Sf Q') (LocalizedModule.mkLinearMap Sf Q')
  ext q
  simp only [rf, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    LinearMap.smul_apply, LinearMap.id_apply]
  change (↑u_unit⁻¹ : Localization.Away (s : B)) •
      (LocalizedModule.map Sf ((s₂ : B) • h))
        ((LocalizedModule.map Sf v) (LocalizedModule.mk (q : Q') (1 : Sf))) =
    LocalizedModule.mk (q : Q') (1 : Sf)
  rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
  have hsq : ((s₂ : B) • h) (v q) = (s : B) • q := by simpa using LinearMap.congr_fun hs_eq q
  have hsmul : LocalizedModule.mk ((s : B) • q) (1 : Sf) =
      algebraMap B (Localization.Away (s : B)) (s : B) • LocalizedModule.mk q (1 : Sf) := by
    rw [algebraMap_smul]
    exact (LocalizedModule.mkLinearMap Sf Q').map_smul (s : B) q
  have hu_spec : (u_unit : Localization.Away (s : B)) =
      algebraMap B (Localization.Away (s : B)) (s : B) := IsUnit.unit_spec _
  rw [hsq, hsmul, ← hu_spec, ← mul_smul, u_unit.inv_mul, one_smul]

/-- If `LocalizedModule.map S v` admits a `Localization S`-linear left inverse `r`, then
`v.rTensor M : Q' ⊗[B] M → N ⊗[B] M` is injective for every `Localization S`-module `M`. -/
theorem injective_rTensor_of_retraction (S : Submonoid B)
    {Q' N : Type*} [AddCommGroup Q'] [Module B Q'] [AddCommGroup N] [Module B N]
    (v : Q' →ₗ[B] N)
    (r : LocalizedModule S N →ₗ[Localization S] LocalizedModule S Q')
    (hr : r.comp (LocalizedModule.map S v) = LinearMap.id)
    (M : Type*) [AddCommGroup M] [Module B M] [Module (Localization S) M]
    [IsScalarTower B (Localization S) M] :
    Function.Injective (v.rTensor M) := by
  have hret : (r.rTensor M).comp ((LocalizedModule.map S v).rTensor M) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id]
  have hinjLoc : Function.Injective ((LocalizedModule.map S v).rTensor M) :=
    Function.HasLeftInverse.injective ⟨r.rTensor M, fun z ↦ LinearMap.congr_fun hret z⟩
  intro x₁ x₂ hx
  apply (localizedTensorEquiv S M).symm.injective
  apply hinjLoc
  apply (localizedTensorEquiv S M).injective
  rw [localizedTensorEquiv_rTensor_comm, localizedTensorEquiv_rTensor_comm,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hx]

/-- If `Q'` is finitely generated, `N` is finitely presented over `B`, and `LocalizedModule.map
p.asIdeal.primeCompl v` admits a `Localization.AtPrime p.asIdeal`-linear retraction at `p`, then
there exists `f ∉ p.asIdeal` such that `v.rTensor M` is injective for every `Localization.Away f`-
module `M`. -/
theorem exists_away_injective_rTensor_of_retraction_atPrime
    {Q' N : Type*} [AddCommGroup Q'] [Module B Q'] [Module.Finite B Q']
    [AddCommGroup N] [Module B N] [Module.FinitePresentation B N]
    (v : Q' →ₗ[B] N) (p : PrimeSpectrum B)
    (r : LocalizedModule p.asIdeal.primeCompl N →ₗ[Localization.AtPrime p.asIdeal]
      LocalizedModule p.asIdeal.primeCompl Q')
    (hr : r.comp (LocalizedModule.map p.asIdeal.primeCompl v) = LinearMap.id) :
    ∃ f : B, f ∉ p.asIdeal ∧
      ∀ (M : Type*) [AddCommGroup M] [Module B M] [Module (Localization.Away f) M]
        [IsScalarTower B (Localization.Away f) M], Function.Injective (v.rTensor M) := by
  obtain ⟨f, hfp, ⟨rf, hrf⟩⟩ := v.exists_retraction_away_of_retraction_atPrime p r hr
  exact ⟨f, hfp, fun M _ _ _ _ ↦ v.injective_rTensor_of_retraction (Submonoid.powers f) rf hrf M⟩

/-- Exactness criterion for flatness of a cokernel: if `v : A →ₗ[R] N` and `π : N →ₗ[R] C` form a
right-exact sequence with `N` flat over `R` and `v.rTensor M` injective for every `R`-module `M`,
then `C` is flat over `R`. -/
theorem flat_of_exact_of_forall_rTensor_injective {R : Type u} [CommRing R] {A N C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup N] [Module R N] [AddCommGroup C] [Module R C]
    [Module.Flat R N] (v : A →ₗ[R] N) (π : N →ₗ[R] C) (hπ : Function.Surjective π)
    (hex : Function.Exact v π)
    (huniv : ∀ (M : Type u) [AddCommGroup M] [Module R M], Function.Injective (v.rTensor M)) :
    Module.Flat R C := by
  have hluniv : ∀ (M : Type u) [AddCommGroup M] [Module R M], Function.Injective (v.lTensor M) :=
    fun M _ _ ↦ (v.lTensor_inj_iff_rTensor_inj M).mpr (huniv M)
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap'.{u}]
  intro M M' _ _ _ _ f hf z₁ z₂ hz
  rw [← sub_eq_zero]
  have hsub : f.rTensor C (z₁ - z₂) = 0 := by rw [map_sub, hz, sub_self]
  obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective M hπ (z₁ - z₂)
  have hcomm1 : (f.rTensor C) (π.lTensor M y) = π.lTensor M' (f.rTensor N y) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  have hker : f.rTensor N y ∈ LinearMap.ker (π.lTensor M') := by
    rw [LinearMap.mem_ker, ← hcomm1, hy, hsub]
  rw [LinearMap.exact_iff.mp (lTensor_exact M' hex hπ)] at hker
  obtain ⟨x', hx'⟩ := hker
  let q : M' →ₗ[R] M' ⧸ LinearMap.range f := (LinearMap.range f).mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hexq : Function.Exact f q := LinearMap.exact_map_mkQ_range f
  have hcomm2 : v.lTensor (M' ⧸ LinearMap.range f) (q.rTensor A x') =
      q.rTensor N (v.lTensor M' x') := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  have hqf0 : q.rTensor N (f.rTensor N y) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hexq.linearMap_comp_eq_zero,
      LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hqx0 : q.rTensor A x' = 0 :=
    hluniv (M' ⧸ LinearMap.range f) ((hcomm2.trans (hx' ▸ hqf0)).trans (map_zero _).symm)
  have hx'_mem : x' ∈ LinearMap.ker (q.rTensor A) := hqx0
  rw [LinearMap.exact_iff.mp (rTensor_exact A hexq hq)] at hx'_mem
  obtain ⟨x, rfl⟩ := hx'_mem
  have hcomm3 : v.lTensor M' (f.rTensor A x) = f.rTensor N (v.lTensor M x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  have hy_eq : y = v.lTensor M x :=
    Module.Flat.rTensor_preserves_injective_linearMap f hf (hx'.symm.trans hcomm3)
  rw [← hy, hy_eq, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    hex.linearMap_comp_eq_zero, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Splitting of universally injective maps into flat finitely presented modules: if `A` is finitely
generated over `R`, `N` is flat and finitely presented over `R`, and `v.rTensor M` is injective for
every `R`-module `M`, then `v : A →ₗ[R] N` admits an `R`-linear left inverse `r` (`r ∘ₗ v = id`). -/
theorem exists_retraction_of_flat_of_finitePresentation {R : Type u} [CommRing R]
    {A N : Type*} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup N] [Module R N] [Module.Flat R N] [Module.FinitePresentation R N]
    (v : A →ₗ[R] N)
    (huniv : ∀ (M : Type u) [AddCommGroup M] [Module R M], Function.Injective (v.rTensor M)) :
    ∃ r : N →ₗ[R] A, r.comp v = LinearMap.id := by
  have hinj : Function.Injective v := by
    intro a₁ a₂ ha
    have htmul : v.rTensor R (a₁ ⊗ₜ[R] (1 : R)) = v.rTensor R (a₂ ⊗ₜ[R] (1 : R)) := by
      simp [ha]
    simpa using congrArg (TensorProduct.rid R A) (huniv R htmul)
  let C := N ⧸ LinearMap.range v
  let π : N →ₗ[R] C := (LinearMap.range v).mkQ
  have hπ : Function.Surjective π := Submodule.mkQ_surjective _
  have hex : Function.Exact v π := LinearMap.exact_map_mkQ_range v
  have hfg : (LinearMap.ker π).FG := by
    rw [Submodule.ker_mkQ]
    exact Submodule.fg_range v
  have _ : Module.FinitePresentation R C := Module.finitePresentation_of_surjective π hπ hfg
  have _ : Module.Flat R C := flat_of_exact_of_forall_rTensor_injective v π hπ hex huniv
  have _ : Module.Projective R C := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let pRange : N →ₗ[R] LinearMap.range v :=
    { toFun := fun x ↦ ⟨x - s (π x), by
        have hker : π (x - s (π x)) = 0 := by
          rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
        rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at hker⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun r x ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
  let eRange : A ≃ₗ[R] LinearMap.range v := LinearEquiv.ofInjective v hinj
  refine ⟨eRange.symm.toLinearMap.comp pRange, ?_⟩
  ext a
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.id_apply]
  have hπva : π (v a) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
  have hpva : pRange (v a) = eRange a := Subtype.ext (by simp [pRange, eRange, hπva])
  rw [hpva, eRange.symm_apply_apply]

/-- **Principal-Open Propagation of Universal Tensor Injectivity**: let `v : Q' →ₗ[B] N` be a
`B`-linear map from a finitely generated `B`-module `Q'` into a flat finitely presented `B`-module
`N`, and let `p : PrimeSpectrum B`. If `v.rTensor M : Q' ⊗[B] M → N ⊗[B] M` is injective for every
`Localization.AtPrime p.asIdeal`-module `M`, then there exists `f ∉ p.asIdeal` such that
`LocalizedModule.map (Submonoid.powers f) v` admits a `Localization.Away f`-linear retraction and
`v.rTensor M` is injective for every `Localization.Away f`-module `M`. -/
theorem exists_away_injective_rTensor_of_forall_atPrime_injective
    {Q' N : Type*} [AddCommGroup Q'] [Module B Q'] [Module.Finite B Q']
    [AddCommGroup N] [Module B N] [Module.Flat B N] [Module.FinitePresentation B N]
    (v : Q' →ₗ[B] N) (p : PrimeSpectrum B)
    (huniv : ∀ (M : Type u) [AddCommGroup M] [Module B M]
      [Module (Localization.AtPrime p.asIdeal) M]
      [IsScalarTower B (Localization.AtPrime p.asIdeal) M],
      Function.Injective (v.rTensor M)) :
    ∃ f : B, f ∉ p.asIdeal ∧
      (∃ rf : LocalizedModule (Submonoid.powers f) N →ₗ[Localization.Away f]
          LocalizedModule (Submonoid.powers f) Q',
        rf.comp (LocalizedModule.map (Submonoid.powers f) v) = LinearMap.id) ∧
      ∀ (M : Type*) [AddCommGroup M] [Module B M] [Module (Localization.Away f) M]
        [IsScalarTower B (Localization.Away f) M], Function.Injective (v.rTensor M) := by
  let S := p.asIdeal.primeCompl
  have hunivLoc : ∀ (M : Type u) [AddCommGroup M] [Module (Localization S) M],
      Function.Injective ((LocalizedModule.map S v).rTensor M) := by
    intro M _ _
    let _ : Module B M := Module.compHom M (algebraMap B (Localization S))
    have _ : IsScalarTower B (Localization S) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    intro z₁ z₂ hz
    apply (localizedTensorEquiv (P := Q') S M).injective
    apply huniv M
    rw [← localizedTensorEquiv_rTensor_comm, ← localizedTensorEquiv_rTensor_comm, hz]
  obtain ⟨r, hr⟩ := exists_retraction_of_flat_of_finitePresentation (LocalizedModule.map S v)
    hunivLoc
  obtain ⟨f, hfp, ⟨rf, hrf⟩⟩ := v.exists_retraction_away_of_retraction_atPrime p r hr
  exact ⟨f, hfp, ⟨rf, hrf⟩,
    fun M _ _ _ _ ↦ v.injective_rTensor_of_retraction (Submonoid.powers f) rf hrf M⟩

end OpennessOfCokernelAndSplitInjectivity

end LinearMap

namespace AlgebraicGeometry

section JacobianOpennessExamples

/-- Over any commutative ring `R` in which `2` is invertible, the Jacobian element `2 * X` of
`X^2 - 1` is a unit in `R[X] ⧸ (X^2 - 1)`. -/
theorem isUnit_two_mul_X_quotient_X_sq_sub_one {R : Type u} [CommRing R] (h2 : IsUnit (2 : R)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2 - 1}) (2 * Polynomial.X)) := by
  obtain ⟨u, hu⟩ := h2
  let c : R := ↑u⁻¹
  have hc : 2 * c = 1 := by
    rw [← hu]
    exact u.mul_inv
  refine IsUnit.of_mul_eq_one
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2 - 1}) (Polynomial.C c * Polynomial.X))
    ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2 - 1}))]
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  refine ⟨1, ?_⟩
  calc
    2 * Polynomial.X * (Polynomial.C c * Polynomial.X) - 1 =
        Polynomial.C (2 * c) * Polynomial.X ^ 2 - 1 := by
          rw [map_mul, map_ofNat]; ring
    _ = (Polynomial.X ^ 2 - 1) * 1 := by rw [hc, map_one, one_mul, mul_one]

/-- Over any field `k` with `(2 : k) ≠ 0`, `PrimeSpectrum (k[X] ⧸ (X^2 - 1))` is `Nontrivial`
(having distinct primes at `X = 1` and `X = -1`). -/
theorem nontrivial_primeSpectrum_quotient_X_sq_sub_one {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) :
    Nontrivial (PrimeSpectrum (k[X] ⧸ Ideal.span {(Polynomial.X : k[X]) ^ 2 - 1})) := by
  let I : Ideal k[X] := Ideal.span {(Polynomial.X : k[X]) ^ 2 - 1}
  have hI₁ : I ≤ RingHom.ker (Polynomial.evalRingHom (1 : k)) := by
    rw [Ideal.span_le]; rintro f rfl
    change Polynomial.eval (1 : k) (Polynomial.X ^ 2 - 1) = 0; simp
  have hI₂ : I ≤ RingHom.ker (Polynomial.evalRingHom (-1 : k)) := by
    rw [Ideal.span_le]; rintro f rfl
    change Polynomial.eval (-1 : k) (Polynomial.X ^ 2 - 1) = 0; simp
  let ψ₁ : k[X] ⧸ I →+* k := Ideal.Quotient.lift I (Polynomial.evalRingHom (1 : k)) hI₁
  let ψ₂ : k[X] ⧸ I →+* k := Ideal.Quotient.lift I (Polynomial.evalRingHom (-1 : k)) hI₂
  let p₁ : PrimeSpectrum (k[X] ⧸ I) := PrimeSpectrum.comap ψ₁ ⟨⊥, Ideal.isPrime_bot⟩
  let p₂ : PrimeSpectrum (k[X] ⧸ I) := PrimeSpectrum.comap ψ₂ ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨⟨p₁, p₂, fun hp ↦ ?_⟩⟩
  have hmem : Ideal.Quotient.mk I (Polynomial.X - 1) ∈ p₁.asIdeal := by
    change Polynomial.eval (1 : k) (Polynomial.X - 1) = 0; simp
  rw [hp] at hmem
  have hmem₂ : Polynomial.eval (-1 : k) (Polynomial.X - 1) = 0 := hmem
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hmem₂
  have hneg2 : -(2 : k) = 0 := by
    calc
      -(2 : k) = -1 - 1 := by ring
      _ = 0 := hmem₂
  exact h2 (neg_eq_zero.mp hneg2)

/-- Over any field `k` with `(2 : k) ≠ 0`, the Jacobian multiplication map by `2 * X` on
`B = k[X] ⧸ (X^2 - 1)` has `surjectiveLocus = Set.univ`. -/
theorem surjectiveLocus_two_mul_X_quotient_X_sq_sub_one_eq_univ {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) :
    let B := k[X] ⧸ Ideal.span {(Polynomial.X : k[X]) ^ 2 - 1}
    let j : B := Ideal.Quotient.mk _ (2 * Polynomial.X)
    (LinearMap.mulLeft B j).surjectiveLocus = Set.univ := by
  intro B j
  obtain ⟨u, hu⟩ := isUnit_two_mul_X_quotient_X_sq_sub_one (Ne.isUnit h2)
  have hu' : (u : B) = j := hu
  have hsurj : Function.Surjective (LinearMap.mulLeft B j) := fun b ↦
    ⟨(↑u⁻¹ : B) * b, by
      change j * ((↑u⁻¹ : B) * b) = b
      rw [← mul_assoc, ← hu', u.mul_inv, one_mul]⟩
  rw [Set.eq_univ_iff_forall]
  intro p
  rw [LinearMap.mem_surjectiveLocus_iff]
  exact IsLocalizedModule.map_surjective p.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl B)
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl B)
    (LinearMap.mulLeft B j) hsurj

/-- Over `ℤ`, for `B = ℤ[X] ⧸ (X^2 - 1)`, the Zariski open `surjectiveLocus` of multiplication
by the Jacobian `2 * X` is both nonempty (containing the prime over `(3, X - 1)`) and proper
(excluding the ramified prime over `(2, X - 1)`). -/
theorem nonempty_and_ne_univ_surjectiveLocus_int_quotient_X_sq_sub_one :
    let B := ℤ[X] ⧸ Ideal.span {(Polynomial.X : ℤ[X]) ^ 2 - 1}
    let j : B := Ideal.Quotient.mk _ (2 * Polynomial.X)
    let U := (LinearMap.mulLeft B j).surjectiveLocus
    U.Nonempty ∧ U ≠ Set.univ := by
  intro B j U
  let I : Ideal ℤ[X] := Ideal.span {(Polynomial.X : ℤ[X]) ^ 2 - 1}
  let φ : ℤ[X] →+* ℤ := Polynomial.evalRingHom 1
  have hI : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le]; rintro f rfl
    change Polynomial.eval 1 (Polynomial.X ^ 2 - 1 : ℤ[X]) = 0; simp
  let ψ : B →+* ℤ := Ideal.Quotient.lift I φ hI
  have hp₂ : (Ideal.span {(2 : ℤ)}).IsPrime :=
    Ideal.isPrime_int_iff.mpr (Or.inr ⟨2, Nat.prime_two, rfl⟩)
  have hp₃ : (Ideal.span {(3 : ℤ)}).IsPrime :=
    Ideal.isPrime_int_iff.mpr (Or.inr ⟨3, Nat.prime_three, rfl⟩)
  let p₂ : PrimeSpectrum B := PrimeSpectrum.comap ψ ⟨Ideal.span {(2 : ℤ)}, hp₂⟩
  let p₃ : PrimeSpectrum B := PrimeSpectrum.comap ψ ⟨Ideal.span {(3 : ℤ)}, hp₃⟩
  have hrange : LinearMap.range (LinearMap.mulLeft B j) = Ideal.span {j} := by
    ext b
    simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Ideal.mem_span_singleton,
      dvd_iff_exists_eq_mul_right]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩
  have hψj : ψ j = 2 := by change Polynomial.eval 1 (2 * Polynomial.X : ℤ[X]) = 2; simp
  refine ⟨⟨p₃, ?_⟩, fun huniv ↦ ?_⟩
  · change p₃ ∈ (LinearMap.mulLeft B j).surjectiveLocus
    rw [LinearMap.surjectiveLocus_eq_compl_support_coker, Set.mem_compl_iff,
      Module.support_eq_zeroLocus, hrange, Ideal.annihilator_quotient,
      PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
    change ψ j ∉ Ideal.span {(3 : ℤ)}
    rw [hψj, Ideal.mem_span_singleton]; omega
  · have hp₂U : p₂ ∈ (LinearMap.mulLeft B j).surjectiveLocus := by
      change p₂ ∈ U; rw [huniv]; trivial
    rw [LinearMap.surjectiveLocus_eq_compl_support_coker, Set.mem_compl_iff,
      Module.support_eq_zeroLocus, hrange, Ideal.annihilator_quotient,
      PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem] at hp₂U
    apply hp₂U
    change ψ j ∈ Ideal.span {(2 : ℤ)}
    rw [hψj, Ideal.mem_span_singleton]

end JacobianOpennessExamples

end AlgebraicGeometry
