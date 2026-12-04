module

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.ConnesHaagerup
public import PaperLib.Analysis.VonNeumannAlgebra.PropertyGamma
public import PaperLib.Analysis.VonNeumannAlgebra.SubfactorPlanarAlgebra
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Basic.Denumerable
import TauCeti.GroupTheory.Amenable.DirectedUnion
import TauCeti.GroupTheory.Amenable.Finite
import TauCeti.GroupTheory.FreeGroup.Centralizer

/-!
# Connes Amenable ICC Hyperfiniteness Bridge and Unitary Transport

This module bridges the unconditional (standard Lean axioms) injectivity, hyperfiniteness, and
uniqueness results for discrete group von Neumann algebras with spatial unitary transport and
concrete Type $\mathrm{II}_1$ factor witnesses on $\ell^2(\mathbb{N})$.

## Main declarations

* `PaperLib.VonNeumannAlgebra.isInjective_isAFD_and_starAlgEquiv_of_amenable_icc`: for any
  countable infinite discrete amenable ICC group $\Gamma$, $L(\Gamma)$ is injective,
  approximately finite-dimensional, a Type $\mathrm{II}_1$ factor, and $*$-isomorphic to every
  separable injective Type $\mathrm{II}_1$ factor.
* `PaperLib.VonNeumannAlgebra.isTypeII1Factor_comp_starAlgEquiv_symm`,
  `PaperLib.VonNeumannAlgebra.isTypeII1Factor_mapLinearIsometryEquiv`,
  `PaperLib.VonNeumannAlgebra.exists_isTypeII1Factor_mapLinearIsometryEquiv_iff`,
  `PaperLib.VonNeumannAlgebra.isInjective_isAFD_isFactor_and_isTypeII1Factor_mapLinearIsometryEquiv`
  — $*$-isomorphism and spatial unitary invariance of Type $\mathrm{II}_1$ factors.
* `PaperLib.VonNeumannAlgebra.JonesSubfactorTower.mapLinearIsometryEquiv`,
  `PaperLib.VonNeumannAlgebra.JonesSubfactorTower.higherRelCommutant_mapLinearIsometryEquiv`:
  spatial unitary transport of concrete Jones subfactor towers and their higher relative
  commutants.
* `PaperLib.VonNeumannAlgebra.linearIsometryEquivLpNat`,
  `PaperLib.VonNeumannAlgebra.exists_linearIsometryEquiv_lp_nat`: unitary identification of
  $\ell^2(\alpha)$ (for countable infinite $\alpha$) and any separable infinite-dimensional
  complex Hilbert space with $\ell^2(\mathbb{N})$.
* `PaperLib.VonNeumannAlgebra.infinite_finitaryPerm`,
  `PaperLib.VonNeumannAlgebra.amenable_finitaryPerm`,
  `PaperLib.VonNeumannAlgebra.infinite_conjClass_finitaryPerm`,
  `PaperLib.VonNeumannAlgebra.exists_afd_isTypeII1Factor_lp_nat`: the locally finite ICC group
  $S_\infty$ (`TauCeti.FinitaryPerm`) yields a concrete hyperfinite Type $\mathrm{II}_1$ factor
  acting on $\ell^2(\mathbb{N})$.
* `PaperLib.VonNeumannAlgebra.infinite_freeGroup_nat`,
  `PaperLib.VonNeumannAlgebra.infinite_conjClass_freeGroup`,
  `PaperLib.VonNeumannAlgebra.isTypeII1Factor_and_not_isAFD_groupVonNeumannAlgebra_freeGroup_nat`:
  the free group von Neumann algebra $L(\mathbb{F}_\infty)$ is a concrete non-AFD Type
  $\mathrm{II}_1$ factor.

All proofs use only standard Lean axioms.
-/

public section

open scoped ENNReal InnerProductSpace
open TopologicalSpace VonNeumannAlgebra

namespace PaperLib.VonNeumannAlgebra

/-! ### Section 1: Unconditional Connes Amenable ICC Hyperfiniteness -/

section AmenableICC

/-- **Unconditional Connes amenable ICC hyperfiniteness theorem**: for every countable infinite
discrete amenable ICC group $\Gamma$, the group von Neumann algebra $L(\Gamma)$ is injective,
approximately finite-dimensional, admits a Murray–von Neumann Type $\mathrm{II}_1$ dimension
function, and is $*$-isomorphic to every injective Type $\mathrm{II}_1$ factor on a separable
complex Hilbert space. -/
theorem isInjective_isAFD_and_starAlgEquiv_of_amenable_icc.{u, v}
    {Γ : Type u} [Group Γ] [Countable Γ] [Infinite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hamen : TauCeti.Amenable Γ)
    (hicc : ∀ g : Γ, g ≠ 1 → Set.Infinite {h * g * h⁻¹ | h : Γ}) :
    (groupVonNeumannAlgebra Γ).IsInjective ∧
    (groupVonNeumannAlgebra Γ).IsAFD ∧
    (∃ D : groupVonNeumannAlgebra Γ → ℝ≥0∞,
      StarProjection.IsTypeII1Factor (groupVonNeumannAlgebra Γ) D) ∧
    (∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [SeparableSpace H] (R : VonNeumannAlgebra H) (D : R → ℝ≥0∞),
      R.IsInjective → StarProjection.IsTypeII1Factor R D →
      Nonempty (groupVonNeumannAlgebra Γ ≃⋆ₐ[ℂ] R)) := by
  have hsep : SeparableSpace (lp (fun _ : Γ ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hinj : (groupVonNeumannAlgebra Γ).IsInjective :=
    @isInjective_groupVonNeumannAlgebra_of_amenable Γ _ _ _ hamen
  have hafd : (groupVonNeumannAlgebra Γ).IsAFD :=
    (connes_haagerup_isInjective_iff_isAFD (groupVonNeumannAlgebra Γ)).mp hinj
  have hII1 : StarProjection.IsTypeII1Factor (groupVonNeumannAlgebra Γ)
      (fun x ↦ ENNReal.ofReal (groupTrace Γ x).re) :=
    isTypeII1Factor_groupVonNeumannAlgebra_of_icc hicc
  refine ⟨hinj, hafd, ⟨_, hII1⟩, fun R D hR hRD ↦ ?_⟩
  exact connes_injective_typeII1_factor_unique hinj hR hII1 hRD

end AmenableICC

/-! ### Section 2: Unitary Transport API and Separable $\ell^2(\mathbb{N})$ Models -/

section UnitaryTransport

private lemma isStarProjection_starAlgEquiv_iff {A B : Type*}
    [Semiring A] [Semiring B] [StarRing A] [StarRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) {a : A} :
    IsStarProjection (e a) ↔ IsStarProjection a := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact EquivLike.injective e (by rw [map_mul]; exact h.isIdempotentElem)
    · exact EquivLike.injective e (by rw [map_star]; exact h.isSelfAdjoint)
  · intro h
    refine ⟨?_, ?_⟩
    · change e a * e a = e a
      rw [← map_mul, h.isIdempotentElem]
    · change star (e a) = e a
      rw [← map_star, h.isSelfAdjoint]

private lemma isStarProjection_starAlgEquiv_symm_iff {A B : Type*}
    [Semiring A] [Semiring B] [StarRing A] [StarRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) {b : B} :
    IsStarProjection (e.symm b) ↔ IsStarProjection b := by
  simpa using isStarProjection_starAlgEquiv_iff e.symm (a := b)

private lemma isCentralStarProjection_starAlgEquiv_symm_iff {A B : Type*}
    [Semiring A] [Semiring B] [StarRing A] [StarRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) {z : B} :
    StarProjection.IsCentralStarProjection (e.symm z) ↔
      StarProjection.IsCentralStarProjection z := by
  simp only [StarProjection.isCentralStarProjection_iff,
    isStarProjection_starAlgEquiv_symm_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := congrArg e (h (e.symm x))
    simpa [map_mul] using hx
  · have hx := congrArg e.symm (h (e x))
    simpa [map_mul] using hx

private lemma murrayVonNeumannEquiv_starAlgEquiv_symm_iff {A B : Type*}
    [Semiring A] [Semiring B] [StarRing A] [StarRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) {p q : B} :
    StarProjection.MurrayVonNeumannEquiv (e.symm p) (e.symm q) ↔
      StarProjection.MurrayVonNeumannEquiv p q := by
  simp only [StarProjection.murrayVonNeumannEquiv_iff]
  constructor
  · rintro ⟨v, hv₁, hv₂⟩
    refine ⟨e v, ?_, ?_⟩
    · have h1 := congrArg e hv₁
      simpa [map_mul, map_star] using h1
    · have h2 := congrArg e hv₂
      simpa [map_mul, map_star] using h2
  · rintro ⟨v, hv₁, hv₂⟩
    refine ⟨e.symm v, ?_, ?_⟩
    · rw [← map_star, ← map_mul, hv₁]
    · rw [← map_star, ← map_mul, hv₂]

private lemma isMinimalProjection_starAlgEquiv_symm_iff {A B : Type*}
    [Semiring A] [Semiring B] [StarRing A] [StarRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) {p : B} :
    StarProjection.IsMinimalProjection (e.symm p) ↔
      StarProjection.IsMinimalProjection p := by
  simp only [StarProjection.isMinimalProjection_iff, isStarProjection_starAlgEquiv_symm_iff,
    StarProjection.projLe_iff]
  refine and_congr ?_ (and_congr_right fun _ ↦ ?_)
  · constructor
    · intro h hp; apply h; rw [hp, map_zero]
    · intro h hp; apply h; exact EquivLike.injective e.symm (by rw [hp, map_zero])
  · constructor
    · intro h q hq hqp
      have hq' : IsStarProjection (e.symm q) :=
        (isStarProjection_starAlgEquiv_symm_iff e).mpr hq
      have hqp' : e.symm q * e.symm p = e.symm q := by rw [← map_mul, hqp]
      rcases h (e.symm q) hq' hqp' with h0 | hp'
      · left; exact EquivLike.injective e.symm (by rw [h0, map_zero])
      · right; exact EquivLike.injective e.symm hp'
    · intro h q hq hqp
      have hq' : IsStarProjection (e q) :=
        (isStarProjection_starAlgEquiv_iff e).mpr hq
      have hqp' : e q * p = e q := by
        have := congrArg e hqp
        simpa [map_mul] using this
      rcases h (e q) hq' hqp' with h0 | hp'
      · left; exact EquivLike.injective e (by rw [h0, map_zero])
      · right; exact EquivLike.injective e (by simpa using hp')

/-- Type $\mathrm{II}_1$ factor structure is transported along any unital $*$-algebra isomorphism
`e : A ≃⋆ₐ[ℂ] B` via the pulled-back dimension function `D ∘ e.symm`. -/
theorem isTypeII1Factor_comp_starAlgEquiv_symm {A B : Type*}
    [Semiring A] [Semiring B] [StarRing A] [StarRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) {D : A → ℝ≥0∞} (hT : StarProjection.IsTypeII1Factor A D) :
    StarProjection.IsTypeII1Factor B (D ∘ e.symm) := by
  rw [StarProjection.isTypeII1Factor_iff] at hT ⊢
  obtain ⟨hcent, hdiff, hdim, hrange⟩ := hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [StarProjection.isProjectionCentral_iff] at hcent ⊢
    refine ⟨fun h10 ↦ hcent.1 (by
      have h := congrArg e.symm h10
      simpa [map_one, map_zero] using h), ?_⟩
    intro z hz
    have hz' := (isCentralStarProjection_starAlgEquiv_symm_iff e).mpr hz
    rcases hcent.2 (e.symm z) hz' with h0 | h1
    · left; exact EquivLike.injective e.symm (by rw [h0, map_zero])
    · right; exact EquivLike.injective e.symm (by rw [h1, map_one])
  · rw [StarProjection.isDiffuse_iff] at hdiff ⊢
    intro p hp
    exact hdiff (e.symm p) ((isMinimalProjection_starAlgEquiv_symm_iff e).mpr hp)
  · rw [StarProjection.isDimensionFunction_iff] at hdim ⊢
    obtain ⟨h0, hpos, hadd, hmvn⟩ := hdim
    refine ⟨by simp [h0], ?_, ?_, ?_⟩
    · intro p hp hp0
      have hp' := (isStarProjection_starAlgEquiv_symm_iff e).mpr hp
      have hp0' : e.symm p ≠ 0 := fun h ↦ hp0 (EquivLike.injective e.symm (by rw [h, map_zero]))
      exact hpos (e.symm p) hp' hp0'
    · intro p q hp hq hpq
      have hp' := (isStarProjection_starAlgEquiv_symm_iff e).mpr hp
      have hq' := (isStarProjection_starAlgEquiv_symm_iff e).mpr hq
      have hpq' : e.symm p * e.symm q = 0 := by rw [← map_mul, hpq, map_zero]
      simpa [Function.comp_apply, map_add] using hadd (e.symm p) (e.symm q) hp' hq' hpq'
    · intro p q hp hq heq
      have hp' := (isStarProjection_starAlgEquiv_symm_iff e).mpr hp
      have hq' := (isStarProjection_starAlgEquiv_symm_iff e).mpr hq
      have heq' := (murrayVonNeumannEquiv_starAlgEquiv_symm_iff e).mpr heq
      exact hmvn (e.symm p) (e.symm q) hp' hq' heq'
  · rw [← hrange]
    ext x
    simp only [StarProjection.mem_dimensionRange_iff, Function.comp_apply]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e.symm p, (isStarProjection_starAlgEquiv_symm_iff e).mpr hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e p, (isStarProjection_starAlgEquiv_iff e).mpr hp, by simp⟩

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Spatial unitary conjugation transports a Type $\mathrm{II}_1$ factor dimension function `D` on
`M` to `D ∘ (mapLinearIsometryEquivStarAlgEquiv U M).symm` on `M.mapLinearIsometryEquiv U`. -/
theorem isTypeII1Factor_mapLinearIsometryEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {M : VonNeumannAlgebra H₁} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) :
    StarProjection.IsTypeII1Factor (M.mapLinearIsometryEquiv U)
      (D ∘ (mapLinearIsometryEquivStarAlgEquiv U M).symm) :=
  isTypeII1Factor_comp_starAlgEquiv_symm (mapLinearIsometryEquivStarAlgEquiv U M) hT

/-- Existence of a Type $\mathrm{II}_1$ factor dimension function is invariant under spatial unitary
equivalence. -/
theorem exists_isTypeII1Factor_mapLinearIsometryEquiv_iff (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) :
    (∃ D : M.mapLinearIsometryEquiv U → ℝ≥0∞,
      StarProjection.IsTypeII1Factor (M.mapLinearIsometryEquiv U) D) ↔
    (∃ D : M → ℝ≥0∞, StarProjection.IsTypeII1Factor M D) := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D ∘ (mapLinearIsometryEquivStarAlgEquiv U M), ?_⟩
    simpa using isTypeII1Factor_comp_starAlgEquiv_symm
      (mapLinearIsometryEquivStarAlgEquiv U M).symm hD
  · rintro ⟨D, hD⟩
    exact ⟨_, isTypeII1Factor_mapLinearIsometryEquiv U hD⟩

private lemma isFactor_mapLinearIsometryEquiv_aux (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {M : VonNeumannAlgebra H₁} (hfac : M.IsFactor) :
    (M.mapLinearIsometryEquiv U).IsFactor := by
  rw [isFactor_iff] at hfac ⊢
  ext T
  simp only [center_def, mem_inf, commutant_mapLinearIsometryEquiv,
    mem_mapLinearIsometryEquiv_iff, mem_bot]
  constructor
  · intro h
    have hmem : U.conjStarAlgEquiv.symm T ∈ M.center := by
      rw [center_def, mem_inf]; exact h
    rw [hfac, mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    have hc' := congrArg U.conjStarAlgEquiv hc
    rw [U.conjStarAlgEquiv.apply_symm_apply, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      ← Algebra.algebraMap_eq_smul_one] at hc'
    exact hc'
  · rintro ⟨c, rfl⟩
    have hconj : U.conjStarAlgEquiv.symm (algebraMap ℂ (H₂ →L[ℂ] H₂) c) =
        algebraMap ℂ (H₁ →L[ℂ] H₁) c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
    have hc : algebraMap ℂ (H₁ →L[ℂ] H₁) c ∈ M.center := by
      rw [hfac, mem_bot]; exact ⟨c, rfl⟩
    rw [center_def, mem_inf] at hc
    rwa [hconj]

/-- Spatial unitary conjugation preserves injectivity, approximate finite-dimensionality,
factoriality, and Type $\mathrm{II}_1$ factor structure simultaneously. -/
theorem isInjective_isAFD_isFactor_and_isTypeII1Factor_mapLinearIsometryEquiv
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {M : VonNeumannAlgebra H₁} {D : M → ℝ≥0∞}
    (hinj : M.IsInjective) (hafd : M.IsAFD) (hfac : M.IsFactor)
    (hII1 : StarProjection.IsTypeII1Factor M D) :
    (M.mapLinearIsometryEquiv U).IsInjective ∧
    (M.mapLinearIsometryEquiv U).IsAFD ∧
    (M.mapLinearIsometryEquiv U).IsFactor ∧
    StarProjection.IsTypeII1Factor (M.mapLinearIsometryEquiv U)
      (D ∘ (mapLinearIsometryEquivStarAlgEquiv U M).symm) :=
  ⟨hinj.mapLinearIsometryEquiv U, hafd.mapLinearIsometryEquiv U,
    isFactor_mapLinearIsometryEquiv_aux U hfac,
    isTypeII1Factor_mapLinearIsometryEquiv U hII1⟩

/-- Spatial unitary transport of a concrete Jones subfactor tower along `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
noncomputable def JonesSubfactorTower.mapLinearIsometryEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) {N : ℝ}
    (T : JonesSubfactorTower H₁ N) : JonesSubfactorTower H₂ N where
  one_le_index := T.one_le_index
  alg k := (T.alg k).mapLinearIsometryEquiv U
  alg_mono _ _ hjk := (mapLinearIsometryEquiv_le_iff U).mpr (T.alg_mono hjk)
  proj i := U.conjStarAlgEquiv (T.proj i)
  isStarProjection_proj i :=
    (isStarProjection_starAlgEquiv_iff U.conjStarAlgEquiv).mpr (T.isStarProjection_proj i)
  proj_mem_alg i := by
    rw [mem_mapLinearIsometryEquiv_iff, U.conjStarAlgEquiv.symm_apply_apply]
    exact T.proj_mem_alg i
  proj_mem_commutant i := by
    rw [commutant_mapLinearIsometryEquiv, mem_mapLinearIsometryEquiv_iff,
      U.conjStarAlgEquiv.symm_apply_apply]
    exact T.proj_mem_commutant i
  proj_comm_of_add_two_le h := by
    rw [← map_mul, ← map_mul, T.proj_comm_of_add_two_le h]
  proj_mul_succ_mul i := by
    rw [← map_mul, ← map_mul, T.proj_mul_succ_mul i,
      ← Complex.coe_smul (N⁻¹ : ℝ) (T.proj i), map_smul, Complex.coe_smul]
  succ_mul_proj_mul i := by
    rw [← map_mul, ← map_mul, T.succ_mul_proj_mul i,
      ← Complex.coe_smul (N⁻¹ : ℝ) (T.proj (i + 1)), map_smul, Complex.coe_smul]

/-- The `k`-th von Neumann algebra of a unitarily transported Jones subfactor tower. -/
@[simp, grind =] theorem JonesSubfactorTower.mapLinearIsometryEquiv_alg (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {N : ℝ} (T : JonesSubfactorTower H₁ N) (k : ℕ) :
    (JonesSubfactorTower.mapLinearIsometryEquiv U T).alg k =
      (T.alg k).mapLinearIsometryEquiv U := by rfl

/-- The `i`-th Jones projection of a unitarily transported Jones subfactor tower. -/
@[simp, grind =] theorem JonesSubfactorTower.mapLinearIsometryEquiv_proj (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {N : ℝ} (T : JonesSubfactorTower H₁ N) (i : ℕ) :
    (JonesSubfactorTower.mapLinearIsometryEquiv U T).proj i = U.conjStarAlgEquiv (T.proj i) := by
  rfl

/-- Spatial unitary transport of a Jones subfactor tower conjugates its higher relative commutants.
-/
theorem JonesSubfactorTower.higherRelCommutant_mapLinearIsometryEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {N : ℝ} (T : JonesSubfactorTower H₁ N) (k : ℕ) :
    higherRelCommutant (JonesSubfactorTower.mapLinearIsometryEquiv U T) k =
      (higherRelCommutant T k).mapLinearIsometryEquiv U := by
  rw [higherRelCommutant_def, higherRelCommutant_def, mapLinearIsometryEquiv_alg,
    mapLinearIsometryEquiv_alg, relCommutant_mapLinearIsometryEquiv]

private noncomputable def lpCongrEquiv {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun ξ := ⟨fun y ↦ ξ (e.symm y), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    ((e.symm.summable_iff (f := fun x : α ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩
  invFun η := ⟨fun x ↦ η (e x), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    ((e.summable_iff (f := fun y : β ↦ ‖η y‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((lp.memℓp η).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ξ := by ext x; simp
  right_inv η := by ext y; simp
  norm_map' ξ := by
    let η : lp (fun _ : β ↦ ℂ) 2 := ⟨fun y ↦ ξ (e.symm y),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
        ((e.symm.summable_iff (f := fun x : α ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
          ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)))⟩
    change ‖η‖ = ‖ξ‖
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsq : ‖η‖ ^ (2 : ℝ≥0∞).toReal = ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
      exact Equiv.tsum_eq e.symm (fun x ↦ ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)
    rw [h2] at hsq
    exact (sq_eq_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mp (by simpa using hsq)

/-- Unitary equivalence $\ell^2(\alpha) \simeq \ell^2(\mathbb{N})$ for any countable infinite index
type `α`. -/
noncomputable def linearIsometryEquivLpNat (α : Type*)
    [Countable α] [Infinite α] :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := by
  have : Denumerable α := Classical.choice (nonempty_denumerable α)
  exact lpCongrEquiv (Denumerable.eqv α)

private lemma countable_of_orthonormal {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
    {v : ι → H} (hv : Orthonormal ℂ v) : Countable ι := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable s := hs_count.to_subtype
  have hpick : ∀ i : ι, ∃ x : s, dist (v i) x.1 < (1 / 2 : ℝ) := fun i ↦ by
    obtain ⟨x, hxb, hxs⟩ := hs_dense.inter_open_nonempty (Metric.ball (v i) (1 / 2))
      Metric.isOpen_ball ⟨v i, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨x, hxs⟩, by simpa [Metric.mem_ball, dist_comm] using hxb⟩
  choose f hf using hpick
  refine Function.Injective.countable (f := f) fun i j hij ↦ ?_
  by_contra hne
  have hdist : dist (v i) (v j) < 1 := by
    calc dist (v i) (v j)
        ≤ dist (v i) (f i).1 + dist (f i).1 (v j) := dist_triangle _ _ _
      _ = dist (v i) (f i).1 + dist (v j) (f j).1 := by rw [hij, dist_comm (f j).1 (v j)]
      _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
      _ = 1 := by norm_num
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hne]
    norm_num
  have hlt : ‖v i - v j‖ ^ 2 < 1 ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_lt_pow_left₀ hdist dist_nonneg two_ne_zero
  linarith

/-- Every separable infinite-dimensional complex Hilbert space is unitarily equivalent to
$\ell^2(\mathbb{N})$. -/
theorem exists_linearIsometryEquiv_lp_nat {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hcount : Countable w := countable_of_orthonormal b.orthonormal
  have hwinf : Infinite w := by
    refine not_finite_iff_infinite.mp fun hfin ↦ hinf ?_
    have : Fintype w := Fintype.ofFinite w
    let e : lp (fun _ : w ↦ ℂ) 2 ≃ₗ[ℂ] (w → ℂ) :=
      { toFun := fun f x ↦ f x
        invFun := fun f ↦ ⟨f, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
          (hasSum_fintype _).summable⟩
        left_inv := fun f ↦ by ext x; rfl
        right_inv := fun f ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv (b.repr.toLinearEquiv.trans e).symm
  exact ⟨b.repr.trans (linearIsometryEquivLpNat w)⟩

end UnitaryTransport

/-! ### Section 3: Hyperfinite Type $\mathrm{II}_1$ Factor Witness on $\ell^2(\mathbb{N})$ -/

section HyperfiniteWitness

private lemma finite_compl_fixedBy_swap (a b : ℕ) :
    (MulAction.fixedBy ℕ (Equiv.swap a b))ᶜ.Finite := by
  refine (({a, b} : Set ℕ).toFinite).subset ?_
  intro n hn
  simp only [Set.mem_compl_iff, MulAction.mem_fixedBy, Equiv.Perm.smul_def] at hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra h
  push Not at h
  exact hn (Equiv.swap_apply_of_ne_of_ne h.1 h.2)

/-- The finitary symmetric group $S_\infty$ (`TauCeti.FinitaryPerm`) is infinite. -/
theorem infinite_finitaryPerm : Infinite TauCeti.FinitaryPerm := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ TauCeti.FinitaryPerm.ofPerm (Equiv.swap 0 (n + 1))
      (finite_compl_fixedBy_swap 0 (n + 1))) ?_
  intro m n hmn
  have h0 := congrArg (fun g : TauCeti.FinitaryPerm ↦ g.toPerm 0) hmn
  simp only [TauCeti.FinitaryPerm.toPerm_ofPerm, Equiv.swap_apply_left] at h0
  exact Nat.succ.inj h0

private def finitaryPermSupportSubgroup (N : ℕ) : Subgroup TauCeti.FinitaryPerm where
  carrier := {g | ∀ n, N ≤ n → g.toPerm n = n}
  one_mem' n _ := by simp [TauCeti.FinitaryPerm.toPerm_one]
  mul_mem' {a b} ha hb n hn := by
    rw [TauCeti.FinitaryPerm.toPerm_mul, Equiv.Perm.mul_apply, hb n hn, ha n hn]
  inv_mem' {a} ha n hn := by
    rw [TauCeti.FinitaryPerm.toPerm_inv]
    exact a.toPerm.injective (by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, ha n hn])

private lemma finite_finitaryPermSupportSubgroup (N : ℕ) :
    Finite (finitaryPermSupportSubgroup N) := by
  let φ : finitaryPermSupportSubgroup N → (Fin N → Fin N) := fun g i ↦
    ⟨g.1.toPerm i.1, by
      by_contra hge
      have hle : N ≤ g.1.toPerm i.1 := Nat.le_of_not_lt hge
      have hfix := g.2 (g.1.toPerm i.1) hle
      have heq := g.1.toPerm.injective hfix
      omega⟩
  refine Finite.of_injective φ fun g₁ g₂ h ↦ Subtype.ext (TauCeti.FinitaryPerm.ext ?_)
  ext n
  by_cases hn : n < N
  · exact congrArg Fin.val (congrFun h ⟨n, hn⟩)
  · have hle : N ≤ n := Nat.le_of_not_lt hn
    rw [g₁.2 n hle, g₂.2 n hle]

/-- Equipped with any discrete topology, the finitary symmetric group $S_\infty$ is amenable (as
the directed union of its finite symmetric subgroups $S_N$). -/
theorem amenable_finitaryPerm (t : TopologicalSpace TauCeti.FinitaryPerm)
    (ht : @DiscreteTopology TauCeti.FinitaryPerm t)
    (hG : @IsTopologicalGroup TauCeti.FinitaryPerm t _) :
    @TauCeti.Amenable TauCeti.FinitaryPerm _ t hG := by
  let _ : TopologicalSpace TauCeti.FinitaryPerm := t
  have : DiscreteTopology TauCeti.FinitaryPerm := ht
  have : IsTopologicalGroup TauCeti.FinitaryPerm := hG
  have hmono : Monotone finitaryPermSupportSubgroup := fun _ _ hmn _ hg k hk ↦
    hg k (le_trans hmn hk)
  have hdir : Directed (· ≤ ·) finitaryPermSupportSubgroup := hmono.directed_le
  have htop : ⨆ N, finitaryPermSupportSubgroup N = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy
      (TauCeti.FinitaryPerm.finite_compl_fixedBy_toPerm g)
    exact Subgroup.mem_iSup_of_mem N hN
  have : ∀ N, Finite (finitaryPermSupportSubgroup N) := finite_finitaryPermSupportSubgroup
  have : ∀ N, TauCeti.Amenable (finitaryPermSupportSubgroup N) := fun _ ↦
    TauCeti.Amenable.of_finite
  exact TauCeti.Amenable.of_directed_of_iSup_eq_top hdir htop

/-- Every nontrivial element of $S_\infty$ (`TauCeti.FinitaryPerm`) has an infinite conjugacy
class. -/
theorem infinite_conjClass_finitaryPerm (g : TauCeti.FinitaryPerm) (hg : g ≠ 1) :
    Set.Infinite {h * g * h⁻¹ | h : TauCeti.FinitaryPerm} := by
  have hne : g.toPerm ≠ 1 := fun h ↦
    hg (TauCeti.FinitaryPerm.ext (h.trans TauCeti.FinitaryPerm.toPerm_one.symm))
  have hex : ∃ a : ℕ, g.toPerm a ≠ a := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨a, ha⟩ := hex
  set b := g.toPerm a
  set M := max a b + 1
  let φ : ℕ → TauCeti.FinitaryPerm := fun k ↦
    let s := TauCeti.FinitaryPerm.ofPerm (Equiv.swap b (M + k))
      (finite_compl_fixedBy_swap b (M + k))
    s * g * s⁻¹
  have hφ_eval : ∀ k : ℕ, (φ k).toPerm a = M + k := fun k ↦ by
    have hab : a ≠ b := ha.symm
    have haM : a ≠ M + k := by omega
    simp only [φ, TauCeti.FinitaryPerm.toPerm_mul, TauCeti.FinitaryPerm.toPerm_inv,
      TauCeti.FinitaryPerm.toPerm_ofPerm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne hab haM]
    change Equiv.swap b (M + k) b = M + k
    exact Equiv.swap_apply_left b (M + k)
  have hφ_inj : Function.Injective φ := fun k₁ k₂ hk ↦ by
    have h1 := congrArg (fun x : TauCeti.FinitaryPerm ↦ x.toPerm a) hk
    rw [hφ_eval k₁, hφ_eval k₂] at h1
    omega
  exact (Set.infinite_range_of_injective hφ_inj).mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)

/-- **Concrete hyperfinite Type $\mathrm{II}_1$ factor on $\ell^2(\mathbb{N})$**: there exists an
injective, approximately finite-dimensional Type $\mathrm{II}_1$ factor acting concretely on
$\ell^2(\mathbb{N})$ (constructed by transporting $L(S_\infty)$ along
$\ell^2(S_\infty) \simeq \ell^2(\mathbb{N})$). -/
theorem exists_afd_isTypeII1Factor_lp_nat :
    ∃ (R : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) (D : R → ℝ≥0∞),
      R.IsInjective ∧ R.IsAFD ∧ StarProjection.IsTypeII1Factor R D := by
  let _ : TopologicalSpace TauCeti.FinitaryPerm := ⊥
  have : DiscreteTopology TauCeti.FinitaryPerm := ⟨rfl⟩
  have : Infinite TauCeti.FinitaryPerm := infinite_finitaryPerm
  obtain ⟨hinj, hafd, ⟨D₀, hII1⟩, -⟩ :=
    isInjective_isAFD_and_starAlgEquiv_of_amenable_icc.{0, 0}
      (amenable_finitaryPerm ⊥ ⟨rfl⟩ ⟨⟩) infinite_conjClass_finitaryPerm
  let U : lp (fun _ : TauCeti.FinitaryPerm ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    linearIsometryEquivLpNat TauCeti.FinitaryPerm
  exact ⟨(groupVonNeumannAlgebra TauCeti.FinitaryPerm).mapLinearIsometryEquiv U,
    D₀ ∘ (mapLinearIsometryEquivStarAlgEquiv U
      (groupVonNeumannAlgebra TauCeti.FinitaryPerm)).symm,
    hinj.mapLinearIsometryEquiv U, hafd.mapLinearIsometryEquiv U,
    isTypeII1Factor_mapLinearIsometryEquiv U hII1⟩

end HyperfiniteWitness

/-! ### Section 4: Concrete Non-AFD Type $\mathrm{II}_1$ Factor Witness $L(\mathbb{F}_\infty)$ -/

section FreeGroupWitness

/-- The countably generated free group $\mathbb{F}_\infty = \mathrm{FreeGroup}(\mathbb{N})$ is
infinite. -/
theorem infinite_freeGroup_nat : Infinite (FreeGroup ℕ) :=
  Infinite.of_injective FreeGroup.of FreeGroup.of_injective

private lemma freeGroup_of_zpow_ne_one {α : Type*} (c : α) {k : ℤ} (hk : k ≠ 0) :
    FreeGroup.of c ^ k ≠ 1 := by
  intro h
  have hlift := congrArg (FreeGroup.lift fun _ : α ↦ Multiplicative.ofAdd (1 : ℤ)) h
  simp only [map_zpow, FreeGroup.lift_apply_of, map_one] at hlift
  rw [show Multiplicative.ofAdd (1 : ℤ) ^ k = Multiplicative.ofAdd k by
    rw [← ofAdd_zsmul]; simp] at hlift
  exact hk (Multiplicative.ofAdd.injective hlift)

/-- Every nontrivial element of a nonabelian free group $\mathbb{F}_\alpha$ (`[Nontrivial α]`) has
an infinite conjugacy class. -/
theorem infinite_conjClass_freeGroup {α : Type*} [Nontrivial α] (g : FreeGroup α) (hg : g ≠ 1) :
    Set.Infinite {h * g * h⁻¹ | h : FreeGroup α} := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hnc : ∃ c : α, ¬ Commute g (FreeGroup.of c) := by
    by_contra hall
    push Not at hall
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute (hall a))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute (hall b))
    have hm0 : m = 0 := (FreeGroup.eq_of_of_zpow_eq_of_zpow hab (hm.trans hn.symm)).1
    rw [hm0, zpow_zero] at hm
    exact hg hm.symm
  obtain ⟨c, hc⟩ := hnc
  let φ : ℤ → FreeGroup α := fun k ↦ FreeGroup.of c ^ k * g * (FreeGroup.of c ^ k)⁻¹
  have hφ_inj : Function.Injective φ := fun m n hmn ↦ by
    by_contra hne
    have hcomm_pow : Commute g (FreeGroup.of c ^ (m - n)) := by
      have h1 : FreeGroup.of c ^ m * g = FreeGroup.of c ^ n * g * (FreeGroup.of c ^ n)⁻¹ *
          FreeGroup.of c ^ m := by
        simpa [φ, mul_assoc] using congrArg (· * FreeGroup.of c ^ m) hmn
      have h2 : FreeGroup.of c ^ (m - n) * g = g * FreeGroup.of c ^ (m - n) := by
        calc FreeGroup.of c ^ (m - n) * g
            = (FreeGroup.of c ^ n)⁻¹ * (FreeGroup.of c ^ m * g) := by
              rw [sub_eq_neg_add, zpow_add, zpow_neg, mul_assoc]
          _ = (FreeGroup.of c ^ n)⁻¹ *
                (FreeGroup.of c ^ n * g * (FreeGroup.of c ^ n)⁻¹ * FreeGroup.of c ^ m) := by
              rw [h1]
          _ = g * ((FreeGroup.of c ^ n)⁻¹ * FreeGroup.of c ^ m) := by group
          _ = g * FreeGroup.of c ^ (m - n) := by rw [sub_eq_neg_add, zpow_add, zpow_neg]
      exact h2.symm
    exact hc (IsFreeGroup.commute_of_commute (freeGroup_of_zpow_ne_one c (sub_ne_zero.mpr hne))
      hcomm_pow (Commute.zpow_left rfl _))
  exact (Set.infinite_range_of_injective hφ_inj).mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)

/-- **Concrete non-AFD Type $\mathrm{II}_1$ factor witness**: the free group von Neumann algebra
$L(\mathbb{F}_\infty)$ is a Type $\mathrm{II}_1$ factor that is not approximately
finite-dimensional. -/
theorem isTypeII1Factor_and_not_isAFD_groupVonNeumannAlgebra_freeGroup_nat :
    (∃ D : groupVonNeumannAlgebra (FreeGroup ℕ) → ℝ≥0∞,
      StarProjection.IsTypeII1Factor (groupVonNeumannAlgebra (FreeGroup ℕ)) D) ∧
    ¬ (groupVonNeumannAlgebra (FreeGroup ℕ)).IsAFD := by
  have : Infinite (FreeGroup ℕ) := infinite_freeGroup_nat
  have hII1 : StarProjection.IsTypeII1Factor (groupVonNeumannAlgebra (FreeGroup ℕ))
      (fun x ↦ ENNReal.ofReal (groupTrace (FreeGroup ℕ) x).re) :=
    isTypeII1Factor_groupVonNeumannAlgebra_of_icc infinite_conjClass_freeGroup
  exact ⟨⟨_, hII1⟩, not_isAFD_groupVonNeumannAlgebra_freeGroup_and_fin_two.{0}.1 ℕ⟩

end FreeGroupWitness

end PaperLib.VonNeumannAlgebra
