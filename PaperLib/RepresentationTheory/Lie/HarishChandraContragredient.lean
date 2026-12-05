module

public import PaperLib.Algebra.Lie.CompactRealForm
public import PaperLib.RepresentationTheory.Lie.HarishChandraModule
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.Algebra.Lie.HighestWeight.Verma
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Lie.Dual
import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Basic
import TauCeti.Algebra.Lie.HighestWeight.Weight.Verma
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Antipode
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
import TauCeti.Algebra.Lie.Weights.Borel
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Exponential.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Contragredient Harish-Chandra `(𝔤, K)`-Modules and `sl₂(ℂ)` Verma Witness

Contragredient `(𝔤, K)`-modules, preservation of `(𝔤, K)`-compatibility, `K`-admissibility,
and center-finiteness under contragredient duality, Harish-Chandra biduality for semisimple
`K`-admissible modules, and an infinite-dimensional `(sl₂(ℂ), SO(2))` Verma module witness
under standard Lean axioms.

## Main declarations

* `LieModule.isCenterFinite_dual` and `LieModule.isGKCompatible_dual`: center-finiteness and
  `(𝔤, K)`-compatibility pass to the full algebraic dual.
* `LieModule.gkDual` and `LieModule.gkDualRep`: the contragredient `(𝔤, K)`-module of
  `K`-finite linear functionals, with permanence theorems (`LieModule.isKFinite_gkDual`,
  `LieModule.isGKCompatible_gkDual`, `LieModule.isKAdmissible_gkDual_of_isKAdmissible`,
  `LieModule.isCenterFinite_gkDual_of_isCenterFinite`, `LieModule.isHarishChandraModule_gkDual`).
* `LieModule.gkBidualEquiv`: Harish-Chandra biduality `V ≃ₗ⁅k,𝔤⁆ gkDual (gkDual V)` for
  semisimple `K`-admissible `(𝔤, K)`-modules.
* `LieModule.slTwoVermaCircleRep` and `LieModule.slTwoCircleLieHom`: `Circle`-action and
  infinitesimal embedding on the `sl₂(ℂ)` Verma module `M(0)`, with evaluation lemmas
  (`LieModule.slTwoVermaCircleRep_vermaGenerator`,
  `LieModule.slTwoVermaCircleRep_apply_pow_negative`, `LieModule.slTwoCircleLieHom_apply`,
  `LieModule.slTwoCircleLieHom_apply_generator`, `LieModule.slTwoCircleLieHom_exp`),
  multiplicity-`≤ 1` theorems (`LieModule.slTwoVerma_finrank_circleCharEigenspace_le_one`,
  `LieModule.slTwoVerma_finrank_intertwiningMap_le_one`), and infinite-dimensional Harish-Chandra
  witnesses (`LieModule.slTwoVerma_isHarishChandraModule`,
  `LieModule.slTwoVerma_isInfinitesimalHarishChandraModule`).
-/

public section

universe u uK v w

namespace LieModule

section PrivateHelpers

private lemma finite_of_le_finite {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {P Q : Submodule k V} (hle : P ≤ Q) (hQ : FiniteDimensional k Q) :
    FiniteDimensional k P :=
  Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma isBijective_comp_of_isCompl_ker {k K V W : Type*} [Field k] [Monoid K]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {πK : Representation k K V} {τK : Representation k K W}
    (f : Representation.IntertwiningMap πK τK) (hf : Function.Surjective f)
    {T : Subrepresentation πK} (hT : IsCompl f.ker T) :
    Function.Bijective (f.comp T.subtype) := by
  have hT' := Subrepresentation.isCompl_toSubmodule.mpr hT
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext ?_, fun w ↦ ?_⟩
  · have hm : u - v ∈ f.ker.toSubmodule ⊓ T.toSubmodule :=
      ⟨by simpa using sub_eq_zero.mpr huv, T.toSubmodule.sub_mem hu hv⟩
    rwa [hT'.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hm
  · obtain ⟨v, rfl⟩ := hf w
    obtain ⟨k', hk', t, ht, rfl⟩ :=
      Submodule.mem_sup.mp (hT'.sup_eq_top ▸ (Submodule.mem_top : v ∈ ⊤))
    exact ⟨⟨t, ht⟩, by simp [show f k' = 0 from hk']⟩

private lemma isCenterFinite_of_lin_ker_le {K L N W : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
    [AddCommGroup W] [Module K W]
    (fM : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₗ[K] W)
    (hM : FiniteDimensional K (LinearMap.range fM))
    (hker : LinearMap.ker fM ≤ LinearMap.ker
      ((TauCeti.UniversalEnvelopingAlgebra.representation K L N).comp
        (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val).toLinearMap) :
    IsCenterFinite K L N := by
  let fN := ((TauCeti.UniversalEnvelopingAlgebra.representation K L N).comp
    (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val).toLinearMap
  have _ := hM
  have _ : FiniteDimensional K (↥(Subalgebra.center K (UniversalEnvelopingAlgebra K L)) ⧸
      LinearMap.ker fM) := Module.Finite.equiv fM.quotKerEquivRange.symm
  have hr : LinearMap.range fN = LinearMap.range ((LinearMap.ker fM).liftQ fN hker) := by
    ext T; simp only [LinearMap.mem_range]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨Submodule.Quotient.mk z, hz⟩, fun ⟨q, hq⟩ ↦
      let ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ q
      ⟨z, (Submodule.liftQ_apply _ _ _).symm.trans (hz.symm ▸ hq)⟩⟩
  refine (isCenterFinite_iff K L N).mpr ?_
  change FiniteDimensional K (LinearMap.range fN); rw [hr]; infer_instance

end PrivateHelpers

section DualHelpers

variable {k K : Type*} [Field k]

private lemma isIrreducible_dual_of_finiteDimensional [Group K] {W : Type*} [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] (σ : Representation k K W) [hσ : σ.IsIrreducible] :
    σ.dual.IsIrreducible := by
  have _ := hσ.nontrivial
  refine ⟨fun T ↦ ?_⟩
  let N : Subrepresentation σ :=
    { toSubmodule := T.toSubmodule.dualCoannihilator,
      apply_mem_toSubmodule g v hv := (Submodule.mem_dualCoannihilator _).mpr fun φ hφ ↦ by
        have h := (Submodule.mem_dualCoannihilator v).mp hv (σ.dual g⁻¹ φ)
          (T.apply_mem_toSubmodule g⁻¹ hφ)
        rwa [Representation.dual_apply, Module.Dual.transpose_apply, inv_inv] at h }
  rcases eq_bot_or_eq_top N with hN | hN
  · right; apply Subrepresentation.toSubmodule_injective
    simpa [N, Subspace.dualCoannihilator_dualAnnihilator_eq] using
      congrArg Submodule.dualAnnihilator (congrArg Subrepresentation.toSubmodule hN)
  · left; apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]; intro φ hφ
    refine LinearMap.ext fun w ↦ (Submodule.mem_dualCoannihilator w).mp ?_ φ hφ
    change w ∈ N.toSubmodule; rw [congrArg Subrepresentation.toSubmodule hN]; trivial

private def spanOrbSubrep [Monoid K] {M : Type*} [AddCommGroup M] [Module k M]
    (τK : Representation k K M) (m : M) : Subrepresentation τK where
  toSubmodule := Submodule.span k (Set.range fun g : K ↦ τK g m)
  apply_mem_toSubmodule g _ hψ := by
    induction hψ using Submodule.span_induction with
    | mem _ h => obtain ⟨h', rfl⟩ := h; exact Submodule.subset_span ⟨g * h', by simp [map_mul]⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma finiteDimensional_intertwiningMap_of_finiteDimensional [Monoid K] {M : Type*}
    [AddCommGroup M] [Module k M] (πK : Representation k K M) (hadm : IsKAdmissible πK) :
    ∀ (d : ℕ) {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (τ : Representation k K W), Module.finrank k W = d →
      FiniteDimensional k (Representation.IntertwiningMap τ πK) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W _ _ _ τ hd
    rcases eq_or_ne d 0 with rfl | hd0
    · have _ : Subsingleton W := Module.finrank_zero_iff.mp hd
      have _ : Subsingleton (Representation.IntertwiningMap τ πK) :=
        ⟨fun _ _ ↦ by ext w; simp [Subsingleton.elim w 0]⟩
      exact Module.Finite.of_finite
    · have _ : Nontrivial W := Module.finrank_pos_iff.mp (hd ▸ Nat.pos_of_ne_zero hd0)
      obtain ⟨U, hUne, _⟩ := Representation.exists_isIrreducible_subrepresentation τ
      have _ : FiniteDimensional k U.toSubmodule :=
        Module.Finite.of_injective U.toSubmodule.subtype Subtype.val_injective
      have _ := hadm.finiteDimensional_intertwiningMap U.toRepresentation
      let res : Representation.IntertwiningMap τ πK →ₗ[k]
          Representation.IntertwiningMap U.toRepresentation πK :=
        { toFun := fun f ↦ f.comp U.subtype, map_add' := fun _ _ ↦ by ext; rfl,
          map_smul' := fun _ _ ↦ by ext; rfl }
      have _ : FiniteDimensional k (Representation.IntertwiningMap τ πK ⧸ LinearMap.ker res) :=
        Module.Finite.equiv res.quotKerEquivRange.symm
      have hU_pos : 0 < Module.finrank k U.toSubmodule :=
        have _ : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
          fun h ↦ hUne (Subrepresentation.toSubmodule_injective h)
        Module.finrank_pos
      have _ := ih _ (by have := Submodule.finrank_quotient_add_finrank U.toSubmodule; omega)
        U.quotient rfl
      let qLift : LinearMap.ker res →ₗ[k] Representation.IntertwiningMap U.quotient πK :=
        { toFun := fun f ↦
            { toLinearMap := U.toSubmodule.liftQ f.1.toLinearMap fun u hu ↦ by
                have h0 : (f.1.comp U.subtype) ⟨u, hu⟩ = 0 := congrArg
                  (fun φ : Representation.IntertwiningMap U.toRepresentation πK ↦ φ ⟨u, hu⟩)
                  (LinearMap.mem_ker.mp f.2)
                simpa [Representation.IntertwiningMap.comp_apply,
                  Subrepresentation.coe_subtype] using h0,
              isIntertwining' := fun g ↦ LinearMap.ext fun q ↦ by
                obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
                exact f.1.isIntertwining _ _ g w },
          map_add' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun q ↦ by
            obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl,
          map_smul' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun q ↦ by
            obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl }
      have _ : FiniteDimensional k (LinearMap.ker res) :=
        Module.Finite.of_injective qLift fun _ _ h ↦ Subtype.ext <|
          Representation.IntertwiningMap.ext <| LinearMap.ext fun w ↦
            congrArg (fun ψ : Representation.IntertwiningMap U.quotient πK ↦
              ψ (Submodule.Quotient.mk w)) h
      exact Module.Finite.of_submodule_quotient (LinearMap.ker res)

private noncomputable def spanOfIntertwiningSubrep [Monoid K] {M W : Type*} [AddCommGroup M]
    [Module k M] [AddCommMonoid W] [Module k W] (πK : Representation k K M)
    (τ : Representation k K W) [FiniteDimensional k (Representation.IntertwiningMap τ πK)] :
    Subrepresentation πK :=
  let b := Module.finBasis k (Representation.IntertwiningMap τ πK)
  let Φ : (Fin (Module.finrank k (Representation.IntertwiningMap τ πK)) → W) →ₗ[k] M :=
    { toFun := fun x ↦ ∑ i, b i (x i),
      map_add' := fun _ _ ↦ by simp [map_add, Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ by simp [map_smul, Finset.smul_sum] }
  { toSubmodule := LinearMap.range Φ,
    apply_mem_toSubmodule := fun g _ ⟨x, hx⟩ ↦ ⟨fun i ↦ τ g (x i), by
      rw [← hx]; simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (b i).isIntertwining _ _ g (x i)⟩ }

private lemma mem_spanOfIntertwiningSubrep [Monoid K] {M W : Type*} [AddCommGroup M]
    [Module k M] [AddCommMonoid W] [Module k W] (πK : Representation k K M)
    (τ : Representation k K W) [FiniteDimensional k (Representation.IntertwiningMap τ πK)]
    (f : Representation.IntertwiningMap τ πK) (w : W) :
    f w ∈ (spanOfIntertwiningSubrep πK τ).toSubmodule := by
  let b := Module.finBasis k (Representation.IntertwiningMap τ πK)
  refine ⟨fun i ↦ b.repr f i • w, ?_⟩
  change ∑ i, b i (b.repr f i • w) = f w
  calc ∑ i, b i (b.repr f i • w) = ∑ i, (b.repr f i • b i) w :=
      Finset.sum_congr rfl fun i _ ↦ map_smul (b i) _ w
    _ = (∑ i, b.repr f i • b i) w := by rw [Representation.IntertwiningMap.sum_apply]
    _ = f w := by rw [b.sum_repr f]

private lemma finiteDimensional_spanOfIntertwiningSubrep [Monoid K] {M W : Type*} [AddCommGroup M]
    [Module k M] [AddCommMonoid W] [Module k W] [Module.Finite k W] (πK : Representation k K M)
    (τ : Representation k K W) [FiniteDimensional k (Representation.IntertwiningMap τ πK)] :
    FiniteDimensional k (spanOfIntertwiningSubrep πK τ).toSubmodule :=
  Module.Finite.range _

private lemma finiteDimensional_intertwiningMap_symm_of_isIrreducible [Monoid K] {M W' : Type*}
    [AddCommGroup M] [Module k M] [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
    (πK : Representation k K M) [Representation.IsSemisimpleRepresentation πK]
    (hadm : IsKAdmissible πK) (τ : Representation k K W') [hτ : τ.IsIrreducible] :
    FiniteDimensional k (Representation.IntertwiningMap πK τ) := by
  have _ := hadm.finiteDimensional_intertwiningMap τ
  let S := spanOfIntertwiningSubrep πK τ
  have _ := finiteDimensional_spanOfIntertwiningSubrep πK τ
  let res : Representation.IntertwiningMap πK τ →ₗ[k] (S.toSubmodule →ₗ[k] W') :=
    { toFun := fun g ↦ g.toLinearMap.comp S.toSubmodule.subtype,
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  refine Module.Finite.of_injective res fun g₁ g₂ h12 ↦ sub_eq_zero.mp <| by
    by_contra hne
    have hsurj : Function.Surjective (g₁ - g₂) :=
      (Representation.IntertwiningMap.surjective_iff_range_eq_top _).mpr <|
        (eq_bot_or_eq_top _).resolve_left fun hbot ↦
          hne ((Representation.IntertwiningMap.eq_zero_iff_range_eq_bot _).mpr hbot)
    obtain ⟨T, hT⟩ := exists_isCompl (g₁ - g₂).ker
    let g := (g₁ - g₂).comp T.subtype
    have hg : Function.Bijective g := isBijective_comp_of_isCompl_ker (g₁ - g₂) hsurj hT
    let e := Representation.IntertwiningMap.ofBijective g hg
    let f₀ : Representation.IntertwiningMap τ πK := T.subtype.comp e.symm.toIntertwiningMap
    have _ := hτ.nontrivial; obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W')
    have h0 : (g₁ - g₂) (f₀ w₀) = 0 := sub_eq_zero.mpr <| by
      simpa [res] using congrArg (· ⟨f₀ w₀, mem_spanOfIntertwiningSubrep πK τ f₀ w₀⟩) h12
    have h1 : (g₁ - g₂) (f₀ w₀) = e (e.symm w₀) :=
      (Representation.IntertwiningMap.coe_ofBijective _ _ g hg).symm ▸ rfl
    exact hw₀ ((h1.trans (e.apply_symm_apply w₀)) ▸ h0)

end DualHelpers

section DualCenterFinite

private lemma representation_dual_apply {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (u : UniversalEnvelopingAlgebra K L) (φ : Module.Dual K M) (m : M) :
    TauCeti.UniversalEnvelopingAlgebra.representation K L (Module.Dual K M) u φ m =
      φ (TauCeti.UniversalEnvelopingAlgebra.representation K L M
        (UniversalEnvelopingAlgebra.antipode K u) m) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing φ m with
  | ι _ => simp
  | algebraMap _ => simp [Module.algebraMap_end_apply]
  | add _ _ ihu ihv => simp only [map_add, LinearMap.add_apply, ihu, ihv]
  | mul u v ihu ihv =>
    rw [map_mul, mul_apply_eq_comp, ihu, ihv,
      UniversalEnvelopingAlgebra.antipode_mul_antidistrib K u v, map_mul, mul_apply_eq_comp]

/-- Center-finiteness passes to the full dual Lie module `Module.Dual K M`. -/
theorem isCenterFinite_dual {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (h : IsCenterFinite K L M) : IsCenterFinite K L (Module.Dual K M) := by
  let Z := Subalgebra.center K (UniversalEnvelopingAlgebra K L)
  let repM := (TauCeti.UniversalEnvelopingAlgebra.representation K L M).comp Z.val
  have _ : FiniteDimensional K repM.range := (isCenterFinite_iff K L M).mp h
  let fM : Z →ₗ[K] Module.End K M :=
    { toFun := fun z ↦ TauCeti.UniversalEnvelopingAlgebra.representation K L M
        (UniversalEnvelopingAlgebra.antipode K z.1),
      map_add' := fun _ _ ↦ by simp [map_add], map_smul' := fun _ _ ↦ by simp [map_smul] }
  have hle : LinearMap.range fM ≤ repM.range.toSubmodule := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨UniversalEnvelopingAlgebra.antipode K z.1, Subalgebra.mem_center_iff.mpr
      fun a ↦ ?_⟩, rfl⟩
    calc a * UniversalEnvelopingAlgebra.antipode K z.1
        = UniversalEnvelopingAlgebra.antipode K (UniversalEnvelopingAlgebra.antipode K a) *
            UniversalEnvelopingAlgebra.antipode K z.1 := by
          rw [UniversalEnvelopingAlgebra.antipode_antipode]
      _ = UniversalEnvelopingAlgebra.antipode K (z.1 * UniversalEnvelopingAlgebra.antipode K a) :=
          (UniversalEnvelopingAlgebra.antipode_mul_antidistrib K z.1 _).symm
      _ = UniversalEnvelopingAlgebra.antipode K
            (UniversalEnvelopingAlgebra.antipode K a * z.1) := by
          rw [Subalgebra.mem_center_iff.mp z.2]
      _ = UniversalEnvelopingAlgebra.antipode K z.1 * a := by
          rw [UniversalEnvelopingAlgebra.antipode_mul_antidistrib,
            UniversalEnvelopingAlgebra.antipode_antipode]
  refine isCenterFinite_of_lin_ker_le fM
    (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
    fun z hz ↦ ?_
  rw [LinearMap.mem_ker] at hz ⊢; ext φ m
  change TauCeti.UniversalEnvelopingAlgebra.representation K L (Module.Dual K M) z.1 φ m = 0
  rw [representation_dual_apply]
  change φ (fM z m) = 0; rw [congrArg (fun T : Module.End K M ↦ T m) hz]; simp

end DualCenterFinite

section Contragredient

variable {k : Type u} {K : Type uK} {𝔤 : Type*} {V : Type v}
  [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Group K]
  [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- `(𝔤, K)`-compatibility passes to the full dual representation `πK.dual`. -/
theorem isGKCompatible_dual {AdK : Representation k K 𝔤} {πK : Representation k K V}
    (hcomp : IsGKCompatible AdK πK) : IsGKCompatible AdK πK.dual :=
  (isGKCompatible_iff AdK πK.dual).mpr fun g X φ ↦ by
    ext v; simp only [Representation.dual_apply, Module.Dual.transpose_apply,
      LinearMap.comp_apply, Module.Dual.lie_apply]
    have hAd : AdK g⁻¹ (AdK g X) = X := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [((isGKCompatible_iff AdK πK).mp hcomp) g⁻¹ (AdK g X) v, hAd]

/-- The **contragredient `(𝔤, K)`-module** `gkDual AdK πK hcomp` is the `K`-finite `𝔤`-submodule
of `Module.Dual k V`. -/
def gkDual [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤) (πK : Representation k K V)
    (hcomp : IsGKCompatible AdK πK) : LieSubmodule k 𝔤 (Module.Dual k V) :=
  kFiniteLieSubmodule AdK πK.dual (isGKCompatible_dual hcomp)

/-- Underlying `k`-submodule of `LieModule.gkDual`. -/
@[simp] theorem toSubmodule_gkDual [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) :
    (gkDual AdK πK hcomp).toSubmodule = πK.dual.kFiniteSubmodule :=
  toSubmodule_kFiniteLieSubmodule AdK πK.dual (isGKCompatible_dual hcomp)

/-- Membership in `LieModule.gkDual` means `K`-finiteness in `πK.dual`. -/
@[simp, grind =] theorem mem_gkDual [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) {φ : Module.Dual k V} :
    φ ∈ gkDual AdK πK hcomp ↔ φ ∈ πK.dual.kFiniteSubmodule := by
  change φ ∈ (gkDual AdK πK hcomp).toSubmodule ↔ φ ∈ πK.dual.kFiniteSubmodule
  rw [toSubmodule_gkDual]

/-- The canonical `K`-representation on the contragredient `(𝔤, K)`-module `gkDual`. -/
def gkDualRep [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤) (πK : Representation k K V)
    (hcomp : IsGKCompatible AdK πK) : Representation k K (gkDual AdK πK hcomp) :=
  kFiniteRepresentation AdK πK.dual (isGKCompatible_dual hcomp)

/-- Action of `LieModule.gkDualRep` evaluated on a vector `v : V`. -/
@[simp] theorem gkDualRep_apply [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) (g : K)
    (φ : gkDual AdK πK hcomp) (v : V) :
    ((gkDualRep AdK πK hcomp g φ : Module.Dual k V) v) = φ.1 (πK g⁻¹ v) := by
  have h := kFiniteRepresentation_apply AdK πK.dual (isGKCompatible_dual hcomp) g φ
  exact (congrArg (fun α : Module.Dual k V ↦ α v) h).trans
    (by simp [Representation.dual_apply, Module.Dual.transpose_apply])

/-- The contragredient `(𝔤, K)`-module `gkDual` is `K`-finite. -/
theorem isKFinite_gkDual [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) :
    IsKFinite (gkDualRep AdK πK hcomp) :=
  isKFinite_kFiniteRepresentation AdK πK.dual (isGKCompatible_dual hcomp)

/-- The contragredient `(𝔤, K)`-module `gkDual` is `(𝔤, K)`-compatible. -/
theorem isGKCompatible_gkDual [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) :
    IsGKCompatible AdK (gkDualRep AdK πK hcomp) :=
  isGKCompatible_kFiniteRepresentation AdK πK.dual (isGKCompatible_dual hcomp)

/-- The contragredient `(𝔤, K)`-module of a semisimple `K`-admissible `(𝔤, K)`-module is
`K`-admissible. -/
theorem isKAdmissible_gkDual_of_isKAdmissible [FiniteDimensional k 𝔤]
    (AdK : Representation k K 𝔤) (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK)
    [Representation.IsSemisimpleRepresentation πK] (hadm : IsKAdmissible πK) :
    IsKAdmissible (gkDualRep AdK πK hcomp) := by
  refine (isKAdmissible_iff _).mpr
    ⟨(isKFinite_iff _).mp (isKFinite_gkDual AdK πK hcomp), fun W _ _ _ σ _ ↦ ?_⟩
  have _ := isIrreducible_dual_of_finiteDimensional σ
  have _ : FiniteDimensional k (Representation.IntertwiningMap πK σ.dual) :=
    finiteDimensional_intertwiningMap_symm_of_isIrreducible πK hadm σ.dual
  let e := (Module.finBasis k (Representation.IntertwiningMap πK σ.dual)).equivFun
  let Φ : Representation.IntertwiningMap σ (gkDualRep AdK πK hcomp) →ₗ[k]
      Representation.IntertwiningMap πK σ.dual :=
    { toFun := fun f ↦
        { toLinearMap :=
            { toFun := fun v ↦
                { toFun := fun w ↦ (f w).1 v,
                  map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp },
              map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp },
          isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
            have h := congrArg (fun φ : gkDual AdK πK hcomp ↦ φ.1 v) (f.isIntertwining _ _ g⁻¹ w)
            simpa [gkDualRep_apply, Representation.dual_apply,
              Module.Dual.transpose_apply] using h.symm },
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  exact Module.Finite.of_injective (e.toLinearMap.comp Φ) fun _ _ h12 ↦ by
    have h12' := e.injective h12
    ext w v; exact congrArg (fun φ : Representation.IntertwiningMap πK σ.dual ↦ φ v w) h12'

private lemma dual_comp_projectionOnto_mem_gkDual [FiniteDimensional k 𝔤]
    (AdK : Representation k K 𝔤) (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK)
    {S C : Subrepresentation πK} [FiniteDimensional k S.toSubmodule] (hSC : IsCompl S C)
    (β : Module.Dual k S.toSubmodule) :
    β.comp (S.toSubmodule.projectionOnto C.toSubmodule
      (Subrepresentation.isCompl_toSubmodule.mpr hSC)) ∈ gkDual AdK πK hcomp := by
  have hSC' := Subrepresentation.isCompl_toSubmodule.mpr hSC
  let pS := S.toSubmodule.projectionOnto C.toSubmodule hSC'
  rw [mem_gkDual, Representation.mem_kFiniteSubmodule]
  refine finite_of_le_finite
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦ ?_))
    (inferInstance : FiniteDimensional k (LinearMap.range pS.dualMap))
  refine ⟨S.toRepresentation.dual g β, LinearMap.ext fun u ↦ ?_⟩
  obtain ⟨s, hs, c, hc, rfl⟩ :=
    Submodule.mem_sup.mp (hSC'.sup_eq_top ▸ (Submodule.mem_top : u ∈ ⊤))
  simp only [LinearMap.dualMap_apply, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, map_add]
  dsimp only [pS]
  rw [Submodule.projectionOnto_apply_of_mem_left hSC' hs,
    Submodule.projectionOnto_apply_of_mem_right hSC' hc,
    Submodule.projectionOnto_apply_of_mem_left hSC' (S.apply_mem_toSubmodule g⁻¹ hs),
    Submodule.projectionOnto_apply_of_mem_right hSC' (C.apply_mem_toSubmodule g⁻¹ hc)]
  simp; rfl

private noncomputable def gkBidualHom [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) (hadm : IsKAdmissible πK) :
    V →ₗ⁅k,𝔤⁆ gkDual AdK (gkDualRep AdK πK hcomp) (isGKCompatible_gkDual AdK πK hcomp) :=
  let ev : V →ₗ[k] Module.Dual k (gkDual AdK πK hcomp) :=
    { toFun := fun v ↦
        { toFun := fun φ ↦ φ.1 v,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  { toLinearMap :=
      { toFun := fun v ↦ ⟨ev v, (mem_gkDual _ _ _).mpr <|
          (Representation.mem_kFiniteSubmodule _).mpr <| by
            have _ : FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g v)) :=
              (isKFinite_iff πK).mp hadm.isKFinite v
            exact finite_of_le_finite (Q := LinearMap.range (ev.comp
              (Submodule.span k (Set.range fun g : K ↦ πK g v)).subtype))
              (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦
                ⟨⟨πK g v, Submodule.subset_span ⟨g, rfl⟩⟩, LinearMap.ext fun φ ↦ by
                  change φ.1 (πK g v) = (gkDualRep AdK πK hcomp).dual g (ev v) φ
                  simp only [Representation.dual_apply, Module.Dual.transpose_apply,
                    LinearMap.comp_apply, ev, LinearMap.coe_mk, AddHom.coe_mk, gkDualRep_apply,
                    inv_inv]⟩)) inferInstance⟩,
        map_add' := fun _ _ ↦ Subtype.ext (by ext; simp [ev]),
        map_smul' := fun _ _ ↦ Subtype.ext (by ext; simp [ev]) },
    map_lie' := fun {X v} ↦ Subtype.ext <| LinearMap.ext fun φ ↦ by
      change φ.1 ⁅X, v⁆ = -(⁅X, (φ : Module.Dual k V)⁆ v); rw [Module.Dual.lie_apply, neg_neg] }

private lemma gkBidualHom_bijective [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK)
    [Representation.IsSemisimpleRepresentation πK] (hadm : IsKAdmissible πK) :
    Function.Bijective (gkBidualHom AdK πK hcomp hadm) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun v hv ↦ by_contra fun hv0 ↦ ?_, fun Ψ ↦ ?_⟩
  · let W := spanOrbSubrep πK v
    have _ : FiniteDimensional k W.toSubmodule := (isKFinite_iff πK).mp hadm.isKFinite v
    obtain ⟨C, hWC⟩ := exists_isCompl W
    have hWC' := Subrepresentation.isCompl_toSubmodule.mpr hWC
    let b := Module.finBasis k W.toSubmodule
    have hvW : v ∈ W.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    obtain ⟨i, hi⟩ : ∃ i, b.coord i ⟨v, hvW⟩ ≠ 0 := by
      by_contra! hall; exact hv0 <| congrArg Subtype.val <|
        (b.sum_repr ⟨v, hvW⟩).symm.trans (Finset.sum_eq_zero fun i _ ↦ by
          simp [← b.coord_apply, hall i])
    let pW := W.toSubmodule.projectionOnto C.toSubmodule hWC'
    have hval := congrArg
      (fun f ↦ f.1 ⟨(b.coord i).comp pW, dual_comp_projectionOnto_mem_gkDual _ _ hcomp hWC _⟩) hv
    change ((b.coord i).comp pW) v = 0 at hval
    exact hi (by simpa [pW, Submodule.projectionOnto_apply_of_mem_left hWC' hvW] using hval)
  · let ρ₁ := gkDualRep AdK πK hcomp; let W := spanOrbSubrep ρ₁.dual Ψ.1
    have _ : FiniteDimensional k W.toSubmodule :=
      (Representation.mem_kFiniteSubmodule ρ₁.dual).mp ((mem_gkDual _ _ _).mp Ψ.2)
    have _ := finiteDimensional_intertwiningMap_of_finiteDimensional πK hadm
      (W := W.toSubmodule) (Module.finrank k W.toSubmodule) W.toRepresentation rfl
    let S := spanOfIntertwiningSubrep πK W.toRepresentation
    have _ := finiteDimensional_spanOfIntertwiningSubrep πK W.toRepresentation
    obtain ⟨C, hSC⟩ := exists_isCompl S
    have hSC' := Subrepresentation.isCompl_toSubmodule.mpr hSC
    let resS : gkDual AdK πK hcomp →ₗ[k] Module.Dual k S.toSubmodule :=
      { toFun := fun φ ↦ φ.1.comp S.toSubmodule.subtype, map_add' := fun _ _ ↦ by ext; simp,
        map_smul' := fun _ _ ↦ by ext; simp }
    have hresS_surj : Function.Surjective resS := fun β ↦
      ⟨⟨β.comp (S.toSubmodule.projectionOnto C.toSubmodule hSC'),
        dual_comp_projectionOnto_mem_gkDual AdK πK hcomp hSC β⟩,
        LinearMap.ext fun ⟨s, hs⟩ ↦ by
          simp [resS, Submodule.projectionOnto_apply_of_mem_left hSC' hs]⟩
    have hker : LinearMap.ker resS ≤ LinearMap.ker Ψ.1 := fun φ hφ ↦ by
      rw [LinearMap.mem_ker] at hφ ⊢
      let F := spanOrbSubrep ρ₁ φ
      have _ : FiniteDimensional k F.toSubmodule :=
        (isKFinite_iff _).mp (isKFinite_gkDual AdK πK hcomp) φ
      let N_F : Subrepresentation πK :=
        { toSubmodule :=
            { carrier := {v : V | ∀ ψ ∈ F.toSubmodule, (ψ : Module.Dual k V) v = 0},
              zero_mem' := fun _ _ ↦ map_zero _,
              add_mem' := fun hu hv ψ hψ ↦ by rw [map_add, hu ψ hψ, hv ψ hψ, add_zero],
              smul_mem' := fun _ _ hv ψ hψ ↦ by rw [map_smul, hv ψ hψ, smul_zero] },
          apply_mem_toSubmodule g v hv ψ hψ := by
            simpa [ρ₁, gkDualRep_apply] using hv (ρ₁ g⁻¹ ψ) (F.apply_mem_toSubmodule g⁻¹ hψ) }
      have hSN : S ≤ N_F := fun s hs ψ hψ ↦ by
        induction hψ using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨g, rfl⟩ := h
          simpa [ρ₁, gkDualRep_apply, resS] using
            congrArg (fun x ↦ x ⟨πK g⁻¹ s, S.apply_mem_toSubmodule g⁻¹ hs⟩) hφ
        | zero => simp
        | add _ _ _ _ ha hb => simp [ha, hb]
        | smul _ _ _ ha => simp [ha]
      obtain ⟨D, hND⟩ := exists_isCompl N_F
      have hND' := Subrepresentation.isCompl_toSubmodule.mpr hND
      let ev : Representation.IntertwiningMap D.toRepresentation F.toRepresentation.dual :=
        { toLinearMap :=
            { toFun := fun d ↦
                { toFun := fun ψ ↦ ψ.1.1 d.1,
                  map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
              map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp },
          isIntertwining' := fun g ↦ LinearMap.ext fun d ↦ LinearMap.ext fun ψ ↦ by
            change ψ.1.1 (πK g d.1) = (ρ₁ g⁻¹ ψ.1).1 d.1; simp [ρ₁] }
      have hev_inj : Function.Injective ev := fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext <| by
        have hm : u - v ∈ N_F.toSubmodule ⊓ D.toSubmodule := ⟨fun ψ hψ ↦ by
          rw [map_sub, sub_eq_zero]
          exact congrArg (fun α : Module.Dual k F.toSubmodule ↦ α ⟨ψ, hψ⟩) huv,
          D.toSubmodule.sub_mem hu hv⟩
        rwa [hND'.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hm
      have _ : FiniteDimensional k D.toSubmodule :=
        Module.Finite.of_injective ev.toLinearMap hev_inj
      let resD : F.toSubmodule →ₗ[k] Module.Dual k D.toSubmodule :=
        { toFun := fun ψ ↦ ψ.1.1.comp D.toSubmodule.subtype, map_add' := fun _ _ ↦ by ext; simp,
          map_smul' := fun _ _ ↦ by ext; simp }
      have hresD_inj : Function.Injective resD := fun ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩ h12 ↦ Subtype.ext <|
        Subtype.ext <| LinearMap.ext fun v ↦ by
          obtain ⟨n, hn, d, hd, rfl⟩ := Submodule.mem_sup.mp
            (hND'.sup_eq_top ▸ (Submodule.mem_top : v ∈ ⊤))
          have hD := congrArg (fun α : Module.Dual k D.toSubmodule ↦ α ⟨d, hd⟩) h12
          simp only [resD, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
            Submodule.coe_subtype] at hD
          rw [map_add, map_add, hn ψ₁ h₁, hn ψ₂ h₂, zero_add, zero_add, hD]
      have hev_bij : Function.Bijective ev := ⟨hev_inj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank <| le_antisymm
          (by simpa using LinearMap.finrank_le_finrank_of_injective hev_inj)
          (by simpa [Subspace.dual_finrank_eq] using
            LinearMap.finrank_le_finrank_of_injective hresD_inj)).mp hev_inj⟩
      let e_ev := Representation.IntertwiningMap.ofBijective ev hev_bij
      let χ : Representation.IntertwiningMap W.toRepresentation F.toRepresentation.dual :=
        { toLinearMap := F.toSubmodule.subtype.dualMap.comp W.toSubmodule.subtype,
          isIntertwining' := fun g ↦ LinearMap.ext fun w ↦ LinearMap.ext fun ψ ↦ by
            change (ρ₁.dual g w.1) ψ.1 = w.1 (ρ₁ g⁻¹ ψ.1)
            simp [Representation.dual_apply, Module.Dual.transpose_apply] }
      let f : Representation.IntertwiningMap W.toRepresentation πK :=
        D.subtype.comp (e_ev.symm.toIntertwiningMap.comp χ)
      let w₀ : W.toSubmodule := ⟨Ψ.1, Submodule.subset_span ⟨1, by
        ext φ; simp [Representation.dual_apply, Module.Dual.transpose_apply]⟩⟩
      have hf0 : f w₀ ∈ N_F.toSubmodule ⊓ D.toSubmodule :=
        ⟨hSN (mem_spanOfIntertwiningSubrep πK W.toRepresentation f w₀), by
          simp [f, Representation.IntertwiningMap.comp_apply, Subrepresentation.coe_subtype]⟩
      rw [hND'.disjoint.eq_bot, Submodule.mem_bot] at hf0
      have hχ0 : χ w₀ = 0 := e_ev.symm.toLinearEquiv.injective <|
        (D.subtype_injective (show D.subtype (e_ev.symm.toLinearEquiv (χ w₀)) = D.subtype 0 by
          simpa [f, Representation.IntertwiningMap.comp_apply] using hf0)).trans (map_zero _).symm
      exact congrArg (· ⟨φ, Submodule.subset_span ⟨1, by simp⟩⟩) hχ0
    let β : Module.Dual k (Module.Dual k S.toSubmodule) :=
      ((LinearMap.ker resS).liftQ Ψ.1 hker).comp
        (LinearMap.quotKerEquivOfSurjective resS hresS_surj).symm.toLinearMap
    refine ⟨((Module.evalEquiv k S.toSubmodule).symm β).1,
      Subtype.ext <| LinearMap.ext fun φ ↦ ?_⟩
    have h1 := congrArg (fun Φ : Module.Dual k (Module.Dual k S.toSubmodule) ↦ Φ (resS φ))
      ((Module.evalEquiv k S.toSubmodule).apply_symm_apply β)
    rw [Module.evalEquiv_apply, Module.Dual.eval_apply] at h1; dsimp only [β] at h1
    rwa [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← LinearMap.quotKerEquivOfSurjective_apply_mk resS hresS_surj φ,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply] at h1

/-- **Harish-Chandra biduality**: for a semisimple `K`-admissible `(𝔤, K)`-module `V`,
canonical evaluation identifies `V` with the double contragredient `gkDual (gkDual V)`. -/
noncomputable def gkBidualEquiv [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK)
    [Representation.IsSemisimpleRepresentation πK] (hadm : IsKAdmissible πK) :
    V ≃ₗ⁅k,𝔤⁆ gkDual AdK (gkDualRep AdK πK hcomp) (isGKCompatible_gkDual AdK πK hcomp) :=
  { LinearEquiv.ofBijective (gkBidualHom AdK πK hcomp hadm).toLinearMap
      (gkBidualHom_bijective AdK πK hcomp hadm) with
    map_lie' := (gkBidualHom AdK πK hcomp hadm).map_lie' }

/-- Pointwise evaluation formula for `LieModule.gkBidualEquiv`. -/
@[simp] theorem gkBidualEquiv_apply [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK)
    [Representation.IsSemisimpleRepresentation πK] (hadm : IsKAdmissible πK)
    (v : V) (φ : gkDual AdK πK hcomp) :
    (gkBidualEquiv AdK πK hcomp hadm v).1 φ = φ.1 v := by
  simp [gkBidualEquiv, gkBidualHom]

/-- `LieModule.gkBidualEquiv` intertwines the `K`-representations `πK` and `gkDualRep`. -/
@[simp] theorem gkBidualEquiv_map_rep [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK)
    [Representation.IsSemisimpleRepresentation πK] (hadm : IsKAdmissible πK)
    (g : K) (v : V) :
    gkBidualEquiv AdK πK hcomp hadm (πK g v) =
      gkDualRep AdK (gkDualRep AdK πK hcomp) (isGKCompatible_gkDual AdK πK hcomp) g
        (gkBidualEquiv AdK πK hcomp hadm v) := by ext φ; simp

/-- Center-finiteness passes to the contragredient `(𝔤, K)`-module `gkDual`. -/
theorem isCenterFinite_gkDual_of_isCenterFinite [FiniteDimensional k 𝔤]
    (AdK : Representation k K 𝔤) (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK)
    (h : IsCenterFinite k 𝔤 V) : IsCenterFinite k 𝔤 (gkDual AdK πK hcomp) :=
  isCenterFinite_lieSubmodule (isCenterFinite_dual h) (gkDual AdK πK hcomp)

/-- The contragredient of a semisimple Harish-Chandra module is a Harish-Chandra module. -/
theorem isHarishChandraModule_gkDual [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) [Representation.IsSemisimpleRepresentation πK]
    (h : IsHarishChandraModule AdK πK) :
    IsHarishChandraModule AdK (gkDualRep AdK πK ((isHarishChandraModule_iff _ _).mp h).1) := by
  have ⟨hcomp, hadm, hcf⟩ := (isHarishChandraModule_iff _ _).mp h
  exact (isHarishChandraModule_iff _ _).mpr
    ⟨isGKCompatible_gkDual AdK πK hcomp,
      isKAdmissible_gkDual_of_isKAdmissible AdK πK hcomp hadm,
      isCenterFinite_gkDual_of_isCenterFinite AdK πK hcomp hcf⟩

end Contragredient

section Sl2VermaWitness

open LieAlgebra Manifold TauCeti
open scoped LieAlgebra Manifold

private abbrev sl2 := SpecialLinear.sl (Fin 2) ℂ

private noncomputable abbrev sl2Cartan := slTwoDiagonalCartan ℂ

private noncomputable abbrev sl2Base := slTwoPositiveBase ℂ

private noncomputable abbrev sl2PosRoots := posRoots (IsKilling.rootSystem sl2Cartan) sl2Base

private noncomputable abbrev sl2Verma := VermaModule sl2Base (0 : Module.Dual ℂ sl2Cartan)

@[instance_reducible]
private local instance instSlTwoPosRootsOrder : LinearOrder sl2PosRoots where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  le_antisymm a b _ _ := Subtype.ext <| by
    have ha := (mem_posRootsFinset _ _ _).mpr a.2; have hb := (mem_posRootsFinset _ _ _).mpr b.2
    rw [posRootsFinset_slTwoPositiveBase, Finset.mem_singleton] at ha hb; rw [ha, hb]
  le_total _ _ := Or.inl trivial
  toDecidableLE := fun _ _ ↦ isTrue trivial

private noncomputable def slTwoRootPosIdx : sl2PosRoots :=
  ⟨slTwoRootIndex ℂ, support_subset_posRoots _ _ slTwoRootIndex_mem_support⟩

private lemma slTwoPosRoots_eq_idx (i : sl2PosRoots) : i = slTwoRootPosIdx :=
  instSlTwoPosRootsOrder.le_antisymm i slTwoRootPosIdx trivial trivial

private noncomputable def slTwoVermaPBWBasis : Module.Basis (sl2PosRoots →₀ ℕ) ℂ sl2Verma :=
  vermaBasis sl2Base 0 (negativeNilradicalBasis sl2Cartan sl2Base)

private lemma slTwoVerma_sum_repr (v : sl2Verma) :
    ∑ m ∈ (slTwoVermaPBWBasis.repr v).support,
      slTwoVermaPBWBasis.repr v m • slTwoVermaPBWBasis m = v :=
  (Finsupp.linearCombination_apply _ _).symm.trans (slTwoVermaPBWBasis.linearCombination_repr v)

private noncomputable def slTwoVermaCircleLin (z : Circle) : Module.End ℂ sl2Verma :=
  slTwoVermaPBWBasis.constr ℂ fun n ↦
    (z : ℂ) ^ (-2 * (n slTwoRootPosIdx : ℤ)) • slTwoVermaPBWBasis n

private lemma slTwoVermaCircleLin_basis (z : Circle) (n : sl2PosRoots →₀ ℕ) :
    slTwoVermaCircleLin z (slTwoVermaPBWBasis n) =
      (z : ℂ) ^ (-2 * (n slTwoRootPosIdx : ℤ)) • slTwoVermaPBWBasis n :=
  slTwoVermaPBWBasis.constr_basis ℂ _ n

/-- Canonical `Circle` (`SO(2)`) representation on the `sl₂(ℂ)` Verma module `M(0)`, scaling each
PBW basis vector `e_n` by `z ^ (-2 * n)`. -/
noncomputable def slTwoVermaCircleRep :
    Representation ℂ Circle (VermaModule (slTwoPositiveBase ℂ)
      (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ))) where
  toFun := slTwoVermaCircleLin
  map_one' := slTwoVermaPBWBasis.ext fun n ↦ by
    rw [slTwoVermaCircleLin_basis]; simp
  map_mul' z₁ z₂ := slTwoVermaPBWBasis.ext fun n ↦ by
    rw [slTwoVermaCircleLin_basis, mul_apply_eq_comp, slTwoVermaCircleLin_basis,
      LinearMap.map_smul, slTwoVermaCircleLin_basis, smul_smul, Circle.coe_mul, mul_zpow,
      mul_comm]

private lemma slTwoVermaCircleRep_basis (z : Circle) (n : sl2PosRoots →₀ ℕ) :
    slTwoVermaCircleRep z (slTwoVermaPBWBasis n) =
      (z : ℂ) ^ (-2 * (n slTwoRootPosIdx : ℤ)) • slTwoVermaPBWBasis n :=
  slTwoVermaCircleLin_basis z n

/-- `Circle` fixes the highest-weight generator `v₀` of `M(0)`. -/
@[simp] theorem slTwoVermaCircleRep_vermaGenerator (z : Circle) :
    slTwoVermaCircleRep z
        (vermaGenerator (slTwoPositiveBase ℂ) (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ))) =
      vermaGenerator (slTwoPositiveBase ℂ) (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ)) := by
  have h0 : vermaGenerator (slTwoPositiveBase ℂ) (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ)) =
      slTwoVermaPBWBasis 0 := by
    rw [slTwoVermaPBWBasis, vermaBasis_apply, Module.Basis.pbwBasis_zero,
      map_one (UniversalEnvelopingAlgebra.map ℂ (negativeNilradical sl2Cartan sl2Base).incl),
      one_smul]
  rw [h0, slTwoVermaCircleRep_basis]
  simp

private lemma slTwoVermaPBWBasis_repr_circleRep (z : Circle) (v : sl2Verma)
    (n : sl2PosRoots →₀ ℕ) :
    slTwoVermaPBWBasis.repr (slTwoVermaCircleRep z v) n =
      (z : ℂ) ^ (-2 * (n slTwoRootPosIdx : ℤ)) * slTwoVermaPBWBasis.repr v n := by
  let f : (sl2PosRoots →₀ ℕ) →₀ ℂ := ∑ m ∈ (slTwoVermaPBWBasis.repr v).support,
    Finsupp.single m ((z : ℂ) ^ (-2 * (m slTwoRootPosIdx : ℤ)) * slTwoVermaPBWBasis.repr v m)
  have hf : slTwoVermaCircleRep z v = Finsupp.linearCombination ℂ slTwoVermaPBWBasis f := by
    conv_lhs => rw [← slTwoVerma_sum_repr v]
    rw [map_sum]; simp only [f, map_sum, Finsupp.linearCombination_single]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [map_smul, slTwoVermaCircleRep_basis, smul_smul, mul_comm]
  rw [hf, slTwoVermaPBWBasis.repr_linearCombination, ← Finsupp.lapply_apply (R := ℂ) n, map_sum]
  simp only [Finsupp.lapply_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finsupp.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private lemma slTwoCartan_lie_pbwBasis (n : sl2PosRoots →₀ ℕ) :
    ⁅(slTwoCartanGenerator ℂ : sl2), slTwoVermaPBWBasis n⁆ =
      (-2 * (n slTwoRootPosIdx : ℂ)) • slTwoVermaPBWBasis n := by
  have hcart := (mem_weightSpace _ _).mp (vermaBasis_mem_weightSpace sl2Base
    (0 : Module.Dual ℂ sl2Cartan) (negativeNilradicalBasis sl2Cartan sl2Base)
    (w := fun i ↦ -(IsKilling.rootSystem sl2Cartan).root i)
    (fun i h ↦ by simpa [neg_smul] using lie_negativeNilradicalBasis _ i h) n)
    (slTwoCartanGenerator ℂ)
  have hroot : (IsKilling.rootSystem sl2Cartan).root slTwoRootPosIdx
      (slTwoCartanGenerator ℂ) = 2 := by
    rw [IsKilling.rootSystem_root_apply,
      show (slTwoRootPosIdx : sl2Cartan.root) = slTwoRootIndex ℂ from rfl,
      coe_slTwoRootIndex, Weight.toLinear_apply, slTwoRoot_slTwoCartanGenerator]
  have hsum : ((0 : Module.Dual ℂ sl2Cartan) + n.sum fun i k ↦
      k • -(IsKilling.rootSystem sl2Cartan).root i) (slTwoCartanGenerator ℂ) =
      -2 * (n slTwoRootPosIdx : ℂ) := by
    rw [LinearMap.add_apply, LinearMap.zero_apply, zero_add, Finsupp.sum, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.neg_apply, nsmul_eq_mul]
    rw [Finset.sum_eq_single slTwoRootPosIdx (fun j _ hj ↦ absurd (slTwoPosRoots_eq_idx j) hj)
      (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h]), hroot]; ring
  rw [LieSubalgebra.coe_bracket_of_module, hsum] at hcart
  exact hcart

private noncomputable def slTwoNegGen : sl2 :=
  (negativeNilradicalBasis sl2Cartan sl2Base slTwoRootPosIdx : sl2)

private lemma slTwoNegGen_ne_zero : slTwoNegGen ≠ 0 := fun h0 ↦
  (negativeNilradicalBasis sl2Cartan sl2Base).ne_zero slTwoRootPosIdx (Subtype.ext h0)

private lemma slTwoNegGen_eq :
    slTwoNegGen = slTwoNegGen.1 1 0 • SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ) := by
  let H : sl2 := SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)
  let F : sl2 := SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ)
  have hlie := lie_negativeNilradicalBasis sl2Base slTwoRootPosIdx (slTwoCartanGenerator ℂ)
  have hroot : (IsKilling.rootSystem sl2Cartan).root slTwoRootPosIdx
      (slTwoCartanGenerator ℂ) = 2 := by
    rw [IsKilling.rootSystem_root_apply,
      show (slTwoRootPosIdx : sl2Cartan.root) = slTwoRootIndex ℂ from rfl,
      coe_slTwoRootIndex, Weight.toLinear_apply, slTwoRoot_slTwoCartanGenerator]
  rw [hroot] at hlie
  have hyb : ⁅H, slTwoNegGen⁆ = (-2 : ℂ) • slTwoNegGen := by
    simpa [H, slTwoNegGen, LieSubalgebra.coe_bracket_of_module, coe_slTwoCartanGenerator,
      neg_smul] using hlie
  have h01 : slTwoNegGen.1 0 1 = 0 := by
    have he := congrArg (fun M : sl2 ↦ M.1 0 1) hyb; rw [SpecialLinear.sl_bracket] at he
    simp only [H, Fin.isValue, SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
      Matrix.mul_apply, one_ne_zero, false_and, not_false_eq_true, Matrix.single_apply_of_ne,
      sub_zero, Fin.sum_univ_two, Matrix.single_apply_same, one_mul, zero_ne_one, and_false,
      val_one_one_eq_neg_val_zero_zero, mul_neg, zero_mul, neg_zero, add_zero, zero_sub,
      Finset.sum_neg_distrib, and_true, mul_zero, mul_one, zero_add, sub_neg_eq_add, neg_smul,
      NegMemClass.coe_neg, SetLike.val_smul, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at he
    exact (mul_eq_zero.mp
      (show (4 : ℂ) * slTwoNegGen.1 0 1 = 0 by linear_combination he)).resolve_left (by norm_num)
  have h00 : slTwoNegGen.1 0 0 = 0 := by
    have he := congrArg (fun M : sl2 ↦ M.1 0 0) hyb; rw [SpecialLinear.sl_bracket] at he
    simp only [H, Fin.isValue, SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, zero_ne_one, one_ne_zero,
      and_false, and_true, ↓reduceIte, sub_zero, one_mul, zero_mul, mul_one, mul_zero,
      add_zero, neg_smul, NegMemClass.coe_neg, SetLike.val_smul, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, sub_self] at he
    exact (mul_eq_zero.mp
      (show (2 : ℂ) * slTwoNegGen.1 0 0 = 0 by linear_combination he)).resolve_left (by norm_num)
  change slTwoNegGen = slTwoNegGen.1 1 0 • F
  rw [eq_smul_single_add_smul_single_add_smul_singleSubSingle slTwoNegGen zero_ne_one]
  simp [F, h00, h01]

private lemma slTwoVerma_single_succ (k : ℕ) :
    ⁅slTwoNegGen, slTwoVermaPBWBasis (Finsupp.single slTwoRootPosIdx k)⁆ =
      slTwoVermaPBWBasis (Finsupp.single slTwoRootPosIdx (k + 1)) := by
  rw [slTwoNegGen, slTwoVermaPBWBasis, vermaBasis_apply, vermaBasis_apply,
    Module.Basis.pbwBasis_single, Module.Basis.pbwBasis_single, pow_succ', map_mul,
    TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl, mul_smul,
    vermaModule_ι_smul]

private lemma slTwoVerma_gk_lin (z : Circle) (Y : sl2) (h : ∀ k : ℕ, slTwoVermaCircleRep z
    ⁅Y, slTwoVermaPBWBasis (Finsupp.single slTwoRootPosIdx k)⁆ =
    ⁅slTwoCircleAd z Y, slTwoVermaCircleRep z
      (slTwoVermaPBWBasis (Finsupp.single slTwoRootPosIdx k))⁆) (v : sl2Verma) :
    slTwoVermaCircleRep z ⁅Y, v⁆ = ⁅slTwoCircleAd z Y, slTwoVermaCircleRep z v⁆ := by
  rw [← slTwoVerma_sum_repr v]; simp only [lie_sum, map_sum, lie_smul, map_smul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn : n = Finsupp.single slTwoRootPosIdx (n slTwoRootPosIdx) := by
    ext i; rw [slTwoPosRoots_eq_idx i]; simp
  conv_lhs => rw [hn]
  conv_rhs => rw [hn]
  rw [h]

private lemma slTwoCircleAd_H (z : Circle) :
    slTwoCircleAd z (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)) =
      SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [slTwoCircleAd_apply, SpecialLinear.val_singleSubSingle, Circle.coe_ne_zero z]

private lemma slTwoCircleAd_E (z : Circle) :
    slTwoCircleAd z (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)) =
      (z : ℂ) ^ (2 : ℤ) • SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ) :=
  Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [slTwoCircleAd_apply, SpecialLinear.val_single]
    field_simp [Circle.coe_ne_zero z]

private lemma slTwoCircleAd_F (z : Circle) :
    slTwoCircleAd z (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ)) =
      (z : ℂ) ^ (-2 : ℤ) • SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ) :=
  Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [slTwoCircleAd_apply, SpecialLinear.val_single, zpow_neg]
    field_simp [Circle.coe_ne_zero z]

private lemma slTwoVerma_gk_H (z : Circle) (v : sl2Verma) :
    slTwoVermaCircleRep z ⁅SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ), v⁆ =
      ⁅slTwoCircleAd z (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)),
        slTwoVermaCircleRep z v⁆ :=
  slTwoVerma_gk_lin z _ (fun k ↦ by
    rw [slTwoCircleAd_H, ← coe_slTwoCartanGenerator, slTwoCartan_lie_pbwBasis, map_smul,
      slTwoVermaCircleRep_basis, lie_smul, slTwoCartan_lie_pbwBasis, smul_comm]) v

private lemma slTwoVerma_gk_y (z : Circle) (v : sl2Verma) :
    slTwoVermaCircleRep z ⁅slTwoNegGen, v⁆ =
      (z : ℂ) ^ (-2 : ℤ) • ⁅slTwoNegGen, slTwoVermaCircleRep z v⁆ := by
  have hAdY : slTwoCircleAd z slTwoNegGen = (z : ℂ) ^ (-2 : ℤ) • slTwoNegGen := by
    conv_lhs => rw [slTwoNegGen_eq]
    rw [map_smul, slTwoCircleAd_F, smul_comm, ← slTwoNegGen_eq]
  rw [← smul_lie, ← hAdY]
  exact slTwoVerma_gk_lin z slTwoNegGen (fun k ↦ by
    rw [slTwoVerma_single_succ, slTwoVermaCircleRep_basis, slTwoVermaCircleRep_basis, hAdY,
      smul_lie, lie_smul, slTwoVerma_single_succ, smul_smul,
      Finsupp.single_eq_same, Finsupp.single_eq_same, ← zpow_add₀ (Circle.coe_ne_zero z)]
    congr 2; push_cast; ring) v

private noncomputable def slTwoVermaVec (k : ℕ) :
    VermaModule (slTwoPositiveBase ℂ) (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ)) :=
  slTwoVermaPBWBasis (Finsupp.single slTwoRootPosIdx k)

private lemma slTwoVermaVec_eq (k : ℕ) :
    slTwoVermaVec k = slTwoVermaPBWBasis (Finsupp.single slTwoRootPosIdx k) := rfl

private lemma slTwoVermaVec_zero_lie_E :
    ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoVermaVec 0⁆ = 0 := by
  obtain ⟨_, hi, hmem⟩ := slTwoPositiveBase_positive_generator (K := ℂ)
  rw [slTwoVermaVec_eq, Finsupp.single_zero, slTwoVermaPBWBasis, vermaBasis_apply,
    Module.Basis.pbwBasis_zero,
    map_one (UniversalEnvelopingAlgebra.map ℂ (negativeNilradical sl2Cartan sl2Base).incl),
    one_smul]
  exact lie_vermaGenerator_eq_zero_of_mem_positiveNilradical sl2Base 0
    (mem_positiveNilradical_of_mem_rootSpace _ _ (support_subset_posRoots _ _ hi) hmem)

private lemma slTwoNegGen_lie_slTwoVermaVec (k : ℕ) :
    ⁅slTwoNegGen, slTwoVermaVec k⁆ = slTwoVermaVec (k + 1) :=
  slTwoVerma_single_succ k

private lemma slTwoCartan_lie_slTwoVermaVec (k : ℕ) :
    ⁅SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ), slTwoVermaVec k⁆ =
      (-2 * (k : ℂ)) • slTwoVermaVec k := by
  rw [slTwoVermaVec_eq, ← coe_slTwoCartanGenerator, slTwoCartan_lie_pbwBasis,
    Finsupp.single_eq_same]

private lemma slTwoVermaCircleRep_slTwoVermaVec (z : Circle) (k : ℕ) :
    slTwoVermaCircleRep z (slTwoVermaVec k) =
      (z : ℂ) ^ (-2 * (k : ℤ)) • slTwoVermaVec k := by
  rw [slTwoVermaVec_eq, slTwoVermaCircleRep_basis, Finsupp.single_eq_same]

private lemma slTwoVermaCircleRep_lie_E_vec_left (z : Circle) (k : ℕ) :
    slTwoVermaCircleRep z
      ⁅⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoNegGen⁆,
        slTwoVermaVec k⁆ =
      (z : ℂ) ^ (2 - 2 * ((k + 1 : ℕ) : ℤ)) •
        ⁅⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoNegGen⁆,
          slTwoVermaVec k⁆ := by
  have hEy : ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoNegGen⁆ =
      slTwoNegGen.1 1 0 • SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) := by
    conv_lhs => rw [slTwoNegGen_eq]
    rw [lie_smul, lie_single_single_eq_singleSubSingle]
  rw [hEy, smul_lie, slTwoCartan_lie_slTwoVermaVec, map_smul, map_smul,
    slTwoVermaCircleRep_slTwoVermaVec]
  simp only [smul_smul]
  rw [show (2 - 2 * ((k + 1 : ℕ) : ℤ)) = -2 * (k : ℤ) by push_cast; ring]
  congr 1; ring

private lemma slTwoVermaCircleRep_lie_E_vec_right (z : Circle) (k : ℕ)
    (ih : slTwoVermaCircleRep z
      ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoVermaVec k⁆ =
      (z : ℂ) ^ (2 - 2 * (k : ℤ)) •
        ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoVermaVec k⁆) :
    slTwoVermaCircleRep z
      ⁅slTwoNegGen,
        ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoVermaVec k⁆⁆ =
      (z : ℂ) ^ (2 - 2 * ((k + 1 : ℕ) : ℤ)) •
        ⁅slTwoNegGen,
          ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoVermaVec k⁆⁆ := by
  rw [slTwoVerma_gk_y, ih, lie_smul]
  simp only [smul_smul, ← zpow_add₀ (Circle.coe_ne_zero z)]
  congr 2; push_cast; ring

private lemma slTwoVermaCircleRep_lie_E_vec (z : Circle) (k : ℕ) :
    slTwoVermaCircleRep z
      ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoVermaVec k⁆ =
      (z : ℂ) ^ (2 - 2 * (k : ℤ)) •
        ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoVermaVec k⁆ := by
  induction k with
  | zero => rw [slTwoVermaVec_zero_lie_E, map_zero, smul_zero]
  | succ k ih =>
    have hjac :
        ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ),
          ⁅slTwoNegGen, slTwoVermaVec k⁆⁆ =
        ⁅⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoNegGen⁆,
          slTwoVermaVec k⁆ +
        ⁅slTwoNegGen,
          ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ), slTwoVermaVec k⁆⁆ := by
      rw [lie_lie]; abel
    rw [← slTwoNegGen_lie_slTwoVermaVec k, hjac, map_add,
      slTwoVermaCircleRep_lie_E_vec_left z k, slTwoVermaCircleRep_lie_E_vec_right z k ih,
      ← smul_add]

private lemma slTwoVerma_gk_E_basis (z : Circle) (k : ℕ) :
    slTwoVermaCircleRep z
      ⁅SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ),
        slTwoVermaPBWBasis (Finsupp.single slTwoRootPosIdx k)⁆ =
      ⁅slTwoCircleAd z (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)),
        slTwoVermaCircleRep z
          (slTwoVermaPBWBasis (Finsupp.single slTwoRootPosIdx k))⁆ := by
  rw [← slTwoVermaVec_eq k, slTwoVermaCircleRep_lie_E_vec, slTwoCircleAd_E,
    slTwoVermaCircleRep_slTwoVermaVec, smul_lie, lie_smul, smul_smul,
    ← zpow_add₀ (Circle.coe_ne_zero z)]
  congr 2

private lemma slTwoVerma_gk_F (z : Circle) (v : sl2Verma) :
    slTwoVermaCircleRep z ⁅SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ), v⁆ =
      ⁅slTwoCircleAd z (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ)),
        slTwoVermaCircleRep z v⁆ := by
  let c := slTwoNegGen.1 1 0
  have hc_eq : slTwoNegGen =
      c • SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ) := slTwoNegGen_eq
  have hy_ne : c ≠ 0 := fun h0 ↦ slTwoNegGen_ne_zero (by simpa [h0] using hc_eq)
  have hF_eq : SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ) = c⁻¹ • slTwoNegGen := by
    conv_rhs => rw [hc_eq]; rw [inv_smul_smul₀ hy_ne]
  rw [slTwoCircleAd_F, hF_eq]
  simp only [smul_lie, map_smul, slTwoVerma_gk_y, smul_smul]
  congr 1; ring

/-- Action of `slTwoVermaCircleRep` on `F ^ k • v₀` in the `sl₂(ℂ)` Verma module `M(0)`. -/
@[simp] theorem slTwoVermaCircleRep_apply_pow_negative (z : Circle) (k : ℕ) :
    slTwoVermaCircleRep z
        (((toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ)
            (VermaModule (slTwoPositiveBase ℂ)
              (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ))))
          (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ)) ^ k)
          (vermaGenerator (slTwoPositiveBase ℂ) (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ)))) =
      (z : ℂ) ^ (-2 * (k : ℤ)) •
        (((toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ)
            (VermaModule (slTwoPositiveBase ℂ)
              (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ))))
          (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ)) ^ k)
          (vermaGenerator (slTwoPositiveBase ℂ)
            (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ)))) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, mul_zero, zpow_zero, one_smul,
      slTwoVermaCircleRep_vermaGenerator]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
    set v : sl2Verma :=
      ((toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ)
          (VermaModule (slTwoPositiveBase ℂ)
            (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ))))
        (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ)) ^ k)
        (vermaGenerator (slTwoPositiveBase ℂ) (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ)))
    have ih' : slTwoVermaCircleRep z v = (z : ℂ) ^ (-2 * (k : ℤ)) • v := ih
    rw [slTwoVerma_gk_F, slTwoCircleAd_F, smul_lie, ih', lie_smul, smul_smul]
    congr 1
    rw [← zpow_add₀ (Circle.coe_ne_zero z)]
    congr 1; push_cast; ring

/-- The `(sl₂(ℂ), SO(2))` Verma module satisfies `(𝔤, K)`-compatibility. -/
theorem slTwoVerma_isGKCompatible : IsGKCompatible slTwoCircleAd slTwoVermaCircleRep :=
  (isGKCompatible_iff slTwoCircleAd slTwoVermaCircleRep).mpr fun z X m ↦ by
    conv_lhs => rw [eq_smul_single_add_smul_single_add_smul_singleSubSingle X zero_ne_one]
    conv_rhs => rw [eq_smul_single_add_smul_single_add_smul_singleSubSingle X zero_ne_one]
    simp only [add_lie, smul_lie, map_add, map_smul]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg (X.1 0 1 • ·) (slTwoVerma_gk_lin z _ (slTwoVerma_gk_E_basis z) m))
        (congrArg (X.1 1 0 • ·) (slTwoVerma_gk_F z m)))
      (congrArg (X.1 0 0 • ·) (slTwoVerma_gk_H z m))

private lemma slTwoVermaCircle_exp_mul_hasDerivAt (k : ℤ) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Circle.exp (t * a) : ℂ) ^ (-2 * k))
      (-2 * (k : ℂ) * Complex.I * (a : ℂ)) 0 := by
  have heq : (fun t : ℝ ↦ (Circle.exp (t * a) : ℂ) ^ (-2 * k)) =
      Complex.exp ∘ fun t : ℝ ↦ (-2 * (k : ℂ) * Complex.I * (a : ℂ)) * (t : ℂ) := by
    ext t; dsimp; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  rw [heq]; simpa using (Complex.hasDerivAt_exp _).scomp (0 : ℝ)
    ((Complex.ofRealCLM.hasDerivAt).const_mul (-2 * (k : ℂ) * Complex.I * (a : ℂ)))

/-- The `(sl₂(ℂ), SO(2))` Verma module is `Circle`-finite. -/
theorem slTwoVerma_isKFinite : IsKFinite slTwoVermaCircleRep := by
  rw [isKFinite_iff_kFiniteSubmodule_eq_top, eq_top_iff, ← slTwoVermaPBWBasis.span_eq,
    Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, Representation.mem_kFiniteSubmodule]
  exact finite_of_le_finite (Submodule.span_le.mpr <| by
    rintro _ ⟨z, rfl⟩; dsimp only; rw [slTwoVermaCircleRep_basis z n]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (Module.Finite.span_of_finite _ (Set.finite_singleton _))

private lemma slTwoVerma_circleCharEigenspace_finite_and_finrank_le_one (χ : Circle → ℂ) :
    FiniteDimensional ℂ
        ↥(⨅ z : Circle, LinearMap.ker (slTwoVermaCircleRep z - χ z • LinearMap.id) :
          Submodule ℂ sl2Verma) ∧
      Module.finrank ℂ
        ↥(⨅ z : Circle, LinearMap.ker (slTwoVermaCircleRep z - χ z • LinearMap.id) :
          Submodule ℂ sl2Verma) ≤ 1 := by
  let E : Submodule ℂ sl2Verma :=
    ⨅ z : Circle, LinearMap.ker (slTwoVermaCircleRep z - χ z • LinearMap.id)
  have hv_iff (v : sl2Verma) : v ∈ E ↔ ∀ z : Circle, slTwoVermaCircleRep z v = χ z • v := by
    simp only [E, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  by_cases hbot : E = ⊥
  · change FiniteDimensional ℂ ↥E ∧ Module.finrank ℂ ↥E ≤ 1
    rw [hbot]
    exact ⟨inferInstance, by simp⟩
  · obtain ⟨v₀, hv₀E, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv₀' := (hv_iff v₀).mp hv₀E
    have hne_supp : (slTwoVermaPBWBasis.repr v₀).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
      intro he
      exact hv₀ne (slTwoVermaPBWBasis.repr.injective (he.trans (map_zero _).symm))
    obtain ⟨n₀, hn₀⟩ := hne_supp
    have hχ_eq : ∀ z : Circle, χ z = (z : ℂ) ^ (-2 * (n₀ slTwoRootPosIdx : ℤ)) := fun z ↦
      (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hn₀)
        ((slTwoVermaPBWBasis_repr_circleRep z v₀ n₀).symm.trans
          ((DFunLike.congr_fun (congrArg slTwoVermaPBWBasis.repr (hv₀' z)) n₀).trans
            ((DFunLike.congr_fun (slTwoVermaPBWBasis.repr.map_smul (χ z) v₀) n₀).trans
              (Finsupp.smul_apply (χ z) (slTwoVermaPBWBasis.repr v₀) n₀))))).symm
    have hle : E ≤ Submodule.span ℂ {slTwoVermaPBWBasis n₀} := fun v hv ↦ by
      have hv' := (hv_iff v).mp hv
      rw [← slTwoVerma_sum_repr v]
      refine Submodule.sum_mem _ fun n hn ↦ ?_
      have hz_eq : ∀ z : Circle, (z : ℂ) ^ (-2 * (n slTwoRootPosIdx : ℤ)) =
          (z : ℂ) ^ (-2 * (n₀ slTwoRootPosIdx : ℤ)) := fun z ↦
        mul_right_cancel₀ (Finsupp.mem_support_iff.mp hn)
          ((slTwoVermaPBWBasis_repr_circleRep z v n).symm.trans
            ((DFunLike.congr_fun (congrArg slTwoVermaPBWBasis.repr (hv' z)) n).trans
              ((DFunLike.congr_fun (slTwoVermaPBWBasis.repr.map_smul (χ z) v) n).trans
                ((Finsupp.smul_apply (χ z) (slTwoVermaPBWBasis.repr v) n).trans
                  (congrArg (· * slTwoVermaPBWBasis.repr v n) (hχ_eq z))))))
      have hd := (slTwoVermaCircle_exp_mul_hasDerivAt (n slTwoRootPosIdx : ℤ) 1).unique <| by
        rw [show (fun t : ℝ ↦ (Circle.exp (t * 1) : ℂ) ^ (-2 * (n slTwoRootPosIdx : ℤ))) =
            fun t : ℝ ↦ (Circle.exp (t * 1) : ℂ) ^ (-2 * (n₀ slTwoRootPosIdx : ℤ)) from
          funext fun t ↦ hz_eq (Circle.exp (t * 1))]
        exact slTwoVermaCircle_exp_mul_hasDerivAt (n₀ slTwoRootPosIdx : ℤ) 1
      have hn_eq : n = n₀ := by
        ext i; rw [slTwoPosRoots_eq_idx i]; simpa [Complex.I_ne_zero] using hd
      rw [hn_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hfin : FiniteDimensional ℂ E :=
      finite_of_le_finite hle (Module.Finite.span_of_finite _ (Set.finite_singleton _))
    have hmono := Submodule.finrank_mono hle
    rw [finrank_span_singleton (slTwoVermaPBWBasis.ne_zero n₀)] at hmono
    exact ⟨hfin, hmono⟩

/-- Every circle character eigenspace on the `sl₂(ℂ)` Verma module `M(0)` has dimension at
most `1`. -/
theorem slTwoVerma_finrank_circleCharEigenspace_le_one (χ : Circle → ℂ) :
    Module.finrank ℂ
      ↥(⨅ z : Circle, LinearMap.ker (slTwoVermaCircleRep z - χ z • LinearMap.id) :
        Submodule ℂ (VermaModule (slTwoPositiveBase ℂ)
          (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ)))) ≤ 1 :=
  (slTwoVerma_circleCharEigenspace_finite_and_finrank_le_one χ).2

private lemma slTwoVerma_intertwiningMap_finite_and_finrank_le_one {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ Circle W) [hσ : σ.IsIrreducible] :
    FiniteDimensional ℂ (Representation.IntertwiningMap σ slTwoVermaCircleRep) ∧
      Module.finrank ℂ (Representation.IntertwiningMap σ slTwoVermaCircleRep) ≤ 1 := by
  choose χ hχ using fun z : Circle ↦ hσ.exists_forall_apply_eq_smul (σ z) fun g w ↦ by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm z g]
  have _ := hσ.nontrivial
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let E : Submodule ℂ sl2Verma :=
    ⨅ z : Circle, LinearMap.ker (slTwoVermaCircleRep z - χ z • LinearMap.id)
  have hE := slTwoVerma_circleCharEigenspace_finite_and_finrank_le_one χ
  have _ : FiniteDimensional ℂ E := hE.1
  have hv_iff (v : sl2Verma) : v ∈ E ↔ ∀ z : Circle, slTwoVermaCircleRep z v = χ z • v := by
    simp only [E, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  let Φ : Representation.IntertwiningMap σ slTwoVermaCircleRep →ₗ[ℂ] E :=
    { toFun := fun φ ↦ ⟨φ w₀, (hv_iff _).mpr fun z ↦ by
        rw [← φ.isIntertwining _ _ z w₀, hχ z w₀, map_smul]⟩,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hΦ_inj : Function.Injective Φ := fun φ₁ φ₂ hφ ↦ sub_eq_zero.mp <| by
    by_contra hne
    have hker : (φ₁ - φ₂).ker ≠ ⊥ := fun hbot ↦ hw₀ <| by
      have hm : w₀ ∈ (φ₁ - φ₂).ker :=
        (Representation.IntertwiningMap.mem_ker _ _ (φ₁ - φ₂) w₀).mpr
          (sub_eq_zero.mpr (congrArg (fun x : E ↦ (x : sl2Verma)) hφ))
      rwa [← Subrepresentation.mem_toSubmodule, hbot, Subrepresentation.toSubmodule_bot,
        Submodule.mem_bot] at hm
    exact hne (Representation.IntertwiningMap.ext <| LinearMap.ext fun w ↦
      (Representation.IntertwiningMap.mem_ker _ _ (φ₁ - φ₂) w).mp <| by
        rw [(eq_bot_or_eq_top (φ₁ - φ₂).ker).resolve_left hker]; trivial)
  exact ⟨Module.Finite.of_injective Φ hΦ_inj,
    (LinearMap.finrank_le_finrank_of_injective hΦ_inj).trans hE.2⟩

/-- Every finite-dimensional irreducible `Circle` representation (in particular every circle
character `z ↦ z ^ (-2 * k)`) occurs in `slTwoVermaCircleRep` with multiplicity at most `1`. -/
theorem slTwoVerma_finrank_intertwiningMap_le_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ Circle W) [σ.IsIrreducible] :
    Module.finrank ℂ (Representation.IntertwiningMap σ slTwoVermaCircleRep) ≤ 1 :=
  (slTwoVerma_intertwiningMap_finite_and_finrank_le_one σ).2

/-- The `(sl₂(ℂ), SO(2))` Verma module is `Circle`-admissible (multiplicities `≤ 1`). -/
theorem slTwoVerma_isKAdmissible : IsKAdmissible slTwoVermaCircleRep :=
  (isKAdmissible_iff _).mpr
    ⟨(isKFinite_iff _).mp slTwoVerma_isKFinite, fun _ _ _ _ σ _ ↦
      (slTwoVerma_intertwiningMap_finite_and_finrank_le_one σ).1⟩

private noncomputable def slTwoCircleLieEquiv : GroupLieAlgebra (𝓡 1) Circle ≃ₗ[ℝ] ℝ :=
  (leftInvariantDerivationEquivGroupLieAlgebra
    (I := 𝓡 1) (G := Circle) BoundarylessManifold.isInteriorPoint).symm.trans
      circleLieAlgebraEquiv

/-- The Lie algebra homomorphism `Lie(Circle) →ₗ⁅ℝ⁆ sl₂(ℂ)` sending the generator to
`i (E₀₀ - E₁₁)`. -/
noncomputable def slTwoCircleLieHom :
    GroupLieAlgebra (𝓡 1) Circle →ₗ⁅ℝ⁆ SpecialLinear.sl (Fin 2) ℂ where
  toLinearMap :=
    { toFun := fun X ↦ (slTwoCircleLieEquiv X • Complex.I) • (slTwoCartanGenerator ℂ : sl2),
      map_add' := fun _ _ ↦ by simp only [map_add, add_smul],
      map_smul' := fun r X ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [← smul_assoc]; congr 1; simp [Complex.real_smul]; ring }
  map_lie' {X Y} := by
    let e₁ := leftInvariantDerivationEquivGroupLieAlgebra
      (I := 𝓡 1) (G := Circle) BoundarylessManifold.isInteriorPoint
    have hXY : ∀ v : GroupLieAlgebra (𝓡 1) Circle, v = slTwoCircleLieEquiv v •
        e₁ circleExpGenerator := fun v ↦ slTwoCircleLieEquiv.injective <| by
      dsimp only [slTwoCircleLieEquiv, e₁]
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, map_smul,
        show (leftInvariantDerivationEquivGroupLieAlgebra _).symm
            (leftInvariantDerivationEquivGroupLieAlgebra
              BoundarylessManifold.isInteriorPoint circleExpGenerator) = circleExpGenerator from
          LinearEquiv.symm_apply_apply _ _, map_smul, circleLieAlgebraEquiv_apply_generator,
        smul_eq_mul, mul_one]
    have h0 : ⁅X, Y⁆ = 0 := by
      rw [hXY X, hXY Y, lie_smul, smul_lie, lie_self, smul_zero, smul_zero]
    rw [h0]; simp [map_zero, smul_lie, lie_smul, lie_self]

/-- Evaluation formula for `slTwoCircleLieHom`. -/
theorem slTwoCircleLieHom_apply (X : GroupLieAlgebra (𝓡 1) Circle) :
    slTwoCircleLieHom X =
      (circleLieAlgebraEquiv ((leftInvariantDerivationEquivGroupLieAlgebra
        (I := 𝓡 1) (G := Circle) BoundarylessManifold.isInteriorPoint).symm X) • Complex.I) •
        (slTwoCartanGenerator ℂ : SpecialLinear.sl (Fin 2) ℂ) := by
  rfl

/-- `slTwoCircleLieHom` sends the standard generator of `Lie(Circle)` to `i (E₀₀ - E₁₁)`. -/
theorem slTwoCircleLieHom_apply_generator :
    slTwoCircleLieHom (leftInvariantDerivationEquivGroupLieAlgebra
      (I := 𝓡 1) (G := Circle) BoundarylessManifold.isInteriorPoint circleExpGenerator) =
      Complex.I • (slTwoCartanGenerator ℂ : SpecialLinear.sl (Fin 2) ℂ) := by
  rw [slTwoCircleLieHom_apply, LinearEquiv.symm_apply_apply,
    circleLieAlgebraEquiv_apply_generator, one_smul]

/-- Exponential formula relating `mulInvariantExp (t • X)` on `Circle` to `Circle.exp`. -/
theorem slTwoCircleLieHom_exp (X : GroupLieAlgebra (𝓡 1) Circle) (t : ℝ) :
    mulInvariantExp (t • X) =
      Circle.exp (t * circleLieAlgebraEquiv ((leftInvariantDerivationEquivGroupLieAlgebra
        (I := 𝓡 1) (G := Circle) BoundarylessManifold.isInteriorPoint).symm X)) := by
  let e₁ := leftInvariantDerivationEquivGroupLieAlgebra
    (I := 𝓡 1) (G := Circle) BoundarylessManifold.isInteriorPoint
  have hX : X = e₁ (slTwoCircleLieEquiv X • circleExpGenerator) := e₁.symm_apply_eq.mp <|
    circleLieAlgebraEquiv.injective <| by
      dsimp only [slTwoCircleLieEquiv, e₁]
      rw [LinearEquiv.trans_apply, map_smul, circleLieAlgebraEquiv_apply_generator,
        smul_eq_mul, mul_one]
  conv_lhs =>
    rw [hX, ← map_smul, ← lieExp_eq_mulInvariantExp, smul_smul, lieExp_circleExpGenerator]
  rfl

/-- The `(sl₂(ℂ), SO(2))` Verma module is infinitesimally `(𝔤, K)`-compatible. -/
theorem slTwoVerma_isInfinitesimalGKCompatible :
    IsInfinitesimalGKCompatible slTwoCircleLieHom slTwoVermaCircleRep :=
  (isInfinitesimalGKCompatible_iff slTwoCircleLieHom slTwoVermaCircleRep).mpr fun X v φ ↦ by
    have hbn : ∀ n, HasDerivAt
        (fun t : ℝ ↦ φ (slTwoVermaCircleRep (mulInvariantExp (t • X)) (slTwoVermaPBWBasis n)))
        (φ ⁅slTwoCircleLieHom X, slTwoVermaPBWBasis n⁆) 0 := fun n ↦ by
      have hlie : ⁅slTwoCircleLieHom X, slTwoVermaPBWBasis n⁆ =
          (-2 * (n slTwoRootPosIdx : ℂ) * Complex.I * (slTwoCircleLieEquiv X : ℂ)) •
            slTwoVermaPBWBasis n := by
        change ⁅((slTwoCircleLieEquiv X : ℂ) * Complex.I) • (slTwoCartanGenerator ℂ : sl2), _⁆ = _
        rw [smul_lie, slTwoCartan_lie_pbwBasis, smul_smul]; congr 1; ring
      have hf : (fun t : ℝ ↦ φ (slTwoVermaCircleRep (mulInvariantExp (t • X))
          (slTwoVermaPBWBasis n))) = fun t : ℝ ↦
          ((Circle.exp (t * slTwoCircleLieEquiv X) : ℂ) ^ (-2 * (n slTwoRootPosIdx : ℤ))) *
            φ (slTwoVermaPBWBasis n) := funext fun t ↦ by
        rw [slTwoCircleLieHom_exp, slTwoVermaCircleRep_basis, map_smul, smul_eq_mul]; rfl
      rw [hf, hlie, map_smul, smul_eq_mul]
      convert (slTwoVermaCircle_exp_mul_hasDerivAt (n slTwoRootPosIdx : ℤ)
        (slTwoCircleLieEquiv X)).mul_const (φ (slTwoVermaPBWBasis n)) using 1
    rw [show (fun t : ℝ ↦ φ (slTwoVermaCircleRep (mulInvariantExp (t • X)) v)) = fun t : ℝ ↦
        ∑ n ∈ (slTwoVermaPBWBasis.repr v).support, (slTwoVermaPBWBasis.repr v n) *
          φ (slTwoVermaCircleRep (mulInvariantExp (t • X)) (slTwoVermaPBWBasis n)) from
        funext fun t ↦ by conv_lhs => rw [← slTwoVerma_sum_repr v]
                          simp [map_sum, map_smul, smul_eq_mul],
      show φ ⁅slTwoCircleLieHom X, v⁆ = ∑ n ∈ (slTwoVermaPBWBasis.repr v).support,
        (slTwoVermaPBWBasis.repr v n) * φ ⁅slTwoCircleLieHom X, slTwoVermaPBWBasis n⁆ from by
        conv_lhs => rw [← slTwoVerma_sum_repr v]
        simp [lie_sum, map_sum, lie_smul, map_smul, smul_eq_mul]]
    exact HasDerivAt.fun_sum fun n _ ↦ (hbn n).const_mul _

/-- The `(sl₂(ℂ), SO(2))` Verma module is center-finite (with a single central character). -/
theorem slTwoVerma_isCenterFinite :
    IsCenterFinite ℂ (SpecialLinear.sl (Fin 2) ℂ)
      (VermaModule (slTwoPositiveBase ℂ) (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ))) :=
  isCenterFinite_of_centralCharacter fun z ↦
    ⟨vermaCentralCharacter (slTwoPositiveBase ℂ) 0 z, fun m ↦
      IsHighestWeightVector.representation_eq_vermaCentralCharacter_smul_of_lieSpan_eq_top
        (isHighestWeightVector_vermaGenerator _ _) (lieSpan_vermaGenerator_eq_top _ _) z m⟩

/-- The `(sl₂(ℂ), SO(2))` Verma module `M(0)` is a Harish-Chandra `(sl₂(ℂ), SO(2))`-module. -/
theorem slTwoVerma_isHarishChandraModule :
    IsHarishChandraModule slTwoCircleAd slTwoVermaCircleRep :=
  (isHarishChandraModule_iff slTwoCircleAd slTwoVermaCircleRep).mpr
    ⟨slTwoVerma_isGKCompatible, slTwoVerma_isKAdmissible, slTwoVerma_isCenterFinite⟩

/-- The `(sl₂(ℂ), SO(2))` Verma module `M(0)` is an infinitesimal Harish-Chandra module. -/
theorem slTwoVerma_isInfinitesimalHarishChandraModule :
    IsInfinitesimalHarishChandraModule slTwoCircleAd slTwoCircleLieHom slTwoVermaCircleRep :=
  (isInfinitesimalHarishChandraModule_iff slTwoCircleAd slTwoCircleLieHom
    slTwoVermaCircleRep).mpr
    ⟨slTwoVerma_isHarishChandraModule, slTwoVerma_isInfinitesimalGKCompatible⟩

/-- The `(sl₂(ℂ), SO(2))` Verma module `M(0)` is genuinely infinite-dimensional over `ℂ`. -/
theorem slTwoVerma_not_finiteDimensional :
    ¬ FiniteDimensional ℂ
      (VermaModule (slTwoPositiveBase ℂ) (0 : Module.Dual ℂ (slTwoDiagonalCartan ℂ))) := by
  intro _; have _ : Finite (sl2PosRoots →₀ ℕ) := slTwoVermaPBWBasis.linearIndependent.finite
  have _ : Finite ℕ := Finite.of_injective _ (Finsupp.single_injective slTwoRootPosIdx)
  exact not_finite ℕ

end Sl2VermaWitness

end LieModule
