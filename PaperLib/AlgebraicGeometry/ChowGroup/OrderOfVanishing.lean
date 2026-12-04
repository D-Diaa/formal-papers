module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FinitePushforward

import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Curves.Cohomology
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.RingTheory.Intersection
import TauCeti.RingTheory.KrullDimension.LocalRing
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.RingTheory.UniversallyJapanese

/-!
# Herbrand Quotients, Two-Dimensional Order Symmetry, and Principal Cycles

Local commutative-algebraic length formulas and scheme-theoretic principal-cycle theorems for Chow
theory: (1) Herbrand quotient `e_R(a, M) = length_R(M / aM) - length_R(M[a])`, six-term snake
additivity, and the prime-filtration length formula on one-dimensional Noetherian local rings;
(2) Fulton Lemma A.2.6 / Stacks 02R9 two-dimensional local domain intersection symmetry without
regularity; (3) `div(r) ∈ Z_d(W)` and unconditional degree vanishing of principal zero-cycles on
arbitrary proper integral curves via finite regular normalization; (4) concrete witnesses on
`k⟦X⟧` and `ℙ¹_k`.

## Main declarations

* `Module.herbrandQuotient`, `Module.herbrandQuotient_def`,
  `Module.herbrandQuotient_of_subsingleton`, `Module.herbrandQuotient_congr`,
  `Module.herbrandQuotient_of_isFiniteLength`, `Module.isFiniteLength_ker_lsmul_of_exact`,
  `Module.isFiniteLength_quotient_lsmul_of_exact`, `Module.herbrandQuotient_eq_add_of_exact`,
  `Module.kerLsmulQuotientSpanEquiv`, `Module.kerLsmulQuotientSpanEquiv_apply`
* `IsLocalRing.herbrandQuotient_eq_finsum_minimalPrimes`,
  `IsLocalRing.length_quotient_span_singleton_eq_sum_minimalPrimes`,
  `IsLocalRing.herbrandQuotient_quotient_span_singleton_comm`,
  `IsLocalRing.herbrandQuotient_quotient_span_singleton_eq_finsum`,
  `IsLocalRing.sum_ord_mul_ord_quotient_comm`, `IsLocalRing.herbrandQuotient_powerSeries_X`
* `AlgebraicGeometry.Chow.div_mem_cyclesOfDimension`, `AlgebraicGeometry.Chow.principalCycle`,
  `AlgebraicGeometry.Chow.coe_principalCycle`, `AlgebraicGeometry.Chow.principalCycle_apply`,
  `AlgebraicGeometry.Chow.principalCycle_mul`, `AlgebraicGeometry.Chow.principalCycle_inv`,
  `AlgebraicGeometry.Chow.principalCycle_one`, `AlgebraicGeometry.Chow.principalCycle_mem_ratEquiv`,
  `AlgebraicGeometry.Chow.principalCycleHom`, `AlgebraicGeometry.Chow.principalCycleHom_apply`,
  `AlgebraicGeometry.Chow.genericPoint_mem_pointsOfDimension_one_of_isCurveOver`,
  `AlgebraicGeometry.Chow.cyclesDegree_div_eq_zero_of_isCurveOver`,
  `AlgebraicGeometry.Chow.cyclesDegree_principalCycle_projectiveLine_witness`
-/

public section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

/-! ### 1. Herbrand Quotient and Six-Term Snake Additivity -/

namespace Module

section HerbrandBasic

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- The Herbrand quotient `e_R(a, M) = length_R(M / aM) - length_R(M[a])`. -/
@[expose] noncomputable def herbrandQuotient (a : R) : ℤ :=
  (Module.length R (M ⧸ LinearMap.range (LinearMap.lsmul R M a))).toNat -
    (Module.length R (LinearMap.ker (LinearMap.lsmul R M a))).toNat

/-- Definitional unfolding of `Module.herbrandQuotient`. -/
theorem herbrandQuotient_def (a : R) :
    herbrandQuotient R M a =
      (Module.length R (M ⧸ LinearMap.range (LinearMap.lsmul R M a))).toNat -
        (Module.length R (LinearMap.ker (LinearMap.lsmul R M a))).toNat := rfl

/-- The Herbrand quotient vanishes on any subsingleton module. -/
@[simp]
theorem herbrandQuotient_of_subsingleton [Subsingleton M] (a : R) :
    herbrandQuotient R M a = 0 := by
  rw [herbrandQuotient_def, Module.length_eq_zero_iff.mpr inferInstance,
    Module.length_eq_zero_iff.mpr inferInstance]; simp

variable {R M} {N : Type*} [AddCommGroup N] [Module R N]

private def kerLsmulMap (f : M →ₗ[R] N) (a : R) :
    LinearMap.ker (LinearMap.lsmul R M a) →ₗ[R] LinearMap.ker (LinearMap.lsmul R N a) where
  toFun x := ⟨f x.1, by change a • f x.1 = 0; rw [← map_smul, show a • x.1 = 0 from x.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def kerLsmulEquiv (e : M ≃ₗ[R] N) (a : R) :
    LinearMap.ker (LinearMap.lsmul R M a) ≃ₗ[R] LinearMap.ker (LinearMap.lsmul R N a) :=
  LinearEquiv.ofLinearMap (kerLsmulMap e.toLinearMap a) (kerLsmulMap e.symm.toLinearMap a)
    (LinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply y.1))
    (LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x.1))

private def quotLsmulMap (f : M →ₗ[R] N) (a : R) :
    (M ⧸ LinearMap.range (LinearMap.lsmul R M a)) →ₗ[R]
      (N ⧸ LinearMap.range (LinearMap.lsmul R N a)) :=
  Submodule.mapQ _ _ f fun _ ⟨x, hx⟩ ↦ ⟨f x, by
    simp only [LinearMap.lsmul_apply] at hx ⊢; rw [← map_smul, hx]⟩

private lemma length_ker_add_range (u : M →ₗ[R] N) :
    Module.length R M = Module.length R (LinearMap.ker u) + Module.length R (LinearMap.range u) :=
  Module.length_eq_add_of_exact (LinearMap.ker u).subtype u.rangeRestrict
    (Submodule.subtype_injective _) u.surjective_rangeRestrict
    (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])

variable (R M) in
/-- The Herbrand quotient is invariant under `R`-linear equivalences. -/
theorem herbrandQuotient_congr (e : M ≃ₗ[R] N) (a : R) :
    herbrandQuotient R M a = herbrandQuotient R N a := by
  rw [herbrandQuotient_def, herbrandQuotient_def,
    TauCeti.length_quotient_lsmul_congr e a, (kerLsmulEquiv e a).length_eq]

variable (R M) in
omit [AddCommGroup N] [Module R N] in
/-- The Herbrand quotient of a finite-length module vanishes for every ring element `a`. -/
theorem herbrandQuotient_of_isFiniteLength (hM : IsFiniteLength R M) (a : R) :
    herbrandQuotient R M a = 0 := by
  set φ := LinearMap.lsmul R M a
  have h1 := length_ker_add_range φ
  have h2 := Module.length_eq_add_of_exact (LinearMap.range φ).subtype (LinearMap.range φ).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have hne : Module.length R (LinearMap.range φ) ≠ ⊤ := fun htop ↦
    Module.length_ne_top_iff.mpr hM (by rw [h2, htop, top_add])
  rw [herbrandQuotient_def,
    WithTop.add_left_cancel hne (h2.symm.trans (h1.trans (add_comm _ _))), sub_self]

end HerbrandBasic

section Snake

variable {R N₁ N₂ N₃ : Type*} [CommRing R]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]

private lemma exact_kerLsmulMap (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (a : R) :
    Function.Exact (kerLsmulMap f a) (kerLsmulMap g a) := fun ⟨y, hy⟩ ↦
  ⟨fun hgy ↦ by
    obtain ⟨x, rfl⟩ := (hfg y).mp (congrArg Subtype.val hgy)
    exact ⟨⟨x, hf (by change f (a • x) = f 0; rw [map_smul, show a • f x = 0 from hy, map_zero])⟩,
      Subtype.ext rfl⟩,
  fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    change g y = 0; rw [show y = f x.1 from (congrArg Subtype.val hx).symm]
    exact hfg.apply_apply_eq_zero x.1⟩

private lemma exact_quotLsmulMap (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (a : R) :
    Function.Exact (quotLsmulMap f a) (quotLsmulMap g a) := fun q ↦ by
  induction q using Submodule.Quotient.induction_on with | _ y => ?_
  refine ⟨fun hgy ↦ ?_, fun ⟨q₁, hq₁⟩ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hgy
    obtain ⟨y', rfl⟩ := hg z
    obtain ⟨x, hx⟩ := (hfg (y - a • y')).mp (by
      rw [map_sub, map_smul, show a • g y' = g y from hz, sub_self])
    refine ⟨Submodule.Quotient.mk x, (Submodule.Quotient.eq _).mpr ⟨-y', ?_⟩⟩
    change a • (-y') = f x - y; rw [hx, smul_neg]; abel
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q₁
    rw [← hq₁]; change Submodule.Quotient.mk (g (f x)) = 0
    rw [hfg.apply_apply_eq_zero x]; rfl

private lemma length_eq_add_of_exact_six {A₁ A₂ A₃ A₄ A₅ A₆ : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup A₄] [Module R A₄] [AddCommGroup A₅] [Module R A₅] [AddCommGroup A₆] [Module R A₆]
    (u₁ : A₁ →ₗ[R] A₂) (u₂ : A₂ →ₗ[R] A₃) (δ : A₃ →ₗ[R] A₄) (v₁ : A₄ →ₗ[R] A₅) (v₂ : A₅ →ₗ[R] A₆)
    (hu₁ : Function.Injective u₁) (hv₂ : Function.Surjective v₂)
    (h12 : Function.Exact u₁ u₂) (h23 : Function.Exact u₂ δ)
    (h34 : Function.Exact δ v₁) (h45 : Function.Exact v₁ v₂)
    (hA₁ : IsFiniteLength R A₁) (hA₃ : IsFiniteLength R A₃)
    (hA₄ : IsFiniteLength R A₄) (hA₆ : IsFiniteLength R A₆) :
    ((Module.length R A₅).toNat : ℤ) - (Module.length R A₂).toNat =
      ((Module.length R A₄).toNat - (Module.length R A₁).toNat) +
        ((Module.length R A₆).toNat - (Module.length R A₃).toNat) := by
  have eq2 : Module.length R A₂ = Module.length R A₁ + Module.length R (LinearMap.range u₂) :=
    Module.length_eq_add_of_exact u₁ u₂.rangeRestrict hu₁ u₂.surjective_rangeRestrict
      (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, h12.linearMap_ker_eq])
  have eq3 := (length_ker_add_range δ).trans (by rw [h23.linearMap_ker_eq])
  have eq4 := (length_ker_add_range v₁).trans (by rw [h34.linearMap_ker_eq])
  have eq5 : Module.length R A₅ = Module.length R (LinearMap.range v₁) + Module.length R A₆ := by
    rw [← h45.linearMap_ker_eq]
    exact Module.length_eq_add_of_exact (LinearMap.ker v₂).subtype v₂
      (Submodule.subtype_injective _) hv₂ (LinearMap.exact_subtype_ker_map v₂)
  have hr2 : Module.length R (LinearMap.range u₂) ≠ ⊤ := fun h ↦
    Module.length_ne_top_iff.mpr hA₃ (by rw [eq3, h, top_add])
  have hr3 : Module.length R (LinearMap.range δ) ≠ ⊤ := fun h ↦
    Module.length_ne_top_iff.mpr hA₃ (by rw [eq3, h, add_top])
  have hr4 : Module.length R (LinearMap.range v₁) ≠ ⊤ := fun h ↦
    Module.length_ne_top_iff.mpr hA₄ (by rw [eq4, h, add_top])
  have e2 := congrArg ENat.toNat eq2; have e3 := congrArg ENat.toNat eq3
  have e4 := congrArg ENat.toNat eq4; have e5 := congrArg ENat.toNat eq5
  rw [ENat.toNat_add (Module.length_ne_top_iff.mpr hA₁) hr2] at e2
  rw [ENat.toNat_add hr2 hr3] at e3; rw [ENat.toNat_add hr3 hr4] at e4
  rw [ENat.toNat_add hr4 (Module.length_ne_top_iff.mpr hA₆)] at e5; omega

/-- Along `0 → N₁ → N₂ → N₃ → 0`, finite length of `N₁[a]` and `N₃[a]` implies that of `N₂[a]`. -/
theorem isFiniteLength_ker_lsmul_of_exact (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (a : R)
    (h₁ : IsFiniteLength R (LinearMap.ker (LinearMap.lsmul R N₁ a)))
    (h₃ : IsFiniteLength R (LinearMap.ker (LinearMap.lsmul R N₃ a))) :
    IsFiniteLength R (LinearMap.ker (LinearMap.lsmul R N₂ a)) := by
  have hlen := Module.length_eq_add_of_exact (kerLsmulMap f a) (kerLsmulMap g a).rangeRestrict
    (fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)))
    (kerLsmulMap g a).surjective_rangeRestrict (by
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict,
        (exact_kerLsmulMap f g hf hfg a).linearMap_ker_eq])
  exact Module.length_ne_top_iff.mp (hlen ▸ WithTop.add_ne_top.mpr ⟨Module.length_ne_top_iff.mpr h₁,
    ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr h₃)
      (Module.length_le_of_injective _ (Submodule.subtype_injective _))⟩)

/-- Along `0 → N₁ → N₂ → N₃ → 0`, finite length of `N₁ / aN₁` and `N₃ / aN₃` implies that of
`N₂ / aN₂`. -/
theorem isFiniteLength_quotient_lsmul_of_exact (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (a : R)
    (h₁ : IsFiniteLength R (N₁ ⧸ LinearMap.range (LinearMap.lsmul R N₁ a)))
    (h₃ : IsFiniteLength R (N₃ ⧸ LinearMap.range (LinearMap.lsmul R N₃ a))) :
    IsFiniteLength R (N₂ ⧸ LinearMap.range (LinearMap.lsmul R N₂ a)) := by
  have hv₂ : Function.Surjective (quotLsmulMap g a) := fun q ↦ by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨y, rfl⟩ := hg z; exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hlen := Module.length_eq_add_of_exact (LinearMap.ker (quotLsmulMap g a)).subtype
    (quotLsmulMap g a) (Submodule.subtype_injective _) hv₂ (LinearMap.exact_subtype_ker_map _)
  have hrange : Module.length R (LinearMap.ker (quotLsmulMap g a)) ≠ ⊤ := by
    rw [(exact_quotLsmulMap f g hg hfg a).linearMap_ker_eq]
    exact ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr h₁)
      (Module.length_le_of_surjective _ (quotLsmulMap f a).surjective_rangeRestrict)
  exact Module.length_ne_top_iff.mp (hlen ▸ WithTop.add_ne_top.mpr
    ⟨hrange, Module.length_ne_top_iff.mpr h₃⟩)

/-- **Six-term snake additivity of the Herbrand quotient.** For a short exact sequence
`0 → N₁ → N₂ → N₃ → 0` where `N₁[a]`, `N₁ / aN₁`, `N₃[a]`, and `N₃ / aN₃` have finite length,
`herbrandQuotient R N₂ a = herbrandQuotient R N₁ a + herbrandQuotient R N₃ a`. -/
theorem herbrandQuotient_eq_add_of_exact (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) (a : R)
    (hK₁ : IsFiniteLength R (LinearMap.ker (LinearMap.lsmul R N₁ a)))
    (hC₁ : IsFiniteLength R (N₁ ⧸ LinearMap.range (LinearMap.lsmul R N₁ a)))
    (hK₃ : IsFiniteLength R (LinearMap.ker (LinearMap.lsmul R N₃ a)))
    (hC₃ : IsFiniteLength R (N₃ ⧸ LinearMap.range (LinearMap.lsmul R N₃ a))) :
    herbrandQuotient R N₂ a = herbrandQuotient R N₁ a + herbrandQuotient R N₃ a := by
  set P₁ := LinearMap.range (LinearMap.lsmul R N₁ a)
  set P₂ := LinearMap.range (LinearMap.lsmul R N₂ a)
  have hlift (z : LinearMap.ker (LinearMap.lsmul R N₃ a)) : ∃ x : N₁, f x = a • (hg z.1).choose :=
    (hfg (a • (hg z.1).choose)).mp (by rw [map_smul, (hg z.1).choose_spec]; exact z.2)
  have hδ_eq : ∀ {z : LinearMap.ker (LinearMap.lsmul R N₃ a)} {y : N₂} {x : N₁},
      g y = z.1 → f x = a • y → P₁.mkQ (hlift z).choose = P₁.mkQ x := fun {z y x} hy hx ↦ by
    obtain ⟨w, hw⟩ := (hfg ((hg z.1).choose - y)).mp (by
      rw [map_sub, (hg z.1).choose_spec, hy, sub_self])
    refine (Submodule.Quotient.eq P₁).mpr ⟨w, (hf ?_).symm⟩
    change f ((hlift z).choose - x) = f (a • w)
    rw [map_sub, (hlift z).choose_spec, hx, ← smul_sub, ← hw, map_smul]
  let δ : LinearMap.ker (LinearMap.lsmul R N₃ a) →ₗ[R] (N₁ ⧸ P₁) :=
    { toFun z := P₁.mkQ (hlift z).choose
      map_add' z₁ z₂ := (map_add P₁.mkQ _ _).symm ▸
        hδ_eq (y := (hg z₁.1).choose + (hg z₂.1).choose)
          (by rw [map_add, (hg z₁.1).choose_spec, (hg z₂.1).choose_spec]; rfl)
          (by rw [map_add, (hlift z₁).choose_spec, (hlift z₂).choose_spec, smul_add])
      map_smul' r z := by
        simp only [RingHom.id_apply, ← map_smul]
        exact hδ_eq (y := r • (hg z.1).choose) (by rw [map_smul, (hg z.1).choose_spec]; rfl)
          (by rw [map_smul, (hlift z).choose_spec, smul_comm]) }
  have h23 : Function.Exact (kerLsmulMap g a) δ := fun z ↦
    ⟨fun hδz ↦ by
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero P₁).mp hδz
      refine ⟨⟨(hg z.1).choose - f w, ?_⟩, Subtype.ext ?_⟩
      · change a • ((hg z.1).choose - f w) = 0
        rw [smul_sub, ← map_smul, show a • w = (hlift z).choose from hw,
          (hlift z).choose_spec, sub_self]
      · change g ((hg z.1).choose - f w) = z.1
        rw [map_sub, (hg z.1).choose_spec, hfg.apply_apply_eq_zero w, sub_zero],
    fun ⟨y, hy⟩ ↦ hy ▸
      (hδ_eq (y := y.1) (x := 0) rfl (by rw [map_zero]; exact y.2.symm)).trans (map_zero _)⟩
  have h34 : Function.Exact δ (quotLsmulMap f a) := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P₁ q
    refine ⟨fun hvx ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero P₂).mp hvx
      refine ⟨⟨g y, ?_⟩, hδ_eq (y := y) (x := x) rfl hy.symm⟩
      change a • g y = 0; rw [← map_smul, show a • y = f x from hy, hfg.apply_apply_eq_zero x]
    · rw [← hz]; change P₂.mkQ (f (hlift z).choose) = 0; rw [(hlift z).choose_spec]
      exact (Submodule.Quotient.mk_eq_zero P₂).mpr ⟨(hg z.1).choose, rfl⟩
  exact length_eq_add_of_exact_six (kerLsmulMap f a) (kerLsmulMap g a) δ (quotLsmulMap f a)
    (quotLsmulMap g a) (fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)))
    (fun q ↦ by
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨y, rfl⟩ := hg z; exact ⟨Submodule.Quotient.mk y, rfl⟩)
    (exact_kerLsmulMap f g hf hfg a) h23 h34 (exact_quotLsmulMap f g hg hfg a) hK₁ hK₃ hC₁ hC₃

end Snake

section KerSpanEquiv

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma kerLsmulQuotientSpan_wd {a b : R} (ha : a ≠ 0) {x₁ x₂ y₁ y₂ : R}
    (hx : Ideal.Quotient.mk (Ideal.span {a}) x₁ = Ideal.Quotient.mk (Ideal.span {a}) x₂)
    (h1 : b * x₁ = a * y₁) (h2 : b * x₂ = a * y₂) :
    Ideal.Quotient.mk (Ideal.span {b}) y₁ = Ideal.Quotient.mk (Ideal.span {b}) y₂ := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq (I := Ideal.span {a})).mp hx)
  exact (Ideal.Quotient.eq (I := Ideal.span {b})).mpr (Ideal.mem_span_singleton.mpr
    ⟨r, mul_left_cancel₀ ha (by rw [mul_sub, ← h1, ← h2, ← mul_sub, hr]; ring)⟩)

omit [IsDomain R] in
private lemma kerLsmulQuotientSpan_ex {a b : R}
    (x : LinearMap.ker (LinearMap.lsmul R (R ⧸ Ideal.span {a}) b)) :
    ∃ p : R × R, Ideal.Quotient.mk (Ideal.span {a}) p.1 = x.1 ∧ b * p.1 = a * p.2 := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.1
  have hmem : b * r ∈ Ideal.span {a} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hr]; exact x.2
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨(r, s), hr, hs⟩

private noncomputable def kerLsmulQuotientSpanHom {a b : R} (ha : a ≠ 0) :
    LinearMap.ker (LinearMap.lsmul R (R ⧸ Ideal.span {a}) b) →ₗ[R]
      LinearMap.ker (LinearMap.lsmul R (R ⧸ Ideal.span {b}) a) where
  toFun x := ⟨Ideal.Quotient.mk (Ideal.span {b}) (kerLsmulQuotientSpan_ex x).choose.2, by
    change Ideal.Quotient.mk (Ideal.span {b}) (a * (kerLsmulQuotientSpan_ex x).choose.2) = 0
    rw [← (kerLsmulQuotientSpan_ex x).choose_spec.2, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩⟩
  map_add' x₁ x₂ := Subtype.ext <| by
    have h₁ := (kerLsmulQuotientSpan_ex x₁).choose_spec
    have h₂ := (kerLsmulQuotientSpan_ex x₂).choose_spec
    have h₁₂ := (kerLsmulQuotientSpan_ex (x₁ + x₂)).choose_spec
    refine (kerLsmulQuotientSpan_wd ha
      (x₁ := (kerLsmulQuotientSpan_ex (x₁ + x₂)).choose.1)
      (x₂ := (kerLsmulQuotientSpan_ex x₁).choose.1 + (kerLsmulQuotientSpan_ex x₂).choose.1)
      (y₁ := (kerLsmulQuotientSpan_ex (x₁ + x₂)).choose.2)
      (y₂ := (kerLsmulQuotientSpan_ex x₁).choose.2 + (kerLsmulQuotientSpan_ex x₂).choose.2)
      (by rw [h₁₂.1, map_add, h₁.1, h₂.1]; rfl) h₁₂.2
      (by linear_combination h₁.2 + h₂.2)).trans (map_add _ _ _)
  map_smul' r x := Subtype.ext <| by
    have hx := (kerLsmulQuotientSpan_ex x).choose_spec
    have hrx := (kerLsmulQuotientSpan_ex (r • x)).choose_spec
    change Ideal.Quotient.mk (Ideal.span {b}) (kerLsmulQuotientSpan_ex (r • x)).choose.2 =
      r • Ideal.Quotient.mk (Ideal.span {b}) (kerLsmulQuotientSpan_ex x).choose.2
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
    exact kerLsmulQuotientSpan_wd ha
      (x₁ := (kerLsmulQuotientSpan_ex (r • x)).choose.1)
      (x₂ := r * (kerLsmulQuotientSpan_ex x).choose.1)
      (y₁ := (kerLsmulQuotientSpan_ex (r • x)).choose.2)
      (y₂ := r * (kerLsmulQuotientSpan_ex x).choose.2)
      (by rw [hrx.1, map_mul, hx.1]; exact (Algebra.smul_def r x.1).trans (by
        rw [Ideal.Quotient.algebraMap_eq]))
      hrx.2 (by linear_combination r * hx.2)

/-- For nonzero `a, b` in a commutative domain `R`, multiplication by `b` on `R ⧸ (a)` and
multiplication by `a` on `R ⧸ (b)` have linearly isomorphic kernels. -/
noncomputable def kerLsmulQuotientSpanEquiv {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearMap.ker (LinearMap.lsmul R (R ⧸ Ideal.span {a}) b) ≃ₗ[R]
      LinearMap.ker (LinearMap.lsmul R (R ⧸ Ideal.span {b}) a) :=
  have hcomp {u v : R} (hu : u ≠ 0) (hv : v ≠ 0) :
      (kerLsmulQuotientSpanHom hv).comp (kerLsmulQuotientSpanHom hu) = LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      have hx := (kerLsmulQuotientSpan_ex x).choose_spec
      have hy := (kerLsmulQuotientSpan_ex (kerLsmulQuotientSpanHom hu x)).choose_spec
      exact (kerLsmulQuotientSpan_wd hv hy.1 hy.2 hx.2.symm).trans hx.1
  LinearEquiv.ofLinearMap (kerLsmulQuotientSpanHom ha) (kerLsmulQuotientSpanHom hb)
    (hcomp hb ha) (hcomp ha hb)

/-- Evaluating `kerLsmulQuotientSpanEquiv ha hb` on `r mod (a)` with `b * r = a * s` gives
`s mod (b)`. -/
theorem kerLsmulQuotientSpanEquiv_apply {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : LinearMap.ker (LinearMap.lsmul R (R ⧸ Ideal.span {a}) b))
    {r s : R} (hr : Ideal.Quotient.mk (Ideal.span {a}) r = x.1) (hrs : b * r = a * s) :
    (kerLsmulQuotientSpanEquiv ha hb x).1 = Ideal.Quotient.mk (Ideal.span {b}) s :=
  kerLsmulQuotientSpan_wd ha ((kerLsmulQuotientSpan_ex x).choose_spec.1.trans hr.symm)
    (kerLsmulQuotientSpan_ex x).choose_spec.2 hrs

end KerSpanEquiv

end Module

/-! ### 2. Prime-Filtration Length Formula and Two-Dimensional Order Symmetry -/

namespace IsLocalRing

private lemma length_quotient_lsmul_quotient_eq {R : Type*} [CommRing R] (I : Ideal R) (a : R) :
    Module.length R ((R ⧸ I) ⧸ LinearMap.range (LinearMap.lsmul R (R ⧸ I) a)) =
      Ring.ord (R ⧸ I) (Ideal.Quotient.mk I a) := by
  have hr : LinearMap.range (LinearMap.lsmul R (R ⧸ I) a) =
      (Ideal.span {Ideal.Quotient.mk I a}).restrictScalars R := by
    ext x; simp [Ideal.mem_span_singleton', Algebra.smul_def, mul_comm]
  rw [hr, Ring.ord, (Submodule.Quotient.restrictScalarsEquiv R _).length_eq,
    Module.length_eq_of_surjective (R := R ⧸ I) Ideal.Quotient.mk_surjective]

private lemma length_localizedModule_self_eq {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] :
    Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl R) =
      Module.length (Localization.AtPrime p) (Localization.AtPrime p) := by
  have := IsLocalization.linearMap_compatibleSMul p.primeCompl (Localization.AtPrime p)
  exact ((IsLocalizedModule.linearEquiv p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl R)
    (Algebra.linearMap R (Localization.AtPrime p))).restrictScalars
      (Localization.AtPrime p)).length_eq

section OneDimLocal

variable {B : Type*} [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [Ring.KrullDimLE 1 B]

omit [IsNoetherianRing B] [IsLocalRing B] [Ring.KrullDimLE 1 B] in
private lemma length_localizedModule_quotient_eq_zero_of_not_le {p q : Ideal B}
    [p.IsPrime] (h : ¬ q ≤ p) :
    Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (B ⧸ q)) = 0 := by
  obtain ⟨s, hsq, hsp⟩ := IsConcreteLE.not_le_iff_exists.mp h
  refine Module.length_eq_zero_iff.mpr ⟨fun x y ↦ ?_⟩
  induction x using LocalizedModule.induction_on with | h x₁ _ => ?_
  induction y using LocalizedModule.induction_on with | h x₂ _ => ?_
  obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
  obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
  refine LocalizedModule.mk_eq.mpr ⟨⟨s, hsp⟩, ?_⟩
  simp only [Submonoid.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ q hsq),
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ q hsq)]

omit [IsLocalRing B] [Ring.KrullDimLE 1 B] in
private lemma isFiniteLength_localizedModule_of_mem_minimalPrimes {M : Type*} [AddCommGroup M]
    [Module B M] [Module.Finite B M] {p : Ideal B} (hp : p ∈ minimalPrimes B) :
    have : p.IsPrime := hp.1.1
    IsFiniteLength (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := by
  have : p.IsPrime := hp.1.1
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height p _,
      Ideal.height_eq_zero_iff.mpr hp]; simp
  have : IsArtinianRing (Localization.AtPrime p) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have : Module.Finite (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    Module.Finite.of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

omit [IsNoetherianRing B] [IsLocalRing B] [Ring.KrullDimLE 1 B] in
private lemma length_localizedModule_eq_add_of_exact {N₁ N₂ N₃ : Type*}
    [AddCommGroup N₁] [Module B N₁] [AddCommGroup N₂] [Module B N₂] [AddCommGroup N₃] [Module B N₃]
    (f : N₁ →ₗ[B] N₂) (g : N₂ →ₗ[B] N₃) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (p : Ideal B) [p.IsPrime] :
    Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl N₂) =
      Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl N₁) +
        Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl N₃) := by
  have h0f : Function.Exact (0 : PUnit.{1} →ₗ[B] N₁) f :=
    LinearMap.exact_iff.mpr (by rw [LinearMap.range_zero, LinearMap.ker_eq_bot.mpr hf])
  refine Module.length_eq_add_of_exact (LocalizedModule.map p.primeCompl f)
    (LocalizedModule.map p.primeCompl g) (fun x y hxy ↦ ?_) (fun z ↦ ?_)
    (LocalizedModule.map_exact p.primeCompl f g hfg)
  · obtain ⟨_, h⟩ := (LocalizedModule.map_exact p.primeCompl (0 : PUnit.{1} →ₗ[B] N₁) f h0f
      (x - y)).mp (by rw [map_sub]; exact sub_eq_zero.mpr hxy)
    rw [map_zero] at h; exact sub_eq_zero.mp h.symm
  · induction z using LocalizedModule.induction_on with | h n₃ s => ?_
    obtain ⟨n₂, rfl⟩ := hg n₃; exact ⟨LocalizedModule.mk n₂ s, by simp⟩

private lemma herbrandQuotient_quotient_prime_eq {a : B} (ha : ∀ p ∈ minimalPrimes B, a ∉ p)
    (q : Ideal B) [hq_prime : q.IsPrime] :
    IsFiniteLength B ((B ⧸ q) ⧸ LinearMap.range (LinearMap.lsmul B (B ⧸ q) a)) ∧
      IsFiniteLength B (LinearMap.ker (LinearMap.lsmul B (B ⧸ q) a)) ∧
      Module.herbrandQuotient B (B ⧸ q) a =
        ∑ᶠ p : {p : Ideal B | p ∈ minimalPrimes B},
          (have : p.1.IsPrime := p.2.1.1
          ((Module.length (Localization.AtPrime p.1)
              (LocalizedModule p.1.primeCompl (B ⧸ q))).toNat : ℤ) *
            ((Ring.ord (B ⧸ p.1) (Ideal.Quotient.mk p.1 a)).toNat : ℤ)) := by
  classical
  let instFinMin : Fintype {p : Ideal B | p ∈ minimalPrimes B} :=
    (minimalPrimes.finite_of_isNoetherianRing B).fintype
  by_cases hqm : q = maximalIdeal B
  · have hfl : IsFiniteLength B (B ⧸ q) := Module.length_ne_top_iff.mp (by
      rw [hqm, Ideal.length_quotient_eq_one]; exact ENat.one_ne_top)
    refine ⟨hfl.of_surjective (Submodule.mkQ_surjective _),
      hfl.of_injective (Submodule.subtype_injective _), ?_⟩
    rw [Module.herbrandQuotient_of_isFiniteLength B (B ⧸ q) hfl a, finsum_eq_sum_of_fintype]
    symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
    have : p.1.IsPrime := p.2.1.1; dsimp only
    by_cases hpq : p.1 = q
    · have : p.1.IsMaximal := by rw [hpq, hqm]; exact maximalIdeal.isMaximal B
      let _ : Field (B ⧸ p.1) := Ideal.Quotient.field p.1
      simp [Ring.ord_of_isUnit (isUnit_iff_ne_zero.mpr fun h0 ↦
        ha p.1 p.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0))]
    · rw [length_localizedModule_quotient_eq_zero_of_not_le (fun hle ↦
        hpq (le_antisymm (hqm ▸ IsLocalRing.le_maximalIdeal this.ne_top) hle))]; simp
  · have hq_min : q ∈ minimalPrimes B := by
      rw [← Ideal.height_eq_zero_iff]
      have hm_ht : (maximalIdeal B).height ≤ 1 := by
        have h1 := Ideal.height_le_ringKrullDim_of_ne_top (maximalIdeal.isMaximal B).ne_top
        exact_mod_cast h1.trans (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 B))
      exact Order.lt_one_iff.mp (lt_of_lt_of_le (Ideal.height_strict_mono_of_isPrime_of_isPrime
        (lt_of_le_of_ne (le_maximalIdeal hq_prime.ne_top) hqm)) hm_ht)
    have haq_ne : Ideal.Quotient.mk q a ≠ 0 :=
      fun h0 ↦ ha q hq_min (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have : IsDomain (B ⧸ q) := Ideal.Quotient.isDomain q
    have : Ring.KrullDimLE 1 (B ⧸ q) := Ring.krullDimLE_iff.mpr <|
      (ringKrullDim_quotient_le q).trans (Ring.krullDimLE_iff.mp inferInstance)
    have hker_sub : Subsingleton (LinearMap.ker (LinearMap.lsmul B (B ⧸ q) a)) :=
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
        change x = y
        rw [(mul_eq_zero.mp (show Ideal.Quotient.mk q a * x = 0 from hx)).resolve_left haq_ne,
          (mul_eq_zero.mp (show Ideal.Quotient.mk q a * y = 0 from hy)).resolve_left haq_ne]⟩
    have hlen_quot := length_quotient_lsmul_quotient_eq q a
    refine ⟨Module.length_ne_top_iff.mp (hlen_quot ▸
        Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero haq_ne)),
      IsFiniteLength.of_subsingleton, ?_⟩
    rw [Module.herbrandQuotient_def, hlen_quot, Module.length_eq_zero_iff.mpr hker_sub,
      ENat.toNat_zero, Nat.cast_zero, sub_zero, finsum_eq_sum_of_fintype,
      Finset.sum_eq_single ⟨q, hq_min⟩]
    · simp [Ideal.length_localizedModule_quotient_eq_one q]
    · intro p _ hpne; have : p.1.IsPrime := p.2.1.1; dsimp only
      have hp_min : Minimal (fun J : Ideal B ↦ J.IsPrime ∧ ⊥ ≤ J) p.1 := p.2
      rw [length_localizedModule_quotient_eq_zero_of_not_le (fun hle ↦
        hpne (Subtype.ext (hp_min.eq_of_le ⟨hq_prime, bot_le⟩ hle).symm))]; simp
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- **Prime-filtration Herbrand formula over one-dimensional Noetherian local rings.** For a
Noetherian local ring `B` of Krull dimension at most `1`, a finitely generated `B`-module `M`, and
`a : B` lying in no minimal prime of `B`, both `M / aM` and `M[a]` have finite length and
`herbrandQuotient B M a` decomposes over the minimal primes of `B`. -/
theorem herbrandQuotient_eq_finsum_minimalPrimes {M : Type*} [AddCommGroup M] [Module B M]
    [hM : Module.Finite B M] {a : B} (ha : ∀ p ∈ minimalPrimes B, a ∉ p) :
    IsFiniteLength B (M ⧸ LinearMap.range (LinearMap.lsmul B M a)) ∧
      IsFiniteLength B (LinearMap.ker (LinearMap.lsmul B M a)) ∧
      Module.herbrandQuotient B M a =
        ∑ᶠ p : {p : Ideal B | p ∈ minimalPrimes B},
          (have : p.1.IsPrime := p.2.1.1
          ((Module.length (Localization.AtPrime p.1)
              (LocalizedModule p.1.primeCompl M)).toNat : ℤ) *
            ((Ring.ord (B ⧸ p.1) (Ideal.Quotient.mk p.1 a)).toNat : ℤ)) := by
  classical
  let instFinMin : Fintype {p : Ideal B | p ∈ minimalPrimes B} :=
    (minimalPrimes.finite_of_isNoetherianRing B).fintype
  induction hM using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime B with
  | subsingleton N =>
    refine ⟨IsFiniteLength.of_subsingleton, IsFiniteLength.of_subsingleton, ?_⟩
    rw [Module.herbrandQuotient_of_subsingleton, finsum_eq_sum_of_fintype]
    symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
    have : p.1.IsPrime := p.2.1.1
    have : Subsingleton (LocalizedModule p.1.primeCompl N) := ⟨fun x y ↦ by
      induction x using LocalizedModule.induction_on with | h _ _ => ?_
      induction y using LocalizedModule.induction_on with | h _ _ => ?_
      exact LocalizedModule.mk_eq.mpr ⟨1, Subsingleton.elim _ _⟩⟩
    dsimp only; rw [Module.length_eq_zero_iff.mpr this]; simp
  | quotient N q e =>
    have : q.1.IsPrime := q.2
    have h := herbrandQuotient_quotient_prime_eq (B := B) ha q.1
    refine ⟨Module.length_ne_top_iff.mp (by
      rw [TauCeti.length_quotient_lsmul_congr e a]; exact Module.length_ne_top_iff.mpr h.1),
      Module.length_ne_top_iff.mp (by
        rw [(Module.kerLsmulEquiv e a).length_eq]; exact Module.length_ne_top_iff.mpr h.2.1), ?_⟩
    rw [Module.herbrandQuotient_congr B N e a, h.2.2]
    refine finsum_congr fun p ↦ ?_
    have : p.1.IsPrime := p.2.1.1; dsimp only
    rw [(LinearEquiv.ofLinearMap (LocalizedModule.map p.1.primeCompl e.toLinearMap)
      (LocalizedModule.map p.1.primeCompl e.symm.toLinearMap)
      (LinearMap.ext fun z ↦ by induction z using LocalizedModule.induction_on with | h _ _ => simp)
      (LinearMap.ext fun z ↦ by
        induction z using LocalizedModule.induction_on with | h _ _ => simp)).length_eq]
  | exact N₁ N₂ N₃ f g hf hg hfg ih₁ ih₃ =>
    refine ⟨Module.isFiniteLength_quotient_lsmul_of_exact f g hg hfg a ih₁.1 ih₃.1,
      Module.isFiniteLength_ker_lsmul_of_exact f g hf hfg a ih₁.2.1 ih₃.2.1, ?_⟩
    rw [Module.herbrandQuotient_eq_add_of_exact f g hf hg hfg a ih₁.2.1 ih₁.1 ih₃.2.1 ih₃.1,
      ih₁.2.2, ih₃.2.2, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have : p.1.IsPrime := p.2.1.1; dsimp only
    rw [length_localizedModule_eq_add_of_exact f g hf hg hfg p.1,
      ENat.toNat_add (Module.length_ne_top_iff.mpr
        (isFiniteLength_localizedModule_of_mem_minimalPrimes (M := N₁) p.2))
        (Module.length_ne_top_iff.mpr
          (isFiniteLength_localizedModule_of_mem_minimalPrimes (M := N₃) p.2)),
      Nat.cast_add, add_mul]

/-- **One-dimensional Noetherian local ring prime-filtration length formula.** For a Noetherian
local ring `B` with `Ring.KrullDimLE 1 B` and `a ∈ nonZeroDivisors B`,
`length_B(B / (a)) = ∑_{𝔭 ∈ min(B)} length_{B_𝔭}(B_𝔭) * ord_{B / 𝔭}(a)`. -/
theorem length_quotient_span_singleton_eq_sum_minimalPrimes {a : B} (ha : a ∈ nonZeroDivisors B) :
    (Module.length B (B ⧸ Ideal.span {a})).toNat =
      ∑ᶠ p : {p : Ideal B | p ∈ minimalPrimes B},
        (have : p.1.IsPrime := p.2.1.1
        (Module.length (Localization.AtPrime p.1) (Localization.AtPrime p.1)).toNat *
          (Ring.ord (B ⧸ p.1) (Ideal.Quotient.mk p.1 a)).toNat) := by
  classical
  let instFinMin : Fintype {p : Ideal B | p ∈ minimalPrimes B} :=
    (minimalPrimes.finite_of_isNoetherianRing B).fintype
  have hherb := (herbrandQuotient_eq_finsum_minimalPrimes (B := B) (M := B)
    (fun p hp hap ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hap hp ha)).2.2
  have hker_sub : Subsingleton (LinearMap.ker (LinearMap.lsmul B B a)) :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (((mem_nonZeroDivisors_iff.mp ha).1 x hx).trans
      ((mem_nonZeroDivisors_iff.mp ha).1 y hy).symm)⟩
  have hr : LinearMap.range (LinearMap.lsmul B B a) = Ideal.span {a} := by
    ext x; simp [Ideal.mem_span_singleton', mul_comm]
  rw [Module.herbrandQuotient_def, hr, Module.length_eq_zero_iff.mpr hker_sub, ENat.toNat_zero,
    Nat.cast_zero, sub_zero, finsum_eq_sum_of_fintype] at hherb
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast (show ((Module.length B (B ⧸ Ideal.span {a})).toNat : ℤ) =
    ((∑ p : {p : Ideal B | p ∈ minimalPrimes B},
      (have : p.1.IsPrime := p.2.1.1
      (Module.length (Localization.AtPrime p.1) (Localization.AtPrime p.1)).toNat *
        (Ring.ord (B ⧸ p.1) (Ideal.Quotient.mk p.1 a)).toNat) : ℕ) : ℤ) by
    rw [hherb, Nat.cast_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have : p.1.IsPrime := p.2.1.1; dsimp only; simp [length_localizedModule_self_eq p.1])

end OneDimLocal

section TwoDimSymmetry

/-- In any commutative integral domain `R`, for nonzero `a, b : R`,
`herbrandQuotient R (R ⧸ (a)) b = herbrandQuotient R (R ⧸ (b)) a`. -/
theorem herbrandQuotient_quotient_span_singleton_comm {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    Module.herbrandQuotient R (R ⧸ Ideal.span {a}) b =
      Module.herbrandQuotient R (R ⧸ Ideal.span {b}) a := by
  rw [Module.herbrandQuotient_def, Module.herbrandQuotient_def,
    length_quotient_lsmul_quotient_eq (Ideal.span {a}) b,
    length_quotient_lsmul_quotient_eq (Ideal.span {b}) a,
    TauCeti.ord_eq_length_quotient_span_pair a b, TauCeti.ord_eq_length_quotient_span_pair b a,
    TauCeti.length_quotient_span_pair_comm a b,
    (Module.kerLsmulQuotientSpanEquiv ha hb).length_eq]

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]

omit [IsLocalRing R] in
private lemma mem_minimalPrimes_span_iff_height_eq_one {a : R} (ha : a ≠ 0) (p : Ideal R) :
    p ∈ (Ideal.span {a}).minimalPrimes ↔ p.IsPrime ∧ p.height = 1 ∧ a ∈ p := by
  have hne0 : ∀ {q : Ideal R} [q.IsPrime], a ∈ q → q.height ≠ 0 := fun {q} _ haq h0 ↦ by
    have hq0 := Ideal.height_eq_zero_iff.mp h0
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hq0
    exact ha (by rwa [hq0, Ideal.mem_bot] at haq)
  refine ⟨fun hp ↦ ?_, fun ⟨hp, hht, hap⟩ ↦ ?_⟩
  · have : p.IsPrime := hp.1.1
    have hap : a ∈ p := (Ideal.span_singleton_le_iff_mem p).mp hp.1.2
    exact ⟨this, le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp)
      (Order.one_le_iff_ne_zero.mpr (hne0 hap)), hap⟩
  · obtain ⟨q, hq, hqp⟩ :=
      Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem p).mpr hap)
    have : q.IsPrime := hq.1.1
    have haq : a ∈ q := (Ideal.span_singleton_le_iff_mem q).mp hq.1.2
    exact (eq_of_le_of_not_lt hqp fun hlt ↦
      not_le.mpr (Ideal.height_strict_mono_of_isPrime_of_isPrime hlt)
        (hht.le.trans (Order.one_le_iff_ne_zero.mpr (hne0 haq)))) ▸ hq

omit [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] in
private lemma length_localization_quotient_eq_ord {a : R} (p : Ideal R) [p.IsPrime] (hap : a ∈ p) :
    let q := p.map (Ideal.Quotient.mk (Ideal.span {a}))
    have : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hap)
    Module.length (Localization.AtPrime q) (Localization.AtPrime q) =
      Ring.ord (Localization.AtPrime p) (algebraMap R (Localization.AtPrime p) a) := by
  intro q _
  set π := Ideal.Quotient.mk (Ideal.span {a})
  set Rp := Localization.AtPrime p; set Ia : Ideal Rp := Ideal.span {algebraMap R Rp a}
  set Cp := Rp ⧸ Ia
  let _ : Algebra (R ⧸ Ideal.span {a}) Cp := (Ideal.Quotient.lift (Ideal.span {a})
    ((Ideal.Quotient.mk Ia).comp (algebraMap R Rp)) fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ Ia (Ideal.mem_span_singleton_self _)).toAlgebra
  have hcomap : q.comap π = p := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker,
      sup_eq_left.mpr (by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hap)]
  have hsub : q.primeCompl = Submonoid.map π p.primeCompl := by
    ext x; simp only [Ideal.mem_primeCompl_iff, Submonoid.mem_map]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ hm ↦ hy (by rwa [← hcomap, Ideal.mem_comap, hyx])⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y, fun hy ↦ hx (by rwa [← hcomap] at hy), rfl⟩
  have : IsLocalization q.primeCompl Cp := hsub ▸ IsLocalization.of_surjective (M := p.primeCompl)
    (S := Rp) (f := π) Ideal.Quotient.mk_surjective (Ideal.Quotient.mk Ia)
    Ideal.Quotient.mk_surjective rfl
    (by rw [Ideal.mk_ker, Ideal.mk_ker, Ideal.map_span, Set.image_singleton])
  let e : Localization.AtPrime q ≃+* Cp :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) Cp).toRingEquiv
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (e : Localization.AtPrime q →+* Cp) e.symm
  rw [e.toSemilinearEquiv.toLinearMap.length_eq_of_bijective e.bijective,
    ← Module.length_eq_of_surjective (R := Cp) (Ideal.Quotient.mk_surjective (I := Ia))]
  rfl

/-- **Two-dimensional Herbrand quotient prime expansion.** Over any two-dimensional Noetherian
local domain `(R, 𝔪)` and nonzero `a, b : R` sharing no height-one prime,
`herbrandQuotient R (R ⧸ (a)) b = ∑_{ht(𝔭) = 1} ord_{R_𝔭}(a) * ord_{R / 𝔭}(b)`. -/
theorem herbrandQuotient_quotient_span_singleton_eq_finsum (hd : ringKrullDim R = 2)
    {a b : R} (ha : a ≠ 0) (hcop : ∀ p : Ideal R, p.IsPrime → p.height = 1 → ¬ (a ∈ p ∧ b ∈ p)) :
    Module.herbrandQuotient R (R ⧸ Ideal.span {a}) b =
      ∑ᶠ p : {p : Ideal R | p.IsPrime ∧ p.height = 1},
        (have : p.1.IsPrime := p.2.1
        ((Ring.ord (Localization.AtPrime p.1)
            (algebraMap R (Localization.AtPrime p.1) a)).toNat : ℤ) *
          ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 b)).toNat : ℤ)) := by
  classical
  by_cases ham : a ∈ maximalIdeal R
  · set B := R ⧸ Ideal.span {a}; set π := Ideal.Quotient.mk (Ideal.span {a}); set c : B := π b
    have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal R).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr ham))
    let _ : IsLocalRing B := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
    have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr
      (TauCeti.ringKrullDim_quotient_span_singleton_eq_one hd ham
        (mem_nonZeroDivisors_of_ne_zero ha)).le
    have hcom_min : (Ideal.span {a}).minimalPrimes = Ideal.comap π '' minimalPrimes B := by
      have h := Ideal.comap_minimalPrimes_eq_of_surjective
        (f := π) Ideal.Quotient.mk_surjective (⊥ : Ideal B)
      rwa [← RingHom.ker, Ideal.mk_ker] at h
    have hmin_map (q : Ideal B) (hq : q ∈ minimalPrimes B) :
        q.comap π ∈ (Ideal.span {a}).minimalPrimes := hcom_min ▸ ⟨q, hq, rfl⟩
    have hc_min : ∀ q ∈ minimalPrimes B, c ∉ q := fun q hq hcq ↦ by
      have hp := (mem_minimalPrimes_span_iff_height_eq_one ha _).mp (hmin_map q hq)
      exact hcop _ hp.1 hp.2.1 ⟨hp.2.2, hcq⟩
    have hherb_eq : Module.herbrandQuotient R B b = Module.herbrandQuotient B B c := by
      have hr : LinearMap.range (LinearMap.lsmul R B b) =
          (LinearMap.range (LinearMap.lsmul B B c)).restrictScalars R := by
        ext x; simp [c, π, Algebra.smul_def]; rfl
      have hk : LinearMap.ker (LinearMap.lsmul R B b) =
          (LinearMap.ker (LinearMap.lsmul B B c)).restrictScalars R := by
        ext x; simp [c, π, Algebra.smul_def]; rfl
      let ek : LinearMap.ker (LinearMap.lsmul R B b) →ₛₗ[π]
          LinearMap.ker (LinearMap.lsmul B B c) :=
        { toFun x := ⟨x.1, by set xv : B := x.1; have hx : xv ∈ _ := x.2; rw [hk] at hx; exact hx⟩
          map_add' _ _ := rfl
          map_smul' r x := Subtype.ext (Algebra.smul_def r x.1) }
      rw [Module.herbrandQuotient_def, Module.herbrandQuotient_def, hr,
        (Submodule.Quotient.restrictScalarsEquiv R _).length_eq,
        Module.length_eq_of_surjective (R := B) Ideal.Quotient.mk_surjective,
        ek.length_eq_of_bijective ⟨fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h),
          fun y ↦ ⟨⟨y.1, by rw [hk]; exact y.2⟩, rfl⟩⟩]
    have hsupp : (Function.support fun p : {p : Ideal R | p.IsPrime ∧ p.height = 1} ↦
        (have : p.1.IsPrime := p.2.1
        ((Ring.ord (Localization.AtPrime p.1)
            (algebraMap R (Localization.AtPrime p.1) a)).toNat : ℤ) *
          ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 b)).toNat : ℤ))) ⊆
        {p : {p : Ideal R | p.IsPrime ∧ p.height = 1} | a ∈ p.1} := by
      intro p hp; simp only [Function.mem_support, ne_eq] at hp
      by_contra hap; have : p.1.IsPrime := p.2.1
      exact hp (by simp [Ring.ord_of_isUnit (IsLocalization.map_units (Localization.AtPrime p.1)
        ⟨a, Ideal.mem_primeCompl_iff.mpr hap⟩)])
    have hfinA : ({p : {p : Ideal R | p.IsPrime ∧ p.height = 1} | a ∈ p.1}).Finite :=
      ((Ideal.span {a}).finite_minimalPrimes_of_isNoetherianRing.preimage
        Subtype.val_injective.injOn).subset fun p hp ↦
          (mem_minimalPrimes_span_iff_height_eq_one ha p.1).mpr ⟨p.2.1, p.2.2, hp⟩
    let instFinMinB : Fintype {q : Ideal B | q ∈ minimalPrimes B} :=
      (minimalPrimes.finite_of_isNoetherianRing B).fintype
    rw [hherb_eq, (herbrandQuotient_eq_finsum_minimalPrimes (B := B) (M := B) hc_min).2.2,
      finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_support_subset _ (hsupp.trans fun _ hp ↦ hfinA.mem_toFinset.mpr hp)]
    refine Finset.sum_bij
      (fun q _ ↦ ⟨q.1.comap π,
        let hp := (mem_minimalPrimes_span_iff_height_eq_one ha _).mp (hmin_map q.1 q.2)
        ⟨hp.1, hp.2.1⟩⟩)
      (fun q _ ↦ hfinA.mem_toFinset.mpr
        ((mem_minimalPrimes_span_iff_height_eq_one ha _).mp (hmin_map q.1 q.2)).2.2)
      (fun q₁ _ q₂ _ h ↦ Subtype.ext <| by
        have h1 := congrArg (Ideal.map π) (congrArg Subtype.val h)
        rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h1)
      (fun p hp ↦ by
        obtain ⟨q, hq, hqp⟩ := hcom_min ▸ ((mem_minimalPrimes_span_iff_height_eq_one ha p.1).mpr
          ⟨p.2.1, p.2.2, hfinA.mem_toFinset.mp hp⟩)
        exact ⟨⟨q, hq⟩, Finset.mem_univ _, Subtype.ext hqp⟩)
      (fun q _ ↦ ?_)
    have : q.1.IsPrime := q.2.1.1; set p : Ideal R := q.1.comap π
    have hp_info := (mem_minimalPrimes_span_iff_height_eq_one ha p).mp (hmin_map q.1 q.2)
    have : p.IsPrime := hp_info.1
    have hmap_q : p.map π = q.1 := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q.1
    have hlocB : Module.length (Localization.AtPrime q.1) (LocalizedModule q.1.primeCompl B) =
        Ring.ord (Localization.AtPrime p) (algebraMap R (Localization.AtPrime p) a) := by
      rw [length_localizedModule_self_eq q.1]
      have : (p.map π).IsPrime := hmap_q ▸ ‹q.1.IsPrime›
      have hcongr : ∀ {I J : Ideal B} [I.IsPrime] [J.IsPrime], I = J →
          Module.length (Localization.AtPrime I) (Localization.AtPrime I) =
            Module.length (Localization.AtPrime J) (Localization.AtPrime J) := by
        rintro I _ _ _ rfl; rfl
      exact (hcongr hmap_q.symm).trans (length_localization_quotient_eq_ord p hp_info.2.2)
    have hord_q : Ring.ord (B ⧸ q.1) (Ideal.Quotient.mk q.1 c) =
        Ring.ord (R ⧸ p) (Ideal.Quotient.mk p b) := by
      let ψ : B →+* R ⧸ p := Ideal.Quotient.lift (Ideal.span {a}) (Ideal.Quotient.mk p)
        fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
          (((Ideal.span_singleton_le_iff_mem p).mpr hp_info.2.2) hx)
      have hψ_ker : RingHom.ker ψ = q.1 := by
        ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem
      let eQ : B ⧸ q.1 ≃+* R ⧸ p := (Ideal.quotEquivOfEq hψ_ker.symm).trans
        (RingHom.quotientKerEquivOfSurjective fun z ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z; exact ⟨π r, rfl⟩)
      rw [show Ideal.Quotient.mk p b = eQ (Ideal.Quotient.mk q.1 c) from rfl,
        TauCeti.Ring.ord_ringEquiv eQ]
    dsimp only; rw [hlocB, hord_q]
  · have hua : IsUnit a := (IsLocalRing.notMem_maximalIdeal (R := R)).mp ham
    have : Subsingleton (R ⧸ Ideal.span {a}) :=
      Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hua)
    rw [Module.herbrandQuotient_of_subsingleton]
    symm; refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
    have : p.1.IsPrime := p.2.1; dsimp only
    simp [Ring.ord_of_isUnit (hua.map (algebraMap R (Localization.AtPrime p.1)))]

/-- **Two-dimensional Noetherian local domain intersection symmetry (Fulton Lemma A.2.6 / Stacks
02R9).** Without regularity, for nonzero `a, b : R` sharing no height-one prime,
`∑_{ht(𝔭) = 1} ord_{R_𝔭}(a) * ord_{R / 𝔭}(b)` is symmetric in `a` and `b`. -/
theorem sum_ord_mul_ord_quotient_comm (hd : ringKrullDim R = 2) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : ∀ p : Ideal R, p.IsPrime → p.height = 1 → ¬ (a ∈ p ∧ b ∈ p)) :
    ∑ᶠ p : {p : Ideal R | p.IsPrime ∧ p.height = 1},
      (have : p.1.IsPrime := p.2.1
      ((Ring.ord (Localization.AtPrime p.1)
          (algebraMap R (Localization.AtPrime p.1) a)).toNat : ℤ) *
        ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 b)).toNat : ℤ)) =
    ∑ᶠ q : {q : Ideal R | q.IsPrime ∧ q.height = 1},
      (have : q.1.IsPrime := q.2.1
      ((Ring.ord (Localization.AtPrime q.1)
          (algebraMap R (Localization.AtPrime q.1) b)).toNat : ℤ) *
        ((Ring.ord (R ⧸ q.1) (Ideal.Quotient.mk q.1 a)).toNat : ℤ)) := by
  rw [← herbrandQuotient_quotient_span_singleton_eq_finsum hd ha hcop,
    ← herbrandQuotient_quotient_span_singleton_eq_finsum hd hb
      (fun q hq hht ⟨hbq, haq⟩ ↦ hcop q hq hht ⟨haq, hbq⟩)]
  exact herbrandQuotient_quotient_span_singleton_comm ha hb

end TwoDimSymmetry

/-- **Concrete witness on formal power series `k⟦X⟧`.** Over any field `k`, `X` is a
non-zero-divisor in the one-dimensional Noetherian local domain `k⟦X⟧` with quotient length `1` and
Herbrand quotient `1`. -/
theorem herbrandQuotient_powerSeries_X (k : Type*) [Field k] :
    (PowerSeries.X : PowerSeries k) ∈ nonZeroDivisors (PowerSeries k) ∧
      (Module.length (PowerSeries k)
        (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k)})).toNat = 1 ∧
      Module.herbrandQuotient (PowerSeries k) (PowerSeries k) PowerSeries.X = 1 := by
  have hX_nzd : (PowerSeries.X : PowerSeries k) ∈ nonZeroDivisors (PowerSeries k) :=
    mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero
  have hlen : Module.length (PowerSeries k)
      (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k)}) = 1 := by
    rw [((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp PowerSeries.irreducible_X).symm,
      Ideal.length_quotient_eq_one]
  have hker_sub : Subsingleton
      (LinearMap.ker (LinearMap.lsmul (PowerSeries k) (PowerSeries k) PowerSeries.X)) :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (((mem_nonZeroDivisors_iff.mp hX_nzd).1 x hx).trans
      ((mem_nonZeroDivisors_iff.mp hX_nzd).1 y hy).symm)⟩
  have hr : LinearMap.range (LinearMap.lsmul (PowerSeries k) (PowerSeries k) PowerSeries.X) =
      Ideal.span {(PowerSeries.X : PowerSeries k)} := by
    ext x; simp [Ideal.mem_span_singleton', mul_comm]
  refine ⟨hX_nzd, by simp [hlen], ?_⟩
  rw [Module.herbrandQuotient_def, hr, hlen, Module.length_eq_zero_iff.mpr hker_sub]; simp

end IsLocalRing

/-! ### 3. Principal Cycles, Unconditional Curve Degree Vanishing, and Witnesses -/

namespace AlgebraicGeometry.Chow

open TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry (InvertibleSheaf
  isFinite_fromNormalization_fromSpecStalk_genericPoint_iff
  isRegular_normalization_fromSpecStalk_genericPoint
  topologicalKrullDim_eq_toNat_trdeg_functionField
  coheight_add_height_eq_topologicalKrullDim projectiveLine)
open TauCeti.AlgebraicGeometry.AlgebraicCycle (div div_apply div_mul div_inv div_one)

universe u

section PrincipalCycle

variable (k : Type u) [Field k] {W : Scheme.{u}} [IsIntegral W] [W.Over (Spec (.of k))]
  [LocallyOfFiniteType (W ↘ Spec (.of k))]

/-- On an integral scheme `W` of dimension `d + 1` locally of finite type over `Spec k`, the
principal cycle `div(r)` is supported in dimension `d`. -/
theorem div_mem_cyclesOfDimension {d : ℤ}
    (hW : genericPoint W ∈ pointsOfDimension W (d + 1)) (r : W.functionFieldˣ) :
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
    div r ∈ cyclesOfDimension W d := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  obtain ⟨n, hn_ht, hn_eq⟩ := mem_pointsOfDimension.mp hW
  have hdim : topologicalKrullDim W = n := by
    have h0 : Order.coheight (genericPoint W) = 0 :=
      Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
    simpa [h0, hn_ht] using (coheight_add_height_eq_topologicalKrullDim k (genericPoint W)).symm
  rw [mem_cyclesOfDimension_iff]
  intro x hx
  have hx1 : Order.coheight x = 1 := by
    by_contra hne
    rw [Function.mem_support, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply] at hx
    exact hx (W.ord_eq_zero_of_coheight_neq_one hne _)
  rw [show d = (n : ℤ) - 1 by omega]
  exact (coheight_eq_one_iff_mem_pointsOfDimension k hdim).mp hx1

/-- The principal `d`-cycle `div(r) ∈ Z_d(W)` on an integral scheme `W` of dimension `d + 1`
locally of finite type over `Spec k`. -/
@[expose] noncomputable def principalCycle {d : ℤ}
    (hW : genericPoint W ∈ pointsOfDimension W (d + 1)) (r : W.functionFieldˣ) :
    cyclesOfDimension W d :=
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  ⟨div r, div_mem_cyclesOfDimension k hW r⟩

/-- The underlying algebraic cycle of `principalCycle k hW r` is `AlgebraicCycle.div r`. -/
theorem coe_principalCycle {d : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (d + 1))
    (r : W.functionFieldˣ) :
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
    (principalCycle k hW r : AlgebraicCycle W ℤ) = div r := rfl

/-- Evaluating `principalCycle k hW r` at `x : W` gives `W.ord r x`. -/
theorem principalCycle_apply {d : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (d + 1))
    (r : W.functionFieldˣ) (x : W) :
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
    (principalCycle k hW r : AlgebraicCycle W ℤ) x = W.ord (r : W.functionField) x := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  exact div_apply r x

/-- `principalCycle` sends products of rational functions to sums of cycles. -/
@[simp]
theorem principalCycle_mul {d : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (d + 1))
    (r s : W.functionFieldˣ) :
    principalCycle k hW (r * s) = principalCycle k hW r + principalCycle k hW s := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  exact Subtype.ext (div_mul r s)

/-- `principalCycle` sends inverses of rational functions to negated cycles. -/
@[simp]
theorem principalCycle_inv {d : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (d + 1))
    (r : W.functionFieldˣ) : principalCycle k hW r⁻¹ = -principalCycle k hW r := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  exact Subtype.ext (div_inv r)

/-- The principal cycle of `1` vanishes. -/
@[simp]
theorem principalCycle_one {d : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (d + 1)) :
    principalCycle k hW 1 = 0 := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  exact Subtype.ext div_one

/-- Every principal cycle `principalCycle k hW r` lies in `RatEquiv W d`. -/
theorem principalCycle_mem_ratEquiv {d : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (d + 1))
    (r : W.functionFieldˣ) :
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
    principalCycle k hW r ∈ RatEquiv W d := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  exact mem_ratEquiv_of_coe_eq_map_div (𝟙 W) hW r
    (by rw [coe_principalCycle, AlgebraicCycle.map_id])

/-- Bundled homomorphism `Additive K(W)ˣ →+ Z_d(W)` sending a nonzero rational function to its
principal cycle. -/
@[expose] noncomputable def principalCycleHom {d : ℤ}
    (hW : genericPoint W ∈ pointsOfDimension W (d + 1)) :
    Additive W.functionFieldˣ →+ cyclesOfDimension W d where
  toFun r := principalCycle k hW (Additive.toMul r)
  map_zero' := principalCycle_one k hW
  map_add' _ _ := principalCycle_mul k hW _ _

/-- Evaluating `principalCycleHom` on `Additive.ofMul r` gives `principalCycle k hW r`. -/
@[simp]
theorem principalCycleHom_apply {d : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (d + 1))
    (r : W.functionFieldˣ) :
    principalCycleHom k hW (Additive.ofMul r) = principalCycle k hW r := rfl

end PrincipalCycle

section UnconditionalCurveDegree

/-- The generic point of any curve `C` over a field `K` has dimension `1`. -/
theorem genericPoint_mem_pointsOfDimension_one_of_isCurveOver (K : Type u) [Field K]
    (C : Scheme.{u}) [C.Over (Spec (.of K))] [C.IsCurveOver K] :
    genericPoint C ∈ pointsOfDimension C (0 + 1) := by
  simpa using (mem_pointsOfDimension_iff_eq_genericPoint K
    (n := 1) (by simpa using Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) K)).mpr rfl

/-- **Unconditional proper curve degree vanishing.** On *any* proper integral curve `C` over a
field `K` (`[C.IsCurveOver K]`, without regularity or `H¹` finiteness assumptions), the principal
zero-cycle `div(r)` of every nonzero rational function `r : C.functionFieldˣ` has degree zero,
proved by lifting to the finite regular normalization `Cn ⟶ C`. -/
theorem cyclesDegree_div_eq_zero_of_isCurveOver (K : Type u) [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] [C.IsCurveOver K] (r : C.functionFieldˣ) :
    have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
    cyclesDegree K C
      (principalCycle K (genericPoint_mem_pointsOfDimension_one_of_isCurveOver K C) r) = 0 := by
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  set ι : Spec C.functionField ⟶ C := C.fromSpecStalk (genericPoint C)
  set Cn : Scheme.{u} := ι.normalization; set ν : Cn ⟶ C := ι.fromNormalization
  have hfin : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_iff.mpr fun U hU _ ↦ by
      let φ := ((C ↘ Spec (.of K)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
      let _ : Algebra K Γ(C, U) := φ.toAlgebra
      have : Algebra.FiniteType K Γ(C, U) :=
        (C ↘ Spec (.of K)).finiteType_ΓSpecIso_inv_comp_appLE hU
      have : TauCeti.Ring.IsUniversallyJapanese K := TauCeti.Ring.IsUniversallyJapanese.of_field K
      have : TauCeti.Ring.IsNagata Γ(C, U) :=
        TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType K Γ(C, U)
      infer_instance
  let _ : Cn.Over (Spec (.of K)) := ⟨ν ≫ (C ↘ Spec (.of K))⟩
  have : ν.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsProper (Cn ↘ Spec (.of K)) := inferInstanceAs (IsProper (ν ≫ (C ↘ Spec (.of K))))
  have hsurj : Surjective ν := ⟨fun y ↦
    (genericPoint_specializes y).mem_closed ν.isClosedMap.isClosed_range
      ⟨ι.toNormalization (genericPoint (Spec C.functionField)), by
        rw [← Scheme.Hom.comp_apply, ι.toNormalization_fromNormalization,
          ι.genericPoint_eq_of_isDominant]⟩⟩
  have hι_iso : IsIso ι.functionFieldMap := by
    let p0 : Spec C.functionField := IsLocalRing.closedPoint (C.functionField : Type u)
    have hη_eq : genericPoint (Spec C.functionField) = p0 := Subsingleton.elim _ _
    have hsp : ∀ {x y : Spec C.functionField} (h : x = y),
        IsIso ((Spec C.functionField).presheaf.stalkSpecializes (specializes_of_eq h)) := by
      rintro x _ rfl; simp only [TopCat.Presheaf.stalkSpecializes_refl]; infer_instance
    have : IsIso ((Spec C.functionField).presheaf.stalkSpecializes (specializes_of_eq hη_eq)) :=
      hsp hη_eq
    have h1 : Spec.map ι.functionFieldMap =
        Spec.map ((stalkClosedPointIso C.functionField).inv ≫
          (Spec C.functionField).presheaf.stalkSpecializes (specializes_of_eq hη_eq)) := by
      rw [Spec.map_comp, Spec_stalkClosedPointIso]
      have hspec :
          Spec.map ((Spec C.functionField).presheaf.stalkSpecializes (specializes_of_eq hη_eq)) ≫
            (Spec C.functionField).fromSpecStalk p0 =
          (Spec C.functionField).fromSpecStalk (genericPoint (Spec C.functionField)) :=
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hη_eq)
      rw [show (Spec C.functionField).fromSpecStalk (IsLocalRing.closedPoint C.functionField) =
          (Spec C.functionField).fromSpecStalk p0 from rfl, hspec]
      exact (cancel_mono ι).mp (Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk ι)
    rw [Spec.map_inj] at h1; rw [h1]; exact inferInstance
  have hν_bij : Function.Bijective ν.functionFieldMap.hom := by
    have hcomp_cat : ν.functionFieldMap ≫ ι.toNormalization.functionFieldMap = ι.functionFieldMap :=
      (Scheme.Hom.eq_functionFieldMap_iff ι _).mpr (by
        rw [Spec.map_comp_assoc, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
          Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc,
          ι.toNormalization_fromNormalization])
    refine ⟨ν.functionFieldMap.hom.injective, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso ι.functionFieldMap).2
      (ι.toNormalization.functionFieldMap.hom y)
    exact ⟨x, ι.toNormalization.functionFieldMap.hom.injective (by
      have hcomp := congrArg CommRingCat.Hom.hom hcomp_cat
      rw [CommRingCat.hom_comp] at hcomp; rw [← RingHom.comp_apply, hcomp, hx])⟩
  have hdim_Cn : topologicalKrullDim Cn = 1 := by
    let eK : C.functionField ≃ₐ[K] Cn.functionField :=
      AlgEquiv.ofBijective (ν.functionFieldAlgHom K)
        ((funext (ν.functionFieldAlgHom_apply K) : _ = _).symm ▸ hν_bij)
    rw [topologicalKrullDim_eq_toNat_trdeg_functionField K, ← eK.trdeg_eq,
      ← topologicalKrullDim_eq_toNat_trdeg_functionField K,
      Scheme.IsCurveOver.topologicalKrullDim_eq_one K]
  have : Cn.IsCurveOver K := ⟨hdim_Cn⟩
  have : IsNoetherian Cn := Scheme.IsCurveOver.isNoetherian K Cn
  have : TauCeti.AlgebraicGeometry.IsRegular Cn :=
    isRegular_normalization_fromSpecStalk_genericPoint
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) K).le
  have : (InvertibleSheaf.trivial Cn).obj.IsFiniteType := by
    rw [InvertibleSheaf.trivial_obj]; infer_instance
  have : FiniteDimensional K
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (InvertibleSheaf.trivial Cn).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K _ 1
  let rn : Cn.functionFieldˣ := Units.map ν.functionFieldMap.hom.toMonoidHom r
  have hnorm : ν.functionFieldNorm rn = r := by
    let _ : Algebra C.functionField Cn.functionField := ν.functionFieldMap.hom.toAlgebra
    have hrank : Module.finrank C.functionField Cn.functionField = 1 := by
      rw [← (AlgEquiv.ofBijective (Algebra.ofId _ _) hν_bij).toLinearEquiv.finrank_eq,
        Module.finrank_self]
    ext; rw [Scheme.Hom.coe_functionFieldNorm, Units.coe_map]
    change Algebra.norm C.functionField
      (algebraMap C.functionField Cn.functionField (r : C.functionField)) = _
    rw [Algebra.norm_algebraMap, hrank, pow_one]
  have hmap : cyclesMap K ν
      (principalCycle K (genericPoint_mem_pointsOfDimension_one_of_isCurveOver K Cn) rn) =
      principalCycle K (genericPoint_mem_pointsOfDimension_one_of_isCurveOver K C) r :=
    Subtype.ext <| by
      rw [coe_cyclesMap, coe_principalCycle, coe_principalCycle,
        Scheme.Hom.map_height_div_eq_div_functionFieldNorm K ν rn, hnorm]
  dsimp only
  rw [← hmap, cyclesDegree_cyclesMap]
  exact cyclesDegree_eq_zero_of_mem_ratEquiv K Cn hdim_Cn
    (principalCycle_mem_ratEquiv K (genericPoint_mem_pointsOfDimension_one_of_isCurveOver K Cn) rn)

/-- **Concrete witness on `ℙ¹_k`.** For any field `k`, the coordinate function `X ∈ k(ℙ¹_k)ˣ` is a
non-constant rational function whose principal zero-cycle lies in `RatEquiv` and has degree `0`. -/
theorem cyclesDegree_principalCycle_projectiveLine_witness (k : Type u) [Field k] :
    let P := projectiveLine k
    have : IsNoetherian P := Scheme.IsCurveOver.isNoetherian k P
    ∃ r : P.functionFieldˣ, r ≠ 1 ∧
      principalCycle k (genericPoint_mem_pointsOfDimension_one_of_isCurveOver k P) r ∈
        RatEquiv P 0 ∧
      cyclesDegree k P
        (principalCycle k (genericPoint_mem_pointsOfDimension_one_of_isCurveOver k P) r) = 0 := by
  intro P _
  have hx0 : (projectiveLine.functionFieldEquiv k).symm RatFunc.X ≠ 0 := by simp [RatFunc.X_ne_zero]
  refine ⟨Units.mk0 _ hx0, ?_, principalCycle_mem_ratEquiv k _ _,
    cyclesDegree_div_eq_zero_of_isCurveOver k P _⟩
  intro h1
  have h1' := congrArg (fun u : P.functionFieldˣ ↦
    projectiveLine.functionFieldEquiv k (u : P.functionField)) h1
  simp only [Units.val_mk0, AlgEquiv.apply_symm_apply, Units.val_one, map_one] at h1'
  exact RatFunc.transcendental_X (h1' ▸ isAlgebraic_one)

end UnconditionalCurveDegree

end AlgebraicGeometry.Chow
