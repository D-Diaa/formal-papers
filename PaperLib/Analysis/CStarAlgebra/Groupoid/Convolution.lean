module

public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import PaperLib.Topology.ContinuousMap.Cocompact.Density
public import PaperLib.Topology.EtaleGroupoid.OpenBisection
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Topology.SeparatedMap

/-!
# Convolution ⋆-Algebra of a Locally Compact Hausdorff Étale Groupoid

This module constructs the convolution complex ⋆-algebra `CStarAlgebra.GroupoidConvolution C` of
compactly supported continuous complex-valued functions $C_c(G)$ on a locally compact Hausdorff
étale topological groupoid $G = \mathrm{Quiver.Total}\ C$, establishes the diagonal embedding of
$C_c(G^{(0)})$, develops Renault's $I$-norm, and proves `StarAlgebra.IsCStarBounded`.

In `TauCeti.IsTopologicalGroupoid`, an arrow `a : Quiver.Total C` runs from `a.left` to `a.right`
and `a.comp b h` traverses `a` then `b`, so $(f * g)(\gamma) = \sum_{\alpha.\mathrm{right} =
\gamma.\mathrm{right}} f(\alpha)\, g(\gamma \circ \alpha^{-1}) = \sum_{\beta.\mathrm{left} =
\gamma.\mathrm{left}} f(\beta^{-1} \circ \gamma)\, g(\beta)$ and $(f^*)(\gamma) =
\overline{f(\gamma^{-1})}$.

## Main declarations

* `CStarAlgebra.isDiscrete_sourceFiber`, `CStarAlgebra.isDiscrete_targetFiber`,
  `CStarAlgebra.finite_sourceFiber_inter_isCompact`,
  `CStarAlgebra.finite_targetFiber_inter_isCompact`,
  `CStarAlgebra.exists_isOpenBisection_partitionOfUnity`,
  `CStarAlgebra.exists_sum_isOpenBisection_cc`,
  `CStarAlgebra.IsCompact.mulArrows`: fiber finiteness, partitions of unity, and arrow-product
  compactness.
* `CStarAlgebra.GroupoidConvolution`, `GroupoidConvolution.diagConvHom`,
  `GroupoidConvolution.exists_sum_isOpenBisection`, `GroupoidConvolution.sourceL1Norm`,
  `GroupoidConvolution.targetL1Norm`, `GroupoidConvolution.iNorm`,
  `GroupoidConvolution.cstarSeminorm_le_sqrt_mul`, `GroupoidConvolution.cstarSeminorm_le_iNorm`,
  `GroupoidConvolution.instIsCStarBounded`, `GroupoidConvolution.discreteBool_convolution_witness`.
-/

@[expose] public section

open CategoryTheory Filter Set Topology
open scoped CompactlySupported ZeroAtInfty WithCStarModule InnerProductSpace

open TauCeti TopologicalGroupoid

namespace CStarAlgebra

section ArrowAlgebra
variable {C : Type*} [Category C] [IsGroupoid C]
private noncomputable def fiberInvEquiv (x : C) :
    {a : Quiver.Total C // a.left = x} ≃ {a : Quiver.Total C // a.right = x} where
  toFun a := ⟨⟨a.1.right, a.1.left, inv a.1.hom⟩, a.2⟩
  invFun b := ⟨⟨b.1.right, b.1.left, inv b.1.hom⟩, b.2⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext (by simp)
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext (by simp)
private theorem zeroAtInfty_norm_le {X : Type*} [TopologicalSpace X] {f : C₀(X, ℂ)} {r : ℝ}
    (hr : 0 ≤ r) : ‖f‖ ≤ r ↔ ∀ x : X, ‖f x‖ ≤ r := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hr]; rfl
private theorem finite_support_finset_sum {α ι M : Type*} [AddCommMonoid M] (s : Finset ι)
    {F : α → ι → M} (hF : ∀ i ∈ s, Function.HasFiniteSupport fun a ↦ F a i) :
    Function.HasFiniteSupport fun a ↦ ∑ i ∈ s, F a i := by
  classical induction s using Finset.induction_on with
  | empty => simp [Function.HasFiniteSupport]
  | insert i s hi ih =>
    exact ((hF i (Finset.mem_insert_self i s)).union
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))).subset fun a ha ↦ by
      rw [Function.mem_support, Finset.sum_insert hi] at ha
      exact Function.support_add (fun a ↦ F a i) (fun a ↦ ∑ j ∈ s, F a j) ha
end ArrowAlgebra

/-! ### Object topology, fiber finiteness, bisection homeomorphisms, and partitions of unity -/
section FibersAndBisections
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)]
/-- In a topological groupoid with Hausdorff arrow space, the object space is Hausdorff. -/
theorem t2Space_of_isTopologicalGroupoid [IsTopologicalGroupoid C] [T2Space (Quiver.Total C)] :
    T2Space C := (IsTopologicalGroupoid.isEmbedding_unit C).t2Space
/-- In an étale groupoid, the unit map `x ↦ ⟨x, x, 𝟙 x⟩` is an open embedding. -/
theorem isOpenEmbedding_unit [IsEtaleGroupoid C] :
    IsOpenEmbedding (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  ⟨IsTopologicalGroupoid.isEmbedding_unit C, isOpen_unitSet⟩
/-- In a topological groupoid with Hausdorff arrow space, the unit map is a closed embedding. -/
theorem isClosedEmbedding_unit [IsTopologicalGroupoid C] [T2Space (Quiver.Total C)] :
    IsClosedEmbedding (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  ⟨IsTopologicalGroupoid.isEmbedding_unit C, isClosed_unitSet⟩
/-- In an étale groupoid with locally compact arrow space, the object space is locally compact. -/
theorem locallyCompactSpace_of_isEtaleGroupoid [IsEtaleGroupoid C]
    [LocallyCompactSpace (Quiver.Total C)] : LocallyCompactSpace C :=
  (isOpenEmbedding_unit (C := C)).locallyCompactSpace
/-- In an étale groupoid, every source fiber is discrete. -/
theorem isDiscrete_sourceFiber [IsEtaleGroupoid C] (x : C) :
    IsDiscrete (Quiver.Total.left ⁻¹' ({x} : Set C)) :=
  IsEtaleGroupoid.isLocalHomeomorph_source.isLocallyInjective.isDiscrete_preimage_singleton x
/-- In an étale groupoid, every target fiber is discrete. -/
theorem isDiscrete_targetFiber [IsEtaleGroupoid C] (x : C) :
    IsDiscrete (Quiver.Total.right ⁻¹' ({x} : Set C)) :=
  (IsEtaleGroupoid.isLocalHomeomorph_target (C := C)).isLocallyInjective
    |>.isDiscrete_preimage_singleton x
/-- In a Hausdorff topological groupoid, every source fiber is closed. -/
theorem isClosed_sourceFiber [IsTopologicalGroupoid C] [T2Space (Quiver.Total C)] (x : C) :
    IsClosed (Quiver.Total.left ⁻¹' ({x} : Set C)) :=
  have := t2Space_of_isTopologicalGroupoid (C := C)
  isClosed_singleton.preimage IsTopologicalGroupoid.continuous_source
/-- In a Hausdorff topological groupoid, every target fiber is closed. -/
theorem isClosed_targetFiber [IsTopologicalGroupoid C] [T2Space (Quiver.Total C)] (x : C) :
    IsClosed (Quiver.Total.right ⁻¹' ({x} : Set C)) :=
  have := t2Space_of_isTopologicalGroupoid (C := C)
  isClosed_singleton.preimage IsTopologicalGroupoid.continuous_target
/-- In a Hausdorff étale groupoid, every source fiber meets every compact set finitely. -/
theorem finite_sourceFiber_inter_isCompact [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    {K : Set (Quiver.Total C)} (hK : IsCompact K) (x : C) :
    (Quiver.Total.left ⁻¹' ({x} : Set C) ∩ K).Finite :=
  IsEtaleGroupoid.isLocalHomeomorph_source.isLocallyInjective.finite_preimage_singleton_inter
    (hK.inter_left (isClosed_sourceFiber x))
/-- In a Hausdorff étale groupoid, every target fiber meets every compact set finitely. -/
theorem finite_targetFiber_inter_isCompact [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    {K : Set (Quiver.Total C)} (hK : IsCompact K) (x : C) :
    (Quiver.Total.right ⁻¹' ({x} : Set C) ∩ K).Finite :=
  (IsEtaleGroupoid.isLocalHomeomorph_target (C := C)).isLocallyInjective
    |>.finite_preimage_singleton_inter (hK.inter_left (isClosed_targetFiber x))
/-- A compactly supported function on a Hausdorff étale groupoid has finite source-fiber support. -/
theorem finite_support_sourceFiber [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    {E : Type*} [Zero E] {f : Quiver.Total C → E} (hf : HasCompactSupport f) (x : C) :
    (Function.support fun a : {a : Quiver.Total C // a.left = x} ↦ f a.1).Finite :=
  ((finite_sourceFiber_inter_isCompact hf x).preimage Subtype.val_injective.injOn).subset
    fun a ha ↦ ⟨a.2, subset_tsupport f ha⟩
/-- A compactly supported function on a Hausdorff étale groupoid has finite target-fiber support. -/
theorem finite_support_targetFiber [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    {E : Type*} [Zero E] {f : Quiver.Total C → E} (hf : HasCompactSupport f) (x : C) :
    (Function.support fun a : {a : Quiver.Total C // a.right = x} ↦ f a.1).Finite :=
  ((finite_targetFiber_inter_isCompact hf x).preimage Subtype.val_injective.injOn).subset
    fun a ha ↦ ⟨a.2, subset_tsupport f ha⟩
/-- In a Hausdorff topological groupoid, `mulArrows K₁ K₂` is compact for compact `K₁, K₂`. -/
theorem IsCompact.mulArrows [IsTopologicalGroupoid C] [T2Space (Quiver.Total C)]
    {K₁ K₂ : Set (Quiver.Total C)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    IsCompact (TopologicalGroupoid.mulArrows K₁ K₂) := by
  have := t2Space_of_isTopologicalGroupoid (C := C)
  let P := {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left}
  have hP : IsClosed {p : Quiver.Total C × Quiver.Total C | p.1.right = p.2.left} :=
    isClosed_eq (IsTopologicalGroupoid.continuous_target.comp continuous_fst)
      (IsTopologicalGroupoid.continuous_source.comp continuous_snd)
  rw [show TopologicalGroupoid.mulArrows K₁ K₂ = (fun p : P ↦ p.1.1.comp p.1.2 p.2) ''
      ((Subtype.val : P → Quiver.Total C × Quiver.Total C) ⁻¹' (K₁ ×ˢ K₂)) from by
    ext c; exact ⟨fun ⟨a, ha, b, hb, h, hc⟩ ↦ ⟨⟨(a, b), h⟩, ⟨ha, hb⟩, hc⟩,
      fun ⟨⟨⟨a, b⟩, h⟩, ⟨ha, hb⟩, hc⟩ ↦ ⟨a, ha, b, hb, h, hc⟩⟩]
  exact (hP.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (hK₁.prod hK₂)).image
    IsTopologicalGroupoid.continuous_comp
end FibersAndBisections

section FibersAndBisections

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)]

/-- Every compact set `K ⊆ Quiver.Total C` admits a finite compactly supported continuous partition
of unity subordinate to open bisections. -/
theorem exists_isOpenBisection_partitionOfUnity [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] {K : Set (Quiver.Total C)} (hK : IsCompact K) :
    ∃ (n : ℕ) (B : Fin n → Set (Quiver.Total C)) (φ : Fin n → C_c(Quiver.Total C, ℝ)),
      (∀ i, IsOpenBisection (B i)) ∧ (∀ i, tsupport (φ i : Quiver.Total C → ℝ) ⊆ B i) ∧
        Set.EqOn (∑ i, (φ i : Quiver.Total C → ℝ)) 1 K ∧ ∀ i a, φ i a ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hcov : ∀ a : Quiver.Total C, ∃ U : Set (Quiver.Total C), IsOpenBisection U ∧ a ∈ U :=
    fun a ↦ by obtain ⟨U, hU, haU, _⟩ := exists_isOpenBisection_mem_subset isOpen_univ (mem_univ a)
               exact ⟨U, hU, haU⟩
  choose U hU_bis haU using hcov
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun a ↦ (hU_bis a).1) fun a _ ↦
    mem_iUnion.mpr ⟨a, haU a⟩
  let e : Fin s.card ≃ s := s.equivFin.symm
  obtain ⟨ψ, hψ_sub, hψ_sum, hψ_Icc, hψ_comp⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun i ↦ (hU_bis (e i).1).1) hK fun a ha ↦ by
      obtain ⟨b, hbs, hab⟩ := mem_iUnion₂.mp (hs ha)
      exact mem_iUnion.mpr ⟨e.symm ⟨b, hbs⟩, by simpa using hab⟩
  exact ⟨s.card, fun i ↦ U (e i).1, fun i ↦ ⟨ψ i, hψ_comp i⟩, fun i ↦ hU_bis (e i).1, hψ_sub,
    fun a ha ↦ by simpa only [Finset.sum_apply, CompactlySupportedContinuousMap.coe_mk]
      using hψ_sum ha, hψ_Icc⟩
end FibersAndBisections

/-! ### Pushing bisection-supported functions to `C_c(C, ℂ)` -/
section BisectionPushforward
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
private noncomputable def pushLeftOfBisection {B : Set (Quiver.Total C)} (hB : IsOpenBisection B)
    (f : C_c(Quiver.Total C, ℂ)) (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) : C_c(C, ℂ) :=
  have := t2Space_of_isTopologicalGroupoid (C := C)
  let U := Quiver.Total.left '' B; let K := Quiver.Total.left '' tsupport (f : Quiver.Total C → ℂ)
  let g : U → ℂ := fun x ↦ f (hB.sourceHomeomorph.symm x).1
  have hK : IsCompact K := f.hasCompactSupport.image IsTopologicalGroupoid.continuous_source
  have hsupp : ∀ x : U, x.1 ∉ K → g x = 0 := fun x hxK ↦ by
    by_contra hne; exact hxK ⟨_, subset_tsupport _ hne, hB.sourceHomeomorph_symm_left x⟩
  ⟨⟨fun x ↦ by classical exact if hx : x ∈ U then g ⟨x, hx⟩ else 0, by
      classical
      rw [continuous_iff_continuousAt]; intro x
      by_cases hxU : x ∈ U
      · exact (continuousOn_iff_continuous_domRestrict.mpr
          (((map_continuous f).comp (continuous_subtype_val.comp
            hB.sourceHomeomorph.symm.continuous)).congr fun y ↦ by
              change g y = if hx : y.1 ∈ U then g ⟨y.1, hx⟩ else 0
              rw [dite_eq_left y.2])).continuousAt
          ((IsEtaleGroupoid.isOpenMap_source B hB.1).mem_nhds hxU)
      · exact continuousAt_const.congr (Filter.EventuallyEq.symm <| by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun h ↦ hxU (Set.image_mono hfB h))]
            with y hy
          split_ifs with hyU
          · exact hsupp ⟨y, hyU⟩ hy
          · rfl)⟩,
    hK.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ by
      classical
      by_contra hxK; apply hx
      change (if hxU : x ∈ U then g ⟨x, hxU⟩ else 0) = 0
      split_ifs with hxU
      · exact hsupp ⟨x, hxU⟩ hxK
      · rfl) hK.isClosed)⟩
private theorem pushLeftOfBisection_apply_of_mem {B : Set (Quiver.Total C)} (hB : IsOpenBisection B)
    (f : C_c(Quiver.Total C, ℂ)) (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B)
    {a : Quiver.Total C} (ha : a ∈ B) : pushLeftOfBisection hB f hfB a.left = f a := by
  classical
  have hx : a.left ∈ Quiver.Total.left '' B := ⟨a, ha, rfl⟩
  change (if h : a.left ∈ Quiver.Total.left '' B then
    f (hB.sourceHomeomorph.symm ⟨a.left, h⟩).1 else 0) = f a
  rw [dite_eq_left hx, hB.sourceHomeomorph_symm_eq ha hx]
private theorem pushLeftOfBisection_apply_of_notMem {B : Set (Quiver.Total C)}
    (hB : IsOpenBisection B) (f : C_c(Quiver.Total C, ℂ))
    (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) {x : C} (hx : x ∉ Quiver.Total.left '' B) :
    pushLeftOfBisection hB f hfB x = 0 := by
  classical
  change (if h : x ∈ Quiver.Total.left '' B then
    f (hB.sourceHomeomorph.symm ⟨x, h⟩).1 else 0) = 0
  rw [dite_eq_right hx]
end BisectionPushforward

/-! ### The `GroupoidConvolution` wrapper type and linear structure -/
/-- The convolution ⋆-algebra `C_c(G)` of compactly supported continuous complex-valued functions
on `Quiver.Total C`, separated from `C_c(Quiver.Total C, ℂ)` to avoid ring typeclass diamonds. -/
structure GroupoidConvolution (C : Type*) [Quiver C] [TopologicalSpace (Quiver.Total C)] where
  /-- The underlying compactly supported continuous function on `Quiver.Total C`. -/
  toCompactlySupported : C_c(Quiver.Total C, ℂ)

namespace GroupoidConvolution

section LinearStructure
variable {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
/-- Wrap a compactly supported continuous function as an element of `GroupoidConvolution C`. -/
def ofCompactlySupported (f : C_c(Quiver.Total C, ℂ)) : GroupoidConvolution C := ⟨f⟩
instance instFunLike : FunLike (GroupoidConvolution C) (Quiver.Total C) ℂ where
  coe f := f.toCompactlySupported
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h
instance instCompactlySupportedContinuousMapClass :
    CompactlySupportedContinuousMapClass (GroupoidConvolution C) (Quiver.Total C) ℂ where
  map_continuous f := map_continuous f.toCompactlySupported
  hasCompactSupport f := f.toCompactlySupported.hasCompactSupport
@[ext] theorem ext {f g : GroupoidConvolution C} (h : ∀ a : Quiver.Total C, f a = g a) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem toCompactlySupported_ofCompactlySupported (f : C_c(Quiver.Total C, ℂ)) :
    (ofCompactlySupported f).toCompactlySupported = f := rfl
@[simp, grind =] theorem ofCompactlySupported_toCompactlySupported (f : GroupoidConvolution C) :
    ofCompactlySupported f.toCompactlySupported = f := rfl
@[simp, grind =] theorem ofCompactlySupported_apply (f : C_c(Quiver.Total C, ℂ))
    (a : Quiver.Total C) : ofCompactlySupported f a = f a := rfl
@[simp, grind =] theorem toCompactlySupported_apply (f : GroupoidConvolution C)
    (a : Quiver.Total C) : f.toCompactlySupported a = f a := rfl
protected theorem continuous (f : GroupoidConvolution C) : Continuous f := map_continuous f
protected theorem hasCompactSupport (f : GroupoidConvolution C) : HasCompactSupport f :=
  f.toCompactlySupported.hasCompactSupport
/-- View an element of `GroupoidConvolution C` as a function in `C₀(Quiver.Total C, ℂ)`. -/
noncomputable def toZeroAtInfty (f : GroupoidConvolution C) : C₀(Quiver.Total C, ℂ) :=
  f.toCompactlySupported.toZeroAtInfty
theorem toZeroAtInfty_def (f : GroupoidConvolution C) :
    f.toZeroAtInfty = f.toCompactlySupported.toZeroAtInfty := rfl
@[simp, grind =] theorem toZeroAtInfty_apply (f : GroupoidConvolution C) (a : Quiver.Total C) :
    f.toZeroAtInfty a = f a := rfl
theorem norm_apply_le_norm_toZeroAtInfty (f : GroupoidConvolution C) (a : Quiver.Total C) :
    ‖f a‖ ≤ ‖f.toZeroAtInfty‖ := f.toZeroAtInfty.toBCF.norm_coe_le_norm a
noncomputable instance instZero : Zero (GroupoidConvolution C) := ⟨⟨0⟩⟩
noncomputable instance instInhabited : Inhabited (GroupoidConvolution C) := ⟨0⟩
noncomputable instance instAdd : Add (GroupoidConvolution C) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩
noncomputable instance instNeg : Neg (GroupoidConvolution C) := ⟨fun f ↦ ⟨-f.1⟩⟩
noncomputable instance instSub : Sub (GroupoidConvolution C) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩
noncomputable instance instSMulComplex : SMul ℂ (GroupoidConvolution C) := ⟨fun c f ↦ ⟨c • f.1⟩⟩
@[simp, grind =] theorem zero_apply (a : Quiver.Total C) : (0 : GroupoidConvolution C) a = 0 := rfl
@[simp, grind =] theorem add_apply (f g : GroupoidConvolution C) (a : Quiver.Total C) :
    (f + g) a = f a + g a := rfl
@[simp, grind =] theorem neg_apply (f : GroupoidConvolution C) (a : Quiver.Total C) :
    (-f) a = -f a := rfl
@[simp, grind =] theorem sub_apply (f g : GroupoidConvolution C) (a : Quiver.Total C) :
    (f - g) a = f a - g a := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : GroupoidConvolution C) (a : Quiver.Total C) :
    (c • f) a = c * f a := rfl
noncomputable instance instAddCommGroup : AddCommGroup (GroupoidConvolution C) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc ..
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm ..
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg ..
noncomputable instance instModuleComplex : Module ℂ (GroupoidConvolution C) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc ..
  smul_zero c := ext fun _ ↦ mul_zero c
  smul_add _ _ _ := ext fun _ ↦ mul_add ..
  add_smul _ _ _ := ext fun _ ↦ add_mul ..
  zero_smul _ := ext fun _ ↦ zero_mul _
@[simp, grind =] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → GroupoidConvolution C)
    (a : Quiver.Total C) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]
/-- The `ℂ`-linear equivalence between `GroupoidConvolution C` and `C_c(Quiver.Total C, ℂ)`. -/
noncomputable def toCompactlySupportedLinearEquiv :
    GroupoidConvolution C ≃ₗ[ℂ] C_c(Quiver.Total C, ℂ) :=
  ⟨⟨⟨toCompactlySupported, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, ofCompactlySupported,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem toCompactlySupportedLinearEquiv_apply (f : GroupoidConvolution C) :
    toCompactlySupportedLinearEquiv f = f.toCompactlySupported := rfl
@[simp, grind =] theorem toCompactlySupportedLinearEquiv_symm_apply (f : C_c(Quiver.Total C, ℂ)) :
    toCompactlySupportedLinearEquiv.symm f = ofCompactlySupported f := rfl
end LinearStructure
section BisectionDecomp
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]
/-- Partition-of-unity decomposition of `GroupoidConvolution C` into open-bisection pieces. -/
theorem exists_partitionOfUnity_isOpenBisection (f : GroupoidConvolution C) :
    ∃ (n : ℕ) (B : Fin n → Set (Quiver.Total C)) (φ : Fin n → C_c(Quiver.Total C, ℝ))
      (fs : Fin n → GroupoidConvolution C),
      (∀ i, IsOpenBisection (B i)) ∧ (∀ i, tsupport (φ i : Quiver.Total C → ℝ) ⊆ B i) ∧
        (∀ i a, φ i a ∈ Set.Icc (0 : ℝ) 1) ∧
        Set.EqOn (∑ i, (φ i : Quiver.Total C → ℝ)) 1 (tsupport (f : Quiver.Total C → ℂ)) ∧
        (∀ i a, fs i a = (φ i a : ℂ) * f a) ∧
        (∀ i, tsupport (fs i : Quiver.Total C → ℂ) ⊆ B i) ∧ ∑ i, fs i = f := by
  obtain ⟨n, B, φ, hB, hφ_sub, hφ_sum, hφ_Icc⟩ :=
    exists_isOpenBisection_partitionOfUnity (C := C) f.hasCompactSupport
  let fs : Fin n → GroupoidConvolution C := fun i ↦
    ⟨⟨⟨fun a ↦ (φ i a : ℂ) * f a,
        (Complex.continuous_ofReal.comp (map_continuous (φ i))).mul f.continuous⟩,
      f.hasCompactSupport.mul_left⟩⟩
  refine ⟨n, B, φ, fs, hB, hφ_sub, hφ_Icc, hφ_sum, fun _ _ ↦ rfl,
    fun i ↦ (closure_mono fun a ha ↦ by
      rw [Function.mem_support] at ha ⊢
      exact fun h0 ↦ ha (by change (φ i a : ℂ) * f a = 0; simp [h0])).trans (hφ_sub i),
    ext fun a ↦ ?_⟩
  rw [show (∑ i : Fin n, fs i) a = (↑(∑ i : Fin n, φ i a) : ℂ) * f a by
    rw [sum_apply, Complex.ofReal_sum, Finset.sum_mul]; rfl]
  by_cases ha : f a = 0
  · simp [ha]
  · have h1 := hφ_sum (subset_tsupport _ ha)
    simp only [Finset.sum_apply, Pi.one_apply] at h1; rw [h1, Complex.ofReal_one, one_mul]
/-- Every element of `GroupoidConvolution C` is a finite sum of open-bisection pieces. -/
theorem exists_sum_isOpenBisection (f : GroupoidConvolution C) :
    ∃ (n : ℕ) (B : Fin n → Set (Quiver.Total C)) (fs : Fin n → GroupoidConvolution C),
      (∀ i, IsOpenBisection (B i)) ∧
        (∀ i, tsupport (fs i : Quiver.Total C → ℂ) ⊆ B i) ∧ ∑ i, fs i = f :=
  let ⟨n, B, _, fs, hB, _, _, _, _, hfs_sub, hfs_sum⟩ := exists_partitionOfUnity_isOpenBisection f
  ⟨n, B, fs, hB, hfs_sub, hfs_sum⟩
end BisectionDecomp

end GroupoidConvolution

/-- Every `f : C_c(Quiver.Total C, ℂ)` on a locally compact Hausdorff étale groupoid is a finite
sum of compactly supported continuous functions supported in open bisections. -/
theorem exists_sum_isOpenBisection_cc {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] (f : C_c(Quiver.Total C, ℂ)) :
    ∃ (n : ℕ) (B : Fin n → Set (Quiver.Total C)) (fs : Fin n → C_c(Quiver.Total C, ℂ)),
      (∀ i, IsOpenBisection (B i)) ∧
        (∀ i, tsupport (fs i : Quiver.Total C → ℂ) ⊆ B i) ∧ ∑ i, fs i = f := by
  obtain ⟨n, B, fs, hB, hsub, hsum⟩ :=
    GroupoidConvolution.exists_sum_isOpenBisection (GroupoidConvolution.ofCompactlySupported f)
  exact ⟨n, B, fun i ↦ (fs i).toCompactlySupported, hB, hsub,
    CompactlySupportedContinuousMap.ext fun a ↦ by
      simpa [CompactlySupportedContinuousMap.sum_apply] using DFunLike.congr_fun hsum a⟩

namespace GroupoidConvolution

/-! ### Involution on `GroupoidConvolution C` -/
section Involution
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
/-- Involution `(star f) γ = star (f ⟨γ.right, γ.left, inv γ.hom⟩)` on `GroupoidConvolution C`. -/
noncomputable instance instStar : Star (GroupoidConvolution C) where
  star f := ⟨⟨⟨fun γ ↦ star (f ⟨γ.right, γ.left, inv γ.hom⟩),
      continuous_star.comp (f.continuous.comp IsTopologicalGroupoid.continuous_inverse)⟩, by
    let e := IsTopologicalGroupoid.inverseHomeomorph C
    refine (f.hasCompactSupport.image e.continuous).of_isClosed_subset isClosed_closure ?_
    have heq : Function.support (fun γ : Quiver.Total C ↦ star (f ⟨γ.right, γ.left, inv γ.hom⟩)) =
        e ⁻¹' Function.support (f : Quiver.Total C → ℂ) := by ext γ; simp [Function.mem_support, e]
    rw [tsupport, heq, ← e.preimage_closure]
    exact fun γ hγ ↦ ⟨e γ, hγ, by simp [e]⟩⟩⟩
@[simp, grind =] theorem star_apply (f : GroupoidConvolution C) (γ : Quiver.Total C) :
    (star f) γ = star (f ⟨γ.right, γ.left, inv γ.hom⟩) := rfl
noncomputable instance instInvolutiveStar : InvolutiveStar (GroupoidConvolution C) where
  star_involutive f := ext fun γ ↦ by cases γ; simp only [star_apply, IsIso.inv_inv, star_star]
noncomputable instance instStarAddMonoid : StarAddMonoid (GroupoidConvolution C) where
  star_add _ _ := ext fun _ ↦ by simp only [star_apply, add_apply, star_add]
noncomputable instance instStarModule : StarModule ℂ (GroupoidConvolution C) where
  star_smul _ _ := ext fun _ ↦ by simp only [star_apply, smul_apply, star_mul']
/-- The topological support of `star f` is the pointwise arrow inverse of `tsupport f`. -/
theorem tsupport_star (f : GroupoidConvolution C) :
    tsupport ((star f : GroupoidConvolution C) : Quiver.Total C → ℂ) =
      invArrows (tsupport (f : Quiver.Total C → ℂ)) := by
  let e := IsTopologicalGroupoid.inverseHomeomorph C
  have hsup : Function.support ((star f : GroupoidConvolution C) : Quiver.Total C → ℂ) =
      e ⁻¹' Function.support (f : Quiver.Total C → ℂ) := by ext γ; simp [Function.mem_support, e]
  rw [tsupport, hsup, ← e.preimage_closure]; ext γ; simp [mem_invArrows_iff, e, tsupport]
/-- If `f` is supported in `A`, then `star f` is supported in `invArrows A`. -/
theorem tsupport_star_subset_invArrows {f : GroupoidConvolution C} {A : Set (Quiver.Total C)}
    (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A) :
    tsupport ((star f : GroupoidConvolution C) : Quiver.Total C → ℂ) ⊆ invArrows A :=
  (tsupport_star f).le.trans (invArrows_mono hfA)
end Involution

/-! ### Convolution product and `*-algebra` structure -/
section ConvFun
variable {C : Type*} [Category C] [IsGroupoid C]
/-- Raw pointwise convolution function on `Quiver.Total C` summed over the target fiber. -/
noncomputable def convFun (f g : Quiver.Total C → ℂ) (γ : Quiver.Total C) : ℂ :=
  ∑ᶠ α : {α : Quiver.Total C // α.right = γ.right},
    f α.1 * g (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm)
theorem convFun_def (f g : Quiver.Total C → ℂ) (γ : Quiver.Total C) :
    convFun f g γ =
      ∑ᶠ α : {α : Quiver.Total C // α.right = γ.right},
        f α.1 * g (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm) := rfl
private noncomputable def targetFiberEquivSourceFiber (γ : Quiver.Total C) :
    {α : Quiver.Total C // α.right = γ.right} ≃ {β : Quiver.Total C // β.left = γ.left} where
  toFun α := ⟨γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm, Quiver.Total.comp_left _ _ _⟩
  invFun β := ⟨(⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp γ β.2,
    Quiver.Total.comp_right _ _ _⟩
  left_inv := fun ⟨⟨u, v, m⟩, h⟩ ↦ Subtype.ext <| by
    rcases γ with ⟨w, z, n⟩; dsimp only at h ⊢; subst h
    have hc : (⟨w, v, n⟩ : Quiver.Total C).comp ⟨v, u, inv m⟩ rfl = ⟨w, u, n ≫ inv m⟩ := by
      rw [Quiver.Total.comp_def]; simp
    exact (Quiver.Total.comp_congr
      (congrArg (fun c : Quiver.Total C ↦ (⟨c.right, c.left, inv c.hom⟩ : Quiver.Total C)) hc)
      rfl _ rfl).trans (by rw [Quiver.Total.comp_def]; simp)
  right_inv := fun ⟨⟨u, v, m⟩, h⟩ ↦ Subtype.ext <| by
    rcases γ with ⟨w, z, n⟩; dsimp only at h ⊢; subst h
    have hc : (⟨v, u, inv m⟩ : Quiver.Total C).comp ⟨u, z, n⟩ rfl = ⟨v, z, inv m ≫ n⟩ := by
      rw [Quiver.Total.comp_def]; simp
    exact (Quiver.Total.comp_congr rfl
      (congrArg (fun c : Quiver.Total C ↦ (⟨c.right, c.left, inv c.hom⟩ : Quiver.Total C)) hc)
      _ rfl).trans (by rw [Quiver.Total.comp_def]; simp)
/-- Equivalent source-fiber formula for `convFun`. -/
theorem convFun_eq_source_finsum (f g : Quiver.Total C → ℂ) (γ : Quiver.Total C) :
    convFun f g γ =
      ∑ᶠ β : {β : Quiver.Total C // β.left = γ.left},
        f ((⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp γ β.2) * g β.1 := by
  rw [convFun_def]
  let e := targetFiberEquivSourceFiber γ
  have hterm : (fun α : {α : Quiver.Total C // α.right = γ.right} ↦
      f α.1 * g (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm)) =
    (fun β : {β : Quiver.Total C // β.left = γ.left} ↦
      f ((⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp γ β.2) * g β.1) ∘ e :=
    funext fun α ↦ by
      change f α.1 * g (e α).1 = f (e.symm (e α)).1 * g (e α).1; rw [e.symm_apply_apply]
  rw [hterm]
  exact finsum_comp_equiv e (f := fun β : {β : Quiver.Total C // β.left = γ.left} ↦
    f ((⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp γ β.2) * g β.1)
variable [TopologicalSpace (Quiver.Total C)]
private theorem support_convFun_subset_mulArrows (f g : Quiver.Total C → ℂ) :
    Function.support (convFun f g) ⊆ TopologicalGroupoid.mulArrows (tsupport g) (tsupport f) := by
  intro γ hγ; rw [Function.mem_support, convFun_def] at hγ; by_contra hnot; apply hγ
  refine finsum_eq_zero_of_forall_eq_zero fun α ↦ ?_
  by_contra hne; rw [mul_eq_zero, not_or] at hne
  exact hnot ⟨_, subset_tsupport g hne.2, α.1, subset_tsupport f hne.1,
    Quiver.Total.comp_right _ _ _, by
      rcases α with ⟨⟨_, _, _⟩, h⟩; cases γ; dsimp only at h; subst h; simp [Quiver.Total.comp_def]⟩
private theorem convFun_comp_of_isBisection {A : Set (Quiver.Total C)} (hA : IsBisection A)
    (f g : GroupoidConvolution C) (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A)
    {a b : Quiver.Total C} (ha : a ∈ A) (h : b.right = a.left) :
    convFun f g (b.comp a h) = f a * g b := by
  rw [convFun_def, finsum_eq_single _
    (⟨a, (Quiver.Total.comp_right b a h).symm⟩ :
      {α : Quiver.Total C // α.right = (b.comp a h).right}) fun α hα ↦ by
    by_contra hne; rw [mul_eq_zero, not_or] at hne
    exact hα (Subtype.ext (hA.2 (hfA (subset_tsupport _ hne.1)) ha
      (α.2.trans (Quiver.Total.comp_right b a h))))]
  congr 2; cases a; cases b; dsimp only at h; subst h; simp [Quiver.Total.comp_def]
end ConvFun
section ConvolutionProduct
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
private theorem finite_support_convFun_target {f g : Quiver.Total C → ℂ} (hf : HasCompactSupport f)
    (γ : Quiver.Total C) :
    (Function.support fun α : {α : Quiver.Total C // α.right = γ.right} ↦
      f α.1 * g (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm)).Finite :=
  (finite_support_targetFiber hf γ.right).subset fun _ hα ↦ (mul_ne_zero_iff.mp hα).1
private theorem finite_support_convFun_source {f g : Quiver.Total C → ℂ} (hg : HasCompactSupport g)
    (γ : Quiver.Total C) :
    (Function.support fun β : {β : Quiver.Total C // β.left = γ.left} ↦
      f ((⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp γ β.2) * g β.1).Finite :=
  (finite_support_sourceFiber hg γ.left).subset fun _ hβ ↦ (mul_ne_zero_iff.mp hβ).2
private theorem hasCompactSupport_convFun {f g : Quiver.Total C → ℂ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) : HasCompactSupport (convFun f g) :=
  (IsCompact.mulArrows hg hf).of_isClosed_subset isClosed_closure
    (closure_minimal (support_convFun_subset_mulArrows f g) (IsCompact.mulArrows hg hf).isClosed)
private theorem convFun_add_left {f₁ f₂ g : Quiver.Total C → ℂ}
    (hf₁ : HasCompactSupport f₁) (hf₂ : HasCompactSupport f₂) (γ : Quiver.Total C) :
    convFun (f₁ + f₂) g γ = convFun f₁ g γ + convFun f₂ g γ := by
  simp only [convFun_def, Pi.add_apply, add_mul]
  exact finsum_add_distrib (finite_support_convFun_target hf₁ γ)
    (finite_support_convFun_target hf₂ γ)
private theorem convFun_add_right {f g₁ g₂ : Quiver.Total C → ℂ}
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) (γ : Quiver.Total C) :
    convFun f (g₁ + g₂) γ = convFun f g₁ γ + convFun f g₂ γ := by
  simp only [convFun_eq_source_finsum, Pi.add_apply, mul_add]
  exact finsum_add_distrib (finite_support_convFun_source hg₁ γ)
    (finite_support_convFun_source hg₂ γ)
private theorem convFun_sum_left {ι : Type*} (s : Finset ι) (f : ι → GroupoidConvolution C)
    (g : GroupoidConvolution C) (γ : Quiver.Total C) :
    convFun (∑ i ∈ s, f i : GroupoidConvolution C) g γ = ∑ i ∈ s, convFun (f i) g γ := by
  classical induction s using Finset.induction_on with
  | empty => simp [convFun_def]
  | insert i s hi ih =>
    rw [show ((∑ j ∈ insert i s, f j : GroupoidConvolution C) : Quiver.Total C → ℂ) =
        (f i : Quiver.Total C → ℂ) + (∑ j ∈ s, f j : GroupoidConvolution C) from
      funext fun _ ↦ by simp [Finset.sum_insert hi],
      convFun_add_left (f i).hasCompactSupport (∑ j ∈ s, f j).hasCompactSupport,
      Finset.sum_insert hi, ih]
private theorem convFun_sum_right {ι : Type*} (s : Finset ι) (f : GroupoidConvolution C)
    (g : ι → GroupoidConvolution C) (γ : Quiver.Total C) :
    convFun f (∑ i ∈ s, g i : GroupoidConvolution C) γ = ∑ i ∈ s, convFun f (g i) γ := by
  classical induction s using Finset.induction_on with
  | empty => simp [convFun_def]
  | insert i s hi ih =>
    rw [show ((∑ j ∈ insert i s, g j : GroupoidConvolution C) : Quiver.Total C → ℂ) =
        (g i : Quiver.Total C → ℂ) + (∑ j ∈ s, g j : GroupoidConvolution C) from
      funext fun _ ↦ by simp [Finset.sum_insert hi],
      convFun_add_right (g i).hasCompactSupport (∑ j ∈ s, g j).hasCompactSupport,
      Finset.sum_insert hi, ih]
private theorem continuous_convFun_of_isOpenBisection {A B : Set (Quiver.Total C)}
    (hA : IsOpenBisection A) (hB : IsOpenBisection B) (f g : GroupoidConvolution C)
    (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A)
    (hgB : tsupport (g : Quiver.Total C → ℂ) ⊆ B) : Continuous (convFun f g) := by
  rw [continuous_iff_continuousAt]; intro γ
  have hK : IsCompact (TopologicalGroupoid.mulArrows (tsupport (g : Quiver.Total C → ℂ))
      (tsupport (f : Quiver.Total C → ℂ))) :=
    IsCompact.mulArrows g.hasCompactSupport f.hasCompactSupport
  by_cases hγK : γ ∈ TopologicalGroupoid.mulArrows (tsupport (g : Quiver.Total C → ℂ))
      (tsupport (f : Quiver.Total C → ℂ))
  · have hL : ∀ c ∈ TopologicalGroupoid.mulArrows B A, c.left ∈ Quiver.Total.left '' B := by
      rintro c ⟨b, hb, a, -, h, rfl⟩; exact ⟨b, hb, (Quiver.Total.comp_left b a h).symm⟩
    have hR : ∀ c ∈ TopologicalGroupoid.mulArrows B A, c.right ∈ Quiver.Total.right '' A := by
      rintro c ⟨b, -, a, ha, h, rfl⟩; exact ⟨a, ha, (Quiver.Total.comp_right b a h).symm⟩
    have hcontOn : ContinuousOn (convFun f g) (TopologicalGroupoid.mulArrows B A) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun c : TopologicalGroupoid.mulArrows B A ↦
          f (hA.targetHomeomorph.symm ⟨c.1.right, hR c.1 c.2⟩).1) :=
        f.continuous.comp (continuous_subtype_val.comp (hA.targetHomeomorph.symm.continuous.comp
          ((IsTopologicalGroupoid.continuous_target.comp continuous_subtype_val).subtype_mk _)))
      have h2 : Continuous (fun c : TopologicalGroupoid.mulArrows B A ↦
          g (hB.sourceHomeomorph.symm ⟨c.1.left, hL c.1 c.2⟩).1) :=
        g.continuous.comp (continuous_subtype_val.comp (hB.sourceHomeomorph.symm.continuous.comp
          ((IsTopologicalGroupoid.continuous_source.comp continuous_subtype_val).subtype_mk _)))
      refine (h1.mul h2).congr fun c ↦ ?_
      obtain ⟨b, hb, a, ha, hba, hc⟩ := c.2
      simp only [Set.domRestrict_apply, Pi.mul_apply]
      rw [hA.2.2 (hA.targetHomeomorph.symm _).2 ha ((hA.targetHomeomorph_symm_right _).trans
          ((congrArg Quiver.Total.right hc.symm).trans (Quiver.Total.comp_right b a hba))),
        hB.2.1 (hB.sourceHomeomorph.symm _).2 hb ((hB.sourceHomeomorph_symm_left _).trans
          ((congrArg Quiver.Total.left hc.symm).trans (Quiver.Total.comp_left b a hba))),
        ← hc, convFun_comp_of_isBisection hA.2 f g hfA ha hba]
    exact hcontOn.continuousAt ((hB.mulArrows hA).1.mem_nhds (mulArrows_mono hgB hfA hγK))
  · exact continuousAt_const.congr (Filter.EventuallyEq.symm <| by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hγK] with c hc
      by_contra hne; exact hc (support_convFun_subset_mulArrows f g hne))
variable [LocallyCompactSpace (Quiver.Total C)]
private theorem continuous_convFun (f g : GroupoidConvolution C) : Continuous (convFun f g) := by
  obtain ⟨n, A, fs, hA, hfs_sub, hfs_sum⟩ := exists_sum_isOpenBisection f
  obtain ⟨m, B, gs, hB, hgs_sub, hgs_sum⟩ := exists_sum_isOpenBisection g
  rw [show convFun f g = fun γ ↦ ∑ i : Fin n, ∑ j : Fin m, convFun (fs i) (gs j) γ from
    funext fun γ ↦ by
      rw [← hfs_sum, convFun_sum_left]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hgs_sum, convFun_sum_right]]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_convFun_of_isOpenBisection (hA i) (hB j) (fs i) (gs j) (hfs_sub i) (hgs_sub j)
/-- Groupoid convolution multiplication on `GroupoidConvolution C`. -/
noncomputable instance instMul : Mul (GroupoidConvolution C) where
  mul f g :=
    ⟨⟨⟨convFun f g, by exact continuous_convFun f g⟩,
      by exact hasCompactSupport_convFun f.hasCompactSupport g.hasCompactSupport⟩⟩
/-- Pointwise evaluation of `(f * g) γ` over the target fiber of `γ`. -/
@[simp, grind =] theorem mul_apply (f g : GroupoidConvolution C) (γ : Quiver.Total C) :
    (f * g) γ =
      ∑ᶠ α : {α : Quiver.Total C // α.right = γ.right},
        f α.1 * g (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm) := rfl
/-- Equivalent evaluation of `(f * g) γ` over the source fiber of `γ`. -/
theorem mul_apply_source (f g : GroupoidConvolution C) (γ : Quiver.Total C) :
    (f * g) γ =
      ∑ᶠ β : {β : Quiver.Total C // β.left = γ.left},
        f ((⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp γ β.2) * g β.1 :=
  convFun_eq_source_finsum f g γ
/-- The topological support of `f * g` is contained in `mulArrows (tsupport g) (tsupport f)`. -/
theorem tsupport_mul_subset_mulArrows (f g : GroupoidConvolution C) :
    tsupport ((f * g : GroupoidConvolution C) : Quiver.Total C → ℂ) ⊆
      TopologicalGroupoid.mulArrows (tsupport (g : Quiver.Total C → ℂ))
        (tsupport (f : Quiver.Total C → ℂ)) :=
  closure_minimal (support_convFun_subset_mulArrows f g)
    (IsCompact.mulArrows g.hasCompactSupport f.hasCompactSupport).isClosed
/-- If `f` is supported in `A` and `g` in `B`, then `(f * g) γ = 0` outside `mulArrows B A`. -/
theorem mul_apply_of_notMem_mulArrows {A B : Set (Quiver.Total C)} {f g : GroupoidConvolution C}
    (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A) (hgB : tsupport (g : Quiver.Total C → ℂ) ⊆ B)
    {γ : Quiver.Total C} (hγ : γ ∉ TopologicalGroupoid.mulArrows B A) : (f * g) γ = 0 := by
  by_contra hne
  exact hγ (mulArrows_mono hgB hfA (tsupport_mul_subset_mulArrows f g (subset_tsupport _ hne)))
/-- On bisection-supported functions, `(f * g) (b.comp a h) = f a * g b`. -/
theorem mul_apply_comp_of_isBisection {A : Set (Quiver.Total C)} (hA : IsBisection A)
    {f g : GroupoidConvolution C} (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A)
    {a b : Quiver.Total C} (ha : a ∈ A) (h : b.right = a.left) :
    (f * g) (b.comp a h) = f a * g b :=
  convFun_comp_of_isBisection hA f g hfA ha h
private theorem mul_assoc_of_isBisection {A B D : Set (Quiver.Total C)}
    (hA : IsBisection A) (hB : IsBisection B) (f g h : GroupoidConvolution C)
    (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A) (hgB : tsupport (g : Quiver.Total C → ℂ) ⊆ B)
    (hhD : tsupport (h : Quiver.Total C → ℂ) ⊆ D) : f * g * h = f * (g * h) := by
  have hfg : tsupport ((f * g : GroupoidConvolution C) : Quiver.Total C → ℂ) ⊆
      mulArrows B A := (tsupport_mul_subset_mulArrows f g).trans (mulArrows_mono hgB hfA)
  have hgh : tsupport ((g * h : GroupoidConvolution C) : Quiver.Total C → ℂ) ⊆
      mulArrows D B := (tsupport_mul_subset_mulArrows g h).trans (mulArrows_mono hhD hgB)
  ext γ
  by_cases hγ : γ ∈ TopologicalGroupoid.mulArrows D (TopologicalGroupoid.mulArrows B A)
  · obtain ⟨d, hd, ba, ⟨b, hb, a, ha, hba, rfl⟩, hdb, rfl⟩ := hγ
    have hdb' : d.right = b.left := by simpa using hdb
    have hassoc : d.comp (b.comp a hba) hdb = (d.comp b hdb').comp a (by simpa using hba) := by
      cases d; cases b; cases a; dsimp only at hdb' hba; subst hdb' hba
      simp [Quiver.Total.comp_def]
    rw [mul_apply_comp_of_isBisection (hB.mulArrows hA) hfg (comp_mem_mulArrows hb ha hba) hdb,
      mul_apply_comp_of_isBisection hA hfA ha hba, hassoc,
      mul_apply_comp_of_isBisection hA hfA ha (by simpa using hba),
      mul_apply_comp_of_isBisection hB hgB hb hdb', mul_assoc]
  · rw [mul_apply_of_notMem_mulArrows hfg hhD hγ,
      mul_apply_of_notMem_mulArrows hfA hgh (by rwa [mulArrows_assoc])]
private theorem mul_assoc_conv (f g h : GroupoidConvolution C) : f * g * h = f * (g * h) := by
  obtain ⟨n₁, A, fs, hA, hfs, rfl⟩ := exists_sum_isOpenBisection f
  obtain ⟨n₂, B, gs, hB, hgs, rfl⟩ := exists_sum_isOpenBisection g
  obtain ⟨n₃, D, hs, -, hhs, rfl⟩ := exists_sum_isOpenBisection h
  have hL : ∀ {n : ℕ} (u : Fin n → GroupoidConvolution C) (v : GroupoidConvolution C),
      (∑ i, u i) * v = ∑ i, u i * v :=
    fun u v ↦ ext fun γ ↦ by rw [sum_apply]; exact convFun_sum_left Finset.univ u v γ
  have hR : ∀ {n : ℕ} (u : GroupoidConvolution C) (v : Fin n → GroupoidConvolution C),
      u * (∑ i, v i) = ∑ i, u * v i :=
    fun u v ↦ ext fun γ ↦ by rw [sum_apply]; exact convFun_sum_right Finset.univ u v γ
  rw [hL, hL, hL]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hR (fs i) gs, hL, hL gs, hR (fs i)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hR, hR, hR]; exact Finset.sum_congr rfl fun k _ ↦
    mul_assoc_of_isBisection (hA i).2 (hB j).2 (fs i) (gs j) (hs k) (hfs i) (hgs j) (hhs k)
/-- `GroupoidConvolution C` is a non-unital ring under pointwise addition and convolution. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (GroupoidConvolution C) where
  left_distrib _ g h := by
    exact ext fun γ ↦ convFun_add_right g.hasCompactSupport h.hasCompactSupport γ
  right_distrib f g _ := by
    exact ext fun γ ↦ convFun_add_left f.hasCompactSupport g.hasCompactSupport γ
  zero_mul _ := ext fun _ ↦ by simp [mul_apply]
  mul_zero _ := ext fun _ ↦ by simp [mul_apply]
  mul_assoc := by exact mul_assoc_conv
/-- `GroupoidConvolution C` is a ⋆-ring: `star (f * g) = star g * star f`. -/
noncomputable instance instStarRing : StarRing (GroupoidConvolution C) where
  star_add := star_add
  star_mul f g := ext fun γ ↦ by
    rw [star_apply, mul_apply, mul_apply_source]
    let e := (fiberInvEquiv γ.left).symm
    change (starRingEnd ℂ).toAddMonoidHom _ = _
    rw [AddMonoidHom.map_finsum (starRingEnd ℂ).toAddMonoidHom
      (finite_support_convFun_target (g := g) f.hasCompactSupport ⟨γ.right, γ.left, inv γ.hom⟩)]
    change (∑ᶠ α : {α : Quiver.Total C // α.right = γ.left},
        star (f α.1 * g ((⟨γ.right, γ.left, inv γ.hom⟩ : Quiver.Total C).comp
          ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm))) = _
    rw [show (fun α : {α : Quiver.Total C // α.right = γ.left} ↦
          star (f α.1 * g ((⟨γ.right, γ.left, inv γ.hom⟩ : Quiver.Total C).comp
            ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm))) =
        (fun β : {β : Quiver.Total C // β.left = γ.left} ↦
          (star g) ((⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp γ β.2) *
            (star f) β.1) ∘ e from funext fun ⟨⟨u, v, m⟩, hα⟩ ↦ by
      simp only [Function.comp_apply, star_mul, star_apply, e, fiberInvEquiv, Equiv.coe_fn_symm_mk]
      congr 2
      · refine congrArg g ?_; rcases γ with ⟨w, z, n⟩; dsimp only at hα; subst hα
        rw [Quiver.Total.comp_def (a := ⟨u, v, inv (inv m)⟩), Quiver.Total.comp_def]; simp
      · simp]
    exact finsum_comp_equiv e (f := fun β : {β : Quiver.Total C // β.left = γ.left} ↦
      (star g) ((⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp γ β.2) * (star f) β.1)
noncomputable instance instIsScalarTower :
    IsScalarTower ℂ (GroupoidConvolution C) (GroupoidConvolution C) where
  smul_assoc c f g := ext fun γ ↦ by
    simp only [smul_eq_mul, mul_apply, smul_apply, mul_assoc]
    exact (mul_finsum (fun α : {α : Quiver.Total C // α.right = γ.right} ↦
      f α.1 * g (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm)) c).symm
noncomputable instance instSMulCommClass :
    SMulCommClass ℂ (GroupoidConvolution C) (GroupoidConvolution C) where
  smul_comm c f g := ext fun γ ↦ by
    simp only [smul_eq_mul, mul_apply, smul_apply]
    rw [show (fun α : {α : Quiver.Total C // α.right = γ.right} ↦
        f α.1 * (c * g (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm))) =
      fun α ↦ c * (f α.1 * g (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm)) from
      funext fun _ ↦ by ring]
    exact mul_finsum (fun α : {α : Quiver.Total C // α.right = γ.right} ↦
      f α.1 * g (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm)) c
/-- Evaluation of `(star f * f)` at a unit arrow `⟨x, x, 𝟙 x⟩` as the source-fiber `ℓ²`-sum. -/
theorem star_mul_self_apply_unit (f : GroupoidConvolution C) (x : C) :
    (star f * f) ⟨x, x, 𝟙 x⟩ =
      ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ((‖f a.1‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_apply_source]; refine finsum_congr fun ⟨⟨u, v, m⟩, ha⟩ ↦ ?_
  dsimp only at ha; subst ha
  rw [show (⟨v, u, inv m⟩ : Quiver.Total C).comp ⟨u, u, 𝟙 u⟩ rfl = ⟨v, u, inv m⟩ by
    simp [Quiver.Total.comp_def], star_apply]
  simp only [IsIso.inv_inv, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
/-- Evaluation of `(f * star f)` at a unit arrow `⟨y, y, 𝟙 y⟩` as the target-fiber `ℓ²`-sum. -/
theorem mul_star_self_apply_unit (f : GroupoidConvolution C) (y : C) :
    (f * star f) ⟨y, y, 𝟙 y⟩ =
      ∑ᶠ a : {a : Quiver.Total C // a.right = y}, ((‖f a.1‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_apply]; refine finsum_congr fun ⟨⟨u, v, m⟩, ha⟩ ↦ ?_
  dsimp only at ha; subst ha
  rw [show (⟨v, v, 𝟙 v⟩ : Quiver.Total C).comp ⟨v, u, inv m⟩ rfl = ⟨v, u, inv m⟩ by
    simp [Quiver.Total.comp_def], star_apply]
  simp only [IsIso.inv_inv, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
/-- If `f` is supported in a bisection `A`, then `star f * f` is supported in `unitSet C`. -/
theorem tsupport_star_mul_self_subset_unitSet {A : Set (Quiver.Total C)} (hA : IsBisection A)
    {f : GroupoidConvolution C} (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A) :
    tsupport ((star f * f : GroupoidConvolution C) : Quiver.Total C → ℂ) ⊆ unitSet C := by
  refine ((tsupport_mul_subset_mulArrows (star f) f).trans
    (mulArrows_mono hfA (tsupport_star_subset_invArrows hfA))).trans ?_
  rintro c ⟨b, hb, a, ha, hba, rfl⟩
  have heq : b = ⟨a.right, a.left, inv a.hom⟩ := hA.2 hb (mem_invArrows_iff.mp ha) hba
  refine ⟨b.left, ?_⟩
  cases a; cases b; dsimp only at heq hba; cases heq; simp [Quiver.Total.comp_def]
/-- If `f` is supported in a bisection `A`, then `f * star f` is supported in `unitSet C`. -/
theorem tsupport_mul_star_self_subset_unitSet {A : Set (Quiver.Total C)} (hA : IsBisection A)
    {f : GroupoidConvolution C} (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A) :
    tsupport ((f * star f : GroupoidConvolution C) : Quiver.Total C → ℂ) ⊆ unitSet C := by
  simpa only [star_star] using
    tsupport_star_mul_self_subset_unitSet hA.invArrows (tsupport_star_subset_invArrows hfA)
/-- For `f` supported in a bisection `A` and `a ∈ A`, `(star f * f)` at `a.left` is `‖f a‖ ^ 2`. -/
theorem star_mul_self_apply_unit_of_isBisection {A : Set (Quiver.Total C)} (hA : IsBisection A)
    {f : GroupoidConvolution C} (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A)
    {a : Quiver.Total C} (ha : a ∈ A) :
    (star f * f) ⟨a.left, a.left, 𝟙 a.left⟩ = ((‖f a‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_mul_self_apply_unit]
  exact finsum_eq_single _ (⟨a, rfl⟩ : {b : Quiver.Total C // b.left = a.left}) fun b hb ↦ by
    by_contra hne
    exact hb (Subtype.ext (hA.1 (hfA (subset_tsupport _ fun h0 ↦ hne (by simp [h0]))) ha b.2))
/-- For `f` supported in `A` and `x ∉ Quiver.Total.left '' A`, `(star f * f)` vanishes at `x`. -/
theorem star_mul_self_apply_unit_of_notMem_left_image {A : Set (Quiver.Total C)}
    {f : GroupoidConvolution C} (hfA : tsupport (f : Quiver.Total C → ℂ) ⊆ A)
    {x : C} (hx : x ∉ Quiver.Total.left '' A) : (star f * f) ⟨x, x, 𝟙 x⟩ = 0 := by
  rw [star_mul_self_apply_unit]
  exact finsum_eq_zero_of_forall_eq_zero fun b ↦ by
    by_contra hne; exact hx ⟨b.1, hfA (subset_tsupport _ fun h0 ↦ hne (by simp [h0])), b.2⟩

/-! ### Diagonal ⋆-homomorphism `C_c(C, ℂ) →⋆ₙₐ[ℂ] GroupoidConvolution C` -/
omit [LocallyCompactSpace (Quiver.Total C)] in
private theorem continuous_diagConvFun (h : C_c(C, ℂ)) :
    Continuous
      (fun a : Quiver.Total C ↦ by classical exact if a ∈ unitSet C then h a.left else 0) := by
  classical
  rw [continuous_iff_continuousAt]; intro a
  by_cases ha : a ∈ unitSet C
  · exact ((map_continuous h).comp IsTopologicalGroupoid.continuous_source).continuousAt.congr
      (Filter.EventuallyEq.symm <| by
        filter_upwards [isOpen_unitSet.mem_nhds ha] with b hb; exact ite_eq_left hb)
  · exact continuousAt_const.congr (Filter.EventuallyEq.symm <| by
      filter_upwards [isClosed_unitSet.isOpen_compl.mem_nhds ha] with b hb; exact ite_eq_right hb)
omit [LocallyCompactSpace (Quiver.Total C)] in
private theorem hasCompactSupport_diagConvFun (h : C_c(C, ℂ)) :
    HasCompactSupport
      (fun a : Quiver.Total C ↦ by classical exact if a ∈ unitSet C then h a.left else 0) := by
  have hK : IsCompact ((fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) '' tsupport (h : C → ℂ)) :=
    h.hasCompactSupport.image IsTopologicalGroupoid.continuous_unit
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal (fun a ha ↦ ?_) hK.isClosed)
  classical
  by_cases haU : a ∈ unitSet C
  · rw [mem_unitSet_iff] at haU
    exact ⟨a.left, subset_tsupport _ fun h0 ↦ ha (by
      change (if a ∈ unitSet C then h a.left else 0) = 0
      rw [ite_eq_left (mem_unitSet_iff.mpr haU), h0]), haU.symm⟩
  · exact absurd (by change (if a ∈ unitSet C then h a.left else 0) = 0; exact ite_eq_right haU) ha
private noncomputable def diagConvElem (h : C_c(C, ℂ)) : GroupoidConvolution C :=
  ⟨⟨⟨fun a ↦ by classical exact if a ∈ unitSet C then h a.left else 0,
      by exact continuous_diagConvFun h⟩, by exact hasCompactSupport_diagConvFun h⟩⟩
private theorem diagConvElem_mul_apply (h : C_c(C, ℂ)) (f : GroupoidConvolution C)
    (γ : Quiver.Total C) : (diagConvElem h * f) γ = h γ.right * f γ := by
  classical
  have hsupp : tsupport ((diagConvElem h : GroupoidConvolution C) : Quiver.Total C → ℂ) ⊆
      unitSet C := closure_minimal (fun _ ha ↦ by
    by_contra hnot; exact ha (ite_eq_right hnot)) isClosed_unitSet
  have hγ : γ.comp ⟨γ.right, γ.right, 𝟙 γ.right⟩ rfl = γ := by cases γ; simp [Quiver.Total.comp_def]
  rw [← hγ, mul_apply_comp_of_isBisection isBisection_unitSet hsupp (unit_mem_unitSet γ.right) rfl,
    hγ]
  change (if (⟨γ.right, γ.right, 𝟙 γ.right⟩ : Quiver.Total C) ∈ unitSet C then h γ.right else 0) *
    f γ = _
  rw [ite_eq_left (unit_mem_unitSet γ.right)]
variable (C) in
/-- The diagonal non-unital ⋆-algebra homomorphism `C_c(C, ℂ) →⋆ₙₐ[ℂ] GroupoidConvolution C`
extending a compactly supported function on objects by zero outside `unitSet C`. -/
noncomputable def diagConvHom : C_c(C, ℂ) →⋆ₙₐ[ℂ] GroupoidConvolution C where
  toFun h := ⟨⟨⟨fun a ↦ by classical exact if a ∈ unitSet C then h a.left else 0,
      by exact continuous_diagConvFun h⟩, by exact hasCompactSupport_diagConvFun h⟩⟩
  map_smul' c h := ext fun a ↦ by
    classical
    change (if a ∈ unitSet C then c * h a.left else 0) = c * if a ∈ unitSet C then h a.left else 0
    split_ifs <;> simp
  map_zero' := ext fun a ↦ by
    classical
    change (if a ∈ unitSet C then (0 : ℂ) else 0) = 0; split_ifs <;> rfl
  map_add' h₁ h₂ := ext fun a ↦ by
    classical
    change (if a ∈ unitSet C then h₁ a.left + h₂ a.left else 0) =
      (if a ∈ unitSet C then h₁ a.left else 0) + (if a ∈ unitSet C then h₂ a.left else 0)
    split_ifs <;> simp
  map_mul' h₁ h₂ := ext fun a ↦ by
    classical
    change (if a ∈ unitSet C then h₁ a.left * h₂ a.left else 0) =
      (diagConvElem h₁ * diagConvElem h₂) a
    rw [diagConvElem_mul_apply]
    change (if a ∈ unitSet C then h₁ a.left * h₂ a.left else 0) =
      h₁ a.right * if a ∈ unitSet C then h₂ a.left else 0
    split_ifs with ha
    · rw [congrArg Quiver.Total.right (mem_unitSet_iff.mp ha)]
    · simp
  map_star' h := ext fun a ↦ by
    classical
    change (if a ∈ unitSet C then star (h a.left) else 0) =
      star (if (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C) ∈ unitSet C then h a.right else 0)
    have hiff : (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C) ∈ unitSet C ↔ a ∈ unitSet C := by
      rw [← mem_invArrows_iff, invArrows_unitSet]
    by_cases ha : a ∈ unitSet C
    · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha),
        congrArg Quiver.Total.right (mem_unitSet_iff.mp ha)]
    · rw [ite_eq_right ha, ite_eq_right (mt hiff.mp ha), star_zero]
/-- Definitional characterization of `diagConvHom` at any arrow `a`. -/
theorem diagConvHom_def (h : C_c(C, ℂ)) (a : Quiver.Total C) :
    diagConvHom C h a = by classical exact if a ∈ unitSet C then h a.left else 0 := rfl
@[simp, grind =] theorem diagConvHom_apply_unit (h : C_c(C, ℂ)) (x : C) :
    diagConvHom C h ⟨x, x, 𝟙 x⟩ = h x := by
  classical
  rw [diagConvHom_def, ite_eq_left (unit_mem_unitSet x)]
@[simp] theorem diagConvHom_apply_of_notMem_unitSet (h : C_c(C, ℂ)) {a : Quiver.Total C}
    (ha : a ∉ unitSet C) : diagConvHom C h a = 0 := by
  classical
  rw [diagConvHom_def, ite_eq_right ha]
/-- The diagonal ⋆-homomorphism `diagConvHom C` is injective. -/
theorem diagConvHom_injective : Function.Injective (diagConvHom C) := fun _ _ heq ↦
  CompactlySupportedContinuousMap.ext fun x ↦ by
    simpa only [diagConvHom_apply_unit] using DFunLike.congr_fun heq ⟨x, x, 𝟙 x⟩
/-- The support of `diagConvHom C h` is contained in `unitSet C`. -/
theorem tsupport_diagConvHom_subset_unitSet (h : C_c(C, ℂ)) :
    tsupport ((diagConvHom C h : GroupoidConvolution C) : Quiver.Total C → ℂ) ⊆ unitSet C :=
  closure_minimal (fun _ ha ↦ by
    by_contra hnot; exact ha (diagConvHom_apply_of_notMem_unitSet h hnot)) isClosed_unitSet
/-- Left multiplication by `diagConvHom C h` multiplies pointwise by `h γ.right`. -/
theorem diagConvHom_mul_apply (h : C_c(C, ℂ)) (f : GroupoidConvolution C)
    (γ : Quiver.Total C) : (diagConvHom C h * f) γ = h γ.right * f γ :=
  diagConvElem_mul_apply h f γ
/-- Right multiplication by `diagConvHom C h` multiplies pointwise by `h γ.left`. -/
theorem mul_diagConvHom_apply (f : GroupoidConvolution C) (h : C_c(C, ℂ))
    (γ : Quiver.Total C) : (f * diagConvHom C h) γ = f γ * h γ.left := by
  have h2 := congrArg star (diagConvHom_mul_apply (star h) (star f) ⟨γ.right, γ.left, inv γ.hom⟩)
  have hinv : (⟨γ.left, γ.right, inv (inv γ.hom)⟩ : Quiver.Total C) = γ := by cases γ; simp
  rw [StarHomClass.map_star (diagConvHom C), ← star_mul, star_apply, hinv, star_mul', star_apply,
    hinv, CompactlySupportedContinuousMap.star_apply, mul_comm] at h2
  simpa only [star_star] using h2
/-- Every element of `GroupoidConvolution C` supported inside `unitSet C` lies in the range of
`diagConvHom C`. -/
theorem eq_diagConvHom_of_tsupport_subset_unitSet {f : GroupoidConvolution C}
    (hf : tsupport (f : Quiver.Total C → ℂ) ⊆ unitSet C) :
    ∃ h : C_c(C, ℂ), f = diagConvHom C h ∧ ∀ x : C, h x = f ⟨x, x, 𝟙 x⟩ := by
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have hK : IsCompact (Quiver.Total.left '' tsupport (f : Quiver.Total C → ℂ)) :=
    f.hasCompactSupport.image IsTopologicalGroupoid.continuous_source
  refine ⟨⟨⟨fun x ↦ f ⟨x, x, 𝟙 x⟩, f.continuous.comp IsTopologicalGroupoid.continuous_unit⟩,
      hK.of_isClosed_subset isClosed_closure (closure_minimal
        (fun x hx ↦ ⟨⟨x, x, 𝟙 x⟩, subset_tsupport _ hx, rfl⟩) hK.isClosed)⟩, ext fun a ↦ ?_,
    fun _ ↦ rfl⟩
  by_cases ha : a ∈ unitSet C
  · rw [mem_unitSet_iff] at ha; rw [ha, diagConvHom_apply_unit]; rfl
  · rw [diagConvHom_apply_of_notMem_unitSet _ ha]
    by_contra hne; exact ha (hf (subset_tsupport _ hne))
end ConvolutionProduct

/-! ### Renault's `I`-norm on `GroupoidConvolution C` -/
section SourceL1Def
variable {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
/-- The source-fiber `ℓ¹`-supremum `⨆ x : C, ∑ᶠ a : {a // a.left = x}, ‖f a‖`. -/
noncomputable def sourceL1Norm (f : GroupoidConvolution C) : ℝ :=
  ⨆ x : C, ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖f a.1‖
theorem sourceL1Norm_def (f : GroupoidConvolution C) :
    sourceL1Norm f = ⨆ x : C, ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖f a.1‖ := rfl
theorem sourceL1Norm_nonneg (f : GroupoidConvolution C) : 0 ≤ sourceL1Norm f :=
  Real.iSup_nonneg fun _ ↦ finsum_nonneg fun _ ↦ norm_nonneg _
@[simp] theorem sourceL1Norm_zero : sourceL1Norm (0 : GroupoidConvolution C) = 0 := by
  simp [sourceL1Norm_def]
theorem sourceL1Norm_smul (c : ℂ) (f : GroupoidConvolution C) :
    sourceL1Norm (c • f) = ‖c‖ * sourceL1Norm f := by
  rw [sourceL1Norm_def, sourceL1Norm_def, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr 1; funext x; simp only [smul_apply, norm_mul, ← mul_finsum]
private theorem finsum_sourceFiber_norm_le_of_isBisection {B : Set (Quiver.Total C)}
    (hB : IsBisection B) (f : GroupoidConvolution C)
    (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) (x : C) :
    ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖f a.1‖ ≤ ‖f.toZeroAtInfty‖ := by
  by_cases hx : ∃ a : {a : Quiver.Total C // a.left = x}, a.1 ∈ B
  · obtain ⟨a₀, ha₀⟩ := hx
    rw [finsum_eq_single _ a₀ fun a ha ↦ by
      by_contra hne; exact ha (Subtype.ext (hB.1 (hfB (subset_tsupport _ (by simpa using hne))) ha₀
        (a.2.trans a₀.2.symm)))]
    exact f.norm_apply_le_norm_toZeroAtInfty a₀.1
  · rw [finsum_eq_zero_of_forall_eq_zero fun a ↦ by
      by_contra hne; exact hx ⟨a, hfB (subset_tsupport _ (by simpa using hne))⟩]
    exact norm_nonneg _
end SourceL1Def
section INormDefs
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
/-- The target-fiber `ℓ¹`-supremum `sourceL1Norm (star f)`. -/
noncomputable def targetL1Norm (f : GroupoidConvolution C) : ℝ := sourceL1Norm (star f)
theorem targetL1Norm_def (f : GroupoidConvolution C) :
    targetL1Norm f = sourceL1Norm (star f) := rfl
/-- Renault's `I`-norm `max (sourceL1Norm f) (targetL1Norm f)` on `GroupoidConvolution C`. -/
noncomputable def iNorm (f : GroupoidConvolution C) : ℝ := max (sourceL1Norm f) (targetL1Norm f)
theorem iNorm_def (f : GroupoidConvolution C) :
    iNorm f = max (sourceL1Norm f) (targetL1Norm f) := rfl
theorem targetL1Norm_nonneg (f : GroupoidConvolution C) : 0 ≤ targetL1Norm f :=
  sourceL1Norm_nonneg (star f)
theorem iNorm_nonneg (f : GroupoidConvolution C) : 0 ≤ iNorm f :=
  le_max_of_le_left (sourceL1Norm_nonneg f)
@[simp] theorem targetL1Norm_zero : targetL1Norm (0 : GroupoidConvolution C) = 0 := by
  simp [targetL1Norm_def]
@[simp] theorem iNorm_zero : iNorm (0 : GroupoidConvolution C) = 0 := by simp [iNorm_def]
@[simp] theorem sourceL1Norm_star (f : GroupoidConvolution C) :
    sourceL1Norm (star f) = targetL1Norm f := rfl
@[simp] theorem targetL1Norm_star (f : GroupoidConvolution C) :
    targetL1Norm (star f) = sourceL1Norm f := by rw [targetL1Norm_def, star_star]
@[simp] theorem iNorm_star (f : GroupoidConvolution C) : iNorm (star f) = iNorm f := by
  rw [iNorm_def, sourceL1Norm_star, targetL1Norm_star, max_comm, iNorm_def]
private theorem finsum_star_sourceFiber_eq (f : GroupoidConvolution C) (y : C) :
    (∑ᶠ a : {a : Quiver.Total C // a.left = y}, ‖(star f) a.1‖) =
      ∑ᶠ b : {b : Quiver.Total C // b.right = y}, ‖f b.1‖ := by
  have hcomp : (fun a : {a : Quiver.Total C // a.left = y} ↦ ‖(star f) a.1‖) =
      (fun b : {b : Quiver.Total C // b.right = y} ↦ ‖f b.1‖) ∘ fiberInvEquiv y :=
    funext fun a ↦ by simp [star_apply, fiberInvEquiv]
  rw [hcomp]
  exact finsum_comp_equiv (fiberInvEquiv y)
    (f := fun b : {b : Quiver.Total C // b.right = y} ↦ ‖f b.1‖)
/-- Explicit target-fiber formula for `targetL1Norm f`. -/
theorem targetL1Norm_eq_iSup (f : GroupoidConvolution C) :
    targetL1Norm f = ⨆ y : C, ∑ᶠ a : {a : Quiver.Total C // a.right = y}, ‖f a.1‖ := by
  rw [targetL1Norm_def, sourceL1Norm_def]; congr 1; funext y; exact finsum_star_sourceFiber_eq f y
theorem targetL1Norm_smul (c : ℂ) (f : GroupoidConvolution C) :
    targetL1Norm (c • f) = ‖c‖ * targetL1Norm f := by
  rw [targetL1Norm_def, star_smul, sourceL1Norm_smul, norm_star, targetL1Norm_def]
theorem iNorm_smul (c : ℂ) (f : GroupoidConvolution C) : iNorm (c • f) = ‖c‖ * iNorm f := by
  rw [iNorm_def, sourceL1Norm_smul, targetL1Norm_smul, ← mul_max_of_nonneg _ _ (norm_nonneg c),
    iNorm_def]
end INormDefs
section INormBounds
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]
omit [LocallyCompactSpace (Quiver.Total C)] in
private theorem finite_support_sourceFiber_norm (f : GroupoidConvolution C) (x : C) :
    Function.HasFiniteSupport fun a : {a : Quiver.Total C // a.left = x} ↦ ‖f a.1‖ :=
  (finite_support_sourceFiber f.hasCompactSupport x).subset fun _ ha ↦ by
    simpa [Function.mem_support] using ha
/-- The source-fiber `ℓ¹`-sums of `f` are bounded above across all objects `x : C`. -/
theorem bddAbove_sourceFiber_l1 (f : GroupoidConvolution C) :
    BddAbove (Set.range fun x : C ↦ ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖f a.1‖) := by
  obtain ⟨n, B, fs, hB, hfs_sub, hfs_sum⟩ := exists_sum_isOpenBisection f
  refine ⟨∑ i : Fin n, ‖(fs i).toZeroAtInfty‖, ?_⟩; rintro _ ⟨x, rfl⟩
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Function.HasFiniteSupport fun a : {a : Quiver.Total C // a.left = x} ↦ ‖fs i a.1‖ :=
    fun i _ ↦ finite_support_sourceFiber_norm (fs i) x
  refine (finsum_le_finsum (finite_support_sourceFiber_norm f x)
    (finite_support_finset_sum Finset.univ hfin) fun a ↦ by
      rw [← hfs_sum, sum_apply]; exact norm_sum_le _ _).trans ?_
  rw [finsum_sum_comm (Finset.univ : Finset (Fin n))
    (fun (a : {a : Quiver.Total C // a.left = x}) (i : Fin n) ↦ ‖fs i a.1‖) hfin]
  exact Finset.sum_le_sum fun i _ ↦
    finsum_sourceFiber_norm_le_of_isBisection (hB i).2 (fs i) (hfs_sub i) x
/-- The target-fiber `ℓ¹`-sums of `f` are bounded above across all objects `y : C`. -/
theorem bddAbove_targetFiber_l1 (f : GroupoidConvolution C) :
    BddAbove (Set.range fun y : C ↦ ∑ᶠ a : {a : Quiver.Total C // a.right = y}, ‖f a.1‖) := by
  obtain ⟨M, hM⟩ := bddAbove_sourceFiber_l1 (star f)
  exact ⟨M, by rintro _ ⟨y, rfl⟩; dsimp only; rw [← finsum_star_sourceFiber_eq]; exact hM ⟨y, rfl⟩⟩
/-- Every source-fiber `ℓ¹`-sum is bounded by `sourceL1Norm f`. -/
theorem finsum_sourceFiber_norm_le (f : GroupoidConvolution C) (x : C) :
    ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖f a.1‖ ≤ sourceL1Norm f :=
  le_ciSup (bddAbove_sourceFiber_l1 f) x
/-- Every target-fiber `ℓ¹`-sum is bounded by `targetL1Norm f`. -/
theorem finsum_targetFiber_norm_le (f : GroupoidConvolution C) (y : C) :
    ∑ᶠ a : {a : Quiver.Total C // a.right = y}, ‖f a.1‖ ≤ targetL1Norm f := by
  rw [targetL1Norm_eq_iSup]; exact le_ciSup (bddAbove_targetFiber_l1 f) y
theorem finsum_sourceFiber_norm_le_iNorm (f : GroupoidConvolution C) (x : C) :
    ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖f a.1‖ ≤ iNorm f :=
  (finsum_sourceFiber_norm_le f x).trans (le_max_left _ _)
theorem finsum_targetFiber_norm_le_iNorm (f : GroupoidConvolution C) (y : C) :
    ∑ᶠ a : {a : Quiver.Total C // a.right = y}, ‖f a.1‖ ≤ iNorm f :=
  (finsum_targetFiber_norm_le f y).trans (le_max_right _ _)
theorem sourceL1Norm_le_iff {f : GroupoidConvolution C} {r : ℝ} (hr : 0 ≤ r) :
    sourceL1Norm f ≤ r ↔ ∀ x : C, ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖f a.1‖ ≤ r :=
  ⟨fun h x ↦ (finsum_sourceFiber_norm_le f x).trans h, fun h ↦ Real.iSup_le h hr⟩
theorem targetL1Norm_le_iff {f : GroupoidConvolution C} {r : ℝ} (hr : 0 ≤ r) :
    targetL1Norm f ≤ r ↔ ∀ y : C, ∑ᶠ a : {a : Quiver.Total C // a.right = y}, ‖f a.1‖ ≤ r := by
  rw [targetL1Norm_eq_iSup]
  exact ⟨fun h y ↦ (le_ciSup (bddAbove_targetFiber_l1 f) y).trans h, fun h ↦ Real.iSup_le h hr⟩
/-- Pointwise bound `‖f a‖ ≤ sourceL1Norm f`. -/
theorem norm_apply_le_sourceL1Norm (f : GroupoidConvolution C) (a : Quiver.Total C) :
    ‖f a‖ ≤ sourceL1Norm f := by
  have hfin := finite_support_sourceFiber_norm f a.left
  refine (le_trans ?_ (finsum_sourceFiber_norm_le f a.left))
  rw [finsum_eq_sum _ hfin]
  by_cases hmem : (⟨a, rfl⟩ : {b : Quiver.Total C // b.left = a.left}) ∈ hfin.toFinset
  · exact Finset.single_le_sum (f := fun b : {b : Quiver.Total C // b.left = a.left} ↦ ‖f b.1‖)
      (fun b _ ↦ norm_nonneg (f b.1)) hmem
  · have h0 : ‖f a‖ = 0 := by
      by_contra hne; exact hmem (hfin.mem_toFinset.mpr (by rw [Function.mem_support]; exact hne))
    rw [h0]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
theorem norm_apply_le_targetL1Norm (f : GroupoidConvolution C) (a : Quiver.Total C) :
    ‖f a‖ ≤ targetL1Norm f := by
  have hinv : (⟨a.left, a.right, inv (inv a.hom)⟩ : Quiver.Total C) = a := by cases a; simp
  simpa only [targetL1Norm_def, star_apply, hinv, norm_star] using
    norm_apply_le_sourceL1Norm (star f) ⟨a.right, a.left, inv a.hom⟩
theorem norm_apply_le_iNorm (f : GroupoidConvolution C) (a : Quiver.Total C) :
    ‖f a‖ ≤ iNorm f := (norm_apply_le_sourceL1Norm f a).trans (le_max_left _ _)
theorem norm_toZeroAtInfty_le_iNorm (f : GroupoidConvolution C) : ‖f.toZeroAtInfty‖ ≤ iNorm f :=
  (zeroAtInfty_norm_le (iNorm_nonneg f)).mpr (norm_apply_le_iNorm f)
/-- Triangle inequality for `sourceL1Norm`. -/
theorem sourceL1Norm_add_le (f g : GroupoidConvolution C) :
    sourceL1Norm (f + g) ≤ sourceL1Norm f + sourceL1Norm g :=
  (sourceL1Norm_le_iff (add_nonneg (sourceL1Norm_nonneg f) (sourceL1Norm_nonneg g))).mpr fun x ↦ by
    have hff := finite_support_sourceFiber_norm f x; have hfg := finite_support_sourceFiber_norm g x
    calc
      (∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖(f + g) a.1‖)
          ≤ ∑ᶠ a : {a : Quiver.Total C // a.left = x}, (‖f a.1‖ + ‖g a.1‖) :=
        finsum_le_finsum (finite_support_sourceFiber_norm (f + g) x)
          ((hff.union hfg).subset (Function.support_add _ _)) fun a ↦ norm_add_le (f a.1) (g a.1)
      _ = (∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖f a.1‖) +
            ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖g a.1‖ := finsum_add_distrib hff hfg
      _ ≤ sourceL1Norm f + sourceL1Norm g :=
        add_le_add (finsum_sourceFiber_norm_le f x) (finsum_sourceFiber_norm_le g x)
theorem targetL1Norm_add_le (f g : GroupoidConvolution C) :
    targetL1Norm (f + g) ≤ targetL1Norm f + targetL1Norm g := by
  simpa only [targetL1Norm_def, star_add] using sourceL1Norm_add_le (star f) (star g)
theorem iNorm_add_le (f g : GroupoidConvolution C) : iNorm (f + g) ≤ iNorm f + iNorm g :=
  max_le
    ((sourceL1Norm_add_le f g).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((targetL1Norm_add_le f g).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
theorem iNorm_eq_zero_iff {f : GroupoidConvolution C} : iNorm f = 0 ↔ f = 0 :=
  ⟨fun h ↦ ext fun a ↦ norm_eq_zero.mp (le_antisymm (h ▸ norm_apply_le_iNorm f a) (norm_nonneg _)),
    fun h ↦ by rw [h, iNorm_zero]⟩
theorem sourceL1Norm_of_isBisection {B : Set (Quiver.Total C)} (hB : IsBisection B)
    {f : GroupoidConvolution C} (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) :
    sourceL1Norm f = ‖f.toZeroAtInfty‖ :=
  le_antisymm
    ((sourceL1Norm_le_iff (norm_nonneg _)).mpr (finsum_sourceFiber_norm_le_of_isBisection hB f hfB))
    ((zeroAtInfty_norm_le (sourceL1Norm_nonneg f)).mpr (norm_apply_le_sourceL1Norm f))
theorem targetL1Norm_of_isBisection {B : Set (Quiver.Total C)} (hB : IsBisection B)
    {f : GroupoidConvolution C} (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) :
    targetL1Norm f = ‖f.toZeroAtInfty‖ := by
  rw [targetL1Norm_def,
    sourceL1Norm_of_isBisection hB.invArrows (tsupport_star_subset_invArrows hfB)]
  exact le_antisymm
    ((zeroAtInfty_norm_le (norm_nonneg _)).mpr fun a ↦ by
      simpa only [toZeroAtInfty_apply, star_apply, norm_star] using
        f.norm_apply_le_norm_toZeroAtInfty ⟨a.right, a.left, inv a.hom⟩)
    ((zeroAtInfty_norm_le (norm_nonneg _)).mpr fun a ↦ by
      have hinv : (⟨a.left, a.right, inv (inv a.hom)⟩ : Quiver.Total C) = a := by cases a; simp
      simpa only [toZeroAtInfty_apply, star_apply, hinv, norm_star] using
        (star f).norm_apply_le_norm_toZeroAtInfty ⟨a.right, a.left, inv a.hom⟩)
theorem iNorm_of_isBisection {B : Set (Quiver.Total C)} (hB : IsBisection B)
    {f : GroupoidConvolution C} (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) :
    iNorm f = ‖f.toZeroAtInfty‖ := by
  rw [iNorm_def, sourceL1Norm_of_isBisection hB hfB, targetL1Norm_of_isBisection hB hfB, max_self]
/-- Submultiplicativity of `sourceL1Norm` under groupoid convolution. -/
theorem sourceL1Norm_mul_le (f g : GroupoidConvolution C) :
    sourceL1Norm (f * g) ≤ sourceL1Norm f * sourceL1Norm g :=
  (sourceL1Norm_le_iff (mul_nonneg (sourceL1Norm_nonneg f) (sourceL1Norm_nonneg g))).mpr fun x ↦ by
    let S_g := (finite_support_sourceFiber g.hasCompactSupport x).toFinset
    let eγ (β : {β : Quiver.Total C // β.left = x}) :
        {γ : Quiver.Total C // γ.left = x} ≃ {α : Quiver.Total C // α.left = β.1.right} :=
      ⟨fun γ ↦ ⟨(⟨β.1.right, β.1.left, inv β.1.hom⟩ : Quiver.Total C).comp γ.1 (β.2.trans γ.2.symm),
          Quiver.Total.comp_left _ _ _⟩,
        fun α ↦ ⟨β.1.comp α.1 α.2.symm, (Quiver.Total.comp_left _ _ _).trans β.2⟩,
        fun γ ↦ Subtype.ext (Quiver.Total.comp_inv_comp β.1 γ.1 (β.2.trans γ.2.symm) (by simp)),
        fun α ↦ Subtype.ext (Quiver.Total.inv_comp_comp β.1 α.1 α.2.symm (by simp))⟩
    have hpt : ∀ γ : {γ : Quiver.Total C // γ.left = x},
        ‖(f * g) γ.1‖ ≤ ∑ β ∈ S_g, ‖f (eγ β γ).1‖ * ‖g β.1‖ := fun γ ↦ by
      rw [mul_apply_source, ← finsum_comp_equiv (Equiv.subtypeEquivRight fun _ ↦ by rw [γ.2])]
      change ‖∑ᶠ β : {β : Quiver.Total C // β.left = x}, f (eγ β γ).1 * g β.1‖ ≤ _
      rw [finsum_eq_sum_of_support_subset _ (s := S_g) fun β hβ ↦ by
        simp only [Finset.mem_coe, S_g, Set.Finite.mem_toFinset, Function.mem_support]
        exact (mul_ne_zero_iff.mp hβ).2]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ (norm_mul _ _).le)
    have hfin_inner : ∀ β ∈ S_g, Function.HasFiniteSupport
        fun γ : {γ : Quiver.Total C // γ.left = x} ↦ ‖f (eγ β γ).1‖ * ‖g β.1‖ := fun β _ ↦
      ((finite_support_sourceFiber f.hasCompactSupport β.1.right).preimage
        (eγ β).injective.injOn).subset fun _ hγ ↦ by
          simp only [Function.mem_support, ne_eq, mul_eq_zero, norm_eq_zero, not_or] at hγ
          exact hγ.1
    calc
      (∑ᶠ γ : {γ : Quiver.Total C // γ.left = x}, ‖(f * g) γ.1‖)
          ≤ ∑ᶠ γ : {γ : Quiver.Total C // γ.left = x}, ∑ β ∈ S_g, ‖f (eγ β γ).1‖ * ‖g β.1‖ :=
        finsum_le_finsum (finite_support_sourceFiber_norm (f * g) x)
          (finite_support_finset_sum S_g hfin_inner) hpt
      _ = ∑ β ∈ S_g, ∑ᶠ γ : {γ : Quiver.Total C // γ.left = x}, ‖f (eγ β γ).1‖ * ‖g β.1‖ :=
        finsum_sum_comm S_g (fun γ β ↦ ‖f (eγ β γ).1‖ * ‖g β.1‖) hfin_inner
      _ = ∑ β ∈ S_g, (∑ᶠ α : {α : Quiver.Total C // α.left = β.1.right}, ‖f α.1‖) * ‖g β.1‖ :=
        Finset.sum_congr rfl fun β _ ↦ by
          rw [← finsum_mul]; exact congrArg (· * ‖g β.1‖)
            (finsum_comp_equiv (eγ β) (f := fun α : {α // α.left = β.1.right} ↦ ‖f α.1‖))
      _ ≤ ∑ β ∈ S_g, sourceL1Norm f * ‖g β.1‖ := Finset.sum_le_sum fun β _ ↦
        mul_le_mul_of_nonneg_right (finsum_sourceFiber_norm_le f β.1.right) (norm_nonneg _)
      _ = sourceL1Norm f * ∑ᶠ β : {β : Quiver.Total C // β.left = x}, ‖g β.1‖ := by
        rw [← Finset.mul_sum]; congr 1; symm
        exact finsum_eq_sum_of_support_subset _ fun β hβ ↦ by
          simpa [Finset.mem_coe, S_g, Set.Finite.mem_toFinset, Function.mem_support] using hβ
      _ ≤ sourceL1Norm f * sourceL1Norm g :=
        mul_le_mul_of_nonneg_left (finsum_sourceFiber_norm_le g x) (sourceL1Norm_nonneg f)
theorem targetL1Norm_mul_le (f g : GroupoidConvolution C) :
    targetL1Norm (f * g) ≤ targetL1Norm f * targetL1Norm g := by
  rw [targetL1Norm_def, star_mul, mul_comm]; exact sourceL1Norm_mul_le (star g) (star f)
/-- Submultiplicativity of Renault's `I`-norm under groupoid convolution. -/
theorem iNorm_mul_le (f g : GroupoidConvolution C) : iNorm (f * g) ≤ iNorm f * iNorm g :=
  max_le
    ((sourceL1Norm_mul_le f g).trans
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (sourceL1Norm_nonneg g) (iNorm_nonneg f)))
    ((targetL1Norm_mul_le f g).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (targetL1Norm_nonneg g) (iNorm_nonneg f)))

/-! ### C⋆-seminorm bounds and `StarAlgebra.IsCStarBounded` -/
/-- Every C⋆-seminorm on `GroupoidConvolution C` is contractive on `diagConvHom C`. -/
theorem cstarSeminorm_diagConvHom_le (p : CStarSeminorm (GroupoidConvolution C))
    (h : C_c(C, ℂ)) : p (diagConvHom C h) ≤ ‖h.toZeroAtInfty‖ := by
  let A := p.Completion; let φ : C_c(C, ℂ) →⋆ₙₐ[ℂ] A := p.toCompletion.comp (diagConvHom C)
  rw [← p.norm_toCompletion (diagConvHom C h)]
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_le_of_lt (norm_nonneg _) ht
  let gfn : C → ℂ := fun x ↦ ((t - Real.sqrt (t ^ 2 - ‖h x‖ ^ 2) : ℝ) : ℂ)
  let g : C_c(C, ℂ) :=
    ⟨⟨gfn, Complex.continuous_ofReal.comp (continuous_const.sub (Real.continuous_sqrt.comp
        (continuous_const.sub ((map_continuous h).norm.pow 2))))⟩,
      h.hasCompactSupport.of_isClosed_subset isClosed_closure
        (closure_minimal (fun _ hx ↦ subset_tsupport _ fun h0 ↦
          hx (by simp [gfn, h0, Real.sqrt_sq ht_pos.le])) isClosed_closure)⟩
  have hquad : (((2 * t : ℝ) : ℂ) • g) - g * g = star h * h := CompactlySupportedContinuousMap.ext
    fun x ↦ by
      have hx_le : ‖h x‖ ≤ t := (h.toZeroAtInfty.toBCF.norm_coe_le_norm x).trans ht.le
      have hsq : Real.sqrt (t ^ 2 - ‖h x‖ ^ 2) ^ 2 = t ^ 2 - ‖h x‖ ^ 2 :=
        Real.sq_sqrt (by nlinarith [mul_self_le_mul_self (norm_nonneg (h x)) hx_le])
      change (((2 * t : ℝ) : ℂ) * gfn x) - gfn x * gfn x = star (h x) * h x
      simp only [gfn, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_pow]; congr 1; nlinarith [hsq]
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  let u : Unitization ℂ A := algebraMap ℝ (Unitization ℂ A) t - (φ g : Unitization ℂ A)
  have hu_sq :
      star u * u = algebraMap ℝ (Unitization ℂ A) (t ^ 2) - (φ (star h * h) : Unitization ℂ A) := by
    have hg_sa : star g = g := CompactlySupportedContinuousMap.ext fun _ ↦ by simp [g, gfn]
    have hu_sa : star u = u := by
      simp only [u, star_sub, Algebra.algebraMap_eq_smul_one, star_smul, star_one, star_trivial,
        ← Unitization.inr_star, ← StarHomClass.map_star, hg_sa]
    have h2 : algebraMap ℝ (Unitization ℂ A) t * (φ g : Unitization ℂ A) =
        (((t : ℝ) : ℂ) • φ g : A) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← Unitization.inr_smul]; rfl
    have h2' : (φ g : Unitization ℂ A) * algebraMap ℝ (Unitization ℂ A) t =
        (((t : ℝ) : ℂ) • φ g : A) := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, ← Unitization.inr_smul]; rfl
    rw [hu_sa]
    simp only [u, sub_mul, mul_sub, ← map_mul (algebraMap ℝ (Unitization ℂ A)), h2, h2',
      ← Unitization.inr_mul]
    rw [← sq, show (φ (star h * h) : Unitization ℂ A) =
        ((((t : ℝ) : ℂ) • φ g : A) : Unitization ℂ A) +
          ((((t : ℝ) : ℂ) • φ g : A) : Unitization ℂ A) - ((φ g * φ g : A) : Unitization ℂ A) by
      rw [← Unitization.inr_add, ← add_smul, show ((t : ℝ) : ℂ) + ((t : ℝ) : ℂ) = ((2 * t : ℝ) : ℂ)
        by push_cast; ring, ← Unitization.inr_sub, ← map_smul, ← map_mul, ← map_sub, hquad]]; abel
  have hnorm_sq : ‖(φ (star h * h) : Unitization ℂ A)‖ ≤ t ^ 2 :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg t) (by
      rw [map_mul, StarHomClass.map_star, Unitization.inr_mul, Unitization.inr_star]
      exact star_mul_self_nonneg (φ h : Unitization ℂ A))).mpr
      (sub_nonneg.mp (hu_sq ▸ star_mul_self_nonneg u))
  rw [Unitization.norm_inr, map_mul, StarHomClass.map_star, CStarRing.norm_star_mul_self, ← sq]
    at hnorm_sq
  change ‖φ h‖ ≤ t; nlinarith [norm_nonneg (φ h), hnorm_sq]
/-- Every C⋆-seminorm on `GroupoidConvolution C` is bounded by the uniform norm on bisections. -/
theorem cstarSeminorm_le_norm_of_isBisection (p : CStarSeminorm (GroupoidConvolution C))
    {B : Set (Quiver.Total C)} (hB : IsBisection B) {f : GroupoidConvolution C}
    (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) : p f ≤ ‖f.toZeroAtInfty‖ := by
  obtain ⟨h, hfh, hval⟩ :=
    eq_diagConvHom_of_tsupport_subset_unitSet (tsupport_star_mul_self_subset_unitSet hB hfB)
  have hnorm_h : ‖h.toZeroAtInfty‖ ≤ ‖f.toZeroAtInfty‖ ^ 2 :=
    (zeroAtInfty_norm_le (sq_nonneg _)).mpr fun x ↦ by
      rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply, hval x]
      by_cases hx : x ∈ Quiver.Total.left '' B
      · obtain ⟨a, haB, rfl⟩ := hx
        rw [star_mul_self_apply_unit_of_isBisection hB hfB haB, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_apply_le_norm_toZeroAtInfty a) 2
      · rw [star_mul_self_apply_unit_of_notMem_left_image hfB hx, norm_zero]; exact sq_nonneg _
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) <|
    (p.map_star_mul_self f).symm.trans_le <|
      (hfh ▸ cstarSeminorm_diagConvHom_le p h).trans (hnorm_h.trans_eq (sq _))
private lemma norm_inv_sqrt_norm_smul (z : ℂ) : ‖((Real.sqrt ‖z‖)⁻¹ : ℝ) • z‖ = Real.sqrt ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div,
      div_eq_iff (Real.sqrt_ne_zero'.mpr hpos), Real.mul_self_sqrt hpos.le]
private lemma continuous_inv_sqrt_norm_smul :
    Continuous (fun z : ℂ ↦ ((Real.sqrt ‖z‖)⁻¹ : ℝ) • z) := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = 0
  · subst hz; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε ^ 2, sq_pos_of_pos hε, fun w hw ↦ ?_⟩
    simpa only [norm_zero, Real.sqrt_zero, inv_zero, zero_smul, dist_zero_right,
      norm_inv_sqrt_norm_smul] using (Real.sqrt_lt' hε).mpr (by simpa [dist_zero_right] using hw)
  · exact ((Real.continuous_sqrt.comp continuous_norm).continuousAt.inv₀
      (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr hz))).smul continuousAt_id
omit [IsGroupoid C] [TopologicalSpace C] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)] in
private theorem sum_finsum_norm_partition {n : ℕ} (p : Quiver.Total C → C) (y : C)
    (f : GroupoidConvolution C) (φ : Fin n → C_c(Quiver.Total C, ℝ))
    (fs : Fin n → GroupoidConvolution C) (hφ_Icc : ∀ i a, φ i a ∈ Set.Icc (0 : ℝ) 1)
    (hφ_sum : Set.EqOn (∑ i, (φ i : Quiver.Total C → ℝ)) 1 (tsupport (f : Quiver.Total C → ℂ)))
    (hfs_eq : ∀ i a, fs i a = (φ i a : ℂ) * f a)
    (hfin_f : Function.HasFiniteSupport fun a : {a : Quiver.Total C // p a = y} ↦ ‖f a.1‖)
    (hfin_i : ∀ i ∈ (Finset.univ : Finset (Fin n)), Function.HasFiniteSupport
      fun a : {a : Quiver.Total C // p a = y} ↦ ((‖fs i a.1‖ : ℝ) : ℂ)) :
    ∑ i ∈ (Finset.univ : Finset (Fin n)),
        ∑ᶠ a : {a : Quiver.Total C // p a = y}, ((‖fs i a.1‖ : ℝ) : ℂ) =
      ((∑ᶠ a : {a : Quiver.Total C // p a = y}, ‖f a.1‖ : ℝ) : ℂ) := by
  rw [sum_finsum_comm Finset.univ
    (fun (i : Fin n) (a : {a : Quiver.Total C // p a = y}) ↦ ((‖fs i a.1‖ : ℝ) : ℂ)) hfin_i]
  change _ = Complex.ofRealHom.toAddMonoidHom _
  rw [AddMonoidHom.map_finsum Complex.ofRealHom.toAddMonoidHom hfin_f]
  refine finsum_congr fun a ↦ ?_
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe,
    ← Complex.ofReal_sum]; congr 1
  have hnorm_fs : ∀ i, ‖fs i a.1‖ = φ i a.1 * ‖f a.1‖ := fun i ↦ by
    rw [hfs_eq i a.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_Icc i a.1).1]
  simp_rw [hnorm_fs, ← Finset.sum_mul]
  by_cases h0 : f a.1 = 0
  · simp [h0]
  · have h1 := hφ_sum (subset_tsupport _ h0)
    simp only [Finset.sum_apply, Pi.one_apply] at h1; rw [h1, one_mul]
/-- **Renault's geometric-mean C⋆-seminorm bound**: every C⋆-seminorm on `GroupoidConvolution C`
satisfies `p f ≤ √(sourceL1Norm f * targetL1Norm f)`. -/
theorem cstarSeminorm_le_sqrt_mul (p : CStarSeminorm (GroupoidConvolution C))
    (f : GroupoidConvolution C) : p f ≤ Real.sqrt (sourceL1Norm f * targetL1Norm f) := by
  obtain ⟨n, B, φ, fs, hB, -, hφ_Icc, hφ_sum, hfs_eq, hfs_sub, hfs_sum⟩ :=
    exists_partitionOfUnity_isOpenBisection f
  have hcomp_of : ∀ (i : Fin n) (g : Quiver.Total C → ℂ), (∀ a, fs i a = 0 → g a = 0) →
      HasCompactSupport g ∧ tsupport g ⊆ B i := fun i g hg ↦
    ⟨(fs i).hasCompactSupport.of_isClosed_subset isClosed_closure
        (closure_minimal (fun a ha ↦ subset_tsupport _ fun h0 ↦ ha (hg a h0)) isClosed_closure),
      (closure_mono fun a ha ↦ by
        rw [Function.mem_support] at ha ⊢; exact fun h0 ↦ ha (hg a h0)).trans (hfs_sub i)⟩
  let sfun : Fin n → C_c(Quiver.Total C, ℂ) := fun i ↦
    ⟨⟨fun a ↦ ((Real.sqrt ‖fs i a‖ : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (fs i).continuous.norm)⟩,
      (hcomp_of i _ fun _ h0 ↦ by simp [h0]).1⟩
  have hsfun_sub : ∀ i, tsupport (sfun i : Quiver.Total C → ℂ) ⊆ B i :=
    fun i ↦ (hcomp_of i (sfun i : Quiver.Total C → ℂ) fun _ h0 ↦ by simp [sfun, h0]).2
  let h : Fin n → C_c(C, ℂ) := fun i ↦ pushLeftOfBisection (hB i) (sfun i) (hsfun_sub i)
  let k : Fin n → GroupoidConvolution C := fun i ↦
    ⟨⟨⟨fun a ↦ ((Real.sqrt ‖fs i a‖)⁻¹ : ℝ) • fs i a,
        continuous_inv_sqrt_norm_smul.comp (fs i).continuous⟩,
      (hcomp_of i _ fun _ h0 ↦ by simp [h0]).1⟩⟩
  have hk_sub : ∀ i, tsupport (k i : Quiver.Total C → ℂ) ⊆ B i := fun i ↦
    (hcomp_of i (k i : Quiver.Total C → ℂ) fun a h0 ↦ by
      change ((Real.sqrt ‖fs i a‖)⁻¹ : ℝ) • fs i a = 0; simp [h0]).2
  have h_sa : ∀ i, star (h i) = h i := fun i ↦ CompactlySupportedContinuousMap.ext fun x ↦ by
    rw [CompactlySupportedContinuousMap.star_apply]
    by_cases hx : x ∈ Quiver.Total.left '' B i
    · obtain ⟨a, haB, rfl⟩ := hx
      rw [pushLeftOfBisection_apply_of_mem (hB i) (sfun i) (hsfun_sub i) haB]
      exact Complex.conj_ofReal _
    · rw [pushLeftOfBisection_apply_of_notMem (hB i) (sfun i) (hsfun_sub i) hx, star_zero]
  have hfactor : ∀ i, k i * diagConvHom C (h i) = fs i := fun i ↦ ext fun a ↦ by
    rw [mul_diagConvHom_apply]
    by_cases ha : a ∈ B i
    · rw [pushLeftOfBisection_apply_of_mem (hB i) (sfun i) (hsfun_sub i) ha]
      change (((Real.sqrt ‖fs i a‖)⁻¹ : ℝ) • fs i a) * ((Real.sqrt ‖fs i a‖ : ℝ) : ℂ) = fs i a
      by_cases h0 : fs i a = 0
      · simp [h0]
      · have hne : (Real.sqrt ‖fs i a‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr h0))
        rw [Complex.real_smul, Complex.ofReal_inv]; field_simp [hne]
    · have h0 : fs i a = 0 := by by_contra hne; exact ha (hfs_sub i (subset_tsupport _ hne))
      change (((Real.sqrt ‖fs i a‖)⁻¹ : ℝ) • fs i a) * h i a.left = fs i a; simp [h0]
  let S : C_c(C, ℂ) := ∑ i : Fin n, star (h i) * h i
  have hS_norm : ‖S.toZeroAtInfty‖ ≤ sourceL1Norm f :=
    (zeroAtInfty_norm_le (sourceL1Norm_nonneg f)).mpr fun x ↦ by
      rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply, show S x =
        ((∑ᶠ a : {a : Quiver.Total C // a.left = x}, ‖f a.1‖ : ℝ) : ℂ) by
          simp only [S, CompactlySupportedContinuousMap.sum_apply, fun i : Fin n ↦
            show (star (h i) * h i) x =
                ∑ᶠ a : {a : Quiver.Total C // a.left = x}, ((‖fs i a.1‖ : ℝ) : ℂ) by
              rw [CompactlySupportedContinuousMap.mul_apply,
                CompactlySupportedContinuousMap.star_apply, Complex.star_def, Complex.conj_mul']
              by_cases hx : x ∈ Quiver.Total.left '' B i
              · obtain ⟨a₀, ha₀B, rfl⟩ := hx
                rw [pushLeftOfBisection_apply_of_mem (hB i) (sfun i) (hsfun_sub i) ha₀B,
                  ← Complex.ofReal_pow, show ((‖(sfun i : Quiver.Total C → ℂ) a₀‖ ^ 2 : ℝ) : ℂ) =
                    ((‖fs i a₀‖ : ℝ) : ℂ) by simp [sfun, Real.sq_sqrt (norm_nonneg _)]]; symm
                exact finsum_eq_single
                  (fun a : {a : Quiver.Total C // a.left = a₀.left} ↦ ((‖fs i a.1‖ : ℝ) : ℂ))
                  ⟨a₀, rfl⟩ fun a ha ↦ by
                    by_contra hne; exact ha (Subtype.ext ((hB i).2.1
                      (hfs_sub i (subset_tsupport _ (by simpa using hne))) ha₀B a.2))
              · rw [pushLeftOfBisection_apply_of_notMem (hB i) (sfun i) (hsfun_sub i) hx,
                  norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero]; symm
                exact finsum_eq_zero_of_forall_eq_zero fun a ↦ by
                  by_contra hne
                  exact hx ⟨a.1, hfs_sub i (subset_tsupport _ (by simpa using hne)), a.2⟩]
          exact sum_finsum_norm_partition Quiver.Total.left x f φ fs hφ_Icc hφ_sum hfs_eq
            (finite_support_sourceFiber_norm f x) fun i _ ↦
              (finite_support_sourceFiber (fs i).hasCompactSupport x).subset fun _ ha ↦ by
                simpa [Function.mem_support] using ha,
        Complex.norm_real, Real.norm_of_nonneg (finsum_nonneg fun _ ↦ norm_nonneg _)]
      exact finsum_sourceFiber_norm_le f x
  have hsum_supp : tsupport (((∑ i : Fin n, k i * star (k i) : GroupoidConvolution C) :
      Quiver.Total C → ℂ)) ⊆ unitSet C := closure_minimal (fun a ha ↦ by
    rw [Function.mem_support, sum_apply] at ha
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (k i * star (k i)) a ≠ 0 := by
      by_contra hall
      exact ha (Finset.sum_eq_zero fun i _ ↦ by by_contra hne; exact hall ⟨i, hne⟩)
    exact tsupport_mul_star_self_subset_unitSet (hB i).2 (hk_sub i) (subset_tsupport _ hi))
    isClosed_unitSet
  obtain ⟨R, hR_eq, hR_val⟩ := eq_diagConvHom_of_tsupport_subset_unitSet hsum_supp
  have hR_norm : ‖R.toZeroAtInfty‖ ≤ targetL1Norm f :=
    (zeroAtInfty_norm_le (targetL1Norm_nonneg f)).mpr fun y ↦ by
      rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply, show R y =
        ((∑ᶠ a : {a : Quiver.Total C // a.right = y}, ‖f a.1‖ : ℝ) : ℂ) by
          rw [hR_val y, sum_apply]
          have hterm : ∀ i : Fin n, (k i * star (k i)) ⟨y, y, 𝟙 y⟩ =
              ∑ᶠ a : {a : Quiver.Total C // a.right = y}, ((‖fs i a.1‖ : ℝ) : ℂ) := fun i ↦ by
            rw [mul_star_self_apply_unit]; exact finsum_congr fun a ↦ by
              change ((‖((Real.sqrt ‖fs i a.1‖)⁻¹ : ℝ) • fs i a.1‖ ^ 2 : ℝ) : ℂ) = _
              rw [norm_inv_sqrt_norm_smul, Real.sq_sqrt (norm_nonneg _)]
          simp_rw [hterm]
          exact sum_finsum_norm_partition Quiver.Total.right y f φ fs hφ_Icc hφ_sum hfs_eq
            ((finite_support_targetFiber f.hasCompactSupport y).subset fun _ ha ↦ by
              simpa [Function.mem_support] using ha)
            fun i _ ↦ (finite_support_targetFiber (fs i).hasCompactSupport y).subset fun _ ha ↦ by
              simpa [Function.mem_support] using ha,
        Complex.norm_real, Real.norm_of_nonneg (finsum_nonneg fun _ ↦ norm_nonneg _)]
      exact finsum_targetFiber_norm_le f y
  let A := p.Completion
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  let x : C⋆ᵐᵒᵈ(A, Fin n → A) :=
    (WithCStarModule.equiv A (Fin n → A)).symm fun i ↦ p.toCompletion (diagConvHom C (h i))
  let y : C⋆ᵐᵒᵈ(A, Fin n → A) :=
    (WithCStarModule.equiv A (Fin n → A)).symm fun i ↦ p.toCompletion (k i)
  have hinner_xy : ⟪x, y⟫_A = p.toCompletion f := by
    rw [WithCStarModule.pi_inner]
    simp_rw [fun i : Fin n ↦ show ⟪x i, y i⟫_A = p.toCompletion (fs i) by
      rw [WithCStarModule.inner_def]
      change p.toCompletion (k i) * star (p.toCompletion (diagConvHom C (h i))) = _
      rw [← StarHomClass.map_star, ← StarHomClass.map_star (diagConvHom C), h_sa i, ← map_mul,
        hfactor i], ← map_sum, hfs_sum]
  have hnorm_x : ‖x‖ ≤ Real.sqrt (sourceL1Norm f) := by
    rw [WithCStarModule.pi_norm, show ∑ i : Fin n, ⟪x i, x i⟫_A = p.toCompletion (diagConvHom C S)
      by simp_rw [fun i : Fin n ↦ show ⟪x i, x i⟫_A =
          p.toCompletion (diagConvHom C (star (h i) * h i)) by
        rw [WithCStarModule.inner_def]
        change p.toCompletion (diagConvHom C (h i)) *
          star (p.toCompletion (diagConvHom C (h i))) = _
        rw [← StarHomClass.map_star, ← StarHomClass.map_star (diagConvHom C), h_sa i, ← map_mul,
          ← map_mul (diagConvHom C)], ← map_sum]; rfl, p.norm_toCompletion]
    exact Real.sqrt_le_sqrt ((cstarSeminorm_diagConvHom_le p S).trans hS_norm)
  have hnorm_y : ‖y‖ ≤ Real.sqrt (targetL1Norm f) := by
    rw [WithCStarModule.pi_norm, show ∑ i : Fin n, ⟪y i, y i⟫_A = p.toCompletion (diagConvHom C R)
      by simp_rw [fun i : Fin n ↦ show ⟪y i, y i⟫_A = p.toCompletion (k i * star (k i)) by
        rw [WithCStarModule.inner_def]
        change p.toCompletion (k i) * star (p.toCompletion (k i)) = _
        rw [← StarHomClass.map_star, ← map_mul], ← map_sum, hR_eq], p.norm_toCompletion]
    exact Real.sqrt_le_sqrt ((cstarSeminorm_diagConvHom_le p R).trans hR_norm)
  rw [← p.norm_toCompletion, ← hinner_xy, Real.sqrt_mul (sourceL1Norm_nonneg f)]
  exact (CStarModule.norm_inner_le (A := A) (E := C⋆ᵐᵒᵈ(A, Fin n → A))).trans
    (mul_le_mul hnorm_x hnorm_y (CStarModule.norm_nonneg A) (Real.sqrt_nonneg _))
/-- **Renault's `I`-norm bound**: every C⋆-seminorm on `GroupoidConvolution C` is `≤ iNorm`. -/
theorem cstarSeminorm_le_iNorm (p : CStarSeminorm (GroupoidConvolution C))
    (f : GroupoidConvolution C) : p f ≤ iNorm f :=
  (cstarSeminorm_le_sqrt_mul p f).trans <|
    (Real.sqrt_le_sqrt (mul_le_mul (le_max_left _ _) (le_max_right _ _)
      (targetL1Norm_nonneg f) (iNorm_nonneg f))).trans_eq (Real.sqrt_mul_self (iNorm_nonneg f))
/-- `GroupoidConvolution C` is C⋆-bounded, since every C⋆-seminorm is dominated by `iNorm`. -/
instance instIsCStarBounded : StarAlgebra.IsCStarBounded (GroupoidConvolution C) :=
  .of_le iNorm fun p f ↦ cstarSeminorm_le_iNorm p f
end INormBounds

/-! ### Concrete non-vacuity witness on `Discrete Bool` -/
section Witness
/-- Indicator of the `true` identity arrow in `GroupoidConvolution (Discrete Bool)`. -/
noncomputable def discreteBoolTrueIndicator : GroupoidConvolution (Discrete Bool) :=
  ⟨⟨⟨fun a ↦ if a.left.as then (1 : ℂ) else 0,
      have := (UnitGroupoid.arrowHomeomorph Bool).isEmbedding.discreteTopology
      continuous_of_discreteTopology⟩,
    have := (UnitGroupoid.arrowHomeomorph Bool).symm.compactSpace
    HasCompactSupport.of_compactSpace _⟩⟩
@[simp, grind =] theorem discreteBoolTrueIndicator_apply (a : Quiver.Total (Discrete Bool)) :
    discreteBoolTrueIndicator a = if a.left.as then (1 : ℂ) else 0 := rfl
/-- Concrete non-vacuity: `GroupoidConvolution (Discrete Bool)` is nontrivial. -/
instance instNontrivialDiscreteBool : Nontrivial (GroupoidConvolution (Discrete Bool)) :=
  ⟨⟨discreteBoolTrueIndicator, 0, fun h ↦ by
    simpa using DFunLike.congr_fun h ⟨Discrete.mk true, Discrete.mk true, 𝟙 (Discrete.mk true)⟩⟩⟩
/-- Explicit convolution witness on `Discrete Bool`: convolution is pointwise multiplication, and
`discreteBoolTrueIndicator` is a self-adjoint idempotent of `I`-norm `1`. -/
theorem discreteBool_convolution_witness :
    let _ := (UnitGroupoid.arrowHomeomorph Bool).isEmbedding.t2Space
    let _ := (UnitGroupoid.arrowHomeomorph Bool).symm.compactSpace
    (∀ f g : GroupoidConvolution (Discrete Bool), ∀ b : Bool,
      (f * g) ⟨Discrete.mk b, Discrete.mk b, 𝟙 _⟩ =
        f ⟨Discrete.mk b, Discrete.mk b, 𝟙 _⟩ * g ⟨Discrete.mk b, Discrete.mk b, 𝟙 _⟩) ∧
      star discreteBoolTrueIndicator = discreteBoolTrueIndicator ∧
      discreteBoolTrueIndicator * discreteBoolTrueIndicator = discreteBoolTrueIndicator ∧
      iNorm discreteBoolTrueIndicator = 1 := by
  let _ := (UnitGroupoid.arrowHomeomorph Bool).isEmbedding.t2Space
  let _ := (UnitGroupoid.arrowHomeomorph Bool).symm.compactSpace
  let u (b : Bool) : Quiver.Total (Discrete Bool) := ⟨Discrete.mk b, Discrete.mk b, 𝟙 _⟩
  have hmul : ∀ f g : GroupoidConvolution (Discrete Bool), ∀ b : Bool,
      (f * g) (u b) = f (u b) * g (u b) := fun f g b ↦ by
    rw [mul_apply, finsum_eq_single _
      (⟨u b, rfl⟩ : {α : Quiver.Total (Discrete Bool) // α.right = Discrete.mk b}) fun α hne ↦ by
      obtain ⟨⟨⟨x⟩, ⟨y⟩, m⟩, hy⟩ := α; dsimp only at hy; cases hy
      obtain rfl := Discrete.eq_of_hom m; exact absurd (Subtype.ext rfl) hne]
    congr 1; simp [u, Quiver.Total.comp_def]
  refine ⟨hmul, ext fun ⟨⟨x⟩, ⟨y⟩, m⟩ ↦ by obtain rfl := Discrete.eq_of_hom m; simp [star_apply],
    ext fun ⟨⟨x⟩, ⟨y⟩, m⟩ ↦ by
      obtain rfl := Discrete.eq_of_hom m; obtain rfl : m = 𝟙 _ := Subsingleton.elim _ _
      rw [hmul]; cases x <;> simp [u], ?_⟩
  rw [iNorm_of_isBisection isBisection_unitSet (by
    rintro ⟨⟨x⟩, ⟨y⟩, m⟩ _; obtain rfl := Discrete.eq_of_hom m
    exact ⟨Discrete.mk x, by simp [Subsingleton.elim m (𝟙 _)]⟩)]
  exact le_antisymm ((zeroAtInfty_norm_le zero_le_one).mpr fun a ↦ by
      simp only [toZeroAtInfty_apply, discreteBoolTrueIndicator_apply]; split_ifs <;> simp)
    (by simpa [u] using discreteBoolTrueIndicator.norm_apply_le_norm_toZeroAtInfty (u true))
end Witness
end GroupoidConvolution
end CStarAlgebra
