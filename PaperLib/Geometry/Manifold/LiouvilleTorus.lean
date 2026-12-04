module

public import PaperLib.Geometry.Manifold.LiouvillePeriod
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus

import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.RegularValue.Section
import TauCeti.Topology.Compactness.Compact

/-!
# Action–Angle Bundle Charts and Torus Actions for Commuting Flows

On a finite-dimensional Hausdorff boundaryless smooth manifold `M`, let `F : M → κ → ℝ` be a
smooth map and `Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯` a finite family of pairwise
Lie-commuting complete smooth vector fields tangent to the fibers of `F` (`dF(Y_i) = 0`), with
`|ι| + |κ| = dim M`.

This module develops the smooth local trivialization of regular torus bundles (the
Liouville–Arnold–Bogoyavlenskij theorem without a symplectic form) and uniqueness of the torus
action up to `GL(ι, ℤ)`:

1. **The angle map and local bundle chart**:
   Given a smooth local section `s` of `F` and smooth period basis generators `p i` along `s`,
   `Manifold.liouvilleAngleMap` sends `(θ, c) ↦ (∑ i, θ i • p i c) • s c` (`1`-periodic in each
   angle `θ i`). It descends to `Manifold.liouvilleTorusMap : UnitAddTorus ι × (κ → ℝ) → M`,
   which is a smooth local diffeomorphism (`Manifold.isLocalDiffeomorphAt_liouvilleTorusMap`) and
   induces a diffeomorphism `Manifold.liouvilleTorusChart : UnitAddTorus ι × B ≃ₘ^∞ W` onto an
   open neighborhood `W` (`Manifold.liouvilleTorusTarget`). When level fibers over `B` are
   connected, `W = F ⁻¹' B` (`Manifold.image_liouvilleTorusMap_eq_preimage`).
2. **Canonical torus action and fiber embeddings**:
   `Manifold.liouvilleTorusAction` defines a free smooth action of `UnitAddTorus ι` on `W`
   preserving `F` and every `Y i`, whose orbits are the regular connected components in `W`
   (`Manifold.mfderiv_liouvilleTorusAction_Y`, `Manifold.range_liouvilleTorusAction_vadd`), and
   each fiber embeds smoothly onto `UnitAddTorus ι`
   (`Manifold.isSmoothEmbedding_liouvilleTorusChart_fiber`). Uniqueness of the torus action up to
   smooth automorphisms of `UnitAddTorus ι` appears in
   `PaperLib.Geometry.Manifold.LiouvilleTorusUniqueness`.

## Source correspondence

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989, §§49–50.
- O. I. Bogoyavlenskij, *Extended integrability and bi-hamiltonian systems*, Comm. Math. Phys. 196
  (1998), 19–51.
-/

public section

noncomputable section

open Function Set Filter Module TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

namespace Manifold

local instance instLiouvilleTorusFactOnePos : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

section TorusCover

/-- The coordinatewise covering map `(ι → ℝ) → UnitAddTorus ι` is smooth. -/
theorem contMDiff_coe_unitAddTorus {ι : Type*} [Fintype ι] :
    ContMDiff 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞
      (fun t : ι → ℝ ↦ (fun i ↦ (t i : AddCircle (1 : ℝ)) : UnitAddTorus ι)) :=
  contMDiff_pi_iff.2 fun i ↦
    (AddCircle.contMDiff_coe (1 : ℝ) ∞).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff

/-- The coordinatewise covering map `(ι → ℝ) → UnitAddTorus ι` is a smooth local
diffeomorphism. -/
theorem isLocalDiffeomorph_coe_unitAddTorus {ι : Type*} [Fintype ι] :
    IsLocalDiffeomorph 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞
      (fun t : ι → ℝ ↦ (fun i ↦ (t i : AddCircle (1 : ℝ)) : UnitAddTorus ι)) :=
  TauCeti.isLocalDiffeomorph_of_mfderiv_eq contMDiff_coe_unitAddTorus (by simp) fun t ↦
    ⟨ContinuousLinearEquiv.refl ℝ (ι → ℝ),
      ContinuousLinearMap.ext fun v ↦ funext fun i ↦
        (congrFun (congrArg (· v)
          (AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) t).mfderiv) i).symm⟩

end TorusCover

section AngleAndTorus

variable {E H M κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [Fintype ι]
  {Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
  (hcomm : ∀ i j, (LieAlgebroid.tangent I M).bracket (Y i) (Y j) = 0)
  (hc : ∀ i, IsCompleteVectorField (Y i))

/-! ### The angle map -/

/-- **The angle map** of a section `s : (κ → ℝ) → M` and period generators
`p : ι → (κ → ℝ) → ι → ℝ`, sending `(θ, c) ↦ (∑ i, θ i • p i c) • s c`. -/
def liouvilleAngleMap (s : (κ → ℝ) → M) (p : ι → (κ → ℝ) → ι → ℝ)
    (q : (ι → ℝ) × (κ → ℝ)) : M :=
  (commutingFlowAction hcomm hc (∑ i, q.1 i • p i q.2)).toMul (s q.2)

@[simp]
theorem liouvilleAngleMap_apply (s : (κ → ℝ) → M) (p : ι → (κ → ℝ) → ι → ℝ)
    (q : (ι → ℝ) × (κ → ℝ)) :
    liouvilleAngleMap hcomm hc s p q =
      (commutingFlowAction hcomm hc (∑ i, q.1 i • p i q.2)).toMul (s q.2) := by
  rfl

/-- **Periodicity of the angle map.** When `p i c` lies in the stabilizer of `s c`, shifting `θ`
by an integer vector `m : ι → ℤ` leaves `liouvilleAngleMap` unchanged. -/
theorem liouvilleAngleMap_add_intCast {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {c : κ → ℝ}
    (hp : ∀ i, p i c ∈ commutingFlowStabilizer hcomm hc (s c)) (θ : ι → ℝ) (m : ι → ℤ) :
    liouvilleAngleMap hcomm hc s p (θ + fun i ↦ (m i : ℝ), c) =
      liouvilleAngleMap hcomm hc s p (θ, c) := by
  have hsum : ∑ i, (θ + fun i ↦ (m i : ℝ)) i • p i c =
      ∑ i, θ i • p i c + ∑ i, m i • p i c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, add_smul, Int.cast_smul_eq_zsmul]
  have hmem : ∑ i, m i • p i c ∈ commutingFlowStabilizer hcomm hc (s c) :=
    AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _ (hp i) _
  rw [liouvilleAngleMap_apply, liouvilleAngleMap_apply, hsum,
    commutingFlowAction_add_apply hcomm hc, (mem_commutingFlowStabilizer hcomm hc).1 hmem]

/-- **Commuting flows translate angles.** Acting by `∑ i, w i • p i c` adds `w` to `θ`. -/
theorem commutingFlowAction_apply_liouvilleAngleMap (s : (κ → ℝ) → M)
    (p : ι → (κ → ℝ) → ι → ℝ) (θ w : ι → ℝ) (c : κ → ℝ) :
    (commutingFlowAction hcomm hc (∑ i, w i • p i c)).toMul
        (liouvilleAngleMap hcomm hc s p (θ, c)) =
      liouvilleAngleMap hcomm hc s p (θ + w, c) := by
  have hsum : ∑ i, w i • p i c + ∑ i, θ i • p i c = ∑ i, (θ + w) i • p i c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, add_smul, add_comm]
  rw [liouvilleAngleMap_apply, liouvilleAngleMap_apply,
    ← commutingFlowAction_add_apply hcomm hc, hsum]

/-- **Injectivity modulo `ℤ^ι` on a fixed fiber.** -/
theorem liouvilleAngleMap_eq_iff {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {c : κ → ℝ}
    (hli : LinearIndependent ℝ fun i ↦ p i c)
    (hcl : commutingFlowStabilizer hcomm hc (s c) =
      AddSubgroup.closure (range fun i ↦ p i c)) {θ θ' : ι → ℝ} :
    liouvilleAngleMap hcomm hc s p (θ, c) = liouvilleAngleMap hcomm hc s p (θ', c) ↔
      ∃ m : ι → ℤ, θ' = θ + fun i ↦ (m i : ℝ) := by
  have hdiff : -∑ i, θ i • p i c + ∑ i, θ' i • p i c = ∑ i, (θ' i - θ i) • p i c := by
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [liouvilleAngleMap_apply, liouvilleAngleMap_apply, commutingFlowAction_apply_eq_iff hcomm hc,
    hcl, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun, hdiff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, funext fun i ↦ ?_⟩
    have key := Fintype.linearIndependent_iff.1 hli (fun i ↦ (m i : ℝ) - (θ' i - θ i))
      (by simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul, hm, sub_self]) i
    linarith [Pi.add_apply θ (fun j ↦ (m j : ℝ)) i]
  · rintro ⟨m, rfl⟩
    refine ⟨m, Finset.sum_congr rfl fun i _ ↦ ?_⟩
    rw [Pi.add_apply, add_sub_cancel_left, Int.cast_smul_eq_zsmul]

/-- **The torus map** descending `liouvilleAngleMap` to `UnitAddTorus ι × (κ → ℝ)`. -/
def liouvilleTorusMap (s : (κ → ℝ) → M) (p : ι → (κ → ℝ) → ι → ℝ)
    (q : UnitAddTorus ι × (κ → ℝ)) : M :=
  liouvilleAngleMap hcomm hc s p (fun i ↦ Quotient.out (q.1 i), q.2)

omit [Fintype ι] in
private lemma exists_intCast_out_coe (u : ι → ℝ) :
    ∃ m : ι → ℤ, (fun i ↦ Quotient.out ((u i : AddCircle (1 : ℝ)))) =
      u + fun i ↦ (m i : ℝ) := by
  have h (i : ι) : ∃ m : ℤ, Quotient.out ((u i : AddCircle (1 : ℝ))) = u i + m := by
    have hq : (QuotientAddGroup.mk (u i) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (Quotient.out (u i : AddCircle (1 : ℝ))) :=
      (Quotient.out_eq' (u i : AddCircle (1 : ℝ))).symm
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hq)
    exact ⟨m, by rw [zsmul_one] at hm; linarith⟩
  choose m hm using h
  exact ⟨m, funext hm⟩

/-- Evaluating `liouvilleTorusMap` on angle representatives recovers `liouvilleAngleMap`. -/
@[simp]
theorem liouvilleTorusMap_apply_coe {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {c : κ → ℝ}
    (hp : ∀ i, p i c ∈ commutingFlowStabilizer hcomm hc (s c)) (u : ι → ℝ) :
    liouvilleTorusMap hcomm hc s p (fun i ↦ (u i : AddCircle (1 : ℝ)), c) =
      liouvilleAngleMap hcomm hc s p (u, c) := by
  obtain ⟨m, hm⟩ := exists_intCast_out_coe u
  rw [liouvilleTorusMap, hm, liouvilleAngleMap_add_intCast hcomm hc hp]

section WithF

variable [Fintype κ] {F : M → κ → ℝ} (hF : ContMDiff I 𝓘(ℝ, κ → ℝ) ∞ F)

include hF in
theorem apply_liouvilleAngleMap (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    (s : (κ → ℝ) → M) (p : ι → (κ → ℝ) → ι → ℝ) (q : (ι → ℝ) × (κ → ℝ)) :
    F (liouvilleAngleMap hcomm hc s p q) = F (s q.2) :=
  apply_commutingFlowAction_of_mfderiv_eq_zero hcomm hc (hF.of_le (by simp)) hFY _ _

include hF in
/-- **Injectivity modulo `ℤ^ι` across levels of a section.** -/
theorem liouvilleAngleMap_eq_iff_of_section (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {c c' : κ → ℝ}
    (hFc : F (s c) = c) (hFc' : F (s c') = c')
    (hli : LinearIndependent ℝ fun i ↦ p i c)
    (hcl : commutingFlowStabilizer hcomm hc (s c) =
      AddSubgroup.closure (range fun i ↦ p i c)) {θ θ' : ι → ℝ} :
    liouvilleAngleMap hcomm hc s p (θ, c) = liouvilleAngleMap hcomm hc s p (θ', c') ↔
      c' = c ∧ ∃ m : ι → ℤ, θ' = θ + fun i ↦ (m i : ℝ) := by
  constructor
  · intro h
    obtain rfl : c' = c := by
      have hF' := congrArg F h
      rwa [apply_liouvilleAngleMap hcomm hc hF hFY, apply_liouvilleAngleMap hcomm hc hF hFY,
        hFc, hFc', eq_comm] at hF'
    exact ⟨rfl, (liouvilleAngleMap_eq_iff hcomm hc hli hcl).1 h⟩
  · rintro ⟨rfl, h⟩
    exact (liouvilleAngleMap_eq_iff hcomm hc hli hcl).2 h

/-- **Smoothness of `liouvilleAngleMap` on `univ ×ˢ t`.** -/
theorem contMDiffOn_liouvilleAngleMap {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ}
    {t : Set (κ → ℝ)} (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t)
    (hp : ∀ i, ContDiffOn ℝ ∞ (p i) t) :
    ContMDiffOn (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I ∞
      (liouvilleAngleMap hcomm hc s p) (univ ×ˢ t) := by
  have ht : MapsTo Prod.snd (univ ×ˢ t : Set ((ι → ℝ) × (κ → ℝ))) t := fun _ hq ↦ hq.2
  have hu : ContDiffOn ℝ ∞ (fun q : (ι → ℝ) × (κ → ℝ) ↦ ∑ i, q.1 i • p i q.2) (univ ×ˢ t) :=
    ContDiffOn.sum fun i _ ↦
      (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp contDiff_fst |>.contDiffOn.smul
        ((hp i).comp contDiffOn_snd ht)
  have hu' : ContMDiffOn (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) 𝓘(ℝ, ι → ℝ) ∞
      (fun q : (ι → ℝ) × (κ → ℝ) ↦ ∑ i, q.1 i • p i q.2) (univ ×ˢ t) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hu.contMDiffOn
  have hsn : ContMDiffOn (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I ∞ (s ∘ Prod.snd) (univ ×ˢ t) :=
    hs.comp contMDiffOn_snd ht
  exact (contMDiff_commutingFlowAction_uncurry hcomm hc).comp_contMDiffOn (hu'.prodMk hsn)

include hF in
/-- **Injective differential of the angle map.** -/
theorem injective_mfderiv_liouvilleAngleMap
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {c : κ → ℝ}
    (hs : MDifferentiableAt 𝓘(ℝ, κ → ℝ) I s c) (hFs : ∀ᶠ c' in 𝓝 c, F (s c') = c')
    (hp : ∀ i, DifferentiableAt ℝ (p i) c)
    (hli_p : LinearIndependent ℝ fun i ↦ p i c)
    (hli_Y : LinearIndependent ℝ fun i ↦ Y i (s c)) (θ : ι → ℝ) :
    Injective (mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I
      (liouvilleAngleMap hcomm hc s p) (θ, c)) := by
  classical
  set Ψ := liouvilleAngleMap hcomm hc s p
  have hu_diff : DifferentiableAt ℝ (fun q : (ι → ℝ) × (κ → ℝ) ↦ ∑ i, q.1 i • p i q.2) (θ, c) :=
    DifferentiableAt.fun_sum fun i _ ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).differentiableAt).smul
        ((hp i).comp (θ, c) differentiableAt_snd)
  have hu_mdiff : MDifferentiableAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) 𝓘(ℝ, ι → ℝ)
      (fun q : (ι → ℝ) × (κ → ℝ) ↦ ∑ i, q.1 i • p i q.2) (θ, c) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hu_diff.mdifferentiableAt
  have hΨ_diff : MDifferentiableAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I Ψ (θ, c) := by
    have hact : MDifferentiableAt (𝓘(ℝ, ι → ℝ).prod I) I
        (fun p : (ι → ℝ) × M ↦ (commutingFlowAction hcomm hc p.1).toMul p.2)
        (∑ i, θ i • p i c, s c) :=
      (contMDiff_commutingFlowAction_uncurry hcomm hc).mdifferentiable (by simp) _
    exact hact.comp (θ, c) (hu_mdiff.prodMk (hs.comp (θ, c) mdifferentiableAt_snd))
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  have hb : b = 0 := by
    have hFΨ : F ∘ Ψ =ᶠ[𝓝 (θ, c)] Prod.snd := by
      filter_upwards [continuousAt_snd.tendsto.eventually hFs] with q hq
      exact (apply_liouvilleAngleMap hcomm hc hF hFY s p q).trans hq
    have h1 : HasMFDerivAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) 𝓘(ℝ, κ → ℝ) (F ∘ Ψ) (θ, c)
        ((mfderiv I 𝓘(ℝ, κ → ℝ) F (Ψ (θ, c))).comp
          (mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I Ψ (θ, c))) :=
      (hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp (θ, c) hΨ_diff.hasMFDerivAt
    have h2 := (hasMFDerivAt_snd (I := 𝓘(ℝ, ι → ℝ)) (I' := 𝓘(ℝ, κ → ℝ))
      (θ, c)).congr_of_eventuallyEq hFΨ
    have heq := congrArg (· (a, b)) (h1.mfderiv.symm.trans h2.mfderiv)
    change (mfderiv I 𝓘(ℝ, κ → ℝ) F (Ψ (θ, c)))
        ((mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I Ψ (θ, c)) (a, b)) =
      (tangentSpaceCast 𝓘(ℝ, κ → ℝ) c ((F ∘ Ψ) (θ, c))) b at heq
    rw [hab, map_zero] at heq
    exact (tangentSpaceCast 𝓘(ℝ, κ → ℝ) c ((F ∘ Ψ) (θ, c))).map_eq_zero_iff.1 heq.symm
  subst hb
  have hprod := mfderiv_prod_eq_add_apply (f := Ψ) (p := (θ, c))
    (v := ((a, (0 : TangentSpace 𝓘(ℝ, κ → ℝ) c)) :
      TangentSpace (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) (θ, c))) hΨ_diff
  dsimp only at hprod
  rw [show ((a, (0 : TangentSpace 𝓘(ℝ, κ → ℝ) c)) :
      TangentSpace (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) (θ, c)) = (a, (0 : κ → ℝ)) from rfl,
    hab, map_zero, add_zero] at hprod
  let Lp : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).smulRight (p i c)
  have hLθ (u : ι → ℝ) : ∑ i, u i • p i c = Lp u := by
    simp [Lp]
  have hΨ_theta : (fun z : ι → ℝ ↦ Ψ (z, c)) =
      (fun w : ι → ℝ ↦ (commutingFlowAction hcomm hc w).toMul (s c)) ∘ Lp := by
    funext z; simp [Ψ, hLθ]
  have hact_diff : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I
      (fun w : ι → ℝ ↦ (commutingFlowAction hcomm hc w).toMul (s c)) (Lp θ) :=
    (contMDiff_commutingFlowAction_apply hcomm hc (s c)).mdifferentiable (by simp) _
  have hΨ_has : HasMFDerivAt 𝓘(ℝ, ι → ℝ) I (fun z : ι → ℝ ↦ Ψ (z, c)) θ
      ((mfderiv 𝓘(ℝ, ι → ℝ) I (fun w ↦ (commutingFlowAction hcomm hc w).toMul (s c))
        (Lp θ)).comp (Lp : TangentSpace 𝓘(ℝ, ι → ℝ) θ →L[ℝ]
          TangentSpace 𝓘(ℝ, ι → ℝ) (Lp θ))) := by
    rw [hΨ_theta]
    exact hact_diff.hasMFDerivAt.comp θ (Lp.hasMFDerivAt (x := θ))
  have hmθ : mfderiv 𝓘(ℝ, ι → ℝ) I (fun z ↦ Ψ (z, c)) θ a =
      ∑ j, (∑ i, a i • p i c) j • Y j (Ψ (θ, c)) := by
    have hm1 := hΨ_has.mfderiv
    have hm2 := congrArg (fun L : TangentSpace 𝓘(ℝ, ι → ℝ) θ →L[ℝ] TangentSpace I (Ψ (θ, c)) ↦
      L a) hm1
    change mfderiv 𝓘(ℝ, ι → ℝ) I (fun z ↦ Ψ (z, c)) θ a =
        mfderiv 𝓘(ℝ, ι → ℝ) I (fun w ↦ (commutingFlowAction hcomm hc w).toMul (s c))
          (Lp θ) (Lp a) at hm2
    rw [hm2, mfderiv_commutingFlowAction_apply hcomm hc (s c) (Lp θ) (Lp a)]
    dsimp only [Ψ]
    rw [liouvilleAngleMap_apply]
    dsimp only
    rw [← hLθ a, ← hLθ θ]; rfl
  have ha_sum : ∑ j, (∑ i, a i • p i c) j • Y j (Ψ (θ, c)) = 0 := hmθ.symm.trans hprod.symm
  let φ := (commutingFlowAction hcomm hc (∑ i, θ i • p i c)).toMul
  have hli_Yθ : LinearIndependent ℝ fun j ↦ Y j (Ψ (θ, c)) := by
    have heq : (fun j ↦ Y j (Ψ (θ, c))) =
        fun j ↦ (mfderiv I I φ (s c)) (Y j (s c)) := by
      funext j
      exact (mfderiv_commutingFlowAction_apply_of_bracket_eq_zero hcomm hc
        (fun k ↦ hcomm k j) (∑ i, θ i • p i c) (s c)).symm
    rw [heq]
    exact hli_Y.map' (mfderiv I I φ (s c)).toLinearMap
      (LinearMap.ker_eq_bot.2
        ((φ.isLocalDiffeomorph (s c)).isInvertible_mfderiv (by simp)).injective)
  have hzero : ∑ i, a i • p i c = 0 :=
    funext fun j ↦ Fintype.linearIndependent_iff.1 hli_Yθ _ ha_sum j
  have ha : a = 0 := funext (Fintype.linearIndependent_iff.1 hli_p a hzero)
  rw [ha]; rfl

include hF in
/-- **The angle map is a local diffeomorphism** on `univ ×ˢ t` when `s, p` are smooth, `F ∘ s = id`,
`p i c` are linearly independent, `Y i (s c)` are linearly independent, and
`|ι| + |κ| = dim M`. -/
theorem isLocalDiffeomorphAt_liouvilleAngleMap
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {t : Set (κ → ℝ)} (ht : IsOpen t) {c : κ → ℝ}
    (hct : c ∈ t) (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hFs : ∀ c' ∈ t, F (s c') = c')
    (hp : ∀ i, ContDiffOn ℝ ∞ (p i) t) (hli_p : LinearIndependent ℝ fun i ↦ p i c)
    (hli_Y : LinearIndependent ℝ fun i ↦ Y i (s c)) (θ : ι → ℝ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I ∞
      (liouvilleAngleMap hcomm hc s p) (θ, c) := by
  have htc := ht.mem_nhds hct
  have hinj := injective_mfderiv_liouvilleAngleMap hcomm hc hF hFY
    ((hs.contMDiffAt htc).mdifferentiableAt (by simp)) (eventually_of_mem htc hFs)
    (fun i ↦ ((hp i).contDiffAt htc).differentiableAt (by simp)) hli_p hli_Y θ
  have hfin : finrank ℝ ((ι → ℝ) × (κ → ℝ)) = finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, hdim]
  exact isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_liouvilleAngleMap hcomm hc hs hp)
    (isOpen_univ.prod ht) ⟨mem_univ _, hct⟩ BoundarylessManifold.isInteriorPoint (by simp)
    hinj hfin

include hF in
theorem apply_liouvilleTorusMap (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    (s : (κ → ℝ) → M) (p : ι → (κ → ℝ) → ι → ℝ) (q : UnitAddTorus ι × (κ → ℝ)) :
    F (liouvilleTorusMap hcomm hc s p q) = F (s q.2) :=
  apply_liouvilleAngleMap hcomm hc hF hFY s p _

include hF in
/-- **Injectivity of `liouvilleTorusMap` on `univ ×ˢ B`.** -/
theorem injOn_liouvilleTorusMap (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {B : Set (κ → ℝ)}
    (hFs : ∀ c ∈ B, F (s c) = c)
    (hli_p : ∀ c ∈ B, LinearIndependent ℝ fun i ↦ p i c)
    (hcl : ∀ c ∈ B, commutingFlowStabilizer hcomm hc (s c) =
      AddSubgroup.closure (range fun i ↦ p i c)) :
    InjOn (liouvilleTorusMap hcomm hc s p) (univ ×ˢ B) := by
  rintro ⟨θ, c⟩ hcB ⟨θ', c'⟩ hc'B h
  have h1 := (liouvilleAngleMap_eq_iff_of_section hcomm hc hF hFY (hFs c hcB.2) (hFs c' hc'B.2)
    (hli_p c hcB.2) (hcl c hcB.2)).1 h
  obtain ⟨rfl, m, hm⟩ := h1
  dsimp only at hm
  congr 1
  ext i
  rw [← Quotient.out_eq' (θ i), ← Quotient.out_eq' (θ' i), congrFun hm i, Pi.add_apply]
  exact QuotientAddGroup.eq.2 (by simp [AddSubgroup.mem_zmultiples_iff])

omit [Fintype κ] in
private lemma mfderiv_liouvilleAngleMap_fst_slice (s : (κ → ℝ) → M)
    (p : ι → (κ → ℝ) → ι → ℝ) (c : κ → ℝ) (θ a : ι → ℝ) :
    mfderiv 𝓘(ℝ, ι → ℝ) I (fun z : ι → ℝ ↦ liouvilleAngleMap hcomm hc s p (z, c)) θ a =
      ∑ j, (∑ i, a i • p i c) j • Y j (liouvilleAngleMap hcomm hc s p (θ, c)) := by
  classical
  let Lp : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).smulRight (p i c)
  have hLθ (u : ι → ℝ) : ∑ i, u i • p i c = Lp u := by simp [Lp]
  have hΨ_theta : (fun z : ι → ℝ ↦ liouvilleAngleMap hcomm hc s p (z, c)) =
      (fun w : ι → ℝ ↦ (commutingFlowAction hcomm hc w).toMul (s c)) ∘ Lp := by
    funext z; simp [liouvilleAngleMap_apply, hLθ]
  have hact_diff : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I
      (fun w : ι → ℝ ↦ (commutingFlowAction hcomm hc w).toMul (s c)) (Lp θ) :=
    (contMDiff_commutingFlowAction_apply hcomm hc (s c)).mdifferentiable (by simp) _
  have hΨ_has : HasMFDerivAt 𝓘(ℝ, ι → ℝ) I
      (fun z : ι → ℝ ↦ liouvilleAngleMap hcomm hc s p (z, c)) θ
      ((mfderiv 𝓘(ℝ, ι → ℝ) I (fun w ↦ (commutingFlowAction hcomm hc w).toMul (s c))
        (Lp θ)).comp (Lp : TangentSpace 𝓘(ℝ, ι → ℝ) θ →L[ℝ]
          TangentSpace 𝓘(ℝ, ι → ℝ) (Lp θ))) := by
    rw [hΨ_theta]
    exact hact_diff.hasMFDerivAt.comp θ (Lp.hasMFDerivAt (x := θ))
  have hm2 := congrArg (fun L : TangentSpace 𝓘(ℝ, ι → ℝ) θ →L[ℝ]
      TangentSpace I (liouvilleAngleMap hcomm hc s p (θ, c)) ↦ L a) hΨ_has.mfderiv
  change mfderiv 𝓘(ℝ, ι → ℝ) I (fun z ↦ liouvilleAngleMap hcomm hc s p (z, c)) θ a =
      mfderiv 𝓘(ℝ, ι → ℝ) I (fun w ↦ (commutingFlowAction hcomm hc w).toMul (s c))
        (Lp θ) (Lp a) at hm2
  rw [hm2, mfderiv_commutingFlowAction_apply hcomm hc (s c) (Lp θ) (Lp a)]
  have hθ' : (commutingFlowAction hcomm hc (Lp θ)).toMul (s c) =
      liouvilleAngleMap hcomm hc s p (θ, c) := by
    simp only [liouvilleAngleMap_apply, ← hLθ θ]
  have ha' : Lp a = ∑ i, a i • p i c := (hLθ a).symm
  rw [ha']
  congr 1; ext j; exact congrArg (fun y ↦ (∑ i, a i • p i c) j • Y j y) hθ'

private lemma mdifferentiableAt_liouvilleAngleMap {s : (κ → ℝ) → M}
    {p : ι → (κ → ℝ) → ι → ℝ} {c : κ → ℝ} (hs : MDifferentiableAt 𝓘(ℝ, κ → ℝ) I s c)
    (hp : ∀ i, DifferentiableAt ℝ (p i) c) (θ : ι → ℝ) :
    MDifferentiableAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I
      (liouvilleAngleMap hcomm hc s p) (θ, c) := by
  have hu_diff : DifferentiableAt ℝ (fun q : (ι → ℝ) × (κ → ℝ) ↦ ∑ i, q.1 i • p i q.2) (θ, c) :=
    DifferentiableAt.fun_sum fun i _ ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).differentiableAt).smul
        ((hp i).comp (θ, c) differentiableAt_snd)
  have hu_mdiff : MDifferentiableAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) 𝓘(ℝ, ι → ℝ)
      (fun q : (ι → ℝ) × (κ → ℝ) ↦ ∑ i, q.1 i • p i q.2) (θ, c) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hu_diff.mdifferentiableAt
  have hact : MDifferentiableAt (𝓘(ℝ, ι → ℝ).prod I) I
      (fun p : (ι → ℝ) × M ↦ (commutingFlowAction hcomm hc p.1).toMul p.2)
      (∑ i, θ i • p i c, s c) :=
    (contMDiff_commutingFlowAction_uncurry hcomm hc).mdifferentiable (by simp) _
  exact hact.comp (θ, c) (hu_mdiff.prodMk (hs.comp (θ, c) mdifferentiableAt_snd))

/-- **Smoothness of `liouvilleTorusMap` on `univ ×ˢ t`.** -/
theorem contMDiffOn_liouvilleTorusMap {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ}
    {t : Set (κ → ℝ)} (ht : IsOpen t) (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t)
    (hp : ∀ i, ContDiffOn ℝ ∞ (p i) t)
    (hp_stab : ∀ c ∈ t, ∀ i, p i c ∈ commutingFlowStabilizer hcomm hc (s c)) :
    ContMDiffOn ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I ∞
      (liouvilleTorusMap hcomm hc s p) (univ ×ˢ t) := by
  intro ⟨θ, c⟩ ⟨_, hct⟩
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, (fun i ↦ (u i : AddCircle (1 : ℝ))) = θ :=
    ⟨fun i ↦ (QuotientAddGroup.mk_surjective (θ i)).choose,
      funext fun i ↦ (QuotientAddGroup.mk_surjective (θ i)).choose_spec⟩
  let π : (ι → ℝ) × (κ → ℝ) → UnitAddTorus ι × (κ → ℝ) :=
    Prod.map (fun w i ↦ (w i : AddCircle (1 : ℝ))) id
  have hπ : IsLocalDiffeomorphAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) ∞ π (u, c) :=
    (isLocalDiffeomorph_coe_unitAddTorus.prodMap
      (Diffeomorph.refl 𝓘(ℝ, κ → ℝ) (κ → ℝ) ∞).isLocalDiffeomorph) (u, c)
  have hπuc : π (u, c) = (θ, c) := Prod.ext hu rfl
  let Φ := hπ.localInverse
  have hΦ_uc : Φ (θ, c) = (u, c) := by
    simpa [hπuc] using hπ.localInverse_left_inv hπ.localInverse_mem_target
  have hΦ_cont : ContinuousAt Φ (θ, c) := by
    simpa [hπuc] using hπ.continuousAt_localInverse
  have hΦ_mem : ∀ᶠ q in 𝓝 (θ, c), Φ q ∈ univ ×ˢ t :=
    hΦ_cont.eventually_mem ((isOpen_univ.prod ht).mem_nhds (by rw [hΦ_uc]; exact ⟨trivial, hct⟩))
  have hΦ_inv : π ∘ Φ =ᶠ[𝓝 (θ, c)] id := by
    simpa [hπuc] using hπ.localInverse_eventuallyEq_right
  have heq : liouvilleTorusMap hcomm hc s p =ᶠ[𝓝 (θ, c)]
      liouvilleAngleMap hcomm hc s p ∘ Φ := by
    filter_upwards [hΦ_mem, hΦ_inv] with q hqm hqi
    have hq' : q = (fun i ↦ ((Φ q).1 i : AddCircle (1 : ℝ)), (Φ q).2) := by
      dsimp only [Function.comp_apply, π, Prod.map, id_eq] at hqi
      exact hqi.symm
    conv_lhs => rw [hq']
    exact liouvilleTorusMap_apply_coe hcomm hc (hp_stab _ hqm.2) _
  have hΦ_diff : ContMDiffAt ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ))
      (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) ∞ Φ (θ, c) := by
    simpa [hπuc] using hπ.contMDiffAt_localInverse
  have hA_diff : ContMDiffAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I ∞
      (liouvilleAngleMap hcomm hc s p) (Φ (θ, c)) :=
    (contMDiffOn_liouvilleAngleMap hcomm hc hs hp).contMDiffAt
      ((isOpen_univ.prod ht).mem_nhds (by rw [hΦ_uc]; exact ⟨trivial, hct⟩))
  exact ((hA_diff.comp (θ, c) hΦ_diff).congr_of_eventuallyEq heq).contMDiffWithinAt

/-- **Vertical differential of `liouvilleTorusMap` along the torus fiber.** -/
theorem mfderiv_liouvilleTorusMap_apply_fst_zero {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ}
    {t : Set (κ → ℝ)} (ht : IsOpen t) {c : κ → ℝ} (hct : c ∈ t)
    (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hp : ∀ i, ContDiffOn ℝ ∞ (p i) t)
    (hp_stab : ∀ c' ∈ t, ∀ i, p i c' ∈ commutingFlowStabilizer hcomm hc (s c'))
    (u a : ι → ℝ) :
    mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
        (liouvilleTorusMap hcomm hc s p) (fun i ↦ (u i : AddCircle (1 : ℝ)), c)
        ((a, (0 : κ → ℝ)) : TangentSpace
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ))
          (fun i ↦ (u i : AddCircle (1 : ℝ)), c)) =
      ∑ j, (∑ i, a i • p i c) j • Y j (liouvilleAngleMap hcomm hc s p (u, c)) := by
  let π : (ι → ℝ) × (κ → ℝ) → UnitAddTorus ι × (κ → ℝ) :=
    Prod.map (fun w i ↦ (w i : AddCircle (1 : ℝ))) id
  have heq : liouvilleTorusMap hcomm hc s p ∘ π =ᶠ[𝓝 (u, c)]
      liouvilleAngleMap hcomm hc s p := by
    have hcont : ContinuousAt π (u, c) :=
      (contMDiff_coe_unitAddTorus.continuous.prodMap continuous_id).continuousAt
    filter_upwards [hcont.eventually_mem ((isOpen_univ.prod ht).mem_nhds ⟨trivial, hct⟩)]
      with q hq
    exact liouvilleTorusMap_apply_coe hcomm hc (hp_stab _ hq.2) _
  have hT_diff : MDifferentiableAt ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
      (liouvilleTorusMap hcomm hc s p) (π (u, c)) :=
    ((contMDiffOn_liouvilleTorusMap hcomm hc ht hs hp hp_stab).contMDiffAt
      ((isOpen_univ.prod ht).mem_nhds ⟨trivial, hct⟩)).mdifferentiableAt (by simp)
  have hπ_has : HasMFDerivAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) π (u, c)
      ((ContinuousLinearMap.id ℝ (ι → ℝ)).prodMap (ContinuousLinearMap.id ℝ (κ → ℝ))) := by
    refine ((AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) u).prodMap (hasMFDerivAt_id c)).congr_mfderiv
      ?_
    rw [(AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) u).mfderiv, mfderiv_id]
    rfl
  have hcomp := (hT_diff.hasMFDerivAt.comp (u, c) hπ_has).mfderiv
  rw [heq.mfderiv_eq] at hcomp
  have hA_diff := mdifferentiableAt_liouvilleAngleMap hcomm hc
    ((hs.contMDiffAt (ht.mem_nhds hct)).mdifferentiableAt (by simp))
    (fun i ↦ ((hp i).contDiffAt (ht.mem_nhds hct)).differentiableAt (by simp)) u
  let ab : TangentSpace (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) (u, c) := (a, (0 : κ → ℝ))
  have heval := congrArg (· ab) hcomp
  have heval_rhs : ((mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
        (liouvilleTorusMap hcomm hc s p) (π (u, c))).comp
        ((ContinuousLinearMap.id ℝ (ι → ℝ)).prodMap (ContinuousLinearMap.id ℝ (κ → ℝ)))) ab =
      mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
        (liouvilleTorusMap hcomm hc s p) (fun i ↦ (u i : AddCircle (1 : ℝ)), c)
        ((a, (0 : κ → ℝ)) : TangentSpace
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ))
          (fun i ↦ (u i : AddCircle (1 : ℝ)), c)) := rfl
  have hpt : liouvilleTorusMap hcomm hc s p (π (u, c)) = liouvilleAngleMap hcomm hc s p (u, c) :=
    heq.self_of_nhds
  have hcast : ((tangentSpaceCast I (liouvilleAngleMap hcomm hc s p (u, c))
        (liouvilleTorusMap hcomm hc s p (π (u, c)))
        (mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I (liouvilleAngleMap hcomm hc s p) (u, c)
          ab) : TangentSpace I _) : E) =
      (mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I (liouvilleAngleMap hcomm hc s p) (u, c)
        ab : E) :=
    eq_of_heq (TauCeti.heq_tangentSpaceCast hpt.symm _)
  have heval' : (mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
        (liouvilleTorusMap hcomm hc s p) (fun i ↦ (u i : AddCircle (1 : ℝ)), c)
        ((a, (0 : κ → ℝ)) : TangentSpace
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ))
          (fun i ↦ (u i : AddCircle (1 : ℝ)), c)) : E) =
      (mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I (liouvilleAngleMap hcomm hc s p) (u, c)
        ab : E) :=
    (congrArg (fun x ↦ (x : E)) heval_rhs).symm.trans ((congrArg (fun x ↦ (x : E)) heval.symm).trans
      hcast)
  have hprod := mfderiv_prod_eq_add_apply (f := liouvilleAngleMap hcomm hc s p) (p := (u, c))
    (v := ((a, (0 : TangentSpace 𝓘(ℝ, κ → ℝ) c)) :
      TangentSpace (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) (u, c))) hA_diff
  dsimp only at hprod
  rw [show ((a, (0 : TangentSpace 𝓘(ℝ, κ → ℝ) c)) :
      TangentSpace (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) (u, c)) = ab from rfl,
    map_zero, add_zero] at hprod
  exact heval'.trans (hprod.trans (mfderiv_liouvilleAngleMap_fst_slice hcomm hc s p c u a))

include hF in
/-- **`liouvilleTorusMap` is a local diffeomorphism** on `univ ×ˢ t`. -/
theorem isLocalDiffeomorphAt_liouvilleTorusMap
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
    {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {t : Set (κ → ℝ)} (ht : IsOpen t) {c : κ → ℝ}
    (hct : c ∈ t) (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s t) (hFs : ∀ c' ∈ t, F (s c') = c')
    (hp : ∀ i, ContDiffOn ℝ ∞ (p i) t)
    (hp_stab : ∀ c' ∈ t, ∀ i, p i c' ∈ commutingFlowStabilizer hcomm hc (s c'))
    (hli_p : LinearIndependent ℝ fun i ↦ p i c)
    (hli_Y : LinearIndependent ℝ fun i ↦ Y i (s c)) (θ : UnitAddTorus ι) :
    IsLocalDiffeomorphAt ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I ∞
      (liouvilleTorusMap hcomm hc s p) (θ, c) := by
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, (fun i ↦ (u i : AddCircle (1 : ℝ))) = θ :=
    ⟨fun i ↦ (QuotientAddGroup.mk_surjective (θ i)).choose,
      funext fun i ↦ (QuotientAddGroup.mk_surjective (θ i)).choose_spec⟩
  let π : (ι → ℝ) × (κ → ℝ) → UnitAddTorus ι × (κ → ℝ) :=
    Prod.map (fun w i ↦ (w i : AddCircle (1 : ℝ))) id
  have heq : liouvilleTorusMap hcomm hc s p ∘ π =ᶠ[𝓝 (u, c)]
      liouvilleAngleMap hcomm hc s p := by
    have hcont : ContinuousAt π (u, c) :=
      (contMDiff_coe_unitAddTorus.continuous.prodMap continuous_id).continuousAt
    filter_upwards [hcont.eventually_mem ((isOpen_univ.prod ht).mem_nhds ⟨trivial, hct⟩)]
      with q hq
    exact liouvilleTorusMap_apply_coe hcomm hc (hp_stab _ hq.2) _
  have hT_diff : MDifferentiableAt ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
      (liouvilleTorusMap hcomm hc s p) (θ, c) :=
    ((contMDiffOn_liouvilleTorusMap hcomm hc ht hs hp hp_stab).contMDiffAt
      ((isOpen_univ.prod ht).mem_nhds ⟨trivial, hct⟩)).mdifferentiableAt (by simp)
  have hπ_has : HasMFDerivAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) π (u, c)
      ((ContinuousLinearMap.id ℝ (ι → ℝ)).prodMap (ContinuousLinearMap.id ℝ (κ → ℝ))) := by
    refine ((AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) u).prodMap (hasMFDerivAt_id c)).congr_mfderiv
      ?_
    rw [(AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) u).mfderiv, mfderiv_id]
    rfl
  have hπuc : π (u, c) = (θ, c) := Prod.ext hu rfl
  have hcomp := ((hπuc ▸ hT_diff).hasMFDerivAt.comp (u, c) hπ_has).mfderiv
  rw [heq.mfderiv_eq] at hcomp
  have hinjA := injective_mfderiv_liouvilleAngleMap hcomm hc hF hFY
    ((hs.contMDiffAt (ht.mem_nhds hct)).mdifferentiableAt (by simp))
    (eventually_of_mem (ht.mem_nhds hct) hFs)
    (fun i ↦ ((hp i).contDiffAt (ht.mem_nhds hct)).differentiableAt (by simp)) hli_p hli_Y u
  have hinjT : Injective (mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
      (liouvilleTorusMap hcomm hc s p) (θ, c)) := by
    intro v w hvw
    let v' : TangentSpace (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) (u, c) := (v.1, v.2)
    let w' : TangentSpace (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) (u, c) := (w.1, w.2)
    have hcomp_v := congrArg (· v') hcomp
    have hcomp_w := congrArg (· w') hcomp
    have hLv : (mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
          (liouvilleTorusMap hcomm hc s p) (π (u, c)) ∘SL
          ((ContinuousLinearMap.id ℝ (ι → ℝ)).prodMap (ContinuousLinearMap.id ℝ (κ → ℝ)))) v' =
        mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
          (liouvilleTorusMap hcomm hc s p) (π (u, c)) (hπuc ▸ v) := by
      cases hπuc; cases v; rfl
    have hLw : (mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
          (liouvilleTorusMap hcomm hc s p) (π (u, c)) ∘SL
          ((ContinuousLinearMap.id ℝ (ι → ℝ)).prodMap (ContinuousLinearMap.id ℝ (κ → ℝ)))) w' =
        mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
          (liouvilleTorusMap hcomm hc s p) (π (u, c)) (hπuc ▸ w) := by
      cases hπuc; cases w; rfl
    have hv' : mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I (liouvilleAngleMap hcomm hc s p)
        (u, c) v' = mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I
        (liouvilleAngleMap hcomm hc s p) (u, c) w' := by
      apply (tangentSpaceCast I (liouvilleAngleMap hcomm hc s p (u, c))
        ((liouvilleTorusMap hcomm hc s p ∘ π) (u, c))).injective
      have hLHS : ((tangentSpaceCast I (liouvilleAngleMap hcomm hc s p (u, c))
            ((liouvilleTorusMap hcomm hc s p ∘ π) (u, c))).toContinuousLinearMap.comp
            (mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I
              (liouvilleAngleMap hcomm hc s p) (u, c))) v' =
          mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
            (liouvilleTorusMap hcomm hc s p) (π (u, c)) (hπuc ▸ v) :=
        hcomp_v.trans hLv
      have hRHS : ((tangentSpaceCast I (liouvilleAngleMap hcomm hc s p (u, c))
            ((liouvilleTorusMap hcomm hc s p ∘ π) (u, c))).toContinuousLinearMap.comp
            (mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ)) I
              (liouvilleAngleMap hcomm hc s p) (u, c))) w' =
          mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
            (liouvilleTorusMap hcomm hc s p) (π (u, c)) (hπuc ▸ w) :=
        hcomp_w.trans hLw
      refine hLHS.trans (Eq.trans ?_ hRHS.symm)
      cases hπuc
      exact hvw
    have hv'w' := hinjA hv'
    exact Prod.ext (congrArg Prod.fst hv'w') (congrArg Prod.snd hv'w')
  have hfin : finrank ℝ ((ι → ℝ) × (κ → ℝ)) = finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, hdim]
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiffOn_liouvilleTorusMap hcomm hc ht hs hp hp_stab) (isOpen_univ.prod ht) ⟨trivial, hct⟩
    BoundarylessManifold.isInteriorPoint (by simp) hinjT hfin

include hF in
/-- **Local Liouville torus bundle chart near a compact regular connected component.** -/
theorem exists_liouvilleTorusChart_of_isCompact
    (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
    (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, LinearIndependent ℝ fun i ↦ Y i y)
    (hK : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    ∃ (B : Set (κ → ℝ)) (_hB : IsOpen B) (s : (κ → ℝ) → M) (p : ι → (κ → ℝ) → ι → ℝ),
      F x ∈ B ∧ IsPreconnected B ∧ s (F x) = x ∧
        ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s B ∧ (∀ c ∈ B, F (s c) = c) ∧
        (∀ i, ContDiffOn ℝ ∞ (p i) B) ∧ (∀ c ∈ B, LinearIndependent ℝ fun i ↦ p i c) ∧
        (∀ c ∈ B, commutingFlowStabilizer hcomm hc (s c) =
          AddSubgroup.closure (range fun i ↦ p i c)) ∧
        (∀ c ∈ B, LinearIndependent ℝ fun i ↦ Y i (s c)) := by
  have hx := hreg x (mem_connectedComponentIn rfl)
  obtain ⟨t, ht, hxt, s, hsx, hs, hFs⟩ :=
    hx.exists_contMDiffOn_section hF.contMDiffOn isOpen_univ (mem_univ x) (by simp)
  obtain ⟨p, hp⟩ := exists_commutingFlowStabilizer_section_eq_closure_of_isCompact
    hF hcomm hc hdim hFY hreg hli hK ht hxt hsx hs hFs
  have hli_ev := eventually_linearIndependent_comp_section
    (hli x (mem_connectedComponentIn rfl)) ht hxt hsx hs
  have hmem : ∀ᶠ c in 𝓝 (F x), c ∈ t ∧
      ((∀ i, ContDiffAt ℝ ∞ (p i) c) ∧ LinearIndependent ℝ (fun i ↦ p i c) ∧
        commutingFlowStabilizer hcomm hc (s c) = AddSubgroup.closure (range fun i ↦ p i c)) ∧
      LinearIndependent ℝ (fun i ↦ Y i (s c)) :=
    (eventually_of_mem (ht.mem_nhds hxt) fun _ h ↦ h).and (hp.and hli_ev)
  obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_ball.mem_iff.1 hmem
  refine ⟨Metric.ball (F x) r, Metric.isOpen_ball, s, p, Metric.mem_ball_self hr0,
    (convex_ball (F x) r).isPreconnected, hsx,
    hs.mono fun c hc ↦ (hr hc).1, fun c hc ↦ hFs c (hr hc).1,
    fun i c hc ↦ ((hr hc).2.1.1 i).contDiffWithinAt,
    fun c hc ↦ (hr hc).2.1.2.1, fun c hc ↦ (hr hc).2.1.2.2, fun c hc ↦ (hr hc).2.2⟩

end WithF

section BundleChart

variable [Fintype κ] {F : M → κ → ℝ} (hF : ContMDiff I 𝓘(ℝ, κ → ℝ) ∞ F)
  (hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E)
  (hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0)
  {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {B : Set (κ → ℝ)} (hB : IsOpen B)
  (hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s B) (hFs : ∀ c ∈ B, F (s c) = c)
  (hp : ∀ i, ContDiffOn ℝ ∞ (p i) B)
  (hli_p : ∀ c ∈ B, LinearIndependent ℝ fun i ↦ p i c)
  (hcl : ∀ c ∈ B, commutingFlowStabilizer hcomm hc (s c) =
    AddSubgroup.closure (range fun i ↦ p i c))
  (hli_Y : ∀ c ∈ B, LinearIndependent ℝ fun i ↦ Y i (s c))

omit [Fintype κ] in
include hcl in
private lemma mem_stabilizer_of_hcl {c : κ → ℝ} (hcB : c ∈ B) (i : ι) :
    p i c ∈ commutingFlowStabilizer hcomm hc (s c) :=
  hcl c hcB ▸ AddSubgroup.subset_closure (mem_range_self i)

include hF hdim hFY hB hs hFs hp hli_p hcl hli_Y

/-- **Local diffeomorphism on `univ ×ˢ B`.** -/
theorem isLocalDiffeomorphOn_liouvilleTorusMap :
    IsLocalDiffeomorphOn ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I ∞
      (liouvilleTorusMap hcomm hc s p) (univ ×ˢ B) := by
  rintro ⟨⟨θ, c⟩, ⟨_, hcB⟩⟩
  exact isLocalDiffeomorphAt_liouvilleTorusMap hcomm hc hF hdim hFY hB hcB hs hFs hp
    (fun c' hc' ↦ mem_stabilizer_of_hcl hcomm hc hcl hc') (hli_p c hcB) (hli_Y c hcB) θ

/-- **Partial diffeomorphism induced by `liouvilleTorusMap` on `univ ×ˢ B`.** -/
def liouvilleTorusPartialDiffeomorph :
    PartialDiffeomorph ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
      (UnitAddTorus ι × (κ → ℝ)) M ∞ :=
  (isLocalDiffeomorphOn_liouvilleTorusMap hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
    hli_Y).partialDiffeomorphOfInjOn (isOpen_univ.prod hB)
    (injOn_liouvilleTorusMap hcomm hc hF hFY hFs hli_p hcl)

theorem isOpen_image_liouvilleTorusMap :
    IsOpen (liouvilleTorusMap hcomm hc s p '' (univ ×ˢ B)) := by
  rw [← IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target
    (isLocalDiffeomorphOn_liouvilleTorusMap hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y)
    (isOpen_univ.prod hB) (injOn_liouvilleTorusMap hcomm hc hF hFY hFs hli_p hcl)]
  exact PartialDiffeomorph.open_target _

/-- **Tubular neighborhood** covered by the torus-bundle chart. -/
def liouvilleTorusTarget : Opens M :=
  ⟨liouvilleTorusMap hcomm hc s p '' (univ ×ˢ B),
    isOpen_image_liouvilleTorusMap hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y⟩

@[simp]
theorem coe_liouvilleTorusTarget :
    (liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y : Set M) =
      liouvilleTorusMap hcomm hc s p '' (univ ×ˢ B) := by
  dsimp only [liouvilleTorusTarget]
  rfl

/-- **Liouville torus bundle chart**: a smooth diffeomorphism
`UnitAddTorus ι × ⟨B, hB⟩ ≃ₘ^∞ liouvilleTorusTarget`. -/
def liouvilleTorusChart :
    (UnitAddTorus ι × (⟨B, hB⟩ : Opens (κ → ℝ))) ≃ₘ^∞⟮
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ), I⟯
      liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y :=
  let Φ := liouvilleTorusPartialDiffeomorph hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  have hsrc : Φ.source = univ ×ˢ B :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _
  have htgt : Φ.target = liouvilleTorusMap hcomm hc s p '' (univ ×ˢ B) :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  have hcoe : ⇑Φ = liouvilleTorusMap hcomm hc s p :=
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
  have hy_mem : ∀ y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y,
      y.1 ∈ Φ.target := fun y ↦ by rw [htgt]; exact y.2
  { toFun := fun q ↦
      ⟨liouvilleTorusMap hcomm hc s p (q.1, q.2.1), ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩, rfl⟩⟩
    invFun := fun y ↦
      ((Φ.symm y.1).1, ⟨(Φ.symm y.1).2, (hsrc ▸ Φ.map_target (hy_mem y)).2⟩)
    left_inv := fun q ↦ by
      have hq : (q.1, q.2.1) ∈ Φ.source := hsrc.symm ▸ ⟨trivial, q.2.2⟩
      have hL : Φ.symm (liouvilleTorusMap hcomm hc s p (q.1, q.2.1)) = (q.1, q.2.1) := by
        simpa [← hcoe] using Φ.left_inv hq
      have h1 : (Φ.symm (liouvilleTorusMap hcomm hc s p (q.1, q.2.1))).1 = q.1 :=
        congrArg Prod.fst hL
      have h2 : (Φ.symm (liouvilleTorusMap hcomm hc s p (q.1, q.2.1))).2 = q.2.1 :=
        congrArg Prod.snd hL
      exact Prod.ext h1 (Subtype.ext h2)
    right_inv := fun y ↦ by
      have hR : liouvilleTorusMap hcomm hc s p (Φ.symm y.1) = y.1 := by
        simpa [← hcoe] using Φ.right_inv (hy_mem y)
      exact Subtype.ext hR
    contMDiff_toFun := by
      refine (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 fun q ↦ ?_
      have hcont_snd : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ))
          𝓘(ℝ, κ → ℝ) ∞ (fun z : UnitAddTorus ι × (⟨B, hB⟩ : Opens (κ → ℝ)) ↦ z.2.1) :=
        contMDiff_subtype_val.comp contMDiff_snd
      have hmap : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ))
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) ∞
          (fun z : UnitAddTorus ι × (⟨B, hB⟩ : Opens (κ → ℝ)) ↦ (z.1, z.2.1)) :=
        contMDiff_fst.prodMk hcont_snd
      exact ((contMDiffOn_liouvilleTorusMap hcomm hc hB hs hp
          (fun c' hc' ↦ mem_stabilizer_of_hcl hcomm hc hcl hc')).contMDiffAt
        ((isOpen_univ.prod hB).mem_nhds ⟨trivial, q.2.2⟩)).comp q hmap.contMDiffAt
    contMDiff_invFun := by
      have hsub_cont : ContMDiff I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) ∞
          (fun y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
            Φ.symm y.1) := fun y ↦
        (Φ.symm.contMDiffOn y.1 (hy_mem y)).contMDiffAt
          (Φ.open_target.mem_nhds (hy_mem y)) |>.comp y contMDiff_subtype_val.contMDiffAt
      refine (contMDiff_fst.comp hsub_cont).prodMk ?_
      exact (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_snd.comp hsub_cont) }

@[simp]
theorem liouvilleTorusChart_apply_coe (θ : UnitAddTorus ι) (c : (⟨B, hB⟩ : Opens (κ → ℝ))) :
    (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (θ, c) : M) =
      liouvilleTorusMap hcomm hc s p (θ, c.1) := by
  dsimp only [liouvilleTorusChart]
  rfl

theorem liouvilleTorusChart_apply_coe_pi (u : ι → ℝ) (c : (⟨B, hB⟩ : Opens (κ → ℝ))) :
    (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
        (fun i ↦ (u i : AddCircle (1 : ℝ)), c) : M) =
      liouvilleAngleMap hcomm hc s p (u, c.1) :=
  liouvilleTorusMap_apply_coe hcomm hc (fun i ↦ mem_stabilizer_of_hcl hcomm hc hcl c.2 i) u

theorem apply_liouvilleTorusChart_coe (θ : UnitAddTorus ι) (c : (⟨B, hB⟩ : Opens (κ → ℝ))) :
    F (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (θ, c) : M) = c.1 := by
  rw [liouvilleTorusChart_apply_coe, apply_liouvilleTorusMap hcomm hc hF hFY, hFs c.1 c.2]

theorem mem_liouvilleTorusTarget_section {c : κ → ℝ} (hcB : c ∈ B) :
    s c ∈ (liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y : Set M) := by
  rw [coe_liouvilleTorusTarget]
  refine ⟨(0, c), ⟨trivial, hcB⟩, ?_⟩
  have h0 : (fun i : ι ↦ ((0 : ℝ) : AddCircle (1 : ℝ))) = 0 :=
    funext fun _ ↦ QuotientAddGroup.mk_zero _
  rw [← h0, liouvilleTorusMap_apply_coe hcomm hc (fun i ↦ mem_stabilizer_of_hcl hcomm hc hcl hcB i)]
  simp [liouvilleAngleMap_apply]

@[simp]
theorem liouvilleTorusChart_symm_snd_coe
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) :
    ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm y).2.1 =
      F (y : M) := by
  set e := liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  obtain ⟨⟨θ, c⟩, hq⟩ := e.surjective y
  rw [← hq]
  change (e.symm (e (θ, c))).2.1 = F (e (θ, c) : M)
  rw [e.symm_apply_apply]
  exact (apply_liouvilleTorusChart_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y θ c).symm

@[simp]
theorem liouvilleTorusChart_symm_section {c : κ → ℝ} (hcB : c ∈ B) :
    (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm
        ⟨s c, mem_liouvilleTorusTarget_section hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
          hli_Y hcB⟩ =
      (0, ⟨c, hcB⟩) := by
  set e := liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  apply e.injective
  apply Subtype.ext
  change ((e (e.symm ⟨s c, _⟩) : M)) = (e (0, ⟨c, hcB⟩) : M)
  rw [e.apply_symm_apply, liouvilleTorusChart_apply_coe]
  have h0 : (fun i : ι ↦ ((0 : ℝ) : AddCircle (1 : ℝ))) = 0 :=
    funext fun _ ↦ QuotientAddGroup.mk_zero _
  rw [← h0, liouvilleTorusMap_apply_coe hcomm hc (fun i ↦ mem_stabilizer_of_hcl hcomm hc hcl hcB i)]
  simp [liouvilleAngleMap_apply]

omit hB hs hp hli_Y in
/-- When fibers of `F` over `B` are connected and regular with linearly independent `Y i`,
the bundle chart covers the entire preimage `F ⁻¹' B`. -/
theorem image_liouvilleTorusMap_eq_preimage
    (hreg : ∀ y ∈ F ⁻¹' B, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli_all : ∀ y ∈ F ⁻¹' B, LinearIndependent ℝ fun i ↦ Y i y)
    (hconn : ∀ c ∈ B, IsConnected (F ⁻¹' {c})) :
    liouvilleTorusMap hcomm hc s p '' (univ ×ˢ B) = F ⁻¹' B := by
  classical
  ext y
  constructor
  · rintro ⟨⟨θ, c⟩, ⟨_, hcB⟩, rfl⟩
    rw [mem_preimage, apply_liouvilleTorusMap hcomm hc hF hFY, hFs c hcB]
    exact hcB
  · intro hy
    set c := F y
    have hcB : c ∈ B := hy
    have hs_mem : s c ∈ F ⁻¹' {c} := hFs c hcB
    have hcomp : connectedComponentIn (F ⁻¹' {c}) (s c) = F ⁻¹' {c} :=
      (hconn c hcB).isPreconnected.connectedComponentIn hs_mem
    have hreg_c : ∀ z ∈ connectedComponentIn (F ⁻¹' {F (s c)}) (s c),
        IsRegularPoint I 𝓘(ℝ, κ → ℝ) F z := by
      intro z hz
      rw [hFs c hcB, hcomp] at hz
      have hzB : z ∈ F ⁻¹' B := show F z ∈ B from hz.symm ▸ hcB
      exact hreg z hzB
    have hli_c : ∀ z ∈ connectedComponentIn (F ⁻¹' {F (s c)}) (s c),
        LinearIndependent ℝ fun i ↦ Y i z := by
      intro z hz
      rw [hFs c hcB, hcomp] at hz
      have hzB : z ∈ F ⁻¹' B := show F z ∈ B from hz.symm ▸ hcB
      exact hli_all z hzB
    have hy_comp : y ∈ connectedComponentIn (F ⁻¹' {F (s c)}) (s c) := by
      rw [hFs c hcB, hcomp]
      rfl
    obtain ⟨v, hv⟩ :=
      exists_commutingFlowAction_apply_eq hF hcomm hc hdim hFY hreg_c hli_c hy_comp
    let b := basisOfPiSpaceOfLinearIndependent (hli_p c hcB)
    let θ : ι → ℝ := fun i ↦ b.repr v i
    have hv_eq : ∑ i, θ i • p i c = v := by
      have hsum := b.sum_repr v
      simp only [b, coe_basisOfPiSpaceOfLinearIndependent] at hsum
      exact hsum
    refine ⟨(fun i ↦ (θ i : AddCircle (1 : ℝ)), c), ⟨trivial, hcB⟩, ?_⟩
    rw [liouvilleTorusMap_apply_coe hcomm hc (fun i ↦ mem_stabilizer_of_hcl hcomm hc hcl hcB i),
      liouvilleAngleMap_apply, hv_eq, hv]

/-- Under connected regular fibers over `B`, `liouvilleTorusTarget` equals `F ⁻¹' B`. -/
theorem coe_liouvilleTorusTarget_eq_preimage
    (hreg : ∀ y ∈ F ⁻¹' B, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F y)
    (hli_all : ∀ y ∈ F ⁻¹' B, LinearIndependent ℝ fun i ↦ Y i y)
    (hconn : ∀ c ∈ B, IsConnected (F ⁻¹' {c})) :
    (liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y : Set M) =
      F ⁻¹' B :=
  (coe_liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).trans
    (image_liouvilleTorusMap_eq_preimage hcomm hc hF hdim hFY hFs hli_p hcl hreg hli_all hconn)

/-! ### Canonical torus action on the tubular neighborhood -/

/-- **Canonical torus action** of `UnitAddTorus ι` on `liouvilleTorusTarget` induced by
`liouvilleTorusChart`. -/
@[instance_reducible]
def liouvilleTorusAction :
    AddAction (UnitAddTorus ι)
      (liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) where
  vadd θ y :=
    let e := liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
    e (θ + (e.symm y).1, (e.symm y).2)
  zero_vadd y := by
    change liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
      (0 + ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm y).1,
        ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm y).2) = y
    rw [zero_add, Prod.eta]
    exact (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y).apply_symm_apply y
  add_vadd θ₁ θ₂ y := by
    change liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
        (θ₁ + θ₂ + ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
          hli_Y).symm y).1,
        ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm y).2) =
      liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
        (θ₁ + ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm
          (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
            (θ₂ + ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
              hli_Y).symm y).1,
            ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
              hli_Y).symm y).2))).1,
        ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm
          (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
            (θ₂ + ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
              hli_Y).symm y).1,
            ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
              hli_Y).symm y).2))).2)
    rw [(liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm_apply_apply,
      add_assoc]

@[simp]
theorem liouvilleTorusChart_symm_vadd (θ : UnitAddTorus ι)
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) :
    (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm
        ((liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ y) =
      (θ + ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
        hli_Y).symm y).1,
      ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm y).2) :=
  (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm_apply_apply _

theorem liouvilleTorusAction_vadd_chart (θ φ : UnitAddTorus ι) (c : (⟨B, hB⟩ : Opens (κ → ℝ))) :
    (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ
        (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (φ, c)) =
      liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (θ + φ, c) := by
  change liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
      (θ + ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm
        (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (φ, c))).1,
      ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm
        (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (φ, c))).2) =
    liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (θ + φ, c)
  rw [(liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).symm_apply_apply]

theorem liouvilleTorusAction_vadd_coe_pi (w : ι → ℝ)
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) :
    (((liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd
        (fun i ↦ (w i : AddCircle (1 : ℝ))) y :
        liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) : M) =
      (commutingFlowAction hcomm hc (∑ i, w i • p i (F (y : M)))).toMul (y : M) := by
  let e := liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  obtain ⟨⟨φ, c⟩, hy⟩ := e.surjective y
  change e (φ, c) = y at hy
  rw [← hy]
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, (fun i ↦ (u i : AddCircle (1 : ℝ))) = φ :=
    ⟨fun i ↦ (QuotientAddGroup.mk_surjective (φ i)).choose,
      funext fun i ↦ (QuotientAddGroup.mk_surjective (φ i)).choose_spec⟩
  have heq : (fun i ↦ (w i : AddCircle (1 : ℝ))) + φ =
      fun i ↦ ((u + w) i : AddCircle (1 : ℝ)) := by
    funext i
    rw [← hu, Pi.add_apply]
    simp [add_comm]
  have h1 : (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd
        (fun i ↦ (w i : AddCircle (1 : ℝ))) (e (φ, c)) =
      e ((fun i ↦ (w i : AddCircle (1 : ℝ))) + φ, c) :=
    liouvilleTorusAction_vadd_chart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
      (fun i ↦ (w i : AddCircle (1 : ℝ))) φ c
  rw [congrArg Subtype.val h1, heq]
  dsimp only [e]
  have hFc :=
    apply_liouvilleTorusChart_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y φ c
  rw [liouvilleTorusChart_apply_coe_pi, hFc, ← hu, liouvilleTorusChart_apply_coe_pi,
    commutingFlowAction_apply_liouvilleAngleMap]

/-- **Smoothness of the canonical torus action.** -/
theorem contMDiff_liouvilleTorusAction_uncurry :
    ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod I) I ∞
      (fun q : UnitAddTorus ι ×
          liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
        (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd q.1 q.2) := by
  let e := liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  have hfst : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod I)
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞
      (fun q : UnitAddTorus ι ×
          liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
        q.1 + (e.symm q.2).1) := by
    refine contMDiff_pi_iff.2 fun i ↦ ?_
    have hq1 : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod I) 𝓘(ℝ) ∞
        (fun q : UnitAddTorus ι ×
            liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦ q.1 i) :=
      (contMDiff_apply (Mi := fun _ : ι ↦ AddCircle (1 : ℝ)) (i := i)).comp contMDiff_fst
    have hq2 : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod I) 𝓘(ℝ) ∞
        (fun q : UnitAddTorus ι ×
            liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
          (e.symm q.2).1 i) :=
      (contMDiff_apply (Mi := fun _ : ι ↦ AddCircle (1 : ℝ)) (i := i)).comp
        (contMDiff_fst.comp (e.symm.contMDiff.comp contMDiff_snd))
    exact hq1.add hq2
  have hsnd : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod I) 𝓘(ℝ, κ → ℝ) ∞
      (fun q : UnitAddTorus ι ×
          liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
        (e.symm q.2).2) :=
    contMDiff_snd.comp (e.symm.contMDiff.comp contMDiff_snd)
  exact e.contMDiff.comp (hfst.prodMk hsnd)

theorem contMDiff_liouvilleTorusAction_vadd (θ : UnitAddTorus ι) :
    ContMDiff I I ∞
      (fun y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
        (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ y) := by
  change ContMDiff I I ∞
    ((fun q : UnitAddTorus ι ×
        liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
      (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd q.1 q.2) ∘
      fun y ↦ (θ, y))
  exact (contMDiff_liouvilleTorusAction_uncurry hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
    hli_Y).comp (contMDiff_const.prodMk contMDiff_id)

theorem contMDiff_liouvilleTorusAction_orbit
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) :
    ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) I ∞
      (fun θ : UnitAddTorus ι ↦
        (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ y) := by
  change ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) I ∞
    ((fun q : UnitAddTorus ι ×
        liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
      (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd q.1 q.2) ∘
      fun θ ↦ (θ, y))
  exact (contMDiff_liouvilleTorusAction_uncurry hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
    hli_Y).comp (contMDiff_id.prodMk contMDiff_const)

/-- **Each torus element acts by a smooth diffeomorphism on `liouvilleTorusTarget`.** -/
def liouvilleTorusActionDiffeomorph (θ : UnitAddTorus ι) :
    liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ≃ₘ^∞⟮I, I⟯
      liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y where
  toFun := (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ
  invFun := (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd (-θ)
  left_inv y := by
    have h1 := (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y).add_vadd (-θ) θ y
    have h0 := (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y).zero_vadd y
    exact h1.symm.trans (by rw [neg_add_cancel]; exact h0)
  right_inv y := by
    have h1 := (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y).add_vadd θ (-θ) y
    have h0 := (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y).zero_vadd y
    exact h1.symm.trans (by rw [add_neg_cancel]; exact h0)
  contMDiff_toFun :=
    contMDiff_liouvilleTorusAction_vadd hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y θ
  contMDiff_invFun :=
    contMDiff_liouvilleTorusAction_vadd hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (-θ)

/-- **Freeness of `liouvilleTorusAction`.** -/
theorem vadd_left_injective_liouvilleTorusAction
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) :
    Injective (fun θ : UnitAddTorus ι ↦
      (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ y) := by
  intro θ₁ θ₂ h
  let e := liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  have h1 := congrArg (fun z ↦ (e.symm z).1) h
  rw [liouvilleTorusChart_symm_vadd, liouvilleTorusChart_symm_vadd] at h1
  exact add_right_cancel h1

theorem liouvilleTorusAction_vadd_eq_self_iff (θ : UnitAddTorus ι)
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) :
    (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ y = y ↔
      θ = 0 := by
  constructor
  · intro h
    apply vadd_left_injective_liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y y
    exact h.trans ((liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y).zero_vadd y).symm
  · rintro rfl
    exact (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).zero_vadd y

/-- **`liouvilleTorusAction` preserves `F`.** -/
theorem apply_liouvilleTorusAction_coe (θ : UnitAddTorus ι)
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) :
    F (((liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ y :
        liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) : M) =
      F (y : M) := by
  obtain ⟨⟨φ, c⟩, hy⟩ :=
    (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).surjective y
  change (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (φ, c)) = y at hy
  rw [← hy, liouvilleTorusAction_vadd_chart]
  exact (apply_liouvilleTorusChart_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
    (θ + φ) c).trans
    (apply_liouvilleTorusChart_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y φ c).symm

/-- **`liouvilleTorusAction` preserves every vector field `Y i`.** -/
theorem mfderiv_liouvilleTorusAction_Y (θ : UnitAddTorus ι)
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) (i : ι) :
    mfderiv I I
        (fun z ↦ (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
          hli_Y).vadd θ z) y (Y i (y : M)) =
      Y i (((liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ y :
        liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) : M) := by
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, (fun k ↦ (w k : AddCircle (1 : ℝ))) = θ :=
    ⟨fun k ↦ (QuotientAddGroup.mk_surjective (θ k)).choose,
      funext fun k ↦ (QuotientAddGroup.mk_surjective (θ k)).choose_spec⟩
  let W := liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  let ψ : W → W :=
    (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ
  let P : (κ → ℝ) → ι → ℝ := fun c ↦ ∑ k, w k • p k c
  let h : W → ι → ℝ := P ∘ (F ∘ Subtype.val)
  have hcomp_eq : (Subtype.val ∘ ψ : W → M) =
      fun z ↦ (commutingFlowAction hcomm hc (h z)).toMul (z : M) := by
    funext z
    dsimp only [Function.comp_apply, ψ, h, P]
    rw [← hw]
    exact liouvilleTorusAction_vadd_coe_pi hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y w z
  have hyB : F (y : M) ∈ B := by
    rw [← liouvilleTorusChart_symm_snd_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y y]
    exact ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y).symm y).2.2
  have hF_diff : MDifferentiableAt I 𝓘(ℝ, κ → ℝ) (F ∘ Subtype.val : W → κ → ℝ) y :=
    ((hF.contMDiffAt (x := (y : M))).comp y
      (contMDiff_subtype_val (n := ∞)).contMDiffAt).mdifferentiableAt (by simp)
  have hP_diff : DifferentiableAt ℝ P (F (y : M)) :=
    DifferentiableAt.fun_sum fun k _ ↦
      ((hp k).contDiffAt (hB.mem_nhds hyB)).differentiableAt (by simp) |>.const_smul (w k)
  have hP_mdiff : MDifferentiableAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ι → ℝ) P (F (y : M)) :=
    hP_diff.mdifferentiableAt
  have hh_diff : MDifferentiableAt I 𝓘(ℝ, ι → ℝ) h y := hP_mdiff.comp y hF_diff
  let vy : TangentSpace I y := Y i (y : M)
  have hh_deriv : mfderiv I 𝓘(ℝ, ι → ℝ) h y vy = 0 := by
    have hcd := (hP_mdiff.hasMFDerivAt.comp y hF_diff.hasMFDerivAt).mfderiv
    have hFY_sub : mfderiv I 𝓘(ℝ, κ → ℝ) (F ∘ Subtype.val : W → κ → ℝ) y vy = 0 :=
      (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := W) (f := F) (x := y) vy).trans
        (hFY i y.1)
    calc mfderiv I 𝓘(ℝ, ι → ℝ) h y vy
        = (mfderiv 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ι → ℝ) P (F (y : M)))
            (mfderiv I 𝓘(ℝ, κ → ℝ) (F ∘ Subtype.val : W → κ → ℝ) y vy) :=
          congrArg (· vy) hcd
      _ = 0 := by rw [hFY_sub, map_zero]
  have hg_diff : MDifferentiableAt I I (Subtype.val : W → M) y :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hg_deriv : mfderiv I I (Subtype.val : W → M) y vy = Y i (y : M) := by
    have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (J := I) (I := I) (U := W) (f := (id : M → M)) (x := y) vy
    change mfderiv I I (Subtype.val : W → M) y vy = Y i (y : M)
    rw [show (Subtype.val : W → M) = id ∘ Subtype.val from rfl, h1, mfderiv_id]
    rfl
  have hchain := mfderiv_commutingFlowAction_comp hcomm hc hh_diff hg_diff vy
  have hderiv_fun : mfderiv I I (Subtype.val ∘ ψ : W → M) y vy =
      mfderiv I I (fun z ↦ (commutingFlowAction hcomm hc (h z)).toMul (z : M)) y vy :=
    congrArg (fun f : W → M ↦ mfderiv I I f y vy) hcomp_eq
  have hsub_eq : mfderiv I I (Subtype.val ∘ ψ : W → M) y vy = mfderiv I I ψ y vy :=
    TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := W) (f := ψ) (x := y) vy
  have hY_eq := mfderiv_commutingFlowAction_apply_of_bracket_eq_zero hcomm hc
    (fun k ↦ hcomm k i) (h y) (y : M)
  have hy_pt : (commutingFlowAction hcomm hc (h y)).toMul (y : M) = ((ψ y : W) : M) :=
    (congrFun hcomp_eq y).symm
  have hrhs : mfderiv I I (fun z ↦ (commutingFlowAction hcomm hc (h z)).toMul (z : M)) y vy =
      Y i ((ψ y : W) : M) := by
    rw [hchain, hh_deriv, hg_deriv]
    have hsum0 : (∑ k : ι, (0 : TangentSpace 𝓘(ℝ, ι → ℝ) (h y)) k •
        Y k ((commutingFlowAction hcomm hc (h y)).toMul (y : M))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by change (0 : ℝ) • _ = 0; rw [zero_smul]
    rw [hsum0, zero_add]
    exact hY_eq.trans (congrArg (Y i) hy_pt)
  exact hsub_eq.symm.trans (hderiv_fun.trans hrhs)

/-- **Orbits of `liouvilleTorusAction` inside `liouvilleTorusTarget`.** -/
theorem range_liouvilleTorusAction_vadd
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) :
    range (fun θ : UnitAddTorus ι ↦
        (((liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ
          y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) : M)) =
      (liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y : Set M) ∩
        F ⁻¹' {F (y : M)} := by
  let e := liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  obtain ⟨⟨φ, c⟩, hy⟩ := e.surjective y
  change e (φ, c) = y at hy
  rw [← hy]
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨((liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ
      (e (φ, c))).2, ?_⟩
    rw [mem_preimage, mem_singleton_iff]
    exact apply_liouvilleTorusAction_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
      θ (e (φ, c))
  · rintro ⟨hzW, hzF⟩
    let q := e.symm ⟨z, hzW⟩
    have hc_eq : q.2 = c := Subtype.ext <| by
      have h1 := liouvilleTorusChart_symm_snd_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
        hli_Y ⟨z, hzW⟩
      have h2 := apply_liouvilleTorusChart_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
        φ c
      exact h1.trans (hzF.trans h2)
    refine ⟨q.1 - φ, ?_⟩
    dsimp only
    have hact := liouvilleTorusAction_vadd_chart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y (q.1 - φ) φ c
    rw [show (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd
        (q.1 - φ) (e (φ, c)) = e (q.1 - φ + φ, c) from hact,
      sub_add_cancel, ← hc_eq, Prod.eta]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hzW⟩)

/-- When fibers over `B` are regular, connected, and have linearly independent `Y i`,
the orbits of `liouvilleTorusAction` are the full fibers `F ⁻¹' {F y}`. -/
theorem range_liouvilleTorusAction_vadd_eq_fiber
    (hreg : ∀ z ∈ F ⁻¹' B, IsRegularPoint I 𝓘(ℝ, κ → ℝ) F z)
    (hli_all : ∀ z ∈ F ⁻¹' B, LinearIndependent ℝ fun i ↦ Y i z)
    (hconn : ∀ c ∈ B, IsConnected (F ⁻¹' {c}))
    (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) :
    range (fun θ : UnitAddTorus ι ↦
        (((liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd θ
          y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y) : M)) =
      F ⁻¹' {F (y : M)} := by
  rw [range_liouvilleTorusAction_vadd,
    coe_liouvilleTorusTarget_eq_preimage hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
      hreg hli_all hconn,
    inter_eq_right]
  intro z hz
  have hyB : F (y : M) ∈ B := by
    rw [← liouvilleTorusChart_symm_snd_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y y]
    exact ((liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl
      hli_Y).symm y).2.2
  exact show F z ∈ B from (hz : F z = F (y : M)) ▸ hyB

/-- **Smooth embedding of the standard torus `UnitAddTorus ι` onto the fiber over `c ∈ B`.** -/
theorem isSmoothEmbedding_liouvilleTorusChart_fiber (c : (⟨B, hB⟩ : Opens (κ → ℝ))) :
    Manifold.IsSmoothEmbedding (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) I ∞
      (fun θ : UnitAddTorus ι ↦
        (liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y (θ, c) : M)) := by
  let e := liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  have hcont : ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) I ∞
      (fun θ : UnitAddTorus ι ↦ (e (θ, c) : M)) :=
    (contMDiff_subtype_val (n := ∞)).comp
      (e.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have hinj : Injective (fun θ : UnitAddTorus ι ↦ (e (θ, c) : M)) := fun θ₁ θ₂ h ↦ by
    have h1 := congrArg (fun z ↦ (e.symm z).1) (Subtype.ext h)
    simpa only [e.symm_apply_apply] using h1
  have hemb : Topology.IsEmbedding (fun θ : UnitAddTorus ι ↦ (e (θ, c) : M)) :=
    (hcont.continuous.isClosedEmbedding hinj).isEmbedding
  have himm : Manifold.IsImmersion (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) I ∞
      (fun θ : UnitAddTorus ι ↦ (e (θ, c) : M)) := by
    refine ContMDiff.isImmersion_of_injective_mfderiv hcont (by simp) fun θ ↦ ?_
    have hinj_e : Injective (mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
        (fun q ↦ (e q : M)) (θ, c)) := by
      intro v w hvw
      have hvw' : mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I e
          (θ, c) v = mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I e
          (θ, c) w := by
        have hsv : mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
            ((Subtype.val : _ → M) ∘ e) (θ, c) v =
          mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I e (θ, c) v :=
          TauCeti.Manifold.mfderiv_subtype_val_comp_apply _
        have hsw : mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
            ((Subtype.val : _ → M) ∘ e) (θ, c) w =
          mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I e (θ, c) w :=
          TauCeti.Manifold.mfderiv_subtype_val_comp_apply _
        exact hsv.symm.trans (hvw.trans hsw)
      exact (e.isInvertible_mfderiv (by simp)).injective hvw'
    have hcd : HasMFDerivAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) I
        (fun θ : UnitAddTorus ι ↦ (e (θ, c) : M)) θ
        ((mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) I
            (fun q ↦ (e q : M)) (θ, c)).comp
          ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod
            (0 : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) θ →L[ℝ]
              TangentSpace 𝓘(ℝ, κ → ℝ) c))) :=
      ((contMDiff_subtype_val (n := ∞).comp e.contMDiff).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp θ ((hasMFDerivAt_id θ).prodMk (hasMFDerivAt_const c θ))
    rw [hcd.mfderiv]
    intro a b hab
    have h0 := hinj_e hab
    exact congrArg Prod.fst h0
  exact ⟨himm, hemb⟩

end BundleChart

end AngleAndTorus

end Manifold
