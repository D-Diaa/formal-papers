module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Contact.Gray
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.RegularValue

import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Level-set isotopies and equivariant Gray stability for cylindrical contact forms

This module develops four ingredients for cylindrical contact topology on product manifolds
and planar domains, proved under standard Lean axioms:

1. **Regularity from nonvanishing thin-film Bloch helicity**: `v p 2 = 0` with nonzero planar
   helicity forces `df_z(p) ≠ 0`, `TauCeti.IsRegularPoint`, `∇ v_z(p) ≠ 0`, and `IsRegularValue`.
2. **Compactly supported gradient-normalized level-set isotopies**: integrating the cut-off lift
   `-(∂_t f / ‖∇_x f‖²) ∇_x f` yields a smooth isotopy fixed outside `U` preserving level signs.
3. **Equivariant Gray stability**: circle translation equivariance on `W × AddCircle T`, and
   completeness plus vertical decomposition `G_t(x₀, x₁, x₂) = (ψ_t(x₀, x₁), x₂ + h_t(x₀, x₁))`
   of Gray's flow on noncompact open cylinders `U3 ⊆ ℝ³` over `U2 ⊆ ℝ²` with compact support `K`.
4. **Vertical Jacobian scaling**: any differentiable self-map of `ℝ³` sending `∂_z` to `σ ∂_z`
   and pulling back `α_{m₁}` to `λ • α_{m₀}` satisfies `σ * m₁ (φ p) 2 = λ * m₀ p 2`.
-/

public section

noncomputable section

open Set Filter TopologicalSpace WithLp
open scoped Manifold ContDiff InnerProductSpace Topology

/-! ### Part 1: Regular-value property from nonvanishing thin-film helicity -/

namespace EuclideanSpace

private theorem fderiv_coord_apply {n m : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin n)} (hv : DifferentiableAt ℝ v p) (i : Fin m)
    (u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun q ↦ v q i) p u = fderiv ℝ v p u i := by
  let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
    (EuclideanSpace.basisFun (Fin m) ℝ i)
  have hfun : (fun q ↦ v q i) = L ∘ v := funext fun q ↦ by
    change v q i = L (v q)
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.basisFun_inner]
  rw [hfun, (L.hasFDerivAt.comp p hv.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  change L (fderiv ℝ v p u) = fderiv ℝ v p u i
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.basisFun_inner]

/-- At a point `p` where `v p 2 = 0`, nonvanishing of the thin-film Bloch helicity forces
the differential of the `z`-component `q ↦ v q 2` to be nonzero, hence `p` is a regular point
and `gradient (fun q ↦ v q 2) p ≠ 0`. -/
theorem fderiv_z_ne_zero_of_blochHelicity_ne_zero
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v p) (hpz : v p 2 = 0)
    (hhel :
      v p 0 * fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 1) 2 -
        v p 1 * fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 0) 2 +
        v p 2 * (fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 -
          fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0) ≠ 0) :
    fderiv ℝ (fun q ↦ v q 2) p ≠ 0 ∧
      TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) (fun q ↦ v q 2) p ∧
      gradient (fun q ↦ v q 2) p ≠ 0 := by
  have hfd : fderiv ℝ (fun q ↦ v q 2) p ≠ 0 := fun hzero ↦ by
    have h0 : fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 0) 2 = 0 := by
      rw [← fderiv_coord_apply hv 2, hzero, zero_apply]
    have h1 : fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 1) 2 = 0 := by
      rw [← fderiv_coord_apply hv 2, hzero, zero_apply]
    apply hhel; rw [hpz, h0, h1]; ring
  refine ⟨hfd, ?_, ?_⟩
  · rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    exact LinearMap.surjective_iff_ne_zero.2
      (fun h ↦ hfd (ContinuousLinearMap.ext (LinearMap.congr_fun h)))
  · rw [gradient]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.map_ne_zero_iff.2 hfd

/-- On an open subset `U` of `EuclideanSpace ℝ (Fin 2)`, if `v : ℝ² → ℝ³` is differentiable on
`U` and its thin-film Bloch helicity vanishes nowhere on `U`, then `0` is a regular value of
`fun q : U ↦ v q.1 2`. -/
theorem isRegularValue_zero_of_blochHelicity_ne_zero
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hv : DifferentiableOn ℝ v U)
    (hhel : ∀ p ∈ U,
      v p 0 * fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 1) 2 -
        v p 1 * fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 0) 2 +
        v p 2 * (fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 -
          fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0) ≠ 0) :
    TauCeti.IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) (fun q : U ↦ v q.1 2) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro q hqz
  exact (fderiv_z_ne_zero_of_blochHelicity_ne_zero
    (hv.differentiableAt (U.isOpen.mem_nhds q.2)) hqz (hhel q.1 q.2)).2.1.comp
    (TauCeti.isRegularPoint_subtype_val q)

end EuclideanSpace

/-! ### Part 2: Compactly supported gradient-normalized level-set isotopy -/

namespace EuclideanSpace

open TauCeti

private def spatialGrad (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
    ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))))

private theorem spatialGrad_eq_gradient (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Differentiable ℝ f) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialGrad f (t, x) = gradient (fun y ↦ f (t, y)) x := by
  have hcomp : (fun y ↦ f (t, y)) = f ∘ fun y ↦ (t, y) := rfl
  have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  rw [gradient, hcomp, ((hf (t, x)).hasFDerivAt.comp x hinr).fderiv]; rfl

private theorem spatialGrad_ne_zero_iff (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Differentiable ℝ f) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialGrad f (t, x) ≠ 0 ↔ fderiv ℝ (fun y ↦ f (t, y)) x ≠ 0 := by
  rw [spatialGrad_eq_gradient f hf t x, gradient]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.map_ne_zero_iff

private theorem contDiff_spatialGrad {f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (spatialGrad f) := by
  have hcomp : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
      (ℝ × EuclideanSpace ℝ (Fin 2)) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).contDiff.comp
      (hf.fderiv_right (m := (⊤ : ℕ∞)) le_rfl)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp hcomp

private theorem fderiv_prod_one_eq_add (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ f p (1, w) = fderiv ℝ f p (1, 0) + ⟪spatialGrad f p, w⟫_ℝ := by
  have hsplit : ((1 : ℝ), w) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) w := by ext <;> simp
  rw [hsplit, map_add]; congr 1
  change (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) w =
    ⟪spatialGrad f p, w⟫_ℝ
  rw [spatialGrad, ← InnerProductSpace.toDual_apply_apply,
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).apply_symm_apply]

private theorem contMDiff_tangentBundle_opens_prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : TopologicalSpace.Opens E) {X : ℝ → M → E}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry X)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  rintro ⟨t₀, x₀⟩
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_snd, hX.contMDiffAt.congr_of_eventuallyEq ?_⟩
  let e := FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x₀
  have hsnd : ContinuousAt (Prod.snd : ℝ × M → M) (t₀, x₀) := continuousAt_snd
  have hmem : ∀ᶠ p : ℝ × M in 𝓝 (t₀, x₀), p.2 ∈ e.baseSet :=
    hsnd.eventually (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ x₀))
  have hev : ∀ᶠ p : ℝ × M in 𝓝 (t₀, x₀), ∀ z : E,
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p.2 (e.symmL ℝ p.2 z) =
        (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _)
          (x₀ : E)).symmL ℝ (p.2 : E) z :=
    hsnd.eventually
      (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E)) x₀)
  filter_upwards [hmem, hev] with p hpb hp
  let v : TangentSpace 𝓘(ℝ, E) p.2 :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p.2).symm (X p.1 p.2)
  have hp' : e.symmL ℝ p.2 (X p.1 p.2) = v := by
    have h1 := hp (X p.1 p.2)
    rw [TangentBundle.symmL_model_space] at h1
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) p.2).eq_symm_apply.2 h1
  have hv : v = X p.1 p.2 := TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply p.2 (X p.1 p.2)
  have htot : (⟨p.2, v⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨p.2, X p.1 p.2⟩ :=
    Bundle.TotalSpace.ext rfl (heq_of_eq hv)
  rw [← htot, ← e.continuousLinearMapAt_apply_of_mem ℝ hpb v, ← hp']
  exact e.continuousLinearMapAt_symmL hpb (X p.1 p.2)

private theorem eq_zero_iff_of_locally_const_on_zeros {h : ℝ → ℝ} (hh : Continuous h)
    (hloc : ∀ u₀ ∈ Set.Icc (0 : ℝ) 1, h u₀ = 0 → ∀ᶠ u in 𝓝 u₀, h u = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (h t = 0 ↔ h 0 = 0) ∧ (0 < h t ↔ 0 < h 0) ∧ (h t < 0 ↔ h 0 < 0) := by
  have hpre : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  let S : Set (Set.Icc (0 : ℝ) 1) := {u | h u.1 = 0}
  have hS_clopen : IsClopen S :=
    ⟨isClosed_singleton.preimage (hh.comp continuous_subtype_val),
      isOpen_iff_mem_nhds.2 fun u₀ hu₀ ↦
        continuous_subtype_val.continuousAt.eventually (hloc u₀.1 u₀.2 hu₀)⟩
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_cases hne : S.Nonempty
  · have huniv := hS_clopen.eq_univ hne
    have ht0 : h t = 0 := Set.eq_univ_iff_forall.1 huniv ⟨t, ht⟩
    have h00 : h 0 = 0 := Set.eq_univ_iff_forall.1 huniv ⟨0, h0I⟩
    simp [ht0, h00]
  · have hnz : ∀ u ∈ Set.Icc (0 : ℝ) 1, h u ≠ 0 := fun u huI hu0 ↦ hne ⟨⟨u, huI⟩, hu0⟩
    have hpos : 0 < h t ↔ 0 < h 0 := by
      refine ⟨fun htp ↦ by_contra fun h0np ↦ ?_, fun h0p ↦ by_contra fun htnp ↦ ?_⟩
      · obtain ⟨u, huI, hu0⟩ := intermediate_value_Icc ht.1 hh.continuousOn
          ⟨(lt_of_le_of_ne (not_lt.1 h0np) (hnz 0 h0I)).le, htp.le⟩
        exact hnz u ⟨huI.1, huI.2.trans ht.2⟩ hu0
      · obtain ⟨u, huI, hu0⟩ := intermediate_value_Icc' ht.1 hh.continuousOn
          ⟨(lt_of_le_of_ne (not_lt.1 htnp) (hnz t ht)).le, h0p.le⟩
        exact hnz u ⟨huI.1, huI.2.trans ht.2⟩ hu0
    have hzero : h t = 0 ↔ h 0 = 0 := ⟨fun h1 ↦ (hnz t ht h1).elim, fun h1 ↦ (hnz 0 h0I h1).elim⟩
    have hlt (x : ℝ) : h x < 0 ↔ ¬ h x = 0 ∧ ¬ 0 < h x :=
      ⟨fun hx ↦ ⟨hx.ne, not_lt.2 hx.le⟩, fun ⟨hxne, hxnp⟩ ↦ lt_of_le_of_ne (not_lt.1 hxnp) hxne⟩
    exact ⟨hzero, hpos, by rw [hlt t, hlt 0, not_congr hzero, not_congr hpos]⟩

/-- **Compactly supported gradient-normalized level-set isotopy.** Let `M` be an open subset
of `EuclideanSpace ℝ (Fin 2)`, `f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ` be smooth, and `U` be
an open subset with `closure U ⊆ M` and `IsCompact (closure U)`. Suppose that for all
`t ∈ [0, 1]`, `f(t, x) ≠ 0` on `M \ U` and `fderiv ℝ (fun y ↦ f (t, y)) x ≠ 0` whenever
`x ∈ U` and `f(t, x) = 0`. Then there exists a jointly smooth isotopy `ψ : ℝ → M ≃ₘ⟮I, I⟯ M`
starting at the identity and fixed outside `U` that preserves the zero, positive, and negative
loci of `f(t, ·)` for all `t ∈ [0, 1]`. -/
theorem exists_levelSetPreserving_isotopy
    (M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (hUM : closure (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ M)
    (hUcomp : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin 2)))))
    (hzero_out : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, x ∉ U → f (t, x) ≠ 0)
    (hreg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, f (t, x) = 0 →
      fderiv ℝ (fun y ↦ f (t, y)) x ≠ 0) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞ ∧
      (∀ t : ℝ, ∀ x : M, x.1 ∉ U → ψ t x = x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
        (f (t, (ψ t x).1) = 0 ↔ f (0, x.1) = 0) ∧
        (0 < f (t, (ψ t x).1) ↔ 0 < f (0, x.1)) ∧
        (f (t, (ψ t x).1) < 0 ↔ f (0, x.1) < 0)) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2); let I := 𝓘(ℝ, E)
  let Z : Set (ℝ × E) := {p | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ closure (U : Set E) ∧ f p = 0}
  let W : Set (ℝ × E) := {p | p.1 ∈ Set.Ioo (-1 : ℝ) 2 ∧ p.2 ∈ U ∧ spatialGrad f p ≠ 0}
  have hZ_compact : IsCompact Z := (isCompact_Icc.prod hUcomp).of_isClosed_subset
    ((isClosed_Icc.prod isClosed_closure).inter (isClosed_singleton.preimage hf.continuous))
    (fun _ hp ↦ hp.1)
  have hW_open : IsOpen W :=
    (isOpen_Ioo.preimage continuous_fst).inter ((U.isOpen.preimage continuous_snd).inter
      (isClosed_singleton.isOpen_compl.preimage (contDiff_spatialGrad hf).continuous))
  have hZW : Z ⊆ W := by
    rintro ⟨t, x⟩ ⟨⟨ht, hxU⟩, hf0⟩
    have hxU' : x ∈ U := by_contra fun hxnot ↦ hzero_out t ht x (hUM hxU) hxnot hf0
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hxU',
      (spatialGrad_ne_zero_iff f (hf.differentiable (by simp)) t x).2 (hreg t ht x hxU' hf0)⟩
  have hball_exists : ∀ p : Z, ∃ r : ℝ, 0 < r ∧ Metric.closedBall p.1 r ⊆ W := fun ⟨p, hpZ⟩ ↦ by
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.1 (hW_open.mem_nhds (hZW hpZ))
    exact ⟨ε / 2, half_pos hεpos,
      (Metric.closedBall_subset_ball (half_lt_self hεpos)).trans hεsub⟩
  choose r hrpos hrsub using hball_exists
  obtain ⟨s_fin, hs_cov⟩ := hZ_compact.elim_finite_subcover
    (fun p : Z ↦ Metric.ball p.1 (r p / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun p hpZ ↦ Set.mem_iUnion.2 ⟨⟨p, hpZ⟩, Metric.mem_ball_self (half_pos (hrpos ⟨p, hpZ⟩))⟩)
  let O : Set (ℝ × E) := ⋃ p ∈ s_fin, Metric.ball p.1 (r p / 2)
  let B₁ : Set (ℝ × E) := ⋃ p ∈ s_fin, Metric.closedBall p.1 (r p / 2)
  let B₂ : Set (ℝ × E) := ⋃ p ∈ s_fin, Metric.ball p.1 (r p)
  let B : Set (ℝ × E) := ⋃ p ∈ s_fin, Metric.closedBall p.1 (r p)
  have hOB₁ : O ⊆ B₁ := Set.iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall
  have hB₁B₂ : B₁ ⊆ B₂ :=
    Set.iUnion₂_mono fun p _ ↦ Metric.closedBall_subset_ball (half_lt_self (hrpos p))
  have hB₂B : B₂ ⊆ B := Set.iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall
  have hBW : B ⊆ W := Set.iUnion₂_subset fun p _ ↦ hrsub p
  have hB_closed : IsClosed B :=
    s_fin.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have hB_comp : IsCompact B := s_fin.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ × E)
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).isClosed_compl
    (s_fin.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall)
    (Set.disjoint_compl_left_iff_subset.2 hB₁B₂)
  have hχ_smooth : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  let Y : ℝ × E → E := fun p ↦
    -(fderiv ℝ f p (1, 0) / ⟪spatialGrad f p, spatialGrad f p⟫_ℝ) • spatialGrad f p
  let X : ℝ × E → E := fun p ↦ if p ∈ W then χ p • Y p else 0
  have hX_smooth : ContDiff ℝ ∞ X := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hpW : p ∈ W
    · have hgrad_at : ContDiffAt ℝ ∞ (spatialGrad f) p := (contDiff_spatialGrad hf).contDiffAt
      have hnum_at : ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ fderiv ℝ f q (1, 0)) p :=
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).contDiff.comp
          (hf.fderiv_right (m := (⊤ : ℕ∞)) le_rfl)).contDiffAt
      have hY_at : ContDiffAt ℝ ∞ Y p := ((hnum_at.div (hgrad_at.inner ℝ hgrad_at)
        (inner_self_ne_zero.2 hpW.2.2)).neg).smul hgrad_at
      refine (hχ_smooth.contDiffAt.smul hY_at).congr_of_eventuallyEq ?_
      filter_upwards [hW_open.mem_nhds hpW] with q hqW; simp [X, hqW]
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hB_closed.isOpen_compl.mem_nhds (fun hpB ↦ hpW (hBW hpB))] with q hqB
      have h0 : χ q = 0 := hχ0 fun hq2 ↦ hqB (hB₂B hq2)
      simp [X, h0]
  let K : Set E := Prod.snd '' B
  have hKU : K ⊆ U := by rintro y ⟨_, htB, rfl⟩; exact (hBW htB).2.1
  let K_M : Set M := (Subtype.val : M → E) ⁻¹' K
  have hKM_comp : IsCompact K_M := by
    have hKM : K ⊆ M := hKU.trans (subset_closure.trans hUM)
    have himg : (Subtype.val : M → E) '' K_M = K := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, K_M, Subtype.exists, exists_and_right,
        exists_eq_right]; exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hKM hy, hy⟩⟩
    exact Subtype.isCompact_iff.2 (himg ▸ hB_comp.image continuous_snd)
  let X_M : ℝ → (x : M) → TangentSpace I x := fun t x ↦ X (t, x.1)
  have hXM_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X_M p.1 p.2⟩ : TangentBundle I M)) :=
    contMDiff_tangentBundle_opens_prod M (X := fun t x ↦ X (t, x.1))
      ((contMDiff_prod_modelWithCornersSelf_iff.2 hX_smooth.contMDiff).comp
        (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)))
  have hXM_supp : ∀ u : ℝ, ∀ x : M, x ∉ K_M → X_M u x = 0 := fun u x hxK ↦ by
    have h0 : χ (u, x.1) = 0 := hχ0 fun h2 ↦ hxK ⟨(u, x.1), hB₂B h2, rfl⟩
    simp [X_M, X, h0]; rfl
  have hXM_comp : IsCompleteVectorField (timeDependentSuspensionField X_M) :=
    isCompleteVectorField_timeDependentSuspensionField (hXM_smooth.of_le (by simp))
      hKM_comp hXM_supp
  let ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t ↦ timeDependentFlowDiffeomorph hXM_comp le_top hXM_smooth 0 t
  refine ⟨ψ, ?_, by ext x; simp [ψ], ?_, ?_⟩
  · simp_rw [ψ, timeDependentFlowDiffeomorph_apply]
    exact (contMDiff_timeDependentFlowOf hXM_comp le_top hXM_smooth).comp
      (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  · intro t x hxU; rw [timeDependentFlowDiffeomorph_apply]
    exact timeDependentFlowOf_eq_self_of_forall_eq_zero (hXM_smooth.of_le (by simp))
      (fun u ↦ hXM_supp u x fun hmem ↦ hxU (hKU hmem)) 0 t
  · intro t ht x
    let γ : ℝ → E := fun u ↦ (timeDependentFlowOf X_M 0 u x).1
    have hψγ : ∀ u : ℝ, (ψ u x).1 = γ u := fun u ↦
      congrArg Subtype.val (timeDependentFlowDiffeomorph_apply hXM_comp le_top hXM_smooth 0 u x)
    simp_rw [hψγ]
    have hγ_cont : Continuous γ := continuous_subtype_val.comp
      ((contMDiff_timeDependentFlowOf hXM_comp le_top hXM_smooth).continuous.comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const))
    have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (X (u, γ u)) u := fun u ↦ by
      have hd := TauCeti.Manifold.hasDerivAt_comp_curve (g := (Subtype.val : M → E))
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
        (hasMFDerivAt_timeDependentFlowOf (hXM_smooth.of_le (by simp))
          (timeDependentFlowDomain_eq_univ hXM_comp ▸ Set.mem_univ ((0, u), x)))
      rwa [TauCeti.Manifold.mvfderiv_subtype_val_apply] at hd
    let h : ℝ → ℝ := fun u ↦ f (u, γ u)
    have hh_cont : Continuous h := hf.continuous.comp (continuous_id.prodMk hγ_cont)
    have hh_loc : ∀ u₀ ∈ Set.Icc (0 : ℝ) 1, h u₀ = 0 → ∀ᶠ u in 𝓝 u₀, h u = 0 := by
      intro u₀ hu₀I hu₀
      have hu₀U : γ u₀ ∈ U := by_contra fun hnotU ↦
        hzero_out u₀ hu₀I (γ u₀) (timeDependentFlowOf X_M 0 u₀ x).2 hnotU hu₀
      have hevO : (fun u ↦ (u, γ u)) ⁻¹' O ∈ 𝓝 u₀ :=
        (continuous_id.prodMk hγ_cont).continuousAt.preimage_mem_nhds
          ((isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).mem_nhds
            (hs_cov ⟨⟨hu₀I, subset_closure hu₀U⟩, hu₀⟩))
      obtain ⟨δ, hδpos, hδO⟩ := Metric.mem_nhds_iff.1 hevO
      filter_upwards [Metric.ball_mem_nhds u₀ hδpos] with u hu
      have hderiv_ball : ∀ r ∈ Metric.ball u₀ δ, HasDerivAt h 0 r := fun r hr ↦ by
        have hrO : (r, γ r) ∈ O := hδO hr
        have hrW : (r, γ r) ∈ W := hBW (hB₂B (hB₁B₂ (hOB₁ hrO)))
        have hcomp : HasDerivAt h (fderiv ℝ f (r, γ r) (1, X (r, γ r))) r :=
          ((hf.differentiable (by simp)) (r, γ r)).hasFDerivAt.comp_hasDerivAt r
            ((hasDerivAt_id r).prodMk (hγ_deriv r))
        have h1 : χ (r, γ r) = 1 := hχ1 (hOB₁ hrO)
        have hval0 : fderiv ℝ f (r, γ r) (1, X (r, γ r)) = 0 := by
          simp only [X, hrW, ite_true, h1, one_smul, Y]
          rw [fderiv_prod_one_eq_add, inner_smul_right, neg_mul,
            div_mul_cancel₀ _ (inner_self_ne_zero.2 hrW.2.2), add_neg_cancel]
        rwa [hval0] at hcomp
      exact ((Metric.isOpen_ball (x := u₀) (ε := δ)).is_const_of_deriv_eq_zero
        (convex_ball u₀ δ).isPreconnected
        (fun r hr ↦ (hderiv_ball r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hderiv_ball r hr).deriv) hu (Metric.mem_ball_self hδpos)).trans hu₀
    have hγ0 : γ 0 = x.1 := by simp [γ]
    rw [← hγ0]
    exact eq_zero_iff_of_locally_const_on_zeros hh_cont hh_loc ht

/-- Stationary-ends variant of `EuclideanSpace.exists_levelSetPreserving_isotopy`, reparametrizing
time via `Real.smoothTransition` so that `ψ t = Diffeomorph.refl I M ∞` for all `t ≤ 0` and
`ψ t = ψ 1` for all `t ≥ 1`. -/
theorem exists_levelSetPreserving_isotopy_stationary
    (M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (hUM : closure (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ M)
    (hUcomp : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin 2)))))
    (hzero_out : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, x ∉ U → f (t, x) ≠ 0)
    (hreg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, f (t, x) = 0 →
      fderiv ℝ (fun y ↦ f (t, y)) x ≠ 0) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ t ≤ 0, ψ t = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M ∞) ∧
      (∀ t ≥ 1, ψ t = ψ 1) ∧
      (∀ t : ℝ, ∀ x : M, x.1 ∉ U → ψ t x = x) ∧
      (∀ t : ℝ, ∀ x : M,
        (f (Real.smoothTransition t, (ψ t x).1) = 0 ↔ f (0, x.1) = 0) ∧
        (0 < f (Real.smoothTransition t, (ψ t x).1) ↔ 0 < f (0, x.1)) ∧
        (f (Real.smoothTransition t, (ψ t x).1) < 0 ↔ f (0, x.1) < 0)) := by
  obtain ⟨φ, hφ_smooth, hφ0, hφ_out, hφ_lvl⟩ :=
    exists_levelSetPreserving_isotopy M f hf U hUM hUcomp hzero_out hreg
  refine ⟨fun t ↦ φ (Real.smoothTransition t), ?_, ?_, ?_,
    fun t x hxU ↦ hφ_out (Real.smoothTransition t) x hxU, fun t x ↦
      hφ_lvl (Real.smoothTransition t)
        ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ x⟩
  · exact hφ_smooth.comp
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  · intro t ht; dsimp only; rw [Real.smoothTransition.zero_of_nonpos ht, hφ0]
  · intro t ht; dsimp only
    rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]

end EuclideanSpace

/-! ### Part 3A: Circle-equivariant Gray stability -/

namespace TauCeti.SmoothForm

private def addCircleTranslateDiffeomorph {E H : Type*} (W : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace W]
    [ChartedSpace H W] {T : ℝ} [Fact (0 < T)] (θ : AddCircle T) :
    (W × AddCircle T) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (W × AddCircle T) where
  toFun q := (q.1, q.2 + θ)
  invFun q := (q.1, q.2 + (-θ))
  left_inv q := by simp [add_assoc]
  right_inv q := by simp [add_assoc]
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)

section EquivariantFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {α : SmoothForm (𝓘(ℝ, ℝ).prod J) (ℝ × M) ℝ 1}
  (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)

include hc in
private theorem grayVectorField_and_rate_diffeomorph_invariant
    (Φ : M ≃ₘ⟮J, J⟯ M)
    (hinvΦ : ∀ u : ℝ,
      mpullback Φ Φ.contMDiff (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α) =
      mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α)
    (t : ℝ) (q : M) :
    mfderiv J J Φ q (α.grayVectorField t q) = α.grayVectorField t (Φ q) ∧
      α.grayRate (t, Φ q) = α.grayRate (t, q) := by
  have hι : ∀ u : ℝ, ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞ (Prod.mk u : M → ℝ × M) :=
    fun _ ↦ contMDiff_const.prodMk contMDiff_id
  have hslice_eq : ∀ (u : ℝ) (x : M) (v : TangentSpace J x),
      (mpullback (Prod.mk u) (hι u) α).1 (Φ x) ![mfderiv J J Φ x v] =
        (mpullback (Prod.mk u) (hι u) α).1 x ![v] := fun u x v ↦ by
    have h := DFunLike.congr_fun (congrFun (congrArg Subtype.val (hinvΦ u)) x) ![v]
    rw [mpullback_apply] at h
    have hmf : (fun i : Fin 1 ↦ mfderiv J J Φ x (![v] i)) = ![mfderiv J J Φ x v] := by
      ext i; fin_cases i; rfl
    rwa [hmf] at h
  have hd_eq : ∀ (x : M) (v w : TangentSpace J x),
      mextDeriv (mpullback (Prod.mk t) (hι t) α).1 (Φ x)
          ![mfderiv J J Φ x v, mfderiv J J Φ x w] =
        mextDeriv (mpullback (Prod.mk t) (hι t) α).1 x ![v, w] := fun x v w ↦ by
    have hd := congrArg (mextDerivₗ J 1) (hinvΦ t)
    rw [SmoothForm.mextDerivₗ_mpullback] at hd
    have h := DFunLike.congr_fun (congrFun (congrArg Subtype.val hd) x) ![v, w]
    rw [TauCeti.mextDerivₗ_apply, coe_mpullback, TauCeti.mpullback_apply,
      TauCeti.mextDerivₗ_apply] at h
    have hmf : (fun i : Fin 2 ↦ mfderiv J J Φ x (![v, w] i)) =
        ![mfderiv J J Φ x v, mfderiv J J Φ x w] := by ext i; fin_cases i <;> rfl
    rwa [hmf] at h
  have htd_eq : ∀ (x : M) (w : TangentSpace J x),
      (mpullback (Prod.mk t) (hι t) α.timeDeriv).1 (Φ x) ![mfderiv J J Φ x w] =
        (mpullback (Prod.mk t) (hι t) α.timeDeriv).1 x ![w] := fun x w ↦ by
    have hd1 := (ContinuousAlternatingMap.apply ℝ E ℝ
      ![mfderiv J J Φ x w]).hasFDerivAt.comp_hasDerivAt
      t (α.hasDerivAt_mpullback_prodMk_timeDeriv t (Φ x))
    have hd2 := (ContinuousAlternatingMap.apply ℝ E ℝ ![w]).hasFDerivAt.comp_hasDerivAt
      t (α.hasDerivAt_mpullback_prodMk_timeDeriv t x)
    have hfun : (⇑(ContinuousAlternatingMap.apply ℝ E ℝ ![mfderiv J J Φ x w]) ∘ fun u ↦
        (mpullback (Prod.mk u) (hι u) α).1 (Φ x)) =
        (⇑(ContinuousAlternatingMap.apply ℝ E ℝ ![w]) ∘ fun u ↦
        (mpullback (Prod.mk u) (hι u) α).1 x) := funext fun u ↦ hslice_eq u x w
    exact (hfun ▸ hd1).unique hd2
  refine ⟨?_, ?_⟩
  · rw [eq_grayVectorField_iff (hc t)]
    refine ⟨(hslice_eq t q _).trans (apply_grayVectorField (hc t) q), fun w' hw' ↦ ?_⟩
    obtain ⟨w, rfl⟩ := (Φ.isInvertible_mfderiv (by simp) (x := q)).surjective w'
    rw [mem_kerDistribution, hslice_eq t q] at hw'; rw [hd_eq q, htd_eq q]
    exact (eq_grayVectorField_iff (hc t)).1 rfl |>.2 w (mem_kerDistribution.2 hw')
  · have hreeb : mfderiv J J Φ q ((mpullback (Prod.mk t) (hι t) α).reebVectorField q) =
        (mpullback (Prod.mk t) (hι t) α).reebVectorField (Φ q) := by
      rw [(hc t).eq_reebVectorField_iff]
      refine ⟨(hslice_eq t q _).trans ((hc t).apply_reebVectorField q), fun w' ↦ ?_⟩
      obtain ⟨w, rfl⟩ := (Φ.isInvertible_mfderiv (by simp) (x := q)).surjective w'
      rw [hd_eq q]; exact (hc t).mextDeriv_reebVectorField_left q w
    rw [grayRate_def, grayRate_def]
    exact (congrArg (fun v ↦ (mpullback (Prod.mk t) (hι t) α.timeDeriv).1 (Φ q) ![v])
      hreeb.symm).trans (htd_eq q _)

variable [T2Space M]

include hc in
private theorem grayFlow_diffeomorph_equivariant
    (hcomp : IsCompleteVectorField (timeDependentSuspensionField α.grayVectorField))
    (Φ : M ≃ₘ⟮J, J⟯ M)
    (hinvΦ : ∀ u : ℝ,
      mpullback Φ Φ.contMDiff (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α) =
      mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α)
    (s t : ℝ) (q : M) :
    timeDependentFlowOf α.grayVectorField s t (Φ q) =
      Φ (timeDependentFlowOf α.grayVectorField s t q) := by
  let γ : ℝ → M := fun u ↦ Φ (timeDependentFlowOf α.grayVectorField s u q)
  have hX₁ := (contMDiff_grayVectorField hc).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hγ : ∀ u ∈ Set.Ioo (min s t - 1) (max s t + 1),
      HasMFDerivAt 𝓘(ℝ, ℝ) J γ u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (α.grayVectorField u (γ u))) := fun u _ ↦ by
    have hflow := hasMFDerivAt_timeDependentFlowOf hX₁
      (timeDependentFlowDomain_eq_univ hcomp ▸ Set.mem_univ ((s, u), q))
    have hΦd : HasMFDerivAt J J Φ (timeDependentFlowOf α.grayVectorField s u q)
        (mfderiv J J Φ (timeDependentFlowOf α.grayVectorField s u q)) :=
      (Φ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    refine (hΦd.comp u hflow).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    change mfderiv J J Φ (timeDependentFlowOf α.grayVectorField s u q)
        (((1 : ℝ →L[ℝ] ℝ).smulRight
          (α.grayVectorField u (timeDependentFlowOf α.grayVectorField s u q)))
          (NormedSpace.fromTangentSpace u r)) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (α.grayVectorField u (γ u)))
        (NormedSpace.fromTangentSpace u r)
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, map_smul,
      (grayVectorField_and_rate_diffeomorph_invariant hc Φ hinvΦ u
        (timeDependentFlowOf α.grayVectorField s u q)).1]
  have heq := timeDependentFlowOf_eq_of_hasMFDerivAt hX₁
    (s := s) (t := t) (a := min s t - 1) (b := max s t + 1) hγ
    ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  simpa only [γ, timeDependentFlowOf_self] using heq

private theorem grayFlow_pullback_and_smooth_factor
    (hcomp : IsCompleteVectorField (timeDependentSuspensionField α.grayVectorField)) :
    let G : ℝ → M ≃ₘ⟮J, J⟯ M :=
      fun t ↦ timeDependentFlowDiffeomorph hcomp le_top (contMDiff_grayVectorField hc) 0 t
    (∀ (t : ℝ) (x : M),
      (mpullback (G t) (G t).contMDiff
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α)).1 x =
        Real.exp (∫ u in (0 : ℝ)..t, α.grayRate (u, G u x)) •
          (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).1 x) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M ↦ Real.exp (∫ u in (0 : ℝ)..q.1, α.grayRate (u, G u q.2))) := by
  intro G
  have hgray_smooth := contMDiff_grayVectorField hc
  have hG_smooth : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × M ↦ G q.1 q.2) := by
    simp_rw [G, timeDependentFlowDiffeomorph_apply]
    exact (contMDiff_timeDependentFlowOf hcomp le_top hgray_smooth).comp
      (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hpull : ∀ (t : ℝ) (x : M),
      (mpullback (G t) (G t).contMDiff
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α)).1 x =
        Real.exp (∫ u in (0 : ℝ)..t, α.grayRate (u, G u x)) •
          (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).1 x := fun t x ↦ by
    have hL (u : ℝ) :
        TauCeti.mpullback J (𝓘(ℝ, ℝ).prod J) (Prod.mk u)
            (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α.1) +
          mlieDerivForm (α.grayVectorField u)
            (TauCeti.mpullback J (𝓘(ℝ, ℝ).prod J) (Prod.mk u) α.1) =
        fun y ↦ α.grayRate (u, y) •
          TauCeti.mpullback J (𝓘(ℝ, ℝ).prod J) (Prod.mk u) α.1 y := by
      funext y; ext v
      have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
      have hm := mlieDerivForm_grayVectorField_add (hc u) y (v 0)
      rw [hv]
      simp only [coe_mpullback, coe_timeDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hm ⊢
      rw [add_comm, hm]
    have h1 := mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_exp_integral_smul
      (hgray_smooth.of_le (by simp)) hcomp (contMDiff_grayRate hc).continuous
      (α.contMDiff.of_le (by simp)) hL 0 t x
    have hφ : ⇑(G t) = timeDependentFlowOf α.grayVectorField 0 t :=
      funext (timeDependentFlowDiffeomorph_apply hcomp le_top hgray_smooth 0 t)
    simpa only [coe_mpullback, G, timeDependentFlowDiffeomorph_apply, hφ] using h1
  refine ⟨hpull, ?_⟩
  let α₀ := mpullback (Prod.mk (0 : ℝ)) (contMDiff_const.prodMk contMDiff_id) α
  let α_const : SmoothForm (𝓘(ℝ, ℝ).prod J) (ℝ × M) ℝ 1 := mpullback Prod.snd contMDiff_snd α₀
  let β : SmoothForm (𝓘(ℝ, ℝ).prod J) (ℝ × M) ℝ 1 :=
    mpullback (fun q : ℝ × M ↦ (q.1, G q.1 q.2)) (contMDiff_fst.prodMk hG_smooth) α
  have hslice_const : ∀ t : ℝ,
      mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α_const = α₀ := fun t ↦ by
    rw [SmoothForm.mpullback_mpullback]; exact DFunLike.congr_fun SmoothForm.mpullback_id α₀
  refine (contMDiff_apply_reebVectorField_mpullback_prodMk α_const β
    (fun t ↦ (hslice_const t).symm ▸ hc 0)).congr fun ⟨t, x⟩ ↦ ?_
  have hβt : mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) β =
      mpullback (G t) (G t).contMDiff
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α) := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]; rfl
  rw [hβt, hslice_const t, hpull t x, ContinuousAlternatingMap.smul_apply,
    (hc 0).apply_reebVectorField x, smul_eq_mul, mul_one]

end EquivariantFlow

section AddCircleEquivariant

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] [CompactSpace W]
  {T : ℝ} [Fact (0 < T)]
  {α : SmoothForm (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ))) (ℝ × (W × AddCircle T)) ℝ 1}
  (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)

/-- **Circle-equivariant Gray stability.** On a compact boundaryless product manifold
`W × AddCircle T` (`0 < T`), if a smooth family of contact forms `α` is invariant under
translations in the `AddCircle T` factor, then Gray's isotopy `grayDiffeomorph hc s t`
commutes with `AddCircle T`-translations for all `s, t : ℝ`. -/
theorem grayDiffeomorph_addCircle_equivariant
    (hinv : ∀ (t : ℝ) (θ : AddCircle T),
      mpullback (Prod.map id (· + θ))
        (contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const))
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α) =
      mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α)
    (s t : ℝ) (θ : AddCircle T) (q : W × AddCircle T) :
    grayDiffeomorph hc s t (q.1, q.2 + θ) =
      ((grayDiffeomorph hc s t q).1, (grayDiffeomorph hc s t q).2 + θ) := by
  let Φ := addCircleTranslateDiffeomorph W I θ
  have hΦ_coe : (Φ : W × AddCircle T → W × AddCircle T) = Prod.map id (· + θ) := rfl
  simp only [grayDiffeomorph_apply]
  exact grayFlow_diffeomorph_equivariant hc
    (isCompleteVectorField_timeDependentSuspensionField_grayVectorField hc) Φ
    (fun u ↦ by simp_rw [hΦ_coe]; exact hinv u θ) s t q

/-- Variant of `TauCeti.SmoothForm.grayDiffeomorph_addCircle_equivariant` assuming translation
invariance of the total family `α` on `ℝ × (W × AddCircle T)`. -/
theorem grayDiffeomorph_addCircle_equivariant_of_prod
    (hinv : ∀ θ : AddCircle T,
      mpullback (fun p : ℝ × (W × AddCircle T) ↦ (p.1, (p.2.1, p.2.2 + θ)))
        (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
          ((contMDiff_snd.comp contMDiff_snd).add contMDiff_const))) α = α)
    (s t : ℝ) (θ : AddCircle T) (q : W × AddCircle T) :
    grayDiffeomorph hc s t (q.1, q.2 + θ) =
      ((grayDiffeomorph hc s t q).1, (grayDiffeomorph hc s t q).2 + θ) := by
  refine grayDiffeomorph_addCircle_equivariant hc (fun u θ' ↦ ?_) s t θ q
  rw [SmoothForm.mpullback_mpullback]
  have h := congrArg (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id)) (hinv θ')
  rwa [SmoothForm.mpullback_mpullback] at h

end AddCircleEquivariant
end TauCeti.SmoothForm

/-! ### Part 3B: Compactly supported cylindrical Gray stability on open Euclidean cylinders -/

namespace EuclideanSpace

private def proj3To2CLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ toLp 2 ![x 0, x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private theorem proj3To2CLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    proj3To2CLM x = toLp 2 ![x 0, x 1] := congrArg (· x) (LinearMap.coe_toContinuousLinearMap' _)

private def embed2To3CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ toLp 2 ![p 0, p 1, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private theorem embed2To3CLM_apply (p : EuclideanSpace ℝ (Fin 2)) :
    embed2To3CLM p = toLp 2 ![p 0, p 1, 0] :=
  congrArg (· p) (LinearMap.coe_toContinuousLinearMap' _)

private theorem hasMFDerivAt_opens_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens E} {γ : ℝ → U} {t : ℝ} {w : TangentSpace 𝓘(ℝ, E) (γ t)}
    (hγ : HasDerivAt (fun u ↦ (γ u).1) (mvfderiv 𝓘(ℝ, E) (Subtype.val : U → E) (γ t) w) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t :=
    TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.1
      hγ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  refine hmd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
  apply TauCeti.Manifold.injective_mvfderiv_subtype_val (γ t)
  have h1 : mvfderiv 𝓘(ℝ, E) (Subtype.val : U → E) (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t r) =
      fderiv ℝ (fun u ↦ (γ u).1) t (NormedSpace.fromTangentSpace t r) := by
    rw [← mvfderiv_comp_apply t (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) hmd r,
      mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, Function.comp_def]; rfl
  have h2 : fderiv ℝ (fun u ↦ (γ u).1) t (NormedSpace.fromTangentSpace t r) =
      NormedSpace.fromTangentSpace t r • mvfderiv 𝓘(ℝ, E) (Subtype.val : U → E) (γ t) w := by
    rw [hγ.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
  have h3 : mvfderiv 𝓘(ℝ, E) (Subtype.val : U → E) (γ t) (((1 : ℝ →L[ℝ] ℝ).smulRight w) r) =
      NormedSpace.fromTangentSpace t r • mvfderiv 𝓘(ℝ, E) (Subtype.val : U → E) (γ t) w := by
    change mvfderiv 𝓘(ℝ, E) (Subtype.val : U → E) (γ t)
      (((1 : ℝ →L[ℝ] ℝ) (NormedSpace.fromTangentSpace t r)) • w) = _
    rw [one_apply_eq_self, map_smul]
  exact (h1.trans h2).trans h3.symm

section Cylindrical

variable {U2 : Opens (EuclideanSpace ℝ (Fin 2))} {U3 : Opens (EuclideanSpace ℝ (Fin 3))}
  (hU : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ U3 ↔ toLp 2 ![x 0, x 1] ∈ U2)
include hU

/-- Planar projection `(x₀, x₁, x₂) ↦ (x₀, x₁)` from an open cylinder `U3 ⊆ ℝ³` to `U2 ⊆ ℝ²`. -/
def cylindricalProj (x : U3) : U2 := ⟨toLp 2 ![x.1 0, x.1 1], (hU x.1).1 x.2⟩

/-- Definitional unfolding of `EuclideanSpace.cylindricalProj`. -/
theorem cylindricalProj_def (x : U3) :
    cylindricalProj hU x = ⟨toLp 2 ![x.1 0, x.1 1], (hU x.1).1 x.2⟩ := by rfl

/-- Underlying planar vector of `EuclideanSpace.cylindricalProj`. -/
@[simp] theorem cylindricalProj_coe_apply (x : U3) :
    (cylindricalProj hU x : EuclideanSpace ℝ (Fin 2)) = toLp 2 ![x.1 0, x.1 1] := by rfl

private theorem translate_mem_cyl (c : ℝ) (x : U3) :
    x.1 + c • EuclideanSpace.basisFun (Fin 3) ℝ 2 ∈ U3 := by
  have hx : toLp 2 ![(x.1 + c • EuclideanSpace.basisFun (Fin 3) ℝ 2) 0,
      (x.1 + c • EuclideanSpace.basisFun (Fin 3) ℝ 2) 1] = toLp 2 ![x.1 0, x.1 1] := by
    ext i; fin_cases i <;> simp
  exact (hU _).2 (hx.symm ▸ (hU x.1).1 x.2)

/-- Vertical translation `x ↦ x + c • e₂` as a smooth diffeomorphism of an open cylinder `U3`. -/
def cylindricalTranslate (c : ℝ) :
    U3 ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ U3 where
  toFun x := ⟨x.1 + c • EuclideanSpace.basisFun (Fin 3) ℝ 2, translate_mem_cyl hU c x⟩
  invFun x := ⟨x.1 + (-c) • EuclideanSpace.basisFun (Fin 3) ℝ 2, translate_mem_cyl hU (-c) x⟩
  left_inv x := Subtype.ext (by simp [add_assoc])
  right_inv x := Subtype.ext (by simp [add_assoc])
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff U3 _).1 (contMDiff_subtype_val.add contMDiff_const)
  contMDiff_invFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff U3 _).1 (contMDiff_subtype_val.add contMDiff_const)

/-- Definitional unfolding of `EuclideanSpace.cylindricalTranslate` on points. -/
theorem cylindricalTranslate_def (c : ℝ) (x : U3) :
    (cylindricalTranslate hU c x).1 = x.1 + c • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by rfl

/-- Underlying vector of `EuclideanSpace.cylindricalTranslate`. -/
@[simp] theorem cylindricalTranslate_coe_apply (c : ℝ) (x : U3) :
    (cylindricalTranslate hU c x : EuclideanSpace ℝ (Fin 3)) =
      x.1 + c • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by rfl

private def cylindricalSection (p : U2) : U3 :=
  ⟨embed2To3CLM p.1, (hU _).2 (by
    have hp : toLp 2 ![embed2To3CLM p.1 0, embed2To3CLM p.1 1] = p.1 := by
      ext i; fin_cases i <;> simp [embed2To3CLM_apply]
    exact hp.symm ▸ p.2)⟩

private theorem contMDiff_cylindricalSection :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (cylindricalSection hU) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff U3 _).1
    (embed2To3CLM.contDiff.contMDiff.comp contMDiff_subtype_val)

private theorem cylindricalTranslate_cylindricalSection (x : U3) :
    cylindricalTranslate hU (x.1 2) (cylindricalSection hU (cylindricalProj hU x)) = x :=
  Subtype.ext <| by ext i; fin_cases i <;> simp [cylindricalSection, cylindricalProj,
    embed2To3CLM_apply]

private theorem cylindricalProj_cylindricalSection (p : U2) :
    cylindricalProj hU (cylindricalSection hU p) = p :=
  Subtype.ext <| by ext i; fin_cases i <;> simp [cylindricalSection, cylindricalProj,
    embed2To3CLM_apply]

private theorem mvfderiv_subtype_val_cylindricalTranslate (c : ℝ) (x : U3)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Subtype.val : U3 → EuclideanSpace ℝ (Fin 3))
        (cylindricalTranslate hU c x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (cylindricalTranslate hU c) x v) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : U3 → EuclideanSpace ℝ (Fin 3)) x v := by
  let A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ y + c • EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hEq := TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (f := cylindricalTranslate hU c) (A := A) rfl v
  have hA : HasFDerivAt A (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x.1 :=
    (hasFDerivAt_id x.1).add (hasFDerivAt_const _ x.1) |>.congr_fderiv (by ext; simp)
  have hsub : ∀ (y : U3) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y),
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Subtype.val : U3 → EuclideanSpace ℝ (Fin 3)) y u =
        NormedSpace.fromTangentSpace y.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) y u) :=
    fun y u ↦ by rw [mvfderiv, TauCeti.Manifold.mfderiv_subtype_val]; rfl
  rw [hsub, hsub, hEq, hA.hasMFDerivAt.mfderiv]; rfl

end Cylindrical
end EuclideanSpace

namespace TauCeti.SmoothForm

private theorem contMDiff_mvfderiv_grayVectorField_opens
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Opens E} {α : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × U) ℝ 1}
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × U ↦ mvfderiv 𝓘(ℝ, E) (Subtype.val : U → E) q.2 (α.grayVectorField q.1 q.2)) :=
  (contMDiff_subtype_val.contMDiff_mvfderiv_apply (m := ∞) (n := ∞) (by simp)).comp
    (contMDiff_grayVectorField hc)

section Cylindrical

variable {U2 : Opens (EuclideanSpace ℝ (Fin 2))} {U3 : Opens (EuclideanSpace ℝ (Fin 3))}
  (hU : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ U3 ↔ toLp 2 ![x 0, x 1] ∈ U2)

private def cylGrayAmb
    (α : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (ℝ × U3) ℝ 1)
    (q : ℝ × U2) : EuclideanSpace ℝ (Fin 3) :=
  mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Subtype.val : U3 → EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace.cylindricalSection hU q.2)
    (α.grayVectorField q.1 (EuclideanSpace.cylindricalSection hU q.2))

private def cylGrayPlan
    (α : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (ℝ × U3) ℝ 1)
    (t : ℝ) (p : U2) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
  EuclideanSpace.proj3To2CLM (cylGrayAmb hU α (t, p))

private def cylGrayZ
    (α : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (ℝ × U3) ℝ 1)
    (q : ℝ × U2) : ℝ := cylGrayAmb hU α q 2

include hU in
private theorem cylBucketMem (q : U2) (z : ℝ) :
    EuclideanSpace.embed2To3CLM q.1 + z • EuclideanSpace.basisFun (Fin 3) ℝ 2 ∈ U3 := by
  have hq : toLp 2 ![(EuclideanSpace.embed2To3CLM q.1 +
      z • EuclideanSpace.basisFun (Fin 3) ℝ 2) 0,
      (EuclideanSpace.embed2To3CLM q.1 +
      z • EuclideanSpace.basisFun (Fin 3) ℝ 2) 1] = q.1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.embed2To3CLM_apply]
  exact (hU _).2 (hq.symm ▸ q.2)

private def cylGrayCurve
    (α : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (ℝ × U3) ℝ 1)
    (s : ℝ) (x : U3) (u : ℝ) : U3 :=
  let p := EuclideanSpace.cylindricalProj hU x
  ⟨EuclideanSpace.embed2To3CLM (timeDependentFlowOf (cylGrayPlan hU α) s u p).1 +
    (x.1 2 + ∫ r in s..u, cylGrayZ hU α (r, timeDependentFlowOf (cylGrayPlan hU α) s r p)) •
      EuclideanSpace.basisFun (Fin 3) ℝ 2,
    cylBucketMem hU (timeDependentFlowOf (cylGrayPlan hU α) s u p) _⟩

variable {α : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (ℝ × U3) ℝ 1}
  (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
  (hinv : ∀ (t c : ℝ),
    mpullback (EuclideanSpace.cylindricalTranslate hU c)
      (EuclideanSpace.cylindricalTranslate hU c).contMDiff
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α) =
    mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α)
  {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hKU : K ⊆ U2)
  (hker : ∀ (u : ℝ) (x : U3), toLp 2 ![x.1 0, x.1 1] ∉ K →
    (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x)

include hc in
private theorem contMDiff_cylGrayPlan :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (fun q : ℝ × U2 ↦ (⟨q.2, cylGrayPlan hU α q.1 q.2⟩ :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U2)) := by
  have hY : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (cylGrayAmb hU α) :=
    ((contMDiff_mvfderiv_grayVectorField_opens (α := α) hc).comp
      (contMDiff_fst.prodMk ((EuclideanSpace.contMDiff_cylindricalSection hU).comp
        contMDiff_snd))).congr fun _ ↦ rfl
  exact (EuclideanSpace.contMDiff_tangentBundle_opens_prod U2
    (X := fun t p ↦ EuclideanSpace.proj3To2CLM (cylGrayAmb hU α (t, p)))
    (EuclideanSpace.proj3To2CLM.contDiff.contMDiff.comp hY)).congr fun _ ↦ rfl

include hc in
private theorem continuous_cylGrayZ : Continuous (cylGrayZ hU α) := by
  have hY : Continuous (cylGrayAmb hU α) :=
    (contMDiff_mvfderiv_grayVectorField_opens (α := α) hc).continuous.comp
      (continuous_fst.prodMk
        ((EuclideanSpace.contMDiff_cylindricalSection hU).continuous.comp continuous_snd))
  let L2 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
    (EuclideanSpace.basisFun (Fin 3) ℝ 2)
  have hfun : cylGrayZ hU α = L2 ∘ cylGrayAmb hU α := funext fun q ↦ by
    change cylGrayAmb hU α q 2 = L2 (cylGrayAmb hU α q)
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.basisFun_inner]
  exact hfun ▸ L2.continuous.comp hY

include hc hker in
private theorem cylGray_eq_zero_of_notMem (u : ℝ) (p : U2) (hpK : p.1 ∉ K) :
    cylGrayPlan hU α u p = 0 ∧ cylGrayZ hU α (u, p) = 0 := by
  have hp_eq : toLp 2 ![(EuclideanSpace.cylindricalSection hU p).1 0,
      (EuclideanSpace.cylindricalSection hU p).1 1] = p.1 :=
    congrArg Subtype.val (EuclideanSpace.cylindricalProj_cylindricalSection hU p)
  have hg0 : α.grayVectorField u (EuclideanSpace.cylindricalSection hU p) = 0 :=
    grayVectorField_eq_zero (hc u) fun v ↦
      (hker v _ (hp_eq.symm ▸ hpK)).trans (hker u _ (hp_eq.symm ▸ hpK)).symm
  have h0 : cylGrayAmb hU α (u, p) = 0 := by rw [cylGrayAmb]; dsimp only; rw [hg0, map_zero]
  exact ⟨by rw [cylGrayPlan, h0, map_zero]; rfl, by rw [cylGrayZ, h0]; rfl⟩

include hc hK_comp hKU hker in
private theorem isComplete_cylGrayPlan :
    IsCompleteVectorField (timeDependentSuspensionField (cylGrayPlan hU α)) := by
  let K_U2 : Set U2 := (Subtype.val : U2 → EuclideanSpace ℝ (Fin 2)) ⁻¹' K
  have himg : (Subtype.val : U2 → EuclideanSpace ℝ (Fin 2)) '' K_U2 = K := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, K_U2, Subtype.exists, exists_and_right,
      exists_eq_right]; exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hKU hy, hy⟩⟩
  exact isCompleteVectorField_timeDependentSuspensionField
    ((contMDiff_cylGrayPlan hU hc).of_le (by simp)) (Subtype.isCompact_iff.2 (himg ▸ hK_comp))
    (fun u p hp ↦ (cylGray_eq_zero_of_notMem hU hc hker u p hp).1)

include hc hinv hK_comp hKU hker in
private theorem hasMFDerivAt_cylGrayCurve (s : ℝ) (x : U3) :
    cylGrayCurve hU α s x s = x ∧
      ∀ u : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cylGrayCurve hU α s x) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (α.grayVectorField u (cylGrayCurve hU α s x u))) := by
  refine ⟨Subtype.ext <| by ext i; fin_cases i <;>
    simp [cylGrayCurve, EuclideanSpace.cylindricalProj, timeDependentFlowOf_self,
      EuclideanSpace.embed2To3CLM_apply], fun u ↦ ?_⟩
  have hplan_sm := contMDiff_cylGrayPlan hU hc
  have hplan_comp := isComplete_cylGrayPlan hU hc hK_comp hKU hker
  let p := EuclideanSpace.cylindricalProj hU x
  have hd_plan : HasDerivAt (fun r ↦ (timeDependentFlowOf (cylGrayPlan hU α) s r p).1)
      (EuclideanSpace.proj3To2CLM
        (cylGrayAmb hU α (u, timeDependentFlowOf (cylGrayPlan hU α) s u p))) u := by
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve (g := (Subtype.val : U2 → _))
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      (hasMFDerivAt_timeDependentFlowOf (hplan_sm.of_le (by simp))
        (timeDependentFlowDomain_eq_univ hplan_comp ▸ Set.mem_univ ((s, u), p)))
    rwa [TauCeti.Manifold.mvfderiv_subtype_val_apply, cylGrayPlan] at hd
  have hψ_cont := (contMDiff_timeDependentFlowOf hplan_comp le_top hplan_sm).continuous
  have hint_cont : Continuous
      (fun r : ℝ ↦ cylGrayZ hU α (r, timeDependentFlowOf (cylGrayPlan hU α) s r p)) :=
    (continuous_cylGrayZ hU hc).comp (continuous_id.prodMk
      (hψ_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)))
  have hd_int : HasDerivAt
      (fun r ↦ x.1 2 + ∫ τ in s..r,
        cylGrayZ hU α (τ, timeDependentFlowOf (cylGrayPlan hU α) s τ p))
      (cylGrayZ hU α (u, timeDependentFlowOf (cylGrayPlan hU α) s u p)) u :=
    ((hint_cont.integral_hasStrictDerivAt s u).hasDerivAt).const_add (x.1 2)
  have hd_amb : HasDerivAt (fun r ↦ (cylGrayCurve hU α s x r).1)
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Subtype.val : U3 → EuclideanSpace ℝ (Fin 3))
        (cylGrayCurve hU α s x u) (α.grayVectorField u (cylGrayCurve hU α s x u))) u := by
    refine ((EuclideanSpace.embed2To3CLM.hasFDerivAt.comp_hasDerivAt u hd_plan).add
      (hd_int.smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 2))).congr_deriv ?_
    let y := cylGrayCurve hU α s x u
    have hinv_u := (grayVectorField_and_rate_diffeomorph_invariant hc
      (EuclideanSpace.cylindricalTranslate hU (y.1 2)) (fun r ↦ hinv r (y.1 2)) u
      (EuclideanSpace.cylindricalSection hU (EuclideanSpace.cylindricalProj hU y))).1
    have hmv := EuclideanSpace.mvfderiv_subtype_val_cylindricalTranslate hU (y.1 2)
      (EuclideanSpace.cylindricalSection hU (EuclideanSpace.cylindricalProj hU y))
      (α.grayVectorField u
        (EuclideanSpace.cylindricalSection hU (EuclideanSpace.cylindricalProj hU y)))
    rw [hinv_u, EuclideanSpace.cylindricalTranslate_cylindricalSection hU y] at hmv
    have hmv' : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : U3 → EuclideanSpace ℝ (Fin 3)) y (α.grayVectorField u y) =
        cylGrayAmb hU α (u, EuclideanSpace.cylindricalProj hU y) := hmv
    have hproj_y : EuclideanSpace.cylindricalProj hU y =
        timeDependentFlowOf (cylGrayPlan hU α) s u p := Subtype.ext <| by
      ext i; fin_cases i <;> simp [y, cylGrayCurve, EuclideanSpace.cylindricalProj, p,
        EuclideanSpace.embed2To3CLM_apply]
    rw [hmv', hproj_y]; ext i; fin_cases i <;>
      simp [cylGrayZ, EuclideanSpace.embed2To3CLM_apply, EuclideanSpace.proj3To2CLM_apply]
  exact EuclideanSpace.hasMFDerivAt_opens_of_hasDerivAt hd_amb

include hU hc hinv hK_comp hKU hker in
/-- **Completeness of the cylindrical Gray vector field** on an open cylinder `U3 ⊆ ℝ³` over
`U2 ⊆ ℝ²` with vertical translation invariance and compact planar support `K ⊆ U2`. -/
theorem isCompleteVectorField_cylindrical_grayVectorField :
    IsCompleteVectorField (timeDependentSuspensionField α.grayVectorField) := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]; rintro ⟨s, x⟩
  refine Set.eq_univ_iff_forall.2 fun τ ↦ TauCeti.mem_flowDomain.1 ?_
  obtain ⟨hself, hderiv⟩ := hasMFDerivAt_cylGrayCurve hU hc hinv hK_comp hKU hker s x
  have hmem := mem_timeDependentFlowDomain_of_hasMFDerivAt (s := s) (t := s + τ)
    (a := min s (s + τ) - 1) (b := max s (s + τ) + 1) (fun u _ ↦ hderiv u)
    ⟨by linarith [min_le_left s (s + τ)], by linarith [le_max_left s (s + τ)]⟩
    ⟨by linarith [min_le_right s (s + τ)], by linarith [le_max_right s (s + τ)]⟩
  rwa [hself, mem_timeDependentFlowDomain, add_sub_cancel_left] at hmem

include hU hc hinv hK_comp hKU hker in
/-- **Compactly supported cylindrical Gray stability** on an open cylinder `U3 ⊆ ℝ³` over
`U2 ⊆ ℝ²`: Gray's flow yields jointly smooth isotopies `G : ℝ → U3 ≃ₘ U3` and `ψ : ℝ → U2 ≃ₘ U2`,
a vertical shift `h : ℝ → U2 → ℝ`, and a conformal factor `lam : ℝ → U2 → ℝ` fixed outside `K`
with `G_t(x₀, x₁, x₂) = (ψ_t(x₀, x₁), x₂ + h_t(x₀, x₁))` and `G_t^* α_t = lam_t(π(x)) • α_0`. -/
theorem exists_cylindrical_gray_isotopy :
    ∃ (G : ℝ → U3 ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ U3)
      (ψ : ℝ → U2 ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ U2)
      (h lam : ℝ → U2 → ℝ),
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun q : ℝ × U3 ↦ G q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × U2 ↦ ψ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, ℝ) ∞ (fun q : ℝ × U2 ↦ h q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, ℝ) ∞ (fun q : ℝ × U2 ↦ lam q.1 q.2)) ∧
      (G 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) U3 ∞ ∧
        ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) U2 ∞ ∧
        ∀ p : U2, h 0 p = 0 ∧ lam 0 p = 1) ∧
      ((∀ (t : ℝ) (x : U3),
          (G t x).1 = toLp 2
            ![(ψ t (EuclideanSpace.cylindricalProj hU x)).1 0,
              (ψ t (EuclideanSpace.cylindricalProj hU x)).1 1,
              x.1 2 + h t (EuclideanSpace.cylindricalProj hU x)]) ∧
        ∀ (t c : ℝ) (x : U3),
          G t (EuclideanSpace.cylindricalTranslate hU c x) =
            EuclideanSpace.cylindricalTranslate hU c (G t x)) ∧
      ((∀ (t : ℝ) (x : U3), toLp 2 ![x.1 0, x.1 1] ∉ K → G t x = x) ∧
        ∀ (t : ℝ) (p : U2), p.1 ∉ K → ψ t p = p ∧ h t p = 0) ∧
      ((∀ (t : ℝ) (p : U2), 0 < lam t p) ∧
        (∀ (t : ℝ) (x : U3),
          (mpullback (G t) (G t).contMDiff
            (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α)).1 x =
            lam t (EuclideanSpace.cylindricalProj hU x) •
              (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).1 x) ∧
        ∀ (t : ℝ) (x : U3), toLp 2 ![x.1 0, x.1 1] ∉ K →
          (∀ u : ℝ, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).1 x =
            (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).1 x) →
          lam t (EuclideanSpace.cylindricalProj hU x) = 1) := by
  have hY_plan_smooth := contMDiff_cylGrayPlan hU hc
  have hY_plan_comp := isComplete_cylGrayPlan hU hc hK_comp hKU hker
  have hgray_comp := isCompleteVectorField_cylindrical_grayVectorField hU hc hinv hK_comp hKU hker
  have hgray_smooth := contMDiff_grayVectorField hc
  let sec0 := EuclideanSpace.cylindricalSection hU
  have hsec0 := EuclideanSpace.contMDiff_cylindricalSection hU
  let G : ℝ → U3 ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ U3 :=
    fun t ↦ timeDependentFlowDiffeomorph hgray_comp le_top hgray_smooth 0 t
  let ψ : ℝ → U2 ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ U2 :=
    fun t ↦ timeDependentFlowDiffeomorph hY_plan_comp le_top hY_plan_smooth 0 t
  let h : ℝ → U2 → ℝ := fun t p ↦ ∫ r in (0 : ℝ)..t, cylGrayZ hU α (r, ψ r p)
  let lam : ℝ → U2 → ℝ := fun t p ↦ Real.exp (∫ u in (0 : ℝ)..t, α.grayRate (u, G u (sec0 p)))
  have hG_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun q : ℝ × U3 ↦ G q.1 q.2) := by
    simp_rw [G, timeDependentFlowDiffeomorph_apply]
    exact (contMDiff_timeDependentFlowOf hgray_comp le_top hgray_smooth).comp
      (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hψ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : ℝ × U2 ↦ ψ q.1 q.2) := by
    simp_rw [ψ, timeDependentFlowDiffeomorph_apply]
    exact (contMDiff_timeDependentFlowOf hY_plan_comp le_top hY_plan_smooth).comp
      (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hG_coord : ∀ (t : ℝ) (x : U3),
      (G t x).1 = toLp 2 ![(ψ t (EuclideanSpace.cylindricalProj hU x)).1 0,
        (ψ t (EuclideanSpace.cylindricalProj hU x)).1 1,
        x.1 2 + h t (EuclideanSpace.cylindricalProj hU x)] := fun t x ↦ by
    obtain ⟨hself, hderiv⟩ := hasMFDerivAt_cylGrayCurve hU hc hinv hK_comp hKU hker 0 x
    have heq := timeDependentFlowOf_eq_of_hasMFDerivAt (hgray_smooth.of_le (by simp))
      (s := 0) (t := t) (a := min 0 t - 1) (b := max 0 t + 1) (fun u _ ↦ hderiv u)
      ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
      ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
    rw [hself] at heq; simp_rw [h, G, ψ, timeDependentFlowDiffeomorph_apply]; rw [heq]
    ext i; fin_cases i <;> simp [cylGrayCurve, EuclideanSpace.embed2To3CLM_apply]
  have hG_trans (t c : ℝ) (x : U3) :
      G t (EuclideanSpace.cylindricalTranslate hU c x) =
        EuclideanSpace.cylindricalTranslate hU c (G t x) := by
    simpa only [G, timeDependentFlowDiffeomorph_apply] using grayFlow_diffeomorph_equivariant hc
      hgray_comp (EuclideanSpace.cylindricalTranslate hU c) (fun u ↦ hinv u c) 0 t x
  obtain ⟨hpull_G, hlam3_smooth⟩ := grayFlow_pullback_and_smooth_factor hc hgray_comp
  have hrate_eq (u : ℝ) (x : U3) : α.grayRate (u, G u x) =
      α.grayRate (u, G u (sec0 (EuclideanSpace.cylindricalProj hU x))) := by
    conv_lhs => rw [← EuclideanSpace.cylindricalTranslate_cylindricalSection hU x,
      hG_trans u (x.1 2)]
    exact (grayVectorField_and_rate_diffeomorph_invariant hc
      (EuclideanSpace.cylindricalTranslate hU (x.1 2)) (fun r ↦ hinv r (x.1 2)) u _).2
  have hh_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × U2 ↦ h q.1 q.2) := by
    let L2 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.basisFun (Fin 3) ℝ 2)
    have hfun : (fun q : ℝ × U2 ↦ h q.1 q.2) =
        fun q : ℝ × U2 ↦ L2 (Subtype.val (G q.1 (sec0 q.2))) := funext fun ⟨t, p⟩ ↦ by
      change h t p = L2 (G t (sec0 p)).1
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.basisFun_inner,
        hG_coord t (sec0 p), EuclideanSpace.cylindricalProj_cylindricalSection hU p]
      simp [sec0, EuclideanSpace.cylindricalSection, EuclideanSpace.embed2To3CLM_apply]
    exact hfun ▸ L2.contDiff.contMDiff.comp (contMDiff_subtype_val.comp
      (hG_smooth.comp (contMDiff_fst.prodMk (hsec0.comp contMDiff_snd))))
  have hG_out (t : ℝ) (x : U3) (hxK : toLp 2 ![x.1 0, x.1 1] ∉ K) : G t x = x := by
    rw [timeDependentFlowDiffeomorph_apply]
    exact timeDependentFlowOf_eq_self_of_forall_eq_zero (hgray_smooth.of_le (by simp))
      (fun u ↦ grayVectorField_eq_zero (hc u) fun v ↦
        (hker v x hxK).trans (hker u x hxK).symm) 0 t
  refine ⟨G, ψ, h, lam, ⟨hG_smooth, hψ_smooth, hh_smooth,
      hlam3_smooth.comp (contMDiff_fst.prodMk (hsec0.comp contMDiff_snd))⟩,
    ⟨by ext x; simp [G], by ext p; simp [ψ], fun p ↦ ⟨by simp [h], by simp [lam]⟩⟩,
    ⟨hG_coord, hG_trans⟩, ⟨hG_out, fun t p hpK ↦ ?_⟩,
    ⟨fun _ _ ↦ Real.exp_pos _, fun t x ↦ ?_, fun t x hxK hstat ↦ ?_⟩⟩
  · have hψ_fix : ∀ r : ℝ, ψ r p = p := fun r ↦ by
      rw [timeDependentFlowDiffeomorph_apply]
      exact timeDependentFlowOf_eq_self_of_forall_eq_zero (hY_plan_smooth.of_le (by simp))
        (fun u ↦ (cylGray_eq_zero_of_notMem hU hc hker u p hpK).1) 0 r
    exact ⟨hψ_fix t, by simp only [h, hψ_fix, (cylGray_eq_zero_of_notMem hU hc hker _ p hpK).2,
      intervalIntegral.integral_zero]⟩
  · rw [hpull_G t x]; congr 3; ext u; exact hrate_eq u x
  · have hrate0 : ∀ u : ℝ,
        α.grayRate (u, G u (sec0 (EuclideanSpace.cylindricalProj hU x))) = 0 := fun u ↦ by
      rw [← hrate_eq u x, hG_out u x hxK, grayRate_def]
      let w := (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField x
      have hd := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ ![w]).hasFDerivAt
        |>.comp_hasDerivAt u (α.hasDerivAt_mpullback_prodMk_timeDeriv u x)
      have hconst : (⇑(ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ ![w]) ∘
          fun r ↦ (mpullback (Prod.mk r) (contMDiff_const.prodMk contMDiff_id) α).1 x) =
          fun _ ↦ (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).1 x ![w] :=
        funext fun r ↦ ContinuousAlternatingMap.apply_apply.trans
          (DFunLike.congr_fun (hstat r) ![w])
      exact (hconst ▸ hd).unique (hasDerivAt_const u _)
    simp [lam, hrate0]

end Cylindrical
end TauCeti.SmoothForm

/-! ### Part 4: Vertical Jacobian scaling under pullback of metric-dual 1-forms -/

namespace EuclideanSpace

/-- The Euclidean metric-dual rough one-form `v ↦ ⟪m x, v⟫_ℝ` of a vector field on `ℝⁿ`. -/
@[expose] def metricDualRoughOneForm {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    TauCeti.RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) ℝ (0 : Fin 1)
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (m x)).comp
      (NormedSpace.fromTangentSpace x).toContinuousLinearMap)

/-- Definitional unfolding of `EuclideanSpace.metricDualRoughOneForm`. -/
theorem metricDualRoughOneForm_def {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    metricDualRoughOneForm m x =
      ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) ℝ (0 : Fin 1)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (m x)).comp
          (NormedSpace.fromTangentSpace x).toContinuousLinearMap) := rfl

/-- Evaluation of `EuclideanSpace.metricDualRoughOneForm` on a tangent vector. -/
@[simp] theorem metricDualRoughOneForm_apply {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    metricDualRoughOneForm m x ![v] = ⟪m x, NormedSpace.fromTangentSpace x v⟫_ℝ := by
  simp [metricDualRoughOneForm_def, InnerProductSpace.toDual_apply_apply]

section VerticalScaling

variable {φ m₀ m₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Vertical Jacobian scaling law.** If `fderiv ℝ φ p e_z = σ • e_z` and
`(φ^* α₁)_p = lam • α₀_p` for metric-dual 1-forms of `m₁, m₀`, `σ * m₁ (φ p) 2 = lam * m₀ p 2`. -/
theorem pullback_z_component_eq_div {p : EuclideanSpace ℝ (Fin 3)} {σ lam : ℝ}
    (hφ : DifferentiableAt ℝ φ p)
    (hz : fderiv ℝ φ p (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      σ • EuclideanSpace.basisFun (Fin 3) ℝ 2)
    (hpull : TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (metricDualRoughOneForm m₁) p =
      lam • metricDualRoughOneForm m₀ p) :
    σ * m₁ (φ p) 2 = lam * m₀ p 2 := by
  let e₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p :=
    (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.basisFun (Fin 3) ℝ 2)
  have heval := DFunLike.congr_fun hpull ![e₂]
  rw [TauCeti.mpullback_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))] at heval
  have hmf : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ p (![e₂] i)) =
      ![(NormedSpace.fromTangentSpace (φ p)).symm (σ • EuclideanSpace.basisFun (Fin 3) ℝ 2)] := by
    ext i; fin_cases i; exact hz ▸ DFunLike.congr_fun hφ.hasFDerivAt.hasMFDerivAt.mfderiv e₂
  rw [hmf, metricDualRoughOneForm_apply, ContinuousLinearEquiv.apply_symm_apply, inner_smul_right,
    EuclideanSpace.inner_basisFun_real, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    metricDualRoughOneForm_apply, ContinuousLinearEquiv.apply_symm_apply,
    EuclideanSpace.inner_basisFun_real] at heval
  exact heval

/-- Division form of `EuclideanSpace.pullback_z_component_eq_div` when `σ ≠ 0`. -/
theorem z_component_eq_div_of_pullback {p : EuclideanSpace ℝ (Fin 3)} {σ lam : ℝ}
    (hφ : DifferentiableAt ℝ φ p)
    (hz : fderiv ℝ φ p (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      σ • EuclideanSpace.basisFun (Fin 3) ℝ 2)
    (hpull : TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (metricDualRoughOneForm m₁) p =
      lam • metricDualRoughOneForm m₀ p)
    (hσ : σ ≠ 0) : m₁ (φ p) 2 = (lam / σ) * m₀ p 2 := by
  have h := pullback_z_component_eq_div hφ hz hpull; field_simp; linarith

/-- Sign preservation of the `z`-component under conformal pullback with `0 < lam` and `0 < σ`. -/
theorem z_component_sign_iff_of_pullback {p : EuclideanSpace ℝ (Fin 3)} {σ lam : ℝ}
    (hφ : DifferentiableAt ℝ φ p)
    (hz : fderiv ℝ φ p (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      σ • EuclideanSpace.basisFun (Fin 3) ℝ 2)
    (hpull : TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (metricDualRoughOneForm m₁) p =
      lam • metricDualRoughOneForm m₀ p)
    (hlam : 0 < lam) (hσ : 0 < σ) :
    (0 < m₁ (φ p) 2 ↔ 0 < m₀ p 2) ∧ (m₁ (φ p) 2 < 0 ↔ m₀ p 2 < 0) ∧
      (m₁ (φ p) 2 = 0 ↔ m₀ p 2 = 0) := by
  have h := z_component_eq_div_of_pullback hφ hz hpull hσ.ne'
  have hq : 0 < lam / σ := div_pos hlam hσ
  have hneg : (lam / σ) * m₀ p 2 < 0 ↔ m₀ p 2 < 0 := by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hq, neg_pos]
  rw [h]; exact ⟨mul_pos_iff_of_pos_left hq, hneg, by simp [hq.ne']⟩

/-- Smooth-form version of `EuclideanSpace.pullback_z_component_eq_div` for smooth one-forms
`α₁, α₀` agreeing at `φ p` and `p` with the Euclidean metric-dual 1-forms of `m₁` and `m₀`. -/
theorem pullback_z_component_eq_div_smooth
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ)
    {α₀ α₁ : TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℝ 1}
    {p : EuclideanSpace ℝ (Fin 3)} {σ lam : ℝ} (hα₀ : α₀.1 p = metricDualRoughOneForm m₀ p)
    (hα₁ : α₁.1 (φ p) = metricDualRoughOneForm m₁ (φ p))
    (hz : fderiv ℝ φ p (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      σ • EuclideanSpace.basisFun (Fin 3) ℝ 2)
    (hpull : (TauCeti.SmoothForm.mpullback φ hφ α₁).1 p = lam • α₀.1 p) :
    σ * m₁ (φ p) 2 = lam * m₀ p 2 := by
  refine pullback_z_component_eq_div ((contMDiff_iff_contDiff.1 hφ).differentiable (by simp) p)
    hz ?_
  ext v
  simpa [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply, hα₁, hα₀] using
    DFunLike.congr_fun hpull v

end VerticalScaling
end EuclideanSpace
