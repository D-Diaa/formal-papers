module

public import PaperLib.Geometry.WeakFinsler.FunkDistance
public import PaperLib.Geometry.WeakFinsler.WeakLength

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Tautological Weak Finsler Structure and Coincidence with the Funk Weak Metric

This module formalizes the tautological weak Finsler structure on an open subset $\Omega$ of a real
normed space $E$ viewed as an open $C^1$ submanifold (`TopologicalSpace.Opens E`), identifies its
fiberwise Lagrangian with the basepoint Minkowski functional `Convex.minkowskiFun`, establishes
domain-inclusion monotonicity of the induced piecewise-$C^1$ weak length metric, and proves that on
every open convex domain $\Omega \subseteq E$, affine segments minimize tautological weak Finsler
length and the tautological weak Finsler distance coincides with the Funk weak metric
(`Metric.funkEDist` / `Metric.funkDist`).

## Main declarations

- `Convex.radialExtent_eq_add_radialExtent_add_smul`, `Convex.minkowskiFun_lt_clm`: ray-parameter
  shift identity for `Convex.radialExtent` and closed-form Minkowski functional of an open
  half-space $\{z \in E \mid f(z) < s\}$ defined by a continuous linear functional $f$.
- `Manifold.opensTangentVec`, `Manifold.opensTangentEquiv`,
  `Manifold.tautologicalWeakFinsler`, `Manifold.weakFinslerFiber_tautologicalWeakFinsler`,
  `Manifold.isOpen_tautologicalWeakFinsler`,
  `Manifold.isWeakFinslerStructure_tautologicalWeakFinsler`: canonical ambient tangent-vector
  identification $T\Omega \to E$, fiberwise continuous linear isomorphism $T_x\Omega \simeq_L E$,
  the tautological weak Finsler structure $\widetilde{\Omega} = \{(x, \xi) \in T\Omega \mid
  x + \xi \in \Omega\}$, its translated fiber $\Omega_x = -x + \Omega$, openness in $T\Omega$, and
  verification of `Manifold.IsWeakFinslerStructure` for convex $\Omega$.
- `Manifold.weakFinslerLagrangian_tautologicalWeakFinsler`,
  `Manifold.weakFinslerLagrangian_tautologicalWeakFinsler_lt_top`,
  `Manifold.upperSemicontinuous_weakFinslerLagrangian_tautological`,
  `Manifold.continuous_fiber_weakFinslerLagrangian_tautological`,
  `Manifold.tautologicalLength`, `Manifold.tautologicalDist`,
  `Manifold.isWeakLengthStructure_tautologicalLength`,
  `Manifold.isWeakEMetric_tautologicalDist`,
  `Manifold.tautologicalLength_eq_lintegral_Ioo`,
  `Manifold.tautologicalDist_eq_sInf_lintegral`: exact identification of the tautological
  Lagrangian with `Convex.minkowskiFun`, finiteness, upper semicontinuity, fiberwise continuity,
  the induced tautological length and distance, and ambient-derivative integral formulas.
- `Manifold.inclusion_comp_mem_piecewiseC1Paths`, `Manifold.tautologicalLength_inclusion_le`,
  `Manifold.tautologicalDist_anti`: pushforward of piecewise-$C^1$ paths along open inclusions
  $\Omega \subseteq \Omega'$ and domain-inclusion antitonicity $d_{\Omega'} \le d_\Omega$.
- `Manifold.tautologicalSegmentPath`, `Manifold.tautologicalLength_segment_eq_funkEDist`,
  `Manifold.funkEDist_le_tautologicalDist`, `Manifold.tautologicalDist_eq_funkEDist`,
  `Manifold.toReal_tautologicalDist_eq_funkDist`,
  `Manifold.tautologicalLength_segment_eq_tautologicalDist`,
  `Manifold.tautologicalLength_segment_le_of_mem_piecewiseC1Paths`,
  `Manifold.isWeakGeodesicSegment_tautologicalSegmentPath`: canonical affine segment path
  $[0, 1] \to \Omega$, exact equality $d_\Omega = F_\Omega$, length minimality of affine segments
  among all piecewise-$C^1$ paths, weak geodesic segment property, and a concrete 2D unit-disk
  asymmetry benchmark (`Manifold.unitDiskOpens`).
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal ContDiff Manifold Topology Pointwise

/-! ### 1. Ray-Shift and Half-Space Minkowski Lemmas -/

namespace Convex

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Shifting the basepoint along a ray by $t \ge 0$ with $x + t\xi \in \Omega$ decomposes the
radial extent additively: $r_\Omega(x, \xi) = \mathrm{ofReal}(t) + r_\Omega(x + t\xi, \xi)$. -/
theorem radialExtent_eq_add_radialExtent_add_smul {Ω : Set E} {x ξ : E} {t : ℝ}
    (ht : 0 ≤ t) (hmem : x + t • ξ ∈ Ω) :
    radialExtent Ω x ξ = ENNReal.ofReal t + radialExtent Ω (x + t • ξ) ξ := by
  rw [radialExtent_def, radialExtent_def]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨u, ⟨_, huΩ⟩, rfl⟩
    rcases le_or_gt u t with hut | htu
    · exact (ENNReal.ofReal_le_ofReal hut).trans le_self_add
    · have hs0 : 0 ≤ u - t := by linarith
      have hsΩ : (x + t • ξ) + (u - t) • ξ ∈ Ω := by
        convert huΩ using 1; rw [sub_smul]; abel
      have hle : ENNReal.ofReal (u - t) ≤
          sSup ((fun s : ℝ ↦ ENNReal.ofReal s) ''
            {s : ℝ | 0 ≤ s ∧ (x + t • ξ) + s • ξ ∈ Ω}) :=
        le_sSup ⟨u - t, ⟨hs0, hsΩ⟩, rfl⟩
      calc
        ENNReal.ofReal u = ENNReal.ofReal t + ENNReal.ofReal (u - t) := by
          rw [← ENNReal.ofReal_add ht hs0]; ring_nf
        _ ≤ ENNReal.ofReal t + _ := add_le_add_right hle _
  · have ht_le : ENNReal.ofReal t ≤
        sSup ((fun u : ℝ ↦ ENNReal.ofReal u) '' {u : ℝ | 0 ≤ u ∧ x + u • ξ ∈ Ω}) :=
      le_sSup ⟨t, ⟨ht, hmem⟩, rfl⟩
    rw [← add_tsub_cancel_of_le ht_le]
    refine add_le_add_right (sSup_le ?_) _
    rintro _ ⟨s, ⟨hs0, hsΩ⟩, rfl⟩
    refine ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ?_
    have htsΩ : x + (t + s) • ξ ∈ Ω := by convert hsΩ using 1; rw [add_smul]; abel
    rw [← ENNReal.ofReal_add ht hs0]
    exact le_sSup ⟨t + s, ⟨add_nonneg ht hs0, htsΩ⟩, rfl⟩

end Module

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sSup_ofReal_Ico_eq {t₀ : ℝ} (ht₀ : 0 < t₀) :
    sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Ico 0 t₀) = ENNReal.ofReal t₀ := by
  refine le_antisymm (sSup_le fun _ ⟨t, ht, h⟩ ↦ h ▸ ENNReal.ofReal_le_ofReal ht.2.le) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rcases le_or_gt t₀ (ε : ℝ) with htε | hεt
  · exact (ENNReal.ofReal_le_ofReal htε).trans (ENNReal.ofReal_coe_nnreal.trans_le le_add_self)
  · set r := t₀ - (ε : ℝ) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [NNReal.coe_pos.mpr hε]
    have hrt : r < t₀ := by dsimp [r]; linarith [NNReal.coe_pos.mpr hε]
    have hle : ENNReal.ofReal r ≤ sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Ico 0 t₀) :=
      le_sSup ⟨r, ⟨hr0.le, hrt⟩, rfl⟩
    calc
      ENNReal.ofReal t₀ ≤ ENNReal.ofReal (r + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith [NNReal.coe_pos.mpr hε])
      _ = ENNReal.ofReal r + ε := by
        rw [ENNReal.ofReal_add hr0.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
      _ ≤ sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Ico 0 t₀) + ε := by gcongr

/-- Explicit Minkowski functional of the open half-space $\{z \in E \mid f(z) < s\}$ defined by a
continuous linear functional $f : E \to \mathbb{R}$ at any point $x$ satisfying $f(x) < s$. -/
theorem minkowskiFun_lt_clm {f : E →L[ℝ] ℝ} {s : ℝ} {x : E} (hx : f x < s) (ξ : E) :
    minkowskiFun {z : E | f z < s} x ξ = ENNReal.ofReal (max (f ξ / (s - f x)) 0) := by
  have hden : 0 < s - f x := sub_pos.mpr hx
  rcases le_or_gt (f ξ) 0 with hle | hpos
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hle hden.le), ENNReal.ofReal_zero]
    refine minkowskiFun_eq_zero_of_ray_subset fun t ht ↦ ?_
    change f (x + t • ξ) < s
    rw [map_add, map_smul, smul_eq_mul]
    nlinarith
  · rw [max_eq_left (div_pos hpos hden).le]
    set t₀ : ℝ := (s - f x) / f ξ
    have ht₀ : 0 < t₀ := div_pos hden hpos
    have hset : {t : ℝ | 0 ≤ t ∧ x + t • ξ ∈ {z : E | f z < s}} = Ico 0 t₀ := by
      ext t; rw [Set.mem_ofPred_eq, Set.mem_Ico]
      refine and_congr_right fun _ ↦ ?_
      rw [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      dsimp only [t₀]; rw [lt_div_iff₀ hpos]; constructor <;> intro h <;> linarith
    rw [minkowskiFun_def, radialExtent_def, hset, sSup_ofReal_Ico_eq ht₀,
      ← ENNReal.ofReal_inv_of_pos ht₀, inv_div]

end NormedSpace

end Convex

/-! ### 2. Open-Submanifold Tangent Identification and Tautological Weak Finsler Structure -/

namespace Manifold

section TautologicalStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical ambient tangent-vector extraction $T\Omega \to E$ on an open subset
$\Omega \subseteq E$ of a real normed space, mapping $v = (x, \xi) \in T\Omega$ to the ambient
pushforward $(d\iota_x)(\xi) \in E$ along $\iota = \mathrm{Subtype.val} : \Omega \to E$. -/
noncomputable def opensTangentVec (Ω : TopologicalSpace.Opens E)
    (v : TangentBundle 𝓘(ℝ, E) Ω) : E :=
  NormedSpace.fromTangentSpace v.proj.1
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) v.proj) v.2)

lemma opensTangentVec_def (Ω : TopologicalSpace.Opens E) (v : TangentBundle 𝓘(ℝ, E) Ω) :
    opensTangentVec Ω v = NormedSpace.fromTangentSpace v.proj.1
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) v.proj) v.2) := rfl

@[simp, grind =]
lemma opensTangentVec_zero (Ω : TopologicalSpace.Opens E) (x : Ω) :
    opensTangentVec Ω (Bundle.TotalSpace.mk' E x 0) = 0 := by
  simp [opensTangentVec_def, map_zero]

@[simp, grind =]
lemma opensTangentVec_add (Ω : TopologicalSpace.Opens E) (x : Ω)
    (ξ η : TangentSpace 𝓘(ℝ, E) x) :
    opensTangentVec Ω (Bundle.TotalSpace.mk' E x (ξ + η)) =
      opensTangentVec Ω (Bundle.TotalSpace.mk' E x ξ) +
        opensTangentVec Ω (Bundle.TotalSpace.mk' E x η) := by
  rw [opensTangentVec_def, opensTangentVec_def, opensTangentVec_def]
  change NormedSpace.fromTangentSpace x.1
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) x) (ξ + η)) =
    NormedSpace.fromTangentSpace x.1 ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) x) ξ) +
      NormedSpace.fromTangentSpace x.1 ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) x) η)
  rw [map_add, (NormedSpace.fromTangentSpace x.1).map_add]

@[simp, grind =]
lemma opensTangentVec_smul (Ω : TopologicalSpace.Opens E) (x : Ω) (c : ℝ)
    (ξ : TangentSpace 𝓘(ℝ, E) x) :
    opensTangentVec Ω (Bundle.TotalSpace.mk' E x (c • ξ)) =
      c • opensTangentVec Ω (Bundle.TotalSpace.mk' E x ξ) := by
  rw [opensTangentVec_def, opensTangentVec_def]
  change NormedSpace.fromTangentSpace x.1
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) x) (c • ξ)) =
    c • NormedSpace.fromTangentSpace x.1 ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) x) ξ)
  rw [map_smul, (NormedSpace.fromTangentSpace x.1).map_smul]

/-- Fiberwise continuous linear isomorphism $T_x\Omega \simeq_L E$ induced by the canonical chart
trivialization of an open subset $\Omega \subseteq E$. -/
noncomputable def opensTangentEquiv (Ω : TopologicalSpace.Opens E) (x : Ω) :
    TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
  VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x

lemma opensTangentEquiv_def (Ω : TopologicalSpace.Opens E) (x : Ω) :
    opensTangentEquiv Ω x =
      VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x := rfl

/-- On each fiber $T_x\Omega$, `opensTangentEquiv Ω x` agrees with `opensTangentVec Ω`. -/
@[simp, grind =]
theorem opensTangentEquiv_apply (Ω : TopologicalSpace.Opens E) (x : Ω)
    (ξ : TangentSpace 𝓘(ℝ, E) x) :
    opensTangentEquiv Ω x ξ = opensTangentVec Ω (Bundle.TotalSpace.mk' E x ξ) := by
  let e := VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace 𝓘(ℝ, E)) x
  let z : E := e ξ
  have hsymm_Ω : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : Ω → Type _) x).symmL ℝ x z = ξ := by
    have hcoe := (trivializationAt E (TangentSpace 𝓘(ℝ, E) : Ω → Type _)
      x).symm_continuousLinearEquivAt_eq (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x)
    exact (congr_fun hcoe z).symm.trans (e.symm_apply_apply ξ)
  have hbridge := (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
    (I := 𝓘(ℝ, E)) x).self_of_nhds z
  rw [hsymm_Ω] at hbridge
  let u : TangentSpace 𝓘(ℝ, E) x.1 :=
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x.1).symmL ℝ x.1 z
  have hu_model : NormedSpace.fromTangentSpace x.1 u = z := by
    have hmod : NormedSpace.fromTangentSpace x.1 u =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x.1
          (Bundle.TotalSpace.mk' E x.1 u)).2 := by rw [trivializationAt_model_space_apply]; rfl
    have hsymm_E : u = (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x.1).symm x.1 z :=
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x.1).symmL_apply (R := ℝ)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.1) z
    rw [hmod, hsymm_E]
    exact congrArg Prod.snd ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _)
      x.1).apply_mk_symm
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.1) z)
  rw [opensTangentEquiv_def, opensTangentVec_def, TauCeti.Manifold.mfderiv_subtype_val]
  change z = NormedSpace.fromTangentSpace x.1
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x ξ)
  exact hu_model.symm.trans (congrArg (NormedSpace.fromTangentSpace x.1) hbridge.symm)

@[simp, grind =]
lemma opensTangentVec_symm (Ω : TopologicalSpace.Opens E) (x : Ω) (w : E) :
    opensTangentVec Ω (Bundle.TotalSpace.mk' E x ((opensTangentEquiv Ω x).symm w)) = w := by
  rw [← opensTangentEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The ambient tangent-vector map `opensTangentVec Ω : TΩ → E` is continuous. -/
theorem continuous_opensTangentVec (Ω : TopologicalSpace.Opens E) :
    Continuous (opensTangentVec Ω) := by
  have hsub : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (Subtype.val : Ω → E) := contMDiff_subtype_val
  have htm : Continuous (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E)) :=
    hsub.continuous_tangentMap le_rfl
  have hmodel : Continuous (fun w : TangentBundle 𝓘(ℝ, E) E ↦
      NormedSpace.fromTangentSpace w.proj w.2) := by
    refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
    have hid := ((FiberBundle.continuousAt_totalSpace E id).mp (continuousAt_id (x := w₀))).2
    have heq : (fun w : TangentBundle 𝓘(ℝ, E) E ↦ NormedSpace.fromTangentSpace w.proj w.2) =
        fun w ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) w₀.proj w).2 := by
      ext w; rw [trivializationAt_model_space_apply]; rfl
    rwa [heq]
  exact hmodel.comp htm

private lemma contMDiffOn_opens_iff_contDiffOn {Ω : TopologicalSpace.Opens E} {n : ℕ∞ω}
    {f : ℝ → Ω} {s : Set ℝ} :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n f s ↔ ContDiffOn ℝ n (Subtype.val ∘ f) s := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact forall₂_congr fun t _ ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f s t).symm

/-- Along any curve $\gamma : \mathbb{R} \to \Omega$, `opensTangentVec Ω` maps the manifold
velocity `(γ t, mfderiv% γ t 1)` to the ambient derivative `deriv (Subtype.val ∘ γ) t`. -/
theorem opensTangentVec_mfderiv_one (Ω : TopologicalSpace.Opens E) (γ : ℝ → Ω) (t : ℝ) :
    opensTangentVec Ω (Bundle.TotalSpace.mk' E (γ t) (mfderiv% γ t 1)) =
      deriv (Subtype.val ∘ γ) t := by
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t
  · have hsub : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) (γ t) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    rw [opensTangentVec_def]
    change NormedSpace.fromTangentSpace ((Subtype.val ∘ γ) t)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Ω → E) (γ t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1)) =
        deriv (Subtype.val ∘ γ) t
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp t hsub hmd, mfderiv_eq_fderiv,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact fderiv_apply_one_eq_deriv
  · have hnot_val : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Subtype.val ∘ γ) t := by
      intro hval
      exact hmd ((ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ univ t).mp hval)
    have hnot_diff : ¬ DifferentiableAt ℝ (Subtype.val ∘ γ) t :=
      fun hd ↦ hnot_val hd.mdifferentiableAt
    rw [mfderiv_zero_of_not_mdifferentiableAt hmd, zero_apply,
      opensTangentVec_zero, deriv_zero_of_not_differentiableAt hnot_diff]

/-- The *tautological weak Finsler structure*
$\widetilde{\Omega} = \{v = (x, \xi) \in T\Omega \mid x + \xi \in \Omega\}$ on an open subset
$\Omega \subseteq E$. -/
noncomputable def tautologicalWeakFinsler (Ω : TopologicalSpace.Opens E) :
    Set (TangentBundle 𝓘(ℝ, E) Ω) :=
  {v : TangentBundle 𝓘(ℝ, E) Ω | v.proj.1 + opensTangentVec Ω v ∈ (Ω : Set E)}

lemma tautologicalWeakFinsler_def (Ω : TopologicalSpace.Opens E) :
    tautologicalWeakFinsler Ω =
      {v : TangentBundle 𝓘(ℝ, E) Ω | v.proj.1 + opensTangentVec Ω v ∈ (Ω : Set E)} := rfl

@[simp, grind =]
lemma mem_tautologicalWeakFinsler {Ω : TopologicalSpace.Opens E}
    {v : TangentBundle 𝓘(ℝ, E) Ω} :
    v ∈ tautologicalWeakFinsler Ω ↔ v.proj.1 + opensTangentVec Ω v ∈ (Ω : Set E) := Iff.rfl

/-- Fiber identification $\Omega_x = -x + \Omega$: for every $x \in \Omega$, the fiber of
`tautologicalWeakFinsler Ω` over $x$ is the preimage of $(-x.1) +ᵥ \Omega$ under
`opensTangentEquiv Ω x`. -/
theorem weakFinslerFiber_tautologicalWeakFinsler (Ω : TopologicalSpace.Opens E) (x : Ω) :
    weakFinslerFiber 𝓘(ℝ, E) (tautologicalWeakFinsler Ω) x =
      opensTangentEquiv Ω x ⁻¹' ((-x.1) +ᵥ (Ω : Set E)) := by
  ext ξ
  rw [mem_weakFinslerFiber, mem_tautologicalWeakFinsler, mem_preimage, opensTangentEquiv_apply,
    mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]

/-- Under `opensTangentEquiv Ω x`, the fiber of `tautologicalWeakFinsler Ω` at $x$ maps onto the
translated domain $-x + \Omega$. -/
theorem image_opensTangentEquiv_weakFinslerFiber_tautological
    (Ω : TopologicalSpace.Opens E) (x : Ω) :
    opensTangentEquiv Ω x '' weakFinslerFiber 𝓘(ℝ, E) (tautologicalWeakFinsler Ω) x =
      (-x.1) +ᵥ (Ω : Set E) := by
  rw [weakFinslerFiber_tautologicalWeakFinsler]
  exact (opensTangentEquiv Ω x).toEquiv.image_preimage _

/-- Every fiber of `tautologicalWeakFinsler Ω` is open in $T_x\Omega$. -/
theorem isOpen_weakFinslerFiber_tautologicalWeakFinsler (Ω : TopologicalSpace.Opens E) (x : Ω) :
    IsOpen (weakFinslerFiber 𝓘(ℝ, E) (tautologicalWeakFinsler Ω) x) := by
  rw [weakFinslerFiber_tautologicalWeakFinsler]
  exact (Ω.isOpen.vadd (-x.1)).preimage (opensTangentEquiv Ω x).continuous

/-- For every open subset $\Omega \subseteq E$, `tautologicalWeakFinsler Ω` is an open subset of
$T\Omega$. -/
theorem isOpen_tautologicalWeakFinsler (Ω : TopologicalSpace.Opens E) :
    IsOpen (tautologicalWeakFinsler Ω) := by
  have hcont : Continuous (fun v : TangentBundle 𝓘(ℝ, E) Ω ↦ v.proj.1 + opensTangentVec Ω v) :=
    (continuous_subtype_val.comp (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))).add
      (continuous_opensTangentVec Ω)
  exact Ω.isOpen.preimage hcont

/-- When $\Omega \subseteq E$ is convex, `tautologicalWeakFinsler Ω` is a weak Finsler structure on
$\Omega$. -/
theorem isWeakFinslerStructure_tautologicalWeakFinsler {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) :
    IsWeakFinslerStructure 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω) := fun x ↦ by
  rw [weakFinslerFiber_tautologicalWeakFinsler]
  refine ⟨(hconv.vadd (-x.1)).linear_preimage (opensTangentEquiv Ω x).toLinearMap, ?_⟩
  simp [mem_vadd_set_iff_neg_vadd_mem]

end TautologicalStructure

/-! ### 3. Tautological Lagrangian, Piecewise-$C^1$ Length, and Induced Distance -/

section TautologicalLengthAndDist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact identification of the Lagrangian of `tautologicalWeakFinsler Ω` with the basepoint
Minkowski functional `Convex.minkowskiFun`: for every $v = (x, \xi) \in T\Omega$,
$p_{\widetilde{\Omega}}(v) = \mu_{\Omega, x}(\xi)$. -/
@[simp, grind =]
theorem weakFinslerLagrangian_tautologicalWeakFinsler (Ω : TopologicalSpace.Opens E)
    (v : TangentBundle 𝓘(ℝ, E) Ω) :
    weakFinslerLagrangian 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω) v =
      Convex.minkowskiFun (Ω : Set E) v.proj.1 (opensTangentVec Ω v) := by
  rw [weakFinslerLagrangian_def, Convex.minkowskiFun_def, Convex.radialExtent_def]
  congr 3; ext t
  simp only [Set.mem_ofPred_eq, mem_tautologicalWeakFinsler, opensTangentVec_smul]

/-- For every open subset $\Omega \subseteq E$, the tautological Lagrangian is everywhere finite on
$T\Omega$. -/
theorem weakFinslerLagrangian_tautologicalWeakFinsler_lt_top (Ω : TopologicalSpace.Opens E)
    (v : TangentBundle 𝓘(ℝ, E) Ω) :
    weakFinslerLagrangian 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω) v < ⊤ := by
  rw [weakFinslerLagrangian_tautologicalWeakFinsler]
  exact Convex.minkowskiFun_lt_top_of_mem_interior (Ω.isOpen.interior_eq.symm ▸ v.proj.2) _

/-- When $\Omega \subseteq E$ is convex, the tautological Lagrangian is upper semicontinuous on
$T\Omega$. -/
theorem upperSemicontinuous_weakFinslerLagrangian_tautological {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) :
    UpperSemicontinuous (weakFinslerLagrangian 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω)) :=
  upperSemicontinuous_weakFinslerLagrangian_of_isOpen
    (isWeakFinslerStructure_tautologicalWeakFinsler hconv) (isOpen_tautologicalWeakFinsler Ω)

/-- When $\Omega \subseteq E$ is convex, the tautological Lagrangian is continuous on each tangent
fiber $T_x\Omega$. -/
theorem continuous_fiber_weakFinslerLagrangian_tautological {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (x : Ω) :
    Continuous (fun ξ : TangentSpace 𝓘(ℝ, E) x ↦
      weakFinslerLagrangian 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω)
        (Bundle.TotalSpace.mk' E x ξ)) := by
  have heq : (fun ξ : TangentSpace 𝓘(ℝ, E) x ↦
      weakFinslerLagrangian 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω)
        (Bundle.TotalSpace.mk' E x ξ)) =
      (Convex.minkowskiFun (Ω : Set E) x.1 ∘ opensTangentEquiv Ω x) := by
    ext ξ; simp
  rw [heq]
  exact (Convex.continuous_minkowskiFun_of_mem_interior hconv
    (Ω.isOpen.interior_eq.symm ▸ x.2)).comp (opensTangentEquiv Ω x).continuous

/-- Tautological weak Finsler length $\ell_{\widetilde{\Omega}}(\gamma)$ of an interval path
$\gamma$ in $\Omega$. -/
noncomputable def tautologicalLength (Ω : TopologicalSpace.Opens E)
    (γ : Metric.IntervalPath Ω) : ℝ≥0∞ :=
  weakFinslerLength 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω) γ

lemma tautologicalLength_def (Ω : TopologicalSpace.Opens E) (γ : Metric.IntervalPath Ω) :
    tautologicalLength Ω γ = weakFinslerLength 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω) γ := rfl

/-- Tautological weak Finsler distance $d_\Omega(x, y)$ between points $x, y \in \Omega$, defined
as the infimum of `tautologicalLength Ω γ` over all piecewise-$C^1$ paths in $\Omega$ from $x$ to
$y$. -/
noncomputable def tautologicalDist (Ω : TopologicalSpace.Opens E) (x y : Ω) : ℝ≥0∞ :=
  weakFinslerDist 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω) x y

lemma tautologicalDist_def (Ω : TopologicalSpace.Opens E) (x y : Ω) :
    tautologicalDist Ω x y = weakFinslerDist 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω) x y := rfl

/-- When $\Omega \subseteq E$ is convex, `tautologicalLength Ω` is a weak length structure on
`piecewiseC1Paths 𝓘(ℝ, E) Ω`. -/
theorem isWeakLengthStructure_tautologicalLength {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) :
    Metric.IsWeakLengthStructure (piecewiseC1Paths 𝓘(ℝ, E) Ω) (tautologicalLength Ω) :=
  isWeakLengthStructure_weakFinslerLength (isWeakFinslerStructure_tautologicalWeakFinsler hconv)

/-- When $\Omega \subseteq E$ is convex, `tautologicalDist Ω` is an extended weak metric on
$\Omega$. -/
theorem isWeakEMetric_tautologicalDist {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) :
    Metric.IsWeakEMetric (tautologicalDist Ω) :=
  isWeakEMetric_weakFinslerDist (isWeakFinslerStructure_tautologicalWeakFinsler hconv)

/-- On the open interior $(u, v)$ of any $C^1$ piece $\gamma : [u, v] \to \Omega$, the ambient
curve $\iota \circ \gamma : \mathbb{R} \to E$ is differentiable and the tautological Lagrangian of
$(\gamma(t), \dot{\gamma}(t))$ equals $\mu_{\Omega, \gamma(t)}((\iota \circ \gamma)'(t))$. -/
theorem differentiableAt_and_lagrangian_of_contMDiffOn_Ioo {Ω : TopologicalSpace.Opens E}
    {γ : ℝ → Ω} {u v t : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Set.Icc u v))
    (ht : t ∈ Set.Ioo u v) :
    DifferentiableAt ℝ (Subtype.val ∘ γ) t ∧
      weakFinslerLagrangian 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω)
        (Bundle.TotalSpace.mk' E (γ t) (mfderiv% γ t 1)) =
      Convex.minkowskiFun (Ω : Set E) (γ t).1 (deriv (Subtype.val ∘ γ) t) := by
  have hcd : ContDiffOn ℝ 1 (Subtype.val ∘ γ) (Set.Icc u v) :=
    contMDiffOn_opens_iff_contDiffOn.mp hγ
  refine ⟨(hcd.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero, ?_⟩
  rw [weakFinslerLagrangian_tautologicalWeakFinsler, opensTangentVec_mfderiv_one]

/-- Along any piecewise-$C^1$ path $\gamma \in \Gamma_{\mathrm{pw}}^{C^1}(\Omega)$, for almost
every $t \in (a, b)$ (specifically off the finite partition breakpoints), the ambient curve
$\iota \circ \gamma$ is differentiable at $t$ and the tautological Lagrangian integrand equals
`Convex.minkowskiFun (Ω : Set E) (γ.toFun t).1 (deriv (Subtype.val ∘ γ.toFun) t)`. -/
theorem ae_differentiableAt_and_lagrangian_of_mem_piecewiseC1Paths
    {Ω : TopologicalSpace.Opens E} {γ : Metric.IntervalPath Ω}
    (hγ : γ ∈ piecewiseC1Paths 𝓘(ℝ, E) Ω) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo γ.a γ.b),
      DifferentiableAt ℝ (Subtype.val ∘ γ.toFun) t ∧
        weakFinslerLagrangian 𝓘(ℝ, E) Ω (tautologicalWeakFinsler Ω)
          (Bundle.TotalSpace.mk' E (γ.toFun t) (mfderiv% γ.toFun t 1)) =
        Convex.minkowskiFun (Ω : Set E) (γ.toFun t).1 (deriv (Subtype.val ∘ γ.toFun) t) := by
  rcases hγ with hab | hpw
  · rw [hab, Ioo_self, Measure.restrict_empty]; simp
  · rw [restrict_Ioo_eq_restrict_Icc]
    refine hpw.induction_on (fun u v _ hpiece ↦ ?_) (fun u v w huv hvw ih₁ ih₂ ↦ ?_)
    · rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
        differentiableAt_and_lagrangian_of_contMDiffOn_Ioo hpiece ht
    · rw [← Icc_union_Icc_eq_Icc huv.le hvw.le, ae_restrict_union_iff]
      exact ⟨ih₁, ih₂⟩

/-- Ambient-derivative Lebesgue integral formula for `tautologicalLength` over $[a, b]$. -/
theorem tautologicalLength_eq_lintegral_Icc (Ω : TopologicalSpace.Opens E)
    (γ : Metric.IntervalPath Ω) :
    tautologicalLength Ω γ = ∫⁻ t in Set.Icc γ.a γ.b,
      Convex.minkowskiFun (Ω : Set E) (γ.toFun t).1 (deriv (Subtype.val ∘ γ.toFun) t) := by
  rw [tautologicalLength_def, weakFinslerLength_def]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [weakFinslerLagrangian_tautologicalWeakFinsler, opensTangentVec_mfderiv_one]

/-- Ambient-derivative Lebesgue integral formula for `tautologicalLength` over $(a, b)$. -/
theorem tautologicalLength_eq_lintegral_Ioo (Ω : TopologicalSpace.Opens E)
    (γ : Metric.IntervalPath Ω) :
    tautologicalLength Ω γ = ∫⁻ t in Set.Ioo γ.a γ.b,
      Convex.minkowskiFun (Ω : Set E) (γ.toFun t).1 (deriv (Subtype.val ∘ γ.toFun) t) := by
  rw [tautologicalLength_eq_lintegral_Icc, restrict_Ioo_eq_restrict_Icc]

/-- Explicit variational formula for `tautologicalDist Ω x y` as the infimum of
$\int_a^b \mu_{\Omega, \gamma(t)}(\dot{\gamma}(t))\,dt$ over all piecewise-$C^1$ paths in $\Omega$
from $x$ to $y$. -/
theorem tautologicalDist_eq_sInf_lintegral (Ω : TopologicalSpace.Opens E) (x y : Ω) :
    tautologicalDist Ω x y = sInf ((fun γ : Metric.IntervalPath Ω ↦
      ∫⁻ t in Set.Icc γ.a γ.b,
        Convex.minkowskiFun (Ω : Set E) (γ.toFun t).1 (deriv (Subtype.val ∘ γ.toFun) t)) ''
      {γ ∈ piecewiseC1Paths 𝓘(ℝ, E) Ω | γ.toFun γ.a = x ∧ γ.toFun γ.b = y}) := by
  rw [tautologicalDist_def, weakFinslerDist_def, Metric.weakLengthDist_def]
  congr 1; ext r; constructor <;> rintro ⟨γ, hγ, rfl⟩
  · exact ⟨γ, hγ, (tautologicalLength_eq_lintegral_Icc Ω γ).symm⟩
  · exact ⟨γ, hγ, tautologicalLength_eq_lintegral_Icc Ω γ⟩

end TautologicalLengthAndDist

/-! ### 4. Domain-Inclusion Monotonicity -/

section InclusionMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pushing forward a piecewise-$C^1$ interval path in $\Omega$ along an open inclusion
$\Omega \subseteq \Omega'$ yields a piecewise-$C^1$ interval path in $\Omega'$. -/
theorem inclusion_comp_mem_piecewiseC1Paths {Ω Ω' : TopologicalSpace.Opens E}
    (hsub : (Ω : Set E) ⊆ (Ω' : Set E)) {γ : Metric.IntervalPath Ω}
    (hγ : γ ∈ piecewiseC1Paths 𝓘(ℝ, E) Ω) :
    (⟨γ.a, γ.b, γ.le, Opens.inclusion hsub ∘ γ.toFun⟩ : Metric.IntervalPath Ω') ∈
      piecewiseC1Paths 𝓘(ℝ, E) Ω' := by
  rcases hγ with hab | hpw
  · exact Or.inl hab
  · right
    dsimp only
    exact hpw.induction_on
      (fun u v huv hpiece ↦
        .of_contMDiffOn huv ((contMDiff_inclusion hsub).comp_contMDiffOn hpiece))
      (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Enlarging the open domain $\Omega \subseteq \Omega'$ decreases `tautologicalLength` along any
interval path pushed forward into $\Omega'$. -/
theorem tautologicalLength_inclusion_le {Ω Ω' : TopologicalSpace.Opens E}
    (hsub : (Ω : Set E) ⊆ (Ω' : Set E)) (γ : Metric.IntervalPath Ω) :
    tautologicalLength Ω' ⟨γ.a, γ.b, γ.le, Opens.inclusion hsub ∘ γ.toFun⟩ ≤
      tautologicalLength Ω γ := by
  rw [tautologicalLength_eq_lintegral_Ioo, tautologicalLength_eq_lintegral_Ioo]
  refine lintegral_mono_ae (Eventually.of_forall fun t ↦ ?_)
  exact Convex.minkowskiFun_anti hsub (γ.toFun t).1 (deriv (Subtype.val ∘ γ.toFun) t)

/-- Domain-inclusion antitonicity of the tautological weak Finsler distance: if
$\Omega \subseteq \Omega'$ are open subsets of $E$, then $d_{\Omega'}(x, y) \le d_\Omega(x, y)$
for all $x, y \in \Omega$. -/
theorem tautologicalDist_anti {Ω Ω' : TopologicalSpace.Opens E}
    (hsub : (Ω : Set E) ⊆ (Ω' : Set E)) (x y : Ω) :
    tautologicalDist Ω' ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ ≤ tautologicalDist Ω x y := by
  rw [tautologicalDist_def Ω x y, weakFinslerDist_def, Metric.weakLengthDist_def]
  refine le_sInf ?_
  rintro _ ⟨γ, ⟨hγ, hx, hy⟩, rfl⟩
  let γ' : Metric.IntervalPath Ω' := ⟨γ.a, γ.b, γ.le, Opens.inclusion hsub ∘ γ.toFun⟩
  have hγ' : γ' ∈ piecewiseC1Paths 𝓘(ℝ, E) Ω' := inclusion_comp_mem_piecewiseC1Paths hsub hγ
  have hx' : γ'.toFun γ'.a = ⟨x.1, hsub x.2⟩ :=
    Subtype.ext (by dsimp [γ']; exact congr_arg Subtype.val hx)
  have hy' : γ'.toFun γ'.b = ⟨y.1, hsub y.2⟩ :=
    Subtype.ext (by dsimp [γ']; exact congr_arg Subtype.val hy)
  calc
    tautologicalDist Ω' ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩
        ≤ tautologicalLength Ω' γ' := by
          rw [tautologicalDist_def, weakFinslerDist_def, tautologicalLength_def]
          exact Metric.weakLengthDist_le_of_mem _ hγ' hx' hy'
    _ ≤ tautologicalLength Ω γ := tautologicalLength_inclusion_le hsub γ

end InclusionMonotonicity

/-! ### 5. Affine Segment Minimality and Equality with the Funk Weak Metric -/

section SegmentAndFunkEquality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical affine segment interval path $\gamma : [0, 1] \to \Omega$ from $x$ to $y$ in a convex
open subset $\Omega \subseteq E$, given on $[0, 1]$ by $\gamma(t) = (1 - t)x + t y$ and clamped to
$x$ for $t \le 0$ and $y$ for $t \ge 1$. -/
noncomputable def tautologicalSegmentPath (Ω : TopologicalSpace.Opens E)
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) : Metric.IntervalPath Ω where
  a := 0
  b := 1
  le := zero_le_one
  toFun t := ⟨(1 - max 0 (min 1 t)) • x.1 + max 0 (min 1 t) • y.1,
    hconv x.2 y.2 (sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 t)))
      (le_max_left 0 _) (sub_add_cancel 1 _)⟩

lemma tautologicalSegmentPath_def (Ω : TopologicalSpace.Opens E)
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    tautologicalSegmentPath Ω hconv x y =
      ⟨0, 1, zero_le_one, fun t ↦ ⟨(1 - max 0 (min 1 t)) • x.1 + max 0 (min 1 t) • y.1,
        hconv x.2 y.2 (sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 t)))
          (le_max_left 0 _) (sub_add_cancel 1 _)⟩⟩ := rfl

@[simp, grind =]
lemma tautologicalSegmentPath_a (Ω : TopologicalSpace.Opens E)
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    (tautologicalSegmentPath Ω hconv x y).a = 0 := rfl

@[simp, grind =]
lemma tautologicalSegmentPath_b (Ω : TopologicalSpace.Opens E)
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    (tautologicalSegmentPath Ω hconv x y).b = 1 := rfl

/-- On $t \in [0, 1]$, `tautologicalSegmentPath Ω hconv x y` evaluates in $E$ to
$(1 - t)x + t y = x + t(y - x)$. -/
theorem tautologicalSegmentPath_apply_of_mem_Icc (Ω : TopologicalSpace.Opens E)
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ((tautologicalSegmentPath Ω hconv x y).toFun t).1 = (1 - t) • x.1 + t • y.1 := by
  dsimp [tautologicalSegmentPath]
  rw [min_eq_right ht.2, max_eq_right ht.1]

@[simp, grind =]
lemma tautologicalSegmentPath_apply_zero (Ω : TopologicalSpace.Opens E)
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    (tautologicalSegmentPath Ω hconv x y).toFun 0 = x := by
  ext; rw [tautologicalSegmentPath_apply_of_mem_Icc Ω hconv x y ⟨le_rfl, zero_le_one⟩]; simp

@[simp, grind =]
lemma tautologicalSegmentPath_apply_one (Ω : TopologicalSpace.Opens E)
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    (tautologicalSegmentPath Ω hconv x y).toFun 1 = y := by
  ext; rw [tautologicalSegmentPath_apply_of_mem_Icc Ω hconv x y ⟨zero_le_one, le_rfl⟩]; simp

/-- The affine segment path `tautologicalSegmentPath Ω hconv x y` belongs to
`piecewiseC1Paths 𝓘(ℝ, E) Ω`. -/
theorem tautologicalSegmentPath_mem_piecewiseC1Paths (Ω : TopologicalSpace.Opens E)
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    tautologicalSegmentPath Ω hconv x y ∈ piecewiseC1Paths 𝓘(ℝ, E) Ω := by
  right
  refine TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one ?_
  rw [contMDiffOn_opens_iff_contDiffOn]
  have haff : ContDiff ℝ 1 (fun t : ℝ ↦ (1 - t) • x.1 + t • y.1) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  exact haff.contDiffOn.congr fun t ht ↦
    tautologicalSegmentPath_apply_of_mem_Icc Ω hconv x y ht

private lemma deriv_tautologicalSegmentPath_of_mem_Ioo (Ω : TopologicalSpace.Opens E)
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    deriv (Subtype.val ∘ (tautologicalSegmentPath Ω hconv x y).toFun) t = y.1 - x.1 := by
  have hev : (Subtype.val ∘ (tautologicalSegmentPath Ω hconv x y).toFun) =ᶠ[𝓝 t]
      fun s : ℝ ↦ x.1 + s • (y.1 - x.1) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    change ((tautologicalSegmentPath Ω hconv x y).toFun s).1 = _
    rw [tautologicalSegmentPath_apply_of_mem_Icc Ω hconv x y ⟨hs.1.le, hs.2.le⟩,
      sub_smul, one_smul, smul_sub]
    abel
  have hd : HasDerivAt (fun s : ℝ ↦ x.1 + s • (y.1 - x.1)) (y.1 - x.1) t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const (y.1 - x.1)).const_add x.1
  exact (hd.congr_of_eventuallyEq hev).deriv

private lemma lintegral_inv_sub_Ioo {r : ℝ} (hr1 : 1 < r) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((r - t)⁻¹) =
      ENNReal.ofReal (Real.log (r / (r - 1))) := by
  have hpos_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r - t := fun t ht ↦ by linarith [ht.2]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ (r - t)⁻¹) (Set.Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ (hpos_Icc t ht).ne'
  have hf_int_Ioo : IntegrableOn (fun t : ℝ ↦ (r - t)⁻¹) (Set.Ioo 0 1) volume :=
    hf_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 1)] fun t : ℝ ↦ (r - t)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      inv_nonneg.mpr (by linarith [ht.2])
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -Real.log (r - s)) ((r - t)⁻¹) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hsub : HasDerivAt (fun s : ℝ ↦ r - s) (0 - 1) t :=
      (hasDerivAt_const t r).sub (hasDerivAt_id t)
    have hlog := ((Real.hasDerivAt_log (hpos_Icc t ht).ne').comp t hsub).neg
    have hval : -((r - t)⁻¹ * (0 - 1)) = (r - t)⁻¹ := by ring
    exact hval ▸ hlog
  have hint_eq : ∫ t in (0 : ℝ)..1, (r - t)⁻¹ = Real.log (r / (r - 1)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hf_cont.intervalIntegrable_of_Icc zero_le_one), sub_zero, sub_neg_eq_add, add_comm,
      ← sub_eq_add_neg, Real.log_div (by linarith) (by linarith)]
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int_Ioo hf_nn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, hint_eq]

private lemma funkDist_eq_log_div_of_not_ray {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) {x y : Ω}
    (hray : ¬ (Convex.euclideanRay x.1 y.1 ⊆ (Ω : Set E))) :
    Metric.funkDist (Ω : Set E) x.1 y.1 =
      Real.log ((Convex.radialExtent (Ω : Set E) x.1 (y.1 - x.1)).toReal /
        ((Convex.radialExtent (Ω : Set E) x.1 (y.1 - x.1)).toReal - 1)) := by
  have hxy : x.1 ≠ y.1 := Convex.ne_of_not_euclideanRay_subset x.2 hray
  rw [Metric.funkDist_of_not_euclideanRay_subset hxy hray, Convex.norm_sub_boundaryExitPt_left,
    Convex.norm_sub_boundaryExitPt_right Ω.isOpen hconv x.2 y.2 hray,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))]

/-- The affine segment path $\gamma(t) = (1 - t)x + t y$ ($t \in [0, 1]$) has tautological weak
Finsler length equal to the Funk extended distance `Metric.funkEDist (Ω : Set E) x y`. -/
theorem tautologicalLength_segment_eq_funkEDist {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    tautologicalLength Ω (tautologicalSegmentPath Ω hconv x y) =
      Metric.funkEDist (Ω : Set E) x y := by
  let γ := tautologicalSegmentPath Ω hconv x y
  rw [tautologicalLength_eq_lintegral_Ioo, tautologicalSegmentPath_a, tautologicalSegmentPath_b,
    Metric.funkEDist_apply]
  by_cases hray : Convex.euclideanRay x.1 y.1 ⊆ (Ω : Set E)
  · rw [Metric.funkDist_of_euclideanRay_subset hray, ENNReal.ofReal_zero]
    refine setLIntegral_eq_zero measurableSet_Ioo fun t ht ↦ ?_
    rw [deriv_tautologicalSegmentPath_of_mem_Ioo Ω hconv x y ht,
      tautologicalSegmentPath_apply_of_mem_Icc Ω hconv x y ⟨ht.1.le, ht.2.le⟩]
    refine Convex.minkowskiFun_eq_zero_of_ray_subset fun s hs ↦ hray ⟨t + s, by linarith [ht.1], ?_⟩
    module
  · set r := (Convex.radialExtent (Ω : Set E) x.1 (y.1 - x.1)).toReal
    have hr1 : 1 < r := Convex.one_lt_toReal_radialExtent_sub Ω.isOpen hconv x.2 y.2 hray
    have hr_top : Convex.radialExtent (Ω : Set E) x.1 (y.1 - x.1) < ⊤ :=
      Convex.radialExtent_sub_lt_top hconv x.2 hray
    have hcongr : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        Convex.minkowskiFun (Ω : Set E) (γ.toFun t).1 (deriv (Subtype.val ∘ γ.toFun) t) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((r - t)⁻¹) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [deriv_tautologicalSegmentPath_of_mem_Ioo Ω hconv x y ht]
      have hseg_eq : (γ.toFun t).1 = x.1 + t • (y.1 - x.1) := by
        rw [tautologicalSegmentPath_apply_of_mem_Icc Ω hconv x y ⟨ht.1.le, ht.2.le⟩,
          sub_smul, one_smul, smul_sub]; abel
      have hmem : x.1 + t • (y.1 - x.1) ∈ (Ω : Set E) := hseg_eq ▸ (γ.toFun t).2
      have hshift := Convex.radialExtent_eq_add_radialExtent_add_smul ht.1.le hmem
      rw [← ENNReal.ofReal_toReal hr_top.ne] at hshift
      have hrt_pos : 0 < r - t := by linarith [ht.2]
      have hrad_t : Convex.radialExtent (Ω : Set E) (x.1 + t • (y.1 - x.1)) (y.1 - x.1) =
          ENNReal.ofReal (r - t) := by
        refine (ENNReal.add_right_inj (ENNReal.ofReal_ne_top (r := t))).mp ?_
        rw [← hshift, ← ENNReal.ofReal_add ht.1.le hrt_pos.le, add_sub_cancel]
      rw [hseg_eq, Convex.minkowskiFun_def, hrad_t, ENNReal.ofReal_inv_of_pos hrt_pos]
    rw [hcongr, lintegral_inv_sub_Ioo hr1, funkDist_eq_log_div_of_not_ray hconv hray]

private lemma ofReal_add_le_ofReal (a b : ℝ) :
    ENNReal.ofReal (a + b) ≤ ENNReal.ofReal a + ENNReal.ofReal b := by
  have hmax : ∀ z : ℝ, ENNReal.ofReal (max z 0) = ENNReal.ofReal z := fun z ↦ by
    rcases le_total z 0 with hz | hz <;> simp [hz]
  calc
    ENNReal.ofReal (a + b) ≤ ENNReal.ofReal (max a 0 + max b 0) :=
      ENNReal.ofReal_le_ofReal (add_le_add (le_max_left a 0) (le_max_left b 0))
    _ = ENNReal.ofReal (max a 0) + ENNReal.ofReal (max b 0) :=
      ENNReal.ofReal_add (le_max_right a 0) (le_max_right b 0)
    _ = ENNReal.ofReal a + ENNReal.ofReal b := by rw [hmax a, hmax b]

private lemma halfSpace_single_piece_lower_bound (f : E →L[ℝ] ℝ) (s : ℝ)
    (H : TopologicalSpace.Opens E) (hH : (H : Set E) = {z : E | f z < s})
    {α : ℝ → H} {u v : ℝ} (huv : u < v)
    (hpiece : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 α (Set.Icc u v)) :
    ENNReal.ofReal (Real.log (s - f (α u).1) - Real.log (s - f (α v).1)) ≤
      tautologicalLength H ⟨u, v, huv.le, α⟩ := by
  let β : ℝ → E := Subtype.val ∘ α
  let g : ℝ → ℝ := fun t ↦ s - f (β t)
  have hβ : ContDiffOn ℝ 1 β (Set.Icc u v) := contMDiffOn_opens_iff_contDiffOn.mp hpiece
  have hg_cd : ContDiffOn ℝ 1 g (Set.Icc u v) :=
    (contDiff_const.sub contDiff_id).comp_contDiffOn (f.contDiff.comp_contDiffOn hβ)
  have hg_pos : ∀ t, 0 < g t := fun t ↦ sub_pos.mpr (by
    have hm : (α t).1 ∈ {z : E | f z < s} := hH ▸ (α t).2
    exact hm)
  let q : ℝ → ℝ := fun t ↦ -derivWithin g (Set.Icc u v) t / g t
  let qm : ℝ → ℝ := fun t ↦ max (q t) 0
  have hg_cont : ContinuousOn g (Set.Icc u v) := hg_cd.continuousOn
  have hq_cont : ContinuousOn q (Set.Icc u v) :=
    (hg_cd.continuousOn_derivWithin (uniqueDiffOn_Icc huv) le_rfl).neg.div hg_cont
      fun t _ ↦ (hg_pos t).ne'
  have hqm_cont : ContinuousOn qm (Set.Icc u v) :=
    continuous_max.comp_continuousOn (hq_cont.prodMk continuousOn_const)
  have hq_int : IntervalIntegrable q volume u v := hq_cont.intervalIntegrable_of_Icc huv.le
  have hqm_int : IntervalIntegrable qm volume u v := hqm_cont.intervalIntegrable_of_Icc huv.le
  have hF_cont : ContinuousOn (fun t ↦ -Real.log (g t)) (Set.Icc u v) :=
    (Real.continuousOn_log.comp hg_cont fun t _ ↦ (hg_pos t).ne').neg
  have hderiv_Ioo : ∀ t ∈ Set.Ioo u v,
      HasDerivAt (fun τ ↦ -Real.log (g τ)) (q t) t ∧
        qm t = max (f (deriv β t) / (s - f (β t))) 0 := by
    intro t ht
    have hnhds : Set.Icc u v ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hβ_diff : DifferentiableAt ℝ β t := (hβ.contDiffAt hnhds).differentiableAt one_ne_zero
    have hg_hd : HasDerivAt g (0 - f (deriv β t)) t :=
      (hasDerivAt_const t s).sub (f.hasFDerivAt.comp_hasDerivAt t hβ_diff.hasDerivAt)
    have hdw : derivWithin g (Set.Icc u v) t = -f (deriv β t) := by
      rw [derivWithin_of_mem_nhds hnhds, hg_hd.deriv, zero_sub]
    have hqt : q t = f (deriv β t) / (s - f (β t)) := by dsimp [q, g]; rw [hdw, neg_neg]
    have hlog := ((Real.hasDerivAt_log (hg_pos t).ne').comp t hg_hd).neg
    have hval : -((g t)⁻¹ * (0 - f (deriv β t))) = q t := by rw [hqt]; dsimp [g]; ring
    exact ⟨hval ▸ hlog, by dsimp [qm]; rw [hqt]⟩
  have hftc : ∫ t in u..v, q t = Real.log (g u) - Real.log (g v) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le hF_cont
      (fun t ht ↦ (hderiv_Ioo t ht).1) hq_int]
    ring
  have hle_int : Real.log (g u) - Real.log (g v) ≤ ∫ t in u..v, qm t :=
    hftc ▸ intervalIntegral.integral_mono_on huv.le hq_int hqm_int fun t _ ↦ le_max_left _ _
  have hqm_Ioo : IntegrableOn qm (Set.Ioo u v) volume :=
    hqm_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hqm_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo u v)] qm :=
    Eventually.of_forall fun _ ↦ le_max_right _ _
  calc
    ENNReal.ofReal (Real.log (g u) - Real.log (g v))
        ≤ ENNReal.ofReal (∫ t in u..v, qm t) := ENNReal.ofReal_le_ofReal hle_int
    _ = ∫⁻ t in Set.Ioo u v, ENNReal.ofReal (qm t) := by
          rw [intervalIntegral.integral_of_le huv.le, integral_Ioc_eq_integral_Ioo,
            ofReal_integral_eq_lintegral_ofReal hqm_Ioo hqm_nn]
    _ = tautologicalLength H ⟨u, v, huv.le, α⟩ := by
          rw [tautologicalLength_eq_lintegral_Ioo]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hm : (α t).1 ∈ {z : E | f z < s} := hH ▸ (α t).2
          rw [(hderiv_Ioo t ht).2, hH]
          dsimp only [β, Function.comp_apply]
          exact (Convex.minkowskiFun_lt_clm hm _).symm

private lemma halfSpace_tautologicalDist_lower_bound (f : E →L[ℝ] ℝ) (s : ℝ)
    (H : TopologicalSpace.Opens E) (hH : (H : Set E) = {z : E | f z < s}) (x y : H) :
    ENNReal.ofReal (Real.log ((s - f x.1) / (s - f y.1))) ≤ tautologicalDist H x y := by
  have hpos : ∀ z : H, 0 < s - f z.1 := fun z ↦ sub_pos.mpr (by
    have hm : z.1 ∈ {w : E | f w < s} := hH ▸ z.2
    exact hm)
  rw [Real.log_div (hpos x).ne' (hpos y).ne', tautologicalDist_def, weakFinslerDist_def,
    Metric.weakLengthDist_def]
  refine le_sInf ?_
  rintro _ ⟨α, ⟨hα, hx, hy⟩, rfl⟩
  rw [← tautologicalLength_def, ← hx, ← hy]
  rcases hα with hab | hpw
  · rw [hab, sub_self, ENNReal.ofReal_zero]; exact zero_le
  · refine hpw.induction_on
      (P := fun u v ↦ ∀ huv : u ≤ v,
        ENNReal.ofReal (Real.log (s - f (α.toFun u).1) - Real.log (s - f (α.toFun v).1)) ≤
          tautologicalLength H ⟨u, v, huv, α.toFun⟩)
      (fun u v huv hpiece _ ↦ halfSpace_single_piece_lower_bound f s H hH huv hpiece)
      (fun u v w huv hvw ih₁ ih₂ huw ↦ ?_) α.le
    have htel : Real.log (s - f (α.toFun u).1) - Real.log (s - f (α.toFun w).1) =
        (Real.log (s - f (α.toFun u).1) - Real.log (s - f (α.toFun v).1)) +
          (Real.log (s - f (α.toFun v).1) - Real.log (s - f (α.toFun w).1)) := by ring
    have hadd_len : tautologicalLength H ⟨u, v, huv.le, α.toFun⟩ +
        tautologicalLength H ⟨v, w, hvw.le, α.toFun⟩ =
        tautologicalLength H ⟨u, w, huw, α.toFun⟩ := by
      simp only [tautologicalLength_eq_lintegral_Icc]
      rw [← restrict_Ioc_eq_restrict_Icc (a := v) (b := w), ← lintegral_union measurableSet_Ioc
        (disjoint_iff_forall_ne.mpr fun _ hx' _ hy' ↦ (hx'.2.trans_lt hy'.1).ne),
        Icc_union_Ioc_eq_Icc huv.le hvw.le]
    calc
      ENNReal.ofReal (Real.log (s - f (α.toFun u).1) - Real.log (s - f (α.toFun w).1))
          ≤ ENNReal.ofReal (Real.log (s - f (α.toFun u).1) - Real.log (s - f (α.toFun v).1)) +
              ENNReal.ofReal (Real.log (s - f (α.toFun v).1) - Real.log (s - f (α.toFun w).1)) := by
            rw [htel]; exact ofReal_add_le_ofReal _ _
      _ ≤ tautologicalLength H ⟨u, v, huv.le, α.toFun⟩ +
            tautologicalLength H ⟨v, w, hvw.le, α.toFun⟩ := add_le_add (ih₁ huv.le) (ih₂ hvw.le)
      _ = tautologicalLength H ⟨u, w, huw, α.toFun⟩ := hadd_len

/-- Hahn–Banach lower bound: on any open convex subset $\Omega \subseteq E$, the Funk extended
distance `Metric.funkEDist (Ω : Set E) x y` bounds `tautologicalDist Ω x y` from below. -/
theorem funkEDist_le_tautologicalDist {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    Metric.funkEDist (Ω : Set E) x y ≤ tautologicalDist Ω x y := by
  by_cases hray : Convex.euclideanRay x.1 y.1 ⊆ (Ω : Set E)
  · rw [Metric.funkEDist_apply, Metric.funkDist_of_euclideanRay_subset hray, ENNReal.ofReal_zero]
    exact zero_le
  · set a := Convex.boundaryExitPt (Ω : Set E) x.1 y.1
    have ha_fr : a ∈ frontier (Ω : Set E) :=
      Convex.boundaryExitPt_mem_frontier Ω.isOpen hconv x.2 y.2 hray
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv Ω.isOpen
      (Ω.isOpen.interior_eq ▸ ha_fr.2)
    set s := f a
    let H : TopologicalSpace.Opens E := ⟨{z : E | f z < s}, isOpen_lt f.continuous continuous_const⟩
    have hsub : (Ω : Set E) ⊆ (H : Set E) := fun z hz ↦ hf z hz
    set r := (Convex.radialExtent (Ω : Set E) x.1 (y.1 - x.1)).toReal
    have hr1 : 1 < r := Convex.one_lt_toReal_radialExtent_sub Ω.isOpen hconv x.2 y.2 hray
    have hs_eq : s = f x.1 + r * (f y.1 - f x.1) := by
      dsimp only [s, a]; rw [Convex.boundaryExitPt_def, map_add, map_smul, map_sub, smul_eq_mul]
    have hx_pos : 0 < s - f x.1 := sub_pos.mpr (hf x.1 x.2)
    have hdiff_ne : f y.1 - f x.1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, add_zero] at hs_eq; linarith
    have hquot : r / (r - 1) = (s - f x.1) / (s - f y.1) := by
      rw [show s - f x.1 = r * (f y.1 - f x.1) by linarith,
        show s - f y.1 = (r - 1) * (f y.1 - f x.1) by linarith, mul_div_mul_right _ _ hdiff_ne]
    calc
      Metric.funkEDist (Ω : Set E) x y
          = ENNReal.ofReal (Real.log ((s - f x.1) / (s - f y.1))) := by
            rw [Metric.funkEDist_apply, funkDist_eq_log_div_of_not_ray hconv hray, hquot]
      _ ≤ tautologicalDist H ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ :=
            halfSpace_tautologicalDist_lower_bound f s H rfl ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩
      _ ≤ tautologicalDist Ω x y := tautologicalDist_anti hsub x y

/-- On any open convex subset $\Omega \subseteq E$, the tautological weak Finsler distance
$d_\Omega$ equals the Funk extended weak metric $F_\Omega$. -/
theorem tautologicalDist_eq_funkEDist {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    tautologicalDist Ω x y = Metric.funkEDist (Ω : Set E) x y := by
  refine le_antisymm ?_ (funkEDist_le_tautologicalDist hconv x y)
  rw [← tautologicalLength_segment_eq_funkEDist hconv x y, tautologicalDist_def,
    weakFinslerDist_def, tautologicalLength_def]
  exact Metric.weakLengthDist_le_of_mem _ (tautologicalSegmentPath_mem_piecewiseC1Paths Ω hconv x y)
    (tautologicalSegmentPath_apply_zero Ω hconv x y)
    (tautologicalSegmentPath_apply_one Ω hconv x y)

/-- On any open convex subset $\Omega \subseteq E$, `tautologicalDist Ω` is everywhere finite. -/
theorem isFinite_tautologicalDist {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) :
    Metric.IsWeakEMetric.IsFinite (tautologicalDist Ω) := fun x y ↦ by
  rw [tautologicalDist_eq_funkEDist hconv x y]
  exact Metric.isFinite_funkEDist (Ω : Set E) x y

/-- Real-valued identification: for every open convex subset $\Omega \subseteq E$ and $x, y \in
\Omega$, `(tautologicalDist Ω x y).toReal = Metric.funkDist (Ω : Set E) x.1 y.1`. -/
theorem toReal_tautologicalDist_eq_funkDist {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    (tautologicalDist Ω x y).toReal = Metric.funkDist (Ω : Set E) x.1 y.1 := by
  rw [tautologicalDist_eq_funkEDist hconv x y, Metric.toReal_funkEDist Ω.isOpen hconv x y,
    Metric.funkSubDist_apply]

/-- The affine segment `[x, y]` realizes `tautologicalDist Ω x y`. -/
theorem tautologicalLength_segment_eq_tautologicalDist {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    tautologicalLength Ω (tautologicalSegmentPath Ω hconv x y) = tautologicalDist Ω x y := by
  rw [tautologicalLength_segment_eq_funkEDist hconv x y, tautologicalDist_eq_funkEDist hconv x y]

/-- Affine segment minimality: for every piecewise-$C^1$ path $\gamma$ in a convex open set
$\Omega$ from $x$ to $y$, `tautologicalSegmentPath Ω hconv x y` has tautological length at most
`tautologicalLength Ω γ`. -/
theorem tautologicalLength_segment_le_of_mem_piecewiseC1Paths {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) {x y : Ω} {γ : Metric.IntervalPath Ω}
    (hγ : γ ∈ piecewiseC1Paths 𝓘(ℝ, E) Ω) (hx : γ.toFun γ.a = x) (hy : γ.toFun γ.b = y) :
    tautologicalLength Ω (tautologicalSegmentPath Ω hconv x y) ≤ tautologicalLength Ω γ := by
  rw [tautologicalLength_segment_eq_tautologicalDist hconv x y, tautologicalDist_def,
    weakFinslerDist_def, tautologicalLength_def]
  exact Metric.weakLengthDist_le_of_mem _ hγ hx hy

/-- For any open convex subset $\Omega \subseteq E$ and $x, y \in \Omega$, the affine segment curve
`(tautologicalSegmentPath Ω hconv x y).toFun` is a weak geodesic segment on $[0, 1]$ from $x$ to
$y$ with respect to `tautologicalDist Ω`. -/
theorem isWeakGeodesicSegment_tautologicalSegmentPath {Ω : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (x y : Ω) :
    Metric.IsWeakGeodesicSegment (tautologicalDist Ω)
      (tautologicalSegmentPath Ω hconv x y).toFun 0 1 x y := by
  have hdist : tautologicalDist Ω =
      Metric.weakLengthDist (piecewiseC1Paths 𝓘(ℝ, E) Ω) (tautologicalLength Ω) :=
    funext₂ fun u v ↦ (tautologicalDist_def Ω u v).trans (weakFinslerDist_def _ u v)
  rw [hdist]
  have hseg := Metric.isWeakGeodesicSegment_of_eq_weakLengthDist
    (isPathGroupoid_piecewiseC1Paths (I := 𝓘(ℝ, E)) (M := Ω))
    (isWeakLengthStructure_tautologicalLength hconv)
    (tautologicalSegmentPath_mem_piecewiseC1Paths Ω hconv x y)
    (by
      rw [tautologicalSegmentPath_a, tautologicalSegmentPath_b,
        tautologicalSegmentPath_apply_zero, tautologicalSegmentPath_apply_one, ← hdist]
      exact tautologicalLength_segment_eq_tautologicalDist hconv x y)
    (by
      rw [tautologicalLength_segment_eq_tautologicalDist hconv x y]
      exact isFinite_tautologicalDist hconv x y)
  simpa only [tautologicalSegmentPath_a, tautologicalSegmentPath_b,
    tautologicalSegmentPath_apply_zero, tautologicalSegmentPath_apply_one] using hseg

end SegmentAndFunkEquality

/-! ### 6. Concrete Non-Degenerate Witness on the Open Unit Disk in $\mathbb{R}^2$ -/

section UnitDiskWitness

/-- The open Euclidean unit disk $B(0, 1) \subseteq \mathbb{R}^2$ packaged as an open submanifold
`TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def unitDiskOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

lemma unitDiskOpens_def :
    unitDiskOpens = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ := rfl

@[simp, grind =]
lemma mem_unitDiskOpens {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitDiskOpens ↔ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := Iff.rfl

/-- Intended-domain non-vacuity benchmark on `unitDiskOpens`: `tautologicalWeakFinsler` is an open
weak Finsler structure on $B(0, 1) \subseteq \mathbb{R}^2$ whose induced real-valued tautological
weak Finsler metric is a genuine asymmetric weak metric (`Metric.IsAsymmetricWeakMetric`). -/
theorem isAsymmetricWeakMetric_toReal_tautologicalDist_unitDiskOpens :
    IsWeakFinslerStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) unitDiskOpens
        (tautologicalWeakFinsler unitDiskOpens) ∧
      IsOpen (tautologicalWeakFinsler unitDiskOpens) ∧
      Metric.IsAsymmetricWeakMetric
        (fun x y : unitDiskOpens ↦ (tautologicalDist unitDiskOpens x y).toReal) := by
  have hconv : Convex ℝ (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) := convex_ball 0 1
  refine ⟨isWeakFinslerStructure_tautologicalWeakFinsler hconv,
    isOpen_tautologicalWeakFinsler unitDiskOpens, ?_⟩
  have heq : (fun x y : unitDiskOpens ↦ (tautologicalDist unitDiskOpens x y).toReal) =
      Metric.funkSubDist (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    ext x y
    exact toReal_tautologicalDist_eq_funkDist hconv x y
  rw [heq]
  exact Metric.isAsymmetricWeakMetric_funkSubDist_unitDisk

end UnitDiskWitness

end Manifold

end
