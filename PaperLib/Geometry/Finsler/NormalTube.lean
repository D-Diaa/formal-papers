module

public import PaperLib.Geometry.Finsler.ManifoldAlphaBeta
public import Mathlib.Analysis.Normed.Module.Normalize

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Unit
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorField.Immersion

/-!
# Normal-Tube Geometry: Regular-Level Divergence and Finsler Eikonal Uniqueness

Reusable differential-geometric infrastructure for normal-distance tubes and regular hypersurface
foliations of generalized $(\alpha, \beta)$-metrics on smooth finite-dimensional Riemannian
manifolds $(M, I)$:

1. **Intrinsic submanifold divergence on regular level sets**: identification of the ambient
   tangential divergence `tangentialDivergence I nBar Y` with the intrinsic Riemannian divergence
   of the lifted vector field on any regular level `{x ∈ U | f x = t}`
   (`exists_regularLevel_divergence_eq_tangentialDivergence`), yielding vanishing of any leafwise
   constant tangential divergence on a compact nonempty regular leaf
   (`const_tangentialDivergence_eq_zero_of_compact_regularLevel`).
2. **Finsler eikonal uniqueness via Hamiltonian characteristics**: local equality
   `eventuallyEq_of_genAlphaBeta_eikonal` of any two `C²` solutions of the generalized
   $(\alpha, \beta)$-metric eikonal equation `F*(d d_i) = 1` sharing a hypersurface level and
   coorientation.
3. **Domain-authentic witnesses on `EuclideanSpace ℝ (Fin 2)`**: compact unit-circle tangential
   divergence vanishing (`compact_circle_tangentialDivergence_zero_witness`) and sharpness of the
   coorientation hypothesis (`not_eventuallyEq_opposite_genAlphaBeta_eikonal_witness`).

## Main declarations

- `FinslerGeometry.exists_regularLevel_divergence_eq_tangentialDivergence`.
- `FinslerGeometry.const_tangentialDivergence_eq_zero_of_compact_regularLevel`.
- `FinslerGeometry.eventuallyEq_of_genAlphaBeta_eikonal`.
- `FinslerGeometry.compact_circle_tangentialDivergence_zero_witness`,
  `FinslerGeometry.not_eventuallyEq_opposite_genAlphaBeta_eikonal_witness`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter MeasureTheory Riemannian.Tensor Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace FinslerGeometry

/-! ### 1. Intrinsic Submanifold Divergence on Regular Level Sets -/

section RegularLevelDivergence

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
private lemma exists_local_tangent_extension {U : Set M} {f : M → ℝ}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hreg : ∀ x ∈ U, mvfderiv I f x ≠ 0)
    {x₀ : M} (hx₀ : x₀ ∈ U) {v : TangentSpace I x₀}
    (hv : inner ℝ v (NormedSpace.normalize (mgradient I f x₀)) = 0) :
    ∃ X : Π x : M, TangentSpace I x,
      ContMDiffAt I I.tangent 1 (T% X) x₀ ∧
      X x₀ = v ∧
      ∀ᶠ x in 𝓝 x₀, inner ℝ (X x) (NormedSpace.normalize (mgradient I f x)) = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀_base : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let c : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ e.localFrameCoeff I b i x₀ v
  let W : Π x : M, TangentSpace I x := fun x ↦ ∑ i, c i • chartLocalFrame (I := I) x₀ i x
  have hW_x₀ : W x₀ = v := by
    dsimp only [W, c]
    have := e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := fun _ ↦ v) hx₀_base
    simpa only [chartLocalFrame_def] using this.symm
  have hW_sm : ContMDiffAt I I.tangent 1 (T% W) x₀ := by
    have hsm : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        ContMDiffAt I I.tangent 1 (T% (fun x ↦ c i • chartLocalFrame (I := I) x₀ i x)) x₀ :=
      fun i _ ↦ contMDiffAt_const.smul_section
        ((contMDiffOn_chartLocalFrame (I := I) (n := 1) x₀ i).contMDiffAt
          (e.open_baseSet.mem_nhds hx₀_base))
    exact ContMDiffAt.sum_section hsm
  let nBar : Π x : M, TangentSpace I x := fun x ↦ NormedSpace.normalize (mgradient I f x)
  have hfg_ne : mgradient I f x₀ ≠ 0 := (mgradient_eq_zero_iff (I := I)).not.2 (hreg x₀ hx₀)
  have hnBar_sm : ContMDiffAt I I.tangent 1 (T% nBar) x₀ :=
    contMDiffAt_normalize_mgradient (I := I) (n := 1)
      ((hf.contMDiffAt (hU.mem_nhds hx₀)).of_le (by simp)) hfg_ne
  let X : Π x : M, TangentSpace I x := fun x ↦ W x - inner ℝ (W x) (nBar x) • nBar x
  have hX_sm : ContMDiffAt I I.tangent 1 (T% X) x₀ := by
    have hin : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ inner ℝ (W y) (nBar y)) x₀ :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hW_sm hnBar_sm
    exact hW_sm.sub_section (hin.smul_section hnBar_sm)
  have hX_x₀ : X x₀ = v := by
    dsimp only [X]; rw [hW_x₀, hv, zero_smul, sub_zero]
  have hf_cont : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) f x₀ :=
    (hf.contMDiffAt (hU.mem_nhds hx₀)).of_le (by simp)
  have hne_ev : ∀ᶠ x in 𝓝 x₀, mgradient I f x ≠ 0 := by
    have hmgrad_sm : ContMDiffAt I I.tangent 1 (T% (mgradient I f)) x₀ :=
      contMDiffAt_mgradient (I := I) (n := 1) hf_cont
    have hsq_sm : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ inner ℝ (mgradient I f y) (mgradient I f y)) x₀ :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hmgrad_sm hmgrad_sm
    have hpos : 0 < inner ℝ (mgradient I f x₀) (mgradient I f x₀) := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.2 hfg_ne)
    exact (hsq_sm.continuousAt.eventually (lt_mem_nhds hpos)).mono fun x hx h0 ↦ by
      rw [h0, inner_zero_left] at hx; exact lt_irrefl 0 hx
  refine ⟨X, hX_sm, hX_x₀, hne_ev.mono fun x hx ↦ ?_⟩
  have hunit : ‖nBar x‖ = 1 := NormedSpace.norm_normalize hx
  dsimp only [X]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hunit, one_pow, mul_one,
    sub_self]

omit [I.Boundaryless] [T2Space M] in
private lemma divergence_eq_tangentialDivergence_of_isometricImmersion
    {m : ℕ} (hm : m = Module.finrank ℝ E - 1)
    {L : Type uM} [TopologicalSpace L] [ChartedSpace (Fin m → ℝ) L]
    [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ L]
    [RiemannianBundle (fun p : L ↦ TangentSpace 𝓘(ℝ, Fin m → ℝ) p)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Fin m → ℝ) ∞ (Fin m → ℝ)
      (fun p : L ↦ TangentSpace 𝓘(ℝ, Fin m → ℝ) p)]
    {U : Set M} {f : M → ℝ} {nBar Y : Π x : M, TangentSpace I x}
    {ι : L → M} {YL : Π p : L, TangentSpace 𝓘(ℝ, Fin m → ℝ) p}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hreg : ∀ x ∈ U, mvfderiv I f x ≠ 0)
    (hnBar : ∀ x ∈ U, nBar x = NormedSpace.normalize (mgradient I f x))
    (hY : ContMDiffOn I I.tangent 1 (T% Y) U)
    (hι_sm : ContMDiff 𝓘(ℝ, Fin m → ℝ) I ∞ ι) (hι_mem : ∀ p : L, ι p ∈ U)
    (hι_inj : ∀ p : L, Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I ι p))
    (hι_leftInv : ∀ p : L, (mfderiv 𝓘(ℝ, Fin m → ℝ) I ι p).HasLeftInverse)
    (hι_inner : ∀ (p : L) (v w : TangentSpace 𝓘(ℝ, Fin m → ℝ) p),
      inner ℝ v w =
        inner ℝ (mfderiv 𝓘(ℝ, Fin m → ℝ) I ι p v) (mfderiv 𝓘(ℝ, Fin m → ℝ) I ι p w))
    (hι_range_iff : ∀ (p : L) (w : TangentSpace I (ι p)),
      w ∈ (mfderiv 𝓘(ℝ, Fin m → ℝ) I ι p).range ↔
        inner ℝ w (NormedSpace.normalize (mgradient I f (ι p))) = 0)
    (hYL_sm : ContMDiff 𝓘(ℝ, Fin m → ℝ) (𝓘(ℝ, Fin m → ℝ)).tangent 1 (T% YL))
    (hYL_rel : ∀ p : L, mfderiv 𝓘(ℝ, Fin m → ℝ) I ι p (YL p) = Y (ι p)) (p : L) :
    let J := 𝓘(ℝ, Fin m → ℝ)
    let _ : IsManifold J 2 L := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle J 1 (Fin m → ℝ) (fun q : L ↦ TangentSpace J q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    divergence J YL p = tangentialDivergence I nBar Y (ι p) := by
  intro J _ _ _ _
  let _ : IsManifold J 1 L := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let x := ι p; have hxU : x ∈ U := hι_mem p
  let nUnit : Π z : M, TangentSpace I z := fun z ↦ NormedSpace.normalize (mgradient I f z)
  have hnBar_unit : ‖nBar x‖ = 1 := by
    rw [hnBar x hxU]
    exact NormedSpace.norm_normalize ((mgradient_eq_zero_iff (I := I)).not.2 (hreg x hxU))
  have hfin_J : Fintype.card (Fin (Module.finrank ℝ (TangentSpace J p))) =
      Fintype.card (Fin m) := by
    rw [Fintype.card_fin, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := J),
      Module.finrank_fin_fun]
  let bL : OrthonormalBasis (Fin m) ℝ (TangentSpace J p) :=
    (stdOrthonormalBasis ℝ (TangentSpace J p)).reindex (Fintype.equivOfCardEq hfin_J)
  have hgauss (v : TangentSpace J p) :
      inner ℝ ((leviCivitaConnection J L YL p) v) v =
        inner ℝ ((leviCivitaConnection I M Y x) (mfderiv J I ι p v)) (mfderiv J I ι p v) := by
    have hv_orth : inner ℝ (mfderiv J I ι p v) (nUnit x) = 0 := (hι_range_iff p _).1 ⟨v, rfl⟩
    obtain ⟨X, hX_sm, hX_x, hX_orth⟩ := exists_local_tangent_extension hU hf hreg hxU hv_orth
    have hX_tan : ∀ᶠ q in 𝓝 p, X (ι q) ∈ (mfderiv J I ι q).range :=
      ((hι_sm p).continuousAt.eventually hX_orth).mono fun q hq ↦ (hι_range_iff q _).2 hq
    obtain ⟨XL, hXL_sm, hXL_rel⟩ := (hι_sm p).exists_vectorField_mfderiv_eventuallyEq (m := 1)
      (by simp) (hι_leftInv p) hX_sm hX_tan
    have hXL_p : XL p = v := hι_inj p ((hXL_rel.self_of_nhds).trans hX_x)
    have hXL_md : MDifferentiableAt J J.tangent (fun q : L ↦ (⟨q, XL q⟩ : TangentBundle J L)) p :=
      hXL_sm.mdifferentiableAt one_ne_zero
    have hYL_md : MDifferentiableAt J J.tangent (fun q : L ↦ (⟨q, YL q⟩ : TangentBundle J L)) p :=
      (hYL_sm p).mdifferentiableAt one_ne_zero
    have hX_md : MDiffAt (T% X) x := hX_sm.mdifferentiableAt one_ne_zero
    have hY_md : MDiffAt (T% Y) x :=
      (hY.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt one_ne_zero
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold J (minSmoothness ℝ 2) L := IsManifold.of_le (n := ∞) (by simp)
    have hK_L := two_inner_leviCivitaConnection_eq_koszul (I := J) (M := L) hXL_md hYL_md hXL_md
    have hK_M := two_inner_leviCivitaConnection_eq_koszul (I := I) (M := M) hX_md hY_md hX_md
    have hbr_XY := mfderiv_mlieBracket_of_eventually_related (hι_sm p) (by simp)
      hXL_md hYL_md hX_md hY_md hXL_rel (.of_forall hYL_rel)
    have hbr_YX := mfderiv_mlieBracket_of_eventually_related (hι_sm p) (by simp)
      hYL_md hXL_md hY_md hX_md (.of_forall hYL_rel) hXL_rel
    have hbr_XX := mfderiv_mlieBracket_of_eventually_related (hι_sm p) (by simp)
      hXL_md hXL_md hX_md hX_md hXL_rel hXL_rel
    have hYX_ev : (fun q ↦ inner ℝ (YL q) (XL q)) =ᶠ[𝓝 p] (fun z ↦ inner ℝ (Y z) (X z)) ∘ ι :=
      hXL_rel.mono fun q hq ↦ by dsimp only [Function.comp_apply]; rw [hι_inner q, hYL_rel q, hq]
    have hXY_ev : (fun q ↦ inner ℝ (XL q) (YL q)) =ᶠ[𝓝 p] (fun z ↦ inner ℝ (X z) (Y z)) ∘ ι :=
      hXL_rel.mono fun q hq ↦ by dsimp only [Function.comp_apply]; rw [hι_inner q, hYL_rel q, hq]
    have hXX_ev : (fun q ↦ inner ℝ (XL q) (XL q)) =ᶠ[𝓝 p] (fun z ↦ inner ℝ (X z) (X z)) ∘ ι :=
      hXL_rel.mono fun q hq ↦ by dsimp only [Function.comp_apply]; rw [hι_inner q, hq]
    have hι_md : MDifferentiableAt J I ι p := (hι_sm p).mdifferentiableAt (by simp)
    have hK_eq : koszul J XL YL XL p = koszul I X Y X x := by
      simp only [koszul_apply]
      rw [hYX_ev.mvfderiv_eq, hXY_ev.mvfderiv_eq, hXX_ev.mvfderiv_eq,
        mvfderiv_comp_apply p (mdifferentiableAt_inner hY_md hX_md) hι_md,
        mvfderiv_comp_apply p (mdifferentiableAt_inner hX_md hY_md) hι_md,
        mvfderiv_comp_apply p (mdifferentiableAt_inner hX_md hX_md) hι_md,
        hι_inner p (mlieBracket J XL YL p) (XL p),
        hι_inner p (mlieBracket J XL XL p) (YL p),
        hι_inner p (mlieBracket J YL XL p) (XL p),
        hbr_XY, hbr_YX, hbr_XX, hXL_rel.self_of_nhds, hYL_rel p]
    rw [hXL_p] at hK_L; rw [hX_x] at hK_M; linarith
  have hdim_pos : 1 ≤ Module.finrank ℝ E := by
    by_contra h0
    have hsub : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp
      (by rw [TauCeti.finrank_tangentSpace (I := I)]; omega)
    exact hreg x hxU (ContinuousLinearMap.ext fun v ↦ by
      rw [Subsingleton.elim v 0, map_zero, zero_apply])
  let e_vec : Option (Fin m) → TangentSpace I x := fun o ↦
    match o with | none => nBar x | some i => mfderiv J I ι p (bL i)
  have he_ortho : Orthonormal ℝ e_vec := by
    rw [orthonormal_iff_ite]; rintro (none | i) (none | j)
    · simp [e_vec, hnBar_unit]
    · simp only [e_vec, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm, hnBar x hxU]; exact (hι_range_iff p _).1 ⟨bL j, rfl⟩
    · simp only [e_vec, reduceCtorEq, ↓reduceIte]
      rw [hnBar x hxU]; exact (hι_range_iff p _).1 ⟨bL i, rfl⟩
    · simp only [e_vec, Option.some.injEq]
      rw [← hι_inner p]
      exact orthonormal_iff_ite.1 bL.orthonormal i j
  have hcard : Fintype.card (Option (Fin m)) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_option, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I)]; omega
  let bM : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mkOfOrthogonalEqBot he_ortho (by
      rw [Submodule.orthogonal_eq_bot_iff]
      exact he_ortho.linearIndependent.span_eq_top_of_card_eq_finrank hcard)
  rw [divergence_eq_sum_inner J YL p bL, tangentialDivergence_apply,
    divergence_eq_sum_inner I Y x bM, Fintype.sum_option]
  simp only [show ∀ o, bM o = e_vec o from fun o ↦ by simp [bM], e_vec]
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ ↦ hgauss (bL i)

omit [T2Space M] in
/-- **Intrinsic submanifold divergence equals ambient tangential divergence along any regular
level hypersurface**: for any `C^∞` function `f` regular on open `U ⊆ M`, any level `t : ℝ`, and
any `C¹` vector field `Y` on `U` tangent to the level sets of `f` (`⟪Y, nBar⟫ = 0` for
`nBar x = ‖grad f x‖⁻¹ • grad f x`), the regular level `{x ∈ U | f x = t}` carries a smooth
`(finrank ℝ E - 1)`-dimensional Riemannian manifold structure `(L, J)` with smooth isometric
topological embedding `ι : L → M` (`range ι = U ∩ f⁻¹(t)`) and a `C¹` lifted vector field `YL`
intertwined with `Y` (`mfderiv J I ι p (YL p) = Y (ι p)`) whose intrinsic divergence equals
`tangentialDivergence I nBar Y (ι p)` at every point `p : L`. -/
theorem exists_regularLevel_divergence_eq_tangentialDivergence
    {U : Set M} {f : M → ℝ} {nBar Y : Π x : M, TangentSpace I x} (t : ℝ)
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hreg : ∀ x ∈ U, mvfderiv I f x ≠ 0)
    (hnBar : ∀ x ∈ U, nBar x = NormedSpace.normalize (mgradient I f x))
    (hY : ContMDiffOn I I.tangent 1 (T% Y) U)
    (horth : ∀ x ∈ U, inner ℝ (Y x) (nBar x) = 0) :
    let m := Module.finrank ℝ E - 1
    let J := 𝓘(ℝ, Fin m → ℝ)
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∃ (L : Type uM) (_ : TopologicalSpace L) (_ : ChartedSpace (Fin m → ℝ) L)
      (_ : IsManifold J ∞ L) (_ : MeasurableSpace L) (_ : BorelSpace L)
      (_ : RiemannianBundle (fun p : L ↦ TangentSpace J p))
      (_ : IsContinuousRiemannianBundle (Fin m → ℝ) (fun p : L ↦ TangentSpace J p))
      (_ : IsContMDiffRiemannianBundle J ∞ (Fin m → ℝ) (fun p : L ↦ TangentSpace J p))
      (ι : L → M) (YL : Π p : L, TangentSpace J p),
      ContMDiff J I ∞ ι ∧ Topology.IsEmbedding ι ∧ Set.range ι = U ∩ f ⁻¹' {t} ∧
      (∀ (p : L) (v w : TangentSpace J p),
        inner ℝ v w = inner ℝ (mfderiv J I ι p v) (mfderiv J I ι p w)) ∧
      ContMDiff J J.tangent 1 (T% YL) ∧
      (∀ p : L, mfderiv J I ι p (YL p) = Y (ι p)) ∧
      (∀ p : L,
        let _ : IsManifold J 2 L := IsManifold.of_le (n := ∞) (by simp)
        let _ : IsContMDiffRiemannianBundle J 1 (Fin m → ℝ) (fun q : L ↦ TangentSpace J q) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        divergence J YL p = tangentialDivergence I nBar Y (ι p)) := by
  intro m J _ _
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let Uo : TopologicalSpace.Opens M := ⟨U, hU⟩
  let fU : Uo → ℝ := fun x ↦ f x.1
  let _ : IsManifold I 1 Uo := IsManifold.of_le (n := ∞) (by simp)
  have hfU_sm : ∀ x : Uo, fU x = t → ContMDiffAt I 𝓘(ℝ) ∞ fU x := fun x _ ↦
    (hf.contMDiffAt (hU.mem_nhds x.2)).comp x contMDiff_subtype_val.contMDiffAt
  have hfU_c1 : ∀ x : Uo, fU x = t → ContMDiffAt I 𝓘(ℝ) 1 fU x := fun x hx ↦
    (hfU_sm x hx).of_le (by simp)
  have hregU : IsRegularValue I 𝓘(ℝ) fU t := isRegularValue_iff.2 fun x _ ↦
    isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0 ↦ hreg x.1 x.2 <|
      ContinuousLinearMap.ext fun w ↦ by
      have hw := congrArg (fun K : TangentSpace I x →L[ℝ] ℝ ↦
        K ((tangentSpaceOpenEquiv (I := I) x).symm w)) h0
      change mfderiv I 𝓘(ℝ) (f ∘ (Subtype.val : Uo → M)) x _ = 0 at hw
      rwa [mfderiv_comp_apply x ((hf.contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero), mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hw
  have hm_eq : Module.finrank ℝ E - Module.finrank ℝ ℝ = m := by rw [Module.finrank_self]
  let L0 := {x : Uo // fU x = t}
  let _ : ChartedSpace (Fin m → ℝ) L0 := regularLevelChartedSpace hfU_c1 hregU hm_eq
  have : IsManifold J ∞ L0 := isManifold_regularLevel (by simp) hfU_sm hregU hm_eq
  have : IsManifold J 1 L0 := IsManifold.of_le (n := ∞) (by simp)
  have hsub_emb := isSmoothEmbedding_coe_regularLevel (m := ∞) (by simp) hfU_sm hregU hm_eq
  let ι0 : L0 → M := fun p ↦ p.1.1
  have hι0_sm : ContMDiff J I ∞ ι0 := contMDiff_subtype_val.comp hsub_emb.isImmersion.contMDiff
  have hι0_comp (p : L0) : mfderiv J I ι0 p =
      (mfderiv I I (Subtype.val : Uo → M) p.1).comp (mfderiv J I (Subtype.val : L0 → Uo) p) :=
    mfderiv_comp p ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hsub_emb.isImmersion.contMDiff.mdifferentiableAt (by simp))
  have hι0_inj : ∀ p : L0, Function.Injective (mfderiv J I ι0 p) := fun p ↦ by
    rw [hι0_comp p, ContinuousLinearMap.coe_comp, mfderiv_subtype_val]
    exact (tangentSpaceOpenEquiv (I := I) p.1).injective.comp
      ((hsub_emb.isImmersion.isDiffImmersionAt (by simp) p).mfderiv_injective)
  have hι0_range (p : L0) : (mfderiv J I ι0 p).range = (mfderiv I 𝓘(ℝ) f (ι0 p)).ker := by
    have hrange0 := range_mfderiv_coe_regularLevel hfU_c1 hregU hm_eq p
    have hfU_d : mfderiv I 𝓘(ℝ) fU p.1 =
        (mfderiv I 𝓘(ℝ) f p.1.1).comp (mfderiv I I (Subtype.val : Uo → M) p.1) :=
      mfderiv_comp p.1 ((hf.contMDiffAt (hU.mem_nhds p.1.2)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ext w
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hι0_comp p,
      ContinuousLinearMap.comp_apply, LinearMap.mem_ker]
    refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have hv_mem : mfderiv J I (Subtype.val : L0 → Uo) p v ∈ (mfderiv I 𝓘(ℝ) fU p.1).ker :=
        hrange0 ▸ ⟨v, rfl⟩
      rw [← hv]; simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hfU_d,
        ContinuousLinearMap.comp_apply] using hv_mem
    · let u0 : TangentSpace I p.1 := (tangentSpaceOpenEquiv (I := I) p.1).symm w
      have hu0_map : mfderiv I I (Subtype.val : Uo → M) p.1 u0 = w := by
        rw [mfderiv_subtype_val]; exact (tangentSpaceOpenEquiv (I := I) p.1).apply_symm_apply w
      have hu0_ker : u0 ∈ (mfderiv J I (Subtype.val : L0 → Uo) p).range := by
        rw [hrange0, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hfU_d,
          ContinuousLinearMap.comp_apply, hu0_map]; exact hw
      obtain ⟨v, hv⟩ := hu0_ker
      exact ⟨v, (congrArg (mfderiv I I (Subtype.val : Uo → M) p.1) hv).trans hu0_map⟩
  let gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  let gL : ContMDiffRiemannianMetric J ∞ (Fin m → ℝ) (fun p : L0 ↦ TangentSpace J p) :=
    gM.pullback ι0 (by simpa using hι0_sm) hι0_inj
  let L := WithMetric gL
  let ι : L → M := ι0 ∘ WithMetric.ofWithMetric
  have hι_sm : ContMDiff J I ∞ ι := hι0_sm.comp WithMetric.contMDiff_ofWithMetric
  have hι_mem (p : L) : ι p ∈ U := p.ofWithMetric.1.2
  have hι_mfderiv (p : L) : mfderiv J I ι p =
      (mfderiv J I ι0 p.ofWithMetric).comp (mfderiv J J WithMetric.ofWithMetric p) :=
    WithMetric.mfderiv_comp_ofWithMetric ι0 p
  have hι_inner (p : L) (v w : TangentSpace J p) :
      inner ℝ v w = inner ℝ (mfderiv J I ι p v) (mfderiv J I ι p w) := by
    rw [WithMetric.inner_def, ContMDiffRiemannianMetric.pullback_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner, hι_mfderiv]; rfl
  have hι_inj (p : L) : Function.Injective (mfderiv J I ι p) := by
    rw [hι_mfderiv, ContinuousLinearMap.coe_comp, WithMetric.mfderiv_ofWithMetric]
    exact (hι0_inj p.ofWithMetric).comp Function.injective_id
  have hι_leftInv (p : L) : (mfderiv J I ι p).HasLeftInverse := by
    obtain ⟨L_inv, hL_inv⟩ := LinearMap.exists_leftInverse_of_injective _
      (LinearMap.ker_eq_bot.2 (hι_inj p))
    exact ⟨L_inv.toContinuousLinearMap, fun v ↦ LinearMap.congr_fun hL_inv v⟩
  have hι_range_iff (p : L) (w : TangentSpace I (ι p)) :
      w ∈ (mfderiv J I ι p).range ↔
        inner ℝ w (NormedSpace.normalize (mgradient I f (ι p))) = 0 := by
    have hcomp_eq : (mfderiv J I ι p).range = (mfderiv J I ι0 p.ofWithMetric).range := by
      ext u; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hι_mfderiv,
        ContinuousLinearMap.comp_apply]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨mfderiv J J WithMetric.ofWithMetric p v, hv⟩,
        fun ⟨v, hv⟩ ↦ ⟨mfderiv J J (WithMetric.toWithMetric gL) p.ofWithMetric v, by
          rwa [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]⟩⟩
    rw [hcomp_eq, hι0_range p.ofWithMetric, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      NormedSpace.normalize, real_inner_smul_right, inner_mgradient_right, mul_eq_zero,
      or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 ((mgradient_eq_zero_iff (I := I)).not.2
        (hreg (ι p) (hι_mem p)))))]
    rfl
  have hι_emb : Topology.IsEmbedding ι :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).comp
      (WithMetric.coe_homeomorph gL ▸ (WithMetric.homeomorph gL).isEmbedding)
  have hι_range_set : Set.range ι = U ∩ f ⁻¹' {t} := Set.ext fun x ↦
    ⟨fun ⟨p, hp⟩ ↦ hp ▸ ⟨hι_mem p, p.ofWithMetric.2⟩,
      fun ⟨hxU, hfx⟩ ↦ ⟨WithMetric.toWithMetric gL ⟨⟨x, hxU⟩, hfx⟩, rfl⟩⟩
  choose Z_loc hZ_sm hZ_eq using fun p : L ↦
    (hι_sm p).exists_vectorField_mfderiv_eventuallyEq (m := 1) (by simp) (hι_leftInv p)
      (hY.contMDiffAt (hU.mem_nhds (hι_mem p)))
      (.of_forall fun q ↦ (hι_range_iff q (Y (ι q))).2
        (hnBar (ι q) (hι_mem q) ▸ horth (ι q) (hι_mem q)))
  let YL : Π p : L, TangentSpace J p := fun p ↦ Z_loc p p
  have hYL_rel (p : L) : mfderiv J I ι p (YL p) = Y (ι p) := (hZ_eq p).self_of_nhds
  have hYL_sm : ContMDiff J J.tangent 1 (T% YL) := fun p ↦
    (hZ_sm p).congr_of_eventuallyEq <| (hZ_eq p).mono fun q hq ↦
      congrArg (fun v : TangentSpace J q ↦ (⟨q, v⟩ : TangentBundle J L))
        (hι_inj q ((hYL_rel q).trans hq.symm))
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ι, YL, hι_sm, hι_emb, hι_range_set, hι_inner,
    hYL_sm, hYL_rel, fun p ↦ divergence_eq_tangentialDivergence_of_isometricImmersion rfl hU hf hreg
      hnBar hY hι_sm hι_mem hι_inj hι_leftInv hι_inner hι_range_iff hYL_sm hYL_rel p⟩

/-- **Leafwise constant ambient tangential divergence vanishes on any compact nonempty regular
level set**: if `f` is `C^∞` and regular on open `U ⊆ M`, `Y` is a `C¹` vector field on `U`
tangent to the level sets of `f` (`⟪Y, nBar⟫ = 0`), the level `U ∩ f⁻¹(t)` is compact and
nonempty, and `tangentialDivergence I nBar Y` takes the constant value `c` on `U ∩ f⁻¹(t)` for
`nBar x = ‖grad f x‖⁻¹ • grad f x`, then `c = 0`. -/
theorem const_tangentialDivergence_eq_zero_of_compact_regularLevel
    {U : Set M} {f : M → ℝ} {nBar Y : Π x : M, TangentSpace I x} {t c : ℝ}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hreg : ∀ x ∈ U, mvfderiv I f x ≠ 0)
    (hnBar : ∀ x ∈ U, nBar x = NormedSpace.normalize (mgradient I f x))
    (hY : ContMDiffOn I I.tangent 1 (T% Y) U)
    (horth : ∀ x ∈ U, inner ℝ (Y x) (nBar x) = 0)
    (hcomp : IsCompact (U ∩ f ⁻¹' {t})) (hne : (U ∩ f ⁻¹' {t}).Nonempty)
    (hconst : ∀ x ∈ U, f x = t →
      tangentialDivergence I nBar Y x = c) : c = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨L, _, _, _, _, _, _, _, _, ι, YL, _, hι_emb, hι_range, _, hYL_sm, _, hdiv_eq⟩ :=
    exists_regularLevel_divergence_eq_tangentialDivergence t hU hf hreg hnBar hY horth
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E - 1) → ℝ)
  let _ : IsManifold J 1 L := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 (Fin (Module.finrank ℝ E - 1) → ℝ)
      (fun q : L ↦ TangentSpace J q) := IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : T2Space L := hι_emb.t2Space
  have : CompactSpace L :=
    isCompact_univ_iff.mp (by rwa [hι_emb.isCompact_iff, Set.image_univ, hι_range])
  have : Nonempty L := by
    obtain ⟨x, hx⟩ := hne; rw [← hι_range] at hx; obtain ⟨p, _⟩ := hx; exact ⟨p⟩
  have hconst_L : ∀ p : L, divergence J YL p = c := fun p ↦ by
    have hmem : ι p ∈ U ∩ f ⁻¹' {t} := hι_range ▸ Set.mem_range_self p
    exact (hdiv_eq p).trans (hconst (ι p) hmem.1 hmem.2)
  have hvol := ENNReal.toReal_pos
    (isOpen_univ.measure_pos (riemannianVolume J L) Set.univ_nonempty).ne'
    (measure_ne_top (riemannianVolume J L) Set.univ)
  have hmul : (riemannianVolume J L).real Set.univ * c = 0 := by
    rw [← smul_eq_mul, ← integral_const (μ := riemannianVolume J L) c]
    have hzero := integral_divergence_eq_zero (I := J) hYL_sm (HasCompactSupport.of_compactSpace YL)
    simpa only [hconst_L] using hzero
  exact (mul_eq_zero.1 hmul).resolve_left hvol.ne'

end RegularLevelDivergence

/-! ### 2. Finsler Eikonal Uniqueness via Hamiltonian Characteristics -/

section EikonalUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Coordinate Hamilton--Jacobi characteristic lemma on `E`**: let `H : E × (E →L[ℝ] ℝ) → ℝ`
be a `C²` Hamiltonian near `(z₀, ξ₀)` and let `u : E → ℝ` be `C²` on an open set `W ⊆ E` with
`H(z, Du_z) = 1 / 2` on `W`. If `γ : ℝ → E` stays in `W` on `(a, b)` and solves the primal
characteristic ODE `γ'(t) = V(γ(t), Du_{γ(t)})` where `⟨η, V(z, ξ)⟩ = D_ξ H(z, ξ)(η)` for all
covectors `η : E →L[ℝ] ℝ`, then `t ↦ (γ(t), Du_{γ(t)})` solves Hamilton's canonical ODE system
`γ'(t) = V(γ(t), ξ(t))` and `ξ'(t) = -D_z H(γ(t), ξ(t))` on `(a, b)`. -/
private lemma hasDerivAt_eikonal_characteristic
    {H : E × (E →L[ℝ] ℝ) → ℝ} {V : E × (E →L[ℝ] ℝ) → E} {W : Set E} {u : E → ℝ} {γ : ℝ → E}
    {t : ℝ} (hW : IsOpen W) (hγt : γ t ∈ W) (hu : ContDiffOn ℝ 2 u W)
    (hH_diff : DifferentiableAt ℝ H (γ t, fderiv ℝ u (γ t)))
    (hHeik : ∀ z ∈ W, H (z, fderiv ℝ u z) = 1 / 2)
    (hV : ∀ η : E →L[ℝ] ℝ,
      fderiv ℝ H (γ t, fderiv ℝ u (γ t)) (0, η) = η (V (γ t, fderiv ℝ u (γ t))))
    (hγ : HasDerivAt γ (V (γ t, fderiv ℝ u (γ t))) t) :
    HasDerivAt (fun s ↦ (γ s, fderiv ℝ u (γ s)))
      (V (γ t, fderiv ℝ u (γ t)),
        -(fderiv ℝ H (γ t, fderiv ℝ u (γ t))).comp
          (ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ))) t := by
  let z := γ t
  let ξ := fderiv ℝ u z
  have hu_at : ContDiffAt ℝ 2 u z := hu.contDiffAt (hW.mem_nhds hγt)
  have hdu_diff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : ∀ v w : E, fderiv ℝ (fderiv ℝ u) z v w = fderiv ℝ (fderiv ℝ u) z w v :=
    fun v w ↦ hu_at.isSymmSndFDerivAt (by simp) v w
  have hconst_fderiv : fderiv ℝ (fun y ↦ H (y, fderiv ℝ u y)) z = 0 := by
    have hev : (fun y ↦ H (y, fderiv ℝ u y)) =ᶠ[𝓝 z] fun _ ↦ (1 / 2 : ℝ) :=
      Filter.eventually_of_mem (hW.mem_nhds hγt) hHeik
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hchain : HasFDerivAt (fun y ↦ H (y, fderiv ℝ u y))
      ((fderiv ℝ H (z, ξ)).comp
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (fderiv ℝ u) z))) z :=
    hH_diff.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hdu_diff.hasFDerivAt)
  have hzero : (fderiv ℝ H (z, ξ)).comp
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (fderiv ℝ u) z)) = 0 :=
    hchain.fderiv.symm.trans hconst_fderiv
  have hξ_eq : fderiv ℝ (fderiv ℝ u) z (V (z, ξ)) =
      -(fderiv ℝ H (z, ξ)).comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ)) := by
    ext w
    have hw0 := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hzero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hw0
    have hsplit : (w, fderiv ℝ (fderiv ℝ u) z w) =
        (w, (0 : E →L[ℝ] ℝ)) + ((0 : E), fderiv ℝ (fderiv ℝ u) z w) := by ext <;> simp
    rw [hsplit, map_add, hV (fderiv ℝ (fderiv ℝ u) z w), hsymm w (V (z, ξ))] at hw0
    simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    linarith
  have hdu_γ : HasDerivAt (fun s ↦ fderiv ℝ u (γ s)) (fderiv ℝ (fderiv ℝ u) z (V (z, ξ))) t :=
    hdu_diff.hasFDerivAt.comp_hasDerivAt t hγ
  rw [hξ_eq] at hdu_γ
  exact hγ.prodMk hdu_γ

omit [FiniteDimensional ℝ E] in
private lemma eq_of_lipschitz_ode_ball {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {XH : P → P} {sH : Set P} {K : NNReal} {Φ₁ Φ₂ : ℝ → P} {δ t : ℝ}
    (hXH_lip : LipschitzOnWith K XH sH) (ht_lt : |t| < δ)
    (hΦ₁_ode : ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt Φ₁ (XH (Φ₁ s)) s)
    (hΦ₂_ode : ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt Φ₂ (XH (Φ₂ s)) s)
    (hΦ₁_mem : ∀ s ∈ Metric.ball (0 : ℝ) δ, Φ₁ s ∈ sH)
    (hΦ₂_mem : ∀ s ∈ Metric.ball (0 : ℝ) δ, Φ₂ s ∈ sH)
    (hΦ_zero : Φ₁ 0 = Φ₂ 0) : Φ₁ t = Φ₂ t := by
  rcases le_or_gt 0 t with ht_nn | ht_neg
  · have hsub_Icc : Set.Icc (0 : ℝ) t ⊆ Metric.ball (0 : ℝ) δ := fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (by rwa [abs_of_nonneg ht_nn] at ht_lt)
    have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ XH) (s := fun _ ↦ sH) (K := K)
      (a := 0) (b := t) (δ := 0) (fun _ _ ↦ hXH_lip)
      (fun s hs ↦ (hΦ₁_ode s (hsub_Icc hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΦ₁_ode s (hsub_Icc (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (fun s hs ↦ hΦ₁_mem s (hsub_Icc (Set.Ico_subset_Icc_self hs)))
      (fun s hs ↦ (hΦ₂_ode s (hsub_Icc hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΦ₂_ode s (hsub_Icc (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (fun s hs ↦ hΦ₂_mem s (hsub_Icc (Set.Ico_subset_Icc_self hs)))
      (by rw [hΦ_zero, dist_self]) t ⟨ht_nn, le_rfl⟩
    rw [zero_mul] at hdist; exact dist_le_zero.mp hdist
  · have hneg_pos : 0 ≤ -t := neg_nonneg.mpr ht_neg.le
    have hsub_Icc : Set.Icc (0 : ℝ) (-t) ⊆ Metric.ball (0 : ℝ) δ := fun u hu ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact hu.2.trans_lt (by rwa [abs_of_neg ht_neg] at ht_lt)
    have hneg_mem : ∀ u ∈ Set.Icc (0 : ℝ) (-t), -u ∈ Metric.ball (0 : ℝ) δ := fun u hu ↦ by
      have := hsub_Icc hu
      rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, ← Real.norm_eq_abs,
        ← dist_zero_right, ← Metric.mem_ball]
    have hlip_neg : LipschitzOnWith K (fun p ↦ -XH p) sH := fun p hp q hq ↦ by
      simpa only [edist_neg_neg] using hXH_lip hp hq
    have hrev₁ (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (-t)) :
        HasDerivAt (fun v ↦ Φ₁ (-v)) (-XH (Φ₁ (-u))) u :=
      ((hΦ₁_ode (-u) (hneg_mem u hu)).scomp u (hasDerivAt_neg u)).congr_deriv (neg_one_smul ℝ _)
    have hrev₂ (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (-t)) :
        HasDerivAt (fun v ↦ Φ₂ (-v)) (-XH (Φ₂ (-u))) u :=
      ((hΦ₂_ode (-u) (hneg_mem u hu)).scomp u (hasDerivAt_neg u)).congr_deriv (neg_one_smul ℝ _)
    have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ p ↦ -XH p) (s := fun _ ↦ sH)
      (K := K) (a := 0) (b := -t) (δ := 0) (fun _ _ ↦ hlip_neg)
      (fun u hu ↦ (hrev₁ u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hrev₁ u (Set.Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu ↦ hΦ₁_mem (-u) (hneg_mem u (Set.Ico_subset_Icc_self hu)))
      (fun u hu ↦ (hrev₂ u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hrev₂ u (Set.Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu ↦ hΦ₂_mem (-u) (hneg_mem u (Set.Ico_subset_Icc_self hu)))
      (by simp [hΦ_zero]) (-t) ⟨hneg_pos, le_rfl⟩
    rw [zero_mul, neg_neg] at hdist; exact dist_le_zero.mp hdist

private lemma contMDiff_and_affine_eikonal_flow
    {V : E × (E →L[ℝ] ℝ) → E} {u : E → ℝ} {z₀ : E} {r : ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball z₀ r))
    (hV_cd : ∀ z ∈ Metric.ball z₀ r, ContDiffAt ℝ 1 V (z, fderiv ℝ u z))
    (heuler : ∀ z ∈ Metric.ball z₀ r, fderiv ℝ u z (V (z, fderiv ℝ u z)) = 1) :
    let Bo : TopologicalSpace.Opens E := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
    let X : Π x : Bo, TangentSpace 𝓘(ℝ, E) x := fun x ↦ V (x.1, fderiv ℝ u x.1)
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X) ∧
      (∀ (x : Bo) {t : ℝ}, (t, x) ∈ flowDomain X →
        HasDerivAt (fun s ↦ (flowOf X s x).1)
          (V ((flowOf X t x).1, fderiv ℝ u (flowOf X t x).1)) t) ∧
      (∀ (y : Bo) {δ : ℝ}, 0 < δ → (∀ s ∈ Metric.ball (0 : ℝ) δ, (s, y) ∈ flowDomain X) →
        ∀ s ∈ Metric.ball (0 : ℝ) δ, u (flowOf X s y).1 = u y.1 + s) := by
  intro Bo X
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hX_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X) := fun x ↦ by
    have hleft_sub : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Bo → E) x).HasLeftInverse :=
      ⟨(tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).symm.toContinuousLinearMap, fun v ↦ by
        rw [mfderiv_subtype_val]; exact (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).symm_apply_apply v⟩
    have hVu : ContDiffAt ℝ 1 (fun z ↦ V (z, fderiv ℝ u z)) x.1 :=
      (hV_cd x.1 x.2).comp x.1 (contDiffAt_id.prodMk
        ((hu_cd.contDiffAt (Metric.isOpen_ball.mem_nhds x.2)).fderiv_right (m := 1) le_rfl))
    refine (contMDiff_subtype_val (n := ∞) x).vectorField_of_mfderiv (m := 1) (by simp) hleft_sub ?_
    have hpush : (fun y : Bo ↦
        (⟨y.1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Bo → E) y (X y)⟩ : TangentBundle 𝓘(ℝ, E) E)) =
        (fun z : E ↦ (⟨z, V (z, fderiv ℝ u z)⟩ : TangentBundle 𝓘(ℝ, E) E)) ∘ Subtype.val := by
      funext y
      simp only [Function.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        tangentSpaceOpenEquiv_apply]; rfl
    rw [hpush]
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.2 hVu).comp x (contMDiff_subtype_val (n := 1) x)
  have hflow_deriv (x : Bo) {t : ℝ} (ht : (t, x) ∈ flowDomain X) :
      HasDerivAt (fun s ↦ (flowOf X s x).1)
        (V ((flowOf X t x).1, fderiv ℝ u (flowOf X t x).1)) t := by
    refine (hasDerivAt_comp_flowOf hX_cd ht
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).congr_deriv ?_
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : Bo → E) (flowOf X t x) (X (flowOf X t x)) = _
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply]
  refine ⟨hX_cd, hflow_deriv, fun y {δ} hδ_pos hdom s hs ↦ ?_⟩
  have hsub_deriv (v : ℝ) (hv : v ∈ Metric.ball (0 : ℝ) δ) :
      HasDerivAt (fun w ↦ u (flowOf X w y).1 - w) 0 v := by
    have hd := (hu_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (flowOf X v y).2)).differentiableAt
      two_ne_zero |>.hasFDerivAt.comp_hasDerivAt v (hflow_deriv y (hdom v hv))
    exact ((hd.congr_deriv (heuler _ (flowOf X v y).2)).sub (hasDerivAt_id v)).congr_deriv
      (sub_self 1)
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℝ) δ).isPreconnected
    (fun v hv ↦ (hsub_deriv v hv).differentiableAt.differentiableWithinAt)
    (fun v hv ↦ (hsub_deriv v hv).deriv) hs (Metric.mem_ball_self hδ_pos)
  simp only [flowOf_zero, sub_zero] at hconst; linarith

/-- **Coordinate local eikonal uniqueness**: if `H : E × (E →L[ℝ] ℝ) → ℝ` is `C²` on a neighborhood
of `(z₀, ξ₀)` with fiber derivative `V` (`C¹` near `(z₀, ξ₀)`), and `d₁, d₂ : E → ℝ` are `C²` on
a neighborhood of `z₀` with `H(z, D d_i(z)) = 1/2`, `d₁(z₀) = 0 = d₂(z₀)`,
`D d₁(z₀) = ξ₀ = D d₂(z₀)`, `d₁(z) = 0 → d₂(z) = 0 ∧ D d₂(z) = D d₁(z)`, and
`D d_i(z) (V(z, D d_i(z))) = 1` near `z₀`, then `d₁ =ᶠ[𝓝 z₀] d₂`. -/
private lemma eventuallyEq_of_coordinate_eikonal
    {H : E × (E →L[ℝ] ℝ) → ℝ} {V : E × (E →L[ℝ] ℝ) → E} {z₀ : E} {ξ₀ : E →L[ℝ] ℝ}
    {d₁ d₂ : E → ℝ}
    (hH_cd : ContDiffAt ℝ 2 H (z₀, ξ₀))
    (hV_cd : ContDiffAt ℝ 1 V (z₀, ξ₀))
    (hV_eq : ∀ᶠ p in 𝓝 (z₀, ξ₀), ∀ η : E →L[ℝ] ℝ, fderiv ℝ H p (0, η) = η (V p))
    (hd₁ : ContDiffAt ℝ 2 d₁ z₀) (hd₂ : ContDiffAt ℝ 2 d₂ z₀)
    (hd₁0 : d₁ z₀ = 0)
    (hξ₁ : fderiv ℝ d₁ z₀ = ξ₀) (hξ₂ : fderiv ℝ d₂ z₀ = ξ₀)
    (heik₁ : ∀ᶠ z in 𝓝 z₀, H (z, fderiv ℝ d₁ z) = 1 / 2)
    (heik₂ : ∀ᶠ z in 𝓝 z₀, H (z, fderiv ℝ d₂ z) = 1 / 2)
    (hsurf : ∀ᶠ z in 𝓝 z₀, d₁ z = 0 → d₂ z = 0 ∧ fderiv ℝ d₂ z = fderiv ℝ d₁ z)
    (heuler₁ : ∀ᶠ z in 𝓝 z₀, fderiv ℝ d₁ z (V (z, fderiv ℝ d₁ z)) = 1)
    (heuler₂ : ∀ᶠ z in 𝓝 z₀, fderiv ℝ d₂ z (V (z, fderiv ℝ d₂ z)) = 1) :
    d₁ =ᶠ[𝓝 z₀] d₂ := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace (E →L[ℝ] ℝ) := FiniteDimensional.completeSpace ℝ (E →L[ℝ] ℝ)
  let XH : E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ) := fun p ↦
    (V p, -(fderiv ℝ H p).comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ)))
  have hXH_cd : ContDiffAt ℝ 1 XH (z₀, ξ₀) := by
    let compInl : (E × (E →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E (E × (E →L[ℝ] ℝ)) ℝ).flip
        (ContinuousLinearMap.inl ℝ E (E →L[ℝ] ℝ))
    exact hV_cd.prodMk (compInl.contDiff.contDiffAt.comp (z₀, ξ₀)
      (hH_cd.fderiv_right (m := 1) le_rfl)).neg
  obtain ⟨K, sH, hsH_nhds, hXH_lip⟩ := hXH_cd.exists_lipschitzOnWith
  obtain ⟨W₁, hW₁_nhds, hW₁_cd⟩ := hd₁.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨W₂, hW₂_nhds, hW₂_cd⟩ := hd₂.contDiffOn (m := 2) le_rfl (by simp)
  have hdu₁_cont : ContinuousAt (fun z ↦ (z, fderiv ℝ d₁ z)) z₀ :=
    continuousAt_id.prodMk ((hd₁.fderiv_right (m := 1) le_rfl).continuousAt)
  have hdu₂_cont : ContinuousAt (fun z ↦ (z, fderiv ℝ d₂ z)) z₀ :=
    continuousAt_id.prodMk ((hd₂.fderiv_right (m := 1) le_rfl).continuousAt)
  have hH_diff_ev : ∀ᶠ p in 𝓝 (z₀, ξ₀), DifferentiableAt ℝ H p := by
    obtain ⟨U_H, hU_H_nhds, hU_H_cd⟩ := hH_cd.contDiffOn (m := 2) le_rfl (by simp)
    exact (hU_H_cd.differentiableOn two_ne_zero).eventually_differentiableAt hU_H_nhds
  obtain ⟨U_V, hU_V_nhds, hU_V_cd⟩ := hV_cd.contDiffOn (m := 1) le_rfl (by simp)
  have hU_V_int : ∀ᶠ p in 𝓝 (z₀, ξ₀), ContDiffAt ℝ 1 V p := by
    obtain ⟨O_V, hO_sub, hO_open, hO_mem⟩ := mem_nhds_iff.mp hU_V_nhds
    exact Filter.eventually_of_mem (hO_open.mem_nhds hO_mem) fun p hp ↦
      (hU_V_cd.mono hO_sub).contDiffAt (hO_open.mem_nhds hp)
  have hmem_all : ∀ᶠ z in 𝓝 z₀,
      z ∈ W₁ ∧ z ∈ W₂ ∧ H (z, fderiv ℝ d₁ z) = 1 / 2 ∧ H (z, fderiv ℝ d₂ z) = 1 / 2 ∧
      (d₁ z = 0 → d₂ z = 0 ∧ fderiv ℝ d₂ z = fderiv ℝ d₁ z) ∧
      fderiv ℝ d₁ z (V (z, fderiv ℝ d₁ z)) = 1 ∧ fderiv ℝ d₂ z (V (z, fderiv ℝ d₂ z)) = 1 ∧
      (z, fderiv ℝ d₁ z) ∈ sH ∧ (z, fderiv ℝ d₂ z) ∈ sH ∧
      DifferentiableAt ℝ H (z, fderiv ℝ d₁ z) ∧ DifferentiableAt ℝ H (z, fderiv ℝ d₂ z) ∧
      (∀ η : E →L[ℝ] ℝ, fderiv ℝ H (z, fderiv ℝ d₁ z) (0, η) = η (V (z, fderiv ℝ d₁ z))) ∧
      (∀ η : E →L[ℝ] ℝ, fderiv ℝ H (z, fderiv ℝ d₂ z) (0, η) = η (V (z, fderiv ℝ d₂ z))) ∧
      ContDiffAt ℝ 1 V (z, fderiv ℝ d₁ z) ∧ ContDiffAt ℝ 1 V (z, fderiv ℝ d₂ z) := by
    filter_upwards [hW₁_nhds, hW₂_nhds, heik₁, heik₂, hsurf, heuler₁, heuler₂,
      hdu₁_cont.eventually (hξ₁ ▸ hsH_nhds), hdu₂_cont.eventually (hξ₂ ▸ hsH_nhds),
      hdu₁_cont.eventually (hξ₁ ▸ hH_diff_ev), hdu₂_cont.eventually (hξ₂ ▸ hH_diff_ev),
      hdu₁_cont.eventually (hξ₁ ▸ hV_eq), hdu₂_cont.eventually (hξ₂ ▸ hV_eq),
      hdu₁_cont.eventually (hξ₁ ▸ hU_V_int), hdu₂_cont.eventually (hξ₂ ▸ hU_V_int)] with
      z hw1 hw2 he1 he2 hs heu1 heu2 hm1 hm2 hd1 hd2 hv1 hv2 hvc1 hvc2
    exact ⟨hw1, hw2, he1, he2, hs, heu1, heu2, hm1, hm2, hd1, hd2, hv1, hv2, hvc1, hvc2⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem_all
  have hW₁_cdB : ContDiffOn ℝ 2 d₁ (Metric.ball z₀ r) := hW₁_cd.mono fun z hz ↦ (hball hz).1
  have hW₂_cdB : ContDiffOn ℝ 2 d₂ (Metric.ball z₀ r) := hW₂_cd.mono fun z hz ↦ (hball hz).2.1
  let Bo : TopologicalSpace.Opens E := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
  let X₁ : Π x : Bo, TangentSpace 𝓘(ℝ, E) x := fun x ↦ V (x.1, fderiv ℝ d₁ x.1)
  let X₂ : Π x : Bo, TangentSpace 𝓘(ℝ, E) x := fun x ↦ V (x.1, fderiv ℝ d₂ x.1)
  obtain ⟨hX₁_cd, hflow_deriv₁, hflow_aff₁⟩ := contMDiff_and_affine_eikonal_flow hW₁_cdB
    (fun z hz ↦ (hball hz).2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun z hz ↦ (hball hz).2.2.2.2.2.1)
  obtain ⟨hX₂_cd, hflow_deriv₂, hflow_aff₂⟩ := contMDiff_and_affine_eikonal_flow hW₂_cdB
    (fun z hz ↦ (hball hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2) (fun z hz ↦ (hball hz).2.2.2.2.2.2.1)
  let x₀ : Bo := ⟨z₀, Metric.mem_ball_self hr_pos⟩
  obtain ⟨δ, hδ_pos, hδ_sub₁, hδ_sub₂⟩ :
      ∃ δ > 0, Metric.ball (0 : ℝ) δ ×ˢ Metric.ball x₀ δ ⊆ flowDomain X₁ ∧
        Metric.ball (0 : ℝ) δ ×ˢ Metric.ball x₀ δ ⊆ flowDomain X₂ := by
    obtain ⟨U_t, U_x, hUt_o, hUx_o, h0_Ut, hx₀_Ux, hprod⟩ :=
      isOpen_prod_iff.mp ((isOpen_flowDomain hX₁_cd).inter (isOpen_flowDomain hX₂_cd)) 0 x₀
        ⟨mem_flowDomain_zero hX₁_cd x₀, mem_flowDomain_zero hX₂_cd x₀⟩
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hUt_o 0 h0_Ut
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.isOpen_iff.mp hUx_o x₀ hx₀_Ux
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
      fun p hp ↦ (hprod ⟨hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hp.1),
        hsub₂ (Metric.ball_subset_ball (min_le_right _ _) hp.2)⟩).1,
      fun p hp ↦ (hprod ⟨hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hp.1),
        hsub₂ (Metric.ball_subset_ball (min_le_right _ _) hp.2)⟩).2⟩
  have hflow_cont₁ : ContinuousAt (fun z : Bo ↦ flowOf X₁ (-d₁ z.1) z) x₀ :=
    ((contMDiffOn_flowOf le_rfl hX₁_cd).continuousOn.continuousAt
      ((isOpen_flowDomain hX₁_cd).mem_nhds
        (by simpa [x₀, hd₁0] using mem_flowDomain_zero hX₁_cd x₀))).comp
      (((hd₁.continuousAt.comp continuous_subtype_val.continuousAt).neg).prodMk continuousAt_id)
  have hnear_Bo : ∀ᶠ z : Bo in 𝓝 x₀,
      |d₁ z.1| < δ ∧ z ∈ Metric.ball x₀ δ ∧ flowOf X₁ (-d₁ z.1) z ∈ Metric.ball x₀ δ := by
    have hself : flowOf X₁ (-d₁ x₀.1) x₀ = x₀ := by simp [x₀, hd₁0]
    have hball_mem : Metric.ball (flowOf X₁ (-d₁ x₀.1) x₀) δ ∈ 𝓝 (flowOf X₁ (-d₁ x₀.1) x₀) :=
      Metric.ball_mem_nhds _ hδ_pos
    filter_upwards [((hd₁.continuousAt.comp continuous_subtype_val.continuousAt).abs).eventually
        (gt_mem_nhds (by simpa [x₀, hd₁0] using hδ_pos)),
      Metric.ball_mem_nhds x₀ hδ_pos,
      hflow_cont₁.eventually hball_mem] with z h1 h2 h3
    rw [hself] at h3
    exact ⟨h1, h2, h3⟩
  rw [nhds_subtype_eq_comap] at hnear_Bo
  obtain ⟨S, hS_nhds, hS_sub⟩ := Filter.mem_comap.mp hnear_Bo
  filter_upwards [hS_nhds, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with z hzS hzB
  obtain ⟨ht_lt, hz_ball, hy_ball⟩ := hS_sub (a := ⟨z, hzB⟩) hzS
  let t : ℝ := d₁ z; let y : Bo := flowOf X₁ (-t) ⟨z, hzB⟩
  have hdom_y₁ : ∀ s ∈ Metric.ball (0 : ℝ) δ, (s, y) ∈ flowDomain X₁ := fun s hs ↦
    hδ_sub₁ ⟨hs, hy_ball⟩
  have hdom_y₂ : ∀ s ∈ Metric.ball (0 : ℝ) δ, (s, y) ∈ flowDomain X₂ := fun s hs ↦
    hδ_sub₂ ⟨hs, hy_ball⟩
  have ht_mem_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  have hflow_back : flowOf X₁ t y = ⟨z, hzB⟩ := by
    have hdom_neg_t : (-t, (⟨z, hzB⟩ : Bo)) ∈ flowDomain X₁ := hδ_sub₁
      ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg]; exact ht_lt, hz_ball⟩
    have hadd : flowOf X₁ t y = flowOf X₁ 0 ⟨z, hzB⟩ := by
      simpa only [y, neg_add_cancel] using
        (flowOf_add hX₁_cd hdom_neg_t (hdom_y₁ t ht_mem_ball)).2
    exact hadd.trans (flowOf_zero X₁ _)
  have hd₁_y0 : d₁ y.1 = 0 := by
    have h := hflow_aff₁ y hδ_pos hdom_y₁ t ht_mem_ball
    rw [hflow_back] at h; change t = d₁ y.1 + t at h; linarith
  have hy_match : d₂ y.1 = 0 ∧ fderiv ℝ d₂ y.1 = fderiv ℝ d₁ y.1 := (hball y.2).2.2.2.2.1 hd₁_y0
  let Φ₁ : ℝ → E × (E →L[ℝ] ℝ) := fun s ↦ ((flowOf X₁ s y).1, fderiv ℝ d₁ (flowOf X₁ s y).1)
  let Φ₂ : ℝ → E × (E →L[ℝ] ℝ) := fun s ↦ ((flowOf X₂ s y).1, fderiv ℝ d₂ (flowOf X₂ s y).1)
  have hΦ_eq_t : Φ₁ t = Φ₂ t := eq_of_lipschitz_ode_ball hXH_lip ht_lt
    (fun s hs ↦ hasDerivAt_eikonal_characteristic Metric.isOpen_ball (flowOf X₁ s y).2 hW₁_cdB
      (hball (flowOf X₁ s y).2).2.2.2.2.2.2.2.2.2.1 (fun w hw ↦ (hball hw).2.2.1)
      (hball (flowOf X₁ s y).2).2.2.2.2.2.2.2.2.2.2.2.1 (hflow_deriv₁ y (hdom_y₁ s hs)))
    (fun s hs ↦ hasDerivAt_eikonal_characteristic Metric.isOpen_ball (flowOf X₂ s y).2 hW₂_cdB
      (hball (flowOf X₂ s y).2).2.2.2.2.2.2.2.2.2.2.1 (fun w hw ↦ (hball hw).2.2.2.1)
      (hball (flowOf X₂ s y).2).2.2.2.2.2.2.2.2.2.2.2.2.1 (hflow_deriv₂ y (hdom_y₂ s hs)))
    (fun s _ ↦ (hball (flowOf X₁ s y).2).2.2.2.2.2.2.2.1)
    (fun s _ ↦ (hball (flowOf X₂ s y).2).2.2.2.2.2.2.2.2.1)
    (by simp only [Φ₁, Φ₂, flowOf_zero, Prod.mk.injEq, true_and]; exact hy_match.2.symm)
  have hγ_eq_t : (flowOf X₂ t y).1 = z :=
    (congrArg Prod.fst hΦ_eq_t).symm.trans (congrArg Subtype.val hflow_back)
  have hd₂_z := hflow_aff₂ y hδ_pos hdom_y₂ t ht_mem_ball
  rw [hγ_eq_t, hy_match.1, zero_add] at hd₂_z
  exact hd₂_z.symm

section ManifoldEikonal

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma hasFDerivAt_halfSq_fiberDualNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    (ξ : V →L[ℝ] ℝ) :
    HasFDerivAt (halfSq (fiberDualNorm F))
      ((ContinuousLinearMap.apply ℝ ℝ (fiberLegendreInv F ξ))) ξ := by
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  let L : (V →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).symm
      |>.toLinearIsometry.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) V ℝ).flip
        e.symm.toLinearIsometry.toContinuousLinearMap)
  have hhalf_eq : halfSq (fiberDualNorm F) = halfSq (dualNorm (F ∘ e.symm)) ∘ L := by
    funext ζ
    simp only [Function.comp_apply, halfSq_apply]
    rw [fiberDualNorm_eq_dualNorm_comp e F ζ]; rfl
  have hcomp := (hFe.hasFDerivAt_halfSq_dualNorm (L ξ)).comp ξ L.hasFDerivAt
  rw [← hhalf_eq] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun η ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply]
  have hmap := hF.map_fiberLegendreInv e ξ
  change e (fiberLegendreInv F ξ) = legendreInv (F ∘ e.symm) (L ξ) at hmap
  rw [← hmap, real_inner_comm]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).symm
      (η.comp e.symm.toLinearIsometry.toContinuousLinearMap),
    e (fiberLegendreInv F ξ)⟫_ℝ = η (fiberLegendreInv F ξ)
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, e.symm_apply_apply]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma extChartAt_covector_pullback (x₀ : M) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    (∀ {z : E}, z ∈ (extChartAt I x₀).target →
      ∀ (ξ : E →L[ℝ] ℝ) (k : Fin (Module.finrank ℝ E)),
        (ξ.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm z)))
          (chartLocalFrame (I := I) x₀ k ((extChartAt I x₀).symm z)) =
          ξ (Module.finBasis ℝ E k)) ∧
      (∀ {u : M → ℝ} {z : E}, z ∈ (extChartAt I x₀).target →
        MDiffAt u ((extChartAt I x₀).symm z) →
        (fderiv ℝ (u ∘ (extChartAt I x₀).symm) z).comp
          (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm z)) =
          mvfderiv I u ((extChartAt I x₀).symm z)) := by
  intro _
  let φ := extChartAt I x₀
  let b := Module.finBasis ℝ E
  let S : Π z : E, TangentSpace I (φ.symm z) →L[ℝ] E := fun z ↦ mfderiv I 𝓘(ℝ, E) φ (φ.symm z)
  let ξMan : Π (z : E), (E →L[ℝ] ℝ) → (TangentSpace I (φ.symm z) →L[ℝ] ℝ) := fun z ξ ↦ ξ.comp (S z)
  have hφ_target_open : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hsymm_mem : ∀ z ∈ φ.target, φ.symm z ∈ (chartAt H x₀).source := fun z hz ↦ by
    have hm := φ.map_target hz
    rwa [show φ.source = (chartAt H x₀).source from extChartAt_source I x₀] at hm
  have hS_frame {z : E} (hz : z ∈ φ.target) (k : Fin (Module.finrank ℝ E)) :
      S z (chartLocalFrame (I := I) x₀ k (φ.symm z)) = b k := by
    have hx : φ.symm z ∈ (chartAt H x₀).source := hsymm_mem z hz
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I φ.symm z := by
      have := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at this
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) φ (φ.symm z) :=
      (contMDiffAt_extChartAt' (I := I) (n := 1) hx).mdifferentiableAt one_ne_zero
    have hcomp_eq : φ ∘ φ.symm =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hφ_target_open.mem_nhds hz) fun w hw ↦ φ.right_inv hw
    have hcomp_d : (S z).comp (mfderiv 𝓘(ℝ, E) I φ.symm z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) z) := by
      change (mfderiv I 𝓘(ℝ, E) φ (φ.symm z)).comp (mfderiv 𝓘(ℝ, E) I φ.symm z) = _
      rw [← mfderiv_comp z hφ_md hsymm_md, hcomp_eq.mfderiv_eq, mfderiv_id]
      ext v; rfl
    have hframe_eq : chartLocalFrame (I := I) x₀ k (φ.symm z) =
        mfderiv 𝓘(ℝ, E) I φ.symm z (b k) := by
      rw [chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hx, I.range_eq_univ,
        mfderivWithin_univ]
      change mfderiv 𝓘(ℝ, E) I φ.symm (φ (φ.symm z)) (b k) = mfderiv 𝓘(ℝ, E) I φ.symm z (b k)
      rw [φ.right_inv hz]
    rw [hframe_eq]; exact DFunLike.congr_fun hcomp_d (b k)
  have hξMan_frame {z : E} (hz : z ∈ φ.target) (ξ : E →L[ℝ] ℝ) (k : Fin (Module.finrank ℝ E)) :
      ξMan z ξ (chartLocalFrame (I := I) x₀ k (φ.symm z)) = ξ (b k) := by
    simp only [ξMan, ContinuousLinearMap.comp_apply, hS_frame hz k]
  refine ⟨fun hz ξ k ↦ hξMan_frame hz ξ k, fun {u z} hz hu ↦ ?_⟩
  have hx : φ.symm z ∈ (chartAt H x₀).source := hsymm_mem z hz
  have hx_base : φ.symm z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  let basis_x := (trivializationAt E (TangentSpace I) x₀).basisAt b hx_base
  refine ContinuousLinearMap.coe_inj.mp (basis_x.ext fun k ↦ ?_)
  have hbk : basis_x k = chartLocalFrame (I := I) x₀ k (φ.symm z) :=
    (chartLocalFrame_apply_of_mem_chart_source (I := I) x₀ hx k).symm
  change ξMan z (fderiv ℝ (u ∘ φ.symm) z) (basis_x k) = mvfderiv I u (φ.symm z) (basis_x k)
  rw [hbk, hξMan_frame hz, mvfderiv_chartLocalFrame x₀ hx hu]
  change fderiv ℝ (u ∘ φ.symm) z (b k) = fderiv ℝ (u ∘ φ.symm) (φ (φ.symm z)) (b k)
  rw [φ.right_inv hz]

private lemma contDiffAt_chart_genAlphaBeta_hamiltonian
    {B : Π x : M, TangentSpace I x} {Φ : ℝ → ℝ → ℝ} {U : Set M} {d₁ : M → ℝ} {x₀ : M}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hB : ContMDiffOn I I.tangent ∞ (T% B) U)
    (hΦ : ∀ x ∈ U, IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hd₁ : ContMDiffOn I 𝓘(ℝ) 2 d₁ U) (hreg₁ : mvfderiv I d₁ x₀ ≠ 0) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let F := manifoldGenAlphaBetaMetric I B Φ
    let φ := extChartAt I x₀
    let S : Π z : E, TangentSpace I (φ.symm z) →L[ℝ] E := fun z ↦ mfderiv I 𝓘(ℝ, E) φ (φ.symm z)
    let ham : E × (E →L[ℝ] ℝ) → ℝ :=
      fun p ↦ halfSq (fiberDualNorm (F (φ.symm p.1))) (p.2.comp (S p.1))
    ContDiffAt ℝ ∞ ham (φ x₀, fderiv ℝ (d₁ ∘ φ.symm) (φ x₀)) := by
  intro _ F φ S ham
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let z₀ : E := φ x₀; let b := Module.finBasis ℝ E
  let ξ₀ : E →L[ℝ] ℝ := fderiv ℝ (d₁ ∘ φ.symm) z₀
  let ξMan : Π (z : E), (E →L[ℝ] ℝ) → (TangentSpace I (φ.symm z) →L[ℝ] ℝ) := fun z ξ ↦ ξ.comp (S z)
  obtain ⟨hξMan_frame, hξMan_fderiv⟩ := extChartAt_covector_pullback (I := I) x₀
  have hφ_target_open : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hz₀_target : z₀ ∈ φ.target := mem_extChartAt_target x₀
  have hx₀_eq : φ.symm z₀ = x₀ := φ.left_inv (mem_extChartAt_source x₀)
  have hsymm_mem : ∀ z ∈ φ.target, φ.symm z ∈ (chartAt H x₀).source := fun z hz ↦ by
    have hm := φ.map_target hz
    rwa [show φ.source = (chartAt H x₀).source from extChartAt_source I x₀] at hm
  have hξMan_z₀ : ξMan z₀ ξ₀ = mvfderiv I d₁ x₀ := by
    have h := hξMan_fderiv (u := d₁) hz₀_target
      (hx₀_eq.symm ▸ ((hd₁.contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt two_ne_zero))
    change ξMan z₀ ξ₀ = mvfderiv I d₁ (φ.symm z₀) at h; rwa [hx₀_eq] at h
  have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm z₀ :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt (hφ_target_open.mem_nhds hz₀_target)
  have hsymm_cont : ContinuousAt (fun p : E × (E →L[ℝ] ℝ) ↦ φ.symm p.1) (z₀, ξ₀) :=
    ContinuousAt.comp (f := Prod.fst) (g := φ.symm) (x := (z₀, ξ₀))
      hsymm_at.continuousAt continuousAt_fst
  let Ginv (i j : Fin (Module.finrank ℝ E)) : E → ℝ :=
    fun z ↦ chartInvGramMatrix (I := I) x₀ (φ.symm z) i j
  let bC (k : Fin (Module.finrank ℝ E)) : E → ℝ :=
    fun z ↦ (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I b k (φ.symm z) (B (φ.symm z))
  let Nsq : E × (E →L[ℝ] ℝ) → ℝ := fun p ↦ ∑ i, ∑ j, Ginv i j p.1 * p.2 (b i) * p.2 (b j)
  let Bval : E × (E →L[ℝ] ℝ) → ℝ := fun p ↦ ∑ k, bC k p.1 * p.2 (b k)
  let qval : E → ℝ := fun z ↦ ‖B (φ.symm z)‖ ^ 2
  have hx₀_base : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hGinv_sm (i j : Fin (Module.finrank ℝ E)) : ContDiffAt ℝ ∞ (Ginv i j) z₀ :=
    contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞)
      x₀ i j).contMDiffAt ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
        hx₀_base)).comp_of_eq hsymm_at hx₀_eq)
  have hbC_sm (k : Fin (Module.finrank ℝ E)) : ContDiffAt ℝ ∞ (bC k) z₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    have hopen : IsOpen (U ∩ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
      hU.inter (trivializationAt E (TangentSpace I) x₀).open_baseSet
    exact ((contMDiffOn_localFrameCoeff (I := I) (k := ∞)
      (e := trivializationAt E (TangentSpace I) x₀) b hopen inter_subset_right
      (hB.mono inter_subset_left) k).contMDiffAt (hopen.mem_nhds ⟨hx₀, hx₀_base⟩)).comp_of_eq
        hsymm_at hx₀_eq
  have hq_sm : ContDiffAt ℝ ∞ qval z₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    have hB_at := hB.contMDiffAt (hU.mem_nhds hx₀)
    have hin_sq : ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (B x) (B x)) x₀ :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (b := id) hB_at hB_at
    have hsq : ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ ‖B x‖ ^ 2) x₀ := by
      have hfn : (fun x ↦ inner ℝ (B x) (B x)) = (fun x ↦ ‖B x‖ ^ 2) :=
        funext fun x ↦ real_inner_self_eq_norm_sq (B x)
      exact hfn ▸ hin_sq
    exact hsq.comp_of_eq hsymm_at hx₀_eq
  have hNsq_sm : ContDiffAt ℝ ∞ Nsq (z₀, ξ₀) :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      (((hGinv_sm i j).comp (z₀, ξ₀) contDiffAt_fst).mul
        (((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.contDiffAt).comp (z₀, ξ₀)
          contDiffAt_snd)).mul
        (((ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.contDiffAt).comp (z₀, ξ₀) contDiffAt_snd)
  have hBval_sm : ContDiffAt ℝ ∞ Bval (z₀, ξ₀) :=
    ContDiffAt.sum fun k _ ↦ ((hbC_sm k).comp (z₀, ξ₀) contDiffAt_fst).mul
      (((ContinuousLinearMap.apply ℝ ℝ (b k)).contDiff.contDiffAt).comp (z₀, ξ₀) contDiffAt_snd)
  have hNsq_eq (p : E × (E →L[ℝ] ℝ)) (hp : p.1 ∈ φ.target) : ‖ξMan p.1 p.2‖ ^ 2 = Nsq p := by
    rw [norm_sq_eq_dotProduct_chartInvGramMatrix_mulVec (I := I) x₀ (hsymm_mem p.1 hp)]
    dsimp only [ξMan, S, φ, b]
    simp only [hξMan_frame hp, dotProduct, Matrix.mulVec, Nsq, Ginv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hBval_eq (p : E × (E →L[ℝ] ℝ)) (hp : p.1 ∈ φ.target) :
      ξMan p.1 p.2 (B (φ.symm p.1)) = Bval p := by
    have hx_base : φ.symm p.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hsymm_mem p.1 hp
    conv_lhs => rw [(trivializationAt E (TangentSpace I) x₀).eq_sum_localFrameCoeff_smul
      (I := I) (b := b) (s := B) hx_base]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [ξMan, S, φ, b, bC]
    rw [map_smul, smul_eq_mul, ← chartLocalFrame_def, hξMan_frame hp]
  have hNsq_pos : 0 < Nsq (z₀, ξ₀) := by
    rw [← hNsq_eq (z₀, ξ₀) hz₀_target, hξMan_z₀]; exact sq_pos_of_pos (norm_pos_iff.2 hreg₁)
  have hsqrt_sm : ContDiffAt ℝ ∞ (fun p ↦ Real.sqrt (Nsq p)) (z₀, ξ₀) :=
    hNsq_sm.sqrt hNsq_pos.ne'
  have hr₀_mem : Bval (z₀, ξ₀) / Real.sqrt (Nsq (z₀, ξ₀)) ∈
      Set.Icc (-Real.sqrt (qval z₀)) (Real.sqrt (qval z₀)) := by
    have hbn : Real.sqrt (qval z₀) = ‖B x₀‖ := by
      dsimp only [qval]; rw [hx₀_eq, Real.sqrt_sq (norm_nonneg _)]
    have hden : Real.sqrt (Nsq (z₀, ξ₀)) = ‖mvfderiv I d₁ x₀‖ := by
      have key : ∀ {y : M} (hy : y = x₀) (η : TangentSpace I y →L[ℝ] ℝ),
          (η : E →L[ℝ] ℝ) = mvfderiv I d₁ x₀ → ‖η‖ = ‖mvfderiv I d₁ x₀‖ := by
        rintro _ rfl η hη; exact congrArg norm hη
      rw [← hNsq_eq (z₀, ξ₀) hz₀_target, Real.sqrt_sq (norm_nonneg _)]
      exact key hx₀_eq (ξMan z₀ ξ₀) hξMan_z₀
    have hξn : 0 < ‖mvfderiv I d₁ x₀‖ := norm_pos_iff.2 hreg₁
    rw [hbn, hden, ← hBval_eq (z₀, ξ₀) hz₀_target, hξMan_z₀, hx₀_eq]
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos hξn, div_le_iff₀ hξn, mul_comm]
    exact (mvfderiv I d₁ x₀).le_opNorm (B x₀)
  have hψ_sm : ContDiffAt ℝ ∞ (fun p : E × (E →L[ℝ] ℝ) ↦
      genAlphaBetaDualProfile Φ (qval p.1) (Bval p / Real.sqrt (Nsq p))) (z₀, ξ₀) := by
    have hprof : IsSmoothGenAlphaBetaProfile Φ (qval z₀) := by
      dsimp only [qval]; rw [hx₀_eq]; exact hΦ x₀ hx₀
    exact (hprof.contDiffAt_uncurry_genAlphaBetaDualProfile hr₀_mem).comp (z₀, ξ₀)
      ((hq_sm.comp (z₀, ξ₀) contDiffAt_fst).prodMk
        (hBval_sm.div hsqrt_sm (Real.sqrt_pos.2 hNsq_pos).ne'))
  refine ((contDiffAt_const (c := (1 / 2 : ℝ))).mul
    ((hsqrt_sm.mul hψ_sm).pow 2)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (hφ_target_open.mem_nhds hz₀_target),
    hsymm_cont.eventually (by change U ∈ 𝓝 (φ.symm z₀); rw [hx₀_eq]; exact hU.mem_nhds hx₀),
    hNsq_sm.continuousAt.eventually (lt_mem_nhds hNsq_pos)] with p hp_t hp_U hp_pos
  have hξ_ne : ξMan p.1 p.2 ≠ 0 := fun h0 ↦ by
    have := hNsq_eq p hp_t; rw [h0, norm_zero, zero_pow two_ne_zero] at this; linarith
  have hnorm_eq : ‖ξMan p.1 p.2‖ = Real.sqrt (Nsq p) := by
    rw [← hNsq_eq p hp_t, Real.sqrt_sq (norm_nonneg _)]
  dsimp only [ham, qval]
  change (1 / 2 : ℝ) * fiberDualNorm (F (φ.symm p.1)) (ξMan p.1 p.2) ^ 2 = _
  rw [fiberDualNorm_manifoldGenAlphaBetaMetric
    (hΦ (φ.symm p.1) hp_U).toIsRegularGenAlphaBetaProfile hξ_ne, hnorm_eq, hBval_eq p hp_t]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma fderiv_and_contDiffAt_chart_genAlphaBeta_fiberDeriv
    {F : Π x : M, TangentSpace I x → ℝ} {U : Set M} {x₀ : M} {ξ₀ : E →L[ℝ] ℝ}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hF_norm : ∀ x ∈ U, IsFiberMinkowskiNorm (F x))
    (hH_smooth :
      let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      let φ := extChartAt I x₀
      let S : Π z : E, TangentSpace I (φ.symm z) →L[ℝ] E := fun z ↦ mfderiv I 𝓘(ℝ, E) φ (φ.symm z)
      ContDiffAt ℝ ∞ (fun p : E × (E →L[ℝ] ℝ) ↦
        halfSq (fiberDualNorm (F (φ.symm p.1))) (p.2.comp (S p.1))) (φ x₀, ξ₀)) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let φ := extChartAt I x₀
    let S : Π z : E, TangentSpace I (φ.symm z) →L[ℝ] E := fun z ↦ mfderiv I 𝓘(ℝ, E) φ (φ.symm z)
    let ham : E × (E →L[ℝ] ℝ) → ℝ :=
      fun p ↦ halfSq (fiberDualNorm (F (φ.symm p.1))) (p.2.comp (S p.1))
    let V : E × (E →L[ℝ] ℝ) → E :=
      fun p ↦ S p.1 (fiberLegendreInv (F (φ.symm p.1)) (p.2.comp (S p.1)))
    (∀ᶠ p in 𝓝 (φ x₀, ξ₀), ∀ η : E →L[ℝ] ℝ, fderiv ℝ ham p (0, η) = η (V p)) ∧
      ContDiffAt ℝ 1 V (φ x₀, ξ₀) := by
  intro _ φ S ham V
  let z₀ : E := φ x₀; let b := Module.finBasis ℝ E
  have hx₀_eq : φ.symm z₀ = x₀ := φ.left_inv (mem_extChartAt_source x₀)
  have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm z₀ :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
  have hsymm_cont : ContinuousAt (fun p : E × (E →L[ℝ] ℝ) ↦ φ.symm p.1) (z₀, ξ₀) :=
    ContinuousAt.comp (f := Prod.fst) (g := φ.symm) (x := (z₀, ξ₀))
      hsymm_at.continuousAt continuousAt_fst
  have hH_diff_ev : ∀ᶠ p in 𝓝 (z₀, ξ₀), DifferentiableAt ℝ ham p := by
    obtain ⟨O, hO_nhds, hO_cd⟩ := hH_smooth.contDiffOn (m := 2) (by simp) (by simp)
    exact (hO_cd.differentiableOn two_ne_zero).eventually_differentiableAt hO_nhds
  have hV_eq : ∀ᶠ p in 𝓝 (z₀, ξ₀), ∀ η : E →L[ℝ] ℝ, fderiv ℝ ham p (0, η) = η (V p) := by
    filter_upwards [hH_diff_ev, hsymm_cont.eventually
      (by change U ∈ 𝓝 (φ.symm z₀); rw [hx₀_eq]; exact hU.mem_nhds hx₀)] with p hp_diff hp_U η
    let x := φ.symm p.1
    let _ : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    let pullS : (E →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (TangentSpace I x) E ℝ).flip (S p.1)
    have hslice := (hasFDerivAt_halfSq_fiberDualNorm (hF_norm x hp_U) (p.2.comp (S p.1))).comp
      p.2 pullS.hasFDerivAt
    have hslice2 := hp_diff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.apply_apply, pullS, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, V] using DFunLike.congr_fun (hslice2.unique hslice) η
  refine ⟨hV_eq, ?_⟩
  have hDH : ContDiffAt ℝ 1 (fderiv ℝ ham) (z₀, ξ₀) := by
    dsimp only [ham, S, z₀, φ]
    exact (hH_smooth.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).fderiv_right (m := 1) le_rfl
  have hsum_cd : ContDiffAt ℝ 1 (fun p : E × (E →L[ℝ] ℝ) ↦
      ∑ k, (fderiv ℝ ham p (0, (b.coord k).toContinuousLinearMap)) • b k) (z₀, ξ₀) :=
    ContDiffAt.sum fun k _ ↦ (((ContinuousLinearMap.apply ℝ ℝ
      ((0 : E), (b.coord k).toContinuousLinearMap)).contDiff.contDiffAt).comp (z₀, ξ₀)
        hDH).smul contDiffAt_const
  refine hsum_cd.congr_of_eventuallyEq (hV_eq.mono fun p hp ↦ ?_)
  conv_lhs => rw [← b.sum_repr (V p)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hp (b.coord k).toContinuousLinearMap]; rfl

private lemma eventually_eq_zero_and_mvfderiv_of_genAlphaBeta_eikonal
    {F : Π x : M, TangentSpace I x → ℝ} {U : Set M} {d₁ d₂ : M → ℝ} {x₀ : M}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hF_norm : ∀ x ∈ U, IsFiberMinkowskiNorm (F x))
    (hd₁ : ContMDiffOn I 𝓘(ℝ) 2 d₁ U) (hd₂ : ContMDiffOn I 𝓘(ℝ) 2 d₂ U)
    (heik₁ : ∀ x ∈ U, fiberDualNorm (F x) (mvfderiv I d₁ x) = 1)
    (heik₂ : ∀ x ∈ U, fiberDualNorm (F x) (mvfderiv I d₂ x) = 1)
    (hlevel : {x ∈ U | d₁ x = 0} = {x ∈ U | d₂ x = 0})
    (horient : 0 < inner ℝ (mgradient I d₁ x₀) (mgradient I d₂ x₀)) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ∀ᶠ x in 𝓝 x₀, d₁ x = 0 → d₂ x = 0 ∧ mvfderiv I d₂ x = mvfderiv I d₁ x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hreg₁ : ∀ x ∈ U, mvfderiv I d₁ x ≠ 0 := fun x hx ↦
    (fiberDualNorm_mvfderiv_pos_iff (hF_norm x hx) d₁).mp (by rw [heik₁ x hx]; exact zero_lt_one)
  have hreg₂ : ∀ x ∈ U, mvfderiv I d₂ x ≠ 0 := fun x hx ↦
    (fiberDualNorm_mvfderiv_pos_iff (hF_norm x hx) d₂).mp (by rw [heik₂ x hx]; exact zero_lt_one)
  have hgrad_pos_ev : ∀ᶠ x in 𝓝 x₀, 0 < inner ℝ (mgradient I d₁ x) (mgradient I d₂ x) := by
    have hin : ContMDiffAt I 𝓘(ℝ) 1 (fun x ↦ inner ℝ (mgradient I d₁ x) (mgradient I d₂ x)) x₀ :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        (contMDiffAt_mgradient (I := I) (n := 1) (hd₁.contMDiffAt (hU.mem_nhds hx₀)))
        (contMDiffAt_mgradient (I := I) (n := 1) (hd₂.contMDiffAt (hU.mem_nhds hx₀)))
    exact hin.continuousAt.eventually (lt_mem_nhds horient)
  let Uo : TopologicalSpace.Opens M := ⟨U, hU⟩
  let d₁U : Uo → ℝ := fun y ↦ d₁ y.1; let d₂U : Uo → ℝ := fun y ↦ d₂ y.1
  let _ : IsManifold I 1 Uo := IsManifold.of_le (n := ∞) (by simp)
  have hd₁U_c1 : ∀ y : Uo, d₁U y = 0 → ContMDiffAt I 𝓘(ℝ) 1 d₁U y := fun y _ ↦
    ((hd₁.contMDiffAt (hU.mem_nhds y.2)).of_le (by simp)).comp y contMDiff_subtype_val.contMDiffAt
  have hcomp_d (u : M → ℝ) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) (y : Uo) (w : TangentSpace I y.1) :
      mvfderiv I (fun z : Uo ↦ u z.1) y ((tangentSpaceOpenEquiv (I := I) y).symm w) =
        mvfderiv I u y.1 w := by
    change mfderiv I 𝓘(ℝ) (u ∘ (Subtype.val : Uo → M)) y _ = _
    rw [mfderiv_comp_apply y
        ((hu.contMDiffAt (hU.mem_nhds y.2)).mdifferentiableAt two_ne_zero)
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hreg_U (u : M → ℝ) (hu : ContMDiffOn I 𝓘(ℝ) 2 u U) (hr : ∀ x ∈ U, mvfderiv I u x ≠ 0)
      (y : Uo) : IsRegularPoint I 𝓘(ℝ) (fun z : Uo ↦ u z.1) y :=
    isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0 ↦ hr y.1 y.2 <| ContinuousLinearMap.ext fun w ↦ by
      simpa only [hcomp_d u hu y w, zero_apply] using congrArg
        (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L ((tangentSpaceOpenEquiv (I := I) y).symm w)) h0
  have hreg_d₁U : IsRegularValue I 𝓘(ℝ) d₁U 0 :=
    isRegularValue_iff.2 fun y _ ↦ hreg_U d₁ hd₁ hreg₁ y
  have hfg : ∀ y : Uo, d₁U y = 0 → d₂U y = 0 := fun y hy ↦ by
    have hm : y.1 ∈ {x ∈ U | d₁ x = 0} := ⟨y.2, hy⟩; rw [hlevel] at hm; exact hm.2
  filter_upwards [hU.mem_nhds hx₀, hgrad_pos_ev] with x hxU hpos hx0
  refine ⟨hfg ⟨x, hxU⟩ hx0, ?_⟩
  have hkerU := ker_mfderiv_eq_of_forall_eq_imp hd₁U_c1 hreg_d₁U hfg (x := ⟨x, hxU⟩) hx0
    (hreg_U d₂ hd₂ hreg₂ ⟨x, hxU⟩)
  have hker : ∀ v : TangentSpace I x, mvfderiv I d₁ x v = 0 → mvfderiv I d₂ x v = 0 := fun v hv ↦ by
    have hvU : (tangentSpaceOpenEquiv (I := I) (⟨x, hxU⟩ : Uo)).symm v ∈
        (mfderiv I 𝓘(ℝ) d₁U ⟨x, hxU⟩).ker :=
      (hcomp_d d₁ hd₁ ⟨x, hxU⟩ v).trans hv
    rw [← hkerU, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hvU
    exact (hcomp_d d₂ hd₂ ⟨x, hxU⟩ v).symm.trans hvU
  set g₁ := mgradient I d₁ x
  have hg₁_ne : ‖g₁‖ ≠ 0 :=
    norm_ne_zero_iff.2 ((mgradient_eq_zero_iff (I := I)).not.2 (hreg₁ x hxU))
  set c : ℝ := inner ℝ g₁ (mgradient I d₂ x) / ‖g₁‖ ^ 2
  have hc_pos : 0 < c := div_pos hpos (sq_pos_of_pos (norm_pos_iff.2
    ((mgradient_eq_zero_iff (I := I)).not.2 (hreg₁ x hxU))))
  have hsmul : mvfderiv I d₂ x = c • mvfderiv I d₁ x := by
    ext v
    have horth : mvfderiv I d₁ x (v - (mvfderiv I d₁ x v / ‖g₁‖ ^ 2) • g₁) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hg₁_ne), sub_self]
    have h0 := hker _ horth
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    rw [smul_apply, smul_eq_mul, h0, ← inner_mgradient_right (f := d₂)]
    dsimp only [c]; ring
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hc_one : c = 1 := by
    have h1 := heik₂ x hxU
    rwa [hsmul, (hF_norm x hxU).fiberDualNorm_pos_smul hc_pos, heik₁ x hxU, mul_one] at h1
  rw [hsmul, hc_one, one_smul]

/-- **Local uniqueness of generalized `(α, β)`-metric eikonal solutions**: on a smooth boundaryless
finite-dimensional Riemannian manifold `(M, I)`, let `F = manifoldGenAlphaBetaMetric I B Φ` be a
smooth regular generalized `(α, β)`-metric on an open set `U ⊆ M`. If two `C²` functions
`d₁, d₂ : M → ℝ` on `U` both satisfy the Finsler eikonal equation `F*(d d_i) = 1` on `U`, vanish on
the same hypersurface `{y ∈ U | d₁ y = 0} = {y ∈ U | d₂ y = 0}` containing `x₀ ∈ U`, and share the
same coorientation `0 < ⟪mgradient I d₁ x₀, mgradient I d₂ x₀⟫`, then `d₁ =ᶠ[𝓝 x₀] d₂`. -/
theorem eventuallyEq_of_genAlphaBeta_eikonal
    {B : Π x : M, TangentSpace I x} {Φ : ℝ → ℝ → ℝ} {U : Set M} {d₁ d₂ : M → ℝ} {x₀ : M}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hB : ContMDiffOn I I.tangent ∞ (T% B) U)
    (hΦ : ∀ x ∈ U, IsSmoothGenAlphaBetaProfile Φ (‖B x‖ ^ 2))
    (hd₁ : ContMDiffOn I 𝓘(ℝ) 2 d₁ U) (hd₂ : ContMDiffOn I 𝓘(ℝ) 2 d₂ U)
    (heik₁ : ∀ x ∈ U, fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x) (mvfderiv I d₁ x) = 1)
    (heik₂ : ∀ x ∈ U, fiberDualNorm (manifoldGenAlphaBetaMetric I B Φ x) (mvfderiv I d₂ x) = 1)
    (hzero : d₁ x₀ = 0)
    (hlevel : {x ∈ U | d₁ x = 0} = {x ∈ U | d₂ x = 0})
    (horient : 0 < inner ℝ (mgradient I d₁ x₀) (mgradient I d₂ x₀)) :
    d₁ =ᶠ[𝓝 x₀] d₂ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let F := manifoldGenAlphaBetaMetric I B Φ
  let φ := extChartAt I x₀; let z₀ : E := φ x₀; let b := Module.finBasis ℝ E
  let u₁ : E → ℝ := d₁ ∘ φ.symm; let u₂ : E → ℝ := d₂ ∘ φ.symm
  let ξ₀ : E →L[ℝ] ℝ := fderiv ℝ u₁ z₀
  have hF_norm : ∀ x ∈ U, IsFiberMinkowskiNorm (F x) := fun x hx ↦
    isFiberMinkowskiNorm_manifoldGenAlphaBetaMetric (hΦ x hx).toIsRegularGenAlphaBetaProfile
  have hreg₁ : mvfderiv I d₁ x₀ ≠ 0 :=
    (fiberDualNorm_mvfderiv_pos_iff (hF_norm x₀ hx₀) d₁).mp
      (by rw [heik₁ x₀ hx₀]; exact zero_lt_one)
  let S : Π z : E, TangentSpace I (φ.symm z) →L[ℝ] E := fun z ↦ mfderiv I 𝓘(ℝ, E) φ (φ.symm z)
  let ξMan : Π (z : E), (E →L[ℝ] ℝ) → (TangentSpace I (φ.symm z) →L[ℝ] ℝ) := fun z ξ ↦ ξ.comp (S z)
  obtain ⟨hξMan_frame, hξMan_fderiv⟩ := extChartAt_covector_pullback (I := I) x₀
  have hφ_target_open : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hz₀_target : z₀ ∈ φ.target := mem_extChartAt_target x₀
  have hx₀_eq : φ.symm z₀ = x₀ := φ.left_inv (mem_extChartAt_source x₀)
  have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm z₀ :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt (hφ_target_open.mem_nhds hz₀_target)
  let H : E × (E →L[ℝ] ℝ) → ℝ := fun p ↦ halfSq (fiberDualNorm (F (φ.symm p.1))) (ξMan p.1 p.2)
  let V : E × (E →L[ℝ] ℝ) → E := fun p ↦ S p.1 (fiberLegendreInv (F (φ.symm p.1)) (ξMan p.1 p.2))
  have hH_smooth := contDiffAt_chart_genAlphaBeta_hamiltonian hU hx₀ hB hΦ hd₁ hreg₁
  obtain ⟨hV_eq, hV_cd⟩ :=
    fderiv_and_contDiffAt_chart_genAlphaBeta_fiberDeriv hU hx₀ hF_norm hH_smooth
  have hsurf_M := eventually_eq_zero_and_mvfderiv_of_genAlphaBeta_eikonal hU hx₀ hF_norm hd₁ hd₂
    heik₁ heik₂ hlevel horient
  have hsymm_U : ∀ᶠ z in 𝓝 z₀, φ.symm z ∈ U :=
    hsymm_at.continuousAt.eventually (hx₀_eq.symm ▸ hU.mem_nhds hx₀)
  have hu₁_cd : ContDiffAt ℝ 2 u₁ z₀ :=
    (hd₁.contMDiffAt (hU.mem_nhds hx₀)).contDiffAt_comp_extChartAt_symm
  have hu₂_cd : ContDiffAt ℝ 2 u₂ z₀ :=
    (hd₂.contMDiffAt (hU.mem_nhds hx₀)).contDiffAt_comp_extChartAt_symm
  have hξ₂ : fderiv ℝ u₂ z₀ = ξ₀ := by
    have hm' : mvfderiv I d₂ (φ.symm z₀) = mvfderiv I d₁ (φ.symm z₀) := by
      rw [hx₀_eq]; exact (hsurf_M.self_of_nhds hzero).2
    have h1 := hξMan_fderiv (u := d₁) hz₀_target
      (hx₀_eq.symm ▸ ((hd₁.contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt two_ne_zero))
    have h2 := hξMan_fderiv (u := d₂) hz₀_target
      (hx₀_eq.symm ▸ ((hd₂.contMDiffAt (hU.mem_nhds hx₀)).mdifferentiableAt two_ne_zero))
    dsimp only [φ] at hm'
    have hEq : ξMan z₀ (fderiv ℝ u₂ z₀) = ξMan z₀ ξ₀ := by
      dsimp only [ξMan, S, u₁, u₂, ξ₀, φ]; exact h2.trans (hm'.trans h1.symm)
    refine ContinuousLinearMap.coe_inj.mp (b.ext fun k ↦ ?_)
    have hk := DFunLike.congr_fun hEq (chartLocalFrame (I := I) x₀ k (φ.symm z₀))
    dsimp only [ξMan, S, φ] at hk
    rwa [hξMan_frame hz₀_target, hξMan_frame hz₀_target] at hk
  have heik₁_E : ∀ᶠ z in 𝓝 z₀, H (z, fderiv ℝ u₁ z) = 1 / 2 := by
    filter_upwards [hφ_target_open.mem_nhds hz₀_target, hsymm_U] with z hz hzU
    dsimp only [H, ξMan, S, u₁, φ]
    rw [halfSq_apply,
      hξMan_fderiv hz ((hd₁.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt two_ne_zero),
      heik₁ _ hzU]; norm_num
  have heik₂_E : ∀ᶠ z in 𝓝 z₀, H (z, fderiv ℝ u₂ z) = 1 / 2 := by
    filter_upwards [hφ_target_open.mem_nhds hz₀_target, hsymm_U] with z hz hzU
    dsimp only [H, ξMan, S, u₂, φ]
    rw [halfSq_apply,
      hξMan_fderiv hz ((hd₂.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt two_ne_zero),
      heik₂ _ hzU]; norm_num
  have heuler₁_E : ∀ᶠ z in 𝓝 z₀, fderiv ℝ u₁ z (V (z, fderiv ℝ u₁ z)) = 1 := by
    filter_upwards [hφ_target_open.mem_nhds hz₀_target, hsymm_U] with z hz hzU
    let _ : FiniteDimensional ℝ (TangentSpace I (φ.symm z)) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) (φ.symm z)
    change ξMan z (fderiv ℝ u₁ z) (fiberLegendreInv (F (φ.symm z)) (ξMan z (fderiv ℝ u₁ z))) = 1
    dsimp only [ξMan, S, u₁, φ]
    rw [hξMan_fderiv hz ((hd₁.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt two_ne_zero),
      (hF_norm _ hzU).eval_fiberLegendreInv, heik₁ _ hzU, one_pow]
  have heuler₂_E : ∀ᶠ z in 𝓝 z₀, fderiv ℝ u₂ z (V (z, fderiv ℝ u₂ z)) = 1 := by
    filter_upwards [hφ_target_open.mem_nhds hz₀_target, hsymm_U] with z hz hzU
    let _ : FiniteDimensional ℝ (TangentSpace I (φ.symm z)) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) (φ.symm z)
    change ξMan z (fderiv ℝ u₂ z) (fiberLegendreInv (F (φ.symm z)) (ξMan z (fderiv ℝ u₂ z))) = 1
    dsimp only [ξMan, S, u₂, φ]
    rw [hξMan_fderiv hz ((hd₂.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt two_ne_zero),
      (hF_norm _ hzU).eval_fiberLegendreInv, heik₂ _ hzU, one_pow]
  have hsurf_E : ∀ᶠ z in 𝓝 z₀, u₁ z = 0 → u₂ z = 0 ∧ fderiv ℝ u₂ z = fderiv ℝ u₁ z := by
    filter_upwards [hφ_target_open.mem_nhds hz₀_target, hsymm_U,
      hsymm_at.continuousAt.eventually (hx₀_eq.symm ▸ hsurf_M)] with z hz hzU hm hz0
    obtain ⟨hd₂0, hmv⟩ := hm hz0
    refine ⟨hd₂0, ContinuousLinearMap.coe_inj.mp (b.ext fun k ↦ ?_)⟩
    have h1 := hξMan_fderiv hz ((hd₁.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt two_ne_zero)
    have h2 := hξMan_fderiv hz ((hd₂.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt two_ne_zero)
    dsimp only [u₁, u₂, φ] at h1 h2 hmv ⊢
    have hk := DFunLike.congr_fun (h2.trans (hmv.trans h1.symm))
      (chartLocalFrame (I := I) x₀ k ((extChartAt I x₀).symm z))
    rwa [hξMan_frame hz, hξMan_frame hz] at hk
  have hu_eq : u₁ =ᶠ[𝓝 z₀] u₂ :=
    eventuallyEq_of_coordinate_eikonal (hH_smooth.of_le (by simp)) hV_cd hV_eq hu₁_cd hu₂_cd
      (by simp only [u₁, Function.comp_apply, hx₀_eq, hzero]) rfl hξ₂ heik₁_E heik₂_E hsurf_E
      heuler₁_E heuler₂_E
  filter_upwards [(continuousAt_extChartAt (I := I) x₀).eventually hu_eq,
    (isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source (I := I) x₀)] with
      x hx_eq hx_src
  change d₁ (φ.symm (φ x)) = d₂ (φ.symm (φ x)) at hx_eq
  rwa [φ.left_inv hx_src] at hx_eq

end ManifoldEikonal

end EikonalUniqueness

/-! ### 3. Domain-Authentic Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

local notation3 "E2" => EuclideanSpace ℝ (Fin 2)
local notation3 "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- **Positive witness (compact circle regular level)**: on `U = ℝ² \ {0}` for `f(x) = ‖x‖²` at
level `t = 1`, any `C¹` tangential vector field `Y` with constant `tangentialDivergence` `c` on the
unit circle `{x ∈ U | ‖x‖² = 1}` satisfies `c = 0`. -/
theorem compact_circle_tangentialDivergence_zero_witness
    {Y : Π x : E2, TangentSpace I2 x} {c : ℝ}
    (hY : ContMDiffOn I2 (𝓘(ℝ, E2)).tangent 1 (T% Y) ({0}ᶜ : Set E2))
    (horth : ∀ x : E2, x ≠ 0 →
      inner ℝ (Y x) (NormedSpace.normalize (mgradient I2 (fun z : E2 ↦ ‖z‖ ^ 2) x)) = 0)
    (hconst : ∀ x : E2, x ≠ 0 → ‖x‖ ^ 2 = 1 →
      tangentialDivergence I2
        (fun z ↦ NormedSpace.normalize (mgradient I2 (fun w : E2 ↦ ‖w‖ ^ 2) z)) Y x = c) :
    c = 0 := by
  let U : Set E2 := {0}ᶜ
  let f : E2 → ℝ := fun z ↦ ‖z‖ ^ 2
  have hf_sm : ContMDiffOn I2 𝓘(ℝ) ∞ f U :=
    (contDiff_norm_sq ℝ (E := E2)).contMDiff.contMDiffOn
  have hreg : ∀ x ∈ U, mvfderiv I2 f x ≠ 0 := fun x hx h0 ↦ by
    have hgrad0 : mgradient I2 f x = 0 := mgradient_eq_zero_iff.2 h0
    have hnorm := ((isRiemannianTransnormalOn_iff_norm_mgradient _ _ _).1
      isRiemannianTransnormalOn_norm_sq_euclideanTwo x hx)
    rw [hgrad0, norm_zero] at hnorm
    linarith [hnorm.1]
  have hlevel_eq : U ∩ f ⁻¹' {1} = Metric.sphere (0 : E2) 1 := by
    ext x; simp only [U, f, mem_inter_iff, mem_compl_singleton_iff, mem_preimage, mem_singleton_iff,
      Metric.mem_sphere, dist_zero_right]
    exact ⟨fun ⟨_, hx1⟩ ↦ by nlinarith [norm_nonneg x],
      fun hx1 ↦ ⟨fun h0 ↦ by simp [h0] at hx1, by rw [hx1, one_pow]⟩⟩
  refine const_tangentialDivergence_eq_zero_of_compact_regularLevel
    isOpen_compl_singleton hf_sm hreg (fun _ _ ↦ rfl) hY (fun x hx ↦ horth x hx)
    (hlevel_eq ▸ isCompact_sphere 0 1) ?_ (fun x hx hfx ↦ hconst x hx hfx)
  rw [hlevel_eq]
  exact ⟨EuclideanSpace.single 0 1, by simp⟩

/-- **Sharpness witness (coorientation hypothesis in `eventuallyEq_of_genAlphaBeta_eikonal`)**: for
the Zermelo Randers metric on `ℝ²` with constant tangential wind `W = (0, 1/2)` along `{x₀ = 0}`,
both `d₁(x) = x₀` and `d₂(x) = -x₀` satisfy `F*(d d_i) = 1` everywhere and vanish on `{x₀ = 0}`, yet
`¬ (d₁ =ᶠ[𝓝 0] d₂)` because their gradients have opposite coorientation. -/
theorem not_eventuallyEq_opposite_genAlphaBeta_eikonal_witness :
    let W : Π x : E2, TangentSpace I2 x := fun x ↦
      (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single 1 (1 / 2 : ℝ))
    let d₁ : E2 → ℝ := fun x ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) x
    let d₂ : E2 → ℝ := fun x ↦ -inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) x
    (∀ x : E2, IsSmoothGenAlphaBetaProfile randersNavProfile (‖W x‖ ^ 2)) ∧
      (∀ x : E2,
        fiberDualNorm (manifoldGenAlphaBetaMetric I2 W randersNavProfile x)
          (mvfderiv I2 d₁ x) = 1) ∧
      (∀ x : E2,
        fiberDualNorm (manifoldGenAlphaBetaMetric I2 W randersNavProfile x)
          (mvfderiv I2 d₂ x) = 1) ∧
      {x : E2 | d₁ x = 0} = {x : E2 | d₂ x = 0} ∧
      ¬ (d₁ =ᶠ[𝓝 (0 : E2)] d₂) := by
  intro W d₁ d₂
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hW_sq : ∀ x : E2, ‖W x‖ ^ 2 = 1 / 4 := fun x ↦ by
    rw [norm_tangentSpace_vectorSpace]
    simp only [W, ContinuousLinearEquiv.apply_symm_apply, PiLp.norm_single]
    norm_num
  have hW_lt : ∀ x : E2, ‖W x‖ ^ 2 < 1 := fun x ↦ by rw [hW_sq x]; norm_num
  have horth_e₀ : inner ℝ e₀ (EuclideanSpace.single 1 (1 / 2 : ℝ)) = 0 := by
    simp [e₀, EuclideanSpace.inner_single_right]
  have hd₁_apply : ∀ (x : E2) (v : TangentSpace I2 x),
      mvfderiv I2 d₁ x v = inner ℝ e₀ (NormedSpace.fromTangentSpace x v) := fun x v ↦ by
    have hd : d₁ = ⇑(innerSL ℝ e₀) := rfl
    rw [mvfderiv_eq_fderiv, hd, (innerSL ℝ e₀).hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
  have hgrad_d₁ : ∀ x : E2, mgradient I2 d₁ x = (NormedSpace.fromTangentSpace x).symm e₀ :=
    fun x ↦ (eq_mgradient_iff.2 fun v ↦ by
      rw [hd₁_apply x v, inner_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply]).symm
  have hnorm_d₁ : ∀ x : E2, ‖mvfderiv I2 d₁ x‖ = 1 := fun x ↦ by
    rw [show ‖mvfderiv I2 d₁ x‖ = ‖mgradient I2 d₁ x‖ by
        rw [mgradient_def, LinearIsometryEquiv.norm_map],
      hgrad_d₁ x, norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, he₀_norm]
  have hd₂_mv : ∀ x : E2, mvfderiv I2 d₂ x = -mvfderiv I2 d₁ x := fun x ↦ by
    ext v
    have hd : d₂ = -⇑(innerSL ℝ e₀) := rfl
    rw [neg_apply, hd₁_apply x v, mvfderiv_eq_fderiv, hd,
      (innerSL ℝ e₀).hasFDerivAt.neg.fderiv, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
  refine ⟨fun x ↦ isSmoothGenAlphaBetaProfile_randersNavProfile (sq_nonneg _) (hW_lt x),
    fun x ↦ ?_, fun x ↦ ?_, by ext x; simp [d₁, d₂], fun hev ↦ ?_⟩
  · rw [← manifoldRandersNavMetric_def W, fiberDualNorm_manifoldRandersNavMetric (hW_lt x),
      hnorm_d₁ x, hd₁_apply x (W x)]
    simp only [W, ContinuousLinearEquiv.apply_symm_apply, horth_e₀, add_zero]
  · rw [← manifoldRandersNavMetric_def W, fiberDualNorm_manifoldRandersNavMetric (hW_lt x),
      hd₂_mv x, norm_neg, hnorm_d₁ x, neg_apply, hd₁_apply x (W x)]
    simp only [W, ContinuousLinearEquiv.apply_symm_apply, horth_e₀, neg_zero, add_zero]
  · obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hmem : (r / 2) • e₀ ∈ Metric.ball (0 : E2) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have heq := hball _ hmem
    change inner ℝ e₀ ((r / 2) • e₀) = -inner ℝ e₀ ((r / 2) • e₀) at heq
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one] at heq
    linarith

end Witnesses

end FinslerGeometry

end
