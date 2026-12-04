module

public import PaperLib.Geometry.Manifold.LiouvilleTorus
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Uniqueness of Canonical Liouville Torus Actions

On a finite-dimensional Hausdorff boundaryless smooth manifold `M`, let `F : M → κ → ℝ` be a
smooth map and `Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯` a finite family of pairwise
Lie-commuting complete smooth vector fields tangent to the fibers of `F` with `|ι| + |κ| = dim M`,
equipped with a local action–angle bundle chart on an open preconnected base `B ⊆ κ → ℝ`
(`PaperLib.Geometry.Manifold.LiouvilleTorus`).

This module proves that the canonical torus action `Manifold.liouvilleTorusAction` on the open
tubular neighborhood `Manifold.liouvilleTorusTarget` is unique up to smooth topological group
automorphisms of `UnitAddTorus ι`:

- `Manifold.liouvilleTorusAction_unique`: any smooth free `UnitAddTorus ι`-action `ρ` on
  `liouvilleTorusTarget` preserving `F` and each `Y i` whose orbits equal the fibers in
  `liouvilleTorusTarget` satisfies `ρ.vadd θ y = (liouvilleTorusAction ...).vadd (e θ) y` for a
  smooth topological group automorphism `e : UnitAddTorus ι ≃ₜ+ UnitAddTorus ι` (with smooth
  inverse `e.symm`).

## Source correspondence

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989, §§49–50.
- N. T. Zung, *Convergence versus integrability in Birkhoff normal form*, Ann. of Math. (2) 161
  (2005), 141–156.
-/

public section

noncomputable section

open Function Set Filter Module TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

namespace Manifold

local instance instLiouvilleUniquenessFactOnePos : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private theorem addCircle_eq_zero_of_forall_nsmul_norm_lt {x : AddCircle (1 : ℝ)}
    (hx : ∀ n : ℕ, ‖n • x‖ < 1 / 4) : x = 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  set r' : ℝ := r - round r
  have hr' : (r' : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := by
    have h1 : (((round r : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [show ((round r : ℤ) : ℝ) = (round r : ℤ) • (1 : ℝ) by simp,
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    simp only [r', AddCircle.coe_sub, h1, sub_zero]
  have hnorm : |r'| = ‖(r : AddCircle (1 : ℝ))‖ := by
    rw [AddCircle.norm_eq]; simp [r']
  have hlt : |r'| < 1 / 4 := by
    have h1 := hx 1; rw [one_nsmul] at h1; linarith
  by_contra hne
  have hr'0 : r' ≠ 0 := fun h ↦ hne (hr'.symm.trans (by simp [h]))
  have habs : 0 < |r'| := abs_pos.mpr hr'0
  set m : ℕ := Nat.ceil (1 / (4 * |r'|))
  have hm_ge : 1 / (4 * |r'|) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 1 / (4 * |r'|) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : 1 / (4 * |r'|) * |r'| = 1 / 4 := by field_simp
  have hlo : 1 / 4 ≤ (m : ℝ) * |r'| := by
    have := mul_le_mul_of_nonneg_right hm_ge habs.le
    linarith
  have hhi : (m : ℝ) * |r'| ≤ 1 / 2 := by
    have := mul_lt_mul_of_pos_right hm_lt habs
    linarith
  have hm_norm : ‖m • (r : AddCircle (1 : ℝ))‖ = (m : ℝ) * |r'| := by
    rw [← hr', ← AddCircle.coe_nsmul, nsmul_eq_mul,
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by
        rw [abs_mul, Nat.abs_cast, abs_one]; exact hhi),
      abs_mul, Nat.abs_cast]
  linarith [hx m]

private theorem contMDiff_symm_of_bijective_addMonoidHom {ι : Type*} [Fintype ι]
    (e : UnitAddTorus ι ≃ₜ+ UnitAddTorus ι)
    (he : ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ e) :
    ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ e.symm := by
  let T := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)
  have htrans : ∀ (a b : UnitAddTorus ι),
      HasMFDerivAt T T (fun z : UnitAddTorus ι ↦ a + z) b (ContinuousLinearMap.id ℝ (ι → ℝ)) := by
    intro a b
    have hcomp : ∀ i : ι, HasMFDerivAt T 𝓘(ℝ) (fun z : UnitAddTorus ι ↦ a i + z i) b
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) := fun i ↦ by
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (a i)
      obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (b i)
      have hadd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun x : AddCircle (1 : ℝ) ↦ a i + x) (b i)
          (ContinuousLinearMap.id ℝ ℝ) := by
        rw [← hu]
        exact AddCircle.hasMFDerivAt_of_comp_coe_eq (f := fun t : ℝ ↦ r + t)
          (funext fun t ↦ by simp [← hr])
          (((hasDerivAt_id u).const_add r).hasFDerivAt.congr_fderiv
            (ContinuousLinearMap.ext fun x ↦ by simp))
      exact (hadd.comp b (TauCeti.hasMFDerivAt_apply (I := fun _ : ι ↦ 𝓘(ℝ))
        (M := fun _ : ι ↦ AddCircle (1 : ℝ)) i b)).congr_mfderiv
        (ContinuousLinearMap.ext fun v ↦ rfl)
    have hpi := TauCeti.hasMFDerivAt_pi (I := fun _ : ι ↦ 𝓘(ℝ))
      (M := fun _ : ι ↦ AddCircle (1 : ℝ)) hcomp
    exact hpi.congr_mfderiv (ContinuousLinearMap.ext fun v ↦ funext fun i ↦ rfl)
  have hmf_eq : ∀ θ : UnitAddTorus ι, mfderiv T T e θ = mfderiv T T e 0 := fun θ ↦ by
    have hfun : (fun z : UnitAddTorus ι ↦ e (θ + z)) = (fun z ↦ e θ + e z) :=
      funext fun z ↦ map_add e θ z
    have h1 := ((he.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : UnitAddTorus ι)
      (htrans θ 0)).mfderiv
    have h2 := ((htrans (e θ) (e 0)).comp (0 : UnitAddTorus ι)
      (he.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [add_zero] at h1
    change mfderiv T T (fun z ↦ e (θ + z)) 0 =
      (mfderiv T T e θ).comp (ContinuousLinearMap.id ℝ (ι → ℝ)) at h1
    change mfderiv T T (fun z ↦ e θ + e z) 0 =
      (ContinuousLinearMap.id ℝ (ι → ℝ)).comp (mfderiv T T e 0) at h2
    rw [hfun] at h1
    exact ContinuousLinearMap.ext fun v ↦ by
      have hv := congrArg (· v) (h1.symm.trans h2)
      exact hv
  have hinj0 : Injective (mfderiv T T e 0) := by
    intro v w hvw
    suffices hker : ∀ u : ι → ℝ, mfderiv T T e 0 u = 0 → u = 0 by
      exact sub_eq_zero.mp (hker (v - w) (by rw [map_sub, hvw, sub_self]))
    intro u hu
    let γ : ℝ → UnitAddTorus ι := fun t ↦ e (fun i ↦ (t * u i : AddCircle (1 : ℝ)))
    have hγ_smooth : ContMDiff 𝓘(ℝ) T ∞ γ :=
      he.comp (contMDiff_coe_unitAddTorus.comp (contMDiff_id.smul contMDiff_const))
    have hγ_deriv : ∀ t : ℝ, mfderiv 𝓘(ℝ) T γ t = 0 := fun t ↦ by
      have hlin := ((hasDerivAt_id t).smul_const u).hasFDerivAt.hasMFDerivAt
      have h1 := ((he.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        ((AddCircle.hasMFDerivAt_coe_pi (p := (1 : ℝ)) (t • u)).comp t hlin)).mfderiv
      apply ContinuousLinearMap.ext; intro r
      have hr := congrArg (· r) h1
      let r' : ℝ := r
      change mfderiv 𝓘(ℝ) T γ t r =
        (mfderiv T T e (fun i ↦ ((t • u) i : AddCircle (1 : ℝ)))) (r' • ((1 : ℝ) • u)) at hr
      rw [one_smul] at hr
      let u₀ : TangentSpace T (0 : UnitAddTorus ι) := u
      have hr' : (mfderiv T T e (fun i ↦ ((t • u) i : AddCircle (1 : ℝ)))) (r' • u) =
          (mfderiv T T e 0) (r' • u₀) :=
        congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ L (r' • u)) (hmf_eq _)
      rw [hr, hr', map_smul, hu, smul_zero]; rfl
    have hγ_const : ∀ t : ℝ, γ t = 0 := fun t ↦ by
      have h0 := (hγ_smooth.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
        (I := 𝓘(ℝ)) (J := T) hγ_deriv t 0
      have hγ0 : γ 0 = 0 := by
        change e (fun i ↦ ((0 : ℝ) * u i : AddCircle (1 : ℝ))) = 0
        have hz : (fun i : ι ↦ ((0 : ℝ) * u i : AddCircle (1 : ℝ))) = 0 := by
          funext i; simp
        rw [hz, map_zero]
      exact h0.trans hγ0
    funext i; rw [Pi.zero_apply]; by_contra hui
    have hpi := e.injective ((hγ_const (2 * u i)⁻¹).trans (map_zero e).symm)
    have hci := congrFun hpi i
    rw [Pi.zero_apply] at hci
    have hhalf : ((2 * u i)⁻¹ * u i : ℝ) = 1 / 2 := by field_simp
    rw [hhalf] at hci
    have hnorm := AddCircle.norm_half_period_eq (p := (1 : ℝ))
    rw [hci, norm_zero, abs_one] at hnorm
    norm_num at hnorm
  have hbij0 : Bijective (mfderiv T T e 0) :=
    ⟨hinj0, LinearMap.injective_iff_surjective.mp hinj0⟩
  let Leq : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { Equiv.ofBijective (mfderiv T T e 0) hbij0 with
      map_add' := fun x y ↦ map_add (mfderiv T T e 0) x y
      map_smul' := fun c x ↦ map_smul (mfderiv T T e 0) c x }
  let L : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := Leq.toContinuousLinearEquiv
  have hloc : IsLocalDiffeomorph T T ∞ e :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq he (by simp) fun θ ↦ ⟨L, (hmf_eq θ).symm⟩
  have hinv := (hloc.isLocalDiffeomorphOn univ).contMDiffOn_invFunOn isOpen_univ e.injective.injOn
  rw [image_univ, e.surjective.range_eq] at hinv
  exact contMDiffOn_univ.mp <| hinv.congr fun y _ ↦ by
    have hy : e (e.symm y) = y := e.apply_symm_apply y
    exact (e.injective ((Function.invFunOn_eq (f := e) (s := univ)
      ⟨e.symm y, mem_univ _, hy⟩).trans hy.symm)).symm

section Uniqueness

variable {E H M κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [Fintype ι] [Fintype κ]
  {Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
  {hcomm : ∀ i j, (LieAlgebroid.tangent I M).bracket (Y i) (Y j) = 0}
  {hc : ∀ i, IsCompleteVectorField (Y i)}
  {F : M → κ → ℝ} {hF : ContMDiff I 𝓘(ℝ, κ → ℝ) ∞ F}
  {hdim : Fintype.card ι + Fintype.card κ = finrank ℝ E}
  {hFY : ∀ i y, mfderiv I 𝓘(ℝ, κ → ℝ) F y (Y i y) = 0}
  {s : (κ → ℝ) → M} {p : ι → (κ → ℝ) → ι → ℝ} {B : Set (κ → ℝ)} {hB : IsOpen B}
  {hs : ContMDiffOn 𝓘(ℝ, κ → ℝ) I ∞ s B} {hFs : ∀ c ∈ B, F (s c) = c}
  {hp : ∀ i, ContDiffOn ℝ ∞ (p i) B} {hli_p : ∀ c ∈ B, LinearIndependent ℝ fun i ↦ p i c}
  {hcl : ∀ c ∈ B,
    commutingFlowStabilizer hcomm hc (s c) = AddSubgroup.closure (range fun i ↦ p i c)}
  {hli_Y : ∀ c ∈ B, LinearIndependent ℝ fun i ↦ Y i (s c)}

/-- **Uniqueness of the Liouville torus action up to automorphisms of `UnitAddTorus ι`.**
On a preconnected base `B`, any smooth free `UnitAddTorus ι`-action `ρ` on `liouvilleTorusTarget`
preserving `F` and each `Y i` whose orbits equal the fibers in `liouvilleTorusTarget` differs from
`liouvilleTorusAction` by a smooth topological group automorphism
`e : UnitAddTorus ι ≃ₜ+ UnitAddTorus ι`. -/
theorem liouvilleTorusAction_unique (hBconn : IsPreconnected B)
    (ρ : AddAction (UnitAddTorus ι)
      (liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y))
    (hρ_smooth : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod I) I ∞
      (fun q : UnitAddTorus ι ×
          liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
        ρ.vadd q.1 q.2))
    (hρ_free : ∀ y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y,
      Injective fun θ : UnitAddTorus ι ↦ ρ.vadd θ y)
    (hρ_F : ∀ (θ : UnitAddTorus ι)
      (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y),
      F (ρ.vadd θ y : M) = F (y : M))
    (hρ_Y : ∀ (θ : UnitAddTorus ι) (i : ι)
      (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y),
      mfderiv I I (fun z : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y ↦
        ρ.vadd θ z) y (Y i (y : M)) = Y i (ρ.vadd θ y : M))
    (hρ_orbit : ∀ y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y,
      range (fun θ : UnitAddTorus ι ↦ (ρ.vadd θ y : M)) =
        (liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y : Set M) ∩
          F ⁻¹' {F (y : M)}) :
    ∃ e : UnitAddTorus ι ≃ₜ+ UnitAddTorus ι,
      ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ e ∧
      ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ e.symm ∧
      ∀ (θ : UnitAddTorus ι)
        (y : liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y),
        ρ.vadd θ y =
          (liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y).vadd
            (e θ) y := by
  classical
  let W := liouvilleTorusTarget hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  let ch := liouvilleTorusChart hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  let act := liouvilleTorusAction hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
  by_cases hBne : B.Nonempty
  · have hflow_W : ∀ (v : ι → ℝ) (y : W),
        ∃ y' : W, (y' : M) = (commutingFlowAction hcomm hc v).toMul (y : M) := fun v y ↦ by
      have hyB : F (y : M) ∈ B := by
        rw [← liouvilleTorusChart_symm_snd_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y y]
        exact (ch.symm y).2.2
      let b := basisOfPiSpaceOfLinearIndependent (hli_p (F (y : M)) hyB)
      refine ⟨act.vadd (fun j ↦ (b.repr v j : AddCircle (1 : ℝ))) y, ?_⟩
      rw [liouvilleTorusAction_vadd_coe_pi]
      have hsum : ∑ i, b.repr v i • p i (F (y : M)) = v := by
        simpa only [b, coe_basisOfPiSpaceOfLinearIndependent] using b.sum_repr v
      rw [hsum]
    have hcomm_Y : ∀ (θ : UnitAddTorus ι) (i : ι) (t : ℝ) (y : W) (y' : W),
        (y' : M) = globalFlow (Y i) ((Y i).contMDiff.of_le (by simp)) (hc i) t (y : M) →
        (ρ.vadd θ y' : M) =
          globalFlow (Y i) ((Y i).contMDiff.of_le (by simp)) (hc i) t (ρ.vadd θ y : M) := by
      intro θ i t y y' hy'
      have hY1 : ContMDiff I I.tangent 1 (fun x : M ↦ (⟨x, Y i x⟩ : TangentBundle I M)) :=
        (Y i).contMDiff.of_le (by simp)
      have hyB : F (y : M) ∈ B := by
        rw [← liouvilleTorusChart_symm_snd_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y y]
        exact (ch.symm y).2.2
      let b := basisOfPiSpaceOfLinearIndependent (hli_p (F (y : M)) hyB)
      let w0 : ι → ℝ := fun j ↦ b.repr (Pi.single i 1) j
      let γW : ℝ → W := fun s ↦ act.vadd (fun j ↦ ((s * w0 j : ℝ) : AddCircle (1 : ℝ))) y
      have hγW_coe : ∀ s : ℝ, (γW s : M) = globalFlow (Y i) hY1 (hc i) s (y : M) := by
        intro s
        rw [liouvilleTorusAction_vadd_coe_pi]
        have hsum : ∑ j, (s * w0 j) • p j (F (y : M)) = Pi.single i s := by
          have h1 : ∑ j, w0 j • p j (F (y : M)) = Pi.single i 1 := by
            simpa only [b, w0, coe_basisOfPiSpaceOfLinearIndependent] using
              b.sum_repr (Pi.single i 1)
          calc ∑ j, (s * w0 j) • p j (F (y : M))
              = s • ∑ j, w0 j • p j (F (y : M)) := by
                rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ mul_smul ..
            _ = s • Pi.single i 1 := by rw [h1]
            _ = Pi.single i s := by ext k; by_cases hk : k = i <;> simp [hk]
        rw [hsum, commutingFlowAction_single_apply]
      have hγW_smooth : ContMDiff 𝓘(ℝ) I ∞ γW :=
        (contMDiff_liouvilleTorusAction_orbit hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
          y).comp (contMDiff_coe_unitAddTorus.comp (contMDiff_id.smul contMDiff_const))
      have hρ_vadd_smooth : ContMDiff I I ∞ (fun z : W ↦ ρ.vadd θ z) :=
        hρ_smooth.comp (contMDiff_const.prodMk contMDiff_id)
      let η : ℝ → M := fun s ↦ (ρ.vadd θ (γW s) : M)
      have hη_ic : IsMIntegralCurve η (Y i) := fun s ↦ by
        have hγ_ic : HasMFDerivAt 𝓘(ℝ) I (Subtype.val ∘ γW) s
            ((1 : ℝ →L[ℝ] ℝ).smulRight (Y i (γW s : M))) := by
          have h := (TauCeti.isMIntegralCurve_globalFlow (v := Y i) (hv := hY1)
            (hcomplete := hc i) (y : M)) s
          have hfun : (Subtype.val ∘ γW) =
              fun r ↦ globalFlow (Y i) hY1 (hc i) r (y : M) := funext hγW_coe
          rw [hfun, hγW_coe s]; exact h
        have hγW_d : mfderiv 𝓘(ℝ) I γW s (1 : ℝ) = Y i (γW s : M) := by
          let one : TangentSpace 𝓘(ℝ) s := (1 : ℝ)
          have hsub :=
            TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ)) (I := I)
              (U := W) (f := γW) (x := s) one
          exact hsub.symm.trans (by rw [hγ_ic.mfderiv]; exact one_smul ℝ _)
        have hη_d : HasMFDerivAt 𝓘(ℝ) I η s
            ((mfderiv I I (fun z : W ↦ ρ.vadd θ z) (γW s)).comp (mfderiv 𝓘(ℝ) I γW s)) := by
          have hcomp := (hρ_vadd_smooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
            (hγW_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
          have hsv : HasMFDerivAt I I (Subtype.val : W → M) (ρ.vadd θ (γW s))
              (ContinuousLinearMap.id ℝ E) := by
            have hd :=
              (contMDiff_subtype_val (I := I) (M := M) (n := ∞) (U := W)).mdifferentiableAt
                (x := ρ.vadd θ (γW s)) (by simp)
            have hmf : mfderiv I I (Subtype.val : W → M) (ρ.vadd θ (γW s)) =
                ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext fun v ↦ by
              have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
                (J := I) (I := I) (U := W) (f := (id : M → M)) (x := ρ.vadd θ (γW s)) v
              change mfderiv I I (id ∘ Subtype.val) (ρ.vadd θ (γW s)) v = v
              rw [h1, mfderiv_id]; rfl
            exact hmf ▸ hd.hasMFDerivAt
          exact (hsv.comp s hcomp).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ rfl)
        refine hη_d.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
        let r' : ℝ := r
        let one : TangentSpace 𝓘(ℝ) s := (1 : ℝ)
        have hr1 : r = r' • one := (mul_one r').symm
        change (mfderiv I I (fun z : W ↦ ρ.vadd θ z) (γW s)) (mfderiv 𝓘(ℝ) I γW s r) =
          r' • Y i (ρ.vadd θ (γW s) : M)
        rw [hr1, map_smul, map_smul, hγW_d, hρ_Y θ i (γW s)]
        rfl
      have hη0 : η 0 = (ρ.vadd θ y : M) := by
        dsimp only [η]; congr 2
        refine Subtype.ext ((hγW_coe 0).trans ?_)
        rw [← commutingFlowAction_single_apply hcomm hc i 0 (y : M), Pi.single_zero,
          commutingFlowAction_zero_apply]
      have hyt : γW t = y' := Subtype.ext ((hγW_coe t).trans hy'.symm)
      rw [← hyt]
      exact (hη0 ▸ TauCeti.globalFlow_eq_of_isMIntegralCurve (hv := hY1)
        (hcomplete := hc i) hη_ic t).symm
    have hcomm_act : ∀ (θ φ : UnitAddTorus ι) (y : W),
        ρ.vadd θ (act.vadd φ y) = act.vadd φ (ρ.vadd θ y) := by
      intro θ φ y
      obtain ⟨w, rfl⟩ : ∃ w : ι → ℝ, (fun j ↦ (w j : AddCircle (1 : ℝ))) = φ :=
        ⟨fun j ↦ (QuotientAddGroup.mk_surjective (φ j)).choose,
          funext fun j ↦ (QuotientAddGroup.mk_surjective (φ j)).choose_spec⟩
      have hcomm_flow : ∀ (s : Finset ι) (v : ι → ℝ) (z z' : W),
          (z' : M) = (commutingFlowAction hcomm hc (∑ i ∈ s, Pi.single i (v i))).toMul (z : M) →
          (ρ.vadd θ z' : M) =
            (commutingFlowAction hcomm hc (∑ i ∈ s, Pi.single i (v i))).toMul (ρ.vadd θ z : M) := by
        intro s; induction s using Finset.induction with
        | empty =>
          intro v z z' hz'
          rw [Finset.sum_empty, commutingFlowAction_zero_apply] at hz' ⊢
          rw [Subtype.ext hz']
        | @insert a s ha ih =>
          intro v z z' hz'
          rw [Finset.sum_insert ha, commutingFlowAction_add_apply] at hz' ⊢
          obtain ⟨z1, hz1⟩ := hflow_W (∑ i ∈ s, Pi.single i (v i)) z
          rw [← hz1, commutingFlowAction_single_apply] at hz'
          rw [hcomm_Y θ a (v a) z1 z' hz', ih v z z1 hz1, commutingFlowAction_single_apply]
      apply Subtype.ext
      have h1 := liouvilleTorusAction_vadd_coe_pi hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
        w y
      have h2 := liouvilleTorusAction_vadd_coe_pi hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y
        w (ρ.vadd θ y)
      rw [hρ_F θ y] at h2
      set v := ∑ j, w j • p j (F (y : M))
      have hv_sum : (∑ i : ι, Pi.single i (v i)) = v := by
        ext k; simp [Finset.sum_apply]
      rw [← hv_sum] at h1 h2
      exact (hcomm_flow Finset.univ v y _ h1).trans h2.symm
    let ψ : UnitAddTorus ι → (⟨B, hB⟩ : Opens (κ → ℝ)) → UnitAddTorus ι :=
      fun θ c ↦ (ch.symm (ρ.vadd θ (ch (0, c)))).1
    have hρ_chart : ∀ (θ φ : UnitAddTorus ι) (c : (⟨B, hB⟩ : Opens (κ → ℝ))),
        ρ.vadd θ (ch (φ, c)) = ch (ψ θ c + φ, c) := fun θ φ c ↦ by
      have h0 : ρ.vadd θ (ch (0, c)) = ch (ψ θ c, c) := by
        have hc_eq : (ch.symm (ρ.vadd θ (ch (0, c)))).2 = c := Subtype.ext <| by
          rw [liouvilleTorusChart_symm_snd_coe, hρ_F,
            apply_liouvilleTorusChart_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y 0 c]
        conv_lhs => rw [← ch.apply_symm_apply (ρ.vadd θ (ch (0, c)))]
        exact congrArg ch (Prod.ext rfl hc_eq)
      calc ρ.vadd θ (ch (φ, c))
          = ρ.vadd θ (act.vadd φ (ch (0, c))) := by
            rw [liouvilleTorusAction_vadd_chart, add_zero]
        _ = act.vadd φ (ρ.vadd θ (ch (0, c))) := hcomm_act θ φ _
        _ = act.vadd φ (ch (ψ θ c, c)) := by rw [h0]
        _ = ch (φ + ψ θ c, c) := liouvilleTorusAction_vadd_chart ..
        _ = ch (ψ θ c + φ, c) := by rw [add_comm]
    have hψ_add : ∀ (c : (⟨B, hB⟩ : Opens (κ → ℝ))) (θ₁ θ₂ : UnitAddTorus ι),
        ψ (θ₁ + θ₂) c = ψ θ₁ c + ψ θ₂ c := fun c θ₁ θ₂ ↦ by
      have h := ρ.add_vadd θ₁ θ₂ (ch (0, c))
      change ρ.vadd (θ₁ + θ₂) (ch (0, c)) = ρ.vadd θ₁ (ρ.vadd θ₂ (ch (0, c))) at h
      rw [hρ_chart, hρ_chart, hρ_chart, add_zero, add_zero] at h
      exact congrArg Prod.fst (ch.injective h)
    have hψ_zero : ∀ c : (⟨B, hB⟩ : Opens (κ → ℝ)), ψ 0 c = 0 := fun c ↦ by
      have h := ρ.zero_vadd (ch (0, c))
      change ρ.vadd 0 (ch (0, c)) = ch (0, c) at h
      rw [hρ_chart, add_zero] at h
      exact congrArg Prod.fst (ch.injective h)
    have hψ_cont : Continuous (fun q : UnitAddTorus ι × (⟨B, hB⟩ : Opens (κ → ℝ)) ↦ ψ q.1 q.2) := by
      have hsm : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ))
          (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞
          (fun q : UnitAddTorus ι × (⟨B, hB⟩ : Opens (κ → ℝ)) ↦ ψ q.1 q.2) :=
        contMDiff_fst.comp (ch.symm.contMDiff.comp
          (hρ_smooth.comp (contMDiff_fst.prodMk (ch.contMDiff.comp
            (contMDiff_const.prodMk contMDiff_snd)))))
      exact hsm.continuous
    have hψ_const : ∀ (c₁ c₂ : (⟨B, hB⟩ : Opens (κ → ℝ))) (θ : UnitAddTorus ι),
        ψ θ c₁ = ψ θ c₂ := by
      have hopen : ∀ c₀ : (⟨B, hB⟩ : Opens (κ → ℝ)),
          IsOpen {c : (⟨B, hB⟩ : Opens (κ → ℝ)) | ∀ θ : UnitAddTorus ι, ψ θ c = ψ θ c₀} := by
        intro c₀
        rw [isOpen_iff_mem_nhds]
        intro c₁ hc₁
        have hopen_n : IsOpen {q : UnitAddTorus ι × (⟨B, hB⟩ : Opens (κ → ℝ)) |
            ∀ i : ι, ‖ψ q.1 q.2 i - ψ q.1 c₁ i‖ < 1 / 4} := by
          have heq : {q : UnitAddTorus ι × (⟨B, hB⟩ : Opens (κ → ℝ)) |
              ∀ i : ι, ‖ψ q.1 q.2 i - ψ q.1 c₁ i‖ < 1 / 4} =
              ⋂ i ∈ (Finset.univ : Finset ι),
                {q | ‖ψ q.1 q.2 i - ψ q.1 c₁ i‖ < (1 / 4 : ℝ)} := by
            ext q; simp
          rw [heq]
          exact isOpen_biInter_finset fun i _ ↦
            isOpen_lt (((continuous_apply i).comp hψ_cont).sub
              ((continuous_apply i).comp (hψ_cont.comp (continuous_fst.prodMk continuous_const)))
              |>.norm) continuous_const
        have hsub : (univ : Set (UnitAddTorus ι)) ×ˢ ({c₁} : Set (⟨B, hB⟩ : Opens (κ → ℝ))) ⊆
            {q | ∀ i : ι, ‖ψ q.1 q.2 i - ψ q.1 c₁ i‖ < 1 / 4} := by
          rintro ⟨θ, c⟩ ⟨_, rfl⟩ i; simp
        obtain ⟨U, V, _, hVopen, hUuniv, hc₁V, hVsub⟩ :=
          generalized_tube_lemma isCompact_univ isCompact_singleton hopen_n hsub
        refine Filter.mem_of_superset (hVopen.mem_nhds (hc₁V rfl)) fun c hcV θ ↦ ?_
        rw [← hc₁ θ]; funext i; rw [← sub_eq_zero]
        refine addCircle_eq_zero_of_forall_nsmul_norm_lt fun n ↦ ?_
        have hns : n • (ψ θ c i - ψ θ c₁ i) = ψ (n • θ) c i - ψ (n • θ) c₁ i := by
          let f : UnitAddTorus ι →+ UnitAddTorus ι :=
            { toFun := fun t ↦ ψ t c, map_zero' := hψ_zero c, map_add' := hψ_add c }
          let g : UnitAddTorus ι →+ UnitAddTorus ι :=
            { toFun := fun t ↦ ψ t c₁, map_zero' := hψ_zero c₁, map_add' := hψ_add c₁ }
          have hf : n • f θ = f (n • θ) := (map_nsmul f n θ).symm
          have hg : n • g θ = g (n • θ) := (map_nsmul g n θ).symm
          rw [smul_sub, show n • ψ θ c i = (n • f θ) i from rfl,
            show n • ψ θ c₁ i = (n • g θ) i from rfl, hf, hg]; rfl
        rw [hns]
        exact hVsub (show (n • θ, c) ∈ U ×ˢ V from ⟨hUuniv (mem_univ (n • θ)), hcV⟩) i
      have : PreconnectedSpace (⟨B, hB⟩ : Opens (κ → ℝ)) :=
        Subtype.preconnectedSpace (s := (⟨B, hB⟩ : Opens (κ → ℝ)).1) hBconn
      intro c₁ c₂
      let S := {c : (⟨B, hB⟩ : Opens (κ → ℝ)) | ∀ θ, ψ θ c = ψ θ c₁}
      have hS_open : IsOpen S := hopen c₁
      have hS_closed : IsClosed S := by
        rw [← isOpen_compl_iff]
        have hcomp : Sᶜ = ⋃ c ∈ Sᶜ, {d : (⟨B, hB⟩ : Opens (κ → ℝ)) | ∀ θ, ψ θ d = ψ θ c} := by
          ext d; constructor
          · intro hd; exact mem_biUnion hd fun _ ↦ rfl
          · intro hd hds; obtain ⟨c, hc, hdc⟩ := mem_iUnion₂.mp hd
            exact hc fun θ ↦ (hdc θ).symm.trans (hds θ)
        rw [hcomp]
        exact isOpen_biUnion fun c _ ↦ hopen c
      have hS_univ : S = univ :=
        (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
          (Set.nonempty_iff_ne_empty.mp ⟨c₁, fun _ ↦ rfl⟩)
      have hc₂S : c₂ ∈ S := hS_univ.symm ▸ mem_univ c₂
      exact fun θ ↦ (hc₂S θ).symm
    obtain ⟨c₀_val, hc₀_mem⟩ := hBne
    let c₀ : (⟨B, hB⟩ : Opens (κ → ℝ)) := ⟨c₀_val, hc₀_mem⟩
    have hψ_inj : Injective (fun θ : UnitAddTorus ι ↦ ψ θ c₀) := fun θ₁ θ₂ h ↦ by
      dsimp only at h
      exact hρ_free (ch (0, c₀)) (by dsimp only; rw [hρ_chart, hρ_chart, h])
    have hψ_surj : Surjective (fun θ : UnitAddTorus ι ↦ ψ θ c₀) := fun φ ↦ by
      have hmem : (ch (φ, c₀) : M) ∈ (W : Set M) ∩ F ⁻¹' {F (ch (0, c₀) : M)} := by
        refine ⟨(ch (φ, c₀)).2, ?_⟩
        rw [mem_preimage, mem_singleton_iff,
          apply_liouvilleTorusChart_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y φ c₀,
          apply_liouvilleTorusChart_coe hcomm hc hF hdim hFY hB hs hFs hp hli_p hcl hli_Y 0 c₀]
      rw [← hρ_orbit (ch (0, c₀))] at hmem
      obtain ⟨θ, hθ⟩ := hmem
      refine ⟨θ, ?_⟩
      have h1 : ρ.vadd θ (ch (0, c₀)) = ch (φ, c₀) := Subtype.ext hθ
      rw [hρ_chart, add_zero] at h1
      exact congrArg Prod.fst (ch.injective h1)
    let fHom : UnitAddTorus ι →+ UnitAddTorus ι :=
      { toFun := fun θ ↦ ψ θ c₀
        map_zero' := hψ_zero c₀
        map_add' := hψ_add c₀ }
    let eHom : UnitAddTorus ι ≃+ UnitAddTorus ι := AddEquiv.ofBijective fHom ⟨hψ_inj, hψ_surj⟩
    have he_cont : Continuous eHom := hψ_cont.comp (continuous_id.prodMk continuous_const)
    let eTop : UnitAddTorus ι ≃ₜ+ UnitAddTorus ι :=
      { eHom with
        continuous_toFun := he_cont
        continuous_invFun :=
          (he_cont.homeoOfEquivCompactToT2 (f := eHom.toEquiv)).continuous_invFun }
    have he_smooth : ContMDiff (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ eTop :=
      contMDiff_fst.comp (ch.symm.contMDiff.comp
        (hρ_smooth.comp (contMDiff_id.prodMk contMDiff_const)))
    refine ⟨eTop, he_smooth, contMDiff_symm_of_bijective_addMonoidHom eTop he_smooth, fun θ y ↦ ?_⟩
    obtain ⟨⟨φ, c⟩, rfl⟩ := ch.surjective y
    change ρ.vadd θ (ch (φ, c)) = act.vadd (eTop θ) (ch (φ, c))
    rw [hρ_chart, hψ_const c c₀ θ, liouvilleTorusAction_vadd_chart]
    rfl
  · refine ⟨ContinuousAddEquiv.refl (UnitAddTorus ι), contMDiff_id, contMDiff_id, fun θ y ↦ ?_⟩
    exact False.elim (hBne ⟨(ch.symm y).2.1, (ch.symm y).2.2⟩)

end Uniqueness

end Manifold
