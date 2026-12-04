/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.FloerHomology.MorseArc
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import PaperLib.KnotTheory.FloerHomology.MorseOrbit
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorField.ModelChart

/-!
# Tubular Cancellation Neighborhood Along a Connecting Morse Arc

Given the connecting arc `α : [a₀, b₀] → S` from `MorseArc.exists_connecting_arc` joining an
index-`0` minimum `m₁` to an index-`1` saddle `q` and continuing past `q` below `f₁ m₁`, this
module constructs a transverse smooth vector field `N` along `α` lying in `ker(df₁)`, builds the
tubular map `Φ₀(x, y) = globalFlow N y (α x)`, applies a quadratic horizontal shear
`(x, y) ↦ (x + C · g'(x) · y², y)` so that `∂_y²(f₁ ∘ Φ) ≥ 1/2` on a compact rectangle
`[a', b'] × [-r', r']`, and packages `Φ` as a `PartialDiffeomorph` avoiding all other critical
points of `f₁`.
-/

open Bundle Function Metric Module Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: 1D kernel proportionality and local Hamiltonian kernel fields -/

private lemma continuousAt_mfderiv_chart_apply {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] {c : OpenPartialHomeomorph S E2}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S)
    {Z : (x : S) → TangentSpace (𝓡 2) x}
    (hZ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 2) S)))
    {x : S} (hx : x ∈ c.source) :
    ContinuousAt (fun y : S => (mfderiv (𝓡 2) (𝓡 2) c y (Z y) : E2)) x := by
  let g : E2 → E2 := fun z => mfderiv (𝓡 2) (𝓡 2) c (c.symm z) (Z (c.symm z))
  have hcs_tgt : c x ∈ c.target := c.map_source hx
  have hsymm_cd : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm (c x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc (c x) hcs_tgt).contMDiffAt
      (c.open_target.mem_nhds hcs_tgt)
  have hc_cd : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c x := contMDiffAt_of_mem_maximalAtlas hc hx
  have htr : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun z => tangentMap (𝓡 2) (𝓡 2) c ⟨c.symm z, Z (c.symm z)⟩) (c x) := by
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
        (fun y => tangentMap (𝓡 2) (𝓡 2) c ⟨y, Z y⟩) (c.symm (c x)) := by
      rw [c.left_inv hx]
      exact (hc_cd.contMDiffAt_tangentMap (by simp)).comp x hZ.contMDiffAt
    exact h1.comp (c x) hsymm_cd
  have htr' : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun z => (⟨z, g z⟩ : TangentBundle (𝓡 2) E2)) (c x) := by
    refine htr.congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds hcs_tgt] with z hz
    exact Bundle.TotalSpace.ext (c.right_inv hz).symm (heq_of_eq rfl)
  have hg_cont : ContinuousAt g (c x) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.1 htr').continuousAt
  have hcomp : ContinuousAt (g ∘ c) x := hg_cont.comp hc_cd.continuousAt
  refine hcomp.congr ?_
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  change mfderiv (𝓡 2) (𝓡 2) c (c.symm (c y)) (Z (c.symm (c y))) =
    mfderiv (𝓡 2) (𝓡 2) c y (Z y)
  rw [c.left_inv hy]

private lemma mfderiv_chart_symm_apply {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {c : OpenPartialHomeomorph S E2}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S) {q : E2} (hq : q ∈ c.target)
    {v : E2} {w : TangentSpace (𝓡 2) (c.symm q)}
    (h : mfderiv (𝓡 2) (𝓡 2) c (c.symm q) w = v) :
    mfderiv (𝓡 2) (𝓡 2) c.symm q v = w := by
  have hsrc : c.symm q ∈ c.source := c.map_target hq
  have hcd_symm : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm q :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hc q hq).contMDiffAt
      (c.open_target.mem_nhds hq)).mdifferentiableAt (by simp)
  have hcd_c : MDifferentiableAt (𝓡 2) (𝓡 2) c (c.symm q) :=
    (contMDiffAt_of_mem_maximalAtlas hc hsrc).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt (𝓡 2) (𝓡 2) (c ∘ c.symm) q
      ((mfderiv (𝓡 2) (𝓡 2) c (c.symm q)).comp (mfderiv (𝓡 2) (𝓡 2) c.symm q)) :=
    hcd_c.hasMFDerivAt.comp q hcd_symm.hasMFDerivAt
  have hev : c ∘ c.symm =ᶠ[𝓝 q] id := by
    filter_upwards [c.open_target.mem_nhds hq] with z hz
    exact c.right_inv hz
  have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) (c ∘ c.symm) q (ContinuousLinearMap.id ℝ E2) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id q).congr_of_eventuallyEq hev)
  have hcomp_id := h1.mfderiv.symm.trans h2.mfderiv
  have happ : mfderiv (𝓡 2) (𝓡 2) c (c.symm q) (mfderiv (𝓡 2) (𝓡 2) c.symm q v) = v :=
    congrArg (fun L => L v) hcomp_id
  obtain ⟨e, he⟩ := isInvertible_mfderiv_chart
    (IsManifold.maximalAtlas_subset_of_le (by simp) hc) hsrc
  have h_eq : mfderiv (𝓡 2) (𝓡 2) c (c.symm q) (mfderiv (𝓡 2) (𝓡 2) c.symm q v) =
      mfderiv (𝓡 2) (𝓡 2) c (c.symm q) w := happ.trans h.symm
  rw [← he] at h_eq
  exact e.injective h_eq

private lemma exists_smul_eq_of_ker_ne_zero {x : Type} [TopologicalSpace x]
    [ChartedSpace E2 x] {p : x} (L : TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (hL : L ≠ 0) {u v : TangentSpace (𝓡 2) p} (hu0 : L u = 0) (hv0 : L v = 0) (hu : u ≠ 0) :
    ∃ c : ℝ, v = c • u := by
  let e0 : E2 := WithLp.toLp 2 ![1, 0]
  let e1 : E2 := WithLp.toLp 2 ![0, 1]
  let u' : E2 := u
  let v' : E2 := v
  let L' : E2 →L[ℝ] ℝ := L
  have hdecomp : ∀ w : E2, w = w 0 • e0 + w 1 • e1 := fun w => by
    ext i; fin_cases i <;> simp [e0, e1]
  have hLw : ∀ w : E2, L' w = w 0 * L' e0 + w 1 * L' e1 := fun w => by
    conv_lhs => rw [hdecomp w]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have huL : u' 0 * L' e0 + u' 1 * L' e1 = 0 := by rw [← hLw u']; exact hu0
  have hvL : v' 0 * L' e0 + v' 1 * L' e1 = 0 := by rw [← hLw v']; exact hv0
  have hne_or : L' e0 ≠ 0 ∨ L' e1 ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hL (ContinuousLinearMap.ext fun w => by
      change L' w = 0; rw [hLw w, hboth.1, hboth.2]; ring)
  rcases hne_or with h0 | h1
  · have hu1 : u' 1 ≠ 0 := by
      intro hz
      have hu0' : u' 0 = 0 := by
        rw [hz, zero_mul, add_zero] at huL; exact (mul_eq_zero.1 huL).resolve_right h0
      exact hu (show u' = 0 by ext i; fin_cases i <;> [exact hu0'; exact hz])
    refine ⟨v' 1 / u' 1, ?_⟩
    change v' = (v' 1 / u' 1) • u'
    ext i; fin_cases i
    · change v' 0 = (v' 1 / u' 1) * u' 0
      have h1' : u' 0 = -(u' 1 * L' e1) / L' e0 := by rw [eq_div_iff h0]; linarith
      have h2' : v' 0 = -(v' 1 * L' e1) / L' e0 := by rw [eq_div_iff h0]; linarith
      rw [h1', h2']; field_simp
    · change v' 1 = (v' 1 / u' 1) * u' 1; field_simp
  · have hu0' : u' 0 ≠ 0 := by
      intro hz
      have hu1' : u' 1 = 0 := by
        rw [hz, zero_mul, zero_add] at huL; exact (mul_eq_zero.1 huL).resolve_right h1
      exact hu (show u' = 0 by ext i; fin_cases i <;> [exact hz; exact hu1'])
    refine ⟨v' 0 / u' 0, ?_⟩
    change v' = (v' 0 / u' 0) • u'
    ext i; fin_cases i
    · change v' 0 = (v' 0 / u' 0) * u' 0; field_simp
    · change v' 1 = (v' 0 / u' 0) * u' 1
      have h1' : u' 1 = -(u' 0 * L' e0) / L' e1 := by rw [eq_div_iff h1]; linarith
      have h2' : v' 1 = -(v' 0 * L' e0) / L' e1 := by rw [eq_div_iff h1]; linarith
      rw [h1', h2']; field_simp

private lemma exists_local_kernel_field {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {f₁ : S → ℝ} (hf₁ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f₁)
    {p : S} (hp : mfderiv (𝓡 2) 𝓘(ℝ) f₁ p ≠ 0) :
    ∃ W : (x : S) → TangentSpace (𝓡 2) x,
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) ∧
      (∀ x, mvfderiv (𝓡 2) f₁ x (W x) = 0) ∧ W p ≠ 0 := by
  classical
  let c := chartAt E2 p
  let h : E2 → ℝ := f₁ ∘ c.symm
  let e0 : E2 := WithLp.toLp 2 ![1, 0]
  let e1 : E2 := WithLp.toLp 2 ![0, 1]
  let H_E : E2 → E2 := fun z => (-(fderiv ℝ h z e1)) • e0 + (fderiv ℝ h z e0) • e1
  have hh_cd : ContDiffOn ℝ ∞ h c.target := contDiffOn_comp_chartAt_symm hf₁ p
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ h) c.target :=
    hh_cd.fderiv_of_isOpen c.open_target (by simp)
  have hH_cd : ContDiffOn ℝ ∞ H_E c.target := by
    have hc0 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ h z e0) c.target :=
      hfd_cd.clm_apply contDiffOn_const
    have hc1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ h z e1) c.target :=
      hfd_cd.clm_apply contDiffOn_const
    exact (hc1.neg.smul contDiffOn_const).add (hc0.smul contDiffOn_const)
  obtain ⟨ρ, hρ_cd, hρ_one, _, hρ_supp, _⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset (𝓡 2) c.open_source
      (singleton_subset_iff.2 (mem_chart_source E2 p))
  have hρp : ρ p = 1 := by
    have h := eventually_nhdsSet_iff_forall.1 hρ_one p rfl
    exact h.self_of_nhds
  let H_vf : (z : E2) → TangentSpace (𝓡 2) z := fun z => H_E z
  let W : (x : S) → TangentSpace (𝓡 2) x := fun x =>
    if x ∈ c.source then ρ x • VectorField.mpullback (𝓡 2) (𝓡 2) c H_vf x else 0
  have hW_cd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) := by
    intro x
    by_cases hx : x ∈ c.source
    · have hpb : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
          (fun y => (⟨y, ρ y • VectorField.mpullback (𝓡 2) (𝓡 2) c H_vf y⟩ :
            TangentBundle (𝓡 2) S)) x :=
        hρ_cd.contMDiffAt.smul_section
          ((contMDiffOn_mpullback (IsManifold.chart_mem_maximalAtlas p) hH_cd x hx).contMDiffAt
            (c.open_source.mem_nhds hx))
      refine hpb.congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      simp [W, hy]
    · have hxt : x ∉ tsupport ρ := fun ht => hx (hρ_supp ht)
      have h0 : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
          (fun y => (⟨y, (0 : TangentSpace (𝓡 2) y)⟩ : TangentBundle (𝓡 2) S)) x :=
        (Bundle.contMDiff_zeroSection
          (IB := 𝓡 2) (F := E2) (E := TangentSpace (𝓡 2))).contMDiffAt
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hxt] with y hy
      have hρ0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [W, hρ0]
  have hW_ker : ∀ x, mvfderiv (𝓡 2) f₁ x (W x) = 0 := by
    intro x
    dsimp only [W]
    split_ifs with hx
    · rw [map_smul, smul_eq_mul,
        mvfderiv_mpullback_apply (IsManifold.chart_mem_maximalAtlas p) (eqOn_comp_chartAt_symm p)
          H_vf hx]
      change ρ x * (fderiv ℝ h (c x)) (( -(fderiv ℝ h (c x) e1)) • e0 + (fderiv ℝ h (c x) e0) • e1)
        = 0
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    · exact map_zero _
  have hWp : W p ≠ 0 := by
    intro h0
    have hmem : p ∈ c.source := mem_chart_source E2 p
    have hmf := congrArg (mfderiv (𝓡 2) (𝓡 2) c p) h0
    simp only [W, hmem, ↓reduceIte, hρp, one_smul, map_zero] at hmf
    rw [mfderiv_mpullback_apply (IsManifold.chart_mem_maximalAtlas p) H_vf hmem] at hmf
    have h0e : H_E (c p) = 0 := hmf
    have hc0 : fderiv ℝ h (c p) e0 = 0 := by
      have := congrArg (fun z : E2 => z 1) h0e
      change -(fderiv ℝ h (c p) e1) * 0 + fderiv ℝ h (c p) e0 * 1 = 0 at this
      linarith
    have hc1 : fderiv ℝ h (c p) e1 = 0 := by
      have := congrArg (fun z : E2 => z 0) h0e
      change -(fderiv ℝ h (c p) e1) * 1 + fderiv ℝ h (c p) e0 * 0 = 0 at this
      linarith
    have hf0 : fderiv ℝ h (c p) = 0 := by
      ext w
      have hdw : w = w 0 • e0 + w 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1]
      conv_lhs => rw [hdw]
      rw [map_add, map_smul, map_smul, hc0, hc1]; simp
    exact hp ((mfderiv_eq_zero_iff_of_eqOn (IsManifold.chart_mem_maximalAtlas p)
      (eqOn_comp_chartAt_symm p) hmem).2 hf0)
  exact ⟨W, hW_cd, hW_ker, hWp⟩

/-! ### Section 2: Gluing kernel fields along an injective arc -/

private lemma glue_kernel_fields {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {f₁ : S → ℝ} {α : ℝ → S}
    {a m_lo m m_hi b : ℝ} (ha : a ≤ m_lo) (hlo : m_lo < m) (hhi : m < m_hi) (hb : m_hi ≤ b)
    (hα_cont : Continuous α) (hα_inj : InjOn α (Icc a b))
    (hreg_m : mfderiv (𝓡 2) 𝓘(ℝ) f₁ (α m) ≠ 0)
    {W₁ W₂ : (x : S) → TangentSpace (𝓡 2) x}
    (hW₁_cd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, W₁ x⟩ : TangentBundle (𝓡 2) S)))
    (hW₂_cd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, W₂ x⟩ : TangentBundle (𝓡 2) S)))
    (hW₁ : ∀ t ∈ Icc a m_hi, mvfderiv (𝓡 2) f₁ (α t) (W₁ (α t)) = 0 ∧ W₁ (α t) ≠ 0)
    (hW₂ : ∀ t ∈ Icc m_lo b, mvfderiv (𝓡 2) f₁ (α t) (W₂ (α t)) = 0 ∧ W₂ (α t) ≠ 0) :
    ∃ (σ : ℝ) (W : (x : S) → TangentSpace (𝓡 2) x),
      (σ = 1 ∨ σ = -1) ∧
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) ∧
      (∃ U₁, IsOpen U₁ ∧ α '' Icc a m_lo ⊆ U₁ ∧ ∀ x ∈ U₁, W x = W₁ x) ∧
      (∃ U₂, IsOpen U₂ ∧ α '' Icc m_hi b ⊆ U₂ ∧ ∀ x ∈ U₂, W x = σ • W₂ x) ∧
      ∀ t ∈ Icc a b, mvfderiv (𝓡 2) f₁ (α t) (W (α t)) = 0 ∧ W (α t) ≠ 0 := by
  have hm_1 : m ∈ Icc a m_hi := ⟨by linarith, hhi.le⟩
  have hm_2 : m ∈ Icc m_lo b := ⟨hlo.le, by linarith⟩
  obtain ⟨c_rat, hc_eq⟩ := exists_smul_eq_of_ker_ne_zero (mfderiv (𝓡 2) 𝓘(ℝ) f₁ (α m)) hreg_m
    (hW₁ m hm_1).1 (hW₂ m hm_2).1 (hW₁ m hm_1).2
  have hc_ne : c_rat ≠ 0 := fun hz => (hW₂ m hm_2).2 (by rw [hc_eq, hz, zero_smul])
  let σ : ℝ := if 0 < c_rat then 1 else -1
  have hσ_pm : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσc_pos : 0 < σ * c_rat := by
    dsimp only [σ]
    split_ifs with hpos
    · linarith
    · have hneg : c_rat < 0 := lt_of_le_of_ne (not_lt.1 hpos) hc_ne
      nlinarith
  let W₂' : (x : S) → TangentSpace (𝓡 2) x := fun x => σ • W₂ x
  have hW₂'_cd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x => (⟨x, W₂' x⟩ : TangentBundle (𝓡 2) S)) :=
    contMDiff_const.smul_section hW₂_cd
  let ch := chartAt E2 (α m)
  have hch_src : α m ∈ ch.source := mem_chart_source E2 (α m)
  let u₁ : ℝ → E2 := fun t => mfderiv (𝓡 2) (𝓡 2) ch (α t) (W₁ (α t))
  let u₂ : ℝ → E2 := fun t => mfderiv (𝓡 2) (𝓡 2) ch (α t) (W₂' (α t))
  have hu₁m_ne : u₁ m ≠ 0 := fun h0 => (hW₁ m hm_1).2 <| by
    have h0' : mfderiv (𝓡 2) (𝓡 2) ch (α m) (W₁ (α m)) = 0 := h0
    obtain ⟨e, he⟩ := isInvertible_mfderiv_chart
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := 1) (α m)) hch_src
    rw [← he] at h0'
    exact e.injective (h0'.trans (map_zero e).symm)
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, u₁ m j ≠ 0 := by
    by_contra hno; push Not at hno
    exact hu₁m_ne (by ext i; exact hno i)
  have hu₂m_eq : u₂ m = (σ * c_rat) • u₁ m := by
    dsimp only [u₂, u₁, W₂']
    rw [hc_eq, smul_smul, ContinuousLinearMap.map_smul]
    rfl
  have hprod_pos : 0 < u₁ m j * u₂ m j := by
    rw [hu₂m_eq, PiLp.smul_apply, smul_eq_mul]
    have hsq : 0 < (u₁ m j) ^ 2 := sq_pos_of_ne_zero hj
    nlinarith only [hσc_pos, hsq]
  let evalJ : E2 → ℝ := fun w => w j
  have hu_cont : ∀ (Z : (x : S) → TangentSpace (𝓡 2) x),
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 2) S)) →
      ContinuousAt (fun t => evalJ (mfderiv (𝓡 2) (𝓡 2) ch (α t) (Z (α t)))) m := by
    intro Z hZ
    have h1 := continuousAt_mfderiv_chart_apply (IsManifold.chart_mem_maximalAtlas (α m)) hZ
      hch_src
    exact ((PiLp.continuous_apply 2 _ j).continuousAt.comp h1).comp hα_cont.continuousAt
  have hprod_cont : ContinuousAt (fun t => u₁ t j * u₂ t j) m :=
    (hu_cont W₁ hW₁_cd).mul (hu_cont W₂' hW₂'_cd)
  have hev_pos : ∀ᶠ t in 𝓝 m, 0 < u₁ t j * u₂ t j := hprod_cont.eventually (lt_mem_nhds hprod_pos)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.1 hev_pos
  let δ : ℝ := min (δ₀ / 2) (min ((m - m_lo) / 2) ((m_hi - m) / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hδ_lo : m_lo < m - δ := by
    have : δ ≤ (m - m_lo) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_hi : m + δ < m_hi := by
    have : δ ≤ (m_hi - m) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let A : Set S := α '' Icc a (m - δ)
  let B : Set S := α '' Icc (m + δ) b
  have hA_comp : IsCompact A := isCompact_Icc.image hα_cont
  have hB_closed : IsClosed B := (isCompact_Icc.image hα_cont).isClosed
  have hAB_sub : A ⊆ Bᶜ := by
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hteq⟩
    have := hα_inj ⟨le_trans (by linarith [ha, hlo, hδ_pos]) ht₂.1, ht₂.2⟩
      ⟨ht₁.1, ht₁.2.trans (by linarith [hhi, hb, hδ_pos])⟩ hteq
    linarith [ht₁.2, ht₂.1, hδ_pos]
  obtain ⟨ψ, hψ_cd, hψ_one, _, hψ_supp, hψ_Icc⟩ :=
    hA_comp.exists_contMDiff_one_nhds_tsupport_subset (𝓡 2) hB_closed.isOpen_compl hAB_sub
  let W : (x : S) → TangentSpace (𝓡 2) x := fun x => ψ x • W₁ x + (1 - ψ x) • W₂' x
  have hW_cd : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) :=
    (hψ_cd.smul_section hW₁_cd).add_section ((contMDiff_const.sub hψ_cd).smul_section hW₂'_cd)
  obtain ⟨U₁, hU₁_open, hAU₁, hU₁_sub⟩ := mem_nhdsSet_iff_exists.1 hψ_one
  refine ⟨σ, W, hσ_pm, hW_cd,
    ⟨U₁, hU₁_open, (image_mono (Icc_subset_Icc_right hδ_lo.le)).trans hAU₁, fun x hx => by
      have h1 : ψ x = 1 := hU₁_sub hx
      simp [W, h1]⟩,
    ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl,
      (image_mono (Icc_subset_Icc_left hδ_hi.le)).trans fun x hx ht => (hψ_supp ht) hx,
      fun x hx => by simp [W, W₂', image_eq_zero_of_notMem_tsupport hx]⟩,
    fun t ht => ?_⟩
  by_cases h1 : t ≤ m - δ
  · have hψ1 : ψ (α t) = 1 := hU₁_sub (hAU₁ ⟨t, ⟨ht.1, h1⟩, rfl⟩)
    have hWeq : W (α t) = W₁ (α t) := by simp [W, hψ1]
    rw [hWeq]; exact hW₁ t ⟨ht.1, by linarith [hδ_hi]⟩
  · push Not at h1
    by_cases h2 : m + δ ≤ t
    · have hψ0 : ψ (α t) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hs => (hψ_supp hs) ⟨t, ⟨h2, ht.2⟩, rfl⟩
      have hWeq : W (α t) = σ • W₂ (α t) := by simp [W, W₂', hψ0]
      rw [hWeq]
      refine ⟨by rw [map_smul, (hW₂ t ⟨by linarith [hδ_lo], ht.2⟩).1, smul_zero],
        smul_ne_zero (by rcases hσ_pm with hσ1 | hσ1 <;> rw [hσ1] <;> norm_num)
          (hW₂ t ⟨by linarith [hδ_lo], ht.2⟩).2⟩
    · push Not at h2
      have h1' : t ∈ Icc a m_hi := ⟨ht.1, by linarith [hδ_hi]⟩
      have h2' : t ∈ Icc m_lo b := ⟨by linarith [hδ_lo], ht.2⟩
      refine ⟨?_, ?_⟩
      · dsimp only [W, W₂']
        rw [map_add, map_smul, map_smul, map_smul, (hW₁ t h1').1, (hW₂ t h2').1]
        simp
      · intro h0
        have hdist : dist t m < δ₀ := by
          rw [Real.dist_eq, abs_lt]
          have hδ_le : δ ≤ δ₀ / 2 := min_le_left _ _
          constructor <;> linarith
        have hpos := hδ₀ hdist
        have hmf := congrArg (fun v => evalJ (mfderiv (𝓡 2) (𝓡 2) ch (α t) v)) h0
        dsimp only [W, evalJ] at hmf
        rw [map_add, map_smul, map_smul, map_zero] at hmf
        change (ψ (α t) • u₁ t + (1 - ψ (α t)) • u₂ t : E2) j = (0 : E2) j at hmf
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hmf
        have hψb := hψ_Icc (α t)
        have hsum_ne : ψ (α t) * u₁ t j + (1 - ψ (α t)) * u₂ t j ≠ 0 := by
          rcases lt_or_gt_of_ne (left_ne_zero_of_mul hpos.ne') with hneg | hgt
          · have hu2_neg : u₂ t j < 0 := by nlinarith only [hpos, hneg]
            rcases eq_or_lt_of_le hψb.1 with h0' | hgt0
            · rw [← h0']; linarith
            · have ha : ψ (α t) * u₁ t j < 0 := mul_neg_of_pos_of_neg hgt0 hneg
              have hb' : (1 - ψ (α t)) * u₂ t j ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hψb.2) hu2_neg.le
              linarith
          · have hu2_pos : 0 < u₂ t j := by nlinarith only [hpos, hgt]
            rcases eq_or_lt_of_le hψb.1 with h0' | hgt0
            · rw [← h0']; linarith
            · have ha : 0 < ψ (α t) * u₁ t j := mul_pos hgt0 hgt
              have hb' : 0 ≤ (1 - ψ (α t)) * u₂ t j :=
                mul_nonneg (sub_nonneg.2 hψb.2) hu2_pos.le
              linarith
        exact hsum_ne hmf

private lemma exists_kernel_field_on_regular_arc {S : Type} [TopologicalSpace S]
    [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    {f₁ : S → ℝ} (hf₁ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f₁) {α : ℝ → S} {c d : ℝ} (hcd : c < d)
    (hα_cont : Continuous α) (hα_inj : InjOn α (Icc c d))
    (hreg : ∀ t ∈ Icc c d, mfderiv (𝓡 2) 𝓘(ℝ) f₁ (α t) ≠ 0) :
    ∃ W : (x : S) → TangentSpace (𝓡 2) x,
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) ∧
      ∀ t ∈ Icc c d, mvfderiv (𝓡 2) f₁ (α t) (W (α t)) = 0 ∧ W (α t) ≠ 0 := by
  have hloc : ∀ t ∈ Icc c d, ∃ (W : (x : S) → TangentSpace (𝓡 2) x) (ε : ℝ),
      0 < ε ∧ ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) ∧
      (∀ x, mvfderiv (𝓡 2) f₁ x (W x) = 0) ∧ ∀ s ∈ ball t ε, W (α s) ≠ 0 := by
    intro t ht
    obtain ⟨W, hW_cd, hW_ker, hWt⟩ := exists_local_kernel_field hf₁ (hreg t ht)
    let ch := chartAt E2 (α t)
    have hch_src : α t ∈ ch.source := mem_chart_source E2 (α t)
    have hcont : ContinuousAt (fun s => (mfderiv (𝓡 2) (𝓡 2) ch (α s) (W (α s)) : E2)) t :=
      (continuousAt_mfderiv_chart_apply (IsManifold.chart_mem_maximalAtlas (α t)) hW_cd
        hch_src).comp hα_cont.continuousAt
    have hne : (mfderiv (𝓡 2) (𝓡 2) ch (α t) (W (α t)) : E2) ≠ 0 := fun h0 => hWt <| by
      have h0' : mfderiv (𝓡 2) (𝓡 2) ch (α t) (W (α t)) = 0 := h0
      obtain ⟨e, he⟩ := isInvertible_mfderiv_chart
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := 1) (α t)) hch_src
      rw [← he] at h0'
      exact e.injective (h0'.trans (map_zero e).symm)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1
      (hcont.eventually (isOpen_ne.mem_nhds hne))
    refine ⟨W, ε, hε_pos, hW_cd, hW_ker, fun s hs h0 => ?_⟩
    have hne_s := hε hs
    rw [h0, map_zero] at hne_s
    exact hne_s rfl
  choose W_loc ε_loc hε_pos hW_loc_cd hW_loc_ker hW_loc_ne using fun t : Icc c d => hloc t.1 t.2
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric (s := Icc c d) isCompact_Icc
    (c := fun t : Icc c d => ball t.1 (ε_loc t)) (fun t => isOpen_ball)
    (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (hε_pos ⟨t, ht⟩)⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * (d - c) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    exact absurd hN (not_lt.2 (by positivity))
  let h_step : ℝ := (d - c) / N
  have hh_pos : 0 < h_step := div_pos (by linarith) (Nat.cast_pos.2 hN_pos)
  have hh_lt : 2 * h_step < δ := by
    have hN' : 3 * (d - c) / δ < (N : ℝ) := hN
    rw [div_lt_iff₀ hδ_pos] at hN'
    dsimp only [h_step]
    rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.2 hN_pos)]
    nlinarith only [hN', hcd, hδ_pos]
  have hpiece : ∀ k : ℕ, k < N →
      ∃ W : (x : S) → TangentSpace (𝓡 2) x,
        ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) ∧
        (∀ x, mvfderiv (𝓡 2) f₁ x (W x) = 0) ∧
        ∀ t ∈ Icc (c + k * h_step - h_step / 2) (c + (k + 1 : ℕ) * h_step + h_step / 2),
          W (α t) ≠ 0 := by
    intro k hk
    let xmid : ℝ := c + (k + 1 / 2) * h_step
    have hmid_mem : xmid ∈ Icc c d := by
      have hk_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      refine ⟨by dsimp only [xmid]; nlinarith only [hh_pos, Nat.cast_nonneg (α := ℝ) k], ?_⟩
      have hNh : (N : ℝ) * h_step = d - c := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN_pos.ne')
      dsimp only [xmid]; nlinarith only [hk_le, hh_pos, hNh]
    obtain ⟨t₀, ht₀⟩ := hδ xmid hmid_mem
    refine ⟨W_loc t₀, hW_loc_cd t₀, hW_loc_ker t₀, fun t ht => hW_loc_ne t₀ t (ht₀ ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : (k + 1 : ℕ) * h_step = ((k : ℝ) + 1) * h_step := by push_cast; rfl
    rw [h1] at ht
    dsimp only [xmid]
    constructor <;> linarith [ht.1, ht.2, hh_lt]
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∃ W : (x : S) → TangentSpace (𝓡 2) x,
        ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 2) S)) ∧
        ∀ t ∈ Icc c (min d (c + m * h_step + h_step / 2)),
          mvfderiv (𝓡 2) f₁ (α t) (W (α t)) = 0 ∧ W (α t) ≠ 0 := by
    intro m hm1 hmN
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · obtain ⟨W, hW_cd, hW_ker, hW_ne⟩ := hpiece 0 hN_pos
        refine ⟨W, hW_cd, fun t ht => ⟨hW_ker _, hW_ne t ⟨by simp; linarith [ht.1, hh_pos], ?_⟩⟩⟩
        have hle := ht.2.trans (min_le_right _ _)
        simpa using hle
      · obtain ⟨W₁, hW₁_cd, hW₁⟩ := ih hk_pos (by omega)
        obtain ⟨W₂, hW₂_cd, hW₂_ker, hW₂_ne⟩ := hpiece k (by omega)
        let xm : ℝ := c + k * h_step
        let hi_b : ℝ := min d (c + (k + 1 : ℕ) * h_step + h_step / 2)
        have hxm_lt_d : xm < d := by
          have hk_lt : (k : ℝ) < N := by exact_mod_cast (show k < N by omega)
          have hNh : (N : ℝ) * h_step = d - c := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN_pos.ne')
          dsimp only [xm]; nlinarith only [hk_lt, hh_pos, hNh]
        have hxm_hi : xm + h_step / 2 ≤ d := by
          have hk_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast hmN
          have hNh : (N : ℝ) * h_step = d - c := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN_pos.ne')
          dsimp only [xm]; nlinarith only [hk_le, hh_pos, hNh]
        have hxm_lo : c ≤ xm - h_step / 2 := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
          dsimp only [xm]; nlinarith only [hk1, hh_pos]
        have hxm_mhi : xm + h_step / 2 ≤ hi_b := by
          refine le_min hxm_hi ?_
          dsimp only [xm]; push_cast; linarith [hh_pos]
        have hxm_mem : xm ∈ Icc c d := ⟨by linarith [hxm_lo, hh_pos], hxm_lt_d.le⟩
        obtain ⟨_, W, _, hW_cd, _, _, hW_all⟩ := glue_kernel_fields
          (a := c) (m_lo := xm - h_step / 2) (m := xm) (m_hi := xm + h_step / 2) (b := hi_b)
          hxm_lo (by linarith [hh_pos]) (by linarith [hh_pos]) hxm_mhi hα_cont
          (hα_inj.mono (Icc_subset_Icc_right (min_le_left _ _)))
          (hreg xm hxm_mem) hW₁_cd hW₂_cd
          (fun t ht => hW₁ t ⟨ht.1, le_min (ht.2.trans hxm_hi) ht.2⟩)
          (fun t ht => ⟨hW₂_ker _, hW₂_ne t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩⟩)
        exact ⟨W, hW_cd, hW_all⟩
  obtain ⟨W, hW_cd, hW⟩ := hind N hN_pos le_rfl
  refine ⟨W, hW_cd, fun t ht => hW t ⟨ht.1, le_min ht.2 ?_⟩⟩
  have hNh : (N : ℝ) * h_step = d - c := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN_pos.ne')
  linarith [ht.2, hNh, hh_pos]

/-! ### Section 3: Chart flow along a constant axis field and second `y`-derivative -/

private lemma globalFlow_chart_two_axis {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {f₁ : S → ℝ} {p : S} (φ : MorseChart E2 f₁ p)
    {i₀ i₁ : Fin (finrank ℝ E2)} (_hi_ne : i₀ ≠ i₁)
    {N : (x : S) → TangentSpace (𝓡 2) x}
    (hN₁ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 2) S)))
    {x₀ σ δ : ℝ} (hδ : 0 < δ)
    (htgt : ∀ y ∈ Ioo (-δ) δ,
      φ.coord.symm (x₀ • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ)) ∈
        φ.toChart.target)
    (hN_eq : ∀ y ∈ Ioo (-δ) δ,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart
          (φ.toChart.symm (φ.coord.symm
            (x₀ • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ))))
          (N (φ.toChart.symm (φ.coord.symm
            (x₀ • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ)))))) =
        σ • Pi.single i₁ (1 : ℝ)) :
    ∀ y ∈ Ioo (-δ) δ,
      globalFlow N hN₁ (isCompleteVectorField_of_compactSpace hN₁) y
          (φ.toChart.symm (φ.coord.symm (x₀ • Pi.single i₀ (1 : ℝ)))) =
        φ.toChart.symm (φ.coord.symm
          (x₀ • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ))) := by
  let γ : ℝ → S := fun y =>
    φ.toChart.symm (φ.coord.symm (x₀ • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ)))
  have hγ_curve : IsMIntegralCurveOn γ N (Ioo (-δ) δ) := by
    intro y hy
    let v : E2 := φ.coord.symm (σ • Pi.single i₁ (1 : ℝ))
    let q_y : E2 := φ.coord.symm (x₀ • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ))
    have hlin : HasDerivAt
        (fun s : ℝ => φ.coord.symm (x₀ • Pi.single i₀ (1 : ℝ) + (σ * s) • Pi.single i₁ (1 : ℝ)))
        v y := by
      have h1 : HasDerivAt (fun s : ℝ => x₀ • Pi.single i₀ (1 : ℝ) +
          (σ * s) • Pi.single i₁ (1 : ℝ)) (σ • Pi.single i₁ (1 : ℝ)) y := by
        have hm : HasDerivAt (fun s : ℝ => σ * s) σ y := by
          simpa using (hasDerivAt_id y).const_mul σ
        simpa using (hm.smul_const (Pi.single i₁ (1 : ℝ))).const_add (x₀ • Pi.single i₀ (1 : ℝ))
      have hc : HasFDerivAt (fun z : Fin (finrank ℝ E2) → ℝ => φ.coord.symm z)
          φ.coord.symm.toLinearMap.toContinuousLinearMap
          (x₀ • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ)) :=
        φ.coord.symm.toLinearMap.toContinuousLinearMap.hasFDerivAt
      exact hc.comp_hasDerivAt y h1
    have hch_symm : HasMFDerivAt (𝓡 2) (𝓡 2) φ.toChart.symm q_y
        (mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm q_y) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas q_y (htgt y hy)).contMDiffAt
        (φ.toChart.open_target.mem_nhds (htgt y hy))).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have hcomp := hch_symm.comp y (hasMFDerivAt_iff_hasFDerivAt.2 hlin.hasFDerivAt)
    have hN_val : mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm q_y v = N (γ y) := by
      have hmf_eq : mfderiv (𝓡 2) (𝓡 2) φ.toChart (φ.toChart.symm q_y) (N (φ.toChart.symm q_y)) =
          v := φ.coord.injective (by rw [hN_eq y hy, LinearEquiv.apply_symm_apply])
      exact mfderiv_chart_symm_apply φ.mem_maximalAtlas (htgt y hy) hmf_eq
    refine (hcomp.congr_mfderiv ?_).hasMFDerivWithinAt
    exact ContinuousLinearMap.ext_ring (by
      change mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm q_y ((1 : ℝ) • v) = (1 : ℝ) • N (γ y)
      rw [one_smul, one_smul, hN_val])
  intro y hy
  rw [globalFlow_apply]
  have h0 : γ 0 = φ.toChart.symm (φ.coord.symm (x₀ • Pi.single i₀ (1 : ℝ))) := by
    simp [γ]
  exact hγ_curve.eqOn_maximalIntegralCurve hN₁ ⟨by linarith, by linarith⟩ h0 hy

/-! ### Section 4: Second `y`-derivative under a quadratic horizontal shear -/

private lemma partial_y_eq_fderiv {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (x y : ℝ) :
    deriv (fun t => h (x, t)) y = fderiv ℝ h (x, y) (0, 1) := by
  have h1 : HasFDerivAt (fun t : ℝ => (x, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have h2 := (hh.differentiable (by simp) (x, y)).hasFDerivAt.comp y h1
  have h3 : HasDerivAt (fun t => h (x, t)) (fderiv ℝ h (x, y) (0, 1)) y := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine h2.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    change fderiv ℝ h (x, y) ((0 : ℝ), (1 : ℝ)) = (1 : ℝ) • fderiv ℝ h (x, y) (0, 1)
    simp
  exact h3.deriv

private lemma shear_second_y_deriv {h₀ : ℝ × ℝ → ℝ} (hh₀ : ContDiff ℝ ∞ h₀)
    (C : ℝ) {x : ℝ} (hy0 : fderiv ℝ h₀ (x, 0) (0, 1) = 0) :
    let g : ℝ → ℝ := fun s => h₀ (s, 0)
    let h : ℝ × ℝ → ℝ := fun p => h₀ (p.1 + C * deriv g p.1 * p.2 ^ 2, p.2)
    fderiv ℝ h (x, 0) (0, 1) = 0 ∧
      fderiv ℝ (fun p => fderiv ℝ h p (0, 1)) (x, 0) (0, 1) =
        2 * C * (deriv g x) ^ 2 + fderiv ℝ (fun p => fderiv ℝ h₀ p (0, 1)) (x, 0) (0, 1) := by
  intro g h
  have hg_cd : ContDiff ℝ ∞ g := hh₀.comp (contDiff_id.prodMk contDiff_const)
  have hdg_cd : ContDiff ℝ ∞ (deriv g) := by
    have heq : deriv g = fun s : ℝ => fderiv ℝ g s 1 := funext fun s =>
      ((hg_cd.differentiable (by simp) s).hasFDerivAt.hasDerivAt.deriv).symm
    rw [heq]
    exact (hg_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hS_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 + C * deriv g p.1 * p.2 ^ 2, p.2)) :=
    (contDiff_fst.add ((contDiff_const.mul (hdg_cd.comp contDiff_fst)).mul
      (contDiff_snd.pow 2))).prodMk contDiff_snd
  have hh_cd : ContDiff ℝ ∞ h := hh₀.comp hS_cd
  let dx₀ : ℝ × ℝ → ℝ := fun p => fderiv ℝ h₀ p (1, 0)
  let dy₀ : ℝ × ℝ → ℝ := fun p => fderiv ℝ h₀ p (0, 1)
  have hdx₀_cd : ContDiff ℝ ∞ dx₀ :=
    (hh₀.fderiv_right (by simp)).clm_apply contDiff_const
  have hdy₀_cd : ContDiff ℝ ∞ dy₀ :=
    (hh₀.fderiv_right (by simp)).clm_apply contDiff_const
  let γ : ℝ → ℝ × ℝ := fun t => (x + C * deriv g x * t ^ 2, t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (2 * C * deriv g x * t, 1) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => x + C * deriv g x * s ^ 2) (2 * C * deriv g x * t) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul (C * deriv g x)).const_add x
      convert hp using 1; ring
    exact h1.prodMk (hasDerivAt_id t)
  have hhy_eq : ∀ t : ℝ, fderiv ℝ h (x, t) (0, 1) =
      2 * C * deriv g x * t * dx₀ (γ t) + dy₀ (γ t) := fun t => by
    rw [← partial_y_eq_fderiv hh_cd x t]
    have hcomp := (hh₀.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hval : fderiv ℝ h₀ (γ t) (2 * C * deriv g x * t, 1) =
        2 * C * deriv g x * t * dx₀ (γ t) + dy₀ (γ t) := by
      have hsp : ((2 * C * deriv g x * t : ℝ), (1 : ℝ)) =
          (2 * C * deriv g x * t) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hsp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, one_smul]
    rw [hval] at hcomp
    exact hcomp.deriv
  have h0 : fderiv ℝ h (x, 0) (0, 1) = 0 := by
    rw [hhy_eq 0]; simp [γ, dy₀, hy0]
  have hdg : dx₀ (x, 0) = deriv g x := by
    have h1 : HasFDerivAt (fun s : ℝ => (s, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)
    have h2 := (hh₀.differentiable (by simp) (x, 0)).hasFDerivAt.comp x h1
    have h3 : HasDerivAt g (dx₀ (x, 0)) x := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine h2.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      change fderiv ℝ h₀ (x, 0) (1, 0) = (1 : ℝ) • dx₀ (x, 0)
      simp [dx₀]
    exact h3.deriv.symm
  have hhy_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ h p (0, 1)) :=
    (hh_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have h2nd : fderiv ℝ (fun p => fderiv ℝ h p (0, 1)) (x, 0) (0, 1) =
      2 * C * (deriv g x) ^ 2 + fderiv ℝ dy₀ (x, 0) (0, 1) := by
    rw [← partial_y_eq_fderiv hhy_cd x 0]
    have hfun_eq : (fun t => fderiv ℝ h (x, t) (0, 1)) =
        (fun t => 2 * C * deriv g x * t * dx₀ (γ t) + dy₀ (γ t)) := funext hhy_eq
    rw [hfun_eq]
    have hγ0 : γ 0 = (x, 0) := by simp [γ]
    have hγ'0 : HasDerivAt γ (0, 1) 0 := by simpa using hγ_deriv 0
    have hd1 : HasDerivAt (fun t : ℝ => (2 * C * deriv g x * t) * dx₀ (γ t))
        (2 * C * deriv g x * dx₀ (γ 0)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => 2 * C * deriv g x * t) (2 * C * deriv g x) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * C * deriv g x)
      have hb : HasDerivAt (fun t : ℝ => dx₀ (γ t))
          (fderiv ℝ dx₀ (γ 0) (0, 1)) 0 :=
        (hdx₀_cd.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ'0
      have hm := ha.fun_mul hb
      simpa using hm
    have hd2 : HasDerivAt (fun t : ℝ => dy₀ (γ t)) (fderiv ℝ dy₀ (x, 0) (0, 1)) 0 := by
      have hb := (hdy₀_cd.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ'0
      rwa [hγ0] at hb
    have hsum := hd1.fun_add hd2
    rw [hsum.deriv, hγ0, hdg]; ring
  exact ⟨h0, h2nd⟩

private lemma norm_smul_single {n : ℕ} (i : Fin n) (c : ℝ) :
    ‖c • Pi.single i (1 : ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one]

private lemma sum_sq_smul_single {n : ℕ} (i : Fin n) (c : ℝ) :
    ∑ j : Fin n, ((c • Pi.single i (1 : ℝ)) j) ^ 2 = c ^ 2 := by
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma morse_transverse_field_on_axis {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f₁ : S → ℝ} (hf₁ : IsMorse (𝓡 2) f₁) {p : S}
    (φ : MorseChart E2 f₁ p) {i₀ i₁ : Fin (finrank ℝ E2)} (hi_ne : i₀ ≠ i₁)
    (hi_all : ∀ i, i = i₀ ∨ i = i₁) {r u : ℝ} (hr : 0 < r) (hu : u ∈ Icc (-(r / 4)) (r / 4))
    (hr_T : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target)
    {Y : (x : S) → TangentSpace (𝓡 2) x} {x : S}
    (hx_eq : x = φ.toChart.symm (φ.coord.symm (u • Pi.single i₀ (1 : ℝ))))
    (hY_eq : φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart x (Y x)) = Pi.single i₁ (1 : ℝ)) :
    mvfderiv (𝓡 2) f₁ x (Y x) = 0 ∧ Y x ≠ 0 := by
  have htgt : φ.coord.symm (u • Pi.single i₀ (1 : ℝ)) ∈ φ.toChart.target :=
    hr_T _ (by rw [norm_smul_single, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  refine ⟨?_, fun h0 => ?_⟩
  · let γs : ℝ → S := fun s =>
      φ.toChart.symm (φ.coord.symm (u • Pi.single i₀ (1 : ℝ) + s • Pi.single i₁ (1 : ℝ)))
    have hval : ∀ s ∈ Ioo (-(r / 4)) (r / 4),
        f₁ (γs s) = f₁ p + (2 : ℝ)⁻¹ * (φ.weight i₀ * u ^ 2 + φ.weight i₁ * s ^ 2) :=
      fun s hs => by
        have htgts : φ.coord.symm (u • Pi.single i₀ (1 : ℝ) + s • Pi.single i₁ (1 : ℝ)) ∈
            φ.toChart.target := hr_T _ (pi_norm_lt_iff (by positivity) |>.2 fun i => by
          rcases hi_all i with hi | hi
          · rw [hi]; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hi_ne, smul_eq_mul, mul_one, mul_zero, add_zero,
              Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hu.1, hu.2]
          · rw [hi]; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_one, mul_zero, zero_add,
              Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hs.1, hs.2])
        rw [φ.eq_quadratic _ (φ.toChart.map_target htgts), φ.toChart.right_inv htgts,
          LinearEquiv.apply_symm_apply]
        have huniv : (Finset.univ : Finset (Fin (finrank ℝ E2))) = {i₀, i₁} := by
          ext i; simp [hi_all i]
        rw [huniv, Finset.sum_pair hi_ne]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hi_ne, Pi.single_eq_of_ne hi_ne.symm]
    have hγ0 : HasMFDerivAt 𝓘(ℝ) (𝓡 2) γs 0
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Y x)) := by
      let q₀ : E2 := φ.coord.symm (u • Pi.single i₀ (1 : ℝ) + (0 : ℝ) • Pi.single i₁ (1 : ℝ))
      have hq₀ : q₀ = φ.coord.symm (u • Pi.single i₀ (1 : ℝ)) := by simp [q₀]
      have hlin : HasDerivAt
          (fun s : ℝ => φ.coord.symm (u • Pi.single i₀ (1 : ℝ) + s • Pi.single i₁ (1 : ℝ)))
          (φ.coord.symm (Pi.single i₁ (1 : ℝ))) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => u • Pi.single i₀ (1 : ℝ) +
            s • Pi.single i₁ (1 : ℝ)) (Pi.single i₁ (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i₁ (1 : ℝ))).const_add
            (u • Pi.single i₀ (1 : ℝ))
        have hc : HasFDerivAt (fun z : Fin (finrank ℝ E2) → ℝ => φ.coord.symm z)
            φ.coord.symm.toLinearMap.toContinuousLinearMap
            (u • Pi.single i₀ (1 : ℝ) + (0 : ℝ) • Pi.single i₁ (1 : ℝ)) :=
          φ.coord.symm.toLinearMap.toContinuousLinearMap.hasFDerivAt
        exact hc.comp_hasDerivAt 0 h1
      have htgt0 : q₀ ∈ φ.toChart.target := hq₀.symm ▸ htgt
      have hch_symm : HasMFDerivAt (𝓡 2) (𝓡 2) φ.toChart.symm q₀
          (mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm q₀) :=
        ((contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas q₀ htgt0).contMDiffAt
          (φ.toChart.open_target.mem_nhds htgt0)).mdifferentiableAt (by simp) |>.hasMFDerivAt
      have hcomp := hch_symm.comp 0 (hasMFDerivAt_iff_hasFDerivAt.2 hlin.hasFDerivAt)
      have hval_Y : mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm q₀
          (φ.coord.symm (Pi.single i₁ (1 : ℝ))) = Y x := by
        have hmf_eq : mfderiv (𝓡 2) (𝓡 2) φ.toChart x (Y x) =
            φ.coord.symm (Pi.single i₁ (1 : ℝ)) :=
          φ.coord.injective (by rw [hY_eq, LinearEquiv.apply_symm_apply])
        have hx0 : x = φ.toChart.symm q₀ := by rw [hq₀]; exact hx_eq
        rw [hx0] at hmf_eq ⊢
        exact mfderiv_chart_symm_apply φ.mem_maximalAtlas htgt0 hmf_eq
      refine hcomp.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      change mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm q₀
          ((1 : ℝ) • φ.coord.symm (Pi.single i₁ (1 : ℝ))) = (1 : ℝ) • Y x
      rw [one_smul, one_smul, hval_Y]
    have hfd1 := ((hf₁.contMDiff.mdifferentiable (by simp)) (γs 0)).hasMFDerivAt.comp 0 hγ0
    have hγs0 : γs 0 = x := by simp [γs, hx_eq]
    have hd_a : HasDerivAt (f₁ ∘ γs) (mvfderiv (𝓡 2) f₁ x (Y x)) 0 := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 ?_)
      refine hfd1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      change mfderiv (𝓡 2) 𝓘(ℝ) f₁ (γs 0) ((1 : ℝ) • Y x) =
        (1 : ℝ) • mvfderiv (𝓡 2) f₁ x (Y x)
      rw [hγs0, one_smul, one_smul]; rfl
    have hd_b : HasDerivAt (f₁ ∘ γs) 0 0 := by
      have hq : HasDerivAt
          (fun s : ℝ => f₁ p + (2 : ℝ)⁻¹ * (φ.weight i₀ * u ^ 2 + φ.weight i₁ * s ^ 2)) 0 0 := by
        have := (((((hasDerivAt_pow 2 (0 : ℝ)).const_mul (φ.weight i₁)).const_add
          (φ.weight i₀ * u ^ 2)).const_mul (2 : ℝ)⁻¹).const_add (f₁ p))
        simpa using this
      refine hq.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-(r / 4)) (r / 4) by
        constructor <;> linarith)] with s hs
      exact hval s hs
    exact hd_a.unique hd_b
  · rw [h0, map_zero] at hY_eq
    change φ.coord 0 = Pi.single i₁ (1 : ℝ) at hY_eq
    rw [map_zero] at hY_eq
    have := congrFun hY_eq i₁
    simp [Pi.single_eq_same] at this

private lemma second_y_deriv_eq_one_in_chart {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {f₁ : S → ℝ} {p : S}
    (φ : MorseChart E2 f₁ p) {i₀ i₁ : Fin (finrank ℝ E2)} (hi_ne : i₀ ≠ i₁)
    (hi_all : ∀ i, i = i₀ ∨ i = i₁) (hw1 : φ.weight i₁ = 1) {r : ℝ} (hr : 0 < r)
    (hr_T : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target)
    {Y N : (x : S) → TangentSpace (𝓡 2) x} {ρ : ℝ → ℝ}
    (hρ_one : ∀ s ≤ r ^ 2 / 4, ρ s = 1)
    (hY_coord : ∀ x ∈ φ.toChart.source,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart x (Y x)) =
        ρ (∑ i, (φ.coord (φ.toChart x) i) ^ 2) • Pi.single i₁ (1 : ℝ))
    {hN₁ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 2) S))}
    (cN : IsCompleteVectorField N) {α : ℝ → S} {U : Set S} (hU_open : IsOpen U) {σ : ℝ}
    (hσ_pm : σ = 1 ∨ σ = -1) (hN_eq : ∀ z ∈ U, N z = σ • Y z)
    {x u : ℝ} (hu : u ∈ Icc (-(r / 8)) (r / 8)) (hxU : α x ∈ U)
    (hαx : α x = φ.toChart.symm (φ.coord.symm (u • Pi.single i₀ (1 : ℝ))))
    (hh₀_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => f₁ (globalFlow N hN₁ cN q.2 (α q.1)))) :
    let h₀ : ℝ × ℝ → ℝ := fun q => f₁ (globalFlow N hN₁ cN q.2 (α q.1))
    fderiv ℝ (fun q => fderiv ℝ h₀ q (0, 1)) (x, 0) (0, 1) = 1 := by
  intro h₀
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ_pm with h | h <;> rw [h] <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ_pm with h | h <;> rw [h] <;> norm_num
  let ψ_xy : ℝ → S := fun y =>
    φ.toChart.symm (φ.coord.symm (u • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ)))
  have htg_small : ∀ y ∈ Ioo (-(r / 4)) (r / 4),
      φ.coord.symm (u • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ)) ∈
        φ.toChart.target := fun y hy => hr_T _ (pi_norm_lt_iff (by positivity) |>.2 fun i => by
    rcases hi_all i with hi | hi
    · rw [hi]; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hi_ne, smul_eq_mul, mul_one, mul_zero, add_zero, Real.norm_eq_abs,
        abs_lt]; constructor <;> linarith [hu.1, hu.2]
    · rw [hi]; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_one, mul_zero, zero_add,
        Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hψ_cont : ContinuousAt ψ_xy 0 := by
    have htg0 := htg_small 0 ⟨by linarith, by linarith⟩
    let lin : ℝ → E2 := fun y =>
      φ.coord.symm (u • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ))
    have hlin : Continuous lin :=
      φ.coord.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const))
    have houter : ContinuousAt φ.toChart.symm (lin 0) :=
      φ.toChart.continuousOn_symm.continuousAt (φ.toChart.open_target.mem_nhds htg0)
    exact houter.comp hlin.continuousAt
  have hψ0 : ψ_xy 0 = α x := by simp [ψ_xy, hαx]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
    (hψ_cont.eventually (hU_open.mem_nhds (hψ0.symm ▸ hxU)))
  let δ' : ℝ := min (δ / 2) (r / 4)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by positivity)
  have hΦ₀_eq : ∀ y ∈ Ioo (-δ') δ', globalFlow N hN₁ cN y (α x) = ψ_xy y := by
    have hflow := globalFlow_chart_two_axis φ hi_ne hN₁ (x₀ := u) (σ := σ) hδ'_pos
      (fun y hy => htg_small y ⟨by linarith [hy.1, min_le_right (δ / 2) (r / 4)],
        by linarith [hy.2, min_le_right (δ / 2) (r / 4)]⟩)
      (fun y hy => by
        have hy' : y ∈ Ioo (-(r / 4)) (r / 4) :=
          ⟨by linarith [hy.1, min_le_right (δ / 2) (r / 4)],
            by linarith [hy.2, min_le_right (δ / 2) (r / 4)]⟩
        have hdist : dist y 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_lt]
          have : δ' ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hy.1, hy.2]
        have hmemU : ψ_xy y ∈ U := hδ hdist
        have hsrc : ψ_xy y ∈ φ.toChart.source := φ.toChart.map_target (htg_small y hy')
        have hNY : N (ψ_xy y) = σ • Y (ψ_xy y) := hN_eq (ψ_xy y) hmemU
        change φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart (ψ_xy y) (N (ψ_xy y))) =
          σ • Pi.single i₁ (1 : ℝ)
        rw [hNY, map_smul]
        let v_t : E2 := mfderiv (𝓡 2) (𝓡 2) φ.toChart (ψ_xy y) (Y (ψ_xy y))
        change φ.coord (σ • v_t) = σ • Pi.single i₁ (1 : ℝ)
        rw [map_smul]
        dsimp only [v_t]
        rw [hY_coord _ hsrc, φ.toChart.right_inv (htg_small y hy'), LinearEquiv.apply_symm_apply]
        have hsum_le : ∑ i : Fin (finrank ℝ E2),
            ((u • Pi.single i₀ (1 : ℝ) + (σ * y) • Pi.single i₁ (1 : ℝ) :
              Fin (finrank ℝ E2) → ℝ) i) ^ 2 ≤ r ^ 2 / 4 := by
          have huniv : (Finset.univ : Finset (Fin (finrank ℝ E2))) = {i₀, i₁} := by
            ext i; simp [hi_all i]
          rw [huniv, Finset.sum_pair hi_ne]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hi_ne, Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_one,
            mul_zero, add_zero, zero_add]
          have hsy : (σ * y) ^ 2 = y ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
          rw [hsy]
          nlinarith only [hu.1, hu.2, hy'.1, hy'.2, hr]
        rw [hρ_one _ hsum_le, one_smul])
    intro y hy
    rw [hαx]
    exact hflow y hy
  have hh₀_quad : ∀ y ∈ Ioo (-δ') δ',
      h₀ (x, y) = f₁ p + (2 : ℝ)⁻¹ * (φ.weight i₀ * u ^ 2 + y ^ 2) := fun y hy => by
    have hy' : y ∈ Ioo (-(r / 4)) (r / 4) :=
      ⟨by linarith [hy.1, min_le_right (δ / 2) (r / 4)],
        by linarith [hy.2, min_le_right (δ / 2) (r / 4)]⟩
    dsimp only [h₀]
    rw [hΦ₀_eq y hy]
    dsimp only [ψ_xy]
    rw [φ.eq_quadratic _ (φ.toChart.map_target (htg_small y hy')),
      φ.toChart.right_inv (htg_small y hy'), LinearEquiv.apply_symm_apply]
    have huniv : (Finset.univ : Finset (Fin (finrank ℝ E2))) = {i₀, i₁} := by
      ext i; simp [hi_all i]
    rw [huniv, Finset.sum_pair hi_ne, hw1]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hi_ne, Pi.single_eq_of_ne hi_ne.symm, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add]
    have hsy : (σ * y) ^ 2 = y ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
    rw [hsy]; ring
  have hdy_eq : ∀ y ∈ Ioo (-δ') δ', fderiv ℝ h₀ (x, y) (0, 1) = y := fun y hy => by
    rw [← partial_y_eq_fderiv hh₀_cd x y]
    have h1 : HasDerivAt (fun t : ℝ => f₁ p + (2 : ℝ)⁻¹ * (φ.weight i₀ * u ^ 2 + t ^ 2)) y y := by
      have := ((((hasDerivAt_pow 2 y).const_add (φ.weight i₀ * u ^ 2)).const_mul
        (2 : ℝ)⁻¹).const_add (f₁ p))
      convert this using 1; ring
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy)
      hh₀_quad)).deriv
  have hhy_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => fderiv ℝ h₀ q (0, 1)) :=
    (hh₀_cd.fderiv_right (by simp)).clm_apply contDiff_const
  rw [← partial_y_eq_fderiv hhy_cd x 0]
  exact ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ') δ' by
      constructor <;> linarith)) hdy_eq)).deriv

/-! ### Section 5: Main cancellation tube theorem -/

/-- Builds the connecting arc `α`, the smooth transverse field `N` along `α`, and the unsheared
tubular map `Φ₀(x, y) = flow_N(y, α(x))` with `∂_y(f₁ ∘ Φ₀) = 0` along `α` and `∂_y²(f₁ ∘ Φ₀) = 1`
near `m₁` and `q`. -/
private theorem exists_transverse_tube_base
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    ∃ (f₁ : S → ℝ) (m₁ q : S) (r₁ r_q a₁ t_q b₀ : ℝ)
      (α : ℝ → S) (V N : (x : S) → TangentSpace (𝓡 2) x) (Φ₀ : ℝ × ℝ → S),
      IsMorse (𝓡 2) f₁ ∧
      (∀ j, criticalCount (𝓡 2) f₁ j = criticalCount (𝓡 2) f j) ∧
      m₁ ≠ q ∧ mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₁ = 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ q = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ q = 1 ∧
      0 < r₁ ∧ 0 < r_q ∧ a₁ < 0 ∧ 0 < t_q ∧ r₁ / 16 < t_q - r_q / 16 ∧ t_q + r_q / 16 < b₀ ∧
      ContMDiff 𝓘(ℝ) (𝓡 2) ∞ α ∧ InjOn α (Icc a₁ b₀) ∧ α 0 = m₁ ∧ α t_q = q ∧
      f₁ (α b₀) < f₁ m₁ ∧ f₁ m₁ < f₁ (α a₁) ∧
      (∀ t ∈ Icc a₁ b₀,
        (t < 0 → deriv (f₁ ∘ α) t < 0) ∧
        (0 < t → t < t_q → 0 < deriv (f₁ ∘ α) t) ∧
        (t_q < t → deriv (f₁ ∘ α) t < 0)) ∧
      (∀ t ∈ Icc a₁ b₀, mfderiv (𝓡 2) 𝓘(ℝ) f₁ (α t) = 0 ↔ t = 0 ∨ t = t_q) ∧
      (∀ x, HasMFDerivAt 𝓘(ℝ) (𝓡 2) α x
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V (α x)))) ∧
      (∀ x, HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun t => Φ₀ (x, t)) 0
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (N (Φ₀ (x, 0))))) ∧
      (∀ t ∈ Icc a₁ b₀, mvfderiv (𝓡 2) f₁ (α t) (N (α t)) = 0 ∧ N (α t) ≠ 0) ∧
      (∀ u v : ℝ, u • V m₁ + v • N m₁ = 0 → u = 0 ∧ v = 0) ∧
      (∀ u v : ℝ, u • V q + v • N q = 0 → u = 0 ∧ v = 0) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ₀ ∧
      (∀ x, Φ₀ (x, 0) = α x) ∧
      (∀ x ∈ Icc a₁ b₀, fderiv ℝ (fun p => f₁ (Φ₀ p)) (x, 0) (0, 1) = 0) ∧
      (∀ x ∈ Icc a₁ (r₁ / 16),
        fderiv ℝ (fun p => fderiv ℝ (fun p' => f₁ (Φ₀ p')) p (0, 1)) (x, 0) (0, 1) = 1) ∧
      (∀ x ∈ Icc (t_q - r_q / 16) (t_q + r_q / 16),
        fderiv ℝ (fun p => fderiv ℝ (fun p' => f₁ (Φ₀ p')) p (0, 1)) (x, 0) (0, 1) = 1) := by
  classical
  obtain ⟨f₁, m₁, q, φ₁, i₁₀, i₁₁, r₁, φq, i_u, i_s, r_q, V, hV_cd, a₀, t_q, b₀,
    hf₁, hcnt, hm₁_crit, hm₁_0, hq_crit, hq1, hmq, hi₁_ne, hi₁_all, hφ₁_w, hr₁_pos, hr₁_T,
    hiq_ne, hiq_all, hwu, hws, hr_q_pos, hr_q_T, ha₀_eq, hr₁_lt_tq, htq_lt_b₀,
    hα_inj, hα_seg1, hα_seg5, hfb₀, _, hderiv_signs, hcrit_iff, hVm₁, hVq_at⟩ :=
    exists_connecting_arc hf h2
  set hV₁ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 2) S)) :=
    hV_cd.of_le (by simp)
  set cV := isCompleteVectorField_of_compactSpace hV₁
  set α : ℝ → S := fun t => globalFlow V hV₁ cV t m₁
  have hα_cd : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ α :=
    (contMDiff_globalFlow_uncurry cV le_top hV_cd).comp (contMDiff_id.prodMk contMDiff_const)
  have hα_cont : Continuous α := hα_cd.continuous
  set a₁ : ℝ := -(r₁ / 8)
  have ha₀_lt_a₁ : a₀ < a₁ := by dsimp only [a₁]; linarith
  have ha₁_neg : a₁ < 0 := by dsimp only [a₁]; linarith
  have htq_pos : 0 < t_q := by linarith
  have hα_inj₁ : InjOn α (Icc a₁ b₀) := hα_inj.mono (Icc_subset_Icc_left ha₀_lt_a₁.le)
  have hα0 : α 0 = m₁ := (globalFlow V hV₁ cV).map_zero_apply m₁
  have hαq : α t_q = q := by
    rw [hα_seg5 t_q ⟨by linarith, by linarith⟩, sub_self, zero_smul, map_zero,
      ← φq.apply_self, φq.toChart.left_inv φq.mem_source]
  have hfa₁ : f₁ m₁ < f₁ (α a₁) := by
    rw [hα_seg1 a₁ ⟨by linarith, by linarith⟩,
      chart_axis_eval_eq φ₁ i₁₀ (hr₁_T _ (by
        rw [norm_smul_single, abs_lt]; dsimp only [a₁]; constructor <;> linarith)), hφ₁_w i₁₀]
    dsimp only [a₁]; nlinarith only [sq_pos_of_pos hr₁_pos]
  -- Step 1: Build chart transverse fields `Y₁` near `m₁` and `Y_q` near `q`.
  obtain ⟨Y₁, ρ₁, _, _, hρ₁_one, _, hY₁_cd, hY₁_coord, _⟩ :=
    exists_chart_axis_field φ₁ i₁₁ hr₁_pos hr₁_T
  obtain ⟨Y_q, ρ_q, _, _, hρq_one, _, hYq_cd, hYq_coord, _⟩ :=
    exists_chart_axis_field φq i_s hr_q_pos hr_q_T
  have hY₁_on : ∀ t ∈ Icc a₁ (r₁ / 4),
      mvfderiv (𝓡 2) f₁ (α t) (Y₁ (α t)) = 0 ∧ Y₁ (α t) ≠ 0 := fun t ht => by
    have ht1 : t ∈ Icc (-(r₁ / 4)) (r₁ / 4) := ⟨by linarith [ht.1], ht.2⟩
    have htgt : φ₁.coord.symm (t • Pi.single i₁₀ (1 : ℝ)) ∈ φ₁.toChart.target :=
      hr₁_T _ (by rw [norm_smul_single, abs_lt]; constructor <;> linarith [ht1.1, ht1.2])
    have hsrc : α t ∈ φ₁.toChart.source := by rw [hα_seg1 t ht1]; exact φ₁.toChart.map_target htgt
    have hY₁_eq : φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart (α t) (Y₁ (α t))) =
        Pi.single i₁₁ (1 : ℝ) := by
      rw [hY₁_coord _ hsrc, hα_seg1 t ht1, φ₁.toChart.right_inv htgt, LinearEquiv.apply_symm_apply,
        sum_sq_smul_single, hρ₁_one _ (by nlinarith only [ht1.1, ht1.2, hr₁_pos]), one_smul]
    exact morse_transverse_field_on_axis hf₁ φ₁ hi₁_ne hi₁_all hr₁_pos ht1 hr₁_T
      (hα_seg1 t ht1) hY₁_eq
  have hYq_on : ∀ t ∈ Icc (t_q - r_q / 4) (t_q + r_q / 4),
      mvfderiv (𝓡 2) f₁ (α t) (Y_q (α t)) = 0 ∧ Y_q (α t) ≠ 0 := fun t ht => by
    set u := t - t_q
    have hu_mem : u ∈ Icc (-(r_q / 4)) (r_q / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htgt : φq.coord.symm (u • Pi.single i_u (1 : ℝ)) ∈ φq.toChart.target :=
      hr_q_T _ (by rw [norm_smul_single, abs_lt]; constructor <;> linarith [hu_mem.1, hu_mem.2])
    have hsrc : α t ∈ φq.toChart.source := by rw [hα_seg5 t ht]; exact φq.toChart.map_target htgt
    have hYq_eq : φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart (α t) (Y_q (α t))) =
        Pi.single i_s (1 : ℝ) := by
      rw [hYq_coord _ hsrc, hα_seg5 t ht, φq.toChart.right_inv htgt, LinearEquiv.apply_symm_apply,
        sum_sq_smul_single, hρq_one _ (by nlinarith only [hu_mem.1, hu_mem.2, hr_q_pos]), one_smul]
    exact morse_transverse_field_on_axis hf₁ φq hiq_ne hiq_all hr_q_pos hu_mem hr_q_T
      (hα_seg5 t ht) hYq_eq
  -- Step 2: Build regular-arc kernel fields `W_L`, `W_R` and glue `Y₁, W_L, Y_q, W_R` into `N`.
  obtain ⟨W_L, hWL_cd, hWL⟩ := exists_kernel_field_on_regular_arc hf₁.contMDiff
    (c := r₁ / 16) (d := t_q - r_q / 16) (by linarith) hα_cont
    (hα_inj₁.mono (Icc_subset_Icc (by linarith) (by linarith)))
    (fun t ht h0 => by
      rcases (hcrit_iff t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 h0 with rfl | rfl <;>
        linarith [ht.1, ht.2])
  obtain ⟨W_R, hWR_cd, hWR⟩ := exists_kernel_field_on_regular_arc hf₁.contMDiff
    (c := t_q + r_q / 16) (d := b₀) (by linarith) hα_cont
    (hα_inj₁.mono (Icc_subset_Icc_left (by linarith)))
    (fun t ht h0 => by
      rcases (hcrit_iff t ⟨by linarith [ht.1], ht.2⟩).1 h0 with rfl | rfl <;>
        linarith [ht.1, ht.2])
  obtain ⟨_, N₁₂, _, hN₁₂_cd, ⟨U₁a, hU₁a_o, hU₁a_sub, hN₁₂_Y₁⟩, _, hN₁₂⟩ :=
    glue_kernel_fields (a := a₁) (m_lo := r₁ / 16) (m := r₁ / 8) (m_hi := r₁ / 4)
      (b := t_q - r_q / 16) (by linarith) (by linarith) (by linarith) (by linarith) hα_cont
      (hα_inj₁.mono (Icc_subset_Icc_right (by linarith)))
      (fun h0 => by rcases (hcrit_iff (r₁ / 8) ⟨by linarith, by linarith⟩).1 h0 with h | h <;>
        linarith)
      hY₁_cd hWL_cd hY₁_on hWL
  obtain ⟨σ_q, N₁₂₃, hσq_pm, hN₁₂₃_cd, ⟨U₁b, hU₁b_o, hU₁b_sub, hN₁₂₃_12⟩,
      ⟨Uqa, hUqa_o, hUqa_sub, hN₁₂₃_Yq⟩, hN₁₂₃⟩ :=
    glue_kernel_fields (a := a₁) (m_lo := t_q - r_q / 4) (m := t_q - r_q / 8)
      (m_hi := t_q - r_q / 16) (b := t_q + r_q / 4) (by linarith) (by linarith) (by linarith)
      (by linarith) hα_cont (hα_inj₁.mono (Icc_subset_Icc_right (by linarith)))
      (fun h0 => by
        rcases (hcrit_iff (t_q - r_q / 8) ⟨by linarith, by linarith⟩).1 h0 with h | h <;>
          linarith)
      hN₁₂_cd hYq_cd hN₁₂ hYq_on
  obtain ⟨_, N, _, hN_cd, ⟨U₁c, hU₁c_o, hU₁c_sub, hN_123⟩, _, hN_arc⟩ :=
    glue_kernel_fields (a := a₁) (m_lo := t_q + r_q / 16) (m := t_q + r_q / 8)
      (m_hi := t_q + r_q / 4) (b := b₀) (by linarith) (by linarith) (by linarith) (by linarith)
      hα_cont hα_inj₁
      (fun h0 => by
        rcases (hcrit_iff (t_q + r_q / 8) ⟨by linarith, by linarith⟩).1 h0 with h | h <;>
          linarith)
      hN₁₂₃_cd hWR_cd hN₁₂₃ hWR
  let U₁ : Set S := U₁a ∩ U₁b ∩ U₁c
  have hU₁_open : IsOpen U₁ := (hU₁a_o.inter hU₁b_o).inter hU₁c_o
  have hU₁_sub : α '' Icc a₁ (r₁ / 16) ⊆ U₁ := fun x hx =>
    ⟨⟨hU₁a_sub hx, hU₁b_sub (image_mono (Icc_subset_Icc_right (by linarith)) hx)⟩,
      hU₁c_sub (image_mono (Icc_subset_Icc_right (by linarith)) hx)⟩
  have hN_eq_Y₁ : ∀ x ∈ U₁, N x = Y₁ x := fun x hx => by
    rw [hN_123 x hx.2, hN₁₂₃_12 x hx.1.2, hN₁₂_Y₁ x hx.1.1]
  let Uq : Set S := Uqa ∩ U₁c
  have hUq_open : IsOpen Uq := hUqa_o.inter hU₁c_o
  have hUq_sub : α '' Icc (t_q - r_q / 16) (t_q + r_q / 16) ⊆ Uq := fun x hx =>
    ⟨hUqa_sub (image_mono (Icc_subset_Icc_right (by linarith)) hx),
      hU₁c_sub (image_mono (Icc_subset_Icc_left (by linarith)) hx)⟩
  have hN_eq_Yq : ∀ x ∈ Uq, N x = σ_q • Y_q x := fun x hx => by
    rw [hN_123 x hx.2, hN₁₂₃_Yq x hx.1]
  -- Step 3: Build `Φ₀(x, y) = globalFlow N y (α x)` and verify frame independence and `∂_y² h₀`.
  set hN₁ : ContMDiff (𝓡 2) (𝓡 2).tangent 1 (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 2) S)) :=
    hN_cd.of_le (by simp)
  set cN := isCompleteVectorField_of_compactSpace hN₁
  let Φ₀ : ℝ × ℝ → S := fun p => globalFlow N hN₁ cN p.2 (α p.1)
  have hΦ₀_cd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ₀ := by
    have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun p : ℝ × ℝ => (p.2, α p.1)) :=
      contDiff_snd.contMDiff.prodMk (hα_cd.comp contDiff_fst.contMDiff)
    exact (contMDiff_globalFlow_uncurry cN le_top hN_cd).comp hp
  let h₀ : ℝ × ℝ → ℝ := fun p => f₁ (Φ₀ p)
  have hh₀_cd : ContDiff ℝ ∞ h₀ := contMDiff_iff_contDiff.1 (hf₁.contMDiff.comp hΦ₀_cd)
  have hΦ₀_zero : ∀ x : ℝ, Φ₀ (x, 0) = α x := fun x => (globalFlow N hN₁ cN).map_zero_apply (α x)
  have hdy_h₀_zero : ∀ x ∈ Icc a₁ b₀, fderiv ℝ h₀ (x, 0) (0, 1) = 0 := fun x hx => by
    rw [← partial_y_eq_fderiv hh₀_cd x 0]
    have h1 := ((hf₁.contMDiff.mdifferentiable (by simp)) (Φ₀ (x, 0))).hasMFDerivAt.comp 0
      (isMIntegralCurve_globalFlow hN₁ cN (α x) 0)
    have h2 : HasDerivAt (fun t => h₀ (x, t)) (mvfderiv (𝓡 2) f₁ (α x) (N (α x))) 0 := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 ?_)
      refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      change mfderiv (𝓡 2) 𝓘(ℝ) f₁ (Φ₀ (x, 0)) ((1 : ℝ) • N (Φ₀ (x, 0))) =
        (1 : ℝ) • mvfderiv (𝓡 2) f₁ (α x) (N (α x))
      rw [hΦ₀_zero x, one_smul, one_smul]; rfl
    rw [h2.deriv, (hN_arc x hx).1]
  have hdyy_m₁ : ∀ x ∈ Icc a₁ (r₁ / 16),
      fderiv ℝ (fun p => fderiv ℝ h₀ p (0, 1)) (x, 0) (0, 1) = 1 := fun x hx =>
    second_y_deriv_eq_one_in_chart φ₁ hi₁_ne hi₁_all (hφ₁_w i₁₁) hr₁_pos hr₁_T hρ₁_one hY₁_coord
      cN hU₁_open (Or.inl rfl) (fun z hz => by rw [one_smul]; exact hN_eq_Y₁ z hz)
      ⟨by dsimp only [a₁] at hx; linarith [hx.1], by linarith [hx.2]⟩
      (hU₁_sub ⟨x, hx, rfl⟩) (hα_seg1 x ⟨by dsimp only [a₁] at hx; linarith [hx.1],
        by linarith [hx.2]⟩) hh₀_cd
  have hdyy_q : ∀ x ∈ Icc (t_q - r_q / 16) (t_q + r_q / 16),
      fderiv ℝ (fun p => fderiv ℝ h₀ p (0, 1)) (x, 0) (0, 1) = 1 := fun x hx =>
    second_y_deriv_eq_one_in_chart φq hiq_ne hiq_all hws hr_q_pos hr_q_T hρq_one hYq_coord
      cN hUq_open hσq_pm hN_eq_Yq ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (hUq_sub ⟨x, hx, rfl⟩) (hα_seg5 x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hh₀_cd
  have hind_m₁ : ∀ u v : ℝ, u • V m₁ + v • N m₁ = 0 → u = 0 ∧ v = 0 := fun u v huv' => by
    have hNm₁ : N m₁ = Y₁ m₁ := hN_eq_Y₁ m₁ (hU₁_sub ⟨0, ⟨ha₁_neg.le, by positivity⟩, hα0⟩)
    have hYm₁ : φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart m₁ (Y₁ m₁)) = Pi.single i₁₁ 1 := by
      rw [hY₁_coord _ φ₁.mem_source, φ₁.apply_self, map_zero]
      simp [hρ₁_one 0 (by positivity)]
    let f₁_lin : TangentSpace (𝓡 2) m₁ →ₗ[ℝ] (Fin (finrank ℝ E2) → ℝ) :=
      φ₁.coord.toLinearMap.comp (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart m₁).toLinearMap
    have happ := congrArg f₁_lin huv'
    rw [map_add, map_smul, map_smul, map_zero] at happ
    change u • φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart m₁ (V m₁)) +
      v • φ₁.coord (mfderiv (𝓡 2) (𝓡 2) φ₁.toChart m₁ (N m₁)) = 0 at happ
    rw [hVm₁, hNm₁, hYm₁] at happ
    refine ⟨?_, ?_⟩
    · simpa [Pi.single_eq_same, Pi.single_eq_of_ne hi₁_ne] using congrFun happ i₁₀
    · simpa [Pi.single_eq_same, Pi.single_eq_of_ne hi₁_ne.symm] using congrFun happ i₁₁
  have hind_q : ∀ u v : ℝ, u • V q + v • N q = 0 → u = 0 ∧ v = 0 := fun u v huv' => by
    have hNq : N q = σ_q • Y_q q :=
      hN_eq_Yq q (hUq_sub ⟨t_q, ⟨by linarith, by linarith⟩, hαq⟩)
    have hYq : φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart q (Y_q q)) = Pi.single i_s 1 := by
      rw [hYq_coord _ φq.mem_source, φq.apply_self, map_zero]
      simp [hρq_one 0 (by positivity)]
    let fq_lin : TangentSpace (𝓡 2) q →ₗ[ℝ] (Fin (finrank ℝ E2) → ℝ) :=
      φq.coord.toLinearMap.comp (mfderiv (𝓡 2) (𝓡 2) φq.toChart q).toLinearMap
    have happ := congrArg fq_lin huv'
    rw [map_add, map_smul, map_smul, map_zero, hNq, map_smul] at happ
    change u • φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart q (V q)) +
      v • (σ_q • φq.coord (mfderiv (𝓡 2) (𝓡 2) φq.toChart q (Y_q q))) = 0 at happ
    rw [hVq_at, hYq] at happ
    refine ⟨?_, ?_⟩
    · simpa [Pi.single_eq_same, Pi.single_eq_of_ne hiq_ne] using congrFun happ i_u
    · have h0 : v * σ_q = 0 := by
        simpa [Pi.single_eq_same, Pi.single_eq_of_ne hiq_ne.symm] using congrFun happ i_s
      exact (mul_eq_zero.1 h0).resolve_right
        (by rcases hσq_pm with h | h <;> rw [h] <;> norm_num)
  exact ⟨f₁, m₁, q, r₁, r_q, a₁, t_q, b₀, α, V, N, Φ₀, hf₁, hcnt, hmq, hm₁_crit, hm₁_0,
    hq_crit, hq1, hr₁_pos, hr_q_pos, ha₁_neg, htq_pos, by linarith, by linarith,
    hα_cd, hα_inj₁, hα0, hαq, hfb₀, hfa₁,
    fun t ht => hderiv_signs t ⟨by linarith [ht.1], ht.2⟩,
    fun t ht => hcrit_iff t ⟨by linarith [ht.1], ht.2⟩,
    fun x => isMIntegralCurve_globalFlow hV₁ cV m₁ x,
    fun x => isMIntegralCurve_globalFlow hN₁ cN (α x) 0,
    hN_arc, hind_m₁, hind_q, hΦ₀_cd, hΦ₀_zero, hdy_h₀_zero, hdyy_m₁, hdyy_q⟩

/-- Given a Morse function `f` on a compact connected smooth 2-manifold `S` with at least two
index-`0` critical points, there exist a Morse function `f₁` with identical critical counts,
a minimum `m₁` and saddle `q`, and a smooth `PartialDiffeomorph` `Φ` from an open subset of `ℝ × ℝ`
containing `[a', b'] × [-r', r']` into `S` such that `Φ (0, 0) = m₁`, `Φ (t_q, 0) = q`, no other
critical points of `f₁` lie in `Φ([a', b'] × [-r', r'])`, `g(x) = f₁(Φ(x, 0))` decreases on
`[a', 0)` and `(t_q, b']`, increases on `(0, t_q)`, satisfies `g b' < g 0 < g a'`, and
`∂_y(f₁ ∘ Φ)` has the strict sign of `y` throughout `[a', b'] × [-r', r']`. -/
public theorem exists_cancellation_tube
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    ∃ (f₁ : S → ℝ) (m₁ q : S) (a' t_q b' r' : ℝ)
      (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) S ∞),
      IsMorse (𝓡 2) f₁ ∧
      (∀ j, criticalCount (𝓡 2) f₁ j = criticalCount (𝓡 2) f j) ∧
      m₁ ≠ q ∧ mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₁ = 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ q = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ q = 1 ∧
      a' < 0 ∧ 0 < t_q ∧ t_q < b' ∧ 0 < r' ∧
      Icc a' b' ×ˢ Icc (-r') r' ⊆ Φ.source ∧
      Φ (0, 0) = m₁ ∧ Φ (t_q, 0) = q ∧
      (∀ p ∈ Icc a' b' ×ˢ Icc (-r') r',
        mfderiv (𝓡 2) 𝓘(ℝ) f₁ (Φ p) = 0 ↔ p = (0, 0) ∨ p = (t_q, 0)) ∧
      (let h : ℝ × ℝ → ℝ := fun p => f₁ (Φ p)
      let g : ℝ → ℝ := fun x => h (x, 0)
      g b' < g 0 ∧ g 0 < g a' ∧
      (∀ x ∈ Icc a' b',
        (x < 0 → deriv g x < 0) ∧
        (0 < x → x < t_q → 0 < deriv g x) ∧
        (t_q < x → deriv g x < 0)) ∧
      ∀ x ∈ Icc a' b', ∀ y ∈ Icc (-r') r',
        (0 < y → 0 < deriv (fun t => h (x, t)) y) ∧
        (y < 0 → deriv (fun t => h (x, t)) y < 0)) := by
  classical
  obtain ⟨f₁, m₁, q, r₁, r_q, a₁, t_q, b₀, α, V, N, Φ₀, hf₁, hcnt, hmq, hm₁_crit, hm₁_0,
    hq_crit, hq1, hr₁_pos, hr_q_pos, ha₁_neg, htq_pos, hr₁_lt, htq_lt,
    hα_cd, hα_inj₁, hα0, hαq, hfb₀, hfa₁, hderiv_signs, hcrit_iff, hα_vel, hΦ₀_vel,
    hN_arc, hind_m₁, hind_q, hΦ₀_cd, hΦ₀_zero, hdy_h₀_zero, hdyy_m₁, hdyy_q⟩ :=
    exists_transverse_tube_base hf h2
  have htq_lt_b : t_q < b₀ := by linarith
  let h₀ : ℝ × ℝ → ℝ := fun p => f₁ (Φ₀ p)
  have hh₀_cd : ContDiff ℝ ∞ h₀ := contMDiff_iff_contDiff.1 (hf₁.contMDiff.comp hΦ₀_cd)
  -- Step 4: Choose shear constant `C > 0` and build `Φ = Φ₀ ∘ S_C`.
  let g : ℝ → ℝ := fun x => h₀ (x, 0)
  have hg_eq : g = f₁ ∘ α := funext fun x => by
    dsimp only [g, h₀, Function.comp_apply]; rw [hΦ₀_zero x]
  have hg_cd : ContDiff ℝ ∞ g := hh₀_cd.comp (contDiff_id.prodMk contDiff_const)
  have hdg_cd : ContDiff ℝ ∞ (deriv g) := by
    have heq : deriv g = fun s : ℝ => fderiv ℝ g s 1 := funext fun s =>
      ((hg_cd.differentiable (by simp) s).hasFDerivAt.hasDerivAt.deriv).symm
    rw [heq]
    exact (hg_cd.fderiv_right (by simp)).clm_apply contDiff_const
  let K_reg : Set ℝ := Icc (r₁ / 16) (t_q - r_q / 16) ∪ Icc (t_q + r_q / 16) b₀
  have hK_reg_comp : IsCompact K_reg := isCompact_Icc.union isCompact_Icc
  have hK_reg_ne : K_reg.Nonempty := ⟨r₁ / 16, Or.inl ⟨le_rfl, by linarith⟩⟩
  obtain ⟨x_μ, hx_μ_mem, hx_μ_min⟩ := hK_reg_comp.exists_isMinOn hK_reg_ne
    (hdg_cd.continuous.pow 2).continuousOn
  have hμ_pos : 0 < (deriv g x_μ) ^ 2 := by
    apply sq_pos_of_ne_zero
    rw [hg_eq]
    rcases hx_μ_mem with hL | hR
    · exact ((hderiv_signs x_μ ⟨by linarith [hL.1], by linarith [hL.2]⟩).2.1
        (by linarith [hL.1]) (by linarith [hL.2])).ne'
    · exact ((hderiv_signs x_μ ⟨by linarith [hR.1], hR.2⟩).2.2 (by linarith [hR.1])).ne
  set μ : ℝ := (deriv g x_μ) ^ 2
  let dyy₀ : ℝ → ℝ := fun x => fderiv ℝ (fun p => fderiv ℝ h₀ p (0, 1)) (x, 0) (0, 1)
  have hdyy₀_cont : Continuous dyy₀ := by
    have hdy_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ h₀ p (0, 1)) :=
      (hh₀_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have h2 : ContDiff ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ h₀ p (0, 1))) :=
      hdy_cd.fderiv_right (by simp)
    exact (h2.clm_apply contDiff_const).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨x_M, _, hx_M_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : a₁ ≤ b₀)) hdyy₀_cont.continuousOn
  let M : ℝ := max 0 (-dyy₀ x_M)
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hdyy₀_ge : ∀ x ∈ Icc a₁ b₀, -M ≤ dyy₀ x := fun x hx => by
    have h1 : dyy₀ x_M ≤ dyy₀ x := hx_M_min hx
    have h2 : -dyy₀ x_M ≤ M := le_max_right _ _
    linarith
  let C : ℝ := (M + 1) / (2 * μ)
  have hC_pos : 0 < C := by positivity
  let S_C : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + C * deriv g p.1 * p.2 ^ 2, p.2)
  have hS_cd : ContDiff ℝ ∞ S_C :=
    (contDiff_fst.add ((contDiff_const.mul (hdg_cd.comp contDiff_fst)).mul
      (contDiff_snd.pow 2))).prodMk contDiff_snd
  let Φ_fun : ℝ × ℝ → S := Φ₀ ∘ S_C
  have hΦ_cd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ_fun := hΦ₀_cd.comp hS_cd.contMDiff
  have hΦ_zero : ∀ x : ℝ, Φ_fun (x, 0) = α x := fun x => by
    dsimp only [Φ_fun, S_C, comp_apply]; simp [hΦ₀_zero]
  -- Step 5: `Φ_fun` is a local diffeomorphism at every `(x, 0)` for `x ∈ [a₁, b₀]`.
  have hSC_fderiv : ∀ x : ℝ,
      HasFDerivAt S_C (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 0) := fun x => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) :=
      hasFDerivAt_fst
    have h2a_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => C * deriv g p.1) :=
      contDiff_const.mul (hdg_cd.comp contDiff_fst)
    have h2a : DifferentiableAt ℝ (fun p : ℝ × ℝ => C * deriv g p.1) (x, 0) :=
      h2a_cd.differentiable (by simp) (x, 0)
    have h2b : HasFDerivAt (fun p : ℝ × ℝ => p.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x, 0) := by
      have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, 0) :=
        hasFDerivAt_snd
      have hsq := hsnd.mul hsnd
      simp only [zero_smul, add_zero] at hsq
      exact hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => sq p.2)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => (C * deriv g p.1) * p.2 ^ 2)
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x, 0) :=
      (h2a.hasFDerivAt.mul h2b).congr_fderiv (by simp)
    have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1 + C * deriv g p.1 * p.2 ^ 2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) :=
      (h1.add h2).congr_fderiv (by simp)
    have hprod := hfst.prodMk
      (hasFDerivAt_snd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, 0))
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    simp
  have hΦ_mfderiv_vec : ∀ x : ℝ, ∀ u v : ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ_fun (x, 0) (u, v) =
        u • V (Φ_fun (x, 0)) + v • N (Φ_fun (x, 0)) := by
    intro x u v
    have hΦ₀_at_x0 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ (x, 0) (u, v) =
        u • V (Φ₀ (x, 0)) + v • N (Φ₀ (x, 0)) := by
      have hmdΦ₀ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ (x, 0) :=
        hΦ₀_cd.mdifferentiable (by simp) (x, 0)
      have h_e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ (x, 0) (1, 0) = V (Φ₀ (x, 0)) := by
        let c1 : ℝ → ℝ × ℝ := fun s => (s, 0)
        have hinl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) c1 x (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
          hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x))
        have hc1 := hmdΦ₀.hasMFDerivAt.comp x hinl
        have hfun_eq : Φ₀ ∘ c1 = α := funext hΦ₀_zero
        have hc2 : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (Φ₀ ∘ c1) x
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V ((Φ₀ ∘ c1) x))) := by
          have hv := hα_vel x
          rw [← hfun_eq] at hv
          exact hv
        have heq := hc1.mfderiv.symm.trans hc2.mfderiv
        have happ := congrArg (fun L => L (1 : ℝ)) heq
        change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ (x, 0) (1, 0) = (1 : ℝ) • V (Φ₀ (x, 0)) at happ
        rw [one_smul] at happ
        exact happ
      have h_e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ (x, 0) (0, 1) = N (Φ₀ (x, 0)) := by
        let c2 : ℝ → ℝ × ℝ := fun t => (x, t)
        have hinr : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) c2 0 (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
          hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0))
        have hc1 := hmdΦ₀.hasMFDerivAt.comp 0 hinr
        have hc2 : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (Φ₀ ∘ c2) 0
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (N (Φ₀ (x, 0)))) :=
          hΦ₀_vel x
        have heq := hc1.mfderiv.symm.trans hc2.mfderiv
        have happ := congrArg (fun L => L (1 : ℝ)) heq
        change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ (x, 0) (0, 1) = (1 : ℝ) • N (Φ₀ (x, 0)) at happ
        rw [one_smul] at happ
        exact happ
      have hsp : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      let dΦ₀ : ℝ × ℝ →L[ℝ] TangentSpace (𝓡 2) (Φ₀ (x, 0)) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ (x, 0)
      have h_e1' : dΦ₀ (1, 0) = V (Φ₀ (x, 0)) := h_e1
      have h_e2' : dΦ₀ (0, 1) = N (Φ₀ (x, 0)) := h_e2
      change dΦ₀ (u, v) = u • V (Φ₀ (x, 0)) + v • N (Φ₀ (x, 0))
      rw [hsp, dΦ₀.map_add, dΦ₀.map_smul, dΦ₀.map_smul, h_e1', h_e2']
    have hSC0 : S_C (x, 0) = (x, 0) := by simp [S_C]
    have hΦ₀_at : ∀ p : ℝ × ℝ, p = (x, 0) →
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ p (u, v) = u • V (Φ₀ p) + v • N (Φ₀ p) := by
      rintro p rfl; exact hΦ₀_at_x0
    have hmdΦ₀_q : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ (S_C (x, 0)) :=
      hΦ₀_cd.mdifferentiable (by simp) (S_C (x, 0))
    have hmdSC : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) S_C (x, 0)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := hasMFDerivAt_iff_hasFDerivAt.2 (hSC_fderiv x)
    have hcomp := (hmdΦ₀_q.hasMFDerivAt.comp (x, 0) hmdSC).mfderiv
    have happ := congrArg (fun L => L (u, v)) hcomp
    change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ_fun (x, 0) (u, v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Φ₀ (S_C (x, 0)) (u, v) at happ
    rw [happ]
    exact hΦ₀_at (S_C (x, 0)) hSC0
  have hΦ_loc : ∀ p ∈ Icc a₁ b₀ ×ˢ ({0} : Set ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ_fun p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hy; subst hy
    refine isLocalDiffeomorphAt_of_injective_mfderiv hΦ_cd.contMDiffOn isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint (by simp) ?_ ?_
    · rw [injective_iff_map_eq_zero]
      rintro ⟨u, v⟩ huv
      rw [hΦ_mfderiv_vec x u v] at huv
      have huv' : u • V (α x) + v • N (α x) = 0 := by
        rw [hΦ_zero x] at huv; exact huv
      by_cases hx0 : x = 0
      · rw [hx0, hα0] at huv'
        obtain ⟨hu0, hv0⟩ := hind_m₁ u v huv'
        exact Prod.ext hu0 hv0
      · by_cases hxq : x = t_q
        · rw [hxq, hαq] at huv'
          obtain ⟨hu0, hv0⟩ := hind_q u v huv'
          exact Prod.ext hu0 hv0
        · have hmvf_V : mvfderiv (𝓡 2) f₁ (α x) (V (α x)) ≠ 0 := by
            have hd : deriv (f₁ ∘ α) x = mvfderiv (𝓡 2) f₁ (α x) (V (α x)) := by
              have h1 := ((hf₁.contMDiff.mdifferentiable (by simp)) (α x)).hasMFDerivAt.comp x
                (hα_vel x)
              have h2 : HasDerivAt (f₁ ∘ α) (mvfderiv (𝓡 2) f₁ (α x) (V (α x))) x := by
                refine hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 ?_)
                refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
                change mfderiv (𝓡 2) 𝓘(ℝ) f₁ (α x) ((1 : ℝ) • V (α x)) =
                  (1 : ℝ) • mvfderiv (𝓡 2) f₁ (α x) (V (α x))
                rw [one_smul, one_smul]; rfl
              exact h2.deriv
            rw [← hd]
            rcases lt_or_gt_of_ne hx0 with hlt0 | hgt0
            · exact ((hderiv_signs x hx).1 hlt0).ne
            · rcases lt_or_gt_of_ne hxq with hltq | hgtq
              · exact ((hderiv_signs x hx).2.1 hgt0 hltq).ne'
              · exact ((hderiv_signs x hx).2.2 hgtq).ne
          have happ := congrArg (mvfderiv (𝓡 2) f₁ (α x)) huv'
          rw [map_add, map_smul, map_smul, map_zero, (hN_arc x hx).1, smul_zero, add_zero,
            smul_eq_mul] at happ
          have hu0 : u = 0 := (mul_eq_zero.1 happ).resolve_right hmvf_V
          rw [hu0, zero_smul, zero_add] at huv'
          have hv0 : v = 0 := (smul_eq_zero.1 huv').resolve_right (hN_arc x hx).2
          exact Prod.ext hu0 hv0
    · simp [Module.finrank_prod]
  -- Step 6: Open injective neighborhood `U` avoiding other critical points and with `∂_y² h ≥ 1/2`.
  have hK_inj : InjOn Φ_fun (Icc a₁ b₀ ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ heq
    rw [mem_singleton_iff] at hy₁ hy₂; subst hy₁; subst hy₂
    rw [hΦ_zero x₁, hΦ_zero x₂] at heq
    exact Prod.ext (hα_inj₁ hx₁ hx₂ heq) rfl
  obtain ⟨U₀, hU₀_open, hK_U₀, hU₀_inj, hU₀_loc⟩ :=
    hK_inj.exists_isOpen_superset_isLocalDiffeomorphOn
      (isCompact_Icc.prod isCompact_singleton) hΦ_loc
  let h : ℝ × ℝ → ℝ := fun p => f₁ (Φ_fun p)
  have hh_cd : ContDiff ℝ ∞ h := contMDiff_iff_contDiff.1 (hf₁.contMDiff.comp hΦ_cd)
  let hy_fun : ℝ × ℝ → ℝ := fun p => fderiv ℝ h p (0, 1)
  let hyy_fun : ℝ × ℝ → ℝ := fun p => fderiv ℝ hy_fun p (0, 1)
  have hhy_cd : ContDiff ℝ ∞ hy_fun := (hh_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hhyy_cont : Continuous hyy_fun :=
    ((hhy_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hhy_zero : ∀ x ∈ Icc a₁ b₀, hy_fun (x, 0) = 0 := fun x hx =>
    (shear_second_y_deriv hh₀_cd C (hdy_h₀_zero x hx)).1
  have hhyy_ge_one : ∀ x ∈ Icc a₁ b₀, 1 ≤ hyy_fun (x, 0) := by
    intro x hx
    have heq := (shear_second_y_deriv hh₀_cd C (hdy_h₀_zero x hx)).2
    change hyy_fun (x, 0) = 2 * C * (deriv g x) ^ 2 + dyy₀ x at heq
    rw [heq]
    by_cases h1 : x ≤ r₁ / 16
    · dsimp only [dyy₀]; rw [hdyy_m₁ x ⟨hx.1, h1⟩]; nlinarith only [hC_pos, sq_nonneg (deriv g x)]
    · push Not at h1
      by_cases h2 : t_q - r_q / 16 ≤ x ∧ x ≤ t_q + r_q / 16
      · dsimp only [dyy₀]; rw [hdyy_q x h2]; nlinarith only [hC_pos, sq_nonneg (deriv g x)]
      · have hx_reg : x ∈ K_reg := by
          rcases lt_or_ge x (t_q - r_q / 16) with hL | hR
          · exact Or.inl ⟨h1.le, hL.le⟩
          · have hR' : t_q + r_q / 16 < x := by
              by_contra hle; exact h2 ⟨hR, not_lt.1 hle⟩
            exact Or.inr ⟨hR'.le, hx.2⟩
        have hμ_le : μ ≤ (deriv g x) ^ 2 := hx_μ_min hx_reg
        have h2C : 2 * C * μ = M + 1 := by dsimp only [C]; field_simp
        have hdyy_lb := hdyy₀_ge x hx
        nlinarith only [hC_pos, hμ_le, h2C, hdyy_lb]
  let C_other : Set S := criticalPoints (𝓡 2) f₁ \ {m₁, q}
  have hC_other_closed : IsClosed C_other :=
    (hf₁.finite_criticalPoints.subset sdiff_subset).isClosed
  let U : Set (ℝ × ℝ) := U₀ ∩ Φ_fun ⁻¹' C_otherᶜ ∩ hyy_fun ⁻¹' Ioi (1 / 2)
  have hU_open : IsOpen U :=
    (hU₀_open.inter (hC_other_closed.isOpen_compl.preimage hΦ_cd.continuous)).inter
      (isOpen_Ioi.preimage hhyy_cont)
  have hK_U : Icc a₁ b₀ ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hy; subst hy
    refine ⟨⟨hK_U₀ ⟨hx, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨hcrit, hnot⟩
      rw [hΦ_zero x] at hcrit
      have hcrit' : mfderiv (𝓡 2) 𝓘(ℝ) f₁ (α x) = 0 :=
        mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit
      rcases (hcrit_iff x hx).1 hcrit' with hx0 | hxq
      · apply hnot; left; rw [hx0, hΦ_zero 0]; exact hα0
      · apply hnot; right; rw [hxq, hΦ_zero t_q, hαq]; rfl
    · change (1 / 2 : ℝ) < hyy_fun (x, 0)
      linarith [hhyy_ge_one x hx]
  have hU_sub_U₀ : U ⊆ U₀ := fun p hp => hp.1.1
  -- Tube lemma: find `r' > 0` with `Icc a₁ b₀ ×ˢ Icc (-r') r' ⊆ U`.
  obtain ⟨r', hr'_pos, hr'_sub⟩ : ∃ r' : ℝ, 0 < r' ∧ Icc a₁ b₀ ×ˢ Icc (-r') r' ⊆ U := by
    have htube : ∀ x ∈ Icc a₁ b₀, ∃ δ > 0, ball (x, (0 : ℝ)) δ ⊆ U := fun x hx =>
      Metric.isOpen_iff.1 hU_open (x, 0) (hK_U ⟨hx, rfl⟩)
    choose δ_x hδ_pos hδ_sub using fun x : Icc a₁ b₀ => htube x.1 x.2
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
      (fun x : Icc a₁ b₀ => ball x.1 (δ_x x / 2)) (fun _ => isOpen_ball)
      (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos (hδ_pos ⟨x, hx⟩))⟩)
    have ht_ne : t.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (0 : ℝ) ∈ Icc a₁ b₀ := ⟨ha₁_neg.le, htq_pos.le.trans htq_lt_b.le⟩
      have := ht h0; simp [hempty] at this
    obtain ⟨x_min, hx_min_t, hmin⟩ := t.exists_min_image (fun x => δ_x x / 2) ht_ne
    refine ⟨δ_x x_min / 4, by have := hδ_pos x_min; positivity, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hcov := ht hx
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨xi, hxi_t, hxi_ball⟩ := hcov
    have hle : δ_x x_min / 2 ≤ δ_x xi / 2 := hmin xi hxi_t
    refine hδ_sub xi ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(Metric.mem_ball.1 hxi_ball).trans (by have := hδ_pos xi; linarith), ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hy.1, hy.2, hle, hδ_pos x_min]
  have hU_loc : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ_fun U :=
    fun p => hU₀_loc ⟨p.1, hU_sub_U₀ p.2⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) S ∞ :=
    hU_loc.partialDiffeomorphOfInjOn hU_open (hU₀_inj.mono hU_sub_U₀)
  have hΦ_src : Φ.source = U :=
    hU_loc.partialDiffeomorphOfInjOn_source hU_open (hU₀_inj.mono hU_sub_U₀)
  have hΦ_coe : ∀ p, Φ p = Φ_fun p := fun p =>
    congrFun (hU_loc.coe_partialDiffeomorphOfInjOn hU_open (hU₀_inj.mono hU_sub_U₀)) p
  have hΦ_00 : Φ (0, 0) = m₁ := by rw [hΦ_coe, hΦ_zero 0]; exact hα0
  have hΦ_tq0 : Φ (t_q, 0) = q := by rw [hΦ_coe, hΦ_zero t_q]; exact hαq
  refine ⟨f₁, m₁, q, a₁, t_q, b₀, r', Φ, hf₁, hcnt, hmq, hm₁_crit, hm₁_0, hq_crit, hq1,
    ha₁_neg, htq_pos, htq_lt_b, hr'_pos, hΦ_src.symm ▸ hr'_sub, hΦ_00, hΦ_tq0, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    constructor
    · intro hcrit
      rw [hΦ_coe] at hcrit
      have hpU := hr'_sub hp
      have hnot : Φ_fun p ∉ C_other := hpU.1.2
      have hmq_or : Φ_fun p = m₁ ∨ Φ_fun p = q := by
        by_contra hneither; push Not at hneither
        exact hnot ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hcrit,
          by simp [hneither.1, hneither.2]⟩
      rcases hmq_or with hm | hq'
      · left; exact hU₀_inj (hU_sub_U₀ hpU) (hU_sub_U₀ (hK_U ⟨⟨ha₁_neg.le, by linarith⟩, rfl⟩))
          (hm.trans (hΦ_coe (0, 0) ▸ hΦ_00).symm)
      · right; exact hU₀_inj (hU_sub_U₀ hpU) (hU_sub_U₀ (hK_U ⟨⟨by linarith, htq_lt_b.le⟩, rfl⟩))
          (hq'.trans (hΦ_coe (t_q, 0) ▸ hΦ_tq0).symm)
    · rintro (rfl | rfl)
      · rw [hΦ_00]; exact hm₁_crit
      · rw [hΦ_tq0]; exact hq_crit
  · change f₁ (Φ (b₀, 0)) < f₁ (Φ (0, 0))
    rw [hΦ_coe, hΦ_coe, hΦ_zero b₀, hΦ_zero 0, hα0]; exact hfb₀
  · change f₁ (Φ (0, 0)) < f₁ (Φ (a₁, 0))
    rw [hΦ_coe, hΦ_coe, hΦ_zero 0, hα0, hΦ_zero a₁]; exact hfa₁
  · intro x hx
    have hfun : (fun s => f₁ (Φ (s, 0))) = f₁ ∘ α := funext fun s => by
      change f₁ (Φ (s, 0)) = f₁ (α s); rw [hΦ_coe, hΦ_zero s]
    rw [hfun]; exact hderiv_signs x hx
  · intro x hx y hy
    have hfun_y : (fun t => f₁ (Φ (x, t))) = fun t => h (x, t) := funext fun t => by
      dsimp only [h]; rw [hΦ_coe]
    have hmono : StrictMonoOn (fun t => hy_fun (x, t)) (Icc (-r') r') := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hhy_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun t ht => ?_
      rw [interior_Icc] at ht
      rw [partial_y_eq_fderiv hhy_cd x t]
      have hpos : (1 / 2 : ℝ) < hyy_fun (x, t) := (hr'_sub ⟨hx, Ioo_subset_Icc_self ht⟩).2
      linarith
    have h0 : hy_fun (x, 0) = 0 := hhy_zero x hx
    have h0mem : (0 : ℝ) ∈ Icc (-r') r' := ⟨by linarith, by linarith⟩
    refine ⟨fun hy_pos => ?_, fun hy_neg => ?_⟩
    · change 0 < deriv (fun t => f₁ (Φ (x, t))) y
      rw [hfun_y, partial_y_eq_fderiv hh_cd x y]
      have hlt := hmono h0mem hy hy_pos
      dsimp only at hlt
      rwa [h0] at hlt
    · change deriv (fun t => f₁ (Φ (x, t))) y < 0
      rw [hfun_y, partial_y_eq_fderiv hh_cd x y]
      have hlt := hmono hy h0mem hy_neg
      dsimp only at hlt
      rwa [h0] at hlt

end TauCeti
