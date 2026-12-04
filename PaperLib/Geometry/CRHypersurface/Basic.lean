module

public import PaperLib.Analysis.Analytic.Submanifold
public import PaperLib.Topology.Dimension.NowhereDense
public import Mathlib.Analysis.RCLike.Extend
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Smooth Real-Analytic CR Hypersurfaces and Intrinsic CR Tangent Hyperplanes

Foundational infrastructure for geometrically smooth real-analytic Cauchy–Riemann (CR)
hypersurfaces $M \subseteq \mathbb{C}^n \times \mathbb{C}$, their $(2n + 1)$-dimensional manifold
structure, and their real and CR tangent hyperplanes:

- Canonical real-linear coordinate equivalence `TauCeti.realCoordEquivCn1` and `n = 1` scalar
  equivalence `TauCeti.equivFinOneCn1`.
- `TauCeti.IsRealAnalyticCRHypersurface`, local real-analytic defining function characterization
  `TauCeti.isRealAnalyticCRHypersurface_iff_exists_definingFun`, local closedness, canonical
  $(2n + 1)$-manifold `ChartedSpace` structure `TauCeti.IsRealAnalyticCRHypersurface.chartedSpace`,
  and Lebesgue covering dimension `TauCeti.IsRealAnalyticCRHypersurface.coveringDim_eq`.
- Intrinsic real and CR tangent spaces `TauCeti.realTangentSpaceCn1` and
  `TauCeti.crHypersurfaceTangent`, kernel characterizations via local defining functions, and
  complex dimension $n$ (`TauCeti.IsRealAnalyticCRHypersurface.finrank_crHypersurfaceTangent`).

## Main declarations

- `TauCeti.equivFinOneCn1`, `TauCeti.realCoordEquivCn1`, `TauCeti.IsRealAnalyticCRHypersurface`,
  `TauCeti.surjective_of_ne_zero_clm`,
  `TauCeti.isRealAnalyticCRHypersurface_iff_exists_definingFun`,
  `TauCeti.IsRealAnalyticCRHypersurface.isLocallyClosed`,
  `TauCeti.IsRealAnalyticCRHypersurface.chartedSpace`,
  `TauCeti.IsRealAnalyticCRHypersurface.coveringDim_eq`.
- `TauCeti.realTangentSpaceCn1`, `TauCeti.crHypersurfaceTangent`,
  `TauCeti.realTangentSpaceCn1_eq_ker_fderiv`,
  `TauCeti.crHypersurfaceTangent_eq_ker_extendRCLike`,
  `TauCeti.IsRealAnalyticCRHypersurface.finrank_crHypersurfaceTangent`.
-/

@[expose] public section

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- Continuous $\mathbb{C}$-linear equivalence identifying $(\mathrm{Fin}\, 1 \to \mathbb{C}) \times
\mathbb{C}$ with $\mathbb{C} \times \mathbb{C}$. -/
def equivFinOneCn1 : ((Fin 1 → ℂ) × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun p := (p.1 0, p.2)
  invFun q := (fun _ ↦ q.1, q.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Prod.ext (funext fun j ↦ by fin_cases j; rfl) rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_apply 0).comp continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_pi fun _ ↦ continuous_fst).prodMk continuous_snd

@[simp]
theorem equivFinOneCn1_apply (p : (Fin 1 → ℂ) × ℂ) :
    equivFinOneCn1 p = (p.1 0, p.2) := rfl

@[simp]
theorem equivFinOneCn1_symm_apply (q : ℂ × ℂ) :
    equivFinOneCn1.symm q = (fun _ ↦ q.1, q.2) := rfl

/-- Real-linear equivalence packing $(z, w) \in (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$
into a single tuple in $\mathrm{Fin}\, (n + 1) \to \mathbb{C}$ via `Fin.snoc`. -/
def snocLinearEquivCn1 (n : ℕ) : ((Fin n → ℂ) × ℂ) ≃ₗ[ℝ] (Fin (n + 1) → ℂ) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun j ↦ f (Fin.castSucc j), f (Fin.last n))
  map_add' p q := by
    ext μ; exact Fin.lastCases (by simp) (fun j ↦ by simp) μ
  map_smul' c p := by
    ext μ; exact Fin.lastCases (by simp) (fun j ↦ by simp) μ
  left_inv p := Prod.ext (funext fun j ↦ by simp) (by simp)
  right_inv f := by
    ext μ; exact Fin.lastCases (by simp) (fun j ↦ by simp) μ

/-- Real-linear equivalence interleaving real and imaginary parts of a complex $m$-tuple into a
real $(2m)$-tuple. -/
def complexTupleRealEquiv (m : ℕ) : (Fin m → ℂ) ≃ₗ[ℝ] (Fin (2 * m) → ℝ) where
  toFun f i :=
    if i.val % 2 = 0 then (f ⟨i.val / 2, by omega⟩).re else (f ⟨i.val / 2, by omega⟩).im
  invFun g μ := ⟨g ⟨2 * μ.val, by omega⟩, g ⟨2 * μ.val + 1, by omega⟩⟩
  map_add' f₁ f₂ := by
    ext i; by_cases h : i.val % 2 = 0 <;> simp [h]
  map_smul' c f := by
    ext i; by_cases h : i.val % 2 = 0 <;> simp [h, Complex.real_smul]
  left_inv f := by
    ext μ
    apply Complex.ext
    · change (if (2 * μ.val) % 2 = 0 then (f ⟨(2 * μ.val) / 2, _⟩).re else _) = (f μ).re
      have h1 : (2 * μ.val) / 2 = μ.val := by omega
      simp [h1]
    · change (if (2 * μ.val + 1) % 2 = 0 then _ else (f ⟨(2 * μ.val + 1) / 2, _⟩).im) = (f μ).im
      have h1 : (2 * μ.val + 1) / 2 = μ.val := by omega
      simp [h1]
  right_inv g := by
    ext i
    dsimp only
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- Canonical continuous $\mathbb{R}$-linear equivalence identifying
$(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ with $\mathrm{Fin}\, (2n + 2) \to \mathbb{R}$
by interleaving real and imaginary parts of $(z_0, \dots, z_{n-1}, w)$. -/
noncomputable def realCoordEquivCn1 (n : ℕ) :
    ((Fin n → ℂ) × ℂ) ≃L[ℝ] (Fin (2 * n + 2) → ℝ) :=
  ((snocLinearEquivCn1 n).trans (complexTupleRealEquiv (n + 1))).toContinuousLinearEquiv

/-- A subset $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ is a *smooth
real-analytic CR hypersurface* if it is a $(2n + 1)$-dimensional real-analytic submanifold of
$(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ modeled over $\mathbb{R}$. -/
def IsRealAnalyticCRHypersurface (n : ℕ) (M : Set ((Fin n → ℂ) × ℂ)) : Prop :=
  IsMAnalyticSubmanifold 𝓘(ℝ, (Fin n → ℂ) × ℂ) (realCoordEquivCn1 n) (2 * n + 1) M

theorem isRealAnalyticCRHypersurface_def (n : ℕ) (M : Set ((Fin n → ℂ) × ℂ)) :
    IsRealAnalyticCRHypersurface n M ↔
      IsMAnalyticSubmanifold 𝓘(ℝ, (Fin n → ℂ) × ℂ) (realCoordEquivCn1 n) (2 * n + 1) M :=
  Iff.rfl

/-- Characterization of `IsRealAnalyticCRHypersurface` via `IsAnalyticSubmanifold` in
$\mathbb{R}^{2n+2}$. -/
theorem isRealAnalyticCRHypersurface_iff_isAnalyticSubmanifold {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} :
    IsRealAnalyticCRHypersurface n M ↔
      IsAnalyticSubmanifold (2 * n + 1) (realCoordEquivCn1 n '' M) := by
  rw [isRealAnalyticCRHypersurface_def, isMAnalyticSubmanifold_model_iff]

/-- Every smooth real-analytic CR hypersurface is nonempty. -/
theorem IsRealAnalyticCRHypersurface.nonempty {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    (hM : IsRealAnalyticCRHypersurface n M) : M.Nonempty :=
  IsMAnalyticSubmanifold.nonempty hM

/-- Nonempty intersection of a smooth real-analytic CR hypersurface with an open set is again a
smooth real-analytic CR hypersurface. -/
theorem IsRealAnalyticCRHypersurface.inter_isOpen {n : ℕ} {M U : Set ((Fin n → ℂ) × ℂ)}
    (hM : IsRealAnalyticCRHypersurface n M) (hU : IsOpen U) (hne : (M ∩ U).Nonempty) :
    IsRealAnalyticCRHypersurface n (M ∩ U) :=
  IsMAnalyticSubmanifold.inter hM hU hne

/-- Every smooth real-analytic CR hypersurface is locally closed in
$(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$. -/
theorem IsRealAnalyticCRHypersurface.isLocallyClosed {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    (hM : IsRealAnalyticCRHypersurface n M) : IsLocallyClosed M := by
  have hsub := isRealAnalyticCRHypersurface_iff_isAnalyticSubmanifold.mp hM
  have hpre : M = realCoordEquivCn1 n ⁻¹' (realCoordEquivCn1 n '' M) :=
    ((realCoordEquivCn1 n).injective.preimage_image M).symm
  rw [hpre]
  exact hsub.isLocallyClosed.preimage (realCoordEquivCn1 n).continuous

/-- Any nonzero continuous $\mathbb{R}$-linear functional on a real normed space is surjective. -/
theorem surjective_of_ne_zero_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} (hL : L ≠ 0) : Function.Surjective L := by
  have hv : ∃ v, L v ≠ 0 := by
    by_contra! hall
    exact hL (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hv
  intro r
  exact ⟨(r / L v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

/-- **Local defining-function characterization of smooth real-analytic CR hypersurfaces.**
$M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ is a smooth real-analytic CR
hypersurface if and only if $M$ is nonempty and around every $x \in M$ there exist an open
neighborhood $V \ni x$ and a real-analytic function $\rho$ on $V$ such that
$M \cap V = \{y \in V \mid \rho(y) = 0\}$ and $\mathrm{D}\rho(x) \ne 0$. -/
theorem isRealAnalyticCRHypersurface_iff_exists_definingFun {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} :
    IsRealAnalyticCRHypersurface n M ↔
      M.Nonempty ∧ ∀ x ∈ M, ∃ (V : Set ((Fin n → ℂ) × ℂ)) (ρ : (Fin n → ℂ) × ℂ → ℝ),
        IsOpen V ∧ x ∈ V ∧ AnalyticOnNhd ℝ ρ V ∧
        M ∩ V = {y ∈ V | ρ y = 0} ∧ fderiv ℝ ρ x ≠ 0 := by
  rw [isRealAnalyticCRHypersurface_iff_isAnalyticSubmanifold]
  let e := realCoordEquivCn1 n
  constructor
  · intro hM
    refine ⟨?_, fun x hxM ↦ ?_⟩
    · rcases hM.nonempty with ⟨_, x, hx, rfl⟩; exact ⟨x, hx⟩
    · obtain ⟨φ, hxφ, hφ⟩ := hM.exists_isAnalyticChart (e x) ⟨x, hxM, rfl⟩
      let idx : Fin (2 * n + 2) := Fin.last (2 * n + 1)
      let π : (Fin (2 * n + 2) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj idx
      let V : Set ((Fin n → ℂ) × ℂ) := e ⁻¹' φ.source
      let ρ : (Fin n → ℂ) × ℂ → ℝ := fun y ↦ π (φ (e y))
      have hVo : IsOpen V := φ.open_source.preimage e.continuous
      have hxV : x ∈ V := hxφ
      have hρ_an : AnalyticOnNhd ℝ ρ V := fun y hy ↦
        (π.analyticAt _).comp ((hφ.analyticOnNhd (e y) hy).comp (e.analyticAt y))
      have hset : M ∩ V = {y ∈ V | ρ y = 0} := by
        ext y
        simp only [mem_inter_iff, mem_ofPred_eq, V, ρ, π, ContinuousLinearMap.proj_apply]
        constructor
        · rintro ⟨hyM, hyφ⟩
          exact ⟨hyφ, (hφ.mem_iff hyφ).mp ⟨y, hyM, rfl⟩ idx (by simp [idx])⟩
        · rintro ⟨hyφ, h0⟩
          have himg : e y ∈ e '' M := (hφ.mem_iff hyφ).mpr fun i hi ↦ by
            have hi_eq : i = idx := Fin.ext (by have := i.isLt; simp [idx]; omega)
            rwa [hi_eq]
          exact ⟨e.injective.mem_set_image.mp himg, hyφ⟩
      have hfderiv_ne : fderiv ℝ ρ x ≠ 0 := by
        let u₀ := φ (e x)
        have hu₀ : u₀ ∈ φ.target := φ.map_source hxφ
        have hright : (φ ∘ φ.symm) =ᶠ[𝓝 u₀] id := by
          filter_upwards [φ.open_target.mem_nhds hu₀] with u hu using φ.right_inv hu
        have hd_φ : HasFDerivAt φ (fderiv ℝ φ (e x)) (e x) :=
          (hφ.analyticOnNhd (e x) hxφ).differentiableAt.hasFDerivAt
        have hd_symm : HasFDerivAt φ.symm (fderiv ℝ φ.symm u₀) u₀ :=
          (hφ.analyticOnNhd_symm u₀ hu₀).differentiableAt.hasFDerivAt
        have heq_pt : φ.symm u₀ = e x := φ.left_inv hxφ
        have hd_φ' : HasFDerivAt φ (fderiv ℝ φ (e x)) (φ.symm u₀) := by
          rwa [heq_pt]
        have hd_comp : HasFDerivAt (φ ∘ φ.symm)
            ((fderiv ℝ φ (e x)).comp (fderiv ℝ φ.symm u₀)) u₀ :=
          hd_φ'.comp u₀ hd_symm
        have hid := hd_comp.unique ((hasFDerivAt_id u₀).congr_of_eventuallyEq hright)
        have hd_ρ : HasFDerivAt ρ
            (π.comp ((fderiv ℝ φ (e x)).comp e.toContinuousLinearMap)) x :=
          π.hasFDerivAt.comp x (hd_φ.comp x e.hasFDerivAt)
        intro h0
        have hval : fderiv ℝ ρ x (e.symm (fderiv ℝ φ.symm u₀ (Pi.single idx 1))) = 1 := by
          rw [hd_ρ.fderiv]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            e.apply_symm_apply]
          have h1 := ContinuousLinearMap.ext_iff.mp hid (Pi.single idx 1)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
          rw [h1]
          simp [π]
        rw [h0] at hval
        simp at hval
      exact ⟨V, ρ, hVo, hxV, hρ_an, hset, hfderiv_ne⟩
  · rintro ⟨hne, hloc⟩
    refine isAnalyticSubmanifold_of_locally_isAnalyticSubmanifold (hne.image e) ?_
    rintro _ ⟨x, hxM, rfl⟩
    obtain ⟨V, ρ, hVo, hxV, hρ_an, hset, hfd_ne⟩ := hloc x hxM
    have hcont_fd : ContinuousOn (fun y ↦ fderiv ℝ ρ y) V :=
      fun y hy ↦ (hρ_an y hy).fderiv.continuousAt.continuousWithinAt
    let V' : Set ((Fin n → ℂ) × ℂ) := {y ∈ V | fderiv ℝ ρ y ≠ 0}
    have hV'o : IsOpen V' := hcont_fd.isOpen_inter_preimage hVo isOpen_ne
    have hxV' : x ∈ V' := ⟨hxV, hfd_ne⟩
    let U : Set (Fin (2 * n + 2) → ℝ) := e.symm ⁻¹' V'
    have hUo : IsOpen U := hV'o.preimage e.symm.continuous
    have hxeU : e x ∈ U := by simpa [U] using hxV'
    let F : (Fin (2 * n + 2) → ℝ) → Fin 1 → ℝ := fun u _ ↦ ρ (e.symm u)
    have hF_an : AnalyticOnNhd ℝ F U := fun u hu ↦
      analyticAt_pi_iff.mpr fun _ ↦ (hρ_an (e.symm u) hu.1).comp (e.symm.analyticAt u)
    have hU_eq : (e '' M) ∩ U = {u ∈ U | F u = 0} := by
      ext u
      constructor
      · rintro ⟨⟨y, hyM, rfl⟩, hyU⟩
        have hyV' : y ∈ V' := by simpa [U] using hyU
        have hy0 : y ∈ {z ∈ V | ρ z = 0} := hset ▸ ⟨hyM, hyV'.1⟩
        exact ⟨hyU, funext fun _ ↦ by simpa [F] using hy0.2⟩
      · rintro ⟨huV', h0⟩
        have hmem : e.symm u ∈ M ∩ V := hset.symm ▸ ⟨huV'.1, congr_fun h0 0⟩
        exact ⟨⟨e.symm u, hmem.1, e.apply_symm_apply u⟩, huV'⟩
    have hsurj : ∀ u ∈ U, F u = 0 → Function.Surjective (fderiv ℝ F u) := by
      intro u hu _ w
      obtain ⟨v, hv⟩ := surjective_of_ne_zero_clm hu.2 (w 0)
      have hdF : HasFDerivAt F
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦
            (fderiv ℝ ρ (e.symm u)).comp e.symm.toContinuousLinearMap) u := by
        have h1 := (hρ_an (e.symm u) hu.1).differentiableAt.hasFDerivAt.comp u e.symm.hasFDerivAt
        exact hasFDerivAt_pi.mpr fun _ ↦ h1
      refine ⟨e v, ?_⟩
      ext j; fin_cases j
      simp [hdF.fderiv, hv]
    have hsub : IsAnalyticSubmanifold (2 * n + 1) ((e '' M) ∩ U) := by
      have hk : 1 ≤ 2 * n + 2 := by omega
      have hdim : 2 * n + 2 - 1 = 2 * n + 1 := by omega
      rw [hU_eq, ← hdim]
      exact isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv hk hUo hF_an
        ⟨e x, hU_eq ▸ ⟨⟨x, hxM, rfl⟩, hxeU⟩⟩ hsurj
    exact ⟨U, hUo, hxeU, hsub⟩

/-- Continuous $\mathbb{R}$-linear projection onto the first $2n + 1$ real coordinates in
`EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
noncomputable def sliceProjCR (n : ℕ) :
    (Fin (2 * n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  (EuclideanSpace.equiv (Fin (2 * n + 1)) ℝ).symm.toContinuousLinearMap.comp
    (firstCoords ℝ (2 * n + 2) (2 * n + 1))

/-- Continuous $\mathbb{R}$-linear inclusion of `EuclideanSpace ℝ (Fin (2 * n + 1))` into
$\mathrm{Fin}\, (2n + 2) \to \mathbb{R}$ by padding the last coordinate with $0$. -/
noncomputable def sliceInclCR (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] (Fin (2 * n + 2) → ℝ) :=
  (firstCoords ℝ (2 * n + 1) (2 * n + 2)).comp
    (EuclideanSpace.equiv (Fin (2 * n + 1)) ℝ).toContinuousLinearMap

private lemma sliceProjCR_sliceInclCR (n : ℕ) (u : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    sliceProjCR n (sliceInclCR n u) = u := by
  simp only [sliceProjCR, sliceInclCR, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, firstCoords_firstCoords_of_le (show 2 * n + 1 ≤ 2 * n + 2 by
      omega), ContinuousLinearEquiv.symm_apply_apply]

private lemma sliceInclCR_sliceProjCR (n : ℕ) (w : Fin (2 * n + 2) → ℝ) :
    sliceInclCR n (sliceProjCR n w) =
      firstCoords ℝ (2 * n + 1) (2 * n + 2) (firstCoords ℝ (2 * n + 2) (2 * n + 1) w) := by
  simp only [sliceInclCR, sliceProjCR, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- Points in the $(2n + 1)$-dimensional slice of a straightening chart target pull back into
$M$. -/
theorem mem_image_of_sliceInclCR_mem_target {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    {φ : OpenPartialHomeomorph (Fin (2 * n + 2) → ℝ) (Fin (2 * n + 2) → ℝ)}
    (hφ : IsAnalyticChart (2 * n + 1) (realCoordEquivCn1 n '' M) φ)
    {u : EuclideanSpace ℝ (Fin (2 * n + 1))} (hu : sliceInclCR n u ∈ φ.target) :
    (realCoordEquivCn1 n).symm (φ.symm (sliceInclCR n u)) ∈ M := by
  have himg : φ.symm (sliceInclCR n u) ∈ realCoordEquivCn1 n '' M := by
    refine (hφ.mem_iff (φ.map_target hu)).mpr fun i hi ↦ ?_
    rw [φ.right_inv hu]
    exact firstCoords_apply_of_le _ hi
  rcases himg with ⟨y, hyM, hy_eq⟩
  have h1 := congr_arg (realCoordEquivCn1 n).symm hy_eq
  rw [(realCoordEquivCn1 n).symm_apply_apply] at h1
  exact h1 ▸ hyM

/-- Totalized inverse map for a $(2n + 1)$-dimensional slice chart on `↥M`. -/
noncomputable def crSliceInvFun {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)} (p₀ : ↥M)
    {φ : OpenPartialHomeomorph (Fin (2 * n + 2) → ℝ) (Fin (2 * n + 2) → ℝ)}
    (hφ : IsAnalyticChart (2 * n + 1) (realCoordEquivCn1 n '' M) φ)
    (u : EuclideanSpace ℝ (Fin (2 * n + 1))) : ↥M :=
  @dite _ (sliceInclCR n u ∈ φ.target) (Classical.propDecidable _)
    (fun hu ↦ ⟨(realCoordEquivCn1 n).symm (φ.symm (sliceInclCR n u)),
      mem_image_of_sliceInclCR_mem_target hφ hu⟩)
    (fun _ ↦ p₀)

private lemma crSliceInvFun_of_mem {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)} (p₀ : ↥M)
    {φ : OpenPartialHomeomorph (Fin (2 * n + 2) → ℝ) (Fin (2 * n + 2) → ℝ)}
    (hφ : IsAnalyticChart (2 * n + 1) (realCoordEquivCn1 n '' M) φ)
    {u : EuclideanSpace ℝ (Fin (2 * n + 1))} (hu : sliceInclCR n u ∈ φ.target) :
    crSliceInvFun p₀ hφ u =
      ⟨(realCoordEquivCn1 n).symm (φ.symm (sliceInclCR n u)),
        mem_image_of_sliceInclCR_mem_target hφ hu⟩ := by
  classical
  simp [crSliceInvFun, hu]

/-- Slice `OpenPartialHomeomorph` on `↥M` induced by an ambient straightening chart `φ`. -/
noncomputable def crSliceChart {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)} (p₀ : ↥M)
    {φ : OpenPartialHomeomorph (Fin (2 * n + 2) → ℝ) (Fin (2 * n + 2) → ℝ)}
    (hφ : IsAnalyticChart (2 * n + 1) (realCoordEquivCn1 n '' M) φ) :
    OpenPartialHomeomorph ↥M (EuclideanSpace ℝ (Fin (2 * n + 1))) where
  toFun y := sliceProjCR n (φ (realCoordEquivCn1 n y.1))
  invFun := crSliceInvFun p₀ hφ
  source := {y : ↥M | realCoordEquivCn1 n y.1 ∈ φ.source}
  target := {u : EuclideanSpace ℝ (Fin (2 * n + 1)) | sliceInclCR n u ∈ φ.target}
  map_source' y hy := by
    change sliceInclCR n (sliceProjCR n (φ (realCoordEquivCn1 n y.1))) ∈ φ.target
    rw [sliceInclCR_sliceProjCR, hφ.firstCoords_firstCoords_apply hy ⟨y.1, y.2, rfl⟩]
    exact φ.map_source hy
  map_target' u hu := by
    change realCoordEquivCn1 n (crSliceInvFun p₀ hφ u).1 ∈ φ.source
    rw [crSliceInvFun_of_mem p₀ hφ hu]
    simpa using φ.map_target hu
  left_inv' y hy := by
    have heq : sliceInclCR n (sliceProjCR n (φ (realCoordEquivCn1 n y.1))) =
        φ (realCoordEquivCn1 n y.1) :=
      (sliceInclCR_sliceProjCR n _).trans (hφ.firstCoords_firstCoords_apply hy ⟨y.1, y.2, rfl⟩)
    have htgt : sliceInclCR n (sliceProjCR n (φ (realCoordEquivCn1 n y.1))) ∈ φ.target := by
      rw [heq]; exact φ.map_source hy
    rw [crSliceInvFun_of_mem p₀ hφ htgt]
    ext1
    simp [heq, φ.left_inv hy]
  right_inv' u hu := by
    rw [crSliceInvFun_of_mem p₀ hφ hu]
    simp [φ.right_inv hu, sliceProjCR_sliceInclCR]
  open_source :=
    φ.open_source.preimage ((realCoordEquivCn1 n).continuous.comp continuous_subtype_val)
  open_target := φ.open_target.preimage (sliceInclCR n).continuous
  continuousOn_toFun := by
    refine (sliceProjCR n).continuous.comp_continuousOn ?_
    exact φ.continuousOn.comp
      ((realCoordEquivCn1 n).continuous.comp continuous_subtype_val).continuousOn fun _ hy ↦ hy
  continuousOn_invFun := by
    let T : Set (EuclideanSpace ℝ (Fin (2 * n + 1))) := {u | sliceInclCR n u ∈ φ.target}
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont_sub : Continuous (T.domRestrict fun u ↦ φ.symm (sliceInclCR n u)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (φ.continuousOn_symm.comp (sliceInclCR n).continuous.continuousOn fun _ hu ↦ hu)
    have hval : Continuous (fun u : ↥T ↦
        (realCoordEquivCn1 n).symm (φ.symm (sliceInclCR n u.1))) :=
      (realCoordEquivCn1 n).symm.continuous.comp hcont_sub
    have heq : T.domRestrict (crSliceInvFun p₀ hφ) =
        (fun u : ↥T ↦ ⟨(realCoordEquivCn1 n).symm (φ.symm (sliceInclCR n u.1)),
          mem_image_of_sliceInclCR_mem_target hφ u.2⟩) := by
      ext1 u
      exact crSliceInvFun_of_mem p₀ hφ u.2
    rw [heq]
    exact hval.subtype_mk _

/-- Canonical $(2n + 1)$-dimensional `ChartedSpace` structure on `↥M` for any smooth real-analytic
CR hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$. -/
@[instance_reducible]
noncomputable def IsRealAnalyticCRHypersurface.chartedSpace {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M) :
    ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) ↥M where
  atlas := range fun x : ↥M ↦
    crSliceChart ⟨hM.nonempty.some, hM.nonempty.some_mem⟩
      ((isRealAnalyticCRHypersurface_iff_isAnalyticSubmanifold.mp hM).exists_isAnalyticChart
        (realCoordEquivCn1 n x.1) ⟨x.1, x.2, rfl⟩).choose_spec.2
  chartAt x :=
    crSliceChart ⟨hM.nonempty.some, hM.nonempty.some_mem⟩
      ((isRealAnalyticCRHypersurface_iff_isAnalyticSubmanifold.mp hM).exists_isAnalyticChart
        (realCoordEquivCn1 n x.1) ⟨x.1, x.2, rfl⟩).choose_spec.2
  mem_chart_source x :=
    ((isRealAnalyticCRHypersurface_iff_isAnalyticSubmanifold.mp hM).exists_isAnalyticChart
      (realCoordEquivCn1 n x.1) ⟨x.1, x.2, rfl⟩).choose_spec.1
  chart_mem_atlas x := ⟨x, rfl⟩

/-- In `hM.chartedSpace`, the ambient inclusion of `(chartAt _ x).symm` is real-analytic on the open
target of `chartAt _ x`. -/
theorem IsRealAnalyticCRHypersurface.analyticOnNhd_chartAt_symm_val {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M) (x : ↥M) :
    let _ := hM.chartedSpace
    AnalyticOnNhd ℝ
      (fun u ↦ ((chartAt (EuclideanSpace ℝ (Fin (2 * n + 1))) x).symm u).1)
      (chartAt (EuclideanSpace ℝ (Fin (2 * n + 1))) x).target := by
  intro _
  let p₀ : ↥M := ⟨hM.nonempty.some, hM.nonempty.some_mem⟩
  let hex := (isRealAnalyticCRHypersurface_iff_isAnalyticSubmanifold.mp hM).exists_isAnalyticChart
    (realCoordEquivCn1 n x.1) ⟨x.1, x.2, rfl⟩
  let φ := hex.choose
  have hφ : IsAnalyticChart (2 * n + 1) (realCoordEquivCn1 n '' M) φ := hex.choose_spec.2
  have hchart : chartAt (EuclideanSpace ℝ (Fin (2 * n + 1))) x = crSliceChart p₀ hφ := rfl
  rw [hchart]
  intro u hu
  have hu' : sliceInclCR n u ∈ φ.target := hu
  let g : EuclideanSpace ℝ (Fin (2 * n + 1)) → (Fin n → ℂ) × ℂ :=
    fun v ↦ (realCoordEquivCn1 n).symm (φ.symm (sliceInclCR n v))
  have hg_an : AnalyticAt ℝ g u :=
    ((realCoordEquivCn1 n).symm.analyticAt _).comp
      ((hφ.analyticOnNhd_symm _ hu').comp ((sliceInclCR n).analyticAt u))
  refine hg_an.congr ?_
  filter_upwards [(φ.open_target.preimage (sliceInclCR n).continuous).mem_nhds hu'] with v hv
  change g v = (crSliceInvFun p₀ hφ v).1
  rw [crSliceInvFun_of_mem p₀ hφ hv]

/-- Every smooth real-analytic CR hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times
\mathbb{C}$ has Lebesgue covering dimension $2n + 1$. -/
theorem IsRealAnalyticCRHypersurface.coveringDim_eq {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    (hM : IsRealAnalyticCRHypersurface n M) :
    coveringDim ↥M = 2 * n + 1 := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 1))) ↥M := hM.chartedSpace
  have _ : Nonempty ↥M := hM.nonempty.to_subtype
  exact ChartedSpace.coveringDim_eq (2 * n + 1) ↥M

/-- Intrinsic $(2n + 1)$-dimensional $\mathbb{R}$-submanifold tangent space of
$M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ at $p$. -/
noncomputable def realTangentSpaceCn1 (n : ℕ) (M : Set ((Fin n → ℂ) × ℂ))
    (p : (Fin n → ℂ) × ℂ) : Submodule ℝ ((Fin n → ℂ) × ℂ) :=
  (submanifoldTangentSpace ℝ (2 * n + 1) (realCoordEquivCn1 n '' M)
    (realCoordEquivCn1 n p)).comap (realCoordEquivCn1 n).toLinearMap

/-- Intrinsic CR tangent space $T_p^{\mathrm{CR}} M = T_p M \cap i T_p M$ of
$M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ at $p$, as a $\mathbb{C}$-linear
subspace of $(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$. -/
noncomputable def crHypersurfaceTangent (n : ℕ) (M : Set ((Fin n → ℂ) × ℂ))
    (p : (Fin n → ℂ) × ℂ) : Submodule ℂ ((Fin n → ℂ) × ℂ) where
  carrier := {v | v ∈ realTangentSpaceCn1 n M p ∧ Complex.I • v ∈ realTangentSpaceCn1 n M p}
  add_mem' {u v} hu hv :=
    ⟨add_mem hu.1 hv.1, by rw [smul_add]; exact add_mem hu.2 hv.2⟩
  zero_mem' := ⟨zero_mem _, by rw [smul_zero]; exact zero_mem _⟩
  smul_mem' c {v} hv := by
    have hcv : ∀ z : ℂ, z • v ∈ realTangentSpaceCn1 n M p := fun z ↦ by
      have hz : z • v = z.re • v + z.im • (Complex.I • v) := by
        calc
          z • v = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • v := by rw [Complex.re_add_im]
          _ = (z.re : ℂ) • v + ((z.im : ℂ) • (Complex.I • v)) := by rw [add_smul, mul_smul]
          _ = z.re • v + z.im • (Complex.I • v) := by simp
      rw [hz]
      exact add_mem (Submodule.smul_mem _ _ hv.1) (Submodule.smul_mem _ _ hv.2)
    exact ⟨hcv c, by rw [← mul_smul]; exact hcv (Complex.I * c)⟩

@[simp]
theorem mem_crHypersurfaceTangent_iff {n : ℕ} {M : Set ((Fin n → ℂ) × ℂ)}
    {p v : (Fin n → ℂ) × ℂ} :
    v ∈ crHypersurfaceTangent n M p ↔
      v ∈ realTangentSpaceCn1 n M p ∧ Complex.I • v ∈ realTangentSpaceCn1 n M p :=
  Iff.rfl

/-- `realTangentSpaceCn1` depends only on the set germ of $M$ at $p$. -/
theorem realTangentSpaceCn1_congr_of_eventuallyEq {n : ℕ} {M₁ M₂ : Set ((Fin n → ℂ) × ℂ)}
    {p : (Fin n → ℂ) × ℂ} (h : M₁ =ᶠ[𝓝 p] M₂) :
    realTangentSpaceCn1 n M₁ p = realTangentSpaceCn1 n M₂ p := by
  let e := realCoordEquivCn1 n
  have hev : (e '' M₁) =ᶠ[𝓝 (e p)] (e '' M₂) := by
    rw [eventuallyEqSet_iff] at h ⊢
    have hlim : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      have ht := (e.symm.continuous.continuousAt (x := e p)).tendsto
      rwa [e.symm_apply_apply] at ht
    filter_upwards [hlim.eventually h] with u hu
    constructor
    · rintro ⟨x, hx₁, rfl⟩
      exact ⟨x, (by simpa using hu : x ∈ M₁ ↔ x ∈ M₂).mp hx₁, rfl⟩
    · rintro ⟨x, hx₂, rfl⟩
      exact ⟨x, (by simpa using hu : x ∈ M₁ ↔ x ∈ M₂).mpr hx₂, rfl⟩
  rw [realTangentSpaceCn1, realTangentSpaceCn1, submanifoldTangentSpace_congr_of_eventuallyEq hev]

/-- `crHypersurfaceTangent` depends only on the set germ of $M$ at $p$. -/
theorem crHypersurfaceTangent_congr_of_eventuallyEq {n : ℕ} {M₁ M₂ : Set ((Fin n → ℂ) × ℂ)}
    {p : (Fin n → ℂ) × ℂ} (h : M₁ =ᶠ[𝓝 p] M₂) :
    crHypersurfaceTangent n M₁ p = crHypersurfaceTangent n M₂ p := by
  ext v
  simp [realTangentSpaceCn1_congr_of_eventuallyEq h]

/-- At any regular point $p \in M$ of a local real-analytic defining function $\rho$ of $M$, the
intrinsic real tangent space $T_p M$ equals $\ker \mathrm{D}\rho(p)$. -/
theorem realTangentSpaceCn1_eq_ker_fderiv {n : ℕ} {M V : Set ((Fin n → ℂ) × ℂ)}
    {ρ : (Fin n → ℂ) × ℂ → ℝ} {p : (Fin n → ℂ) × ℂ}
    (hVo : IsOpen V) (hpV : p ∈ V) (hρ : AnalyticOnNhd ℝ ρ V)
    (hset : M ∩ V = {y ∈ V | ρ y = 0}) (hρp : ρ p = 0) (hfd : fderiv ℝ ρ p ≠ 0) :
    realTangentSpaceCn1 n M p = LinearMap.ker (fderiv ℝ ρ p).toLinearMap := by
  let e := realCoordEquivCn1 n
  have hcont_fd : ContinuousOn (fun y ↦ fderiv ℝ ρ y) V :=
    fun y hy ↦ (hρ y hy).fderiv.continuousAt.continuousWithinAt
  let V' : Set ((Fin n → ℂ) × ℂ) := {y ∈ V | fderiv ℝ ρ y ≠ 0}
  have hV'o : IsOpen V' := hcont_fd.isOpen_inter_preimage hVo isOpen_ne
  have hpV' : p ∈ V' := ⟨hpV, hfd⟩
  have hev : M =ᶠ[𝓝 p] (M ∩ V') := by
    rw [eventuallyEqSet_iff]
    filter_upwards [hV'o.mem_nhds hpV'] with y hy
    simp [hy]
  rw [realTangentSpaceCn1_congr_of_eventuallyEq hev]
  let U : Set (Fin (2 * n + 2) → ℝ) := e.symm ⁻¹' V'
  have hUo : IsOpen U := hV'o.preimage e.symm.continuous
  have hpeU : e p ∈ U := by simpa [U] using hpV'
  let F : (Fin (2 * n + 2) → ℝ) → Fin 1 → ℝ := fun u _ ↦ ρ (e.symm u)
  have hF_an : AnalyticOnNhd ℝ F U := fun u hu ↦
    analyticAt_pi_iff.mpr fun _ ↦ (hρ (e.symm u) hu.1).comp (e.symm.analyticAt u)
  have himg_eq : e '' (M ∩ V') = {u ∈ U | F u = 0} := by
    ext u
    constructor
    · rintro ⟨y, ⟨hyM, hyV'⟩, rfl⟩
      have hy0 : y ∈ {z ∈ V | ρ z = 0} := hset ▸ ⟨hyM, hyV'.1⟩
      exact ⟨by simpa [U] using hyV', funext fun _ ↦ by simpa [F] using hy0.2⟩
    · rintro ⟨huV', h0⟩
      have hmem : e.symm u ∈ M ∩ V := hset.symm ▸ ⟨huV'.1, congr_fun h0 0⟩
      exact ⟨e.symm u, ⟨hmem.1, huV'⟩, e.apply_symm_apply u⟩
  have hsurj : ∀ u ∈ U, F u = 0 → Function.Surjective (fderiv ℝ F u) := by
    intro u hu _ w
    obtain ⟨v, hv⟩ := surjective_of_ne_zero_clm hu.2 (w 0)
    have hdF : HasFDerivAt F
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (fderiv ℝ ρ (e.symm u)).comp e.symm.toContinuousLinearMap) u := by
      have h1 := (hρ (e.symm u) hu.1).differentiableAt.hasFDerivAt.comp u e.symm.hasFDerivAt
      exact hasFDerivAt_pi.mpr fun _ ↦ h1
    refine ⟨e v, ?_⟩
    ext j; fin_cases j
    simp [hdF.fderiv, hv]
  have hFep : F (e p) = 0 := funext fun _ ↦ by simpa [F] using hρp
  have hk : 1 ≤ 2 * n + 2 := by omega
  have hdim : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  have htan := submanifoldTangentSpace_setOf_eq_of_surjective_fderiv hk hUo hF_an hsurj hpeU hFep
  rw [hdim] at htan
  have hp_eq : e.symm (e p) = p := e.symm_apply_apply p
  have hd_ρ_p : HasFDerivAt ρ (fderiv ℝ ρ p) (e.symm (e p)) := by
    rw [hp_eq]
    exact (hρ p hpV).differentiableAt.hasFDerivAt
  have hdF_p : HasFDerivAt F
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (fderiv ℝ ρ p).comp e.symm.toContinuousLinearMap) (e p) := by
    have h1 := hd_ρ_p.comp (e p) e.symm.hasFDerivAt
    exact hasFDerivAt_pi.mpr fun _ ↦ h1
  ext v
  change e v ∈ submanifoldTangentSpace ℝ (2 * n + 1) (e '' (M ∩ V')) (e p) ↔ fderiv ℝ ρ p v = 0
  rw [himg_eq, htan, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdF_p.fderiv]
  simp [funext_iff]

/-- At any regular point $p \in M$ of a local real-analytic defining function $\rho$ of $M$, the CR
tangent space $T_p^{\mathrm{CR}} M$ equals the kernel of the $\mathbb{C}$-linear extension
`StrongDual.extendRCLike (fderiv ℝ ρ p) = 2 ∂ρ(p)`. -/
theorem crHypersurfaceTangent_eq_ker_extendRCLike {n : ℕ} {M V : Set ((Fin n → ℂ) × ℂ)}
    {ρ : (Fin n → ℂ) × ℂ → ℝ} {p : (Fin n → ℂ) × ℂ}
    (hVo : IsOpen V) (hpV : p ∈ V) (hρ : AnalyticOnNhd ℝ ρ V)
    (hset : M ∩ V = {y ∈ V | ρ y = 0}) (hρp : ρ p = 0) (hfd : fderiv ℝ ρ p ≠ 0) :
    crHypersurfaceTangent n M p =
      LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p)).toLinearMap := by
  have hreal := realTangentSpaceCn1_eq_ker_fderiv hVo hpV hρ hset hρp hfd
  ext v
  rw [mem_crHypersurfaceTangent_iff, hreal, LinearMap.mem_ker, LinearMap.mem_ker,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    StrongDual.extendRCLike_apply]
  change (fderiv ℝ ρ p v = 0 ∧ fderiv ℝ ρ p (Complex.I • v) = 0) ↔
    (fderiv ℝ ρ p v : ℂ) - Complex.I * (fderiv ℝ ρ p (Complex.I • v) : ℂ) = 0
  constructor
  · rintro ⟨hv, hiv⟩
    simp [hv, hiv]
  · intro h0
    have hre : fderiv ℝ ρ p v = 0 := by simpa using congr_arg Complex.re h0
    have him : fderiv ℝ ρ p (Complex.I • v) = 0 := by simpa using congr_arg Complex.im h0
    exact ⟨hre, him⟩

/-- At every point $p \in M$ of a smooth real-analytic CR hypersurface
$M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$, the CR tangent space
$T_p^{\mathrm{CR}} M$ has complex dimension $n$. -/
theorem IsRealAnalyticCRHypersurface.finrank_crHypersurfaceTangent {n : ℕ}
    {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    {p : (Fin n → ℂ) × ℂ} (hp : p ∈ M) :
    Module.finrank ℂ (crHypersurfaceTangent n M p) = n := by
  obtain ⟨_, hloc⟩ := isRealAnalyticCRHypersurface_iff_exists_definingFun.mp hM
  obtain ⟨V, ρ, hVo, hpV, hρ, hset, hfd⟩ := hloc p hp
  have hρp : ρ p = 0 := (show p ∈ {y ∈ V | ρ y = 0} from hset ▸ ⟨hp, hpV⟩).2
  rw [crHypersurfaceTangent_eq_ker_extendRCLike hVo hpV hρ hset hρp hfd]
  let L := (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p)).toLinearMap
  have hL_surj : Function.Surjective L := by
    obtain ⟨v₀, hv₀⟩ := surjective_of_ne_zero_clm hfd 1
    have hne : L v₀ ≠ 0 := by
      intro h0
      have hre : (1 : ℝ) = 0 := by
        simpa [L, StrongDual.extendRCLike_apply, hv₀] using congr_arg Complex.re h0
      exact one_ne_zero hre
    intro z
    exact ⟨(z / L v₀) • v₀, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self,
    Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at hrn
  dsimp only [L] at hrn
  omega

end TauCeti
