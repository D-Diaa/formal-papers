module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiCover

import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Glued Classical Bogovskii Operator and $W^{1,q}$/$W^{2,q}$ Estimates on Spherical Shells

This module defines the glued classical Bogovskii operator `bogovskiiAnnCl` and its smooth formal
$L^2$-transpose `bogovskiiAnnAdj` associated with an `AnnularStarCover R₁ R₂`, proves linearity,
smoothness, $C_c^\infty(A)$ preservation, the exact divergence identity on $A$, and establishes
uniform $W^{1,q}(\mathbb{R}^3)$ and $W^{2,q}(\mathbb{R}^3)$ bounds on smooth compactly supported
inputs in $B(0, R_2 + 1)$.

## Main declarations

* `TauCeti.PDE.AnnularStarCover.bogovskiiAnnCl`: glued classical Bogovskii operator on $A$.
* `TauCeti.PDE.AnnularStarCover.bogovskiiAnnAdj`: smooth formal $L^2$-transpose of `bogovskiiAnnCl`.
* `TauCeti.PDE.AnnularStarCover.bogovskiiAnnCl_linear`: linearity on continuous functions.
* `TauCeti.PDE.AnnularStarCover.isSmoothCompactVec3TestOn_bogovskiiAnnCl`: $C_c^\infty(A)$
  preservation.
* `TauCeti.PDE.AnnularStarCover.divOfGrad_classicalGrad_bogovskiiAnnCl`: exact divergence identity.
* `TauCeti.PDE.AnnularStarCover.exists_eLpNorm_bogovskiiAnnCl_W1_le`: uniform $W^{1,q}$ bound.
* `TauCeti.PDE.AnnularStarCover.exists_eLpNorm_bogovskiiAnnCl_W2_le`: uniform $W^{2,q}$ bound.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real InnerProductSpace

namespace AnnularStarCover

variable {R₁ R₂ : ℝ} (d : AnnularStarCover R₁ R₂)

/-- Glued classical Bogovskii operator associated with `d : AnnularStarCover R₁ R₂`:
$$(\mathcal{B}_d h)(x) = \sum_{i=0}^{N-1} (\mathcal{B}_{\omega_i}(\mathrm{decomp}\,i\,h))(x).$$ -/
def bogovskiiAnnCl (h : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  ∑ i : Fin d.N, bogovskiiRaw (d.bump i) (d.decomp i h) x

/-- Pointwise evaluation of `bogovskiiAnnCl`. -/
lemma bogovskiiAnnCl_apply (h : Euclid3 → ℂ) (x : Euclid3) :
    d.bogovskiiAnnCl h x = ∑ i : Fin d.N, bogovskiiRaw (d.bump i) (d.decomp i h) x := rfl

/-- Smooth formal $L^2$-transpose of `bogovskiiAnnCl`:
$$(\mathcal{B}_d^* \Psi)(y) = \sum_{i=0}^{N-1} \Bigl(
  \eta_i(y)\,(\mathcal{B}_{\omega_i}^* \Psi)(y)
  - \mathbf{1}_{i \ne \mathrm{root}}\,\tilde\eta_i(y)
      \int \varphi_i\,(\mathcal{B}_{\omega_i}^* \Psi)
  + \sum_{c \in \mathrm{children}(i)} \tilde\eta_c(y)
      \int \varphi_c\,(\mathcal{B}_{\omega_i}^* \Psi)\Bigr).$$ -/
def bogovskiiAnnAdj (Ψ : Euclid3 → Vec3C) (y : Euclid3) : ℂ :=
  ∑ i : Fin d.N,
    ((d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y -
      (if i = d.root then 0 else
        (d.treeWeight i y : ℂ) * ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
      ∑ c ∈ d.children i,
        (d.treeWeight c y : ℂ) * ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z)

/-- Pointwise evaluation of `bogovskiiAnnAdj`. -/
lemma bogovskiiAnnAdj_apply (Ψ : Euclid3 → Vec3C) (y : Euclid3) :
    d.bogovskiiAnnAdj Ψ y =
      ∑ i : Fin d.N,
        ((d.η i y : ℂ) * bogovskiiRawAdj (d.bump i) Ψ y -
          (if i = d.root then 0 else
            (d.treeWeight i y : ℂ) *
              ∫ z : Euclid3, (d.φ i z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) +
          ∑ c ∈ d.children i,
            (d.treeWeight c y : ℂ) *
              ∫ z : Euclid3, (d.φ c z : ℂ) * bogovskiiRawAdj (d.bump i) Ψ z) := rfl


/-- Linearity of `bogovskiiAnnCl` on continuous functions. -/
theorem bogovskiiAnnCl_linear (c₁ c₂ : ℂ) {h₁ h₂ : Euclid3 → ℂ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) :
    d.bogovskiiAnnCl (c₁ • h₁ + c₂ • h₂) = c₁ • d.bogovskiiAnnCl h₁ + c₂ • d.bogovskiiAnnCl h₂ := by
  have hdec_cont : ∀ (i : Fin d.N) {h : Euclid3 → ℂ}, Continuous h → Continuous (d.decomp i h) := by
    intro i h hh
    refine ((Complex.continuous_ofReal.comp (d.hη_cd i).continuous).mul hh).sub ?_ |>.add ?_
    · by_cases hi : i = d.root
      · simp only [hi, ↓reduceIte]; exact continuous_const
      · simp only [hi, ↓reduceIte]
        exact continuous_const.mul (Complex.continuous_ofReal.comp (d.hφ_cd i).continuous)
    · exact (ContDiff.sum fun c _ ↦
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (d.hφ_cd c))).continuous
  ext x j
  simp only [bogovskiiAnnCl_apply, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_sum,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [d.decomp_linear i c₁ c₂ hh₁ hh₂,
    bogovskiiRaw_add_left (d.hbump_cd i).continuous (d.hasCompactSupport_bump i)
      ((hdec_cont i hh₁).const_smul c₁) ((d.hasCompactSupport_decomp i h₁).smul_left)
      ((hdec_cont i hh₂).const_smul c₂) ((d.hasCompactSupport_decomp i h₂).smul_left),
    bogovskiiRaw_smul_left, bogovskiiRaw_smul_left]
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Smoothness of `bogovskiiAnnCl d h` for every smooth
$h \in C^\infty(\mathbb{R}^3; \mathbb{C})$. -/
theorem contDiff_bogovskiiAnnCl {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (d.bogovskiiAnnCl h) := by
  have hcoord : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x : Euclid3 ↦ d.bogovskiiAnnCl h x j) := by
    intro j
    have heq : (fun x : Euclid3 ↦ d.bogovskiiAnnCl h x j) =
        fun x ↦ ∑ i : Fin d.N, bogovskiiRawCoord (d.bump i) (d.decomp i h) j x := by
      ext x
      simp [bogovskiiAnnCl_apply, bogovskiiRaw_apply]
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      contDiff_bogovskiiRawCoord (d.hbump_cd i) (d.hasCompactSupport_bump i)
        (d.contDiff_decomp i hh) (d.hasCompactSupport_decomp i h) j
  have hpi : ContDiff ℝ ∞ (fun x : Euclid3 ↦ fun j : Fin 3 ↦ d.bogovskiiAnnCl h x j) :=
    contDiff_pi.mpr hcoord
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm.contDiff.comp hpi

/-- $C_c^\infty(A)$ preservation for `bogovskiiAnnCl`. -/
theorem isSmoothCompactVec3TestOn_bogovskiiAnnCl {h : Euclid3 → ℂ}
    (hhre : IsSmoothCompactSupportedOn (sphericalShell 3 R₁ R₂) (fun x ↦ (h x).re))
    (hhim : IsSmoothCompactSupportedOn (sphericalShell 3 R₁ R₂) (fun x ↦ (h x).im)) :
    IsSmoothCompactVec3TestOn (sphericalShell 3 R₁ R₂) (d.bogovskiiAnnCl h) := by
  have hh_eq : h = fun x ↦ ((h x).re : ℂ) + Complex.I * ((h x).im : ℂ) := by
    ext x; apply Complex.ext <;> simp
  have hh_cd : ContDiff ℝ ∞ h := by
    rw [hh_eq]
    exact (Complex.ofRealCLM.contDiff.comp hhre.2.1).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hhim.2.1))
  have hhA : tsupport h ⊆ sphericalShell 3 R₁ R₂ := by
    have hsub : Function.support h ⊆
        tsupport (fun x ↦ (h x).re) ∪ tsupport (fun x ↦ (h x).im) := by
      intro x hx; rw [Function.mem_support] at hx; by_contra hnot; apply hx
      exact Complex.ext
        (image_eq_zero_of_notMem_tsupport (f := fun x ↦ (h x).re) fun hm ↦ hnot (Or.inl hm))
        (image_eq_zero_of_notMem_tsupport (f := fun x ↦ (h x).im) fun hm ↦ hnot (Or.inr hm))
    exact (closure_minimal hsub ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
      (union_subset hhre.2.2 hhim.2.2)
  have hterm : ∀ i : Fin d.N,
      IsSmoothCompactVec3TestOn (sphericalShell 3 R₁ R₂)
        (bogovskiiRaw (d.bump i) (d.decomp i h)) := by
    intro i
    have hω_test : IsSmoothCompactSupportedOn (d.B i) (d.bump i) :=
      ⟨d.hasCompactSupport_bump i, d.hbump_cd i, d.hbump_supp i⟩
    have hdec_cd := d.contDiff_decomp i hh_cd
    have hdec_cs := d.hasCompactSupport_decomp i h
    have hdec_U := d.tsupport_decomp_subset_sector i hhA
    have hre_test : IsSmoothCompactSupportedOn (d.U i) (fun x ↦ (d.decomp i h x).re) :=
      ⟨hdec_cs.comp_left Complex.zero_re, Complex.reCLM.contDiff.comp hdec_cd,
        (closure_mono fun x hx ↦ by
          rw [Function.mem_support] at hx ⊢; intro h0; exact hx (by simp [h0])).trans hdec_U⟩
    have him_test : IsSmoothCompactSupportedOn (d.U i) (fun x ↦ (d.decomp i h x).im) :=
      ⟨hdec_cs.comp_left Complex.zero_im, Complex.imCLM.contDiff.comp hdec_cd,
        (closure_mono fun x hx ↦ by
          rw [Function.mem_support] at hx ⊢; intro h0; exact hx (by simp [h0])).trans hdec_U⟩
    have hU_test := isSmoothCompactVec3TestOn_bogovskiiRaw (d.hstar i) hω_test hre_test him_test
    intro j
    exact ⟨⟨(hU_test j).1.1, (hU_test j).1.2.1, (hU_test j).1.2.2.trans (d.hU_sub i)⟩,
      ⟨(hU_test j).2.1, (hU_test j).2.2.1, (hU_test j).2.2.2.trans (d.hU_sub i)⟩⟩
  intro j
  have hsum_re : (fun x ↦ (d.bogovskiiAnnCl h x j).re) =
      fun x ↦ ∑ i : Fin d.N, (bogovskiiRaw (d.bump i) (d.decomp i h) x j).re := by
    ext x; simp [bogovskiiAnnCl_apply]
  have hsum_im : (fun x ↦ (d.bogovskiiAnnCl h x j).im) =
      fun x ↦ ∑ i : Fin d.N, (bogovskiiRaw (d.bump i) (d.decomp i h) x j).im := by
    ext x; simp [bogovskiiAnnCl_apply]
  have hsum_test : ∀ f : Fin d.N → Euclid3 → ℝ,
      (∀ i, IsSmoothCompactSupportedOn (sphericalShell 3 R₁ R₂) (f i)) →
      IsSmoothCompactSupportedOn (sphericalShell 3 R₁ R₂) (fun x ↦ ∑ i : Fin d.N, f i x) := by
    intro f hf
    refine ⟨?_, ContDiff.sum fun i _ ↦ (hf i).2.1, ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact
        (Finset.univ.isCompact_biUnion fun i _ ↦ (hf i).1.isCompact) fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      by_contra hnot; apply hx
      exact Finset.sum_eq_zero fun i _ ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hm⟩)
    · have hsub : Function.support (fun x ↦ ∑ i : Fin d.N, f i x) ⊆
          ⋃ i : Fin d.N, tsupport (f i) := by
        intro x hx; rw [Function.mem_support] at hx; by_contra hnot; apply hx
        exact Finset.sum_eq_zero fun i _ ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨i, hm⟩)
      exact (closure_minimal hsub (isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport _)).trans
        (iUnion_subset fun i ↦ (hf i).2.2)
  rw [isSmoothCompactComplexTestOn_iff, hsum_re, hsum_im]
  exact ⟨hsum_test _ fun i ↦ (hterm i j).1, hsum_test _ fun i ↦ (hterm i j).2⟩

/-- Exact divergence identity $\mathrm{div}(\mathcal{B}_d h)(x) = h(x)$ for every smooth
compactly supported zero-mean datum $h$ on $A$. -/
theorem divOfGrad_classicalGrad_bogovskiiAnnCl {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h)
    (hhA : tsupport h ⊆ sphericalShell 3 R₁ R₂)
    (hmean : IsZeroMeanOn (sphericalShell 3 R₁ R₂) h) (x : Euclid3) :
    divOfGrad (classicalGradVec3C (d.bogovskiiAnnCl h) x) = h x := by
  have hgrad_sum : classicalGradVec3C (d.bogovskiiAnnCl h) x =
      ∑ i : Fin d.N, classicalGradVec3C (bogovskiiRaw (d.bump i) (d.decomp i h)) x := by
    ext p
    have hdiff_i : ∀ (i : Fin d.N) (j : Fin 3),
        DifferentiableAt ℝ (fun y ↦ bogovskiiRaw (d.bump i) (d.decomp i h) y j) x := fun i j ↦
      ((contDiff_bogovskiiRawCoord (d.hbump_cd i) (d.hasCompactSupport_bump i)
        (d.contDiff_decomp i hh) (d.hasCompactSupport_decomp i h) j).differentiable
        (by simp)).differentiableAt
    have hdiff_all : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ d.bogovskiiAnnCl h y j) x := fun j ↦
      (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).contDiff.comp
        (d.contDiff_bogovskiiAnnCl hh)).differentiable (by simp)).differentiableAt
    rw [classicalGradVec3C_eq_partialDerivComplex hdiff_all p.1 p.2, WithLp.ofLp_sum,
      Finset.sum_apply]
    have heq : (fun y ↦ d.bogovskiiAnnCl h y p.1) =
        ∑ i : Fin d.N, fun y ↦ bogovskiiRaw (d.bump i) (d.decomp i h) y p.1 := by
      ext y; simp [bogovskiiAnnCl_apply]
    rw [heq, partialDerivComplex_apply, fderiv_sum (fun i _ ↦ hdiff_i i p.1), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [classicalGradVec3C_eq_partialDerivComplex (hdiff_i i) p.1 p.2, partialDerivComplex_apply]
  have hdiv_sum : ∀ (s : Finset (Fin d.N)) (M : Fin d.N → Mat3C),
      divOfGrad (∑ i ∈ s, M i) = ∑ i ∈ s, divOfGrad (M i) := by
    intro s M
    simp only [divOfGrad_def, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_comm]
  rw [hgrad_sum, hdiv_sum]
  have hterm : ∀ i : Fin d.N,
      divOfGrad (classicalGradVec3C (bogovskiiRaw (d.bump i) (d.decomp i h)) x) =
        d.decomp i h x := by
    intro i
    rw [divOfGrad_classicalGrad_bogovskiiRaw (d.hbump_cd i) (d.hasCompactSupport_bump i)
      (d.contDiff_decomp i hh) (d.hasCompactSupport_decomp i h) x,
      d.hbump_int i, d.integral_decomp_eq_zero i hh.continuous hhA hmean]
    simp
  simp_rw [hterm]
  rw [d.sum_decomp h x]
  by_cases hx : x ∈ sphericalShell 3 R₁ R₂
  · rw [d.hη_sum x hx, Complex.ofReal_one, one_mul]
  · have hh0 : h x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hhA hm)
    simp [hh0]

/-! ### Uniform $W^{1,q}$ and $W^{2,q}$ Estimates on $C_c^\infty(B(0, R_2 + 1))$ -/

/-- Entrywise identity between `classicalHessVec3C` and iterated `partialDerivComplex` for smooth
vector fields. -/
theorem classicalHessVec3C_eq_partialDerivComplex {u : Euclid3 → Vec3C}
    (hu : ContDiff ℝ ∞ u) (x : Euclid3) (p : Fin 3 × Fin 3 × Fin 3) :
    classicalHessVec3C u x p =
      partialDerivComplex p.2.1 (partialDerivComplex p.2.2 (fun y ↦ u y p.1)) x := by
  have hcomp : ContDiff ℝ ∞ (fun y : Euclid3 ↦ u y p.1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) p.1).contDiff.comp hu
  have hre : ContDiff ℝ ∞ (fun y : Euclid3 ↦ (u y p.1).re) := Complex.reCLM.contDiff.comp hcomp
  have him : ContDiff ℝ ∞ (fun y : Euclid3 ↦ (u y p.1).im) := Complex.imCLM.contDiff.comp hcomp
  have hd2 : ∀ y : Euclid3, partialDerivComplex p.2.2 (fun z ↦ u z p.1) y =
      (partialDerivReal p.2.2 (fun z ↦ (u z p.1).re) y : ℂ) +
        Complex.I * (partialDerivReal p.2.2 (fun z ↦ (u z p.1).im) y : ℂ) := fun y ↦
    partialDerivComplex_eq_re_add_I_im ((hcomp.differentiable (by simp)).differentiableAt) p.2.2
  have hd2_cd : ContDiff ℝ ∞ (partialDerivComplex p.2.2 (fun z ↦ u z p.1)) :=
    contDiff_partialDerivComplex p.2.2 hcomp
  rw [classicalHessVec3C_apply,
    multiIndexPartialDeriv_add (unitMultiIndex p.2.1) (unitMultiIndex p.2.2) hre,
    multiIndexPartialDeriv_add (unitMultiIndex p.2.1) (unitMultiIndex p.2.2) him,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
    partialDerivComplex_eq_re_add_I_im ((hd2_cd.differentiable (by simp)).differentiableAt) p.2.1]
  have hre_eq : (fun y ↦ (partialDerivComplex p.2.2 (fun z ↦ u z p.1) y).re) =
      partialDerivReal p.2.2 (fun z ↦ (u z p.1).re) := by ext y; rw [hd2 y]; simp
  have him_eq : (fun y ↦ (partialDerivComplex p.2.2 (fun z ↦ u z p.1) y).im) =
      partialDerivReal p.2.2 (fun z ↦ (u z p.1).im) := by ext y; rw [hd2 y]; simp
  rw [hre_eq, him_eq]

/-- Product rule for `partialDerivComplex k` applied to a real smooth factor times a complex
smooth function. -/
lemma partialDerivComplex_real_mul {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h) (k : Fin 3) (x : Euclid3) :
    partialDerivComplex k (fun y ↦ (η y : ℂ) * h y) x =
      (partialDerivReal k η x : ℂ) * h x + (η x : ℂ) * partialDerivComplex k h x := by
  have h1 : HasFDerivAt (fun y : Euclid3 ↦ (η y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ η x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((hη.differentiable (by simp)).differentiableAt.hasFDerivAt)
  have h2 : HasFDerivAt h (fderiv ℝ h x) x :=
    (hh.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hprod := h1.mul h2
  change partialDerivComplex k ((fun y : Euclid3 ↦ (η y : ℂ)) * h) x = _
  rw [partialDerivComplex_apply, hprod.fderiv]
  simp only [partialDerivReal_apply, partialDerivComplex_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  ring

/-- Uniform $L^q$-bound on the flux functional `treeFlux` on $B(0, R_2 + 1)$. -/
private lemma exists_enorm_treeFlux_le {q : ℝ} (hq : 1 < q) (_hR₂ : 0 < R₂ + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d.N) (h : Euclid3 → ℂ), Continuous h →
      ‖d.treeFlux i h‖ₑ ≤
        ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal q) (volume.restrict (ball 0 (R₂ + 1))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : 0 < q - 1 := sub_pos.mpr hq
  have hconj : (ENNReal.ofReal (q / (q - 1))).HolderConjugate (ENNReal.ofReal q) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (div_pos hq0 hqsub),
      ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : (q / (q - 1))⁻¹ + q⁻¹ = 1 := by field_simp [hq0.ne', hqsub.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have hbdd : ∀ i : Fin d.N, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closedBall (0 : Euclid3) (R₂ + 1),
      ‖d.treeWeight i y‖ ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euclid3) (R₂ + 1)).exists_bound_of_continuousOn
      (d.contDiff_treeWeight i).continuous.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun y hy ↦ (hM y hy).trans (le_max_left _ _)⟩
  choose M hM0 hM using hbdd
  let V : ℝ≥0∞ := (volume (ball (0 : Euclid3) (R₂ + 1))) ^ (1 / (q / (q - 1)))
  have hV_ne : V ≠ ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne |>.ne
  let C : ℝ := (∑ i : Fin d.N, M i) * V.toReal + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∑ i : Fin d.N, M i := Finset.sum_nonneg fun i _ ↦ hM0 i
    have h2 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun i h _ ↦ ?_⟩
  have hrest : d.treeFlux i h =
      ∫ y in ball (0 : Euclid3) (R₂ + 1), (d.treeWeight i y : ℂ) * h y := by
    rw [treeFlux_def, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : Euclid3) (R₂ + 1)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have h0 : d.treeWeight i y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hy (d.tsupport_treeWeight_subset i hm)
      simp [h0]
  rw [hrest]
  have hholder : ‖∫ y in ball (0 : Euclid3) (R₂ + 1), (d.treeWeight i y : ℂ) * h y‖ₑ ≤
      eLpNorm (fun y : Euclid3 ↦ (d.treeWeight i y : ℂ)) (ENNReal.ofReal (q / (q - 1)))
          (volume.restrict (ball 0 (R₂ + 1))) *
        eLpNorm h (ENNReal.ofReal q) (volume.restrict (ball 0 (R₂ + 1))) :=
    @TauCeti.enorm_integral_mul_le _ _ _ _ _ _ _ _ hconj _ _
  have htw_le : eLpNorm (fun y : Euclid3 ↦ (d.treeWeight i y : ℂ)) (ENNReal.ofReal (q / (q - 1)))
      (volume.restrict (ball 0 (R₂ + 1))) ≤ ENNReal.ofReal C := by
    have hbd := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal (q / (q - 1)))
      (μ := volume.restrict (ball 0 (R₂ + 1)))
      (Complex.continuous_ofReal.comp (d.contDiff_treeWeight i).continuous).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by
        simpa using hM i y (ball_subset_closedBall hy))
    have htoReal : (ENNReal.ofReal (q / (q - 1))).toReal = q / (q - 1) :=
      ENNReal.toReal_ofReal (by positivity)
    calc eLpNorm (fun y : Euclid3 ↦ (d.treeWeight i y : ℂ)) (ENNReal.ofReal (q / (q - 1)))
            (volume.restrict (ball 0 (R₂ + 1)))
        ≤ (volume.restrict (ball 0 (R₂ + 1)) (univ : Set Euclid3)) ^
            (ENNReal.ofReal (q / (q - 1))).toReal⁻¹ * ENNReal.ofReal (M i) := hbd
      _ = V * ENNReal.ofReal (M i) := by
          rw [Measure.restrict_apply_univ, htoReal, ← one_div]
      _ = ENNReal.ofReal (M i * V.toReal) := by
          rw [mul_comm, ENNReal.ofReal_mul (hM0 i), ENNReal.ofReal_toReal hV_ne]
      _ ≤ ENNReal.ofReal C := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum_le : M i ≤ ∑ j : Fin d.N, M j :=
            Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_univ i)
          have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
          nlinarith
  exact hholder.trans (by gcongr)

/-- Uniform $L^q$-bounds on `decomp i h` and `partialDerivComplex k (decomp i h)`. -/
private lemma exists_eLpNorm_decomp_le {q : ℝ} (hq : 1 < q) (hR₂ : 0 < R₂ + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d.N) (h : Euclid3 → ℂ), ContDiff ℝ ∞ h →
      eLpNorm (d.decomp i h) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal q) volume ∧
      ∀ k : Fin 3,
        eLpNorm (partialDerivComplex k (d.decomp i h)) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal C *
            (eLpNorm h (ENNReal.ofReal q) volume +
              eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume) := by
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  obtain ⟨Cf, hCf, hflux⟩ := d.exists_enorm_treeFlux_le hq hR₂
  -- Uniform $L^\infty$ bounds on `η i` and `∂_k η i`, and $L^q$ bounds on `φ j` and `∂_k φ j`.
  have hη_bd : ∀ i : Fin d.N, ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖d.η i x‖ ≤ M) ∧
      (∀ k : Fin 3, ∀ x, ‖partialDerivReal k (d.η i) x‖ ≤ M) := by
    intro i
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Euclid3) (R₂ + 1)).exists_bound_of_continuousOn
      (d.hη_cd i).continuous.continuousOn
    have hdM : ∀ k : Fin 3, ∃ Mk : ℝ, ∀ x ∈ closedBall (0 : Euclid3) (R₂ + 1),
        ‖partialDerivReal k (d.η i) x‖ ≤ Mk := fun k ↦
      (isCompact_closedBall (0 : Euclid3) (R₂ + 1)).exists_bound_of_continuousOn
        (contDiff_partialDerivReal k (d.hη_cd i)).continuous.continuousOn
    choose Mk hMk using hdM
    let M : ℝ := max (max M₀ 0) (∑ k : Fin 3, max (Mk k) 0)
    refine ⟨M, le_trans (le_max_right _ _) (le_max_left _ _), fun x ↦ ?_, fun k x ↦ ?_⟩
    · by_cases hx : x ∈ closedBall (0 : Euclid3) (R₂ + 1)
      · exact (hM₀ x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
      · have h0 : d.η i x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (ball_subset_closedBall (d.hη_supp i hm))
        rw [h0, norm_zero]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · by_cases hx : x ∈ closedBall (0 : Euclid3) (R₂ + 1)
      · have h1 : ‖partialDerivReal k (d.η i) x‖ ≤ max (Mk k) 0 :=
          (hMk k x hx).trans (le_max_left _ _)
        have h2 : max (Mk k) 0 ≤ ∑ l : Fin 3, max (Mk l) 0 :=
          Finset.single_le_sum (fun l _ ↦ le_max_right _ _) (Finset.mem_univ k)
        exact (h1.trans h2).trans (le_max_right _ _)
      · have h0 : partialDerivReal k (d.η i) x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (ball_subset_closedBall ((tsupport_partialDerivReal_subset k (d.η i)).trans
            (d.hη_supp i) hm))
        rw [h0, norm_zero]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  choose Mη hMη0 hMη_val hMη_der using hη_bd
  have hφ_bd : ∀ j : Fin d.N, ∃ K : ℝ, 0 ≤ K ∧
      eLpNorm (fun x : Euclid3 ↦ (d.φ j x : ℂ)) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal K ∧
      ∀ k : Fin 3, eLpNorm (fun x : Euclid3 ↦ (partialDerivReal k (d.φ j) x : ℂ))
        (ENNReal.ofReal q) volume ≤ ENNReal.ofReal K := by
    intro j
    have hcs : HasCompactSupport (d.φ j) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₂ + 1))
        ((subset_tsupport _).trans ((d.tsupport_φ_subset_ball j).trans ball_subset_closedBall))
    have hmem0 : MemLp (fun x : Euclid3 ↦ (d.φ j x : ℂ)) (ENNReal.ofReal q) volume :=
      (Complex.continuous_ofReal.comp (d.hφ_cd j).continuous).memLp_of_hasCompactSupport
        (hcs.comp_left Complex.ofReal_zero)
    have hmemd : ∀ k : Fin 3, MemLp (fun x : Euclid3 ↦ (partialDerivReal k (d.φ j) x : ℂ))
        (ENNReal.ofReal q) volume := fun k ↦
      (Complex.continuous_ofReal.comp (contDiff_partialDerivReal k (d.hφ_cd j)).continuous)
        |>.memLp_of_hasCompactSupport
          ((HasCompactSupport.of_support_subset_isCompact hcs.isCompact
            ((subset_tsupport _).trans (tsupport_partialDerivReal_subset k (d.φ j)))).comp_left
            Complex.ofReal_zero)
    let K : ℝ := (eLpNorm (fun x ↦ (d.φ j x : ℂ)) (ENNReal.ofReal q) volume).toReal +
      ∑ k : Fin 3, (eLpNorm (fun x ↦ (partialDerivReal k (d.φ j) x : ℂ))
        (ENNReal.ofReal q) volume).toReal
    refine ⟨K, by positivity, ?_, fun k ↦ ?_⟩
    · rw [← ENNReal.ofReal_toReal hmem0.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ ∑ k : Fin 3, (eLpNorm (fun x ↦ (partialDerivReal k (d.φ j) x : ℂ))
            (ENNReal.ofReal q) volume).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        linarith)
    · rw [← ENNReal.ofReal_toReal (hmemd k).eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by
        have hle : (eLpNorm (fun x ↦ (partialDerivReal k (d.φ j) x : ℂ))
            (ENNReal.ofReal q) volume).toReal ≤
          ∑ l : Fin 3, (eLpNorm (fun x ↦ (partialDerivReal l (d.φ j) x : ℂ))
            (ENNReal.ofReal q) volume).toReal :=
          Finset.single_le_sum
            (f := fun l : Fin 3 ↦ (eLpNorm (fun x ↦ (partialDerivReal l (d.φ j) x : ℂ))
              (ENNReal.ofReal q) volume).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ k)
        linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ (d.φ j x : ℂ))
          (ENNReal.ofReal q) volume)])
  choose Kφ hKφ0 hKφ_val hKφ_der using hφ_bd
  let Mmax : ℝ := ∑ i : Fin d.N, Mη i
  let Ksum : ℝ := ∑ j : Fin d.N, Kφ j
  have hMmax0 : 0 ≤ Mmax := Finset.sum_nonneg fun i _ ↦ hMη0 i
  have hKsum0 : 0 ≤ Ksum := Finset.sum_nonneg fun j _ ↦ hKφ0 j
  let C : ℝ := Mmax + (1 + 1) * Cf * Ksum + 1
  have hMle : ∀ i : Fin d.N, Mη i ≤ Mmax := fun i ↦
    Finset.single_le_sum (fun j _ ↦ hMη0 j) (Finset.mem_univ i)
  have hKle : ∀ j : Fin d.N, Kφ j ≤ Ksum := fun j ↦
    Finset.single_le_sum (fun l _ ↦ hKφ0 l) (Finset.mem_univ j)
  refine ⟨C, by dsimp only [C]; positivity, fun i h hh ↦ ?_⟩
  have hflux_vol : ∀ j : Fin d.N,
      ‖d.treeFlux j h‖ₑ ≤ ENNReal.ofReal Cf * eLpNorm h (ENNReal.ofReal q) volume := fun j ↦
    (hflux j h hh.continuous).trans (by gcongr; exact Measure.restrict_le_self)
  have hmul_bound : ∀ (a : Euclid3 → ℝ) (u : Euclid3 → ℂ) (M : ℝ),
      Continuous a → Continuous u → 0 ≤ M → (∀ x, ‖a x‖ ≤ M) →
      eLpNorm (fun x ↦ (a x : ℂ) * u x) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal M * eLpNorm u (ENNReal.ofReal q) volume := by
    intro a u M ha hu hM0 hMa
    have he : eLpNorm (fun x ↦ (a x : ℂ) * u x) (ENNReal.ofReal q) volume ≤
        eLpNorm (M • u) (ENNReal.ofReal q) volume :=
      eLpNorm_mono_eNorm ((Complex.continuous_ofReal.comp ha).mul hu).aestronglyMeasurable
        fun x ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, Complex.norm_real, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM0]
          exact mul_le_mul_of_nonneg_right (hMa x) (norm_nonneg _)
    refine he.trans ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
  have hconst_φ : ∀ (j : Fin d.N) (ψ : Euclid3 → ℝ) (K : ℝ),
      0 ≤ K → eLpNorm (fun x ↦ (ψ x : ℂ)) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal K →
      eLpNorm (fun x ↦ d.treeFlux j h * (ψ x : ℂ)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (Cf * K) * eLpNorm h (ENNReal.ofReal q) volume := by
    intro j ψ K hK0 hψK
    change eLpNorm (d.treeFlux j h • fun x ↦ (ψ x : ℂ)) (ENNReal.ofReal q) volume ≤ _
    rw [eLpNorm_const_smul, ENNReal.ofReal_mul hCf.le]
    calc ‖d.treeFlux j h‖ₑ * eLpNorm (fun x ↦ (ψ x : ℂ)) (ENNReal.ofReal q) volume
        ≤ (ENNReal.ofReal Cf * eLpNorm h (ENNReal.ofReal q) volume) * ENNReal.ofReal K :=
          mul_le_mul' (hflux_vol j) hψK
      _ = ENNReal.ofReal Cf * ENNReal.ofReal K * eLpNorm h (ENNReal.ofReal q) volume := by ring
  constructor
  · -- Estimate `eLpNorm (d.decomp i h)`.
    have h1 := hmul_bound (d.η i) h (Mη i) (d.hη_cd i).continuous hh.continuous (hMη0 i)
      (hMη_val i)
    have h2 : eLpNorm (fun x ↦ if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i x : ℂ))
        (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (Cf * Kφ i) * eLpNorm h (ENNReal.ofReal q) volume := by
      by_cases hi : i = d.root
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        exact hconst_φ i (d.φ i) (Kφ i) (hKφ0 i) (hKφ_val i)
    have h3 : eLpNorm (fun x ↦ ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ))
        (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (Cf * Ksum) * eLpNorm h (ENNReal.ofReal q) volume := by
      calc eLpNorm (fun x ↦ ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ))
              (ENNReal.ofReal q) volume
          ≤ ∑ c ∈ d.children i,
              eLpNorm (fun x ↦ d.treeFlux c h * (d.φ c x : ℂ)) (ENNReal.ofReal q) volume := by
            have heq : (fun x ↦ ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ)) =
                ∑ c ∈ d.children i, fun x ↦ d.treeFlux c h * (d.φ c x : ℂ) := by ext x; simp
            rw [heq]; exact eLpNorm_sum_le hp1
        _ ≤ ∑ c ∈ d.children i,
              ENNReal.ofReal (Cf * Kφ c) * eLpNorm h (ENNReal.ofReal q) volume :=
            Finset.sum_le_sum fun c _ ↦ hconst_φ c (d.φ c) (Kφ c) (hKφ0 c) (hKφ_val c)
        _ = (∑ c ∈ d.children i, ENNReal.ofReal (Cf * Kφ c)) *
              eLpNorm h (ENNReal.ofReal q) volume := by rw [Finset.sum_mul]
        _ ≤ ENNReal.ofReal (Cf * Ksum) * eLpNorm h (ENNReal.ofReal q) volume := by
            gcongr
            rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ by positivity [hKφ0 c])]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hKφ0 j) hCf.le
    calc eLpNorm (d.decomp i h) (ENNReal.ofReal q) volume
        ≤ eLpNorm (fun x ↦ (d.η i x : ℂ) * h x) (ENNReal.ofReal q) volume +
            eLpNorm (fun x ↦ if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i x : ℂ))
              (ENNReal.ofReal q) volume +
            eLpNorm (fun x ↦ ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ))
              (ENNReal.ofReal q) volume := by
          have heq : d.decomp i h =
              ((fun x ↦ (d.η i x : ℂ) * h x) -
                (fun x ↦ if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i x : ℂ))) +
              (fun x ↦ ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c x : ℂ)) := rfl
          rw [heq]
          exact (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_sub_le hp1) le_rfl)
      _ ≤ ENNReal.ofReal (Mη i) * eLpNorm h (ENNReal.ofReal q) volume +
            ENNReal.ofReal (Cf * Kφ i) * eLpNorm h (ENNReal.ofReal q) volume +
            ENNReal.ofReal (Cf * Ksum) * eLpNorm h (ENNReal.ofReal q) volume := by gcongr
      _ = ENNReal.ofReal (Mη i + Cf * Kφ i + Cf * Ksum) *
            eLpNorm h (ENNReal.ofReal q) volume := by
          have hM0i := hMη0 i; have hK0i := hKφ0 i
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add hM0i (by positivity)]
          ring
      _ ≤ ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal q) volume := by
          gcongr
          have := hMle i; have := hKle i; dsimp only [C]; nlinarith
  · -- Estimate `eLpNorm (partialDerivComplex k (d.decomp i h))`.
    intro k
    have hder_eq : partialDerivComplex k (d.decomp i h) =
        fun x ↦ ((partialDerivReal k (d.η i) x : ℂ) * h x +
            (d.η i x : ℂ) * partialDerivComplex k h x) -
          (if i = d.root then (0 : ℂ) else d.treeFlux i h * (partialDerivReal k (d.φ i) x : ℂ)) +
          ∑ c ∈ d.children i, d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ) := by
      ext x
      have h1_cd : ContDiff ℝ ∞ (fun y : Euclid3 ↦ (d.η i y : ℂ) * h y) :=
        (Complex.ofRealCLM.contDiff.comp (d.hη_cd i)).mul hh
      have h2_cd : ContDiff ℝ ∞ (fun y : Euclid3 ↦
          if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i y : ℂ)) := by
        by_cases hi : i = d.root
        · simp only [hi, ↓reduceIte]; exact contDiff_const
        · simp only [hi, ↓reduceIte]
          exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (d.hφ_cd i))
      have h3_cd : ∀ c ∈ d.children i, ContDiff ℝ ∞ (fun y : Euclid3 ↦
          d.treeFlux c h * (d.φ c y : ℂ)) := fun c _ ↦
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (d.hφ_cd c))
      have h3_sum_cd : ContDiff ℝ ∞ (∑ c ∈ d.children i, fun y : Euclid3 ↦
          d.treeFlux c h * (d.φ c y : ℂ)) := by
        have heq : (∑ c ∈ d.children i, fun y : Euclid3 ↦ d.treeFlux c h * (d.φ c y : ℂ)) =
            fun y ↦ ∑ c ∈ d.children i, d.treeFlux c h * (d.φ c y : ℂ) := by ext y; simp
        rw [heq]; exact ContDiff.sum fun c hc ↦ h3_cd c hc
      have hφ_der : ∀ (j : Fin d.N) (a : ℂ),
          partialDerivComplex k (fun y : Euclid3 ↦ a * (d.φ j y : ℂ)) x =
            a * (partialDerivReal k (d.φ j) x : ℂ) := fun j a ↦ by
        have hcd_j : HasFDerivAt (fun y : Euclid3 ↦ (d.φ j y : ℂ))
            (Complex.ofRealCLM.comp (fderiv ℝ (d.φ j) x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x
            ((d.hφ_cd j).differentiable (by simp)).differentiableAt.hasFDerivAt
        rw [partialDerivComplex_apply, (hcd_j.const_mul a).fderiv]
        simp [partialDerivReal_apply]
      rw [partialDerivComplex_apply]
      have hdec_fn : d.decomp i h =
          ((fun y ↦ (d.η i y : ℂ) * h y) -
            (fun y ↦ if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i y : ℂ))) +
          (∑ c ∈ d.children i, fun y ↦ d.treeFlux c h * (d.φ c y : ℂ)) := by
        ext y; simp [decomp_apply]
      have h12_diff : DifferentiableAt ℝ
          ((fun y ↦ (d.η i y : ℂ) * h y) -
            (fun y ↦ if i = d.root then (0 : ℂ) else d.treeFlux i h * (d.φ i y : ℂ))) x :=
        ((h1_cd.differentiable (by simp)).differentiableAt).sub
          ((h2_cd.differentiable (by simp)).differentiableAt)
      rw [hdec_fn,
        fderiv_add h12_diff ((h3_sum_cd.differentiable (by simp)).differentiableAt),
        fderiv_sub ((h1_cd.differentiable (by simp)).differentiableAt)
          ((h2_cd.differentiable (by simp)).differentiableAt),
        fderiv_sum fun c hc ↦ ((h3_cd c hc).differentiable (by simp)).differentiableAt]
      simp only [add_apply, sub_apply, sum_apply]
      congr 1
      · congr 1
        · exact partialDerivComplex_real_mul (d.hη_cd i) hh k x
        · by_cases hi : i = d.root
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            exact hφ_der i (d.treeFlux i h)
      · exact Finset.sum_congr rfl fun c _ ↦ hφ_der c (d.treeFlux c h)
    rw [hder_eq]
    have h1a := hmul_bound (partialDerivReal k (d.η i)) h (Mη i)
      (contDiff_partialDerivReal k (d.hη_cd i)).continuous hh.continuous (hMη0 i) (hMη_der i k)
    have h1b := hmul_bound (d.η i) (partialDerivComplex k h) (Mη i)
      (d.hη_cd i).continuous (contDiff_partialDerivComplex k hh).continuous (hMη0 i) (hMη_val i)
    have h2 : eLpNorm (fun x ↦ if i = d.root then (0 : ℂ) else
          d.treeFlux i h * (partialDerivReal k (d.φ i) x : ℂ)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (Cf * Kφ i) * eLpNorm h (ENNReal.ofReal q) volume := by
      by_cases hi : i = d.root
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        exact hconst_φ i (partialDerivReal k (d.φ i)) (Kφ i) (hKφ0 i) (hKφ_der i k)
    have h3 : eLpNorm (fun x ↦ ∑ c ∈ d.children i,
          d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (Cf * Ksum) * eLpNorm h (ENNReal.ofReal q) volume := by
      calc eLpNorm (fun x ↦ ∑ c ∈ d.children i,
              d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ)) (ENNReal.ofReal q) volume
          ≤ ∑ c ∈ d.children i,
              eLpNorm (fun x ↦ d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ))
                (ENNReal.ofReal q) volume := by
            have heq : (fun x ↦ ∑ c ∈ d.children i,
                  d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ)) =
                ∑ c ∈ d.children i,
                  fun x ↦ d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ) := by ext x; simp
            rw [heq]; exact eLpNorm_sum_le hp1
        _ ≤ ∑ c ∈ d.children i,
              ENNReal.ofReal (Cf * Kφ c) * eLpNorm h (ENNReal.ofReal q) volume :=
            Finset.sum_le_sum fun c _ ↦
              hconst_φ c (partialDerivReal k (d.φ c)) (Kφ c) (hKφ0 c) (hKφ_der c k)
        _ = (∑ c ∈ d.children i, ENNReal.ofReal (Cf * Kφ c)) *
              eLpNorm h (ENNReal.ofReal q) volume := by rw [Finset.sum_mul]
        _ ≤ ENNReal.ofReal (Cf * Ksum) * eLpNorm h (ENNReal.ofReal q) volume := by
            gcongr
            rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ by positivity [hKφ0 c])]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hKφ0 j) hCf.le
    calc eLpNorm (fun x ↦ ((partialDerivReal k (d.η i) x : ℂ) * h x +
              (d.η i x : ℂ) * partialDerivComplex k h x) -
            (if i = d.root then (0 : ℂ) else
              d.treeFlux i h * (partialDerivReal k (d.φ i) x : ℂ)) +
            ∑ c ∈ d.children i, d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ))
            (ENNReal.ofReal q) volume
        ≤ eLpNorm (fun x ↦ (partialDerivReal k (d.η i) x : ℂ) * h x) (ENNReal.ofReal q) volume +
            eLpNorm (fun x ↦ (d.η i x : ℂ) * partialDerivComplex k h x)
              (ENNReal.ofReal q) volume +
            eLpNorm (fun x ↦ if i = d.root then (0 : ℂ) else
              d.treeFlux i h * (partialDerivReal k (d.φ i) x : ℂ)) (ENNReal.ofReal q) volume +
            eLpNorm (fun x ↦ ∑ c ∈ d.children i,
              d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ)) (ENNReal.ofReal q) volume := by
          have heq : (fun x ↦ ((partialDerivReal k (d.η i) x : ℂ) * h x +
                (d.η i x : ℂ) * partialDerivComplex k h x) -
              (if i = d.root then (0 : ℂ) else
                d.treeFlux i h * (partialDerivReal k (d.φ i) x : ℂ)) +
              ∑ c ∈ d.children i, d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ)) =
              (((fun x ↦ (partialDerivReal k (d.η i) x : ℂ) * h x) +
                (fun x ↦ (d.η i x : ℂ) * partialDerivComplex k h x)) -
              (fun x ↦ if i = d.root then (0 : ℂ) else
                d.treeFlux i h * (partialDerivReal k (d.φ i) x : ℂ))) +
              (fun x ↦ ∑ c ∈ d.children i,
                d.treeFlux c h * (partialDerivReal k (d.φ c) x : ℂ)) := rfl
          rw [heq]
          exact (eLpNorm_add_le hp1).trans
            (add_le_add ((eLpNorm_sub_le hp1).trans
              (add_le_add (eLpNorm_add_le hp1) le_rfl)) le_rfl)
      _ ≤ ENNReal.ofReal (Mη i) * eLpNorm h (ENNReal.ofReal q) volume +
            ENNReal.ofReal (Mη i) * eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume +
            ENNReal.ofReal (Cf * Kφ i) * eLpNorm h (ENNReal.ofReal q) volume +
            ENNReal.ofReal (Cf * Ksum) * eLpNorm h (ENNReal.ofReal q) volume := by gcongr
      _ = ENNReal.ofReal (Mη i + Cf * Kφ i + Cf * Ksum) * eLpNorm h (ENNReal.ofReal q) volume +
            ENNReal.ofReal (Mη i) *
              eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume := by
          have hM0i := hMη0 i; have hK0i := hKφ0 i
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add hM0i (by positivity)]
          ring
      _ ≤ ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal q) volume +
            ENNReal.ofReal C * eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume := by
          gcongr
          · have := hMle i; have := hKle i; dsimp only [C]; nlinarith
          · have := hMle i; dsimp only [C]; nlinarith
      _ = ENNReal.ofReal C * (eLpNorm h (ENNReal.ofReal q) volume +
            eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume) := by ring

/-- Finite-sum triangle inequality for `eLpNorm` on pointwise sums. -/
lemma eLpNorm_finsetSum_le {ι E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {μ : Measure Euclid3} (s : Finset ι) (f : ι → Euclid3 → E) :
    eLpNorm (fun x ↦ ∑ i ∈ s, f i x) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := by
  have heq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  rw [heq]
  exact eLpNorm_sum_le hp1

/-- Helper bounding the `eLpNorm` of a finite-dimensional `PiLp 2` function by the sum of the
`eLpNorm`s of its coordinates. -/
lemma eLpNorm_piLp_le_sum {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {μ : Measure Euclid3} {f : Euclid3 → PiLp 2 (fun _ : ι ↦ ℂ)}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ≤ ∑ a : ι, eLpNorm (fun x ↦ f x a) p μ := by
  have hsq_le : ∀ (s : Finset ι) (g : ι → ℝ), (∀ a ∈ s, 0 ≤ g a) →
      ∑ a ∈ s, (g a) ^ 2 ≤ (∑ a ∈ s, g a) ^ 2 := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have ha0 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ b ∈ s, g b :=
        Finset.sum_nonneg fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      have hih := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      nlinarith
  have hle : eLpNorm f p μ ≤ eLpNorm (fun x ↦ ∑ a : ι, ‖f x a‖) p μ :=
    eLpNorm_mono_eNorm hf fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), PiLp.norm_eq_of_L2]
      exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
        hsq_le Finset.univ (fun a ↦ ‖f x a‖) fun _ _ ↦ norm_nonneg _⟩
  have hsum : eLpNorm (fun x ↦ ∑ a : ι, ‖f x a‖) p μ ≤
      ∑ a : ι, eLpNorm (fun x ↦ ‖f x a‖) p μ :=
    eLpNorm_finsetSum_le hp1 Finset.univ (fun a x ↦ ‖f x a‖)
  refine hle.trans (hsum.trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun a _ ↦
    eLpNorm_norm (fun x ↦ f x a)
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) a).comp_aestronglyMeasurable hf)

/-- **Uniform $W^{1,q}(\mathbb{R}^3)$ bound for `bogovskiiAnnCl`** on all
$h \in C_c^\infty(B(0, R_2 + 1); \mathbb{C})$. -/
theorem exists_eLpNorm_bogovskiiAnnCl_W1_le {q : ℝ} (hq : 1 < q) (hR₂ : 0 < R₂ + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : Euclid3 → ℂ, ContDiff ℝ ∞ h →
      eLpNorm (d.bogovskiiAnnCl h) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal q) volume ∧
      eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl h)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal q) volume := by
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  obtain ⟨Cd, hCd, hdec⟩ := d.exists_eLpNorm_decomp_le hq hR₂
  have hraw0 : ∀ i : Fin d.N, ∃ C₀ : ℝ≥0, ∀ (j : Fin 3) (g : Euclid3 → ℂ), Continuous g →
      tsupport g ⊆ ball 0 (R₂ + 1) →
      eLpNorm (bogovskiiRawCoord (d.bump i) g j) (ENNReal.ofReal q) volume ≤
        C₀ * eLpNorm g (ENNReal.ofReal q) volume := fun i ↦
    exists_eLpNorm_bogovskiiRawCoord_le (d.hbump_cd i).continuous hR₂
      (d.tsupport_bump_subset_ball i) hq.le
  have hraw1 : ∀ i : Fin d.N, ∃ C₁ : ℝ≥0, ∀ (j k : Fin 3) (g : Euclid3 → ℂ), ContDiff ℝ ∞ g →
      tsupport g ⊆ ball 0 (R₂ + 1) →
      eLpNorm (partialDerivComplex k (bogovskiiRawCoord (d.bump i) g j)) (ENNReal.ofReal q) volume ≤
        C₁ * eLpNorm g (ENNReal.ofReal q) volume := fun i ↦
    exists_eLpNorm_partialDeriv_bogovskiiRawCoord_le (d.hbump_cd i) hR₂
      (d.tsupport_bump_subset_ball i) hq
  choose C₀ hC₀ using hraw0
  choose C₁ hC₁ using hraw1
  let K : ℝ := ∑ i : Fin d.N, max (C₀ i : ℝ) (C₁ i : ℝ)
  let C : ℝ := 9 * (K + 1) * Cd
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ ↦
    le_trans (NNReal.coe_nonneg (C₀ i)) (le_max_left (C₀ i : ℝ) (C₁ i : ℝ))
  refine ⟨C, by dsimp only [C]; positivity, fun h hh ↦ ?_⟩
  have hbu_cd := d.contDiff_bogovskiiAnnCl hh
  have hcoord0 : ∀ j : Fin 3,
      eLpNorm (fun x ↦ d.bogovskiiAnnCl h x j) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (K * Cd) * eLpNorm h (ENNReal.ofReal q) volume := by
    intro j
    have heq : (fun x ↦ d.bogovskiiAnnCl h x j) =
        fun x ↦ ∑ i : Fin d.N, bogovskiiRawCoord (d.bump i) (d.decomp i h) j x := by
      ext x; simp [bogovskiiAnnCl_apply, bogovskiiRaw_apply]
    rw [heq]
    calc eLpNorm (fun x ↦ ∑ i : Fin d.N, bogovskiiRawCoord (d.bump i) (d.decomp i h) j x)
            (ENNReal.ofReal q) volume
        ≤ ∑ i : Fin d.N, eLpNorm (bogovskiiRawCoord (d.bump i) (d.decomp i h) j)
            (ENNReal.ofReal q) volume :=
          eLpNorm_finsetSum_le hp1 _ _
      _ ≤ ∑ i : Fin d.N, (C₀ i : ℝ≥0∞) * (ENNReal.ofReal Cd *
            eLpNorm h (ENNReal.ofReal q) volume) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (hC₀ i j _ (d.contDiff_decomp i hh).continuous
            (d.tsupport_decomp_subset_ball i h)).trans (by gcongr; exact (hdec i h hh).1)
      _ = (∑ i : Fin d.N, ENNReal.ofReal (C₀ i : ℝ)) * ENNReal.ofReal Cd *
            eLpNorm h (ENNReal.ofReal q) volume := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (K * Cd) * eLpNorm h (ENNReal.ofReal q) volume := by
          rw [ENNReal.ofReal_mul hK0]
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ NNReal.coe_nonneg _]
          exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ le_max_left _ _)
  have hdiff_all : ∀ (x : Euclid3) (j : Fin 3),
      DifferentiableAt ℝ (fun y ↦ d.bogovskiiAnnCl h y j) x := fun x j ↦
    (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).contDiff.comp hbu_cd).differentiable
      (by simp)).differentiableAt
  have hcoord1 : ∀ p : Fin 3 × Fin 3,
      eLpNorm (fun x ↦ classicalGradVec3C (d.bogovskiiAnnCl h) x p) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (K * Cd) * eLpNorm h (ENNReal.ofReal q) volume := by
    intro p
    have heq : (fun x ↦ classicalGradVec3C (d.bogovskiiAnnCl h) x p) =
        fun x ↦ ∑ i : Fin d.N,
          partialDerivComplex p.2 (bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1) x := by
      ext x
      have hdiff_i : ∀ i : Fin d.N,
          DifferentiableAt ℝ (bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1) x := fun i ↦
        ((contDiff_bogovskiiRawCoord (d.hbump_cd i) (d.hasCompactSupport_bump i)
          (d.contDiff_decomp i hh) (d.hasCompactSupport_decomp i h) p.1).differentiable
          (by simp)).differentiableAt
      have hsum_fn : (fun y ↦ d.bogovskiiAnnCl h y p.1) =
          ∑ i : Fin d.N, bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1 := by
        ext y; simp [bogovskiiAnnCl_apply, bogovskiiRaw_apply]
      rw [classicalGradVec3C_eq_partialDerivComplex (hdiff_all x) p.1 p.2, hsum_fn,
        partialDerivComplex_apply, fderiv_sum fun i _ ↦ hdiff_i i, sum_apply]
      rfl
    rw [heq]
    calc eLpNorm (fun x ↦ ∑ i : Fin d.N,
            partialDerivComplex p.2 (bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1) x)
            (ENNReal.ofReal q) volume
        ≤ ∑ i : Fin d.N, eLpNorm
            (partialDerivComplex p.2 (bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1))
            (ENNReal.ofReal q) volume :=
          eLpNorm_finsetSum_le hp1 _ _
      _ ≤ ∑ i : Fin d.N, (C₁ i : ℝ≥0∞) * (ENNReal.ofReal Cd *
            eLpNorm h (ENNReal.ofReal q) volume) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (hC₁ i p.1 p.2 _ (d.contDiff_decomp i hh)
            (d.tsupport_decomp_subset_ball i h)).trans (by gcongr; exact (hdec i h hh).1)
      _ = (∑ i : Fin d.N, ENNReal.ofReal (C₁ i : ℝ)) * ENNReal.ofReal Cd *
            eLpNorm h (ENNReal.ofReal q) volume := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (K * Cd) * eLpNorm h (ENNReal.ofReal q) volume := by
          rw [ENNReal.ofReal_mul hK0]
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ NNReal.coe_nonneg _]
          exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ le_max_right _ _)
  have hgrad_cont : Continuous (classicalGradVec3C (d.bogovskiiAnnCl h)) := by
    have hcomp : ∀ p : Fin 3 × Fin 3,
        Continuous (fun x ↦ classicalGradVec3C (d.bogovskiiAnnCl h) x p) := fun p ↦ by
      have hcd : ContDiff ℝ ∞ (fun y ↦ d.bogovskiiAnnCl h y p.1) :=
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) p.1).contDiff.comp hbu_cd
      have heq : (fun x ↦ classicalGradVec3C (d.bogovskiiAnnCl h) x p) =
          partialDerivComplex p.2 (fun y ↦ d.bogovskiiAnnCl h y p.1) :=
        funext fun x ↦ classicalGradVec3C_eq_partialDerivComplex (hdiff_all x) p.1 p.2
      rw [heq]; exact (contDiff_partialDerivComplex p.2 hcd).continuous
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℂ)).symm.continuous.comp
      (continuous_pi hcomp)
  constructor
  · calc eLpNorm (d.bogovskiiAnnCl h) (ENNReal.ofReal q) volume
        ≤ ∑ j : Fin 3, eLpNorm (fun x ↦ d.bogovskiiAnnCl h x j) (ENNReal.ofReal q) volume :=
          eLpNorm_piLp_le_sum hp1 hbu_cd.continuous.aestronglyMeasurable
      _ ≤ ∑ _j : Fin 3, ENNReal.ofReal (K * Cd) * eLpNorm h (ENNReal.ofReal q) volume :=
          Finset.sum_le_sum fun j _ ↦ hcoord0 j
      _ = ENNReal.ofReal (3 * (K * Cd)) * eLpNorm h (ENNReal.ofReal q) volume := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
          norm_num
      _ ≤ ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal q) volume := by
          gcongr; dsimp only [C]; nlinarith
  · calc eLpNorm (classicalGradVec3C (d.bogovskiiAnnCl h)) (ENNReal.ofReal q) volume
        ≤ ∑ p : Fin 3 × Fin 3,
            eLpNorm (fun x ↦ classicalGradVec3C (d.bogovskiiAnnCl h) x p)
              (ENNReal.ofReal q) volume :=
          eLpNorm_piLp_le_sum hp1 hgrad_cont.aestronglyMeasurable
      _ ≤ ∑ _p : Fin 3 × Fin 3, ENNReal.ofReal (K * Cd) * eLpNorm h (ENNReal.ofReal q) volume :=
          Finset.sum_le_sum fun p _ ↦ hcoord1 p
      _ = ENNReal.ofReal (9 * (K * Cd)) * eLpNorm h (ENNReal.ofReal q) volume := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9),
            ENNReal.ofReal_ofNat]
          norm_num
      _ ≤ ENNReal.ofReal C * eLpNorm h (ENNReal.ofReal q) volume := by
          gcongr; dsimp only [C]; nlinarith

/-- **Uniform $W^{2,q}(\mathbb{R}^3)$ bound for `bogovskiiAnnCl`** on all
$h \in C^\infty(\mathbb{R}^3; \mathbb{C})$. -/
theorem exists_eLpNorm_bogovskiiAnnCl_W2_le {q : ℝ} (hq : 1 < q) (hR₂ : 0 < R₂ + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : Euclid3 → ℂ, ContDiff ℝ ∞ h →
      eLpNorm (classicalHessVec3C (d.bogovskiiAnnCl h)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C *
          (eLpNorm h (ENNReal.ofReal q) volume +
            ∑ k : Fin 3, eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume) := by
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  obtain ⟨Cd, hCd, hdec⟩ := d.exists_eLpNorm_decomp_le hq hR₂
  have hraw2 : ∀ i : Fin d.N, ∃ C₂ : ℝ≥0, ∀ (j k l : Fin 3) (g : Euclid3 → ℂ), ContDiff ℝ ∞ g →
      tsupport g ⊆ ball 0 (R₂ + 1) →
      eLpNorm (partialDerivComplex l (partialDerivComplex k (bogovskiiRawCoord (d.bump i) g j)))
          (ENNReal.ofReal q) volume ≤
        C₂ * (eLpNorm g (ENNReal.ofReal q) volume +
          eLpNorm (partialDerivComplex k g) (ENNReal.ofReal q) volume) := fun i ↦
    exists_eLpNorm_secondDeriv_bogovskiiRawCoord_le (d.hbump_cd i) hR₂
      (d.tsupport_bump_subset_ball i) hq
  choose C₂ hC₂ using hraw2
  let K : ℝ := ∑ i : Fin d.N, (C₂ i : ℝ)
  let C : ℝ := 54 * (K + 1) * Cd
  refine ⟨C, by positivity, fun h hh ↦ ?_⟩
  have hbu_cd := d.contDiff_bogovskiiAnnCl hh
  have hhess_cont : Continuous (classicalHessVec3C (d.bogovskiiAnnCl h)) := by
    have hcomp : ∀ p : Fin 3 × Fin 3 × Fin 3,
        Continuous (fun x ↦ classicalHessVec3C (d.bogovskiiAnnCl h) x p) := fun p ↦ by
      have hcd : ContDiff ℝ ∞ (fun y ↦ d.bogovskiiAnnCl h y p.1) :=
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) p.1).contDiff.comp hbu_cd
      have heq : (fun x ↦ classicalHessVec3C (d.bogovskiiAnnCl h) x p) =
          partialDerivComplex p.2.1
            (partialDerivComplex p.2.2 (fun y ↦ d.bogovskiiAnnCl h y p.1)) :=
        funext fun x ↦ classicalHessVec3C_eq_partialDerivComplex hbu_cd x p
      rw [heq]
      exact (contDiff_partialDerivComplex p.2.1 (contDiff_partialDerivComplex p.2.2 hcd)).continuous
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 × Fin 3 ↦ ℂ)).symm.continuous.comp
      (continuous_pi hcomp)
  have hcoord2 : ∀ p : Fin 3 × Fin 3 × Fin 3,
      eLpNorm (fun x ↦ classicalHessVec3C (d.bogovskiiAnnCl h) x p) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (2 * K * Cd) *
          (eLpNorm h (ENNReal.ofReal q) volume +
            ∑ k : Fin 3, eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume) := by
    intro p
    have heq : (fun x ↦ classicalHessVec3C (d.bogovskiiAnnCl h) x p) =
        fun x ↦ ∑ i : Fin d.N,
          partialDerivComplex p.2.1
            (partialDerivComplex p.2.2 (bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1)) x := by
      ext x
      rw [classicalHessVec3C_eq_partialDerivComplex hbu_cd x p]
      have h1 : partialDerivComplex p.2.2 (fun y ↦ d.bogovskiiAnnCl h y p.1) =
          ∑ i : Fin d.N,
            partialDerivComplex p.2.2 (bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1) := by
        ext y
        have hsum_fn : (fun z ↦ d.bogovskiiAnnCl h z p.1) =
            ∑ i : Fin d.N, bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1 := by
          ext z; simp [bogovskiiAnnCl_apply, bogovskiiRaw_apply]
        rw [hsum_fn, partialDerivComplex_apply,
          fderiv_sum fun i _ ↦ ((contDiff_bogovskiiRawCoord (d.hbump_cd i)
            (d.hasCompactSupport_bump i) (d.contDiff_decomp i hh)
            (d.hasCompactSupport_decomp i h) p.1).differentiable (by simp)).differentiableAt,
          sum_apply]
        simp [partialDerivComplex_apply]
      rw [h1, partialDerivComplex_apply,
        fderiv_sum fun i _ ↦ ((contDiff_partialDerivComplex p.2.2
          (contDiff_bogovskiiRawCoord (d.hbump_cd i) (d.hasCompactSupport_bump i)
            (d.contDiff_decomp i hh) (d.hasCompactSupport_decomp i h) p.1)).differentiable
          (by simp)).differentiableAt,
        sum_apply]
      rfl
    rw [heq]
    let Bsum : ℝ≥0∞ := eLpNorm h (ENNReal.ofReal q) volume +
      ∑ k : Fin 3, eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume
    calc eLpNorm (fun x ↦ ∑ i : Fin d.N, partialDerivComplex p.2.1
            (partialDerivComplex p.2.2 (bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1)) x)
            (ENNReal.ofReal q) volume
        ≤ ∑ i : Fin d.N, eLpNorm (partialDerivComplex p.2.1
            (partialDerivComplex p.2.2 (bogovskiiRawCoord (d.bump i) (d.decomp i h) p.1)))
            (ENNReal.ofReal q) volume :=
          eLpNorm_finsetSum_le hp1 _ _
      _ ≤ ∑ i : Fin d.N, (C₂ i : ℝ≥0∞) * (ENNReal.ofReal (2 * Cd) * Bsum) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (hC₂ i p.1 p.2.2 p.2.1 _ (d.contDiff_decomp i hh)
            (d.tsupport_decomp_subset_ball i h)).trans ?_
          gcongr
          have h1 := (hdec i h hh).1
          have h2 := (hdec i h hh).2 p.2.2
          have hle_sum : eLpNorm (partialDerivComplex p.2.2 h) (ENNReal.ofReal q) volume ≤
              ∑ k : Fin 3, eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume :=
            Finset.single_le_sum
              (f := fun k : Fin 3 ↦ eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume)
              (fun _ _ ↦ bot_le) (Finset.mem_univ p.2.2)
          calc eLpNorm (d.decomp i h) (ENNReal.ofReal q) volume +
                eLpNorm (partialDerivComplex p.2.2 (d.decomp i h)) (ENNReal.ofReal q) volume
              ≤ ENNReal.ofReal Cd * eLpNorm h (ENNReal.ofReal q) volume +
                  ENNReal.ofReal Cd * (eLpNorm h (ENNReal.ofReal q) volume +
                    eLpNorm (partialDerivComplex p.2.2 h) (ENNReal.ofReal q) volume) :=
                add_le_add h1 h2
            _ ≤ ENNReal.ofReal Cd * eLpNorm h (ENNReal.ofReal q) volume +
                  ENNReal.ofReal Cd * Bsum := by dsimp only [Bsum]; gcongr
            _ ≤ ENNReal.ofReal Cd * Bsum + ENNReal.ofReal Cd * Bsum := by
                gcongr; exact le_self_add
            _ = ENNReal.ofReal (2 * Cd) * Bsum := by
                rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
                ring
      _ = ENNReal.ofReal (2 * K * Cd) * Bsum := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          simp_rw [← ENNReal.ofReal_coe_nnreal]
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ NNReal.coe_nonneg _,
            ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _)]
          congr 2; ring
  calc eLpNorm (classicalHessVec3C (d.bogovskiiAnnCl h)) (ENNReal.ofReal q) volume
      ≤ ∑ p : Fin 3 × Fin 3 × Fin 3,
          eLpNorm (fun x ↦ classicalHessVec3C (d.bogovskiiAnnCl h) x p)
            (ENNReal.ofReal q) volume :=
        eLpNorm_piLp_le_sum hp1 hhess_cont.aestronglyMeasurable
    _ ≤ ∑ _p : Fin 3 × Fin 3 × Fin 3, ENNReal.ofReal (2 * K * Cd) *
          (eLpNorm h (ENNReal.ofReal q) volume +
            ∑ k : Fin 3, eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume) :=
        Finset.sum_le_sum fun p _ ↦ hcoord2 p
    _ = ENNReal.ofReal (27 * (2 * K * Cd)) *
          (eLpNorm h (ENNReal.ofReal q) volume +
            ∑ k : Fin 3, eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27), ENNReal.ofReal_ofNat]
        norm_num
    _ ≤ ENNReal.ofReal C *
          (eLpNorm h (ENNReal.ofReal q) volume +
            ∑ k : Fin 3, eLpNorm (partialDerivComplex k h) (ENNReal.ofReal q) volume) := by
        gcongr; dsimp only [C]
        have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _
        nlinarith

end AnnularStarCover

end TauCeti.PDE
