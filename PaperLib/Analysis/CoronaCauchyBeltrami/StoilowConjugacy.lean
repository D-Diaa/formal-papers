module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StoilowStraightening

import PaperLib.Analysis.CoronaCauchyBeltrami.QuasiconformalInverse
import PaperLib.Analysis.CoronaCauchyBeltrami.StoilowConjProof

/-!
# Ahlfors Inverse Quasiconformality and Stoilow–Ahlfors–Bers Beltrami Conjugacy

This leaf module proves Ahlfors's planar analytic inverse quasiconformality theorem
(`Complex.ahlfors_inverse_quasiconformal`, under standard Lean axioms) and the
Stoilow–Ahlfors–Bers quasiregular Beltrami conjugacy theorem
(`Complex.stoilow_beltrami_conjugacy`, under standard Lean axioms), together with their
unconditional consequences, building on the infrastructure, base-case witnesses,
hypothesis-sharpness counterexamples, and monic power rigidity theory in
`PaperLib.Analysis.CoronaCauchyBeltrami.StoilowStraightening`:

1. **Main theorems**:
   - `Complex.ahlfors_inverse_quasiconformal` (Ahlfors 1954; Lehto–Virtanen 1973; Astala–Iwaniec–
     Martin 2009): the planar inverse of an analytic Sobolev ($W^{1,2}_{\mathrm{loc}}$ / ACL)
     $K$-quasiconformal homeomorphism between open domains $\Omega, \Omega' \subseteq \mathbb{C}$
     is an analytic $K$-quasiconformal homeomorphism from $\Omega'$ onto $\Omega$.
   - `Complex.stoilow_beltrami_conjugacy` (Stoilow 1928; Bojarski 1957; Ahlfors–Bers 1960): for
     every global Beltrami quasiregular intertwining datum $(k_1, k_2, K, \mu_1, \mu_2, F, \rho_1,
     \rho_2)$ (`PaperLib.Complex.IsBeltramiQuasiregularIntertwining`), the conjugate map
     $w \mapsto \rho_2(F(\rho_1^{-1}(w)))$ is entire on $\mathbb{C}$.
2. **Unconditional consequences**:
   - Unconditional inverse $K(k)$-quasiconformality for compactly supported $k$-Beltrami solutions
     $\rho^{-1}$ and origin-centered inverses $\mathring{\rho}^{-1}$ on arbitrary open domains
     $\Omega'$, on $\mathbb{C}$, and on the unit disk $B(0, 1)$, plus global symmetry
     `Complex.isQuasiconformalHomeomorphOn_symm_iff` and `Complex.isQuasiconformalHomeomorph_symm`.
   - Unconditional holomorphicity of the origin-centered conjugate, unconditional Monic Power
     Straightening in both conjugate and intertwining forms (and combined with
     `Complex.ahlforsBers_compactBeltrami` for existence and uniqueness of $(\rho_1, \rho_2)$),
     Weyl's lemma for global $1$-quasiregular maps
     (`Complex.differentiable_of_isKQuasiregularOn_one` and
     `Complex.isKQuasiregularOn_one_univ_iff_differentiable`), and unconditional existence of
     compact Beltrami solutions satisfying the sharp $3R$ and $5R$ Grunsky–Bieberbach displacement
     bounds.

## Main declarations

- `Complex.ahlfors_inverse_quasiconformal`, `Complex.stoilow_beltrami_conjugacy`
- `Complex.isQuasiconformalHomeomorphOn_symm`, `Complex.isQuasiconformalHomeomorphOn_symm_univ`,
  `Complex.isQuasiconformalHomeomorphOn_symm_ball`,
  `Complex.isQuasiconformalHomeomorphOn_originSymm`,
  `Complex.isQuasiconformalHomeomorphOn_originSymm_univ`,
  `Complex.isQuasiconformalHomeomorphOn_originSymm_ball`,
  `Complex.isQuasiconformalHomeomorphOn_symm_iff`,
  `Complex.isQuasiconformalHomeomorph_symm`, `Complex.isQuasiconformalHomeomorph_symm_iff`
- `Complex.differentiable_originBeltramiHomeomorph_conj`,
  `Complex.originBeltramiHomeomorph_conj_eq_pow`,
  `Complex.originBeltramiHomeomorph_apply_eq_pow`,
  `Complex.exists_originBeltramiHomeomorph_apply_eq_pow`,
  `Complex.existsUnique_originBeltramiHomeomorph_apply_eq_pow`,
  `Complex.differentiable_of_isKQuasiregularOn_one`,
  `Complex.isKQuasiregularOn_one_univ_iff_differentiable`,
  `Complex.exists_isCompactBeltramiSolution_norm_sub_self_le_three_mul`,
  `Complex.exists_originBeltramiHomeomorph_norm_sub_self_le_five_mul`
-/

public section

namespace Complex

open Filter
open PaperLib.Complex
open scoped Topology

/-! ### 1. Ahlfors Inverse Quasiconformality and Stoilow Conjugacy -/

section Megatheorems

/-- **Ahlfors inverse Sobolev quasiconformality theorem** (Ahlfors 1954, *J. Analyse Math.* 3,
1–58; Lehto–Virtanen 1973, *Quasiconformal Mappings in the Plane*, Ch. IV; Astala–Iwaniec–Martin
2009, *Elliptic Partial Differential Equations and Quasiconformal Mappings in the Plane*,
Ch. 3): for every `K ≥ 1`, all open domains `Ω, Ω' ⊆ ℂ`, and all maps `f, g : ℂ → ℂ` with
`Set.MapsTo g Ω' Ω`, `Set.LeftInvOn g f Ω`, `Set.RightInvOn g f Ω'`, and
`IsQuasiconformalHomeomorphOn K f Ω Ω'`, the inverse `g` satisfies
`IsQuasiconformalHomeomorphOn K g Ω' Ω`. -/
theorem ahlfors_inverse_quasiconformal {K : ℝ} (hK : 1 ≤ K) {Ω Ω' : Set ℂ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') {f g : ℂ → ℂ} (hmaps : Set.MapsTo g Ω' Ω)
    (hleft : Set.LeftInvOn g f Ω) (hright : Set.RightInvOn g f Ω')
    (hf : IsQuasiconformalHomeomorphOn K f Ω Ω') :
    IsQuasiconformalHomeomorphOn K g Ω' Ω :=
  ahlfors_inverse_quasiconformal_proof hK hΩ hΩ' hmaps hleft hright hf

/-- **Stoilow–Ahlfors–Bers quasiregular Beltrami conjugacy theorem** (Stoilow 1928; Bojarski
1957; Ahlfors–Bers 1960, *Ann. of Math.* 72, 385–404; Astala–Iwaniec–Martin 2009, Ch. 5):
whenever `IsBeltramiQuasiregularIntertwining k₁ k₂ K μ₁ μ₂ F ρ₁ ρ₂` holds on `ℂ`, the conjugate
map `w ↦ ρ₂ (F (ρ₁.symm w))` is entire (`Differentiable ℂ`) on `ℂ`. -/
theorem stoilow_beltrami_conjugacy {k₁ k₂ K : ℝ} {μ₁ μ₂ F : ℂ → ℂ} {ρ₁ ρ₂ : ℂ ≃ₜ ℂ}
    (h : IsBeltramiQuasiregularIntertwining k₁ k₂ K μ₁ μ₂ F ρ₁ ρ₂) :
    Differentiable ℂ (fun w : ℂ ↦ ρ₂ (F (ρ₁.symm w))) :=
  stoilow_beltrami_conjugacy_proof h

end Megatheorems

/-! ### 2. Unconditional Inverse Quasiconformality Corollaries -/

section InverseQuasiconformalityCorollaries

private lemma isQuasiconformalHomeomorphOn_symm_open {K : ℝ} (φ : ℂ ≃ₜ ℂ)
    (hqc : IsQuasiconformalHomeomorphOn K φ Set.univ Set.univ) {Ω' : Set ℂ} (hΩ' : IsOpen Ω') :
    IsQuasiconformalHomeomorphOn K φ.symm Ω' (φ ⁻¹' Ω') :=
  ahlfors_inverse_quasiconformal hqc.one_le (hΩ'.preimage φ.continuous) hΩ'
    (fun w hw ↦ by rw [Set.mem_preimage, φ.apply_symm_apply]; exact hw)
    (fun z _ ↦ φ.symm_apply_apply z) (fun w _ ↦ φ.apply_symm_apply w)
    (isQuasiconformalHomeomorphOn_preimage_of_univ φ hqc Ω')

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞` and any open set
`Ω' ⊆ ℂ`, the inverse `ρ.symm` satisfies `IsQuasiconformalHomeomorphOn (maximalDilatation k)`
from `Ω'` onto `ρ ⁻¹' Ω'`. -/
theorem isQuasiconformalHomeomorphOn_symm {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {Ω' : Set ℂ} (hΩ' : IsOpen Ω') :
    IsQuasiconformalHomeomorphOn (maximalDilatation k) ρ.symm Ω' (ρ ⁻¹' Ω') :=
  isQuasiconformalHomeomorphOn_symm_open ρ hρ.isQuasiconformalHomeomorphOn hΩ'

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`, the inverse `ρ.symm`
satisfies `IsQuasiconformalHomeomorphOn (maximalDilatation k)` from `ℂ` onto `ℂ`. -/
theorem isQuasiconformalHomeomorphOn_symm_univ {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    IsQuasiconformalHomeomorphOn (maximalDilatation k) ρ.symm Set.univ Set.univ := by
  simpa only [Set.preimage_univ] using isQuasiconformalHomeomorphOn_symm hρ isOpen_univ

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`, the inverse `ρ.symm`
satisfies `IsQuasiconformalHomeomorphOn (maximalDilatation k)` from `ball 0 1` onto
`ρ ⁻¹' ball 0 1`. -/
theorem isQuasiconformalHomeomorphOn_symm_ball {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    IsQuasiconformalHomeomorphOn (maximalDilatation k) ρ.symm
      (Metric.ball (0 : ℂ) 1) (ρ ⁻¹' Metric.ball (0 : ℂ) 1) :=
  isQuasiconformalHomeomorphOn_symm hρ Metric.isOpen_ball

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞` and any open set
`Ω' ⊆ ℂ`, `(originBeltramiHomeomorph ρ).symm` satisfies
`IsQuasiconformalHomeomorphOn (maximalDilatation k)` from `Ω'` onto
`(originBeltramiHomeomorph ρ) ⁻¹' Ω'`. -/
theorem isQuasiconformalHomeomorphOn_originSymm {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {Ω' : Set ℂ} (hΩ' : IsOpen Ω') :
    IsQuasiconformalHomeomorphOn (maximalDilatation k)
      (originBeltramiHomeomorph ρ).symm Ω' (originBeltramiHomeomorph ρ ⁻¹' Ω') :=
  isQuasiconformalHomeomorphOn_symm_open (originBeltramiHomeomorph ρ)
    (isQuasiconformalHomeomorphOn_originBeltramiHomeomorph hρ) hΩ'

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`,
`(originBeltramiHomeomorph ρ).symm` satisfies `IsQuasiconformalHomeomorphOn (maximalDilatation k)`
from `ℂ` onto `ℂ`. -/
theorem isQuasiconformalHomeomorphOn_originSymm_univ {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    IsQuasiconformalHomeomorphOn (maximalDilatation k)
      (originBeltramiHomeomorph ρ).symm Set.univ Set.univ := by
  simpa only [Set.preimage_univ] using isQuasiconformalHomeomorphOn_originSymm hρ isOpen_univ

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`,
`(originBeltramiHomeomorph ρ).symm` satisfies `IsQuasiconformalHomeomorphOn (maximalDilatation k)`
from `ball 0 1` onto `(originBeltramiHomeomorph ρ) ⁻¹' ball 0 1`. -/
theorem isQuasiconformalHomeomorphOn_originSymm_ball {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    IsQuasiconformalHomeomorphOn (maximalDilatation k)
      (originBeltramiHomeomorph ρ).symm (Metric.ball (0 : ℂ) 1)
      (originBeltramiHomeomorph ρ ⁻¹' Metric.ball (0 : ℂ) 1) :=
  isQuasiconformalHomeomorphOn_originSymm hρ Metric.isOpen_ball

/-- Symmetry of global analytic `K`-quasiconformality under inversion: for every `K : ℝ` (in
particular for `1 ≤ K`) and global homeomorphism `ρ : ℂ ≃ₜ ℂ`, `ρ` is `K`-quasiconformal on `ℂ`
if and only if `ρ.symm` is `K`-quasiconformal on `ℂ`. -/
theorem isQuasiconformalHomeomorphOn_symm_iff {K : ℝ} (ρ : ℂ ≃ₜ ℂ) :
    IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ ↔
      IsQuasiconformalHomeomorphOn K ρ.symm Set.univ Set.univ :=
  ⟨fun h ↦ ahlfors_inverse_quasiconformal h.one_le isOpen_univ isOpen_univ
      (Set.mapsTo_univ _ _) (fun z _ ↦ ρ.symm_apply_apply z)
      (fun w _ ↦ ρ.apply_symm_apply w) h,
    fun h ↦ ahlfors_inverse_quasiconformal h.one_le isOpen_univ isOpen_univ
      (Set.mapsTo_univ _ _) (fun w _ ↦ ρ.apply_symm_apply w)
      (fun z _ ↦ ρ.symm_apply_apply z) h⟩

/-- The inverse of a global quasiconformal homeomorphism `ρ : ℂ ≃ₜ ℂ` is a global quasiconformal
homeomorphism. -/
theorem isQuasiconformalHomeomorph_symm {ρ : ℂ ≃ₜ ℂ} (hρ : IsQuasiconformalHomeomorph ρ) :
    IsQuasiconformalHomeomorph ρ.symm :=
  let ⟨K, hK⟩ := hρ
  ⟨K, (isQuasiconformalHomeomorphOn_symm_iff ρ).mp hK⟩

/-- A global planar homeomorphism `ρ : ℂ ≃ₜ ℂ` is quasiconformal if and only if its inverse
`ρ.symm` is quasiconformal. -/
theorem isQuasiconformalHomeomorph_symm_iff (ρ : ℂ ≃ₜ ℂ) :
    IsQuasiconformalHomeomorph ρ ↔ IsQuasiconformalHomeomorph ρ.symm :=
  ⟨isQuasiconformalHomeomorph_symm, fun h ↦ by simpa using isQuasiconformalHomeomorph_symm h⟩

end InverseQuasiconformalityCorollaries

/-! ### 3. Unconditional Stoilow Conjugacy, Power Straightening, and Displacement Corollaries -/

section StoilowConjugacyCorollaries

/-- If `ρ₁` and `ρ₂` satisfy `IsCompactBeltramiSolution` for `μ₁` and `μ₂`, and `F : ℂ → ℂ`
satisfies `IsKQuasiregularOn K F Set.univ` and `SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ`, then
`w ↦ originBeltramiHomeomorph ρ₂ (F ((originBeltramiHomeomorph ρ₁).symm w))` is entire on `ℂ`. -/
theorem differentiable_originBeltramiHomeomorph_conj {k₁ k₂ K : ℝ} {μ₁ μ₂ F : ℂ → ℂ}
    {ρ₁ ρ₂ : ℂ ≃ₜ ℂ} (hρ₁ : IsCompactBeltramiSolution k₁ μ₁ ρ₁)
    (hρ₂ : IsCompactBeltramiSolution k₂ μ₂ ρ₂) (hF_qr : IsKQuasiregularOn K F Set.univ)
    (hF_pb : SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ) :
    Differentiable ℂ
      (fun w : ℂ ↦ originBeltramiHomeomorph ρ₂ (F ((originBeltramiHomeomorph ρ₁).symm w))) := by
  have hdiff : Differentiable ℂ (fun u : ℂ ↦ ρ₂ (F (ρ₁.symm u))) :=
    stoilow_beltrami_conjugacy ⟨hρ₁, hρ₂, hF_qr, hF_pb⟩
  change Differentiable ℂ (fun w : ℂ ↦ ρ₂ (F (ρ₁.symm (w + ρ₁ 0))) - ρ₂ 0)
  exact (hdiff.comp (differentiable_id.add_const (ρ₁ 0))).sub_const (ρ₂ 0)

/-- **Unconditional Monic Power Straightening Theorem** (conjugate form): if `d ≥ 1`, `ρ₁` and
`ρ₂` satisfy `IsCompactBeltramiSolution k₁ μ₁ ρ₁` and `IsCompactBeltramiSolution k₂ μ₂ ρ₂`, and
`F : ℂ → ℂ` satisfies `IsKQuasiregularOn K F Set.univ`,
`SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ`, `F z = 0 ↔ z = 0` for all `z ∈ ℂ`, and
`lim_{z → ∞} F z / z ^ d = 1` along `cocompact ℂ`, then for every `w ∈ ℂ`,
`originBeltramiHomeomorph ρ₂ (F ((originBeltramiHomeomorph ρ₁).symm w)) = w ^ d`. -/
theorem originBeltramiHomeomorph_conj_eq_pow {d : ℕ} (hd : 1 ≤ d) {k₁ k₂ K : ℝ}
    {μ₁ μ₂ F : ℂ → ℂ} {ρ₁ ρ₂ : ℂ ≃ₜ ℂ}
    (hρ₁ : IsCompactBeltramiSolution k₁ μ₁ ρ₁) (hρ₂ : IsCompactBeltramiSolution k₂ μ₂ ρ₂)
    (hF_qr : IsKQuasiregularOn K F Set.univ)
    (hF_pb : SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ)
    (hF_zero : ∀ z : ℂ, F z = 0 ↔ z = 0)
    (hF_lim : Tendsto (fun z : ℂ ↦ F z / z ^ d) (cocompact ℂ) (𝓝 1)) (w : ℂ) :
    originBeltramiHomeomorph ρ₂ (F ((originBeltramiHomeomorph ρ₁).symm w)) = w ^ d := by
  let φ₁ := originBeltramiHomeomorph ρ₁
  let φ₂ := originBeltramiHomeomorph ρ₂
  have hP : Differentiable ℂ (fun u : ℂ ↦ φ₂ (F (φ₁.symm u))) :=
    differentiable_originBeltramiHomeomorph_conj hρ₁ hρ₂ hF_qr hF_pb
  have hzero : ∀ u : ℂ, u ≠ 0 → φ₂ (F (φ₁.symm u)) ≠ 0 := fun u hu h0 ↦
    hu ((originBeltramiHomeomorph_symm_eq_zero_iff ρ₁ u).mp
      ((hF_zero _).mp ((originBeltramiHomeomorph_eq_zero_iff ρ₂ _).mp h0)))
  have htend_symm : Tendsto φ₁.symm (cocompact ℂ) (cocompact ℂ) :=
    φ₁.symm.isClosedEmbedding.tendsto_cocompact
  have htend_F : Tendsto (fun u : ℂ ↦ F (φ₁.symm u)) (cocompact ℂ) (cocompact ℂ) :=
    (tendsto_cocompact_of_tendsto_div_pow hd hF_lim).comp htend_symm
  have h1 : Tendsto (fun u : ℂ ↦ φ₂ (F (φ₁.symm u)) / F (φ₁.symm u)) (cocompact ℂ) (𝓝 1) :=
    (tendsto_originBeltramiHomeomorph_div_self_cocompact hρ₂).comp htend_F
  have h2 : Tendsto (fun u : ℂ ↦ F (φ₁.symm u) / (φ₁.symm u) ^ d) (cocompact ℂ) (𝓝 1) :=
    hF_lim.comp htend_symm
  have h3 : Tendsto (fun u : ℂ ↦ (φ₁.symm u / u) ^ d) (cocompact ℂ) (𝓝 1) := by
    simpa only [one_pow] using
      (tendsto_originBeltramiHomeomorph_symm_div_self_cocompact hρ₁).pow d
  have hlim : Tendsto (fun u : ℂ ↦ φ₂ (F (φ₁.symm u)) / u ^ d) (cocompact ℂ) (𝓝 1) := by
    have hprod := (h1.mul h2).mul h3
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [(isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).compl_mem_cocompact]
      with u hu
    have hu0 : u ≠ 0 := Set.mem_compl_singleton_iff.mp hu
    have hzu0 : φ₁.symm u ≠ 0 := fun h0 ↦
      hu0 ((originBeltramiHomeomorph_symm_eq_zero_iff ρ₁ u).mp h0)
    have hFzu0 : F (φ₁.symm u) ≠ 0 := fun h0 ↦ hzu0 ((hF_zero _).mp h0)
    rw [div_pow]
    field_simp [hu0, pow_ne_zero d hu0, pow_ne_zero d hzu0, hFzu0]
  exact eq_pow_of_differentiable_of_ne_zero_of_tendsto_div_pow hP hzero hlim w

/-- **Unconditional Monic Power Straightening Theorem** (intertwining form): if `d ≥ 1`, `ρ₁` and
`ρ₂` satisfy `IsCompactBeltramiSolution k₁ μ₁ ρ₁` and `IsCompactBeltramiSolution k₂ μ₂ ρ₂`, and
`F : ℂ → ℂ` satisfies `IsKQuasiregularOn K F Set.univ`,
`SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ`, `F z = 0 ↔ z = 0` for all `z ∈ ℂ`, and
`lim_{z → ∞} F z / z ^ d = 1` along `cocompact ℂ`, then for every `z ∈ ℂ`,
`originBeltramiHomeomorph ρ₂ (F z) = (originBeltramiHomeomorph ρ₁ z) ^ d`. -/
theorem originBeltramiHomeomorph_apply_eq_pow {d : ℕ} (hd : 1 ≤ d) {k₁ k₂ K : ℝ}
    {μ₁ μ₂ F : ℂ → ℂ} {ρ₁ ρ₂ : ℂ ≃ₜ ℂ}
    (hρ₁ : IsCompactBeltramiSolution k₁ μ₁ ρ₁) (hρ₂ : IsCompactBeltramiSolution k₂ μ₂ ρ₂)
    (hF_qr : IsKQuasiregularOn K F Set.univ)
    (hF_pb : SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ)
    (hF_zero : ∀ z : ℂ, F z = 0 ↔ z = 0)
    (hF_lim : Tendsto (fun z : ℂ ↦ F z / z ^ d) (cocompact ℂ) (𝓝 1)) (z : ℂ) :
    originBeltramiHomeomorph ρ₂ (F z) = (originBeltramiHomeomorph ρ₁ z) ^ d := by
  simpa only [(originBeltramiHomeomorph ρ₁).symm_apply_apply z] using
    originBeltramiHomeomorph_conj_eq_pow hd hρ₁ hρ₂ hF_qr hF_pb hF_zero hF_lim
      (originBeltramiHomeomorph ρ₁ z)

/-- Existence and uniqueness of compact Beltrami straightening homeomorphisms for a monic
quasiregular map: given compactly supported Beltrami coefficients `μ₁, μ₂` and a global
`K`-quasiregular map `F : ℂ → ℂ` intertwining `μ₁, μ₂` with `F z = 0 ↔ z = 0` and
`lim_{z → ∞} F z / z ^ d = 1` (`d ≥ 1`), there exists a unique pair `(ρ₁, ρ₂)` of compactly
supported Beltrami solutions conformal at `∞` such that
`originBeltramiHomeomorph ρ₂ (F z) = (originBeltramiHomeomorph ρ₁ z) ^ d` for all `z ∈ ℂ`. -/
theorem existsUnique_originBeltramiHomeomorph_apply_eq_pow {d : ℕ} (hd : 1 ≤ d) {k₁ k₂ K : ℝ}
    {μ₁ μ₂ F : ℂ → ℂ} (hμ₁ : IsCompactBeltramiCoeff k₁ μ₁) (hμ₂ : IsCompactBeltramiCoeff k₂ μ₂)
    (hF_qr : IsKQuasiregularOn K F Set.univ)
    (hF_pb : SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ)
    (hF_zero : ∀ z : ℂ, F z = 0 ↔ z = 0)
    (hF_lim : Tendsto (fun z : ℂ ↦ F z / z ^ d) (cocompact ℂ) (𝓝 1)) :
    ∃! p : (ℂ ≃ₜ ℂ) × (ℂ ≃ₜ ℂ),
      IsCompactBeltramiSolution k₁ μ₁ p.1 ∧ IsCompactBeltramiSolution k₂ μ₂ p.2 ∧
        ∀ z : ℂ, originBeltramiHomeomorph p.2 (F z) = (originBeltramiHomeomorph p.1 z) ^ d := by
  obtain ⟨ρ₁, hρ₁, hρ₁_uniq⟩ := ahlforsBers_compactBeltrami hμ₁
  obtain ⟨ρ₂, hρ₂, hρ₂_uniq⟩ := ahlforsBers_compactBeltrami hμ₂
  refine ⟨(ρ₁, ρ₂), ⟨hρ₁, hρ₂,
      originBeltramiHomeomorph_apply_eq_pow hd hρ₁ hρ₂ hF_qr hF_pb hF_zero hF_lim⟩,
    fun p hp ↦ Prod.ext (hρ₁_uniq p.1 hp.1) (hρ₂_uniq p.2 hp.2.1)⟩

/-- Existence of compact Beltrami straightening homeomorphisms for a monic quasiregular map:
combining `Complex.ahlforsBers_compactBeltrami` and `Complex.originBeltramiHomeomorph_apply_eq_pow`,
given `IsCompactBeltramiCoeff k₁ μ₁`, `IsCompactBeltramiCoeff k₂ μ₂`, and `F : ℂ → ℂ` satisfying
`IsKQuasiregularOn K F Set.univ`, `SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ`,
`F z = 0 ↔ z = 0`, and `lim_{z → ∞} F z / z ^ d = 1` (`d ≥ 1`), there exist compact Beltrami
solutions `ρ₁, ρ₂ : ℂ ≃ₜ ℂ` such that
`originBeltramiHomeomorph ρ₂ (F z) = (originBeltramiHomeomorph ρ₁ z) ^ d` for all `z ∈ ℂ`. -/
theorem exists_originBeltramiHomeomorph_apply_eq_pow {d : ℕ} (hd : 1 ≤ d) {k₁ k₂ K : ℝ}
    {μ₁ μ₂ F : ℂ → ℂ} (hμ₁ : IsCompactBeltramiCoeff k₁ μ₁) (hμ₂ : IsCompactBeltramiCoeff k₂ μ₂)
    (hF_qr : IsKQuasiregularOn K F Set.univ)
    (hF_pb : SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ)
    (hF_zero : ∀ z : ℂ, F z = 0 ↔ z = 0)
    (hF_lim : Tendsto (fun z : ℂ ↦ F z / z ^ d) (cocompact ℂ) (𝓝 1)) :
    ∃ ρ₁ ρ₂ : ℂ ≃ₜ ℂ,
      IsCompactBeltramiSolution k₁ μ₁ ρ₁ ∧ IsCompactBeltramiSolution k₂ μ₂ ρ₂ ∧
        ∀ z : ℂ, originBeltramiHomeomorph ρ₂ (F z) = (originBeltramiHomeomorph ρ₁ z) ^ d := by
  obtain ⟨⟨ρ₁, ρ₂⟩, h, _⟩ :=
    existsUnique_originBeltramiHomeomorph_apply_eq_pow hd hμ₁ hμ₂ hF_qr hF_pb hF_zero hF_lim
  exact ⟨ρ₁, ρ₂, h⟩

/-- **Weyl's lemma for global `1`-quasiregular maps**: every globally `1`-quasiregular map
`F : ℂ → ℂ` (`IsKQuasiregularOn 1 F Set.univ`) is entire (`Differentiable ℂ F`). -/
theorem differentiable_of_isKQuasiregularOn_one {F : ℂ → ℂ} (hF : IsKQuasiregularOn 1 F Set.univ) :
    Differentiable ℂ F := by
  have hpb : SatisfiesBeltramiPullback 0 0 F Set.univ := by
    rw [satisfiesBeltramiPullback_iff]
    filter_upwards [hF.2.2.2.2.2.2] with z hz
    rw [beltramiEccentricity_one, zero_mul] at hz
    have hbar0 : planarWirtingerDerivBar F z = 0 := norm_le_zero_iff.mp hz
    simp [hbar0]
  exact stoilow_beltrami_conjugacy
    ⟨isCompactBeltramiSolution_refl, isCompactBeltramiSolution_refl, hF, hpb⟩

/-- Characterization of entire functions on `ℂ` as global `1`-quasiregular mappings:
`IsKQuasiregularOn 1 F Set.univ ↔ Differentiable ℂ F`. -/
theorem isKQuasiregularOn_one_univ_iff_differentiable {F : ℂ → ℂ} :
    IsKQuasiregularOn 1 F Set.univ ↔ Differentiable ℂ F :=
  ⟨differentiable_of_isKQuasiregularOn_one,
    fun hF ↦ isKQuasiregularOn_one_of_differentiableOn hF.differentiableOn isOpen_univ⟩

/-- Unconditional existence of a compactly supported `k`-Beltrami solution satisfying the sharp
Grunsky–Bieberbach global displacement bound `‖ρ z - z‖ ≤ 3 * R`: if `μ` is a compactly supported
`k`-Beltrami coefficient with `tsupport μ ⊆ closedBall 0 R` (`R > 0`), then there exists
`ρ : ℂ ≃ₜ ℂ` satisfying `IsCompactBeltramiSolution k μ ρ` and `‖ρ z - z‖ ≤ 3 * R` for all
`z ∈ ℂ`. -/
theorem exists_isCompactBeltramiSolution_norm_sub_self_le_three_mul {k R : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) (hR : 0 < R)
    (hsupp : tsupport μ ⊆ Metric.closedBall (0 : ℂ) R) :
    ∃ ρ : ℂ ≃ₜ ℂ, IsCompactBeltramiSolution k μ ρ ∧ ∀ z : ℂ, ‖ρ z - z‖ ≤ 3 * R := by
  obtain ⟨ρ, hρ⟩ := exists_isCompactBeltramiSolution hμ
  exact ⟨ρ, hρ, norm_apply_sub_self_le_three_mul_of_tsupport_subset_closedBall hρ hR hsupp⟩

/-- Unconditional existence of a compactly supported `k`-Beltrami solution whose origin-centered
renormalization satisfies the sharp global displacement bound
`‖originBeltramiHomeomorph ρ z - z‖ ≤ 5 * R`: if `μ` is a compactly supported `k`-Beltrami
coefficient with `tsupport μ ⊆ closedBall 0 R` (`R > 0`), then there exists `ρ : ℂ ≃ₜ ℂ`
satisfying `IsCompactBeltramiSolution k μ ρ` and
`‖originBeltramiHomeomorph ρ z - z‖ ≤ 5 * R` for all `z ∈ ℂ`. -/
theorem exists_originBeltramiHomeomorph_norm_sub_self_le_five_mul {k R : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) (hR : 0 < R)
    (hsupp : tsupport μ ⊆ Metric.closedBall (0 : ℂ) R) :
    ∃ ρ : ℂ ≃ₜ ℂ, IsCompactBeltramiSolution k μ ρ ∧
      ∀ z : ℂ, ‖originBeltramiHomeomorph ρ z - z‖ ≤ 5 * R := by
  obtain ⟨ρ, hρ⟩ := exists_isCompactBeltramiSolution hμ
  exact ⟨ρ, hρ, norm_originBeltramiHomeomorph_sub_self_le_five_mul hρ hR hsupp⟩

end StoilowConjugacyCorollaries

end Complex
