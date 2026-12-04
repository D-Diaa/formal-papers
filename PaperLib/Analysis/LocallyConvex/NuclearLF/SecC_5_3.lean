module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.Holomorphic
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.LaurentSeries
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.Meromorphic
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.WeakIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Vector-Valued Meromorphic Functions and Residues in Quasi-Complete Locally Convex Spaces

Let `E` be a quasi-complete Hausdorff locally convex complex topological vector space and
`Ω ⊆ ℂ` be open. Building on weak Pettis contour integration (`WeakIntegral`), strong/weak
holomorphy and Cauchy theory (`Holomorphic`), local and global meromorphy with canonical Laurent
coefficients, orders, poles, and the complex vector space `LocallyConvex.MeromorphicLCS`
(`Meromorphic`), and the Laurent series expansion equivalence (`LaurentSeries`), this module
develops vector-valued residues and establishes all their fundamental algebraic, analytic,
contour-integral, and functorial properties:

* **Definition of residue**: `LocallyConvex.lcsResidue f ξ₀ := lcsLaurentCoeff f ξ₀ (-1)`.
* **`ℂ`-linearity on `MeromorphicLCS`**: `LocallyConvex.MeromorphicLCS.residue` is a `ℂ`-linear
  map `MeromorphicLCS Ω E →ₗ[ℂ] E`.
* **Contour and circle integral identities**: for any closed piecewise-`C¹` null-homologous loop
  `γ` in `Ω` enclosing `ξ₀` with winding number `1` and avoiding all other poles (and in
  particular for any positively oriented circle `C(ξ₀, R)` in `Ω`),
  `lcsResidue f ξ₀ = (2πi)⁻¹ • lcsContourIntegral f γ a b`, both pointwise and as an identity
  of `ℂ`-linear operators on the subspace of meromorphic functions regular off `S`.
* **Pole-of-order-`k` derivative limit formula**: whenever `f` is meromorphic at `ξ₀` with
  `lcsMeromorphicOrderAt f ξ₀ ≥ -k` (`k ≥ 1`, in particular when `ξ₀` is a pole of order `k`),
  `((k - 1)!)⁻¹ • deriv^[k - 1] (fun z ↦ (z - ξ₀) ^ k • f z) ξ → lcsResidue f ξ₀` as
  `ξ → ξ₀` along `𝓝[≠] ξ₀`.
* **Functoriality under continuous `ℂ`-linear operators**: for any continuous `ℂ`-linear
  `T : E₁ →L[ℂ] E₂`, `T (lcsResidue f ξ) = lcsResidue (fun z ↦ T (f z)) ξ`, and as `ℂ`-linear
  maps `(MeromorphicLCS.residue hΩ ξ hξ).comp (MeromorphicLCS.map T)` equals
  `T.toLinearMap.comp (MeromorphicLCS.residue hΩ ξ hξ)`.
* **Banach-space bridge and non-normable Fréchet verification**: agreement with
  `TauCeti.Contour.residue` when `E` is a complex Banach space, and an explicit non-vacuity
  witness on the non-normable Fréchet space `ℕ → ℂ` (product topology).

## Main definitions

* `LocallyConvex.lcsResidue`: the vector-valued residue `a_{-1}(f, ξ₀) ∈ E`.
* `LocallyConvex.MeromorphicLCS.residue`: the `ℂ`-linear residue functional
  `MeromorphicLCS Ω E →ₗ[ℂ] E`.

## Main results

* `LocallyConvex.lcsResidue_add`, `LocallyConvex.lcsResidue_const_smul`,
  `LocallyConvex.lcsResidue_congr_nhdsNE`.
* `LocallyConvex.lcsResidue_eq_two_pi_I_inv_smul_lcsContourIntegral` and
  `LocallyConvex.lcsResidue_eq_two_pi_I_inv_smul_lcsCircleIntegral`.
* `LocallyConvex.tendsto_iterated_deriv_mul_pow_lcsResidue` and
  `LocallyConvex.IsPoleOfOrderAtLCS.tendsto_iterated_deriv_mul_pow_lcsResidue`.
* `LocallyConvex.map_lcsResidue` and `LocallyConvex.MeromorphicLCS.residue_comp_map`.
* `LocallyConvex.lcsResidue_eq_tauCeti_residue`: bridge to `TauCeti.Contour.residue` on
  complex Banach spaces.
-/

public noncomputable section

open Filter Set Topology

namespace LocallyConvex

section Residue

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- The **vector-valued residue** `Res_{ξ₀}(f) ∈ E` of `f : ℂ → E` at `ξ₀ : ℂ`, defined as the
order-`(-1)` Laurent coefficient `lcsLaurentCoeff f ξ₀ (-1)`. -/
def lcsResidue (f : ℂ → E) (ξ₀ : ℂ) : E :=
  lcsLaurentCoeff f ξ₀ (-1)

/-- Definitional unfolding of `lcsResidue` as the `(-1)`-st Laurent coefficient. -/
theorem lcsResidue_eq_lcsLaurentCoeff (f : ℂ → E) (ξ₀ : ℂ) :
    lcsResidue f ξ₀ = lcsLaurentCoeff f ξ₀ (-1) := by
  rfl

end Residue

section ResidueProperties

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- The residue depends only on the germ on a punctured neighborhood `𝓝[≠] ξ₀`. -/
theorem lcsResidue_congr_nhdsNE [QuasiCompleteSpace ℂ E] {f₁ f₂ : ℂ → E} {ξ₀ : ℂ}
    (h : f₁ =ᶠ[𝓝[≠] ξ₀] f₂) :
    lcsResidue f₁ ξ₀ = lcsResidue f₂ ξ₀ :=
  lcsLaurentCoeff_congr_nhdsNE h (-1)

/-- Additivity of the vector-valued residue for locally meromorphic functions. -/
theorem lcsResidue_add [QuasiCompleteSpace ℂ E] {f₁ f₂ : ℂ → E} {ξ₀ : ℂ}
    (hf₁ : IsMeromorphicAtLCS f₁ ξ₀) (hf₂ : IsMeromorphicAtLCS f₂ ξ₀) :
    lcsResidue (fun z ↦ f₁ z + f₂ z) ξ₀ = lcsResidue f₁ ξ₀ + lcsResidue f₂ ξ₀ :=
  lcsLaurentCoeff_add hf₁ hf₂ (-1)

/-- Scalar homogeneity of the vector-valued residue for locally meromorphic functions. -/
theorem lcsResidue_const_smul [QuasiCompleteSpace ℂ E] (c : ℂ) {f : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f ξ₀) :
    lcsResidue (fun z ↦ c • f z) ξ₀ = c • lcsResidue f ξ₀ :=
  lcsLaurentCoeff_const_smul c hf (-1)

/-- The residue of the zero function is `0`. -/
@[simp]
theorem lcsResidue_zero [QuasiCompleteSpace ℂ E] (ξ₀ : ℂ) :
    lcsResidue (fun _ : ℂ ↦ (0 : E)) ξ₀ = 0 :=
  lcsLaurentCoeff_zero ξ₀ (-1)

/-- The residue vanishes at any point where `f` is holomorphic on an open neighborhood. -/
theorem lcsResidue_eq_zero_of_differentiableOn [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    {ξ₀ : ℂ} (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω) (hf : DifferentiableOn ℂ f Ω) :
    lcsResidue f ξ₀ = 0 :=
  lcsLaurentCoeff_eq_zero_of_lt_neg (N := 0) hΩ hξ₀ hf
    (Eventually.of_forall fun _ ↦ by simp) (by norm_num)

/-- Applying a continuous linear functional `ℓ : StrongDual ℂ E` to `lcsResidue f ξ₀` recovers
the classical scalar residue `TauCeti.Contour.residue (fun z ↦ ℓ (f z)) ξ₀`. -/
theorem map_lcsResidue_strongDual [QuasiCompleteSpace ℂ E] {f : ℂ → E} {ξ₀ : ℂ}
    (hf : IsMeromorphicAtLCS f ξ₀) (ℓ : StrongDual ℂ E) :
    ℓ (lcsResidue f ξ₀) = TauCeti.Contour.residue (fun z ↦ ℓ (f z)) ξ₀ :=
  map_lcsLaurentCoeff_neg_one_eq_residue hf ℓ

/-- **Functoriality of the residue**: continuous `ℂ`-linear operators commute with taking
residues. -/
theorem map_lcsResidue [QuasiCompleteSpace ℂ E] {F : Type*} [AddCommGroup F] [Module ℂ F]
    [Module ℝ F] [IsScalarTower ℝ ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F] [T2Space F] [QuasiCompleteSpace ℂ F]
    {f : ℂ → E} {ξ₀ : ℂ} (hf : IsMeromorphicAtLCS f ξ₀) (T : E →L[ℂ] F) :
    T (lcsResidue f ξ₀) = lcsResidue (fun z ↦ T (f z)) ξ₀ :=
  map_lcsLaurentCoeff hf T (-1)

/-- **Contour integral formula for the residue**: let `Ω ⊆ ℂ` be open, `f : ℂ → E` meromorphic on
`Ω` and holomorphic on `Ω \ S` for a finite set `S : Finset ℂ`, `ξ₀ ∈ Ω`, and `γ : ℝ → ℂ` a
closed piecewise-`C¹` null-homologous curve in `Ω` avoiding `S ∪ {ξ₀}` with winding number `1`
about `ξ₀` and `0` about every `s ∈ S \ {ξ₀}`. Then
`lcsResidue f ξ₀ = (2πi)⁻¹ • lcsContourIntegral f γ a b`. -/
theorem lcsResidue_eq_two_pi_I_inv_smul_lcsContourIntegral [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} {S : Finset ℂ} {ξ₀ : ℂ} (hΩ : IsOpen Ω) (hξ₀ : ξ₀ ∈ Ω)
    (hf_mero : IsMeromorphicOnLCS f Ω) (hf_hol : DifferentiableOn ℂ f (Ω \ (S : Set ℂ)))
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγΩ : ∀ t ∈ Set.uIcc a b, γ t ∈ Ω) (hclosed : γ a = γ b)
    (hoff_S : ∀ t ∈ Set.uIcc a b, γ t ∉ (S : Set ℂ))
    (hoff_ξ₀ : ∀ t ∈ Set.uIcc a b, γ t ≠ ξ₀)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b Ω)
    (hwind_ξ₀ : TauCeti.Contour.windingNumber γ a b ξ₀ = 1)
    (hwind_other : ∀ s ∈ S, s ≠ ξ₀ → TauCeti.Contour.windingNumber γ a b s = 0) :
    lcsResidue f ξ₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • lcsContourIntegral f γ a b := by
  have h := lcsLaurentCoeff_eq_two_pi_I_inv_smul_lcsContourIntegral hΩ hξ₀ hf_mero hf_hol hγ hγΩ
    hclosed hoff_S hoff_ξ₀ hnull hwind_ξ₀ hwind_other (-1)
  simpa [lcsResidue] using h

/-- **Circle integral formula for the residue**: if `Ω ⊆ ℂ` is open, `Metric.closedBall ξ₀ R ⊆ Ω`
(`R > 0`), and `f : ℂ → E` is meromorphic at `ξ₀` and holomorphic on `Ω \ {ξ₀}`, then
`lcsResidue f ξ₀ = (2πi)⁻¹ • lcsCircleIntegral f ξ₀ R`. -/
theorem lcsResidue_eq_two_pi_I_inv_smul_lcsCircleIntegral [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} {ξ₀ : ℂ} {R : ℝ} (hΩ : IsOpen Ω) (hR : 0 < R)
    (hcb : Metric.closedBall ξ₀ R ⊆ Ω) (hf_mero : IsMeromorphicAtLCS f ξ₀)
    (hf_hol : DifferentiableOn ℂ f (Ω \ {ξ₀})) :
    lcsResidue f ξ₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • lcsCircleIntegral f ξ₀ R := by
  have h := lcsLaurentCoeff_eq_two_pi_I_inv_smul_lcsCircleIntegral hΩ hR hcb hf_mero hf_hol (-1)
  simpa [lcsResidue] using h

/-- **Pole-of-order-`k` derivative limit formula**: if `f : ℂ → E` is meromorphic at `ξ₀` with
`lcsMeromorphicOrderAt f ξ₀ ≥ -k` (`k ≥ 1`), then
`((k - 1)!)⁻¹ • deriv^[k - 1] (fun z ↦ (z - ξ₀) ^ k • f z) ξ → lcsResidue f ξ₀`
as `ξ → ξ₀` along `𝓝[≠] ξ₀`. -/
theorem tendsto_iterated_deriv_mul_pow_lcsResidue [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {ξ₀ : ℂ} {k : ℕ} (hk_pos : 1 ≤ k) (hf : IsMeromorphicAtLCS f ξ₀)
    (hord : (((-(k : ℤ)) : ℤ) : WithTop ℤ) ≤ lcsMeromorphicOrderAt f ξ₀) :
    Tendsto
      (fun ξ ↦ ((k - 1).factorial : ℂ)⁻¹ • deriv^[k - 1] (fun z ↦ (z - ξ₀) ^ k • f z) ξ)
      (𝓝[≠] ξ₀) (𝓝 (lcsResidue f ξ₀)) := by
  obtain ⟨g, U, hU, hξ₀, hg, heq⟩ := exists_differentiableOn_pow_smul_of_neg_le_order hf hord
  have hres_eq : lcsResidue f ξ₀ = ((k - 1).factorial : ℂ)⁻¹ • deriv^[k - 1] g ξ₀ := by
    have hk_nn : 0 ≤ (-1 : ℤ) + (k : ℤ) := by omega
    have hk_nat : ((-1 : ℤ) + (k : ℤ)).toNat = k - 1 := by omega
    rw [lcsResidue, lcsLaurentCoeff_eq_inv_factorial_smul_deriv hU hξ₀ hg heq hk_nn, hk_nat]
  have hcont_g : ContinuousAt (fun ξ ↦ ((k - 1).factorial : ℂ)⁻¹ • deriv^[k - 1] g ξ) ξ₀ :=
    continuousAt_const.smul
      ((differentiableOn_iterated_deriv hU hg (k - 1)).continuousOn.continuousAt
        (hU.mem_nhds hξ₀))
  have ht_g : Tendsto (fun ξ ↦ ((k - 1).factorial : ℂ)⁻¹ • deriv^[k - 1] g ξ)
      (𝓝[≠] ξ₀) (𝓝 (lcsResidue f ξ₀)) := by
    rw [hres_eq]
    exact hcont_g.tendsto.mono_left nhdsWithin_le_nhds
  refine ht_g.congr' ?_
  rw [Filter.EventuallyEq, Filter.Eventually, mem_nhdsWithin] at heq
  obtain ⟨V, hV, hξV, hVsub⟩ := heq
  have hopen : IsOpen (V \ {ξ₀}) := hV.sdiff isClosed_singleton
  have hmem : V \ {ξ₀} ∈ 𝓝[≠] ξ₀ := by
    rw [mem_nhdsWithin]
    exact ⟨V, hV, hξV, Subset.rfl⟩
  filter_upwards [hmem] with ξ hξ
  have hloc : (fun z ↦ (z - ξ₀) ^ k • f z) =ᶠ[𝓝 ξ] g :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hξ) fun z hz ↦ hVsub hz
  rw [iterated_deriv_congr_of_eventuallyEq hloc (k - 1)]

/-- Specialization of `tendsto_iterated_deriv_mul_pow_lcsResidue` to a pole of exact order `k`. -/
theorem IsPoleOfOrderAtLCS.tendsto_iterated_deriv_mul_pow_lcsResidue [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {ξ₀ : ℂ} {k : ℕ} (hf : IsMeromorphicAtLCS f ξ₀)
    (hpole : IsPoleOfOrderAtLCS f ξ₀ k) :
    Tendsto
      (fun ξ ↦ ((k - 1).factorial : ℂ)⁻¹ • deriv^[k - 1] (fun z ↦ (z - ξ₀) ^ k • f z) ξ)
      (𝓝[≠] ξ₀) (𝓝 (lcsResidue f ξ₀)) := by
  obtain ⟨hk, hord⟩ := isPoleOfOrderAtLCS_iff.1 hpole
  exact LocallyConvex.tendsto_iterated_deriv_mul_pow_lcsResidue hk hf (le_of_eq hord.symm)

/-! ### The `ℂ`-linear residue operator on `MeromorphicLCS Ω E` -/

namespace MeromorphicLCS

variable [QuasiCompleteSpace ℂ E] {Ω : Set ℂ}

/-- Auxiliary: two codiscrete-equivalent functions on open `Ω` have the same residue at every
`ξ ∈ Ω`. -/
private lemma lcsResidue_eq_of_codiscreteWithin (hΩ : IsOpen Ω) {ξ : ℂ} (hξ : ξ ∈ Ω)
    {f₁ f₂ : ℂ → E} (h : f₁ =ᶠ[Filter.codiscreteWithin Ω] f₂) :
    lcsResidue f₁ ξ = lcsResidue f₂ ξ := by
  have h1 : {x | f₁ x = f₂ x} ∪ Ωᶜ ∈ 𝓝[≠] ξ :=
    (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h) ξ hξ
  have h2 : Ω ∈ 𝓝[≠] ξ := nhdsWithin_le_nhds (hΩ.mem_nhds hξ)
  have hne : f₁ =ᶠ[𝓝[≠] ξ] f₂ := by
    filter_upwards [h1, h2] with z hz₁ hz₂
    exact hz₁.resolve_right (not_not.2 hz₂)
  exact lcsResidue_congr_nhdsNE hne

/-- The **`ℂ`-linear residue operator** `Res_ξ : MeromorphicLCS Ω E →ₗ[ℂ] E` for any point
`ξ ∈ Ω` of an open set `Ω ⊆ ℂ`. -/
def residue (hΩ : IsOpen Ω) (ξ : ℂ) (hξ : ξ ∈ Ω) : MeromorphicLCS Ω E →ₗ[ℂ] E where
  toFun Φ := lcsResidue (exists_ofMeromorphic Φ).choose ξ
  map_add' Φ₁ Φ₂ := by
    obtain ⟨f₁, hf₁, rfl⟩ := exists_ofMeromorphic Φ₁
    obtain ⟨f₂, hf₂, rfl⟩ := exists_ofMeromorphic Φ₂
    have hrep := fun (Ψ : MeromorphicLCS Ω E) ↦ (exists_ofMeromorphic Ψ).choose_spec
    have heq₁ : (exists_ofMeromorphic (ofMeromorphic f₁ hf₁)).choose =ᶠ[Filter.codiscreteWithin Ω]
        f₁ :=
      ofMeromorphic_eq_iff.1 (hrep (ofMeromorphic f₁ hf₁)).choose_spec
    have heq₂ : (exists_ofMeromorphic (ofMeromorphic f₂ hf₂)).choose =ᶠ[Filter.codiscreteWithin Ω]
        f₂ :=
      ofMeromorphic_eq_iff.1 (hrep (ofMeromorphic f₂ hf₂)).choose_spec
    have heq₁₂ :
        (exists_ofMeromorphic (ofMeromorphic f₁ hf₁ + ofMeromorphic f₂ hf₂)).choose
          =ᶠ[Filter.codiscreteWithin Ω] fun z ↦ f₁ z + f₂ z :=
      ofMeromorphic_eq_iff.1
        ((hrep (ofMeromorphic f₁ hf₁ + ofMeromorphic f₂ hf₂)).choose_spec.trans
          (ofMeromorphic_add hf₁ hf₂))
    rw [lcsResidue_eq_of_codiscreteWithin hΩ hξ heq₁₂,
      lcsResidue_eq_of_codiscreteWithin hΩ hξ heq₁,
      lcsResidue_eq_of_codiscreteWithin hΩ hξ heq₂,
      lcsResidue_add (isMeromorphicOnLCS_iff.1 hf₁ ξ hξ) (isMeromorphicOnLCS_iff.1 hf₂ ξ hξ)]
  map_smul' c Φ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofMeromorphic Φ
    have hrep := fun (Ψ : MeromorphicLCS Ω E) ↦ (exists_ofMeromorphic Ψ).choose_spec
    have heq : (exists_ofMeromorphic (ofMeromorphic f hf)).choose =ᶠ[Filter.codiscreteWithin Ω]
        f :=
      ofMeromorphic_eq_iff.1 (hrep (ofMeromorphic f hf)).choose_spec
    have heq_c :
        (exists_ofMeromorphic (c • ofMeromorphic f hf)).choose =ᶠ[Filter.codiscreteWithin Ω]
          fun z ↦ c • f z :=
      ofMeromorphic_eq_iff.1
        ((hrep (c • ofMeromorphic f hf)).choose_spec.trans (ofMeromorphic_smul c hf))
    rw [RingHom.id_apply, lcsResidue_eq_of_codiscreteWithin hΩ hξ heq_c,
      lcsResidue_eq_of_codiscreteWithin hΩ hξ heq,
      lcsResidue_const_smul c (isMeromorphicOnLCS_iff.1 hf ξ hξ)]

/-- Evaluating `MeromorphicLCS.residue` on a meromorphic representative `ofMeromorphic f hf`. -/
@[simp]
theorem residue_ofMeromorphic (hΩ : IsOpen Ω) {ξ : ℂ} (hξ : ξ ∈ Ω)
    (f : ℂ → E) (hf : IsMeromorphicOnLCS f Ω) :
    residue hΩ ξ hξ (ofMeromorphic f hf) = lcsResidue f ξ := by
  have heq : (exists_ofMeromorphic (ofMeromorphic f hf)).choose =ᶠ[Filter.codiscreteWithin Ω] f :=
    ofMeromorphic_eq_iff.1 (exists_ofMeromorphic (ofMeromorphic f hf)).choose_spec.choose_spec
  change lcsResidue (exists_ofMeromorphic (ofMeromorphic f hf)).choose ξ = lcsResidue f ξ
  exact lcsResidue_eq_of_codiscreteWithin hΩ hξ heq

/-- **Functoriality of the residue operator as `ℂ`-linear maps**: for every continuous `ℂ`-linear
operator `T : E →L[ℂ] F` between quasi-complete Hausdorff locally convex complex spaces and every
`ξ ∈ Ω` (`Ω` open), `Res_ξ ∘ (T ∘ ·) = T ∘ Res_ξ` as `ℂ`-linear maps
`MeromorphicLCS Ω E →ₗ[ℂ] F`. -/
theorem residue_comp_map {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℂ F]
    [LocallyConvexSpace ℝ F] [T2Space F] [QuasiCompleteSpace ℂ F]
    (hΩ : IsOpen Ω) (ξ : ℂ) (hξ : ξ ∈ Ω) (T : E →L[ℂ] F) :
    (residue hΩ ξ hξ).comp (map T) = T.toLinearMap.comp (residue hΩ ξ hξ) := by
  ext Φ
  obtain ⟨f, hf, rfl⟩ := exists_ofMeromorphic Φ
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, map_ofMeromorphic,
    residue_ofMeromorphic]
  exact (map_lcsResidue (isMeromorphicOnLCS_iff.1 hf ξ hξ) T).symm

end MeromorphicLCS

end ResidueProperties

/-! ### Bridge to `TauCeti.Contour.residue` on complex Banach spaces -/

section BanachBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On a complex Banach space `E`, `lcsResidue f ξ₀` coincides with `TauCeti.Contour.residue f ξ₀`
for every function `f` locally meromorphic at `ξ₀`. -/
theorem lcsResidue_eq_tauCeti_residue {f : ℂ → E} {ξ₀ : ℂ} (hf : IsMeromorphicAtLCS f ξ₀) :
    lcsResidue f ξ₀ = TauCeti.Contour.residue f ξ₀ := by
  obtain ⟨N, g, ⟨U, hU, hξ₀, hg⟩, heq⟩ := isMeromorphicAtLCS_iff.1 hf
  have hg_an : AnalyticAt ℂ g ξ₀ := DifferentiableOn.analyticAt hg (hU.mem_nhds hξ₀)
  have hpres : f =ᶠ[𝓝[≠] ξ₀] fun z ↦ (z - ξ₀) ^ (-(N : ℤ)) • g z := by
    filter_upwards [heq, self_mem_nhdsWithin] with z hz hne
    rw [← hz, smul_smul, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero N (sub_ne_zero.2 hne)), one_smul]
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hf_eq : f =ᶠ[𝓝[≠] ξ₀] g := by simpa using hpres
    rw [lcsResidue_congr_nhdsNE hf_eq, lcsResidue_eq_zero_of_differentiableOn hU hξ₀ hg,
      TauCeti.Contour.residue_congr_nhdsNE hf_eq,
      TauCeti.Contour.residue_eq_zero_of_analyticAt hg_an]
  · have hn : -(N : ℤ) ≤ -1 := by omega
    rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul hn hg_an hpres]
    have hk_nn : 0 ≤ (-1 : ℤ) + (N : ℤ) := by omega
    rw [lcsResidue, lcsLaurentCoeff_eq_inv_factorial_smul_deriv hU hξ₀ hg heq hk_nn]
    have hidx : (-1 - -(N : ℤ)).toNat = ((-1 : ℤ) + (N : ℤ)).toNat := by omega
    rw [hidx, iteratedDeriv_eq_iterate]

end BanachBridge

/-! ### Non-vacuity witnesses on a non-normable Fréchet space and on `ℂ` -/

section Examples

/-- Explicit meromorphic function valued in the non-normable Fréchet space `ℕ → ℂ` (equipped with
the product topology) having a double pole at `z₀` with residue `fun n ↦ (n : ℂ)`. -/
def frechetDoublePole (z₀ : ℂ) : ℂ → (ℕ → ℂ) :=
  fun z n ↦ (z - z₀) ^ (-2 : ℤ) * (1 : ℂ) + (z - z₀) ^ (-1 : ℤ) * (n : ℂ)

/-- `frechetDoublePole z₀` is meromorphic on all of `ℂ` into the non-normable Fréchet space
`ℕ → ℂ`. -/
theorem isMeromorphicOnLCS_frechetDoublePole (z₀ : ℂ) :
    IsMeromorphicOnLCS (frechetDoublePole z₀) Set.univ := by
  rw [isMeromorphicOnLCS_iff]
  intro ξ _
  have h1 : DifferentiableOn ℂ
      (fun z : ℂ ↦ (fun n : ℕ ↦ (1 : ℂ) + (z - z₀) * (n : ℂ))) Set.univ := by
    rw [differentiableOn_iff_forall_strongDual isOpen_univ]
    intro ℓ
    have hlin : (fun z : ℂ ↦ ℓ (fun n : ℕ ↦ (1 : ℂ) + (z - z₀) * (n : ℂ))) =
        fun z ↦ ℓ (fun _ ↦ 1) + (z - z₀) * ℓ (fun n ↦ (n : ℂ)) := by
      ext z
      have hvec : (fun n : ℕ ↦ (1 : ℂ) + (z - z₀) * (n : ℂ)) =
          (fun _ : ℕ ↦ (1 : ℂ)) + (z - z₀) • (fun n : ℕ ↦ (n : ℂ)) := by
        ext n; simp [smul_eq_mul]
      rw [hvec, map_add, map_smul, smul_eq_mul]
    rw [hlin]
    exact (differentiableOn_const _).fun_add
      ((differentiableOn_id.sub (differentiableOn_const z₀)).mul_const _)
  rcases eq_or_ne ξ z₀ with rfl | hne
  · rw [isMeromorphicAtLCS_iff]
    refine ⟨2, fun z n ↦ (1 : ℂ) + (z - ξ) * (n : ℂ),
      ⟨Set.univ, isOpen_univ, Set.mem_univ ξ, h1⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    ext n
    have hsub : z - ξ ≠ 0 := sub_ne_zero.2 hz
    simp only [frechetDoublePole, Pi.smul_apply, smul_eq_mul]
    have hpow2 : (z - ξ) ^ 2 * (z - ξ) ^ (-2 : ℤ) = 1 := by
      rw [← zpow_natCast (z - ξ) 2, ← zpow_add₀ hsub]; simp
    have hpow1 : (z - ξ) ^ 2 * (z - ξ) ^ (-1 : ℤ) = z - ξ := by
      rw [← zpow_natCast (z - ξ) 2, ← zpow_add₀ hsub]; simp
    calc
      (z - ξ) ^ 2 * ((z - ξ) ^ (-2 : ℤ) * 1 + (z - ξ) ^ (-1 : ℤ) * (n : ℂ))
        = ((z - ξ) ^ 2 * (z - ξ) ^ (-2 : ℤ)) * 1 +
            ((z - ξ) ^ 2 * (z - ξ) ^ (-1 : ℤ)) * (n : ℂ) := by ring
      _ = 1 + (z - ξ) * (n : ℂ) := by rw [hpow2, hpow1, one_mul]
  · have hdiff_off : DifferentiableOn ℂ (frechetDoublePole z₀) {z₀}ᶜ := by
      rw [differentiableOn_iff_forall_strongDual isClosed_singleton.isOpen_compl]
      intro ℓ
      have hlin : (fun z : ℂ ↦ ℓ (frechetDoublePole z₀ z)) =
          fun z ↦ (z - z₀) ^ (-2 : ℤ) * ℓ (fun _ ↦ 1) +
            (z - z₀) ^ (-1 : ℤ) * ℓ (fun n ↦ (n : ℂ)) := by
        ext z
        have hvec : frechetDoublePole z₀ z =
            (z - z₀) ^ (-2 : ℤ) • (fun _ : ℕ ↦ (1 : ℂ)) +
              (z - z₀) ^ (-1 : ℤ) • (fun n : ℕ ↦ (n : ℂ)) := by
          ext n; simp [frechetDoublePole, smul_eq_mul]
        rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hlin]
      refine DifferentiableOn.fun_add ?_ ?_
      · refine DifferentiableOn.mul_const (fun z hz ↦ ?_) _
        exact ((analyticAt_id.sub analyticAt_const).zpow
          (sub_ne_zero.2 hz)).differentiableAt.differentiableWithinAt
      · refine DifferentiableOn.mul_const (fun z hz ↦ ?_) _
        exact ((analyticAt_id.sub analyticAt_const).zpow
          (sub_ne_zero.2 hz)).differentiableAt.differentiableWithinAt
    exact isMeromorphicAtLCS_of_differentiableOn isClosed_singleton.isOpen_compl hne hdiff_off

/-- Non-vacuity computation in the non-normable Fréchet space `ℕ → ℂ`: `frechetDoublePole z₀`
has residue `fun n ↦ (n : ℂ)` at `z₀`, has a pole of exact order `2` at `z₀`, and commutes with
the continuous coordinate projection `ContinuousLinearMap.proj m : (ℕ → ℂ) →L[ℂ] ℂ`. -/
theorem frechetDoublePole_residue_and_order (z₀ : ℂ) (m : ℕ) :
    lcsResidue (frechetDoublePole z₀) z₀ = (fun n : ℕ ↦ (n : ℂ)) ∧
      IsPoleOfOrderAtLCS (frechetDoublePole z₀) z₀ 2 ∧
      lcsResidue (fun z ↦ ContinuousLinearMap.proj (R := ℂ) m (frechetDoublePole z₀ z)) z₀ =
        (m : ℂ) := by
  let g : ℂ → (ℕ → ℂ) := fun z n ↦ (1 : ℂ) + (z - z₀) * (n : ℂ)
  have hg : DifferentiableOn ℂ g Set.univ := by
    rw [differentiableOn_iff_forall_strongDual isOpen_univ]
    intro ℓ
    have hlin : (fun z : ℂ ↦ ℓ (g z)) =
        fun z ↦ ℓ (fun _ ↦ 1) + (z - z₀) * ℓ (fun n ↦ (n : ℂ)) := by
      ext z
      have hvec : g z = (fun _ : ℕ ↦ (1 : ℂ)) + (z - z₀) • (fun n : ℕ ↦ (n : ℂ)) := by
        ext n; simp [g, smul_eq_mul]
      rw [hvec, map_add, map_smul, smul_eq_mul]
    rw [hlin]
    exact (differentiableOn_const _).fun_add
      ((differentiableOn_id.sub (differentiableOn_const z₀)).mul_const _)
  have heq : (fun z ↦ (z - z₀) ^ 2 • frechetDoublePole z₀ z) =ᶠ[𝓝[≠] z₀] g := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    ext n
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.2 hz
    simp only [frechetDoublePole, g, Pi.smul_apply, smul_eq_mul]
    have hpow2 : (z - z₀) ^ 2 * (z - z₀) ^ (-2 : ℤ) = 1 := by
      rw [← zpow_natCast (z - z₀) 2, ← zpow_add₀ hsub]; simp
    have hpow1 : (z - z₀) ^ 2 * (z - z₀) ^ (-1 : ℤ) = z - z₀ := by
      rw [← zpow_natCast (z - z₀) 2, ← zpow_add₀ hsub]; simp
    calc
      (z - z₀) ^ 2 * ((z - z₀) ^ (-2 : ℤ) * 1 + (z - z₀) ^ (-1 : ℤ) * (n : ℂ))
        = ((z - z₀) ^ 2 * (z - z₀) ^ (-2 : ℤ)) * 1 +
            ((z - z₀) ^ 2 * (z - z₀) ^ (-1 : ℤ)) * (n : ℂ) := by ring
      _ = 1 + (z - z₀) * (n : ℂ) := by rw [hpow2, hpow1, one_mul]
  have hmero : IsMeromorphicAtLCS (frechetDoublePole z₀) z₀ :=
    isMeromorphicOnLCS_iff.1 (isMeromorphicOnLCS_frechetDoublePole z₀) z₀ (Set.mem_univ _)
  have hres : lcsResidue (frechetDoublePole z₀) z₀ = fun n : ℕ ↦ (n : ℂ) := by
    rw [lcsResidue, lcsLaurentCoeff_eq_inv_factorial_smul_deriv isOpen_univ (Set.mem_univ z₀) hg
      heq (by norm_num)]
    rw [eq_iff_forall_strongDual]
    intro ℓ
    rw [map_smul, map_iterated_deriv_eq_iteratedDeriv isOpen_univ hg ℓ _ (Set.mem_univ z₀)]
    have hlin : (fun z : ℂ ↦ ℓ (g z)) =
        fun z ↦ ℓ (fun _ ↦ 1) + (z - z₀) * ℓ (fun n ↦ (n : ℂ)) := by
      ext z
      have hvec : g z = (fun _ : ℕ ↦ (1 : ℂ)) + (z - z₀) • (fun n : ℕ ↦ (n : ℂ)) := by
        ext n; simp [g, smul_eq_mul]
      rw [hvec, map_add, map_smul, smul_eq_mul]
    rw [hlin]
    have hd : HasDerivAt (fun z ↦ ℓ (fun _ ↦ 1) + (z - z₀) * ℓ (fun n ↦ (n : ℂ)))
        (ℓ (fun n ↦ (n : ℂ))) z₀ := by
      have h1 : HasDerivAt (fun z ↦ (z - z₀) * ℓ (fun n ↦ (n : ℂ))) (ℓ (fun n ↦ (n : ℂ))) z₀ := by
        simpa using ((hasDerivAt_id z₀).sub_const z₀).mul_const (ℓ (fun n ↦ (n : ℂ)))
      simpa using h1.const_add (ℓ (fun _ ↦ 1))
    have hidx : ((-1 : ℤ) + (2 : ℕ)).toNat = 1 := by norm_num
    rw [hidx, iteratedDeriv_one, hd.deriv]
    simp
  have hord : IsPoleOfOrderAtLCS (frechetDoublePole z₀) z₀ 2 := by
    rw [isPoleOfOrderAtLCS_iff]
    refine ⟨by norm_num, ?_⟩
    rw [lcsMeromorphicOrderAt_eq_coe_iff hmero]
    refine ⟨?_, fun j hj ↦
      lcsLaurentCoeff_eq_zero_of_lt_neg isOpen_univ (Set.mem_univ z₀) hg heq (by omega)⟩
    rw [lcsLaurentCoeff_eq_inv_factorial_smul_deriv isOpen_univ (Set.mem_univ z₀) hg heq
      (by norm_num)]
    intro hzero
    have h0 := congrFun hzero 0
    simp [g] at h0
  refine ⟨hres, hord, ?_⟩
  rw [← map_lcsResidue hmero (ContinuousLinearMap.proj (R := ℂ) m), hres]
  rfl

end Examples

end LocallyConvex
