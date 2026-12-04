module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalTransition

/-!
# Chart-Overlap Sobolev Comparability and $\Psi_{\mathrm{b}, h}^m$ Mapping Bounds

This module defines the ambient chart $L^2$ embedding `chartEmbed` and establishes uniform-in-$h$
Sobolev comparability across chart overlaps and mapping bounds for all operators in
$\Psi_{\mathrm{b}, h}^m(X)$.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.ChartLpSpace` and `AdaptedAtlas.chartEmbed`:
  ambient product $L^2$ space and the injective chart-wise semiclassical Sobolev embedding
  $u \mapsto (J_h^{s_0} (\chi_i u))_{i}$.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.exists_chartPullback_le_chartEmbed`: uniform-in-$h$
  Sobolev control of any smooth chart-localized pullback by `chartEmbed`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.exists_bDiffOp_chartPullback_bound` and
  `AdaptedAtlas.exists_psiBhOp_chartEmbed_bound`: uniform-in-$h$ Sobolev mapping bounds for all
  $\mathrm{b}$-differential operators and semiclassical operators in $\Psi_{\mathrm{b}, h}^m(X)$.
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology SchwartzMap RealInnerProductSpace
open MeasureTheory Real FourierTransform Set Filter Finset

universe u

namespace Microlocal

namespace SemiclassicalAnalysis

namespace AdaptedAtlas

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  [IsManifold (𝓡∂ (n + 1)) ∞ X] {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-! ### Section 3: Ambient Chart $L^2$ Embedding and Uniform Sobolev Comparability -/

/-- Ambient product $L^2$ space $\bigoplus_{i=1}^N L^2(\mathbb{R}^{n+1}; \mathbb{C})$ hosting the
chart-wise semiclassical Sobolev embedding `chartEmbed`. -/
abbrev ChartLpSpace (A : AdaptedAtlas ρ) : Type :=
  PiLp 2 (fun _ : Fin A.card ↦
    Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace (n + 1))))

/-- Chart-wise semiclassical Sobolev embedding $u \mapsto (J_h^{s_0}(\chi_i u))_{i}$ into
`ChartLpSpace` on $\dot{C}^\infty(X; \mathbb{C})$. -/
def chartEmbed [CompactSpace X] (A : AdaptedAtlas ρ) (h s₀ : ℝ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] A.ChartLpSpace where
  toFun u := WithLp.toLp 2 fun i : Fin A.card ↦
    semiclassicalSobolevLp h s₀ (A.chiPullback i u)
  map_add' u v := by
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    change semiclassicalSobolevLp h s₀ (A.chiPullback i (u + v)) =
      semiclassicalSobolevLp h s₀ (A.chiPullback i u) +
        semiclassicalSobolevLp h s₀ (A.chiPullback i v)
    rw [map_add, semiclassicalSobolevLp_add]
  map_smul' c u := by
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    change semiclassicalSobolevLp h s₀ (A.chiPullback i (c • u)) =
      c • semiclassicalSobolevLp h s₀ (A.chiPullback i u)
    rw [map_smul, semiclassicalSobolevLp_smul]

/-- Coordinate evaluation of `A.chartEmbed h s₀ u` at chart index `i`: it equals the
semiclassical Sobolev $L^2$ image of the chart-localized pullback `A.chiPullback i u`. -/
@[simp] lemma chartEmbed_apply [CompactSpace X] (A : AdaptedAtlas ρ) (h s₀ : ℝ)
    (u : vanishingToInfiniteOrder ρ) (i : Fin A.card) :
    (A.chartEmbed h s₀ u).ofLp i = semiclassicalSobolevLp h s₀ (A.chiPullback i u) := by
  unfold chartEmbed; rfl

private lemma schwartz_eq_zero_of_semiclassicalSobolevLp_eq_zero {d : ℕ} {h s : ℝ}
    {v : 𝓢(TauCeti.CoordinateSpace d, ℂ)} (hv : semiclassicalSobolevLp h s v = 0) : v = 0 := by
  have hae : (fun ζ ↦ jWeight h s ζ * 𝓕 v ζ) =ᵐ[volume] (0 : TauCeti.CoordinateSpace d → ℂ) := by
    filter_upwards [semiclassicalSobolevLp_coeFn h s v,
      (Lp.coeFn_zero ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)))] with ζ h1 h2
    rw [hv] at h1
    rw [← h1, h2]
  have hf_ae : (fun ζ ↦ (𝓕 v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) ζ) =ᵐ[volume]
      (fun _ ↦ (0 : ℂ)) := by
    filter_upwards [hae] with ζ hζ
    have hj_ne : jWeight h s ζ ≠ 0 := by
      rw [jWeight_def]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact (mul_eq_zero.mp hζ).resolve_left hj_ne
  have hf_zero : (𝓕 v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) = 0 := by
    ext ζ
    exact congrFun (Measure.eq_of_ae_eq hf_ae (𝓕 v).continuous continuous_const) ζ
  have hf0 : (𝓕 (0 : 𝓢(TauCeti.CoordinateSpace d, ℂ)) : 𝓢(TauCeti.CoordinateSpace d, ℂ)) = 0 :=
    calc (𝓕 (0 : 𝓢(TauCeti.CoordinateSpace d, ℂ)) : 𝓢(TauCeti.CoordinateSpace d, ℂ))
        = 𝓕 ((0 : ℂ) • (0 : 𝓢(TauCeti.CoordinateSpace d, ℂ))) := by rw [zero_smul]
      _ = (0 : ℂ) • 𝓕 (0 : 𝓢(TauCeti.CoordinateSpace d, ℂ)) := FourierTransform.fourier_smul _ _
      _ = 0 := zero_smul _ _
  have hinv : 𝓕⁻ (𝓕 v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) = v :=
    FourierTransform.fourierInv_fourier_eq v
  rw [hf_zero, ← hf0, FourierTransform.fourierInv_fourier_eq] at hinv
  exact hinv.symm

/-- Injectivity of `chartEmbed h s₀` on $\dot{C}^\infty(X; \mathbb{C})$. -/
theorem chartEmbed_injective [CompactSpace X] (A : AdaptedAtlas ρ) (h s₀ : ℝ) :
    Function.Injective (A.chartEmbed h s₀) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  refine A.chiPullback_injective fun i ↦ ?_
  have hi : semiclassicalSobolevLp h s₀ (A.chiPullback i u) = 0 := by
    have := congrArg (fun x : A.ChartLpSpace ↦ x.ofLp i) hu
    simpa [chartEmbed_apply] using this
  exact schwartz_eq_zero_of_semiclassicalSobolevLp_eq_zero hi

/-- Pointwise evaluation of a finite sum of complex-valued Schwartz functions on
`TauCeti.CoordinateSpace d`. -/
lemma schwartz_finset_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(TauCeti.CoordinateSpace d, ℂ)) (t : TauCeti.CoordinateSpace d) :
    (∑ a ∈ s, f a) t = ∑ a ∈ s, f a t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Additivity of `semiclassicalSobolevLp h r` over finite sums of Schwartz functions. -/
lemma semiclassicalSobolevLp_finset_sum {d : ℕ} {ι : Type*} (h r : ℝ) (s : Finset ι)
    (f : ι → 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    semiclassicalSobolevLp h r (∑ a ∈ s, f a) = ∑ a ∈ s, semiclassicalSobolevLp h r (f a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using semiclassicalSobolevLp_smul h r 0 (0 : 𝓢(TauCeti.CoordinateSpace d, ℂ))
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, semiclassicalSobolevLp_add, ih]

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
/-- The topological support of the product of a real-valued smooth function coerced to
$\mathbb{C}$ with a complex-valued smooth function is contained in the topological support
of the real factor. -/
lemma tsupport_ofReal_mul_subset_left
    {ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} {f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯} :
    tsupport (ContMDiffMap.ofReal ψ * f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) ⊆ tsupport ψ := by
  refine closure_minimal (fun x hx ↦ subset_tsupport _ ?_) (isClosed_tsupport ψ)
  intro hψ0
  apply hx
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply, hψ0, Complex.ofReal_zero,
    zero_mul]

private lemma exists_chartPullback_mul_chi_bound [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] (A : AdaptedAtlas ρ) (i j : Fin A.card)
    (ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (hψ : tsupport ψ ⊆ A.chartOpen i) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ u : vanishingToInfiniteOrder ρ,
      ‖semiclassicalSobolevLp h s
          (A.chartPullback i (ψ * A.chi j) (tsupport_mul_subset_left.trans hψ)
            (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u))‖ ≤
        C * ‖semiclassicalSobolevLp h s (A.chiPullback j u)‖ := by
  let K : Set X := tsupport (ψ * A.chi j)
  have hK_closed : IsClosed K := isClosed_tsupport _
  have hK_comp : IsCompact K := hK_closed.isCompact
  have hK_sub : K ⊆ A.chartOpen i ∩ A.chartOpen j :=
    Set.subset_inter (tsupport_mul_subset_left.trans hψ)
      (tsupport_mul_subset_right.trans (A.tsupport_chi_subset j))
  have hcov : ∀ x ∈ K, ∃ V U : Set X, IsOpen V ∧ IsOpen U ∧ x ∈ V ∧ closure V ⊆ U ∧
      U ⊆ A.chartOpen i ∩ A.chartOpen j ∧ ∃ Φ : GlobalCbDiff (n + 1),
        ∀ t ∈ A.chartDom i, A.chartPt i t ∈ U →
          Φ.toFun t = A.chartMapInv j (A.extChart j (A.chartPt i t)) := by
    intro x hx
    obtain ⟨U, hU_open, hxU, hU_sub, Φ, hΦ⟩ :=
      A.exists_local_transition_globalCbDiff i j (hK_sub hx)
    obtain ⟨V, ⟨hxV, hV_open⟩, hclV⟩ :=
      (hasBasis_opens_closure x).mem_iff.mp (hU_open.mem_nhds hxU)
    exact ⟨V, U, hV_open, hU_open, hxV, hclV, hU_sub, Φ, hΦ⟩
  choose V U hV_open hU_open hxV hclV hU_sub Φ hΦ using fun x : K ↦ hcov x.1 x.2
  obtain ⟨S, hS_cov⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ V x) (fun x ↦ hV_open x)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  -- Build smooth partition of unity `φ_α` on `K` subordinate to `{U α | α ∈ S}`
  have hη_ex : ∀ α : K, ∃ η : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯,
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ (closure (V α)), η x = 1) ∧
      tsupport η ⊆ U α := fun α ↦
    exists_smooth_cutoff_tsupport isClosed_closure (hU_open α) (hclV α)
  choose η hη01 hη1 hη_supp using hη_ex
  let Kout : Set X := (⋃ α ∈ S, V α)ᶜ
  have hKout_closed : IsClosed Kout :=
    (isOpen_biUnion fun α _ ↦ hV_open α).isClosed_compl
  have hKout_sub : Kout ⊆ Kᶜ := Set.compl_subset_compl.mpr hS_cov
  obtain ⟨η0, hη0_01, hη0_1, hη0_supp⟩ :=
    exists_smooth_cutoff_tsupport (n := n) hKout_closed hK_closed.isOpen_compl hKout_sub
  let denom : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ := η0 + ∑ α ∈ S, η α
  have hdenom_pos : ∀ x : X, 0 < denom x := by
    intro x
    have hsum_nn : 0 ≤ ∑ α ∈ S, η α x := Finset.sum_nonneg fun α _ ↦ (hη01 α x).1
    have h0_nn : 0 ≤ η0 x := (hη0_01 x).1
    have hval : denom x = η0 x + ∑ α ∈ S, η α x := by
      simp [denom, ContMDiffMap.coe_sum, Finset.sum_apply]
    rw [hval]
    by_cases hx : x ∈ ⋃ α ∈ S, V α
    · rcases Set.mem_iUnion₂.mp hx with ⟨α, hαS, hxVα⟩
      have h1 : η α x = 1 := (hη1 α).self_of_nhdsSet _ (subset_closure hxVα)
      have hle : η α x ≤ ∑ β ∈ S, η β x :=
        Finset.single_le_sum (fun β _ ↦ (hη01 β x).1) hαS
      linarith
    · have h1 : η0 x = 1 := hη0_1.self_of_nhdsSet _ hx
      linarith
  let φ : K → C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ := fun α ↦
    ⟨fun x ↦ η α x * (denom x)⁻¹,
      (η α).contMDiff.mul (denom.contMDiff.inv₀ fun x ↦ (hdenom_pos x).ne')⟩
  have hφ_supp : ∀ α : K, tsupport (φ α) ⊆ U α := fun α ↦ by
    have hsub : Function.support (φ α) ⊆ Function.support (η α) := fun x hx ↦ by
      intro h0
      apply hx
      change η α x * (denom x)⁻¹ = 0
      rw [h0, zero_mul]
    exact (closure_mono hsub).trans (hη_supp α)
  have hsum_φ : ∀ x ∈ K, ∑ α ∈ S, φ α x = 1 := fun x hxK ↦ by
    have hη0_zero : η0 x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hη0_supp hm hxK
    have hdenom_eq : denom x = ∑ α ∈ S, η α x := by
      simp [denom, ContMDiffMap.coe_sum, Finset.sum_apply, hη0_zero]
    have hne : denom x ≠ 0 := (hdenom_pos x).ne'
    calc ∑ α ∈ S, φ α x = ∑ α ∈ S, η α x * (denom x)⁻¹ :=
          Finset.sum_congr rfl fun α _ ↦ rfl
      _ = (∑ α ∈ S, η α x) * (denom x)⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = denom x * (denom x)⁻¹ := by rw [← hdenom_eq]
      _ = 1 := mul_inv_cancel₀ hne
  -- Uniform bound on each piece `α ∈ S`
  have hpiece_bd : ∀ α : K, ∃ Cα : ℝ, 0 ≤ Cα ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ u : vanishingToInfiniteOrder ρ,
        ‖semiclassicalSobolevLp h s
            (A.chartPullback i (φ α * (ψ * A.chi j))
              (tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hψ))
              (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u))‖ ≤
          Cα * ‖semiclassicalSobolevLp h s (A.chiPullback j u)‖ := by
    intro α
    let gα : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ := φ α * (ψ * A.chi j)
    have hgα_U : tsupport gα ⊆ U α := tsupport_mul_subset_left.trans (hφ_supp α)
    have hgα_i : tsupport gα ⊆ A.chartOpen i := hgα_U.trans fun x hx ↦ (hU_sub α hx).1
    have hcb : IsCbSmooth (A.chartExt i (ContMDiffMap.ofReal gα)) := by
      refine A.isCbSmooth_chartExt (ContMDiffMap.ofReal gα) ?_
      refine (closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ (Function.mem_support.mp hx)
        (by rw [ContMDiffMap.ofReal_apply, h0, Complex.ofReal_zero]))
        (isClosed_tsupport gα)).trans hgα_i
    obtain ⟨Cm, hCm_nn, hCm⟩ := exists_semiclassicalSobolevLp_mul_bound _ hcb s
    obtain ⟨Cp, hCp_nn, hCp⟩ := exists_semiclassicalSobolevLp_compDiff_bound (Φ α) s
    refine ⟨Cm * Cp, mul_nonneg hCm_nn hCp_nn, fun h hh hh1 u ↦ ?_⟩
    have heq : A.chartPullback i gα
        (tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hψ))
        (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u) =
        SchwartzMap.smulLeftCLM ℂ (A.chartExt i (ContMDiffMap.ofReal gα))
          (schwartzCompDiff (Φ α) (A.chiPullback j u)) := by
      ext t
      rw [SchwartzMap.smulLeftCLM_apply_apply hcb.hasTemperateGrowth, schwartzCompDiff_apply]
      simp only [chartPullback_apply, mulOnVanishing_apply, smul_eq_mul]
      by_cases ht : t ∈ A.chartDom i
      · rw [A.chartExt_apply_of_mem _ ht, A.chartExt_apply_of_mem _ ht]
        simp only [ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply, Pi.mul_apply]
        by_cases hxU : A.chartPt i t ∈ U α
        · have hint : (𝓡∂ (n + 1)).IsInteriorPoint (A.chartPt i t) :=
            A.chartPt_isInteriorPoint ht
          have hxj : A.chartPt i t ∈ A.chartOpen j := (hU_sub α hxU).2
          have hΦt : (Φ α).toFun t = A.chartMapInv j (A.extChart j (A.chartPt i t)) :=
            hΦ α t ht hxU
          have hdomj : (Φ α).toFun t ∈ A.chartDom j := by
            rw [hΦt]; exact A.chartMapInv_mem_chartDom hxj hint
          have hptj : A.chartPt j ((Φ α).toFun t) = A.chartPt i t := by
            rw [hΦt]; exact A.chartPt_chartMapInv hxj hint
          rw [A.chiPullback_apply, A.chartExt_apply_of_mem _ hdomj, hptj]
          simp only [ContMDiffMap.ofReal_apply, Pi.mul_apply]
        · have h0 : gα (A.chartPt i t) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (hgα_U hm)
          rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]
      · simp [ht]
    rw [heq]
    calc ‖semiclassicalSobolevLp h s
            (SchwartzMap.smulLeftCLM ℂ (A.chartExt i (ContMDiffMap.ofReal gα))
              (schwartzCompDiff (Φ α) (A.chiPullback j u)))‖
        ≤ Cm * ‖semiclassicalSobolevLp h s (schwartzCompDiff (Φ α) (A.chiPullback j u))‖ :=
          hCm h hh hh1 _
      _ ≤ Cm * (Cp * ‖semiclassicalSobolevLp h s (A.chiPullback j u)‖) :=
          mul_le_mul_of_nonneg_left (hCp h hh hh1 _) hCm_nn
      _ = (Cm * Cp) * ‖semiclassicalSobolevLp h s (A.chiPullback j u)‖ := by ring
  choose Cα hCα_nn hCα using hpiece_bd
  refine ⟨∑ α ∈ S, Cα α, Finset.sum_nonneg fun α _ ↦ hCα_nn α, fun h hh hh1 u ↦ ?_⟩
  have hdecomp : A.chartPullback i (ψ * A.chi j) (tsupport_mul_subset_left.trans hψ)
      (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u) =
      ∑ α ∈ S, A.chartPullback i (φ α * (ψ * A.chi j))
        (tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hψ))
        (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u) := by
    ext t
    rw [schwartz_finset_sum_apply]
    simp only [chartPullback_apply, mulOnVanishing_apply]
    by_cases ht : t ∈ A.chartDom i
    · simp only [A.chartExt_apply_of_mem _ ht, ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply,
        Pi.mul_apply]
      by_cases hxK : A.chartPt i t ∈ K
      · have h1 : (∑ α ∈ S, (φ α (A.chartPt i t) : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, hsum_φ _ hxK, Complex.ofReal_one]
        calc ((ψ (A.chartPt i t) * A.chi j (A.chartPt i t) : ℝ) : ℂ) *
              ((A.chi j (A.chartPt i t) : ℂ) * u.1 (A.chartPt i t))
            = (∑ α ∈ S, (φ α (A.chartPt i t) : ℂ)) *
                (((ψ (A.chartPt i t) * A.chi j (A.chartPt i t) : ℝ) : ℂ) *
                  ((A.chi j (A.chartPt i t) : ℂ) * u.1 (A.chartPt i t))) := by rw [h1, one_mul]
          _ = ∑ α ∈ S, ((φ α (A.chartPt i t) * (ψ (A.chartPt i t) *
                A.chi j (A.chartPt i t)) : ℝ) : ℂ) *
                ((A.chi j (A.chartPt i t) : ℂ) * u.1 (A.chartPt i t)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ ↦ by push_cast; ring
      · have h0 : (ψ * A.chi j) (A.chartPt i t) = 0 := image_eq_zero_of_notMem_tsupport hxK
        change ((ψ * A.chi j) (A.chartPt i t) : ℂ) * _ =
          ∑ α ∈ S, ((φ α (A.chartPt i t) * (ψ * A.chi j) (A.chartPt i t) : ℝ) : ℂ) * _
        rw [h0]
        simp
    · simp [ht]
  rw [hdecomp, semiclassicalSobolevLp_finset_sum]
  calc ‖∑ α ∈ S, semiclassicalSobolevLp h s
          (A.chartPullback i (φ α * (ψ * A.chi j))
            (tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hψ))
            (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u))‖
      ≤ ∑ α ∈ S, ‖semiclassicalSobolevLp h s
          (A.chartPullback i (φ α * (ψ * A.chi j))
            (tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hψ))
            (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u))‖ := norm_sum_le _ _
    _ ≤ ∑ α ∈ S, Cα α * ‖semiclassicalSobolevLp h s (A.chiPullback j u)‖ :=
        Finset.sum_le_sum fun α _ ↦ hCα α h hh hh1 u
    _ = (∑ α ∈ S, Cα α) * ‖semiclassicalSobolevLp h s (A.chiPullback j u)‖ :=
        (Finset.sum_mul _ _ _).symm

/-- Master chart-overlap comparability theorem: for any smooth cutoff $\psi$ supported in chart
`i` and any Sobolev order $s \in \mathbb{R}$, the chart pullback $H_h^s$ norm is controlled
uniformly for $h \in (0, 1]$ by `chartEmbed h s`. -/
theorem exists_chartPullback_le_chartEmbed [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (A : AdaptedAtlas ρ) (i : Fin A.card) (ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hψ : tsupport ψ ⊆ A.chartOpen i) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ u : vanishingToInfiniteOrder ρ,
      ‖semiclassicalSobolevLp h s (A.chartPullback i ψ hψ u)‖ ≤ C * ‖A.chartEmbed h s u‖ := by
  choose Cj hCj_nn hCj using fun j : Fin A.card ↦
    A.exists_chartPullback_mul_chi_bound i j ψ hψ s
  refine ⟨∑ j : Fin A.card, Cj j, Finset.sum_nonneg fun j _ ↦ hCj_nn j, fun h hh hh1 u ↦ ?_⟩
  have hdecomp : A.chartPullback i ψ hψ u =
      ∑ j : Fin A.card, A.chartPullback i (ψ * A.chi j) (tsupport_mul_subset_left.trans hψ)
        (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u) := by
    ext t
    rw [schwartz_finset_sum_apply]
    simp only [chartPullback_apply, mulOnVanishing_apply]
    by_cases ht : t ∈ A.chartDom i
    · simp only [A.chartExt_apply_of_mem _ ht, ContMDiffMap.coe_mul, ContMDiffMap.ofReal_apply,
        Pi.mul_apply]
      have hsq : (∑ j : Fin A.card, ((A.chi j (A.chartPt i t) : ℂ) *
          (A.chi j (A.chartPt i t) : ℂ))) = 1 := by
        have h1 := A.sum_chi_sq (A.chartPt i t)
        have h2 : (∑ j : Fin A.card, (A.chi j (A.chartPt i t) : ℂ) ^ 2) = 1 := by
          exact_mod_cast h1
        simpa [sq] using h2
      calc (ψ (A.chartPt i t) : ℂ) * u.1 (A.chartPt i t)
          = (ψ (A.chartPt i t) : ℂ) *
              (∑ j : Fin A.card, ((A.chi j (A.chartPt i t) : ℂ) *
                (A.chi j (A.chartPt i t) : ℂ))) * u.1 (A.chartPt i t) := by rw [hsq, mul_one]
        _ = ∑ j : Fin A.card,
              ((ψ (A.chartPt i t) * A.chi j (A.chartPt i t) : ℝ) : ℂ) *
                ((A.chi j (A.chartPt i t) : ℂ) * u.1 (A.chartPt i t)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    · simp [ht]
  rw [hdecomp, semiclassicalSobolevLp_finset_sum]
  calc ‖∑ j : Fin A.card, semiclassicalSobolevLp h s
          (A.chartPullback i (ψ * A.chi j) (tsupport_mul_subset_left.trans hψ)
            (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u))‖
      ≤ ∑ j : Fin A.card, ‖semiclassicalSobolevLp h s
          (A.chartPullback i (ψ * A.chi j) (tsupport_mul_subset_left.trans hψ)
            (mulOnVanishing ρ (ContMDiffMap.ofReal (A.chi j)) u))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin A.card, Cj j * ‖semiclassicalSobolevLp h s (A.chiPullback j u)‖ :=
        Finset.sum_le_sum fun j _ ↦ hCj j h hh hh1 u
    _ ≤ ∑ j : Fin A.card, Cj j * ‖A.chartEmbed h s u‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hCj_nn j)
        simpa [chartEmbed_apply] using PiLp.norm_apply_le (A.chartEmbed h s u) j
    _ = (∑ j : Fin A.card, Cj j) * ‖A.chartEmbed h s u‖ := (Finset.sum_mul _ _ _).symm

/-! ### Section 4: Uniform Semiclassical Sobolev Mapping Bounds for $\Psi_{\mathrm{b}, h}^m(X)$ -/

/-- Semiclassical coordinate derivative bound:
$\|h \partial_a u\|_{H_h^{r-1}} \le 2\pi \|u\|_{H_h^r}$ for every $h > 0$ and $r \in \mathbb{R}$. -/
theorem norm_semiclassicalSobolevLp_h_coordDerivOp_le {d : ℕ} {h : ℝ} (hh : 0 < h) (r : ℝ)
    (a : Fin d) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖semiclassicalSobolevLp h (r - 1) ((h : ℂ) • coordDerivOp a u)‖ ≤
      (2 * π) * ‖semiclassicalSobolevLp h r u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (c := 2 * π) ?_
  filter_upwards [semiclassicalSobolevLp_coeFn h (r - 1) ((h : ℂ) • coordDerivOp a u),
    semiclassicalSobolevLp_coeFn h r u] with ζ h1 h2
  have h0ζ : (0 : ℝ) ≤ 1 + ‖h • ζ‖ ^ 2 := by positivity
  have h2C : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hF : 𝓕 ((h : ℂ) • coordDerivOp a u) ζ =
      (h : ℂ) * ((2 * π * Complex.I * (ζ a : ℂ)) * 𝓕 u ζ) := by
    rw [FourierTransform.fourier_smul, smul_apply, smul_eq_mul, fourier_coordDerivOp]
  rw [h1, h2, hF]
  simp only [jWeight_def, norm_mul, h2C, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (Real.rpow_nonneg h0ζ _), Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg hh.le, Real.norm_eq_abs]
  have hζ : h * |ζ a| ≤ (1 + ‖h • ζ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    have h1a : |(h • ζ) a| ≤ ‖h • ζ‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h • ζ) a
    have hha : |(h • ζ) a| = h * |ζ a| := by
      simp [PiLp.smul_apply, abs_mul, abs_of_pos hh]
    rw [hha] at h1a
    have hsq : (h * |ζ a|) ^ 2 ≤ 1 + ‖h • ζ‖ ^ 2 := by
      nlinarith [mul_nonneg hh.le (abs_nonneg (ζ a)), h1a]
    have hsqrt : h * |ζ a| ≤ √(1 + ‖h • ζ‖ ^ 2) := by
      rw [← Real.sqrt_sq (mul_nonneg hh.le (abs_nonneg (ζ a)))]
      exact Real.sqrt_le_sqrt hsq
    simpa [Real.sqrt_eq_rpow] using hsqrt
  have hpow : (1 + ‖h • ζ‖ ^ 2) ^ ((r - 1) / 2) * (1 + ‖h • ζ‖ ^ 2) ^ ((1 : ℝ) / 2) =
      (1 + ‖h • ζ‖ ^ 2) ^ (r / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  calc (1 + ‖h • ζ‖ ^ 2) ^ ((r - 1) / 2) * (h * (2 * π * |ζ a| * ‖𝓕 u ζ‖))
      = 2 * π * ((1 + ‖h • ζ‖ ^ 2) ^ ((r - 1) / 2) * (h * |ζ a|)) * ‖𝓕 u ζ‖ := by ring
    _ ≤ 2 * π * ((1 + ‖h • ζ‖ ^ 2) ^ ((r - 1) / 2) *
          (1 + ‖h • ζ‖ ^ 2) ^ ((1 : ℝ) / 2)) * ‖𝓕 u ζ‖ := by gcongr
    _ = 2 * π * ((1 + ‖h • ζ‖ ^ 2) ^ (r / 2) * ‖𝓕 u ζ‖) := by rw [hpow]; ring

/-- Uniform-in-$h \in (0, 1]$ semiclassical Sobolev bound for any $\mathrm{b}$-differential
operator $P \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ under any chart-localized pullback. -/
theorem exists_bDiffOp_chartPullback_bound [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (A : AdaptedAtlas ρ) {k : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    ∀ (i : Fin A.card) (ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (hψ : tsupport ψ ⊆ A.chartOpen i) (r : ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ u : vanishingToInfiniteOrder ρ,
        ‖semiclassicalSobolevLp h (r - (k : ℝ))
            ((h : ℂ) ^ k • A.chartPullback i ψ hψ (P u))‖ ≤
          C * ‖A.chartEmbed h r u‖ := by
  refine bDiffOpSubmodule_rec
    (fun k P ↦ ∀ (i : Fin A.card) (ψ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
      (hψ : tsupport ψ ⊆ A.chartOpen i) (r : ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ u : vanishingToInfiniteOrder ρ,
        ‖semiclassicalSobolevLp h (r - (k : ℝ))
            ((h : ℂ) ^ k • A.chartPullback i ψ hψ (P u))‖ ≤
          C * ‖A.chartEmbed h r u‖)
    ?_ ?_ ?_ ?_ ?_ ?_ hP
  · intro k i ψ hψ r
    refine ⟨0, le_refl 0, fun h _ _ u ↦ ?_⟩
    have h0 : semiclassicalSobolevLp h (r - (k : ℝ))
        (0 : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) = 0 := by
      simpa using semiclassicalSobolevLp_smul h (r - (k : ℝ)) 0
        (0 : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    simp [h0]
  · intro k P₁ P₂ ih₁ ih₂ i ψ hψ r
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih₁ i ψ hψ r
    obtain ⟨C₂, hC₂_nn, hC₂⟩ := ih₂ i ψ hψ r
    refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun h hh hh1 u ↦ ?_⟩
    rw [LinearMap.add_apply, map_add, smul_add, semiclassicalSobolevLp_add]
    calc ‖semiclassicalSobolevLp h (r - (k : ℝ)) ((h : ℂ) ^ k • A.chartPullback i ψ hψ (P₁ u)) +
            semiclassicalSobolevLp h (r - (k : ℝ)) ((h : ℂ) ^ k • A.chartPullback i ψ hψ (P₂ u))‖
        ≤ ‖semiclassicalSobolevLp h (r - (k : ℝ))
              ((h : ℂ) ^ k • A.chartPullback i ψ hψ (P₁ u))‖ +
            ‖semiclassicalSobolevLp h (r - (k : ℝ))
              ((h : ℂ) ^ k • A.chartPullback i ψ hψ (P₂ u))‖ :=
          norm_add_le _ _
      _ ≤ C₁ * ‖A.chartEmbed h r u‖ + C₂ * ‖A.chartEmbed h r u‖ :=
          add_le_add (hC₁ h hh hh1 u) (hC₂ h hh hh1 u)
      _ = (C₁ + C₂) * ‖A.chartEmbed h r u‖ := by ring
  · intro k c P ih i ψ hψ r
    obtain ⟨C, hC_nn, hC⟩ := ih i ψ hψ r
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC_nn, fun h hh hh1 u ↦ ?_⟩
    rw [LinearMap.smul_apply, map_smul, smul_comm, semiclassicalSobolevLp_smul, norm_smul]
    calc ‖c‖ * ‖semiclassicalSobolevLp h (r - (k : ℝ))
            ((h : ℂ) ^ k • A.chartPullback i ψ hψ (P u))‖
        ≤ ‖c‖ * (C * ‖A.chartEmbed h r u‖) :=
          mul_le_mul_of_nonneg_left (hC h hh hh1 u) (norm_nonneg c)
      _ = (‖c‖ * C) * ‖A.chartEmbed h r u‖ := by ring
  · intro f i ψ hψ r
    obtain ⟨ψ₁, _, hnest, hψ₁⟩ :=
      exists_smooth_cutoff_tsupport (n := n) (isClosed_tsupport ψ) (A.isOpen_chartOpen i) hψ
    have hcb : IsCbSmooth (A.chartExt i (ContMDiffMap.ofReal ψ * f)) :=
      A.isCbSmooth_chartExt (ContMDiffMap.ofReal ψ * f)
        (tsupport_ofReal_mul_subset_left.trans hψ)
    obtain ⟨Cm, hCm_nn, hCm⟩ := exists_semiclassicalSobolevLp_mul_bound _ hcb r
    obtain ⟨Ce, hCe_nn, hCe⟩ := A.exists_chartPullback_le_chartEmbed i ψ₁ hψ₁ r
    refine ⟨Cm * Ce, mul_nonneg hCm_nn hCe_nn, fun h hh hh1 u ↦ ?_⟩
    simp only [Nat.cast_zero, sub_zero, pow_zero, one_smul]
    rw [A.chartPullback_mulOnVanishing hψ hψ₁ hnest f u]
    calc ‖semiclassicalSobolevLp h r
            (SchwartzMap.smulLeftCLM ℂ (A.chartExt i (ContMDiffMap.ofReal ψ * f))
              (A.chartPullback i ψ₁ hψ₁ u))‖
        ≤ Cm * ‖semiclassicalSobolevLp h r (A.chartPullback i ψ₁ hψ₁ u)‖ := hCm h hh hh1 _
      _ ≤ Cm * (Ce * ‖A.chartEmbed h r u‖) := mul_le_mul_of_nonneg_left (hCe h hh hh1 u) hCm_nn
      _ = (Cm * Ce) * ‖A.chartEmbed h r u‖ := by ring
  · intro k P _ ih i ψ hψ r
    obtain ⟨C, hC_nn, hC⟩ := ih i ψ hψ r
    refine ⟨C, hC_nn, fun h hh hh1 u ↦ ?_⟩
    have hle_ord : r - ((k + 1 : ℕ) : ℝ) ≤ r - (k : ℝ) := by push_cast; linarith
    calc ‖semiclassicalSobolevLp h (r - ((k + 1 : ℕ) : ℝ))
            ((h : ℂ) ^ (k + 1) • A.chartPullback i ψ hψ (P u))‖
        ≤ ‖semiclassicalSobolevLp h (r - (k : ℝ))
            ((h : ℂ) ^ (k + 1) • A.chartPullback i ψ hψ (P u))‖ :=
          norm_semiclassicalSobolevLp_mono hle_ord _
      _ = h * ‖semiclassicalSobolevLp h (r - (k : ℝ))
            ((h : ℂ) ^ k • A.chartPullback i ψ hψ (P u))‖ := by
          rw [pow_succ', mul_smul, semiclassicalSobolevLp_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg hh.le]
      _ ≤ 1 * ‖semiclassicalSobolevLp h (r - (k : ℝ))
            ((h : ℂ) ^ k • A.chartPullback i ψ hψ (P u))‖ :=
          mul_le_mul_of_nonneg_right hh1 (norm_nonneg _)
      _ ≤ C * ‖A.chartEmbed h r u‖ := by rw [one_mul]; exact hC h hh hh1 u
  · intro k V hV Q _ ih i ψ hψ r
    obtain ⟨ψ₁, _, hnest, hψ₁⟩ :=
      exists_smooth_cutoff_tsupport (n := n) (isClosed_tsupport ψ) (A.isOpen_chartOpen i) hψ
    obtain ⟨CQ, hCQ_nn, hCQ⟩ := ih i ψ₁ hψ₁ r
    have hmul_ex : ∀ a : Fin (n + 1), ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 →
        ∀ v : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
          ‖semiclassicalSobolevLp h (r - ((k + 1 : ℕ) : ℝ))
              (SchwartzMap.smulLeftCLM ℂ (A.chartExt i (ContMDiffMap.ofReal ψ * A.bCoeff V hV i a))
                v)‖ ≤
            Ca * ‖semiclassicalSobolevLp h (r - ((k + 1 : ℕ) : ℝ)) v‖ := fun a ↦
      exists_semiclassicalSobolevLp_mul_bound _
        (A.isCbSmooth_chartExt (ContMDiffMap.ofReal ψ * A.bCoeff V hV i a)
          (tsupport_ofReal_mul_subset_left.trans hψ)) _
    choose Ca hCa_nn hCa using hmul_ex
    refine ⟨(∑ a : Fin (n + 1), Ca a) * (2 * π) * CQ,
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun a _ ↦ hCa_nn a) (by positivity)) hCQ_nn,
      fun h hh hh1 u ↦ ?_⟩
    have htr : (h : ℂ) ^ (k + 1) • A.chartPullback i ψ hψ
          (((bVectorFieldOnVanishing ρ V hV).comp Q) u) =
        ∑ a : Fin (n + 1),
          SchwartzMap.smulLeftCLM ℂ (A.chartExt i (ContMDiffMap.ofReal ψ * A.bCoeff V hV i a))
            ((h : ℂ) • coordDerivOp a ((h : ℂ) ^ k • A.chartPullback i ψ₁ hψ₁ (Q u))) := by
      rw [LinearMap.comp_apply, A.chartPullback_bVectorFieldOnVanishing hψ hψ₁ hnest V hV (Q u),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [pow_succ', mul_smul, ← map_smul, ← map_smul, ← map_smul]
    have hord : r - ((k + 1 : ℕ) : ℝ) = (r - (k : ℝ)) - 1 := by push_cast; ring
    rw [htr, semiclassicalSobolevLp_finset_sum]
    calc ‖∑ a : Fin (n + 1), semiclassicalSobolevLp h (r - ((k + 1 : ℕ) : ℝ))
            (SchwartzMap.smulLeftCLM ℂ (A.chartExt i (ContMDiffMap.ofReal ψ * A.bCoeff V hV i a))
              ((h : ℂ) • coordDerivOp a ((h : ℂ) ^ k • A.chartPullback i ψ₁ hψ₁ (Q u))))‖
        ≤ ∑ a : Fin (n + 1), ‖semiclassicalSobolevLp h (r - ((k + 1 : ℕ) : ℝ))
            (SchwartzMap.smulLeftCLM ℂ (A.chartExt i (ContMDiffMap.ofReal ψ * A.bCoeff V hV i a))
              ((h : ℂ) • coordDerivOp a ((h : ℂ) ^ k • A.chartPullback i ψ₁ hψ₁ (Q u))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : Fin (n + 1), Ca a * ((2 * π) * (CQ * ‖A.chartEmbed h r u‖)) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          refine (hCa a h hh hh1 _).trans (mul_le_mul_of_nonneg_left ?_ (hCa_nn a))
          rw [hord]
          refine (norm_semiclassicalSobolevLp_h_coordDerivOp_le hh (r - (k : ℝ)) a _).trans ?_
          exact mul_le_mul_of_nonneg_left (hCQ h hh hh1 u) (by positivity)
      _ = ((∑ a : Fin (n + 1), Ca a) * (2 * π) * CQ) * ‖A.chartEmbed h r u‖ := by
          rw [← Finset.sum_mul]; ring

/-- Uniform-in-$h \in (0, 1)$ global Sobolev boundedness for any operator
$F \in \Psi_{\mathrm{b}, h}^m(X)$ with respect to `chartEmbed`. -/
theorem exists_psiBhOp_chartEmbed_bound [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (A : AdaptedAtlas ρ) {m : ℝ}
    {F : ℝ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)}
    (hF : F ∈ psiBhOp ρ m) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ u : vanishingToInfiniteOrder ρ,
      ‖A.chartEmbed h (r - m) (F h u)‖ ≤ C * ‖A.chartEmbed h r u‖ := by
  by_cases hm : m < 0
  · refine ⟨0, le_refl 0, fun h hh u ↦ ?_⟩
    have h0 := (mem_psiBhOp_of_neg ρ hm).mp hF h hh
    simp [h0]
  · have hm_nn : 0 ≤ m := le_of_not_gt hm
    obtain ⟨c, hc_mem, hF_eq⟩ := (mem_psiBhOp_of_nonneg ρ hm_nn).mp hF
    have hchart_bd : ∀ i : Fin A.card, ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        ∀ u : vanishingToInfiniteOrder ρ,
          ‖semiclassicalSobolevLp h (r - m) (A.chiPullback i (F h u))‖ ≤
            Ci * ‖A.chartEmbed h r u‖ := by
      intro i
      have hchi_sub : tsupport (A.chi i) ⊆ A.chartOpen i := A.tsupport_chi_subset i
      have hk_bd : ∀ k : Fin (⌊m⌋₊ + 1), ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ h ∈ Set.Ioo (0 : ℝ) 1,
          ∀ u : vanishingToInfiniteOrder ρ,
            ‖semiclassicalSobolevLp h (r - m)
                ((h : ℂ) ^ k.1 • A.chiPullback i (c k.1 u))‖ ≤
              Ck * ‖A.chartEmbed h r u‖ := fun k ↦ by
        obtain ⟨Ck, hCk_nn, hCk⟩ :=
          A.exists_bDiffOp_chartPullback_bound (hc_mem k.1 (Nat.lt_succ_iff.mp k.2))
            i (A.chi i) hchi_sub r
        refine ⟨Ck, hCk_nn, fun h hh u ↦ ?_⟩
        have hle_ord : r - m ≤ r - (k.1 : ℝ) := by
          have hk_le : (k.1 : ℝ) ≤ m :=
            le_trans (by exact_mod_cast Nat.lt_succ_iff.mp k.2) (Nat.floor_le hm_nn)
          linarith
        have hchi : A.chiPullback i (c k.1 u) =
            A.chartPullback i (A.chi i) hchi_sub (c k.1 u) := by
          ext t
          rw [A.chiPullback_apply, A.chartPullback_apply]
        rw [hchi]
        exact (norm_semiclassicalSobolevLp_mono hle_ord _).trans (hCk h hh.1 hh.2.le u)
      choose Ck hCk_nn hCk using hk_bd
      refine ⟨∑ k : Fin (⌊m⌋₊ + 1), Ck k, Finset.sum_nonneg fun k _ ↦ hCk_nn k, fun h hh u ↦ ?_⟩
      have hFu : A.chiPullback i (F h u) =
          ∑ k : Fin (⌊m⌋₊ + 1), (h : ℂ) ^ k.1 • A.chiPullback i (c k.1 u) := by
        rw [hF_eq h hh, LinearMap.sum_apply, map_sum, Finset.sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [LinearMap.smul_apply, map_smul]
      rw [hFu, semiclassicalSobolevLp_finset_sum]
      calc ‖∑ k : Fin (⌊m⌋₊ + 1), semiclassicalSobolevLp h (r - m)
              ((h : ℂ) ^ k.1 • A.chiPullback i (c k.1 u))‖
          ≤ ∑ k : Fin (⌊m⌋₊ + 1), ‖semiclassicalSobolevLp h (r - m)
              ((h : ℂ) ^ k.1 • A.chiPullback i (c k.1 u))‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin (⌊m⌋₊ + 1), Ck k * ‖A.chartEmbed h r u‖ :=
            Finset.sum_le_sum fun k _ ↦ hCk k h hh u
        _ = (∑ k : Fin (⌊m⌋₊ + 1), Ck k) * ‖A.chartEmbed h r u‖ := (Finset.sum_mul _ _ _).symm
    choose Ci hCi_nn hCi using hchart_bd
    refine ⟨√(∑ i : Fin A.card, Ci i ^ 2), Real.sqrt_nonneg _, fun h hh u ↦ ?_⟩
    have hsq : ‖A.chartEmbed h (r - m) (F h u)‖ ^ 2 ≤
        (√(∑ i : Fin A.card, Ci i ^ 2) * ‖A.chartEmbed h r u‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [chartEmbed_apply]
      have hbi := hCi i h hh u
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hbi 2
    nlinarith [norm_nonneg (A.chartEmbed h (r - m) (F h u)),
      mul_nonneg (Real.sqrt_nonneg (∑ i : Fin A.card, Ci i ^ 2))
        (norm_nonneg (A.chartEmbed h r u))]

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
