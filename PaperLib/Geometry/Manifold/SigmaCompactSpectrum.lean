module

public import PaperLib.Geometry.Manifold.CharacterSpectrum

import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Subset Vanishing Ideals and Sigma-Compact Character Spectrum

Extends `PaperLib.Geometry.Manifold.CharacterSpectrum` beyond compact manifolds to arbitrary
charted spaces and $\sigma$-compact finite-dimensional Hausdorff smooth manifolds (allowing
boundary or corners):

1. **Subset vanishing ideals and closed zero-locus recovery**:
   `ContMDiffMap.smoothSetVanishingIdeal`,
   `ContMDiffMap.zeroLocus_smoothSetVanishingIdeal_eq_closure`,
   `ContMDiffMap.zeroLocus_smoothSetVanishingIdeal_eq_of_isClosed`, and
   `ContMDiffMap.smoothSetVanishingIdeal_injOn_isClosed`.
2. **Milnor's character theorem on $\sigma$-compact manifolds**:
   `ContMDiffMap.sigmaCompactEvalAlgHom_surjective`,
   `ContMDiffMap.sigmaCompactEvalAlgHom_bijective`, and
   `ContMDiffMap.sigmaCompactEvalAlgHomEquiv`.
3. **Contravariant smooth map and diffeomorphism reconstruction**:
   `ContMDiffMap.sigmaCompactCompRightAlgHomEquiv` and
   `Diffeomorph.sigmaCompactCompRightAlgEquivEquiv`.
4. **Noncompact $\sigma$-compact free maximal ideals**:
   `ContMDiffMap.isEmpty_quotient_algHom_of_forall_ne_smoothVanishingIdeal_of_sigmaCompact` and
   `ContMDiffMap.exists_isMaximal_ne_smoothVanishingIdeal_and_isEmpty_algHom_of_sigmaCompact`.

## Main declarations

* `ContMDiffMap.smoothSetVanishingIdeal`, `ContMDiffMap.smoothSetVanishingIdeal_def`,
  `ContMDiffMap.mem_smoothSetVanishingIdeal_iff`, `ContMDiffMap.smoothSetVanishingIdeal_empty`,
  `ContMDiffMap.smoothSetVanishingIdeal_singleton`, `ContMDiffMap.smoothSetVanishingIdeal_union`,
  `ContMDiffMap.smoothSetVanishingIdeal_antitone`, `ContMDiffMap.smoothSetVanishingIdeal_closure`,
  `ContMDiffMap.zeroLocus_smoothSetVanishingIdeal_eq_closure`,
  `ContMDiffMap.zeroLocus_smoothSetVanishingIdeal_eq_of_isClosed`,
  `ContMDiffMap.smoothSetVanishingIdeal_injOn_isClosed`.
* `ContMDiffMap.sigmaCompactEvalAlgHom_surjective`,
  `ContMDiffMap.sigmaCompactEvalAlgHom_bijective`,
  `ContMDiffMap.sigmaCompactEvalAlgHomEquiv`,
  `ContMDiffMap.sigmaCompactCompRightAlgHom_bijective`,
  `ContMDiffMap.sigmaCompactCompRightAlgHomEquiv`,
  `Diffeomorph.sigmaCompactCompRightAlgEquiv_bijective`,
  `Diffeomorph.sigmaCompactCompRightAlgEquivEquiv`,
  `Diffeomorph.nonempty_sigmaCompact_diffeomorph_iff_nonempty_algEquiv`.
* `ContMDiffMap.isEmpty_quotient_algHom_of_forall_ne_smoothVanishingIdeal_of_sigmaCompact`,
  `ContMDiffMap.exists_isMaximal_ne_smoothVanishingIdeal_and_isEmpty_algHom_of_sigmaCompact`.
-/

public section

open scoped ContDiff Manifold Topology

/-! ### 1. Subset vanishing ideals and closed zero-locus recovery -/

namespace ContMDiffMap

section SubsetVanishingIdeal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The ideal of smooth real-valued functions on `M` vanishing at every point of `Z : Set M`. -/
noncomputable def smoothSetVanishingIdeal (Z : Set M) : Ideal C^∞⟮I, M; ℝ⟯ :=
  ⨅ x ∈ Z, TauCeti.smoothVanishingIdeal I x

/-- `ContMDiffMap.smoothSetVanishingIdeal I Z` is `⨅ x ∈ Z, TauCeti.smoothVanishingIdeal I x`. -/
theorem smoothSetVanishingIdeal_def (Z : Set M) :
    smoothSetVanishingIdeal I Z = ⨅ x ∈ Z, TauCeti.smoothVanishingIdeal I x := (rfl)

variable {I}

/-- `f ∈ ContMDiffMap.smoothSetVanishingIdeal I Z` holds iff `f` vanishes at every point of `Z`. -/
@[simp, grind =] theorem mem_smoothSetVanishingIdeal_iff {Z : Set M} {f : C^∞⟮I, M; ℝ⟯} :
    f ∈ smoothSetVanishingIdeal I Z ↔ ∀ x ∈ Z, f x = 0 := by
  simp [smoothSetVanishingIdeal_def, Submodule.mem_iInf]

/-- The smooth vanishing ideal of `∅` is `⊤`. -/
@[simp] theorem smoothSetVanishingIdeal_empty : smoothSetVanishingIdeal I (∅ : Set M) = ⊤ := by
  simp [smoothSetVanishingIdeal_def]

/-- The smooth vanishing ideal of `{x}` equals `TauCeti.smoothVanishingIdeal I x`. -/
@[simp] theorem smoothSetVanishingIdeal_singleton (x : M) :
    smoothSetVanishingIdeal I ({x} : Set M) = TauCeti.smoothVanishingIdeal I x := by
  simp [smoothSetVanishingIdeal_def]

/-- The smooth vanishing ideal of `Z₁ ∪ Z₂` is the infimum of the two subset vanishing ideals. -/
theorem smoothSetVanishingIdeal_union (Z₁ Z₂ : Set M) :
    smoothSetVanishingIdeal I (Z₁ ∪ Z₂) =
      smoothSetVanishingIdeal I Z₁ ⊓ smoothSetVanishingIdeal I Z₂ := iInf_union

/-- `ContMDiffMap.smoothSetVanishingIdeal I` reverses set inclusion. -/
theorem smoothSetVanishingIdeal_antitone : Antitone (smoothSetVanishingIdeal I (M := M)) :=
  fun _ _ h ↦ biInf_mono h

/-- The smooth vanishing ideal of `closure Z` coincides with that of `Z`. -/
@[simp] theorem smoothSetVanishingIdeal_closure (Z : Set M) :
    smoothSetVanishingIdeal I (closure Z) = smoothSetVanishingIdeal I Z := by
  refine le_antisymm (smoothSetVanishingIdeal_antitone subset_closure) fun f hf ↦ ?_
  rw [mem_smoothSetVanishingIdeal_iff] at hf ⊢
  exact fun x hx ↦ closure_minimal (s := Z) (t := f ⁻¹' {0}) hf
    (isClosed_singleton.preimage f.contMDiff.continuous) hx

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- On a finite-dimensional Hausdorff smooth manifold `M`, the common zero locus of
`ContMDiffMap.smoothSetVanishingIdeal I Z` equals `closure Z`. -/
theorem zeroLocus_smoothSetVanishingIdeal_eq_closure (Z : Set M) :
    {x : M | ∀ f ∈ smoothSetVanishingIdeal I Z, f x = 0} = closure Z := by
  ext x
  refine ⟨fun hx ↦ by_contra fun hxcl ↦ ?_, fun hx f hf ↦ ?_⟩
  · obtain ⟨f, -, hsupp, hfx⟩ := exists_mem_compactSupportIdeal_eq_one_of_mem_nhds I
      (isClosed_closure.isOpen_compl.mem_nhds hxcl)
    have hfZ : f ∈ smoothSetVanishingIdeal I Z := mem_smoothSetVanishingIdeal_iff.mpr fun y hy ↦
      by_contra fun hfy ↦ hsupp (subset_tsupport _ hfy) (subset_closure hy)
    exact one_ne_zero (hfx ▸ hx f hfZ)
  · rw [← smoothSetVanishingIdeal_closure, mem_smoothSetVanishingIdeal_iff] at hf
    exact hf x hx

/-- Every closed subset `Z` of `M` equals the common zero locus of
`ContMDiffMap.smoothSetVanishingIdeal I Z`. -/
theorem zeroLocus_smoothSetVanishingIdeal_eq_of_isClosed {Z : Set M} (hZ : IsClosed Z) :
    {x : M | ∀ f ∈ smoothSetVanishingIdeal I Z, f x = 0} = Z := by
  rw [zeroLocus_smoothSetVanishingIdeal_eq_closure, hZ.closure_eq]

/-- `ContMDiffMap.smoothSetVanishingIdeal I` is injective on closed subsets of `M`. -/
theorem smoothSetVanishingIdeal_injOn_isClosed :
    Set.InjOn (smoothSetVanishingIdeal I (M := M)) {Z : Set M | IsClosed Z} := fun _ h₁ _ h₂ h ↦ by
  rw [← zeroLocus_smoothSetVanishingIdeal_eq_of_isClosed (I := I) h₁,
    ← zeroLocus_smoothSetVanishingIdeal_eq_of_isClosed (I := I) h₂, h]

end SubsetVanishingIdeal

/-! ### 2. Milnor's character theorem on sigma-compact manifolds -/

private theorem evalAlgHom_eq_of_ker_le {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞ω} {χ : C^n⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ} {x : M}
    (hx : RingHom.ker (χ : C^n⟮I, M; ℝ⟯ →+* ℝ) ≤ RingHom.ker (evalRingHom x)) :
    evalAlgHom x = χ := by
  refine AlgHom.ext fun f ↦ ?_
  have hmem := hx (χ.sub_algebraMap_apply_mem_ker f)
  rw [RingHom.mem_ker, evalRingHom_apply] at hmem
  have hfx : f x - χ f = 0 := by simpa using hmem
  rw [evalAlgHom_apply, sub_eq_zero.mp hfx]

private theorem exists_sum_sq_mem_pos_on_of_isCompact {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {K : Set M} (hK : IsCompact K)
    {J : Ideal C^n⟮I, M; ℝ⟯} (h : ∀ x ∈ K, ¬ J ≤ RingHom.ker (evalRingHom x)) :
    ∃ F ∈ J, (∀ y : M, 0 ≤ F y) ∧ ∀ y ∈ K, 0 < F y := by
  choose f hfJ hfx using fun x : K ↦ Set.not_subset.mp (h x.1 x.2)
  let U (x : K) : Set M := {y : M | 0 < (f x y) ^ 2}
  have hU_open (x : K) : IsOpen (U x) :=
    isOpen_lt continuous_const (((f x).contMDiff.continuous).pow 2)
  have hU_cov : K ⊆ ⋃ x : K, U x := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, sq_pos_of_ne_zero (hfx ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hU_cov
  refine ⟨∑ x ∈ s, f x ^ 2,
    Ideal.sum_mem J fun x _ ↦ sq (f x) ▸ Ideal.mul_mem_left J (f x) (hfJ x),
    fun y ↦ by simpa only [coe_sum, Finset.sum_apply, coe_pow, Pi.pow_apply] using
      Finset.sum_nonneg fun x _ ↦ sq_nonneg (f x y),
    fun y hy ↦ ?_⟩
  obtain ⟨x₀, hx₀, hy₀⟩ := Set.mem_iUnion₂.mp (hs hy)
  simpa only [coe_sum, Finset.sum_apply, coe_pow, Pi.pow_apply] using
    lt_of_lt_of_le hy₀ (Finset.single_le_sum (fun x _ ↦ sq_nonneg (f x y)) hx₀)

section SigmaCompactCharacters

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- Milnor's character theorem without compactness: on any sigma-compact finite-dimensional
Hausdorff smooth manifold `M` (including manifolds with boundary or corners), every unital
`ℝ`-algebra character `C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ` is evaluation at some point of `M`. -/
theorem sigmaCompactEvalAlgHom_surjective :
    Function.Surjective (evalAlgHom (I := I) (M := M) (n := ∞) (A := ℝ)) := by
  intro χ
  obtain ⟨p, hp, -⟩ := TauCeti.exists_contMDiffMap_isProperMap_nonneg I (M := M)
  let c : ℝ := χ p
  let J : Ideal C^∞⟮I, M; ℝ⟯ := RingHom.ker (χ : C^∞⟮I, M; ℝ⟯ →+* ℝ)
  have hpc : p - algebraMap ℝ C^∞⟮I, M; ℝ⟯ c ∈ J := χ.sub_algebraMap_apply_mem_ker p
  have hK : IsCompact (p ⁻¹' {c}) := hp.isCompact_preimage isCompact_singleton
  suffices ∃ x ∈ p ⁻¹' {c}, J ≤ RingHom.ker (evalRingHom x) by
    obtain ⟨x, -, hx⟩ := this
    exact ⟨x, evalAlgHom_eq_of_ker_le hx⟩
  by_contra! h
  obtain ⟨F, hFJ, hF_nonneg, hF_pos⟩ := exists_sum_sq_mem_pos_on_of_isCompact hK h
  let q : C^∞⟮I, M; ℝ⟯ := p - algebraMap ℝ C^∞⟮I, M; ℝ⟯ c
  let G : C^∞⟮I, M; ℝ⟯ := q ^ 2 + F
  have hGJ : G ∈ J := add_mem (sq q ▸ Ideal.mul_mem_left J q hpc) hFJ
  have hG_ne (y : M) : G y ≠ 0 := by
    have hGy : G y = (p y - c) ^ 2 + F y := by simp [G, q]
    rw [hGy]
    by_cases hy : p y = c
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (hF_pos y hy)).ne'
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) (hF_nonneg y)).ne'
  let H : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ (G y)⁻¹, G.contMDiff.inv₀ hG_ne⟩
  have hHG : H * G = 1 := ContMDiffMap.ext fun y ↦ inv_mul_cancel₀ (hG_ne y)
  have h1 : (1 : C^∞⟮I, M; ℝ⟯) ∈ J := hHG ▸ Ideal.mul_mem_left J H hGJ
  rw [RingHom.mem_ker, RingHom.coe_coe, map_one] at h1
  exact one_ne_zero h1

/-- On a sigma-compact finite-dimensional Hausdorff smooth manifold `M`, point evaluation
`x ↦ ContMDiffMap.evalAlgHom x` is bijective from `M` onto `C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ`. -/
theorem sigmaCompactEvalAlgHom_bijective :
    Function.Bijective (evalAlgHom (I := I) (M := M) (n := ∞) (A := ℝ)) :=
  ⟨evalAlgHom_injective, sigmaCompactEvalAlgHom_surjective⟩

variable (I M) in
/-- Milnor's character equivalence without compactness on sigma-compact `M` (allowing boundary or
corners): `x ↦ evalAlgHom x`. -/
noncomputable def sigmaCompactEvalAlgHomEquiv : M ≃ (C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ) :=
  Equiv.ofBijective evalAlgHom sigmaCompactEvalAlgHom_bijective

/-- `ContMDiffMap.sigmaCompactEvalAlgHomEquiv` sends `x : M` to `evalAlgHom x`. -/
@[simp] theorem sigmaCompactEvalAlgHomEquiv_apply (x : M) :
    sigmaCompactEvalAlgHomEquiv I M x = evalAlgHom x := (rfl)

/-- Point evaluation at `(ContMDiffMap.sigmaCompactEvalAlgHomEquiv I M).symm χ` recovers `χ`. -/
@[simp] theorem evalAlgHom_sigmaCompactEvalAlgHomEquiv_symm (χ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ) :
    evalAlgHom ((sigmaCompactEvalAlgHomEquiv I M).symm χ) = χ :=
  (sigmaCompactEvalAlgHomEquiv I M).apply_symm_apply χ

/-- `(ContMDiffMap.sigmaCompactEvalAlgHomEquiv I M).symm` sends `evalAlgHom x` back to `x`. -/
@[simp] theorem sigmaCompactEvalAlgHomEquiv_symm_evalAlgHom (x : M) :
    (sigmaCompactEvalAlgHomEquiv I M).symm (evalAlgHom x) = x :=
  (sigmaCompactEvalAlgHomEquiv I M).symm_apply_apply x

/-- Evaluating `f : C^∞⟮I, M; ℝ⟯` at `(sigmaCompactEvalAlgHomEquiv I M).symm χ` gives `χ f`. -/
@[simp] theorem apply_sigmaCompactEvalAlgHomEquiv_symm (f : C^∞⟮I, M; ℝ⟯)
    (χ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ) : f ((sigmaCompactEvalAlgHomEquiv I M).symm χ) = χ f := by
  simpa only [evalAlgHom_apply] using
    DFunLike.congr_fun (evalAlgHom_sigmaCompactEvalAlgHomEquiv_symm χ) f

/-- `(sigmaCompactEvalAlgHomEquiv I M).symm χ = x` iff `χ` agrees with evaluation at `x`. -/
theorem sigmaCompactEvalAlgHomEquiv_symm_apply_eq_iff {χ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ} {x : M} :
    (sigmaCompactEvalAlgHomEquiv I M).symm χ = x ↔ ∀ f : C^∞⟮I, M; ℝ⟯, χ f = f x := by
  rw [Equiv.symm_apply_eq, sigmaCompactEvalAlgHomEquiv_apply, AlgHom.ext_iff]
  exact forall_congr' fun f ↦ by rw [evalAlgHom_apply, eq_comm]

end SigmaCompactCharacters

/-! ### 3. Smooth map reconstruction on sigma-compact manifolds -/

section MapReconstruction

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private theorem contMDiff_sigmaCompactEvalAlgHomEquiv_symm_comp
    (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    CMDiff ∞ (fun y : N ↦ (sigmaCompactEvalAlgHomEquiv I M).symm ((evalAlgHom y).comp Φ)) :=
  fun y₀ ↦ by
    set φ : N → M := fun y ↦ (sigmaCompactEvalAlgHomEquiv I M).symm ((evalAlgHom y).comp Φ)
    have hcont : ContinuousAt φ y₀ := Filter.tendsto_def.mpr fun U hU ↦ by
      obtain ⟨f, -, hsupp, hfy₀⟩ := exists_mem_compactSupportIdeal_eq_one_of_mem_nhds I hU
      have hy₀ : Φ f y₀ ≠ 0 := by
        have hval := apply_sigmaCompactEvalAlgHomEquiv_symm f ((evalAlgHom y₀).comp Φ)
        rw [AlgHom.comp_apply, evalAlgHom_apply, hfy₀] at hval; exact hval ▸ one_ne_zero
      refine Filter.mem_of_superset
        ((isOpen_compl_singleton.preimage (Φ f).contMDiff.continuous).mem_nhds hy₀)
        fun y hy ↦ hsupp (subset_tsupport _ ?_)
      change f (φ y) ≠ 0
      rwa [apply_sigmaCompactEvalAlgHomEquiv_symm, AlgHom.comp_apply, evalAlgHom_apply]
    rw [contMDiffAt_iff_target]; refine ⟨hcont, ?_⟩
    obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := I) (φ y₀)
    let b := Module.finBasis ℝ E
    let g : N → E := fun y ↦ ∑ i, Φ ((b.smoothCoord i).comp F) y • b i
    have hg : CMDiff ∞ g :=
      ContMDiff.sum fun i _ ↦ (Φ ((b.smoothCoord i).comp F)).contMDiff.smul contMDiff_const
    have hgF (y : N) : g y = F (φ y) := by
      have hpull (i : Fin (Module.finrank ℝ E)) :
          Φ ((b.smoothCoord i).comp F) y = b.coord i (F (φ y)) := by
        simpa only [φ, AlgHom.comp_apply, evalAlgHom_apply, ContMDiffMap.comp_apply,
          b.smoothCoord_apply] using
          (apply_sigmaCompactEvalAlgHomEquiv_symm ((b.smoothCoord i).comp F)
            ((evalAlgHom y).comp Φ)).symm
      simp_rw [g, hpull]; exact b.sum_repr (F (φ y))
    exact (hg y₀).congr_of_eventuallyEq <| (hcont.eventually hF).mono fun y hy ↦ by
      simp only [Function.comp_apply, hgF y, hy]

private noncomputable def sigmaCompactCompRightAlgHomInv
    (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) : C^∞⟮J, N; I, M⟯ :=
  ⟨fun y ↦ (sigmaCompactEvalAlgHomEquiv I M).symm ((evalAlgHom y).comp Φ),
    contMDiff_sigmaCompactEvalAlgHomEquiv_symm_comp Φ⟩

variable (J N I M) in
/-- Precomposition `φ ↦ ContMDiffMap.compRightAlgHom ℝ ℝ φ` identifies smooth maps `N → M` from any
charted space `N` into a sigma-compact finite-dimensional Hausdorff smooth manifold `M` (without
compactness, and allowing boundary or corners) with `C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯`. -/
noncomputable def sigmaCompactCompRightAlgHomEquiv :
    C^∞⟮J, N; I, M⟯ ≃ (C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) where
  toFun := compRightAlgHom ℝ ℝ
  invFun := sigmaCompactCompRightAlgHomInv
  left_inv φ := ContMDiffMap.ext fun y ↦ by
    have hcomp : (evalAlgHom y).comp (compRightAlgHom ℝ ℝ φ) =
        sigmaCompactEvalAlgHomEquiv I M (φ y) := by
      ext f; simp
    change (sigmaCompactEvalAlgHomEquiv I M).symm
        ((evalAlgHom y).comp (compRightAlgHom ℝ ℝ φ)) = φ y
    rw [hcomp, Equiv.symm_apply_apply]
  right_inv Φ := AlgHom.ext fun f ↦ ContMDiffMap.ext fun y ↦ by
    rw [compRightAlgHom_apply, ContMDiffMap.comp_apply]
    change f ((sigmaCompactEvalAlgHomEquiv I M).symm ((evalAlgHom y).comp Φ)) = Φ f y
    rw [apply_sigmaCompactEvalAlgHomEquiv_symm, AlgHom.comp_apply, evalAlgHom_apply]

/-- Precomposition is bijective from `C^∞⟮J, N; I, M⟯` onto `C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯` for
any charted space `N` and sigma-compact smooth manifold `M`. -/
theorem sigmaCompactCompRightAlgHom_bijective :
    Function.Bijective
      (compRightAlgHom ℝ ℝ : C^∞⟮J, N; I, M⟯ → C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  (sigmaCompactCompRightAlgHomEquiv J N I M).bijective

/-- `ContMDiffMap.sigmaCompactCompRightAlgHomEquiv` acts by `ContMDiffMap.compRightAlgHom ℝ ℝ`. -/
@[simp] theorem sigmaCompactCompRightAlgHomEquiv_apply (φ : C^∞⟮J, N; I, M⟯) :
    sigmaCompactCompRightAlgHomEquiv J N I M φ = compRightAlgHom ℝ ℝ φ := (rfl)

/-- Pointwise evaluation of `(ContMDiffMap.sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ`. -/
@[simp] theorem sigmaCompactCompRightAlgHomEquiv_symm_apply_apply
    (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) (y : N) :
    (sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ y =
      (sigmaCompactEvalAlgHomEquiv I M).symm ((evalAlgHom y).comp Φ) := (rfl)

/-- Precomposition along the smooth map reconstructed from `Φ` recovers `Φ`. -/
@[simp] theorem compRightAlgHom_sigmaCompactCompRightAlgHomEquiv_symm
    (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    compRightAlgHom ℝ ℝ ((sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ) = Φ :=
  (sigmaCompactCompRightAlgHomEquiv J N I M).apply_symm_apply Φ

/-- Reconstructing a smooth map into sigma-compact `M` from its pullback recovers `φ`. -/
@[simp] theorem sigmaCompactCompRightAlgHomEquiv_symm_compRightAlgHom (φ : C^∞⟮J, N; I, M⟯) :
    (sigmaCompactCompRightAlgHomEquiv J N I M).symm (compRightAlgHom ℝ ℝ φ) = φ :=
  (sigmaCompactCompRightAlgHomEquiv J N I M).symm_apply_apply φ

/-- Composing `f : C^∞⟮I, M; ℝ⟯` with `(sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ` gives
`Φ f`. -/
@[simp] theorem comp_sigmaCompactCompRightAlgHomEquiv_symm (f : C^∞⟮I, M; ℝ⟯)
    (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    f.comp ((sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ) = Φ f := by
  simpa only [compRightAlgHom_apply] using
    DFunLike.congr_fun (compRightAlgHom_sigmaCompactCompRightAlgHomEquiv_symm Φ) f

/-- `ContMDiffMap.sigmaCompactCompRightAlgHomEquiv` sends `ContMDiffMap.id` to `AlgHom.id`. -/
theorem sigmaCompactCompRightAlgHomEquiv_id :
    sigmaCompactCompRightAlgHomEquiv I M I M ContMDiffMap.id = AlgHom.id ℝ C^∞⟮I, M; ℝ⟯ := by
  rw [sigmaCompactCompRightAlgHomEquiv_apply, compRightAlgHom_id]

/-- `(ContMDiffMap.sigmaCompactCompRightAlgHomEquiv I M I M).symm` sends `AlgHom.id` to `id`. -/
@[simp] theorem sigmaCompactCompRightAlgHomEquiv_symm_id :
    (sigmaCompactCompRightAlgHomEquiv I M I M).symm (AlgHom.id ℝ C^∞⟮I, M; ℝ⟯) =
      ContMDiffMap.id := by
  rw [← compRightAlgHom_id (𝕜 := ℝ) (A := ℝ),
    sigmaCompactCompRightAlgHomEquiv_symm_compRightAlgHom]

/-- Contravariant functoriality of `ContMDiffMap.sigmaCompactCompRightAlgHomEquiv`. -/
theorem sigmaCompactCompRightAlgHomEquiv_comp (φ : C^∞⟮J, N; I, M⟯) (ψ : C^∞⟮K, P; J, N⟯) :
    sigmaCompactCompRightAlgHomEquiv K P I M (φ.comp ψ) =
      (compRightAlgHom ℝ ℝ ψ).comp (sigmaCompactCompRightAlgHomEquiv J N I M φ) := by
  rw [sigmaCompactCompRightAlgHomEquiv_apply, sigmaCompactCompRightAlgHomEquiv_apply,
    compRightAlgHom_comp]

/-- Contravariant functoriality of `(sigmaCompactCompRightAlgHomEquiv _ _ _ _).symm`. -/
theorem sigmaCompactCompRightAlgHomEquiv_symm_comp [FiniteDimensional ℝ E'] [IsManifold J ∞ N]
    [SigmaCompactSpace N] [T2Space N] (Φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] C^∞⟮J, N; ℝ⟯)
    (Ψ : C^∞⟮J, N; ℝ⟯ →ₐ[ℝ] C^∞⟮K, P; ℝ⟯) :
    (sigmaCompactCompRightAlgHomEquiv K P I M).symm (Ψ.comp Φ) =
      ((sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ).comp
        ((sigmaCompactCompRightAlgHomEquiv K P J N).symm Ψ) := by
  apply (sigmaCompactCompRightAlgHomEquiv K P I M).injective
  rw [Equiv.apply_symm_apply, sigmaCompactCompRightAlgHomEquiv_apply, compRightAlgHom_comp,
    compRightAlgHom_sigmaCompactCompRightAlgHomEquiv_symm,
    compRightAlgHom_sigmaCompactCompRightAlgHomEquiv_symm]

end MapReconstruction

/-! ### 4. Noncompact sigma-compact free maximal ideals with non-real residue fields -/

section SigmaCompactFreeMaximal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- On sigma-compact `M`, `C^∞⟮I, M; ℝ⟯ ⧸ 𝔪` admits no `ℝ`-algebra homomorphism to `ℝ` for any
free maximal ideal `𝔪`. -/
theorem isEmpty_quotient_algHom_of_forall_ne_smoothVanishingIdeal_of_sigmaCompact
    {𝔪 : Ideal C^∞⟮I, M; ℝ⟯} (h𝔪 : 𝔪.IsMaximal)
    (hne : ∀ x : M, 𝔪 ≠ TauCeti.smoothVanishingIdeal I x) :
    IsEmpty ((C^∞⟮I, M; ℝ⟯ ⧸ 𝔪) →ₐ[ℝ] ℝ) := ⟨fun ψ ↦ by
  let χ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ := ψ.comp (Ideal.Quotient.mkₐ ℝ 𝔪)
  let x : M := (sigmaCompactEvalAlgHomEquiv I M).symm χ
  have hle : 𝔪 ≤ TauCeti.smoothVanishingIdeal I x := fun f hf ↦ by
    rw [TauCeti.mem_smoothVanishingIdeal_iff, apply_sigmaCompactEvalAlgHomEquiv_symm]
    change ψ (Ideal.Quotient.mk 𝔪 f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  exact hne x (h𝔪.eq_of_le (TauCeti.instIsMaximalSmoothVanishingIdeal I x).ne_top hle)⟩

variable (I M) in
/-- On noncompact sigma-compact `M`, `C^∞⟮I, M; ℝ⟯` admits a free maximal ideal whose quotient
field has no `ℝ`-algebra homomorphism to `ℝ`. -/
theorem exists_isMaximal_ne_smoothVanishingIdeal_and_isEmpty_algHom_of_sigmaCompact
    [NoncompactSpace M] :
    ∃ 𝔪 : Ideal C^∞⟮I, M; ℝ⟯, 𝔪.IsMaximal ∧ (∀ x : M, 𝔪 ≠ TauCeti.smoothVanishingIdeal I x) ∧
      IsEmpty ((C^∞⟮I, M; ℝ⟯ ⧸ 𝔪) →ₐ[ℝ] ℝ) := by
  obtain ⟨𝔪, h𝔪, -, hfree⟩ :=
    TauCeti.exists_isMaximal_compactSupportIdeal_le_and_ne_smoothVanishingIdeal I M
  exact ⟨𝔪, h𝔪, hfree,
    isEmpty_quotient_algHom_of_forall_ne_smoothVanishingIdeal_of_sigmaCompact h𝔪 hfree⟩

end SigmaCompactFreeMaximal

end ContMDiffMap

/-! ### 5. Diffeomorphism reconstruction on sigma-compact manifolds -/

namespace Diffeomorph

open ContMDiffMap

section SigmaCompactDiffeomorph

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H'' P] [IsManifold K ∞ P] [SigmaCompactSpace P] [T2Space P]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [SigmaCompactSpace N] [T2Space N]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private theorem sigmaCompact_symm_left_inv
    (Φ : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    Function.LeftInverse
      ((sigmaCompactCompRightAlgHomEquiv I M J N).symm Φ.symm.toAlgHom)
      ((sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ.toAlgHom) := fun y ↦
  evalAlgHom_injective <| AlgHom.ext fun f ↦ by
    have h₂ := DFunLike.congr_fun
      (compRightAlgHom_sigmaCompactCompRightAlgHomEquiv_symm Φ.symm.toAlgHom) f
    have h₁ := DFunLike.congr_fun
      (compRightAlgHom_sigmaCompactCompRightAlgHomEquiv_symm Φ.toAlgHom) (Φ.symm f)
    rw [compRightAlgHom_apply] at h₁ h₂
    rw [evalAlgHom_apply, evalAlgHom_apply]
    exact (DFunLike.congr_fun h₂ _).trans
      ((DFunLike.congr_fun h₁ y).trans (congrArg (· y) (Φ.apply_symm_apply f)))

variable (J N I M) in
/-- Precomposition `φ ↦ Diffeomorph.compRightAlgEquiv ℝ ℝ φ` identifies smooth diffeomorphisms
`N ≃ₘ^∞⟮J, I⟯ M` between sigma-compact finite-dimensional Hausdorff smooth manifolds (without
compactness, and allowing boundary or corners) with `C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯`. -/
noncomputable def sigmaCompactCompRightAlgEquivEquiv :
    (N ≃ₘ^∞⟮J, I⟯ M) ≃ (C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) where
  toFun := compRightAlgEquiv ℝ ℝ
  invFun Φ :=
    { toFun := (sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ.toAlgHom
      invFun := (sigmaCompactCompRightAlgHomEquiv I M J N).symm Φ.symm.toAlgHom
      left_inv := sigmaCompact_symm_left_inv Φ
      right_inv := sigmaCompact_symm_left_inv Φ.symm
      contMDiff_toFun := ((sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ.toAlgHom).contMDiff
      contMDiff_invFun :=
        ((sigmaCompactCompRightAlgHomEquiv I M J N).symm Φ.symm.toAlgHom).contMDiff }
  left_inv φ := by
    have hφ : (compRightAlgEquiv ℝ ℝ φ).toAlgHom =
        sigmaCompactCompRightAlgHomEquiv J N I M φ.toContMDiffMap := by
      ext f y; simp
    ext y
    change (sigmaCompactCompRightAlgHomEquiv J N I M).symm
      (compRightAlgEquiv ℝ ℝ φ).toAlgHom y = φ y
    rw [hφ, Equiv.symm_apply_apply]; rfl
  right_inv Φ := AlgEquiv.ext fun f ↦ ContMDiffMap.ext fun y ↦ by
    rw [compRightAlgEquiv_apply]
    have h₁ := DFunLike.congr_fun
      (compRightAlgHom_sigmaCompactCompRightAlgHomEquiv_symm Φ.toAlgHom) f
    rw [compRightAlgHom_apply] at h₁
    exact DFunLike.congr_fun h₁ y

/-- Precomposition is bijective between diffeomorphisms `N ≃ₘ^∞⟮J, I⟯ M` and `ℝ`-algebra
isomorphisms `C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯` for sigma-compact smooth manifolds `M` and `N`. -/
theorem sigmaCompactCompRightAlgEquiv_bijective :
    Function.Bijective
      (compRightAlgEquiv ℝ ℝ : (N ≃ₘ^∞⟮J, I⟯ M) → C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  (sigmaCompactCompRightAlgEquivEquiv J N I M).bijective

/-- `Diffeomorph.sigmaCompactCompRightAlgEquivEquiv` acts by `Diffeomorph.compRightAlgEquiv`. -/
@[simp] theorem sigmaCompactCompRightAlgEquivEquiv_apply (φ : N ≃ₘ^∞⟮J, I⟯ M) :
    sigmaCompactCompRightAlgEquivEquiv J N I M φ = compRightAlgEquiv ℝ ℝ φ := (rfl)

/-- Underlying smooth map of `(Diffeomorph.sigmaCompactCompRightAlgEquivEquiv J N I M).symm Φ`. -/
@[simp] theorem toContMDiffMap_sigmaCompactCompRightAlgEquivEquiv_symm
    (Φ : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    ((sigmaCompactCompRightAlgEquivEquiv J N I M).symm Φ).toContMDiffMap =
      (sigmaCompactCompRightAlgHomEquiv J N I M).symm Φ.toAlgHom := (rfl)

/-- Inverting a reconstructed sigma-compact diffeomorphism corresponds to inverting `Φ`. -/
@[simp] theorem sigmaCompactCompRightAlgEquivEquiv_symm_symm
    (Φ : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    ((sigmaCompactCompRightAlgEquivEquiv J N I M).symm Φ).symm =
      (sigmaCompactCompRightAlgEquivEquiv I M J N).symm Φ.symm := (rfl)

/-- Precomposition along the diffeomorphism reconstructed from `Φ` recovers `Φ`. -/
@[simp] theorem compRightAlgEquiv_sigmaCompactCompRightAlgEquivEquiv_symm
    (Φ : C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :
    compRightAlgEquiv ℝ ℝ ((sigmaCompactCompRightAlgEquivEquiv J N I M).symm Φ) = Φ :=
  (sigmaCompactCompRightAlgEquivEquiv J N I M).apply_symm_apply Φ

/-- Reconstructing a sigma-compact diffeomorphism from its pullback isomorphism recovers `φ`. -/
@[simp] theorem sigmaCompactCompRightAlgEquivEquiv_symm_compRightAlgEquiv (φ : N ≃ₘ^∞⟮J, I⟯ M) :
    (sigmaCompactCompRightAlgEquivEquiv J N I M).symm (compRightAlgEquiv ℝ ℝ φ) = φ :=
  (sigmaCompactCompRightAlgEquivEquiv J N I M).symm_apply_apply φ

/-- `Diffeomorph.sigmaCompactCompRightAlgEquivEquiv` sends `Diffeomorph.refl` to `AlgEquiv.refl`. -/
theorem sigmaCompactCompRightAlgEquivEquiv_refl :
    sigmaCompactCompRightAlgEquivEquiv I M I M (Diffeomorph.refl I M ∞) = AlgEquiv.refl := by
  ext f z; simp

/-- `(sigmaCompactCompRightAlgEquivEquiv I M I M).symm` sends `AlgEquiv.refl` to `refl`. -/
@[simp] theorem sigmaCompactCompRightAlgEquivEquiv_symm_refl :
    (sigmaCompactCompRightAlgEquivEquiv I M I M).symm AlgEquiv.refl = Diffeomorph.refl I M ∞ := by
  rw [← sigmaCompactCompRightAlgEquivEquiv_refl, Equiv.symm_apply_apply]

/-- Contravariant functoriality of `sigmaCompactCompRightAlgEquivEquiv` under `trans`. -/
theorem sigmaCompactCompRightAlgEquivEquiv_trans (ψ : P ≃ₘ^∞⟮K, J⟯ N) (φ : N ≃ₘ^∞⟮J, I⟯ M) :
    sigmaCompactCompRightAlgEquivEquiv K P I M (ψ.trans φ) =
      (sigmaCompactCompRightAlgEquivEquiv J N I M φ).trans
        (sigmaCompactCompRightAlgEquivEquiv K P J N ψ) := by ext f z; simp

/-- Sigma-compact smooth manifolds `N` and `M` are diffeomorphic iff their `C^∞` algebras are
isomorphic. -/
theorem nonempty_sigmaCompact_diffeomorph_iff_nonempty_algEquiv :
    Nonempty (N ≃ₘ^∞⟮J, I⟯ M) ↔ Nonempty (C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] C^∞⟮J, N; ℝ⟯) :=
  (sigmaCompactCompRightAlgEquivEquiv J N I M).nonempty_congr

end SigmaCompactDiffeomorph

end Diffeomorph
