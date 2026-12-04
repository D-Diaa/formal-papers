module

public import PaperLib.Geometry.Symplectic.ProductFibration
public import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Inertia
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
public import TauCeti.Geometry.Symplectic.Liouville.Domain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Symplectic.Liouville.Symplectization
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Liouville Cobordisms, Weinstein Morse Index Bounds, and Lefschetz Connections

This module develops exact Liouville cobordisms, Weinstein domains and cobordisms together with
Weinstein's middle-dimensional Morse index bound, and symplectic horizontal connections on
symplectic Lefschetz fibrations under standard Lean axioms:

1. **Liouville cobordisms and symplectization collars**: `Symplectic.IsLiouvilleCobordism` models
   compact exact cobordisms $(W, \sigma, \alpha)$ between disjoint closed boundary components
   $\partial_- W, \partial_+ W$, proving the two-way equivalence with `TauCeti.IsLiouvilleDomain`
   at $\partial_- W = \emptyset$ and instantiating symplectization collars $[a, b] \times Y$.
2. **Weinstein's isotropic stable subspace theorem and Morse index bound**: for a linear
   Liouville operator $A$ satisfying $\omega_0(Au, v) + \omega_0(u, Av) = \omega_0(u, v)$,
   `A.stableSubspace` is $\omega_0$-isotropic of dimension at most $\frac{1}{2}\dim V$; combined
   with Lyapunov inertia this yields $\mathrm{ind}_p(\varphi) = \dim W^s(A_p) \le n$ on
   $2n$-dimensional Weinstein cobordisms and domains, instantiated on the $2n$-dimensional
   Weinstein $k$-handle ($0 \le k \le n$) and compact unit ball.
3. **Symplectic Lefschetz fibrations**: `Symplectic.IsSymplecticLefschetzFibrationOn` equips
   regular points of $p \colon M \to \mathbb{C}$ with the symplectic horizontal complement
   $(\ker dp_x)^{\sigma_x}$ and lift $\mathbb{C} \simeq_{\mathbb{R}} (\ker dp_x)^{\sigma_x}$,
   instantiated on `TauCeti.productFibration` on $\mathbb{C}^n$ (and $\mathbb{C}^2$).

## Main declarations

- `Symplectic.IsLiouvilleCobordism`, `Symplectic.IsLiouvilleCobordism.isLiouvilleDomain`,
  `Symplectic.isLiouvilleCobordism_empty_iff`,
  `Symplectic.isLiouvilleCobordism_symplectization_Icc`.
- `Symplectic.symplecticForm_exp_smul_eq`, `Symplectic.isIsotropic_stableSubspace_of_liouville`,
  `Symplectic.IsGradientLikeLiouville`, `Symplectic.IsWeinsteinCobordism`,
  `Symplectic.IsWeinsteinDomain`,
  `Symplectic.IsWeinsteinCobordism.manifoldMorseIndex_le_half_dim`,
  `Symplectic.IsWeinsteinDomain.manifoldMorseIndex_le_half_dim`.
- `Symplectic.weinsteinHandleField`, `Symplectic.weinsteinHandleLyapunov`,
  `Symplectic.weinsteinHandleCore`, `Symplectic.weinsteinHandleCocore`,
  `Symplectic.morseIndex_weinsteinHandleLyapunov_zero`,
  `Symplectic.isWeinsteinDomain_weinsteinUnitBall`.
- `Symplectic.verticalSubspace`, `Symplectic.horizontalSubspace`,
  `Symplectic.IsSymplecticLefschetzFibrationOn`,
  `Symplectic.IsSymplecticLefschetzFibrationOn.horizontalLiftEquiv`,
  `Symplectic.isSymplecticLefschetzFibrationOn_productFibration`,
  `Symplectic.horizontalLiftEquiv_productFibration_eq`.

## References

* A. Weinstein, *Contact surgery and symplectic handlebodies*, Hokkaido Math. J. **20** (1991),
  241–251.
* S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*, J. Differential Geom. **53**
  (1999), 205–236.
* K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*, Amer. Math. Soc., 2012.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Module NormedSpace Set TauCeti TopologicalSpace
open Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Symplectic

/-! ### 1. Liouville cobordisms and symplectization collars -/

section LiouvilleCobordism

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A compact subset $W \subseteq M$ is a **Liouville cobordism** from $\partial_- W$ to
$\partial_+ W$ for $(\sigma, \alpha)$ if $d\alpha = \sigma$ is symplectic, $W \subseteq
\mathrm{int}(M)$ is compact with $\partial W = \partial_- W \sqcup \partial_+ W$, and the smooth
Liouville field $Z$ ($\iota_Z \sigma = \alpha$) enters $W$ transversely across $\partial_- W$ and
exits $W$ transversely across $\partial_+ W$ via local defining functions. -/
structure IsLiouvilleCobordism (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1)
    (W bdryMinus bdryPlus : Set M) : Prop where
  /-- Fiberwise nondegeneracy of the two-form `σ`. -/
  isNondegenerate : σ.IsNondegenerate
  /-- Exactness `dα = σ`. -/
  mextDeriv_eq : mextDeriv α.1 = σ.1
  /-- Compactness of `W`. -/
  isCompact : IsCompact W
  /-- Containment of `W` in the manifold interior. -/
  subset_interior : W ⊆ I.interior M
  /-- Closedness of the incoming boundary `bdryMinus`. -/
  isClosed_bdryMinus : IsClosed bdryMinus
  /-- Closedness of the outgoing boundary `bdryPlus`. -/
  isClosed_bdryPlus : IsClosed bdryPlus
  /-- Disjointness of `bdryMinus` and `bdryPlus`. -/
  disjoint_bdry : Disjoint bdryMinus bdryPlus
  /-- Decomposition of `frontier W` into `bdryMinus ∪ bdryPlus`. -/
  frontier_eq : frontier W = bdryMinus ∪ bdryPlus
  /-- Smooth Liouville field `Z` (`ι_Z σ = α`) with inward/outward local defining functions. -/
  exists_liouville_collar :
    ∃ Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
        (∃ (U_m : Set M) (f_m : M → ℝ) (c_m : ℝ), IsOpen U_m ∧ bdryMinus ⊆ U_m ∧
          ContinuousOn f_m U_m ∧ W ∩ U_m = {x ∈ U_m | c_m ≤ f_m x} ∧
          bdryMinus = {x ∈ U_m | f_m x = c_m} ∧
          ∀ x ∈ bdryMinus, ContMDiffAt I 𝓘(ℝ) ∞ f_m x ∧ 0 < mvfderiv I f_m x (Z x)) ∧
        (∃ (U_p : Set M) (f_p : M → ℝ) (c_p : ℝ), IsOpen U_p ∧ bdryPlus ⊆ U_p ∧
          ContinuousOn f_p U_p ∧ W ∩ U_p = {x ∈ U_p | f_p x ≤ c_p} ∧
          bdryPlus = {x ∈ U_p | f_p x = c_p} ∧
          ∀ x ∈ bdryPlus, ContMDiffAt I 𝓘(ℝ) ∞ f_p x ∧ 0 < mvfderiv I f_p x (Z x))

/-- Equivalence characterization of `Symplectic.IsLiouvilleCobordism`. -/
@[simp, grind =]
theorem isLiouvilleCobordism_iff {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
    {W bdryMinus bdryPlus : Set M} :
    IsLiouvilleCobordism σ α W bdryMinus bdryPlus ↔
      σ.IsNondegenerate ∧ mextDeriv α.1 = σ.1 ∧ IsCompact W ∧ W ⊆ I.interior M ∧
      IsClosed bdryMinus ∧ IsClosed bdryPlus ∧ Disjoint bdryMinus bdryPlus ∧
      frontier W = bdryMinus ∪ bdryPlus ∧
      ∃ Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (T% Z) ∧ RoughForm.interior Z σ.1 = α.1 ∧
          (∃ (U_m : Set M) (f_m : M → ℝ) (c_m : ℝ), IsOpen U_m ∧ bdryMinus ⊆ U_m ∧
            ContinuousOn f_m U_m ∧ W ∩ U_m = {x ∈ U_m | c_m ≤ f_m x} ∧
            bdryMinus = {x ∈ U_m | f_m x = c_m} ∧
            ∀ x ∈ bdryMinus, ContMDiffAt I 𝓘(ℝ) ∞ f_m x ∧ 0 < mvfderiv I f_m x (Z x)) ∧
          (∃ (U_p : Set M) (f_p : M → ℝ) (c_p : ℝ), IsOpen U_p ∧ bdryPlus ⊆ U_p ∧
            ContinuousOn f_p U_p ∧ W ∩ U_p = {x ∈ U_p | f_p x ≤ c_p} ∧
            bdryPlus = {x ∈ U_p | f_p x = c_p} ∧
            ∀ x ∈ bdryPlus, ContMDiffAt I 𝓘(ℝ) ∞ f_p x ∧ 0 < mvfderiv I f_p x (Z x)) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

namespace IsLiouvilleCobordism

/-- The ambient two-form of a Liouville cobordism is symplectic. -/
theorem isSymplectic {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
    {W bdryMinus bdryPlus : Set M} (h : IsLiouvilleCobordism σ α W bdryMinus bdryPlus) :
    σ.IsSymplectic where
  isClosed := by rw [SmoothForm.isClosed_def, ← h.mextDeriv_eq, SmoothForm.mextDeriv_mextDeriv]
  isNondegenerate := h.isNondegenerate

/-- Any vector field `Z` satisfying `ι_Z σ = α` on a Liouville cobordism is smooth. -/
theorem contMDiff_of_interior_eq {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
    {W bdryMinus bdryPlus : Set M} {Z : (x : M) → TangentSpace I x}
    (h : IsLiouvilleCobordism σ α W bdryMinus bdryPlus) (hZ : RoughForm.interior Z σ.1 = α.1) :
    ContMDiff I I.tangent ∞ (T% Z) := by
  obtain ⟨Z', hZ's, hZ', -⟩ := h.exists_liouville_collar
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]

/-- Any vector field `Z` satisfying `ι_Z σ = α` on a Liouville cobordism satisfies `L_Z σ = σ`. -/
theorem isLiouvilleVectorField {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
    {W bdryMinus bdryPlus : Set M} {Z : (x : M) → TangentSpace I x}
    (h : IsLiouvilleCobordism σ α W bdryMinus bdryPlus) (hZ : RoughForm.interior Z σ.1 = α.1) :
    IsLiouvilleVectorField σ.1 Z := by
  have h1 := isLiouvilleVectorField_mextDeriv_of_interior_eq (α.isSmoothForm.of_le (by simp))
    ((h.contMDiff_of_interior_eq hZ).mdifferentiable (by simp)) (by rw [h.mextDeriv_eq, hZ])
  rwa [h.mextDeriv_eq] at h1

/-- Every Liouville cobordism with empty concave boundary (`bdryMinus = ∅`) on a Hausdorff
finite-dimensional manifold is a `TauCeti.IsLiouvilleDomain`. -/
theorem isLiouvilleDomain [FiniteDimensional ℝ E] [T2Space M]
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W bdryPlus : Set M}
    (h : IsLiouvilleCobordism σ α W ∅ bdryPlus) :
    IsLiouvilleDomain σ α W where
  isNondegenerate := h.isNondegenerate
  mextDeriv_eq := h.mextDeriv_eq
  isCompact := h.isCompact
  subset_interior := h.subset_interior
  exists_liouville_outward := by
    classical
    obtain ⟨Z, hZs, hZα, -, U_p, f_p, c_p, hU_open, hbdry_U, hf_cont, hWU, hbdry_f, hf_sm⟩ :=
      h.exists_liouville_collar
    have hW_closed : IsClosed W := h.isCompact.isClosed
    have hbdry_eq : bdryPlus = frontier W := by simpa using h.frontier_eq.symm
    have hbdry_compact : IsCompact bdryPlus := h.isCompact.of_isClosed_subset
      h.isClosed_bdryPlus (hbdry_eq ▸ frontier_subset_iff_isClosed.mpr hW_closed)
    choose ρ hρ using fun x : bdryPlus ↦
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x : M)).mem_iff.mp
        (hU_open.mem_nhds (hbdry_U x.2))
    obtain ⟨t, ht⟩ := hbdry_compact.elim_nhds_subcover'
      (fun x hx ↦ interior {y | ρ ⟨x, hx⟩ y = 1})
      fun x hx ↦ interior_mem_nhds.mpr (ρ ⟨x, hx⟩).eventuallyEq_one
    let η : M → ℝ := fun y ↦ Real.smoothTransition (∑ i ∈ t, ρ i y)
    have hη_sm : ContMDiff I 𝓘(ℝ) ∞ η :=
      Real.smoothTransition.contDiff.contMDiff.comp (ContMDiff.sum fun i _ ↦ (ρ i).contMDiff)
    have hη_nonneg (y : M) : 0 ≤ η y := Real.smoothTransition.nonneg _
    have hη_le_one (y : M) : η y ≤ 1 := Real.smoothTransition.le_one _
    let V : Set M := ⋃ i ∈ t, interior {y | ρ i y = 1}
    have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_interior
    have hη_one {y : M} (hy : y ∈ V) : η y = 1 := by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      have hle := Finset.single_le_sum (fun j _ ↦ (ρ j).nonneg) hi (f := fun j ↦ ρ j y)
      have hiy : ρ i y = 1 := interior_subset hyi
      exact Real.smoothTransition.one_of_one_le (by linarith)
    let T : Set M := ⋃ i ∈ t, tsupport (ρ i)
    have hT_closed : IsClosed T := t.finite_toSet.isClosed_biUnion fun i _ ↦ isClosed_tsupport _
    have hT_sub : T ⊆ U_p := iUnion₂_subset fun i _ ↦ (hρ i).2
    have hη_zero {y : M} (hy : y ∉ T) : η y = 0 := by
      have h0 : (∑ i ∈ t, ρ i y) = 0 := Finset.sum_eq_zero fun i hi ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hy (mem_iUnion₂.mpr ⟨i, hi, hm⟩)
      simp [η, h0]
    let g₁ : M → ℝ := fun y ↦ η y * (f_p y - c_p)
    let g₂ : M → ℝ := fun y ↦ (1 - η y) * (if y ∈ W then -1 else 1)
    let g : M → ℝ := fun y ↦ g₁ y + g₂ y
    have hg₁_cont : Continuous g₁ := continuous_iff_continuousAt.mpr fun y ↦ by
      by_cases hy : y ∈ U_p
      · exact hη_sm.continuous.continuousAt.mul
          ((hf_cont.continuousAt (hU_open.mem_nhds hy)).sub continuousAt_const)
      · have hev : g₁ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem
          (hT_closed.isOpen_compl.mem_nhds fun hT ↦ hy (hT_sub hT))
          fun z hz ↦ by simp [g₁, hη_zero hz]
        exact continuousAt_const.congr hev.symm
    have hg₂_cont : Continuous g₂ := continuous_iff_continuousAt.mpr fun y ↦ by
      by_cases hyV : y ∈ V
      · have hev : g₂ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (hV_open.mem_nhds hyV) fun z hz ↦ by simp [g₂, hη_one hz]
        exact continuousAt_const.congr hev.symm
      · have hyfr : y ∉ frontier W := fun hfr ↦ hyV (ht (hbdry_eq.symm ▸ hfr))
        by_cases hyW : y ∈ W
        · have hyi : y ∈ interior W := by by_contra hni; exact hyfr ⟨subset_closure hyW, hni⟩
          have hev : g₂ =ᶠ[𝓝 y] fun z ↦ (1 - η z) * (-1) :=
            Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hyi) fun z hz ↦ by
              simp [g₂, interior_subset hz]
          exact ((continuousAt_const.sub hη_sm.continuous.continuousAt).mul
            continuousAt_const).congr hev.symm
        · have hev : g₂ =ᶠ[𝓝 y] fun z ↦ (1 - η z) * 1 :=
            Filter.eventuallyEq_of_mem (hW_closed.isOpen_compl.mem_nhds hyW) fun z hz ↦ by
              simp [g₂, show z ∉ W from hz]
          exact ((continuousAt_const.sub hη_sm.continuous.continuousAt).mul
            continuousAt_const).congr hev.symm
    have hg_zero {y : M} (hy : y ∈ bdryPlus) : g y = 0 := by
      simp [g, g₁, g₂, hη_one (ht hy), (Set.ext_iff.mp hbdry_f y |>.mp hy).2]
    have hg_neg {y : M} (hyW : y ∈ W) (hyB : y ∉ bdryPlus) : g y < 0 := by
      by_cases hyU : y ∈ U_p
      · have hle : f_p y ≤ c_p := ((Set.ext_iff.mp hWU y).mp ⟨hyW, hyU⟩).2
        have hne : f_p y ≠ c_p := fun heq ↦ hyB ((Set.ext_iff.mp hbdry_f y).mpr ⟨hyU, heq⟩)
        rcases (hη_nonneg y).eq_or_lt with h0 | hpos
        · simp [g, g₁, g₂, ← h0, hyW]
        · have ht1 : η y * (f_p y - c_p) < 0 :=
            mul_neg_of_pos_of_neg hpos (sub_neg.mpr (lt_of_le_of_ne hle hne))
          have ht2 : (1 - η y) * (-1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hη_le_one y)) (by norm_num)
          simpa [g, g₁, g₂, hyW] using add_lt_of_lt_of_nonpos ht1 ht2
      · simp [g, g₁, g₂, hη_zero fun hT ↦ hyU (hT_sub hT), hyW]
    have hg_pos {y : M} (hyW : y ∉ W) : 0 < g y := by
      by_cases hyU : y ∈ U_p
      · have hgt : c_p < f_p y := by
          by_contra hle; exact hyW ((Set.ext_iff.mp hWU y).mpr ⟨hyU, not_lt.mp hle⟩).1
        rcases (hη_nonneg y).eq_or_lt with h0 | hpos
        · simp [g, g₁, g₂, ← h0, hyW]
        · simpa [g, g₁, g₂, hyW] using add_pos_of_pos_of_nonneg
            (mul_pos hpos (sub_pos.mpr hgt)) (by linarith [hη_le_one y] : 0 ≤ (1 - η y) * 1)
      · simp [g, g₁, g₂, hη_zero fun hT ↦ hyU (hT_sub hT), hyW]
    refine ⟨Z, hZs, hZα, g, 0, hg₁_cont.add hg₂_cont, ?_, fun y hy0 ↦ ?_⟩
    · ext y; simp only [mem_ofPred_eq]
      refine ⟨fun hyW ↦ ?_, fun hle ↦ by by_contra hyW; linarith [hg_pos hyW]⟩
      by_cases hyB : y ∈ bdryPlus
      · exact (hg_zero hyB).le
      · exact (hg_neg hyW hyB).le
    · have hyB : y ∈ bdryPlus := by
        by_contra hnb
        by_cases hyW : y ∈ W
        · exact (hg_neg hyW hnb).ne hy0
        · exact (hg_pos hyW).ne' hy0
      have hev : g =ᶠ[𝓝 y] fun z ↦ f_p z - c_p := by
        filter_upwards [hV_open.mem_nhds (ht hyB)] with z hz; simp [g, g₁, g₂, hη_one hz]
      obtain ⟨hfs, hfp⟩ := hf_sm y hyB
      refine ⟨(hfs.sub contMDiffAt_const).congr_of_eventuallyEq hev, ?_⟩
      have hsc := TauCeti.mvfderiv_scalar_comp (φ := fun t : ℝ ↦ t - c_p)
        (hfs.mdifferentiableAt (by simp))
        ((hasDerivAt_id (f_p y)).sub_const c_p).differentiableAt
      have hsub : mvfderiv I (fun z ↦ f_p z - c_p) y (Z y) = mvfderiv I f_p y (Z y) := by
        simpa [Function.comp_def, ((hasDerivAt_id (f_p y)).sub_const c_p).deriv] using
          congrArg (fun L ↦ L (Z y)) hsc
      rwa [hev.mvfderiv_eq, hsub]

end IsLiouvilleCobordism

/-- Every `TauCeti.IsLiouvilleDomain` on a boundaryless manifold is a Liouville cobordism with
empty concave boundary `∅` and convex boundary `frontier W`. -/
theorem isLiouvilleCobordism_of_isLiouvilleDomain [I.Boundaryless]
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
    (h : IsLiouvilleDomain σ α W) :
    IsLiouvilleCobordism σ α W ∅ (frontier W) where
  isNondegenerate := h.isNondegenerate
  mextDeriv_eq := h.mextDeriv_eq
  isCompact := h.isCompact
  subset_interior := h.subset_interior
  isClosed_bdryMinus := isClosed_empty
  isClosed_bdryPlus := isClosed_frontier
  disjoint_bdry := disjoint_bot_left
  frontier_eq := (empty_union (frontier W)).symm
  exists_liouville_collar := by
    obtain ⟨Z, hZs, hZα, f, c, hfc, hW, hf⟩ := h.exists_liouville_outward
    have hfr : frontier W = {x | f x = c} :=
      hW ▸ frontier_setOf_le_eq_of_mvfderiv_pos hfc fun x hx ↦ (hf x hx).2
    refine ⟨Z, hZs, hZα,
      ⟨∅, 0, 0, isOpen_empty, Subset.rfl, continuousOn_empty _, by simp, by simp,
        fun _ hx ↦ hx.elim⟩,
      ⟨univ, f, c, isOpen_univ, subset_univ _, hfc.continuousOn, by simp [hW], by simp [hfr],
        fun x hx ↦ by rw [hfr] at hx; exact hf x hx⟩⟩

/-- **Two-way equivalence between Liouville domains and empty-input Liouville cobordisms.** -/
theorem isLiouvilleCobordism_empty_iff [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M]
    {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} :
    IsLiouvilleCobordism σ α W ∅ (frontier W) ↔ IsLiouvilleDomain σ α W :=
  ⟨IsLiouvilleCobordism.isLiouvilleDomain, isLiouvilleCobordism_of_isLiouvilleDomain⟩

/-- **Symplectization collar Liouville cobordism.** For any compact boundaryless contact manifold
$(Y, \alpha)$ and $a < b$, $[a, b] \times Y \subseteq \mathbb{R} \times Y$ is a Liouville
cobordism from $\{a\} \times Y$ to $\{b\} \times Y$. -/
theorem isLiouvilleCobordism_symplectization_Icc
    {E_Y H_Y Y : Type*} [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [TopologicalSpace H_Y]
    {J : ModelWithCorners ℝ E_Y H_Y} [J.Boundaryless]
    [TopologicalSpace Y] [ChartedSpace H_Y Y] [IsManifold J ∞ Y] [CompactSpace Y]
    {α : SmoothForm J Y ℝ 1} (hα : α.IsContactForm) {a b : ℝ} (hab : a < b) :
    IsLiouvilleCobordism (mextDerivₗ (𝓘(ℝ).prod J) 1 α.symplectization) α.symplectization
      (Icc a b ×ˢ (univ : Set Y)) ({a} ×ˢ (univ : Set Y)) ({b} ×ˢ (univ : Set Y)) where
  isNondegenerate := SmoothForm.isNondegenerate_mextDerivₗ_symplectization_iff.mpr hα
  mextDeriv_eq := (mextDerivₗ_apply (𝓘(ℝ).prod J) 1 α.symplectization).symm
  isCompact := isCompact_Icc.prod isCompact_univ
  subset_interior := by rw [ModelWithCorners.interior_eq_univ]; exact subset_univ _
  isClosed_bdryMinus := isClosed_singleton.prod isClosed_univ
  isClosed_bdryPlus := isClosed_singleton.prod isClosed_univ
  disjoint_bdry := Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨h1, _⟩ ⟨h2, _⟩ ↦
    hab.ne ((mem_singleton_iff.mp h1).symm.trans (mem_singleton_iff.mp h2))
  frontier_eq := by ext ⟨t, y⟩; rw [frontier_prod_univ_eq, frontier_Icc hab.le]; simp
  exists_liouville_collar := by
    let Z : (p : ℝ × Y) → TangentSpace (𝓘(ℝ).prod J) p :=
      Manifold.prodVectorField (constVectorField (1 : ℝ)) (0 : (y : Y) → TangentSpace J y)
    have hZs : ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent ∞ (T% Z) :=
      Manifold.contMDiff_prodVectorField (contMDiff_constVectorField 1)
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace J))
    have hZα : RoughForm.interior Z (mextDerivₗ (𝓘(ℝ).prod J) 1 α.symplectization).1 =
        α.symplectization.1 := by
      rw [mextDerivₗ_apply]; exact SmoothForm.interior_mextDeriv_symplectization α
    have hmv (p : ℝ × Y) : mvfderiv (𝓘(ℝ).prod J) Prod.fst p (Z p) = 1 := by
      have h1 : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
          (Manifold.tangentSpaceProdEquiv p (Z p)).1 = 1 := by
        rw [Manifold.tangentSpaceProdEquiv_prodVectorField, constVectorField_apply,
          ContinuousLinearEquiv.apply_symm_apply]
      rw [← h1, Manifold.tangentSpaceProdEquiv_apply]
      simpa [id_eq] using (hasDerivAt_id p.1).mvfderiv_comp_fst_apply (J := J) (p := p) (Z p)
    refine ⟨Z, hZs, hZα, ?_, ?_⟩
    · refine ⟨Iio b ×ˢ univ, Prod.fst, a, isOpen_Iio.prod isOpen_univ, ?_,
        continuous_fst.continuousOn, ?_, ?_, fun p _ ↦ ⟨contMDiffAt_fst, by simp [hmv]⟩⟩
      · rintro ⟨t, y⟩ ⟨ht, hy⟩; exact ⟨(mem_singleton_iff.mp ht) ▸ hab, hy⟩
      · ext ⟨t, y⟩
        simp only [mem_inter_iff, mem_prod, mem_Icc, mem_univ, and_true, mem_Iio, mem_ofPred_eq]
        exact ⟨fun ⟨⟨ha, _⟩, hb⟩ ↦ ⟨hb, ha⟩, fun ⟨hb, ha⟩ ↦ ⟨⟨ha, hb.le⟩, hb⟩⟩
      · ext ⟨t, y⟩
        simp only [mem_prod, mem_singleton_iff, mem_univ, and_true, mem_Iio, mem_ofPred_eq]
        exact ⟨fun ht ↦ ⟨ht ▸ hab, ht⟩, fun ⟨_, ht⟩ ↦ ht⟩
    · refine ⟨Ioi a ×ˢ univ, Prod.fst, b, isOpen_Ioi.prod isOpen_univ, ?_,
        continuous_fst.continuousOn, ?_, ?_, fun p _ ↦ ⟨contMDiffAt_fst, by simp [hmv]⟩⟩
      · rintro ⟨t, y⟩ ⟨ht, hy⟩; exact ⟨(mem_singleton_iff.mp ht) ▸ hab, hy⟩
      · ext ⟨t, y⟩
        simp only [mem_inter_iff, mem_prod, mem_Icc, mem_univ, and_true, mem_Ioi, mem_ofPred_eq]
        exact ⟨fun ⟨⟨_, hb⟩, ha⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨⟨ha.le, hb⟩, ha⟩⟩
      · ext ⟨t, y⟩
        simp only [mem_prod, mem_singleton_iff, mem_univ, and_true, mem_Ioi, mem_ofPred_eq]
        exact ⟨fun ht ↦ ⟨ht ▸ hab, ht⟩, fun ⟨_, ht⟩ ↦ ht⟩

end LiouvilleCobordism

/-! ### 2. Weinstein domains/cobordisms and the middle-dimensional Morse index bound -/

section WeinsteinMorseBound

/-- **Exponential dilation of a symplectic form along a linear Liouville operator.** -/
theorem symplecticForm_exp_smul_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {A : V →L[ℝ] V}
    (hA : ∀ u v, ω₀ (A u) v + ω₀ u (A v) = ω₀ u v) (t : ℝ) (u v : V) :
    ω₀ (exp (t • A) u) (exp (t • A) v) = Real.exp t * ω₀ u v := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := ω₀.toBilinForm.toContinuousBilinearMap
  let f : ℝ → ℝ := fun s ↦ B (exp (s • A) u) (exp (s • A) v)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * f s
  have hf_deriv (s : ℝ) : HasDerivAt f (f s) s := by
    have hu : HasDerivAt (fun r : ℝ ↦ exp (r • A) u) (A (exp (s • A) u)) s := by
      simpa using (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s u)
    have hv : HasDerivAt (fun r : ℝ ↦ exp (r • A) v) (A (exp (s • A) v)) s := by
      simpa using (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s v)
    refine ((B.hasFDerivAt.comp_hasDerivAt s hu).clm_apply hv).congr_deriv ?_
    change ω₀ (A (exp (s • A) u)) (exp (s • A) v) + ω₀ (exp (s • A) u) (A (exp (s • A) v)) =
      ω₀ (exp (s • A) u) (exp (s • A) v)
    exact hA _ _
  have hg_deriv (s : ℝ) : HasDerivAt g 0 s := by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    exact (hexp.mul (hf_deriv s)).congr_deriv (by ring)
  have hg_const : g t = g 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t 0
  have hgt : Real.exp (-t) * ω₀ (exp (t • A) u) (exp (t • A) v) = ω₀ u v := by
    simpa [g, f, B, exp_zero] using hg_const
  calc ω₀ (exp (t • A) u) (exp (t • A) v)
      = Real.exp t * (Real.exp (-t) * ω₀ (exp (t • A) u) (exp (t • A) v)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp t * ω₀ u v := by rw [hgt]

/-- **Weinstein's Isotropic Stable Subspace Theorem.** For any continuous linear operator $A$ on
$(V, \omega_0)$ satisfying $\omega_0(Au, v) + \omega_0(u, Av) = \omega_0(u, v)$,
`A.stableSubspace` is $\omega_0$-isotropic. -/
theorem isIsotropic_stableSubspace_of_liouville {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {A : V →L[ℝ] V}
    (hA : ∀ u v, ω₀ (A u) v + ω₀ u (A v) = ω₀ u v) :
    ω₀.IsIsotropic A.stableSubspace := by
  rw [SymplecticForm.isIsotropic_iff]
  intro u hu v hv
  rw [ContinuousLinearMap.mem_stableSubspace] at hu hv
  let B : V →L[ℝ] V →L[ℝ] ℝ := ω₀.toBilinForm.toContinuousBilinearMap
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * B (exp (t • A) u) (exp (t • A) v)
  have hg_eq (t : ℝ) : g t = ω₀ u v := by
    simp only [g, B, LinearMap.toContinuousBilinearMap_apply, symplecticForm_exp_smul_eq ω₀ hA]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hB0 : Tendsto (fun t : ℝ ↦ B (exp (t • A) u) (exp (t • A) v)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (B.isBoundedBilinearMap.continuous.tendsto (0, 0)).comp (hu.prodMk_nhds hv)
  have hlim : Tendsto g atTop (𝓝 0) := by simpa using hexp0.mul hB0
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ (hg_eq t).symm)) hlim

/-- Twice the dimension of `A.stableSubspace` is at most $\dim_{\mathbb{R}} V$. -/
theorem two_mul_finrank_stableSubspace_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {A : V →L[ℝ] V}
    (hA : ∀ u v, ω₀ (A u) v + ω₀ u (A v) = ω₀ u v) :
    2 * Module.finrank ℝ A.stableSubspace ≤ Module.finrank ℝ V :=
  (isIsotropic_stableSubspace_of_liouville ω₀ hA).two_mul_finrank_le

/-- On a $2n$-dimensional symplectic vector space, `A.stableSubspace` has dimension at most $n$. -/
theorem finrank_stableSubspace_le_of_eq_two_mul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω₀ : SymplecticForm V) {A : V →L[ℝ] V}
    (hA : ∀ u v, ω₀ (A u) v + ω₀ u (A v) = ω₀ u v) {n : ℕ}
    (hdim : Module.finrank ℝ V = 2 * n) :
    Module.finrank ℝ A.stableSubspace ≤ n := by
  have h := two_mul_finrank_stableSubspace_le ω₀ hA
  omega

section ManifoldLinearization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Preferred-chart linearization $A_p \colon E \to_L E$ of a vector field $Z$ at $p \in M$. -/
def linearizedVectorField (I : ModelWithCorners ℝ E H) (Z : (x : M) → TangentSpace I x)
    (p : M) : E →L[ℝ] E :=
  fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Z) (extChartAt I p p)

/-- Unfolding formula for `Symplectic.linearizedVectorField`. -/
theorem linearizedVectorField_def (I : ModelWithCorners ℝ E H)
    (Z : (x : M) → TangentSpace I x) (p : M) :
    linearizedVectorField I Z p =
      fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Z) (extChartAt I p p) := by
  rfl

/-- Over a normed vector space with its self-model, `linearizedVectorField` reduces to `fderiv`. -/
@[simp, grind =]
theorem linearizedVectorField_modelSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Z : V → V) (p : V) :
    linearizedVectorField 𝓘(ℝ, V) Z p = fderiv ℝ Z p := by
  refine (linearizedVectorField_def 𝓘(ℝ, V) (Z : (x : V) → TangentSpace 𝓘(ℝ, V) x) p).trans ?_
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  have hpull : VectorField.mpullback 𝓘(ℝ, V) 𝓘(ℝ, V) id (Z : (x : V) → TangentSpace 𝓘(ℝ, V) x) =
      Z := VectorField.mpullback_id
  rw [hpull]

/-- Preferred-chart Hessian bilinear form $H_p \colon E \times E \to \mathbb{R}$ of $\varphi$. -/
def chartHessianBilin (I : ModelWithCorners ℝ E H) (φ : M → ℝ) (p : M) :
    LinearMap.BilinForm ℝ E :=
  (fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt I p).symm)) (extChartAt I p p)).toBilinForm

/-- Unfolding formula for `Symplectic.chartHessianBilin`. -/
theorem chartHessianBilin_def (I : ModelWithCorners ℝ E H) (φ : M → ℝ) (p : M) :
    chartHessianBilin I φ p =
      (fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt I p).symm)) (extChartAt I p p)).toBilinForm := by
  rfl

/-- Pointwise evaluation of `Symplectic.chartHessianBilin`. -/
@[simp, grind =]
theorem chartHessianBilin_apply (I : ModelWithCorners ℝ E H) (φ : M → ℝ) (p : M) (u v : E) :
    chartHessianBilin I φ p u v =
      fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt I p).symm)) (extChartAt I p p) u v := by
  rfl

/-- Over a normed vector space with its self-model, `chartHessianBilin` is the second `fderiv`. -/
@[simp]
theorem chartHessianBilin_modelSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : V → ℝ) (p : V) :
    chartHessianBilin 𝓘(ℝ, V) φ p = (fderiv ℝ (fderiv ℝ φ) p).toBilinForm := by
  rw [chartHessianBilin_def]; simp

/-- The quadratic form of `chartHessianBilin` is `TauCeti.hessianQuadraticForm` in the chart. -/
theorem toQuadraticMap_chartHessianBilin (I : ModelWithCorners ℝ E H) (φ : M → ℝ) (p : M) :
    (chartHessianBilin I φ p).toQuadraticMap =
      hessianQuadraticForm (φ ∘ (extChartAt I p).symm) (extChartAt I p p) := by
  rw [chartHessianBilin_def, hessianQuadraticForm_def]

/-- **Liouville derivation identity at a zero of a Liouville vector field.** -/
theorem liouville_derivation_at_zero {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I 1 M] {η : RoughForm I M ℝ 2} {Z : (x : M) → TangentSpace I x}
    (hZ : IsLiouvilleVectorField η Z) {p : M} (hp : Z p = 0) (u v : E) :
    η p ![linearizedVectorField I Z p u, v] + η p ![u, linearizedVectorField I Z p v] =
      η p ![u, v] := by
  have hlie : mlieDerivForm Z η p ![u, v] = η p ![u, v] := by
    rw [isLiouvilleVectorField_iff.mp hZ]
  rw [mlieDerivForm_def, I.range_eq_univ, VectorField.mpullbackWithin_univ] at hlie
  let V : E → E := fun x ↦ VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Z x
  change lieDerivFormWithin V (η.inChartAt p) univ (extChartAt I p p) ![u, v] = η p ![u, v] at hlie
  rw [lieDerivFormWithin_univ, lieDerivForm_apply] at hlie
  have hZ0 : V (extChartAt I p p) = 0 := by
    have hself := VectorField.mpullbackWithin_extChartAt_symm_self (I := I) Z p
    rwa [I.range_eq_univ, VectorField.mpullbackWithin_univ, hp] at hself
  rw [hZ0, ContinuousLinearMap.map_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_add,
    RoughForm.inChartAt_extChartAt_self, Fin.sum_univ_two] at hlie
  have hfderiv : fderiv ℝ V (extChartAt I p p) = linearizedVectorField I Z p := rfl
  rw [hfderiv] at hlie
  have h0 : Function.update ![u, v] 0 (linearizedVectorField I Z p (![u, v] 0)) =
      ![linearizedVectorField I Z p u, v] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![u, v] 1 (linearizedVectorField I Z p (![u, v] 1)) =
      ![u, linearizedVectorField I Z p v] := by ext i; fin_cases i <;> rfl
  rw [h0, h1] at hlie; exact hlie

end ManifoldLinearization

private theorem sigNeg_eq_finrank_stableSubspace_of_lyapunov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : LinearMap.BilinForm ℝ E} (hH : H.IsSymm)
    {A : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) (hcH : ∀ v : E, c * ‖v‖ ^ 2 ≤ H (A v) v) :
    sigNeg H.toQuadraticMap = Module.finrank ℝ A.stableSubspace := by
  let E_euc := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim_eq : Module.finrank ℝ E = Module.finrank ℝ E_euc := by simp [E_euc]
  let e : E ≃L[ℝ] E_euc := (LinearEquiv.ofFinrankEq E E_euc hdim_eq).toContinuousLinearEquiv
  let A' : E_euc →L[ℝ] E_euc := (e : E →L[ℝ] E_euc).comp (A.comp (e.symm : E_euc →L[ℝ] E))
  have hexp_conj (t : ℝ) (v : E) : exp (t • A') (e v) = e (exp (t • A) v) := by
    have hpow (m : ℕ) : ((t • A') ^ m) (e v) = e (((t • A) ^ m) v) := by
      induction m with
      | zero => simp
      | succ m hm =>
        rw [pow_succ', mul_apply_eq_comp, hm, pow_succ', mul_apply_eq_comp]; simp [A']
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • A')).mapL
      (ContinuousLinearMap.apply ℝ E_euc (e v))
    have h2 := ((exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
      (ContinuousLinearMap.apply ℝ E v)).mapL (e : E →L[ℝ] E_euc)
    simp only [ContinuousLinearMap.apply_apply, map_smul, hpow] at h1 h2
    exact h1.unique h2
  have hstab_eq : A'.stableSubspace = A.stableSubspace.map e.toLinearMap := by
    ext w
    rw [ContinuousLinearMap.mem_stableSubspace, Submodule.mem_map]
    refine ⟨fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩, ?_⟩
    · rw [ContinuousLinearMap.mem_stableSubspace]
      have h1 : Tendsto (fun t : ℝ ↦ e.symm (exp (t • A') w)) atTop (𝓝 (e.symm 0)) :=
        (e.symm.continuous.tendsto 0).comp hw
      have heq : (fun t : ℝ ↦ e.symm (exp (t • A') w)) = fun t ↦ exp (t • A) (e.symm w) := by
        ext t; rw [← e.apply_symm_apply w, hexp_conj, e.symm_apply_apply, e.symm_apply_apply]
      simpa [heq] using h1
    · rintro ⟨v, hv, rfl⟩
      rw [ContinuousLinearMap.mem_stableSubspace] at hv
      simpa [hexp_conj, Function.comp_def] using (e.continuous.tendsto 0).comp hv
  have hfin_stab : Module.finrank ℝ A'.stableSubspace = Module.finrank ℝ A.stableSubspace := by
    rw [hstab_eq]; exact LinearEquiv.finrank_map_eq e.toLinearEquiv A.stableSubspace
  let H' : LinearMap.BilinForm ℝ E_euc := H.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  let S : E_euc →L[ℝ] E_euc := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (InnerProductSpace.toDual ℝ E_euc).symm
        (LinearMap.toContinuousLinearMap (H' x))
      map_add' := fun x y ↦ by apply (InnerProductSpace.toDual ℝ E_euc).injective; ext z; simp
      map_smul' := fun r x ↦ by apply (InnerProductSpace.toDual ℝ E_euc).injective; ext z; simp }
  have hS_inner (x y : E_euc) : ⟪S x, y⟫_ℝ = H' x y := by
    change ⟪(InnerProductSpace.toDual ℝ E_euc).symm
      (LinearMap.toContinuousLinearMap (H' x)), y⟫_ℝ = H' x y
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hS_symm : (S : E_euc →ₗ[ℝ] E_euc).IsSymmetric := fun x y ↦ by
    change ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
    rw [hS_inner, real_inner_comm, hS_inner]; exact hH.eq _ _
  let M_norm : ℝ := ‖(e : E →L[ℝ] E_euc)‖ + 1
  have hM_pos : 0 < M_norm := by positivity
  have hc'_pos : 0 < c / M_norm ^ 2 := by positivity
  have hc'S (x : E_euc) : c / M_norm ^ 2 * ‖x‖ ^ 2 ≤ ⟪S (A' x), x⟫_ℝ := by
    have hx_le : ‖x‖ ≤ M_norm * ‖e.symm x‖ := by
      calc ‖x‖ = ‖(e : E →L[ℝ] E_euc) (e.symm x)‖ := by simp
        _ ≤ ‖(e : E →L[ℝ] E_euc)‖ * ‖e.symm x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_norm * ‖e.symm x‖ := by gcongr; linarith
    have hsq : ‖x‖ ^ 2 ≤ M_norm ^ 2 * ‖e.symm x‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg x) hx_le 2
    calc c / M_norm ^ 2 * ‖x‖ ^ 2
        ≤ c / M_norm ^ 2 * (M_norm ^ 2 * ‖e.symm x‖ ^ 2) := by gcongr
      _ = c * ‖e.symm x‖ ^ 2 := by field_simp
      _ ≤ H (A (e.symm x)) (e.symm x) := hcH (e.symm x)
      _ = ⟪S (A' x), x⟫_ℝ := by rw [hS_inner]; simp [H', A']
  have hinertia :=
    ContinuousLinearMap.finrank_stableSubspace_eq_finrank_pointSpectralSubspace_Iio
      hS_symm hc'_pos hc'S
  set N := Module.End.pointSpectralSubspace (S : E_euc →ₗ[ℝ] E_euc) (Iio 0)
  have hNc : Nᗮ = Module.End.pointSpectralSubspace (S : E_euc →ₗ[ℝ] E_euc) (Ici 0) := by
    rw [hS_symm.orthogonal_pointSpectralSubspace, compl_Iio]
  have hsig' : sigNeg H'.toQuadraticMap = Module.finrank ℝ N := by
    refine QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef H'.toQuadraticMap
      N.isCompl_orthogonal ?_ ?_
    · rintro ⟨x, hx⟩ hx0
      have hlt := hS_symm.re_inner_apply_self_lt_zero_of_mem_pointSpectralSubspace subset_rfl
        hx (by simpa using hx0)
      rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
        ← hS_inner]; simpa using hlt
    · intro x hx
      rw [LinearMap.BilinMap.toQuadraticMap_apply, ← hS_inner]
      simpa using hS_symm.le_re_inner_apply_self_of_pointSpectrumIn (a := 0)
        (fun y hy ↦ Module.End.map_pointSpectralSubspace_le (Submodule.mem_map_of_mem hy))
        (Module.End.pointSpectrumIn_pointSpectralSubspace _ _) (hNc ▸ hx)
  have hcomp : H'.toQuadraticMap = H.toQuadraticMap.comp e.symm.toLinearMap := by ext x; simp [H']
  have hsig_eq : sigNeg H.toQuadraticMap = sigNeg H'.toQuadraticMap := by
    rw [hcomp]
    exact QuadraticMap.Equivalent.sigNeg_eq
      ⟨QuadraticMap.isometryEquivOfCompLinearEquiv H.toQuadraticMap e.symm.toLinearEquiv⟩
  rw [hsig_eq, hsig', ← hinertia, hfin_stab]

section WeinsteinStructures

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth function $\varphi \colon M \to \mathbb{R}$ is **gradient-like** for $Z$ on
$U \subseteq M$ if $d\varphi(Z) > 0$ away from zeros of $Z$ in $U$, $\{Z = 0\} \cap U =
\{d\varphi = 0\} \cap U$, and every zero $p \in U$ is a nondegenerate critical point satisfying
$c \|v\|^2 \le H_p(A_p v, v)$ ($c > 0$). -/
structure IsGradientLikeLiouville (I : ModelWithCorners ℝ E H)
    (Z : (x : M) → TangentSpace I x) (φ : M → ℝ) (U : Set M) : Prop where
  /-- Smoothness of `φ`. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ φ
  /-- Strict positivity of `dφ(Z)` away from zeros of `Z` in `U`. -/
  mvfderiv_pos : ∀ x ∈ U, Z x ≠ 0 → 0 < mvfderiv I φ x (Z x)
  /-- Coincidence of the zero locus of `Z` and the critical locus of `φ` on `U`. -/
  zero_locus_eq : {x ∈ U | Z x = 0} = {x ∈ U | mfderiv I 𝓘(ℝ) φ x = 0}
  /-- Nondegeneracy of every critical point in `U`. -/
  nonDegenerate_zero : ∀ p ∈ U, Z p = 0 → IsManifoldNondegenerateCriticalPoint I φ p
  /-- Preferred-chart Lyapunov coercivity against the Hessian of `φ`. -/
  lyapunov_zero : ∀ p ∈ U, Z p = 0 →
    ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ chartHessianBilin I φ p (linearizedVectorField I Z p v) v

/-- Equivalence characterization of `Symplectic.IsGradientLikeLiouville`. -/
@[simp, grind =]
theorem isGradientLikeLiouville_iff {I : ModelWithCorners ℝ E H}
    {Z : (x : M) → TangentSpace I x} {φ : M → ℝ} {U : Set M} :
    IsGradientLikeLiouville I Z φ U ↔
      ContMDiff I 𝓘(ℝ) ∞ φ ∧ (∀ x ∈ U, Z x ≠ 0 → 0 < mvfderiv I φ x (Z x)) ∧
      {x ∈ U | Z x = 0} = {x ∈ U | mfderiv I 𝓘(ℝ) φ x = 0} ∧
      (∀ p ∈ U, Z p = 0 → IsManifoldNondegenerateCriticalPoint I φ p) ∧
      (∀ p ∈ U, Z p = 0 → ∃ c > 0, ∀ v : E,
        c * ‖v‖ ^ 2 ≤ chartHessianBilin I φ p (linearizedVectorField I Z p v) v) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Monotonicity of `IsGradientLikeLiouville` under restriction to a subset. -/
theorem IsGradientLikeLiouville.mono {I : ModelWithCorners ℝ E H}
    {Z : (x : M) → TangentSpace I x} {φ : M → ℝ} {U V : Set M}
    (h : IsGradientLikeLiouville I Z φ V) (hUV : U ⊆ V) :
    IsGradientLikeLiouville I Z φ U where
  contMDiff := h.contMDiff
  mvfderiv_pos x hx := h.mvfderiv_pos x (hUV hx)
  zero_locus_eq := by
    ext x; have heq := Set.ext_iff.mp h.zero_locus_eq x
    simp only [mem_ofPred_eq] at heq ⊢
    exact ⟨fun ⟨hx, h0⟩ ↦ ⟨hx, (heq.mp ⟨hUV hx, h0⟩).2⟩,
      fun ⟨hx, h0⟩ ↦ ⟨hx, (heq.mpr ⟨hUV hx, h0⟩).2⟩⟩
  nonDegenerate_zero p hp := h.nonDegenerate_zero p (hUV hp)
  lyapunov_zero p hp := h.lyapunov_zero p (hUV hp)

/-- On a finite-dimensional manifold, the Morse index of $\varphi$ at any stationary point
$p \in U$ ($Z(p) = 0$) equals $\dim_{\mathbb{R}} W^s(A_p)$. -/
theorem IsGradientLikeLiouville.manifoldMorseIndex_eq_finrank_stableSubspace
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {Z : (x : M) → TangentSpace I x}
    {φ : M → ℝ} {U : Set M} (h : IsGradientLikeLiouville I Z φ U) {p : M} (hpU : p ∈ U)
    (hpZ : Z p = 0) :
    manifoldMorseIndex I φ p = Module.finrank ℝ (linearizedVectorField I Z p).stableSubspace := by
  have hnd := h.nonDegenerate_zero p hpU hpZ
  have hcd : ContDiffAt ℝ 2 (φ ∘ (extChartAt I p).symm) (extChartAt I p p) :=
    ((isManifoldNondegenerateCriticalPoint_iff I).mp hnd).contDiffAt
  have hsymm : (chartHessianBilin I φ p).IsSymm := ⟨hcd.isSymmSndFDerivAt (by norm_num)⟩
  obtain ⟨c, hc, hcH⟩ := h.lyapunov_zero p hpU hpZ
  rw [manifoldMorseIndex_def, morseIndex_def, ← toQuadraticMap_chartHessianBilin]
  exact sigNeg_eq_finrank_stableSubspace_of_lyapunov hsymm hc hcH

section SmoothManifold

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- A compact subset $W \subseteq M$ is a **Weinstein cobordism** from $\partial_- W$ to
$\partial_+ W$ if $(W, \sigma, \alpha)$ is a Liouville cobordism whose Liouville field admits
$\varphi$ as a gradient-like Morse Lyapunov function on $W$. -/
structure IsWeinsteinCobordism (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (φ : M → ℝ)
    (W bdryMinus bdryPlus : Set M) : Prop where
  /-- Underlying Liouville cobordism structure. -/
  isLiouvilleCobordism : IsLiouvilleCobordism σ α W bdryMinus bdryPlus
  /-- Gradient-like Morse Lyapunov compatibility of `φ` with the Liouville field on `W`. -/
  exists_gradientLike :
    ∃ Z : (x : M) → TangentSpace I x,
      RoughForm.interior Z σ.1 = α.1 ∧ IsGradientLikeLiouville I Z φ W

/-- Equivalence characterization of `Symplectic.IsWeinsteinCobordism`. -/
@[simp, grind =]
theorem isWeinsteinCobordism_iff {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    {W bdryMinus bdryPlus : Set M} :
    IsWeinsteinCobordism σ α φ W bdryMinus bdryPlus ↔
      IsLiouvilleCobordism σ α W bdryMinus bdryPlus ∧
      ∃ Z : (x : M) → TangentSpace I x,
        RoughForm.interior Z σ.1 = α.1 ∧ IsGradientLikeLiouville I Z φ W :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A compact subset $W \subseteq M$ is a **Weinstein domain** for $(\sigma, \alpha, \varphi)$
if $(W, \sigma, \alpha)$ is a `TauCeti.IsLiouvilleDomain` whose Liouville field admits $\varphi$
as a gradient-like Morse Lyapunov function on $W$. -/
structure IsWeinsteinDomain (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (φ : M → ℝ)
    (W : Set M) : Prop where
  /-- Underlying Liouville domain structure. -/
  isLiouvilleDomain : IsLiouvilleDomain σ α W
  /-- Gradient-like Morse Lyapunov compatibility of `φ` with the Liouville field on `W`. -/
  exists_gradientLike :
    ∃ Z : (x : M) → TangentSpace I x,
      RoughForm.interior Z σ.1 = α.1 ∧ IsGradientLikeLiouville I Z φ W

/-- Equivalence characterization of `Symplectic.IsWeinsteinDomain`. -/
@[simp, grind =]
theorem isWeinsteinDomain_iff {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    {W : Set M} :
    IsWeinsteinDomain σ α φ W ↔
      IsLiouvilleDomain σ α W ∧
      ∃ Z : (x : M) → TangentSpace I x,
        RoughForm.interior Z σ.1 = α.1 ∧ IsGradientLikeLiouville I Z φ W :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every Weinstein domain on a boundaryless manifold is a Weinstein cobordism from `∅`. -/
theorem IsWeinsteinDomain.isWeinsteinCobordism [I.Boundaryless] {σ : SmoothTwoForm I M}
    {α : SmoothForm I M ℝ 1} {φ : M → ℝ} {W : Set M} (h : IsWeinsteinDomain σ α φ W) :
    IsWeinsteinCobordism σ α φ W ∅ (frontier W) :=
  ⟨isLiouvilleCobordism_of_isLiouvilleDomain h.isLiouvilleDomain, h.exists_gradientLike⟩

/-- **Lyapunov--Morse index identity on a Weinstein cobordism.** -/
theorem IsWeinsteinCobordism.manifoldMorseIndex_eq_finrank_stableSubspace
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    {W bdryMinus bdryPlus : Set M} (h : IsWeinsteinCobordism σ α φ W bdryMinus bdryPlus)
    {Z : (x : M) → TangentSpace I x} (hZ : RoughForm.interior Z σ.1 = α.1) {p : M}
    (hpW : p ∈ W) (hpZ : Z p = 0) :
    manifoldMorseIndex I φ p = Module.finrank ℝ (linearizedVectorField I Z p).stableSubspace := by
  obtain ⟨Z', hZ', hgrad⟩ := h.exists_gradientLike
  have heq : Z = Z' := h.isLiouvilleCobordism.isNondegenerate.interior_injective
    (hZ.trans hZ'.symm)
  subst heq
  exact hgrad.manifoldMorseIndex_eq_finrank_stableSubspace hpW hpZ

/-- **Weinstein's Middle-Dimensional Morse Index Bound on Cobordisms.** On a $2n$-dimensional
boundaryless manifold, every critical point $p \in W$ of a Weinstein cobordism has Morse index
at most $n$. -/
theorem IsWeinsteinCobordism.manifoldMorseIndex_le_half_dim [I.Boundaryless]
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    {W bdryMinus bdryPlus : Set M} (h : IsWeinsteinCobordism σ α φ W bdryMinus bdryPlus)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n) {p : M} (hpW : p ∈ W)
    (hcrit : mfderiv I 𝓘(ℝ) φ p = 0) :
    manifoldMorseIndex I φ p ≤ n := by
  obtain ⟨Z, hZα, hgrad⟩ := h.exists_gradientLike
  have hpZ : Z p = 0 := ((Set.ext_iff.mp hgrad.zero_locus_eq p).mpr ⟨hpW, hcrit⟩).2
  rw [h.manifoldMorseIndex_eq_finrank_stableSubspace hZα hpW hpZ]
  have hliouv : IsLiouvilleVectorField σ.1 Z :=
    h.isLiouvilleCobordism.isLiouvilleVectorField hZα
  let ω_p : SymplecticForm E :=
    (h.isLiouvilleCobordism.isNondegenerate.symplecticFormAt p).transport (LinearEquiv.refl ℝ E)
  have hω_apply (u v : E) : ω_p u v = σ.1 p ![u, v] := by
    let u' : TangentSpace I p := u
    let v' : TangentSpace I p := v
    exact (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply
      h.isLiouvilleCobordism.isNondegenerate p u' v').trans (SmoothBundleForm.eval₂_apply σ p u' v')
  exact finrank_stableSubspace_le_of_eq_two_mul ω_p (fun u v ↦ by
    simp only [hω_apply]; exact liouville_derivation_at_zero hliouv hpZ u v) hdim

/-- **Weinstein's Middle-Dimensional Morse Index Bound on Domains.** -/
theorem IsWeinsteinDomain.manifoldMorseIndex_le_half_dim [I.Boundaryless]
    [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {φ : M → ℝ}
    {W : Set M} (h : IsWeinsteinDomain σ α φ W) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n)
    {p : M} (hpW : p ∈ W) (hcrit : mfderiv I 𝓘(ℝ) φ p = 0) :
    manifoldMorseIndex I φ p ≤ n :=
  h.isWeinsteinCobordism.manifoldMorseIndex_le_half_dim hdim hpW hcrit

end SmoothManifold

end WeinsteinStructures

section WeinsteinHandleModel

private def handleDiagCLM (n k : ℕ) (c₁ c₂ : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ WithLp.toLp 2 fun i : Fin n ↦ (if (i : ℕ) < k then c₁ else c₂) * q i
      map_add' := fun q₁ q₂ ↦ by ext i; simp [mul_add]
      map_smul' := fun r q ↦ by ext i; simp [mul_left_comm] }

@[simp]
private lemma handleDiagCLM_apply (n k : ℕ) (c₁ c₂ : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    handleDiagCLM n k c₁ c₂ q i = (if (i : ℕ) < k then c₁ else c₂) * q i := rfl

/-- Standard linear Liouville vector field $Z_k(q, p)$ of the $2n$-dimensional Weinstein
$k$-handle on $\mathbb{R}^n \times \mathbb{R}^n$. -/
def weinsteinHandleField (n k : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (handleDiagCLM n k (-1) 2⁻¹).prodMap (handleDiagCLM n k 2 2⁻¹)

/-- First-factor coordinate formula for `Symplectic.weinsteinHandleField`. -/
@[simp, grind =]
theorem weinsteinHandleField_fst_apply (n k : ℕ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (weinsteinHandleField n k x).1 i = (if (i : ℕ) < k then -1 else (2⁻¹ : ℝ)) * x.1 i := by
  rfl

/-- Second-factor coordinate formula for `Symplectic.weinsteinHandleField`. -/
@[simp, grind =]
theorem weinsteinHandleField_snd_apply (n k : ℕ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (weinsteinHandleField n k x).2 i = (if (i : ℕ) < k then 2 else (2⁻¹ : ℝ)) * x.2 i := by
  rfl

/-- `weinsteinHandleField n k` satisfies the Liouville derivation identity for
`stdSymplecticForm`. -/
theorem stdSymplecticForm_weinsteinHandleField_add (n k : ℕ)
    (u w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    stdSymplecticForm (weinsteinHandleField n k u) w +
      stdSymplecticForm u (weinsteinHandleField n k w) = stdSymplecticForm u w := by
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    weinsteinHandleField_fst_apply, weinsteinHandleField_snd_apply]
  have h1 (a b c d : ℝ) : a - b + (c - d) = (a + c) - (b + d) := by ring
  rw [h1]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

/-- Standard Liouville primitive one-form $\lambda_k = \iota_{Z_k} \omega_0$ of the
$2n$-dimensional Weinstein $k$-handle on $\mathbb{R}^n \times \mathbb{R}^n$. -/
def weinsteinHandlePrimitive (n k : ℕ) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ 1 :=
  ⟨fun x ↦ ContinuousLinearMap.liouvilleFormCLM
      ((2 : ℝ) • ((stdSymplecticForm
        (V := EuclideanSpace ℝ (Fin n))).toBilinForm.toContinuousBilinearMap.comp
        (weinsteinHandleField n k))) x,
    (isSmoothForm_modelSpace_iff.mpr
      (ContinuousLinearMap.liouvilleFormCLM _).contDiff).mem_smoothBundleForms⟩

/-- Pointwise evaluation of `Symplectic.weinsteinHandlePrimitive`. -/
@[simp, grind =]
theorem weinsteinHandlePrimitive_apply (n k : ℕ)
    (x v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (weinsteinHandlePrimitive n k).1 x ![v] =
      stdSymplecticForm (weinsteinHandleField n k x) v := by
  refine (ContinuousLinearMap.liouvilleFormCLM_apply _ x ![v]).trans ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, LinearMap.toContinuousBilinearMap_apply,
    smul_eq_mul, Matrix.cons_val_zero]; ring

/-- Interior product identity $\iota_{Z_k} \omega_0 = \lambda_k$ for the Weinstein $k$-handle. -/
@[simp]
theorem interior_weinsteinHandleField (n k : ℕ) :
    RoughForm.interior (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (weinsteinHandleField n k)
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1 =
      (weinsteinHandlePrimitive n k).1 := by
  funext x; ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  refine (RoughForm.interior_apply _ _ x v).trans ?_
  rw [hv, show (weinsteinHandlePrimitive n k).1 x ![v 0] =
    stdSymplecticForm (weinsteinHandleField n k x) (v 0) from
      weinsteinHandlePrimitive_apply n k x (v 0)]
  exact (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans
    ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth_apply x _ _)

/-- Exterior derivative identity $d\lambda_k = \omega_0$ for the Weinstein $k$-handle. -/
@[simp]
theorem mextDeriv_weinsteinHandlePrimitive (n k : ℕ) :
    mextDeriv (weinsteinHandlePrimitive n k).1 =
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1 := by
  funext x; ext v
  rw [mextDeriv_eq_extDeriv]
  refine (ContinuousLinearMap.extDeriv_liouvilleFormCLM_apply _ x v).trans ?_
  let u₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := v 0
  let u₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := v 1
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hconst := (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth_apply x u₀ u₁
  rw [SmoothBundleForm.eval₂_apply] at hconst
  change 2⁻¹ * (((2 : ℝ) • ((stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin n))).toBilinForm.toContinuousBilinearMap.comp
      (weinsteinHandleField n k))) u₀ u₁ -
    ((2 : ℝ) • ((stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin n))).toBilinForm.toContinuousBilinearMap.comp
      (weinsteinHandleField n k))) u₁ u₀) =
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1 x v
  conv_rhs => rw [hv]
  change _ = (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1 x ![u₀, u₁]
  rw [hconst]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, LinearMap.toContinuousBilinearMap_apply,
    smul_eq_mul]
  have hskew := (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).neg_eq
    (weinsteinHandleField n k u₁) u₀
  have hliouv := stdSymplecticForm_weinsteinHandleField_add n k u₀ u₁
  change 2⁻¹ * (2 * stdSymplecticForm (weinsteinHandleField n k u₀) u₁ -
    2 * stdSymplecticForm (weinsteinHandleField n k u₁) u₀) = stdSymplecticForm u₀ u₁
  linarith

private def handleGradDual (n k : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  (LinearMap.mk₂ ℝ
    (fun x v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪handleDiagCLM n k (-1) 2⁻¹ x.1, v.1⟫_ℝ + ⟪handleDiagCLM n k 2 2⁻¹ x.2, v.2⟫_ℝ)
    (fun x₁ x₂ v ↦ by simp [inner_add_left]; ring)
    (fun r x v ↦ by simp [inner_smul_left]; ring)
    (fun x v₁ v₂ ↦ by simp [inner_add_right]; ring)
    (fun r x v ↦ by simp [inner_smul_right]; ring)).toContinuousBilinearMap

@[simp]
private lemma handleGradDual_apply (n k : ℕ)
    (x v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    handleGradDual n k x v =
      ⟪handleDiagCLM n k (-1) 2⁻¹ x.1, v.1⟫_ℝ + ⟪handleDiagCLM n k 2 2⁻¹ x.2, v.2⟫_ℝ := rfl

private lemma handleGradDual_symm (n k : ℕ)
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    handleGradDual n k u v = handleGradDual n k v u := by
  simp only [handleGradDual_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    handleDiagCLM_apply]
  congr 1 <;> (refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring)

/-- Standard Morse Lyapunov function of the $2n$-dimensional Weinstein $k$-handle:
$\varphi_k(q, p) = -\frac{1}{2}\sum_{i < k} q_i^2 + \sum_{i < k} p_i^2 +
\frac{1}{4}\sum_{j \ge k} (q_j^2 + p_j^2)$. -/
def weinsteinHandleLyapunov (n k : ℕ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((2⁻¹ : ℝ) • handleGradDual n k) x x

/-- Explicit coordinate-sum formula for `Symplectic.weinsteinHandleLyapunov`. -/
theorem weinsteinHandleLyapunov_eq_sum (n k : ℕ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    weinsteinHandleLyapunov n k x =
      ∑ i : Fin n,
        if (i : ℕ) < k then -(2⁻¹ : ℝ) * (x.1 i) ^ 2 + (x.2 i) ^ 2
        else (4⁻¹ : ℝ) * ((x.1 i) ^ 2 + (x.2 i) ^ 2) := by
  simp only [weinsteinHandleLyapunov, smul_apply, handleGradDual_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, handleDiagCLM_apply, mul_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

/-- `weinsteinHandleLyapunov n k` is $C^\infty$-smooth on $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem contDiff_weinsteinHandleLyapunov (n k : ℕ) :
    ContDiff ℝ ∞ (weinsteinHandleLyapunov n k) :=
  ((2⁻¹ : ℝ) • handleGradDual n k).contDiff_apply_self

private lemma fderiv_weinsteinHandleLyapunov (n k : ℕ) :
    fderiv ℝ (weinsteinHandleLyapunov n k) = handleGradDual n k := by
  refine funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  change fderiv ℝ (fun z ↦ ((2⁻¹ : ℝ) • handleGradDual n k) z z) x v = handleGradDual n k x v
  rw [ContinuousLinearMap.fderiv_apply_self]
  simp only [add_apply, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul,
    handleGradDual_symm n k v x]
  ring

private lemma quarter_norm_sq_le_handle (n k : ℕ)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (4⁻¹ : ℝ) * ‖v‖ ^ 2 ≤ handleGradDual n k (weinsteinHandleField n k v) v := by
  have hnorm_le : ‖v‖ ^ 2 ≤ ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
    rw [Prod.norm_def, max_pow_of_nonneg (norm_nonneg v.1) (norm_nonneg v.2)]
    exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans ?_
  simp only [handleGradDual_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, handleDiagCLM_apply,
    weinsteinHandleField_fst_apply, weinsteinHandleField_snd_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs <;> nlinarith [sq_nonneg (v.1 i), sq_nonneg (v.2 i)]

private lemma weinsteinHandleField_eq_zero_iff (n k : ℕ)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    weinsteinHandleField n k v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hne
  have hle := quarter_norm_sq_le_handle n k v
  rw [hv, map_zero] at hle; simp at hle
  linarith [show 0 < (4⁻¹ : ℝ) * ‖v‖ ^ 2 by positivity]

private lemma handleGradDual_eq_zero_iff (n k : ℕ)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    handleGradDual n k v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hne
  have hle := quarter_norm_sq_le_handle n k v
  rw [handleGradDual_symm, hv] at hle; simp at hle
  linarith [show 0 < (4⁻¹ : ℝ) * ‖v‖ ^ 2 by positivity]

/-- `weinsteinHandleLyapunov n k` is globally gradient-like (`IsGradientLikeLiouville` on `univ`)
for `weinsteinHandleField n k`. -/
theorem isGradientLikeLiouville_weinsteinHandle (n k : ℕ) :
    IsGradientLikeLiouville 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (weinsteinHandleField n k) (weinsteinHandleLyapunov n k) univ := by
  refine ⟨(contDiff_weinsteinHandleLyapunov n k).contMDiff, ?_, ?_, ?_, ?_⟩
  · intro x _ hx0
    have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (weinsteinHandleLyapunov n k) x (weinsteinHandleField n k x) =
        fderiv ℝ (weinsteinHandleLyapunov n k) x (weinsteinHandleField n k x) :=
      mvfderiv_eq_fderiv_apply _ _ _
    rw [hmv, fderiv_weinsteinHandleLyapunov, handleGradDual_symm]
    have hx : x ≠ 0 := fun h0 ↦ hx0 (by rw [h0, map_zero]; rfl)
    exact (by positivity : 0 < (4⁻¹ : ℝ) * ‖x‖ ^ 2).trans_le (quarter_norm_sq_le_handle n k x)
  · ext x
    have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ)
        (weinsteinHandleLyapunov n k) x = 0 ↔ handleGradDual n k x = 0 := by
      rw [mfderiv_eq_fderiv, fderiv_weinsteinHandleLyapunov]
      refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ by simp [h]⟩
      have hv := congrArg (fun L ↦ (fromTangentSpace (𝕜 := ℝ)
        (weinsteinHandleLyapunov n k x)) (L ((fromTangentSpace (𝕜 := ℝ) x).symm v))) h
      simpa using hv
    simp only [mem_ofPred_eq, mem_univ, true_and, hmf]
    change weinsteinHandleField n k x = 0 ↔ handleGradDual n k x = 0
    rw [weinsteinHandleField_eq_zero_iff, handleGradDual_eq_zero_iff]
  · intro p _ hpZ
    obtain rfl : p = 0 := (weinsteinHandleField_eq_zero_iff n k p).mp hpZ
    rw [isManifoldNondegenerateCriticalPoint_modelSpace_iff,
      isNondegenerateCriticalPoint_iff_separatingLeft]
    refine ⟨(contDiff_weinsteinHandleLyapunov n k).contDiffAt.of_le (by simp), ?_, ?_⟩
    · rw [fderiv_weinsteinHandleLyapunov, map_zero]
    · rw [fderiv_weinsteinHandleLyapunov, ContinuousLinearMap.fderiv]
      exact fun u hu ↦ (handleGradDual_eq_zero_iff n k u).mp (ContinuousLinearMap.ext hu)
  · intro p _ _
    refine ⟨4⁻¹, by positivity, fun v ↦ ?_⟩
    rw [chartHessianBilin_modelSpace, linearizedVectorField_modelSpace,
      fderiv_weinsteinHandleLyapunov, ContinuousLinearMap.fderiv,
      (weinsteinHandleField n k).fderiv, ContinuousLinearMap.toBilinForm_apply]
    exact quarter_norm_sq_le_handle n k v

/-- Core subspace $\mathbb{R}^k \times \{0\} \subseteq \mathbb{R}^n \times \mathbb{R}^n$ of the
$2n$-dimensional Weinstein $k$-handle. -/
def weinsteinHandleCore (n k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  carrier := {v | v.2 = 0 ∧ ∀ i : Fin n, k ≤ (i : ℕ) → v.1 i = 0}
  add_mem' {u w} hu hw := ⟨by simp [hu.1, hw.1], fun i hi ↦ by simp [hu.2 i hi, hw.2 i hi]⟩
  zero_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
  smul_mem' r u hu := ⟨by simp [hu.1], fun i hi ↦ by simp [hu.2 i hi]⟩

/-- Membership characterization of `Symplectic.weinsteinHandleCore`. -/
@[simp, grind =]
theorem mem_weinsteinHandleCore_iff {n k : ℕ}
    {v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    v ∈ weinsteinHandleCore n k ↔ v.2 = 0 ∧ ∀ i : Fin n, k ≤ (i : ℕ) → v.1 i = 0 := by
  rfl

/-- Cocore subspace $\{(q, p) \mid \forall i < k,\; q_i = 0\} \subseteq \mathbb{R}^n \times
\mathbb{R}^n$ of the $2n$-dimensional Weinstein $k$-handle. -/
def weinsteinHandleCocore (n k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  carrier := {v | ∀ i : Fin n, (i : ℕ) < k → v.1 i = 0}
  add_mem' {u w} hu hw i hi := by simp [hu i hi, hw i hi]
  zero_mem' _ _ := rfl
  smul_mem' r u hu i hi := by simp [hu i hi]

/-- Membership characterization of `Symplectic.weinsteinHandleCocore`. -/
@[simp, grind =]
theorem mem_weinsteinHandleCocore_iff {n k : ℕ}
    {v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    v ∈ weinsteinHandleCocore n k ↔ ∀ i : Fin n, (i : ℕ) < k → v.1 i = 0 := by
  rfl

/-- The core subspace `weinsteinHandleCore n k` is isotropic for `stdSymplecticForm`. -/
theorem isIsotropic_weinsteinHandleCore (n k : ℕ) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsIsotropic (weinsteinHandleCore n k) := by
  rw [SymplecticForm.isIsotropic_iff]; intro u hu w hw; simp [hu.1, hw.1]

/-- The cocore subspace `weinsteinHandleCocore n k` is coisotropic for `stdSymplecticForm`. -/
theorem isCoisotropic_weinsteinHandleCocore (n k : ℕ) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsCoisotropic
      (weinsteinHandleCocore n k) := by
  rw [SymplecticForm.isCoisotropic_iff_le]
  intro u hu i hi
  have hw : ((0 : EuclideanSpace ℝ (Fin n)), u.1) ∈ weinsteinHandleCocore n k := fun _ _ ↦ rfl
  have h0 := (SymplecticForm.mem_orthogonal_iff.mp hu) (0, u.1) hw
  simp only [stdSymplecticForm_apply, inner_zero_left, zero_sub, neg_eq_zero,
    real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  rw [h0]; rfl

/-- The core and cocore of the Weinstein $k$-handle form a complementary splitting. -/
theorem isCompl_weinsteinHandleCore_weinsteinHandleCocore (n k : ℕ) :
    IsCompl (weinsteinHandleCore n k) (weinsteinHandleCocore n k) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; intro v ⟨hc, hco⟩; ext i
    · by_cases hi : (i : ℕ) < k
      · exact hco i hi
      · exact hc.2 i (le_of_not_gt hi)
    · simp [hc.1]
  · rw [eq_top_iff]; rintro ⟨q, p⟩ -
    let q₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if (i : ℕ) < k then q i else 0
    let q₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if (i : ℕ) < k then 0 else q i
    have hmem₁ : (q₁, (0 : EuclideanSpace ℝ (Fin n))) ∈ weinsteinHandleCore n k :=
      ⟨rfl, fun i hi ↦ by change (if (i : ℕ) < k then q i else 0) = 0; simp [not_lt.mpr hi]⟩
    have hmem₂ : (q₂, p) ∈ weinsteinHandleCocore n k :=
      fun i hi ↦ by change (if (i : ℕ) < k then 0 else q i) = 0; simp [hi]
    have hsum : (q₁, (0 : EuclideanSpace ℝ (Fin n))) + (q₂, p) = (q, p) := by
      ext i
      · change (if (i : ℕ) < k then q i else 0) + (if (i : ℕ) < k then 0 else q i) = q i
        split_ifs <;> ring
      · simp
    exact hsum ▸ Submodule.add_mem_sup hmem₁ hmem₂

/-- For $k \le n$, the dimension of `weinsteinHandleCore n k` is $k$. -/
theorem finrank_weinsteinHandleCore {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (weinsteinHandleCore n k) = k := by
  let proj : weinsteinHandleCore n k →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v j ↦ v.1.1 ⟨j, j.2.trans_le hk⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective proj := by
    refine ⟨fun u w h ↦ ?_, fun g ↦ ?_⟩
    · ext i
      · by_cases hi : (i : ℕ) < k
        · exact congrFun h ⟨i, hi⟩
        · rw [u.2.2 i (not_lt.mp hi), w.2.2 i (not_lt.mp hi)]
      · simp [u.2.1, w.2.1]
    · refine ⟨⟨(WithLp.toLp 2 fun i : Fin n ↦ if h : (i : ℕ) < k then g ⟨i, h⟩ else 0, 0),
        rfl, fun i hi ↦ ?_⟩, ?_⟩
      · change (if h : (i : ℕ) < k then g ⟨i, h⟩ else 0) = 0; simp [not_lt.mpr hi]
      · ext j; change (if h : (j : ℕ) < k then g ⟨j, h⟩ else 0) = g j; simp [j.2]
  simpa using (LinearEquiv.ofBijective proj hbij).finrank_eq

/-- **Exact Morse index of the Weinstein $k$-handle ($0 \le k \le n$).** -/
theorem morseIndex_weinsteinHandleLyapunov_zero {n k : ℕ} (hk : k ≤ n) :
    morseIndex (weinsteinHandleLyapunov n k) 0 = k := by
  rw [morseIndex_def, hessianQuadraticForm_def, fderiv_weinsteinHandleLyapunov,
    ContinuousLinearMap.fderiv]
  rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _
    (isCompl_weinsteinHandleCore_weinsteinHandleCocore n k)]
  · exact finrank_weinsteinHandleCore hk
  · rintro ⟨v, hv⟩ hv0
    have hv1 : v.1 ≠ 0 := fun h1 ↦ (by simpa using hv0 : v ≠ 0) (Prod.ext h1 hv.1)
    rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toBilinForm_apply, handleGradDual_apply, hv.1, inner_zero_right,
      add_zero]
    have hneg : ⟪handleDiagCLM n k (-1) 2⁻¹ v.1, v.1⟫_ℝ = -‖v.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, handleDiagCLM_apply,
        Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (i : ℕ) < k
      · simp [hi, sq]
      · simp [hi, hv.2 i (not_lt.mp hi)]
    rw [hneg, neg_neg]; positivity
  · intro v hv
    rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
      handleGradDual_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, handleDiagCLM_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < k
    · simp [hi, hv i hi]; nlinarith [sq_nonneg (v.2 i)]
    · simp [hi]; nlinarith [sq_nonneg (v.1 i), sq_nonneg (v.2 i)]

/-- For $k \le n$, `(weinsteinHandleField n k).stableSubspace = weinsteinHandleCore n k`. -/
theorem stableSubspace_weinsteinHandleField {n k : ℕ} (hk : k ≤ n) :
    (weinsteinHandleField n k).stableSubspace = weinsteinHandleCore n k := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro v hv
    have hAv : weinsteinHandleField n k v = (-1 : ℝ) • v := by
      ext i
      · simp only [weinsteinHandleField_fst_apply, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul]
        by_cases hi : (i : ℕ) < k
        · simp [hi]
        · simp [hi, hv.2 i (not_lt.mp hi)]
      · simp [hv.1]
    rw [ContinuousLinearMap.mem_stableSubspace]
    have hexp (t : ℝ) : exp (t • weinsteinHandleField n k) v = Real.exp (-t) • v := by
      have ht : (t • weinsteinHandleField n k) v = (-t) • v := by
        rw [smul_apply, hAv, smul_smul, mul_neg_one]
      rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ ht, Real.exp_eq_exp_ℝ]
    simp only [hexp]
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul_const v
  · have hidx :=
      (isGradientLikeLiouville_weinsteinHandle n k).manifoldMorseIndex_eq_finrank_stableSubspace
        (p := 0) (mem_univ 0) (map_zero _)
    rw [manifoldMorseIndex_modelSpace, morseIndex_weinsteinHandleLyapunov_zero hk,
      linearizedVectorField_modelSpace, (weinsteinHandleField n k).fderiv] at hidx
    rw [← hidx, finrank_weinsteinHandleCore hk]

/-- The compact unit ball $B^{2n} = \{\varphi_0 \le \frac{1}{4}\} = \{\|q\|^2 + \|p\|^2 \le 1\}$. -/
def weinsteinUnitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {x | weinsteinHandleLyapunov n 0 x ≤ 4⁻¹}

/-- Membership characterization of `Symplectic.weinsteinUnitBall`. -/
@[simp, grind =]
theorem mem_weinsteinUnitBall_iff {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ weinsteinUnitBall n ↔ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ 1 := by
  have h0 : weinsteinHandleLyapunov n 0 x = (4⁻¹ : ℝ) * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by
    rw [weinsteinHandleLyapunov_eq_sum]
    simp only [not_lt_zero, ↓reduceIte, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      ← Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [weinsteinUnitBall, mem_ofPred_eq, h0]
  constructor <;> intro h <;> linarith

/-- **Compact unit-ball Weinstein domain witness.** -/
theorem isWeinsteinDomain_weinsteinUnitBall (n : ℕ) :
    IsWeinsteinDomain
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
      (weinsteinHandlePrimitive n 0) (weinsteinHandleLyapunov n 0) (weinsteinUnitBall n) where
  isLiouvilleDomain :=
    { isNondegenerate :=
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).isSymplectic_constSmooth.isNondegenerate
      mextDeriv_eq := mextDeriv_weinsteinHandlePrimitive n 0
      isCompact := by
        refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |>.prod
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).of_isClosed_subset
          (isClosed_le (contDiff_weinsteinHandleLyapunov n 0).continuous continuous_const) ?_
        intro x hx; rw [mem_weinsteinUnitBall_iff] at hx
        simp only [mem_prod, mem_closedBall_zero_iff]
        exact ⟨by nlinarith [norm_nonneg x.1, sq_nonneg ‖x.2‖],
          by nlinarith [norm_nonneg x.2, sq_nonneg ‖x.1‖]⟩
      subset_interior := by rw [ModelWithCorners.interior_eq_univ]; exact subset_univ _
      exists_liouville_outward := by
        refine ⟨weinsteinHandleField n 0,
          contMDiff_vectorSpace_iff_contDiff.2 (weinsteinHandleField n 0).contDiff,
          interior_weinsteinHandleField n 0, weinsteinHandleLyapunov n 0, 4⁻¹,
          (contDiff_weinsteinHandleLyapunov n 0).continuous, rfl, fun x hx ↦
          ⟨(contDiff_weinsteinHandleLyapunov n 0).contMDiff.contMDiffAt, ?_⟩⟩
        have hZ0 : weinsteinHandleField n 0 x ≠ 0 := fun h0 ↦ by
          obtain rfl : x = 0 := (weinsteinHandleField_eq_zero_iff n 0 x).mp h0
          simp [weinsteinHandleLyapunov] at hx
        exact (isGradientLikeLiouville_weinsteinHandle n 0).mvfderiv_pos x (mem_univ x) hZ0 }
  exists_gradientLike :=
    ⟨weinsteinHandleField n 0, interior_weinsteinHandleField n 0,
      (isGradientLikeLiouville_weinsteinHandle n 0).mono (subset_univ _)⟩

end WeinsteinHandleModel

end WeinsteinMorseBound

/-! ### 3. Symplectic Lefschetz fibrations and symplectic horizontal connections -/

section SymplecticLefschetzFibration

section GeneralManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- Vertical tangent subspace $\ker(dp_x) \subseteq T_x M$ of a map $p \colon M \to \mathbb{C}$. -/
def verticalSubspace (p : M → ℂ) (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (mfderiv I 𝓘(ℝ, ℂ) p x).toLinearMap

/-- Unfolding formula for `Symplectic.verticalSubspace`. -/
theorem verticalSubspace_def (p : M → ℂ) (x : M) :
    verticalSubspace I p x = LinearMap.ker (mfderiv I 𝓘(ℝ, ℂ) p x).toLinearMap := by rfl

/-- Membership characterization of `Symplectic.verticalSubspace`. -/
@[simp, grind =]
theorem mem_verticalSubspace_iff {I : ModelWithCorners ℝ E H} {p : M → ℂ} {x : M}
    {v : TangentSpace I x} :
    v ∈ verticalSubspace I p x ↔ mfderiv I 𝓘(ℝ, ℂ) p x v = 0 := by rfl

/-- Symplectic horizontal subspace $(\ker dp_x)^{\sigma_x} \subseteq T_x M$ for a nondegenerate
smooth two-form $\sigma$. -/
def horizontalSubspace {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (p : M → ℂ) (x : M) : Submodule ℝ (TangentSpace I x) :=
  (hσ.symplecticFormAt x).orthogonal (verticalSubspace I p x)

/-- Unfolding formula for `Symplectic.horizontalSubspace`. -/
theorem horizontalSubspace_def {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (p : M → ℂ) (x : M) :
    horizontalSubspace hσ p x = (hσ.symplecticFormAt x).orthogonal (verticalSubspace I p x) := by
  rfl

/-- Membership characterization of `Symplectic.horizontalSubspace`. -/
@[simp, grind =]
theorem mem_horizontalSubspace_iff {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {p : M → ℂ} {x : M}
    {u : TangentSpace I x} :
    u ∈ horizontalSubspace hσ p x ↔ ∀ v ∈ verticalSubspace I p x, σ.1 x ![u, v] = 0 := by
  rw [horizontalSubspace_def, SymplecticForm.mem_orthogonal_iff']
  refine forall₂_congr fun v _ ↦ ?_
  rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, SmoothBundleForm.eval₂_apply]

/-- A smooth map $p \colon M \to \mathbb{C}$ is a **symplectic Lefschetz fibration** on
$U \subseteq M$ with respect to $\sigma$ if $\sigma$ is symplectic, $p$ is smooth, and at every
regular point $x \in U$ ($\mathrm{Surjective}(dp_x)$), $T_x M$ splits into
$\ker(dp_x) \oplus (\ker dp_x)^{\sigma_x}$. -/
structure IsSymplecticLefschetzFibrationOn [IsManifold I ∞ M] (σ : SmoothTwoForm I M)
    (p : M → ℂ) (U : Set M) : Prop where
  /-- Symplecticity of the ambient two-form `σ`. -/
  isSymplectic : σ.IsSymplectic
  /-- Smoothness of `p : M → ℂ`. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℂ) ∞ p
  /-- Complementary vertical-horizontal splitting at every regular point in `U`. -/
  isCompl_vertical_horizontal : ∀ x ∈ U, Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) p x) →
    IsCompl (verticalSubspace I p x) (horizontalSubspace isSymplectic.isNondegenerate p x)

/-- Equivalence characterization of `Symplectic.IsSymplecticLefschetzFibrationOn`. -/
@[simp, grind =]
theorem isSymplecticLefschetzFibrationOn_iff {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {σ : SmoothTwoForm I M} {p : M → ℂ} {U : Set M} :
    IsSymplecticLefschetzFibrationOn I σ p U ↔
      ∃ hσ : σ.IsSymplectic, ContMDiff I 𝓘(ℝ, ℂ) ∞ p ∧
        ∀ x ∈ U, Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) p x) →
          IsCompl (verticalSubspace I p x) (horizontalSubspace hσ.isNondegenerate p x) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsSymplecticLefschetzFibrationOn

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {p : M → ℂ} {U : Set M}

/-- Monotonicity of `IsSymplecticLefschetzFibrationOn` under domain restriction. -/
theorem mono {V : Set M} (h : IsSymplecticLefschetzFibrationOn I σ p V) (hUV : U ⊆ V) :
    IsSymplecticLefschetzFibrationOn I σ p U :=
  ⟨h.isSymplectic, h.contMDiff, fun x hx ↦ h.isCompl_vertical_horizontal x (hUV hx)⟩

/-- At every regular point $x \in U$, the vertical subspace $\ker(dp_x)$ is
$\sigma_x$-symplectic. -/
theorem isSymplectic_verticalSubspace (h : IsSymplecticLefschetzFibrationOn I σ p U) {x : M}
    (hx : x ∈ U) (hreg : Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) p x)) :
    (h.isSymplectic.isNondegenerate.symplecticFormAt x).IsSymplectic (verticalSubspace I p x) :=
  SymplecticForm.isSymplectic_iff_disjoint.mpr (h.isCompl_vertical_horizontal x hx hreg).disjoint

/-- At every regular point $x \in U$, restricting $dp_x$ to `horizontalSubspace` is bijective. -/
theorem bijective_mfderiv_restrict_horizontal (h : IsSymplecticLefschetzFibrationOn I σ p U)
    {x : M} (hx : x ∈ U) (hreg : Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) p x)) :
    Function.Bijective ((mfderiv I 𝓘(ℝ, ℂ) p x).toLinearMap.domRestrict
      (horizontalSubspace h.isSymplectic.isNondegenerate p x)) := by
  have hcpl := h.isCompl_vertical_horizontal x hx hreg
  refine ⟨fun u w huw ↦ ?_, fun c ↦ ?_⟩
  · have hdiff : (u : TangentSpace I x) - (w : TangentSpace I x) ∈
        verticalSubspace I p x ⊓ horizontalSubspace h.isSymplectic.isNondegenerate p x := by
      rw [Submodule.mem_inf]
      refine ⟨?_, (horizontalSubspace h.isSymplectic.isNondegenerate p x).sub_mem u.2 w.2⟩
      rw [mem_verticalSubspace_iff, map_sub, sub_eq_zero]
      exact huw
    rw [hcpl.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
    exact Subtype.ext hdiff
  · obtain ⟨v, rfl⟩ := hreg c
    have htop : v ∈ verticalSubspace I p x ⊔
        horizontalSubspace h.isSymplectic.isNondegenerate p x := by
      rw [hcpl.sup_eq_top]; trivial
    obtain ⟨v_v, hv_v, v_h, hv_h, rfl⟩ := Submodule.mem_sup.mp htop
    refine ⟨⟨v_h, hv_h⟩, ?_⟩
    change mfderiv I 𝓘(ℝ, ℂ) p x v_h = mfderiv I 𝓘(ℝ, ℂ) p x (v_v + v_h)
    rw [map_add, mem_verticalSubspace_iff.mp hv_v, zero_add]

/-- **Canonical symplectic horizontal lift isomorphism** $\mathbb{C} \simeq_{\mathbb{R}}
(\ker dp_x)^{\sigma_x}$ at a regular point $x \in U$. -/
def horizontalLiftEquiv (h : IsSymplecticLefschetzFibrationOn I σ p U) {x : M} (hx : x ∈ U)
    (hreg : Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) p x)) :
    ℂ ≃ₗ[ℝ] horizontalSubspace h.isSymplectic.isNondegenerate p x :=
  (LinearEquiv.ofBijective _ (h.bijective_mfderiv_restrict_horizontal hx hreg)).symm

/-- `mfderiv I 𝓘(ℝ, ℂ) p x` is a left inverse to `horizontalLiftEquiv`. -/
@[simp, grind =]
theorem mfderiv_horizontalLiftEquiv (h : IsSymplecticLefschetzFibrationOn I σ p U) {x : M}
    (hx : x ∈ U) (hreg : Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) p x)) (c : ℂ) :
    mfderiv I 𝓘(ℝ, ℂ) p x (h.horizontalLiftEquiv hx hreg c : TangentSpace I x) = c :=
  LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective _ (h.bijective_mfderiv_restrict_horizontal hx hreg)) c

/-- Uniqueness characterization of `horizontalLiftEquiv`. -/
theorem eq_horizontalLiftEquiv_iff (h : IsSymplecticLefschetzFibrationOn I σ p U) {x : M}
    (hx : x ∈ U) (hreg : Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) p x))
    {u : horizontalSubspace h.isSymplectic.isNondegenerate p x} {c : ℂ} :
    u = h.horizontalLiftEquiv hx hreg c ↔ mfderiv I 𝓘(ℝ, ℂ) p x (u : TangentSpace I x) = c :=
  ⟨fun hu ↦ hu ▸ h.mfderiv_horizontalLiftEquiv hx hreg c,
    fun hu ↦ (h.bijective_mfderiv_restrict_horizontal hx hreg).1
      (hu.trans (h.mfderiv_horizontalLiftEquiv hx hreg c).symm)⟩

end IsSymplecticLefschetzFibrationOn

end GeneralManifold

/-- Vertical subspace of `TauCeti.productFibration n` equals `TauCeti.productVerticalSubspace n`. -/
theorem verticalSubspace_productFibration_eq (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    verticalSubspace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (productFibration n) z =
      productVerticalSubspace n z := by
  ext v
  let v' : EuclideanSpace ℂ (Fin n) := v
  rw [mem_verticalSubspace_iff]
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, ℂ) (productFibration n) z v =
      fderiv ℝ (productFibration n) z v' := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [hmf]
  exact (mem_productVerticalSubspace_iff z v').symm

/-- **Concrete symplectic Lefschetz fibration witness (`TauCeti.productFibration`).** For every
$n \in \mathbb{N}$ (in particular $n = 2$, $(z_0, z_1) \mapsto z_0 z_1$ on $\mathbb{C}^2$),
`productFibration n` is a symplectic Lefschetz fibration on `univ` (hence on `{0}ᶜ` and on
`{z | productFibration n z ≠ 0}`). -/
theorem isSymplecticLefschetzFibrationOn_productFibration (n : ℕ) :
    IsSymplecticLefschetzFibrationOn 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      (stdComplexEuclideanSymplecticForm n).constSmooth (productFibration n) univ where
  isSymplectic := (stdComplexEuclideanSymplecticForm n).isSymplectic_constSmooth
  contMDiff := contDiff_real_productFibration.contMDiff
  isCompl_vertical_horizontal z _ _ := by
    refine SymplecticForm.IsSymplectic.isCompl ?_
    rw [SymplecticForm.isSymplectic_iff_disjoint, disjoint_iff_inf_le]
    intro u ⟨hu_vert, hu_orth⟩
    let u' : EuclideanSpace ℂ (Fin n) := u
    let iu : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z := Complex.I • u'
    have hI_vert : iu ∈ verticalSubspace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (productFibration n) z := by
      rw [verticalSubspace_productFibration_eq] at hu_vert ⊢
      exact I_smul_mem_productVerticalSubspace hu_vert
    have h0 := (SymplecticForm.mem_orthogonal_iff'.mp hu_orth) iu hI_vert
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at h0
    have h1 : stdComplexEuclideanSymplecticForm n u' (Complex.I • u') = 0 :=
      ((stdComplexEuclideanSymplecticForm n).constSmooth_apply z u' (Complex.I • u')).symm.trans h0
    rw [stdComplexEuclideanSymplecticForm_I_smul_right, realInnerC_self, sq_eq_zero_iff,
      norm_eq_zero] at h1
    exact h1

/-- Specialization of `isSymplecticLefschetzFibrationOn_productFibration` to the standard local
Lefschetz model $(z_0, z_1) \mapsto z_0 z_1$ on $\mathbb{C}^2 \setminus \{0\}$. -/
theorem isSymplecticLefschetzFibrationOn_productFibration_two :
    IsSymplecticLefschetzFibrationOn 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))
      (stdComplexEuclideanSymplecticForm 2).constSmooth (productFibration 2) ({0}ᶜ) :=
  (isSymplecticLefschetzFibrationOn_productFibration 2).mono (subset_univ _)

/-- Away from the critical level $\{z \mid p(z) = 0\}$ ($n \ge 1$), the symplectic horizontal
subspace of `productFibration n` coincides with `TauCeti.productHorizontalSubspace n z`, and
`horizontalLiftEquiv` agrees with `TauCeti.productHorizontalLift n z`. -/
theorem horizontalLiftEquiv_productFibration_eq {n : ℕ} (hn : 1 ≤ n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : productFibration n z ≠ 0)
    (hreg : Function.Surjective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ, ℂ) (productFibration n) z))
    (w : ℂ) :
    (((isSymplecticLefschetzFibrationOn_productFibration n).horizontalLiftEquiv
      (mem_univ z) hreg w :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z) : EuclideanSpace ℂ (Fin n)) =
      productHorizontalLift n z w := by
  let u_h : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) z := productHorizontalLift n z w
  have hmem : u_h ∈ horizontalSubspace
      (stdComplexEuclideanSymplecticForm n).isSymplectic_constSmooth.isNondegenerate
      (productFibration n) z := by
    rw [mem_horizontalSubspace_iff]
    intro v hv
    rw [verticalSubspace_productFibration_eq] at hv
    have hconst := (stdComplexEuclideanSymplecticForm n).constSmooth_apply z u_h v
    rw [SmoothBundleForm.eval₂_apply] at hconst
    exact hconst.trans (stdComplexEuclideanSymplecticForm_eq_zero_of_mem_horizontal_of_mem_vertical
      hz (productHorizontalLift_mem_productHorizontalSubspace n z w) hv)
  have heq : (⟨u_h, hmem⟩ : horizontalSubspace _ (productFibration n) z) =
      (isSymplecticLefschetzFibrationOn_productFibration n).horizontalLiftEquiv
        (mem_univ z) hreg w := by
    rw [IsSymplecticLefschetzFibrationOn.eq_horizontalLiftEquiv_iff]
    rw [mfderiv_eq_fderiv]
    exact fderiv_real_productFibration_productHorizontalLift hn hz w
  exact (congrArg (fun u ↦ (u.1 : EuclideanSpace ℂ (Fin n))) heq).symm

end SymplecticLefschetzFibration

end Symplectic
