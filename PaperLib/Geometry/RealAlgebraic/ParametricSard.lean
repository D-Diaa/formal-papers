module

public import PaperLib.Geometry.RealAlgebraic.SemialgebraicSard
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Analytic.Submanifold
import PaperLib.Geometry.RealAlgebraic.CellDecomposition
import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Submanifold.Product
import TauCeti.Analysis.Calculus.FDeriv.CriticalSet
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Parametric Semialgebraic Sard Theorem and Regular-Value Transversality

This module develops regular values on embedded semialgebraic real-analytic submanifolds,
Lebesgue measure nullity of lower-dimensional semialgebraic sets, parametric regular-value
transversality, and finiteness of regular fibers in equal dimension:

1. **Regular values on submanifolds (`Semialgebraic.IsRegularValueOn`)**:
   a point `y ∈ Fin q → ℝ` is a regular value of `g : (Fin p → ℝ) → (Fin q → ℝ)` restricted to
   `V ⊆ Fin p → ℝ` into `N ⊆ Fin q → ℝ` if every preimage `x ∈ V` with `g x = y` is a submersion
   point (`Semialgebraic.isSubmersionPoint V N g x`).
2. **Lebesgue nullity of lower-dimensional semialgebraic sets
   (`Semialgebraic.volume_eq_zero_of_semialgebraicDim_lt`)**:
   using the Nash open-hypercube cell decomposition
   (`TauCeti.IsSemialgebraic.exists_nash_openCube_partition`), every semialgebraic subset
   `K ⊆ Fin m → ℝ` with `TauCeti.semialgebraicDim K < m` has empty interior and product Lebesgue
   measure zero (`MeasureTheory.volume K = 0`).
3. **Parametric Semialgebraic Sard Theorem
   (`Semialgebraic.exists_open_dense_semialgebraic_regularValues_param`,
   `Semialgebraic.exists_open_dense_semialgebraic_regularValues_param_of_contDiffOn`)**:
   if `V ⊆ Fin p → ℝ` is a `dV`-dimensional semialgebraic analytic submanifold and
   `Φ : (Fin m → ℝ) → (Fin p → ℝ) → (Fin q → ℝ)` has uncurried form
   `Φ_uncurry z := Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m)` real-analytic (`ContDiff ℝ ω` or
   `ContDiffOn ℝ ω` on an open neighborhood of `univ ×ˢ V`) and semialgebraic on `univ ×ˢ V`, with
   `y₀ : Fin q → ℝ` a regular value of `Φ_uncurry` on `univ ×ˢ V`, then there exists an open,
   dense, semialgebraic parameter set `O ⊆ Fin m → ℝ` whose complement `univ \ O` has
   semialgebraic dimension `< m` and Lebesgue measure zero, such that `y₀` is a regular value of
   `Φ c` on `V` for every `c ∈ O`.
4. **Finiteness of regular fibers in equal dimension
   (`Semialgebraic.finite_zeroSet_of_isRegularValueOn_eq_dim`)**:
   if `V ⊆ Fin p → ℝ` is a `d`-dimensional semialgebraic analytic submanifold and
   `g : (Fin p → ℝ) → (Fin d → ℝ)` is `C¹` and semialgebraic on `V` with regular value `y₀`, then
   `{x ∈ V | g x = y₀}` is finite.

## Main declarations

- `Semialgebraic.IsRegularValueOn`, `Semialgebraic.isRegularValueOn_def`,
  `Semialgebraic.isRegularValueOn_iff`,
  `Semialgebraic.isRegularValueOn_iff_notMem_semialgebraicCritValues`,
  `Semialgebraic.isRegularValueOn_univ_iff`, `Semialgebraic.isRegularValueOn_of_disjoint`,
  `Semialgebraic.isRegularValueOn_congr_of_isOpen`
- `Semialgebraic.volume_eq_zero_of_semialgebraicDim_lt`
- `Semialgebraic.exists_open_dense_semialgebraic_regularValues_param_of_contDiffOn`,
  `Semialgebraic.exists_open_dense_semialgebraic_regularValues_param`
- `Semialgebraic.finite_zeroSet_of_isRegularValueOn_eq_dim`
- `Semialgebraic.isRegularValueOn_parabola_family_witness`,
  `Semialgebraic.finite_zeroSet_sq_sub_one_fin_one`
-/

public section

open Filter Function MeasureTheory Module MvPolynomial RealAlgebraic Set TauCeti Topology
open scoped ContDiff

namespace Semialgebraic

/-! ### Regular values on embedded submanifolds -/

section RegularValue

variable {p q : ℕ} {V : Set (Fin p → ℝ)} {N : Set (Fin q → ℝ)}
  {g g' : (Fin p → ℝ) → (Fin q → ℝ)} {y : Fin q → ℝ}

/-- A point `y : Fin q → ℝ` is a **regular value** of `g : (Fin p → ℝ) → (Fin q → ℝ)` restricted
to `V ⊆ Fin p → ℝ` into `N ⊆ Fin q → ℝ` if every preimage point `x ∈ V` with `g x = y` is a
submersion point of `g` from `V` to `N`. -/
def IsRegularValueOn (V : Set (Fin p → ℝ)) (N : Set (Fin q → ℝ))
    (g : (Fin p → ℝ) → (Fin q → ℝ)) (y : Fin q → ℝ) : Prop :=
  ∀ x ∈ V, g x = y → isSubmersionPoint V N g x

/-- Definitional expansion of `Semialgebraic.IsRegularValueOn`. -/
theorem isRegularValueOn_def (V : Set (Fin p → ℝ)) (N : Set (Fin q → ℝ))
    (g : (Fin p → ℝ) → (Fin q → ℝ)) (y : Fin q → ℝ) :
    IsRegularValueOn V N g y ↔ ∀ x ∈ V, g x = y → isSubmersionPoint V N g x := by rfl

/-- Characterization of `Semialgebraic.IsRegularValueOn` by tangency surjectivity on fibers. -/
@[simp, grind =]
theorem isRegularValueOn_iff :
    IsRegularValueOn V N g y ↔ ∀ x ∈ V, g x = y → isSubmersionPoint V N g x := by rfl

/-- A value `y : Fin q → ℝ` is regular on `V` into `N` if and only if it lies outside the
critical-value set `Semialgebraic.semialgebraicCritValues V N g`. -/
theorem isRegularValueOn_iff_notMem_semialgebraicCritValues :
    IsRegularValueOn V N g y ↔ y ∉ semialgebraicCritValues V N g :=
  notMem_semialgebraicCritValues_iff.symm

/-- When the target is `Set.univ`, `y` is a regular value of `g` on `V` if and only if
`fderiv ℝ g x` maps `smoothTangentSubspace V x` surjectively onto `Fin q → ℝ` at every
`x ∈ V` with `g x = y`. -/
theorem isRegularValueOn_univ_iff :
    IsRegularValueOn V univ g y ↔
      ∀ x ∈ V, g x = y → ∀ w : Fin q → ℝ, ∃ v ∈ smoothTangentSubspace V x, fderiv ℝ g x v = w := by
  simp only [isRegularValueOn_iff, isSubmersionPoint_iff, smoothTangentSubspace_univ,
    Submodule.mem_top, true_implies]
  exact ⟨fun h x hx hgx ↦ (h x hx hgx).2, fun h x hx hgx ↦ ⟨hx, h x hx hgx⟩⟩

/-- Any value `y` missed by `g '' V` is vacuously a regular value of `g` on `V`. -/
theorem isRegularValueOn_of_disjoint (h : ∀ x ∈ V, g x ≠ y) :
    IsRegularValueOn V N g y :=
  fun x hx hgx ↦ False.elim (h x hx hgx)

/-- Local congruence of `IsRegularValueOn` for maps agreeing on an open neighborhood `U` of `V`. -/
theorem isRegularValueOn_congr_of_isOpen {U : Set (Fin p → ℝ)} (hU : IsOpen U) (hVU : V ⊆ U)
    (hgg' : EqOn g g' U) :
    IsRegularValueOn V N g y ↔ IsRegularValueOn V N g' y := by
  refine forall₂_congr fun x hx ↦ ?_
  have hev : g =ᶠ[𝓝 x] g' := eventuallyEq_of_mem (hU.mem_nhds (hVU hx)) hgg'
  have hgx : g x = g' x := hgg' (hVU hx)
  simp only [hgx, isSubmersionPoint_iff, hev.fderiv_eq]

end RegularValue

/-! ### Lebesgue nullity of lower-dimensional semialgebraic sets -/

section VolumeZero

private lemma not_isNashDiffeomorphismOn_openCube_of_interior_eq_empty
    {m : ℕ} {M : Set (Fin m → ℝ)} {φ : (Fin m → ℝ) → Fin m → ℝ}
    (hφ : IsNashDiffeomorphismOn m m φ (openCube m) M) (hint : _root_.interior M = ∅) :
    False := by
  have han : AnalyticOnNhd ℝ φ (openCube m) :=
    hφ.analyticOnNhd_of_isOpen (isOpen_openCube m)
  have h0 : (0 : Fin m → ℝ) ∈ openCube m := zero_mem_openCube m
  have hinj : Injective (fderiv ℝ φ 0) :=
    hφ.injective_fderiv_of_isOpen (isOpen_openCube m) h0
  let A : (Fin m → ℝ) ≃L[ℝ] Fin m → ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ φ 0).toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  have hAd : fderiv ℝ φ 0 = (A : (Fin m → ℝ) →L[ℝ] Fin m → ℝ) := by ext; rfl
  obtain ⟨e, he_coe, h0e, he_sub, _, _⟩ :=
    (han 0 h0).exists_openPartialHomeomorph (L := A) hAd ((isOpen_openCube m).mem_nhds h0)
  have hφ0_tgt : φ 0 ∈ e.target := by
    rw [← he_coe]
    exact e.map_source h0e
  have himg_nhds : φ '' openCube m ∈ 𝓝 (φ 0) := by
    refine Filter.mem_of_superset (e.open_target.mem_nhds hφ0_tgt) ?_
    rintro y hy
    refine ⟨e.symm y, he_sub (e.map_target hy), ?_⟩
    rw [← he_coe]
    exact e.right_inv hy
  rw [hφ.bijOn.image_eq] at himg_nhds
  have h0_int : φ 0 ∈ _root_.interior M := mem_interior_iff_mem_nhds.2 himg_nhds
  rw [hint] at h0_int
  exact notMem_empty _ h0_int

private lemma volume_image_openCube_eq_zero_of_lt
    {d m : ℕ} (hdm : d < m) {φ : (Fin d → ℝ) → Fin m → ℝ}
    (hcont : ContDiffOn ℝ ω φ (openCube d)) :
    volume (φ '' openCube d) = 0 := by
  have hcrit : openCube d ⊆ openCube d ∩ {u | ¬ Surjective (fderiv ℝ φ u)} := by
    intro u hu
    refine ⟨hu, fun hsurj ↦ ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ φ u).toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega
  exact measure_mono_null (Set.image_mono hcrit)
    (addHaar_image_criticalPoints_eq_zero volume
      (fun _ hu ↦ hcont.contDiffAt ((isOpen_openCube d).mem_nhds hu)) le_top)

/-- **Lebesgue nullity of lower-dimensional semialgebraic sets.** Every semialgebraic subset
`K ⊆ Fin m → ℝ` whose semialgebraic dimension satisfies `TauCeti.semialgebraicDim K < m` has
product Lebesgue measure `MeasureTheory.volume K = 0`. -/
theorem volume_eq_zero_of_semialgebraicDim_lt {m : ℕ} {K : Set (Fin m → ℝ)}
    (hKs : IsSemialgebraic K) (hKdim : semialgebraicDim K < (m : WithBot ℕ∞)) :
    volume K = 0 := by
  have hint_empty : _root_.interior K = ∅ := by
    by_contra hne
    have heq : semialgebraicDim K = m :=
      hKs.semialgebraicDim_eq_natCast_iff_interior_nonempty.2
        (nonempty_iff_ne_empty.2 hne)
    rw [heq] at hKdim
    exact lt_irrefl _ hKdim
  obtain ⟨k, d, M, φ, hK_eq, _, hdi_le, _, _, hφ_diff⟩ := hKs.exists_nash_openCube_partition
  rw [hK_eq]
  refine measure_iUnion_null fun i ↦ ?_
  have hMi_sub : M i ⊆ K := hK_eq ▸ subset_iUnion M i
  by_cases hdi_eq : d i = m
  · exfalso
    have hdi_eq' := hdi_eq
    subst hdi_eq'
    have hint_Mi : _root_.interior (M i) = ∅ :=
      eq_empty_of_subset (interior_mono hMi_sub) hint_empty
    exact not_isNashDiffeomorphismOn_openCube_of_interior_eq_empty (hφ_diff i) hint_Mi
  · have hdi_lt : d i < m := Nat.lt_of_le_of_ne (hdi_le i) hdi_eq
    rw [← (hφ_diff i).bijOn.image_eq]
    exact volume_image_openCube_eq_zero_of_lt hdi_lt
      ((hφ_diff i).contDiffOn_of_isOpen (isOpen_openCube (d i)))

end VolumeZero

/-! ### Parametric Semialgebraic Sard Theorem -/

section ParametricSard

private noncomputable def appendLeftCLM (m p : ℕ) : (Fin m → ℝ) →L[ℝ] Fin (m + p) → ℝ where
  toFun a := Fin.append a 0
  map_add' a₁ a₂ := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp
  map_smul' r a := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp
  cont := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
    · simp only [Fin.append_left]
      exact continuous_apply j
    · simp only [Fin.append_right, Pi.zero_apply]
      exact continuous_const

private noncomputable def appendRightCLM (m p : ℕ) : (Fin p → ℝ) →L[ℝ] Fin (m + p) → ℝ where
  toFun b := Fin.append 0 b
  map_add' b₁ b₂ := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp
  map_smul' r b := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp
  cont := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
    · simp only [Fin.append_left, Pi.zero_apply]
      exact continuous_const
    · simp only [Fin.append_right]
      exact continuous_apply k

private noncomputable def projLeftCLM (m p : ℕ) : (Fin (m + p) → ℝ) →L[ℝ] Fin m → ℝ where
  toFun z := z ∘ Fin.castAdd p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Fin.castAdd p i)

private noncomputable def projRightCLM (m p : ℕ) : (Fin (m + p) → ℝ) →L[ℝ] Fin p → ℝ where
  toFun z := z ∘ Fin.natAdd m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (Fin.natAdd m j)

private lemma append_eq_appendLeft_add_appendRight {m p : ℕ} (c : Fin m → ℝ) (x : Fin p → ℝ) :
    Fin.append c x = appendLeftCLM m p c + appendRightCLM m p x := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp [appendLeftCLM, appendRightCLM]

private lemma eq_appendLeft_add_appendRight {m p : ℕ} (v : Fin (m + p) → ℝ) :
    v = appendLeftCLM m p (v ∘ Fin.castAdd p) + appendRightCLM m p (v ∘ Fin.natAdd m) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp [appendLeftCLM, appendRightCLM]

private lemma append_comp_castAdd {m p : ℕ} (c : Fin m → ℝ) (x : Fin p → ℝ) :
    Fin.append c x ∘ Fin.castAdd p = c := by
  ext j; simp

private lemma append_comp_natAdd {m p : ℕ} (c : Fin m → ℝ) (x : Fin p → ℝ) :
    Fin.append c x ∘ Fin.natAdd m = x := by
  ext k; simp

private lemma mem_smoothTangentSubspace_prod_iff
    {m p : ℕ} {V : Set (Fin p → ℝ)} {c : Fin m → ℝ} {x : Fin p → ℝ} (hx : x ∈ V)
    {v : Fin (m + p) → ℝ} :
    v ∈ smoothTangentSubspace {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V} (Fin.append c x) ↔
      v ∘ Fin.natAdd m ∈ smoothTangentSubspace V x := by
  let W : Set (Fin (m + p) → ℝ) := {z | z ∘ Fin.natAdd m ∈ V}
  have hzW : Fin.append c x ∈ W := by simp [W, append_comp_natAdd, hx]
  refine ⟨fun hv ↦ ?_, fun hu ↦ ?_⟩
  · have hmaps : MapsTo (projRightCLM m p) W V := fun z hz ↦ hz
    have himg := image_smoothTangentSubspace_subset_of_differentiableAt
      (projRightCLM m p).differentiableAt hmaps.image_subset ⟨v, hv, rfl⟩
    rw [(projRightCLM m p).fderiv] at himg
    simpa [projRightCLM, append_comp_natAdd] using himg
  · have hleft :
        appendLeftCLM m p (v ∘ Fin.castAdd p) ∈ smoothTangentSubspace W (Fin.append c x) := by
      let f₁ : (Fin m → ℝ) → Fin (m + p) → ℝ := fun a ↦ Fin.append c x + appendLeftCLM m p (a - c)
      have hf₁_maps : MapsTo f₁ univ W := by
        intro a _
        change (Fin.append c x + appendLeftCLM m p (a - c)) ∘ Fin.natAdd m ∈ V
        have hcomp : (Fin.append c x + appendLeftCLM m p (a - c)) ∘ Fin.natAdd m = x := by
          ext k; simp [appendLeftCLM]
        rwa [hcomp]
      have hf₁_c : f₁ c = Fin.append c x := by simp [f₁]
      have hf₁_fd : HasFDerivAt f₁ (appendLeftCLM m p) c := by
        simpa [f₁] using (appendLeftCLM m p).hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const c)
      have himg := image_smoothTangentSubspace_subset_of_hasFDerivAt hf₁_fd hf₁_maps.image_subset
        ⟨v ∘ Fin.castAdd p, by simp, rfl⟩
      rw [hf₁_fd.fderiv, hf₁_c] at himg
      exact himg
    have hright :
        appendRightCLM m p (v ∘ Fin.natAdd m) ∈ smoothTangentSubspace W (Fin.append c x) := by
      let f₂ : (Fin p → ℝ) → Fin (m + p) → ℝ := fun b ↦ Fin.append c x + appendRightCLM m p (b - x)
      have hf₂_maps : MapsTo f₂ V W := by
        intro b hb
        change (Fin.append c x + appendRightCLM m p (b - x)) ∘ Fin.natAdd m ∈ V
        have hcomp : (Fin.append c x + appendRightCLM m p (b - x)) ∘ Fin.natAdd m = b := by
          ext k; simp [appendRightCLM]
        rwa [hcomp]
      have hf₂_x : f₂ x = Fin.append c x := by simp [f₂]
      have hf₂_fd : HasFDerivAt f₂ (appendRightCLM m p) x := by
        simpa [f₂] using (appendRightCLM m p).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
      have himg := image_smoothTangentSubspace_subset_of_hasFDerivAt hf₂_fd hf₂_maps.image_subset
        ⟨v ∘ Fin.natAdd m, hu, rfl⟩
      rw [hf₂_fd.fderiv, hf₂_x] at himg
      exact himg
    rw [eq_appendLeft_add_appendRight v]
    exact Submodule.add_mem _ hleft hright

private lemma levelSet_isAnalyticSubmanifold_and_tangent
    {m p q dV : ℕ} {V : Set (Fin p → ℝ)} (hVa : IsAnalyticSubmanifold dV V)
    {Φu : (Fin (m + p) → ℝ) → Fin q → ℝ} {U : Set (Fin (m + p) → ℝ)}
    (hUo : IsOpen U)
    (hWU : {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V} ⊆ U)
    (hΦ_an : AnalyticOnNhd ℝ Φu U)
    {y₀ : Fin q → ℝ}
    (hy₀ : IsRegularValueOn {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V} univ Φu y₀)
    (hMne : {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V ∧ Φu z = y₀}.Nonempty) :
    q ≤ m + dV ∧
      IsAnalyticSubmanifold (m + dV - q)
        {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V ∧ Φu z = y₀} ∧
      ∀ z ∈ {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V ∧ Φu z = y₀},
        smoothTangentSubspace {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V ∧ Φu z = y₀} z =
          smoothTangentSubspace {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V} z ⊓
            LinearMap.ker (fderiv ℝ Φu z).toLinearMap := by
  let W : Set (Fin (m + p) → ℝ) := {z | z ∘ Fin.natAdd m ∈ V}
  let M : Set (Fin (m + p) → ℝ) := {z | z ∘ Fin.natAdd m ∈ V ∧ Φu z = y₀}
  have hWa : IsAnalyticSubmanifold (m + dV) W := by
    convert (isOpen_univ.isAnalyticSubmanifold univ_nonempty).prod hVa using 1
    ext z
    simp only [W, Set.mem_ofPred_eq, mem_univ, true_and]
    rfl
  obtain ⟨z₀, hz₀M⟩ := hMne
  have hsurj_W : ∀ z ∈ M, ∀ w : Fin q → ℝ,
      ∃ v ∈ smoothTangentSubspace W z, fderiv ℝ Φu z v = w := by
    intro z hzM w
    obtain ⟨_, hw⟩ := isSubmersionPoint_iff.1 (hy₀ z hzM.1 hzM.2)
    simpa using hw w
  have hq_le : q ≤ m + dV := by
    let L : smoothTangentSubspace W z₀ →ₗ[ℝ] Fin q → ℝ :=
      (fderiv ℝ Φu z₀).toLinearMap.domRestrict (smoothTangentSubspace W z₀)
    have hL_surj : Surjective L := fun w ↦ by
      obtain ⟨v, hv, hvw⟩ := hsurj_W z₀ hz₀M w
      exact ⟨⟨v, hv⟩, hvw⟩
    have hle := LinearMap.finrank_range_le L
    rw [LinearMap.range_eq_top.2 hL_surj, finrank_top, Module.finrank_fin_fun,
      finrank_smoothTangentSubspace hWa hz₀M.1] at hle
    exact hle
  have hdV_le : dV ≤ p := hVa.le
  have hq_le_mp : q ≤ m + p := by omega
  let U₀ : Set (Fin (m + p) → ℝ) := U ∩ {z | Surjective (fderiv ℝ Φu z)}
  have hU₀o : IsOpen U₀ :=
    (hΦ_an.fderiv_of_isOpen hUo).continuousOn.isOpen_inter_preimage hUo isOpen_setOf_surjective
  have hΦ_an₀ : AnalyticOnNhd ℝ Φu U₀ := fun z hz ↦ hΦ_an z hz.1
  have hMU₀ : M ⊆ U₀ := by
    intro z hzM
    refine ⟨hWU hzM.1, fun w ↦ ?_⟩
    obtain ⟨v, _, hvw⟩ := hsurj_W z hzM w
    exact ⟨v, hvw⟩
  let S₂ : Set (Fin (m + p) → ℝ) := {z ∈ U₀ | Φu z = y₀}
  have hS₂_surj : ∀ z ∈ U₀, Φu z = y₀ → Surjective (fderiv ℝ Φu z) := fun _ hz _ ↦ hz.2
  have hS₂a : IsAnalyticSubmanifold (m + p - q) S₂ :=
    isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv hq_le_mp hU₀o hΦ_an₀
      ⟨z₀, hMU₀ hz₀M, hz₀M.2⟩ hS₂_surj
  have hM_eq : M = W ∩ S₂ := by
    ext z
    exact ⟨fun hzM ↦ ⟨hzM.1, hMU₀ hzM, hzM.2⟩, fun ⟨hzW, _, hΦz⟩ ↦ ⟨hzW, hΦz⟩⟩
  have htrans : ∀ z ∈ W ∩ S₂,
      submanifoldTangentSpace ℝ (m + dV) W z ⊔
        submanifoldTangentSpace ℝ (m + p - q) S₂ z = ⊤ := by
    intro z hzWS
    have hzM : z ∈ M := hM_eq.symm ▸ hzWS
    rw [← smoothTangentSubspace_eq_submanifoldTangentSpace hWa z,
      submanifoldTangentSpace_setOf_eq_of_surjective_fderiv hq_le_mp hU₀o hΦ_an₀ hS₂_surj
        hzWS.2.1 hzWS.2.2,
      eq_top_iff]
    intro v _
    obtain ⟨v₁, hv₁W, hv₁_eq⟩ := hsurj_W z hzM (fderiv ℝ Φu z v)
    have hv₂K : v - v₁ ∈ LinearMap.ker (fderiv ℝ Φu z).toLinearMap := by
      simp [LinearMap.mem_ker, map_sub, hv₁_eq]
    have hv_decomp : v = v₁ + (v - v₁) := (add_sub_cancel v₁ v).symm
    rw [hv_decomp]
    exact Submodule.add_mem_sup hv₁W hv₂K
  have hdim_eq : (m + dV) + (m + p - q) - (m + p) = m + dV - q := by omega
  have hMa : IsAnalyticSubmanifold (m + dV - q) M := by
    rw [hM_eq, ← hdim_eq]
    exact hWa.inter_of_sup_tangentSpace_eq_top hS₂a (hM_eq ▸ ⟨z₀, hz₀M⟩) htrans
  refine ⟨hq_le, hMa, fun z hzM ↦ ?_⟩
  have hzWS : z ∈ W ∩ S₂ := hM_eq ▸ hzM
  rw [smoothTangentSubspace_eq_submanifoldTangentSpace hMa z, hM_eq, ← hdim_eq,
    hWa.submanifoldTangentSpace_inter_of_sup_eq_top hS₂a htrans hzWS,
    ← smoothTangentSubspace_eq_submanifoldTangentSpace hWa z,
    submanifoldTangentSpace_setOf_eq_of_surjective_fderiv hq_le_mp hU₀o hΦ_an₀ hS₂_surj
      hzWS.2.1 hzWS.2.2]

/-- **Parametric Semialgebraic Sard Theorem (ambient-open analytic version).** Let
`V ⊆ Fin p → ℝ` be a `dV`-dimensional semialgebraic real-analytic submanifold, and let
`Φ : (Fin m → ℝ) → (Fin p → ℝ) → (Fin q → ℝ)` have uncurried map
`Φ_uncurry z := Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m)` of class `C^ω` (`ContDiffOn ℝ ω`) on an
open neighborhood `U` of `{z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V}` and semialgebraic on
`{z | z ∘ Fin.natAdd m ∈ V}`. If `y₀ : Fin q → ℝ` is a regular value of `Φ_uncurry` on
`{z | z ∘ Fin.natAdd m ∈ V}`, then there exists an open, dense, semialgebraic parameter set
`O ⊆ Fin m → ℝ` whose complement has semialgebraic dimension `< m` and Lebesgue measure `0`, such
that `y₀` is a regular value of `Φ c` on `V` for every `c ∈ O`. -/
theorem exists_open_dense_semialgebraic_regularValues_param_of_contDiffOn
    {m p q dV : ℕ} {V : Set (Fin p → ℝ)}
    (hVa : IsAnalyticSubmanifold dV V) (hVs : IsSemialgebraic V)
    {Φ : (Fin m → ℝ) → (Fin p → ℝ) → (Fin q → ℝ)}
    {U : Set (Fin (m + p) → ℝ)} (hUo : IsOpen U)
    (hWU : {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V} ⊆ U)
    (hΦ_smooth : ContDiffOn ℝ ω
      (fun z : Fin (m + p) → ℝ ↦ Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m)) U)
    (hΦ_sa : IsSemialgebraicOn
      (fun z : Fin (m + p) → ℝ ↦ Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m))
      {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V})
    {y₀ : Fin q → ℝ}
    (hy₀ : IsRegularValueOn {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V} univ
      (fun z ↦ Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m)) y₀) :
    ∃ O : Set (Fin m → ℝ),
      IsOpen O ∧ Dense O ∧ IsSemialgebraic O ∧
        semialgebraicDim (univ \ O) < (m : WithBot ℕ∞) ∧
        volume (univ \ O) = 0 ∧
        ∀ c ∈ O, IsRegularValueOn V univ (Φ c) y₀ := by
  let Φu : (Fin (m + p) → ℝ) → Fin q → ℝ :=
    fun z ↦ Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m)
  let W : Set (Fin (m + p) → ℝ) := {z | z ∘ Fin.natAdd m ∈ V}
  let M : Set (Fin (m + p) → ℝ) := {z | z ∘ Fin.natAdd m ∈ V ∧ Φu z = y₀}
  by_cases hMne : M.Nonempty
  · have hWs : IsSemialgebraic W := hVs.preimage_comp (Fin.natAdd m)
    have hMs : IsSemialgebraic M := by
      have heq : M = W ∩ {z | Φu z = (fun _ : Fin (m + p) → ℝ ↦ y₀) z} := rfl
      rw [heq]
      exact hΦ_sa.isSemialgebraic_inter_setOf_eq (isSemialgebraicOn_const y₀ hWs)
    have hΦ_an : AnalyticOnNhd ℝ Φu U :=
      fun z hz ↦ (hΦ_smooth.contDiffAt (hUo.mem_nhds hz)).analyticAt
    obtain ⟨_, hMa, htanM⟩ :=
      levelSet_isAnalyticSubmanifold_and_tangent hVa hUo hWU hΦ_an hy₀ hMne
    let π : (Fin (m + p) → ℝ) → Fin m → ℝ := projLeftCLM m p
    have hNa : IsAnalyticSubmanifold m (univ : Set (Fin m → ℝ)) :=
      isOpen_univ.isAnalyticSubmanifold univ_nonempty
    have hπ_sa : IsSemialgebraicOn π M := by
      have heq : π = fun (z : Fin (m + p) → ℝ) (i : Fin m) ↦
          eval z (MvPolynomial.X (Fin.castAdd p i)) := by
        ext z i; simp [π, projLeftCLM]
      rw [heq]
      exact isSemialgebraicOn_eval _ hMs
    have hπ_smooth : ∀ z ∈ M, ContDiffAt ℝ ω π z := fun z _ ↦ (projLeftCLM m p).contDiff.contDiffAt
    obtain ⟨hOs, _, hO_rel, _, hO_dense, hO_comp_dim, hO_reg⟩ :=
      exists_open_dense_semialgebraic_regularValues hMa hNa isSemialgebraic_univ
        (mapsTo_univ π M) hπ_sa hπ_smooth le_top
    set O : Set (Fin m → ℝ) := univ \ closure (semialgebraicCritValues M univ π)
    have hO_open : IsOpen O := by
      rw [isOpen_induced_iff] at hO_rel
      obtain ⟨V', hV'o, hV'eq⟩ := hO_rel
      have heq : O = V' := by
        ext c
        have hmem : (⟨c, mem_univ c⟩ : (univ : Set (Fin m → ℝ))) ∈ Subtype.val ⁻¹' O ↔
            (⟨c, mem_univ c⟩ : (univ : Set (Fin m → ℝ))) ∈ Subtype.val ⁻¹' V' := by
          rw [hV'eq]
        simpa using hmem
      rwa [heq]
    refine ⟨O, hO_open, dense_iff_closure_eq.2 (univ_subset_iff.1 hO_dense), hOs,
      hO_comp_dim,
      volume_eq_zero_of_semialgebraicDim_lt (isSemialgebraic_univ.sdiff hOs) hO_comp_dim,
      fun c hcO x hxV hΦcx ↦ ?_⟩
    rw [isSubmersionPoint_iff]
    refine ⟨hxV, fun w _ ↦ ?_⟩
    let z : Fin (m + p) → ℝ := Fin.append c x
    have hzW : z ∈ W := by simp [W, z, append_comp_natAdd, hxV]
    have hzM : z ∈ M := ⟨hzW, by simp [Φu, z, append_comp_castAdd, append_comp_natAdd, hΦcx]⟩
    have hπz : π z = c := append_comp_castAdd c x
    obtain ⟨v₀, hv₀W, hv₀_eq⟩ :=
      (isRegularValueOn_univ_iff.1 hy₀) z hzW hzM.2 w
    let a₀ : Fin m → ℝ := v₀ ∘ Fin.castAdd p
    let u₀ : Fin p → ℝ := v₀ ∘ Fin.natAdd m
    have hu₀V : u₀ ∈ smoothTangentSubspace V x :=
      (mem_smoothTangentSubspace_prod_iff hxV).1 hv₀W
    obtain ⟨hsubm_π, _⟩ := hO_reg c hcO z hzM hπz
    obtain ⟨_, hπ_surj⟩ := isSubmersionPoint_iff.1 hsubm_π
    obtain ⟨ξ, hξM, hξ_proj⟩ := hπ_surj a₀ (by simp)
    rw [(projLeftCLM m p).fderiv] at hξ_proj
    have hξW : ξ ∈ smoothTangentSubspace W z := (htanM z hzM ▸ hξM).1
    have hξ_ker : fderiv ℝ Φu z ξ = 0 := (htanM z hzM ▸ hξM).2
    let u₁ : Fin p → ℝ := ξ ∘ Fin.natAdd m
    have hu₁V : u₁ ∈ smoothTangentSubspace V x :=
      (mem_smoothTangentSubspace_prod_iff hxV).1 hξW
    refine ⟨u₀ - u₁, Submodule.sub_mem _ hu₀V hu₁V, ?_⟩
    have hι₂_diff : appendRightCLM m p (u₀ - u₁) = v₀ - ξ := by
      have hξ_eq : ξ = appendLeftCLM m p a₀ + appendRightCLM m p u₁ := by
        rw [← hξ_proj]
        exact eq_appendLeft_add_appendRight ξ
      have hv₀_eq' : v₀ = appendLeftCLM m p a₀ + appendRightCLM m p u₀ :=
        eq_appendLeft_add_appendRight v₀
      rw [map_sub, hv₀_eq', hξ_eq]
      abel
    have hcomp_eq : Φ c = Φu ∘ fun b : Fin p → ℝ ↦ z + appendRightCLM m p (b - x) := by
      ext b
      have hb : z + appendRightCLM m p (b - x) = Fin.append c b := by
        ext i
        refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;> simp [z, appendRightCLM]
      simp only [Function.comp_apply, Φu, hb, append_comp_castAdd, append_comp_natAdd]
    have hfd_shift : HasFDerivAt (fun b : Fin p → ℝ ↦ z + appendRightCLM m p (b - x))
        (appendRightCLM m p) x := by
      simpa using (appendRightCLM m p).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    have hfd_Φu : HasFDerivAt Φu (fderiv ℝ Φu z) (z + appendRightCLM m p (x - x)) := by
      have hzx : z + appendRightCLM m p (x - x) = z := by simp
      rw [hzx]
      exact (hΦ_an z (hWU hzW)).differentiableAt.hasFDerivAt
    have hfd_Φc : HasFDerivAt (Φ c) ((fderiv ℝ Φu z).comp (appendRightCLM m p)) x := by
      rw [hcomp_eq]
      exact hfd_Φu.comp x hfd_shift
    rw [hfd_Φc.fderiv, ContinuousLinearMap.comp_apply, hι₂_diff, map_sub, hv₀_eq, hξ_ker, sub_zero]
  · refine ⟨univ, isOpen_univ, dense_univ, isSemialgebraic_univ, ?_, ?_, ?_⟩
    · rw [Set.sdiff_self, semialgebraicDim_empty]
      exact WithBot.bot_lt_coe (m : ℕ∞)
    · rw [Set.sdiff_self, measure_empty]
    · intro c _ x hxV hΦcx
      exfalso
      apply hMne
      refine ⟨Fin.append c x, ?_, ?_⟩
      · simp [append_comp_natAdd, hxV]
      · simp [Φu, append_comp_castAdd, append_comp_natAdd, hΦcx]

/-- **Parametric Semialgebraic Sard Theorem.** Let `V ⊆ Fin p → ℝ` be a `dV`-dimensional
semialgebraic real-analytic submanifold, and let `Φ : (Fin m → ℝ) → (Fin p → ℝ) → (Fin q → ℝ)`
have globally real-analytic (`ContDiff ℝ ω`) uncurried map
`Φ_uncurry z := Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m)` that is semialgebraic on
`{z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V}`. If `y₀ : Fin q → ℝ` is a regular value of
`Φ_uncurry` on `{z | z ∘ Fin.natAdd m ∈ V}`, then there exists an open, dense, semialgebraic
parameter set `O ⊆ Fin m → ℝ` whose complement has semialgebraic dimension `< m` and Lebesgue
measure `0`, such that `y₀` is a regular value of `Φ c` on `V` for every `c ∈ O`. -/
theorem exists_open_dense_semialgebraic_regularValues_param
    {m p q dV : ℕ} {V : Set (Fin p → ℝ)}
    (hVa : IsAnalyticSubmanifold dV V) (hVs : IsSemialgebraic V)
    {Φ : (Fin m → ℝ) → (Fin p → ℝ) → (Fin q → ℝ)}
    (hΦ_smooth : ContDiff ℝ ω
      (fun z : Fin (m + p) → ℝ ↦ Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m)))
    (hΦ_sa : IsSemialgebraicOn
      (fun z : Fin (m + p) → ℝ ↦ Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m))
      {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V})
    {y₀ : Fin q → ℝ}
    (hy₀ : IsRegularValueOn {z : Fin (m + p) → ℝ | z ∘ Fin.natAdd m ∈ V} univ
      (fun z ↦ Φ (z ∘ Fin.castAdd p) (z ∘ Fin.natAdd m)) y₀) :
    ∃ O : Set (Fin m → ℝ),
      IsOpen O ∧ Dense O ∧ IsSemialgebraic O ∧
        semialgebraicDim (univ \ O) < (m : WithBot ℕ∞) ∧
        volume (univ \ O) = 0 ∧
        ∀ c ∈ O, IsRegularValueOn V univ (Φ c) y₀ :=
  exists_open_dense_semialgebraic_regularValues_param_of_contDiffOn
    hVa hVs isOpen_univ (subset_univ _) hΦ_smooth.contDiffOn hΦ_sa hy₀

end ParametricSard

/-! ### Finiteness of regular fibers in equal dimension -/

section FiniteRegularFiber

private lemma isolated_in_zeroSet_of_isRegularValueOn_eq_dim
    {p d : ℕ} {V : Set (Fin p → ℝ)}
    (hVa : IsAnalyticSubmanifold d V)
    {g : (Fin p → ℝ) → Fin d → ℝ}
    (hg_smooth : ContDiff ℝ 1 g)
    {y₀ : Fin d → ℝ} (hy₀ : IsRegularValueOn V univ g y₀)
    {x₀ : Fin p → ℝ} (hx₀V : x₀ ∈ V) (hgx₀ : g x₀ = y₀) :
    ∃ U : Set (Fin p → ℝ), IsOpen U ∧ x₀ ∈ U ∧ {x ∈ V | g x = y₀} ∩ U = {x₀} := by
  obtain ⟨e, hx₀e, he⟩ := hVa.exists_isAnalyticChart x₀ hx₀V
  let u₀ : Fin d → ℝ := firstCoords ℝ p d (e x₀)
  let φ : (Fin d → ℝ) → Fin p → ℝ := fun u ↦ e.symm (firstCoords ℝ d p u)
  let h : (Fin d → ℝ) → Fin d → ℝ := g ∘ φ
  have hφ_an : AnalyticAt ℝ φ u₀ := he.analyticAt_symm_firstCoords hx₀e hx₀V
  have hφ_x₀ : φ u₀ = x₀ := he.symm_firstCoords_firstCoords_apply hx₀e hx₀V
  have hfd_g : HasFDerivAt g (fderiv ℝ g x₀) (φ u₀) :=
    hφ_x₀.symm ▸ (hg_smooth.differentiable one_ne_zero x₀).hasFDerivAt
  have hfd_φ : HasFDerivAt φ (fderiv ℝ φ u₀) u₀ := hφ_an.differentiableAt.hasFDerivAt
  have hh_fd : HasFDerivAt h ((fderiv ℝ g x₀).comp (fderiv ℝ φ u₀)) u₀ :=
    hfd_g.comp u₀ hfd_φ
  have hh_c1 : ContDiffAt ℝ 1 h u₀ :=
    (hg_smooth.contDiffAt).comp u₀ (hφ_an.contDiffAt (n := 1))
  have hh_strict : HasStrictFDerivAt h ((fderiv ℝ g x₀).comp (fderiv ℝ φ u₀)) u₀ :=
    hh_c1.hasStrictFDerivAt hh_fd one_ne_zero
  have hchain : fderiv ℝ h u₀ = (fderiv ℝ g x₀).comp (fderiv ℝ φ u₀) :=
    hh_fd.fderiv
  have hsurj : Surjective (fderiv ℝ h u₀) := by
    intro w
    obtain ⟨v, hvV, hvw⟩ := (isRegularValueOn_univ_iff.1 hy₀) x₀ hx₀V hgx₀ w
    have hv_curve : v ∈ curveTangentSet V x₀ :=
      (curveTangentSet_eq_smoothTangentSubspace hVa hx₀V).symm ▸ hvV
    rw [curveTangentSet_eq_range_of_isAnalyticChart he hx₀e hx₀V] at hv_curve
    obtain ⟨ξ, rfl⟩ := hv_curve
    refine ⟨ξ, ?_⟩
    rw [hchain, ContinuousLinearMap.comp_apply, hvw]
  have hinj : Injective (fderiv ℝ h u₀) :=
    LinearMap.injective_iff_surjective.2 hsurj
  let A : (Fin d → ℝ) ≃L[ℝ] Fin d → ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ h u₀).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hAd : HasStrictFDerivAt h (A : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) u₀ := by
    convert hh_strict using 1
    ext v i
    simp [A, hchain]
  let θ := hAd.toOpenPartialHomeomorph h
  have hu₀_θ : u₀ ∈ θ.source := hAd.mem_toOpenPartialHomeomorph_source
  let U : Set (Fin p → ℝ) := e.source ∩ (fun x ↦ firstCoords ℝ p d (e x)) ⁻¹' θ.source
  have hUo : IsOpen U :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (θ.open_source.preimage (firstCoords ℝ p d).continuous)
  refine ⟨U, hUo, ⟨hx₀e, hu₀_θ⟩, ?_⟩
  ext x
  refine ⟨fun ⟨⟨hxV, hgx⟩, hxe, hxθ⟩ ↦ ?_, fun hx_eq ↦ ?_⟩
  · rw [mem_singleton_iff]
    set u : Fin d → ℝ := firstCoords ℝ p d (e x)
    have hφu : φ u = x := he.symm_firstCoords_firstCoords_apply hxe hxV
    have hhu : h u = h u₀ := by
      change g (φ u) = g (φ u₀)
      rw [hφu, hφ_x₀, hgx, hgx₀]
    have hu_eq : u = u₀ := θ.injOn hxθ hu₀_θ hhu
    rw [← hφu, hu_eq, hφ_x₀]
  · rw [mem_singleton_iff] at hx_eq
    subst hx_eq
    exact ⟨⟨hx₀V, hgx₀⟩, hx₀e, hu₀_θ⟩

private lemma not_isolated_in_openCube_image
    {d p : ℕ} (hd : 0 < d) {M : Set (Fin p → ℝ)} {ψ : (Fin d → ℝ) → Fin p → ℝ}
    (hψ : IsNashDiffeomorphismOn d d ψ (openCube d) M)
    {U : Set (Fin p → ℝ)} (hUo : IsOpen U) (hψ0 : ψ 0 ∈ U) (hMU : M ∩ U = {ψ 0}) :
    False := by
  have h0_cube : (0 : Fin d → ℝ) ∈ openCube d := zero_mem_openCube d
  have hψ_cont : ContinuousOn ψ (openCube d) :=
    (hψ.contDiffOn_of_isOpen (isOpen_openCube d) (k := 1)).continuousOn
  have hnhds : ψ ⁻¹' U ∩ openCube d ∈ 𝓝 (0 : Fin d → ℝ) :=
    Filter.inter_mem
      ((hψ_cont.continuousAt ((isOpen_openCube d).mem_nhds h0_cube)).preimage_mem_nhds
        (hUo.mem_nhds hψ0))
      ((isOpen_openCube d).mem_nhds h0_cube)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨r, hr0, hball⟩ := hnhds
  let i₀ : Fin d := ⟨0, hd⟩
  let u : Fin d → ℝ := Pi.single i₀ (r / 2)
  have hu_ball : u ∈ Metric.ball (0 : Fin d → ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr0]
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [u, Pi.single_eq_same, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
      linarith
    · simp [u, Pi.single_eq_of_ne hi, hr0]
  obtain ⟨huU, hu_cube⟩ := hball hu_ball
  have huM : ψ u ∈ M := hψ.bijOn.mapsTo hu_cube
  have hu_eq : ψ u = ψ 0 := mem_singleton_iff.1 (hMU ▸ ⟨huM, huU⟩)
  have hu0 : u = 0 := hψ.bijOn.injOn hu_cube h0_cube hu_eq
  have hr_eq : r / 2 = 0 := by
    have := congrFun hu0 i₀
    simpa [u] using this
  linarith

/-- **Finiteness of regular fibers in equal dimension.** Let `V ⊆ Fin p → ℝ` be a `d`-dimensional
semialgebraic real-analytic submanifold, and let `g : (Fin p → ℝ) → Fin d → ℝ` be `C¹` and
semialgebraic on `V`. If `y₀ : Fin d → ℝ` is a regular value of `g` on `V`, then the fiber
`{x ∈ V | g x = y₀}` is finite. -/
theorem finite_zeroSet_of_isRegularValueOn_eq_dim
    {p d : ℕ} {V : Set (Fin p → ℝ)}
    (hVa : IsAnalyticSubmanifold d V) (hVs : IsSemialgebraic V)
    {g : (Fin p → ℝ) → Fin d → ℝ}
    (hg_sa : IsSemialgebraicOn g V) (hg_smooth : ContDiff ℝ 1 g)
    {y₀ : Fin d → ℝ} (hy₀ : IsRegularValueOn V univ g y₀) :
    {x ∈ V | g x = y₀}.Finite := by
  let Z : Set (Fin p → ℝ) := {x ∈ V | g x = y₀}
  have hZs : IsSemialgebraic Z := by
    have heq : Z = V ∩ {x | g x = (fun _ : Fin p → ℝ ↦ y₀) x} := rfl
    rw [heq]
    exact hg_sa.isSemialgebraic_inter_setOf_eq (isSemialgebraicOn_const y₀ hVs)
  obtain ⟨k, d', M, ψ, hZ_eq, _, _, _, _, hψ_diff⟩ := hZs.exists_nash_openCube_partition
  change Z.Finite
  rw [hZ_eq]
  refine finite_iUnion fun i ↦ ?_
  by_cases hdi : d' i = 0
  · have hcube0 : openCube (d' i) = {0} := by
      ext u
      simp only [mem_openCube_iff, mem_singleton_iff]
      refine ⟨fun _ ↦ ?_, fun hu ↦ ?_⟩
      · ext j; exact Fin.elim0 (hdi ▸ j)
      · subst hu; intro j; exact Fin.elim0 (hdi ▸ j)
    have hMi_eq : M i = {ψ i 0} := by
      rw [← (hψ_diff i).bijOn.image_eq, hcube0, image_singleton]
    rw [hMi_eq]
    exact finite_singleton _
  · exfalso
    have hdi_pos : 0 < d' i := Nat.pos_of_ne_zero hdi
    have hx₀Z : ψ i 0 ∈ Z := by
      rw [hZ_eq]
      exact mem_iUnion.2 ⟨i, (hψ_diff i).bijOn.mapsTo (zero_mem_openCube (d' i))⟩
    obtain ⟨U, hUo, hx₀U, hZU⟩ :=
      isolated_in_zeroSet_of_isRegularValueOn_eq_dim hVa hg_smooth hy₀ hx₀Z.1 hx₀Z.2
    have hMi_sub : M i ⊆ Z := hZ_eq ▸ subset_iUnion M i
    have hMiU : M i ∩ U = {ψ i 0} := by
      ext x
      refine ⟨fun ⟨hxM, hxU⟩ ↦ hZU ▸ ⟨hMi_sub hxM, hxU⟩, fun hx_eq ↦ ?_⟩
      rw [mem_singleton_iff] at hx_eq
      subst hx_eq
      exact ⟨(hψ_diff i).bijOn.mapsTo (zero_mem_openCube (d' i)), hx₀U⟩
    exact not_isolated_in_openCube_image hdi_pos (hψ_diff i) hUo hx₀U hMiU

end FiniteRegularFiber

/-! ### Unmarked concrete witnesses under standard Lean axioms -/

section Witnesses

/-- **Concrete witness for parametric regular values**: for
`Φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)` given by `Φ c x _ := (x 0) ^ 2 - c 0` on
`V = Set.univ`, `0` is a regular value of the uncurried map `z ↦ Φ (z ∘ Fin.castAdd 1)
(z ∘ Fin.natAdd 1)`, `0` is a regular value of `Φ c` whenever `c 0 ≠ 0`, and `0` is not a regular
value of `Φ 0`. -/
theorem isRegularValueOn_parabola_family_witness :
    let Φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun c x _ ↦ (x 0) ^ 2 - c 0
    IsRegularValueOn univ univ
        (fun z : Fin (1 + 1) → ℝ ↦ Φ (z ∘ Fin.castAdd 1) (z ∘ Fin.natAdd 1)) 0 ∧
      (∀ c : Fin 1 → ℝ, c 0 ≠ 0 → IsRegularValueOn univ univ (Φ c) 0) ∧
      ¬ IsRegularValueOn univ univ (Φ 0) 0 := by
  intro Φ
  let Φu : (Fin (1 + 1) → ℝ) → Fin 1 → ℝ :=
    fun z ↦ Φ (z ∘ Fin.castAdd 1) (z ∘ Fin.natAdd 1)
  have hfd_u : ∀ z : Fin (1 + 1) → ℝ, HasFDerivAt Φu
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) ↦ ℝ) 1 -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) ↦ ℝ) 0) z := by
    intro z
    refine hasFDerivAt_pi.2 fun _ ↦ ?_
    have p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) ↦ ℝ) 0).hasFDerivAt
      (x := z)
    have p1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) ↦ ℝ) 1).hasFDerivAt
      (x := z)
    have hsq : HasFDerivAt (fun y : Fin (1 + 1) → ℝ ↦ (y 1) ^ 2)
        ((2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) ↦ ℝ) 1) z := by
      convert p1.mul p1 using 1
      · ext y; exact sq (y 1)
      · ext v; simp [two_mul, add_mul]
    exact hsq.sub p0
  have hfd_c : ∀ (c x : Fin 1 → ℝ), HasFDerivAt (Φ c)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := by
    intro c x
    refine hasFDerivAt_pi.2 fun _ ↦ ?_
    have p0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt (x := x)
    have hsq : HasFDerivAt (fun y : Fin 1 → ℝ ↦ (y 0) ^ 2)
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := by
      convert p0.mul p0 using 1
      · ext y; exact sq (y 0)
      · ext v; simp [two_mul, add_mul]
    exact hsq.sub_const (c 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [isRegularValueOn_univ_iff]
    intro z _ _ w
    refine ⟨![-(w 0), 0], by simp, ?_⟩
    rw [(hfd_u z).fderiv]
    ext i; fin_cases i; simp
  · intro c hc0
    rw [isRegularValueOn_univ_iff]
    intro x _ hΦcx w
    have hx_sq : (x 0) ^ 2 = c 0 := sub_eq_zero.1 (congrFun hΦcx 0)
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hc0 (by simp [← hx_sq, h0])
    refine ⟨fun _ ↦ w 0 / (2 * x 0), by simp, ?_⟩
    rw [(hfd_c c x).fderiv]
    ext i; fin_cases i
    simp only [Fin.zero_eta, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp [hx0]
  · rw [isRegularValueOn_univ_iff, not_forall]
    refine ⟨0, ?_⟩
    rw [not_forall]
    refine ⟨trivial, ?_⟩
    rw [not_imp]
    refine ⟨by ext i; fin_cases i; simp [Φ], ?_⟩
    intro hall
    obtain ⟨v, _, hv⟩ := hall 1
    rw [(hfd_c 0 0).fderiv] at hv
    have := congrFun hv 0
    simp at this

/-- **Concrete witness for finite regular fibers**: for `g : (Fin 1 → ℝ) → Fin 1 → ℝ` given by
`g x _ := (x 0) ^ 2 - 1` on `V = Set.univ`, `0` is a regular value of `g` and the zero set
`{x ∈ Set.univ | g x = 0}` is finite. -/
theorem finite_zeroSet_sq_sub_one_fin_one :
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ ↦ (x 0) ^ 2 - 1
    IsRegularValueOn univ univ g 0 ∧ {x ∈ (univ : Set (Fin 1 → ℝ)) | g x = 0}.Finite := by
  intro g
  have h1 : (1 : Fin 1 → ℝ) 0 ≠ 0 := one_ne_zero
  have hreg : IsRegularValueOn univ univ g 0 :=
    isRegularValueOn_parabola_family_witness.2.1 1 h1
  have hg_sa : IsSemialgebraicOn g univ := by
    have heq : g = fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦
        MvPolynomial.eval x ((MvPolynomial.X 0) ^ 2 - 1) := by
      ext x _; simp [g]
    rw [heq]
    exact isSemialgebraicOn_eval _ isSemialgebraic_univ
  have hg_smooth : ContDiff ℝ 1 g := by
    refine contDiff_pi.2 fun _ ↦ ?_
    have hp0 : ContDiff ℝ 1 (fun x : Fin 1 → ℝ ↦ x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff
    exact (hp0.pow 2).sub contDiff_const
  exact ⟨hreg, finite_zeroSet_of_isRegularValueOn_eq_dim
    (isOpen_univ.isAnalyticSubmanifold univ_nonempty) isSemialgebraic_univ
    hg_sa hg_smooth hreg⟩

end Witnesses

end Semialgebraic
