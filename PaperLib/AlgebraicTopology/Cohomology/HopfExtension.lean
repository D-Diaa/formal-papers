module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanier
public import PaperLib.AlgebraicTopology.Cohomology.SimplexBoundaryDegree
public import PaperLib.Topology.Dimension.CoveringDimension

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import PaperLib.AlgebraicTopology.Cohomology.Bruschlinsky
import PaperLib.AlgebraicTopology.Cohomology.PolyhedralNerve

/-!
# The Hopf Extension Theorem for Compact Hausdorff Spaces

This module proves the Hopf extension theorem for continuous maps from a closed subset `A` of a
compact Hausdorff space `Z` of covering dimension at most `n + 1` into the `n`-sphere
`StdSphere n`: if the relative integral Alexander–Spanier cohomology group
`RelASCohomology Z A (n + 1)` is trivial (`Subsingleton`), then every continuous map
`f : C(A, StdSphere n)` extends continuously to `Z`.

## Main declarations

- `PaperLib.exists_extension_stdSphere_of_subsingleton_relASCohomology`

## References

- Spanier (1966), *Algebraic Topology*, Springer (1981).
- Hatcher (2002), *Algebraic Topology*, Cambridge University Press.
-/

public section

open Set Topology AlgebraicTopology
open scoped RealInnerProductSpace

universe u

namespace PaperLib

section BorsukHEP

/-- **Borsuk homotopy extension property for `StdSphere n`**: on a compact Hausdorff space `Z`
with a closed subspace `A`, if `G : C(Z, StdSphere n)` has restriction to `A` homotopic to
`f : C(A, StdSphere n)`, then `f` extends to a continuous map `F : C(Z, StdSphere n)`. -/
private lemma exists_extension_stdSphere_of_homotopy
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A : Set Z} (hA : IsClosed A) {n : ℕ}
    (f : C(A, StdSphere n)) (G : C(Z, StdSphere n))
    (H : ContinuousMap.Homotopy (G.comp ⟨Subtype.val, continuous_subtype_val⟩) f) :
    ∃ F : C(Z, StdSphere n), ∀ a : A, F a.1 = f a := by
  classical
  let K : Set (unitInterval × Z) := ({(0 : unitInterval)} ×ˢ univ) ∪ (univ ×ˢ A)
  have hK1 : IsClosed (({(0 : unitInterval)} : Set unitInterval) ×ˢ (univ : Set Z)) :=
    isClosed_singleton.prod isClosed_univ
  have hK2 : IsClosed ((univ : Set unitInterval) ×ˢ A) := isClosed_univ.prod hA
  have hK : IsClosed K := hK1.union hK2
  let φraw : unitInterval × Z → EuclideanSpace ℝ (Fin (n + 1)) := fun q ↦
    if h : q.2 ∈ A then (H (q.1, ⟨q.2, h⟩)).1 else (G q.2).1
  have hφ_cont : ContinuousOn φraw K := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK1 hK2
    · have hEq : EqOn φraw (fun q ↦ (G q.2).1)
          (({(0 : unitInterval)} : Set unitInterval) ×ˢ (univ : Set Z)) := by
        rintro ⟨t, z⟩ ⟨ht, _⟩
        have ht0 : t = 0 := mem_singleton_iff.mp ht
        subst ht0
        by_cases hz : z ∈ A
        · simp only [φraw, hz, ↓reduceDIte]
          exact congrArg Subtype.val (H.map_zero_left ⟨z, hz⟩)
        · simp only [φraw, hz, ↓reduceDIte]
      exact (continuous_subtype_val.comp (G.continuous.comp continuous_snd)).continuousOn.congr hEq
    · rw [continuousOn_iff_continuous_domRestrict]
      let g : ↥((univ : Set unitInterval) ×ˢ A) → unitInterval × A :=
        fun q ↦ (q.1.1, ⟨q.1.2, q.2.2⟩)
      have hg : Continuous g :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.2)
      have hEq : ((univ : Set unitInterval) ×ˢ A).domRestrict φraw =
          fun q ↦ (H (g q)).1 := by
        ext ⟨⟨t, z⟩, _, hz⟩ i
        simp [φraw, g, hz]
      rw [hEq]
      exact continuous_subtype_val.comp (H.continuous.comp hg)
  have hcoord : ∀ i : Fin (n + 1), ∃ ψ : C(unitInterval × Z, ℝ),
      ∀ q : K, ψ q.1 = (φraw q.1).ofLp i := fun i ↦ by
    let φi : C(K, ℝ) :=
      ⟨fun q ↦ (φraw q.1).ofLp i,
        ((EuclideanSpace.proj i).continuous).comp
          (continuousOn_iff_continuous_domRestrict.mp hφ_cont)⟩
    obtain ⟨ψ, hψ⟩ := ContinuousMap.exists_restrict_eq hK φi
    exact ⟨ψ, fun q ↦ congrFun (congrArg DFunLike.coe hψ) q⟩
  choose ψ hψ using hcoord
  let Ψ : C(unitInterval × Z, EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨fun q ↦ WithLp.toLp 2 (fun i ↦ ψ i q),
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ (ψ i).continuous)⟩
  have hΨ_K : ∀ q : K, Ψ q.1 = φraw q.1 := fun q ↦ by
    ext i
    exact hψ i q
  let U : Set Z := {z : Z | ∀ t : unitInterval, Ψ (t, z) ≠ 0}
  have hUc : IsClosed Uᶜ := by
    have hEq : Uᶜ = Prod.snd '' {q : unitInterval × Z | Ψ q = 0} := by
      ext z
      simp only [U, mem_compl_iff, mem_ofPred_eq, not_forall, not_not, mem_image, Prod.exists]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, z, ht, rfl⟩, fun ⟨t, _, ht, htz⟩ ↦ ⟨t, htz ▸ ht⟩⟩
    rw [hEq]
    exact isClosedMap_snd_of_compactSpace _ (isClosed_singleton.preimage Ψ.continuous)
  have hAU : A ⊆ U := fun a ha t ↦ by
    have hmem : (t, a) ∈ K := Or.inr ⟨mem_univ t, ha⟩
    have hval : Ψ (t, a) = (H (t, ⟨a, ha⟩)).1 := by
      rw [hΨ_K ⟨(t, a), hmem⟩]
      simp [φraw, ha]
    rw [hval]
    intro h0
    have hnorm := (H (t, ⟨a, ha⟩)).2
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ :=
    exists_continuous_zero_one_of_isClosed hUc hA (disjoint_compl_left_iff_subset.mpr hAU)
  let ρI : C(Z, unitInterval) := ⟨fun z ↦ ⟨ρ z, hρI z⟩, ρ.continuous.subtype_mk hρI⟩
  have hne : ∀ z : Z, Ψ (ρI z, z) ≠ 0 := fun z ↦ by
    by_cases hz : z ∈ U
    · exact hz (ρI z)
    · have hrz : ρI z = 0 := Subtype.ext (hρ0 hz)
      rw [hrz]
      have hmem : ((0 : unitInterval), z) ∈ K := Or.inl ⟨mem_singleton 0, mem_univ z⟩
      have hval : Ψ (0, z) = (G z).1 := by
        rw [hΨ_K ⟨(0, z), hmem⟩]
        by_cases hza : z ∈ A
        · simp only [φraw, hza, ↓reduceDIte]
          exact congrArg Subtype.val (H.map_zero_left ⟨z, hza⟩)
        · simp only [φraw, hza, ↓reduceDIte]
      rw [hval]
      intro h0
      have hnorm := (G z).2
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
  have hcont_val : Continuous (fun z : Z ↦ (‖Ψ (ρI z, z)‖)⁻¹ • Ψ (ρI z, z)) :=
    ((continuous_norm.comp (Ψ.continuous.comp (ρI.continuous.prodMk continuous_id))).inv₀
      fun z ↦ norm_ne_zero_iff.mpr (hne z)).smul
      (Ψ.continuous.comp (ρI.continuous.prodMk continuous_id))
  have hmem_sph : ∀ z : Z,
      (‖Ψ (ρI z, z)‖)⁻¹ • Ψ (ρI z, z) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun z ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne z))
  refine ⟨⟨fun z ↦ ⟨(‖Ψ (ρI z, z)‖)⁻¹ • Ψ (ρI z, z), hmem_sph z⟩,
      hcont_val.subtype_mk hmem_sph⟩, fun a ↦ ?_⟩
  apply Subtype.ext
  have hρa : ρI a.1 = 1 := Subtype.ext (hρ1 a.2)
  have hmem : ((1 : unitInterval), a.1) ∈ K := Or.inr ⟨mem_univ 1, a.2⟩
  have hval : Ψ (ρI a.1, a.1) = (f a).1 := by
    rw [hρa, hΨ_K ⟨(1, a.1), hmem⟩]
    simp only [φraw, a.2, ↓reduceDIte]
    exact congrArg Subtype.val (H.map_one_left a)
  have hnorm : ‖(f a).1‖ = 1 := by
    have h2 := (f a).2
    rwa [Metric.mem_sphere, dist_zero_right] at h2
  change (‖Ψ (ρI a.1, a.1)‖)⁻¹ • Ψ (ρI a.1, a.1) = (f a).1
  rw [hval, hnorm, inv_one, one_smul]

/-- **Extension from pointwise positive inner product**: if `G : C(Z, StdSphere n)` satisfies
`0 < ⟪G a, f a⟫` for every `a : A`, then `G|_A` is homotopic to `f` via radial projection and hence
`f` extends continuously to `Z`. -/
private lemma exists_extension_stdSphere_of_inner_pos
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A : Set Z} (hA : IsClosed A) {n : ℕ}
    (f : C(A, StdSphere n)) (G : C(Z, StdSphere n))
    (hpos : ∀ a : A, 0 < @inner ℝ _ _ (G a.1).1 (f a).1) :
    ∃ F : C(Z, StdSphere n), ∀ a : A, F a.1 = f a := by
  let v : unitInterval × A → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun q ↦ (1 - (q.1 : ℝ)) • (G q.2.1).1 + (q.1 : ℝ) • (f q.2).1
  have hv_cont : Continuous v :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp
        (G.continuous.comp (continuous_subtype_val.comp continuous_snd))))
      |>.add ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd)))
  have hv_ne : ∀ q : unitInterval × A, v q ≠ 0 := fun ⟨t, a⟩ h0 ↦ by
    have hnormG : ‖(G a.1).1‖ = 1 := by
      have h2 := (G a.1).2; rwa [Metric.mem_sphere, dist_zero_right] at h2
    have hnormf : ‖(f a).1‖ = 1 := by
      have h2 := (f a).2; rwa [Metric.mem_sphere, dist_zero_right] at h2
    have hsq : ‖v (t, a)‖ ^ 2 =
        (1 - (t : ℝ)) ^ 2 + 2 * (1 - (t : ℝ)) * (t : ℝ) * @inner ℝ _ _ (G a.1).1 (f a).1 +
          (t : ℝ) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hnormG, hnormf, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      ring
    have h0sq : ‖v (t, a)‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hcross : 0 ≤ 2 * (1 - (t : ℝ)) * (t : ℝ) * @inner ℝ _ _ (G a.1).1 (f a).1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht1) ht0) (hpos a).le
    have hquad : 0 < (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by nlinarith
    linarith
  have hmem : ∀ q : unitInterval × A,
      (‖v q‖)⁻¹ • v q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun q ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne q))
  let H : ContinuousMap.Homotopy (G.comp ⟨Subtype.val, continuous_subtype_val⟩) f := {
    toFun := fun q ↦ ⟨(‖v q‖)⁻¹ • v q, hmem q⟩
    continuous_toFun :=
      (((continuous_norm.comp hv_cont).inv₀ fun q ↦ norm_ne_zero_iff.mpr (hv_ne q)).smul
        hv_cont).subtype_mk hmem
    map_zero_left := fun a ↦ by
      apply Subtype.ext
      have hnormG : ‖(G a.1).1‖ = 1 := by
        have h2 := (G a.1).2; rwa [Metric.mem_sphere, dist_zero_right] at h2
      change (‖v (0, a)‖)⁻¹ • v (0, a) = (G a.1).1
      simp [v, hnormG]
    map_one_left := fun a ↦ by
      apply Subtype.ext
      have hnormf : ‖(f a).1‖ = 1 := by
        have h2 := (f a).2; rwa [Metric.mem_sphere, dist_zero_right] at h2
      change (‖v (1, a)‖)⁻¹ • v (1, a) = (f a).1
      simp [v, hnormf] }
  exact exists_extension_stdSphere_of_homotopy hA f G H

end BorsukHEP

section LowDimensions

/-- If `RelASCohomology Z A (k + 1)` is trivial for a closed subset `A ⊆ Z`, then every `k`-cocycle
on `A` lifts to a `k`-cocycle on `Z`. -/
private lemma exists_cocycle_lift_of_subsingleton_relASCohomology
    {Z : Type u} [TopologicalSpace Z] {A : Set Z} (hA : IsClosed A) {k : ℕ}
    (hrel : Subsingleton (RelASCohomology Z A (k + 1))) (b : asCocycleSubgroup A k) :
    ∃ z : asCocycleSubgroup Z k, asRestrict Z A k z.1 = b.1 := by
  have hδ0 : QuotientAddGroup.mk' (relASCoboundarySubgroup Z A (k + 1))
      (asConnectingCocycle hA k b) = 0 := Subsingleton.elim _ 0
  obtain ⟨u, hu⟩ := (mem_relASCoboundarySubgroup_succ_iff k).mp
    ((QuotientAddGroup.eq_zero_iff _).mp hδ0)
  let z0 : ASCochain Z k := asZeroExtendCochain hA k b.1 - u.1
  have hz0 : z0 ∈ asCocycleSubgroup Z k := by
    rw [mem_asCocycleSubgroup_iff, map_sub]
    have hu' : asCoboundary Z k u.1 = asCoboundary Z k (asZeroExtendCochain hA k b.1) :=
      congrArg Subtype.val hu
    rw [hu', sub_self]
  refine ⟨⟨z0, hz0⟩, ?_⟩
  rw [map_sub, asRestrict_asZeroExtendCochain,
    (asRestrict_eq_zero_iff_mem A k u.1).mpr u.2, sub_zero]

/-- **Case `n = 0`**: maps into `StdSphere 0` extend whenever `H¹_AS(Z, A; ℤ) = 0`. -/
private lemma exists_extension_stdSphere_zero
    {Z : Type u} [TopologicalSpace Z] {A : Set Z} (hA : IsClosed A)
    (hrel : Subsingleton (RelASCohomology Z A 1)) (f : C(A, StdSphere 0)) :
    ∃ F : C(Z, StdSphere 0), ∀ a : A, F a.1 = f a := by
  classical
  have hcoord_sq : ∀ x : StdSphere 0, (x.1.ofLp 0) ^ 2 = 1 := fun x ↦ by
    have hnorm : ‖x.1‖ = 1 := by
      have h2 := x.2; rwa [Metric.mem_sphere, dist_zero_right] at h2
    have hsq : ‖x.1‖ ^ 2 = ∑ i : Fin 1, ‖x.1.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq x.1
    rw [hnorm, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
    exact hsq.symm
  have hcoord_cases : ∀ x : StdSphere 0, x.1.ofLp 0 = 1 ∨ x.1.ofLp 0 = -1 := fun x ↦
    sq_eq_one_iff.mp (hcoord_sq x)
  let ePos : StdSphere 0 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))]⟩
  let eNeg : StdSphere 0 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)))]⟩
  let g : (Fin 1 → A) → ℤ := fun p ↦ if 0 < (f (p 0)).1.ofLp 0 then 1 else 0
  have hg_cocyc : asCochainMk g ∈ asCocycleSubgroup A 0 := by
    rw [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMk, asCochainMk_eq_zero_iff,
      isLocallyZeroASCochain_iff_forall]
    intro a
    rcases hcoord_cases (f a) with h1 | hm1
    · refine ⟨{b : A | 0 < (f b).1.ofLp 0},
        isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
          (continuous_subtype_val.comp f.continuous)),
        by simp [h1], fun x hx ↦ ?_⟩
      have hx0 : 0 < (f (x 0)).1.ofLp 0 := hx (mem_range_self 0)
      have hx1 : 0 < (f (x 1)).1.ofLp 0 := hx (mem_range_self 1)
      simp [rawASCoboundary, Fin.sum_univ_two, g, hx0, hx1]
    · refine ⟨{b : A | (f b).1.ofLp 0 < 0},
        isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
          (continuous_subtype_val.comp f.continuous)) continuous_const,
        by simp [hm1], fun x hx ↦ ?_⟩
      have hx0 : ¬ 0 < (f (x 0)).1.ofLp 0 := not_lt.mpr (le_of_lt (hx (mem_range_self 0)))
      have hx1 : ¬ 0 < (f (x 1)).1.ofLp 0 := not_lt.mpr (le_of_lt (hx (mem_range_self 1)))
      simp [rawASCoboundary, Fin.sum_univ_two, g, hx0, hx1]
  obtain ⟨z, hz⟩ := exists_cocycle_lift_of_subsingleton_relASCohomology hA hrel
    ⟨asCochainMk g, hg_cocyc⟩
  obtain ⟨ζ, hζ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z 0) z.1
  have hζ_loc : IsLocallyZeroASCochain 1 (rawASCoboundary 0 ζ) := by
    rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk]
    have hz0 : asCoboundary Z 0 z.1 = 0 := mem_asCocycleSubgroup_iff.mp z.2
    rwa [← hζ] at hz0
  obtain ⟨U, hUo, hUcov, hU0⟩ := hζ_loc
  have hζ_const : ∀ V ∈ U, ∀ {x y : Z}, x ∈ V → y ∈ V →
      ζ (fun _ ↦ x) = ζ (fun _ ↦ y) := fun V hVU x y hx hy ↦ by
    let p : Fin 2 → Z := ![x, y]
    have hp : range p ⊆ V := by
      rintro _ ⟨k, rfl⟩
      fin_cases k <;> assumption
    have h0 := hU0 V hVU p hp
    simp only [rawASCoboundary, p] at h0
    rw [Fin.sum_univ_two] at h0
    have h1 : (fun _ : Fin 1 ↦ y) = ![x, y] ∘ (0 : Fin 2).succAbove := by
      ext j; fin_cases j; rfl
    have h2 : (fun _ : Fin 1 ↦ x) = ![x, y] ∘ (1 : Fin 2).succAbove := by
      ext j; fin_cases j; rfl
    rw [← h1, ← h2] at h0
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul] at h0
    linarith
  have hζ_res : ∀ a : A, ζ (fun _ ↦ a.1) = g (fun _ ↦ a) := fun a ↦ by
    have hdiff : asCochainMk ((fun x : Fin 1 → A ↦ ζ (Subtype.val ∘ x)) - g) = 0 := by
      rw [map_sub, ← asRestrict_asCochainMk, show asCochainMk ζ = z.1 from hζ, hz, sub_self]
    obtain ⟨V, _, haV, hV0⟩ := (isLocallyZeroASCochain_iff_forall.mp
      (asCochainMk_eq_zero_iff.mp hdiff)) a
    have h0 := hV0 (fun _ ↦ a) (by rintro _ ⟨_, rfl⟩; exact haV)
    exact sub_eq_zero.mp h0
  let Ffun : Z → StdSphere 0 := fun x ↦ if ζ (fun _ ↦ x) = 1 then ePos else eNeg
  have hF_cont : Continuous Ffun := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨V, hVU, hxV⟩ := mem_sUnion.mp (hUcov ▸ mem_univ x)
    have hev : Ffun =ᶠ[𝓝 x] fun _ ↦ Ffun x := by
      filter_upwards [(hUo V hVU).mem_nhds hxV] with y hy
      simp only [Ffun, hζ_const V hVU hy hxV]
    exact continuousAt_const.congr hev.symm
  refine ⟨⟨Ffun, hF_cont⟩, fun a ↦ ?_⟩
  apply Subtype.ext; ext i; fin_cases i
  change (if ζ (fun _ ↦ a.1) = 1 then ePos else eNeg).1.ofLp 0 = (f a).1.ofLp 0
  rw [hζ_res a]
  rcases hcoord_cases (f a) with h1 | hm1
  · simp [g, h1, ePos]
  · simp [g, hm1, eNeg]

/-- Explicit homeomorphism `StdSphere 1 ≃ₜ Circle`. -/
private def stdSphereOneHomeomorphCircle : StdSphere 1 ≃ₜ Circle where
  toFun x := ⟨⟨x.1.ofLp 0, x.1.ofLp 1⟩, mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_def]
    have hnorm : ‖x.1‖ = 1 := by
      have h2 := x.2; rwa [Metric.mem_sphere, dist_zero_right] at h2
    have hsq : ‖x.1‖ ^ 2 = ∑ i : Fin 2, ‖x.1.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq x.1
    rw [hnorm, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
    simp only [Complex.normSq_apply, ← sq]
    rw [← hsq, Real.sqrt_one])⟩
  invFun c := ⟨WithLp.toLp 2 ![c.1.re, c.1.im], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hnorm : ‖c.1‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
    have hnsq : Complex.normSq c.1 = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hsq : ‖WithLp.toLp 2 ![c.1.re, c.1.im]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      simpa [Complex.normSq_apply, sq] using hnsq
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c.1.re, c.1.im])]⟩
  left_inv x := by
    apply Subtype.ext; ext i; fin_cases i <;> rfl
  right_inv c := by
    apply Subtype.ext; apply Complex.ext <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      continuous_subtype_val) |>.add ((Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)).mul
          (continuous_const (y := Complex.I)))).congr fun x ↦ ?_
    apply Complex.ext <;> simp
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val

/-- **Case `n = 1`**: maps into `StdSphere 1` extend whenever `H²_AS(Z, A; ℤ) = 0`. -/
private lemma exists_extension_stdSphere_one
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A : Set Z} (hA : IsClosed A)
    (hrel : Subsingleton (RelASCohomology Z A 2)) (f : C(A, StdSphere 1)) :
    ∃ F : C(Z, StdSphere 1), ∀ a : A, F a.1 = f a := by
  let e := stdSphereOneHomeomorphCircle
  let fc : C(A, Circle) := (homeomorphToCMap e).comp f
  let bc : asCocycleSubgroup A 1 :=
    ⟨asCochainMk (circlePhaseCocycle fc), by
      rw [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMk, asCochainMk_eq_zero_iff]
      exact isLocallyZero_rawASCoboundary_circlePhaseCocycle fc⟩
  obtain ⟨z, hz⟩ := exists_cocycle_lift_of_subsingleton_relASCohomology hA hrel bc
  let zclass : ASCohomology Z 1 := QuotientAddGroup.mk' (asCoboundarySubgroup Z 1) z
  obtain ⟨q, hq⟩ := (compactBruschlinskyEquiv Z).surjective zclass
  induction q using Additive.rec with | ofMul m =>
  induction m using ContinuousMap.Homotopic.Quotient.ind with | h Gc =>
  let incl : C(A, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hnat := bruschlinskyCohomologyHom_naturality incl
    (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk Gc))
  have hres : asCohomologyMap incl 1 zclass =
      bruschlinskyCohomologyHom A (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk fc)) := by
    rw [asCohomologyMap_mk, bruschlinskyCohomologyHom_mk, asCohomologyOfCircle_apply]
    apply congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup A 1))
    exact Subtype.ext hz
  have hEq : bruschlinskyCohomologyHom A
        (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk (Gc.comp incl))) =
      bruschlinskyCohomologyHom A (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk fc)) := by
    have hq' : bruschlinskyCohomologyHom Z
        (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk Gc)) = zclass := by
      rwa [compactBruschlinskyEquiv_apply] at hq
    rw [hq', hres] at hnat
    exact hnat.symm
  have hqEq := bruschlinskyCohomologyHom_injective A hEq
  have hhom_c : ContinuousMap.Homotopic (Gc.comp incl) fc :=
    ContinuousMap.Homotopic.setoid_r_iff.mp
      (Quotient.exact (s := ContinuousMap.Homotopic.setoid A Circle)
        (Additive.ofMul.injective hqEq))
  obtain ⟨Hc⟩ := hhom_c
  let G : C(Z, StdSphere 1) := (homeomorphToCMap e.symm).comp Gc
  let H : ContinuousMap.Homotopy (G.comp incl) f := {
    toFun := fun p ↦ e.symm (Hc p)
    continuous_toFun := e.symm.continuous.comp Hc.continuous
    map_zero_left := fun a ↦ by simp [G]
    map_one_left := fun a ↦ by simp [fc] }
  exact exists_extension_stdSphere_of_homotopy hA f G H

end LowDimensions

section HighDimension

/-- Two unit vectors at distance `< 1` have strictly positive inner product. -/
private lemma inner_pos_of_norm_sub_lt_one {n : ℕ} (x y : StdSphere n)
    (h : ‖x.1 - y.1‖ < 1) : 0 < @inner ℝ _ _ x.1 y.1 := by
  have hx : ‖x.1‖ = 1 := by
    have h2 := x.2; rwa [Metric.mem_sphere, dist_zero_right] at h2
  have hy : ‖y.1‖ = 1 := by
    have h2 := y.2; rwa [Metric.mem_sphere, dist_zero_right] at h2
  have hsq : ‖x.1 - y.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x.1 - y.1)]
  rw [norm_sub_sq_real, hx, hy] at hsq
  linarith

/-- Any open cover of a closed subspace `A ⊆ Z` extends to a finite open cover of compact `Z`
by adjoining `Aᶜ`. -/
private lemma exists_fin_open_cover_extending_closed {Z : Type u} [TopologicalSpace Z]
    [CompactSpace Z] {A : Set Z} (hA : IsClosed A) {ι : Type*} (V : ι → Set A)
    (hVo : ∀ i, IsOpen (V i)) (hVcov : (⋃ i, V i) = univ) :
    ∃ (M : ℕ) (U : Fin M → Set Z),
      (∀ k, IsOpen (U k)) ∧ (⋃ k, U k) = univ ∧
      ∀ k : Fin M, (U k ∩ A).Nonempty → ∃ i : ι, ∀ a : A, a.1 ∈ U k → a ∈ V i := by
  have hlift : ∀ i : ι, ∃ W : Set Z, IsOpen W ∧ Subtype.val ⁻¹' W = V i := fun i ↦
    isOpen_induced_iff.mp (hVo i)
  choose W hWo hWpre using hlift
  let Wopt : Option ι → Set Z := fun o ↦ match o with | some i => W i | none => Aᶜ
  have hWopto : ∀ o, IsOpen (Wopt o) := fun o ↦ by
    cases o with | none => exact hA.isOpen_compl | some i => exact hWo i
  have hWoptcov : (⋃ o, Wopt o) = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : z ∈ A
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov ▸ mem_univ (⟨z, hz⟩ : A))
      rw [← hWpre i] at hi
      exact mem_iUnion.mpr ⟨some i, hi⟩
    · exact mem_iUnion.mpr ⟨none, hz⟩
  obtain ⟨M, idx, hcov⟩ := exists_fin_subcover_of_compact Wopt hWopto hWoptcov
  refine ⟨M, fun k ↦ Wopt (idx k), fun k ↦ hWopto (idx k), hcov, fun k ⟨z, hzU, hzA⟩ ↦ ?_⟩
  dsimp only at hzU
  cases h : idx k with
  | none =>
    rw [h] at hzU
    exact absurd hzA hzU
  | some i =>
    refine ⟨i, fun a ha ↦ ?_⟩
    dsimp only at ha
    rw [h] at ha
    rw [← hWpre i]
    exact ha

/-- A non-injective map out of `Fin k` has image of cardinality `< k`. -/
private lemma card_image_lt_of_not_injective {α : Type*} [DecidableEq α] {k : ℕ}
    {u : Fin k → α} (hnot : ¬ Function.Injective u) : (Finset.univ.image u).card < k := by
  have hex : ∃ a b : Fin k, u a = u b ∧ a ≠ b := by
    by_contra hall
    push Not at hall
    exact hnot fun a b hab ↦ hall a b hab
  obtain ⟨a, b, hab, hne⟩ := hex
  have hsub : Finset.univ.image u ⊆ (Finset.univ.erase b).image u := by
    intro y hy
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hrb : r = b
    · subst hrb
      exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩, hab⟩
    · exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrb, Finset.mem_univ r⟩, rfl⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : (Finset.univ.erase b).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
  have hpos : 0 < k := Fin.pos a
  omega

/-- A map `Fin (r + 1) → Fin m` landing inside a set of `ncard ≤ r` cannot be injective. -/
private lemma not_injective_of_subset_ncard_le {m r : ℕ} {S : Set (Fin m)}
    (hS : S.ncard ≤ r) {f : Fin (r + 1) → Fin m} (hf : ∀ j, f j ∈ S) :
    ¬ Function.Injective f := by
  intro hinj
  have hcard : (Finset.univ.image f).card = r + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsub : ((Finset.univ.image f : Finset (Fin m)) : Set (Fin m)) ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hf j
  have hle : ((Finset.univ.image f : Finset (Fin m)) : Set (Fin m)).ncard ≤ r :=
    (Set.ncard_le_ncard hsub (Set.toFinite S)).trans hS
  rw [Set.ncard_coe_finset, hcard] at hle
  omega

/-- Steps 6–9 of the Hopf extension theorem: given the nerve cover `V₁`, closed shrinking `V₁'`,
carrier `τ₁`, skeleton extension `gbar₁`, obstruction cochain `c₁`, and relative coboundary
witness `ψ`, refine to `V₂`, pinch faces in `K₂ \ L₂`, extend to `|K₂|`, and apply radial HEP. -/
private lemma exists_extension_from_coboundary
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A : Set Z} (hA : IsClosed A) {d m₁ : ℕ}
    (z₀ : Z)
    (hdim : HasCoveringDimLE Z (d + 3))
    (f : C(A, StdSphere (d + 2)))
    (V₁ V₁' : Fin m₁ → Set Z) (hV₁o : ∀ i, IsOpen (V₁ i))
    (hV₁'cl : ∀ i, closure (V₁' i) ⊆ V₁ i)
    (τ₁ : Z → Fin m₁) (hτ₁ : ∀ z, z ∈ V₁' (τ₁ z))
    (K₁ L₁ : Finset (Fin m₁) → Prop)
    (hK₁def : K₁ = fun s ↦ (⋂ i ∈ s, V₁ i).Nonempty)
    (hL₁def : L₁ = fun s ↦ ((⋂ i ∈ s, V₁ i) ∩ A).Nonempty)
    (g₁ : C(PolySet m₁ L₁, StdSphere (d + 2)))
    (hg₁_inner : ∀ (x : PolySet m₁ L₁) (a : A), (∀ i ∈ barySupp x.1, a.1 ∈ V₁ i) →
      0 < @inner ℝ _ _ (g₁ x).1 (f a).1)
    (gbar₁ : C(PolySet m₁ (fun s ↦ L₁ s ∨ (K₁ s ∧ s.card ≤ d + 3)), StdSphere (d + 2)))
    (hgbar₁ : ∀ x : PolySet m₁ L₁, gbar₁ ⟨x.1, Or.inl x.2⟩ = g₁ x)
    (c₁ : (Fin (d + 4) → Fin m₁) → ℤ)
    (hc₁_val : ∀ (u : Fin (d + 4) → Fin m₁) (_hu : K₁ (Finset.univ.image u))
      (hmem : ∀ t : StdSimplexBdry (d + 3),
        affineSimplex u t.1 ∈ PolySet m₁ (fun s ↦ L₁ s ∨ (K₁ s ∧ s.card ≤ d + 3))),
      c₁ u = simplexBoundaryDeg d ⟨fun t ↦ gbar₁ ⟨affineSimplex u t.1, hmem t⟩,
        gbar₁.continuous.comp (((affineSimplex u).continuous.comp continuous_subtype_val).subtype_mk
          hmem)⟩)
    (ψ : (Fin (d + 3) → Z) → ℤ)
    (hψ_locA : IsLocallyZeroASCochain (d + 2) (fun x : Fin (d + 3) → A ↦ ψ (Subtype.val ∘ x)))
    (hψ_locZ : IsLocallyZeroASCochain (d + 3)
      ((fun x : Fin (d + 4) → Z ↦ c₁ (τ₁ ∘ x)) - rawASCoboundary (d + 2) ψ)) :
    ∃ F : C(Z, StdSphere (d + 2)), ∀ a : A, F a.1 = f a := by
  classical
  subst hK₁def hL₁def
  -- Step 6: Common refinement + star-refinement + dim refinement `V₂` of order ≤ `d + 4`.
  obtain ⟨UA, hUAo, hUAcov, hUA0⟩ := hψ_locA
  have hUAcov' : (⋃ V : UA, V.1) = univ := by rwa [iUnion_coe_set, ← sUnion_eq_biUnion]
  obtain ⟨p₁, U₁, hU₁o, hU₁cov, hU₁spec⟩ :=
    exists_fin_open_cover_extending_closed hA (fun V : UA ↦ V.1) (fun V ↦ hUAo V.1 V.2) hUAcov'
  obtain ⟨UZ, hUZo, hUZcov, hUZ0⟩ := hψ_locZ
  have hUZcov' : (⋃ V : UZ, V.1) = univ := by rwa [iUnion_coe_set, ← sUnion_eq_biUnion]
  obtain ⟨p₂, idx₂, hU₂cov⟩ :=
    exists_fin_subcover_of_compact (fun V : UZ ↦ V.1) (fun V ↦ hUZo V.1 V.2) hUZcov'
  let U₂ : Fin p₂ → Set Z := fun b ↦ (idx₂ b).1
  obtain ⟨p₁₂, U₁₂, hU₁₂o, hU₁₂cov, hU₁₂ref₁, hU₁₂ref₂⟩ :=
    exists_common_refinement_pair U₁ hU₁o hU₁cov U₂ (fun b ↦ hUZo (idx₂ b).1 (idx₂ b).2) hU₂cov
  obtain ⟨pC, UC, hUCo, hUCcov, hUCref₁₂, hUCrefTwo⟩ :=
    exists_common_refinement_two U₁₂ hU₁₂o hU₁₂cov m₁ V₁ (fun i ↦ (closure (V₁' i))ᶜ)
      hV₁o (fun _ ↦ isClosed_closure.isOpen_compl)
      (fun i ↦ eq_univ_of_forall fun z ↦ by
        by_cases h : z ∈ closure (V₁' i)
        · exact Or.inl (hV₁'cl i h)
        · exact Or.inr h)
  obtain ⟨pW, W, hWo, hWcov, hWstar⟩ := exists_star_refinement_of_compact_t2 UC hUCo hUCcov
  obtain ⟨m₂, V₂, hV₂o, hV₂cov, hV₂refW, hV₂ord⟩ :=
    exists_fin_open_refinement_of_dim hdim W hWo hWcov
  -- Step 7: Sample vertices `y : Fin m₂ → Z` and carrier map `π : Fin m₂ → Fin m₁`.
  let y : Fin m₂ → Z := fun j ↦
    if hA' : (V₂ j ∩ A).Nonempty then hA'.choose
    else if hV' : (V₂ j).Nonempty then hV'.choose
    else z₀
  have hy_mem_V₂ : ∀ j : Fin m₂, (V₂ j).Nonempty → y j ∈ V₂ j := fun j hj ↦ by
    by_cases hA' : (V₂ j ∩ A).Nonempty
    · simp only [y, hA', ↓reduceDIte]; exact hA'.choose_spec.1
    · simp only [y, hA', hj, ↓reduceDIte]; exact hj.choose_spec
  have hy_mem_A : ∀ j : Fin m₂, (V₂ j ∩ A).Nonempty → y j ∈ A := fun j hA' ↦ by
    simp only [y, hA', ↓reduceDIte]; exact hA'.choose_spec.2
  let π : Fin m₂ → Fin m₁ := fun j ↦ τ₁ (y j)
  have hV₂_sub_V₁ : ∀ j : Fin m₂, (V₂ j).Nonempty → V₂ j ⊆ V₁ (π j) := fun j hj ↦ by
    obtain ⟨q, hq⟩ := hV₂refW j
    have hyq : y j ∈ W q := hq (hy_mem_V₂ j hj)
    obtain ⟨c, hc⟩ := hWstar (y j)
    have hWq_sub : W q ⊆ UC c := hc q hyq
    rcases hUCrefTwo c (π j) with h1 | h2
    · exact hq.trans (hWq_sub.trans h1)
    · exfalso
      have hcompl : y j ∈ (closure (V₁' (π j)))ᶜ := h2 (hWq_sub hyq)
      exact hcompl (subset_closure (hτ₁ (y j)))
  let K₂ : Finset (Fin m₂) → Prop := fun s ↦ (⋂ j ∈ s, V₂ j).Nonempty
  let L₂ : Finset (Fin m₂) → Prop := fun s ↦ ((⋂ j ∈ s, V₂ j) ∩ A).Nonempty
  have hK₂down : ∀ s t, s ⊆ t → K₂ t → K₂ s := fun s t hst ⟨z, hz⟩ ↦
    ⟨z, mem_iInter₂.mpr fun j hj ↦ mem_iInter₂.mp hz j (hst hj)⟩
  have hL₂down : ∀ s t, s ⊆ t → L₂ t → L₂ s := fun s t hst ⟨z, hz, hzA⟩ ↦
    ⟨z, mem_iInter₂.mpr fun j hj ↦ mem_iInter₂.mp hz j (hst hj), hzA⟩
  have hL₂K₂ : ∀ s, L₂ s → K₂ s := fun _ ⟨z, hz, _⟩ ↦ ⟨z, hz⟩
  have hK₂dim : ∀ s, K₂ s → s.card ≤ d + 4 := fun s ⟨z, hz⟩ ↦ by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun j hj ↦ mem_iInter₂.mp hz j hj) (Set.toFinite _)).trans (hV₂ord z)
  have hπ_K : ∀ s, K₂ s → (⋂ i ∈ s.image π, V₁ i).Nonempty := fun s ⟨w, hw⟩ ↦ by
    refine ⟨w, mem_iInter₂.mpr fun i hi ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hwj : w ∈ V₂ j := mem_iInter₂.mp hw j hj
    exact hV₂_sub_V₁ j ⟨w, hwj⟩ hwj
  have hπ_L : ∀ s, L₂ s → ((⋂ i ∈ s.image π, V₁ i) ∩ A).Nonempty := fun s ⟨w, hw, hwA⟩ ↦ by
    refine ⟨w, mem_iInter₂.mpr fun i hi ↦ ?_, hwA⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hwj : w ∈ V₂ j := mem_iInter₂.mp hw j hj
    exact hV₂_sub_V₁ j ⟨w, hwj⟩ hwj
  have hK₂_in_UC : ∀ s, K₂ s → ∃ c : Fin pC, ∀ j ∈ s, y j ∈ UC c := fun s ⟨w, hw⟩ ↦ by
    obtain ⟨c, hc⟩ := hWstar w
    refine ⟨c, fun j hj ↦ ?_⟩
    obtain ⟨q, hq⟩ := hV₂refW j
    have hwj : w ∈ V₂ j := mem_iInter₂.mp hw j hj
    exact hc q (hq hwj) (hq (hy_mem_V₂ j ⟨w, hwj⟩))
  have hψ_zero_L₂ : ∀ (u : Fin (d + 3) → Fin m₂), L₂ (Finset.univ.image u) →
      ψ (y ∘ u) = 0 := fun u hL ↦ by
    obtain ⟨c, hc⟩ := hK₂_in_UC _ (hL₂K₂ _ hL)
    obtain ⟨ab, hab⟩ := hUCref₁₂ c
    obtain ⟨a, ha⟩ := hU₁₂ref₁ ab
    have hmemA : ∀ r : Fin (d + 3), y (u r) ∈ A := fun r ↦ by
      obtain ⟨w, hw, hwA⟩ := hL
      have hwj : w ∈ V₂ (u r) :=
        mem_iInter₂.mp hw (u r) (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
      exact hy_mem_A (u r) ⟨w, hwj, hwA⟩
    have hmemU₁ : ∀ r : Fin (d + 3), y (u r) ∈ U₁ a := fun r ↦
      ha (hab (hc (u r) (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)))
    obtain ⟨VA, hVA⟩ := hU₁spec a ⟨y (u 0), hmemU₁ 0, hmemA 0⟩
    exact hUA0 VA.1 VA.2 (fun r ↦ ⟨y (u r), hmemA r⟩)
      (by rintro _ ⟨r, rfl⟩; exact hVA ⟨y (u r), hmemA r⟩ (hmemU₁ r))
  have hc₁_eq_cobdry : ∀ (u : Fin (d + 4) → Fin m₂), K₂ (Finset.univ.image u) →
      c₁ (π ∘ u) = rawASCoboundary (d + 2) ψ (y ∘ u) := fun u hK ↦ by
    obtain ⟨c, hc⟩ := hK₂_in_UC _ hK
    obtain ⟨ab, hab⟩ := hUCref₁₂ c
    obtain ⟨b, hb⟩ := hU₁₂ref₂ ab
    have h0 := hUZ0 (idx₂ b).1 (idx₂ b).2 (y ∘ u) (by
      rintro _ ⟨r, rfl⟩
      exact hb (hab (hc (u r) (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))))
    exact sub_eq_zero.mp h0
  -- Step 8: Pull `ḡ₁` back to `PolySet m₂ K₂base`, pinch faces in `K₂ \ L₂`, extend to `|K₂|`.
  let K₂base : Finset (Fin m₂) → Prop := fun s ↦ L₂ s ∨ (K₂ s ∧ s.card ≤ d + 3)
  have hsimp_mem : ∀ x : PolySet m₂ K₂base,
      simpMapBary π x.1 ∈ PolySet m₁
        (fun s ↦ ((⋂ i ∈ s, V₁ i) ∩ A).Nonempty ∨ ((⋂ i ∈ s, V₁ i).Nonempty ∧ s.card ≤ d + 3)) :=
    fun x ↦ by
      rw [mem_polySet_iff, barySupp_simpMapBary]
      rcases x.2 with hL | ⟨hK, hc⟩
      · exact Or.inl (hπ_L _ hL)
      · exact Or.inr ⟨hπ_K _ hK, Finset.card_image_le.trans hc⟩
  let g₀ : C(PolySet m₂ K₂base, StdSphere (d + 2)) :=
    ⟨fun x ↦ gbar₁ ⟨simpMapBary π x.1, hsimp_mem x⟩,
      gbar₁.continuous.comp (((simpMapBary π).continuous.comp continuous_subtype_val).subtype_mk
        hsimp_mem)⟩
  let T : Finset (Finset (Fin m₂)) :=
    Finset.univ.filter fun τ ↦ K₂ τ ∧ ¬ L₂ τ ∧ τ.card = d + 3
  let shift : Finset (Fin m₂) → ℤ := fun τ ↦
    if h : τ.card = d + 3 then -ψ (y ∘ τ.orderEmbOfFin h) else 0
  obtain ⟨g₂, hg₂L, hg₂deg⟩ := exists_facePinch_on_skeleton hK₂down hL₂down g₀ shift T
    (fun τ hτ ↦ (Finset.mem_filter.mp hτ).2)
  have hg₂_deg0 : ∀ (σ : Finset (Fin m₂)) (hσK : K₂ σ) (_ : ¬ L₂ σ) (hσcard : σ.card = d + 4),
      simplexBoundaryDeg d ⟨fun t ↦ g₂ ⟨affineSimplex (σ.orderEmbOfFin hσcard) t.1,
          affineSimplex_orderEmbOfFin_bdry_mem_base hK₂down hσK hσcard t⟩,
        g₂.continuous.comp (((affineSimplex (σ.orderEmbOfFin hσcard)).continuous.comp
          continuous_subtype_val).subtype_mk
            (affineSimplex_orderEmbOfFin_bdry_mem_base hK₂down hσK hσcard))⟩ = 0 :=
    fun σ hσK hσnotL hσcard ↦ by
    have hdeg := hg₂deg σ hσK hσcard
    dsimp only at hdeg
    rw [hdeg]
    have hσK_img : K₂ (Finset.univ.image (σ.orderEmbOfFin hσcard)) := by
      rwa [image_orderEmbOfFin hσcard]
    have hπσ_K : (⋂ i ∈ Finset.univ.image (π ∘ σ.orderEmbOfFin hσcard), V₁ i).Nonempty := by
      have himg : Finset.univ.image (π ∘ σ.orderEmbOfFin hσcard) = σ.image π := by
        calc
          Finset.univ.image (π ∘ σ.orderEmbOfFin hσcard) =
              (Finset.univ.image (σ.orderEmbOfFin hσcard)).image π := (Finset.image_image ..).symm
          _ = σ.image π := by rw [image_orderEmbOfFin hσcard]
      rw [himg]
      exact hπ_K σ hσK
    have haff_mem : ∀ t : StdSimplexBdry (d + 3),
        affineSimplex (π ∘ σ.orderEmbOfFin hσcard) t.1 ∈
          PolySet m₁ (fun s ↦ ((⋂ i ∈ s, V₁ i) ∩ A).Nonempty ∨
            ((⋂ i ∈ s, V₁ i).Nonempty ∧ s.card ≤ d + 3)) := fun t ↦ by
      rw [← simpMapBary_affineSimplex]
      exact hsimp_mem ⟨affineSimplex (σ.orderEmbOfFin hσcard) t.1,
        affineSimplex_orderEmbOfFin_bdry_mem_base hK₂down hσK hσcard t⟩
    have hg₀_deg : simplexBoundaryDeg d ⟨fun t ↦ g₀ ⟨affineSimplex (σ.orderEmbOfFin hσcard) t.1,
          affineSimplex_orderEmbOfFin_bdry_mem_base hK₂down hσK hσcard t⟩,
        g₀.continuous.comp (((affineSimplex (σ.orderEmbOfFin hσcard)).continuous.comp
          continuous_subtype_val).subtype_mk
            (affineSimplex_orderEmbOfFin_bdry_mem_base hK₂down hσK hσcard))⟩ =
        c₁ (π ∘ σ.orderEmbOfFin hσcard) := by
      rw [hc₁_val (π ∘ σ.orderEmbOfFin hσcard) hπσ_K haff_mem]
      congr 1
      apply ContinuousMap.ext; intro t
      change gbar₁ ⟨simpMapBary π (affineSimplex (σ.orderEmbOfFin hσcard) t.1), _⟩ =
        gbar₁ ⟨affineSimplex (π ∘ σ.orderEmbOfFin hσcard) t.1, _⟩
      congr 1; apply Subtype.ext
      exact simpMapBary_affineSimplex π (σ.orderEmbOfFin hσcard) t.1
    rw [hg₀_deg, hc₁_eq_cobdry (σ.orderEmbOfFin hσcard) hσK_img, rawASCoboundary]
    have hterm : ∀ r : Fin (d + 4),
        (if σ.erase (σ.orderEmbOfFin hσcard r) ∈ T then
          (-1 : ℤ) ^ (r : ℕ) * shift (σ.erase (σ.orderEmbOfFin hσcard r))
        else 0) =
        -((-1 : ℤ) ^ (r : ℕ) * ψ ((y ∘ σ.orderEmbOfFin hσcard) ∘ r.succAbove)) := fun r ↦ by
      set τ := σ.erase (σ.orderEmbOfFin hσcard r)
      have hτcard : τ.card = d + 3 := by
        rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem σ hσcard r), hσcard]; omega
      have hτK : K₂ τ := hK₂down τ σ (Finset.erase_subset _ σ) hσK
      have hemb : ⇑(τ.orderEmbOfFin hτcard) = (σ.orderEmbOfFin hσcard) ∘ r.succAbove :=
        orderEmbOfFin_erase_eq_comp_succAbove hσcard r
      by_cases hτL : L₂ τ
      · have hnotT : τ ∉ T := fun h ↦ (Finset.mem_filter.mp h).2.2.1 hτL
        simp only [hnotT, ↓reduceIte]
        have hψ0 : ψ ((y ∘ σ.orderEmbOfFin hσcard) ∘ r.succAbove) = 0 := by
          have h1 : (y ∘ σ.orderEmbOfFin hσcard) ∘ r.succAbove = y ∘ τ.orderEmbOfFin hτcard := by
            funext j; simp [hemb]
          rw [h1]
          exact hψ_zero_L₂ (τ.orderEmbOfFin hτcard) (by rwa [image_orderEmbOfFin hτcard])
        rw [hψ0, mul_zero, neg_zero]
      · have hinT : τ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτK, hτL, hτcard⟩
        simp only [hinT, ↓reduceIte, shift, hτcard, ↓reduceDIte]
        have h1 : (y ∘ σ.orderEmbOfFin hσcard) ∘ r.succAbove = y ∘ τ.orderEmbOfFin hτcard := by
          funext j; simp [hemb]
        rw [h1, mul_neg]
    simp_rw [hterm, Finset.sum_neg_distrib, add_neg_cancel]
  obtain ⟨G₂, hG₂⟩ :=
    exists_top_extension_of_deg_zero hK₂down hL₂down hL₂K₂ hK₂dim g₂ hg₂_deg0
  -- Step 9: Compose with subordinate partition of unity `κ₂` and apply radial Borsuk HEP.
  obtain ⟨κ₂, hκ₂⟩ := exists_partition_of_unity V₂ hV₂o hV₂cov
  have hκ₂_K₂ : ∀ z : Z, κ₂ z ∈ PolySet m₂ K₂ := fun z ↦
    ⟨z, mem_iInter₂.mpr fun j hj ↦ hκ₂ z j ((mem_barySupp (κ₂ z) j).mp hj)⟩
  let G : C(Z, StdSphere (d + 2)) :=
    ⟨fun z ↦ G₂ ⟨κ₂ z, hκ₂_K₂ z⟩, G₂.continuous.comp (κ₂.continuous.subtype_mk hκ₂_K₂)⟩
  refine exists_extension_stdSphere_of_inner_pos hA f G fun a ↦ ?_
  have haL₂ : κ₂ a.1 ∈ PolySet m₂ L₂ :=
    ⟨a.1, mem_iInter₂.mpr fun j hj ↦ hκ₂ a.1 j ((mem_barySupp (κ₂ a.1) j).mp hj), a.2⟩
  have hGa : G a.1 = g₁ ⟨simpMapBary π (κ₂ a.1), by
      rw [mem_polySet_iff, barySupp_simpMapBary]; exact hπ_L _ haL₂⟩ := by
    change G₂ ⟨κ₂ a.1, hκ₂_K₂ a.1⟩ = _
    have h1 := hG₂ ⟨κ₂ a.1, Or.inl haL₂⟩
    have h2 := hg₂L ⟨κ₂ a.1, haL₂⟩
    have h3 := hgbar₁ ⟨simpMapBary π (κ₂ a.1), by
      rw [mem_polySet_iff, barySupp_simpMapBary]; exact hπ_L _ haL₂⟩
    exact h1.trans (h2.trans h3)
  rw [hGa]
  refine hg₁_inner _ a fun i hi ↦ ?_
  rw [barySupp_simpMapBary] at hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  have haj : a.1 ∈ V₂ j := hκ₂ a.1 j ((mem_barySupp (κ₂ a.1) j).mp hj)
  exact hV₂_sub_V₁ j ⟨a.1, haj⟩ haj

/-- **Case `n = d + 2`**: Hopf extension theorem for maps into `StdSphere (d + 2)`. -/
private lemma exists_extension_stdSphere_succ_succ
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A : Set Z} (hA : IsClosed A) {d : ℕ}
    (hdim : HasCoveringDimLE Z (d + 3))
    (hrel : Subsingleton (RelASCohomology Z A (d + 3)))
    (f : C(A, StdSphere (d + 2))) :
    ∃ F : C(Z, StdSphere (d + 2)), ∀ a : A, F a.1 = f a := by
  classical
  by_cases hZemp : IsEmpty Z
  · exact ⟨⟨fun z ↦ isEmptyElim z, continuous_of_discreteTopology⟩, fun a ↦ isEmptyElim a.1⟩
  obtain ⟨z₀⟩ := not_isEmpty_iff.mp hZemp
  -- Step 1: Fine open cover `V₁` of order ≤ `d + 4` with small oscillation of `f` on `A`.
  let BallA : A → Set A := fun a ↦ {b : A | ‖(f b).1 - (f a).1‖ < (1 : ℝ) / 2}
  have hBallAo : ∀ a, IsOpen (BallA a) := fun a ↦
    isOpen_lt ((continuous_subtype_val.comp f.continuous).sub continuous_const).norm
      continuous_const
  have hBallAcov : (⋃ a, BallA a) = univ := eq_univ_of_forall fun a ↦
    mem_iUnion.mpr ⟨a, by simp [BallA]⟩
  obtain ⟨M₀, U₀, hU₀o, hU₀cov, hU₀osc⟩ :=
    exists_fin_open_cover_extending_closed hA BallA hBallAo hBallAcov
  obtain ⟨m₁, V₁, hV₁o, hV₁cov, hV₁ref, hV₁ord⟩ :=
    exists_fin_open_refinement_of_dim hdim U₀ hU₀o hU₀cov
  have hV₁_inner : ∀ (i : Fin m₁) (a b : A), a.1 ∈ V₁ i → b.1 ∈ V₁ i →
      0 < @inner ℝ _ _ (f a).1 (f b).1 := fun i a b ha hb ↦ by
    obtain ⟨k, hk⟩ := hV₁ref i
    obtain ⟨c, hc⟩ := hU₀osc k ⟨a.1, hk ha, a.2⟩
    have hca : ‖(f a).1 - (f c).1‖ < 1 / 2 := hc a (hk ha)
    have hcb : ‖(f b).1 - (f c).1‖ < 1 / 2 := hc b (hk hb)
    have htri : ‖(f a).1 - (f b).1‖ < 1 := by
      have h1 := norm_sub_le ((f a).1 - (f c).1) ((f b).1 - (f c).1)
      have h2 : ((f a).1 - (f c).1) - ((f b).1 - (f c).1) = (f a).1 - (f b).1 := by abel
      rw [h2] at h1
      linarith
    exact inner_pos_of_norm_sub_lt_one (f a) (f b) htri
  -- Step 2: Nerve pair `(K₁, L₁)`, radial map `g₁ : |L₁| → S^{d+2}`, skeleton extension `ḡ₁`.
  let K₁ : Finset (Fin m₁) → Prop := fun s ↦ (⋂ i ∈ s, V₁ i).Nonempty
  let L₁ : Finset (Fin m₁) → Prop := fun s ↦ ((⋂ i ∈ s, V₁ i) ∩ A).Nonempty
  have hK₁down : ∀ s t, s ⊆ t → K₁ t → K₁ s := fun s t hst ⟨z, hz⟩ ↦
    ⟨z, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hz i (hst hi)⟩
  have hL₁down : ∀ s t, s ⊆ t → L₁ t → L₁ s := fun s t hst ⟨z, hz, hzA⟩ ↦
    ⟨z, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hz i (hst hi), hzA⟩
  have hK₁dim : ∀ s, K₁ s → s.card ≤ d + 4 := fun s ⟨z, hz⟩ ↦ by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun i hi ↦ mem_iInter₂.mp hz i hi) (Set.toFinite _)).trans (hV₁ord z)
  let p₁ : Fin m₁ → StdSphere (d + 2) := fun i ↦
    if h : (V₁ i ∩ A).Nonempty then f ⟨h.choose, h.choose_spec.2⟩
    else ⟨WithLp.toLp 2 (fun j : Fin (d + 3) ↦ if j = 0 then (1 : ℝ) else 0), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 (fun j : Fin (d + 3) ↦ if j = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Finset.sum_ite_eq']
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin (d + 3) ↦ if j = 0 then (1 : ℝ) else 0))]⟩
  have hp₁_inner : ∀ (i : Fin m₁) (a : A), a.1 ∈ V₁ i →
      0 < @inner ℝ _ _ (p₁ i).1 (f a).1 := fun i a ha ↦ by
    have hne : (V₁ i ∩ A).Nonempty := ⟨a.1, ha, a.2⟩
    simp only [p₁, hne, ↓reduceDIte]
    exact hV₁_inner i ⟨hne.choose, hne.choose_spec.2⟩ a hne.choose_spec.1 ha
  let v₁ : Bary m₁ → EuclideanSpace ℝ (Fin (d + 3)) := fun x ↦ ∑ i : Fin m₁, x.1 i • (p₁ i).1
  have hv₁_cont : Continuous v₁ :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  have hv₁_inner : ∀ (x : Bary m₁) (a : A), (∀ i ∈ barySupp x, a.1 ∈ V₁ i) →
      0 < @inner ℝ _ _ (v₁ x) (f a).1 := fun x a ha ↦ by
    rw [show @inner ℝ _ _ (v₁ x) (f a).1 =
        ∑ i : Fin m₁, x.1 i * @inner ℝ _ _ (p₁ i).1 (f a).1 by
      simp only [v₁, sum_inner, real_inner_smul_left]]
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ x.1 i * @inner ℝ _ _ (p₁ i).1 (f a).1 := fun i _ ↦ by
      by_cases hxi : x.1 i = 0
      · simp [hxi]
      · exact mul_nonneg (x.2.1 i) (hp₁_inner i a (ha i ((mem_barySupp x i).mpr hxi))).le
    have hex : ∃ i₀ : Fin m₁, x.1 i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin m₁, x.1 i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      linarith [x.2.2]
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 0 < x.1 i₀ * @inner ℝ _ _ (p₁ i₀).1 (f a).1 :=
      mul_pos (lt_of_le_of_ne (x.2.1 i₀) (Ne.symm hi₀))
        (hp₁_inner i₀ a (ha i₀ ((mem_barySupp x i₀).mpr hi₀)))
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))
  have hv₁_ne : ∀ x : PolySet m₁ L₁, v₁ x.1 ≠ 0 := fun x h0 ↦ by
    obtain ⟨a₀, ha₀V, ha₀A⟩ := x.2
    have hpos := hv₁_inner x.1 ⟨a₀, ha₀A⟩ fun i hi ↦ mem_iInter₂.mp ha₀V i hi
    rw [h0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  have hg₁_mem : ∀ x : PolySet m₁ L₁,
      (‖v₁ x.1‖)⁻¹ • v₁ x.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 := fun x ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv₁_ne x))
  let g₁ : C(PolySet m₁ L₁, StdSphere (d + 2)) :=
    ⟨fun x ↦ ⟨(‖v₁ x.1‖)⁻¹ • v₁ x.1, hg₁_mem x⟩,
      (((continuous_norm.comp (hv₁_cont.comp continuous_subtype_val)).inv₀
        fun x ↦ norm_ne_zero_iff.mpr (hv₁_ne x)).smul
        (hv₁_cont.comp continuous_subtype_val)).subtype_mk hg₁_mem⟩
  have hg₁_inner : ∀ (x : PolySet m₁ L₁) (a : A), (∀ i ∈ barySupp x.1, a.1 ∈ V₁ i) →
      0 < @inner ℝ _ _ (g₁ x).1 (f a).1 := fun x a ha ↦ by
    change 0 < @inner ℝ _ _ ((‖v₁ x.1‖)⁻¹ • v₁ x.1) (f a).1
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hv₁_ne x))) (hv₁_inner x.1 a ha)
  obtain ⟨gbar₁, hgbar₁⟩ := exists_skeleton_extension hK₁down hL₁down g₁
  -- Step 3: Obstruction cochain `c₁` on `(d + 4)`-tuples in `Fin m₁`.
  let K₁base : Finset (Fin m₁) → Prop := fun s ↦ L₁ s ∨ (K₁ s ∧ s.card ≤ d + 3)
  have haff_mem_base : ∀ (u : Fin (d + 4) → Fin m₁), K₁ (Finset.univ.image u) →
      ∀ t : StdSimplexBdry (d + 3), affineSimplex u t.1 ∈ PolySet m₁ K₁base := fun u hu t ↦ by
    have hsub := barySupp_affineSimplex_subset u t.1
    have hKsub : K₁ (barySupp (affineSimplex u t.1)) := hK₁down _ _ hsub hu
    by_cases hinj : Function.Injective u
    · obtain ⟨j, hj⟩ := t.2
      have hnot : u j ∉ barySupp (affineSimplex u t.1) := by
        rw [mem_barySupp, affineSimplex_apply_of_injective hinj]; exact not_not.mpr hj
      have hne : barySupp (affineSimplex u t.1) ≠ Finset.univ.image u := fun hEq ↦
        hnot (hEq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      have hlt : (barySupp (affineSimplex u t.1)).card < (Finset.univ.image u).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hle4 : (Finset.univ.image u).card ≤ d + 4 := hK₁dim _ hu
      exact Or.inr ⟨hKsub, by omega⟩
    · have hcard := card_image_lt_of_not_injective hinj
      exact Or.inr ⟨hKsub, (Finset.card_le_card hsub).trans (by omega)⟩
  let bdry₁ (u : Fin (d + 4) → Fin m₁) (hu : K₁ (Finset.univ.image u)) :
      C(StdSimplexBdry (d + 3), StdSphere (d + 2)) :=
    ⟨fun t ↦ gbar₁ ⟨affineSimplex u t.1, haff_mem_base u hu t⟩,
      gbar₁.continuous.comp (((affineSimplex u).continuous.comp continuous_subtype_val).subtype_mk
        (haff_mem_base u hu))⟩
  let c₁ : (Fin (d + 4) → Fin m₁) → ℤ := fun u ↦
    if hu : K₁ (Finset.univ.image u) then simplexBoundaryDeg d (bdry₁ u hu) else 0
  have hc₁_dup : ∀ u : Fin (d + 4) → Fin m₁, ¬ Function.Injective u → c₁ u = 0 := fun u hnot ↦ by
    by_cases hu : K₁ (Finset.univ.image u)
    · simp only [c₁, hu, ↓reduceDIte]
      have hcard := card_image_lt_of_not_injective hnot
      have hmem : ∀ t : StdSimplexFun (d + 3), affineSimplex u t ∈ PolySet m₁ K₁base := fun t ↦
        Or.inr ⟨hK₁down _ _ (barySupp_affineSimplex_subset u t) hu,
          (Finset.card_le_card (barySupp_affineSimplex_subset u t)).trans (by omega)⟩
      exact simplexBoundaryDeg_eq_zero_of_extends d (bdry₁ u hu)
        ⟨⟨fun t ↦ gbar₁ ⟨affineSimplex u t, hmem t⟩,
          gbar₁.continuous.comp ((affineSimplex u).continuous.subtype_mk hmem)⟩,
          fun _ ↦ rfl⟩
    · simp [c₁, hu]
  have hc₁_L₁ : ∀ u : Fin (d + 4) → Fin m₁, L₁ (Finset.univ.image u) → c₁ u = 0 := fun u hL ↦ by
    have hu : K₁ (Finset.univ.image u) := ⟨hL.choose, hL.choose_spec.1⟩
    simp only [c₁, hu, ↓reduceDIte]
    have hmem : ∀ t : StdSimplexFun (d + 3), affineSimplex u t ∈ PolySet m₁ K₁base := fun t ↦
      Or.inl (hL₁down _ _ (barySupp_affineSimplex_subset u t) hL)
    exact simplexBoundaryDeg_eq_zero_of_extends d (bdry₁ u hu)
      ⟨⟨fun t ↦ gbar₁ ⟨affineSimplex u t, hmem t⟩,
        gbar₁.continuous.comp ((affineSimplex u).continuous.subtype_mk hmem)⟩,
        fun _ ↦ rfl⟩
  have hc₁_perm : ∀ (u : Fin (d + 4) → Fin m₁) (ρ : Equiv.Perm (Fin (d + 4))),
      c₁ (u ∘ ρ) = (Equiv.Perm.sign ρ : ℤ) * c₁ u := fun u ρ ↦ by
    have himg : Finset.univ.image (u ∘ ρ) = Finset.univ.image u := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨ρ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨ρ.symm j, by simpa using hj⟩⟩
    by_cases hu : K₁ (Finset.univ.image u)
    · have huρ : K₁ (Finset.univ.image (u ∘ ρ)) := himg ▸ hu
      simp only [c₁, hu, huρ, ↓reduceDIte]
      have hcomp : bdry₁ (u ∘ ρ) huρ =
          (bdry₁ u hu).comp (permStdSimplexBdry ρ.symm) := by
        apply ContinuousMap.ext; intro t
        change gbar₁ ⟨affineSimplex (u ∘ ρ) t.1, _⟩ =
          gbar₁ ⟨affineSimplex u (permStdSimplexBdry ρ.symm t).1, _⟩
        congr 1; apply Subtype.ext; dsimp only
        rw [affineSimplex_comp_perm u ρ t.1]
        congr 1; apply Subtype.ext; funext j
        exact (permStdSimplexBdry_apply ρ.symm t j).symm
      rw [hcomp, simplexBoundaryDeg_comp_perm d (bdry₁ u hu) ρ.symm]
      simp
    · have huρ : ¬ K₁ (Finset.univ.image (u ∘ ρ)) := himg ▸ hu
      simp [c₁, hu, huρ]
  -- Step 4: Closed shrinking `V₁'`, carrier `τ₁`, and relative `(d + 3)`-cocycle `φ₁`.
  obtain ⟨V₁', hV₁'o, hV₁'cl, hV₁'cov⟩ := exists_closed_shrinking_of_normal m₁ V₁ hV₁o hV₁cov
  have hτ₁_ex : ∀ z : Z, ∃ i : Fin m₁, z ∈ V₁' i := fun z ↦ mem_iUnion.mp (hV₁'cov ▸ mem_univ z)
  choose τ₁ hτ₁ using hτ₁_ex
  let φ₁ : (Fin (d + 4) → Z) → ℤ := fun x ↦ c₁ (τ₁ ∘ x)
  let Oz : Z → Set Z := fun z ↦
    (⋂ i ∈ Finset.univ.filter (fun i : Fin m₁ ↦ z ∈ V₁ i), V₁ i) ∩
    (⋂ i ∈ Finset.univ.filter (fun i : Fin m₁ ↦ z ∉ closure (V₁' i)), (closure (V₁' i))ᶜ)
  have hOzo : ∀ z : Z, IsOpen (Oz z) := fun z ↦
    (isOpen_biInter_finset fun i _ ↦ hV₁o i).inter
      (isOpen_biInter_finset fun i _ ↦ isClosed_closure.isOpen_compl)
  have hzOz : ∀ z : Z, z ∈ Oz z := fun z ↦
    ⟨mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2,
     mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
  have hOz_tau : ∀ (z x : Z), x ∈ Oz z → z ∈ V₁ (τ₁ x) := fun z x hx ↦ by
    have hcl : z ∈ closure (V₁' (τ₁ x)) := by
      by_contra hnot
      have hcompl : x ∈ (closure (V₁' (τ₁ x)))ᶜ :=
        mem_iInter₂.mp hx.2 (τ₁ x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      exact hcompl (subset_closure (hτ₁ x))
    exact hV₁'cl (τ₁ x) hcl
  have hφ₁_rel : asCochainMk φ₁ ∈ relASCochainSubgroup Z A (d + 3) := by
    rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff,
      isLocallyZeroASCochain_iff_forall]
    intro a
    refine ⟨Subtype.val ⁻¹' (Oz a.1), (hOzo a.1).preimage continuous_subtype_val, hzOz a.1,
      fun x hx ↦ ?_⟩
    apply hc₁_L₁
    refine ⟨a.1, mem_iInter₂.mpr fun i hi ↦ ?_, a.2⟩
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
    exact hOz_tau a.1 (x r).1 (hx (mem_range_self r))
  have hφ₁_cocyc : (⟨asCochainMk φ₁, hφ₁_rel⟩ : RelASCochain Z A (d + 3)) ∈
      relASCocycleSubgroup Z A (d + 3) := by
    rw [mem_relASCocycleSubgroup_iff]
    apply Subtype.ext
    change asCoboundary Z (d + 3) (asCochainMk φ₁) = 0
    rw [asCoboundary_asCochainMk, asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
    intro z
    refine ⟨Oz z, hOzo z, hzOz z, fun w hw ↦ ?_⟩
    have hnot_inj : ¬ Function.Injective (τ₁ ∘ w) :=
      not_injective_of_subset_ncard_le (hV₁ord z) fun r ↦ hOz_tau z (w r) (hw (mem_range_self r))
    exact alternating_coboundary_eq_zero_of_not_injective c₁ hc₁_perm hc₁_dup (τ₁ ∘ w) hnot_inj
  -- Step 5: Exactness from `H^{d+3}_AS(Z, A; ℤ) = 0` gives relative coboundary witness `ψ`.
  have hclass0 : QuotientAddGroup.mk' (relASCoboundarySubgroup Z A (d + 3))
      ⟨⟨asCochainMk φ₁, hφ₁_rel⟩, hφ₁_cocyc⟩ = 0 := Subsingleton.elim _ 0
  obtain ⟨uRel, huRel⟩ := (mem_relASCoboundarySubgroup_succ_iff (d + 2)).mp
    ((QuotientAddGroup.eq_zero_iff _).mp hclass0)
  obtain ⟨ψ, hψ_eq⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z (d + 2)) uRel.1
  have hψ_locA :
      IsLocallyZeroASCochain (d + 2) (fun x : Fin (d + 3) → A ↦ ψ (Subtype.val ∘ x)) := by
    rw [← asCochainMk_eq_zero_iff, ← asRestrict_asCochainMk,
      show asCochainMk ψ = uRel.1 from hψ_eq]
    exact (asRestrict_eq_zero_iff_mem A (d + 2) uRel.1).mpr uRel.2
  have hψ_locZ : IsLocallyZeroASCochain (d + 3) (φ₁ - rawASCoboundary (d + 2) ψ) := by
    rw [← asCochainMk_eq_zero_iff, map_sub, ← asCoboundary_asCochainMk,
      show asCochainMk ψ = uRel.1 from hψ_eq]
    have hEq : asCoboundary Z (d + 2) uRel.1 = asCochainMk φ₁ := by
      simpa [val_relASCoboundary] using congrArg Subtype.val huRel
    rw [hEq, sub_self]
  exact exists_extension_from_coboundary hA z₀ hdim f V₁ V₁' hV₁o hV₁'cl τ₁ hτ₁
    K₁ L₁ rfl rfl g₁ hg₁_inner gbar₁ hgbar₁ c₁
    (fun u hu hmem ↦ by
      simp only [c₁, hu, ↓reduceDIte]
      congr 1)
    ψ hψ_locA hψ_locZ

end HighDimension

/-- **Hopf Extension Theorem**: let `Z` be a compact Hausdorff space, `A ⊆ Z` a closed subset, and
`n : ℕ`. If `HasCoveringDimLE Z (n + 1)` and `Subsingleton (RelASCohomology Z A (n + 1))`, then
every continuous map `f : C(A, StdSphere n)` extends to a continuous map `F : C(Z, StdSphere n)`. -/
theorem exists_extension_stdSphere_of_subsingleton_relASCohomology
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A : Set Z} (hA : IsClosed A) {n : ℕ}
    (hdim : HasCoveringDimLE Z (n + 1))
    (hrel : Subsingleton (RelASCohomology Z A (n + 1)))
    (f : C(A, StdSphere n)) :
    ∃ F : C(Z, StdSphere n), ∀ a : A, F a.1 = f a := by
  match n with
  | 0 => exact exists_extension_stdSphere_zero hA hrel f
  | 1 => exact exists_extension_stdSphere_one hA hrel f
  | d + 2 => exact exists_extension_stdSphere_succ_succ hA hdim hrel f

end PaperLib
