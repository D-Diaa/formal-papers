module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Normed.Module.DoubleDual

/-!
# Convex Minimization on Reflexive Banach and Hilbert Spaces

This module establishes the direct method of the calculus of variations for convex lower
semicontinuous functionals on real reflexive Banach spaces (Ekeland–Temam, Proposition 1.2)
and specializes it to real Hilbert spaces.

## Main results

* `Convex.isClosed_toWeakSpace_image_of_isClosed`: closed convex sets in a real normed space
  are weakly closed.
* `ConvexOn.lowerSemicontinuousOn_toWeakSpace`: convex lower semicontinuous functionals on a
  closed convex set are weakly lower semicontinuous.
* `ConvexOn.exists_continuous_affine_minorant`: every globally convex lower semicontinuous
  real-valued functional on a real normed space admits a continuous affine minorant.
* `InnerProductSpace.surjective_inclusionInDoubleDual`: every real Hilbert space is reflexive
  in the sense that the canonical bidual inclusion is surjective.
* `ConvexOn.exists_isMinOn_of_surjective_inclusionInDoubleDual`: a convex, lower
  semicontinuous, coercive functional on a nonempty closed convex subset of a reflexive real
  normed space attains a minimum.
* `StrictConvexOn.existsUnique_isMinOn_of_surjective_inclusionInDoubleDual`: strict convexity
  yields a unique minimizer.
* `ConvexOn.exists_isMinOn_of_hilbertSpace` and
  `StrictConvexOn.existsUnique_isMinOn_of_hilbertSpace`: Hilbert-space specializations.

## References

* I. Ekeland and R. Temam, *Convex Analysis and Variational Problems*, SIAM, Philadelphia,
  1999, Chapter II, Proposition 1.2.
-/

public section

open Filter Set Topology

universe u

namespace Convex

/-- Every closed convex subset of a real normed space is closed in the weak topology. -/
theorem isClosed_toWeakSpace_image_of_isClosed {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) :
    IsClosed (toWeakSpace ℝ E '' C) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  set x : E := (toWeakSpace ℝ E).symm w
  have hx : x ∉ C := by
    intro hxC
    apply hw
    exact ⟨x, hxC, (toWeakSpace ℝ E).apply_symm_apply w⟩
  obtain ⟨f, u, hfx, hC⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hx
  have hcont : Continuous (fun z : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip f
  have hopen : IsOpen {z : WeakSpace ℝ E | f ((toWeakSpace ℝ E).symm z) < u} :=
    isOpen_lt hcont continuous_const
  have hwU : w ∈ {z : WeakSpace ℝ E | f ((toWeakSpace ℝ E).symm z) < u} := hfx
  refine Filter.mem_of_superset (hopen.mem_nhds hwU) ?_
  intro z hz hmem
  rcases hmem with ⟨y, hyC, rfl⟩
  simp only [mem_ofPred_eq, LinearEquiv.symm_apply_apply] at hz
  linarith [hC y hyC]

end Convex

namespace ConvexOn

/-- A convex lower semicontinuous functional on a closed convex subset of a real normed space
is weakly lower semicontinuous on the image of that subset in the weak topology. -/
theorem lowerSemicontinuousOn_toWeakSpace {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {f : E → ℝ} (hC_closed : IsClosed C)
    (hf_conv : ConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C) :
    LowerSemicontinuousOn (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w))
      (toWeakSpace ℝ E '' C) := by
  intro w hw y hy
  set S : Set E := {x ∈ C | f x ≤ y}
  have hS_conv : Convex ℝ S := hf_conv.convex_le y
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxC : x ∈ C
    · have hfx : y < f x := lt_of_not_ge fun hle ↦ hx ⟨hxC, hle⟩
      have hnhds : {z : E | y < f z} ∈ 𝓝[C] x := hf_lsc x hxC y hfx
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
      rcases hnhds with ⟨U, hU, hsub⟩
      refine Filter.mem_of_superset hU ?_
      intro z hzU hzS
      have : y < f z := hsub ⟨hzU, hzS.1⟩
      linarith [hzS.2]
    · exact Filter.mem_of_superset (hC_closed.isOpen_compl.mem_nhds hxC)
        fun z hz hmem ↦ hz hmem.1
  have hW_closed : IsClosed (toWeakSpace ℝ E '' S) :=
    Convex.isClosed_toWeakSpace_image_of_isClosed hS_conv hS_closed
  have hw_not : w ∉ toWeakSpace ℝ E '' S := by
    rintro ⟨x, hxS, rfl⟩
    simp only [LinearEquiv.symm_apply_apply] at hy
    linarith [hxS.2]
  have hmem : (toWeakSpace ℝ E '' S)ᶜ ∈ 𝓝 w := hW_closed.isOpen_compl.mem_nhds hw_not
  refine Filter.mem_of_superset
    (inter_mem (mem_nhdsWithin_of_mem_nhds hmem) self_mem_nhdsWithin) ?_
  intro z hz
  rcases hz with ⟨hz_not, ⟨x, hxC, rfl⟩⟩
  by_contra hle
  push Not at hle
  apply hz_not
  exact ⟨x, ⟨hxC, by simpa using hle⟩, rfl⟩

/-- Every globally convex, lower semicontinuous real-valued functional on a real normed space
admits a continuous affine minorant `fun x ↦ ℓ x + c`. -/
theorem exists_continuous_affine_minorant {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lsc : LowerSemicontinuous f) :
    ∃ (ℓ : StrongDual ℝ E) (c : ℝ), ∀ x : E, ℓ x + c ≤ f x := by
  set epi : Set (E × ℝ) := {p : E × ℝ | f p.1 ≤ p.2}
  have hepi_conv : Convex ℝ epi := by
    intro p hp q hq a b ha hb hab
    change f (a • p.1 + b • q.1) ≤ a * p.2 + b * q.2
    have h1 := hf_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    have h2 : a * f p.1 + b * f q.1 ≤ a * p.2 + b * q.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    exact h1.trans h2
  have hepi_closed : IsClosed epi := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    have hlt : p.2 < f p.1 := lt_of_not_ge hp
    let m : ℝ := (p.2 + f p.1) / 2
    have hm1 : p.2 < m := by dsimp only [m]; linarith
    have hm2 : m < f p.1 := by dsimp only [m]; linarith
    have hU1 : {x : E | m < f x} ∈ 𝓝 p.1 := hf_lsc p.1 m hm2
    have hU2 : {t : ℝ | t < m} ∈ 𝓝 p.2 := (isOpen_gt' m).mem_nhds hm1
    have hprod : ({x : E | m < f x} ×ˢ {t : ℝ | t < m}) ∈ 𝓝 p :=
      prod_mem_nhds hU1 hU2
    refine Filter.mem_of_superset hprod ?_
    intro q hq hmem
    have hq1 : m < f q.1 := hq.1
    have hq2 : q.2 < m := hq.2
    have hq3 : f q.1 ≤ q.2 := hmem
    linarith
  have hnot : ((0 : E), f 0 - 1) ∉ epi := by
    change ¬ (f 0 ≤ f 0 - 1)
    linarith
  obtain ⟨L, u, hL0, hLepi⟩ := geometric_hahn_banach_point_closed hepi_conv hepi_closed hnot
  set α : ℝ := L ((0 : E), (1 : ℝ))
  have h0mem : ((0 : E), f 0) ∈ epi := show f 0 ≤ f 0 from le_rfl
  have hα_pos : 0 < α := by
    have hdiff : ((0 : E), f 0) - ((0 : E), f 0 - 1) = ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    have hlt : L ((0 : E), f 0 - 1) < L ((0 : E), f 0) := hL0.trans (hLepi _ h0mem)
    have : L ((0 : E), (1 : ℝ)) = L ((0 : E), f 0) - L ((0 : E), f 0 - 1) := by
      rw [← map_sub, hdiff]
    linarith
  set ℓ : StrongDual ℝ E := (-α⁻¹) • (L.comp (ContinuousLinearMap.inl ℝ E ℝ))
  refine ⟨ℓ, u / α, fun x ↦ ?_⟩
  have hmem : (x, f x) ∈ epi := show f x ≤ f x from le_rfl
  have hbound : u < L (x, f x) := hLepi (x, f x) hmem
  have hdecomp : (x, f x) = (x, (0 : ℝ)) + f x • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  have hLval : L (x, f x) = L (x, (0 : ℝ)) + f x * α := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, smul_eq_mul]
  have hℓx : ℓ x = -α⁻¹ * L (x, (0 : ℝ)) := rfl
  rw [hℓx]
  have hmul : u / α < α⁻¹ * L (x, (0 : ℝ)) + f x := by
    rw [div_eq_inv_mul]
    have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
    have hstep : α⁻¹ * u < α⁻¹ * L (x, f x) := mul_lt_mul_of_pos_left hbound hinv_pos
    rw [hLval] at hstep
    have hcancel : α⁻¹ * (L (x, (0 : ℝ)) + f x * α) = α⁻¹ * L (x, (0 : ℝ)) + f x := by
      field_simp [hα_pos.ne']
    linarith [hstep, hcancel]
  linarith

/-- Ekeland–Temam Proposition 1.2 (existence): a convex, lower semicontinuous, coercive
functional on a nonempty closed convex subset of a reflexive real normed space attains a
global minimum on that subset. -/
theorem exists_isMinOn_of_surjective_inclusionInDoubleDual {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} {f : E → ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hf_conv : ConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C)
    (hf_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ C, R < ‖x‖ → M < f x) :
    ∃ x₀ ∈ C, IsMinOn f C x₀ := by
  rcases hC_ne with ⟨x₁, hx₁⟩
  set S : Set E := {x ∈ C | f x ≤ f x₁}
  have hS_ne : S.Nonempty := ⟨x₁, hx₁, le_rfl⟩
  have hS_conv : Convex ℝ S := hf_conv.convex_le (f x₁)
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxC : x ∈ C
    · have hfx : f x₁ < f x := lt_of_not_ge fun hle ↦ hx ⟨hxC, hle⟩
      have hnhds : {z : E | f x₁ < f z} ∈ 𝓝[C] x := hf_lsc x hxC (f x₁) hfx
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
      rcases hnhds with ⟨U, hU, hsub⟩
      refine Filter.mem_of_superset hU ?_
      intro z hzU hzS
      have : f x₁ < f z := hsub ⟨hzU, hzS.1⟩
      linarith [hzS.2]
    · exact Filter.mem_of_superset (hC_closed.isOpen_compl.mem_nhds hxC)
        fun z hz hmem ↦ hz hmem.1
  have hS_bdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := hf_coercive (f x₁)
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨max R 0, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hRlt : R < ‖x‖ := (le_max_left R 0).trans_lt hgt
    have : f x₁ < f x := hR x hx.1 hRlt
    linarith [hx.2]
  have hW_closed : IsClosed (toWeakSpace ℝ E '' S) :=
    Convex.isClosed_toWeakSpace_image_of_isClosed hS_conv hS_closed
  have hW_compact : IsCompact (toWeakSpace ℝ E '' S) := by
    have hc := TauCeti.isCompact_closure_toWeakSpace_of_isBounded hRefl hS_bdd
    rwa [hW_closed.closure_eq] at hc
  have hW_ne : (toWeakSpace ℝ E '' S).Nonempty := hS_ne.image _
  have hf_S_conv : ConvexOn ℝ S f := hf_conv.subset (fun _ hx ↦ hx.1) hS_conv
  have hf_S_lsc : LowerSemicontinuousOn f S := hf_lsc.mono (fun _ hx ↦ hx.1)
  have hW_lsc : LowerSemicontinuousOn (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w))
      (toWeakSpace ℝ E '' S) :=
    lowerSemicontinuousOn_toWeakSpace hS_closed hf_S_conv hf_S_lsc
  obtain ⟨w₀, hw₀, hw₀_min⟩ := hW_lsc.exists_isMinOn hW_ne hW_compact
  rcases hw₀ with ⟨x₀, hx₀S, rfl⟩
  refine ⟨x₀, hx₀S.1, fun x hxC ↦ ?_⟩
  by_cases hle : f x ≤ f x₁
  · have hmem : toWeakSpace ℝ E x ∈ toWeakSpace ℝ E '' S := ⟨x, ⟨hxC, hle⟩, rfl⟩
    have hmin := hw₀_min hmem
    simpa using hmin
  · push Not at hle
    exact hx₀S.2.trans hle.le

end ConvexOn

namespace StrictConvexOn

/-- Ekeland–Temam Proposition 1.2 (existence and uniqueness): a strictly convex, lower
semicontinuous, coercive functional on a nonempty closed convex subset of a reflexive real
normed space has a unique global minimizer on that subset. -/
theorem existsUnique_isMinOn_of_surjective_inclusionInDoubleDual {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} {f : E → ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hf_strict : StrictConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C)
    (hf_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ C, R < ‖x‖ → M < f x) :
    ∃! x₀, x₀ ∈ C ∧ IsMinOn f C x₀ := by
  obtain ⟨x₀, hx₀C, hx₀_min⟩ :=
    hf_strict.convexOn.exists_isMinOn_of_surjective_inclusionInDoubleDual
      hRefl hC_ne hC_closed hf_lsc hf_coercive
  refine ⟨x₀, ⟨hx₀C, hx₀_min⟩, ?_⟩
  rintro x₁ ⟨hx₁C, hx₁_min⟩
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₀ ∈ C :=
    hf_strict.1 hx₁C hx₀C (by norm_num) (by norm_num) (by norm_num)
  have hlt : f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₀) <
      (1 / 2 : ℝ) * f x₁ + (1 / 2 : ℝ) * f x₀ :=
    hf_strict.2 hx₁C hx₀C hne (by norm_num) (by norm_num) (by norm_num)
  have hle1 : f x₀ ≤ f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₀) := hx₀_min hmid_mem
  have heq : f x₁ = f x₀ := le_antisymm (hx₁_min hx₀C) (hx₀_min hx₁C)
  linarith

end StrictConvexOn

namespace InnerProductSpace

/-- Every real Hilbert space is reflexive: the canonical evaluation map into the bidual is
surjective. -/
private theorem surjective_inclusionInDoubleDual (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃ₗᵢ[ℝ] StrongDual ℝ H := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H := Φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨e.symm ψ, ?_⟩
  ext f
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  change f (e.symm ψ) = Φ f
  conv_lhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) (e.symm ψ) = Φ f
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  change (InnerProductSpace.toDual ℝ H (e.symm ψ)) (e.symm f) = Φ f
  rw [show InnerProductSpace.toDual ℝ H (e.symm ψ) = ψ from e.apply_symm_apply ψ]
  change Φ (e (e.symm f)) = Φ f
  rw [e.apply_symm_apply]

end InnerProductSpace

namespace ConvexOn

/-- Hilbert-space specialization of Ekeland–Temam Proposition 1.2 (existence). -/
theorem exists_isMinOn_of_hilbertSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} {f : H → ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hf_conv : ConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C)
    (hf_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ C, R < ‖x‖ → M < f x) :
    ∃ x₀ ∈ C, IsMinOn f C x₀ :=
  hf_conv.exists_isMinOn_of_surjective_inclusionInDoubleDual
    (InnerProductSpace.surjective_inclusionInDoubleDual H) hC_ne hC_closed hf_lsc hf_coercive

end ConvexOn

namespace StrictConvexOn

/-- Hilbert-space specialization of Ekeland–Temam Proposition 1.2 (existence and uniqueness). -/
theorem existsUnique_isMinOn_of_hilbertSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} {f : H → ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hf_strict : StrictConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C)
    (hf_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ C, R < ‖x‖ → M < f x) :
    ∃! x₀, x₀ ∈ C ∧ IsMinOn f C x₀ :=
  hf_strict.existsUnique_isMinOn_of_surjective_inclusionInDoubleDual
    (InnerProductSpace.surjective_inclusionInDoubleDual H) hC_ne hC_closed hf_lsc hf_coercive

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`: the shifted quadratic
functional `fun x ↦ ‖x - c‖ ^ 2` attains its unique global minimum at `c = (1, -2)`. -/
theorem existsUnique_isMinOn_euclidean_fin_two_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    ∃! x₀ : EuclideanSpace ℝ (Fin 2),
      x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsMinOn (fun x ↦ ‖x - c‖ ^ 2) Set.univ x₀ := by
  intro c
  have hstrict : StrictConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - c‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    dsimp only
    have hsub : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hsub]
    have hnorm : ‖a • (x - c) + b • (y - c)‖ ^ 2 =
        a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      have hxy_sub : x - y = (x - c) - (y - c) := by abel
      have h1 := norm_add_sq_real (a • (x - c)) (b • (y - c))
      have h2 := norm_sub_sq_real (x - c) (y - c)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
        real_inner_smul_left, real_inner_smul_right] at h1
      have ha1 : a = 1 - b := by linarith
      rw [hxy_sub, h1, h2, ha1]
      ring
    rw [hnorm]
    have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
    simp only [smul_eq_mul]
    linarith
  have hlsc : LowerSemicontinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - c‖ ^ 2) Set.univ :=
    ((continuous_id.sub continuous_const).norm.pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
  have hcoerc : ∀ M : ℝ, ∃ R : ℝ,
      ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ Set.univ → R < ‖x‖ → M < ‖x - c‖ ^ 2 := by
    intro M
    refine ⟨‖c‖ + max 0 M + 1, fun x _ hx ↦ ?_⟩
    have htri : ‖x‖ - ‖c‖ ≤ ‖x - c‖ := norm_sub_norm_le x c
    have hge : max 0 M + 1 < ‖x - c‖ := by linarith
    have hnonneg : 0 ≤ max 0 M := le_max_left 0 M
    have hsq : (max 0 M + 1) ^ 2 < ‖x - c‖ ^ 2 := by nlinarith
    have hM : M ≤ max 0 M := le_max_right 0 M
    nlinarith
  exact hstrict.existsUnique_isMinOn_of_hilbertSpace univ_nonempty isClosed_univ hlsc hcoerc

end StrictConvexOn

end
