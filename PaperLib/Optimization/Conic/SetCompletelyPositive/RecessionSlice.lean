module

public import PaperLib.Optimization.Conic.FinitelyGenerated
public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Recession.Basic

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Recession Cones and Conic-Affine Slice Implications

This module develops the finite-dimensional recession-cone calculus and conic-affine
set-implication duality underlying completely positive and conic-slice reformulations:

1. **Finite-dimensional recession cone calculus**:
   - Boundedness characterization `PaperLib.Convex.isBounded_iff_recessionCone_eq_bot`: a nonempty
     closed convex subset `C` of a finite-dimensional real normed space is bounded if and only if
     `Set.recessionCone ℝ C = ⊥`.
   - Monotonicity and intersection calculus: `PaperLib.Convex.recessionCone_mono_of_nonempty`,
     `PaperLib.Convex.recessionCone_inter`, `PaperLib.ProperCone.recessionCone_coe`,
     `PaperLib.Set.recessionCone_inner_eq`, and `PaperLib.ProperCone.recessionCone_inter_inner_eq`
     showing that the recession cone of `{x ∈ K | ∀ i, inner ℝ (A i) x = b i}` equals
     `{x ∈ K | ∀ i, inner ℝ (A i) x = 0}` whenever the slice is nonempty.
2. **Conic-affine set-implication duality**:
   - Unconditional dual sufficiency `PaperLib.ProperCone.subset_halfspace_of_exists_dual`: if there
     exists `lam ∈ ProperCone.innerDual (Ky : Set ℝ)` with `lam * d₁ ≤ d₂` and
     `lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E)`, then
     `{x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁} ⊆ {x ∈ K | inner ℝ f₂ x ≤ d₂}`.
   - Exact converses for `Ky = ⊥` (equality slice) and `Ky = ProperCone.positive ℝ ℝ`
     (inequality slice): `PaperLib.ProperCone.exists_dual_of_subset_halfspace_of_fg` when `K` is
     finitely generated and the slice is nonempty, and
     `PaperLib.ProperCone.exists_dual_of_subset_halfspace_of_mem_intrinsicInterior` when the slice
     meets `intrinsicInterior ℝ (K : Set E)`, together with `↔` formulations.
3. **Planar non-vacuity and sharpness witnesses**:
   - Bounded simplex and unbounded diagonal ray slices on `EuclideanSpace ℝ (Fin 2)`.
   - Non-vacuous positive dual multiplier witness and an empty-slice sharpness witness on
     `ProperCone.nonnegOrthant (Fin 2)` demonstrating that subset inclusion holds vacuously while
     no dual multiplier exists when the conic-affine slice is empty.

## Main results

- `PaperLib.Bornology.IsBounded.recessionCone_eq_bot`,
  `PaperLib.Convex.isBounded_iff_recessionCone_eq_bot`,
  `PaperLib.Convex.recessionCone_mono_of_nonempty`, `PaperLib.Convex.recessionCone_inter`.
- `PaperLib.ProperCone.recessionCone_coe`, `PaperLib.Set.recessionCone_forall_inner_eq`,
  `PaperLib.Set.recessionCone_inner_eq`, `PaperLib.ProperCone.recessionCone_inter_inner_eq`.
- `PaperLib.ProperCone.innerDual_positive_real`, `PaperLib.ProperCone.innerDual_bot_real`.
- `PaperLib.ProperCone.subset_halfspace_of_exists_dual`,
  `PaperLib.ProperCone.exists_dual_of_subset_halfspace_of_fg`,
  `PaperLib.ProperCone.subset_halfspace_iff_exists_dual_of_fg`,
  `PaperLib.ProperCone.exists_dual_of_subset_halfspace_of_mem_intrinsicInterior`,
  `PaperLib.ProperCone.subset_halfspace_iff_exists_dual_of_mem_intrinsicInterior`.
- `PaperLib.ProperCone.isBounded_simplexSlice_fin2`,
  `PaperLib.ProperCone.not_isBounded_diagSlice_fin2`,
  `PaperLib.ProperCone.exists_dual_witness_fin2`,
  `PaperLib.ProperCone.empty_slice_subset_without_dual_fin2`.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
  DOI: `10.1515/9781400873173`.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  DOI: `10.1017/cbo9780511804441`.
- I. M. Bomze, M. Dür, E. de Klerk, C. Roos, A. J. Quist, and T. Terlaky,
  *On Copositive Programming and Standard Quadratic Optimization Problems*,
  J. Global Optim. 18 (2000), 301–320. DOI: `10.1023/a:1026583532263`.
- S. Burer, *On the copositive representation of binary and continuous nonconvex quadratic
  programs*, Math. Program. 120 (2009), 479–495. DOI: `10.1007/s10107-008-0223-z`.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

/-! ### Section 1: Finite-Dimensional Recession Cone Calculus (`prop:ReccCones`) -/

namespace PaperLib

section BoundedRecession

/-- Any bounded nonempty subset of a real normed space has trivial recession cone `⊥`. -/
theorem Bornology.IsBounded.recessionCone_eq_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC_bdd : Bornology.IsBounded C) (hC_ne : C.Nonempty) :
    Set.recessionCone ℝ C = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hv0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨x₀, hx₀⟩ := hC_ne
  obtain ⟨R, hR⟩ := hC_bdd.exists_norm_le
  let M : ℝ := max R 0
  let t : ℝ := (M + ‖x₀‖ + 1) / ‖v‖
  have ht_nonneg : 0 ≤ t := by positivity
  have hnorm_mem : ‖x₀ + t • v‖ ≤ M :=
    (hR _ (Set.mem_recessionCone.mp hv x₀ hx₀ t ht_nonneg)).trans (le_max_left R 0)
  have htv_norm : ‖t • v‖ = M + ‖x₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht_nonneg]; exact div_mul_cancel₀ _ hv_pos.ne'
  have htri : ‖t • v‖ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
    calc ‖t • v‖ = ‖(x₀ + t • v) - x₀‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := norm_sub_le _ _
  linarith

/-- A nonempty closed convex subset `C` of a finite-dimensional real normed space is bounded if and
only if its recession cone `Set.recessionCone ℝ C` is trivial (`⊥`). -/
theorem Convex.isBounded_iff_recessionCone_eq_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) (hC_ne : C.Nonempty) :
    Bornology.IsBounded C ↔ Set.recessionCone ℝ C = ⊥ := by
  refine ⟨fun hbdd ↦ Bornology.IsBounded.recessionCone_eq_bot hbdd hC_ne, fun hrec ↦ ?_⟩
  by_contra hnbdd
  have hex : ∀ n : ℕ, ∃ x ∈ C, (n : ℝ) + 1 < ‖x‖ := fun n ↦ by
    by_contra hle; push Not at hle
    exact hnbdd (isBounded_iff_forall_norm_le.mpr ⟨(n : ℝ) + 1, hle⟩)
  choose x hxC hxnorm using hex
  let u : ℕ → E := fun n ↦ (‖x n‖)⁻¹ • x n
  have hu_sphere : ∀ n, u n ∈ sphere (0 : E) 1 := fun n ↦ by
    have hpos : 0 < ‖x n‖ := lt_trans (by positivity) (hxnorm n)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_mul_cancel₀ hpos.ne'
  obtain ⟨v, hv_sphere, φ, hφ_mono, hu_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sphere
  have hv_ne : v ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv_sphere]; exact one_ne_zero)
  have hv_rec : v ∈ Set.recessionCone ℝ C := by
    rw [Set.mem_recessionCone]
    intro y hy t ht
    let r : ℕ → ℝ := fun k ↦ ‖x (φ k)‖
    have hr_gt : ∀ k : ℕ, (k : ℝ) + 1 < r k := fun k ↦ by
      have hk : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      exact lt_of_le_of_lt (by linarith) (hxnorm (φ k))
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ lt_trans (by positivity) (hr_gt k)
    have hr_top : Tendsto r atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      ⟨Nat.ceil (max b 0), fun k hk ↦ by
        have hk1 : max b 0 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
        linarith [le_max_left b 0, hr_gt k]⟩
    have hev_mem : ∀ᶠ k in atTop, (1 - t / r k) • y + t • u (φ k) ∈ C := by
      filter_upwards [hr_top.eventually_ge_atTop t] with k htk
      have hconv := hC_conv hy (hxC (φ k))
        (sub_nonneg.mpr ((div_le_one (hr_pos k)).mpr htk))
        (div_nonneg ht (hr_pos k).le) (sub_add_cancel 1 (t / r k))
      have hsmul : (t / r k) • x (φ k) = t • u (φ k) := by
        dsimp only [u, r]; rw [div_eq_mul_inv, mul_smul]
      rwa [hsmul] at hconv
    have hlim_seq : Tendsto (fun k ↦ (1 - t / r k) • y + t • u (φ k)) atTop (𝓝 (y + t • v)) := by
      have h1 : Tendsto (fun k ↦ (1 - t / r k) • y) atTop (𝓝 (((1 : ℝ) - 0) • y)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hr_top)).smul_const y
      rw [sub_zero, one_smul] at h1
      exact h1.add (tendsto_const_nhds.smul hu_lim)
    exact hC_closed.mem_of_tendsto hlim_seq hev_mem
  rw [hrec, Submodule.mem_bot] at hv_rec
  exact hv_ne hv_rec

end BoundedRecession

section RecessionCalculus

/-- If `A ⊆ B` with `A` nonempty and `B` closed and convex in a real topological vector space,
then `Set.recessionCone ℝ A ≤ Set.recessionCone ℝ B`. -/
theorem Convex.recessionCone_mono_of_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {A B : Set E} (hAB : A ⊆ B) (hAne : A.Nonempty)
    (hB_conv : Convex ℝ B) (hB_closed : IsClosed B) :
    Set.recessionCone ℝ A ≤ Set.recessionCone ℝ B := by
  intro v hv
  rw [Set.mem_recessionCone] at hv ⊢
  intro x hx t ht
  obtain ⟨x₀, hx₀⟩ := hAne
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let z : ℕ → E := fun n ↦ (1 - c n) • x + c n • (x₀ + (((n : ℝ) + 1) * t) • v)
  have hz_mem : ∀ n : ℕ, z n ∈ B := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact hB_conv hx (hAB (hv x₀ hx₀ (((n : ℝ) + 1) * t) (mul_nonneg hn_pos.le ht)))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))
      (inv_nonneg.mpr hn_pos.le) (sub_add_cancel 1 (c n))
  have hz_fun : z = fun n ↦ (1 - c n) • x + c n • x₀ + t • v := funext fun n ↦ by
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [z, c]
    rw [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul, add_assoc]
  have hc_lim : Tendsto c atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz_lim : Tendsto z atTop (𝓝 (x + t • v)) := by
    rw [hz_fun]
    have h1 : Tendsto (fun n ↦ (1 - c n) • x) atTop (𝓝 (((1 : ℝ) - 0) • x)) :=
      (tendsto_const_nhds.sub hc_lim).smul_const x
    have h2 : Tendsto (fun n ↦ c n • x₀) atTop (𝓝 ((0 : ℝ) • x₀)) := hc_lim.smul_const x₀
    rw [sub_zero, one_smul] at h1; rw [zero_smul] at h2
    have h12 : Tendsto (fun n ↦ (1 - c n) • x + c n • x₀) atTop (𝓝 (x + 0)) := h1.add h2
    rw [add_zero] at h12
    exact h12.add tendsto_const_nhds
  exact hB_closed.mem_of_tendsto hz_lim (Eventually.of_forall hz_mem)

/-- For closed convex sets `C₁` and `C₂` with nonempty intersection, the recession cone of
`C₁ ∩ C₂` equals the meet `Set.recessionCone ℝ C₁ ⊓ Set.recessionCone ℝ C₂`. -/
theorem Convex.recessionCone_inter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {C₁ C₂ : Set E} (hC₁_conv : Convex ℝ C₁) (hC₁_closed : IsClosed C₁)
    (hC₂_conv : Convex ℝ C₂) (hC₂_closed : IsClosed C₂) (hne : (C₁ ∩ C₂).Nonempty) :
    Set.recessionCone ℝ (C₁ ∩ C₂) = Set.recessionCone ℝ C₁ ⊓ Set.recessionCone ℝ C₂ := by
  refine le_antisymm
    (le_inf (Convex.recessionCone_mono_of_nonempty inter_subset_left hne hC₁_conv hC₁_closed)
      (Convex.recessionCone_mono_of_nonempty inter_subset_right hne hC₂_conv hC₂_closed)) ?_
  intro v hv
  rw [Submodule.mem_inf, Set.mem_recessionCone, Set.mem_recessionCone] at hv
  rw [Set.mem_recessionCone]
  exact fun x ⟨hx₁, hx₂⟩ t ht ↦ ⟨hv.1 x hx₁ t ht, hv.2 x hx₂ t ht⟩

/-- The recession cone of a proper cone `K : ProperCone ℝ E` has carrier `K`. -/
theorem ProperCone.recessionCone_coe {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [Module ℝ E] (K : ProperCone ℝ E) :
    (Set.recessionCone ℝ (K : Set E) : Set E) = K :=
  congrArg SetLike.coe (PointedCone.recessionCone_coe (K : PointedCone ℝ E))

/-- For any family of inner-product equality constraints `{x | ∀ i, inner ℝ (A i) x = b i}` that
is nonempty, its recession cone is `{x | ∀ i, inner ℝ (A i) x = 0}`. -/
theorem Set.recessionCone_forall_inner_eq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : ι → E) (b : ι → ℝ)
    (hne : {x : E | ∀ i, inner ℝ (A i) x = b i}.Nonempty) :
    (Set.recessionCone ℝ {x : E | ∀ i, inner ℝ (A i) x = b i} : Set E) =
      {x : E | ∀ i, inner ℝ (A i) x = 0} := by
  let f : ι → (E →ᵃ[ℝ] ℝ) := fun i ↦
    (innerSL ℝ (A i)).toLinearMap.toAffineMap - AffineMap.const ℝ E (b i)
  let g : ι × Bool → (E →ᵃ[ℝ] ℝ) := fun p ↦ cond p.2 (f p.1) (-f p.1)
  have hf_lin : ∀ i v, (f i).linear v = inner ℝ (A i) v := fun i v ↦ by simp [f]
  have hset1 : {x : E | ∀ i, inner ℝ (A i) x = b i} = {x : E | ∀ p, g p x ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool]
    refine forall_congr' fun i ↦ ?_
    have ht : (g (i, true)) x = inner ℝ (A i) x - b i := rfl
    have hf : (g (i, false)) x = -(inner ℝ (A i) x - b i) := rfl
    rw [ht, hf, neg_nonpos, and_comm, ← le_antisymm_iff, sub_eq_zero]
  have hset2 : {v : E | ∀ p, (g p).linear v ≤ 0} = {v : E | ∀ i, inner ℝ (A i) v = 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool]
    refine forall_congr' fun i ↦ ?_
    have ht : (g (i, true)).linear v = inner ℝ (A i) v := hf_lin i v
    have hf : (g (i, false)).linear v = -inner ℝ (A i) v := by simp [g, hf_lin]
    rw [ht, hf, neg_nonpos, and_comm, ← le_antisymm_iff]
  rw [hset1] at hne ⊢
  exact (Set.recessionCone_setOf_forall_eq g hne).trans hset2

/-- For a nonempty hyperplane `{x : E | inner ℝ a x = b}` in a real inner product space, its
recession cone is `{x : E | inner ℝ a x = 0}`. -/
theorem Set.recessionCone_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b : ℝ) (hne : {x : E | inner ℝ a x = b}.Nonempty) :
    (Set.recessionCone ℝ {x : E | inner ℝ a x = b} : Set E) =
      {x : E | inner ℝ a x = 0} := by
  have hne' : {x : E | ∀ _ : Unit, inner ℝ a x = b}.Nonempty := by simpa using hne
  simpa using Set.recessionCone_forall_inner_eq (fun _ : Unit ↦ a) (fun _ : Unit ↦ b) hne'

/-- For a proper cone `K : ProperCone ℝ E` and finite inner-product equality constraints
`A : Fin m → E`, `b : Fin m → ℝ` such that `{x ∈ K | ∀ i, inner ℝ (A i) x = b i}` is nonempty,
its recession cone equals `{x ∈ K | ∀ i, inner ℝ (A i) x = 0}`. -/
theorem ProperCone.recessionCone_inter_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ProperCone ℝ E) {m : ℕ} (A : Fin m → E) (b : Fin m → ℝ)
    (hne : {x ∈ K | ∀ i, inner ℝ (A i) x = b i}.Nonempty) :
    (Set.recessionCone ℝ {x ∈ K | ∀ i, inner ℝ (A i) x = b i} : Set E) =
      {x ∈ K | ∀ i, inner ℝ (A i) x = 0} := by
  let S : Set E := {x : E | ∀ i, inner ℝ (A i) x = b i}
  have hS_eq : S = ⋂ i, {x : E | inner ℝ (A i) x = b i} := by ext x; simp [S]
  have hS_closed : IsClosed S := hS_eq ▸
    isClosed_iInter fun i ↦ isClosed_singleton.preimage (innerSL ℝ (A i)).continuous
  have hS_conv : Convex ℝ S := hS_eq ▸
    convex_iInter fun i ↦ (convex_singleton (b i)).linear_preimage (innerSL ℝ (A i)).toLinearMap
  have hS_ne : S.Nonempty := (hne : ((K : Set E) ∩ S).Nonempty).mono inter_subset_right
  change (Set.recessionCone ℝ ((K : Set E) ∩ S) : Set E) = _
  rw [Convex.recessionCone_inter K.convex K.isClosed hS_conv hS_closed hne]
  ext v
  simp only [Submodule.coe_inf, mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
  have hvK : v ∈ Set.recessionCone ℝ (K : Set E) ↔ v ∈ K := by
    rw [← SetLike.mem_coe, ProperCone.recessionCone_coe K]; rfl
  have hvS : v ∈ Set.recessionCone ℝ S ↔ ∀ i, inner ℝ (A i) v = 0 := by
    rw [← SetLike.mem_coe, Set.recessionCone_forall_inner_eq A b hS_ne]; rfl
  rw [hvK, hvS]

end RecessionCalculus

end PaperLib

/-! ### Section 2: Conic-Affine Set-Implication Duality (`lem:SetImplications`) -/

namespace PaperLib.ProperCone

open _root_.ProperCone

section RealCone

/-- The nonnegative half-line cone `ProperCone.positive ℝ ℝ` is self-dual. -/
theorem innerDual_positive_real :
    ProperCone.innerDual ((ProperCone.positive ℝ ℝ : ProperCone ℝ ℝ) : Set ℝ) =
      ProperCone.positive ℝ ℝ := by
  ext lam
  rw [mem_innerDual]
  refine ⟨fun h ↦ ?_, fun hlam y hy ↦ ?_⟩
  · simpa [RCLike.inner_apply, RCLike.conj_to_real] using
      h (show (1 : ℝ) ∈ ((ProperCone.positive ℝ ℝ : ProperCone ℝ ℝ) : Set ℝ) from
        ProperCone.mem_positive.mpr zero_le_one)
  · simp only [RCLike.inner_apply, RCLike.conj_to_real]
    exact mul_nonneg (ProperCone.mem_positive.mp hlam) (ProperCone.mem_positive.mp hy)

/-- The inner dual of the trivial cone `⊥ : ProperCone ℝ ℝ` is the whole space `⊤`. -/
theorem innerDual_bot_real :
    ProperCone.innerDual ((⊥ : ProperCone ℝ ℝ) : Set ℝ) = ⊤ := by
  ext lam; simp [mem_innerDual]

end RealCone

section SetImplications

/-- **Unconditional dual sufficiency for conic-affine slice implications**: if there exists a dual
multiplier `lam ∈ ProperCone.innerDual (Ky : Set ℝ)` satisfying `lam * d₁ ≤ d₂` and
`lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E)`, then every `x ∈ K` admitting `y ∈ Ky` with
`inner ℝ f₁ x + y = d₁` satisfies `inner ℝ f₂ x ≤ d₂`. -/
theorem subset_halfspace_of_exists_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ProperCone ℝ E} {Ky : ProperCone ℝ ℝ}
    {f₁ f₂ : E} {d₁ d₂ : ℝ}
    (hdual : ∃ lam ∈ ProperCone.innerDual (Ky : Set ℝ),
      lam * d₁ ≤ d₂ ∧ lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E)) :
    {x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁} ⊆ {x ∈ K | inner ℝ f₂ x ≤ d₂} := by
  rintro x ⟨hxK, y, hyK, hxy⟩
  obtain ⟨lam, hlamKy, hlamd, hlamK⟩ := hdual
  have h1 : 0 ≤ inner ℝ x (lam • f₁ - f₂) := (mem_innerDual.mp hlamK) hxK
  rw [inner_sub_right, inner_smul_right] at h1
  have h2 : 0 ≤ inner ℝ y lam := (mem_innerDual.mp hlamKy) hyK
  simp only [RCLike.inner_apply, RCLike.conj_to_real] at h2
  refine ⟨hxK, ?_⟩
  calc inner ℝ f₂ x = inner ℝ x f₂ := real_inner_comm x f₂
    _ ≤ lam * inner ℝ x f₁ := sub_nonneg.mp h1
    _ ≤ lam * inner ℝ x f₁ + lam * y := le_add_of_nonneg_right (by linarith)
    _ = lam * (inner ℝ f₁ x + y) := by rw [real_inner_comm f₁ x]; ring
    _ = lam * d₁ := by rw [hxy]
    _ ≤ d₂ := hlamd

private noncomputable def pair2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u, v]

private lemma inner_pair2 (w : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    inner ℝ w (pair2 u v) = w 0 * u + w 1 * v := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [pair2, RCLike.inner_apply, mul_comm]

private lemma sep_vec_of_not_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : ProperCone ℝ E) {q : E} (hq : q ∉ M) :
    ∃ w : E, (∀ z ∈ M, 0 ≤ inner ℝ w z) ∧ inner ℝ w q < 0 := by
  obtain ⟨φ, hφ_cone, hφ_q⟩ := M.hyperplane_separation_point hq
  refine ⟨(InnerProductSpace.toDual ℝ E).symm φ, fun z hz ↦ ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]; exact hφ_cone z hz
  · rw [InnerProductSpace.toDual_symm_apply]; exact hφ_q

private lemma exists_dual_of_sep_vec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ProperCone ℝ E} {Ky : ProperCone ℝ ℝ}
    {f₁ f₂ : E} {d₁ d₂ : ℝ} (w : EuclideanSpace ℝ (Fin 2))
    (hw_Ky : ∀ y ∈ Ky, 0 ≤ w 0 * y)
    (hw_K : ∀ x ∈ K, 0 ≤ w 0 * inner ℝ f₁ x + w 1 * inner ℝ f₂ x)
    (hw_d : w 0 * d₁ + w 1 * d₂ ≤ 0) (hβ_neg : w 1 < 0) :
    ∃ lam ∈ ProperCone.innerDual (Ky : Set ℝ),
      lam * d₁ ≤ d₂ ∧ lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E) := by
  let α : ℝ := w 0
  let β : ℝ := w 1
  have hnegβ_pos : 0 < -β := neg_pos.mpr hβ_neg
  let lam : ℝ := -α / β
  have hα_eq : α = (-β) * lam := by
    have hβ_ne : β ≠ 0 := hβ_neg.ne
    dsimp only [lam]; field_simp
  refine ⟨lam, ?_, ?_, ?_⟩
  · rw [mem_innerDual]
    intro y hy
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    have hmul : 0 ≤ (-β) * (lam * y) := by
      calc 0 ≤ α * y := hw_Ky y hy
        _ = (-β) * (lam * y) := by rw [hα_eq]; ring
    exact nonneg_of_mul_nonneg_right hmul hnegβ_pos
  · have hmul : (-β) * (lam * d₁ - d₂) ≤ 0 := by
      calc (-β) * (lam * d₁ - d₂) = α * d₁ + β * d₂ := by rw [hα_eq]; ring
        _ ≤ 0 := hw_d
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul hnegβ_pos)
  · rw [mem_innerDual]
    intro x hx
    rw [inner_sub_right, inner_smul_right, real_inner_comm f₁ x, real_inner_comm f₂ x]
    have hmul : 0 ≤ (-β) * (lam * inner ℝ f₁ x - inner ℝ f₂ x) := by
      calc 0 ≤ α * inner ℝ f₁ x + β * inner ℝ f₂ x := hw_K x hx
        _ = (-β) * (lam * inner ℝ f₁ x - inner ℝ f₂ x) := by rw [hα_eq]; ring
    exact nonneg_of_mul_nonneg_right hmul hnegβ_pos

private def homSliceImagePointedCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ProperCone ℝ E) (Ky : ProperCone ℝ ℝ) (f₁ f₂ : E) (d₁ d₂ : ℝ) :
    PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {z | ∃ x ∈ K, ∃ y ∈ Ky, ∃ r s : ℝ,
    0 ≤ r ∧ 0 ≤ s ∧ z = pair2 (inner ℝ f₁ x + y - r * d₁) (inner ℝ f₂ x - r * d₂ - s)}
  zero_mem' := ⟨0, K.zero_mem, 0, Ky.zero_mem, 0, 0, le_rfl, le_rfl, by
    ext i; fin_cases i <;> simp [pair2]⟩
  add_mem' := by
    rintro _ _ ⟨x₁, hx₁, y₁, hy₁, r₁, s₁, hr₁, hs₁, rfl⟩
      ⟨x₂, hx₂, y₂, hy₂, r₂, s₂, hr₂, hs₂, rfl⟩
    refine ⟨x₁ + x₂, K.add_mem hx₁ hx₂, y₁ + y₂, Ky.add_mem hy₁ hy₂, r₁ + r₂, s₁ + s₂,
      add_nonneg hr₁ hr₂, add_nonneg hs₁ hs₂, ?_⟩
    ext i; fin_cases i <;> simp [pair2, inner_add_right] <;> ring
  smul_mem' := by
    rintro c _ ⟨x, hx, y, hy, r, s, hr, hs, rfl⟩
    refine ⟨c.1 • x, K.smul_mem hx c.2, c.1 • y, Ky.smul_mem hy c.2, c.1 * r, c.1 * s,
      mul_nonneg c.2 hr, mul_nonneg c.2 hs, ?_⟩
    have h0 : (c : ℝ) * (inner ℝ f₁ x + y - r * d₁) =
        inner ℝ f₁ ((c : ℝ) • x) + (c : ℝ) • y - (c : ℝ) * r * d₁ := by
      rw [inner_smul_right, smul_eq_mul]; ring
    have h1 : (c : ℝ) * (inner ℝ f₂ x - r * d₂ - s) =
        inner ℝ f₂ ((c : ℝ) • x) - (c : ℝ) * r * d₂ - (c : ℝ) * s := by
      rw [inner_smul_right]; ring
    ext i; fin_cases i <;> simp [pair2, ← Nonneg.coe_smul, h0, h1]

private lemma isClosed_homSliceImageCone_of_fgSpan {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n k : ℕ}
    (g : Fin n → E) (h : Fin k → ℝ) (f₁ f₂ : E) (d₁ d₂ : ℝ) :
    IsClosed (homSliceImagePointedCone (ProperCone.fgSpan g) (ProperCone.fgSpan h)
      f₁ f₂ d₁ d₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  let L : (Fin n ⊕ Fin k ⊕ Unit ⊕ Unit → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ pair2
        ((∑ j : Fin n, z (.inl j) * inner ℝ f₁ (g j)) +
          (∑ l : Fin k, z (.inr (.inl l)) * h l) - z (.inr (.inr (.inl ()))) * d₁)
        ((∑ j : Fin n, z (.inl j) * inner ℝ f₂ (g j)) -
          z (.inr (.inr (.inl ()))) * d₂ - z (.inr (.inr (.inr ()))))
      map_add' := fun z₁ z₂ ↦ by
        ext i; fin_cases i <;> simp [pair2, add_mul, Finset.sum_add_distrib] <;> ring
      map_smul' := fun r z ↦ by
        ext i; fin_cases i <;> simp [pair2, smul_eq_mul, mul_assoc, ← Finset.mul_sum] <;> ring }
  have himg :
      (homSliceImagePointedCone (ProperCone.fgSpan g) (ProperCone.fgSpan h) f₁ f₂ d₁ d₂ :
        Set (EuclideanSpace ℝ (Fin 2))) =
        L '' {z : Fin n ⊕ Fin k ⊕ Unit ⊕ Unit → ℝ | ∀ i, 0 ≤ z i} := by
    ext w
    simp only [SetLike.mem_coe, homSliceImagePointedCone, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, ProperCone.mem_fgSpan_iff, smul_eq_mul,
      Set.mem_image, Sum.forall]
    constructor
    · rintro ⟨_, ⟨μ, hμ, rfl⟩, _, ⟨ν, hν, rfl⟩, r, s, hr, hs, rfl⟩
      refine ⟨Sum.elim μ (Sum.elim ν (Sum.elim (fun _ ↦ r) (fun _ ↦ s))),
        ⟨hμ, hν, fun _ ↦ hr, fun _ ↦ hs⟩, ?_⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
      simp_rw [inner_sum, inner_smul_right]
    · rintro ⟨z, ⟨hz1, hz2, hz3, hz4⟩, rfl⟩
      refine ⟨∑ j, z (.inl j) • g j, ⟨fun j ↦ z (.inl j), hz1, rfl⟩,
        ∑ l, z (.inr (.inl l)) * h l, ⟨fun l ↦ z (.inr (.inl l)), hz2, rfl⟩,
        z (.inr (.inr (.inl ()))), z (.inr (.inr (.inr ()))), hz3 (), hz4 (), ?_⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk]; simp_rw [inner_sum, inner_smul_right]
  rw [himg]
  exact L.isClosed_image_nonneg

private lemma isClosed_homSliceImageCone_of_fg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {Ky : ProperCone ℝ ℝ} {C : PointedCone ℝ E} {hC : C.FG}
    (hK : K = ProperCone.ofFG C hC) (f₁ f₂ : E) (d₁ d₂ : ℝ)
    (hKy : Ky = ⊥ ∨ Ky = ProperCone.positive ℝ ℝ) :
    IsClosed (homSliceImagePointedCone K Ky f₁ f₂ d₁ d₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have hK_coe : (K : Set E) = (C : Set E) := by rw [hK, ProperCone.coe_ofFG]
  obtain ⟨S, hS⟩ := hC
  let g : Fin S.card → E := fun j ↦ (S.equivFin.symm j : E)
  have hK_eq : K = ProperCone.fgSpan g := by
    ext x
    have hx1 : x ∈ K ↔ x ∈ C := by change x ∈ (K : Set E) ↔ x ∈ (C : Set E); rw [hK_coe]
    rw [hx1, ProperCone.fgSpan_def, ProperCone.mem_ofFG_iff, ← hS, show Set.range g = (S : Set E)
      from by ext z; simp only [Set.mem_range, Finset.mem_coe, g]
              exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (S.equivFin.symm j).2,
                fun hz ↦ ⟨S.equivFin ⟨z, hz⟩, by simp⟩⟩]
  rcases hKy with rfl | rfl
  · rw [hK_eq, show (⊥ : ProperCone ℝ ℝ) = ProperCone.fgSpan (Fin.elim0 : Fin 0 → ℝ) from by
      ext y; simp [ProperCone.mem_fgSpan_iff, eq_comm]]
    exact isClosed_homSliceImageCone_of_fgSpan g Fin.elim0 f₁ f₂ d₁ d₂
  · rw [hK_eq, show (ProperCone.positive ℝ ℝ : ProperCone ℝ ℝ) =
        ProperCone.fgSpan (fun _ : Fin 1 ↦ (1 : ℝ)) from
      by ext y; simp only [ProperCone.mem_positive, ProperCone.mem_fgSpan_iff,
          Fintype.sum_unique, smul_eq_mul, mul_one]
         exact ⟨fun hy ↦ ⟨fun _ ↦ y, fun _ ↦ hy, rfl⟩, fun ⟨_, hlam, heq⟩ ↦ heq ▸ hlam 0⟩]
    exact isClosed_homSliceImageCone_of_fgSpan g (fun _ : Fin 1 ↦ (1 : ℝ)) f₁ f₂ d₁ d₂

/-- **Polyhedral conic-affine set-implication duality**: when `K = ProperCone.ofFG C hC` is
finitely generated, `{x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁}` is nonempty, and
`Ky = ⊥ ∨ Ky = ProperCone.positive ℝ ℝ`, the slice inclusion
`{x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁} ⊆ {x ∈ K | inner ℝ f₂ x ≤ d₂}` implies the existence
of a dual multiplier `lam ∈ ProperCone.innerDual (Ky : Set ℝ)` with `lam * d₁ ≤ d₂` and
`lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E)`. -/
theorem exists_dual_of_subset_halfspace_of_fg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {Ky : ProperCone ℝ ℝ} {C : PointedCone ℝ E} {hC : C.FG}
    {f₁ f₂ : E} {d₁ d₂ : ℝ}
    (hsub : {x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁} ⊆ {x ∈ K | inner ℝ f₂ x ≤ d₂})
    (hK : K = ProperCone.ofFG C hC)
    (hne : {x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁}.Nonempty)
    (hKy : Ky = ⊥ ∨ Ky = ProperCone.positive ℝ ℝ) :
    ∃ lam ∈ ProperCone.innerDual (Ky : Set ℝ),
      lam * d₁ ≤ d₂ ∧ lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E) := by
  let M : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { toSubmodule := homSliceImagePointedCone K Ky f₁ f₂ d₁ d₂
      isClosed' := isClosed_homSliceImageCone_of_fg hK f₁ f₂ d₁ d₂ hKy }
  have hM_mem : ∀ x ∈ K, ∀ y ∈ Ky, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      pair2 (inner ℝ f₁ x + y - r * d₁) (inner ℝ f₂ x - r * d₂ - s) ∈ M :=
    fun x hx y hy r s hr hs ↦ ⟨x, hx, y, hy, r, s, hr, hs, rfl⟩
  have hq_not_mem : pair2 0 1 ∉ M := by
    rintro ⟨x, hxK, y, hyK, r, s, hr, hs, heq⟩
    have h0 : inner ℝ f₁ x + y - r * d₁ = 0 := by
      simpa [pair2] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq.symm
    have h1 : inner ℝ f₂ x - r * d₂ - s = 1 := by
      simpa [pair2] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq.symm
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hne
      let t : ℝ := max (d₂ - inner ℝ f₂ x₀ + 1) 0
      have ht0 : 0 ≤ t := le_max_right _ _
      have hxt_eq : inner ℝ f₁ (x₀ + t • x) + (y₀ + t • y) = d₁ := by
        rw [inner_add_right, inner_smul_right, smul_eq_mul]; linear_combination hxy₀ + t * h0
      have hle : inner ℝ f₂ (x₀ + t • x) ≤ d₂ :=
        (hsub ⟨K.add_mem hx₀ (K.smul_mem hxK ht0),
          y₀ + t • y, Ky.add_mem hy₀ (Ky.smul_mem hyK ht0), hxt_eq⟩).2
      rw [inner_add_right, inner_smul_right] at hle
      have ht_mul : t ≤ t * inner ℝ f₂ x := le_mul_of_one_le_right ht0 (by linarith)
      linarith [le_max_left (d₂ - inner ℝ f₂ x₀ + 1) 0]
    · have hxr_eq : inner ℝ f₁ (r⁻¹ • x) + r⁻¹ • y = d₁ := by
        rw [inner_smul_right, smul_eq_mul]; have hr_ne : r ≠ 0 := hr_pos.ne'; field_simp; linarith
      have hle : inner ℝ f₂ (r⁻¹ • x) ≤ d₂ :=
        (hsub ⟨K.smul_mem hxK (inv_nonneg.mpr hr),
          r⁻¹ • y, Ky.smul_mem hyK (inv_nonneg.mpr hr), hxr_eq⟩).2
      rw [inner_smul_right, inv_mul_le_iff₀ hr_pos, mul_comm] at hle
      linarith
  obtain ⟨w, hw_cone, hw_q⟩ := sep_vec_of_not_mem M hq_not_mem
  refine exists_dual_of_sep_vec w
    (fun y hy ↦ by
      have h0 := hw_cone _ (hM_mem 0 K.zero_mem y hy 0 0 le_rfl le_rfl)
      rw [inner_pair2, inner_zero_right, inner_zero_right] at h0; linarith)
    (fun x hx ↦ by
      have h0 := hw_cone _ (hM_mem x hx 0 Ky.zero_mem 0 0 le_rfl le_rfl)
      rw [inner_pair2] at h0; linarith)
    (by
      have h0 := hw_cone _ (hM_mem 0 K.zero_mem 0 Ky.zero_mem 1 0 zero_le_one le_rfl)
      rw [inner_pair2, inner_zero_right, inner_zero_right] at h0; linarith)
    (by rw [inner_pair2] at hw_q; linarith)

/-- Equivalence form of `ProperCone.exists_dual_of_subset_halfspace_of_fg` for finitely generated
cones `K = ProperCone.ofFG C hC`. -/
theorem subset_halfspace_iff_exists_dual_of_fg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {Ky : ProperCone ℝ ℝ} {C : PointedCone ℝ E} {hC : C.FG}
    (hK : K = ProperCone.ofFG C hC) (f₁ f₂ : E) (d₁ d₂ : ℝ)
    (hne : {x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁}.Nonempty)
    (hKy : Ky = ⊥ ∨ Ky = ProperCone.positive ℝ ℝ) :
    ({x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁} ⊆ {x ∈ K | inner ℝ f₂ x ≤ d₂}) ↔
      ∃ lam ∈ ProperCone.innerDual (Ky : Set ℝ),
        lam * d₁ ≤ d₂ ∧ lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E) :=
  ⟨fun hsub ↦ exists_dual_of_subset_halfspace_of_fg hsub hK hne hKy,
    subset_halfspace_of_exists_dual⟩

private lemma tendsto_one_sub_mul_add {α β : ℕ → ℝ} {L c : ℝ}
    (hα : Tendsto α atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 L)) :
    Tendsto (fun n ↦ (1 - α n) * β n + α n * c) atTop (𝓝 L) := by
  have hsub : Tendsto (fun n ↦ (1 : ℝ) - α n) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hα
  have h2 : Tendsto (fun n ↦ α n * c) atTop (𝓝 (0 * c)) := hα.mul_const c
  rw [sub_zero] at hsub; rw [zero_mul] at h2
  have h := (hsub.mul hβ).add h2
  rwa [one_mul, add_zero] at h

private lemma exists_mem_cone_inner_lt_of_mem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ProperCone ℝ E} {x₀ w : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (K : Set E)) (hw : w ∈ K)
    (f₁ : E) (hlt : inner ℝ f₁ x₀ < inner ℝ f₁ w) :
    ∃ x' ∈ K, inner ℝ f₁ x' < inner ℝ f₁ x₀ := by
  have hv_dir : x₀ - w ∈ (affineSpan ℝ (K : Set E)).direction := by
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx₀) hw
  obtain ⟨ε, hεK, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀ hv_dir).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  refine ⟨x₀ + ε • (x₀ - w), hεK, ?_⟩
  rw [inner_add_right, inner_smul_right, inner_sub_right]
  nlinarith

private lemma exists_seq_inner_le_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ProperCone ℝ E} {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (K : Set E)) (f : E) (d : ℝ)
    {x : ℕ → E} (hx : ∀ n, x n ∈ K) (hx₀_le : inner ℝ f x₀ ≤ d)
    {b : ℕ → ℝ} (hxb : ∀ n, inner ℝ f (x n) - d ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ (z : ℕ → E) (θ : ℕ → ℝ) (x_neg : E),
      (∀ n, z n ∈ K) ∧ (∀ n, θ n ≤ 1) ∧ Tendsto θ atTop (𝓝 0) ∧
      (∀ n, inner ℝ f (z n) ≤ d) ∧
      (∀ n, d < inner ℝ f (x n) → inner ℝ f (z n) = d) ∧
      (∀ n, inner ℝ f (x n) ≤ d → θ n = 0) ∧
      (∀ n, z n = (1 - θ n) • x n + θ n • x_neg) := by
  let a : ℕ → ℝ := fun n ↦ inner ℝ f (x n)
  have hx_minus : ∃ x_neg ∈ K, ∀ n, d < a n → inner ℝ f x_neg < d := by
    by_cases hex : ∃ m, d < a m
    · obtain ⟨m, hm⟩ := hex
      obtain ⟨x_neg, hx_negK, hx_neg_lt⟩ :=
        exists_mem_cone_inner_lt_of_mem_intrinsicInterior hx₀ (hx m) f (hx₀_le.trans_lt hm)
      exact ⟨x_neg, hx_negK, fun _ _ ↦ hx_neg_lt.trans_le hx₀_le⟩
    · push Not at hex
      exact ⟨x₀, intrinsicInterior_subset hx₀, fun n hn ↦ absurd hn (not_lt.mpr (hex n))⟩
  obtain ⟨x_neg, hx_negK, hx_neg_lt⟩ := hx_minus
  let θ : ℕ → ℝ := fun n ↦
    if 0 < a n - d then (a n - d) / ((a n - d) + (d - inner ℝ f x_neg)) else 0
  have hθ0 : ∀ n, 0 ≤ θ n := fun n ↦ by
    dsimp only [θ]; split_ifs with hn
    · exact div_nonneg hn.le (by linarith [hx_neg_lt n (sub_pos.mp hn)])
    · exact le_rfl
  have hθ1 : ∀ n, θ n ≤ 1 := fun n ↦ by
    dsimp only [θ]; split_ifs with hn
    · exact (div_le_one (by linarith [hx_neg_lt n (sub_pos.mp hn)])).mpr
        (by linarith [hx_neg_lt n (sub_pos.mp hn)])
    · exact zero_le_one
  have hθ_lim : Tendsto θ atTop (𝓝 0) := by
    by_cases hex : ∃ m, d < a m
    · obtain ⟨m, hm⟩ := hex
      set Δ : ℝ := d - inner ℝ f x_neg
      have hΔ : 0 < Δ := sub_pos.mpr (hx_neg_lt m hm)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hb.abs.div_const Δ) hθ0 fun n ↦ by
          dsimp only [θ]; split_ifs with hn
          · exact div_le_div₀ (abs_nonneg _) ((hxb n).trans (le_abs_self _)) hΔ (by linarith)
          · exact div_nonneg (abs_nonneg _) hΔ.le
    · push Not at hex
      rw [show θ = fun _ ↦ 0 from funext fun n ↦
        ite_eq_right_iff.mpr fun hn ↦ absurd (sub_pos.mp hn) (not_lt.mpr (hex n))]
      exact tendsto_const_nhds
  let z : ℕ → E := fun n ↦ (1 - θ n) • x n + θ n • x_neg
  have hz_eq_d : ∀ n, d < a n → inner ℝ f (z n) = d := fun n hn ↦ by
    dsimp only [z, θ]; rw [inner_add_right, inner_smul_right, inner_smul_right]
    change (1 - if 0 < a n - d then _ else _) * a n +
      (if 0 < a n - d then _ else _) * inner ℝ f x_neg = d
    have hlt := hx_neg_lt n hn
    have hden : (a n - d) + (d - inner ℝ f x_neg) ≠ 0 := by linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mpr hn) h]; field_simp; ring
  have hθ_zero : ∀ n, a n ≤ d → θ n = 0 := fun n hn ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (sub_pos.mp h) (not_lt.mpr hn)
  refine ⟨z, θ, x_neg,
    fun n ↦ K.add_mem (K.smul_mem (hx n) (sub_nonneg.mpr (hθ1 n))) (K.smul_mem hx_negK (hθ0 n)),
    hθ1, hθ_lim, fun n ↦ ?_, hz_eq_d, hθ_zero, fun _ ↦ rfl⟩
  by_cases hn : d < a n
  · exact le_of_eq (hz_eq_d n hn)
  · dsimp only [z]; rw [inner_add_right, inner_smul_right, inner_smul_right]
    change (1 - θ n) * a n + θ n * inner ℝ f x_neg ≤ d
    rw [hθ_zero n (not_lt.mp hn), sub_zero, one_mul, zero_mul, add_zero]
    exact not_lt.mp hn

private lemma not_mem_closure_homSliceImageCone_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ProperCone ℝ E} {Ky : ProperCone ℝ ℝ}
    {f₁ f₂ : E} {d₁ d₂ ε : ℝ} (hε : 0 < ε)
    (hsub : {x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁} ⊆ {x ∈ K | inner ℝ f₂ x ≤ d₂})
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ (K : Set E), ∃ y₀ ∈ Ky, inner ℝ f₁ x₀ + y₀ = d₁)
    (hKy : Ky = ⊥ ∨ Ky = ProperCone.positive ℝ ℝ) :
    pair2 d₁ (d₂ + ε) ∉ closure
      (homSliceImagePointedCone K Ky f₁ f₂ 0 0 : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hmem_cl
  rw [mem_closure_iff_seq_limit] at hmem_cl
  obtain ⟨u, huM, hu_lim⟩ := hmem_cl
  choose x hx y hy r s _ hs hu_eq using huM
  simp only [mul_zero, sub_zero] at hu_eq
  have ha_lim : Tendsto (fun n ↦ inner ℝ f₁ (x n) + y n) atTop (𝓝 d₁) := by
    have h0 : Tendsto (fun n ↦ (u n) 0) atTop (𝓝 ((pair2 d₁ (d₂ + ε)) 0)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hu_lim
    simpa [hu_eq, pair2] using h0
  have hb_lim : Tendsto (fun n ↦ inner ℝ f₂ (x n) - s n) atTop (𝓝 (d₂ + ε)) := by
    have h1 : Tendsto (fun n ↦ (u n) 1) atTop (𝓝 ((pair2 d₁ (d₂ + ε)) 1)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hu_lim
    simpa [hu_eq, pair2] using h1
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hri
  have hy_nonneg : ∀ n, 0 ≤ y n := fun n ↦ by
    rcases hKy with rfl | rfl
    · exact le_of_eq (show y n = 0 from hy n).symm
    · exact ProperCone.mem_positive.mp (hy n)
  have hy₀_nonneg : 0 ≤ y₀ := by
    rcases hKy with rfl | rfl
    · exact le_of_eq (show y₀ = 0 from hy₀).symm
    · exact ProperCone.mem_positive.mp hy₀
  obtain ⟨z₁, θ₁, x_neg, hz₁K, hθ₁1, hθ₁_lim, hz₁_le, -, -, hz₁_eq⟩ :=
    exists_seq_inner_le_of_tendsto hx₀ f₁ d₁ hx (by linarith)
      (b := fun n ↦ inner ℝ f₁ (x n) + y n - d₁)
      (fun n ↦ by linarith [hy_nonneg n]) (by simpa using ha_lim.sub_const d₁)
  rcases hKy with rfl | rfl
  · have hy_eq : ∀ n, y n = 0 := fun n ↦ hy n
    have ha_lim' : Tendsto (fun n ↦ inner ℝ f₁ (x n)) atTop (𝓝 d₁) := by
      simpa [hy_eq] using ha_lim
    have hz₁_lim : Tendsto (fun n ↦ inner ℝ f₁ (z₁ n)) atTop (𝓝 d₁) := by
      rw [show (fun n ↦ inner ℝ f₁ (z₁ n)) =
          fun n ↦ (1 - θ₁ n) * inner ℝ f₁ (x n) + θ₁ n * inner ℝ f₁ x_neg from funext fun n ↦ by
        rw [hz₁_eq n, inner_add_right, inner_smul_right, inner_smul_right]]
      exact tendsto_one_sub_mul_add hθ₁_lim ha_lim'
    have hsub_z1 : Tendsto (fun n ↦ -inner ℝ f₁ (z₁ n) + d₁) atTop (𝓝 0) := by
      have h := hz₁_lim.neg.add_const d₁; rwa [neg_add_cancel] at h
    obtain ⟨z₂, θ₂, x_pos, hz₂K, hθ₂1, hθ₂_lim, _, hz₂_eq_d1, hθ₂_zero, hz₂_eq⟩ :=
      exists_seq_inner_le_of_tendsto hx₀ (-f₁) (-d₁) hz₁K
        (by rw [inner_neg_left]; linarith [show y₀ = 0 from hy₀])
        (b := fun n ↦ -inner ℝ f₁ (z₁ n) + d₁)
        (fun n ↦ by rw [inner_neg_left]; linarith) hsub_z1
    have hz₂_le : ∀ n, inner ℝ f₂ (z₂ n) - (1 - θ₂ n) * ((1 - θ₁ n) * s n) ≤ d₂ := fun n ↦ by
      have hf1_eq : inner ℝ f₁ (z₂ n) = d₁ := by
        by_cases hlt : inner ℝ f₁ (z₁ n) < d₁
        · have h_neg := hz₂_eq_d1 n (by rw [inner_neg_left]; linarith)
          rw [inner_neg_left] at h_neg; linarith
        · have hz1_eq : inner ℝ f₁ (z₁ n) = d₁ := le_antisymm (hz₁_le n) (not_lt.mp hlt)
          have hθ0 : θ₂ n = 0 := hθ₂_zero n (by rw [inner_neg_left]; linarith)
          rw [hz₂_eq n, hθ0, sub_zero, one_smul, zero_smul, add_zero, hz1_eq]
      have hf2 := (hsub ⟨hz₂K n, 0, (⊥ : ProperCone ℝ ℝ).zero_mem, by rw [hf1_eq, add_zero]⟩).2
      linarith [mul_nonneg (sub_nonneg.mpr (hθ₂1 n))
        (mul_nonneg (sub_nonneg.mpr (hθ₁1 n)) (hs n))]
    have hseq_eq : ∀ n, inner ℝ f₂ (z₂ n) - (1 - θ₂ n) * ((1 - θ₁ n) * s n) =
        (1 - θ₂ n) * ((1 - θ₁ n) * (inner ℝ f₂ (x n) - s n) + θ₁ n * inner ℝ f₂ x_neg) +
          θ₂ n * inner ℝ f₂ x_pos := fun n ↦ by
      rw [hz₂_eq n, inner_add_right, inner_smul_right, inner_smul_right,
        hz₁_eq n, inner_add_right, inner_smul_right, inner_smul_right]; ring
    have hseq_lim :
        Tendsto (fun n ↦ inner ℝ f₂ (z₂ n) - (1 - θ₂ n) * ((1 - θ₁ n) * s n))
          atTop (𝓝 (d₂ + ε)) := by
      rw [funext hseq_eq]
      exact tendsto_one_sub_mul_add hθ₂_lim (tendsto_one_sub_mul_add hθ₁_lim hb_lim)
    linarith [le_of_tendsto hseq_lim (Eventually.of_forall hz₂_le)]
  · have hz₁_le_d2 : ∀ n, inner ℝ f₂ (z₁ n) - (1 - θ₁ n) * s n ≤ d₂ := fun n ↦ by
      have hf2 := (hsub ⟨hz₁K n, d₁ - inner ℝ f₁ (z₁ n),
        ProperCone.mem_positive.mpr (sub_nonneg.mpr (hz₁_le n)), add_sub_cancel _ _⟩).2
      linarith [mul_nonneg (sub_nonneg.mpr (hθ₁1 n)) (hs n)]
    have hseq_eq : ∀ n, inner ℝ f₂ (z₁ n) - (1 - θ₁ n) * s n =
        (1 - θ₁ n) * (inner ℝ f₂ (x n) - s n) + θ₁ n * inner ℝ f₂ x_neg := fun n ↦ by
      rw [hz₁_eq n, inner_add_right, inner_smul_right, inner_smul_right]; ring
    have hseq_lim : Tendsto (fun n ↦ inner ℝ f₂ (z₁ n) - (1 - θ₁ n) * s n)
        atTop (𝓝 (d₂ + ε)) := by
      rw [funext hseq_eq]; exact tendsto_one_sub_mul_add hθ₁_lim hb_lim
    linarith [le_of_tendsto hseq_lim (Eventually.of_forall hz₁_le_d2)]

/-- **Relative-interior conic-affine set-implication duality**: when the slice
`{x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁}` meets `intrinsicInterior ℝ (K : Set E)` and
`Ky = ⊥ ∨ Ky = ProperCone.positive ℝ ℝ`, the slice inclusion
`{x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁} ⊆ {x ∈ K | inner ℝ f₂ x ≤ d₂}` implies the existence
of a dual multiplier `lam ∈ ProperCone.innerDual (Ky : Set ℝ)` with `lam * d₁ ≤ d₂` and
`lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E)`. -/
theorem exists_dual_of_subset_halfspace_of_mem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {Ky : ProperCone ℝ ℝ} {f₁ f₂ : E} {d₁ d₂ : ℝ}
    (hsub : {x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁} ⊆ {x ∈ K | inner ℝ f₂ x ≤ d₂})
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ (K : Set E), ∃ y₀ ∈ Ky, inner ℝ f₁ x₀ + y₀ = d₁)
    (hKy : Ky = ⊥ ∨ Ky = ProperCone.positive ℝ ℝ) :
    ∃ lam ∈ ProperCone.innerDual (Ky : Set ℝ),
      lam * d₁ ≤ d₂ ∧ lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E) := by
  let P := homSliceImagePointedCone K Ky f₁ f₂ 0 0
  let M : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := closure (P : Set (EuclideanSpace ℝ (Fin 2)))
      zero_mem' := subset_closure P.zero_mem
      add_mem' := fun {a b} ha hb ↦ by
        rw [mem_closure_iff_seq_limit] at ha hb ⊢
        obtain ⟨u, hu, hu_lim⟩ := ha; obtain ⟨v, hv, hv_lim⟩ := hb
        exact ⟨fun n ↦ u n + v n, fun n ↦ P.add_mem (hu n) (hv n), hu_lim.add hv_lim⟩
      smul_mem' := fun c {a} ha ↦ by
        rw [mem_closure_iff_seq_limit] at ha ⊢
        obtain ⟨u, hu, hu_lim⟩ := ha
        exact ⟨fun n ↦ c • u n, fun n ↦ Submodule.smul_mem P c (hu n),
          tendsto_const_nhds.smul hu_lim⟩
      isClosed' := isClosed_closure }
  have hM_mem : ∀ x ∈ K, ∀ y ∈ Ky, ∀ s : ℝ,
      0 ≤ s → pair2 (inner ℝ f₁ x + y) (inner ℝ f₂ x - s) ∈ M :=
    fun x hx y hy s hs ↦ subset_closure ⟨x, hx, y, hy, 0, s, le_rfl, hs, by simp⟩
  let q : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ pair2 d₁ (d₂ + 1 / ((k : ℝ) + 1))
  have hsep_k : ∀ k : ℕ, ∃ u : EuclideanSpace ℝ (Fin 2),
      u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ z ∈ M, 0 ≤ inner ℝ u z) ∧ inner ℝ u (q k) < 0 := fun k ↦ by
    obtain ⟨w, hw_cone, hw_q⟩ := sep_vec_of_not_mem M
      (not_mem_closure_homSliceImageCone_zero (by positivity) hsub hri hKy : q k ∉ M)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦ by
      rw [hw0, inner_zero_left] at hw_q; exact lt_irrefl 0 hw_q
    refine ⟨(‖w‖)⁻¹ • w, ?_, fun z hz ↦ ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      exact inv_mul_cancel₀ hw_pos.ne'
    · rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_nonneg (inv_nonneg.mpr hw_pos.le) (hw_cone z hz)
    · rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hw_pos) hw_q
  choose u hu_sphere hu_cone hu_q using hsep_k
  obtain ⟨v, hv_sphere, φ, hφ_mono, hu_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).tendsto_subseq hu_sphere
  have hv_cone : ∀ z ∈ M, 0 ≤ inner ℝ v z := fun z hz ↦
    ge_of_tendsto (hu_lim.inner (tendsto_const_nhds (x := z)))
      (Eventually.of_forall fun k ↦ hu_cone (φ k) z hz)
  have hq_lim : Tendsto (fun k ↦ q (φ k)) atTop (𝓝 (pair2 d₁ d₂)) := by
    have hadd_lim : Tendsto (fun k : ℕ ↦ d₂ + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (d₂ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
    rw [add_zero] at hadd_lim
    rw [show (fun k ↦ q (φ k)) =
        fun k ↦ d₁ • pair2 1 0 + (d₂ + 1 / ((φ k : ℝ) + 1)) • pair2 0 1 from funext fun k ↦ by
          ext i; fin_cases i <;> simp [q, pair2],
      show pair2 d₁ d₂ = d₁ • pair2 1 0 + d₂ • pair2 0 1 from by
        ext i; fin_cases i <;> simp [pair2]]
    exact tendsto_const_nhds.add (hadd_lim.smul_const (pair2 0 1))
  have hv_d' : v 0 * d₁ + v 1 * d₂ ≤ 0 := by
    rw [← inner_pair2]
    exact le_of_tendsto (hu_lim.inner hq_lim) (Eventually.of_forall fun k ↦ (hu_q (φ k)).le)
  have hv_Ky : ∀ y ∈ Ky, 0 ≤ v 0 * y := fun y hy ↦ by
    have h0 := hv_cone _ (hM_mem 0 K.zero_mem y hy 0 le_rfl)
    rw [inner_pair2, inner_zero_right, inner_zero_right] at h0; linarith
  have hv_K : ∀ x ∈ K, 0 ≤ v 0 * inner ℝ f₁ x + v 1 * inner ℝ f₂ x := fun x hx ↦ by
    have h0 := hv_cone _ (hM_mem x hx 0 Ky.zero_mem 0 le_rfl)
    rw [inner_pair2, add_zero, sub_zero] at h0; exact h0
  rcases lt_or_eq_of_le (show v 1 ≤ 0 from by
    have h0 := hv_cone _ (hM_mem 0 K.zero_mem 0 Ky.zero_mem 1 zero_le_one)
    rw [inner_pair2, inner_zero_right, inner_zero_right] at h0; linarith) with hβ_neg | hβ0
  · exact exists_dual_of_sep_vec v hv_Ky hv_K hv_d' hβ_neg
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hri
    have hx₀K : x₀ ∈ K := intrinsicInterior_subset hx₀
    have hv_ne : v ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv_sphere]; exact one_ne_zero)
    have hα_ne : v 0 ≠ 0 := fun hα0 ↦ hv_ne (by ext i; fin_cases i <;> simp [hα0, hβ0])
    have hK_f1_nonneg : ∀ x ∈ K, 0 ≤ v 0 * inner ℝ f₁ x := fun x hx ↦ by
      have := hv_K x hx; rw [hβ0, zero_mul, add_zero] at this; exact this
    have hx₀_eq0 : inner ℝ f₁ x₀ = 0 := by
      have h1 := hK_f1_nonneg x₀ hx₀K; have h2 := hv_Ky y₀ hy₀
      have h3 : v 0 * d₁ ≤ 0 := by rw [hβ0, zero_mul, add_zero] at hv_d'; exact hv_d'
      rw [← hxy₀, mul_add] at h3
      exact (mul_eq_zero.mp (by linarith)).resolve_left hα_ne
    have hK_f1_eq0 : ∀ x ∈ K, inner ℝ f₁ x = 0 := fun x hx ↦ by
      let g₁ : E := (v 0) • f₁
      have hg₁_nonneg : ∀ y ∈ K, 0 ≤ inner ℝ g₁ y := fun y hy ↦ by
        rw [inner_smul_left, RCLike.conj_to_real]; exact hK_f1_nonneg y hy
      have hg₁_x₀ : inner ℝ g₁ x₀ = 0 := by
        rw [inner_smul_left, RCLike.conj_to_real, hx₀_eq0, mul_zero]
      have hg₁_le : inner ℝ g₁ x ≤ 0 := by
        by_contra hgt; push Not at hgt
        obtain ⟨x', hx'K, hx'_lt⟩ := exists_mem_cone_inner_lt_of_mem_intrinsicInterior
          hx₀ hx g₁ (hg₁_x₀ ▸ hgt)
        linarith [hg₁_nonneg x' hx'K]
      have hg₁_eq0 : v 0 * inner ℝ f₁ x = 0 := by
        have hle := le_antisymm hg₁_le (hg₁_nonneg x hx)
        rwa [inner_smul_left, RCLike.conj_to_real] at hle
      exact (mul_eq_zero.mp hg₁_eq0).resolve_left hα_ne
    have hK_f2_le : ∀ x ∈ K, inner ℝ f₂ x ≤ d₂ := fun x hx ↦
      (hsub ⟨hx, y₀, hy₀, by rw [hK_f1_eq0 x hx, zero_add]; linarith⟩).2
    have hd2_nonneg : 0 ≤ d₂ := by
      have h0 := hK_f2_le 0 K.zero_mem; rwa [inner_zero_right] at h0
    refine ⟨0, (ProperCone.innerDual (Ky : Set ℝ)).zero_mem, by simpa using hd2_nonneg, ?_⟩
    rw [zero_smul, zero_sub, mem_innerDual]
    intro x hx
    rw [inner_neg_right, real_inner_comm, neg_nonneg]
    by_contra hpos; push Not at hpos
    let t : ℝ := (d₂ + 1) / inner ℝ f₂ x
    have ht_pos : 0 < t := div_pos (by linarith) hpos
    have hle := hK_f2_le (t • x) (K.smul_mem hx ht_pos.le)
    rw [inner_smul_right, div_mul_cancel₀ _ hpos.ne'] at hle
    linarith

/-- Equivalence form of
`PaperLib.ProperCone.exists_dual_of_subset_halfspace_of_mem_intrinsicInterior`
under the relative-interior qualification. -/
theorem subset_halfspace_iff_exists_dual_of_mem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {Ky : ProperCone ℝ ℝ} (f₁ f₂ : E) (d₁ d₂ : ℝ)
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ (K : Set E), ∃ y₀ ∈ Ky, inner ℝ f₁ x₀ + y₀ = d₁)
    (hKy : Ky = ⊥ ∨ Ky = ProperCone.positive ℝ ℝ) :
    ({x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁} ⊆ {x ∈ K | inner ℝ f₂ x ≤ d₂}) ↔
      ∃ lam ∈ ProperCone.innerDual (Ky : Set ℝ),
        lam * d₁ ≤ d₂ ∧ lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set E) :=
  ⟨fun hsub ↦ exists_dual_of_subset_halfspace_of_mem_intrinsicInterior hsub hri hKy,
    subset_halfspace_of_exists_dual⟩

end SetImplications

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- Positive boundedness witness on `EuclideanSpace ℝ (Fin 2)`: the probability-simplex slice
`{x ∈ nonnegOrthant (Fin 2) | inner ℝ !₂[1, 1] x = 1}` is nonempty, closed, and convex with
trivial recession cone `⊥`, hence bounded by `PaperLib.Convex.isBounded_iff_recessionCone_eq_bot`.
-/
theorem isBounded_simplexSlice_fin2 :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ K | inner ℝ a x = 1}
    C.Nonempty ∧ Set.recessionCone ℝ C = ⊥ ∧ Bornology.IsBounded C := by
  intro K a C
  have hne : C.Nonempty := ⟨WithLp.toLp 2 ![1, 0], fun i ↦ by fin_cases i <;> simp, by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [a, RCLike.inner_apply]⟩
  have hrec : Set.recessionCone ℝ C = ⊥ := by
    ext v
    rw [← SetLike.mem_coe, Submodule.mem_bot]
    have hcoe := recessionCone_inter_inner_eq K (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ (1 : ℝ))
      (by simpa [C] using hne)
    rw [show C = {x ∈ K | ∀ _ : Fin 1, inner ℝ a x = (1 : ℝ)} from by ext x; simp [C], hcoe]
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_one]
    refine ⟨fun ⟨hvK, hva⟩ ↦ ?_, fun hv0 ↦ ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_two] at hva
      simp only [a, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one] at hva
      ext i; fin_cases i <;> simp <;> linarith [hvK 0, hvK 1]
    · subst hv0; simp
  exact ⟨hne, hrec, (PaperLib.Convex.isBounded_iff_recessionCone_eq_bot
    (K.convex.inter ((convex_singleton (1 : ℝ)).linear_preimage (innerSL ℝ a).toLinearMap))
    (K.isClosed.inter (isClosed_singleton.preimage (innerSL ℝ a).continuous)) hne).mpr hrec⟩

/-- Positive unboundedness witness on `EuclideanSpace ℝ (Fin 2)`: the diagonal ray
`{x ∈ nonnegOrthant (Fin 2) | inner ℝ !₂[1, -1] x = 0}` is nonempty, closed, and convex,
contains the nonzero recession direction `!₂[1, 1]`, and is therefore unbounded. -/
theorem not_isBounded_diagSlice_fin2 :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let D : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ K | inner ℝ a x = 0}
    D.Nonempty ∧ Set.recessionCone ℝ D ≠ ⊥ ∧ ¬ Bornology.IsBounded D := by
  intro K a D
  have hne : D.Nonempty := ⟨0, K.zero_mem, inner_zero_right a⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hv_mem : v ∈ Set.recessionCone ℝ D := by
    rw [Set.mem_recessionCone]
    rintro x ⟨hxK, hxa⟩ t ht
    refine ⟨K.add_mem hxK (K.smul_mem (fun i ↦ by fin_cases i <;> simp [v]) ht), ?_⟩
    rw [inner_add_right, inner_smul_right, hxa, zero_add,
      show inner ℝ a v = 0 from by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [a, v, RCLike.inner_apply],
      mul_zero]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [v] at h0
  have hrec_ne : Set.recessionCone ℝ D ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hv_mem; exact hv_ne hv_mem
  exact ⟨hne, hrec_ne, fun hbdd ↦ hrec_ne ((PaperLib.Convex.isBounded_iff_recessionCone_eq_bot
    (K.convex.inter ((convex_singleton (0 : ℝ)).linear_preimage (innerSL ℝ a).toLinearMap))
    (K.isClosed.inter (isClosed_singleton.preimage (innerSL ℝ a).continuous)) hne).mp hbdd)⟩

/-- Non-vacuous positive witness for conic-affine set-implication duality on
`K = ProperCone.nonnegOrthant (Fin 2)` and `Ky = ProperCone.positive ℝ ℝ`: the slice
`{x ∈ K | ∃ y ∈ Ky, inner ℝ !₂[1, 2] x + y = 2}` meets `intrinsicInterior ℝ (K : Set _)` at
`!₂[1 / 2, 1 / 2]` with `y = 1 / 2`, is contained in `{x ∈ K | inner ℝ !₂[1, 1] x ≤ 2}`, and
admits the dual multiplier `lam = 1`. -/
theorem exists_dual_witness_fin2 :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let Ky : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
    let f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let f₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (∃ x₀ ∈ intrinsicInterior ℝ (K : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ y₀ ∈ Ky, inner ℝ f₁ x₀ + y₀ = 2) ∧
    ({x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = 2} ⊆ {x ∈ K | inner ℝ f₂ x ≤ 2}) ∧
    (∃ lam ∈ ProperCone.innerDual (Ky : Set ℝ),
      lam * 2 ≤ 2 ∧ lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro K Ky f₁ f₂
  have hri : ∃ x₀ ∈ intrinsicInterior ℝ (K : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ y₀ ∈ Ky, inner ℝ f₁ x₀ + y₀ = 2 := by
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    refine ⟨x₀, interior_subset_intrinsicInterior
      ((ProperCone.mem_interior_nonnegOrthant_iff (n := Fin 2)).mpr fun i ↦ by
        fin_cases i <;> norm_num [x₀]),
      1 / 2, ProperCone.mem_positive.mpr (by norm_num), by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [f₁, x₀, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num⟩
  have hsub : {x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = 2} ⊆ {x ∈ K | inner ℝ f₂ x ≤ 2} := by
    rintro x ⟨hxK, y, hyK, hxy⟩
    refine ⟨hxK, ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hxy ⊢
    simp only [f₁, f₂, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at hxy ⊢
    linarith [hxK 1, ProperCone.mem_positive.mp hyK]
  exact ⟨hri, hsub, exists_dual_of_subset_halfspace_of_mem_intrinsicInterior hsub hri (Or.inr rfl)⟩

/-- Sharpness witness showing necessity of nonemptiness / relative-interior qualification in
conic-affine set-implication duality: for `K = ProperCone.nonnegOrthant (Fin 2)`, `f₁ = !₂[1, 0]`,
`d₁ = -1`, `f₂ = !₂[0, 1]`, `d₂ = 0`, and either `Ky = ⊥` or `Ky = ProperCone.positive ℝ ℝ`,
the slice `{x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = d₁}` is empty, so the subset inclusion into
`{x ∈ K | inner ℝ f₂ x ≤ d₂}` holds vacuously, yet no dual multiplier `lam` exists. -/
theorem empty_slice_subset_without_dual_fin2
    {Ky : ProperCone ℝ ℝ} (hKy : Ky = ⊥ ∨ Ky = ProperCone.positive ℝ ℝ) :
    let K := ProperCone.nonnegOrthant (Fin 2)
    let f₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let f₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    {x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = -1} = ∅ ∧
    ({x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = -1} ⊆ {x ∈ K | inner ℝ f₂ x ≤ 0}) ∧
    ¬ ∃ lam ∈ ProperCone.innerDual (Ky : Set ℝ),
      lam * (-1) ≤ 0 ∧
      lam • f₁ - f₂ ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro K f₁ f₂
  have hempty : {x ∈ K | ∃ y ∈ Ky, inner ℝ f₁ x + y = -1} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hxK y hyK hxy
    have hy0 : 0 ≤ y := by
      rcases hKy with rfl | rfl
      · exact le_of_eq (show y = 0 from hyK).symm
      · exact ProperCone.mem_positive.mp hyK
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hxy
    simp only [f₁, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero] at hxy
    linarith [hxK 0]
  refine ⟨hempty, by rw [hempty]; exact empty_subset _, ?_⟩
  rintro ⟨lam, -, -, hlamK⟩
  rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq] at hlamK
  have h1 := hlamK 1; simp [f₁, f₂] at h1; linarith

end PlanarWitnesses

end PaperLib.ProperCone

end
