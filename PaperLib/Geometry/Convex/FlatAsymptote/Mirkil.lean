module

public import PaperLib.Geometry.Convex.FlatAsymptote.Klee
public import PaperLib.Geometry.Convex.FlatAsymptote.PolyhedralCone
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Mirkil's Polyhedral Cone Theorem and Codimension-2 Flat-Asymptote Characterizations

This module proves Mirkil's characterization of polyhedral convex cones in finite-dimensional
real inner product spaces via closedness of $2$-dimensional orthogonal projections, derives the
codimension-$2$ Minkowski-sum and flat-asymptote equivalences, and provides concrete
$3$-dimensional Euclidean positive and sharpness witnesses.

## Main definitions

- `PaperLib.Geometry.Convex.euclideanThreeOctant`,
  `PaperLib.Geometry.Convex.euclideanThreeOctant_def`,
  `PaperLib.Geometry.Convex.mem_euclideanThreeOctant_iff`: nonnegative octant witness in
  $\mathbb{R}^3$.
- `PaperLib.Geometry.Convex.lorentzIceCreamCone`,
  `PaperLib.Geometry.Convex.lorentzIceCreamCone_def`,
  `PaperLib.Geometry.Convex.mem_lorentzIceCreamCone_iff`: Lorentz ice-cream cone witness in
  $\mathbb{R}^3$.
- `PaperLib.Geometry.Convex.lorentzIceCreamShadowPlane`,
  `PaperLib.Geometry.Convex.lorentzIceCreamShadowPlane_def`: $2$-dimensional plane realizing a
  non-closed orthogonal projection of the Lorentz ice-cream cone.

## Main results

- `PaperLib.Geometry.Convex.fg_isClosed_starProjection`: orthogonal projection of a finitely
  generated pointed cone onto any linear subspace is closed.
- `PaperLib.Geometry.Convex.fg_of_forall_isClosed_starProjection_two`,
  `PaperLib.Geometry.Convex.isConvexPolyhedron_of_forall_isClosed_starProjection_two`,
  `PaperLib.Geometry.Convex.fg_iff_forall_isClosed_starProjection_two`,
  `PaperLib.Geometry.Convex.isConvexPolyhedron_iff_forall_isClosed_starProjection_two`: Mirkil's
  polyhedral cone theorem.
- `PaperLib.Geometry.Convex.isConvexPolyhedron_tfae_codim_two`: codimension-$2$ characterization
  of polyhedral cones.
- `PaperLib.Geometry.Convex.fg_euclideanThreeOctant`,
  `PaperLib.Geometry.Convex.isConvexPolyhedron_euclideanThreeOctant`,
  `PaperLib.Geometry.Convex.hasNoFlatAsymptotes_euclideanThreeOctant`,
  `PaperLib.Geometry.Convex.isClosed_starProjection_euclideanThreeOctant`: properties of the
  $3$-dimensional nonnegative octant positive witness.
- `PaperLib.Geometry.Convex.isClosed_lorentzIceCreamCone`,
  `PaperLib.Geometry.Convex.salient_lorentzIceCreamCone`,
  `PaperLib.Geometry.Convex.isFlatAsymptote_lorentzIceCreamCone`,
  `PaperLib.Geometry.Convex.finrank_lorentzIceCreamShadowPlane`,
  `PaperLib.Geometry.Convex.not_isClosed_starProjection_lorentzIceCreamCone`,
  `PaperLib.Geometry.Convex.not_fg_lorentzIceCreamCone`,
  `PaperLib.Geometry.Convex.not_isConvexPolyhedron_lorentzIceCreamCone`: properties of the
  $3$-dimensional Lorentz ice-cream cone sharpness witness.

## References

- H. Mirkil, *New characterizations of polyhedral cones*, Canad. J. Math. 9 (1957), 1–4,
  DOI `10.4153/cjm-1957-001-5`.
- Victor Klee, *Some characterizations of convex polyhedra*, Acta Math. 102 (1959), 79–107,
  DOI `10.1007/bf02559569`.
- Victor Klee, *Asymptotes and projections of convex sets*, Math. Scand. 8 (1960), 356–362,
  DOI `10.7146/math.scand.a-10617`.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
- Branko Grünbaum, *Convex Polytopes*, 2nd ed., Springer, 2003,
  DOI `10.1007/978-1-4613-0019-9`.
-/

public section

open scoped Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex

/-! ### 1. Inductive reduction helpers for Mirkil's theorem -/

section MirkilHelpers

private theorem exists_ne_zero_of_ne_bot
    {V : Type*} [AddCommGroup V] [Module ℝ V] {D : PointedCone ℝ V} (hD : D ≠ ⊥) :
    ∃ x ∈ D, x ≠ (0 : V) := by
  by_contra hall
  push Not at hall
  exact hD (eq_bot_iff.mpr fun x hx ↦ by simp [hall x hx])

private theorem zero_notMem_convexHull_of_salient
    {V : Type*} [AddCommGroup V] [Module ℝ V] {D : PointedCone ℝ V}
    (hD : (D : ConvexCone ℝ V).Salient) {K : Set V} (hKD : K ⊆ (D : Set V)) (hK0 : (0 : V) ∉ K) :
    (0 : V) ∉ convexHull ℝ K := by
  classical
  rintro h0
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hzK, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp h0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra hall; push Not at hall
    have : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hw_nn i); linarith
  have hterm_ne : w i₀ • z i₀ ≠ 0 :=
    fun h0 ↦ (smul_eq_zero.mp h0).elim (fun h ↦ by linarith) (hK0 ∘ (· ▸ hzK i₀))
  have hneg_eq : -(w i₀ • z i₀) = ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ w i • z i) (Finset.mem_univ i₀)
    rw [hcomb] at hsplit; exact neg_eq_of_add_eq_zero_right hsplit
  exact hD (w i₀ • z i₀) (D.smul_mem (hw_nn i₀) (hKD (hzK i₀))) hterm_ne
    (hneg_eq ▸ Submodule.sum_mem D fun i _ ↦ D.smul_mem (hw_nn i) (hKD (hzK i)))

private theorem exists_norm_le_hull_finset
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ} (v : Fin m → V) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ PointedCone.hull ℝ (Set.range v),
      ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i • v i = w) ∧ ∑ i, c i ≤ C * ‖w‖ := by
  classical
  have hfin : ∀ s : Finset (Fin m),
      FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i : s ↦ v i.1)) := fun _ ↦
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let C_of : Finset (Fin m) → ℝ := fun s ↦ if hli : LinearIndependent ℝ (fun i : s ↦ v i.1) then
      have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i : s ↦ v i.1)) := hfin s
      (Fintype.card s : ℝ) *
        ‖(Module.Basis.span hli).equivFun.toContinuousLinearEquiv.toContinuousLinearMap‖ + 1
    else 1
  have hC_pos : ∀ s, 0 < C_of s := fun s ↦ by dsimp only [C_of]; split_ifs <;> positivity
  let C : ℝ := 1 + ∑ s : Finset (Fin m), C_of s
  refine ⟨C, by linarith [Finset.sum_nonneg (s := Finset.univ) fun s _ ↦ (hC_pos s).le],
    fun w hw ↦ ?_⟩
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨c₀, hc₀⟩ := hw
  let P : ℕ → Prop := fun k ↦ ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i • v i = w) ∧
    (Finset.univ.filter fun i ↦ c i ≠ 0).card ≤ k
  obtain ⟨c, hc_nn, hc_sum, hc_card⟩ := Nat.find_spec
    (⟨m, fun i ↦ (c₀ i : ℝ), fun i ↦ (c₀ i).2, by simpa [Nonneg.coe_smul] using hc₀,
      (Finset.card_filter_le _ _).trans (by simp)⟩ : ∃ k, P k)
  let s : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hsupp0 : ∀ j ∉ s, c j = 0 := fun j hj ↦ by
    by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have hs_sum : ∑ j ∈ s.attach, c j.1 • v j.1 = w := by
    rw [Finset.sum_attach s (fun j ↦ c j • v j), ← hc_sum]
    exact Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [hsupp0 j hj]
  have hli : LinearIndependent ℝ (fun i : s ↦ v i.1) := by
    rw [Fintype.linearIndependent_iff]; intro α hα; by_contra hnot; push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot; obtain ⟨β, hβ_sum, j₀, hj₀⟩ :
        ∃ (β : s → ℝ), (∑ i : s, β i • v i.1 = 0) ∧ ∃ j₀ : s, 0 < β j₀ := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · refine ⟨-α, ?_, i₀, neg_pos.mpr hlt⟩
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
        rwa [Finset.univ_eq_attach] at hα
      · exact ⟨α, hα, i₀, hgt⟩
    obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i : s ↦ 0 < β i) (fun i : s ↦ c i.1 / β i)
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    have hβ₁ : 0 < β i₁ := (Finset.mem_filter.mp hi₁_mem).2
    have hc₁ : 0 < c i₁.1 := lt_of_le_of_ne (hc_nn i₁.1) ((Finset.mem_filter.mp i₁.2).2).symm
    let t : ℝ := c i₁.1 / β i₁; have ht_pos : 0 < t := div_pos hc₁ hβ₁
    let c' : Fin m → ℝ := fun j ↦ if hj : j ∈ s then c j - t * β ⟨j, hj⟩ else 0
    have hc'_nn : ∀ j, 0 ≤ c' j := fun j ↦ by
      dsimp only [c']; split_ifs with hj
      · by_cases hβj : 0 < β ⟨j, hj⟩
        · have := (le_div_iff₀ hβj).mp
            (hi₁_min ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβj⟩))
          linarith
        · push Not at hβj; linarith [hc_nn j, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hβj]
      · exact le_rfl
    have hc'_sum : ∑ j : Fin m, c' j • v j = w := by
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ by simp [c', hj]),
        ← Finset.sum_attach]
      simp only [c', Finset.coe_mem, ↓reduceDIte, sub_smul, Finset.sum_sub_distrib, mul_smul,
        ← Finset.smul_sum, hs_sum,
        show ∑ j ∈ s.attach, β j • v j.1 = 0 by simpa [Finset.univ_eq_attach] using hβ_sum,
        smul_zero, sub_zero]
    have hsub : (Finset.univ.filter fun j ↦ c' j ≠ 0) ⊂ s := by
      rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_filter] at hj; by_contra hjs; apply hj.2; simp [c', hjs]
      · have hi₁_in : i₁.1 ∈ Finset.univ.filter fun j ↦ c' j ≠ 0 := heq.symm ▸ i₁.2
        rw [Finset.mem_filter] at hi₁_in; apply hi₁_in.2; simp only [c', i₁.2, ↓reduceDIte, t]
        have : c i₁.1 / β i₁ * β i₁ = c i₁.1 := div_mul_cancel₀ _ hβ₁.ne'; linarith
    exact Nat.find_min _ ((Finset.card_lt_card hsub).trans_le hc_card) ⟨c', hc'_nn, hc'_sum, le_rfl⟩
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i : s ↦ v i.1)) := hfin s
  refine ⟨c, hc_nn, hc_sum, ?_⟩
  let b_s := Module.Basis.span hli; let e_s := b_s.equivFun.toContinuousLinearEquiv
  let u : Submodule.span ℝ (Set.range fun i : s ↦ v i.1) := b_s.equivFun.symm (fun i : s ↦ c i.1)
  have hu_val : (u : V) = w := by
    have h1 : (u : V) = ∑ i : s, c i.1 • v i.1 := by simp [u, Module.Basis.equivFun_symm_apply, b_s]
    rwa [h1, Finset.univ_eq_attach]
  have hbound_s : ∑ i : s, c i.1 ≤ C_of s * ‖w‖ := by
    have hle_term : ∀ i : s, c i.1 ≤ ‖e_s.toContinuousLinearMap‖ * ‖w‖ := fun i ↦ by
      have h1 : c i.1 ≤ ‖e_s u‖ := by
        rw [show c i.1 = e_s u i by
          change c i.1 = b_s.equivFun (b_s.equivFun.symm (fun i : s ↦ c i.1)) i
          rw [LinearEquiv.apply_symm_apply]]
        exact (Real.le_norm_self _).trans (norm_le_pi_norm (e_s u) i)
      exact h1.trans (by simpa [show ‖u‖ = ‖w‖ from congrArg norm hu_val] using
          e_s.toContinuousLinearMap.le_opNorm u)
    calc ∑ i : s, c i.1 ≤ ∑ _ : s, ‖e_s.toContinuousLinearMap‖ * ‖w‖ :=
          Finset.sum_le_sum fun i _ ↦ hle_term i
      _ = (Fintype.card s : ℝ) * (‖e_s.toContinuousLinearMap‖ * ‖w‖) := by simp
      _ ≤ ((Fintype.card s : ℝ) * ‖e_s.toContinuousLinearMap‖ + 1) * ‖w‖ := by
          nlinarith [norm_nonneg w]
      _ = C_of s * ‖w‖ := by simp only [C_of, hli, ↓reduceDIte]; rfl
  rw [show ∑ j : Fin m, c j = ∑ i : s, c i.1 by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := s) (f := fun j ↦ c j)]
    exact (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ hsupp0 j hj).symm]
  exact hbound_s.trans (mul_le_mul_of_nonneg_right
    (by linarith [Finset.single_le_sum (fun t _ ↦ (hC_pos t).le) (Finset.mem_univ s)])
    (norm_nonneg w))

private theorem ball_inter_subset_convexHull_of_radialCone_fg
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Set V} {p : V} (hp : p ∈ B)
    (hfg : (PointedCone.hull ℝ {w : V | ∃ b ∈ B, w = b - p}).FG) :
    ∃ (S : Finset V) (r : ℝ), (S : Set V) ⊆ B ∧ 0 < r ∧
      B ∩ Metric.ball p r ⊆ convexHull ℝ (S : Set V) := by
  classical
  obtain ⟨G, hG⟩ := hfg; have hgen : ∀ g : G, ∃ (F : Finset V), (F : Set V) ⊆ B ∧
      g.1 ∈ PointedCone.hull ℝ {w : V | ∃ b ∈ F, w = b - p} := fun g ↦ by
    have hg_mem : g.1 ∈ PointedCone.hull ℝ {w : V | ∃ b ∈ B, w = b - p} :=
      hG ▸ Submodule.subset_span g.2
    rw [PointedCone.hull, Submodule.mem_span_iff_exists_finset_subset] at hg_mem
    obtain ⟨f, T, hT_sub, hf_supp, hf_sum⟩ := hg_mem
    choose b hbB hb_eq using fun x : T ↦ hT_sub x.2
    refine ⟨Finset.univ.image b, fun _ hy ↦ ?_, ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); exact hbB x
    · rw [PointedCone.hull, Submodule.mem_span_iff_exists_finset_subset]
      exact ⟨f, T, fun x hx ↦
        ⟨b ⟨x, hx⟩, Finset.mem_image_of_mem b (Finset.mem_univ _), hb_eq ⟨x, hx⟩⟩, hf_supp, hf_sum⟩
  choose F_of hFB hFg using hgen
  let S : Finset V := insert p (G.attach.biUnion F_of)
  have hSB : (S : Set V) ⊆ B := fun y hy ↦ by
    simp only [S, Finset.coe_insert, Finset.coe_biUnion, Set.mem_insert_iff, Set.mem_iUnion,
      Finset.mem_coe] at hy
    rcases hy with rfl | ⟨g, _, hyF⟩
    exacts [hp, hFB g hyF]
  let m := Fintype.card S; let e : Fin m ≃ S := (Fintype.equivFin S).symm
  let b_fin : Fin m → V := fun i ↦ (e i).1; let v_fin : Fin m → V := fun i ↦ b_fin i - p
  have hhull_eq : PointedCone.hull ℝ (Set.range v_fin) =
      PointedCone.hull ℝ {w : V | ∃ b ∈ B, w = b - p} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (hG ▸ Submodule.span_le.mpr fun g hg ↦ ?_)
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨b_fin i, hSB (e i).2, rfl⟩
    · refine (Submodule.span_le.mpr ?_) (hFg ⟨g, hg⟩)
      rintro _ ⟨y, hyF, rfl⟩
      have hyS : y ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, hyF⟩)
      exact Submodule.subset_span ⟨e.symm ⟨y, hyS⟩, by simp [v_fin, b_fin]⟩
  obtain ⟨C, hC_pos, hbound⟩ := exists_norm_le_hull_finset v_fin
  refine ⟨S, 1 / C, hSB, one_div_pos.mpr hC_pos, fun q ⟨hqB, hq_ball⟩ ↦ ?_⟩
  obtain ⟨c, hc_nn, hc_sum, hc_norm⟩ :=
    hbound (q - p) (hhull_eq ▸ Submodule.subset_span ⟨q, hqB, rfl⟩)
  have hdist : ‖q - p‖ < 1 / C := by simpa [dist_eq_norm] using hq_ball
  have hsum_le : ∑ i : Fin m, c i ≤ 1 := by
    have : C * ‖q - p‖ ≤ C * (1 / C) := mul_le_mul_of_nonneg_left hdist.le hC_pos.le
    rw [mul_one_div_cancel hC_pos.ne'] at this; linarith
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨Option (Fin m), inferInstance, Option.elim' (1 - ∑ i : Fin m, c i) c,
    Option.elim' p b_fin, fun | none => by simp; linarith | some i => hc_nn i, by simp,
    fun | none => Finset.mem_insert_self p _ | some i => (e i).2, ?_⟩
  simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some]
  rw [show (1 - ∑ i : Fin m, c i) • p + ∑ i : Fin m, c i • b_fin i =
    p + ∑ i : Fin m, c i • (b_fin i - p) by
      simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]; abel,
    hc_sum]
  abel

private theorem fg_submodule_cone
    {W : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W] (L : Submodule ℝ W) :
    (PointedCone.ofSubmodule L).FG := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite ℝ L).fg_top
  refine ⟨s.image (fun x : L ↦ (x : W)) ∪ s.image (fun x : L ↦ -(x : W)), le_antisymm ?_ ?_⟩
  · rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, Submodule.span_le]
    rintro z (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩)
    exacts [u.2, L.neg_mem u.2]
  · intro z hzL
    have hz_top : (⟨z, hzL⟩ : L) ∈ (⊤ : Submodule ℝ L) := trivial
    rw [← hs, Submodule.mem_span_finset] at hz_top; obtain ⟨f, _, hf⟩ := hz_top
    rw [show z = ∑ u ∈ s, f u • (u : W) by simpa using (congrArg Subtype.val hf).symm]
    refine sum_mem fun u hu ↦ ?_
    by_cases hfu : 0 ≤ f u
    · exact Submodule.smul_mem _ (⟨f u, hfu⟩ : Nonneg ℝ)
        (Submodule.subset_span (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)))
    · push Not at hfu
      rw [show f u • (u : W) = (⟨-f u, by linarith⟩ : Nonneg ℝ) • (-(u : W)) by simp [neg_smul]]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))

private theorem finrank_span_pair_of_orthogonal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (horth : ⟪a, b⟫ = 0) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set V)) = 2 := by
  have hli : LinearIndependent ℝ ![a, b] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have h1 : ⟪a, c 0 • a + c 1 • b⟫ = 0 := by rw [hc, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, horth, mul_zero,
      add_zero, real_inner_self_eq_norm_sq, mul_eq_zero] at h1
    have hc0 : c 0 = 0 := h1.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc
    intro i; fin_cases i; exacts [hc0, hc.resolve_right hb]
  rw [← show Set.range ![a, b] = {a, b} by ext z; simp; tauto,
    finrank_span_eq_card hli, Fintype.card_fin]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem finrank_orthogonal_singleton {v : E} (hv : v ≠ 0) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ + 1 = Module.finrank ℝ E := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  rw [finrank_span_singleton hv] at h; omega

private theorem inner_starProjection_eq_of_mem
    {W : Submodule ℝ E} {v d z : E} (hvW : v ∈ W) (hWd : W.starProjection d = z) :
    ⟪v, d⟫ = ⟪v, z⟫ := by
  have h := Submodule.inner_starProjection_left_eq_right W v d
  rwa [Submodule.starProjection_eq_self_iff.mpr hvW, hWd] at h

private theorem exists_inner_pos_of_isClosed_salient
    {D : PointedCone ℝ E} (hDc : IsClosed (D : Set E)) (hDs : (D : ConvexCone ℝ E).Salient) :
    ∃ (e₀ : E) (r : ℝ), 0 < r ∧ ∀ x ∈ D, r * ‖x‖ ≤ ⟪e₀, x⟫ := by
  let K : Set E := (D : Set E) ∩ Metric.sphere (0 : E) 1
  obtain ⟨φ, u, hφ0, hφK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ K)
    ((isCompact_sphere (0 : E) 1).inter_left hDc).convexHull.isClosed
    (zero_notMem_convexHull_of_salient hDs Set.inter_subset_left fun ⟨_, hS⟩ ↦ by simp at hS)
  rw [map_zero] at hφ0; let e₀ : E := (InnerProductSpace.toDual ℝ E).symm φ
  refine ⟨e₀, u, hφ0, fun x hxD ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hzK : ‖x‖⁻¹ • x ∈ K := ⟨D.smul_mem (inv_nonneg.mpr hnorm_pos.le) hxD, by
      simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']⟩
    have hlt : u < ‖x‖⁻¹ * ⟪e₀, x⟫ := by
      rw [← real_inner_smul_right, InnerProductSpace.toDual_symm_apply]
      exact hφK _ (subset_convexHull ℝ K hzK)
    have h1 : u * ‖x‖ < ‖x‖⁻¹ * ⟪e₀, x⟫ * ‖x‖ := mul_lt_mul_of_pos_right hlt hnorm_pos
    have h2 : ‖x‖⁻¹ * ⟪e₀, x⟫ * ‖x‖ = ⟪e₀, x⟫ := by field_simp [hnorm_pos.ne']
    linarith

private theorem isCompact_slice_of_isClosed_inner_pos
    {D : PointedCone ℝ E} (hDc : IsClosed (D : Set E)) {e₀ : E} {r : ℝ} (hr : 0 < r)
    (he₀ : ∀ x ∈ D, r * ‖x‖ ≤ ⟪e₀, x⟫) :
    IsCompact {x ∈ (D : Set E) | ⟪e₀, x⟫ = 1} :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hDc.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const),
      isBounded_iff_forall_norm_le.mpr ⟨r⁻¹, fun x hxB ↦ by
        have h1 : r * ‖x‖ ≤ 1 := hxB.2 ▸ he₀ x hxB.1
        rw [← mul_one r⁻¹]; exact (le_inv_mul_iff₀ hr).mpr (by linarith)⟩⟩

private theorem fg_finrank_eq_one (hW : Module.finrank ℝ E = 1) (D : PointedCone ℝ E) : D.FG := by
  classical
  by_cases hD : D = ⊥
  · exact hD ▸ ⟨∅, by simp⟩
  · obtain ⟨x, hxD, hxne⟩ := exists_ne_zero_of_ne_bot hD
    have hspan : Submodule.span ℝ {x} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hxne, hW])
    have hex_coord : ∀ y : E, ∃ t : ℝ, t • x = y := fun y ↦
      Submodule.mem_span_singleton.mp (by rw [hspan]; trivial)
    by_cases hpos_only : ∀ y ∈ D, ∃ t : ℝ, 0 ≤ t ∧ t • x = y
    · refine ⟨{x}, le_antisymm (by
        rw [Finset.coe_singleton, Submodule.span_singleton_le_iff_mem]; exact hxD) fun y hyD ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := hpos_only y hyD
      rw [Finset.coe_singleton]; exact Submodule.mem_span_singleton.mpr ⟨⟨t, ht⟩, rfl⟩
    · push Not at hpos_only
      obtain ⟨y, hyD, hy_not⟩ := hpos_only; obtain ⟨t, rfl⟩ := hex_coord y
      have ht_neg : t < 0 := by by_contra hnn; push Not at hnn; exact hy_not t hnn rfl
      have hneg_x : -x ∈ (D : Set E) := by
        rw [show -x = (-t)⁻¹ • (t • x) by
          rw [smul_smul, show (-t)⁻¹ * t = -1 by field_simp [show t ≠ 0 by linarith], neg_one_smul]]
        exact D.smul_mem (inv_nonneg.mpr (by linarith)) hyD
      refine ⟨{x, -x}, le_antisymm
        (by rw [Finset.coe_pair, Submodule.span_le]; rintro z (rfl | rfl); exacts [hxD, hneg_x])
        fun z _ ↦ ?_⟩
      obtain ⟨a, rfl⟩ := hex_coord z; rw [Finset.coe_pair]; by_cases ha : 0 ≤ a
      · exact Submodule.mem_span_pair.mpr ⟨⟨a, ha⟩, 0, by simp⟩
      · push Not at ha
        exact Submodule.mem_span_pair.mpr ⟨0, ⟨-a, by linarith⟩, by simp [neg_smul]⟩

private theorem seg_endpoints_of_compact_finrank_one
    {B : Set E} (hBc : IsCompact B) (hBne : B.Nonempty)
    {b₀ : E} {H₀ : Submodule ℝ E} (hH₀ : Module.finrank ℝ H₀ = 1)
    (hBH₀ : ∀ b ∈ B, b - b₀ ∈ H₀) :
    ∃ (b₁ b₂ : E), b₁ ∈ B ∧ b₂ ∈ B ∧ B ⊆ segment ℝ b₁ b₂ := by
  obtain ⟨w₀, hw₀_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := H₀)).mp (by omega)
  have hw₀_val_ne : (w₀ : E) ≠ 0 := Subtype.coe_ne_coe.mpr hw₀_ne
  have hH₀_span : Submodule.span ℝ {(w₀ : E)} = H₀ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr w₀.2))
      (by rw [finrank_span_singleton hw₀_val_ne, hH₀])
  let f : E → ℝ := fun x ↦ ⟪(w₀ : E), x - b₀⟫ / ‖(w₀ : E)‖ ^ 2
  have hb_repr : ∀ b ∈ B, b = b₀ + f b • (w₀ : E) := fun b hbB ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hH₀_span ▸ hBH₀ b hbB)
    have hfb : f b = t := by
      dsimp only [f]; rw [← ht, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_div_cancel_right₀ t (sq_pos_of_pos (norm_pos_iff.mpr hw₀_val_ne)).ne'
    rw [hfb, ht]; abel
  have himg_cpt : IsCompact (f '' B) :=
    hBc.image ((continuous_const.inner (continuous_id.sub continuous_const)).div_const _)
  obtain ⟨b₁, hb₁B, hb₁_min⟩ := himg_cpt.sInf_mem (hBne.image f)
  obtain ⟨b₂, hb₂B, hb₂_max⟩ := himg_cpt.sSup_mem (hBne.image f)
  refine ⟨b₁, b₂, hb₁B, hb₂B, fun b hbB ↦ ?_⟩
  have hle₁ : f b₁ ≤ f b := hb₁_min ▸ csInf_le himg_cpt.bddBelow ⟨b, hbB, rfl⟩
  have hle₂ : f b ≤ f b₂ := hb₂_max ▸ le_csSup himg_cpt.bddAbove ⟨b, hbB, rfl⟩
  by_cases heq : f b₁ = f b₂
  · rw [show b = b₁ by rw [hb_repr b hbB, hb_repr b₁ hb₁B, le_antisymm (heq ▸ hle₂) hle₁]]
    exact left_mem_segment ℝ b₁ b₂
  · have hlt : f b₁ < f b₂ := lt_of_le_of_ne (hle₁.trans hle₂) heq
    have hne : f b₂ - f b₁ ≠ 0 := by linarith
    let θ : ℝ := (f b - f b₁) / (f b₂ - f b₁)
    refine ⟨1 - θ, θ, ?_, div_nonneg (by linarith) (by linarith), by ring, ?_⟩
    · dsimp only [θ]; rw [one_sub_div hne]; exact div_nonneg (by linarith) (by linarith)
    · rw [hb_repr b hbB, hb_repr b₁ hb₁B, hb_repr b₂ hb₂B]
      have hcoeff : (1 - θ) * f b₁ + θ * f b₂ = f b := by dsimp only [θ]; field_simp [hne]; ring
      calc (1 - θ) • (b₀ + f b₁ • (w₀ : E)) + θ • (b₀ + f b₂ • (w₀ : E))
          = ((1 - θ) + θ) • b₀ + ((1 - θ) * f b₁ + θ * f b₂) • (w₀ : E) := by module
        _ = b₀ + f b • (w₀ : E) := by rw [sub_add_cancel, one_smul, hcoeff]

private theorem orthogonal_starProjection_mem_of_lineal
    (K : PointedCone ℝ E) {x : E} (hxK : x ∈ K) : K.linealᗮ.starProjection x ∈ K := by
  let L : Submodule ℝ E := K.lineal; rw [show Lᗮ.starProjection x = x + (-L.starProjection x) by
    nth_rw 2 [← L.starProjection_add_starProjection_orthogonal x]; abel]
  exact K.add_mem hxK (K.lineal_le (L.neg_mem (L.starProjection_apply_mem x)))

private theorem cone_eq_lineal_sup_orthogonal (K : PointedCone ℝ E) :
    K = PointedCone.ofSubmodule K.lineal ⊔ (K.comap K.linealᗮ.subtype).map K.linealᗮ.subtype := by
  let L : Submodule ℝ E := K.lineal
  refine le_antisymm ?_ (sup_le K.lineal_le (by rintro _ ⟨u, hu, rfl⟩; exact hu))
  intro x hxK
  nth_rw 1 [← L.starProjection_add_starProjection_orthogonal x]
  exact Submodule.mem_sup.mpr ⟨L.starProjection x, L.starProjection_apply_mem x,
    Lᗮ.starProjection x, PointedCone.mem_map.mpr ⟨⟨Lᗮ.starProjection x,
      Lᗮ.starProjection_apply_mem x⟩, orthogonal_starProjection_mem_of_lineal K hxK, rfl⟩, rfl⟩

private theorem mem_closure_decomp {D : PointedCone ℝ E} {d : E} (hdD : d ∈ D) :
    ∃ (l : D.closure.lineal) (w : D.closure.comap D.closure.linealᗮ.subtype),
      (l : E) + (w : E) = d := by
  have hdK : d ∈ D.closure := by
    rw [← SetLike.mem_coe, PointedCone.coe_closure]; exact subset_closure hdD
  rw [cone_eq_lineal_sup_orthogonal D.closure, Submodule.mem_sup] at hdK
  obtain ⟨l, hl, _, ⟨w, hw, rfl⟩, h⟩ := hdK; exact ⟨⟨l, hl⟩, ⟨w, hw⟩, h⟩

private theorem fg_of_isClosed_finrank_eq_two
    (hW : Module.finrank ℝ E = 2) {D : PointedCone ℝ E} (hDc : IsClosed (D : Set E)) : D.FG := by
  classical
  let L : Submodule ℝ E := D.lineal
  rcases Nat.lt_or_eq_of_le (hW ▸ Submodule.finrank_le L : Module.finrank ℝ L ≤ 2) with hL_lt2 | hL2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hL_lt2) with hL_lt1 | hL1
    · have hLbot : L = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hDs : (D : ConvexCone ℝ E).Salient := fun x hx hxne hneg ↦ hxne (by
        have hxL : x ∈ L := PointedCone.mem_lineal.mpr ⟨hx, hneg⟩
        rw [hLbot] at hxL; simpa using hxL)
      by_cases hDbot : D = ⊥
      · exact hDbot ▸ ⟨∅, by simp⟩
      · obtain ⟨x₀, hx₀D, hx₀ne⟩ := exists_ne_zero_of_ne_bot hDbot
        obtain ⟨e₀, r, hr, he₀⟩ := exists_inner_pos_of_isClosed_salient hDc hDs
        have he₀_x₀ : 0 < ⟪e₀, x₀⟫ :=
          lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hx₀ne)) (he₀ x₀ hx₀D)
        let B : Set E := {x ∈ (D : Set E) | ⟪e₀, x⟫ = 1}; let b₀ : E := (⟪e₀, x₀⟫)⁻¹ • x₀
        have hb₀ : b₀ ∈ B := ⟨D.smul_mem (inv_nonneg.mpr he₀_x₀.le) hx₀D, by
          simp [b₀, real_inner_smul_right, inv_mul_cancel₀ he₀_x₀.ne']⟩
        have hH₀ : Module.finrank ℝ (ℝ ∙ e₀)ᗮ = 1 := by
          have := finrank_orthogonal_singleton (fun h0 ↦ by simp [h0] at he₀_x₀ : e₀ ≠ 0); omega
        obtain ⟨b₁, b₂, hb₁B, hb₂B, hBseg⟩ := seg_endpoints_of_compact_finrank_one
          (isCompact_slice_of_isClosed_inner_pos hDc hr he₀) ⟨b₀, hb₀⟩ hH₀ (fun b hbB ↦ by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
              hbB.2, hb₀.2, sub_self])
        refine ⟨{b₁, b₂}, le_antisymm ?_ ?_⟩
        · rw [Finset.coe_pair, Submodule.span_le]; rintro z (rfl | rfl); exacts [hb₁B.1, hb₂B.1]
        · intro x hxD
          by_cases hx0 : x = 0
          · exact hx0 ▸ zero_mem _
          · have hpos : 0 < ⟪e₀, x⟫ :=
              lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hx0)) (he₀ x hxD)
            let b : E := (⟪e₀, x⟫)⁻¹ • x
            have hbB : b ∈ B := ⟨D.smul_mem (inv_nonneg.mpr hpos.le) hxD, by
              simp [b, real_inner_smul_right, inv_mul_cancel₀ hpos.ne']⟩
            obtain ⟨c₁, c₂, hc₁, hc₂, _, hcomb⟩ := hBseg hbB
            have hx_eq : x = (⟪e₀, x⟫ * c₁) • b₁ + (⟪e₀, x⟫ * c₂) • b₂ := by
              nth_rw 1 [show x = ⟪e₀, x⟫ • b by simp [b, smul_smul, mul_inv_cancel₀ hpos.ne']]
              rw [← hcomb, smul_add, smul_smul, smul_smul]
            rw [hx_eq, Finset.coe_pair]; exact Submodule.mem_span_pair.mpr
              ⟨⟨⟪e₀, x⟫ * c₁, mul_nonneg hpos.le hc₁⟩,
                ⟨⟪e₀, x⟫ * c₂, mul_nonneg hpos.le hc₂⟩, by simp⟩
    · let U : Submodule ℝ E := Lᗮ
      have hU : Module.finrank ℝ U = 1 := by
        have horth := Submodule.finrank_add_finrank_orthogonal L
        rw [hL1, hW] at horth; change Module.finrank ℝ Lᗮ = 1; omega
      rw [cone_eq_lineal_sup_orthogonal D]; exact (fg_submodule_cone L).sup
        (Submodule.FG.map (U.subtype.restrictScalars _) (fg_finrank_eq_one hU (D.comap U.subtype)))
  · have hLtop : L = ⊤ := Submodule.eq_top_of_finrank_eq (hL2.trans hW.symm)
    rw [show D = ⊤ from top_unique fun x _ ↦ D.lineal_le (show x ∈ L by rw [hLtop]; trivial)]
    exact Module.Finite.fg_top

private theorem fg_of_isClosed_finrank_le_two
    (hW : Module.finrank ℝ E ≤ 2) {D : PointedCone ℝ E} (hDc : IsClosed (D : Set E)) : D.FG := by
  rcases Nat.lt_or_eq_of_le hW with hlt2 | heq2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
    · have : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp (by omega)
      rw [Subsingleton.elim D ⊥]; exact ⟨∅, by simp⟩
    · exact fg_finrank_eq_one heq1 D
  · exact fg_of_isClosed_finrank_eq_two heq2 hDc

private theorem starProjection_starProjection_of_le
    {W V : Submodule ℝ E} (hWV : W ≤ V) (x : E) :
    W.starProjection (V.starProjection x) = W.starProjection x := by
  have h0 : W.starProjection (Vᗮ.starProjection x) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.orthogonal_le hWV (Vᗮ.starProjection_apply_mem x))
  nth_rw 2 [← V.starProjection_add_starProjection_orthogonal x]; rw [map_add, h0, add_zero]

private theorem starProjection_map_subtype_apply
    (W_p : Submodule ℝ E) (W₂ : Submodule ℝ W_p) (u : E) :
    (W₂.map W_p.subtype).starProjection u =
      (W₂.starProjection ⟨W_p.starProjection u, W_p.starProjection_apply_mem u⟩ : E) := by
  let M : Submodule ℝ E := W₂.map W_p.subtype
  let pu : W_p := ⟨W_p.starProjection u, W_p.starProjection_apply_mem u⟩
  let z : E := (W₂.starProjection pu : E)
  have hdiff_mem : M.starProjection u - z ∈ M := M.sub_mem (M.starProjection_apply_mem u)
    (Submodule.mem_map.mpr ⟨W₂.starProjection pu, W₂.starProjection_apply_mem pu, rfl⟩)
  have horth_z : u - z ∈ Mᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, hwW₂, rfl⟩; simp only [Submodule.coe_subtype]
    rw [show u - z = (u - (pu : E)) + ((pu : E) - z) by abel, inner_add_right,
      Submodule.inner_right_of_mem_orthogonal w.2 (W_p.sub_starProjection_mem_orthogonal u),
      zero_add]
    exact Submodule.inner_right_of_mem_orthogonal (K := W₂) hwW₂
      (W₂.sub_starProjection_mem_orthogonal pu)
  have hinner1 : ⟪u - z, M.starProjection u - z⟫ = 0 := by
    rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hdiff_mem horth_z
  have hinner2 : ⟪u - M.starProjection u, M.starProjection u - z⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal hdiff_mem (M.sub_starProjection_mem_orthogonal u)
  have hnorm_sq : ‖M.starProjection u - z‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [show M.starProjection u - z = (u - z) - (u - M.starProjection u) by abel]
    rw [inner_sub_left, hinner1, hinner2, sub_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

private theorem isClosed_starProjection_comap_subtype
    (V : Submodule ℝ E) (W_V : Submodule ℝ V) {K : PointedCone ℝ E}
    (hproj_V : ∀ x ∈ K, V.starProjection x ∈ K)
    (hclosed : IsClosed ((W_V.map V.subtype).starProjection '' (K : Set E))) :
    IsClosed (W_V.starProjection '' ((K.comap V.subtype : PointedCone ℝ V) : Set V)) := by
  let W : Submodule ℝ E := W_V.map V.subtype; have himg : W.starProjection '' (K : Set E) =
      V.subtype '' (W_V.starProjection '' ((K.comap V.subtype : PointedCone ℝ V) : Set V)) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, PointedCone.mem_comap]; refine ⟨?_, ?_⟩
    · rintro ⟨x, hxK, rfl⟩
      refine ⟨W_V.starProjection ⟨V.starProjection x, V.starProjection_apply_mem x⟩,
        ⟨⟨V.starProjection x, V.starProjection_apply_mem x⟩, hproj_V x hxK, rfl⟩, ?_⟩
      rw [← starProjection_starProjection_of_le (by rintro _ ⟨w, _, rfl⟩; exact w.2 : W ≤ V) x,
        starProjection_map_subtype_apply V W_V (V.starProjection x)]
      exact congrArg (fun y : V ↦ (W_V.starProjection y : E))
        (Subtype.ext (V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)).symm)
    · rintro ⟨_, ⟨v, hvK, rfl⟩, rfl⟩
      refine ⟨(v : E), hvK, ?_⟩
      rw [starProjection_map_subtype_apply V W_V (v : E)]
      congr 2
      exact Subtype.ext (V.starProjection_eq_self_iff.mpr v.2)
  exact V.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mpr
    (himg ▸ hclosed)

private theorem radialCone_fg_of_starProjection_fg
    {K : PointedCone ℝ E} {e₀ : E} {r : ℝ} (hr : 0 < r) (he₀ : ∀ x ∈ K, r * ‖x‖ ≤ ⟪e₀, x⟫)
    {p₀ : E} (hp₀ : ⟪e₀, p₀⟫ = 1) (q : (ℝ ∙ e₀)ᗮ)
    (hDp_fg : ((K.map (ℝ ∙ (p₀ + (q : E)))ᗮ.starProjection.toLinearMap).comap
      (ℝ ∙ (p₀ + (q : E)))ᗮ.subtype).FG) :
    (PointedCone.hull ℝ {w : (ℝ ∙ e₀)ᗮ |
      ∃ b ∈ {v : (ℝ ∙ e₀)ᗮ | p₀ + (v : E) ∈ K ∧ ⟪e₀, p₀ + (v : E)⟫ = 1}, w = b - q}).FG := by
  classical
  let V₁ : Submodule ℝ E := (ℝ ∙ e₀)ᗮ; let p : E := p₀ + (q : E)
  have hp_inner : ⟪e₀, p⟫ = 1 := by
    simp [p, inner_add_right, hp₀, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp q.2]
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp_inner
  let W_p : Submodule ℝ E := (ℝ ∙ p)ᗮ
  let Φ_p : V₁ →ₗ[ℝ] W_p := (W_p.starProjection.toLinearMap.comp V₁.subtype).codRestrict W_p
    fun v ↦ W_p.starProjection_apply_mem (v : E)
  have hΦ_inj : Function.Injective Φ_p := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker] at hv
    have hv_mem : (v : E) ∈ ℝ ∙ p := by
      have h := (Submodule.starProjection_apply_eq_zero_iff W_p).mp (congrArg Subtype.val hv)
      simpa [W_p] using h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hv_mem
    have hv_orth := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp v.2
    rw [← ht, real_inner_smul_right, hp_inner, mul_one] at hv_orth
    apply Subtype.ext; rw [← ht, hv_orth, zero_smul]; rfl
  have hfin_eq : Module.finrank ℝ V₁ = Module.finrank ℝ W_p := by
    have h1 := finrank_orthogonal_singleton (fun h0 ↦ by simp [h0] at hp₀ : e₀ ≠ 0)
    have h2 := finrank_orthogonal_singleton hp_ne
    change Module.finrank ℝ V₁ + 1 = _ at h1; change Module.finrank ℝ W_p + 1 = _ at h2; omega
  let e_p : V₁ ≃ₗ[ℝ] W_p := LinearMap.linearEquivOfInjective Φ_p hΦ_inj hfin_eq
  let D_p : PointedCone ℝ W_p := (K.map W_p.starProjection.toLinearMap).comap W_p.subtype
  let B_V₁ : Set V₁ := {v : V₁ | p₀ + (v : E) ∈ K ∧ ⟪e₀, p₀ + (v : E)⟫ = 1}
  have hp_proj : W_p.starProjection p = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (by simp [W_p])
  have hCq_eq : PointedCone.hull ℝ {w : V₁ | ∃ b ∈ B_V₁, w = b - q} =
      D_p.comap e_p.toLinearMap := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
    · rintro _ ⟨b, hbBV, rfl⟩
      rw [SetLike.mem_coe, PointedCone.mem_comap, LinearEquiv.coe_coe]
      change W_p.starProjection ((b : E) - (q : E)) ∈ K.map W_p.starProjection.toLinearMap
      rw [show (b : E) - (q : E) = (p₀ + (b : E)) - p by dsimp only [p]; abel,
        map_sub, hp_proj, sub_zero]
      exact PointedCone.mem_map.mpr ⟨p₀ + (b : E), hbBV.1, rfl⟩
    · rw [PointedCone.mem_comap, LinearEquiv.coe_coe] at hv
      change W_p.starProjection (v : E) ∈ K.map W_p.starProjection.toLinearMap at hv
      rw [PointedCone.mem_map] at hv; obtain ⟨x, hxK, hx_proj⟩ := hv; by_cases hx0 : x = 0
      · exact (hΦ_inj (Subtype.ext (by
          change W_p.starProjection (v : E) = W_p.starProjection (0 : E)
          simp [← hx_proj, hx0])) : v = 0) ▸ zero_mem _
      · have hpos : 0 < ⟪e₀, x⟫ := lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hx0)) (he₀ x hxK)
        let b_U : E := (⟪e₀, x⟫)⁻¹ • x; have hbU_inner : ⟪e₀, b_U⟫ = 1 := by
          simp [b_U, real_inner_smul_right, inv_mul_cancel₀ hpos.ne']
        let b : V₁ := ⟨b_U - p₀, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
            hbU_inner, hp₀, sub_self]⟩
        have hbBV : b ∈ B_V₁ := ⟨by simpa [b] using K.smul_mem (inv_nonneg.mpr hpos.le) hxK,
          by simpa [b] using hbU_inner⟩
        have hv_eq : v = (⟨⟪e₀, x⟫, hpos.le⟩ : Nonneg ℝ) • (b - q) := by
          apply hΦ_inj; apply Subtype.ext
          change W_p.starProjection (v : E) = W_p.starProjection (⟪e₀, x⟫ • ((b_U - p₀) - (q : E)))
          rw [show (b_U - p₀) - (q : E) = b_U - p by dsimp only [p]; abel, map_smul, map_sub,
            hp_proj, sub_zero, ← map_smul, show ⟪e₀, x⟫ • b_U = x by
              simp [b_U, smul_smul, mul_inv_cancel₀ hpos.ne']]
          exact hx_proj.symm
        rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hbBV, rfl⟩)
  rw [hCq_eq, show D_p.comap e_p.toLinearMap = D_p.map e_p.symm.toLinearMap by
    ext v
    simp only [PointedCone.mem_comap, PointedCone.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun hv ↦ ⟨e_p v, hv, LinearEquiv.symm_apply_apply e_p v⟩,
      fun ⟨w, hw, h⟩ ↦ h ▸ by simpa using hw⟩]
  exact Submodule.FG.map (e_p.symm.toLinearMap.restrictScalars _) hDp_fg

private theorem starProjection_closure_eq (D : PointedCone ℝ E) {W : Submodule ℝ E}
    (hclosed : IsClosed (W.starProjection '' (D : Set E))) :
    W.starProjection '' ((D.closure : PointedCone ℝ E) : Set E) =
      W.starProjection '' (D : Set E) :=
  Set.Subset.antisymm (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hclosed.preimage W.starProjection.continuous).closure_subset_iff.mpr
      (Set.subset_preimage_image _ _) (PointedCone.coe_closure D ▸ hx))
    (Set.image_mono (PointedCone.coe_closure D ▸ subset_closure))

omit [FiniteDimensional ℝ E] in
private theorem salient_comap_lineal_orthogonal (K : PointedCone ℝ E) :
    ((K.comap K.linealᗮ.subtype : PointedCone ℝ K.linealᗮ) :
      ConvexCone ℝ K.linealᗮ).Salient :=
  fun v hv hvne hneg ↦ hvne (Subtype.ext (inner_self_eq_zero.mp
    (Submodule.inner_right_of_mem_orthogonal
      (PointedCone.mem_lineal.mpr ⟨hv, hneg⟩ : (v : E) ∈ K.lineal) v.2)))

private theorem dense_pointedCone_eq_top {D : PointedCone ℝ E} (hdense : Dense (D : Set E)) :
    D = ⊤ := by
  have hspan : affineSpan ℝ (D : Set E) = ⊤ := top_unique fun x _ ↦
    (affineSpan ℝ (D : Set E)).isClosed_of_finiteDimensional.closure_subset_iff.mpr
      (subset_affineSpan ℝ _) (hdense.closure_eq ▸ Set.mem_univ x)
  obtain ⟨y, hy⟩ := D.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  have h0 : (0 : E) ∈ interior (D : Set E) := by
    simpa using D.convex.combo_interior_closure_mem_interior hy (hdense (-y))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  rw [eq_top_iff]; intro z _; by_cases hz0 : z = 0
  · exact hz0 ▸ D.zero_mem
  · let t : ℝ := (δ / 2) / ‖z‖
    have ht : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hz0)
    have htz : t • z ∈ Metric.ball (0 : E) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp only [t]; rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz0)]; linarith
    rw [show z = t⁻¹ • (t • z) by simp [smul_smul, inv_mul_cancel₀ ht.ne']]
    exact D.smul_mem (inv_nonneg.mpr ht.le) (hball htz)

private theorem lineal_closure_le_of_forall_starProjection_two
    {D : PointedCone ℝ E} (hK_fg : (D.closure).FG)
    (hproj : ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsClosed (W.starProjection '' (D : Set E))) :
    PointedCone.ofSubmodule (D.closure).lineal ≤ D := by
  classical
  let K : PointedCone ℝ E := D.closure; let L : Submodule ℝ E := K.lineal
  let V : Submodule ℝ E := Lᗮ; let K₀ : PointedCone ℝ V := K.comap V.subtype
  obtain ⟨e_V, r_V, hrV, heV⟩ := exists_inner_pos_of_isClosed_salient
    ((fg_isClosed hK_fg).preimage V.subtypeL.continuous) (salient_comap_lineal_orthogonal K)
  let D_L : PointedCone ℝ L := D.comap L.subtype
  suffices hDL : D_L = ⊤ from fun x hxL ↦ (hDL ▸ trivial : (⟨x, hxL⟩ : L) ∈ D_L)
  refine dense_pointedCone_eq_top ?_
  rw [dense_iff_closure_eq]; by_contra hne
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : L, l₀ ∉ closure (D_L : Set L) := by
    by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
  obtain ⟨φ, u, hφl₀, hφ_cl⟩ := geometric_hahn_banach_point_closed
    (D_L.convex.closure) isClosed_closure hl₀
  have hφ0 : u < 0 := by simpa using hφ_cl 0 (subset_closure D_L.zero_mem)
  have hφ_nn : ∀ x ∈ D_L, 0 ≤ φ x := fun x hx ↦ by
    by_contra hlt; push Not at hlt
    have h1 := hφ_cl (((u - 1) / φ x) • x)
      (subset_closure (D_L.smul_mem (div_nonneg_of_nonpos (by linarith) hlt.le) hx))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt.ne] at h1; linarith
  let e_L : L := (InnerProductSpace.toDual ℝ L).symm φ; have heL_ne : (e_L : E) ≠ 0 := fun h0 ↦ by
    have hl₀' : ⟪e_L, l₀⟫ < u := by rwa [InnerProductSpace.toDual_symm_apply]
    have : e_L = 0 := Subtype.ext h0; rw [this, inner_zero_left] at hl₀'; linarith
  by_cases heV0 : (e_V : E) = 0
  · have hK₀_bot : K₀ = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
      have h1 := heV v hv; have : e_V = 0 := Subtype.ext heV0; rw [this, inner_zero_left] at h1
      exact Subtype.ext (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 hrV))
    have hK_eq_L : (K : Set E) = (L : Set E) := by
      rw [cone_eq_lineal_sup_orthogonal K]
      change ((PointedCone.ofSubmodule L ⊔ K₀.map V.subtype : PointedCone ℝ E) : Set E) = _
      rw [hK₀_bot, PointedCone.map, Submodule.map_bot, sup_bot_eq]; rfl
    have hD_img : (D : Set E) = Subtype.val '' (D_L : Set L) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, D_L]
      refine ⟨fun hxD ↦ ⟨⟨x, ?_⟩, hxD, rfl⟩, fun ⟨_l, h, e⟩ ↦ e ▸ h⟩
      rw [← SetLike.mem_coe, ← hK_eq_L, PointedCone.coe_closure]; exact subset_closure hxD
    have hcl_eq : (L : Set E) = Subtype.val '' closure (D_L : Set L) := by
      rw [← hK_eq_L]; change closure (D : Set E) = _; rw [hD_img]
      exact L.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.closure_image_eq _
    obtain ⟨l', hl', hl'_eq⟩ :=
      show (l₀ : E) ∈ Subtype.val '' closure (D_L : Set L) from hcl_eq ▸ l₀.2
    exact hl₀ ((Subtype.ext hl'_eq) ▸ hl')
  · let W : Submodule ℝ E := Submodule.span ℝ {(e_L : E), (e_V : E)}
    have horth_e : ⟪(e_L : E), (e_V : E)⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal e_L.2 e_V.2
    obtain ⟨d, hdD, hWd⟩ := (starProjection_closure_eq D
      (hproj W (finrank_span_pair_of_orthogonal heL_ne heV0 horth_e))).subset
      ⟨-(e_L : E), K.lineal_le (L.neg_mem e_L.2),
        W.starProjection_eq_self_iff.mpr (W.neg_mem (Submodule.subset_span (by simp)))⟩
    obtain ⟨l_d, v_d, hd_split⟩ := mem_closure_decomp hdD; have heV_d : ⟪(e_V : E), d⟫ = 0 := by
      rw [inner_starProjection_eq_of_mem (Submodule.subset_span (by simp)) hWd, inner_neg_right,
        real_inner_comm, horth_e, neg_zero]
    rw [← hd_split, inner_add_right, Submodule.inner_left_of_mem_orthogonal l_d.2 e_V.2,
      zero_add] at heV_d
    have hv0 : v_d = 0 := Subtype.ext (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right (heV_d ▸ heV v_d v_d.2) hrV))
    have hdL : d ∈ L := by
      rw [← hd_split, hv0]; simp only [ZeroMemClass.coe_zero, add_zero]; exact l_d.2
    have hpos : 0 ≤ ⟪e_L, ⟨d, hdL⟩⟫ := by
      rw [InnerProductSpace.toDual_symm_apply]; exact hφ_nn ⟨d, hdL⟩ hdD
    have hneg_val : ⟪e_L, ⟨d, hdL⟩⟫ = -‖(e_L : E)‖ ^ 2 := by
      change ⟪(e_L : E), d⟫ = -‖(e_L : E)‖ ^ 2
      rw [inner_starProjection_eq_of_mem (Submodule.subset_span (by simp)) hWd, inner_neg_right,
        real_inner_self_eq_norm_sq]
    have : 0 < ‖(e_L : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr heL_ne); linarith

private theorem salient_polyhedral_closure_le_of_forall_starProjection_two
    {D : PointedCone ℝ E} (hK_fg : (D.closure).FG)
    (hL_le_D : PointedCone.ofSubmodule (D.closure).lineal ≤ D)
    (hproj : ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsClosed (W.starProjection '' (D : Set E))) :
    ((D.closure).comap (D.closure).linealᗮ.subtype).map (D.closure).linealᗮ.subtype ≤ D := by
  classical
  let K : PointedCone ℝ E := D.closure; let L : Submodule ℝ E := K.lineal
  let V : Submodule ℝ E := Lᗮ; let K₀ : PointedCone ℝ V := K.comap V.subtype
  have hKc₀ : IsClosed (K₀ : Set V) := (fg_isClosed hK_fg).preimage V.subtypeL.continuous
  have hKs₀ : (K₀ : ConvexCone ℝ V).Salient := salient_comap_lineal_orthogonal K
  have hK₀_fg : K₀.FG := by
    let pV : E →ₗ[ℝ] V := V.starProjection.toLinearMap.codRestrict V
      fun x ↦ V.starProjection_apply_mem x
    have hmap : K.map (pV.restrictScalars _) = K₀ := le_antisymm
      (by rintro _ ⟨x, hxK, rfl⟩; exact orthogonal_starProjection_mem_of_lineal K hxK)
      (fun (v : V) (hvK₀ : v ∈ K₀) ↦ PointedCone.mem_map.mpr
        ⟨(v : E), hvK₀, Subtype.ext (V.starProjection_eq_self_iff.mpr v.2)⟩)
    rw [← hmap]; exact Submodule.FG.map (pV.restrictScalars _) hK_fg
  obtain ⟨m, g, hK₀_poly⟩ := TauCeti.isConvexPolyhedron_iff.mp (fg_isConvexPolyhedron hK₀_fg)
  let φ : Fin m → StrongDual ℝ V := fun j ↦ (g j).contLinear
  have h0 : ∀ j, g j 0 ≤ 0 := fun j ↦ by
    have : (0 : V) ∈ (K₀ : Set V) := K₀.zero_mem; rw [hK₀_poly] at this; exact this j
  have hK₀_lin : ∀ u : V, u ∈ K₀ ↔ ∀ j : Fin m, φ j u ≤ 0 := fun u ↦ by
    refine ⟨fun hu j ↦ ?_, fun hu ↦ ?_⟩
    · by_contra hgt; push Not at hgt
      let t : ℝ := (-g j 0 + 1) / φ j u
      have htx : t • u ∈ (K₀ : Set V) := K₀.smul_mem (div_nonneg (by linarith [h0 j]) hgt.le) hu
      rw [hK₀_poly] at htx; have hval := (g j).contLinear_apply_vsub (t • u) 0
      simp only [vsub_eq_sub, sub_zero, map_smul, smul_eq_mul] at hval
      dsimp only [t] at hval; rw [div_mul_cancel₀ _ hgt.ne'] at hval; have := htx j; linarith
    · rw [← SetLike.mem_coe, hK₀_poly]
      intro j
      have h := (g j).contLinear_apply_vsub u 0; simp only [vsub_eq_sub, sub_zero] at h
      have := hu j; dsimp only [φ] at this; linarith [h0 j]
  let act : V → Finset (Fin m) := fun u ↦ Finset.univ.filter fun j ↦ φ j u = 0
  let face : V → Submodule ℝ V := fun u ↦ ⨅ j ∈ act u, LinearMap.ker (φ j).toLinearMap
  have hmem_face : ∀ u : V, u ∈ face u := fun u ↦ (Submodule.mem_iInf _).mpr fun j ↦
    (Submodule.mem_iInf _).mpr fun hj ↦ LinearMap.mem_ker.mpr (Finset.mem_filter.mp hj).2
  have hface_bot : ∀ u : V, act u = Finset.univ → face u = ⊥ := fun u hall ↦ by
    rw [eq_bot_iff]; intro z hz; by_contra hzne
    have hz0 : ∀ j, φ j z = 0 := fun j ↦ LinearMap.mem_ker.mp
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz j) (hall ▸ Finset.mem_univ j))
    exact hKs₀ z ((hK₀_lin z).mpr fun j ↦ le_of_eq (hz0 j)) hzne
      ((hK₀_lin (-z)).mpr fun j ↦ by simp [hz0 j])
  have hex_step : ∀ (u : V), u ∈ K₀ → ∀ (w' : V), w' ∈ face u →
      Module.finrank ℝ (face u) ≠ 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| ≤ δ → u + s • w' ∈ K₀ := by
    intro u hu w' hw' hfin_ne
    let inact : Finset (Fin m) := Finset.univ \ act u
    have hinact_ne : inact.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall : act u = Finset.univ := by
        ext j
        simp only [Finset.mem_univ, iff_true]; by_contra hj
        have : j ∈ inact := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        rw [hemp] at this; exact Finset.notMem_empty j this
      rw [hface_bot u hall, finrank_bot] at hfin_ne; exact hfin_ne rfl
    refine ⟨inact.inf' hinact_ne (fun j ↦ (-φ j u) / (|φ j w'| + 1)), ?_, fun s hs ↦ ?_⟩
    · refine (Finset.lt_inf'_iff _).mpr fun j hj ↦ div_pos (neg_pos.mpr (lt_of_le_of_ne
        ((hK₀_lin u).mp hu j) fun h0 ↦ (Finset.mem_sdiff.mp hj).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩))) (by positivity)
    · rw [hK₀_lin]
      intro j
      by_cases hj : j ∈ act u
      · have h2 : φ j w' = 0 := LinearMap.mem_ker.mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hw' j) hj)
        rw [map_add, map_smul, smul_eq_mul, (Finset.mem_filter.mp hj).2, h2, mul_zero, add_zero]
      · have hmul : |s| * (|φ j w'| + 1) ≤ -φ j u := (le_div_iff₀ (by positivity)).mp
          (hs.trans (Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)))
        rw [map_add, map_smul, smul_eq_mul]
        have habs : s * φ j w' ≤ |s| * |φ j w'| := by rw [← abs_mul]; exact le_abs_self _
        nlinarith [abs_nonneg s]
  rintro _ ⟨v, hvK₀, rfl⟩
  suffices hind : ∀ (k : ℕ) (u : V), u ∈ K₀ → Module.finrank ℝ (face u) ≤ k → (u : E) ∈ D from
    hind _ v hvK₀ le_rfl
  intro k
  induction k with
  | zero =>
    intro u _ hfin0
    have hu0 : u = 0 := by
      have := hmem_face u
      rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hfin0)] at this; simpa using this
    rw [hu0]; exact D.zero_mem
  | succ k ih_k =>
    intro u huK₀ hfin_le
    rcases Nat.lt_or_eq_of_le hfin_le with hlt | heq
    · exact ih_k u huK₀ (Nat.lt_succ_iff.mp hlt)
    · by_cases hk0 : k = 0
      · subst hk0
        have hfu_ne : u ≠ 0 := fun h0 ↦ by
          rw [h0, hface_bot 0 (Finset.filter_true_of_mem fun j _ ↦ map_zero _),
            finrank_bot] at heq
          omega
        have hface_span : Submodule.span ℝ {u} = face u := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hmem_face u)))
          (by rw [finrank_span_singleton hfu_ne, heq])
        let e_act : V := -∑ j ∈ act u, (InnerProductSpace.toDual ℝ V).symm (φ j)
        have heact_iff : ∀ w ∈ K₀, ⟪e_act, w⟫ = 0 ↔ w ∈ face u := fun w hwK ↦ by
          have happ : ⟪e_act, w⟫ = -∑ j ∈ act u, φ j w := by
            dsimp only [e_act]; rw [inner_neg_left, sum_inner]; simp
          rw [happ, neg_eq_zero,
            Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ (hK₀_lin w).mp hwK j)]
          simp [face, act, LinearMap.mem_ker]
        have horth_ue : ⟪(u : E), (e_act : E)⟫ = 0 := by
          rw [real_inner_comm]; exact (heact_iff u huK₀).mpr (hmem_face u)
        let W : Submodule ℝ E := Submodule.span ℝ {(u : E), (e_act : E)}
        have hW_closed : IsClosed (W.starProjection '' (D : Set E)) := by
          by_cases heact0 : (e_act : E) = 0
          · have hW1 : Module.finrank ℝ W = 1 := by
              rw [show W = Submodule.span ℝ {(u : E)} by simp [W, heact0, Set.pair_comm],
                finrank_span_singleton (Subtype.coe_ne_coe.mpr hfu_ne)]
            let pW : E →ₗ[ℝ] W := W.starProjection.toLinearMap.codRestrict W
              fun x ↦ W.starProjection_apply_mem x
            have himg : W.starProjection '' (D : Set E) =
                W.subtype '' ((D.map pW : PointedCone ℝ W) : Set W) := by
              ext z
              simp only [Set.mem_image, SetLike.mem_coe, PointedCone.mem_map]
              exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨pW x, ⟨x, hx, rfl⟩, h⟩,
                fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
            rw [himg]
            exact W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isClosedMap _
              (fg_isClosed (E := W) (fg_finrank_eq_one hW1 (D.map pW)))
          · exact hproj W
              (finrank_span_pair_of_orthogonal (Subtype.coe_ne_coe.mpr hfu_ne) heact0 horth_ue)
        have hu_K : (u : E) ∈ (K : Set E) := by
          rw [cone_eq_lineal_sup_orthogonal K]; exact Submodule.mem_sup_right ⟨u, huK₀, rfl⟩
        have hu_W : (u : E) ∈ W := Submodule.subset_span (by simp)
        obtain ⟨d, hdD, hWd⟩ := (starProjection_closure_eq D hW_closed).subset
          ⟨(u : E), hu_K, W.starProjection_eq_self_iff.mpr hu_W⟩
        obtain ⟨l_d, w_d, hd_split⟩ := mem_closure_decomp hdD
        have he_wd : ⟪e_act, w_d.1⟫ = 0 := by
          change ⟪(e_act : E), (w_d : E)⟫ = 0
          have h1 : ⟪(e_act : E), d⟫ = 0 := by
            rw [inner_starProjection_eq_of_mem (Submodule.subset_span (by simp)) hWd,
              real_inner_comm, horth_ue]
          rw [← hd_split, inner_add_right,
            Submodule.inner_left_of_mem_orthogonal l_d.2 e_act.2, zero_add] at h1
          exact h1
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (hface_span ▸ (heact_iff w_d.1 w_d.2).mp he_wd)
        have hc1 : c = 1 := by
          have h1 : ⟪(u : E), d⟫ = ⟪(u : E), (u : E)⟫ := inner_starProjection_eq_of_mem hu_W hWd
          rw [← hd_split, inner_add_right, Submodule.inner_left_of_mem_orthogonal l_d.2 u.2,
            zero_add, show (w_d : E) = c • (u : E) from congrArg Subtype.val hc.symm,
            real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
          exact mul_right_cancel₀
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hfu_ne))) (by linarith)
        rw [show (u : E) = d + (-l_d) by rw [← hd_split, ← hc, hc1, one_smul]; abel]
        exact D.add_mem hdD (hL_le_D (L.neg_mem l_d.2))
      · let F_u := face u
        obtain ⟨e_F, r_F, hrF, heF⟩ := exists_inner_pos_of_isClosed_salient
          (E := F_u) (D := K₀.comap (F_u.subtype.restrictScalars _))
          (hKc₀.preimage F_u.subtypeL.continuous)
          (fun z hz hzne hneg ↦ hKs₀ (z : V) hz (Subtype.coe_ne_coe.mpr hzne) hneg)
        have heF_ne : e_F ≠ 0 := fun h0 ↦ by
          have h1 := heF ⟨u, hmem_face u⟩ huK₀; rw [h0, inner_zero_left] at h1
          have hu0 : u = 0 := congrArg Subtype.val
            (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 hrF))
          rw [hface_bot u (Finset.filter_true_of_mem fun j _ ↦ by rw [hu0, map_zero]),
            finrank_bot] at heq
          omega
        have hH_pos : 0 < Module.finrank ℝ (ℝ ∙ e_F)ᗮ := by
          have := finrank_orthogonal_singleton heF_ne
          change Module.finrank ℝ (ℝ ∙ e_F)ᗮ + 1 = Module.finrank ℝ (face u) at this; omega
        obtain ⟨w₀, hw₀_ne⟩ :=
          (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := (ℝ ∙ e_F)ᗮ)).mp hH_pos
        have hex_end : ∀ (d_dir : F_u), d_dir ≠ 0 → ⟪e_F, d_dir⟫ = 0 →
            ∃ t : ℝ, 0 < t ∧ u + t • (d_dir : V) ∈ K₀ ∧
              Module.finrank ℝ (face (u + t • (d_dir : V))) ≤ k := by
          intro d_dir hd_ne hd_orth
          obtain ⟨ε, hε_pos, hstep_mem⟩ := hex_step u huK₀ (d_dir : V) d_dir.2 (by omega)
          let S_ray : Set ℝ := {t : ℝ | 0 ≤ t ∧ u + t • (d_dir : V) ∈ K₀}
          have hS_cpt : IsCompact S_ray := by
            refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_Ici.inter
              (hKc₀.preimage (continuous_const.add (continuous_id.smul continuous_const))), ?_⟩
            let uF : F_u := ⟨u, hmem_face u⟩
            have hden : 0 < r_F * ‖d_dir‖ := mul_pos hrF (norm_pos_iff.mpr hd_ne)
            refine isBounded_iff_forall_norm_le.mpr
              ⟨(⟪e_F, uF⟫ + r_F * ‖uF‖) / (r_F * ‖d_dir‖), fun t ⟨ht0, htK⟩ ↦ ?_⟩
            rw [Real.norm_of_nonneg ht0, le_div_iff₀ hden]; have h1 := heF (uF + t • d_dir) htK
            rw [inner_add_right, real_inner_smul_right (x := e_F) (y := d_dir), hd_orth,
              mul_zero, add_zero] at h1
            have h2 : t * ‖d_dir‖ ≤ ‖uF + t • d_dir‖ + ‖uF‖ := by
              calc t * ‖d_dir‖ = ‖t • d_dir‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
                _ = ‖(uF + t • d_dir) - uF‖ := by rw [add_sub_cancel_left]
                _ ≤ ‖uF + t • d_dir‖ + ‖uF‖ := norm_sub_le _ _
            nlinarith [mul_le_mul_of_nonneg_left h2 hrF.le]
          have hε_S : ε ∈ S_ray := ⟨hε_pos.le, hstep_mem ε (abs_of_pos hε_pos).le⟩
          let t : ℝ := sSup S_ray; have ht_mem : t ∈ S_ray := hS_cpt.sSup_mem ⟨ε, hε_S⟩
          have ht_pos : 0 < t := lt_of_lt_of_le hε_pos (le_csSup hS_cpt.bddAbove hε_S)
          have hact_sub : act u ⊆ act (u + t • (d_dir : V)) := fun j hj ↦ by
            have hj_act : j ∈ act u := hj; rw [Finset.mem_filter] at hj ⊢
            have h2 : φ j (d_dir : V) = 0 := LinearMap.mem_ker.mp
              ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp d_dir.2 j) hj_act)
            exact ⟨Finset.mem_univ j, by
              rw [map_add, map_smul, smul_eq_mul, hj.2, h2, mul_zero, add_zero]⟩
          obtain ⟨j₁, hj₁_new, hj₁_old⟩ : ∃ j₁ ∈ act (u + t • (d_dir : V)), j₁ ∉ act u := by
            by_contra hall
            push Not at hall
            have hact_eq : act (u + t • (d_dir : V)) = act u :=
              Finset.Subset.antisymm (fun j hj ↦ hall j hj) hact_sub
            have hface_eq : face (u + t • (d_dir : V)) = face u := by simp [face, hact_eq]
            obtain ⟨δ', hδ'_pos, hstep'⟩ := hex_step (u + t • (d_dir : V)) ht_mem.2 (d_dir : V)
              (hface_eq ▸ d_dir.2) (by rw [hface_eq]; omega)
            have h1 := hstep' δ' (abs_of_pos hδ'_pos).le; rw [add_assoc, ← add_smul] at h1
            have := le_csSup hS_cpt.bddAbove (show t + δ' ∈ S_ray from ⟨by linarith, h1⟩); linarith
          have hfin_lt :
              Module.finrank ℝ (face (u + t • (d_dir : V))) < Module.finrank ℝ (face u) :=
            Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
              (iInf₂_mono' fun j hj ↦ ⟨j, hact_sub hj, le_rfl⟩) fun hface_eq ↦ by
                have h0 : φ j₁ u = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp
                  ((Submodule.mem_iInf _).mp (hface_eq.symm ▸ hmem_face u) j₁) hj₁_new)
                exact hj₁_old (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, h0⟩))
          exact ⟨t, ht_pos, ht_mem.2, by omega⟩
        have horth_w₀ : ⟪e_F, (w₀ : F_u)⟫ = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_right).mp w₀.2
        have hw₀_F : (w₀ : F_u) ≠ 0 := Subtype.coe_ne_coe.mpr hw₀_ne
        obtain ⟨t₁, ht₁_pos, ht₁K, hfin₁⟩ := hex_end (w₀ : F_u) hw₀_F horth_w₀
        obtain ⟨t₂, ht₂_pos, ht₂K, hfin₂⟩ := hex_end (-(w₀ : F_u)) (neg_ne_zero.mpr hw₀_F)
          (by rw [inner_neg_right, horth_w₀, neg_zero])
        let w' : V := ((w₀ : F_u) : V); have hsum_pos : 0 < t₁ + t₂ := by linarith
        have huV : u = (t₂ / (t₁ + t₂)) • (u + t₁ • w') +
            (t₁ / (t₁ + t₂)) • (u + t₂ • (((-(w₀ : F_u) : F_u) : V))) := by
          rw [Submodule.coe_neg]
          have h1 : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by field_simp [hsum_pos.ne']; ring
          have h2 : t₂ / (t₁ + t₂) * t₁ - t₁ / (t₁ + t₂) * t₂ = 0 := by
            field_simp [hsum_pos.ne']; ring
          change u = (t₂ / (t₁ + t₂)) • (u + t₁ • w') + (t₁ / (t₁ + t₂)) • (u + t₂ • (-w'))
          nth_rw 1 [← one_smul ℝ u]
          rw [← h1, ← add_zero ((t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) • u), ← zero_smul ℝ w', ← h2]
          module
        rw [show (u : E) = (t₂ / (t₁ + t₂)) • ((u + t₁ • w' : V) : E) +
            (t₁ / (t₁ + t₂)) • ((u + t₂ • (((-(w₀ : F_u) : F_u) : V)) : V) : E) by
          simpa [Submodule.coe_add, Submodule.coe_smul_of_tower] using congrArg Subtype.val huV]
        exact D.add_mem (D.smul_mem (div_nonneg ht₂_pos.le hsum_pos.le) (ih_k _ ht₁K hfin₁))
          (D.smul_mem (div_nonneg ht₁_pos.le hsum_pos.le) (ih_k _ ht₂K hfin₂))

private theorem eq_closure_of_fg_closure_of_forall_starProjection_two
    {D : PointedCone ℝ E} (hK_fg : (D.closure).FG)
    (hproj : ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsClosed (W.starProjection '' (D : Set E))) : D = D.closure :=
  le_antisymm (fun _ hx ↦ PointedCone.mem_closure.mpr (subset_closure hx))
    (cone_eq_lineal_sup_orthogonal D.closure ▸
      sup_le (lineal_closure_le_of_forall_starProjection_two hK_fg hproj)
        (salient_polyhedral_closure_le_of_forall_starProjection_two hK_fg
          (lineal_closure_le_of_forall_starProjection_two hK_fg hproj) hproj))

end MirkilHelpers

section MirkilInduction

universe u

private theorem fg_of_isClosed_salient_solid_of_ih
    {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (hU : 3 ≤ Module.finrank ℝ U)
    (ih : ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
      Module.finrank ℝ W < Module.finrank ℝ U → ∀ D' : PointedCone ℝ W, IsClosed (D' : Set W) →
        (∀ W₂ : Submodule ℝ W, Module.finrank ℝ W₂ = 2 →
          IsClosed (W₂.starProjection '' (D' : Set W))) → D'.FG)
    {K : PointedCone ℝ U} (hKc : IsClosed (K : Set U))
    (hKs : (K : ConvexCone ℝ U).Salient) (hKspan : Submodule.span ℝ (K : Set U) = ⊤)
    (hproj : ∀ W : Submodule ℝ U, Module.finrank ℝ W = 2 →
      IsClosed (W.starProjection '' (K : Set U))) : K.FG := by
  classical
  obtain ⟨x₀, hx₀K, hx₀ne⟩ : ∃ x ∈ K, x ≠ (0 : U) := by
    by_contra hall
    push Not at hall
    have hfin_le := Submodule.finrank_mono
      (hKspan ▸ Submodule.span_mono (fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx)))
    rw [finrank_top, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot] at hfin_le; omega
  obtain ⟨e₀, r, hr, he₀⟩ := exists_inner_pos_of_isClosed_salient hKc hKs
  have he₀_x₀ : 0 < ⟪e₀, x₀⟫ := lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hx₀ne)) (he₀ x₀ hx₀K)
  let B : Set U := {x ∈ (K : Set U) | ⟪e₀, x⟫ = 1}; let p₀ : U := (⟪e₀, x₀⟫)⁻¹ • x₀
  have hp₀ : p₀ ∈ B := ⟨K.smul_mem (inv_nonneg.mpr he₀_x₀.le) hx₀K, by
    simp [p₀, real_inner_smul_right, inv_mul_cancel₀ he₀_x₀.ne']⟩
  let V₁ : Submodule ℝ U := (ℝ ∙ e₀)ᗮ; let B_V₁ : Set V₁ := {v : V₁ | p₀ + (v : U) ∈ B}
  have hBV₁_cpt : IsCompact B_V₁ := ((Homeomorph.addLeft p₀).isClosedEmbedding.comp
    V₁.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal).isCompact_preimage
    (isCompact_slice_of_isClosed_inner_pos hKc hr he₀)
  have hlocal : ∀ q ∈ B_V₁, ∃ (S : Finset V₁) (ρ : ℝ),
      (S : Set V₁) ⊆ B_V₁ ∧ 0 < ρ ∧ B_V₁ ∩ Metric.ball q ρ ⊆ convexHull ℝ (S : Set V₁) := by
    intro q hq
    let p : U := p₀ + (q : U); let W_p : Submodule ℝ U := (ℝ ∙ p)ᗮ
    have hWp_lt : Module.finrank ℝ W_p < Module.finrank ℝ U := by
      have := finrank_orthogonal_singleton (fun h0 ↦ by have h := hq.2; simp [p, h0] at h : p ≠ 0)
      change Module.finrank ℝ W_p + 1 = Module.finrank ℝ U at this; omega
    let D_p : PointedCone ℝ W_p := (K.map W_p.starProjection.toLinearMap).comap W_p.subtype
    have hDp_proj : ∀ W₂ : Submodule ℝ W_p, Module.finrank ℝ W₂ = 2 →
        IsClosed (W₂.starProjection '' (D_p : Set W_p)) := by
      intro W₂ hW₂
      let W₂' : Submodule ℝ U := W₂.map W_p.subtype
      have hW₂'_proj : ∀ x : U, W₂'.starProjection (W_p.starProjection x) = W₂'.starProjection x :=
        starProjection_starProjection_of_le (by rintro _ ⟨w, _, rfl⟩; exact w.2)
      have himg_eq :
          W₂'.starProjection '' ((K.map W_p.starProjection.toLinearMap : PointedCone ℝ U) : Set U) =
            W₂'.starProjection '' (K : Set U) := by
        ext z
        simp only [Set.mem_image, SetLike.mem_coe, PointedCone.mem_map]
        exact ⟨by rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩; exact ⟨x, hxK, (hW₂'_proj x).symm⟩,
          by rintro ⟨x, hxK, rfl⟩
             exact ⟨W_p.starProjection x, ⟨x, hxK, rfl⟩, hW₂'_proj x⟩⟩
      exact isClosed_starProjection_comap_subtype W_p W₂
        (by rintro _ ⟨x, hxK, rfl⟩
            exact PointedCone.mem_map.mpr ⟨x, hxK,
              (Submodule.starProjection_eq_self_iff.mpr (W_p.starProjection_apply_mem x)).symm⟩)
        (himg_eq ▸ hproj W₂' (by rw [Submodule.finrank_map_subtype_eq]; exact hW₂))
    have hDp_cl_fg : (D_p.closure).FG := ih (W_p : Type u) hWp_lt D_p.closure
      (by rw [PointedCone.coe_closure]; exact isClosed_closure)
      fun W₂ hW₂ ↦ starProjection_closure_eq D_p (hDp_proj W₂ hW₂) ▸ hDp_proj W₂ hW₂
    have hDp_fg : D_p.FG := by
      rwa [eq_closure_of_fg_closure_of_forall_starProjection_two hDp_cl_fg hDp_proj]
    exact ball_inter_subset_convexHull_of_radialCone_fg hq
      (radialCone_fg_of_starProjection_fg hr he₀ hp₀.2 q hDp_fg)
  choose S_of ρ_of hSB_of hρ_pos hball_of using fun q : B_V₁ ↦ hlocal q.1 q.2
  obtain ⟨I, hI_cov⟩ := hBV₁_cpt.elim_finite_subcover (fun q : B_V₁ ↦ Metric.ball q.1 (ρ_of q))
    (fun _ ↦ Metric.isOpen_ball)
    fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hρ_pos ⟨v, hv⟩)⟩
  let S_all : Finset V₁ := I.biUnion S_of
  have hBV₁_hull : B_V₁ ⊆ convexHull ℝ (S_all : Set V₁) := fun v hv ↦ by
    obtain ⟨q, hqI, hv_ball⟩ := Set.mem_iUnion₂.mp (hI_cov hv)
    exact convexHull_mono (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, hqI, hw⟩))
      (hball_of q ⟨hv, hv_ball⟩)
  refine ⟨S_all.image fun v : V₁ ↦ p₀ + (v : U), le_antisymm ?_ ?_⟩
  · rw [Finset.coe_image, Submodule.span_le]
    rintro _ ⟨v, hvS, rfl⟩
    obtain ⟨q, _, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hvS); exact (hSB_of q hv).1
  · intro x hxK
    by_cases hx0 : x = 0
    · exact hx0 ▸ zero_mem _
    · have hpos : 0 < ⟪e₀, x⟫ := lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hx0)) (he₀ x hxK)
      let b : U := (⟪e₀, x⟫)⁻¹ • x
      have hbB : b ∈ B := ⟨K.smul_mem (inv_nonneg.mpr hpos.le) hxK, by
        simp [b, real_inner_smul_right, inv_mul_cancel₀ hpos.ne']⟩
      have hbv_V₁ : b - p₀ ∈ V₁ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          hbB.2, hp₀.2, sub_self]
      obtain ⟨ι, _, w, z, hw_nn, hw_sum, hzS, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp
        (hBV₁_hull (show (⟨b - p₀, hbv_V₁⟩ : V₁) ∈ B_V₁ by
          change p₀ + (b - p₀) ∈ B; simpa using hbB))
      have hx_eq : x = ∑ i : ι, (⟪e₀, x⟫ * w i) • (p₀ + (z i : U)) := by
        have hb_comb : b = ∑ i : ι, w i • (p₀ + (z i : U)) := by
          rw [show b = p₀ + ((⟨b - p₀, hbv_V₁⟩ : V₁) : U) by change b = p₀ + (b - p₀); abel,
            ← hcomb]
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_add,
            Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum, one_smul]
        nth_rw 1 [show x = ⟪e₀, x⟫ • b by simp [b, smul_smul, mul_inv_cancel₀ hpos.ne']]
        rw [hb_comb, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
      rw [hx_eq]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _
        (⟨⟪e₀, x⟫ * w i, mul_nonneg hpos.le (hw_nn i)⟩ : Nonneg ℝ)
        (Submodule.subset_span (Finset.mem_image_of_mem _ (hzS i)))

private theorem fg_of_isClosed_salient_of_ih
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ih : ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
      Module.finrank ℝ W < Module.finrank ℝ V → ∀ D' : PointedCone ℝ W, IsClosed (D' : Set W) →
        (∀ W₂ : Submodule ℝ W, Module.finrank ℝ W₂ = 2 →
          IsClosed (W₂.starProjection '' (D' : Set W))) → D'.FG)
    {K₀ : PointedCone ℝ V} (hKc₀ : IsClosed (K₀ : Set V))
    (hKs₀ : (K₀ : ConvexCone ℝ V).Salient)
    (hproj₀ : ∀ W_V : Submodule ℝ V, Module.finrank ℝ W_V = 2 →
      IsClosed (W_V.starProjection '' (K₀ : Set V))) : K₀.FG := by
  classical
  let U : Submodule ℝ V := Submodule.span ℝ (K₀ : Set V)
  let K_U : PointedCone ℝ U := K₀.comap U.subtype; have hKU_fg : K_U.FG := by
    rcases le_or_gt (Module.finrank ℝ U) 2 with hle2 | hgt2
    · exact fg_of_isClosed_finrank_le_two hle2 (hKc₀.preimage U.subtypeL.continuous)
    · have hKspanU : Submodule.span ℝ (K_U : Set U) = ⊤ := by
        rw [eq_top_iff]; intro u _; have huU : (u : V) ∈ Submodule.span ℝ (K₀ : Set V) := u.2
        rw [Submodule.mem_span_iff_exists_finset_subset] at huU
        obtain ⟨f, s, hsK, _, hf_sum⟩ := huU
        rw [show u = ∑ x ∈ s.attach, f x.1 • (⟨x.1, Submodule.subset_span (hsK x.2)⟩ : U) from
          Subtype.ext (by
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
            rw [Finset.sum_attach (s := s) (f := fun x ↦ f x • x)]; exact hf_sum.symm)]
        exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hsK x.2))
      have hprojU : ∀ W_U : Submodule ℝ U, Module.finrank ℝ W_U = 2 →
          IsClosed (W_U.starProjection '' (K_U : Set U)) := fun W_U hWU ↦
        isClosed_starProjection_comap_subtype U W_U
          (fun v hvK ↦ by
            rw [U.starProjection_eq_self_iff.mpr (Submodule.subset_span hvK)]; exact hvK)
          (hproj₀ (W_U.map U.subtype) (by rw [Submodule.finrank_map_subtype_eq]; exact hWU))
      exact fg_of_isClosed_salient_solid_of_ih hgt2
        (fun W' _ _ _ hW' D' hDc' hD' ↦
          ih W' (lt_of_lt_of_le hW' (Submodule.finrank_le U)) D' hDc' hD')
        (hKc₀.preimage U.subtypeL.continuous)
        (fun u hu hune hneg ↦ False.elim (hKs₀ (u : V) hu (Subtype.coe_ne_coe.mpr hune) hneg))
        hKspanU hprojU
  have hK₀_eq : K₀ = K_U.map (U.subtype.restrictScalars _) := le_antisymm
    (fun v hv ↦ PointedCone.mem_map.mpr ⟨(⟨v, Submodule.subset_span hv⟩ : U), hv, rfl⟩)
    (by rintro _ ⟨u, hu, rfl⟩; exact hu)
  rw [hK₀_eq]; exact Submodule.FG.map (U.subtype.restrictScalars _) hKU_fg

private theorem fg_of_isClosed_forall_starProjection_two
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : PointedCone ℝ E} (hKc : IsClosed (K : Set E))
    (hproj : ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsClosed (W.starProjection '' (K : Set E))) : K.FG := by
  suffices h : ∀ (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = n → ∀ (K : PointedCone ℝ E),
      IsClosed (K : Set E) → (∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
        IsClosed (W.starProjection '' (K : Set E))) → K.FG from h _ E rfl K hKc hproj
  intro n
  refine Nat.strongRecOn n fun n ih E _ _ _ hn K hKc hproj ↦ ?_
  have hK₀_fg : (K.comap K.linealᗮ.subtype).FG := fg_of_isClosed_salient_of_ih
    (fun W' _ _ _ hW' D' hDc' hD' ↦
      ih (Module.finrank ℝ W') (lt_of_lt_of_le hW' ((Submodule.finrank_le _).trans hn.le))
        W' rfl D' hDc' hD')
    (hKc.preimage K.linealᗮ.subtypeL.continuous) (salient_comap_lineal_orthogonal K)
    fun W_V hWV ↦ isClosed_starProjection_comap_subtype K.linealᗮ W_V
      (fun _ hxK ↦ orthogonal_starProjection_mem_of_lineal K hxK)
      (hproj (W_V.map K.linealᗮ.subtype) (by rw [Submodule.finrank_map_subtype_eq]; exact hWV))
  rw [cone_eq_lineal_sup_orthogonal K]; exact (fg_submodule_cone K.lineal).sup
    (Submodule.FG.map (K.linealᗮ.subtype.restrictScalars _) hK₀_fg)

end MirkilInduction

section MirkilTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal projection of a finitely generated pointed convex cone in a finite-dimensional
real inner product space onto any linear subspace is closed. -/
theorem fg_isClosed_starProjection
    {D : PointedCone ℝ E} (hD : D.FG) (W : Submodule ℝ E) :
    IsClosed (W.starProjection '' (D : Set E)) :=
  (hasNoFlatAsymptotes_iff_forall_isClosed_starProjection _).mp (fg_hasNoFlatAsymptotes hD) W

/-- **Mirkil's Polyhedral Cone Theorem:** in a finite-dimensional real inner product space, if a
pointed convex cone has closed orthogonal projections onto every $2$-dimensional linear subspace,
then it is finitely generated. -/
theorem fg_of_forall_isClosed_starProjection_two
    {D : PointedCone ℝ E}
    (hproj : ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsClosed (W.starProjection '' (D : Set E))) : D.FG := by
  have hK_fg : (D.closure).FG := fg_of_isClosed_forall_starProjection_two
    (by rw [PointedCone.coe_closure]; exact isClosed_closure)
    fun W hW ↦ starProjection_closure_eq D (hproj W hW) ▸ hproj W hW
  rwa [eq_closure_of_fg_closure_of_forall_starProjection_two hK_fg hproj]

/-- **Mirkil's Polyhedral Cone Theorem (polyhedral carrier form):** in a finite-dimensional real
inner product space, if a pointed convex cone has closed orthogonal projections onto every
$2$-dimensional linear subspace, then its carrier is a convex polyhedron. -/
theorem isConvexPolyhedron_of_forall_isClosed_starProjection_two
    {D : PointedCone ℝ E}
    (hproj : ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsClosed (W.starProjection '' (D : Set E))) :
    TauCeti.IsConvexPolyhedron (D : Set E) :=
  fg_isConvexPolyhedron (fg_of_forall_isClosed_starProjection_two hproj)

/-- **Mirkil's Polyhedral Cone Theorem (iff form):** in a finite-dimensional real inner product
space, a pointed convex cone is finitely generated if and only if its orthogonal projection onto
every $2$-dimensional linear subspace is closed. -/
theorem fg_iff_forall_isClosed_starProjection_two (D : PointedCone ℝ E) :
    D.FG ↔ ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
      IsClosed (W.starProjection '' (D : Set E)) :=
  ⟨fun hD W _ ↦ fg_isClosed_starProjection hD W, fg_of_forall_isClosed_starProjection_two⟩

/-- **Mirkil's Polyhedral Cone Theorem (polyhedral iff form):** in a finite-dimensional real inner
product space, a pointed convex cone has a convex polyhedron carrier if and only if its orthogonal
projection onto every $2$-dimensional linear subspace is closed. -/
theorem isConvexPolyhedron_iff_forall_isClosed_starProjection_two (D : PointedCone ℝ E) :
    TauCeti.IsConvexPolyhedron (D : Set E) ↔ ∀ W : Submodule ℝ E, Module.finrank ℝ W = 2 →
        IsClosed (W.starProjection '' (D : Set E)) :=
  (fg_iff_isConvexPolyhedron D).symm.trans (fg_iff_forall_isClosed_starProjection_two D)

/-- **Codimension-2 characterization of polyhedral cones:** in a finite-dimensional real inner
product space $E$, for any pointed convex cone $D \subseteq E$, the following four statements are
equivalent:
1. $D$ is a convex polyhedron;
2. $C + D$ is a convex polyhedron for every convex polyhedron $C \subseteq E$;
3. $L + D$ is closed for every linear subspace $L \subseteq E$ of codimension $2$;
4. $D$ has no codimension-$2$ flat asymptotes. -/
theorem isConvexPolyhedron_tfae_codim_two (D : PointedCone ℝ E) :
    [ TauCeti.IsConvexPolyhedron (D : Set E),
      ∀ C : Set E, TauCeti.IsConvexPolyhedron C → TauCeti.IsConvexPolyhedron (C + (D : Set E)),
      ∀ L : Submodule ℝ E, Module.finrank ℝ L + 2 = Module.finrank ℝ E →
        IsClosed ((L : Set E) + (D : Set E)),
      ∀ (x : E) (L : Submodule ℝ E), Module.finrank ℝ L + 2 = Module.finrank ℝ E →
        ¬ IsFlatAsymptote (AffineSubspace.mk' x L) (D : Set E)
    ].TFAE := by
  tfae_have 1 → 2 := fun hD C hC ↦ isConvexPolyhedron_minkowskiAdd hC hD
  tfae_have 2 → 3 := fun h2 L _ ↦ (h2 (L : Set E) (isConvexPolyhedron_submodule L)).isClosed
  tfae_have 3 → 4 := by
    intro h3 x L hL
    have hcl : IsClosed ((D : Set E) + (L : Set E)) := add_comm (L : Set E) _ ▸ h3 L hL
    exact (forall_not_isFlatAsymptote_mk'_iff_isClosed_starProjection _ _).mpr
      ((isClosed_starProjection_iff_isClosed_add_submodule _ _).mpr hcl) x
  tfae_have 4 → 1 := by
    intro h4
    refine isConvexPolyhedron_of_forall_isClosed_starProjection_two fun W hW ↦ ?_
    have horth := Submodule.finrank_add_finrank_orthogonal W; rw [hW] at horth
    change 2 + Module.finrank ℝ Wᗮ = Module.finrank ℝ E at horth
    rw [W.orthogonal_orthogonal.symm]
    exact (forall_not_isFlatAsymptote_mk'_iff_isClosed_starProjection _ _).mp
      fun x ↦ h4 x Wᗮ (by omega)
  tfae_finish

end MirkilTheorems

/-! ### 3. Spatial positive and sharpness witnesses in `EuclideanSpace ℝ (Fin 3)` -/

/-- The nonnegative octant in $\mathbb{R}^3$, generated by the three standard basis vectors. -/
@[expose] noncomputable def euclideanThreeOctant : PointedCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  PointedCone.hull ℝ (Set.range fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `PaperLib.Geometry.Convex.euclideanThreeOctant`. -/
theorem euclideanThreeOctant_def :
    euclideanThreeOctant =
      PointedCone.hull ℝ (Set.range fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)) := rfl

/-- Coordinatewise characterization of membership in
`PaperLib.Geometry.Convex.euclideanThreeOctant`. -/
@[grind =]
theorem mem_euclideanThreeOctant_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ euclideanThreeOctant ↔ ∀ i : Fin 3, 0 ≤ x.ofLp i := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [euclideanThreeOctant_def] at hx
    refine Submodule.span_induction ?_ (fun _ ↦ by simp)
      (fun u v _ _ hu hv i ↦ add_nonneg (hu i) (hv i))
      (fun c u _ hu i ↦ mul_nonneg c.2 (hu i)) hx
    rintro _ ⟨i, rfl⟩ j
    by_cases hij : j = i <;> simp [hij]
  · have hdecomp : x = ∑ i : Fin 3,
        (⟨x.ofLp i, hx i⟩ : Nonneg ℝ) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hdecomp, euclideanThreeOctant_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The nonnegative octant in $\mathbb{R}^3$ is finitely generated. -/
theorem fg_euclideanThreeOctant : euclideanThreeOctant.FG :=
  ⟨Finset.univ.image fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, euclideanThreeOctant_def]⟩

/-- The nonnegative octant in $\mathbb{R}^3$ is a convex polyhedron. -/
theorem isConvexPolyhedron_euclideanThreeOctant :
    TauCeti.IsConvexPolyhedron (euclideanThreeOctant : Set (EuclideanSpace ℝ (Fin 3))) :=
  fg_isConvexPolyhedron fg_euclideanThreeOctant

/-- The nonnegative octant in $\mathbb{R}^3$ has no flat asymptotes. -/
theorem hasNoFlatAsymptotes_euclideanThreeOctant :
    HasNoFlatAsymptotes (euclideanThreeOctant : Set (EuclideanSpace ℝ (Fin 3))) :=
  fg_hasNoFlatAsymptotes fg_euclideanThreeOctant

/-- Every orthogonal projection of the nonnegative octant in $\mathbb{R}^3$ onto any linear
subspace $W \subseteq \mathbb{R}^3$ is closed. -/
theorem isClosed_starProjection_euclideanThreeOctant
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsClosed (W.starProjection '' (euclideanThreeOctant : Set (EuclideanSpace ℝ (Fin 3)))) :=
  (hasNoFlatAsymptotes_iff_forall_isClosed_starProjection _).mp
    hasNoFlatAsymptotes_euclideanThreeOctant W

/-- The $3$-dimensional Lorentz (ice-cream) cone
$\{(x_0, x_1, x_2) \in \mathbb{R}^3 \mid \sqrt{x_0^2 + x_1^2} \le x_2\}$. -/
@[expose] noncomputable def lorentzIceCreamCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  PointedCone.ofConeComb
    {x : EuclideanSpace ℝ (Fin 3) | Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ x.ofLp 2}
    ⟨0, by simp⟩
    (fun x hx y hy a ha b hb ↦ by
      simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      obtain ⟨hx2, hxsq⟩ := Real.sqrt_le_iff.mp hx; obtain ⟨hy2, hysq⟩ := Real.sqrt_le_iff.mp hy
      have hcs : x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 ≤ x.ofLp 2 * y.ofLp 2 := by
        have h1 : (x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1) ^ 2 ≤
            (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) := by
          nlinarith [sq_nonneg (x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0)]
        have h2 : (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) ≤
            (x.ofLp 2 * y.ofLp 2) ^ 2 := by
          nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1),
            sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
        nlinarith [mul_nonneg hx2 hy2]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb])

/-- Definitional unfolding of `PaperLib.Geometry.Convex.lorentzIceCreamCone`. -/
theorem lorentzIceCreamCone_def :
    (lorentzIceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) =
      {x : EuclideanSpace ℝ (Fin 3) | Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ x.ofLp 2} := rfl

/-- Membership characterization for `PaperLib.Geometry.Convex.lorentzIceCreamCone`. -/
@[simp, grind =]
theorem mem_lorentzIceCreamCone_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ lorentzIceCreamCone ↔ Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ x.ofLp 2 := Iff.rfl

/-- The $3$-dimensional Lorentz ice-cream cone is closed in $\mathbb{R}^3$. -/
theorem isClosed_lorentzIceCreamCone :
    IsClosed (lorentzIceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) :=
  isClosed_le (Real.continuous_sqrt.comp (((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2)))
    (EuclideanSpace.proj (2 : Fin 3)).continuous

/-- The $3$-dimensional Lorentz ice-cream cone is salient (contains no non-trivial line). -/
theorem salient_lorentzIceCreamCone :
    (lorentzIceCreamCone : ConvexCone ℝ (EuclideanSpace ℝ (Fin 3))).Salient := by
  intro x hx hxne hneg
  rw [PointedCone.mem_toConvexCone, mem_lorentzIceCreamCone_iff] at hx hneg
  simp only [WithLp.ofLp_neg, Pi.neg_apply, neg_sq] at hneg
  obtain ⟨hx2_nn, hxsq⟩ := Real.sqrt_le_iff.mp hx; obtain ⟨hx2_np, _⟩ := Real.sqrt_le_iff.mp hneg
  have hx2 : x.ofLp 2 = 0 := by linarith
  have hx0 : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  apply hxne
  ext i
  fin_cases i <;> simp [hx0, hx1, hx2]

/-- The $1$-dimensional affine line $\{t e_0 + e_1 + t e_2 \mid t \in \mathbb{R}\}$ is a flat
asymptote of the $3$-dimensional Lorentz ice-cream cone. -/
theorem isFlatAsymptote_lorentzIceCreamCone :
    IsFlatAsymptote
      (AffineSubspace.mk' (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)}))
      (lorentzIceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let M : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    AffineSubspace.mk' e₁ (Submodule.span ℝ {e₀ + e₂})
  rw [isFlatAsymptote_def]
  refine ⟨⟨e₁, AffineSubspace.self_mem_mk' _ _⟩, Set.disjoint_left.mpr fun y hyC hyM ↦ ?_,
    fun ε hε ↦ ?_⟩
  · rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hyM
    obtain ⟨t, ht⟩ := hyM; have hy_eq : y = t • (e₀ + e₂) + e₁ := eq_add_of_sub_eq ht.symm
    rw [SetLike.mem_coe, mem_lorentzIceCreamCone_iff,
      show y.ofLp 0 = t by simp [hy_eq, e₀, e₁, e₂],
      show y.ofLp 1 = 1 by simp [hy_eq, e₀, e₁, e₂],
      show y.ofLp 2 = t by simp [hy_eq, e₀, e₁, e₂], Real.sqrt_le_iff] at hyC
    nlinarith
  · let t : ℝ := max 1 (1 / ε)
    have ht1 : 1 ≤ t := le_max_left 1 (1 / ε)
    have _ht_pos : 0 < t := by linarith
    let x : EuclideanSpace ℝ (Fin 3) := t • e₀ + e₁ + Real.sqrt (t ^ 2 + 1) • e₂
    let y : EuclideanSpace ℝ (Fin 3) := t • (e₀ + e₂) +ᵥ e₁
    have hxC : x ∈ (lorentzIceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [SetLike.mem_coe, mem_lorentzIceCreamCone_iff,
        show x.ofLp 0 = t by simp [x, e₀, e₁, e₂], show x.ofLp 1 = 1 by simp [x, e₀, e₁, e₂],
        show x.ofLp 2 = Real.sqrt (t ^ 2 + 1) by simp [x, e₀, e₁, e₂]]
      ring_nf; exact le_rfl
    have hyM : y ∈ (M : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vadd_vsub]
      exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
    refine ⟨x, hxC, y, hyM, ?_⟩
    have hdiff : x - y = (Real.sqrt (t ^ 2 + 1) - t) • e₂ := by
      ext i
      fin_cases i <;> simp [x, y, e₀, e₁, e₂, vadd_eq_add]
    have hsqrt_gt : t < Real.sqrt (t ^ 2 + 1) := by rw [Real.lt_sqrt (by positivity)]; linarith
    have hprod : (Real.sqrt (t ^ 2 + 1) - t) * (Real.sqrt (t ^ 2 + 1) + t) = 1 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + 1); nlinarith
    have hsum_gt : 1 / ε < Real.sqrt (t ^ 2 + 1) + t := by
      have : 1 / ε ≤ t := le_max_right 1 (1 / ε); linarith
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hsqrt_gt.le),
      show ‖e₂‖ = 1 by simp [e₂], mul_one, eq_one_div_of_mul_eq_one_left hprod]
    exact (one_div_lt_one_div_of_lt (div_pos one_pos hε) hsum_gt).trans_eq (one_div_one_div ε)

/-- The $2$-dimensional plane $(e_0 + e_2)^\perp \subseteq \mathbb{R}^3$ onto which the
Lorentz ice-cream cone has a non-closed orthogonal projection. -/
@[expose] noncomputable def lorentzIceCreamShadowPlane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (Submodule.span ℝ (Set.singleton (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))ᗮ

/-- Definitional unfolding of `PaperLib.Geometry.Convex.lorentzIceCreamShadowPlane`. -/
theorem lorentzIceCreamShadowPlane_def :
    lorentzIceCreamShadowPlane = (Submodule.span ℝ (Set.singleton
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))ᗮ := rfl

/-- `PaperLib.Geometry.Convex.lorentzIceCreamShadowPlane` has dimension $2$. -/
theorem finrank_lorentzIceCreamShadowPlane :
    Module.finrank ℝ lorentzIceCreamShadowPlane = 2 := by
  let v : EuclideanSpace ℝ (Fin 3) :=
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have := finrank_orthogonal_singleton (fun h0 ↦ by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0) h0; simp [v] at h : v ≠ 0)
  rw [finrank_euclideanSpace_fin] at this
  rw [lorentzIceCreamShadowPlane_def]
  change Module.finrank ℝ (Submodule.span ℝ {v})ᗮ = 2; omega

/-- The orthogonal projection of `PaperLib.Geometry.Convex.lorentzIceCreamCone` onto the
$2$-dimensional plane `PaperLib.Geometry.Convex.lorentzIceCreamShadowPlane` is not closed. -/
theorem not_isClosed_starProjection_lorentzIceCreamCone :
    ¬ IsClosed (lorentzIceCreamShadowPlane.starProjection ''
      (lorentzIceCreamCone : Set (EuclideanSpace ℝ (Fin 3)))) := fun hclosed ↦
  (forall_not_isFlatAsymptote_mk'_iff_isClosed_starProjection
    (lorentzIceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) _).mpr hclosed
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) isFlatAsymptote_lorentzIceCreamCone

/-- The $3$-dimensional Lorentz ice-cream cone is not finitely generated. -/
theorem not_fg_lorentzIceCreamCone : ¬ lorentzIceCreamCone.FG := fun hfg ↦
  not_isClosed_starProjection_lorentzIceCreamCone
    (fg_isClosed_starProjection hfg lorentzIceCreamShadowPlane)

/-- The $3$-dimensional Lorentz ice-cream cone is not a convex polyhedron. -/
theorem not_isConvexPolyhedron_lorentzIceCreamCone :
    ¬ TauCeti.IsConvexPolyhedron (lorentzIceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) :=
  fun hpoly ↦ not_fg_lorentzIceCreamCone (fg_of_isConvexPolyhedron hpoly)

end PaperLib.Geometry.Convex
