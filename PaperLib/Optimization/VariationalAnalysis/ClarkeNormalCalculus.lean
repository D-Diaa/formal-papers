module

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Analysis.Variational.Ekeland

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Clarke Normal Cone and Subdifferential Calculus in Hilbert Spaces

This module develops Hilbert-space nonsmooth calculus rules for Clarke generalized gradients,
tangent cones, and normal cones:

1. **Finite linear combinations and pointwise maxima**:
   `VariationalAnalysis.clarkeGradSubdiff_sum_smul_subset` and the active-index convex-hull rule
   `VariationalAnalysis.clarkeGradSubdiff_finset_sup'_subset` for finite pointwise maxima of
   locally Lipschitz functions in finite dimensions.
2. **Tangent and normal cone operations and interiors**:
   positive homogeneity, additivity, and convexity of `clarkeTangentCone` and `clarkeNormalCone`,
   zero membership, and interior triviality (`clarkeTangentCone_eq_univ_of_mem_nhds`,
   `clarkeNormalCone_eq_singleton_zero_of_mem_nhds`).
3. **Distance function subdifferential inclusion**:
   `VariationalAnalysis.clarkeGradSubdiff_infDist_subset_clarkeNormalCone` in proper inner product
   spaces.
4. **Sublevel normal cone inclusion**:
   `VariationalAnalysis.clarkeNormalCone_sublevel_subset` for sublevel sets `{y | g y ≤ 0}` under
   local Lipschitzness and the nondegeneracy condition `0 ∉ clarkeGradSubdiff g x`.
5. **Clarke normal cone intersection rule**:
   `VariationalAnalysis.clarkeNormalCone_inter_subset` for closed sets in finite-dimensional inner
   product spaces under the constraint qualification `(-clarkeNormalCone S₁ x) ∩ clarkeNormalCone
   S₂ x ⊆ {0}`, proved via Baire category and Ekeland's variational principle.
6. **Non-vacuity witnesses**: concrete witnesses on `EuclideanSpace ℝ (Fin 2)` for the pointwise
   maximum rule, the sublevel normal cone inclusion, and the intersection rule.

## Main declarations

- `VariationalAnalysis.clarkeGradSubdiff_sum_smul_subset`,
  `VariationalAnalysis.clarkeGradSubdiff_finset_sup'_subset`.
- `VariationalAnalysis.smul_mem_clarkeTangentCone`,
  `VariationalAnalysis.add_mem_clarkeTangentCone`,
  `VariationalAnalysis.convex_clarkeTangentCone`,
  `VariationalAnalysis.zero_mem_clarkeNormalCone_iff`,
  `VariationalAnalysis.smul_mem_clarkeNormalCone`,
  `VariationalAnalysis.add_mem_clarkeNormalCone`,
  `VariationalAnalysis.clarkeTangentCone_eq_univ_of_mem_nhds`,
  `VariationalAnalysis.clarkeNormalCone_eq_singleton_zero_of_mem_nhds`.
- `VariationalAnalysis.clarkeGradSubdiff_infDist_subset_clarkeNormalCone`.
- `VariationalAnalysis.clarkeNormalCone_sublevel_subset`.
- `VariationalAnalysis.clarkeNormalCone_inter_subset`.
- `VariationalAnalysis.exists_nontrivial_clarkeGradSubdiff_finset_sup'`,
  `VariationalAnalysis.exists_nontrivial_clarkeNormalCone_sublevel`,
  `VariationalAnalysis.exists_nontrivial_clarkeNormalCone_inter`.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

private lemma toDual_symm_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] ℝ) (z : H) :
    L z = ⟪z, (InnerProductSpace.toDual ℝ H).symm L⟫_ℝ := by
  rw [real_inner_comm]
  change L z = innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm L) z
  have h1 : innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm L) = L := by
    change InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm L) = L
    exact LinearIsometryEquiv.apply_symm_apply _ L
  rw [h1]

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma isLocallyLipschitzAt_smul {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) (c : ℝ) :
    IsLocallyLipschitzAt (c • f) x := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, by positivity, U, hU, fun y hy z hz ↦ ?_⟩
  change |c * f y - c * f z| ≤ |c| * K * ‖y - z‖
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)

private lemma isLocallyLipschitzAt_finset_sum {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) (g : ι → E → ℝ) {x : E}
    (hg : ∀ i ∈ s, IsLocallyLipschitzAt (g i) x) :
    IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, Set.univ, univ_mem, fun y _ z _ ↦ by simp⟩
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have heq : (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [heq]; exact h1.add h2

private lemma isLocallyLipschitzAt_finset_sup' {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → E → ℝ) {x : E}
    (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x) :
    IsLocallyLipschitzAt (fun y ↦ s.sup' hs (fun i ↦ f i y)) x := by
  classical
  choose K hK0 U hU hlip using fun i (hi : i ∈ s) ↦ hf i hi
  let Kmax : ℝ := s.sup' hs fun i ↦ if hi : i ∈ s then K i hi else 0
  have hKmax0 : 0 ≤ Kmax := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact (hK0 i₀ hi₀).trans ((by simp [hi₀] : K i₀ hi₀ ≤ _).trans (Finset.le_sup' _ hi₀))
  refine ⟨Kmax, hKmax0, ⋂ i ∈ s, ⋂ (hi : i ∈ s), U i hi, ?_, fun y hy z hz ↦ ?_⟩
  · rw [Filter.biInter_finset_mem]; intro i hi
    exact Filter.iInter_mem.2 fun hi' ↦ hU i hi'
  · have hy_i : ∀ i (hi : i ∈ s), y ∈ U i hi := fun i hi ↦ by
      have h1 := Set.mem_iInter₂.1 hy i hi
      rw [Set.mem_iInter] at h1; exact h1 hi
    have hz_i : ∀ i (hi : i ∈ s), z ∈ U i hi := fun i hi ↦ by
      have h1 := Set.mem_iInter₂.1 hz i hi
      rw [Set.mem_iInter] at h1; exact h1 hi
    have hstep : ∀ u v, (∀ i (hi : i ∈ s), u ∈ U i hi) → (∀ i (hi : i ∈ s), v ∈ U i hi) →
        s.sup' hs (fun i ↦ f i u) - s.sup' hs (fun i ↦ f i v) ≤ Kmax * ‖u - v‖ := by
      intro u v hu hv
      rw [sub_le_iff_le_add, Finset.sup'_le_iff]; intro i hi
      have hKi : K i hi ≤ Kmax :=
        (by simp [hi] : K i hi ≤ _).trans (Finset.le_sup' _ hi)
      have hdiff : f i u - f i v ≤ Kmax * ‖u - v‖ :=
        (le_abs_self _).trans ((hlip i hi u (hu i hi) v (hv i hi)).trans
          (mul_le_mul_of_nonneg_right hKi (norm_nonneg _)))
      have hle : f i v ≤ s.sup' hs (fun j ↦ f j v) := Finset.le_sup' (fun j ↦ f j v) hi
      linarith
    exact abs_sub_le_iff.2 ⟨hstep y z hy_i hz_i, by rw [norm_sub_rev]; exact hstep z y hz_i hy_i⟩

/-! ### Finite Linear Combinations and Pointwise Maxima -/

section LinearAndMaxCalculus

/-- Finite linear combination rule for Hilbert-space Clarke generalized gradients: for locally
Lipschitz functions `f i` at `x`, `clarkeGradSubdiff (fun y ↦ ∑ i ∈ s, c i * f i y) x ⊆
∑ i ∈ s, c i • clarkeGradSubdiff (f i) x`. -/
theorem clarkeGradSubdiff_sum_smul_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → H → ℝ) {x : H} (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x) :
    clarkeGradSubdiff (fun y ↦ ∑ i ∈ s, c i * f i y) x ⊆
      ∑ i ∈ s, c i • clarkeGradSubdiff (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun y : H ↦ ∑ i ∈ (∅ : Finset ι), c i * f i y) = 0 := by ext y; simp
    rw [heq, clarkeGradSubdiff_zero, Finset.sum_empty]
    exact subset_rfl
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y ↦ ∑ i ∈ insert a s, c i * f i y) =
        (c a • f a) + fun y ↦ ∑ i ∈ s, c i * f i y := by
      ext y; simp [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq, Finset.sum_insert ha]
    have hsum_lip : IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s, c i * f i y) x :=
      isLocallyLipschitzAt_finset_sum s (fun i y ↦ c i * f i y) fun i hi ↦
        isLocallyLipschitzAt_smul (hfs i hi) (c i)
    refine (clarkeGradSubdiff_add_subset (isLocallyLipschitzAt_smul hfa (c a)) hsum_lip).trans ?_
    rw [clarkeGradSubdiff_smul hfa (c a)]
    exact Set.add_subset_add_left (ih hfs)

/-- Finite pointwise maximum rule for Hilbert-space Clarke generalized gradients: for a nonempty
finite family of locally Lipschitz functions `f i` at `x` in a finite-dimensional inner product
space, `clarkeGradSubdiff (fun y ↦ s.sup' hs (fun i ↦ f i y)) x` is contained in the convex hull
of the union of `clarkeGradSubdiff (f i) x` over the active indices `i ∈ s` attaining the maximum
at `x`. -/
theorem clarkeGradSubdiff_finset_sup'_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → H → ℝ) {x : H} (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x) :
    clarkeGradSubdiff (fun y ↦ s.sup' hs (fun i ↦ f i y)) x ⊆
      convexHull ℝ (⋃ i ∈ s.filter (fun i ↦ f i x = s.sup' hs (fun j ↦ f j x)),
        clarkeGradSubdiff (f i) x) := by
  classical
  let φ : H → ℝ := fun y ↦ s.sup' hs (fun i ↦ f i y)
  let I : Finset ι := s.filter (fun i ↦ f i x = φ x)
  let C : Set H := convexHull ℝ (⋃ i ∈ I, clarkeGradSubdiff (f i) x)
  have hφ_lip : IsLocallyLipschitzAt φ x := isLocallyLipschitzAt_finset_sup' hs f hf
  obtain ⟨Kφ, hKφ⟩ := hφ_lip
  have hI_ne : I.Nonempty := by
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ f i x)
    exact ⟨i₀, Finset.mem_filter.2 ⟨hi₀, heq.symm⟩⟩
  have hU_compact : IsCompact (⋃ i ∈ I, clarkeGradSubdiff (f i) x) :=
    I.isCompact_biUnion fun i hi ↦
      (hf i (Finset.mem_of_mem_filter i hi)).choose_spec.isCompact_clarkeGradSubdiff
  have hC_compact : IsCompact C := hU_compact.convexHull
  have hC_closed : IsClosed C := hC_compact.isClosed
  have hC_conv : Convex ℝ C := convex_convexHull ℝ _
  have hC_ne : C.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hI_ne
    obtain ⟨g₀, hg₀⟩ := (hf i₀ (Finset.mem_of_mem_filter i₀ hi₀)).nonempty_clarkeGradSubdiff
    exact ⟨g₀, subset_convexHull ℝ _ (Set.mem_biUnion hi₀ hg₀)⟩
  have hdir_bound : ∀ v : H,
      (clarkeDirDeriv φ x v).toReal ≤ sSup ((fun g : H ↦ ⟪g, v⟫_ℝ) '' C) := by
    intro v
    set M : ℝ := sSup ((fun g : H ↦ ⟪g, v⟫_ℝ) '' C)
    have hM_bdd : BddAbove ((fun g : H ↦ ⟪g, v⟫_ℝ) '' C) :=
      (hC_compact.image (continuous_id.inner continuous_const)).bddAbove
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hact : ∀ i ∈ I, ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        f i (p.1 + p.2 • v) - f i p.1 ≤ (M + ε) * p.2 := by
      intro i hi
      obtain ⟨Ki, hKi⟩ := hf i (Finset.mem_of_mem_filter i hi)
      obtain ⟨gi, hgi, hgi_eq⟩ := hKi.exists_mem_clarkeGradSubdiff_inner_eq v
      have hgi_le : ⟪gi, v⟫_ℝ ≤ M :=
        le_csSup hM_bdd ⟨gi, subset_convexHull ℝ _ (Set.mem_biUnion hi hgi), rfl⟩
      have hlt : clarkeDirDeriv (f i) x v < ((M + ε : ℝ) : EReal) := by
        rw [← hgi_eq, EReal.coe_lt_coe_iff]; linarith
      have hev := eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hlt)
      filter_upwards [hev, prod_mem_prod univ_mem (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)]
        with p hp ht0
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff, div_lt_iff₀ ht0.2] at hp
      exact hp.le
    have hinact : ∀ j ∈ s, j ∉ I → ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        f j (p.1 + p.2 • v) < φ (p.1 + p.2 • v) := by
      intro j hj hjI
      have hj_lt : f j x < φ x :=
        lt_of_le_of_ne (Finset.le_sup' (fun i ↦ f i x) hj) fun h ↦
          hjI (Finset.mem_filter.2 ⟨hj, h⟩)
      have hshift : Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have hlim : Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
          have h1 : Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • v)
              (𝓝 (x, (0 : ℝ))) (𝓝 (x + (0 : ℝ) • v)) :=
            (continuous_fst.add (continuous_snd.smul continuous_const)).tendsto (x, (0 : ℝ))
          rwa [zero_smul, add_zero] at h1
        have hsub : 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (x, (0 : ℝ)) := by
          rw [nhds_prod_eq]
          exact Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s := Set.Ioi 0))
        exact hlim.mono_left hsub
      have hcont_j := ((hf j hj).continuousAt.tendsto).comp hshift
      have hcont_φ := (hKφ.continuousAt.tendsto).comp hshift
      exact ((hcont_φ.sub hcont_j).eventually (lt_mem_nhds (sub_pos.2 hj_lt))).mono
        fun _ hp ↦ sub_pos.1 hp
    have hall_act : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        ∀ i ∈ I, f i (p.1 + p.2 • v) - f i p.1 ≤ (M + ε) * p.2 :=
      Filter.eventually_all_finset I |>.2 hact
    have hall_inact : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        ∀ j ∈ s, j ∉ I → f j (p.1 + p.2 • v) < φ (p.1 + p.2 • v) :=
      (Filter.eventually_all_finset s).2 fun j hj ↦ by
        by_cases hjI : j ∈ I
        · exact Eventually.of_forall fun _ h ↦ False.elim (h hjI)
        · exact (hinact j hj hjI).mono fun _ h _ ↦ h
    have hdir_le : clarkeDirDeriv φ x v ≤ ((M + ε : ℝ) : EReal) := by
      rw [clarkeDirDeriv_def]
      refine ereal_limsup_le_of_eventually_le ?_
      filter_upwards [hall_act, hall_inact,
        prod_mem_prod univ_mem (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)]
        with p hp_act hp_inact ht0
      obtain ⟨i₀, hi₀s, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ f i (p.1 + p.2 • v))
      have hi₀I : i₀ ∈ I := by
        by_contra hnot
        have hlt := hp_inact i₀ hi₀s hnot
        change f i₀ (p.1 + p.2 • v) < s.sup' hs (fun i ↦ f i (p.1 + p.2 • v)) at hlt
        linarith
      have hφ_shift : φ (p.1 + p.2 • v) = f i₀ (p.1 + p.2 • v) := hi₀_eq
      have hφ_base : f i₀ p.1 ≤ φ p.1 := Finset.le_sup' (fun i ↦ f i p.1) hi₀s
      have hdiff : φ (p.1 + p.2 • v) - φ p.1 ≤ (M + ε) * p.2 := by
        linarith [hp_act i₀ hi₀I]
      rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0.2]
      exact hdiff
    exact EReal.coe_le_coe_iff.1 ((hKφ.coe_toReal_clarkeDirDeriv v).symm ▸ hdir_le)
  intro g hg
  by_contra hg_notMem
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hg_notMem
  let v : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL_eq : ∀ z : H, L z = ⟪z, v⟫_ℝ := fun z ↦ toDual_symm_inner L z
  have hcomp_img : IsCompact ((fun c : H ↦ ⟪c, v⟫_ℝ) '' C) :=
    hC_compact.image (continuous_id.inner continuous_const)
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := hcomp_img.sSup_mem (hC_ne.image _)
  have hsup_lt : sSup ((fun c : H ↦ ⟪c, v⟫_ℝ) '' C) < ⟪g, v⟫_ℝ := by
    rw [← hc₀_eq]
    have h1 := hL_lt c₀ hc₀
    rw [hL_eq] at h1 hu_lt
    linarith
  have hg_le : ⟪g, v⟫_ℝ ≤ (clarkeDirDeriv φ x v).toReal :=
    EReal.coe_le_coe_iff.1 ((hg v).trans_eq (hKφ.coe_toReal_clarkeDirDeriv v).symm)
  linarith [hdir_bound v]

end LinearAndMaxCalculus

/-! ### Cone and Interior Properties of Clarke Tangent and Normal Cones -/

section ConeAndInterior

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive scalar multiples of vectors in `clarkeTangentCone S x` remain in
`clarkeTangentCone S x`. -/
theorem smul_mem_clarkeTangentCone {S : Set H} {x v : H} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ clarkeTangentCone S x) : c • v ∈ clarkeTangentCone S x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]; exact zero_mem_clarkeTangentCone_iff.2 hv.1
  · refine ⟨hv.1, fun ε hε ↦ ?_⟩
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (hv.2 (ε / c) (div_pos hε hc_pos))
    have hmul : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ c * t) (𝓝 (0 : ℝ)) (𝓝 (c * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h0
        exact h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hc_pos ht
    refine Filter.eventually_prod_iff.2
      ⟨P, hP, fun t : ℝ ↦ Q (c * t), hmul.eventually hQ, fun p₁ hp₁ {t} ht ↦ ?_⟩
    obtain ⟨w, hw_norm, hw_mem⟩ := hPQ hp₁ ht
    refine ⟨c • w, ?_, ?_⟩
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
      exact (mul_lt_mul_of_pos_left hw_norm hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')
    · rwa [smul_smul, mul_comm t c]

/-- `clarkeTangentCone S x` is closed under vector addition. -/
theorem add_mem_clarkeTangentCone {S : Set H} {x v₁ v₂ : H}
    (h₁ : v₁ ∈ clarkeTangentCone S x) (h₂ : v₂ ∈ clarkeTangentCone S x) :
    v₁ + v₂ ∈ clarkeTangentCone S x := by
  refine ⟨h₁.1, fun ε hε ↦ ?_⟩
  obtain ⟨P₂, hP₂, Q₂, hQ₂, hPQ₂⟩ := Filter.eventually_prod_iff.1 (h₂.2 (ε / 2) (half_pos hε))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.1 hP₂
  obtain ⟨t₂, ht₂, hIoo₂⟩ := Metric.mem_nhdsWithin_iff.1 hQ₂
  obtain ⟨P₁, hP₁, Q₁, hQ₁, hPQ₁⟩ := Filter.eventually_prod_iff.1 (h₁.2 (ε / 2) (half_pos hε))
  let M : ℝ := ‖v₁‖ + ε / 2 + 1
  have hM : 0 < M := by positivity
  have hP₁' : ∀ᶠ y in 𝓝[S] x, P₁ y ∧ y ∈ Metric.ball x (δ₂ / 2) :=
    hP₁.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (half_pos hδ₂)))
  have hQ₁' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (Q₁ t ∧ t ∈ Metric.ball (0 : ℝ) (min t₂ (δ₂ / (2 * M)))) ∧ 0 < t :=
    (hQ₁.and (nhdsWithin_le_nhds
      (Metric.ball_mem_nhds 0 (lt_min ht₂ (div_pos hδ₂ (by positivity)))))).and
      self_mem_nhdsWithin
  refine Filter.eventually_prod_iff.2 ⟨_, hP₁', _, hQ₁',
    fun p₁ ⟨hp₁, hp₁_ball⟩ {t} ⟨⟨ht₁, ht_ball⟩, ht_pos⟩ ↦ ?_⟩
  obtain ⟨w₁, hw₁_norm, hw₁_mem⟩ := hPQ₁ hp₁ ht₁
  have ht_abs : |t| < min t₂ (δ₂ / (2 * M)) := by simpa [Metric.mem_ball] using ht_ball
  have ht_lt_t₂ : t < t₂ := (le_abs_self t).trans_lt (ht_abs.trans_le (min_le_left _ _))
  have ht_lt_δ₂ : t < δ₂ / (2 * M) := (le_abs_self t).trans_lt (ht_abs.trans_le (min_le_right _ _))
  have hw₁_le : ‖w₁‖ ≤ M := by
    have htri : ‖w₁‖ ≤ ‖w₁ - v₁‖ + ‖v₁‖ := by simpa using norm_add_le (w₁ - v₁) v₁
    dsimp [M]; linarith
  have hy₂_ball : p₁ + t • w₁ ∈ Metric.ball x δ₂ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
    have hp₁_norm : ‖p₁ - x‖ < δ₂ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp₁_ball
    have htw₁ : ‖t • w₁‖ < δ₂ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖w₁‖ ≤ t * M := mul_le_mul_of_nonneg_left hw₁_le ht_pos.le
        _ < (δ₂ / (2 * M)) * M := mul_lt_mul_of_pos_right ht_lt_δ₂ hM
        _ = δ₂ / 2 := by field_simp
    exact (norm_add_le _ _).trans_lt (by linarith)
  have ht_mem_Q₂ : Q₂ t :=
    hIoo₂ ⟨by simpa [Metric.mem_ball, Real.norm_eq_abs, abs_of_pos ht_pos] using ht_lt_t₂, ht_pos⟩
  obtain ⟨w₂, hw₂_norm, hw₂_mem⟩ := hPQ₂ (hball₂ ⟨hy₂_ball, hw₁_mem⟩) ht_mem_Q₂
  refine ⟨w₁ + w₂, ?_, ?_⟩
  · rw [show (w₁ + w₂) - (v₁ + v₂) = (w₁ - v₁) + (w₂ - v₂) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · rwa [smul_add, ← add_assoc]

/-- At every point `x : H`, `clarkeTangentCone S x` is convex. -/
private theorem convex_clarkeTangentCone (S : Set H) (x : H) : Convex ℝ (clarkeTangentCone S x) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_clarkeTangentCone (smul_mem_clarkeTangentCone ha hu) (smul_mem_clarkeTangentCone hb hv)

/-- The zero vector belongs to `clarkeNormalCone S x` if and only if `x ∈ S`. -/
@[grind =]
theorem zero_mem_clarkeNormalCone_iff {S : Set H} {x : H} :
    (0 : H) ∈ clarkeNormalCone S x ↔ x ∈ S := by
  rw [mem_clarkeNormalCone_iff, and_iff_left (Metric.zero_mem_polarCone _)]

/-- `clarkeNormalCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_clarkeNormalCone {S : Set H} {x v : H} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ clarkeNormalCone S x) : c • v ∈ clarkeNormalCone S x := by
  rw [mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff] at hv ⊢
  refine ⟨hv.1, fun w hw ↦ ?_⟩
  rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hc (hv.2 w hw)

/-- `clarkeNormalCone S x` is closed under vector addition. -/
theorem add_mem_clarkeNormalCone {S : Set H} {x v₁ v₂ : H}
    (h₁ : v₁ ∈ clarkeNormalCone S x) (h₂ : v₂ ∈ clarkeNormalCone S x) :
    v₁ + v₂ ∈ clarkeNormalCone S x := by
  rw [mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, fun w hw ↦ ?_⟩
  rw [inner_add_left]; exact add_nonpos (h₁.2 w hw) (h₂.2 w hw)

/-- At any interior point `x` of `S` (`S ∈ 𝓝 x`), `clarkeTangentCone S x = Set.univ`. -/
theorem clarkeTangentCone_eq_univ_of_mem_nhds {S : Set H} {x : H} (hS : S ∈ 𝓝 x) :
    clarkeTangentCone S x = Set.univ := by
  ext v
  simp only [mem_clarkeTangentCone_iff, mem_univ, iff_true]
  refine ⟨mem_of_mem_nhds hS, fun ε hε ↦ ?_⟩
  have hshift : Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • v) (𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hlim : Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • v)
        (𝓝 (x, (0 : ℝ))) (𝓝 (x + (0 : ℝ) • v)) :=
      (continuous_fst.add (continuous_snd.smul continuous_const)).tendsto (x, (0 : ℝ))
    rw [zero_smul, add_zero] at hlim
    have hsub : 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (x, (0 : ℝ)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono (nhdsWithin_le_nhds (s := S)) (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact hlim.mono_left hsub
  filter_upwards [hshift.eventually hS] with p hpS
  exact ⟨v, by simpa using hε, hpS⟩

/-- At any interior point `x` of `S` (`S ∈ 𝓝 x`), `clarkeNormalCone S x = {0}`. -/
theorem clarkeNormalCone_eq_singleton_zero_of_mem_nhds {S : Set H} {x : H} (hS : S ∈ 𝓝 x) :
    clarkeNormalCone S x = {0} := by
  rw [clarkeNormalCone_of_mem (mem_of_mem_nhds hS), clarkeTangentCone_eq_univ_of_mem_nhds hS]
  ext v
  simp only [Metric.mem_polarCone_iff, mem_univ, forall_true_left, mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun h w ↦ by simp [h]⟩
  exact real_inner_self_nonpos.1 (hv v)

end ConeAndInterior

/-! ### Distance Function Subdifferential Inclusion -/

section DistanceSubdiff

/-- In a proper real inner product space, the Clarke generalized gradient of the distance function
`y ↦ Metric.infDist y S` at any point `x` of a nonempty closed set `S` is contained in
`clarkeNormalCone S x`. -/
theorem clarkeGradSubdiff_infDist_subset_clarkeNormalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [ProperSpace H] {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) {x : H} (hx : x ∈ S) :
    clarkeGradSubdiff (fun y ↦ Metric.infDist y S) x ⊆ clarkeNormalCone S x := by
  intro g hg
  rw [mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff]
  refine ⟨hx, fun v hv ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (hv.2 ε hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hP
  have hdir : clarkeDirDeriv (fun y ↦ Metric.infDist y S) x v ≤ (ε : EReal) := by
    rw [clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hδ))
      (Filter.inter_mem hQ self_mem_nhdsWithin)] with q ⟨hq_ball, hq_Q, ht_pos⟩
    obtain ⟨p, hpS, hp_dist, _⟩ := exists_mem_innerFrechetNormalCone_of_isClosed hS_closed hS_ne q.1
    have hq_norm : ‖q.1 - x‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
    have hp_inf : ‖q.1 - p‖ ≤ ‖q.1 - x‖ := by
      rw [hp_dist, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hx
    have hp_ball : p ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖p - x‖ ≤ ‖q.1 - p‖ + ‖q.1 - x‖ := by
        rw [norm_sub_rev q.1 p]; simpa using norm_add_le (p - q.1) (q.1 - x)
      linarith
    obtain ⟨w, hw_norm, hw_mem⟩ := hPQ (hball ⟨hp_ball, hpS⟩) hq_Q
    have hinf_le : Metric.infDist (q.1 + q.2 • v) S ≤ ‖(q.1 + q.2 • v) - (p + q.2 • w)‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hw_mem
    have htri2 : ‖(q.1 + q.2 • v) - (p + q.2 • w)‖ ≤ ‖q.1 - p‖ + q.2 * ‖w - v‖ := by
      rw [show (q.1 + q.2 • v) - (p + q.2 • w) = (q.1 - p) + q.2 • (v - w) by
        rw [smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev v w]
    have hstep : Metric.infDist (q.1 + q.2 • v) S - Metric.infDist q.1 S ≤ ε * q.2 := by
      have hmul : q.2 * ‖w - v‖ ≤ q.2 * ε := mul_le_mul_of_nonneg_left hw_norm.le ht_pos.le
      linarith
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht_pos]
    exact hstep
  exact EReal.coe_le_coe_iff.1 ((hg v).trans hdir)

end DistanceSubdiff

/-! ### Clarke Sublevel Normal Cone Inclusion -/

section SublevelNormalCone

/-- Clarke normal cone inclusion for a sublevel set `{y : H | g y ≤ 0}` at a point `x` with
`g x = 0`, when `g` is locally Lipschitz at `x` and `0 ∉ clarkeGradSubdiff g x` in a
finite-dimensional inner product space. -/
theorem clarkeNormalCone_sublevel_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → ℝ} {x : H}
    (hg : IsLocallyLipschitzAt g x) (hg0 : g x = 0) (h0 : (0 : H) ∉ clarkeGradSubdiff g x) :
    clarkeNormalCone {y : H | g y ≤ 0} x ⊆
      {v : H | ∃ (c : ℝ) (ξ : H), 0 ≤ c ∧ ξ ∈ clarkeGradSubdiff g x ∧ v = c • ξ} := by
  obtain ⟨K, hK⟩ := hg
  let G : Set H := clarkeGradSubdiff g x
  let S : Set H := {y : H | g y ≤ 0}
  let C : Set H := {v : H | ∃ (c : ℝ) (ξ : H), 0 ≤ c ∧ ξ ∈ G ∧ v = c • ξ}
  have hxS : x ∈ S := by simp [S, hg0]
  have hG_comp : IsCompact G := hK.isCompact_clarkeGradSubdiff
  have hG_ne : G.Nonempty := hK.nonempty_clarkeGradSubdiff
  obtain ⟨L₀, u₀, hL₀_lt, hu₀_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_clarkeGradSubdiff g x)
      (isClosed_clarkeGradSubdiff g x) h0
  let v₀ : H := (InnerProductSpace.toDual ℝ H).symm L₀
  have hL₀_eq : ∀ z : H, L₀ z = ⟪z, v₀⟫_ℝ := fun z ↦ toDual_symm_inner L₀ z
  have hv₀_neg : (clarkeDirDeriv g x v₀).toReal < 0 := by
    obtain ⟨ξ₀, hξ₀, hξ₀_eq⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq v₀
    have h1 := hL₀_lt ξ₀ hξ₀
    rw [hL₀_eq] at h1 hu₀_lt
    rw [inner_zero_left] at hu₀_lt
    have hr : (clarkeDirDeriv g x v₀).toReal = ⟪ξ₀, v₀⟫_ℝ := by rw [← hξ₀_eq, EReal.toReal_coe]
    linarith
  have hstrict_tan : ∀ v : H, (clarkeDirDeriv g x v).toReal < 0 → v ∈ clarkeTangentCone S x := by
    intro v hv_neg
    refine ⟨hxS, fun ε hε ↦ ?_⟩
    set r : ℝ := -(clarkeDirDeriv g x v).toReal
    have hr : 0 < r := neg_pos.2 hv_neg
    have hlt : clarkeDirDeriv g x v < ((-(r / 2) : ℝ) : EReal) := by
      rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]; dsimp [r]; linarith
    have hev := eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hlt)
    have hsub : 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) :=
      Filter.prod_mono (nhdsWithin_le_nhds (s := S)) le_rfl
    filter_upwards [hsub hev, prod_mem_prod (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[S] x, y ∈ S)
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)] with p hp ⟨hpS, ht0⟩
    have ht_pos : 0 < p.2 := ht0
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff, div_lt_iff₀ ht_pos] at hp
    have hgpS : g (p.1 + p.2 • v) ≤ 0 := by
      have hp1 : g p.1 ≤ 0 := hpS
      nlinarith
    exact ⟨v, by simpa using hε, hgpS⟩
  have hweak_tan : ∀ w : H, (clarkeDirDeriv g x w).toReal ≤ 0 → w ∈ clarkeTangentCone S x := by
    intro w hw
    have hseq : ∀ n : ℕ, w + (((n : ℝ) + 1)⁻¹) • v₀ ∈ clarkeTangentCone S x := by
      intro n
      have hn : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      refine hstrict_tan _ ?_
      have hsub := hK.toReal_clarkeDirDeriv_add_le w ((((n : ℝ) + 1)⁻¹) • v₀)
      have hsmul : (clarkeDirDeriv g x ((((n : ℝ) + 1)⁻¹) • v₀)).toReal =
          ((n : ℝ) + 1)⁻¹ * (clarkeDirDeriv g x v₀).toReal := by
        rw [clarkeDirDeriv_smul_right_of_pos g x v₀ hn, EReal.toReal_mul, EReal.toReal_coe]
      nlinarith
    have hlim : Tendsto (fun n : ℕ ↦ w + (((n : ℝ) + 1)⁻¹) • v₀) atTop (𝓝 w) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
      have hsmul : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • v₀) atTop (𝓝 ((0 : ℝ) • v₀)) :=
        ht.smul tendsto_const_nhds
      rw [zero_smul] at hsmul
      simpa using tendsto_const_nhds.add hsmul
    exact (isClosed_clarkeTangentCone S x).mem_of_tendsto hlim (Eventually.of_forall hseq)
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨c₁, ξ₁, hc₁, hξ₁, rfl⟩ _ ⟨c₂, ξ₂, hc₂, hξ₂, rfl⟩ a b ha hb hab
    set s : ℝ := a * c₁ + b * c₂
    have hs : 0 ≤ s := by positivity
    rcases eq_or_lt_of_le hs with hs0 | hs_pos
    · have ha1 : a * c₁ = 0 := by nlinarith [mul_nonneg ha hc₁, mul_nonneg hb hc₂]
      have hb2 : b * c₂ = 0 := by linarith
      refine ⟨0, ξ₁, le_rfl, hξ₁, ?_⟩
      rw [smul_smul, smul_smul, ha1, hb2, zero_smul, zero_smul, add_zero]
    · refine ⟨s, ((a * c₁) / s) • ξ₁ + ((b * c₂) / s) • ξ₂, hs, ?_, ?_⟩
      · exact convex_clarkeGradSubdiff g x hξ₁ hξ₂ (div_nonneg (mul_nonneg ha hc₁) hs)
          (div_nonneg (mul_nonneg hb hc₂) hs)
          (by dsimp [s]; rw [← add_div, div_self hs_pos.ne'])
      · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        · congr 1; field_simp
        · congr 1; field_simp
  have hC_closed : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hlim
    choose c ξ hc hξ heq using hu
    obtain ⟨ξ_min, hξ_min, hmin_le⟩ := hG_comp.exists_isMinOn hG_ne continuous_norm.continuousOn
    have hm_pos : 0 < ‖ξ_min‖ := norm_pos_iff.2 fun h0_eq ↦ h0 (h0_eq ▸ hξ_min)
    obtain ⟨B, hB⟩ := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).isBoundedUnder_le
    rw [Filter.eventually_map, eventually_atTop] at hB
    obtain ⟨N, hN⟩ := hB
    let M : ℝ := max (B + ‖z‖) (Finset.sup' (Finset.range (N + 1))
      Finset.nonempty_range_add_one fun n ↦ ‖u n‖)
    have hu_bdd : ∀ n : ℕ, ‖u n‖ ≤ M := fun n ↦ by
      rcases le_or_gt N n with hn | hn
      · have h1 := hN n hn
        have h2 : ‖u n‖ ≤ ‖u n - z‖ + ‖z‖ := by simpa using norm_add_le (u n - z) z
        exact (by linarith : ‖u n‖ ≤ B + ‖z‖).trans (le_max_left _ _)
      · exact (Finset.le_sup' (fun k ↦ ‖u k‖) (Finset.mem_range.2 (Nat.lt_succ_of_lt hn))).trans
          (le_max_right _ _)
    have hc_mem : ∀ n : ℕ, (c n, ξ n) ∈ Set.Icc (0 : ℝ) (M / ‖ξ_min‖) ×ˢ G := fun n ↦ by
      refine ⟨⟨hc n, (le_div_iff₀ hm_pos).2 ?_⟩, hξ n⟩
      calc c n * ‖ξ_min‖ ≤ c n * ‖ξ n‖ := mul_le_mul_of_nonneg_left (hmin_le (hξ n)) (hc n)
        _ = ‖u n‖ := by rw [heq n, norm_smul, Real.norm_of_nonneg (hc n)]
        _ ≤ M := hu_bdd n
    obtain ⟨⟨c₀, ξ₀⟩, ⟨⟨hc₀, _⟩, hξ₀⟩, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_Icc.prod hG_comp).tendsto_subseq hc_mem
    have hprod_lim : Tendsto (fun k ↦ c (φ k) • ξ (φ k)) atTop (𝓝 (c₀ • ξ₀)) :=
      (continuous_fst.tendsto (c₀, ξ₀) |>.comp hφ_lim).smul
        (continuous_snd.tendsto (c₀, ξ₀) |>.comp hφ_lim)
    have hsub_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 z) := hlim.comp hφ_mono.tendsto_atTop
    have heq_sub : (fun k ↦ c (φ k) • ξ (φ k)) = fun k ↦ u (φ k) := funext fun k ↦ (heq (φ k)).symm
    rw [heq_sub] at hprod_lim
    exact ⟨c₀, ξ₀, hc₀, hξ₀, tendsto_nhds_unique hsub_lim hprod_lim⟩
  intro z hz
  rw [mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff] at hz
  by_contra hz_notMem
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hz_notMem
  let w : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL_eq : ∀ y : H, L y = ⟪y, w⟫_ℝ := fun y ↦ toDual_symm_inner L y
  obtain ⟨ξ₁, hξ₁⟩ := hG_ne
  have h0C : (0 : H) ∈ C := ⟨0, ξ₁, le_rfl, hξ₁, (zero_smul ℝ ξ₁).symm⟩
  have hu_pos : 0 < u := by simpa [hL_eq] using hL_lt 0 h0C
  have hw_nonpos : ∀ ξ ∈ G, ⟪ξ, w⟫_ℝ ≤ 0 := by
    intro ξ hξ
    by_contra! hpos
    set t : ℝ := (u + 1) / ⟪ξ, w⟫_ℝ
    have ht : 0 ≤ t := by positivity
    have htC : t • ξ ∈ C := ⟨t, ξ, ht, hξ, rfl⟩
    have h1 := hL_lt (t • ξ) htC
    rw [hL_eq, real_inner_smul_left] at h1
    have hprod : t * ⟪ξ, w⟫_ℝ = u + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith
  have hdir_nonpos : (clarkeDirDeriv g x w).toReal ≤ 0 := by
    obtain ⟨ξw, hξw, hξw_eq⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq w
    rw [← hξw_eq, EReal.toReal_coe]
    exact hw_nonpos ξw hξw
  have hzw : ⟪z, w⟫_ℝ ≤ 0 := hz.2 w (hweak_tan w hdir_nonpos)
  rw [hL_eq] at hu_lt
  linarith

end SublevelNormalCone

/-! ### Clarke Normal Cone Intersection Rule -/

section IntersectionRule

private lemma polarCone_polarCone_of_isClosed_convex_cone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) :
    Metric.polarCone (Metric.polarCone K) = K := by
  refine Subset.antisymm (fun z hz ↦ ?_) fun u hu ↦ Metric.mem_polarCone_iff.2 fun v hv ↦ by
    rw [real_inner_comm]; exact Metric.mem_polarCone_iff.1 hv u hu
  rw [Metric.mem_polarCone_iff] at hz
  by_contra hz_notMem
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hz_notMem
  let w : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL_eq : ∀ y : H, L y = ⟪y, w⟫_ℝ := fun y ↦ toDual_symm_inner L y
  obtain ⟨k₀, hk₀⟩ := hne
  have h0K : (0 : H) ∈ K := by simpa using hcone 0 le_rfl k₀ hk₀
  have hu_pos : 0 < u := by simpa [hL_eq] using hL_lt 0 h0K
  have hw_polar : w ∈ Metric.polarCone K := by
    rw [Metric.mem_polarCone_iff]
    intro y hy
    by_contra! hpos
    have hpos' : 0 < ⟪y, w⟫_ℝ := by rwa [real_inner_comm] at hpos
    have h1 := hL_lt (((u + 1) / ⟪w, y⟫_ℝ) • y) (hcone _ (by positivity) y hy)
    rw [hL_eq, real_inner_smul_left, real_inner_comm y w, div_mul_cancel₀ _ hpos'.ne'] at h1
    linarith
  have hzw := hz w hw_polar
  rw [hL_eq] at hu_lt
  linarith

private lemma tangentCone_diff_eq_univ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {S₁ S₂ : Set H} {x : H} (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂)
    (hqual : (-clarkeNormalCone S₁ x) ∩ clarkeNormalCone S₂ x ⊆ {0}) :
    clarkeTangentCone S₁ x - clarkeTangentCone S₂ x = Set.univ := by
  let T₁ : Set H := clarkeTangentCone S₁ x
  let T₂ : Set H := clarkeTangentCone S₂ x
  let D : Set H := T₁ - T₂
  have h0D : (0 : H) ∈ D :=
    ⟨0, zero_mem_clarkeTangentCone_iff.2 hx₁, 0, zero_mem_clarkeTangentCone_iff.2 hx₂, sub_zero 0⟩
  have hD_conv : Convex ℝ D := (convex_clarkeTangentCone S₁ x).sub (convex_clarkeTangentCone S₂ x)
  have hD_cone : ∀ c : ℝ, 0 ≤ c → ∀ d ∈ D, c • d ∈ D := by
    rintro c hc _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨c • u₁, smul_mem_clarkeTangentCone hc hu₁,
      c • u₂, smul_mem_clarkeTangentCone hc hu₂, (smul_sub c u₁ u₂).symm⟩
  rw [Set.eq_univ_iff_forall]
  intro z₀
  by_contra hz₀
  have hex_L : ∃ L : H →L[ℝ] ℝ, L ≠ 0 ∧ ∀ d ∈ D, L d ≤ 0 := by
    by_cases hspan : affineSpan ℝ D = ⊤
    · obtain ⟨y₀, hy₀⟩ := hD_conv.interior_nonempty_iff_affineSpan_eq_top.2 hspan
      have hz₀_int : z₀ ∉ interior D := fun h ↦ hz₀ (interior_subset h)
      obtain ⟨L, hL_ne, hL_le⟩ :=
        geometric_hahn_banach_of_nonempty_interior_point hD_conv hz₀_int ⟨y₀, hy₀⟩
      refine ⟨L, hL_ne, fun d hd ↦ ?_⟩
      by_contra! hpos
      set t : ℝ := (|L z₀| + 1) / L d
      have ht : 0 < t := by positivity
      have h1 := hL_le (t • d) (hD_cone t ht.le d hd)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h1
      linarith [le_abs_self (L z₀)]
    · have hsub_ne : Submodule.span ℝ D ≠ ⊤ := by
        intro htop
        apply hspan
        rw [eq_top_iff]
        intro y _
        have hy_span : y ∈ Submodule.span ℝ D := htop ▸ Submodule.mem_top
        refine Submodule.span_induction (fun d hd ↦ subset_affineSpan ℝ D hd)
          (subset_affineSpan ℝ D h0D) (fun u v _ _ hu hv ↦ ?_) (fun c u _ hu ↦ ?_) hy_span
        · simpa using AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ D) (1 : ℝ)
            hu (subset_affineSpan ℝ D h0D) hv
        · simpa using AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ D) c
            hu (subset_affineSpan ℝ D h0D) (subset_affineSpan ℝ D h0D)
      obtain ⟨z₁, hz₁⟩ : ∃ z₁ : H, z₁ ∉ (Submodule.span ℝ D : Set H) := by
        by_contra! hall; exact hsub_ne (eq_top_iff.2 fun y _ ↦ hall y)
      obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
        (Submodule.span ℝ D).convex (Submodule.isClosed_of_finiteDimensional _) hz₁
      have hu_pos : 0 < u := by simpa using hL_lt 0 (Submodule.zero_mem _)
      refine ⟨L, fun h0 ↦ by simp [h0] at hu_lt; linarith, fun d hd ↦ ?_⟩
      by_contra! hpos
      have hd_mem : ((u + 1) / L d) • d ∈ Submodule.span ℝ D :=
        (Submodule.span ℝ D).smul_mem _ (Submodule.subset_span hd)
      have h1 := hL_lt _ hd_mem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h1
      linarith
  obtain ⟨L, hL_ne, hL_nonpos⟩ := hex_L
  let w : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL_eq : ∀ y : H, L y = ⟪y, w⟫_ℝ := fun y ↦ toDual_symm_inner L y
  have hw_N₁ : w ∈ clarkeNormalCone S₁ x := by
    rw [mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff]
    refine ⟨hx₁, fun u₁ hu₁ ↦ ?_⟩
    have h1 := hL_nonpos (u₁ - 0) ⟨u₁, hu₁, 0, zero_mem_clarkeTangentCone_iff.2 hx₂, rfl⟩
    rw [sub_zero, hL_eq, real_inner_comm] at h1; exact h1
  have hnw_N₂ : -w ∈ clarkeNormalCone S₂ x := by
    rw [mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff]
    refine ⟨hx₂, fun u₂ hu₂ ↦ ?_⟩
    have h1 := hL_nonpos (0 - u₂) ⟨0, zero_mem_clarkeTangentCone_iff.2 hx₁, u₂, hu₂, rfl⟩
    rw [zero_sub, map_neg, hL_eq, real_inner_comm] at h1
    rw [inner_neg_left]; exact h1
  have hnw_mem : -w ∈ (-clarkeNormalCone S₁ x) ∩ clarkeNormalCone S₂ x :=
    ⟨by simpa using hw_N₁, hnw_N₂⟩
  have hw0 : w = 0 := neg_eq_zero.1 (Set.mem_singleton_iff.1 (hqual hnw_mem))
  apply hL_ne; ext y; rw [hL_eq, hw0, inner_zero_right]; rfl

private lemma exists_ball_subset_tangentCone_unit_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {S₁ S₂ : Set H} {x : H}
    (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂)
    (hqual : (-clarkeNormalCone S₁ x) ∩ clarkeNormalCone S₂ x ⊆ {0}) :
    ∃ r > (0 : ℝ), Metric.closedBall (0 : H) r ⊆
      (clarkeTangentCone S₁ x ∩ Metric.closedBall 0 1) -
        (clarkeTangentCone S₂ x ∩ Metric.closedBall 0 1) := by
  let K₁ : Set H := clarkeTangentCone S₁ x ∩ Metric.closedBall 0 1
  let K₂ : Set H := clarkeTangentCone S₂ x ∩ Metric.closedBall 0 1
  let K : Set H := K₁ - K₂
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_closedBall (0 : H) 1).inter_left (isClosed_clarkeTangentCone S₁ x)
  have hK₂_comp : IsCompact K₂ :=
    (isCompact_closedBall (0 : H) 1).inter_left (isClosed_clarkeTangentCone S₂ x)
  have hK_comp : IsCompact K := by
    have heq : K = (fun p : H × H ↦ p.1 - p.2) '' (K₁ ×ˢ K₂) := by ext z; simp [K, Set.mem_sub]
    rw [heq]; exact (hK₁_comp.prod hK₂_comp).image continuous_sub
  have hK_conv : Convex ℝ K :=
    ((convex_clarkeTangentCone S₁ x).inter (convex_closedBall 0 1)).sub
      ((convex_clarkeTangentCone S₂ x).inter (convex_closedBall 0 1))
  have h0K : (0 : H) ∈ K :=
    ⟨0, ⟨zero_mem_clarkeTangentCone_iff.2 hx₁, by simp⟩,
      0, ⟨zero_mem_clarkeTangentCone_iff.2 hx₂, by simp⟩, sub_zero 0⟩
  have hunion : (⋃ k : ℕ, (k : ℝ) • K) = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro z
    have hzD : z ∈ clarkeTangentCone S₁ x - clarkeTangentCone S₂ x := by
      rw [tangentCone_diff_eq_univ hx₁ hx₂ hqual]; trivial
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hzD
    obtain ⟨k, hk⟩ := exists_nat_ge (max (max ‖u₁‖ ‖u₂‖) 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hk)
    have hu₁_K₁ : (k : ℝ)⁻¹ • u₁ ∈ K₁ := by
      refine ⟨smul_mem_clarkeTangentCone (inv_nonneg.2 hk_pos.le) hu₁, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hk_pos.le)]
      exact (inv_mul_le_iff₀ hk_pos).2
        (by simpa using (le_max_left _ _).trans ((le_max_left _ _).trans hk))
    have hu₂_K₂ : (k : ℝ)⁻¹ • u₂ ∈ K₂ := by
      refine ⟨smul_mem_clarkeTangentCone (inv_nonneg.2 hk_pos.le) hu₂, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hk_pos.le)]
      exact (inv_mul_le_iff₀ hk_pos).2
        (by simpa using (le_max_right _ _).trans ((le_max_left _ _).trans hk))
    refine Set.mem_iUnion.2 ⟨k, ⟨(k : ℝ)⁻¹ • u₁ - (k : ℝ)⁻¹ • u₂, ⟨_, hu₁_K₁, _, hu₂_K₂, rfl⟩, ?_⟩⟩
    change (k : ℝ) • ((k : ℝ)⁻¹ • u₁ - (k : ℝ)⁻¹ • u₂) = u₁ - u₂
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul, one_smul]
  have hex_int : ∃ k : ℕ, (interior ((k : ℝ) • K)).Nonempty := by
    by_contra! hemp
    have hnd : ∀ k : ℕ, IsNowhereDense ((k : ℝ) • K) := fun k ↦ by
      have hcl : closure ((k : ℝ) • K) = (k : ℝ) • K :=
        (hK_comp.image (continuous_const_smul (k : ℝ))).isClosed.closure_eq
      rw [IsNowhereDense, hcl]
      exact hemp k
    have h0 : interior (⋃ k : ℕ, (k : ℝ) • K) = ∅ :=
      interior_iUnion_eq_empty_of_isClosed_nat
        (fun k ↦ (hK_comp.image (continuous_const_smul (k : ℝ))).isClosed) hnd
    rw [hunion, interior_univ] at h0
    exact Set.univ_nonempty.ne_empty h0
  obtain ⟨k, z_int, hz_int⟩ := hex_int
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero : ((0 : ℕ) : ℝ) • K = {0} := by
      ext y; simp only [Nat.cast_zero, Set.mem_smul_set, zero_smul, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, h0K, h.symm⟩⟩
    rw [hzero] at hz_int
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz_int)
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
    have hy0 : y = 0 := by
      have hy_ball : y ∈ Metric.ball z_int δ := by
        have hz0 : z_int = 0 := mem_singleton_iff.1 (interior_subset hz_int)
        subst hz0; exact Metric.closedBall_subset_ball (half_lt_self hδ) hy
      exact mem_singleton_iff.1 (hball hy_ball)
    rwa [hy0]
  · have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
    have hK_int : (interior K).Nonempty := by
      have hsmul_eq : ((k : ℝ)⁻¹) • ((k : ℝ) • K) = K := by
        rw [smul_smul, inv_mul_cancel₀ hk_real.ne', one_smul]
      rw [← hsmul_eq]
      let hhomeo : H ≃ₜ H := Homeomorph.smulOfNeZero ((k : ℝ)⁻¹) (inv_ne_zero hk_real.ne')
      have heq_img : ((k : ℝ)⁻¹) • ((k : ℝ) • K) = hhomeo '' ((k : ℝ) • K) := by
        ext; simp [hhomeo, Set.mem_smul_set]
      rw [heq_img, ← hhomeo.image_interior]
      exact ⟨hhomeo z_int, Set.mem_image_of_mem hhomeo hz_int⟩
    obtain ⟨z₀, hz₀⟩ := hK_int
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz₀)
    have hneg_z₀ : -z₀ ∈ Set.univ := trivial
    rw [← hunion] at hneg_z₀
    obtain ⟨m, hm_mem⟩ := Set.mem_iUnion.1 hneg_z₀
    obtain ⟨w_neg, hw_negK, hwm⟩ := hm_mem
    let m' : ℕ := max m 1
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.2 (le_max_right m 1)
    have hscaled_neg : -((m' : ℝ)⁻¹) • z₀ ∈ K := by
      rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
      · have hz0_eq : z₀ = 0 := by
          change ((m : ℕ) : ℝ) • w_neg = -z₀ at hwm
          rw [← hm0, Nat.cast_zero, zero_smul] at hwm
          exact neg_eq_zero.1 hwm.symm
        simpa [hz0_eq] using h0K
      · have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
        have hm'_eq : (m' : ℝ) = (m : ℝ) := by simp [m', Nat.succ_le_of_lt hm_pos]
        change (m : ℝ) • w_neg = -z₀ at hwm
        have hz0_val : z₀ = -((m : ℝ) • w_neg) := by rw [hwm, neg_neg]
        rw [hm'_eq, hz0_val, neg_smul_neg, smul_smul, inv_mul_cancel₀ hm_real.ne', one_smul]
        exact hw_negK
    refine ⟨δ / (2 * ((m' : ℝ) + 1)), div_pos hδ (by positivity), fun y hy ↦ ?_⟩
    let a : ℝ := 1 / ((m' : ℝ) + 1)
    let b : ℝ := (m' : ℝ) / ((m' : ℝ) + 1)
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    let x_pt : H := z₀ + ((m' : ℝ) + 1) • y
    have hx_ball : x_pt ∈ Metric.ball z₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hy_norm : ‖y‖ ≤ δ / (2 * ((m' : ℝ) + 1)) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      calc ((m' : ℝ) + 1) * ‖y‖ ≤ ((m' : ℝ) + 1) * (δ / (2 * ((m' : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hy_norm (by positivity)
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hy_combo : y = a • x_pt + b • (-((m' : ℝ)⁻¹) • z₀) := by
      dsimp [a, b, x_pt]
      have hc1 : 1 / ((m' : ℝ) + 1) + (m' : ℝ) / ((m' : ℝ) + 1) * -((m' : ℝ)⁻¹) = 0 := by
        field_simp; ring
      have hc2 : 1 / ((m' : ℝ) + 1) * ((m' : ℝ) + 1) = 1 := by field_simp
      calc y = (0 : ℝ) • z₀ + (1 : ℝ) • y := by simp
        _ = (1 / ((m' : ℝ) + 1) + (m' : ℝ) / ((m' : ℝ) + 1) * -((m' : ℝ)⁻¹)) • z₀ +
              (1 / ((m' : ℝ) + 1) * ((m' : ℝ) + 1)) • y := by rw [hc1, hc2]
        _ = (1 / ((m' : ℝ) + 1)) • (z₀ + ((m' : ℝ) + 1) • y) +
              ((m' : ℝ) / ((m' : ℝ) + 1)) • (-((m' : ℝ)⁻¹) • z₀) := by
            rw [add_smul, smul_add, smul_smul, smul_smul]; abel
    rw [hy_combo]
    exact hK_conv (hball hx_ball) hscaled_neg ha hb hab

private lemma clarkeTangentCone_uniform_on_compact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {x : H} {K : Set H} (hK : IsCompact K)
    (hKT : K ⊆ clarkeTangentCone S x) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ k ∈ K, ∀ y ∈ S, ‖y - x‖ < δ →
      ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ∃ w : H, ‖w - k‖ < η ∧ y + t • w ∈ S := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ hk ↦ False.elim hk⟩
  have hex : ∀ k : H, ∃ δ > (0 : ℝ), ∃ t₀ > (0 : ℝ), k ∈ K → ∀ y ∈ S, ‖y - x‖ < δ →
      ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ∃ w : H, ‖w - k‖ < η / 2 ∧ y + t • w ∈ S := by
    intro k
    by_cases hk : k ∈ K
    · obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 ((hKT hk).2 (η / 2) (half_pos hη))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hP
      obtain ⟨t₀, ht₀, hIoo⟩ := Metric.mem_nhdsWithin_iff.1 hQ
      refine ⟨δ, hδ, t₀, ht₀, fun _ y hy hynorm t ht ↦ hPQ (hball ⟨?_, hy⟩) (hIoo ⟨?_, ht.1⟩)⟩
      · simpa [Metric.mem_ball, dist_eq_norm] using hynorm
      · simpa [Metric.mem_ball, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
    · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun hk' ↦ False.elim (hk hk')⟩
  obtain ⟨F, hFK, hcover⟩ := hK.elim_nhds_subcover (fun k ↦ Metric.ball k (η / 2))
    fun k _ ↦ Metric.ball_mem_nhds k (half_pos hη)
  have hF_ne : F.Nonempty := by
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    obtain ⟨k₀, hk₀⟩ := hKne
    have h1 := hcover hk₀
    simp [hF_empty] at h1
  choose δ hδ t₀ ht₀ hprop using hex
  let δmin : ℝ := F.inf' hF_ne δ
  let tmin : ℝ := F.inf' hF_ne t₀
  have hδmin : 0 < δmin := (Finset.lt_inf'_iff hF_ne).2 fun k _ ↦ hδ k
  have htmin : 0 < tmin := (Finset.lt_inf'_iff hF_ne).2 fun k _ ↦ ht₀ k
  refine ⟨δmin, hδmin, tmin, htmin, fun k hk y hy hynorm t ht ↦ ?_⟩
  obtain ⟨k₀, hk₀, hk_ball⟩ := Set.mem_iUnion₂.1 (hcover hk)
  have hk_dist : ‖k - k₀‖ < η / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hk_ball
  obtain ⟨w, hw_norm, hw_mem⟩ :=
    hprop k₀ (hFK k₀ hk₀) y hy (hynorm.trans_le (Finset.inf'_le δ hk₀)) t
      ⟨ht.1, ht.2.trans_le (Finset.inf'_le t₀ hk₀)⟩
  refine ⟨w, ?_, hw_mem⟩
  calc ‖w - k‖ = ‖(w - k₀) - (k - k₀)‖ := by abel_nf
    _ ≤ ‖w - k₀‖ + ‖k - k₀‖ := norm_sub_le _ _
    _ < η / 2 + η / 2 := add_lt_add hw_norm hk_dist
    _ = η := add_halves η

private lemma ekeland_pair_eq_of_ball_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S₁ S₂ : Set H} {x : H} {r η δ₁_unif s₁_unif δ₂_unif s₂_unif : ℝ}
    (hr : 0 < r) (hη1 : η ≤ 1 / 2) (hη2 : η ≤ r / 4) (hs₁u : 0 < s₁_unif) (hs₂u : 0 < s₂_unif)
    (hball_r : Metric.closedBall (0 : H) r ⊆
      (clarkeTangentCone S₁ x ∩ Metric.closedBall 0 1) -
        (clarkeTangentCone S₂ x ∩ Metric.closedBall 0 1))
    (hunif₁ : ∀ k ∈ clarkeTangentCone S₁ x ∩ Metric.closedBall 0 1,
      ∀ y ∈ S₁, ‖y - x‖ < δ₁_unif → ∀ t ∈ Set.Ioo (0 : ℝ) s₁_unif,
        ∃ w : H, ‖w - k‖ < η ∧ y + t • w ∈ S₁)
    (hunif₂ : ∀ k ∈ clarkeTangentCone S₂ x ∩ Metric.closedBall 0 1,
      ∀ y ∈ S₂, ‖y - x‖ < δ₂_unif → ∀ t ∈ Set.Ioo (0 : ℝ) s₂_unif,
        ∃ w : H, ‖w - k‖ < η ∧ y + t • w ∈ S₂)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S₁) (hz₂ : z₂ ∈ S₂)
    (hz₁_unif : ‖z₁ - x‖ < δ₁_unif) (hz₂_unif : ‖z₂ - x‖ < δ₂_unif)
    (hstrict : ∀ z ∈ S₁ ×ˢ S₂, z ≠ (z₁, z₂) →
      ‖z₁ - z₂‖ < ‖z.1 - z.2‖ + (r / 4) * dist z (z₁, z₂)) :
    z₁ = z₂ := by
  by_contra hne
  set d : H := z₁ - z₂
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  let u : H := (r / ‖d‖) • d
  have hu_mem : -u ∈ Metric.closedBall (0 : H) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd_pos.ne']
  obtain ⟨k₁, ⟨hk₁T, hk₁B⟩, k₂, ⟨hk₂T, hk₂B⟩, hk_sub⟩ := hball_r hu_mem
  have hk₁_norm : ‖k₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hk₁B
  have hk₂_norm : ‖k₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hk₂B
  let s : ℝ := (1 / 2) * min (min s₁_unif s₂_unif) (‖d‖ / (r + 1))
  have hs : 0 < s := by positivity
  have hs_s₁ : s < s₁_unif := by
    have h1 := min_le_left (min s₁_unif s₂_unif) (‖d‖ / (r + 1))
    have h2 := min_le_left s₁_unif s₂_unif
    dsimp [s]; linarith
  have hs_s₂ : s < s₂_unif := by
    have h1 := min_le_left (min s₁_unif s₂_unif) (‖d‖ / (r + 1))
    have h2 := min_le_right s₁_unif s₂_unif
    dsimp [s]; linarith
  have hsr : s * r < ‖d‖ := by
    have h1 : s ≤ ‖d‖ / (r + 1) := by
      have := min_le_right (min s₁_unif s₂_unif) (‖d‖ / (r + 1))
      have hnonneg : 0 ≤ ‖d‖ / (r + 1) := div_nonneg (norm_nonneg d) (by positivity)
      dsimp [s]; linarith
    calc s * r ≤ (‖d‖ / (r + 1)) * r := mul_le_mul_of_nonneg_right h1 hr.le
      _ < ‖d‖ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨w'₁, hw'₁_norm, hw'₁_mem⟩ := hunif₁ k₁ ⟨hk₁T, hk₁B⟩ z₁ hz₁ hz₁_unif s ⟨hs, hs_s₁⟩
  obtain ⟨w'₂, hw'₂_norm, hw'₂_mem⟩ := hunif₂ k₂ ⟨hk₂T, hk₂B⟩ z₂ hz₂ hz₂_unif s ⟨hs, hs_s₂⟩
  have hw'₁_le : ‖w'₁‖ ≤ 3 / 2 := by
    have htri : ‖w'₁‖ ≤ ‖w'₁ - k₁‖ + ‖k₁‖ := by simpa using norm_add_le (w'₁ - k₁) k₁
    linarith
  have hw'₂_le : ‖w'₂‖ ≤ 3 / 2 := by
    have htri : ‖w'₂‖ ≤ ‖w'₂ - k₂‖ + ‖k₂‖ := by simpa using norm_add_le (w'₂ - k₂) k₂
    linarith
  have ha_ne : (z₁ + s • w'₁, z₂ + s • w'₂) ≠ (z₁, z₂) := by
    intro heq
    have h1 : s • w'₁ = 0 := by have := congrArg Prod.fst heq; simpa using this
    have h2 : s • w'₂ = 0 := by have := congrArg Prod.snd heq; simpa using this
    have hw'10 : w'₁ = 0 := (smul_eq_zero.1 h1).resolve_left hs.ne'
    have hw'20 : w'₂ = 0 := (smul_eq_zero.1 h2).resolve_left hs.ne'
    rw [hw'10, zero_sub, norm_neg] at hw'₁_norm
    rw [hw'20, zero_sub, norm_neg] at hw'₂_norm
    have hu_norm : ‖u‖ = r := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd_pos.ne']
    have htri : ‖u‖ ≤ ‖k₁‖ + ‖k₂‖ := by
      rw [← norm_neg u, ← hk_sub]; exact norm_sub_le k₁ k₂
    linarith
  have hcontra := hstrict (z₁ + s • w'₁, z₂ + s • w'₂) ⟨hw'₁_mem, hw'₂_mem⟩ ha_ne
  have hdiff_bound : ‖(z₁ + s • w'₁) - (z₂ + s • w'₂)‖ ≤ ‖d‖ - s * (r / 2) := by
    have hdecomp : (z₁ + s • w'₁) - (z₂ + s • w'₂) =
        (1 - s * r / ‖d‖) • d + s • ((w'₁ - k₁) - (w'₂ - k₂)) := by
      have hk_eq : k₁ - k₂ = -((r / ‖d‖) • d) := hk_sub
      calc (z₁ + s • w'₁) - (z₂ + s • w'₂)
          = d + s • (k₁ - k₂) + s • ((w'₁ - k₁) - (w'₂ - k₂)) := by
              dsimp [d]; simp only [smul_sub]; abel
        _ = d + s • (-((r / ‖d‖) • d)) + s • ((w'₁ - k₁) - (w'₂ - k₂)) := by rw [hk_eq]
        _ = (1 - s * r / ‖d‖) • d + s • ((w'₁ - k₁) - (w'₂ - k₂)) := by
              rw [smul_neg, smul_smul, sub_smul, one_smul, ← sub_eq_add_neg]; ring_nf
    have hcoeff : 0 ≤ 1 - s * r / ‖d‖ := sub_nonneg.2 ((div_le_one hd_pos).2 hsr.le)
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hcoeff, norm_smul, Real.norm_of_nonneg hs.le,
      sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
    have herr : ‖(w'₁ - k₁) - (w'₂ - k₂)‖ ≤ r / 2 := by
      have htri := norm_sub_le (w'₁ - k₁) (w'₂ - k₂)
      linarith
    nlinarith
  have hdist_bound : (r / 4) * dist (z₁ + s • w'₁, z₂ + s • w'₂) (z₁, z₂) ≤
      (3 / 8) * (s * r) := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left,
      norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
    have hmax : max (s * ‖w'₁‖) (s * ‖w'₂‖) ≤ s * (3 / 2) :=
      max_le (mul_le_mul_of_nonneg_left hw'₁_le hs.le) (mul_le_mul_of_nonneg_left hw'₂_le hs.le)
    nlinarith
  have hlt : ‖d‖ < ‖(z₁ + s • w'₁) - (z₂ + s • w'₂)‖ +
      (r / 4) * dist (z₁ + s • w'₁, z₂ + s • w'₂) (z₁, z₂) := hcontra
  nlinarith

private lemma clarkeTangentCone_inter_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {S₁ S₂ : Set H} (hS₁ : IsClosed S₁)
    (hS₂ : IsClosed S₂) {x : H} (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂)
    (hqual : (-clarkeNormalCone S₁ x) ∩ clarkeNormalCone S₂ x ⊆ {0}) :
    clarkeTangentCone S₁ x ∩ clarkeTangentCone S₂ x ⊆ clarkeTangentCone (S₁ ∩ S₂) x := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  obtain ⟨r, hr, hball_r⟩ := exists_ball_subset_tangentCone_unit_diff hx₁ hx₂ hqual
  let K₁ : Set H := clarkeTangentCone S₁ x ∩ Metric.closedBall 0 1
  let K₂ : Set H := clarkeTangentCone S₂ x ∩ Metric.closedBall 0 1
  let η : ℝ := min (1 / 2) (r / 4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨δ₁_unif, hδ₁u, s₁_unif, hs₁u, hunif₁⟩ := clarkeTangentCone_uniform_on_compact
    ((isCompact_closedBall (0 : H) 1).inter_left (isClosed_clarkeTangentCone S₁ x))
    Set.inter_subset_left hη
  obtain ⟨δ₂_unif, hδ₂u, s₂_unif, hs₂u, hunif₂⟩ := clarkeTangentCone_uniform_on_compact
    ((isCompact_closedBall (0 : H) 1).inter_left (isClosed_clarkeTangentCone S₂ x))
    Set.inter_subset_left hη
  let δ_unif : ℝ := min δ₁_unif δ₂_unif
  have hδ_unif : 0 < δ_unif := lt_min hδ₁u hδ₂u
  intro v ⟨hv₁, hv₂⟩
  refine ⟨⟨hx₁, hx₂⟩, fun ε hε ↦ ?_⟩
  let ε' : ℝ := (ε * r) / (2 * (r + 8))
  have hε' : 0 < ε' := div_pos (mul_pos hε hr) (by positivity)
  obtain ⟨P₁, hP₁, Q₁, hQ₁, hPQ₁⟩ := Filter.eventually_prod_iff.1 (hv₁.2 ε' hε')
  obtain ⟨P₂, hP₂, Q₂, hQ₂, hPQ₂⟩ := Filter.eventually_prod_iff.1 (hv₂.2 ε' hε')
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.1 hP₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.1 hP₂
  obtain ⟨t₁, ht₁, hIoo₁⟩ := Metric.mem_nhdsWithin_iff.1 hQ₁
  obtain ⟨t₂, ht₂, hIoo₂⟩ := Metric.mem_nhdsWithin_iff.1 hQ₂
  let M : ℝ := ‖v‖ + ε' + 8 * ε' / r + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min (min δ₁ δ₂) (δ_unif / 2)
  let t_max : ℝ := min (min t₁ t₂) (δ_unif / (2 * M))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos hδ_unif)
  have ht_max : 0 < t_max := lt_min (lt_min ht₁ ht₂) (div_pos hδ_unif (by positivity))
  refine Filter.eventually_prod_iff.2 ⟨fun y ↦ y ∈ (S₁ ∩ S₂) ∩ Metric.ball x δ,
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)),
    fun t ↦ t ∈ Set.Ioo (0 : ℝ) t_max, Ioo_mem_nhdsGT ht_max, fun y hy_mem {t} ht_Ioo ↦ ?_⟩
  rcases hy_mem with ⟨⟨hy₁, hy₂⟩, hy_ball⟩
  rcases ht_Ioo with ⟨ht0, ht_lt⟩
  have hy_norm : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  obtain ⟨w₁, hw₁_norm, hw₁_mem⟩ := hPQ₁
    (hball₁ ⟨Metric.mem_ball.2 (by
      rw [dist_eq_norm]; exact hy_norm.trans_le ((min_le_left _ _).trans (min_le_left _ _))), hy₁⟩)
    (hIoo₁ ⟨by
      simpa [Metric.mem_ball, Real.norm_eq_abs, abs_of_pos ht0] using
        ht_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)), ht0⟩)
  obtain ⟨w₂, hw₂_norm, hw₂_mem⟩ := hPQ₂
    (hball₂ ⟨Metric.mem_ball.2 (by
      rw [dist_eq_norm]; exact hy_norm.trans_le ((min_le_left _ _).trans (min_le_right _ _))), hy₂⟩)
    (hIoo₂ ⟨by
      simpa [Metric.mem_ball, Real.norm_eq_abs, abs_of_pos ht0] using
        ht_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)), ht0⟩)
  let φ : H × H → ℝ := fun q ↦ ‖q.1 - q.2‖
  have hφ_lsc : LowerSemicontinuousOn φ (S₁ ×ˢ S₂) :=
    (continuous_fst.sub continuous_snd).norm.lowerSemicontinuous.lowerSemicontinuousOn _
  have hφ_bdd : BddBelow (φ '' (S₁ ×ˢ S₂)) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  let q₀ : H × H := (y + t • w₁, y + t • w₂)
  have hq₀ : q₀ ∈ S₁ ×ˢ S₂ := ⟨hw₁_mem, hw₂_mem⟩
  have hφ_q₀ : φ q₀ ≤ sInf (φ '' (S₁ ×ˢ S₂)) + t * (2 * ε') := by
    have hinf_nonneg : 0 ≤ sInf (φ '' (S₁ ×ˢ S₂)) :=
      le_csInf ⟨φ q₀, ⟨q₀, hq₀, rfl⟩⟩ fun y hy ↦ by rcases hy with ⟨q, _, rfl⟩; exact norm_nonneg _
    have hnorm_q₀ : φ q₀ ≤ t * (2 * ε') := by
      dsimp [φ, q₀]
      rw [show (y + t • w₁) - (y + t • w₂) = t • ((w₁ - v) - (w₂ - v)) by
          rw [smul_sub, smul_sub, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) ht0.le
    linarith
  obtain ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, _, hdist_q₀, hstrict⟩ :=
    TauCeti.ekeland_on_isComplete (hS₁.prod hS₂).isComplete hφ_lsc hφ_bdd
      (by positivity : 0 < t * (2 * ε')) (by positivity : 0 < t * (8 * ε' / r)) hq₀ hφ_q₀
  have hslope : (t * (2 * ε')) / (t * (8 * ε' / r)) = r / 4 := by
    have ht_ne : t ≠ 0 := ht0.ne'
    have hε'_ne : ε' ≠ 0 := hε'.ne'
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp; ring
  rw [hslope] at hstrict
  have hz_near : ∀ z_pt w_pt : H, ‖z_pt - (y + t • w_pt)‖ ≤ t * (8 * ε' / r) →
      ‖w_pt - v‖ < ε' → ‖z_pt - x‖ < δ_unif := by
    intro z_pt w_pt hz_close hw_close
    have hw_le : ‖w_pt‖ ≤ ‖v‖ + ε' := by
      have htri : ‖w_pt‖ ≤ ‖w_pt - v‖ + ‖v‖ := by simpa using norm_add_le (w_pt - v) v
      linarith
    have htri : ‖z_pt - x‖ ≤ ‖z_pt - (y + t • w_pt)‖ + ‖y - x‖ + t * ‖w_pt‖ := by
      calc ‖z_pt - x‖ = ‖(z_pt - (y + t • w_pt)) + (y - x) + t • w_pt‖ := by abel_nf
        _ ≤ ‖(z_pt - (y + t • w_pt)) + (y - x)‖ + ‖t • w_pt‖ := norm_add_le _ _
        _ ≤ ‖z_pt - (y + t • w_pt)‖ + ‖y - x‖ + t * ‖w_pt‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht0.le]
            linarith [norm_add_le (z_pt - (y + t • w_pt)) (y - x)]
    have ht_bound : t * (‖v‖ + ε' + 8 * ε' / r) < δ_unif / 2 := by
      have h1 : t < δ_unif / (2 * M) := ht_lt.trans_le (min_le_right _ _)
      calc t * (‖v‖ + ε' + 8 * ε' / r) ≤ t * M :=
            mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) ht0.le
        _ < (δ_unif / (2 * M)) * M := mul_lt_mul_of_pos_right h1 hM
        _ = δ_unif / 2 := by field_simp
    have hy_bound : ‖y - x‖ < δ_unif / 2 := hy_norm.trans_le (min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_left hw_le ht0.le]
  have hd_dist_q₀ : max ‖z₁ - (y + t • w₁)‖ ‖z₂ - (y + t • w₂)‖ ≤ t * (8 * ε' / r) := by
    simpa [Prod.dist_eq, dist_eq_norm, q₀] using hdist_q₀
  have hz₁_unif : ‖z₁ - x‖ < δ₁_unif :=
    (hz_near z₁ w₁ ((le_max_left _ _).trans hd_dist_q₀) hw₁_norm).trans_le (min_le_left _ _)
  have hz₂_unif : ‖z₂ - x‖ < δ₂_unif :=
    (hz_near z₂ w₂ ((le_max_right _ _).trans hd_dist_q₀) hw₂_norm).trans_le (min_le_right _ _)
  have hz_eq : z₁ = z₂ :=
    ekeland_pair_eq_of_ball_diff hr (min_le_left _ _) (min_le_right _ _) hs₁u hs₂u hball_r
      hunif₁ hunif₂ hz₁ hz₂ hz₁_unif hz₂_unif hstrict
  subst hz_eq
  refine ⟨t⁻¹ • (z₁ - y), ?_, ?_⟩
  · have h1 : ‖z₁ - (y + t • w₁)‖ ≤ t * (8 * ε' / r) :=
      (le_max_left _ _).trans (by simpa [Prod.dist_eq, dist_eq_norm, q₀] using hdist_q₀)
    have heq_sub : t⁻¹ • (z₁ - y) - v = t⁻¹ • ((z₁ - (y + t • w₁)) + t • (w₁ - v)) := by
      simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]; abel
    rw [heq_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    have htri : ‖(z₁ - (y + t • w₁)) + t • (w₁ - v)‖ ≤ t * (8 * ε' / r + ε') := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      nlinarith
    calc t⁻¹ * ‖(z₁ - (y + t • w₁)) + t • (w₁ - v)‖
        ≤ t⁻¹ * (t * (8 * ε' / r + ε')) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.2 ht0.le)
      _ = 8 * ε' / r + ε' := inv_mul_cancel_left₀ ht0.ne' _
      _ = ε / 2 := by dsimp [ε']; field_simp; ring
      _ < ε := half_lt_self hε
  · rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, add_sub_cancel]
    exact ⟨hz₁, hz₂⟩

/-- Clarke normal cone intersection rule in finite-dimensional inner product spaces: if `S₁` and
`S₂` are closed sets containing `x` and `(-clarkeNormalCone S₁ x) ∩ clarkeNormalCone S₂ x ⊆ {0}`,
then `clarkeNormalCone (S₁ ∩ S₂) x ⊆ clarkeNormalCone S₁ x + clarkeNormalCone S₂ x`. -/
theorem clarkeNormalCone_inter_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {S₁ S₂ : Set H} (hS₁ : IsClosed S₁)
    (hS₂ : IsClosed S₂) {x : H} (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂)
    (hqual : (-clarkeNormalCone S₁ x) ∩ clarkeNormalCone S₂ x ⊆ {0}) :
    clarkeNormalCone (S₁ ∩ S₂) x ⊆ clarkeNormalCone S₁ x + clarkeNormalCone S₂ x := by
  let N₁ : Set H := clarkeNormalCone S₁ x
  let N₂ : Set H := clarkeNormalCone S₂ x
  have hN_conv : Convex ℝ (N₁ + N₂) :=
    (convex_clarkeNormalCone S₁ x).add (convex_clarkeNormalCone S₂ x)
  have hN_closed : IsClosed (N₁ + N₂) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hlim
    choose a ha b hb heq using hu
    have ha_bdd : ∃ M : ℝ, ∀ n : ℕ, ‖a n‖ ≤ M := by
      by_contra! hunbdd
      have hex_sub : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ (k : ℝ) + 1 ≤ ‖a n‖ := fun k ↦ by
        obtain ⟨n, hn⟩ := hunbdd (max (k : ℝ)
          (Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one fun m ↦ ‖a m‖) + 1)
        refine ⟨n, ?_, ?_⟩
        · by_contra! hlt
          have h1 := Finset.le_sup' (fun m ↦ ‖a m‖) (Finset.mem_range.2 (Nat.lt_succ_of_lt hlt))
          linarith [le_max_right (k : ℝ)
            (Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one fun m ↦ ‖a m‖)]
        · by_contra! hlt
          linarith [le_max_left (k : ℝ)
            (Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one fun m ↦ ‖a m‖)]
      let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex_sub 0))
        fun k prev ↦ Classical.choose (hex_sub (prev + 1))
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_succ_le (Classical.choose_spec (hex_sub (φ k + 1))).1
      have hφ_grow : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖a (φ k)‖ := fun k ↦ by
        cases k with
        | zero => exact (Classical.choose_spec (hex_sub 0)).2
        | succ k =>
          have h1 : (φ k : ℝ) + 1 + 1 ≤ ‖a (φ (k + 1))‖ := by
            simpa [φ] using (Classical.choose_spec (hex_sub (φ k + 1))).2
          have h2 : (k : ℝ) + 1 + 1 ≤ (φ k : ℝ) + 1 + 1 := by
            exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ (hφ_mono.id_le k))
          rw [Nat.cast_add_one]
          linarith
      let α : ℕ → ℝ := fun k ↦ ‖a (φ k)‖
      have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by
        linarith [hφ_grow k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      let ā : ℕ → H := fun k ↦ (α k)⁻¹ • a (φ k)
      have hā_sph : ∀ k : ℕ, ā k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (hα_pos k).le), inv_mul_cancel₀ (hα_pos k).ne']
      obtain ⟨ā₀, hā₀_sph, ψ, hψ_mono, hψ_lim⟩ :=
        (isCompact_sphere (0 : H) 1).tendsto_subseq hā_sph
      have hā₀_N₁ : ā₀ ∈ N₁ := (isClosed_clarkeNormalCone S₁ x).mem_of_tendsto hψ_lim
        (Eventually.of_forall fun m ↦ smul_mem_clarkeNormalCone (inv_nonneg.2 (hα_pos _).le) (ha _))
      have hα_inv_lim : Tendsto (fun m : ℕ ↦ (α (ψ m))⁻¹) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro δ hδ
        obtain ⟨K, hK⟩ := exists_nat_gt (δ⁻¹)
        refine ⟨K, fun m hm ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.2 (hα_pos _).le)]
        have hgrow : (K : ℝ) + 1 ≤ α (ψ m) := by
          calc (K : ℝ) + 1 ≤ (ψ m : ℝ) + 1 := by
                exact_mod_cast Nat.succ_le_succ (hm.trans (hψ_mono.id_le m))
            _ ≤ α (ψ m) := hφ_grow (ψ m)
        exact (inv_lt_comm₀ (hα_pos _) hδ).2 (by linarith)
      have hb_scaled_lim : Tendsto (fun m : ℕ ↦ (α (ψ m))⁻¹ • b (φ (ψ m))) atTop (𝓝 (-ā₀)) := by
        have heq_b : ∀ m : ℕ, (α (ψ m))⁻¹ • b (φ (ψ m)) =
            (α (ψ m))⁻¹ • u (φ (ψ m)) - ā (ψ m) := fun m ↦ by
          have hb_eq : b (φ (ψ m)) = u (φ (ψ m)) - a (φ (ψ m)) :=
            eq_sub_of_add_eq' (heq (φ (ψ m)))
          rw [hb_eq, smul_sub]
        simp_rw [heq_b]
        have hu_lim : Tendsto (fun m : ℕ ↦ u (φ (ψ m))) atTop (𝓝 z) :=
          hlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
        simpa using (hα_inv_lim.smul hu_lim).sub hψ_lim
      have hnā₀_N₂ : -ā₀ ∈ N₂ := (isClosed_clarkeNormalCone S₂ x).mem_of_tendsto hb_scaled_lim
        (Eventually.of_forall fun m ↦ smul_mem_clarkeNormalCone (inv_nonneg.2 (hα_pos _).le) (hb _))
      have hā₀_zero : ā₀ = 0 := neg_eq_zero.1 <| Set.mem_singleton_iff.1 <|
        hqual ⟨by rw [Set.mem_neg, neg_neg]; exact hā₀_N₁, hnā₀_N₂⟩
      rw [Metric.mem_sphere, dist_zero_right, hā₀_zero, norm_zero] at hā₀_sph
      norm_num at hā₀_sph
    obtain ⟨M, hM⟩ := ha_bdd
    have ha_ball : ∀ n : ℕ, a n ∈ Metric.closedBall (0 : H) M := fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM n
    obtain ⟨a₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : H) M).tendsto_subseq ha_ball
    have ha₀_N₁ : a₀ ∈ N₁ :=
      (isClosed_clarkeNormalCone S₁ x).mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ ha (φ k))
    have hb_lim : Tendsto (fun k : ℕ ↦ b (φ k)) atTop (𝓝 (z - a₀)) := by
      have heq_b : ∀ k : ℕ, b (φ k) = u (φ k) - a (φ k) :=
        fun k ↦ eq_sub_of_add_eq' (heq (φ k))
      simp_rw [heq_b]
      exact (hlim.comp hφ_mono.tendsto_atTop).sub hφ_lim
    have hb₀_N₂ : z - a₀ ∈ N₂ :=
      (isClosed_clarkeNormalCone S₂ x).mem_of_tendsto hb_lim (Eventually.of_forall fun k ↦ hb (φ k))
    exact ⟨a₀, ha₀_N₁, z - a₀, hb₀_N₂, add_sub_cancel a₀ z⟩
  intro z hz
  rw [mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff] at hz
  by_contra hz_notMem
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hN_conv hN_closed hz_notMem
  let w : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL_eq : ∀ y : H, L y = ⟪y, w⟫_ℝ := fun y ↦ toDual_symm_inner L y
  have h0_mem : (0 : H) ∈ N₁ + N₂ :=
    ⟨0, zero_mem_clarkeNormalCone_iff.2 hx₁, 0, zero_mem_clarkeNormalCone_iff.2 hx₂, add_zero 0⟩
  have hu_pos : 0 < u := by simpa [hL_eq] using hL_lt 0 h0_mem
  have hw_N₁ : w ∈ Metric.polarCone N₁ := by
    rw [Metric.mem_polarCone_iff]
    intro y₁ hy₁
    by_contra! hpos
    have hmem : (((u + 1) / ⟪w, y₁⟫_ℝ) • y₁) ∈ N₁ + N₂ :=
      ⟨_, smul_mem_clarkeNormalCone (by positivity) hy₁,
        0, zero_mem_clarkeNormalCone_iff.2 hx₂, add_zero _⟩
    have h1 := hL_lt _ hmem
    rw [hL_eq, real_inner_smul_left, real_inner_comm y₁ w,
      div_mul_cancel₀ _ (by rw [real_inner_comm]; exact hpos.ne')] at h1
    linarith
  have hw_N₂ : w ∈ Metric.polarCone N₂ := by
    rw [Metric.mem_polarCone_iff]
    intro y₂ hy₂
    by_contra! hpos
    have hmem : (((u + 1) / ⟪w, y₂⟫_ℝ) • y₂) ∈ N₁ + N₂ :=
      ⟨0, zero_mem_clarkeNormalCone_iff.2 hx₁,
        _, smul_mem_clarkeNormalCone (by positivity) hy₂, zero_add _⟩
    have h1 := hL_lt _ hmem
    rw [hL_eq, real_inner_smul_left, real_inner_comm y₂ w,
      div_mul_cancel₀ _ (by rw [real_inner_comm]; exact hpos.ne')] at h1
    linarith
  have hw_T₁ : w ∈ clarkeTangentCone S₁ x := by
    rw [← polarCone_polarCone_of_isClosed_convex_cone
      ⟨0, zero_mem_clarkeTangentCone_iff.2 hx₁⟩ (isClosed_clarkeTangentCone S₁ x)
      (convex_clarkeTangentCone S₁ x) (fun _ hc _ hu ↦ smul_mem_clarkeTangentCone hc hu),
      ← clarkeNormalCone_of_mem hx₁]
    exact hw_N₁
  have hw_T₂ : w ∈ clarkeTangentCone S₂ x := by
    rw [← polarCone_polarCone_of_isClosed_convex_cone
      ⟨0, zero_mem_clarkeTangentCone_iff.2 hx₂⟩ (isClosed_clarkeTangentCone S₂ x)
      (convex_clarkeTangentCone S₂ x) (fun _ hc _ hu ↦ smul_mem_clarkeTangentCone hc hu),
      ← clarkeNormalCone_of_mem hx₂]
    exact hw_N₂
  have hzw : ⟪z, w⟫_ℝ ≤ 0 :=
    hz.2 w (clarkeTangentCone_inter_subset hS₁ hS₂ hx₁ hx₂ hqual ⟨hw_T₁, hw_T₂⟩)
  rw [hL_eq] at hu_lt
  linarith

end IntersectionRule

/-! ### Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def eucl2Basis (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma hasStrictFDerivAt_inner_eucl2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪eucl2Basis i, y⟫_ℝ)
      (innerSL ℝ (eucl2Basis i)) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪eucl2Basis i, y⟫_ℝ) =
      (innerSL ℝ (eucl2Basis i) : EuclideanSpace ℝ (Fin 2) → ℝ) := by ext y; rfl
  rw [heq]; exact (innerSL ℝ (eucl2Basis i)).hasStrictFDerivAt

private lemma isLocallyLipschitzAt_inner_eucl2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    IsLocallyLipschitzAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪eucl2Basis i, y⟫_ℝ) x := by
  refine ⟨‖eucl2Basis i‖, norm_nonneg _, Set.univ, univ_mem, fun y _ z _ ↦ ?_⟩
  change |⟪eucl2Basis i, y⟫_ℝ - ⟪eucl2Basis i, z⟫_ℝ| ≤ ‖eucl2Basis i‖ * ‖y - z‖
  rw [← inner_sub_right]
  exact abs_real_inner_le_norm (eucl2Basis i) (y - z)

/-- Nontrivial witness for `clarkeGradSubdiff_finset_sup'_subset` on `EuclideanSpace ℝ (Fin 2)`
via the pointwise maximum of the two coordinate linear functionals at the origin. -/
theorem exists_nontrivial_clarkeGradSubdiff_finset_sup' :
    ∃ (s : Finset (Fin 2)) (hs : s.Nonempty) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ i ∈ s, IsLocallyLipschitzAt (f i) 0) ∧
        (clarkeGradSubdiff (fun y ↦ s.sup' hs (fun i ↦ f i y)) 0).Nonempty ∧
        clarkeGradSubdiff (fun y ↦ s.sup' hs (fun i ↦ f i y)) 0 ⊆
          convexHull ℝ (⋃ i ∈ s.filter (fun i ↦ f i 0 = s.sup' hs (fun j ↦ f j 0)),
            clarkeGradSubdiff (f i) 0) := by
  let s : Finset (Fin 2) := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y ↦ ⟪eucl2Basis i, y⟫_ℝ
  have hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) 0 := fun i _ ↦ isLocallyLipschitzAt_inner_eucl2 i 0
  refine ⟨s, hs, f, hf, (isLocallyLipschitzAt_finset_sup' hs f hf).nonempty_clarkeGradSubdiff,
    clarkeGradSubdiff_finset_sup'_subset hs f hf⟩

/-- Nontrivial witness for `clarkeNormalCone_sublevel_subset` on `EuclideanSpace ℝ (Fin 2)` for
the coordinate half-space `{y | ⟪e₀, y⟫_ℝ ≤ 0}` at the origin. -/
theorem exists_nontrivial_clarkeNormalCone_sublevel :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsLocallyLipschitzAt g 0 ∧ g 0 = 0 ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∉ clarkeGradSubdiff g 0 ∧
        (clarkeNormalCone {y : EuclideanSpace ℝ (Fin 2) | g y ≤ 0} 0).Nontrivial ∧
        clarkeNormalCone {y : EuclideanSpace ℝ (Fin 2) | g y ≤ 0} 0 ⊆
          {v : EuclideanSpace ℝ (Fin 2) |
            ∃ (c : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)),
              0 ≤ c ∧ ξ ∈ clarkeGradSubdiff g 0 ∧ v = c • ξ} := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪eucl2Basis 0, y⟫_ℝ
  have hg : IsLocallyLipschitzAt g 0 := isLocallyLipschitzAt_inner_eucl2 0 0
  have hg0 : g 0 = 0 := inner_zero_right _
  have hgrad : clarkeGradSubdiff g 0 = {eucl2Basis 0} :=
    (hasStrictFDerivAt_inner_eucl2 0 0).clarkeGradSubdiff_eq_singleton
  have he0_ne : eucl2Basis 0 ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [eucl2Basis] at hval
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ clarkeGradSubdiff g 0 := by
    rw [hgrad, Set.mem_singleton_iff]; exact he0_ne.symm
  have hS_conv : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | g y ≤ 0} :=
    fun y₁ hy₁ y₂ hy₂ a b ha hb _ ↦ by
      change ⟪eucl2Basis 0, a • y₁ + b • y₂⟫_ℝ ≤ 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hy₁)
        (mul_nonpos_of_nonneg_of_nonpos hb hy₂)
  have hxS : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {y : EuclideanSpace ℝ (Fin 2) | g y ≤ 0} := by
    simp [g]
  have he0_mem : eucl2Basis 0 ∈ clarkeNormalCone {y : EuclideanSpace ℝ (Fin 2) | g y ≤ 0} 0 := by
    rw [clarkeNormalCone_eq_convexNormalCone hS_conv hxS]
    exact ⟨hxS, fun y hy ↦ by simpa [g] using hy⟩
  refine ⟨g, hg, hg0, h0,
    ⟨0, zero_mem_clarkeNormalCone_iff.2 hxS, eucl2Basis 0, he0_mem, he0_ne.symm⟩,
    clarkeNormalCone_sublevel_subset hg hg0 h0⟩

/-- Nontrivial witness for `clarkeNormalCone_inter_subset` on `EuclideanSpace ℝ (Fin 2)` via two
orthogonal coordinate half-spaces intersecting in the nonpositive quadrant at the origin. -/
theorem exists_nontrivial_clarkeNormalCone_inter :
    ∃ (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))),
      IsClosed S₁ ∧ IsClosed S₂ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ S₁ ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ S₂ ∧
        (-clarkeNormalCone S₁ 0) ∩ clarkeNormalCone S₂ 0 ⊆ {0} ∧
        (clarkeNormalCone (S₁ ∩ S₂) 0).Nontrivial ∧
        clarkeNormalCone (S₁ ∩ S₂) 0 ⊆ clarkeNormalCone S₁ 0 + clarkeNormalCone S₂ 0 := by
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | ⟪eucl2Basis 0, y⟫_ℝ ≤ 0}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {y | ⟪eucl2Basis 1, y⟫_ℝ ≤ 0}
  have hS₁ : IsClosed S₁ := isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hx₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S₁ := by simp [S₁]
  have hx₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S₂ := by simp [S₂]
  have hsub₁ : clarkeNormalCone S₁ 0 ⊆ {v | ∃ c : ℝ, 0 ≤ c ∧ v = c • eucl2Basis 0} := by
    intro v hv
    have h1 := clarkeNormalCone_sublevel_subset (isLocallyLipschitzAt_inner_eucl2 0 0)
      (inner_zero_right _) (by
        rw [(hasStrictFDerivAt_inner_eucl2 0 0).clarkeGradSubdiff_eq_singleton,
          Set.mem_singleton_iff]
        intro h0
        have hval := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
        simp [eucl2Basis] at hval) hv
    obtain ⟨c, ξ, hc, hξ, rfl⟩ := h1
    rw [(hasStrictFDerivAt_inner_eucl2 0 0).clarkeGradSubdiff_eq_singleton,
      Set.mem_singleton_iff] at hξ
    exact ⟨c, hc, by rw [hξ]⟩
  have hsub₂ : clarkeNormalCone S₂ 0 ⊆ {v | ∃ c : ℝ, 0 ≤ c ∧ v = c • eucl2Basis 1} := by
    intro v hv
    have h1 := clarkeNormalCone_sublevel_subset (isLocallyLipschitzAt_inner_eucl2 1 0)
      (inner_zero_right _) (by
        rw [(hasStrictFDerivAt_inner_eucl2 1 0).clarkeGradSubdiff_eq_singleton,
          Set.mem_singleton_iff]
        intro h0
        have hval := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0
        simp [eucl2Basis] at hval) hv
    obtain ⟨c, ξ, hc, hξ, rfl⟩ := h1
    rw [(hasStrictFDerivAt_inner_eucl2 1 0).clarkeGradSubdiff_eq_singleton,
      Set.mem_singleton_iff] at hξ
    exact ⟨c, hc, by rw [hξ]⟩
  have hqual : (-clarkeNormalCone S₁ 0) ∩ clarkeNormalCone S₂ 0 ⊆ {0} := by
    rintro v ⟨hv₁, hv₂⟩
    obtain ⟨c₁, _, hc₁⟩ := hsub₁ (Set.mem_neg.1 hv₁)
    obtain ⟨c₂, _, hc₂⟩ := hsub₂ hv₂
    have hv_eq : -(c₁ • eucl2Basis 0) = c₂ • eucl2Basis 1 := by rw [← hc₁, neg_neg, hc₂]
    have hcoord0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hv_eq
    have he0 : (eucl2Basis 0).ofLp 0 = 1 := by simp [eucl2Basis]
    have he1 : (eucl2Basis 1).ofLp 0 = 0 := by simp [eucl2Basis]
    change -(c₁ * (eucl2Basis 0).ofLp 0) = c₂ * (eucl2Basis 1).ofLp 0 at hcoord0
    rw [he0, he1, mul_one, mul_zero, neg_eq_zero] at hcoord0
    rw [hcoord0, zero_smul, neg_zero] at hv_eq
    rw [Set.mem_singleton_iff, hc₂, ← hv_eq]
  have hS₁_conv : Convex ℝ S₁ := fun y₁ hy₁ y₂ hy₂ a b ha hb _ ↦ by
    change ⟪eucl2Basis 0, a • y₁ + b • y₂⟫_ℝ ≤ 0
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hy₁) (mul_nonpos_of_nonneg_of_nonpos hb hy₂)
  have hS₂_conv : Convex ℝ S₂ := fun y₁ hy₁ y₂ hy₂ a b ha hb _ ↦ by
    change ⟪eucl2Basis 1, a • y₁ + b • y₂⟫_ℝ ≤ 0
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hy₁) (mul_nonpos_of_nonneg_of_nonpos hb hy₂)
  have he0_inter : eucl2Basis 0 ∈ clarkeNormalCone (S₁ ∩ S₂) 0 := by
    rw [clarkeNormalCone_eq_convexNormalCone (hS₁_conv.inter hS₂_conv) ⟨hx₁, hx₂⟩]
    exact ⟨⟨hx₁, hx₂⟩, fun y ⟨hy₁, _⟩ ↦ by simpa [S₁] using hy₁⟩
  have he0_ne : eucl2Basis 0 ≠ 0 := by
    intro h0
    have hval := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    simp [eucl2Basis] at hval
  refine ⟨S₁, S₂, hS₁, hS₂, hx₁, hx₂, hqual,
    ⟨0, zero_mem_clarkeNormalCone_iff.2 ⟨hx₁, hx₂⟩, eucl2Basis 0, he0_inter, he0_ne.symm⟩,
    clarkeNormalCone_inter_subset hS₁ hS₂ hx₁ hx₂ hqual⟩

end Witnesses

end VariationalAnalysis
