module

public import PaperLib.Geometry.Convex.Epigraph.Recession
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Recession Semigroups, Order Cancellation, and the Robinson and MRH Embeddings

Closedness and recession invariance of Minkowski sums of closed convex sets sharing a common
recession cone `V`, Minkowski order cancellation laws `(olc)` for bounded closed convex sets in
normed spaces and for unbounded closed convex sets in finite-dimensional Euclidean spaces, bundled
cancellative `ℝ≥0`-semimodules `Convex.RecessionConvexSet` and `Convex.BoundedConvexSet`, and
vector-space completions via Robinson's Embedding Theorem and Minkowski–Rådström–Hörmander spaces.

## Main declarations

- `Convex.isClosed_add_of_recessionCone_eq`, `Convex.recessionCone_add_of_recessionCone_eq`:
  closedness and recession-cone invariance of `A + B` for nonempty closed convex sets sharing a
  common recession cone `V` in a finite-dimensional real inner product space.
- `Convex.subset_of_add_subset_closure_add_of_isBounded`,
  `Convex.subset_of_add_subset_add_of_recessionCone_eq`: Minkowski order cancellation `(olc)` for
  bounded closed convex sets in normed spaces and shared-recession closed convex sets in
  finite-dimensional real inner product spaces.
- `Convex.RecessionConvexSet`, `Convex.BoundedConvexSet`: bundled cancellative
  `ℝ≥0`-semimodules of closed convex sets sharing recession cone `V` and of nonempty closed bounded
  convex sets, with `SetLike`, `PartialOrder`, `AddCommMonoid`, `IsCancelAdd`,
  `add_le_add_iff_right`, `Module ℝ≥0`, and `@[simp]` carrier APIs.
- `Convex.GrothendieckSpace`, `Convex.RobinsonSpace`, `Convex.robinsonEmbed`,
  `Convex.RobinsonSpace.lift`: Grothendieck–Robinson vector space completion of
  `RecessionConvexSet V`, injective additive `ℝ≥0`-homogeneous embedding, and universal linear
  factoring property.
- `Convex.MRHSpace`, `Convex.mrhEmbed`, `Convex.MRHSpace.lift`: Minkowski–Rådström–Hörmander
  vector space completion of `BoundedConvexSet E`, injective additive `ℝ≥0`-homogeneous embedding,
  and universal linear factoring property.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic helpers -/

private lemma mem_recessionCone_of_tendsto_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set F} (hclosed : IsClosed K) (hconv : Convex ℝ K) {p w : F} (hp : p ∈ K)
    {y : ℕ → F} (hy : ∀ k, y k ∈ K) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hw : Tendsto (fun k ↦ (r k)⁻¹ • y k) atTop (𝓝 w)) :
    w ∈ Set.recessionCone ℝ K := by
  refine mem_recessionCone_of_ray_mem hconv hclosed hp fun t ht ↦ ?_
  have h1sub : Tendsto (fun k ↦ (1 - t / r k) • p) atTop (𝓝 ((1 - (0 : ℝ)) • p)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hr)).smul tendsto_const_nhds
  have hlim : Tendsto (fun k ↦ (1 - t / r k) • p + t • ((r k)⁻¹ • y k)) atTop (𝓝 (p + t • w)) := by
    simpa using h1sub.add (tendsto_const_nhds.smul hw)
  refine hclosed.mem_of_tendsto hlim ?_
  filter_upwards [hr.eventually_ge_atTop (max t 1)] with k hk
  have hrpos : 0 < r k := lt_of_lt_of_le (by positivity) hk
  rw [show (1 - t / r k) • p + t • ((r k)⁻¹ • y k) = (1 - t / r k) • p + (t / r k) • y k by
    rw [smul_smul, div_eq_mul_inv]]
  exact hconv hp (hy k) (sub_nonneg.mpr ((div_le_one hrpos).mpr (le_trans (le_max_left t 1) hk)))
    (div_nonneg ht hrpos.le) (by ring)

private lemma sub_starProjection_orthogonal_mem_lineality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (x : E) :
    x - (linealitySpace K)ᗮ.starProjection x ∈ linealitySpace K := by
  rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
  exact (linealitySpace K).starProjection_apply_mem x

private lemma bddAbove_image_of_recessionCone_subspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : PointedCone ℝ E} {K : Set E} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKconv : Convex ℝ K) (hKV : Set.recessionCone ℝ K = V)
    (hsub : (V : Set E) ∩ ((linealitySpace (V : Set E))ᗮ : Set E) = {0})
    {φ : StrongDual ℝ E} (hφL : ∀ v ∈ linealitySpace (V : Set E), φ v = 0) :
    BddAbove (φ '' K) := by
  set L := linealitySpace (V : Set E)
  have hLK : linealitySpace K = L := by rw [← linealitySpace_recessionCone K, hKV]
  set SK : Set E := K ∩ (Lᗮ : Set E)
  obtain ⟨x₀, hx₀⟩ := hKne; have hKne' : K.Nonempty := ⟨x₀, hx₀⟩
  have hSK_ne : SK.Nonempty := ⟨Lᗮ.starProjection x₀,
    ⟨hLK ▸ (mem_iff_starProjection_orthogonal_linealitySpace K x₀).mp hx₀,
      Lᗮ.starProjection_apply_mem x₀⟩⟩
  have hSK_rec : (Set.recessionCone ℝ SK : Set E) = {0} := by
    have hrec : (Set.recessionCone ℝ (K ∩ (Lᗮ : Set E)) : Set E) =
        (Set.recessionCone ℝ K : Set E) ∩ (Lᗮ : Set E) := by
      simpa [hLK] using recessionCone_inter_orthogonal_linealitySpace hKne'
    rw [hKV] at hrec; exact hrec.trans hsub
  have hSK_bdd : Bornology.IsBounded SK := by
    by_contra hunbdd
    obtain ⟨w, hw, hw0⟩ := exists_nonzero_mem_recessionCone_of_not_isBounded
      (hKconv.inter Lᗮ.convex) (hKc.inter Lᗮ.isClosed_of_finiteDimensional) hSK_ne hunbdd
    exact hw0 (Set.mem_singleton_iff.mp (hSK_rec ▸ hw))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hSK_bdd
  refine ⟨‖φ‖ * max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hproj : Lᗮ.starProjection x ∈ SK :=
    ⟨hLK ▸ (mem_iff_starProjection_orthogonal_linealitySpace K x).mp hx,
      Lᗮ.starProjection_apply_mem x⟩
  have hfeq : φ x = φ (Lᗮ.starProjection x) := by
    have hz : φ (x - Lᗮ.starProjection x) = 0 :=
      hφL _ (hLK ▸ sub_starProjection_orthogonal_mem_lineality K x)
    rwa [map_sub, sub_eq_zero] at hz
  rw [hfeq]
  calc φ (Lᗮ.starProjection x) ≤ ‖φ (Lᗮ.starProjection x)‖ := le_abs_self _
    _ ≤ ‖φ‖ * ‖Lᗮ.starProjection x‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * max R 0 :=
        mul_le_mul_of_nonneg_left ((hR _ hproj).trans (le_max_left R 0)) (norm_nonneg φ)

private lemma bddAbove_image_of_neg_on_recession
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : PointedCone ℝ E} {K : Set E} (hKc : IsClosed K)
    (hKconv : Convex ℝ K) (hKV : Set.recessionCone ℝ K = V)
    {φ : StrongDual ℝ E} (hφL : ∀ v ∈ linealitySpace (V : Set E), φ v = 0)
    (hφneg : ∀ w ∈ (V : Set E) ∩ ((linealitySpace (V : Set E))ᗮ : Set E),
      w ≠ 0 → φ w < 0) :
    BddAbove (φ '' K) := by
  by_contra hnbdd
  set L := linealitySpace (V : Set E)
  have hLK : linealitySpace K = L := by rw [← linealitySpace_recessionCone K, hKV]
  have hex : ∀ k : ℕ, ∃ x ∈ K, (k : ℝ) + 1 < φ x := fun k ↦ by
    by_contra h; push Not at h
    exact hnbdd ⟨(k : ℝ) + 1, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  choose x hxK hxφ using hex
  let y : ℕ → E := fun k ↦ Lᗮ.starProjection (x k)
  have hyK : ∀ k : ℕ, y k ∈ K := fun k ↦ by
    have hp := (mem_iff_starProjection_orthogonal_linealitySpace K (x k)).mp (hxK k)
    rwa [hLK] at hp
  have hyφ : ∀ k : ℕ, (k : ℝ) + 1 < φ (y k) := fun k ↦ by
    have hdiff : x k - y k ∈ L := by
      dsimp only [y]; rw [← hLK]; exact sub_starProjection_orthogonal_mem_lineality K (x k)
    have hzero : φ (x k - y k) = 0 := hφL _ hdiff
    rw [map_sub, sub_eq_zero] at hzero; simpa [← hzero] using hxφ k
  have hφ_pos : 0 < ‖φ‖ := by
    have h0 : (1 : ℝ) < φ (y 0) := by simpa using hyφ 0
    have hle : φ (y 0) ≤ ‖φ‖ * ‖y 0‖ := (le_abs_self _).trans (φ.le_opNorm _)
    by_contra hle0
    have h0' : ‖φ‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg φ)
    rw [h0', zero_mul] at hle; linarith
  have hy_norm_pos : ∀ k : ℕ, 0 < ‖y k‖ := fun k ↦
    (mul_pos_iff_of_pos_left hφ_pos).mp
      (lt_trans (by positivity) (lt_of_lt_of_le (hyφ k) ((le_abs_self _).trans (φ.le_opNorm _))))
  have hy_tendsto : Tendsto (fun k ↦ ‖y k‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) ((tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).atTop_div_const hφ_pos)
    rw [div_le_iff₀' hφ_pos]; exact ((hyφ k).le).trans ((le_abs_self _).trans (φ.le_opNorm _))
  let u : ℕ → E := fun k ↦ ‖y k‖⁻¹ • y k
  have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hy_norm_pos k)), inv_mul_cancel₀ (hy_norm_pos k).ne']
  obtain ⟨w, hwSphere, ψ, hψmono, hψtend⟩ := (isCompact_sphere (0 : E) 1).isSeqCompact hu_sphere
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hwSphere
  have hwL : w ∈ (Lᗮ : Set E) := Lᗮ.isClosed_of_finiteDimensional.mem_of_tendsto hψtend
    (Eventually.of_forall fun k ↦ Lᗮ.smul_mem _ (Lᗮ.starProjection_apply_mem (x (ψ k))))
  have hwV : w ∈ (V : Set E) := by
    rw [← hKV]; exact mem_recessionCone_of_tendsto_smul hKc hKconv (hyK (ψ 0))
      (fun k ↦ hyK (ψ k)) (hy_tendsto.comp hψmono.tendsto_atTop) hψtend
  have hφw_nonneg : 0 ≤ φ w := by
    refine ge_of_tendsto (φ.continuous.continuousAt.tendsto.comp hψtend)
      (Eventually.of_forall fun k ↦ ?_)
    change 0 ≤ φ (‖y (ψ k)‖⁻¹ • y (ψ k)); rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (hy_norm_pos (ψ k)).le)
      (lt_trans (by positivity) (hyφ (ψ k))).le
  exact absurd (hφneg w ⟨hwV, hwL⟩ hw0) (not_lt.mpr hφw_nonneg)

private lemma exists_neg_inner_orthogonal_lineality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : PointedCone ℝ E} (hVclosed : IsClosed (V : Set E))
    (hne : (V : Set E) ∩ ((linealitySpace (V : Set E))ᗮ : Set E) ≠ {0}) :
    ∃ n ∈ (linealitySpace (V : Set E))ᗮ,
      ∀ w ∈ (V : Set E) ∩ ((linealitySpace (V : Set E))ᗮ : Set E), w ≠ 0 → ⟪n, w⟫_ℝ < 0 := by
  set L := linealitySpace (V : Set E)
  set C : Set E := (V : Set E) ∩ (Lᗮ : Set E)
  have hC_pointed : C ∩ -C = {0} := by
    have hline := linealitySpace_inter_orthogonal_eq_bot (K := (V : Set E)) ⟨0, V.zero_mem⟩
    rw [linealitySpace_eq_bot_iff_inter_neg,
      recessionCone_inter_orthogonal_linealitySpace (K := (V : Set E)) ⟨0, V.zero_mem⟩,
      PointedCone.recessionCone_coe] at hline
    exact hline
  obtain ⟨n', ⟨_, hn'dual⟩, hn'pos⟩ :=
    exists_mem_intrinsicInterior_inter_intrinsicInterior_dualCone Lᗮ
      (hVclosed.inter Lᗮ.isClosed_of_finiteDimensional) (V.convex.inter Lᗮ.convex)
      Set.inter_subset_right (fun c hc t ht ↦ ⟨V.smul_mem ht hc.1, Lᗮ.smul_mem t hc.2⟩)
      hne hC_pointed
  refine ⟨-n', Lᗮ.neg_mem ((mem_dualCone).mp (intrinsicInterior_subset hn'dual)).1,
    fun w hw hw0 ↦ ?_⟩
  rw [inner_neg_left]; exact neg_lt_zero.mpr (hn'pos w hw hw0)

private lemma nonpos_recession_and_zero_lineality_of_upper_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {V : PointedCone ℝ E} (hKV : Set.recessionCone ℝ K = V)
    {k₀ : E} (hk₀ : k₀ ∈ K) {f : StrongDual ℝ E} {u : ℝ} (hfK : ∀ x ∈ K, f x < u) :
    (∀ v ∈ V, f v ≤ 0) ∧ (∀ v ∈ linealitySpace (V : Set E), f v = 0) := by
  have hnonpos : ∀ v ∈ V, f v ≤ 0 := fun v hv ↦ by
    by_contra hv_pos; push Not at hv_pos
    have hlt := hfK _ (Set.mem_recessionCone.mp (hKV ▸ hv) k₀ hk₀
      (max 0 ((u - f k₀) / f v) + 1) (by positivity))
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have h1 : u - f k₀ ≤ max 0 ((u - f k₀) / f v) * f v := by
      calc u - f k₀ = ((u - f k₀) / f v) * f v := (div_mul_cancel₀ _ hv_pos.ne').symm
        _ ≤ max 0 ((u - f k₀) / f v) * f v :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hv_pos.le
    nlinarith
  refine ⟨hnonpos, fun v hv ↦ ?_⟩
  have h1 := hnonpos v (PointedCone.recessionCone_coe V ▸ (mem_linealitySpace.mp hv).1)
  have h2 : -f v ≤ 0 := by
    simpa using hnonpos (-v) (PointedCone.recessionCone_coe V ▸ (mem_linealitySpace.mp hv).2)
  linarith

private lemma closure_add_eq_closure_add_left
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] (S T : Set E) :
    closure (closure S + T) = closure (S + T) := by
  refine subset_antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (add_subset_add_right subset_closure))
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hmap : (fun x : E ↦ x + b) '' closure S ⊆ closure ((fun x : E ↦ x + b) '' S) :=
    image_closure_subset_closure_image (continuous_id.add continuous_const)
  exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, b, hb, rfl⟩) (hmap ⟨a, ha, rfl⟩)

/-! ### Closedness, recession invariance, and Minkowski order cancellation -/

section RawSetTheorems

/-- The Minkowski sum `A + B` of two nonempty closed convex sets in a finite-dimensional real inner
product space sharing the same recession cone `V` is closed. -/
theorem isClosed_add_of_recessionCone_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} (hAne : A.Nonempty) (hAc : IsClosed A) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    {V : PointedCone ℝ E} (hAV : Set.recessionCone ℝ A = V) (hBV : Set.recessionCone ℝ B = V) :
    IsClosed (A + B) := by
  set L := linealitySpace (V : Set E)
  have hLA : linealitySpace A = L := by rw [← linealitySpace_recessionCone A, hAV]
  have hLB : linealitySpace B = L := by rw [← linealitySpace_recessionCone B, hBV]
  set SA : Set E := A ∩ (Lᗮ : Set E); set SB : Set E := B ∩ (Lᗮ : Set E)
  have hSA_closed : IsClosed SA := hAc.inter Lᗮ.isClosed_of_finiteDimensional
  have hSB_closed : IsClosed SB := hBc.inter Lᗮ.isClosed_of_finiteDimensional
  have hSA_rec : (Set.recessionCone ℝ SA : Set E) = (V : Set E) ∩ (Lᗮ : Set E) := by
    have h : (Set.recessionCone ℝ (A ∩ (Lᗮ : Set E)) : Set E) =
        (Set.recessionCone ℝ A : Set E) ∩ (Lᗮ : Set E) := by
      simpa [hLA] using recessionCone_inter_orthogonal_linealitySpace hAne
    rwa [hAV] at h
  have hSB_rec : (Set.recessionCone ℝ SB : Set E) = (V : Set E) ∩ (Lᗮ : Set E) := by
    have h : (Set.recessionCone ℝ (B ∩ (Lᗮ : Set E)) : Set E) =
        (Set.recessionCone ℝ B : Set E) ∩ (Lᗮ : Set E) := by
      simpa [hLB] using recessionCone_inter_orthogonal_linealitySpace hBne
    rwa [hBV] at h
  have hAB_eq : A + B = Lᗮ.starProjection ⁻¹' (SA + SB) := by
    ext x; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; rw [mem_preimage, map_add]
      exact ⟨Lᗮ.starProjection a,
        ⟨hLA ▸ (mem_iff_starProjection_orthogonal_linealitySpace A a).mp ha,
          Lᗮ.starProjection_apply_mem a⟩,
        Lᗮ.starProjection b,
        ⟨hLB ▸ (mem_iff_starProjection_orthogonal_linealitySpace B b).mp hb,
          Lᗮ.starProjection_apply_mem b⟩, rfl⟩
    · rintro ⟨a₀, ha₀, b₀, hb₀, hsum⟩
      have hx' : x = a₀ + (b₀ + L.starProjection x) := by
        calc x = Lᗮ.starProjection x + L.starProjection x := by
              rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
          _ = (a₀ + b₀) + L.starProjection x := by rw [← hsum]
          _ = a₀ + (b₀ + L.starProjection x) := add_assoc _ _ _
      have hb_mem : b₀ + L.starProjection x ∈ B := by
        have hl : L.starProjection x ∈ linealitySpace B := hLB ▸ L.starProjection_apply_mem x
        simpa using (mem_linealitySpace_iff_forall.mp hl) b₀ hb₀.1 1
      rw [hx']; exact ⟨a₀, ha₀.1, b₀ + L.starProjection x, hb_mem, rfl⟩
  have hSA_SB_closed : IsClosed (SA + SB) := by
    rw [← closure_subset_iff_isClosed]; intro x hx
    obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hx
    choose a ha b hb hzab using fun k : ℕ ↦ show ∃ a ∈ SA, ∃ b ∈ SB, a + b = z k from hz_mem k
    by_cases hbdd : ∃ M : ℝ, ∃ᶠ k in atTop, ‖a k‖ ≤ M
    · obtain ⟨M, hM⟩ := hbdd; obtain ⟨φ, hφmono, hφM⟩ := extraction_of_frequently_atTop hM
      obtain ⟨a₀, -, ψ, hψmono, hψlim⟩ :=
        (isCompact_closedBall (0 : E) M).isSeqCompact fun k ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hφM k
      have hblim : Tendsto (fun k ↦ b (φ (ψ k))) atTop (𝓝 (x - a₀)) := by
        have heq : (fun k ↦ b (φ (ψ k))) = fun k ↦ z (φ (ψ k)) - a (φ (ψ k)) :=
          funext fun k ↦ eq_sub_of_add_eq' (hzab (φ (ψ k)))
        rw [heq]; exact (hz_lim.comp (hφmono.comp hψmono).tendsto_atTop).sub hψlim
      exact ⟨a₀, hSA_closed.mem_of_tendsto hψlim (Eventually.of_forall fun k ↦ ha (φ (ψ k))),
        x - a₀, hSB_closed.mem_of_tendsto hblim (Eventually.of_forall fun k ↦ hb (φ (ψ k))),
        add_sub_cancel a₀ x⟩
    · have hnorm_tendsto : Tendsto (fun k ↦ ‖a k‖) atTop atTop := tendsto_atTop.mpr fun M ↦ by
        have hev : ∀ᶠ k in atTop, M < ‖a k‖ := by
          simpa [not_frequently] using fun h ↦ hbdd ⟨M, h⟩
        exact hev.mono fun _ hk ↦ hk.le
      have hgev := hnorm_tendsto.eventually_ge_atTop (1 : ℝ)
      rw [eventually_atTop] at hgev; obtain ⟨N₀, hN₀⟩ := hgev
      let a' : ℕ → E := fun k ↦ a (k + N₀); let b' : ℕ → E := fun k ↦ b (k + N₀)
      let z' : ℕ → E := fun k ↦ z (k + N₀)
      have ha'_pos : ∀ k, 0 < ‖a' k‖ := fun k ↦
        lt_of_lt_of_le zero_lt_one (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
      let u : ℕ → E := fun k ↦ ‖a' k‖⁻¹ • a' k
      obtain ⟨w, hwSphere, φ, hφmono, hφtend⟩ :=
        (isCompact_sphere (0 : E) 1).isSeqCompact (x := u) fun k ↦ by
          dsimp only [u]; rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (ha'_pos k)), inv_mul_cancel₀ (ha'_pos k).ne']
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hwSphere
      have hr_tend : Tendsto (fun k ↦ ‖a' (φ k)‖) atTop atTop :=
        (hnorm_tendsto.comp (tendsto_add_atTop_nat N₀)).comp hφmono.tendsto_atTop
      have hwSA : w ∈ Set.recessionCone ℝ SA :=
        mem_recessionCone_of_tendsto_smul hSA_closed (hAconv.inter Lᗮ.convex) (ha (φ 0 + N₀))
          (fun k ↦ ha (φ k + N₀)) hr_tend hφtend
      have hz'_lim : Tendsto (fun k ↦ ‖a' (φ k)‖⁻¹ • z' (φ k)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hr_tend).smul
          ((hz_lim.comp (tendsto_add_atTop_nat N₀)).comp hφmono.tendsto_atTop)
      have hb'_lim : Tendsto (fun k ↦ ‖a' (φ k)‖⁻¹ • b' (φ k)) atTop (𝓝 (-w)) := by
        have heq : (fun k ↦ ‖a' (φ k)‖⁻¹ • b' (φ k)) =
            fun k ↦ ‖a' (φ k)‖⁻¹ • z' (φ k) - u (φ k) := funext fun k ↦ by
          dsimp [z', b', u]; rw [← hzab (φ k + N₀), smul_add, add_sub_cancel_left]
        rw [heq]; simpa using hz'_lim.sub hφtend
      have hnw_mem : -w ∈ (Set.recessionCone ℝ SA : Set E) := by
        rw [hSA_rec, ← hSB_rec]
        exact mem_recessionCone_of_tendsto_smul hSB_closed (hBconv.inter Lᗮ.convex) (hb (φ 0 + N₀))
          (fun k ↦ hb (φ k + N₀)) hr_tend hb'_lim
      have hw_line : w ∈ linealitySpace SA := mem_linealitySpace.mpr ⟨hwSA, hnw_mem⟩
      have hline_bot : linealitySpace SA = ⊥ := by
        simpa [SA, hLA] using linealitySpace_inter_orthogonal_eq_bot hAne
      rw [hline_bot] at hw_line; exact absurd hw_line hw0
  rw [hAB_eq]; exact hSA_SB_closed.preimage Lᗮ.starProjection.continuous

/-- The Minkowski sum `A + B` of two nonempty closed convex sets in a finite-dimensional real inner
product space sharing the same recession cone `V` has recession cone `V`. -/
theorem recessionCone_add_of_recessionCone_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} (hAne : A.Nonempty) (hAc : IsClosed A) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBc : IsClosed B) (hBconv : Convex ℝ B)
    {V : PointedCone ℝ E} (hAV : Set.recessionCone ℝ A = V) (hBV : Set.recessionCone ℝ B = V) :
    Set.recessionCone ℝ (A + B) = V := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · intro w hw; by_contra hwV
    have hVclosed : IsClosed (V : Set E) := hAV ▸ Set.isClosed_recessionCone hAc
    obtain ⟨f, u, hfV, hfw⟩ := geometric_hahn_banach_closed_point V.convex hVclosed hwV
    have hu_pos : 0 < u := by simpa using hfV 0 V.zero_mem
    obtain ⟨hfV_nonpos, hfL⟩ :=
      nonpos_recession_and_zero_lineality_of_upper_bound (PointedCone.recessionCone_coe V)
        V.zero_mem hfV
    set L := linealitySpace (V : Set E)
    have hfind : ∃ g : StrongDual ℝ E, BddAbove (g '' A) ∧ BddAbove (g '' B) ∧ 0 < g w := by
      by_cases hC0 : (V : Set E) ∩ (Lᗮ : Set E) = {0}
      · exact ⟨f, bddAbove_image_of_recessionCone_subspace hAne hAc hAconv hAV hC0 hfL,
          bddAbove_image_of_recessionCone_subspace hBne hBc hBconv hBV hC0 hfL,
          lt_trans hu_pos hfw⟩
      · obtain ⟨n, hnL, hn_neg⟩ := exists_neg_inner_orthogonal_lineality hVclosed hC0
        have hfw_pos : 0 < f w := lt_trans hu_pos hfw
        set ε : ℝ := f w / (2 * (|⟪n, w⟫_ℝ| + 1))
        have hε_pos : 0 < ε := div_pos hfw_pos (by positivity)
        let g : StrongDual ℝ E := f + ε • innerSL ℝ n
        have hgL : ∀ v ∈ L, g v = 0 := fun v hv ↦ by
          change f v + ε * ⟪n, v⟫_ℝ = 0
          rw [hfL v hv, zero_add, real_inner_comm, (Submodule.mem_orthogonal L n).mp hnL v hv,
            mul_zero]
        have hg_neg : ∀ z ∈ (V : Set E) ∩ (Lᗮ : Set E), z ≠ 0 → g z < 0 := fun z hz hz0 ↦ by
          change f z + ε * ⟪n, z⟫_ℝ < 0
          have hfz : f z ≤ 0 := hfV_nonpos z hz.1; have hnz : ⟪n, z⟫_ℝ < 0 := hn_neg z hz hz0
          nlinarith
        have hgw : 0 < g w := by
          change 0 < f w + ε * ⟪n, w⟫_ℝ
          have hbound : ε * |⟪n, w⟫_ℝ| < f w / 2 := by
            dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
            have h1 : |⟪n, w⟫_ℝ| < |⟪n, w⟫_ℝ| + 1 := lt_add_one _; nlinarith
          have hneg : -(ε * |⟪n, w⟫_ℝ|) ≤ ε * ⟪n, w⟫_ℝ := by
            rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le (⟪n, w⟫_ℝ)) hε_pos.le
          linarith
        exact ⟨g, bddAbove_image_of_neg_on_recession hAc hAconv hAV hgL hg_neg,
          bddAbove_image_of_neg_on_recession hBc hBconv hBV hgL hg_neg, hgw⟩
    obtain ⟨g, ⟨MA, hMA⟩, ⟨MB, hMB⟩, hgw_pos⟩ := hfind
    obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨b₀, hb₀⟩ := hBne
    set t : ℝ := max 0 ((MA + MB - g (a₀ + b₀) + 1) / g w)
    obtain ⟨a₁, ha₁, b₁, hb₁, hsum⟩ :=
      Set.mem_recessionCone.mp hw (a₀ + b₀) ⟨a₀, ha₀, b₀, hb₀, rfl⟩ t (le_max_left 0 _)
    have hle : g ((a₀ + b₀) + t • w) ≤ MA + MB := by
      rw [show (a₀ + b₀) + t • w = a₁ + b₁ from hsum.symm, map_add]
      exact add_le_add (hMA ⟨a₁, ha₁, rfl⟩) (hMB ⟨b₁, hb₁, rfl⟩)
    rw [map_add, map_smul, smul_eq_mul] at hle
    have hmul : MA + MB - g (a₀ + b₀) + 1 ≤ t * g w := (div_le_iff₀ hgw_pos).mp (le_max_right 0 _)
    linarith
  · rw [Set.mem_recessionCone]; rintro _ ⟨a, ha, b, hb, rfl⟩ t ht; rw [add_right_comm]
    exact ⟨a + t • v, Set.mem_recessionCone.mp (hAV ▸ hv) a ha t ht, b, hb, rfl⟩

/-- **Minkowski order cancellation `(olc)` for bounded sets**: in any real normed space, if `B` is
nonempty and bounded and `C` is closed and convex, then `A + B ⊆ closure (B + C)` implies `A ⊆ C`.
-/
theorem subset_of_add_subset_closure_add_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C : Set E} (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B)
    (hCc : IsClosed C) (hCconv : Convex ℝ C) (hsub : A + B ⊆ closure (B + C)) :
    A ⊆ C := by
  intro a₀ ha₀; by_contra ha₀C
  obtain ⟨f, u, hfC, hfa₀⟩ := geometric_hahn_banach_closed_point hCconv hCc ha₀C
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hBbdd
  have hfb_bdd : BddAbove (f '' B) := ⟨‖f‖ * max R 0, by
    rintro _ ⟨b, hb, rfl⟩
    calc f b ≤ ‖f b‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖b‖ := f.le_opNorm b
      _ ≤ ‖f‖ * max R 0 := mul_le_mul_of_nonneg_left
          ((hR b hb).trans (le_max_left R 0)) (norm_nonneg f)⟩
  set S : ℝ := sSup (f '' B)
  obtain ⟨_, ⟨b₀, hb₀, rfl⟩, hfb₀⟩ :=
    exists_lt_of_lt_csSup (hBne.image f) (sub_lt_self S (by linarith : 0 < (f a₀ - u) / 2))
  have hcl : f (a₀ + b₀) ∈ closure (f '' (B + C)) :=
    image_closure_subset_closure_image f.continuous ⟨a₀ + b₀, hsub ⟨a₀, ha₀, b₀, hb₀, rfl⟩, rfl⟩
  have himg_le : f '' (B + C) ⊆ Set.Iic (S + u) := by
    rintro _ ⟨_, ⟨b₁, hb₁, c₁, hc₁, rfl⟩, rfl⟩
    rw [Set.mem_Iic, map_add]; exact add_le_add (le_csSup hfb_bdd ⟨b₁, hb₁, rfl⟩) (hfC c₁ hc₁).le
  have hle : f (a₀ + b₀) ≤ S + u := (closure_minimal himg_le isClosed_Iic) hcl
  rw [map_add] at hle; linarith

/-- **Minkowski order cancellation `(olc)` for unbounded sets**: in a finite-dimensional real inner
product space, if `B` and `C` are nonempty closed convex sets with common recession cone `V`, then
`A + B ⊆ B + C` implies `A ⊆ C`. -/
theorem subset_of_add_subset_add_of_recessionCone_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B C : Set E} {V : PointedCone ℝ E}
    (hBne : B.Nonempty) (hBc : IsClosed B) (hBconv : Convex ℝ B) (hBV : Set.recessionCone ℝ B = V)
    (hCne : C.Nonempty) (hCc : IsClosed C) (hCconv : Convex ℝ C) (hCV : Set.recessionCone ℝ C = V)
    (hsub : A + B ⊆ B + C) :
    A ⊆ C := by
  intro a₀ ha₀; by_contra ha₀C
  obtain ⟨f, u, hfC, hfa₀⟩ := geometric_hahn_banach_closed_point hCconv hCc ha₀C
  obtain ⟨c₀, hc₀⟩ := hCne
  obtain ⟨hfV_nonpos, hfL⟩ := nonpos_recession_and_zero_lineality_of_upper_bound hCV hc₀ hfC
  set L := linealitySpace (V : Set E)
  have hVclosed : IsClosed (V : Set E) := hBV ▸ Set.isClosed_recessionCone hBc
  have hsep : ∃ (g : StrongDual ℝ E) (u' : ℝ),
      BddAbove (g '' B) ∧ (∀ c ∈ C, g c ≤ u') ∧ u' < g a₀ := by
    by_cases hC0 : (V : Set E) ∩ (Lᗮ : Set E) = {0}
    · exact ⟨f, u, bddAbove_image_of_recessionCone_subspace hBne hBc hBconv hBV hC0 hfL,
        fun c hc ↦ (hfC c hc).le, hfa₀⟩
    · obtain ⟨n, hnL, hn_neg⟩ := exists_neg_inner_orthogonal_lineality hVclosed hC0
      have hinner_L : ∀ v ∈ L, innerSL ℝ n v = 0 := fun v hv ↦ by
        change ⟪n, v⟫_ℝ = 0; rw [real_inner_comm]
        exact (Submodule.mem_orthogonal L n).mp hnL v hv
      obtain ⟨MC, hMC⟩ := bddAbove_image_of_neg_on_recession hCc hCconv hCV hinner_L hn_neg
      set ε : ℝ := (f a₀ - u) / (2 * (|MC| + |⟪n, a₀⟫_ℝ| + 1))
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr hfa₀) (by positivity)
      let g : StrongDual ℝ E := f + ε • innerSL ℝ n
      have hgL : ∀ v ∈ L, g v = 0 := fun v hv ↦ by
        change f v + ε * ⟪n, v⟫_ℝ = 0
        have hnv : ⟪n, v⟫_ℝ = 0 := hinner_L v hv; rw [hfL v hv, zero_add, hnv, mul_zero]
      have hg_neg : ∀ z ∈ (V : Set E) ∩ (Lᗮ : Set E), z ≠ 0 → g z < 0 := fun z hz hz0 ↦ by
        change f z + ε * ⟪n, z⟫_ℝ < 0
        have hfz : f z ≤ 0 := hfV_nonpos z hz.1; have hnz : ⟪n, z⟫_ℝ < 0 := hn_neg z hz hz0
        nlinarith
      have hε_bound : ε * (|MC| + |⟪n, a₀⟫_ℝ|) < (f a₀ - u) / 2 := by
        dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
        have hlt : |MC| + |⟪n, a₀⟫_ℝ| < |MC| + |⟪n, a₀⟫_ℝ| + 1 := lt_add_one _
        nlinarith [sub_pos.mpr hfa₀]
      refine ⟨g, (u + f a₀) / 2,
        bddAbove_image_of_neg_on_recession hBc hBconv hBV hgL hg_neg, fun c hc ↦ ?_, ?_⟩
      · change f c + ε * ⟪n, c⟫_ℝ ≤ (u + f a₀) / 2
        have hfc : f c < u := hfC c hc
        have h1 : ε * ⟪n, c⟫_ℝ ≤ ε * |MC| :=
          mul_le_mul_of_nonneg_left ((hMC ⟨c, hc, rfl⟩).trans (le_abs_self MC)) hε_pos.le
        have h2 : ε * |MC| ≤ ε * (|MC| + |⟪n, a₀⟫_ℝ|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hε_pos.le
        linarith
      · change (u + f a₀) / 2 < f a₀ + ε * ⟪n, a₀⟫_ℝ
        have h1 : -(ε * |⟪n, a₀⟫_ℝ|) ≤ ε * ⟪n, a₀⟫_ℝ := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le (⟪n, a₀⟫_ℝ)) hε_pos.le
        have h2 : ε * |⟪n, a₀⟫_ℝ| ≤ ε * (|MC| + |⟪n, a₀⟫_ℝ|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hε_pos.le
        linarith
  obtain ⟨g, u', hB_bdd, hC_le, hga₀⟩ := hsep
  set S : ℝ := sSup (g '' B)
  obtain ⟨_, ⟨b₀, hb₀, rfl⟩, hgb₀⟩ :=
    exists_lt_of_lt_csSup (hBne.image g) (sub_lt_self S (by linarith : 0 < (g a₀ - u') / 2))
  obtain ⟨b₁, hb₁, c₁, hc₁, hsum⟩ := hsub ⟨a₀, ha₀, b₀, hb₀, rfl⟩
  have hle : g (a₀ + b₀) ≤ S + u' := by
    rw [show a₀ + b₀ = b₁ + c₁ from hsum.symm, map_add]
    exact add_le_add (le_csSup hB_bdd ⟨b₁, hb₁, rfl⟩) (hC_le c₁ hc₁)
  rw [map_add] at hle; linarith

end RawSetTheorems

/-! ### Bundled semigroup `RecessionConvexSet` -/

/-- A nonempty closed convex subset of `E` whose recession cone equals a fixed pointed cone `V`. -/
structure RecessionConvexSet {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (V : PointedCone ℝ E) where
  /-- The underlying subset of `E`. -/
  carrier : Set E
  /-- Nonemptiness of the carrier set. -/
  nonempty' : carrier.Nonempty
  /-- Topological closedness of the carrier set. -/
  isClosed' : IsClosed carrier
  /-- Convexity of the carrier set. -/
  convex' : Convex ℝ carrier
  /-- Equality of the recession cone of the carrier set with `V`. -/
  recessionCone_eq' : Set.recessionCone ℝ carrier = V

namespace RecessionConvexSet

section Basic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] {V : PointedCone ℝ E}

instance : SetLike (RecessionConvexSet V) E where
  coe := RecessionConvexSet.carrier
  coe_injective A B h := by cases A; cases B; congr

instance : PartialOrder (RecessionConvexSet V) := .ofSetLike (RecessionConvexSet V)

@[ext] protected theorem ext {A B : RecessionConvexSet V} (h : (A : Set E) = B) : A = B :=
  SetLike.ext' h
@[simp] theorem coe_mk (s : Set E) (h₁ h₂ h₃ h₄) : (mk (V := V) s h₁ h₂ h₃ h₄ : Set E) = s := rfl
protected theorem nonempty (A : RecessionConvexSet V) : (A : Set E).Nonempty := A.nonempty'
protected theorem isClosed (A : RecessionConvexSet V) : IsClosed (A : Set E) := A.isClosed'
protected theorem convex (A : RecessionConvexSet V) : Convex ℝ (A : Set E) := A.convex'
@[simp] protected theorem recessionCone_eq (A : RecessionConvexSet V) :
    Set.recessionCone ℝ (A : Set E) = V := A.recessionCone_eq'

/-- Adding `V` on the right leaves any element of `RecessionConvexSet V` unchanged. -/
theorem add_cone_eq (A : RecessionConvexSet V) : (A : Set E) + (V : Set E) = A := by
  ext x; refine ⟨?_, fun hx ↦ ⟨x, hx, 0, V.zero_mem, add_zero x⟩⟩
  rintro ⟨a, ha, v, hv, rfl⟩
  have hv' : v ∈ Set.recessionCone ℝ (A : Set E) := by rw [A.recessionCone_eq]; exact hv
  simpa using Set.mem_recessionCone.mp hv' a ha 1 zero_le_one

/-- Adding `V` on the left leaves any element of `RecessionConvexSet V` unchanged. -/
theorem cone_add_eq (A : RecessionConvexSet V) : (V : Set E) + (A : Set E) = A := by
  rw [add_comm]; exact A.add_cone_eq

/-- For any `A : RecessionConvexSet V`, `V` is closed when `E` has continuous `+` and `•`. -/
protected theorem isClosed_cone [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    (A : RecessionConvexSet V) : IsClosed (V : Set E) :=
  A.recessionCone_eq ▸ Set.isClosed_recessionCone A.isClosed

instance [hV : Fact (IsClosed (V : Set E))] : Zero (RecessionConvexSet V) where
  zero := ⟨(V : Set E), ⟨0, V.zero_mem⟩, hV.out, V.convex, PointedCone.recessionCone_coe V⟩

@[simp] theorem coe_zero [Fact (IsClosed (V : Set E))] :
    ((0 : RecessionConvexSet V) : Set E) = (V : Set E) := rfl
instance [Fact (IsClosed (V : Set E))] : Inhabited (RecessionConvexSet V) := ⟨0⟩

end Basic

section SMul

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousConstSMul ℝ E] {V : PointedCone ℝ E}

omit [ContinuousAdd E] [ContinuousConstSMul ℝ E] in
private lemma recessionCone_smul_of_pos {c : ℝ} (hc : 0 < c) (A : RecessionConvexSet V) :
    Set.recessionCone ℝ ((c : ℝ) • (A : Set E)) = V := by
  ext v; simp only [Set.mem_recessionCone]; constructor
  · intro hv; rw [← A.recessionCone_eq, Set.mem_recessionCone]; intro x hx t ht
    obtain ⟨y, hy, hy_eq⟩ :=
      Set.mem_smul_set.mp (hv (c • x) ⟨x, hx, rfl⟩ (c * t) (mul_nonneg hc.le ht))
    have hy' : y = x + t • v :=
      smul_right_injective E hc.ne' (by simpa [smul_add, smul_smul] using hy_eq)
    exact hy' ▸ hy
  · intro hv y hy t ht; obtain ⟨x, hx, hx_eq⟩ := Set.mem_smul_set.mp hy
    have hv' : v ∈ Set.recessionCone ℝ (A : Set E) := by rw [A.recessionCone_eq]; exact hv
    refine ⟨x + (c⁻¹ * t) • v,
      Set.mem_recessionCone.mp hv' x hx _ (mul_nonneg (inv_nonneg.mpr hc.le) ht), ?_⟩
    dsimp only; rw [← hx_eq, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

noncomputable instance : SMul ℝ≥0 (RecessionConvexSet V) where
  smul c A := by
    classical
    exact if hc : c = 0 then
      ⟨(V : Set E), ⟨0, V.zero_mem⟩, A.isClosed_cone, V.convex, PointedCone.recessionCone_coe V⟩
    else
      ⟨(c : ℝ) • (A : Set E), A.nonempty.smul_set,
        A.isClosed.smul_of_ne_zero (NNReal.coe_ne_zero.mpr hc), A.convex.smul (c : ℝ),
        by exact recessionCone_smul_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)) A⟩

/-- Carrier formula for positive scalar dilation on `RecessionConvexSet V`. -/
theorem coe_smul_of_pos {c : ℝ≥0} (hc : 0 < c) (A : RecessionConvexSet V) :
    ((c • A : RecessionConvexSet V) : Set E) = (c : ℝ) • (A : Set E) := by
  dsimp only [HSMul.hSMul, SMul.smul]; split_ifs with h
  · exact absurd h hc.ne'
  · rfl

/-- Carrier formula for zero scalar dilation on `RecessionConvexSet V`. -/
theorem coe_zero_smul (A : RecessionConvexSet V) :
    (((0 : ℝ≥0) • A : RecessionConvexSet V) : Set E) = (V : Set E) := by
  dsimp only [HSMul.hSMul, SMul.smul]; split_ifs with h <;> [rfl; exact absurd rfl h]

@[simp] theorem coe_smul (c : ℝ≥0) (A : RecessionConvexSet V) :
    ((c • A : RecessionConvexSet V) : Set E) = (c : ℝ) • (A : Set E) + (V : Set E) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [coe_zero_smul, NNReal.coe_zero, zero_smul_set A.nonempty, zero_add]
  · have hpos : 0 < c := pos_iff_ne_zero.mpr hc
    rw [coe_smul_of_pos hpos]
    let B : RecessionConvexSet V := ⟨(c : ℝ) • (A : Set E), A.nonempty.smul_set,
      A.isClosed.smul_of_ne_zero (NNReal.coe_ne_zero.mpr hc), A.convex.smul (c : ℝ),
      recessionCone_smul_of_pos (NNReal.coe_pos.mpr hpos) A⟩
    exact B.add_cone_eq.symm

end SMul

section Monoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : PointedCone ℝ E}

instance : Add (RecessionConvexSet V) where
  add A B :=
    ⟨(A : Set E) + B, A.nonempty.add B.nonempty,
      isClosed_add_of_recessionCone_eq A.nonempty A.isClosed A.convex
        B.nonempty B.isClosed B.convex A.recessionCone_eq B.recessionCone_eq,
      A.convex.add B.convex,
      recessionCone_add_of_recessionCone_eq A.nonempty A.isClosed A.convex
        B.nonempty B.isClosed B.convex A.recessionCone_eq B.recessionCone_eq⟩

@[simp, norm_cast] theorem coe_add (A B : RecessionConvexSet V) :
    ((A + B : RecessionConvexSet V) : Set E) = (A : Set E) + B := rfl

/-- Minkowski order cancellation on the right for `RecessionConvexSet V`. -/
theorem add_le_add_iff_right (A B C : RecessionConvexSet V) : A + C ≤ B + C ↔ A ≤ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_subset_add_right h⟩
  have h' : (A : Set E) + (C : Set E) ⊆ (C : Set E) + (B : Set E) := by
    simpa [add_comm (C : Set E) (B : Set E)] using SetLike.coe_subset_coe.mpr h
  exact subset_of_add_subset_add_of_recessionCone_eq C.nonempty C.isClosed C.convex
    C.recessionCone_eq B.nonempty B.isClosed B.convex B.recessionCone_eq h'

/-- Minkowski equality cancellation on the right for `RecessionConvexSet V`. -/
theorem add_right_cancel_iff {A B C : RecessionConvexSet V} : A + C = B + C ↔ A = B := by
  rw [le_antisymm_iff, add_le_add_iff_right, add_le_add_iff_right, ← le_antisymm_iff]

/-- Minkowski equality cancellation on the left for `RecessionConvexSet V`. -/
theorem add_left_cancel_iff {C A B : RecessionConvexSet V} : C + A = C + B ↔ A = B := by
  have hcomm : ∀ X Y : RecessionConvexSet V, X + Y = Y + X := fun X Y ↦ by
    ext x; simp [add_comm]
  rw [hcomm C A, hcomm C B, add_right_cancel_iff]

instance : IsCancelAdd (RecessionConvexSet V) where
  add_left_cancel _ _ _ h := add_left_cancel_iff.mp h
  add_right_cancel _ _ _ h := add_right_cancel_iff.mp h

instance : AddLeftMono (RecessionConvexSet V) where elim _ _ _ h := add_subset_add_left h
instance : AddRightMono (RecessionConvexSet V) where elim _ _ _ h := add_subset_add_right h
instance : AddRightReflectLE (RecessionConvexSet V) where
  le_of_add_le_add_right h := (add_le_add_iff_right _ _ _).mp h

instance [Fact (IsClosed (V : Set E))] : AddCommMonoid (RecessionConvexSet V) where
  add_assoc A B C := by ext x; simp [add_assoc]
  zero_add A := by ext x; simp [A.cone_add_eq]
  add_zero A := by ext x; simp [A.add_cone_eq]
  add_comm A B := by ext x; simp [add_comm]
  nsmul := nsmulRec

omit [FiniteDimensional ℝ E] in
private lemma cone_smul_eq_of_pos {c : ℝ} (hc : 0 < c) : c • (V : Set E) = (V : Set E) := by
  ext x; refine ⟨fun ⟨_, hv, h⟩ ↦ h ▸ V.smul_mem hc.le hv,
    fun hx ↦ ⟨c⁻¹ • x, V.smul_mem (inv_nonneg.mpr hc.le) hx, smul_inv_smul₀ hc.ne' x⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma cone_add_cone (V : PointedCone ℝ E) : (V : Set E) + (V : Set E) = (V : Set E) := by
  ext x; refine ⟨fun ⟨_, ha, _, hb, h⟩ ↦ h ▸ V.add_mem ha hb,
    fun hx ↦ ⟨x, hx, 0, V.zero_mem, add_zero x⟩⟩

noncomputable instance [Fact (IsClosed (V : Set E))] : Module ℝ≥0 (RecessionConvexSet V) where
  one_smul A := by ext x; simp [coe_smul_of_pos one_pos]
  mul_smul a b A := by
    ext x
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · simp only [mul_zero, coe_zero_smul]
    · simp only [zero_mul, coe_zero_smul]
    · have ha' : (0 : ℝ≥0) < a := pos_iff_ne_zero.mpr ha
      rw [mul_zero, coe_zero_smul, coe_smul_of_pos ha', coe_zero_smul,
        cone_smul_eq_of_pos (V := V) (NNReal.coe_pos.mpr ha')]
    · rw [coe_smul_of_pos (mul_pos (pos_iff_ne_zero.mpr ha) (pos_iff_ne_zero.mpr hb)),
        coe_smul_of_pos (pos_iff_ne_zero.mpr ha), coe_smul_of_pos (pos_iff_ne_zero.mpr hb),
        NNReal.coe_mul, mul_smul]
  smul_zero a := by
    ext x; rcases eq_or_ne a 0 with rfl | ha
    · rw [coe_zero_smul, coe_zero]
    · have ha' : (0 : ℝ≥0) < a := pos_iff_ne_zero.mpr ha
      rw [coe_smul_of_pos ha', coe_zero, cone_smul_eq_of_pos (V := V) (NNReal.coe_pos.mpr ha')]
  smul_add a A B := by
    ext x; rcases eq_or_ne a 0 with rfl | ha
    · rw [coe_zero_smul, coe_add, coe_zero_smul, coe_zero_smul, cone_add_cone]
    · rw [coe_smul_of_pos (pos_iff_ne_zero.mpr ha), coe_add, coe_add,
        coe_smul_of_pos (pos_iff_ne_zero.mpr ha), coe_smul_of_pos (pos_iff_ne_zero.mpr ha),
        smul_add]
  add_smul a b A := by
    ext x; rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · rw [zero_add, coe_zero_smul, coe_add, coe_zero_smul, cone_add_cone]
    · have hb' : (0 : ℝ≥0) < b := pos_iff_ne_zero.mpr hb
      rw [zero_add, coe_add, coe_zero_smul, coe_smul_of_pos hb']
      have hB := (b • A).cone_add_eq; rw [coe_smul_of_pos hb'] at hB; rw [hB]
    · have ha' : (0 : ℝ≥0) < a := pos_iff_ne_zero.mpr ha
      rw [add_zero, coe_add, coe_zero_smul, coe_smul_of_pos ha']
      have hA := (a • A).add_cone_eq; rw [coe_smul_of_pos ha'] at hA; rw [hA]
    · have ha' : (0 : ℝ≥0) < a := pos_iff_ne_zero.mpr ha
      have hb' : (0 : ℝ≥0) < b := pos_iff_ne_zero.mpr hb
      rw [coe_smul_of_pos (add_pos ha' hb'), coe_add, coe_smul_of_pos ha',
        coe_smul_of_pos hb', NNReal.coe_add, Convex.add_smul A.convex a.coe_nonneg b.coe_nonneg]
  zero_smul A := by ext x; rw [coe_zero_smul, coe_zero]

end Monoid

end RecessionConvexSet

/-! ### Bundled semigroup `BoundedConvexSet` -/

/-- A nonempty closed bounded convex subset of `E`. -/
structure BoundedConvexSet (E : Type*) [TopologicalSpace E] [Bornology E]
    [AddCommMonoid E] [SMul ℝ E] where
  /-- The underlying subset of `E`. -/
  carrier : Set E
  /-- Nonemptiness of the carrier set. -/
  nonempty' : carrier.Nonempty
  /-- Topological closedness of the carrier set. -/
  isClosed' : IsClosed carrier
  /-- Boundedness of the carrier set. -/
  isBounded' : Bornology.IsBounded carrier
  /-- Convexity of the carrier set. -/
  convex' : Convex ℝ carrier

namespace BoundedConvexSet

section Basic

variable {E : Type*} [TopologicalSpace E] [Bornology E] [AddCommMonoid E] [SMul ℝ E]

instance : SetLike (BoundedConvexSet E) E where
  coe := BoundedConvexSet.carrier
  coe_injective A B h := by cases A; cases B; congr

instance : PartialOrder (BoundedConvexSet E) := .ofSetLike (BoundedConvexSet E)

@[ext] protected theorem ext {A B : BoundedConvexSet E} (h : (A : Set E) = B) : A = B :=
  SetLike.ext' h
@[simp] theorem coe_mk (s : Set E) (h₁ h₂ h₃ h₄) : (mk (E := E) s h₁ h₂ h₃ h₄ : Set E) = s := rfl
protected theorem nonempty (A : BoundedConvexSet E) : (A : Set E).Nonempty := A.nonempty'
protected theorem isClosed (A : BoundedConvexSet E) : IsClosed (A : Set E) := A.isClosed'
protected theorem isBounded (A : BoundedConvexSet E) : Bornology.IsBounded (A : Set E) :=
  A.isBounded'
protected theorem convex (A : BoundedConvexSet E) : Convex ℝ (A : Set E) := A.convex'

end Basic

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embed a compact convex body `K : ConvexBody E` into `BoundedConvexSet E`. -/
def ofConvexBody (K : ConvexBody E) : BoundedConvexSet E :=
  ⟨K, K.nonempty, K.isClosed, K.isBounded, K.convex⟩

@[simp] theorem coe_ofConvexBody (K : ConvexBody E) : (ofConvexBody K : Set E) = K := rfl

instance : Zero (BoundedConvexSet E) where
  zero := ⟨{0}, Set.singleton_nonempty 0, isClosed_singleton, Bornology.isBounded_singleton,
    convex_singleton 0⟩

@[simp, norm_cast] theorem coe_zero : ((0 : BoundedConvexSet E) : Set E) = {0} := rfl
instance : Inhabited (BoundedConvexSet E) := ⟨0⟩

noncomputable instance : Add (BoundedConvexSet E) where
  add A B :=
    ⟨closure ((A : Set E) + (B : Set E)), (A.nonempty.add B.nonempty).closure, isClosed_closure,
      (A.isBounded.add B.isBounded).closure, (A.convex.add B.convex).closure⟩

@[simp, norm_cast] theorem coe_add (A B : BoundedConvexSet E) :
    ((A + B : BoundedConvexSet E) : Set E) = closure ((A : Set E) + (B : Set E)) := rfl

noncomputable instance : AddCommMonoid (BoundedConvexSet E) where
  add_assoc A B C := by
    ext x
    change x ∈ closure (closure ((A : Set E) + (B : Set E)) + (C : Set E)) ↔
      x ∈ closure ((A : Set E) + closure ((B : Set E) + (C : Set E)))
    rw [closure_add_eq_closure_add_left ((A : Set E) + (B : Set E)) (C : Set E),
      add_comm (A : Set E) (closure ((B : Set E) + (C : Set E))),
      closure_add_eq_closure_add_left ((B : Set E) + (C : Set E)) (A : Set E),
      add_comm ((B : Set E) + (C : Set E)) (A : Set E), add_assoc]
  zero_add A := by
    ext x; rw [coe_add, coe_zero, Set.singleton_add, image_add_left]; simp [A.isClosed.closure_eq]
  add_zero A := by
    ext x; rw [coe_add, coe_zero, Set.add_singleton, image_add_right]; simp [A.isClosed.closure_eq]
  add_comm A B := by ext x; rw [coe_add, coe_add, add_comm (A : Set E) (B : Set E)]
  nsmul := nsmulRec

/-- Minkowski order cancellation on the right for `BoundedConvexSet E`. -/
theorem add_le_add_iff_right (A B C : BoundedConvexSet E) : A + C ≤ B + C ↔ A ≤ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ closure_mono (add_subset_add_right h)⟩
  have h' : (A : Set E) + (C : Set E) ⊆ closure ((C : Set E) + (B : Set E)) := by
    simpa [add_comm (C : Set E) (B : Set E)] using
      subset_closure.trans (SetLike.coe_subset_coe.mpr h)
  exact subset_of_add_subset_closure_add_of_isBounded C.nonempty C.isBounded B.isClosed B.convex h'

/-- Minkowski equality cancellation on the right for `BoundedConvexSet E`. -/
theorem add_right_cancel_iff {A B C : BoundedConvexSet E} : A + C = B + C ↔ A = B := by
  rw [le_antisymm_iff, add_le_add_iff_right, add_le_add_iff_right, ← le_antisymm_iff]

/-- Minkowski equality cancellation on the left for `BoundedConvexSet E`. -/
theorem add_left_cancel_iff {C A B : BoundedConvexSet E} : C + A = C + B ↔ A = B := by
  have hcomm : ∀ X Y : BoundedConvexSet E, X + Y = Y + X := fun X Y ↦ add_comm X Y
  rw [hcomm C A, hcomm C B, add_right_cancel_iff]

instance : IsCancelAdd (BoundedConvexSet E) where
  add_left_cancel _ _ _ h := add_left_cancel_iff.mp h
  add_right_cancel _ _ _ h := add_right_cancel_iff.mp h
instance : AddLeftMono (BoundedConvexSet E) where
  elim _ _ _ h := closure_mono (add_subset_add_left h)
instance : AddRightMono (BoundedConvexSet E) where
  elim _ _ _ h := closure_mono (add_subset_add_right h)
instance : AddRightReflectLE (BoundedConvexSet E) where
  le_of_add_le_add_right h := (add_le_add_iff_right _ _ _).mp h

instance : SMul ℝ≥0 (BoundedConvexSet E) where
  smul c A :=
    ⟨(c : ℝ) • (A : Set E), A.nonempty.smul_set, by
      rcases eq_or_ne c 0 with rfl | hc
      · rw [NNReal.coe_zero, zero_smul_set A.nonempty]; exact isClosed_singleton
      · exact A.isClosed.smul_of_ne_zero (NNReal.coe_ne_zero.mpr hc),
      A.isBounded.smul₀ (c : ℝ), A.convex.smul (c : ℝ)⟩

@[simp, norm_cast] theorem coe_smul (c : ℝ≥0) (A : BoundedConvexSet E) :
    ((c • A : BoundedConvexSet E) : Set E) = (c : ℝ) • (A : Set E) := rfl

noncomputable instance : Module ℝ≥0 (BoundedConvexSet E) where
  one_smul A := by ext x; simp
  mul_smul a b A := by ext x; simp [mul_smul]
  smul_zero a := by ext x; simp [coe_smul, coe_zero, smul_set_singleton]
  smul_add a A B := by ext x; simp only [coe_smul, coe_add, ← closure_smul₀, smul_add]
  add_smul a b A := by
    ext x; simp only [coe_smul, coe_add, NNReal.coe_add]
    rw [← Convex.add_smul A.convex a.coe_nonneg b.coe_nonneg]
    have hcl : IsClosed (((a + b : ℝ≥0) : ℝ) • (A : Set E)) := by
      simpa only [coe_smul] using ((a + b) • A).isClosed
    rw [NNReal.coe_add] at hcl; rw [hcl.closure_eq]
  zero_smul A := by
    ext x; rw [coe_smul, coe_zero, NNReal.coe_zero, zero_smul_set A.nonempty]; rfl

end NormedSpace

end BoundedConvexSet

/-! ### Grothendieck–Robinson vector space completion -/

section SharedGrothendieck

private lemma coe_toNNReal_sub_neg (x : ℝ) : (x.toNNReal : ℝ) - ((-x).toNNReal : ℝ) = x := by
  rcases le_total 0 x with hx | hx
  · rw [Real.coe_toNNReal x hx, Real.toNNReal_of_nonpos (neg_nonpos.mpr hx),
      NNReal.coe_zero, sub_zero]
  · rw [Real.toNNReal_of_nonpos hx, NNReal.coe_zero, zero_sub,
      Real.coe_toNNReal (-x) (neg_nonneg.mpr hx), neg_neg]

private lemma toNNReal_mul_eq (s t : ℝ) :
    (s * t).toNNReal = s.toNNReal * t.toNNReal + (-s).toNNReal * (-t).toNNReal := by
  ext; rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht <;>
    simp [NNReal.coe_mul, hs, ht, mul_nonneg, mul_nonpos_of_nonneg_of_nonpos,
      mul_nonpos_of_nonpos_of_nonneg, mul_nonneg_of_nonpos_of_nonpos, Real.toNNReal_of_nonpos]

private lemma neg_toNNReal_mul_eq (s t : ℝ) :
    (-(s * t)).toNNReal = s.toNNReal * (-t).toNNReal + (-s).toNNReal * t.toNNReal := by
  rw [show -(s * t) = s * (-t) from (mul_neg s t).symm, toNNReal_mul_eq s (-t), neg_neg]

/-- Equivalence relation `(a, b) ~ (c, d) ↔ a + d = b + c` on formal differences of a cancellative
additive commutative monoid. -/
def pairSetoid (M : Type*) [AddCommMonoid M] [IsCancelAdd M] : Setoid (M × M) where
  r p q := p.1 + q.2 = p.2 + q.1
  iseqv :=
    { refl := fun p ↦ add_comm p.1 p.2
      symm := fun {p q} h ↦ by rw [add_comm q.1 p.2, ← h, add_comm p.1 q.2]
      trans := fun {p q r} hpq hqr ↦ by
        apply add_right_cancel (b := q.1 + q.2)
        calc (p.1 + r.2) + (q.1 + q.2) = (p.1 + q.2) + (q.1 + r.2) := by ac_rfl
          _ = (p.2 + q.1) + (q.2 + r.1) := by rw [hpq, hqr]
          _ = (p.2 + r.1) + (q.1 + q.2) := by ac_rfl }

/-- Grothendieck difference vector space `M × M / ~` of a cancellative `ℝ≥0`-semimodule `M`. -/
def GrothendieckSpace (M : Type*) [AddCommMonoid M] [IsCancelAdd M] : Type _ :=
  Quotient (pairSetoid M)

namespace GrothendieckSpace

section Group

variable {M : Type*} [AddCommMonoid M] [IsCancelAdd M]

/-- Equivalence class `[a, b]` in `GrothendieckSpace M`. -/
def mk (a b : M) : GrothendieckSpace M := Quotient.mk (pairSetoid M) (a, b)

/-- Induction principle for `GrothendieckSpace M`. -/
@[elab_as_elim] theorem ind {motive : GrothendieckSpace M → Prop}
    (h : ∀ a b : M, motive (mk a b)) (x : GrothendieckSpace M) : motive x :=
  Quotient.ind (fun p ↦ h p.1 p.2) x

/-- Equality criterion in `GrothendieckSpace M`: `[a, b] = [c, d]` iff `a + d = b + c`. -/
theorem mk_eq_mk {a b c d : M} : mk a b = mk c d ↔ a + d = b + c := Quotient.eq (r := pairSetoid M)

instance : Zero (GrothendieckSpace M) where zero := mk 0 0
instance : Inhabited (GrothendieckSpace M) := ⟨0⟩
/-- Representation of `0 : GrothendieckSpace M` as `[0, 0]`. -/
theorem mk_zero : mk (0 : M) 0 = 0 := rfl

instance : Add (GrothendieckSpace M) where
  add := Quotient.lift₂ (fun p q ↦ mk (p.1 + q.1) (p.2 + q.2)) fun p₁ q₁ p₂ q₂ hp hq ↦ by
    apply Quotient.sound
    change (p₁.1 + q₁.1) + (p₂.2 + q₂.2) = (p₁.2 + q₁.2) + (p₂.1 + q₂.1)
    calc (p₁.1 + q₁.1) + (p₂.2 + q₂.2) = (p₁.1 + p₂.2) + (q₁.1 + q₂.2) := by ac_rfl
      _ = (p₁.2 + p₂.1) + (q₁.2 + q₂.1) := by rw [hp, hq]
      _ = (p₁.2 + q₁.2) + (p₂.1 + q₂.1) := by ac_rfl

/-- Addition in `GrothendieckSpace M`: `[a, b] + [c, d] = [a + c, b + d]`. -/
@[simp] theorem mk_add_mk (a b c d : M) : mk a b + mk c d = mk (a + c) (b + d) := rfl

instance : Neg (GrothendieckSpace M) where
  neg := Quotient.lift (fun p ↦ mk p.2 p.1) fun p q h ↦
    Quotient.sound (by change p.2 + q.1 = p.1 + q.2; exact h.symm)

/-- Negation in `GrothendieckSpace M`: `-[a, b] = [b, a]`. -/
@[simp] theorem neg_mk (a b : M) : -mk a b = mk b a := rfl

instance : AddCommGroup (GrothendieckSpace M) where
  add_assoc x y z := by
    induction x using ind with | h a b => induction y using ind with | h c d =>
    induction z using ind with | h e f => simp [add_assoc]
  zero_add x := by induction x using ind with | h a b => simp [← mk_zero]
  add_zero x := by induction x using ind with | h a b => simp [← mk_zero]
  add_comm x y := by
    induction x using ind with | h a b => induction y using ind with | h c d => simp [add_comm]
  neg_add_cancel x := by
    induction x using ind with | h a b =>
    rw [neg_mk, mk_add_mk, ← mk_zero, mk_eq_mk, add_zero, add_zero, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

end Group

section Module

variable {M : Type*} [AddCommMonoid M] [IsCancelAdd M] [Module ℝ≥0 M]

noncomputable instance : SMul ℝ (GrothendieckSpace M) where
  smul t := Quotient.lift
    (fun p ↦ mk (t.toNNReal • p.1 + (-t).toNNReal • p.2)
      (t.toNNReal • p.2 + (-t).toNNReal • p.1))
    fun p q h ↦ by
      apply Quotient.sound
      change (t.toNNReal • p.1 + (-t).toNNReal • p.2) +
          (t.toNNReal • q.2 + (-t).toNNReal • q.1) =
        (t.toNNReal • p.2 + (-t).toNNReal • p.1) + (t.toNNReal • q.1 + (-t).toNNReal • q.2)
      calc _ = t.toNNReal • (p.1 + q.2) + (-t).toNNReal • (p.2 + q.1) := by
              simp only [smul_add]; ac_rfl
        _ = t.toNNReal • (p.2 + q.1) + (-t).toNNReal • (p.1 + q.2) := by rw [h]
        _ = _ := by simp only [smul_add]; ac_rfl

/-- Scalar multiplication by `c : ℝ≥0` on `[a, b]` in `GrothendieckSpace M`. -/
theorem smul_mk_coe (c : ℝ≥0) (a b : M) : (c : ℝ) • mk a b = mk (c • a) (c • b) := by
  change mk ((c : ℝ).toNNReal • a + (-(c : ℝ)).toNNReal • b)
    ((c : ℝ).toNNReal • b + (-(c : ℝ)).toNNReal • a) = mk (c • a) (c • b)
  rw [Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.mpr (NNReal.coe_nonneg c))]; simp

/-- Scalar multiplication by `t ≥ 0` in `GrothendieckSpace M`. -/
theorem smul_mk_of_nonneg {t : ℝ} (ht : 0 ≤ t) (a b : M) :
    t • mk a b = mk (t.toNNReal • a) (t.toNNReal • b) := by
  simpa [Real.coe_toNNReal t ht] using smul_mk_coe t.toNNReal a b

/-- Scalar multiplication by `t < 0` in `GrothendieckSpace M`. -/
theorem smul_mk_of_neg {t : ℝ} (ht : t < 0) (a b : M) :
    t • mk a b = mk ((-t).toNNReal • b) ((-t).toNNReal • a) := by
  change mk (t.toNNReal • a + (-t).toNNReal • b) (t.toNNReal • b + (-t).toNNReal • a) = _
  simp [Real.toNNReal_of_nonpos ht.le]

noncomputable instance : Module ℝ (GrothendieckSpace M) where
  one_smul x := by induction x using ind with | h a b => simpa using smul_mk_coe 1 a b
  mul_smul s t x := by
    induction x using ind with | h a b =>
    change mk ((s * t).toNNReal • a + (-(s * t)).toNNReal • b)
      ((s * t).toNNReal • b + (-(s * t)).toNNReal • a) =
      mk (s.toNNReal • (t.toNNReal • a + (-t).toNNReal • b) +
          (-s).toNNReal • (t.toNNReal • b + (-t).toNNReal • a))
        (s.toNNReal • (t.toNNReal • b + (-t).toNNReal • a) +
          (-s).toNNReal • (t.toNNReal • a + (-t).toNNReal • b))
    congr 1 <;>
      simp only [toNNReal_mul_eq, neg_toNNReal_mul_eq, smul_add, add_smul, mul_smul] <;> ac_rfl
  smul_zero t := by
    change mk (t.toNNReal • 0 + (-t).toNNReal • 0) (t.toNNReal • 0 + (-t).toNNReal • 0) = mk 0 0
    simp
  smul_add t x y := by
    induction x using ind with | h a b =>
    induction y using ind with | h c d =>
    change mk (t.toNNReal • (a + c) + (-t).toNNReal • (b + d))
        (t.toNNReal • (b + d) + (-t).toNNReal • (a + c)) =
      mk ((t.toNNReal • a + (-t).toNNReal • b) + (t.toNNReal • c + (-t).toNNReal • d))
        ((t.toNNReal • b + (-t).toNNReal • a) + (t.toNNReal • d + (-t).toNNReal • c))
    congr 1 <;> simp only [smul_add] <;> ac_rfl
  add_smul s t x := by
    induction x using ind with | h a b =>
    apply Quotient.sound
    have hk : (s + t).toNNReal + (-s).toNNReal + (-t).toNNReal =
        (-(s + t)).toNNReal + s.toNNReal + t.toNNReal := by
      ext; simp only [NNReal.coe_add]
      linarith [coe_toNNReal_sub_neg (s + t), coe_toNNReal_sub_neg s, coe_toNNReal_sub_neg t]
    change ((s + t).toNNReal • a + (-(s + t)).toNNReal • b) +
        ((s.toNNReal • b + (-s).toNNReal • a) + (t.toNNReal • b + (-t).toNNReal • a)) =
      ((s + t).toNNReal • b + (-(s + t)).toNNReal • a) +
        ((s.toNNReal • a + (-s).toNNReal • b) + (t.toNNReal • a + (-t).toNNReal • b))
    calc _ = ((s + t).toNNReal + (-s).toNNReal + (-t).toNNReal) • a +
            ((-(s + t)).toNNReal + s.toNNReal + t.toNNReal) • b := by simp only [add_smul]; ac_rfl
      _ = ((-(s + t)).toNNReal + s.toNNReal + t.toNNReal) • a +
            ((s + t).toNNReal + (-s).toNNReal + (-t).toNNReal) • b := by rw [hk]
      _ = _ := by simp only [add_smul]; ac_rfl
  zero_smul x := by
    induction x using ind with | h a b => simpa [mk_zero] using smul_mk_coe 0 a b

end Module

section Order

variable {M : Type*} [AddCommMonoid M] [IsCancelAdd M] [PartialOrder M]
  [AddLeftMono M] [AddRightMono M] [AddRightReflectLE M]

instance : PartialOrder (GrothendieckSpace M) where
  le := Quotient.lift₂ (fun p q ↦ p.1 + q.2 ≤ p.2 + q.1) fun p₁ q₁ p₂ q₂ hp hq ↦ propext ⟨
    fun hle ↦ by
      apply le_of_add_le_add_right (a := p₁.2 + q₁.1)
      calc (p₂.1 + q₂.2) + (p₁.2 + q₁.1) = (p₁.2 + p₂.1) + (q₁.1 + q₂.2) := by ac_rfl
        _ = (p₁.1 + p₂.2) + (q₁.2 + q₂.1) := by rw [hp, hq]
        _ = (p₁.1 + q₁.2) + (p₂.2 + q₂.1) := by ac_rfl
        _ ≤ (p₁.2 + q₁.1) + (p₂.2 + q₂.1) := add_le_add hle le_rfl
        _ = (p₂.2 + q₂.1) + (p₁.2 + q₁.1) := add_comm _ _,
    fun hle ↦ by
      apply le_of_add_le_add_right (a := p₂.2 + q₂.1)
      calc (p₁.1 + q₁.2) + (p₂.2 + q₂.1) = (p₁.1 + p₂.2) + (q₁.2 + q₂.1) := by ac_rfl
        _ = (p₁.2 + p₂.1) + (q₁.1 + q₂.2) := by rw [hp, hq]
        _ = (p₂.1 + q₂.2) + (p₁.2 + q₁.1) := by ac_rfl
        _ ≤ (p₂.2 + q₂.1) + (p₁.2 + q₁.1) := add_le_add hle le_rfl
        _ = (p₁.2 + q₁.1) + (p₂.2 + q₂.1) := add_comm _ _⟩
  le_refl x := by induction x using ind with | h a b => change a + b ≤ b + a; rw [add_comm]
  le_trans x y z hxy hyz := by
    induction x using ind with | h a b => induction y using ind with | h c d =>
    induction z using ind with | h e f =>
    apply le_of_add_le_add_right (a := c + d)
    calc (a + f) + (c + d) = (a + d) + (c + f) := by ac_rfl
      _ ≤ (b + c) + (d + e) := add_le_add hxy hyz
      _ = (b + e) + (c + d) := by ac_rfl
  le_antisymm x y hxy hyx := by
    induction x using ind with | h a b => induction y using ind with | h c d =>
    rw [mk_eq_mk]; exact le_antisymm hxy (by rw [add_comm a d, add_comm b c]; exact hyx)

/-- Order relation on `GrothendieckSpace M`: `[a, b] ≤ [c, d]` iff `a + d ≤ b + c`. -/
theorem mk_le_mk {a b c d : M} : mk a b ≤ mk c d ↔ a + d ≤ b + c := Iff.rfl

instance : AddLeftMono (GrothendieckSpace M) where
  elim x y z hyz := by
    induction x using ind with | h a b => induction y using ind with | h c d =>
    induction z using ind with | h e f =>
    change mk a b + mk c d ≤ mk a b + mk e f; rw [mk_add_mk, mk_add_mk, mk_le_mk]
    calc (a + c) + (b + f) = (c + f) + (a + b) := by ac_rfl
      _ ≤ (d + e) + (a + b) := add_le_add hyz le_rfl
      _ = (b + d) + (a + e) := by ac_rfl

instance : AddRightMono (GrothendieckSpace M) where
  elim x y z hxy := by
    induction x using ind with | h a b => induction y using ind with | h c d =>
    induction z using ind with | h e f =>
    change mk c d + mk a b ≤ mk e f + mk a b; rw [mk_add_mk, mk_add_mk, mk_le_mk]
    calc (c + a) + (f + b) = (c + f) + (a + b) := by ac_rfl
      _ ≤ (d + e) + (a + b) := add_le_add hxy le_rfl
      _ = (d + b) + (e + a) := by ac_rfl

end Order

section Universal

variable {M : Type*} [AddCommMonoid M] [IsCancelAdd M]

/-- Canonical embedding `a ↦ [a, 0]` of `M` into `GrothendieckSpace M`. -/
def of (a : M) : GrothendieckSpace M := mk a 0

@[simp] theorem of_zero : of (0 : M) = 0 := rfl
@[simp] theorem of_add (a b : M) : of (a + b) = of a + of b := by simp [of]
@[simp] theorem of_smul [Module ℝ≥0 M] (c : ℝ≥0) (a : M) : of (c • a) = (c : ℝ) • of a := by
  rw [of, of, smul_mk_coe, smul_zero]

/-- Injectivity of `GrothendieckSpace.of`. -/
theorem of_injective : Function.Injective (of (M := M)) := fun a b h ↦ by
  rw [of, of, mk_eq_mk, add_zero, zero_add] at h; exact h

@[simp] theorem of_eq_iff {a b : M} : of a = of b ↔ a = b := of_injective.eq_iff

@[simp] theorem of_le_iff [PartialOrder M] [AddLeftMono M] [AddRightMono M] [AddRightReflectLE M]
    {a b : M} : of a ≤ of b ↔ a ≤ b := by rw [of, of, mk_le_mk, add_zero, zero_add]

/-- Every element `[a, b]` of `GrothendieckSpace M` is `of a - of b`. -/
theorem mk_eq_sub_of (a b : M) : mk a b = of a - of b := by
  rw [sub_eq_add_neg, of, of, neg_mk, mk_add_mk, add_zero, zero_add]

/-- Universal linear factoring of additive `ℝ≥0`-homogeneous maps through `GrothendieckSpace M`. -/
noncomputable def lift [Module ℝ≥0 M] {W : Type*} [AddCommGroup W] [Module ℝ W] (φ : M → W)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hsmul : ∀ (c : ℝ≥0) (a : M), φ (c • a) = (c : ℝ) • φ a) :
    GrothendieckSpace M →ₗ[ℝ] W where
  toFun := Quotient.lift (fun p ↦ φ p.1 - φ p.2) fun p q h ↦ by
    have h1 : φ p.1 + φ q.2 = φ q.1 + φ p.2 := by rw [← hadd, h, hadd, add_comm]
    exact sub_eq_sub_iff_add_eq_add.mpr h1
  map_add' x y := by
    induction x using ind with | h a b =>
    induction y using ind with | h c d =>
    rw [mk_add_mk]; change φ (a + c) - φ (b + d) = (φ a - φ b) + (φ c - φ d)
    rw [hadd a c, hadd b d]; abel
  map_smul' t x := by
    induction x using ind with | h a b =>
    change φ (t.toNNReal • a + (-t).toNNReal • b) -
        φ (t.toNNReal • b + (-t).toNNReal • a) = t • (φ a - φ b)
    rw [hadd, hadd, hsmul, hsmul, hsmul, hsmul]
    calc ((t.toNNReal : ℝ) • φ a + ((-t).toNNReal : ℝ) • φ b) -
          ((t.toNNReal : ℝ) • φ b + ((-t).toNNReal : ℝ) • φ a)
        = ((t.toNNReal : ℝ) - ((-t).toNNReal : ℝ)) • (φ a - φ b) := by
            simp only [sub_smul, smul_sub]; abel
      _ = t • (φ a - φ b) := by rw [coe_toNNReal_sub_neg]

@[simp] theorem lift_mk [Module ℝ≥0 M] {W : Type*} [AddCommGroup W] [Module ℝ W] (φ : M → W)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hsmul : ∀ (c : ℝ≥0) (a : M), φ (c • a) = (c : ℝ) • φ a) (a b : M) :
    lift φ hadd hsmul (mk a b) = φ a - φ b := rfl

@[simp] theorem lift_of [Module ℝ≥0 M] {W : Type*} [AddCommGroup W] [Module ℝ W] (φ : M → W)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hsmul : ∀ (c : ℝ≥0) (a : M), φ (c • a) = (c : ℝ) • φ a) (a : M) :
    lift φ hadd hsmul (of a) = φ a := by
  have h0 : φ 0 = 0 := by simpa using (congrArg (fun x ↦ x - φ 0) (hadd 0 0)).symm
  simp [of, h0]

/-- Uniqueness of the linear factoring map through `GrothendieckSpace M`. -/
theorem lift_unique [Module ℝ≥0 M] {W : Type*} [AddCommGroup W] [Module ℝ W] (φ : M → W)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hsmul : ∀ (c : ℝ≥0) (a : M), φ (c • a) = (c : ℝ) • φ a)
    (Φ : GrothendieckSpace M →ₗ[ℝ] W) (hΦ : ∀ a, Φ (of a) = φ a) :
    Φ = lift φ hadd hsmul := by
  ext x; induction x using ind with | h a b =>
  rw [mk_eq_sub_of, map_sub, hΦ a, hΦ b, map_sub, lift_of, lift_of]

end Universal

end GrothendieckSpace

end SharedGrothendieck

/-! ### Robinson's Embedding Theorem (`RobinsonSpace`) -/

section Robinson
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (V : PointedCone ℝ E) [Fact (IsClosed (V : Set E))]
/-- Robinson equivalence relation `(A, B) ~ (C, D) ↔ A + D = B + C`. -/
abbrev robinsonSetoid : Setoid (RecessionConvexSet V × RecessionConvexSet V) :=
  pairSetoid (RecessionConvexSet V)
/-- **Robinson's vector space** `𝒞_V(E)² / ~` completing `RecessionConvexSet V`. -/
abbrev RobinsonSpace : Type _ := GrothendieckSpace (RecessionConvexSet V)
variable {V}
/-- Canonical Robinson embedding `A ↦ [A, 0]` of `RecessionConvexSet V` into `RobinsonSpace V`. -/
def robinsonEmbed (A : RecessionConvexSet V) : RobinsonSpace V := GrothendieckSpace.of A
/-- Definitional unfolding of `Convex.robinsonEmbed`. -/
theorem robinsonEmbed_def (A : RecessionConvexSet V) :
    robinsonEmbed A = GrothendieckSpace.of A := rfl
@[simp] theorem robinsonEmbed_zero : robinsonEmbed (0 : RecessionConvexSet V) = 0 := rfl
@[simp] theorem robinsonEmbed_add (A B : RecessionConvexSet V) :
    robinsonEmbed (A + B) = robinsonEmbed A + robinsonEmbed B := GrothendieckSpace.of_add A B
@[simp] theorem robinsonEmbed_smul (c : ℝ≥0) (A : RecessionConvexSet V) :
    robinsonEmbed (c • A) = (c : ℝ) • robinsonEmbed A := GrothendieckSpace.of_smul c A
/-- `Convex.robinsonEmbed` is injective. -/
theorem robinsonEmbed_injective : Function.Injective (robinsonEmbed (V := V)) :=
  GrothendieckSpace.of_injective
@[simp] theorem robinsonEmbed_eq_iff {A B : RecessionConvexSet V} :
    robinsonEmbed A = robinsonEmbed B ↔ A = B := robinsonEmbed_injective.eq_iff
@[simp] theorem robinsonEmbed_le_iff {A B : RecessionConvexSet V} :
    robinsonEmbed A ≤ robinsonEmbed B ↔ A ≤ B := GrothendieckSpace.of_le_iff

/-- **Robinson's Embedding Theorem**: unique linear factoring of additive `ℝ≥0`-homogeneous
maps `RecessionConvexSet V → W` through `RobinsonSpace V`. -/
noncomputable def RobinsonSpace.lift {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : RecessionConvexSet V → W) (hadd : ∀ A B, φ (A + B) = φ A + φ B)
    (hsmul : ∀ (c : ℝ≥0) (A : RecessionConvexSet V), φ (c • A) = (c : ℝ) • φ A) :
    RobinsonSpace V →ₗ[ℝ] W := GrothendieckSpace.lift φ hadd hsmul
@[simp] theorem RobinsonSpace.lift_robinsonEmbed {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : RecessionConvexSet V → W) (hadd : ∀ A B, φ (A + B) = φ A + φ B)
    (hsmul : ∀ (c : ℝ≥0) (A : RecessionConvexSet V), φ (c • A) = (c : ℝ) • φ A)
    (A : RecessionConvexSet V) : RobinsonSpace.lift φ hadd hsmul (robinsonEmbed A) = φ A :=
  GrothendieckSpace.lift_of φ hadd hsmul A
/-- Uniqueness in Robinson's universal property. -/
theorem RobinsonSpace.lift_unique {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : RecessionConvexSet V → W) (hadd : ∀ A B, φ (A + B) = φ A + φ B)
    (hsmul : ∀ (c : ℝ≥0) (A : RecessionConvexSet V), φ (c • A) = (c : ℝ) • φ A)
    (Φ : RobinsonSpace V →ₗ[ℝ] W) (hΦ : ∀ A, Φ (robinsonEmbed A) = φ A) :
    Φ = RobinsonSpace.lift φ hadd hsmul := GrothendieckSpace.lift_unique φ hadd hsmul Φ hΦ
/-- Existence and uniqueness of the linear factoring map through `RobinsonSpace V`. -/
theorem RobinsonSpace.existsUnique_linearMap {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : RecessionConvexSet V → W) (hadd : ∀ A B, φ (A + B) = φ A + φ B)
    (hsmul : ∀ (c : ℝ≥0) (A : RecessionConvexSet V), φ (c • A) = (c : ℝ) • φ A) :
    ∃! Φ : RobinsonSpace V →ₗ[ℝ] W, ∀ A, Φ (robinsonEmbed A) = φ A :=
  ⟨RobinsonSpace.lift φ hadd hsmul, RobinsonSpace.lift_robinsonEmbed φ hadd hsmul,
    fun Φ hΦ ↦ RobinsonSpace.lift_unique φ hadd hsmul Φ hΦ⟩
end Robinson

/-! ### Minkowski–Rådström–Hörmander space (`MRHSpace`) -/
section MRH
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- MRH equivalence relation `(A, B) ~ (C, D) ↔ cl(A + D) = cl(B + C)`. -/
noncomputable abbrev mrhSetoid : Setoid (BoundedConvexSet E × BoundedConvexSet E) :=
  pairSetoid (BoundedConvexSet E)
/-- Minkowski–Rådström–Hörmander vector space completion of `BoundedConvexSet E`. -/
noncomputable abbrev MRHSpace : Type _ := GrothendieckSpace (BoundedConvexSet E)
variable {E}
/-- Canonical embedding `A ↦ [A, 0]` of `BoundedConvexSet E` into `MRHSpace E`. -/
noncomputable def mrhEmbed (A : BoundedConvexSet E) : MRHSpace E := GrothendieckSpace.of A
/-- Definitional unfolding of `Convex.mrhEmbed`. -/
theorem mrhEmbed_def (A : BoundedConvexSet E) : mrhEmbed A = GrothendieckSpace.of A := rfl
@[simp] theorem mrhEmbed_zero : mrhEmbed (0 : BoundedConvexSet E) = 0 := rfl
@[simp] theorem mrhEmbed_add (A B : BoundedConvexSet E) :
    mrhEmbed (A + B) = mrhEmbed A + mrhEmbed B := GrothendieckSpace.of_add A B
@[simp] theorem mrhEmbed_smul (c : ℝ≥0) (A : BoundedConvexSet E) :
    mrhEmbed (c • A) = (c : ℝ) • mrhEmbed A := GrothendieckSpace.of_smul c A
/-- `Convex.mrhEmbed` is injective. -/
theorem mrhEmbed_injective : Function.Injective (mrhEmbed (E := E)) :=
  GrothendieckSpace.of_injective
@[simp] theorem mrhEmbed_eq_iff {A B : BoundedConvexSet E} :
    mrhEmbed A = mrhEmbed B ↔ A = B := mrhEmbed_injective.eq_iff
@[simp] theorem mrhEmbed_le_iff {A B : BoundedConvexSet E} :
    mrhEmbed A ≤ mrhEmbed B ↔ A ≤ B := GrothendieckSpace.of_le_iff
/-- **MRH Embedding Theorem**: unique linear factoring of additive `ℝ≥0`-homogeneous maps
`BoundedConvexSet E → W` through `MRHSpace E`. -/
noncomputable def MRHSpace.lift {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : BoundedConvexSet E → W) (hadd : ∀ A B, φ (A + B) = φ A + φ B)
    (hsmul : ∀ (c : ℝ≥0) (A : BoundedConvexSet E), φ (c • A) = (c : ℝ) • φ A) :
    MRHSpace E →ₗ[ℝ] W := GrothendieckSpace.lift φ hadd hsmul
@[simp] theorem MRHSpace.lift_mrhEmbed {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : BoundedConvexSet E → W) (hadd : ∀ A B, φ (A + B) = φ A + φ B)
    (hsmul : ∀ (c : ℝ≥0) (A : BoundedConvexSet E), φ (c • A) = (c : ℝ) • φ A)
    (A : BoundedConvexSet E) : MRHSpace.lift φ hadd hsmul (mrhEmbed A) = φ A :=
  GrothendieckSpace.lift_of φ hadd hsmul A
/-- Uniqueness in the MRH universal property. -/
theorem MRHSpace.lift_unique {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : BoundedConvexSet E → W) (hadd : ∀ A B, φ (A + B) = φ A + φ B)
    (hsmul : ∀ (c : ℝ≥0) (A : BoundedConvexSet E), φ (c • A) = (c : ℝ) • φ A)
    (Φ : MRHSpace E →ₗ[ℝ] W) (hΦ : ∀ A, Φ (mrhEmbed A) = φ A) :
    Φ = MRHSpace.lift φ hadd hsmul := GrothendieckSpace.lift_unique φ hadd hsmul Φ hΦ
/-- Existence and uniqueness of the linear factoring map through `MRHSpace E`. -/
theorem MRHSpace.existsUnique_linearMap {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : BoundedConvexSet E → W) (hadd : ∀ A B, φ (A + B) = φ A + φ B)
    (hsmul : ∀ (c : ℝ≥0) (A : BoundedConvexSet E), φ (c • A) = (c : ℝ) • φ A) :
    ∃! Φ : MRHSpace E →ₗ[ℝ] W, ∀ A, Φ (mrhEmbed A) = φ A :=
  ⟨MRHSpace.lift φ hadd hsmul, MRHSpace.lift_mrhEmbed φ hadd hsmul,
    fun Φ hΦ ↦ MRHSpace.lift_unique φ hadd hsmul Φ hΦ⟩
end MRH

/-! ### Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The closed downward vertical ray `{0} × ℝ≤0` in `EuclideanSpace ℝ (Fin 2)`, as a pointed cone.
-/
def downRayCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 = 0 ∧ x 1 ≤ 0}
  zero_mem' := ⟨rfl, le_rfl⟩
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2, add_nonpos]⟩
  smul_mem' c {x} hx := ⟨by simp [hx.1], by
    simp only [PiLp.smul_apply]; exact mul_nonpos_of_nonneg_of_nonpos c.2 hx.2⟩

@[simp] theorem mem_downRayCone {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ downRayCone ↔ x 0 = 0 ∧ x 1 ≤ 0 := Iff.rfl

/-- `Convex.downRayCone` is topologically closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_downRayCone : IsClosed (downRayCone : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq : (downRayCone : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : E2 | x 0 = 0} ∩ {x : E2 | x 1 ≤ 0} := by ext x; simp [mem_downRayCone]
  rw [heq]
  exact (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
      continuous_const).inter
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous continuous_const)

instance : Fact (IsClosed (downRayCone : Set (EuclideanSpace ℝ (Fin 2)))) := ⟨isClosed_downRayCone⟩

/-- Positive witness: `[0, 1] × ℝ≤0` is a nonzero element of `RecessionConvexSet downRayCone`. -/
def downRayStrip : RecessionConvexSet downRayCone where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 ≤ 0}
  nonempty' := ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl⟩
  isClosed' := by
    have heq : {x : E2 | x 0 ∈ Set.Icc 0 1 ∧ x 1 ≤ 0} =
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 ⁻¹' Set.Icc 0 1) ∩
          {x : E2 | x 1 ≤ 0} := by ext x; rfl
    rw [heq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous continuous_const)
  convex' := by
    rintro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Set.mem_Icc] at hx hy ⊢
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
      by nlinarith [hx.2, hy.2]⟩
  recessionCone_eq' := by
    ext v; simp only [Set.mem_recessionCone, mem_downRayCone]; constructor
    · intro hv; have hv1 := hv 0 ⟨⟨le_rfl, zero_le_one⟩, le_rfl⟩ 1 zero_le_one
      simp only [zero_add, one_smul, Set.mem_ofPred_eq, Set.mem_Icc] at hv1
      refine ⟨?_, hv1.2⟩; by_contra hv0; rcases lt_or_gt_of_ne hv0 with hlt | hgt
      · linarith [hv1.1.1]
      · have hbig := hv 0 ⟨⟨le_rfl, zero_le_one⟩, le_rfl⟩ (2 / v 0) (div_nonneg zero_le_two hgt.le)
        simp only [zero_add, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.smul_apply, smul_eq_mul] at hbig
        rw [div_mul_cancel₀ _ hgt.ne'] at hbig; linarith [hbig.1.2]
    · rintro ⟨hv0, hv1⟩ x hx t ht
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Set.mem_Icc] at hx ⊢
      rw [hv0, mul_zero, add_zero]
      exact ⟨hx.1, add_nonpos hx.2 (mul_nonpos_of_nonneg_of_nonpos ht hv1)⟩

@[simp] theorem mem_downRayStrip {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ downRayStrip ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 ≤ 0 := Iff.rfl

/-- `Convex.downRayStrip` is nonzero in `RecessionConvexSet downRayCone` and `RobinsonSpace`. -/
theorem downRayStrip_ne_zero : downRayStrip ≠ 0 ∧ robinsonEmbed downRayStrip ≠ 0 := by
  have hne : downRayStrip ≠ 0 := fun h ↦ by
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ downRayStrip := by simp
    rw [h] at hmem; change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ downRayCone at hmem
    simp at hmem
  exact ⟨hne, fun h ↦ hne (by rwa [← robinsonEmbed_zero, robinsonEmbed_eq_iff] at h)⟩

/-- Negative witness for closedness of Minkowski sums without shared recession cones: the closed
convex hyperbola branch `{(x₀, x₁) | 0 ≤ x₀ ∧ 1 ≤ x₀ * x₁}` and `downRayCone` have opposite
recession rays `±e₁` and a non-closed Minkowski sum. -/
theorem not_isClosed_hyperbola_add_downRayCone :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 1 ≤ x 0 * x 1}
    A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ Set.recessionCone ℝ A ∧
      -(EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
        Set.recessionCone ℝ (downRayCone : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ IsClosed (A + (downRayCone : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro A
  have hAne : A.Nonempty :=
    ⟨EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1, by simp [A]⟩
  have hAclosed : IsClosed A :=
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
      (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous))
  have hAconv : Convex ℝ A := by
    rintro x hx y hy a b ha hb hab
    simp only [A, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have hx0 : 0 < x 0 := lt_of_le_of_ne hx.1 fun h ↦ by
      have := hx.2; rw [← h, zero_mul] at this; linarith
    have hy0 : 0 < y 0 := lt_of_le_of_ne hy.1 fun h ↦ by
      have := hy.2; rw [← h, zero_mul] at this; linarith
    have hcross : 2 ≤ x 0 * y 1 + y 0 * x 1 := by
      have hmul : (x 0 * y 0) * 2 ≤ (x 0 * y 0) * (x 0 * y 1 + y 0 * x 1) := by
        calc (x 0 * y 0) * 2 ≤ x 0 ^ 2 + y 0 ^ 2 := by nlinarith [sq_nonneg (x 0 - y 0)]
          _ ≤ x 0 ^ 2 * (y 0 * y 1) + y 0 ^ 2 * (x 0 * x 1) := by
              nlinarith [hy.2, hx.2, sq_nonneg (x 0), sq_nonneg (y 0)]
          _ = (x 0 * y 0) * (x 0 * y 1 + y 0 * x 1) := by ring
      exact le_of_mul_le_mul_left hmul (mul_pos hx0 hy0)
    refine ⟨by nlinarith, ?_⟩
    calc 1 = (a + b) ^ 2 := by rw [hab, one_pow]
      _ = a ^ 2 * 1 + b ^ 2 * 1 + a * b * 2 := by ring
      _ ≤ a ^ 2 * (x 0 * x 1) + b ^ 2 * (y 0 * y 1) + a * b * (x 0 * y 1 + y 0 * x 1) := by
          nlinarith [hx.2, hy.2, hcross, sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
      _ = (a * x 0 + b * y 0) * (a * x 1 + b * y 1) := by ring
  have he1A : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ Set.recessionCone ℝ A := by
    rw [Set.mem_recessionCone]; intro x hx t ht
    simp only [A, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_one]
      at hx ⊢
    exact ⟨hx.1, by nlinarith [hx.1, hx.2, mul_nonneg hx.1 ht]⟩
  have hne1B : -(EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
      Set.recessionCone ℝ (downRayCone : Set E2) := by
    rw [PointedCone.recessionCone_coe]; change -EuclideanSpace.single (1 : Fin 2) 1 ∈ downRayCone
    simp
  refine ⟨hAne, hAclosed, hAconv, he1A, hne1B, fun hclosed ↦ ?_⟩
  have h0_mem : (0 : E2) ∈ closure (A + (downRayCone : Set E2)) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    set δ : ℝ := min (ε / 2) 1; have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
    set a : E2 :=
      δ • EuclideanSpace.single (0 : Fin 2) 1 + δ⁻¹ • EuclideanSpace.single (1 : Fin 2) 1
    set b : E2 := -(δ⁻¹ • EuclideanSpace.single (1 : Fin 2) 1)
    have ha_mem : a ∈ A := by
      simp only [A, a, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero,
        zero_add]
      exact ⟨hδ.le, by rw [mul_inv_cancel₀ hδ.ne']⟩
    have hb_mem : b ∈ (downRayCone : Set E2) := by
      change b ∈ downRayCone; rw [mem_downRayCone]; simp [b, inv_nonneg.mpr hδ.le]
    refine ⟨a + b, ⟨a, ha_mem, b, hb_mem, rfl⟩, ?_⟩
    have hab : a + b = δ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by dsimp [a, b]; abel
    rw [dist_zero_left, hab, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    simp only [PiLp.norm_single, norm_one, mul_one]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  rw [hclosed.closure_eq] at h0_mem; obtain ⟨a, ha, b, hb, hab⟩ := h0_mem
  have ha0 : a 0 = 0 := by
    have h0 := congrArg (fun z : E2 ↦ z 0) hab
    simp only [PiLp.add_apply, PiLp.zero_apply, (mem_downRayCone.mp hb).1, add_zero] at h0; exact h0
  have ha12 := ha.2; rw [ha0, zero_mul] at ha12; linarith

/-- Negative witness for `(olc)` without shared recession cones or boundedness: in
`EuclideanSpace ℝ (Fin 2)`, `[0, 1] × {0} + ℝ≥0 × {0} ⊆ ℝ≥0 × {0} + {0}` while
`[0, 1] × {0} ⊈ {0}`. -/
theorem exists_not_olc_without_recessionCone_eq :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 1 = 0}
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {0}
    B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      A + B ⊆ B + C ∧ ¬ (A ⊆ C) := by
  intro A B C
  refine ⟨⟨0, le_rfl, rfl⟩, ?_, ?_, ⟨0, rfl⟩, isClosed_singleton, convex_singleton 0, ?_, ?_⟩
  · have heq : B = {x : E2 | 0 ≤ x 0} ∩ {x : E2 | x 1 = 0} := by ext x; rfl
    rw [heq]; exact (isClosed_le continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
      (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous continuous_const)
  · rintro x hx y hy a b ha hb _
    simp only [B, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨a + b, ⟨add_nonneg ha.1.1 hb.1, by simp [ha.2, hb.2]⟩, 0, rfl, add_zero _⟩
  · intro h; have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ C :=
      h (by simp [A] : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ A); simp [C] at h1

/-- Positive and negative boundedness witnesses on `EuclideanSpace ℝ (Fin 2)`: the unit square
`[0, 1] × [0, 1]` defines a nonzero `BoundedConvexSet`, whereas `downRayCone` is unbounded. -/
theorem exists_boundedConvexSet_and_unbounded_cone_fin2 :
    (∃ K : BoundedConvexSet (EuclideanSpace ℝ (Fin 2)), K ≠ 0 ∧ mrhEmbed K ≠ 0) ∧
      ¬ Bornology.IsBounded (downRayCone : Set (EuclideanSpace ℝ (Fin 2))) := by
  let S : Set E2 := {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
  have hSclosed : IsClosed S := by
    have heq : S = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 ⁻¹' Set.Icc 0 1) ∩
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 ⁻¹' Set.Icc 0 1) := by ext x; rfl
    rw [heq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
  have hSbdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
    have h0n : 0 ≤ ‖x 0‖ := norm_nonneg _; have h1n : 0 ≤ ‖x 1‖ := norm_nonneg _
    have h0 : ‖x 0‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.1.1], hx.1.2⟩
    have h1 : ‖x 1‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.2.1], hx.2.2⟩
    have hnorm_sq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    exact (abs_le_of_sq_le_sq' (by nlinarith : ‖x‖ ^ 2 ≤ 2 ^ 2) (by norm_num)).2
  have hSconv : Convex ℝ S := by
    rintro x hx y hy a b ha hb hab
    simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Set.mem_Icc] at hx hy ⊢
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
      ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
  let K : BoundedConvexSet E2 :=
    ⟨S, ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, hSclosed, hSbdd, hSconv⟩
  have hKne : K ≠ 0 := fun h ↦ by
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ (K : Set E2) := by simp [K, S]
    rw [h] at hmem; change EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ ({0} : Set E2) at hmem
    simp at hmem
  refine ⟨⟨K, hKne, fun h ↦ hKne (by rwa [← mrhEmbed_zero, mrhEmbed_eq_iff] at h)⟩, fun hbdd ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  set v : E2 := (-(max R 0 + 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hv : v ∈ (downRayCone : Set E2) := by rw [SetLike.mem_coe, mem_downRayCone]; simp [v]
  have hnorm : ‖v‖ = max R 0 + 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [le_max_right R 0])]
    simp
  linarith [hR v hv, le_max_left R 0]

end Witnesses

end Convex
