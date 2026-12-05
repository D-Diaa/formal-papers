module

public import PaperLib.GroupTheory.Amenable.Coamenable
public import PaperLib.GroupTheory.Amenable.Kesten

import PaperLib.GroupTheory.Coset.Equivariant

/-!
# Schreier Markov Operators and Co-Spectral Radius of Subgroups

For a group `G`, a subgroup `H ≤ G`, and a finite subset `S : Finset G`, this module develops the
reusable $L^2(G / H)$ theory of left-translation operators `Subgroup.quotientLeftShift`, the
Schreier Markov averaging operator `Subgroup.schreierMarkovOp`, the measurable-space-free
co-spectral radius `Subgroup.coSpectralRadius`, and the $n$-step Schreier return probabilities
`Subgroup.schreierReturnProb`.

## Main declarations

* `Subgroup.quotientLeftShift`, `Subgroup.quotientLeftShift_def`,
  `Subgroup.coeFn_quotientLeftShift_apply`, `Subgroup.norm_quotientLeftShift_apply`,
  `Subgroup.quotientLeftShift_one`, `Subgroup.quotientLeftShift_mul`,
  `Subgroup.inner_quotientLeftShift_left`: unitary left translations on $L^2(G / H)$.
* `Subgroup.schreierMarkovOp`, `Subgroup.schreierMarkovOp_def`,
  `Subgroup.coeFn_schreierMarkovOp_apply`, `Subgroup.norm_schreierMarkovOp_le_one`,
  `Subgroup.inner_schreierMarkovOp_left`, `Subgroup.isSelfAdjoint_schreierMarkovOp`,
  `Subgroup.inner_sub_schreierMarkovOp_self`, `Subgroup.inner_sub_schreierMarkovOp_self_tsum`,
  `Subgroup.inner_sub_schreierMarkovOp_nonneg`, `Subgroup.inner_sub_schreierMarkovOp_abs_le`:
  Schreier Markov operator, self-adjointness, Dirichlet form, and absolute-value contraction.
* `Subgroup.coSpectralRadius`, `Subgroup.coSpectralRadius_def`,
  `Subgroup.coSpectralRadius_eq_norm_schreierMarkovOp`, `Subgroup.coSpectralRadius_nonneg`,
  `Subgroup.coSpectralRadius_le_one`, `Subgroup.forall_inner_sub_schreierMarkovOp_ge`,
  `Subgroup.lt_coSpectralRadius_of_finset_rayleigh`, `Subgroup.exists_finset_nonneg_rayleigh_gt`,
  `Subgroup.exists_orbit_finset_nonneg_rayleigh_gt`: co-spectral radius and Rayleigh criteria.
* `Subgroup.coSpectralRadius_map_mulEquiv`, `Subgroup.coSpectralRadius_conj`,
  `Subgroup.coSpectralRadius_mono`, `Subgroup.coSpectralRadius_eq_one_of_isCoamenable`,
  `Subgroup.isCoamenable_iff_coSpectralRadius_eq_one_of_closure`,
  `Subgroup.isCoamenable_iff_forall_coSpectralRadius_eq_one`,
  `Subgroup.exists_finset_lt_coSpectralRadius_of_agree`: invariance, monotonicity, co-amenability,
  and finite-cylinder lower semicontinuity.
* `Subgroup.schreierBaseMass`, `Subgroup.schreierReturnProb`, `Subgroup.schreierReturnProb_two_mul`,
  `Subgroup.tendsto_schreierReturnProb_two_mul_rpow`: return probabilities and convergence.
* `Subgroup.coSpectralRadius_eq_norm_markovAlgHom_bot`, `Subgroup.coSpectralRadius_top_eq_one`,
  `Subgroup.coSpectralRadius_bot_freeGroup_lt_one`,
  `Subgroup.coSpectralRadius_freeGroupParitySubgroup_eq_one`: bridge at `⊥` and witnesses.

* Following H. Kesten, *Full Banach mean values on
  countable groups*, Math. Scand. 7 (1959), 146–156, and P. Eymard, *Moyennes invariantes et
  représentations unitaires*, Lecture Notes in Math. 300, Springer, 1972.
-/

public section

open Filter Finset Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal InnerProductSpace MonoidAlgebra Pointwise Topology symmDiff

namespace Subgroup

/-! ### 1. Counting-measure `L²` helpers and equivariant isometric transport -/
section CountHelpers
private lemma measurePreserving_count_equiv {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace β] (e : α ≃ β) :
    MeasurePreserving e (count : Measure α) (count : Measure β) :=
  ⟨Measurable.of_discrete, Measure.ext fun s _ ↦ by
    rw [Measure.map_apply Measurable.of_discrete .of_discrete, ← e.image_symm_eq_preimage,
      Measure.count_injective_image e.symm.injective s]⟩

private noncomputable def lpCountEquiv {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] (e : α ≃ β) :
    Lp ℝ 2 (count : Measure β) ≃ₗᵢ[ℝ] Lp ℝ 2 (count : Measure α) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_count_equiv e)
    (measurePreserving_count_equiv e.symm) (.of_forall fun y ↦ e.apply_symm_apply y)

private lemma coeFn_lpCountEquiv {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] (e : α ≃ β) (f : Lp ℝ 2 (count : Measure β))
    (x : α) : (lpCountEquiv e f : α → ℝ) x = (f : β → ℝ) (e x) :=
  ae_count_iff.mp (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_count_equiv e)
    (measurePreserving_count_equiv e.symm) (.of_forall fun y ↦ e.apply_symm_apply y) f) x

private lemma hasSum_inner_count {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ξ η : Lp ℝ 2 (count : Measure α)) :
    HasSum (fun x : α ↦ (ξ : α → ℝ) x * (η : α → ℝ) x) ⟪ξ, η⟫_ℝ := by
  have h := hasSum_integral_measure (L2.integrable_inner (𝕜 := ℝ) ξ η)
  simp only [integral_dirac] at h; exact h.congr_fun fun x ↦ by simp [mul_comm]

private lemma hasSum_norm_sq_count {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ξ : Lp ℝ 2 (count : Measure α)) : HasSum (fun x : α ↦ ((ξ : α → ℝ) x) ^ 2) (‖ξ‖ ^ 2) := by
  simpa only [sq, real_inner_self_eq_norm_sq] using hasSum_inner_count ξ ξ

private lemma opNorm_conj_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) (U : F →L[ℝ] F) (hconj : ∀ x : E, U (e x) = e (T x)) :
    ‖U‖ = ‖T‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun x ↦ ?_)
  · rw [← e.apply_symm_apply y, hconj, e.norm_map, e.norm_map]; exact T.le_opNorm _
  · rw [← e.norm_map (T x), ← hconj, ← e.norm_map x]; exact U.le_opNorm _

private noncomputable def finsetLp {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (F : Finset α) (f : α → ℝ) : Lp ℝ 2 (count : Measure α) :=
  ∑ x ∈ F, f x • indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ)

private lemma coeFn_finsetLp {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [DecidableEq α] (F : Finset α) (f : α → ℝ) (y : α) :
    (finsetLp F f : α → ℝ) y = if y ∈ F then f y else 0 := by
  rw [finsetLp, ae_count_iff.mp (Lp.coeFn_finsetSum F fun x ↦
    f x • indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ)) y, Finset.sum_apply]
  have hterm (x : α) :
      ((f x • indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ) :
        Lp ℝ 2 (count : Measure α)) : α → ℝ) y = if y = x then f x else 0 := by
    rw [ae_count_iff.mp (Lp.coeFn_smul (f x)
        (indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ))) y, Pi.smul_apply,
      ae_count_iff.mp (indicatorConstLp_coeFn (p := 2) (μ := (count : Measure α))
        (s := ({x} : Set α)) (hs := measurableSet_singleton x) (hμs := by simp) (c := (1 : ℝ))) y]
    by_cases hyx : y = x <;> simp [hyx]
  simp_rw [hterm]; simp

private lemma norm_sq_finsetLp {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (F : Finset α) (f : α → ℝ) : ‖finsetLp F f‖ ^ 2 = ∑ x ∈ F, f x ^ 2 := by
  classical
  have hsum : ∑ x ∈ F, ((finsetLp F f : α → ℝ) x) ^ 2 = ∑ x ∈ F, f x ^ 2 :=
    Finset.sum_congr rfl fun x hx ↦ by simp [coeFn_finsetLp, hx]
  exact (hasSum_norm_sq_count (finsetLp F f)).unique
    (hsum ▸ hasSum_sum_of_ne_finset_zero fun y hy ↦ by simp [coeFn_finsetLp, hy])

private lemma norm_abs_count {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ξ : Lp ℝ 2 (count : Measure α)) : ‖|ξ|‖ = ‖ξ‖ := by
  have hfn : (fun x : α ↦ ((|ξ| : Lp ℝ 2 (count : Measure α)) : α → ℝ) x ^ 2) =
      fun x : α ↦ ((ξ : α → ℝ) x) ^ 2 :=
    funext fun x ↦ by simp [ae_count_iff.mp (Lp.coeFn_abs ξ) x]
  have hsq := (hasSum_norm_sq_count |ξ|).unique (hfn ▸ hasSum_norm_sq_count ξ)
  nlinarith [norm_nonneg |ξ|, norm_nonneg ξ]

private lemma exists_finset_trunc_approx {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {ξ : Lp ℝ 2 (count : Measure α)} (hξ : ‖ξ‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset α, ‖ξ - finsetLp F (fun x ↦ (ξ : α → ℝ) x)‖ < δ ∧
      ‖finsetLp F (fun x ↦ (ξ : α → ℝ) x)‖ ≤ 1 := by
  classical
  obtain ⟨F, hF⟩ := ((hasSum_norm_sq_count ξ).eventually
    (Metric.ball_mem_nhds (‖ξ‖ ^ 2) (sq_pos_of_pos hδ))).exists
  rw [hξ, one_pow, Real.dist_eq] at hF
  set ζ := finsetLp F (fun x ↦ (ξ : α → ℝ) x)
  have hsub_sq : ‖ξ - ζ‖ ^ 2 = 1 - ∑ x ∈ F, ((ξ : α → ℝ) x) ^ 2 := by
    have hpt : (fun y : α ↦ (((ξ - ζ : Lp ℝ 2 (count : Measure α)) : α → ℝ) y) ^ 2 +
        ((ζ : α → ℝ) y) ^ 2) = fun y : α ↦ ((ξ : α → ℝ) y) ^ 2 := funext fun y ↦ by
      rw [ae_count_iff.mp (Lp.coeFn_sub ξ ζ) y, Pi.sub_apply, coeFn_finsetLp]
      by_cases hy : y ∈ F <;> simp [hy]
    have heq := ((hasSum_norm_sq_count (ξ - ζ)).add (hasSum_norm_sq_count ζ)).unique
      (hpt ▸ hasSum_norm_sq_count ξ)
    rw [hξ, one_pow, norm_sq_finsetLp] at heq; linarith
  refine ⟨F, (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp (by rw [hsub_sq]; linarith [abs_lt.mp hF]), ?_⟩
  have hsq : ‖ζ‖ ^ 2 ≤ 1 := by
    rw [norm_sq_finsetLp]
    simpa [hξ] using sum_le_hasSum F (fun _ _ ↦ sq_nonneg _) (hasSum_norm_sq_count ξ)
  nlinarith [norm_nonneg ζ]

private lemma exists_finset_trunc_unit_approx {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {ξ : Lp ℝ 2 (count : Measure α)} (hξ : ‖ξ‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset α) (η : Lp ℝ 2 (count : Measure α)),
      ‖η‖ = 1 ∧ (∀ x ∉ F, (η : α → ℝ) x = 0) ∧ ‖η - ξ‖ < δ ∧
      ∃ w : α → ℝ, η = finsetLp F w := by
  classical
  set r : ℝ := min (1 / 2) (δ / 3)
  obtain ⟨F, hdist, -⟩ := exists_finset_trunc_approx hξ (by positivity : 0 < r)
  set ζ := finsetLp F (fun x ↦ (ξ : α → ℝ) x)
  have hζ_pos : 0 < ‖ζ‖ := by linarith [norm_sub_norm_le ξ ζ, show r ≤ 1 / 2 from min_le_left _ _]
  set η : Lp ℝ 2 (count : Measure α) := ‖ζ‖⁻¹ • ζ
  refine ⟨F, η, norm_smul_inv_norm (norm_pos_iff.mp hζ_pos), fun x hx ↦ by
    simp [η, ζ, ae_count_iff.mp (Lp.coeFn_smul ‖ζ‖⁻¹ ζ) x, coeFn_finsetLp, hx], ?_,
    ⟨fun x ↦ ‖ζ‖⁻¹ * (ξ : α → ℝ) x, by simp only [η, ζ, finsetLp, smul_sum, mul_smul]⟩⟩
  have hηζ : ‖η - ζ‖ = |1 - ‖ζ‖| := by
    calc ‖η - ζ‖ = |‖ζ‖⁻¹ - 1| * |‖ζ‖| := by
          rw [show η - ζ = (‖ζ‖⁻¹ - 1) • ζ by rw [sub_smul, one_smul], norm_smul,
            Real.norm_eq_abs, abs_of_pos hζ_pos]
      _ = |1 - ‖ζ‖| := by rw [← abs_mul, sub_mul, inv_mul_cancel₀ hζ_pos.ne', one_mul]
  calc ‖η - ξ‖ = ‖(η - ζ) + (ζ - ξ)‖ := by abel_nf
    _ ≤ ‖η - ζ‖ + ‖ζ - ξ‖ := norm_add_le _ _
    _ = |1 - ‖ζ‖| + ‖ξ - ζ‖ := by rw [hηζ, norm_sub_rev]
    _ ≤ 2 * ‖ξ - ζ‖ := by linarith [hξ ▸ abs_norm_sub_norm_le ξ ζ]
    _ < δ := by linarith [show r ≤ δ / 3 from min_le_right _ _]

private lemma exists_list_of_mem_closure {G : Type*} [Group G] {S : Finset G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) {k : G} (hk : k ∈ Subgroup.closure (S : Set G)) :
    ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = k :=
  Subgroup.closure_induction
    (p := fun x _ ↦ ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = x)
    (fun s hs ↦ ⟨[s], List.forall_mem_singleton.mpr (Finset.mem_coe.mp hs), List.prod_singleton⟩)
    ⟨[], by simp, by simp⟩
    (fun _ _ _ _ ⟨lx, hlx, hpx⟩ ⟨ly, hly, hpy⟩ ↦
      ⟨lx ++ ly, fun s hs ↦ (List.mem_append.mp hs).elim (hlx s) (hly s),
        by rw [List.prod_append, hpx, hpy]⟩)
    (fun _ _ ⟨lx, hlx, hpx⟩ ↦ ⟨(lx.map Inv.inv).reverse, fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      exact hS_symm t (hlx t ht), by rw [← hpx, List.prod_inv_reverse]⟩) hk

end CountHelpers

/-! ### 2. Left translation operators and Schreier Markov averaging operator -/

section SchreierMarkov

variable {G : Type*} [Group G] (H : Subgroup G)
variable [MeasurableSpace (G ⧸ H)] [DiscreteMeasurableSpace (G ⧸ H)]

/-- The unitary left-translation operator on $L^2(G / H, \mathrm{count})$ sending
$f \mapsto (q \mapsto f(g^{-1} \cdot q))$. -/
noncomputable def quotientLeftShift (g : G) :
    Lp ℝ 2 (count : Measure (G ⧸ H)) →L[ℝ] Lp ℝ 2 (count : Measure (G ⧸ H)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (g⁻¹ • · : G ⧸ H → G ⧸ H)
    (measurePreserving_count_equiv (MulAction.toPerm g⁻¹))).toContinuousLinearMap

/-- Definitional unfolding of `Subgroup.quotientLeftShift`. -/
theorem quotientLeftShift_def (g : G)
    (hmp : MeasurePreserving (g⁻¹ • · : G ⧸ H → G ⧸ H) count count) : H.quotientLeftShift g =
      (Lp.compMeasurePreservingₗᵢ ℝ (g⁻¹ • · : G ⧸ H → G ⧸ H) hmp).toContinuousLinearMap := (rfl)

/-- Pointwise evaluation of `Subgroup.quotientLeftShift H g f`. -/
@[simp, grind =] theorem coeFn_quotientLeftShift_apply (g : G)
    (f : Lp ℝ 2 (count : Measure (G ⧸ H))) (q : G ⧸ H) :
    (H.quotientLeftShift g f : G ⧸ H → ℝ) q = (f : G ⧸ H → ℝ) (g⁻¹ • q) :=
  ae_count_iff.mp (Lp.coeFn_compMeasurePreserving f
    (measurePreserving_count_equiv (MulAction.toPerm g⁻¹))) q

/-- Left translation on $L^2(G / H, \mathrm{count})$ is an isometry. -/
@[simp] theorem norm_quotientLeftShift_apply (g : G) (f : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    ‖H.quotientLeftShift g f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_count_equiv (MulAction.toPerm g⁻¹))

/-- Left translation by `1 : G` is the identity operator on $L^2(G / H, \mathrm{count})$. -/
@[simp] theorem quotientLeftShift_one :
    H.quotientLeftShift 1 = ContinuousLinearMap.id ℝ (Lp ℝ 2 (count : Measure (G ⧸ H))) := by
  ext1 f; exact Lp.ext (ae_count_iff.mpr fun q ↦ by simp)

/-- Left translation on $L^2(G / H, \mathrm{count})$ is multiplicative in `g : G`. -/
theorem quotientLeftShift_mul (g₁ g₂ : G) :
    H.quotientLeftShift (g₁ * g₂) = (H.quotientLeftShift g₁).comp (H.quotientLeftShift g₂) := by
  ext1 f; exact Lp.ext (ae_count_iff.mpr fun q ↦ by simp [mul_inv_rev, mul_smul])

/-- The adjoint of `Subgroup.quotientLeftShift H g` on $L^2(G / H, \mathrm{count})$ is
`Subgroup.quotientLeftShift H g⁻¹`. -/
theorem inner_quotientLeftShift_left (g : G) (f₁ f₂ : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    ⟪H.quotientLeftShift g f₁, f₂⟫_ℝ = ⟪f₁, H.quotientLeftShift g⁻¹ f₂⟫_ℝ := by
  have hcomp := (MulAction.toPerm g⁻¹ : G ⧸ H ≃ G ⧸ H).hasSum_iff.mpr
    (hasSum_inner_count f₁ (H.quotientLeftShift g⁻¹ f₂))
  exact (hasSum_inner_count (H.quotientLeftShift g f₁) f₂).unique (hcomp.congr_fun fun q ↦ by simp)

/-- The **Schreier Markov averaging operator** $M_S = |S|^{-1} \sum_{s \in S} U_s$ on
$L^2(G / H, \mathrm{count})$. -/
noncomputable def schreierMarkovOp (S : Finset G) :
    Lp ℝ 2 (count : Measure (G ⧸ H)) →L[ℝ] Lp ℝ 2 (count : Measure (G ⧸ H)) :=
  (#S : ℝ)⁻¹ • ∑ s ∈ S, H.quotientLeftShift s

/-- Definitional unfolding of `Subgroup.schreierMarkovOp`. -/
theorem schreierMarkovOp_def (S : Finset G) :
    H.schreierMarkovOp S = (#S : ℝ)⁻¹ • ∑ s ∈ S, H.quotientLeftShift s := (rfl)

/-- Vector-applied expansion of `Subgroup.schreierMarkovOp`. -/
theorem schreierMarkovOp_apply (S : Finset G) (f : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    H.schreierMarkovOp S f = (#S : ℝ)⁻¹ • ∑ s ∈ S, H.quotientLeftShift s f := by
  rw [schreierMarkovOp_def, smul_apply, FunLike.coe_sum, Finset.sum_apply]

/-- Pointwise evaluation formula $(M_S f)(q) = |S|^{-1} \sum_{s \in S} f(s^{-1} \cdot q)$. -/
@[simp, grind =] theorem coeFn_schreierMarkovOp_apply (S : Finset G)
    (f : Lp ℝ 2 (count : Measure (G ⧸ H))) (q : G ⧸ H) :
    (H.schreierMarkovOp S f : G ⧸ H → ℝ) q = (#S : ℝ)⁻¹ * ∑ s ∈ S, (f : G ⧸ H → ℝ) (s⁻¹ • q) := by
  rw [schreierMarkovOp_apply,
    ae_count_iff.mp (Lp.coeFn_smul (#S : ℝ)⁻¹ (∑ s ∈ S, H.quotientLeftShift s f)) q,
    Pi.smul_apply, smul_eq_mul,
    ae_count_iff.mp (Lp.coeFn_finsetSum S fun s ↦ H.quotientLeftShift s f) q, Finset.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ coeFn_quotientLeftShift_apply H s f q)

/-- For any nonempty finite set `S : Finset G`, `H.schreierMarkovOp S` is a contraction on
$L^2(G / H, \mathrm{count})$. -/
theorem norm_schreierMarkovOp_apply_le {S : Finset G} (hS : S.Nonempty)
    (f : Lp ℝ 2 (count : Measure (G ⧸ H))) : ‖H.schreierMarkovOp S f‖ ≤ ‖f‖ := by
  have hcard : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  calc ‖H.schreierMarkovOp S f‖
      = (#S : ℝ)⁻¹ * ‖∑ s ∈ S, H.quotientLeftShift s f‖ := by
        rw [schreierMarkovOp_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (#S : ℝ)⁻¹ * ∑ s ∈ S, ‖H.quotientLeftShift s f‖ := by gcongr; exact norm_sum_le _ _
    _ = (#S : ℝ)⁻¹ * ((#S : ℝ) * ‖f‖) := by simp
    _ = ‖f‖ := by field_simp

/-- For any nonempty finite set `S : Finset G`, `‖H.schreierMarkovOp S‖ ≤ 1`. -/
theorem norm_schreierMarkovOp_le_one {S : Finset G} (hS : S.Nonempty) :
    ‖H.schreierMarkovOp S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_schreierMarkovOp_apply_le H hS f

/-- When `S` is symmetric (`∀ s ∈ S, s⁻¹ ∈ S`), `H.schreierMarkovOp S` is symmetric with respect
to the $L^2(G / H, \mathrm{count})$ inner product. -/
theorem inner_schreierMarkovOp_left {S : Finset G} (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (f₁ f₂ : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    ⟪H.schreierMarkovOp S f₁, f₂⟫_ℝ = ⟪f₁, H.schreierMarkovOp S f₂⟫_ℝ := by
  rw [schreierMarkovOp_apply, schreierMarkovOp_apply, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum]
  congr 1
  calc ∑ s ∈ S, ⟪H.quotientLeftShift s f₁, f₂⟫_ℝ
      = ∑ s ∈ S, ⟪f₁, H.quotientLeftShift s⁻¹ f₂⟫_ℝ :=
        Finset.sum_congr rfl fun s _ ↦ inner_quotientLeftShift_left H s f₁ f₂
    _ = ∑ t ∈ S, ⟪f₁, H.quotientLeftShift t f₂⟫_ℝ :=
        Finset.sum_bij (fun s _ ↦ s⁻¹) (fun s hs ↦ hS s hs) (fun _ _ _ _ h ↦ inv_injective h)
          (fun t ht ↦ ⟨t⁻¹, hS t ht, inv_inv t⟩) fun _ _ ↦ rfl

/-- When `S` is symmetric, `H.schreierMarkovOp S` is self-adjoint. -/
theorem isSelfAdjoint_schreierMarkovOp {S : Finset G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    IsSelfAdjoint (H.schreierMarkovOp S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  exact inner_schreierMarkovOp_left H hS

/-- **Discrete Dirichlet Form Identity** (operator-norm form): for any nonempty finite `S`,
$\langle f - M_S f, f \rangle = \frac{1}{2 |S|} \sum_{s \in S} \|U_s f - f\|_2^2$. -/
theorem inner_sub_schreierMarkovOp_self {S : Finset G} (hS : S.Nonempty)
    (f : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    ⟪f - H.schreierMarkovOp S f, f⟫_ℝ =
      (2 * (#S : ℝ))⁻¹ * ∑ s ∈ S, ‖H.quotientLeftShift s f - f‖ ^ 2 := by
  have hcard : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hdisp (s : G) : ‖H.quotientLeftShift s f - f‖ ^ 2 =
      2 * ‖f‖ ^ 2 - 2 * ⟪H.quotientLeftShift s f, f⟫_ℝ := by
    rw [norm_sub_sq_real, norm_quotientLeftShift_apply]; ring
  simp_rw [hdisp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [inner_sub_left, real_inner_self_eq_norm_sq, schreierMarkovOp_apply, real_inner_smul_left,
    sum_inner]
  field_simp

/-- **Discrete Dirichlet Form Identity** (`tsum` pointwise form): for any nonempty symmetric `S`,
$\langle f - M_S f, f \rangle = \frac{1}{2 |S|} \sum_{s \in S} \sum'_q (f(s \cdot q) - f(q))^2$. -/
theorem inner_sub_schreierMarkovOp_self_tsum {S : Finset G} (hS_ne : S.Nonempty)
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (f : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    ⟪f - H.schreierMarkovOp S f, f⟫_ℝ =
      (2 * (#S : ℝ))⁻¹ *
        ∑ s ∈ S, ∑' q : G ⧸ H, ((f : G ⧸ H → ℝ) (s • q) - (f : G ⧸ H → ℝ) q) ^ 2 := by
  rw [inner_sub_schreierMarkovOp_self H hS_ne f]; congr 1
  have hterm (s : G) : ‖H.quotientLeftShift s f - f‖ ^ 2 =
      ∑' q : G ⧸ H, ((f : G ⧸ H → ℝ) (s⁻¹ • q) - (f : G ⧸ H → ℝ) q) ^ 2 := by
    rw [← (hasSum_norm_sq_count (H.quotientLeftShift s f - f)).tsum_eq]
    exact tsum_congr fun q ↦ by
      rw [ae_count_iff.mp (Lp.coeFn_sub (H.quotientLeftShift s f) f) q, Pi.sub_apply,
        coeFn_quotientLeftShift_apply]
  simp_rw [hterm]
  exact Finset.sum_bij (fun s _ ↦ s⁻¹) (fun s hs ↦ hS_symm s hs) (fun _ _ _ _ h ↦ inv_injective h)
    (fun t ht ↦ ⟨t⁻¹, hS_symm t ht, inv_inv t⟩) fun s _ ↦ by simp

/-- The Dirichlet form $\langle f - M_S f, f \rangle$ is nonnegative for every nonempty `S`. -/
theorem inner_sub_schreierMarkovOp_nonneg {S : Finset G} (hS : S.Nonempty)
    (f : Lp ℝ 2 (count : Measure (G ⧸ H))) : 0 ≤ ⟪f - H.schreierMarkovOp S f, f⟫_ℝ := by
  rw [inner_sub_schreierMarkovOp_self H hS f]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Taking pointwise absolute value `|f|` does not increase the Dirichlet form
$\langle f - M_S f, f \rangle$. -/
theorem inner_sub_schreierMarkovOp_abs_le {S : Finset G} (hS : S.Nonempty)
    (f : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    ⟪|f| - H.schreierMarkovOp S |f|, |f|⟫_ℝ ≤ ⟪f - H.schreierMarkovOp S f, f⟫_ℝ := by
  rw [inner_sub_schreierMarkovOp_self H hS |f|, inner_sub_schreierMarkovOp_self H hS f]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
  refine hasSum_le (fun q ↦ ?_) (hasSum_norm_sq_count (H.quotientLeftShift s |f| - |f|))
    (hasSum_norm_sq_count (H.quotientLeftShift s f - f))
  rw [ae_count_iff.mp (Lp.coeFn_sub (H.quotientLeftShift s |f|) |f|) q, Pi.sub_apply,
    coeFn_quotientLeftShift_apply, ae_count_iff.mp (Lp.coeFn_abs f) (s⁻¹ • q),
    ae_count_iff.mp (Lp.coeFn_abs f) q,
    ae_count_iff.mp (Lp.coeFn_sub (H.quotientLeftShift s f) f) q, Pi.sub_apply,
    coeFn_quotientLeftShift_apply, ← sq_abs (|(f : G ⧸ H → ℝ) (s⁻¹ • q)| - |(f : G ⧸ H → ℝ) q|),
    ← sq_abs ((f : G ⧸ H → ℝ) (s⁻¹ • q) - (f : G ⧸ H → ℝ) q)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le _ _) 2

/-- **Two-Step Contraction Bound**: for nonempty symmetric `S`,
$\|f - M_S^2 f\|_2^2 \le \|f\|_2^2 - \|M_S f\|_2^2$. -/
theorem norm_sub_schreierMarkovOp_sq_apply_sq_le {S : Finset G} (hS_ne : S.Nonempty)
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (f : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    ‖f - (H.schreierMarkovOp S ^ 2) f‖ ^ 2 ≤ ‖f‖ ^ 2 - ‖H.schreierMarkovOp S f‖ ^ 2 := by
  have hsq_apply :
      (H.schreierMarkovOp S ^ 2) f = H.schreierMarkovOp S (H.schreierMarkovOp S f) := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hinner : ⟪f, H.schreierMarkovOp S (H.schreierMarkovOp S f)⟫_ℝ =
      ‖H.schreierMarkovOp S f‖ ^ 2 := by
    rw [← inner_schreierMarkovOp_left H hS_symm, real_inner_self_eq_norm_sq]
  have hcontr := pow_le_pow_left₀ (norm_nonneg _)
    (norm_schreierMarkovOp_apply_le H hS_ne (H.schreierMarkovOp S f)) 2
  rw [hsq_apply, norm_sub_sq_real, hinner]; linarith

end SchreierMarkov

/-! ### 3. Co-spectral radius and Rayleigh variational characterizations -/

section CoSpectralRadius

variable {G : Type*} [Group G]

/-- The **co-spectral radius** $\rho(G / H, S) := \|M_S\|$ of a subgroup `H ≤ G` with respect to a
finite subset `S : Finset G`, defined using `MeasurableSpace (G ⧸ H) := ⊤`. -/
noncomputable def coSpectralRadius (H : Subgroup G) (S : Finset G) : ℝ :=
  let : MeasurableSpace (G ⧸ H) := ⊤
  ‖H.schreierMarkovOp S‖

/-- Definitional unfolding of `Subgroup.coSpectralRadius`. -/
theorem coSpectralRadius_def (H : Subgroup G) (S : Finset G) :
    H.coSpectralRadius S = (let : MeasurableSpace (G ⧸ H) := ⊤; ‖H.schreierMarkovOp S‖) := (rfl)

/-- For any discrete measurable space instance on `G ⧸ H`, `H.coSpectralRadius S` equals
`‖H.schreierMarkovOp S‖`. -/
theorem coSpectralRadius_eq_norm_schreierMarkovOp (H : Subgroup G)
    [m : MeasurableSpace (G ⧸ H)] [DiscreteMeasurableSpace (G ⧸ H)] (S : Finset G) :
    H.coSpectralRadius S = ‖H.schreierMarkovOp S‖ := by
  have hm : m = ⊤ := eq_top_iff.mpr fun _ _ ↦ .of_discrete; subst hm; rfl

/-- The co-spectral radius is always nonnegative. -/
theorem coSpectralRadius_nonneg (H : Subgroup G) (S : Finset G) : 0 ≤ H.coSpectralRadius S := by
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp]; exact norm_nonneg _

/-- For the empty subset `S = ∅`, `H.coSpectralRadius ∅ = 0`. -/
@[simp]
theorem coSpectralRadius_empty (H : Subgroup G) : H.coSpectralRadius ∅ = 0 := by
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp, schreierMarkovOp_def]; simp

/-- For any nonempty finite set `S : Finset G`, `H.coSpectralRadius S ≤ 1`. -/
theorem coSpectralRadius_le_one (H : Subgroup G) {S : Finset G} (hS : S.Nonempty) :
    H.coSpectralRadius S ≤ 1 := by
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp]; exact norm_schreierMarkovOp_le_one H hS

private lemma inner_schreierMarkovOp_le_opNorm_mul_norm_sq (H : Subgroup G)
    [MeasurableSpace (G ⧸ H)] [DiscreteMeasurableSpace (G ⧸ H)] (S : Finset G)
    (f : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    ⟪H.schreierMarkovOp S f, f⟫_ℝ ≤ ‖H.schreierMarkovOp S‖ * ‖f‖ ^ 2 := by
  calc ⟪H.schreierMarkovOp S f, f⟫_ℝ ≤ ‖H.schreierMarkovOp S f‖ * ‖f‖ := real_inner_le_norm _ _
    _ ≤ (‖H.schreierMarkovOp S‖ * ‖f‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_right ((H.schreierMarkovOp S).le_opNorm f) (norm_nonneg f)
    _ = ‖H.schreierMarkovOp S‖ * ‖f‖ ^ 2 := by ring

/-- Rayleigh lower bound on the Dirichlet form: for every `f ∈ L²(G / H, count)`,
`(1 - H.coSpectralRadius S) * ‖f‖ ^ 2 ≤ ⟪f - H.schreierMarkovOp S f, f⟫_ℝ`. -/
theorem forall_inner_sub_schreierMarkovOp_ge (H : Subgroup G) [MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] (S : Finset G) (f : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    (1 - H.coSpectralRadius S) * ‖f‖ ^ 2 ≤ ⟪f - H.schreierMarkovOp S f, f⟫_ℝ := by
  rw [coSpectralRadius_eq_norm_schreierMarkovOp, inner_sub_left, real_inner_self_eq_norm_sq]
  linarith [inner_schreierMarkovOp_le_opNorm_mul_norm_sq H S f]

private lemma exists_unit_abs_inner_gt_of_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖T‖) : ∃ x : E, ‖x‖ = 1 ∧ r < |⟪T x, x⟫_ℝ| := by
  by_contra hno; push Not at hno
  have hquad (u : E) : |⟪T u, u⟫_ℝ| ≤ r * ‖u‖ ^ 2 := by
    by_cases hu : u = 0
    · simp [hu]
    · have h1 := hno (‖u‖⁻¹ • u) (norm_smul_inv_norm hu)
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u))] at h1
      have hne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)
      have heq : ‖u‖⁻¹ * (‖u‖⁻¹ * |⟪T u, u⟫_ℝ|) * ‖u‖ ^ 2 = |⟪T u, u⟫_ℝ| := by field_simp
      linarith
  have hop : ‖T‖ ≤ r := ContinuousLinearMap.opNorm_le_bound T hr0 fun x ↦ by
    by_cases hTx : T x = 0
    · rw [hTx, norm_zero]; positivity
    · have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
      set y : E := (‖x‖ / ‖T x‖) • T x
      have hy_norm : ‖y‖ = ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hTx_pos.ne']
      have hpol : 4 * ⟪T x, y⟫_ℝ = ⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        linarith [show ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ by rw [hT, real_inner_comm]]
      have hinner_xy : ⟪T x, y⟫_ℝ = ‖x‖ * ‖T x‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp
      have hpara : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ hTx (by simp [hx0])
      rw [hy_norm] at hpara
      nlinarith [(le_abs_self _).trans (hquad (x + y)), (neg_le_abs _).trans (hquad (x - y))]
  linarith

private lemma inner_schreierMarkovOp_finsetLp (H : Subgroup G) [MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] {S : Finset G} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (F : Finset (G ⧸ H)) (f : G ⧸ H → ℝ) (hf0 : ∀ q ∉ F, f q = 0) :
    ⟪H.schreierMarkovOp S (finsetLp F f), finsetLp F f⟫_ℝ =
      (#S : ℝ)⁻¹ * ∑ s ∈ S, ∑ q ∈ F, f q * f (s • q) := by
  classical
  have hval (q : G ⧸ H) : (finsetLp F f : G ⧸ H → ℝ) q = f q := by
    rw [coeFn_finsetLp]; by_cases hq : q ∈ F <;> simp [hq, hf0]
  have hsum : ⟪H.schreierMarkovOp S (finsetLp F f), finsetLp F f⟫_ℝ =
      ∑ q ∈ F, (H.schreierMarkovOp S (finsetLp F f) : G ⧸ H → ℝ) q * f q := by
    have hcongr : ∑ q ∈ F, (H.schreierMarkovOp S (finsetLp F f) : G ⧸ H → ℝ) q *
        (finsetLp F f : G ⧸ H → ℝ) q =
        ∑ q ∈ F, (H.schreierMarkovOp S (finsetLp F f) : G ⧸ H → ℝ) q * f q :=
      Finset.sum_congr rfl fun q _ ↦ by rw [hval q]
    exact (hasSum_inner_count _ _).unique
      (hcongr ▸ hasSum_sum_of_ne_finset_zero fun q hq ↦ by simp [hval q, hf0 q hq])
  rw [hsum]
  simp_rw [coeFn_schreierMarkovOp_apply, hval, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; congr 1
  exact Finset.sum_bij (fun s _ ↦ s⁻¹) (fun s hs ↦ hS_symm s hs)
    (fun _ _ _ _ h ↦ inv_injective h) (fun t ht ↦ ⟨t⁻¹, hS_symm t ht, inv_inv t⟩)
    fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ by simp [mul_comm]

/-- Lower bound on `H.coSpectralRadius S` from a finitely supported Rayleigh witness. -/
theorem lt_coSpectralRadius_of_finset_rayleigh (H : Subgroup G) {S : Finset G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) {F : Finset (G ⧸ H)} {f : G ⧸ H → ℝ}
    (hfsupp : ∀ q ∉ F, f q = 0) (hfpos : 0 < ∑ q ∈ F, f q ^ 2) {r : ℝ}
    (hray : r * (∑ q ∈ F, f q ^ 2) < (#S : ℝ)⁻¹ * ∑ s ∈ S, ∑ q ∈ F, f q * f (s • q)) :
    r < H.coSpectralRadius S := by
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp]
  set v : Lp ℝ 2 (count : Measure (G ⧸ H)) := finsetLp F f
  have hcs := inner_schreierMarkovOp_le_opNorm_mul_norm_sq H S v
  rw [norm_sq_finsetLp, inner_schreierMarkovOp_finsetLp H hS_symm F f hfsupp] at hcs
  exact lt_of_mul_lt_mul_right (by linarith) hfpos.le

/-- **Finitely supported nonnegative Rayleigh characterization**: for nonempty symmetric `S` and
any `r < H.coSpectralRadius S`, there exist a finite set `F : Finset (G ⧸ H)` and a nonnegative
function `f : G ⧸ H → ℝ` supported on `F` with strictly positive $\ell^2$-mass and Rayleigh
quotient strictly exceeding `r`. -/
theorem exists_finset_nonneg_rayleigh_gt (H : Subgroup G) {S : Finset G} (hS_ne : S.Nonempty)
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) {r : ℝ} (hr : r < H.coSpectralRadius S) :
    ∃ (F : Finset (G ⧸ H)) (f : G ⧸ H → ℝ),
      (∀ q, 0 ≤ f q) ∧ (∀ q ∉ F, f q = 0) ∧ 0 < ∑ q ∈ F, f q ^ 2 ∧
        r * (∑ q ∈ F, f q ^ 2) < (#S : ℝ)⁻¹ * ∑ s ∈ S, ∑ q ∈ F, f q * f (s • q) := by
  classical
  by_cases hr0 : r < 0
  · refine ⟨{((1 : G) : G ⧸ H)}, fun q ↦ if q = ((1 : G) : G ⧸ H) then 1 else 0,
      fun q ↦ by dsimp only; split_ifs <;> norm_num,
      fun q hq ↦ by simp [Finset.mem_singleton.not.mp hq], by simp, ?_⟩
    have hnn : 0 ≤ (#S : ℝ)⁻¹ * ∑ s ∈ S, ∑ q ∈ ({((1 : G) : G ⧸ H)} : Finset (G ⧸ H)),
        (if q = ((1 : G) : G ⧸ H) then (1 : ℝ) else 0) *
          (if s • q = ((1 : G) : G ⧸ H) then 1 else 0) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    simpa using lt_of_lt_of_le hr0 hnn
  push Not at hr0
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp] at hr
  set M := H.schreierMarkovOp S
  obtain ⟨ξ, hξ1, hξr⟩ := exists_unit_abs_inner_gt_of_isSymmetric M
    (inner_schreierMarkovOp_left H hS_symm) hr0 hr
  set η : Lp ℝ 2 (count : Measure (G ⧸ H)) := |ξ|
  have hη_apply (q : G ⧸ H) : (η : G ⧸ H → ℝ) q = |(ξ : G ⧸ H → ℝ) q| :=
    ae_count_iff.mp (Lp.coeFn_abs ξ) q
  have hη1 : ‖η‖ = 1 := (norm_abs_count ξ).trans hξ1
  have hη_inner : |⟪M ξ, ξ⟫_ℝ| ≤ ⟪M η, η⟫_ℝ := by
    have habs_le (q : G ⧸ H) :
        |(M ξ : G ⧸ H → ℝ) q * (ξ : G ⧸ H → ℝ) q| ≤ (M η : G ⧸ H → ℝ) q * (η : G ⧸ H → ℝ) q := by
      rw [abs_mul, ← hη_apply q]
      refine mul_le_mul_of_nonneg_right ?_ (hη_apply q ▸ abs_nonneg _)
      rw [coeFn_schreierMarkovOp_apply, coeFn_schreierMarkovOp_apply, abs_mul,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun s _ ↦ (hη_apply _).symm)) (by positivity)
    have h1 := hasSum_inner_count (M ξ) ξ
    have h2 := hasSum_inner_count (M η) η
    exact abs_le.mpr ⟨by linarith [hasSum_le (fun q ↦ (neg_le_abs _).trans (habs_le q)) h1.neg h2],
      hasSum_le (fun q ↦ (le_abs_self _).trans (habs_le q)) h1 h2⟩
  set gap : ℝ := ⟪M η, η⟫_ℝ - r
  have hgap : 0 < gap := sub_pos.mpr (lt_of_lt_of_le hξr hη_inner)
  set δ : ℝ := min (1 / 2) (gap / (2 * (‖M‖ + r + 1)))
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hζ_dist, hζ_norm_le⟩ := exists_finset_trunc_approx hη1 hδ
  set f : G ⧸ H → ℝ := fun q ↦ if q ∈ F then (η : G ⧸ H → ℝ) q else 0
  set ζ : Lp ℝ 2 (count : Measure (G ⧸ H)) := finsetLp F f
  have hζ_eq : ζ = finsetLp F (fun q ↦ (η : G ⧸ H → ℝ) q) :=
    Finset.sum_congr rfl fun q hq ↦ by simp [f, hq]
  rw [← hζ_eq] at hζ_dist hζ_norm_le
  have hζ_pos : 0 < ‖ζ‖ := by linarith [norm_sub_norm_le η ζ, show δ ≤ 1 / 2 from min_le_left _ _]
  have hdiff : |⟪M η, η⟫_ℝ - ⟪M ζ, ζ⟫_ℝ| ≤ 2 * ‖M‖ * ‖η - ζ‖ := by
    have hsplit : ⟪M η, η⟫_ℝ - ⟪M ζ, ζ⟫_ℝ = ⟪M (η - ζ), η⟫_ℝ + ⟪M ζ, η - ζ⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      linarith [show ⟪M ζ, η⟫_ℝ = ⟪M η, ζ⟫_ℝ by
        rw [inner_schreierMarkovOp_left H hS_symm, real_inner_comm]]
    rw [hsplit]
    calc |⟪M (η - ζ), η⟫_ℝ + ⟪M ζ, η - ζ⟫_ℝ|
        ≤ ‖M (η - ζ)‖ * ‖η‖ + ‖M ζ‖ * ‖η - ζ‖ :=
          (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
            (abs_real_inner_le_norm _ _))
      _ ≤ (‖M‖ * ‖η - ζ‖) * 1 + (‖M‖ * 1) * ‖η - ζ‖ := by
          rw [hη1]; exact add_le_add (mul_le_mul_of_nonneg_right (M.le_opNorm _) zero_le_one)
            (mul_le_mul_of_nonneg_right ((M.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hζ_norm_le (norm_nonneg M))) (norm_nonneg _))
      _ = 2 * ‖M‖ * ‖η - ζ‖ := by ring
  have h2Mδ : 2 * ‖M‖ * ‖η - ζ‖ < gap := by
    have h1 := mul_le_mul_of_nonneg_left hζ_dist.le (by positivity : 0 ≤ 2 * ‖M‖)
    have h2 : 2 * (‖M‖ + r + 1) * δ ≤ gap := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    nlinarith [norm_nonneg M, hr0, hδ]
  refine ⟨F, f, fun q ↦ by dsimp only [f]; split_ifs <;> [exact hη_apply q ▸ abs_nonneg _; rfl],
    fun q hq ↦ ite_eq_right hq, by rw [← norm_sq_finsetLp F f]; exact sq_pos_of_pos hζ_pos, ?_⟩
  rw [← norm_sq_finsetLp F f,
    ← inner_schreierMarkovOp_finsetLp H hS_symm F f fun q hq ↦ ite_eq_right hq]
  have hsq : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
  linarith [le_abs_self (⟪M η, η⟫_ℝ - ⟪M ζ, ζ⟫_ℝ), mul_le_of_le_one_right hr0 hsq]

/-- **Single-orbit ball Rayleigh characterization**: for nonempty symmetric `S` and any
`r < H.coSpectralRadius S`, there exist a base point `g : G`, a radius `R : ℕ`, a finite set
`F : Finset (G ⧸ H)` contained in the `R`-step `S`-ball around `(g : G ⧸ H)`, and a nonnegative
function `f : G ⧸ H → ℝ` supported on `F` with Rayleigh quotient strictly exceeding `r`. -/
theorem exists_orbit_finset_nonneg_rayleigh_gt (H : Subgroup G) {S : Finset G}
    (hS_ne : S.Nonempty) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) {r : ℝ} (hr : r < H.coSpectralRadius S) :
    ∃ (g : G) (R : ℕ) (F : Finset (G ⧸ H)) (f : G ⧸ H → ℝ),
      (∀ q ∈ F, ∃ l : List G, l.length ≤ R ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod • (g : G ⧸ H) = q) ∧
      (∀ q, 0 ≤ f q) ∧ (∀ q ∉ F, f q = 0) ∧ 0 < ∑ q ∈ F, f q ^ 2 ∧
        r * (∑ q ∈ F, f q ^ 2) < (#S : ℝ)⁻¹ * ∑ s ∈ S, ∑ q ∈ F, f q * f (s • q) := by
  classical
  obtain ⟨F, f, hf0, hfsupp, -, hray⟩ := exists_finset_nonneg_rayleigh_gt H hS_ne hS_symm hr
  set K : Subgroup G := Subgroup.closure (S : Set G)
  let orbitOf : G ⧸ H → Quotient (MulAction.orbitRel K (G ⧸ H)) := Quotient.mk _
  set O : Finset (Quotient (MulAction.orbitRel K (G ⧸ H))) := F.image orbitOf
  let piece (c : Quotient (MulAction.orbitRel K (G ⧸ H))) : Finset (G ⧸ H) :=
    F.filter fun q ↦ orbitOf q = c
  have hsum_norm : ∑ q ∈ F, f q ^ 2 = ∑ c ∈ O, ∑ q ∈ piece c, f q ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (g := orbitOf) (t := O)
      (fun q hq ↦ Finset.mem_image_of_mem orbitOf hq) (fun q ↦ f q ^ 2)).symm
  have hsum_ray : ∑ s ∈ S, ∑ q ∈ F, f q * f (s • q) =
      ∑ c ∈ O, ∑ s ∈ S, ∑ q ∈ piece c, f q * f (s • q) := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_fiberwise_of_maps_to (g := orbitOf) (t := O)
      (fun q hq ↦ Finset.mem_image_of_mem orbitOf hq) (fun q ↦ f q * f (s • q))).symm
  rw [hsum_norm, hsum_ray, Finset.mul_sum, Finset.mul_sum] at hray
  have hex_c : ∃ c ∈ O,
      r * (∑ q ∈ piece c, f q ^ 2) < (#S : ℝ)⁻¹ * ∑ s ∈ S, ∑ q ∈ piece c, f q * f (s • q) := by
    by_contra hno; push Not at hno; exact (Finset.sum_le_sum hno).not_gt hray
  obtain ⟨c, hcO, hc_ray⟩ := hex_c
  have hc_pos : 0 < ∑ q ∈ piece c, f q ^ 2 := by
    by_contra hle; push Not at hle
    have hzero : ∀ q ∈ piece c, f q = 0 := fun q hq ↦
      sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hq).trans hle)
        (sq_nonneg _))
    rw [Finset.sum_eq_zero fun q hq ↦ by rw [hzero q hq]; ring, mul_zero,
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun q hq ↦ by rw [hzero q hq, zero_mul],
      mul_zero] at hc_ray
    exact lt_irrefl 0 hc_ray
  obtain ⟨q₀, -, hq₀c⟩ := Finset.mem_image.mp hcO
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
  have hreach (q : G ⧸ H) (hq : q ∈ piece c) :
      ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod • (g : G ⧸ H) = q := by
    obtain ⟨⟨k, hk⟩, hkg⟩ := Quotient.exact ((Finset.mem_filter.mp hq).2.trans hq₀c.symm)
    obtain ⟨l, hlS, hlp⟩ := exists_list_of_mem_closure hS_symm hk
    exact ⟨l, hlS, hlp.symm ▸ hkg⟩
  choose lw hlwS hlw_smul using hreach
  set R : ℕ := (piece c).attach.sup fun q ↦ (lw q.1 q.2).length
  let fc : G ⧸ H → ℝ := fun q ↦ if q ∈ piece c then f q else 0
  have hfc_smul (s : G) (hs : s ∈ S) (q : G ⧸ H) (hq : q ∈ piece c) : fc (s • q) = f (s • q) := by
    have hrel : (MulAction.orbitRel K (G ⧸ H)).r (s • q) q :=
      ⟨⟨s, Subgroup.subset_closure (Finset.mem_coe.mpr hs)⟩, rfl⟩
    have horb : orbitOf (s • q) = c := (Quotient.sound hrel).trans (Finset.mem_filter.mp hq).2
    by_cases hsq : s • q ∈ F
    · exact ite_eq_left (Finset.mem_filter.mpr ⟨hsq, horb⟩)
    · exact (ite_eq_right fun h ↦ hsq (Finset.mem_filter.mp h).1).trans (hfsupp _ hsq).symm
  have hsum_fc : ∑ q ∈ piece c, fc q ^ 2 = ∑ q ∈ piece c, f q ^ 2 :=
    Finset.sum_congr rfl fun q hq ↦ by dsimp only [fc]; rw [ite_eq_left hq]
  have hsum_fc_ray : ∑ s ∈ S, ∑ q ∈ piece c, fc q * fc (s • q) =
      ∑ s ∈ S, ∑ q ∈ piece c, f q * f (s • q) :=
    Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun q hq ↦ by
      rw [hfc_smul s hs q hq]; dsimp only [fc]; rw [ite_eq_left hq]
  refine ⟨g, R, piece c, fc, fun q hq ↦ ⟨lw q hq, ?_, hlwS q hq, hlw_smul q hq⟩,
    fun q ↦ by dsimp only [fc]; split_ifs <;> [exact hf0 q; rfl],
    fun q hq ↦ ite_eq_right hq, hsum_fc ▸ hc_pos, by rwa [hsum_fc, hsum_fc_ray]⟩
  exact Finset.le_sup (f := fun x : {x // x ∈ piece c} ↦ (lw x.1 x.2).length)
    (Finset.mem_attach _ ⟨q, hq⟩)

end CoSpectralRadius

/-! ### 4. Isomorphism and conjugation invariance, monotonicity, and lower semicontinuity -/

section InvarianceAndSemicontinuity

variable {G G' : Type*} [Group G] [Group G']

/-- **Isomorphism transport of co-spectral radius**: for any group isomorphism `e : G ≃* G'`,
`coSpectralRadius (H.map e) (S.map e.toEmbedding) = coSpectralRadius H S`. -/
theorem coSpectralRadius_map_mulEquiv (e : G ≃* G') (H : Subgroup G) (S : Finset G) :
    (H.map (e : G →* G')).coSpectralRadius (S.map e.toEmbedding) = H.coSpectralRadius S := by
  let : MeasurableSpace (G ⧸ H) := ⊤
  let : MeasurableSpace (G' ⧸ H.map (e : G →* G')) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp, coSpectralRadius_eq_norm_schreierMarkovOp]
  let eqv : G ⧸ H ≃ G' ⧸ H.map (e : G →* G') := Subgroup.quotientCongr e rfl
  let U : Lp ℝ 2 (count : Measure (G ⧸ H)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (count : Measure (G' ⧸ H.map (e : G →* G'))) := lpCountEquiv eqv.symm
  refine opNorm_conj_linearIsometryEquiv U (H.schreierMarkovOp S)
    ((H.map (e : G →* G')).schreierMarkovOp (S.map e.toEmbedding)) fun f ↦ ?_
  refine Lp.ext (ae_count_iff.mpr fun q' ↦ ?_)
  rw [coeFn_schreierMarkovOp_apply, coeFn_lpCountEquiv, coeFn_schreierMarkovOp_apply,
    Finset.card_map, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coeFn_lpCountEquiv]
  congr 1
  have hsmul := Subgroup.quotientCongr_smul e (rfl : H.map (e : G →* G') = _) s⁻¹ (eqv.symm q')
  have hinv : eqv.symm ((e s)⁻¹ • q') = s⁻¹ • eqv.symm q' := by
    apply eqv.injective
    rw [eqv.apply_symm_apply, hsmul, map_inv, eqv.apply_symm_apply]
  exact hinv

/-- **Conjugation invariance of co-spectral radius**:
`coSpectralRadius (MulAut.conj g • H) S = coSpectralRadius H S`. -/
theorem coSpectralRadius_conj (g : G) (H : Subgroup G) (S : Finset G) :
    (MulAut.conj g • H).coSpectralRadius S = H.coSpectralRadius S := by
  let : MeasurableSpace (G ⧸ H) := ⊤
  let : MeasurableSpace (G ⧸ (MulAut.conj g • H)) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp, coSpectralRadius_eq_norm_schreierMarkovOp]
  let eqv : G ⧸ H ≃ G ⧸ (MulAut.conj g • H) :=
    { toFun := Quotient.map' (fun x : G ↦ x * g⁻¹) fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply] at hxy ⊢
        rw [show (x * g⁻¹)⁻¹ * (y * g⁻¹) = g * (x⁻¹ * y) * g⁻¹ by group]; exact ⟨_, hxy, rfl⟩
      invFun := Quotient.map' (fun x : G ↦ x * g) fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply] at hxy ⊢; obtain ⟨h, hh, hheq⟩ := hxy
        have hconj : (x * g)⁻¹ * (y * g) = h := by
          have : g * h * g⁻¹ = x⁻¹ * y := hheq
          calc (x * g)⁻¹ * (y * g) = g⁻¹ * (x⁻¹ * y) * g := by group
            _ = g⁻¹ * (g * h * g⁻¹) * g := by rw [← this]
            _ = h := by group
        exact hconj ▸ hh
      left_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by
        change ((x * g⁻¹ * g : G) : G ⧸ H) = (x : G ⧸ H); rw [inv_mul_cancel_right]
      right_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by
        change ((x * g * g⁻¹ : G) : G ⧸ (MulAut.conj g • H)) = (x : G ⧸ (MulAut.conj g • H))
        rw [mul_inv_cancel_right] }
  have heqv_symm_smul (s : G) (q' : G ⧸ (MulAut.conj g • H)) :
      eqv.symm (s • q') = s • eqv.symm q' :=
    Quotient.inductionOn' q' fun x ↦ by
      change ((s * x * g : G) : G ⧸ H) = ((s * (x * g) : G) : G ⧸ H); rw [mul_assoc]
  refine opNorm_conj_linearIsometryEquiv (lpCountEquiv eqv.symm) (H.schreierMarkovOp S)
    ((MulAut.conj g • H).schreierMarkovOp S) fun f ↦ Lp.ext (ae_count_iff.mpr fun q' ↦ ?_)
  rw [coeFn_schreierMarkovOp_apply, coeFn_lpCountEquiv, coeFn_schreierMarkovOp_apply]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by rw [coeFn_lpCountEquiv, heqv_symm_smul])

/-- **Subgroup monotonicity of co-spectral radius**: if `H₁ ≤ H₂` and `S` is nonempty symmetric,
then `H₁.coSpectralRadius S ≤ H₂.coSpectralRadius S`. -/
theorem coSpectralRadius_mono {H₁ H₂ : Subgroup G} (h12 : H₁ ≤ H₂) {S : Finset G}
    (hS_ne : S.Nonempty) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    H₁.coSpectralRadius S ≤ H₂.coSpectralRadius S := by
  classical
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨F, f, -, hfsupp, hfpos, hray⟩ := exists_finset_nonneg_rayleigh_gt H₁ hS_ne hS_symm hr
  let π : G ⧸ H₁ → G ⧸ H₂ := Subgroup.quotientMapOfLE h12
  have hπ_smul (s : G) (q : G ⧸ H₁) : π (s • q) = s • π q := Quotient.inductionOn' q fun _ ↦ rfl
  set F₂ : Finset (G ⧸ H₂) := F.image π
  let fib (y : G ⧸ H₂) : Finset (G ⧸ H₁) := F.filter fun q ↦ π q = y
  let g : G ⧸ H₂ → ℝ := fun y ↦ Real.sqrt (∑ q ∈ fib y, f q ^ 2)
  have hg_norm : ∑ y ∈ F₂, g y ^ 2 = ∑ q ∈ F, f q ^ 2 := by
    simp_rw [g, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_fiberwise_of_maps_to (g := π) (t := F₂)
      (fun q hq ↦ Finset.mem_image_of_mem π hq) (fun q ↦ f q ^ 2)
  have hg_supp (y : G ⧸ H₂) (hy : y ∉ F₂) : g y = 0 := by
    have hempty : fib y = ∅ := Finset.filter_eq_empty_iff.mpr fun q hq hπq ↦
      hy (hπq ▸ Finset.mem_image_of_mem π hq)
    simp [g, hempty]
  have hfiber_cs (s : G) (y : G ⧸ H₂) : ∑ q ∈ fib y, f q * f (s • q) ≤ g y * g (s • y) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt (fib y) f fun q ↦ f (s • q)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    have hsub : ((fib y).filter fun q ↦ s • q ∈ F).image (s • ·) ⊆ fib (s • y) := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2,
        by rw [hπ_smul, (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2]⟩
    calc ∑ q ∈ fib y, f (s • q) ^ 2
        = ∑ q ∈ (fib y).filter (fun q ↦ s • q ∈ F), f (s • q) ^ 2 := by
          have h0 : ∑ q ∈ (fib y).filter (fun q ↦ ¬ s • q ∈ F), f (s • q) ^ 2 = 0 :=
            Finset.sum_eq_zero fun q hq ↦ by rw [hfsupp _ (Finset.mem_filter.mp hq).2]; ring
          linarith [Finset.sum_filter_add_sum_filter_not (fib y) (fun q ↦ s • q ∈ F)
            (f := fun q ↦ f (s • q) ^ 2)]
      _ = ∑ p ∈ ((fib y).filter (fun q ↦ s • q ∈ F)).image (s • ·), f p ^ 2 := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ MulAction.injective s h]
      _ ≤ ∑ p ∈ fib (s • y), f p ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hray_le : ∑ s ∈ S, ∑ q ∈ F, f q * f (s • q) ≤ ∑ s ∈ S, ∑ y ∈ F₂, g y * g (s • y) :=
    Finset.sum_le_sum fun s _ ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := F₂)
        (fun q hq ↦ Finset.mem_image_of_mem π hq)]
      exact Finset.sum_le_sum fun y _ ↦ hfiber_cs s y
  refine lt_coSpectralRadius_of_finset_rayleigh H₂ hS_symm hg_supp (hg_norm ▸ hfpos) ?_
  rw [hg_norm]; exact hray.trans_le (mul_le_mul_of_nonneg_left hray_le (by positivity))

/-- **Finite-cylinder lower semicontinuity**: for any nonempty symmetric `S : Finset G` and any
`r < H.coSpectralRadius S`, there exists a finite set `W : Finset G` such that every subgroup
`K : Subgroup G` agreeing with `H` on `W` satisfies `r < K.coSpectralRadius S`. -/
theorem exists_finset_lt_coSpectralRadius_of_agree (H : Subgroup G) {S : Finset G}
    (hS_ne : S.Nonempty) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) {r : ℝ} (hr : r < H.coSpectralRadius S) :
    ∃ W : Finset G, ∀ K : Subgroup G, (∀ w ∈ W, w ∈ K ↔ w ∈ H) → r < K.coSpectralRadius S := by
  classical
  obtain ⟨F, f, hf0, hfsupp, hfpos, hray⟩ := exists_finset_nonneg_rayleigh_gt H hS_ne hS_symm hr
  let t : G ⧸ H → G := Quotient.out
  have ht_mk (q : G ⧸ H) : ((t q : G) : G ⧸ H) = q := QuotientGroup.out_eq' q
  set W : Finset G := ((insert 1 S) ×ˢ (F ×ˢ F)).image fun p ↦ (t p.2.1)⁻¹ * p.1 * t p.2.2
  refine ⟨W, fun K hKH ↦ ?_⟩
  have hmem_W {s : G} (hs : s ∈ insert 1 S) {q₁ q₂ : G ⧸ H} (h1 : q₁ ∈ F) (h2 : q₂ ∈ F) :
      (t q₁)⁻¹ * s * t q₂ ∈ W :=
    Finset.mem_image.mpr ⟨(s, (q₁, q₂)),
      Finset.mem_product.mpr ⟨hs, Finset.mem_product.mpr ⟨h1, h2⟩⟩, rfl⟩
  let ι : G ⧸ H → G ⧸ K := fun q ↦ ((t q : G) : G ⧸ K)
  have hι_inj : Set.InjOn ι F := fun q₁ h1 q₂ h2 h12 ↦ by
    have hmemH : (t q₁)⁻¹ * t q₂ ∈ H := by
      simpa using (hKH _ (hmem_W (Finset.mem_insert_self 1 S) h1 h2)).mp
        (by simpa using QuotientGroup.eq.mp h12)
    rw [← ht_mk q₁, ← ht_mk q₂]; exact QuotientGroup.eq.mpr hmemH
  set FK : Finset (G ⧸ K) := F.image ι
  let g : G ⧸ K → ℝ := fun p ↦ if hp : ∃ q ∈ F, ι q = p then f hp.choose else 0
  have hg_ι {q : G ⧸ H} (hq : q ∈ F) : g (ι q) = f q := by
    have hex : ∃ q' ∈ F, ι q' = ι q := ⟨q, hq, rfl⟩
    rw [show g (ι q) = f hex.choose from dite_eq_left hex]
    exact congrArg f (hι_inj hex.choose_spec.1 hq hex.choose_spec.2)
  have hg_supp (p : G ⧸ K) (hp : p ∉ FK) : g p = 0 :=
    dite_eq_right fun ⟨q, hq, hqp⟩ ↦ hp (Finset.mem_image.mpr ⟨q, hq, hqp⟩)
  have hg_smul {s : G} (hs : s ∈ S) {q : G ⧸ H} (hq : q ∈ F) : f (s • q) ≤ g (s • ι q) := by
    by_cases hsq : s • q ∈ F
    · have hmemH : (t (s • q))⁻¹ * s * t q ∈ H := by
        have heq : ((t (s • q) : G) : G ⧸ H) = ((s * t q : G) : G ⧸ H) :=
          calc ((t (s • q) : G) : G ⧸ H) = s • q := ht_mk _
            _ = s • ((t q : G) : G ⧸ H) := by rw [ht_mk]
            _ = ((s * t q : G) : G ⧸ H) := rfl
        simpa [mul_assoc] using QuotientGroup.eq.mp heq
      have hmemK : (t (s • q))⁻¹ * s * t q ∈ K :=
        (hKH _ (hmem_W (Finset.mem_insert_of_mem hs) hsq hq)).mpr hmemH
      have hι_eq : s • ι q = ι (s • q) :=
        (QuotientGroup.eq.mpr (by simpa [mul_assoc] using hmemK)).symm
      rw [hι_eq, hg_ι hsq]
    · rw [hfsupp _ hsq]; dsimp only [g]; split_ifs with h
      · exact hf0 h.choose
      · rfl
  have hg_norm : ∑ p ∈ FK, g p ^ 2 = ∑ q ∈ F, f q ^ 2 := by
    rw [Finset.sum_image hι_inj]; exact Finset.sum_congr rfl fun q hq ↦ by rw [hg_ι hq]
  have hsum_le : ∑ s ∈ S, ∑ q ∈ F, f q * f (s • q) ≤ ∑ s ∈ S, ∑ p ∈ FK, g p * g (s • p) :=
    Finset.sum_le_sum fun s hs ↦ by
      rw [Finset.sum_image hι_inj]
      exact Finset.sum_le_sum fun q hq ↦ by
        rw [hg_ι hq]; exact mul_le_mul_of_nonneg_left (hg_smul hs hq) (hf0 q)
  refine lt_coSpectralRadius_of_finset_rayleigh K hS_symm hg_supp (hg_norm ▸ hfpos) ?_
  rw [hg_norm]; exact hray.trans_le (mul_le_mul_of_nonneg_left hsum_le (by positivity))

end InvarianceAndSemicontinuity

/-! ### 5. Kesten-type co-amenability criteria -/

section CoamenableCriteria

variable {G : Type*} [Group G]

/-- If `H ≤ G` is co-amenable and `S : Finset G` is nonempty, then `H.coSpectralRadius S = 1`. -/
theorem coSpectralRadius_eq_one_of_isCoamenable {H : Subgroup G} (hH : H.IsCoamenable)
    {S : Finset G} (hS : S.Nonempty) : H.coSpectralRadius S = 1 := by
  classical
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp]
  refine le_antisymm (norm_schreierMarkovOp_le_one H hS) (le_of_forall_sub_le fun ε hε ↦ ?_)
  obtain ⟨F, hF_ne, hF_fol⟩ :=
    (MulAction.isAmenable_iff_foelner.mp (isCoamenable_iff.mp hH)) S (ε ^ 2) (sq_pos_of_pos hε)
  set u : Lp ℝ 2 (count : Measure (G ⧸ H)) := finsetLp F fun _ ↦ 1
  have hu_sq : ‖u‖ ^ 2 = (#F : ℝ) := by simp [u, norm_sq_finsetLp]
  have hu_pos : 0 < ‖u‖ := by
    have hcard : (0 : ℝ) < #F := Nat.cast_pos.mpr hF_ne.card_pos
    nlinarith [norm_nonneg u]
  have hdisp (s : G) (hs : s ∈ S) : ‖H.quotientLeftShift s u - u‖ ≤ ε * ‖u‖ := by
    have hsq : ‖H.quotientLeftShift s u - u‖ ^ 2 = (#((s • F) ∆ F) : ℝ) := by
      have hpt (q : G ⧸ H) :
          (((H.quotientLeftShift s u - u : Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ) q) ^ 2 =
            if q ∈ (s • F) ∆ F then (1 : ℝ) else 0 := by
        rw [ae_count_iff.mp (Lp.coeFn_sub (H.quotientLeftShift s u) u) q, Pi.sub_apply,
          coeFn_quotientLeftShift_apply, coeFn_finsetLp, coeFn_finsetLp]
        have hmem : q ∈ (s • F) ∆ F ↔ (s⁻¹ • q ∈ F ∧ q ∉ F) ∨ (q ∈ F ∧ s⁻¹ • q ∉ F) := by
          simp [Finset.mem_symmDiff, Finset.inv_smul_mem_iff]
        by_cases h1 : s⁻¹ • q ∈ F <;> by_cases h2 : q ∈ F <;> simp [hmem, h1, h2]
      exact (hasSum_norm_sq_count _).unique (by
        simp_rw [hpt]
        simpa using hasSum_sum_of_ne_finset_zero (s := (s • F) ∆ F)
          (f := fun q : G ⧸ H ↦ if q ∈ (s • F) ∆ F then (1 : ℝ) else 0) fun _ hq ↦ ite_eq_right hq)
    exact ((sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [hsq, mul_pow, hu_sq]; exact hF_fol s hs)).le
  have hcard : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hsub : H.schreierMarkovOp S u - u = (#S : ℝ)⁻¹ • ∑ s ∈ S, (H.quotientLeftShift s u - u) := by
    rw [schreierMarkovOp_apply, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard.ne', one_smul]
  have hdiff : ‖H.schreierMarkovOp S u - u‖ ≤ ε * ‖u‖ := by
    calc ‖H.schreierMarkovOp S u - u‖
        = (#S : ℝ)⁻¹ * ‖∑ s ∈ S, (H.quotientLeftShift s u - u)‖ := by
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (#S : ℝ)⁻¹ * ∑ s ∈ S, ‖H.quotientLeftShift s u - u‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ (#S : ℝ)⁻¹ * ∑ _ ∈ S, (ε * ‖u‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdisp) (by positivity)
      _ = ε * ‖u‖ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  have htri : ‖u‖ - ‖H.schreierMarkovOp S u‖ ≤ ‖H.schreierMarkovOp S u - u‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le u (H.schreierMarkovOp S u)
  refine le_of_mul_le_mul_right (by linarith [(H.schreierMarkovOp S).le_opNorm u]) hu_pos

private lemma norm_quotientLeftShift_list_prod_sub_le (H : Subgroup G) [MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] (u : Lp ℝ 2 (count : Measure (G ⧸ H))) {c : ℝ}
    (hc : 0 ≤ c) : ∀ l : List G, (∀ s ∈ l, ‖H.quotientLeftShift s u - u‖ ≤ c) →
      ‖H.quotientLeftShift l.prod u - u‖ ≤ (l.length : ℝ) * c
  | [], _ => by simp
  | s :: t, hl => by
      have hsplit : H.quotientLeftShift (s * t.prod) u - u =
          H.quotientLeftShift s (H.quotientLeftShift t.prod u - u) +
            (H.quotientLeftShift s u - u) := by
        rw [quotientLeftShift_mul, ContinuousLinearMap.comp_apply, map_sub]; abel
      calc ‖H.quotientLeftShift (s :: t).prod u - u‖
          ≤ ‖H.quotientLeftShift s (H.quotientLeftShift t.prod u - u)‖ +
              ‖H.quotientLeftShift s u - u‖ := by rw [List.prod_cons, hsplit]; exact norm_add_le _ _
        _ ≤ (t.length : ℝ) * c + c := by
            rw [norm_quotientLeftShift_apply]
            exact add_le_add (norm_quotientLeftShift_list_prod_sub_le H u hc t fun x hx ↦
              hl x (List.mem_cons_of_mem s hx)) (hl s List.mem_cons_self)
        _ = ((s :: t).length : ℝ) * c := by simp [add_mul]

private lemma exists_unit_lt_norm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖T‖) : ∃ ξ : E, ‖ξ‖ = 1 ∧ r < ‖T ξ‖ := by
  obtain ⟨ξ₀, hξ₀⟩ := T.exists_mul_lt_of_lt_opNorm hr0 hr
  have hne : ξ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hξ₀
  refine ⟨‖ξ₀‖⁻¹ • ξ₀, norm_smul_inv_norm hne, ?_⟩
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  rwa [lt_inv_mul_iff₀ (norm_pos_iff.mpr hne), mul_comm]

private lemma exists_almost_inv_unit_of_norm_schreierMarkovOp_eq_one (H : Subgroup G)
    [MeasurableSpace (G ⧸ H)] [DiscreteMeasurableSpace (G ⧸ H)] {S : Finset G}
    (hS_ne : S.Nonempty) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hM1 : ‖H.schreierMarkovOp S‖ = 1)
    {c : ℝ} (hc : 0 < c) :
    ∃ u : Lp ℝ 2 (count : Measure (G ⧸ H)),
      ‖u‖ = 1 ∧ ∀ s ∈ S, ‖H.quotientLeftShift s u - u‖ ≤ c := by
  set M := H.schreierMarkovOp S
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS_ne.card_pos
  set δ : ℝ := min (1 / 2) (c ^ 2 / (2 * (#S : ℝ)))
  have hδ : 0 < δ := by positivity
  have hrad : 0 < 1 - δ ^ 2 / 4 := by nlinarith [show δ ≤ 1 / 2 from min_le_left _ _]
  obtain ⟨ξ, hξ1, hMξ⟩ := exists_unit_lt_norm_apply M (Real.sqrt_nonneg _)
    (hM1 ▸ (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
      (by rw [Real.sq_sqrt hrad.le]; nlinarith [sq_pos_of_pos hδ]))
  set ξa : Lp ℝ 2 (count : Measure (G ⧸ H)) := |ξ|
  have hξa_apply (q : G ⧸ H) : (ξa : G ⧸ H → ℝ) q = |(ξ : G ⧸ H → ℝ) q| :=
    ae_count_iff.mp (Lp.coeFn_abs ξ) q
  have hξa1 : ‖ξa‖ = 1 := (norm_abs_count ξ).trans hξ1
  have hMξ_le : ‖M ξ‖ ^ 2 ≤ ‖M ξa‖ ^ 2 := by
    refine hasSum_le (fun q ↦ ?_) (hasSum_norm_sq_count (M ξ)) (hasSum_norm_sq_count (M ξa))
    have habs : |(M ξ : G ⧸ H → ℝ) q| ≤ (M ξa : G ⧸ H → ℝ) q := by
      rw [coeFn_schreierMarkovOp_apply, coeFn_schreierMarkovOp_apply, abs_mul,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun s _ ↦ (hξa_apply _).symm)) (by positivity)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hMξa_sq : 1 - δ ^ 2 / 4 < ‖M ξa‖ ^ 2 := by
    have hr_sq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr hMξ
    rw [Real.sq_sqrt hrad.le] at hr_sq; linarith
  have hinner_nn : 0 ≤ ⟪ξa, M ξa⟫_ℝ :=
    hasSum_le (fun q ↦ mul_nonneg (hξa_apply q ▸ abs_nonneg _) (by
        rw [coeFn_schreierMarkovOp_apply]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hξa_apply _ ▸ abs_nonneg _)))
      hasSum_zero (hasSum_inner_count ξa (M ξa))
  set ζ : Lp ℝ 2 (count : Measure (G ⧸ H)) := ξa + M ξa
  have hζ_ge : 1 ≤ ‖ζ‖ := by
    have hsq : 1 ≤ ‖ζ‖ ^ 2 := by rw [norm_add_sq_real, hξa1]; nlinarith [sq_nonneg ‖M ξa‖]
    nlinarith [norm_nonneg ζ]
  have hζ_disp : ‖ζ - M ζ‖ < δ := by
    have heq : ζ - M ζ = ξa - (M ^ 2) ξa := by
      simp only [ζ, map_add, sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; abel
    have hcontr := norm_sub_schreierMarkovOp_sq_apply_sq_le H hS_ne hS_symm ξa
    rw [hξa1, one_pow] at hcontr
    linarith [(sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ δ / 2)).mp
      (show ‖ζ - M ζ‖ ^ 2 < (δ / 2) ^ 2 by rw [heq]; nlinarith)]
  set u : Lp ℝ 2 (count : Measure (G ⧸ H)) := ‖ζ‖⁻¹ • ζ
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hζ_ge))
  have hu_dir : ⟪u - M u, u⟫_ℝ < δ := by
    calc ⟪u - M u, u⟫_ℝ ≤ ‖u - M u‖ * ‖u‖ := real_inner_le_norm _ _
      _ = ‖ζ‖⁻¹ * ‖ζ - M ζ‖ := by
          rw [hu1, mul_one, show u - M u = ‖ζ‖⁻¹ • (ζ - M ζ) by simp only [u, map_smul, smul_sub],
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ζ))]
      _ ≤ 1 * ‖ζ - M ζ‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hζ_ge) (norm_nonneg _)
      _ < δ := by linarith
  refine ⟨u, hu1, fun s hs ↦ ?_⟩
  have hsingle : (2 * (#S : ℝ))⁻¹ * ‖H.quotientLeftShift s u - u‖ ^ 2 ≤ ⟪u - M u, u⟫_ℝ := by
    rw [inner_sub_schreierMarkovOp_self H hS_ne u]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun t ↦ ‖H.quotientLeftShift t u - u‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hs) (by positivity)
  have h1 : (2 * (#S : ℝ))⁻¹ * ‖H.quotientLeftShift s u - u‖ ^ 2 < (2 * (#S : ℝ))⁻¹ * c ^ 2 :=
    calc (2 * (#S : ℝ))⁻¹ * ‖H.quotientLeftShift s u - u‖ ^ 2 < δ := lt_of_le_of_lt hsingle hu_dir
      _ ≤ c ^ 2 / (2 * (#S : ℝ)) := min_le_right _ _
      _ = (2 * (#S : ℝ))⁻¹ * c ^ 2 := by ring
  exact ((sq_lt_sq₀ (norm_nonneg _) hc.le).mp (lt_of_mul_lt_mul_left h1 (by positivity))).le

private lemma tsum_sq_sub_le_two_mul_norm (H : Subgroup G) [MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] {F : Finset (G ⧸ H)} {η : Lp ℝ 2 (count : Measure (G ⧸ H))}
    (hη1 : ‖η‖ = 1) (hηF : ∀ q ∉ F, (η : G ⧸ H → ℝ) q = 0) (g : G) :
    ∑' q : G ⧸ H, |((η : G ⧸ H → ℝ) (g⁻¹ • q)) ^ 2 - ((η : G ⧸ H → ℝ) q) ^ 2| ≤
      2 * ‖H.quotientLeftShift g η - η‖ := by
  classical
  set Uη := H.quotientLeftShift g η; set d := Uη - η; set T : Finset (G ⧸ H) := F ∪ (g • F)
  rw [tsum_eq_sum (s := T) fun q hqT ↦ by
    simp [hηF q fun h ↦ hqT (mem_union_left _ h),
      hηF (g⁻¹ • q) fun h ↦ hqT (mem_union_right _ (Finset.inv_smul_mem_iff.mp h))]]
  have hpt (q : G ⧸ H) :
      |((η : G ⧸ H → ℝ) (g⁻¹ • q)) ^ 2 - ((η : G ⧸ H → ℝ) q) ^ 2| ≤
        |(d : G ⧸ H → ℝ) q| * (|(Uη : G ⧸ H → ℝ) q| + |(η : G ⧸ H → ℝ) q|) := by
    have hU := coeFn_quotientLeftShift_apply H g η q
    have hd : (d : G ⧸ H → ℝ) q = (Uη : G ⧸ H → ℝ) q - (η : G ⧸ H → ℝ) q :=
      (ae_count_iff.mp (Lp.coeFn_sub Uη η) q).trans (Pi.sub_apply _ _ q)
    rw [show ((η : G ⧸ H → ℝ) (g⁻¹ • q)) ^ 2 - ((η : G ⧸ H → ℝ) q) ^ 2 =
        ((Uη : G ⧸ H → ℝ) q - (η : G ⧸ H → ℝ) q) * ((Uη : G ⧸ H → ℝ) q + (η : G ⧸ H → ℝ) q) by
          rw [hU]; ring, abs_mul, hd]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
  have hsq1 : ∑ q ∈ T, |(d : G ⧸ H → ℝ) q| ^ 2 ≤ ‖d‖ ^ 2 := by
    simpa only [sq_abs] using sum_le_hasSum T (fun _ _ ↦ sq_nonneg _) (hasSum_norm_sq_count d)
  have hsq2 : ∑ q ∈ T, (|(Uη : G ⧸ H → ℝ) q| + |(η : G ⧸ H → ℝ) q|) ^ 2 ≤ 4 := by
    have hpt2 (q : G ⧸ H) : (|(Uη : G ⧸ H → ℝ) q| + |(η : G ⧸ H → ℝ) q|) ^ 2 ≤
        2 * ((Uη : G ⧸ H → ℝ) q) ^ 2 + 2 * ((η : G ⧸ H → ℝ) q) ^ 2 := by
      nlinarith [sq_nonneg (|(Uη : G ⧸ H → ℝ) q| - |(η : G ⧸ H → ℝ) q|),
        sq_abs ((Uη : G ⧸ H → ℝ) q), sq_abs ((η : G ⧸ H → ℝ) q)]
    have hle : ∑ q ∈ T, (|(Uη : G ⧸ H → ℝ) q| + |(η : G ⧸ H → ℝ) q|) ^ 2 ≤
        2 * (∑ q ∈ T, ((Uη : G ⧸ H → ℝ) q) ^ 2) + 2 * (∑ q ∈ T, ((η : G ⧸ H → ℝ) q) ^ 2) := by
      refine (Finset.sum_le_sum fun q _ ↦ hpt2 q).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have ha : ∑ q ∈ T, ((Uη : G ⧸ H → ℝ) q) ^ 2 ≤ 1 := by
      simpa [Uη, hη1] using sum_le_hasSum T (fun _ _ ↦ sq_nonneg _) (hasSum_norm_sq_count Uη)
    have hb : ∑ q ∈ T, ((η : G ⧸ H → ℝ) q) ^ 2 ≤ 1 := by
      simpa [hη1] using sum_le_hasSum T (fun _ _ ↦ sq_nonneg _) (hasSum_norm_sq_count η)
    linarith
  calc ∑ q ∈ T, |((η : G ⧸ H → ℝ) (g⁻¹ • q)) ^ 2 - ((η : G ⧸ H → ℝ) q) ^ 2|
      ≤ √(∑ q ∈ T, |(d : G ⧸ H → ℝ) q| ^ 2) *
          √(∑ q ∈ T, (|(Uη : G ⧸ H → ℝ) q| + |(η : G ⧸ H → ℝ) q|) ^ 2) :=
        (Finset.sum_le_sum fun q _ ↦ hpt q).trans (Real.sum_mul_le_sqrt_mul_sqrt T _ _)
    _ ≤ √(‖d‖ ^ 2) * √(4 : ℝ) := by gcongr
    _ = 2 * ‖d‖ := by
        rw [Real.sqrt_sq (norm_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two, mul_comm]

private lemma exists_reiter_of_norm_schreierMarkovOp_eq_one (H : Subgroup G)
    [MeasurableSpace (G ⧸ H)] [DiscreteMeasurableSpace (G ⧸ H)] {S : Finset G}
    (hS_ne : S.Nonempty) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hM1 : ‖H.schreierMarkovOp S‖ = 1)
    (K : Finset G) (hK : ∀ g ∈ K, g ∈ Subgroup.closure (S : Set G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : G ⧸ H → ℝ, 0 ≤ p ∧ p.HasFiniteSupport ∧ ∑' q, p q = 1 ∧
      ∑ g ∈ K, ∑' q, |p (g⁻¹ • q) - p q| < ε := by
  classical
  choose l hl_mem hl_prod using fun g hg ↦ exists_list_of_mem_closure hS_symm (hK g hg)
  set R : ℕ := K.attach.sup (fun g ↦ (l g.1 g.2).length) + 1
  set δ₁ : ℝ := ε / (4 * ((#K : ℝ) + 1)); set c : ℝ := δ₁ / (2 * (R : ℝ))
  have hR_pos : (0 : ℝ) < R := by positivity
  have hδ₁ : 0 < δ₁ := by positivity
  have hc : 0 < c := by positivity
  obtain ⟨u, hu1, hu_supp⟩ :=
    exists_almost_inv_unit_of_norm_schreierMarkovOp_eq_one H hS_ne hS_symm hM1 hc
  have huK (g : G) (hg : g ∈ K) : ‖H.quotientLeftShift g u - u‖ < δ₁ := by
    have hlen : ((l g hg).length : ℝ) ≤ R := by
      exact_mod_cast Nat.le_succ_of_le (Finset.le_sup
        (f := fun x : {x // x ∈ K} ↦ (l x.1 x.2).length) (Finset.mem_attach _ ⟨g, hg⟩))
    calc ‖H.quotientLeftShift g u - u‖
        = ‖H.quotientLeftShift (l g hg).prod u - u‖ := by rw [hl_prod g hg]
      _ ≤ ((l g hg).length : ℝ) * c := norm_quotientLeftShift_list_prod_sub_le H u hc.le (l g hg)
          fun s hs ↦ hu_supp s (hl_mem g hg s hs)
      _ ≤ (R : ℝ) * c := mul_le_mul_of_nonneg_right hlen hc.le
      _ = δ₁ / 2 := by dsimp only [c]; field_simp
      _ < δ₁ := half_lt_self hδ₁
  obtain ⟨F, η, hη1, hηF, hηu, -⟩ := exists_finset_trunc_unit_approx hu1 (half_pos hδ₁)
  have hηK (g : G) (hg : g ∈ K) : ‖H.quotientLeftShift g η - η‖ < 2 * δ₁ := by
    have hsplit : H.quotientLeftShift g η - η =
        H.quotientLeftShift g (η - u) + (H.quotientLeftShift g u - u) + (u - η) := by
      rw [map_sub]; abel
    calc ‖H.quotientLeftShift g η - η‖
        ≤ ‖H.quotientLeftShift g (η - u)‖ + ‖H.quotientLeftShift g u - u‖ + ‖u - η‖ :=
          (hsplit ▸ norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = 2 * ‖η - u‖ + ‖H.quotientLeftShift g u - u‖ := by
          rw [norm_quotientLeftShift_apply, norm_sub_rev]; ring
      _ < 2 * δ₁ := by linarith [huK g hg]
  refine ⟨fun q ↦ ((η : G ⧸ H → ℝ) q) ^ 2, fun _ ↦ sq_nonneg _,
    F.finite_toSet.subset fun q hq ↦ by by_contra hqF; exact hq (by simp [hηF q hqF]),
    by simpa [hη1] using (hasSum_norm_sq_count η).tsum_eq, ?_⟩
  calc ∑ g ∈ K, ∑' q, |((η : G ⧸ H → ℝ) (g⁻¹ • q)) ^ 2 - ((η : G ⧸ H → ℝ) q) ^ 2|
      ≤ ∑ _ ∈ K, (4 * δ₁) := Finset.sum_le_sum fun g hg ↦
        (tsum_sq_sub_le_two_mul_norm H hη1 hηF g).trans (by linarith [hηK g hg])
    _ = (#K : ℝ) * (ε / ((#K : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [δ₁]; field_simp
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith

/-- **Kesten's Co-Amenability Criterion** (generating set): if `S : Finset G` is nonempty,
symmetric, and generates `G`, then `H` is co-amenable in `G` if and only if
`H.coSpectralRadius S = 1`. -/
theorem isCoamenable_iff_coSpectralRadius_eq_one_of_closure (H : Subgroup G) {S : Finset G}
    (hS_ne : S.Nonempty) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : H.IsCoamenable ↔ H.coSpectralRadius S = 1 := by
  refine ⟨fun hH ↦ coSpectralRadius_eq_one_of_isCoamenable hH hS_ne, fun h1 ↦ ?_⟩
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [coSpectralRadius_eq_norm_schreierMarkovOp] at h1
  rw [isCoamenable_iff, MulAction.isAmenable_iff_reiter]
  exact fun K ε hε ↦ exists_reiter_of_norm_schreierMarkovOp_eq_one H hS_ne hS_symm h1 K
    (fun g _ ↦ by simp [hgen]) hε

/-- **General Co-Amenability Spectral Criterion**: for any group `G` (not necessarily finitely
generated) and any subgroup `H ≤ G`, `H` is co-amenable in `G` if and only if
`H.coSpectralRadius S = 1` for every nonempty symmetric finite subset `S : Finset G`. -/
theorem isCoamenable_iff_forall_coSpectralRadius_eq_one (H : Subgroup G) :
    H.IsCoamenable ↔
      ∀ S : Finset G, S.Nonempty → (∀ s ∈ S, s⁻¹ ∈ S) → H.coSpectralRadius S = 1 := by
  classical
  refine ⟨fun hH S hS_ne _ ↦ coSpectralRadius_eq_one_of_isCoamenable hH hS_ne, fun hall ↦ ?_⟩
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [isCoamenable_iff, MulAction.isAmenable_iff_reiter]
  intro K ε hε
  set S : Finset G := insert 1 (K ∪ K.image Inv.inv)
  have hS_ne : S.Nonempty := Finset.insert_nonempty 1 _
  have hS_symm : ∀ s ∈ S, s⁻¹ ∈ S := fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hmem
    · simp [S]
    · rcases Finset.mem_union.mp hmem with hK | hKinv
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hK))
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hKinv
        rw [inv_inv]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  have hM1 : ‖H.schreierMarkovOp S‖ = 1 := by
    rw [← coSpectralRadius_eq_norm_schreierMarkovOp]; exact hall S hS_ne hS_symm
  exact exists_reiter_of_norm_schreierMarkovOp_eq_one H hS_ne hS_symm hM1 K
    (fun g hg ↦ Subgroup.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)))) hε

end CoamenableCriteria

/-! ### 6. Schreier base mass and $2n$-step return probabilities -/

section SchreierReturnProb

variable {G : Type*} [Group G]

section BaseMass
variable (H : Subgroup G) [MeasurableSpace (G ⧸ H)] [DiscreteMeasurableSpace (G ⧸ H)]

/-- The unit point mass at the base coset `((1 : G) : G ⧸ H)` in $L^2(G / H, \mathrm{count})$. -/
noncomputable def schreierBaseMass : Lp ℝ 2 (count : Measure (G ⧸ H)) :=
  indicatorConstLp 2 (measurableSet_singleton ((1 : G) : G ⧸ H)) (by simp) (1 : ℝ)

/-- Definitional unfolding of `Subgroup.schreierBaseMass`. -/
theorem schreierBaseMass_def : H.schreierBaseMass =
    indicatorConstLp 2 (measurableSet_singleton ((1 : G) : G ⧸ H)) (by simp) (1 : ℝ) := (rfl)

/-- Pointwise evaluation of `Subgroup.schreierBaseMass H`. -/
@[simp, grind =] theorem coeFn_schreierBaseMass_apply [DecidableEq (G ⧸ H)] (q : G ⧸ H) :
    (H.schreierBaseMass : G ⧸ H → ℝ) q = if q = ((1 : G) : G ⧸ H) then 1 else 0 := by
  simpa [schreierBaseMass_def, Set.indicator_apply] using ae_count_iff.mp
    (indicatorConstLp_coeFn (p := 2) (μ := (count : Measure (G ⧸ H)))
      (s := ({((1 : G) : G ⧸ H)} : Set (G ⧸ H)))
      (hs := measurableSet_singleton ((1 : G) : G ⧸ H)) (hμs := by simp) (c := (1 : ℝ))) q

/-- The base point mass `H.schreierBaseMass` has norm `1`. -/
@[simp] theorem norm_schreierBaseMass : ‖H.schreierBaseMass‖ = 1 := by
  rw [schreierBaseMass_def, norm_indicatorConstLp (by simp) (by simp)]; simp [measureReal_def]

/-- Taking the inner product with `H.schreierBaseMass` evaluates at the base coset `1 H`. -/
@[simp] theorem inner_schreierBaseMass_left (f : Lp ℝ 2 (count : Measure (G ⧸ H))) :
    ⟪H.schreierBaseMass, f⟫_ℝ = (f : G ⧸ H → ℝ) ((1 : G) : G ⧸ H) := by
  rw [schreierBaseMass_def,
    L2.inner_indicatorConstLp_one (measurableSet_singleton ((1 : G) : G ⧸ H)) (by simp),
    integral_singleton]; simp

end BaseMass

/-- The **$n$-step Schreier return probability** to the base coset `1 H`, defined
measurable-space-freely via `⟪e_{1H}, (M_S ^ n) e_{1H}⟫_ℝ`. -/
noncomputable def schreierReturnProb (H : Subgroup G) (S : Finset G) (n : ℕ) : ℝ :=
  let : MeasurableSpace (G ⧸ H) := ⊤
  ⟪H.schreierBaseMass, (H.schreierMarkovOp S ^ n) H.schreierBaseMass⟫_ℝ

/-- Definitional unfolding of `Subgroup.schreierReturnProb`. -/
theorem schreierReturnProb_def (H : Subgroup G) (S : Finset G) (n : ℕ) :
    H.schreierReturnProb S n = (let : MeasurableSpace (G ⧸ H) := ⊤;
      ⟪H.schreierBaseMass, (H.schreierMarkovOp S ^ n) H.schreierBaseMass⟫_ℝ) := (rfl)

/-- The `0`-step Schreier return probability equals `1`. -/
@[simp, grind =] theorem schreierReturnProb_zero (H : Subgroup G) (S : Finset G) :
    H.schreierReturnProb S 0 = 1 := by
  let : MeasurableSpace (G ⧸ H) := ⊤
  change ⟪H.schreierBaseMass, (H.schreierMarkovOp S ^ 0) H.schreierBaseMass⟫_ℝ = 1; simp

/-- **$2n$-Step Schreier Return Identity**: for symmetric `S` and any discrete measurable space
instance on `G ⧸ H`,
`H.schreierReturnProb S (2 * n) = ‖(H.schreierMarkovOp S ^ n) H.schreierBaseMass‖ ^ 2`. -/
theorem schreierReturnProb_two_mul (H : Subgroup G) [m : MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] {S : Finset G} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) :
    H.schreierReturnProb S (2 * n) = ‖(H.schreierMarkovOp S ^ n) H.schreierBaseMass‖ ^ 2 := by
  have hm : m = ⊤ := eq_top_iff.mpr fun _ _ ↦ .of_discrete
  subst hm
  let : MeasurableSpace (G ⧸ H) := ⊤
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    ((isSelfAdjoint_schreierMarkovOp H hS_symm).pow n)
  change ⟪H.schreierBaseMass, (H.schreierMarkovOp S ^ (2 * n)) H.schreierBaseMass⟫_ℝ = _
  rw [two_mul, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    real_inner_comm]
  exact (hsym ((H.schreierMarkovOp S ^ n) H.schreierBaseMass) H.schreierBaseMass).trans
    (real_inner_self_eq_norm_sq _)

/-- Every $2n$-step Schreier return probability for symmetric `S` is nonnegative. -/
theorem schreierReturnProb_two_mul_nonneg (H : Subgroup G) {S : Finset G}
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) : 0 ≤ H.schreierReturnProb S (2 * n) := by
  let : MeasurableSpace (G ⧸ H) := ⊤
  rw [schreierReturnProb_two_mul H hS_symm n]; exact sq_nonneg _

private lemma schreierMarkovOp_pow_mono (H : Subgroup G) [MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] (S : Finset G) :
    ∀ (n : ℕ) (u v : Lp ℝ 2 (count : Measure (G ⧸ H))),
      (∀ q, (u : G ⧸ H → ℝ) q ≤ (v : G ⧸ H → ℝ) q) →
      ∀ q, (((H.schreierMarkovOp S ^ n) u : Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ) q ≤
        (((H.schreierMarkovOp S ^ n) v : Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ) q
  | 0, _, _, huv, q => huv q
  | n + 1, u, v, huv, q => by
      have ih := schreierMarkovOp_pow_mono H S n u v huv
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, coeFn_schreierMarkovOp_apply, coeFn_schreierMarkovOp_apply]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ih (s⁻¹ • q)) (by positivity)

private lemma schreierMarkovOp_pow_nonneg (H : Subgroup G) [MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] (S : Finset G) (n : ℕ)
    (u : Lp ℝ 2 (count : Measure (G ⧸ H))) (hu : ∀ q, 0 ≤ (u : G ⧸ H → ℝ) q) (q : G ⧸ H) :
    0 ≤ (((H.schreierMarkovOp S ^ n) u : Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ) q := by
  have h := schreierMarkovOp_pow_mono H S n 0 u
    (fun x ↦ (ae_count_iff.mp (Lp.coeFn_zero ℝ 2 (count : Measure (G ⧸ H))) x).le.trans (hu x)) q
  rw [map_zero] at h
  exact (ae_count_iff.mp (Lp.coeFn_zero ℝ 2 (count : Measure (G ⧸ H))) q).symm.le.trans h

private lemma schreierMarkovOp_pow_ge_of_list (H : Subgroup G) [MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] {S : Finset G} (u : Lp ℝ 2 (count : Measure (G ⧸ H)))
    (hu : ∀ q, 0 ≤ (u : G ⧸ H → ℝ) q) :
    ∀ (l : List G), (∀ s ∈ l, s ∈ S) → ∀ p : G ⧸ H,
      (#S : ℝ)⁻¹ ^ l.length * (u : G ⧸ H → ℝ) p ≤
        (((H.schreierMarkovOp S ^ l.length) u : Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ)
          (l.prod • p)
  | [], _, p => by simp
  | s :: t, hl, p => by
      have ih := schreierMarkovOp_pow_ge_of_list H u hu t
        (fun x hx ↦ hl x (List.mem_cons_of_mem s hx)) p
      rw [List.length_cons, List.prod_cons, mul_smul, pow_succ', pow_succ',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, coeFn_schreierMarkovOp_apply]
      have hterm : (((H.schreierMarkovOp S ^ t.length) u :
          Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ) (t.prod • p) ≤
          ∑ s' ∈ S, (((H.schreierMarkovOp S ^ t.length) u :
            Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ) (s'⁻¹ • (s • (t.prod • p))) := by
        simpa only [inv_smul_smul] using Finset.single_le_sum
          (f := fun s' ↦ (((H.schreierMarkovOp S ^ t.length) u :
            Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ) (s'⁻¹ • (s • (t.prod • p))))
          (fun s' _ ↦ schreierMarkovOp_pow_nonneg H S t.length u hu _) (hl s List.mem_cons_self)
      calc (#S : ℝ)⁻¹ * (#S : ℝ)⁻¹ ^ t.length * (u : G ⧸ H → ℝ) p
          = (#S : ℝ)⁻¹ * ((#S : ℝ)⁻¹ ^ t.length * (u : G ⧸ H → ℝ) p) := by ring
        _ ≤ (#S : ℝ)⁻¹ * ∑ s' ∈ S, (((H.schreierMarkovOp S ^ t.length) u :
              Lp ℝ 2 (count : Measure (G ⧸ H))) : G ⧸ H → ℝ) (s'⁻¹ • (s • (t.prod • p))) :=
            mul_le_mul_of_nonneg_left (ih.trans hterm) (by positivity)

private lemma norm_pow_indicator_le_baseMass (H : Subgroup G) [MeasurableSpace (G ⧸ H)]
    [DiscreteMeasurableSpace (G ⧸ H)] {S : Finset G} (hS_ne : S.Nonempty)
    {l : List G} (hlS : ∀ s ∈ l, s ∈ S) (q : G ⧸ H)
    (hlq : l.prod • ((1 : G) : G ⧸ H) = q) (n : ℕ) :
    ‖(H.schreierMarkovOp S ^ n)
        (indicatorConstLp 2 (measurableSet_singleton q) (by simp) (1 : ℝ))‖ ≤
      (#S : ℝ) ^ l.length * ‖(H.schreierMarkovOp S ^ n) H.schreierBaseMass‖ := by
  classical
  set M := H.schreierMarkovOp S
  have hcard_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS_ne.card_pos
  have hbase_nn (x : G ⧸ H) : 0 ≤ (H.schreierBaseMass : G ⧸ H → ℝ) x := by
    rw [coeFn_schreierBaseMass_apply]; split_ifs <;> norm_num
  set eq_vec : Lp ℝ 2 (count : Measure (G ⧸ H)) :=
    indicatorConstLp 2 (measurableSet_singleton q) (by simp) (1 : ℝ)
  set rhs_vec := ((#S : ℝ) ^ l.length) • (M ^ l.length) H.schreierBaseMass
  have heq_val (x : G ⧸ H) : (eq_vec : G ⧸ H → ℝ) x = if x = q then 1 else 0 := by
    simpa [eq_vec, Set.indicator_apply] using ae_count_iff.mp
      (indicatorConstLp_coeFn (p := 2) (μ := (count : Measure (G ⧸ H)))
        (s := ({q} : Set (G ⧸ H))) (hs := measurableSet_singleton q)
        (hμs := by simp) (c := (1 : ℝ))) x
  have hpt_le (x : G ⧸ H) : (eq_vec : G ⧸ H → ℝ) x ≤ (rhs_vec : G ⧸ H → ℝ) x := by
    rw [heq_val x, ae_count_iff.mp (Lp.coeFn_smul _ _) x, Pi.smul_apply, smul_eq_mul]
    split_ifs with hxq
    · have hge := schreierMarkovOp_pow_ge_of_list H H.schreierBaseMass hbase_nn l hlS
        ((1 : G) : G ⧸ H)
      rw [hlq, coeFn_schreierBaseMass_apply, ite_eq_left rfl, mul_one] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (pow_nonneg hcard_pos.le l.length)
      rw [hxq]; rwa [← mul_pow, mul_inv_cancel₀ hcard_pos.ne', one_pow] at hmul
    · exact mul_nonneg (pow_nonneg hcard_pos.le _)
        (schreierMarkovOp_pow_nonneg H S l.length H.schreierBaseMass hbase_nn x)
  have hnorm_le : ‖(M ^ n) eq_vec‖ ≤ ‖(M ^ n) rhs_vec‖ := by
    have heq_nn (y : G ⧸ H) : 0 ≤ (eq_vec : G ⧸ H → ℝ) y := by
      rw [heq_val y]; split_ifs <;> norm_num
    have hsq : ‖(M ^ n) eq_vec‖ ^ 2 ≤ ‖(M ^ n) rhs_vec‖ ^ 2 :=
      hasSum_le (fun x ↦ pow_le_pow_left₀ (schreierMarkovOp_pow_nonneg H S n eq_vec heq_nn x)
          (schreierMarkovOp_pow_mono H S n eq_vec rhs_vec hpt_le x) 2)
        (hasSum_norm_sq_count ((M ^ n) eq_vec)) (hasSum_norm_sq_count ((M ^ n) rhs_vec))
    nlinarith [norm_nonneg ((M ^ n) eq_vec), norm_nonneg ((M ^ n) rhs_vec)]
  have hcomm : (M ^ n) ((M ^ l.length) H.schreierBaseMass) =
      (M ^ l.length) ((M ^ n) H.schreierBaseMass) := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add,
      add_comm, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hpow_le (k : ℕ) (v : Lp ℝ 2 (count : Measure (G ⧸ H))) : ‖(M ^ k) v‖ ≤ ‖v‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact (norm_schreierMarkovOp_apply_le H hS_ne _).trans ih
  refine hnorm_le.trans ?_
  rw [show (M ^ n) rhs_vec =
      ((#S : ℝ) ^ l.length) • (M ^ l.length) ((M ^ n) H.schreierBaseMass) by
        simp only [rhs_vec, map_smul, hcomm],
    norm_smul, Real.norm_of_nonneg (pow_nonneg hcard_pos.le _)]
  exact mul_le_mul_of_nonneg_left (hpow_le l.length _) (pow_nonneg hcard_pos.le _)

private lemma norm_pow_apply_ge_of_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {ψ : E} (hψ1 : ‖ψ‖ = 1) {c : ℝ} (hc0 : 0 < c) (hc : c < ‖T ψ‖) :
    ∀ n : ℕ, c ^ n ≤ ‖(T ^ n) ψ‖ := by
  set a : ℕ → ℝ := fun k ↦ ‖(T ^ k) ψ‖
  have ha0 : a 0 = 1 := by simp [a, hψ1]
  have ha1_pos : 0 < a 1 := by simpa [a] using hc0.trans hc
  have hlogconv (k : ℕ) : a (k + 1) ^ 2 ≤ a k * a (k + 2) := by
    have hinner : a (k + 1) ^ 2 = ⟪(T ^ k) ψ, (T ^ (k + 2)) ψ⟫_ℝ := by
      simp only [a, ← real_inner_self_eq_norm_sq]
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ' T (k + 1), ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ← hT, pow_succ' T k, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    exact hinner ▸ real_inner_le_norm _ _
  have hstep (k : ℕ) : 0 < a k ∧ a 1 * a k ≤ a (k + 1) := by
    induction k with
    | zero => exact ⟨by rw [ha0]; exact zero_lt_one, by rw [ha0, mul_one]⟩
    | succ k ih =>
        have hak1 : 0 < a (k + 1) := lt_of_lt_of_le (mul_pos ha1_pos ih.1) ih.2
        refine ⟨hak1, le_of_mul_le_mul_left ?_ ih.1⟩
        calc a k * (a 1 * a (k + 1)) = (a 1 * a k) * a (k + 1) := by ring
          _ ≤ a (k + 1) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ih.2 hak1.le
          _ ≤ a k * a (k + 2) := hlogconv k
  intro n; induction n with
  | zero => simp [hψ1]
  | succ n ih =>
      exact (pow_succ' c n ▸ mul_le_mul (by simpa [a] using hc.le) ih (pow_nonneg hc0.le n)
        ha1_pos.le).trans (hstep n).2

/-- **Kesten–Cohen–Grigorchuk Return-Probability Convergence**: when `S : Finset G` is nonempty,
symmetric, and generates `G`, the $2n$-th roots of the $2n$-step Schreier return probabilities
converge to `H.coSpectralRadius S`. -/
theorem tendsto_schreierReturnProb_two_mul_rpow (H : Subgroup G) {S : Finset G}
    (hS_ne : S.Nonempty) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    Tendsto (fun n : ℕ ↦ (H.schreierReturnProb S (2 * n)) ^ ((2 * n : ℝ)⁻¹)) atTop
      (𝓝 (H.coSpectralRadius S)) := by
  classical
  let : MeasurableSpace (G ⧸ H) := ⊤; rw [coSpectralRadius_eq_norm_schreierMarkovOp]
  set M := H.schreierMarkovOp S
  have hpow_bound (n : ℕ) (ξ : Lp ℝ 2 (count : Measure (G ⧸ H))) : ‖(M ^ n) ξ‖ ≤ ‖M‖ ^ n * ‖ξ‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ',
          mul_assoc]
        exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg M))
  have hupper (n : ℕ) (hn : 1 ≤ n) : (H.schreierReturnProb S (2 * n)) ^ ((2 * n : ℝ)⁻¹) ≤ ‖M‖ := by
    have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
    have hret_le : H.schreierReturnProb S (2 * n) ≤ ‖M‖ ^ (2 * n) := by
      rw [schreierReturnProb_two_mul H hS_symm n]
      have hb := hpow_bound n H.schreierBaseMass; rw [norm_schreierBaseMass, mul_one] at hb
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by rw [← pow_mul, mul_comm])
    exact (Real.rpow_le_rpow (schreierReturnProb_two_mul_nonneg H hS_symm n) hret_le
      (by positivity)).trans_eq (by
        rw [← Real.rpow_natCast ‖M‖ (2 * n), Nat.cast_mul, Nat.cast_ofNat,
          ← Real.rpow_mul (norm_nonneg M), mul_inv_cancel₀ h2n_pos.ne', Real.rpow_one])
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases hc0 : c < 0
    · exact Eventually.of_forall fun n ↦
        lt_of_lt_of_le hc0 (Real.rpow_nonneg (schreierReturnProb_two_mul_nonneg H hS_symm n) _)
    push Not at hc0; obtain ⟨c', hcc', hc'M⟩ := exists_between hc
    have hc'0 : 0 < c' := lt_of_le_of_lt hc0 hcc'
    obtain ⟨ξ, hξ1, hMξ⟩ := exists_unit_lt_norm_apply M hc'0.le hc'M
    set δ : ℝ := (‖M ξ‖ - c') / (‖M‖ + 1)
    obtain ⟨F, ψ, hψ1, -, hψξ, w, hw⟩ :=
      exists_finset_trunc_unit_approx hξ1 (div_pos (sub_pos.mpr hMξ) (by positivity) : 0 < δ)
    have hMψ : c' < ‖M ψ‖ := by
      have hdiff : ‖M ξ - M ψ‖ < ‖M ξ‖ - c' :=
        calc ‖M ξ - M ψ‖ ≤ ‖M‖ * ‖ψ - ξ‖ := by rw [← map_sub, norm_sub_rev]; exact M.le_opNorm _
          _ ≤ ‖M‖ * δ := mul_le_mul_of_nonneg_left hψξ.le (norm_nonneg M)
          _ < ‖M ξ‖ - c' := by
              dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              linarith [sub_pos.mpr hMξ]
      linarith [norm_sub_norm_le (M ξ) (M ψ)]
    have ha_pow :=
      norm_pow_apply_ge_of_symmetric (inner_schreierMarkovOp_left H hS_symm) hψ1 hc'0 hMψ
    have hqword (q : G ⧸ H) : ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod • ((1 : G) : G ⧸ H) = q := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨l, hlS, hlp⟩ := exists_list_of_mem_closure hS_symm (by simp [hgen] : g ∈ _)
      exact ⟨l, hlS, by rw [hlp]; change ((g * 1 : G) : G ⧸ H) = (g : G ⧸ H); rw [mul_one]⟩
    choose lq hlqS hlq_smul using hqword
    set L : ℝ := max 1 (∑ q ∈ F, |w q| * (#S : ℝ) ^ (lq q).length)
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ha_le_ret (n : ℕ) : ‖(M ^ n) ψ‖ ≤ L * ‖(M ^ n) H.schreierBaseMass‖ := by
      have hMnψ : (M ^ n) ψ = ∑ q ∈ F,
          w q • (M ^ n) (indicatorConstLp 2 (measurableSet_singleton q) (by simp) (1 : ℝ)) := by
        rw [hw, finsetLp, _root_.map_sum]; exact Finset.sum_congr rfl fun q _ ↦ map_smul _ _ _
      calc ‖(M ^ n) ψ‖ ≤ ∑ q ∈ F,
            ‖w q • (M ^ n) (indicatorConstLp 2 (measurableSet_singleton q) (by simp) (1 : ℝ))‖ := by
            rw [hMnψ]; exact norm_sum_le _ _
        _ ≤ ∑ q ∈ F, (|w q| * (#S : ℝ) ^ (lq q).length) * ‖(M ^ n) H.schreierBaseMass‖ :=
            Finset.sum_le_sum fun q _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (norm_pow_indicator_le_baseMass H hS_ne (hlqS q) q (hlq_smul q) n) (abs_nonneg _)
        _ = (∑ q ∈ F, |w q| * (#S : ℝ) ^ (lq q).length) * ‖(M ^ n) H.schreierBaseMass‖ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ L * ‖(M ^ n) H.schreierBaseMass‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have htend_L : Tendsto (fun n : ℕ ↦ c' * (L ^ 2) ^ (-(2 * n : ℝ)⁻¹)) atTop (𝓝 c') := by
      have hcont : Continuous fun t : ℝ ↦ c' * (L ^ 2) ^ (-t) := continuous_const.mul
        ((Real.continuous_const_rpow (pow_ne_zero 2 hL_pos.ne')).comp continuous_neg)
      simpa [Function.comp_def] using (hcont.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 1, htend_L.eventually (lt_mem_nhds hcc')] with n hn hLn
    have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
    have hsq_le : c' ^ (2 * n) * (L ^ 2)⁻¹ ≤ H.schreierReturnProb S (2 * n) := by
      have h1 : c' ^ n / L ≤ ‖(M ^ n) H.schreierBaseMass‖ :=
        (div_le_iff₀ hL_pos).mpr (by linarith [ha_pow n, ha_le_ret n])
      rw [schreierReturnProb_two_mul H hS_symm n]
      exact (show c' ^ (2 * n) * (L ^ 2)⁻¹ = (c' ^ n / L) ^ 2 by
        rw [div_pow, ← pow_mul, mul_comm 2 n, div_eq_mul_inv]).trans_le
        (pow_le_pow_left₀ (by positivity) h1 2)
    have h := Real.rpow_le_rpow (by positivity) hsq_le (inv_pos.mpr h2n_pos).le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c' (2 * n),
      Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_mul hc'0.le, mul_inv_cancel₀ h2n_pos.ne',
      Real.rpow_one, Real.inv_rpow (sq_nonneg L), ← Real.rpow_neg (sq_nonneg L)] at h
    exact lt_of_lt_of_le hLn h
  · filter_upwards [eventually_ge_atTop 1] with n hn; exact lt_of_le_of_lt (hupper n hn) hc

end SchreierReturnProb

/-! ### 7. Bridge at `⊥` and `[Nontrivial]` separation witnesses -/

section BotBridgeAndWitnesses

variable {G : Type*} [Group G]

/-- **Bridge to `MonoidAlgebra.markovAlgHom` at `⊥`**: `(⊥ : Subgroup G).coSpectralRadius S`
equals the operator norm of the uniform Markov operator on $L^2(G, \mathrm{count})$. -/
theorem coSpectralRadius_eq_norm_markovAlgHom_bot [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (S : Finset G) : (⊥ : Subgroup G).coSpectralRadius S =
      ‖MonoidAlgebra.markovAlgHom ((#S : ℝ)⁻¹ • ∑ s ∈ S, MonoidAlgebra.single s (1 : ℝ))‖ := by
  let : MeasurableSpace (G ⧸ (⊥ : Subgroup G)) := ⊤; rw [coSpectralRadius_eq_norm_schreierMarkovOp]
  set μ : ℝ[G] := (#S : ℝ)⁻¹ • ∑ s ∈ S, MonoidAlgebra.single s (1 : ℝ)
  have hM_eq : MonoidAlgebra.markovAlgHom μ =
      (#S : ℝ)⁻¹ • ∑ s ∈ S, (count : Measure G).leftRegular ℝ ℝ 2 s := by
    simp only [μ, map_smul, _root_.map_sum, MonoidAlgebra.markovAlgHom_single, one_smul]
  let eqv : G ⧸ (⊥ : Subgroup G) ≃ G := QuotientGroup.quotientBot.toEquiv
  have heqv_smul (g : G) (q : G ⧸ (⊥ : Subgroup G)) : eqv (g • q) = g * eqv q :=
    Quotient.inductionOn' q fun x ↦ by
      change QuotientGroup.quotientBot ((g : G ⧸ (⊥ : Subgroup G)) * (x : G ⧸ (⊥ : Subgroup G))) =
        g * QuotientGroup.quotientBot (x : G ⧸ (⊥ : Subgroup G))
      rw [map_mul]; rfl
  refine opNorm_conj_linearIsometryEquiv (lpCountEquiv eqv) (MonoidAlgebra.markovAlgHom μ)
    ((⊥ : Subgroup G).schreierMarkovOp S) fun f ↦ Lp.ext (ae_count_iff.mpr fun q ↦ ?_)
  rw [coeFn_schreierMarkovOp_apply, coeFn_lpCountEquiv, hM_eq, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ae_count_iff.mp (Lp.coeFn_smul (#S : ℝ)⁻¹ _) (eqv q), Pi.smul_apply,
    smul_eq_mul, ae_count_iff.mp (Lp.coeFn_finsetSum S fun s ↦
      (count : Measure G).leftRegular ℝ ℝ 2 s f) (eqv q), Finset.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by
    rw [coeFn_lpCountEquiv, heqv_smul,
      ae_count_iff.mp (coeFn_leftRegular (𝕜 := ℝ) count 2 s f) (eqv q)])

/-- For any group `G` and any nonempty `S : Finset G`, `(⊤ : Subgroup G).coSpectralRadius S = 1`. -/
@[simp] theorem coSpectralRadius_top_eq_one {S : Finset G} (hS : S.Nonempty) :
    (⊤ : Subgroup G).coSpectralRadius S = 1 :=
  coSpectralRadius_eq_one_of_isCoamenable isCoamenable_top hS

/-- For any nontrivial alphabet `α` and any nonempty symmetric generating set `S` of `FreeGroup α`,
`(⊥ : Subgroup (FreeGroup α)).coSpectralRadius S < 1`. -/
theorem coSpectralRadius_bot_freeGroup_lt_one_of_closure {α : Type*} [Nontrivial α]
    {S : Finset (FreeGroup α)} (hS_ne : S.Nonempty) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set (FreeGroup α)) = ⊤) :
    (⊥ : Subgroup (FreeGroup α)).coSpectralRadius S < 1 :=
  lt_of_le_of_ne (coSpectralRadius_le_one ⊥ hS_ne) fun h1 ↦ not_isCoamenable_bot_freeGroup
    ((isCoamenable_iff_coSpectralRadius_eq_one_of_closure ⊥ hS_ne hS_symm hgen).mpr h1)

/-- `[Nontrivial]` strict-contraction witness: on `FreeGroup α` for any finite nontrivial alphabet
`α`, `(⊥ : Subgroup (FreeGroup α)).coSpectralRadius (uniformFreeWalk α).coeff.support < 1`. -/
theorem coSpectralRadius_bot_freeGroup_lt_one (α : Type*) [Fintype α] [Nontrivial α] :
    (⊥ : Subgroup (FreeGroup α)).coSpectralRadius
      (MonoidAlgebra.uniformFreeWalk α).coeff.support < 1 := by
  have hsymm := MonoidAlgebra.isSymmetricProb_uniformFreeWalk α
  exact coSpectralRadius_bot_freeGroup_lt_one_of_closure hsymm.support_nonempty
    (fun _ hs ↦ hsymm.inv_mem_support_iff.mpr hs) (MonoidAlgebra.closure_support_uniformFreeWalk α)

/-- `[Nontrivial]` unit-radius proper-subgroup witness: `freeGroupParitySubgroup` of
`FreeGroup (Fin 2)` satisfies `coSpectralRadius = 1` for every nonempty finite subset `S`. -/
theorem coSpectralRadius_freeGroupParitySubgroup_eq_one {S : Finset (FreeGroup (Fin 2))}
    (hS : S.Nonempty) : freeGroupParitySubgroup.coSpectralRadius S = 1 :=
  coSpectralRadius_eq_one_of_isCoamenable isCoamenable_freeGroupParitySubgroup hS

end BotBridgeAndWitnesses

end Subgroup
