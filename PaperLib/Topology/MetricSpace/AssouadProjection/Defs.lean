module

public import PaperLib.Topology.Grassmannian.GapMetric
public import PaperLib.Topology.MetricSpace.AssouadDimension
public import PaperLib.Topology.MetricSpace.UniformPorosity
public import PaperLib.MeasureTheory.Geometric.PackingMeasure

/-!
# Assouad Dimension of Orthogonal Projections: Foundations and Rank Geometry

This module develops foundational equivalences for `Metric.assouadDim`, exact Assouad dimension
evaluations on Euclidean spaces and finite-dimensional subspaces, the subspace interior projection
lemma, rank-preserving and rank-one similarity formulas for orthogonal projections onto finite
Grassmannians, and the exceptional projection set `Metric.assouadExceptionalSet`.

## Main declarations

- `Metric.IsAssouadHomogeneous.coveringNumber_le`,
  `Metric.isAssouadHomogeneous_iff_coveringNumber`, `Metric.isAssouadHomogeneous_iff_ball`,
  `Metric.isAssouadHomogeneous_iff_lt`,
  `Metric.exists_isAssouadHomogeneous_iff_internal_ball_lt`,
  `Metric.assouadDim_eq_sInf_internal_ball_lt`,
  `TotallyBounded.assouadDim_eq_of_bounded_scales`,
  `Metric.assouadDim_eq_of_bounded_scales`: covering-number, open-ball, strict-scale, and
  bounded-scale characterizations of Assouad homogeneity and Assouad dimension.
- `Metric.packingDim_le_assouadDim`: unconditional comparison $\dim_{\mathrm{P}}(A) \le
  \dim_{\mathrm{A}}(A)$ on arbitrary pseudometric spaces.
- `Metric.isAssouadHomogeneous_univ_pi_fin`, `Metric.assouadDim_closedBall_pi_fin`,
  `Metric.assouadDim_univ_pi_fin`,
  `Metric.assouadDim_closedBall_euclideanSpace`, `Metric.assouadDim_le_finrank_of_subset`,
  `Metric.hasNonemptyRelInterior_iff_closedBall`,
  `Metric.hasNonemptyRelInterior_iff_exists_isOpen`,
  `Metric.assouadDim_eq_finrank_of_nonempty_interior`,
  `Metric.assouadDim_image_continuousLinearMap_eq_finrank`,
  `Metric.finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal`,
  `Metric.disjoint_orthogonal_iff_finrank_range_starProjection_domRestrict`,
  `Metric.assouadDim_starProjection_eq_finrank`,
  `Metric.assouadDim_starProjection_eq_self_of_disjoint_orthogonal`,
  `Metric.starProjectionMap_ne_zero_of_finrank_one`,
  `Metric.starProjectionMap_eq_inner_smul_of_finrank_one`,
  `Metric.assouadDim_starProjection_eq_inner_of_finrank_one`: Euclidean Assouad dimensions,
  relative-interior dimension formula, Banach open-mapping image formula, orthogonal projection
  rank-nullity, and rank-one similarity reduction.
- `Metric.assouadExceptionalSet`, `Metric.assouadExceptionalSet_def`,
  `Metric.mem_assouadExceptionalSet_iff`, `Metric.assouadExceptionalSet_empty`,
  `Metric.assouadExceptionalSet_eq_empty_of_assouadDim_eq_zero`,
  `Metric.assouadExceptionalSet_zero`, `Metric.isometry_withGap_mapLinearIsometryEquiv`,
  `Metric.mem_assouadExceptionalSet_mapLinearIsometryEquiv`,
  `Metric.assouadExceptionalSet_mapLinearIsometryEquiv`: exceptional Grassmannian direction set
  and basic API.
-/

@[expose] public section

open Bornology Filter Module Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Metric

/-! ### Covering, Open-Ball, Strict-Scale, and Bounded-Scale Equivalences -/

section ScaleEquivalences

variable {X : Type*} [PseudoMetricSpace X]

private lemma tendsto_add_inv_nat_div_rpow (C R r s : ℝ≥0) (hr : 0 < r) (hrR : r ≤ R) :
    Tendsto
      (fun n : ℕ ↦ (C : ℝ) * (((R : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹) / (r : ℝ)) ^ (s : ℝ))
      atTop (𝓝 ((C : ℝ) * ((R : ℝ) / (r : ℝ)) ^ (s : ℝ))) := by
  have hratio_pos : (0 : ℝ) < (R : ℝ) / (r : ℝ) := div_pos (hr.trans_le hrR) hr
  have h_inv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n ↦ by simp [one_div])
  have h_num : Tendsto (fun n : ℕ ↦ (R : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (R : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add h_inv
  exact tendsto_const_nhds.mul
    ((Real.continuousAt_rpow_const _ _ (Or.inl hratio_pos.ne')).tendsto.comp
      (h_num.div_const (r : ℝ)))

private lemma le_mul_rpow_of_forall_add_inv_nat {a : ℕ∞} {C R r s : ℝ≥0}
    (hr : 0 < r) (hrR : r ≤ R)
    (h : ∀ n : ℕ,
      (a : ℝ≥0∞) ≤ ↑(C * ((R + ((n + 1 : ℕ) : ℝ≥0)⁻¹) / r) ^ (s : ℝ))) :
    (a : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ)) := by
  have hne_top : a ≠ ⊤ := fun htop ↦ by
    have h0 := h 0; rw [htop, ENat.toENNReal_top, top_le_iff] at h0; exact ENNReal.coe_ne_top h0
  lift a to ℕ using hne_top
  rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_add_inv_nat_div_rpow C R r s hr hrR) (Eventually.of_forall fun n ↦ ?_)
  have hn := h n
  rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hn
  push_cast at hn
  simpa only [Nat.cast_add, Nat.cast_one] using hn

/-- Quantitative internal covering-number bound from `Metric.IsAssouadHomogeneous`: if $A$ is
$(C, s)$-Assouad homogeneous, then every internal $r$-covering number of $A \cap \overline{B}(x, R)$
is at most $2^s C (R / r)^s$. -/
theorem IsAssouadHomogeneous.coveringNumber_le {C s : ℝ≥0} {A : Set X}
    (h : IsAssouadHomogeneous C s A) {x : X} (hx : x ∈ A) {r R : ℝ≥0} (hr : 0 < r)
    (hrR : r ≤ R) :
    (coveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(2 ^ (s : ℝ) * C * (R / r) ^ (s : ℝ)) := by
  have hcov : coveringNumber r (A ∩ closedBall x R) ≤
      externalCoveringNumber (r / 2) (A ∩ closedBall x R) := by
    have h2 : 2 * (r / 2) = r := by ext; push_cast; ring
    simpa only [h2] using coveringNumber_two_mul_le_externalCoveringNumber (r / 2) _
  have hscale : C * (R / (r / 2)) ^ (s : ℝ) = 2 ^ (s : ℝ) * C * (R / r) ^ (s : ℝ) := by
    have hdiv : R / (r / 2) = 2 * (R / r) := by ext; push_cast; ring
    rw [hdiv, NNReal.mul_rpow]
    ring
  exact (ENat.toENNReal_mono hcov).trans
    ((h hx (half_pos hr) ((NNReal.half_le_self r).trans hrR)).trans_eq
      (congrArg ENNReal.ofNNReal hscale))

/-- Equivalence between the existence of a $(C, s)$-Assouad homogeneity prefactor using external
covering numbers and using internal covering numbers `Metric.coveringNumber`. -/
theorem isAssouadHomogeneous_iff_coveringNumber {s : ℝ≥0} {A : Set X} :
    (∃ C : ℝ≥0, IsAssouadHomogeneous C s A) ↔
      ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R →
        (coveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ)) :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨2 ^ (s : ℝ) * C, fun _ hx _ _ hr hrR ↦ hC.coveringNumber_le hx hr hrR⟩,
   fun ⟨C, hC⟩ ↦ ⟨C, fun _ hx _ _ hr hrR ↦
     (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber _ _)).trans (hC hx hr hrR)⟩⟩

private lemma closedBall_subset_ball_add_inv_nat (x : X) (R : ℝ≥0) (n : ℕ) :
    closedBall x (R : ℝ) ⊆ ball x ((R + ((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
  refine closedBall_subset_ball ?_
  have hinv : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  change (R : ℝ) < (R : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹; linarith

/-- Exact equivalence between `Metric.IsAssouadHomogeneous` on closed balls and on open balls with
the same prefactor $C$ and exponent $s$. -/
theorem isAssouadHomogeneous_iff_ball {C s : ℝ≥0} {A : Set X} :
    IsAssouadHomogeneous C s A ↔
      ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R →
        (externalCoveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ)) :=
  ⟨fun h _ hx _ _ hr hrR ↦ (ENat.toENNReal_mono (externalCoveringNumber_mono_set
    (inter_subset_inter_right A ball_subset_closedBall))).trans (h hx hr hrR),
   fun h x hx _ R hr hrR ↦ le_mul_rpow_of_forall_add_inv_nat hr hrR fun n ↦
    (ENat.toENNReal_mono (externalCoveringNumber_mono_set
      (inter_subset_inter_right A (closedBall_subset_ball_add_inv_nat x R n)))).trans
      (h hx hr (hrR.trans (le_add_of_nonneg_right zero_le)))⟩

/-- Exact equivalence between `Metric.IsAssouadHomogeneous` with $0 < r \le R$ and with strict
scale separation $0 < r < R$ for the same $(C, s)$. -/
theorem isAssouadHomogeneous_iff_lt {C s : ℝ≥0} {A : Set X} :
    IsAssouadHomogeneous C s A ↔
      ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < R →
        (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ)) := by
  refine ⟨fun h _ hx _ _ hr hrR ↦ h hx hr hrR.le, fun h x hx r R hr hrR ↦ ?_⟩
  rcases eq_or_lt_of_le hrR with rfl | hrR_lt
  · have h1C : (1 : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by
      have hbd := le_mul_rpow_of_forall_add_inv_nat
          (C := C) (s := s) (a := 1) hr le_rfl fun n ↦ by
        let Rₙ : ℝ≥0 := r + ((n + 1 : ℕ) : ℝ≥0)⁻¹
        have hrRₙ : r < Rₙ :=
          lt_add_of_pos_right r (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
        have h1_enat : (1 : ℕ∞) ≤ externalCoveringNumber r (A ∩ closedBall x Rₙ) :=
          Order.one_le_iff_pos.mpr (externalCoveringNumber_pos_iff.mpr
            ⟨x, hx, mem_closedBall_self Rₙ.coe_nonneg⟩)
        exact ((ENat.toENNReal_mono h1_enat).trans (h hx hr hrRₙ)).trans_eq (by simp [Rₙ])
      simpa [div_self hr.ne'] using hbd
    have hcov1 : (externalCoveringNumber r (A ∩ closedBall x r) : ℝ≥0∞) ≤ 1 := by
      have hle : externalCoveringNumber r (A ∩ closedBall x r) ≤ 1 :=
        (IsCover.externalCoveringNumber_le_encard (C := {x})
          ((isCover_iff_subset_iUnion_closedBall (ε := r) (s := A ∩ closedBall x r)
            (N := {x})).mpr fun _ hz ↦ mem_iUnion₂.mpr ⟨x, mem_singleton x, hz.2⟩)).trans
          (by simp)
      simpa using ENat.toENNReal_mono hle
    simpa [div_self hr.ne'] using hcov1.trans h1C
  · exact h hx hr hrR_lt

/-- Exact equivalence between the existence of a $(C, s)$-Assouad homogeneity prefactor and the
internal open-ball strict-scale bound with positive prefactor $C > 0$. -/
theorem exists_isAssouadHomogeneous_iff_internal_ball_lt (s : ℝ≥0) (A : Set X) :
    (∃ C : ℝ≥0, IsAssouadHomogeneous C s A) ↔
      ∃ C : ℝ≥0, 0 < C ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < R →
        (coveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ)) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max (2 ^ (s : ℝ) * C) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x hx r R hr hrR ↦ ?_⟩
    have hcov : coveringNumber r (A ∩ ball x (R : ℝ)) ≤
        externalCoveringNumber (r / 2) (A ∩ closedBall x (R : ℝ)) := by
      have h2 : 2 * (r / 2) = r := by ext; push_cast; ring
      exact ((coveringNumber_two_mul_le_externalCoveringNumber (r / 2) _).trans' (by rw [h2])).trans
        (externalCoveringNumber_mono_set (inter_subset_inter_right A ball_subset_closedBall))
    have hscale : C * (R / (r / 2)) ^ (s : ℝ) = (2 ^ (s : ℝ) * C) * (R / r) ^ (s : ℝ) := by
      have hdiv : R / (r / 2) = 2 * (R / r) := by ext; push_cast; ring
      rw [hdiv, NNReal.mul_rpow]; ring
    exact ((ENat.toENNReal_mono hcov).trans
      ((hC hx (half_pos hr) ((NNReal.half_le_self r).trans hrR.le)).trans_eq
        (congrArg ENNReal.ofNNReal hscale))).trans
      (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le))
  · rintro ⟨C, -, hC⟩
    refine ⟨C, fun x hx r R hr hrR ↦ le_mul_rpow_of_forall_add_inv_nat hr hrR fun n ↦ ?_⟩
    exact (ENat.toENNReal_mono ((externalCoveringNumber_mono_set
      (inter_subset_inter_right A (closedBall_subset_ball_add_inv_nat x R n))).trans
      (externalCoveringNumber_le_coveringNumber _ _))).trans
      (hC hx hr (hrR.trans_lt (lt_add_of_pos_right R
        (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))))))

/-- Characterization of `Metric.assouadDim` as a `sInf` using internal covering numbers on open
balls with strict scale condition $0 < r < R$ and positive prefactors $C > 0$. -/
theorem assouadDim_eq_sInf_internal_ball_lt (A : Set X) :
    assouadDim A =
      sInf ((fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) ''
        {s : ℝ≥0 | ∃ C : ℝ≥0, 0 < C ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < R →
          (coveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))}) := by
  rw [assouadDim_def, sInf_image]
  refine iInf_congr fun s ↦ ?_
  simp only [mem_ofPred_eq, exists_isAssouadHomogeneous_iff_internal_ball_lt]

private lemma externalCoveringNumber_biUnion_finset_le {ι : Type*} (r : ℝ≥0) (F : Finset ι)
    (S : ι → Set X) :
    externalCoveringNumber r (⋃ i ∈ F, S i) ≤ ∑ i ∈ F, externalCoveringNumber r (S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    by_cases hA : externalCoveringNumber r (S a) = ⊤
    · simp [hA]
    by_cases hB : externalCoveringNumber r (⋃ i ∈ F, S i) = ⊤
    · simp [hB]
    simp only [externalCoveringNumber, iInf_eq_top, encard_eq_top_iff, not_forall,
      not_infinite] at hA hB
    obtain ⟨C₁, hC₁_cov, _⟩ := hA; obtain ⟨C₂, hC₂_cov, _⟩ := hB
    have : Nonempty { C : Set X // IsCover r (S a) C } := ⟨C₁, hC₁_cov⟩
    have : Nonempty { C : Set X // IsCover r (⋃ i ∈ F, S i) C } := ⟨C₂, hC₂_cov⟩
    obtain ⟨D₁, hD₁⟩ :=
      ENat.exists_eq_iInf (fun C : { C : Set X // IsCover r (S a) C } ↦ (C : Set X).encard)
    obtain ⟨D₂, hD₂⟩ := ENat.exists_eq_iInf
      (fun C : { C : Set X // IsCover r (⋃ i ∈ F, S i) C } ↦ (C : Set X).encard)
    have hcov : IsCover r (S a ∪ ⋃ i ∈ F, S i) ((D₁ : Set X) ∪ (D₂ : Set X)) :=
      isCover_iff_subset_iUnion_closedBall.mpr fun z hz ↦ by
        rcases hz with hz | hz
        · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp D₁.2 hz)
          exact mem_iUnion₂.mpr ⟨y, .inl hy, hzy⟩
        · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp D₂.2 hz)
          exact mem_iUnion₂.mpr ⟨y, .inr hy, hzy⟩
    refine (hcov.externalCoveringNumber_le_encard.trans (encard_union_le _ _)).trans_eq ?_
    simp only [hD₁, hD₂, iInf_subtype, externalCoveringNumber]

private lemma toENNReal_finset_sum {ι : Type*} (F : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ F, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ F, (f i : ℝ≥0∞) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]

/-- For any totally bounded subset $A \subseteq X$ and any scale threshold $R_0 > 0$, restricting
the outer scale in the definition of `Metric.assouadDim` to $R \le R_0$ defines the exact same
Assouad dimension. -/
theorem _root_.TotallyBounded.assouadDim_eq_of_bounded_scales {A : Set X} (hA : TotallyBounded A)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀) :
    assouadDim A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → r ≤ R → R ≤ R₀ →
        (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun s ⟨C, hC⟩ ↦
    iInf₂_le s ⟨C, fun _ hx _ _ hr hrR _ ↦ hC hx hr hrR⟩)
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · obtain ⟨F, hFA, hF_fin, hF_cov⟩ :=
      Metric.finite_approx_of_totallyBounded hA (R₀ : ℝ) (NNReal.coe_pos.mpr hR₀)
    let N : ℕ := hF_fin.toFinset.card
    have hN_pos : 0 < N := let ⟨a, haF, _⟩ := mem_iUnion₂.mp (hF_cov hx₀)
      Finset.card_pos.mpr ⟨a, hF_fin.mem_toFinset.mpr haF⟩
    let C' : ℝ≥0 := (N : ℝ≥0) * (C + 1)
    refine assouadDim_le_of_isAssouadHomogeneous (C := C') (s := s) fun x hx r R hr hrR ↦ ?_
    by_cases hR_le : R ≤ R₀
    · have hCC' : C ≤ C' := ((le_add_of_nonneg_right zero_le).trans_eq (one_mul _).symm).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hN_pos) zero_le)
      exact (hC hx hr hrR hR_le).trans
        (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hCC' zero_le))
    · push Not at hR_le
      by_cases hr_le : r ≤ R₀
      · have hsub : A ∩ closedBall x (R : ℝ) ⊆
            ⋃ a ∈ hF_fin.toFinset, A ∩ closedBall a (R₀ : ℝ) := fun z ⟨hzA, _⟩ ↦
          let ⟨a, haF, hza⟩ := mem_iUnion₂.mp (hF_cov hzA)
          mem_iUnion₂.mpr ⟨a, hF_fin.mem_toFinset.mpr haF, hzA, ball_subset_closedBall hza⟩
        have hcov_sum : (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤
            (N : ℝ≥0∞) * ↑(C * (R₀ / r) ^ (s : ℝ)) := by
          refine (ENat.toENNReal_mono ((externalCoveringNumber_mono_set hsub).trans
            (externalCoveringNumber_biUnion_finset_le r hF_fin.toFinset _))).trans ?_
          rw [toENNReal_finset_sum]
          exact (Finset.sum_le_sum (g := fun _ ↦ (↑(C * (R₀ / r) ^ (s : ℝ)) : ℝ≥0∞))
            fun a ha ↦ hC (hFA (hF_fin.mem_toFinset.mp ha)) hr hr_le le_rfl).trans_eq
              (by simp [N])
        have hscale : (N : ℝ≥0) * (C * (R₀ / r) ^ (s : ℝ)) ≤ C' * (R / r) ^ (s : ℝ) := by
          rw [← mul_assoc]
          exact mul_le_mul' (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le) zero_le)
            (NNReal.rpow_le_rpow (div_le_div_of_nonneg_right hR_le.le zero_le) s.coe_nonneg)
        exact hcov_sum.trans
          (by rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]; exact ENNReal.coe_le_coe.mpr hscale)
      · push Not at hr_le
        have hcovA : IsCover R₀ A (hF_fin.toFinset : Set X) :=
          isCover_iff_subset_iUnion_closedBall.mpr fun z hzA ↦
            let ⟨a, haF, hza⟩ := mem_iUnion₂.mp (hF_cov hzA)
            mem_iUnion₂.mpr ⟨a, Finset.mem_coe.mpr (hF_fin.mem_toFinset.mpr haF),
              ball_subset_closedBall hza⟩
        have hcov_R₀ : externalCoveringNumber r (A ∩ closedBall x R) ≤ N :=
          (externalCoveringNumber_anti hr_le.le).trans
            ((externalCoveringNumber_mono_set inter_subset_left).trans
              (hcovA.externalCoveringNumber_le_encard.trans_eq
                (Set.encard_coe_eq_coe_finsetCard _)))
        have hN_le : (N : ℝ≥0) ≤ C' * (R / r) ^ (s : ℝ) := calc
          (N : ℝ≥0) = (N : ℝ≥0) * 1 * 1 := by ring
          _ ≤ C' * (R / r) ^ (s : ℝ) := mul_le_mul'
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le) zero_le)
              (NNReal.one_le_rpow ((one_le_div hr).mpr hrR) s.coe_nonneg)
        exact (ENat.toENNReal_mono hcov_R₀).trans
          (by simpa [← ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr hN_le)

/-- In any metric doubling space $X$, for every bounded subset $A \subseteq X$ and any scale
threshold $R_0 > 0$, restricting the outer scale in the definition of `Metric.assouadDim` to
$R \le R_0$ defines the exact same Assouad dimension. -/
theorem assouadDim_eq_of_bounded_scales [IsDoubling X] {A : Set X}
    (hA : Bornology.IsBounded A) {R₀ : ℝ≥0} (hR₀ : 0 < R₀) :
    assouadDim A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → r ≤ R → R ≤ R₀ →
        (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) :=
  _root_.TotallyBounded.assouadDim_eq_of_bounded_scales
    (Metric.IsBounded.totallyBounded_of_isDoubling hA) hR₀

/-- Unconditional comparison between packing dimension and Assouad dimension on any pseudometric
space: $\dim_{\mathrm{P}}(A) \le \dim_{\mathrm{A}}(A)$. -/
theorem packingDim_le_assouadDim (A : Set X) : packingDim A ≤ assouadDim A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · have hcov : A = ⋃ n : ℕ, A ∩ closedBall x₀ (n : ℝ) := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_closedBall]
      exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge (dist x x₀); ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    conv_lhs => rw [hcov, packingDim_iUnion]
    refine iSup_le fun n ↦ ((packingDim_le_upperBoxDim _).trans
      ((isBounded_closedBall.subset inter_subset_right).upperBoxDim_le_assouadDim.trans
        (assouadDim_mono inter_subset_left)))

end ScaleEquivalences

/-! ### Euclidean Assouad Dimension and Subspace Relative-Interior Formula -/

section EuclideanAndSubspace

private lemma isAssouadHomogeneous_two_one_univ_real_cover (x : ℝ) {r R : ℝ≥0}
    (hr : 0 < r) (hrR : r ≤ R) :
    ∃ S : Finset ℝ, (S.card : ℝ≥0) ≤ 2 * (R / r) ∧
      closedBall x (R : ℝ) ⊆ ⋃ y ∈ S, closedBall y (r : ℝ) := by
  have h := isAssouadHomogeneous_two_one_univ_real (mem_univ x) hr hrR
  simp only [univ_inter, NNReal.coe_one] at h
  have hne : externalCoveringNumber r (closedBall x R) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.toENNReal_top, top_le_iff] at h; exact ENNReal.coe_ne_top h
  have hne' := hne
  simp only [externalCoveringNumber, ne_eq, iInf_eq_top, encard_eq_top_iff, not_forall,
    not_infinite] at hne'
  obtain ⟨C₀, hC₀_cov, _⟩ := hne'
  have : Nonempty { C : Set ℝ // IsCover r (closedBall x R) C } := ⟨C₀, hC₀_cov⟩
  obtain ⟨D, hD⟩ :=
    ENat.exists_eq_iInf (fun C : { C : Set ℝ // IsCover r (closedBall x R) C } ↦ (C : Set ℝ).encard)
  have hD_fin : (D : Set ℝ).Finite := by
    rw [← encard_lt_top_iff, hD, iInf_subtype, ← externalCoveringNumber]
    exact lt_top_iff_ne_top.mpr hne
  refine ⟨hD_fin.toFinset, ?_,
    by simpa only [Set.Finite.mem_toFinset] using isCover_iff_subset_iUnion_closedBall.mp D.2⟩
  have hcard : ((hD_fin.toFinset.card : ℕ) : ℝ≥0∞) ≤ ↑(2 * (R / r)) := by
    have heq : (hD_fin.toFinset.card : ℕ∞) = externalCoveringNumber r (closedBall x R) := by
      rw [← hD_fin.encard_eq_coe_toFinset_card, hD, iInf_subtype, externalCoveringNumber]
    have h1 := (ENat.toENNReal_mono (le_of_eq heq)).trans (by simpa only [NNReal.rpow_one] using h)
    simpa only [ENat.toENNReal_coe] using h1
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe] at hcard
  exact hcard

/-- The finite-dimensional $\ell^\infty$ coordinate space `Fin m → ℝ` is $(2^m, m)$-Assouad
homogeneous. -/
theorem isAssouadHomogeneous_univ_pi_fin (m : ℕ) :
    IsAssouadHomogeneous ((2 : ℝ≥0) ^ m) m (univ : Set (Fin m → ℝ)) := by
  classical
  intro x _ r R hr hrR
  rw [univ_inter]
  choose S hS_card hS_cov using fun i : Fin m ↦
    isAssouadHomogeneous_two_one_univ_real_cover (x i) hr hrR
  let T : Finset (Fin m → ℝ) := Fintype.piFinset S
  have hcov : IsCover r (closedBall x (R : ℝ)) (T : Set (Fin m → ℝ)) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro z hz
    rw [closedBall_pi _ (NNReal.coe_nonneg R)] at hz
    have hmem : ∀ i : Fin m, ∃ y, y ∈ S i ∧ z i ∈ closedBall y (r : ℝ) := fun i ↦
      let ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hS_cov i (hz i (mem_univ i)))
      ⟨y, hy, hzy⟩
    choose y hy using hmem
    refine mem_iUnion₂.mpr ⟨y, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ (hy i).1), ?_⟩
    rw [closedBall_pi _ (NNReal.coe_nonneg r)]
    exact fun i _ ↦ (hy i).2
  have hcard : (T.card : ℝ≥0) ≤ (2 : ℝ≥0) ^ m * (R / r) ^ ((m : ℝ≥0) : ℝ) := by
    rw [Fintype.card_piFinset, NNReal.coe_natCast, NNReal.rpow_natCast]
    calc ((∏ i : Fin m, (S i).card : ℕ) : ℝ≥0)
        = ∏ i : Fin m, ((S i).card : ℝ≥0) := by push_cast; rfl
      _ ≤ ∏ _i : Fin m, (2 * (R / r)) := Finset.prod_le_prod fun i _ ↦ hS_card i
      _ = (2 : ℝ≥0) ^ m * (R / r) ^ m := by simp [mul_pow]
  have hext : externalCoveringNumber r (closedBall x R) ≤ T.card :=
    hcov.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard T)
  exact (ENat.toENNReal_mono hext).trans
    (by simpa [← ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr hcard)

/-- Every closed ball of positive radius in `Fin m → ℝ` has Assouad dimension $m$. -/
theorem assouadDim_closedBall_pi_fin {m : ℕ} (x : Fin m → ℝ) {R : ℝ} (hR : 0 < R) :
    assouadDim (closedBall x R) = m := by
  have hle : assouadDim (closedBall x R) ≤ m := by
    simpa only [ENNReal.coe_natCast] using
      (assouadDim_mono (subset_univ (closedBall x R))).trans
        (assouadDim_le_of_isAssouadHomogeneous (isAssouadHomogeneous_univ_pi_fin m))
  refine le_antisymm hle ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    by_contra! hs_lt
    have hms_pos : 0 < (m : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs_lt)
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((m : ℝ) - (s : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop hms_pos).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop ((C : ℝ) * (3 : ℝ) ^ (s : ℝ)))
    let n : ℕ := max N 1
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    have hn_real_pos : (0 : ℝ) < n := by positivity
    let R₀ : ℝ≥0 := Real.toNNReal R
    have hR₀_coe : (R₀ : ℝ) = R := Real.coe_toNNReal R hR.le
    let r : ℝ≥0 := R₀ / (3 * (n : ℝ≥0))
    have hr_pos : 0 < r :=
      div_pos (Real.toNNReal_pos.mpr hR) (mul_pos (by norm_num) (Nat.cast_pos.mpr hn_pos))
    have hr_le : r ≤ R₀ := div_le_self (Real.toNNReal_pos.mpr hR).le (by
      rw [← NNReal.coe_le_coe]; push_cast
      nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn_pos])
    let g : (Fin m → Fin (n + 1)) → (Fin m → ℝ) := fun f i ↦ x i + ((f i : ℕ) : ℝ) / n * R
    have hG_sub : range g ⊆ closedBall x R := by
      rintro _ ⟨f, rfl⟩
      rw [closedBall_pi _ hR.le]
      intro i _
      rw [mem_closedBall, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
      have hfi_le : ((f i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (f i).isLt
      calc ((f i : ℕ) : ℝ) / n * R ≤ (n : ℝ) / n * R :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfi_le hn_real_pos.le) hR.le
        _ = R := by field_simp [hn_real_pos.ne']
    have hg_inj : Function.Injective g := fun f₁ f₂ hf ↦ funext fun i ↦ by
      have hi := congrFun hf i
      change x i + ((f₁ i : ℕ) : ℝ) / n * R = x i + ((f₂ i : ℕ) : ℝ) / n * R at hi
      have hmul := congrArg (· * ((n : ℝ) / R)) (by linarith :
        ((f₁ i : ℕ) : ℝ) / n * R = ((f₂ i : ℕ) : ℝ) / n * R)
      rw [mul_assoc, mul_div_cancel₀ _ hR.ne', div_mul_cancel₀ _ hn_real_pos.ne',
        mul_assoc, mul_div_cancel₀ _ hR.ne', div_mul_cancel₀ _ hn_real_pos.ne'] at hmul
      exact Fin.ext (Nat.cast_injective hmul)
    have hG_sep : IsSeparated ((2 * r : ℝ≥0) : ℝ≥0∞) (range g) := by
      rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩ hne
      obtain ⟨i, hi⟩ : ∃ i, f₁ i ≠ f₂ i := by
        by_contra! hall; exact hne (congrArg g (funext hall))
      have hdiff_ge : (1 : ℝ) ≤ |((f₁ i : ℕ) : ℝ) - ((f₂ i : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h) : (f₁ i : ℕ) ≠ (f₂ i : ℕ)) with hlt | hgt
        · have h1 : ((f₁ i : ℕ) : ℝ) + 1 ≤ ((f₂ i : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have h1 : ((f₂ i : ℕ) : ℝ) + 1 ≤ ((f₁ i : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have hdist_ge : R / (n : ℝ) ≤ dist (g f₁) (g f₂) := by
        have hdist_i : dist (g f₁ i) (g f₂ i) =
            |((f₁ i : ℕ) : ℝ) - ((f₂ i : ℕ) : ℝ)| / (n : ℝ) * R := by
          dsimp [g]
          rw [Real.dist_eq, show x i + ((f₁ i : ℕ) : ℝ) / n * R -
            (x i + ((f₂ i : ℕ) : ℝ) / n * R) =
            (((f₁ i : ℕ) : ℝ) - ((f₂ i : ℕ) : ℝ)) / n * R by ring,
            abs_mul, abs_div, abs_of_pos hn_real_pos, abs_of_pos hR]
        refine le_trans ?_ (hdist_i ▸ dist_le_pi_dist (g f₁) (g f₂) i)
        calc R / (n : ℝ) = (1 : ℝ) / (n : ℝ) * R := by ring
          _ ≤ |((f₁ i : ℕ) : ℝ) - ((f₂ i : ℕ) : ℝ)| / (n : ℝ) * R :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hdiff_ge hn_real_pos.le) hR.le
      have h2r_lt : ((2 * r : ℝ≥0) : ℝ) < dist (g f₁) (g f₂) := by
        have h2r_eq : ((2 * r : ℝ≥0) : ℝ) = 2 * R / (3 * (n : ℝ)) := by
          change (2 : ℝ) * ((R₀ : ℝ) / (3 * (n : ℝ))) = 2 * R / (3 * (n : ℝ))
          rw [hR₀_coe]; ring
        rw [h2r_eq]
        exact ((div_lt_div_iff₀ (by positivity) hn_real_pos).mpr (by nlinarith)).trans_le hdist_ge
      rw [edist_dist]
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr h2r_lt).trans_eq'
        (by simp)
    have hcov_ge : (((n + 1) ^ m : ℕ) : ℕ∞) ≤ externalCoveringNumber r (closedBall x R) := by
      have hG_card : (range g).encard = ((n + 1) ^ m : ℕ) := by
        rw [← image_univ, hg_inj.injOn.encard_image]; simp
      exact hG_card.symm.trans_le ((hG_sep.encard_le_packingNumber hG_sub).trans
        (packingNumber_two_mul_le_externalCoveringNumber r (closedBall x R)))
    have hupper := hC (mem_closedBall_self hR.le) hr_pos hr_le
    rw [hR₀_coe, inter_self] at hupper
    have hcomb := (ENat.toENNReal_mono hcov_ge).trans hupper
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
    have hratio : R₀ / r = 3 * (n : ℝ≥0) := by
      dsimp [r]; ext; push_cast; field_simp [hn_real_pos.ne', hR₀_coe ▸ hR.ne']
    rw [hratio, NNReal.mul_rpow] at hcomb; push_cast at hcomb
    have hn_pow_le : (n : ℝ) ^ m ≤ ((n : ℝ) + 1) ^ m :=
      pow_le_pow_left₀ hn_real_pos.le (by linarith) m
    have hmul_gt := mul_lt_mul_of_pos_right (hN n (le_max_left N 1))
      (Real.rpow_pos_of_pos hn_real_pos (s : ℝ))
    rw [← Real.rpow_add hn_real_pos, sub_add_cancel, Real.rpow_natCast] at hmul_gt
    linarith

/-- The Assouad dimension of `Fin m → ℝ` is $m$. -/
theorem assouadDim_univ_pi_fin (m : ℕ) : assouadDim (univ : Set (Fin m → ℝ)) = m :=
  le_antisymm (by simpa only [ENNReal.coe_natCast] using
      assouadDim_le_of_isAssouadHomogeneous (isAssouadHomogeneous_univ_pi_fin m))
    ((assouadDim_closedBall_pi_fin (0 : Fin m → ℝ) zero_lt_one) ▸ assouadDim_mono (subset_univ _))

private lemma continuousLinearEquiv_assouadDim_image {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃L[ℝ] E') (A : Set E) : assouadDim (e '' A) = assouadDim A :=
  (BiLipschitzWith.biLipschitzOnWith (K₁ := ‖(e.symm : E' →L[ℝ] E)‖₊)
    (K₂ := ‖(e : E →L[ℝ] E')‖₊) ⟨e.antilipschitzWith, e.lipschitzWith⟩).assouadDim_image

/-- Every closed ball of positive radius in `EuclideanSpace ℝ (Fin d)` has Assouad dimension $d$. -/
theorem assouadDim_closedBall_euclideanSpace {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) : assouadDim (closedBall x R) = d := by
  refine le_antisymm
    ((assouadDim_mono (subset_univ _)).trans_eq (assouadDim_univ_euclideanSpace d)) ?_
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (e.toHomeomorph.isOpenMap _ isOpen_ball) (e x) (mem_image_of_mem e (mem_ball_self hR))
  calc (d : ℝ≥0∞) = assouadDim (closedBall (e x) (r / 2)) :=
        (assouadDim_closedBall_pi_fin (e x) (half_pos hr_pos)).symm
    _ ≤ assouadDim (e '' closedBall x R) := assouadDim_mono
        ((closedBall_subset_ball (half_lt_self hr_pos)).trans
          (hr_sub.trans (image_mono ball_subset_closedBall)))
    _ = assouadDim (closedBall x R) := continuousLinearEquiv_assouadDim_image e _

private lemma assouadDim_preimage_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Submodule ℝ E} {F : Set E} (hFW : F ⊆ (W : Set E)) :
    assouadDim ((Subtype.val : W → E) ⁻¹' F) = assouadDim F := by
  have hval_img : (Subtype.val : W → E) '' ((Subtype.val : W → E) ⁻¹' F) = F := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hxF ↦ ⟨hFW hxF, hxF⟩⟩
  conv_rhs => rw [← hval_img]
  exact (isometry_subtype_coe :
    Isometry (Subtype.val : W → E)).biLipschitzOnWith.assouadDim_image.symm

/-- Every subset $F$ contained in a linear subspace $W$ of a finite-dimensional real normed space
$E$ satisfies $\dim_{\mathrm{A}}(F) \le \dim_{\mathbb{R}}(W)$. -/
theorem assouadDim_le_finrank_of_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Submodule ℝ E} {F : Set E} (hFW : F ⊆ (W : Set E)) :
    assouadDim F ≤ Module.finrank ℝ W := by
  let e : W ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  calc assouadDim F = assouadDim ((Subtype.val : W → E) ⁻¹' F) :=
        (assouadDim_preimage_submodule hFW).symm
    _ ≤ assouadDim (univ : Set W) := assouadDim_mono (subset_univ _)
    _ = assouadDim (e '' (univ : Set W)) := (continuousLinearEquiv_assouadDim_image e _).symm
    _ = Module.finrank ℝ W := by
        rw [image_univ_of_surjective e.surjective, assouadDim_univ_pi_fin]

/-- Characterization of nonempty relative interior in a subspace $W \subseteq E$ by containment of
a positive-radius closed ball in $W$. -/
theorem hasNonemptyRelInterior_iff_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (W : Submodule ℝ E) (F : Set E) :
    (interior ((Subtype.val : W → E) ⁻¹' F)).Nonempty ↔
      ∃ x ∈ W, ∃ R : ℝ, 0 < R ∧ (W : Set E) ∩ closedBall x R ⊆ F := by
  constructor
  · rintro ⟨⟨x, hxW⟩, hx_int⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
    obtain ⟨r, hr_pos, hr_sub⟩ := hx_int
    refine ⟨x, hxW, r / 2, half_pos hr_pos, fun y ⟨hyW, hy_ball⟩ ↦ ?_⟩
    exact hr_sub (show (⟨y, hyW⟩ : W) ∈ ball ⟨x, hxW⟩ r from
      (mem_closedBall.mp hy_ball).trans_lt (half_lt_self hr_pos))
  · rintro ⟨x, hxW, R, hR_pos, hsub⟩
    exact ⟨⟨x, hxW⟩, mem_interior.mpr ⟨ball (⟨x, hxW⟩ : W) R,
      fun y hy ↦ hsub ⟨y.2, ball_subset_closedBall hy⟩, isOpen_ball, mem_ball_self hR_pos⟩⟩

/-- Characterization of nonempty relative interior for $F \subseteq W$ by containment of a nonempty
relatively open subset $U \subseteq F$. -/
theorem hasNonemptyRelInterior_iff_exists_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Submodule ℝ E} {F : Set E} (hFW : F ⊆ (W : Set E)) :
    (interior ((Subtype.val : W → E) ⁻¹' F)).Nonempty ↔
      ∃ U ⊆ F, U.Nonempty ∧ IsOpen ((Subtype.val : W → E) ⁻¹' U) := by
  constructor
  · intro hne
    refine ⟨(Subtype.val : W → E) '' interior ((Subtype.val : W → E) ⁻¹' F),
      (image_mono interior_subset).trans (image_preimage_subset _ _), hne.image _, ?_⟩
    rw [preimage_image_eq _ Subtype.val_injective]
    exact isOpen_interior
  · rintro ⟨U, hUF, ⟨x, hxU⟩, hU_open⟩
    exact ⟨⟨x, hFW (hUF hxU)⟩, interior_maximal (preimage_mono hUF) hU_open hxU⟩

/-- Relative-interior dimension formula (`\label{prop:assouad_equiv_and_linear_images}`): if
$F \subseteq W$ contains a nonempty relatively open subset of a subspace $W \subseteq E$, then
$\dim_{\mathrm{A}}(F) = \dim_{\mathbb{R}}(W)$. -/
theorem assouadDim_eq_finrank_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {W : Submodule ℝ E} {F : Set E}
    (hFW : F ⊆ (W : Set E)) (hF : (interior ((Subtype.val : W → E) ⁻¹' F)).Nonempty) :
    assouadDim F = Module.finrank ℝ W := by
  refine le_antisymm (assouadDim_le_finrank_of_subset hFW) ?_
  obtain ⟨x, hxW, R, hR_pos, hsub⟩ := (hasNonemptyRelInterior_iff_closedBall W F).mp hF
  have hcb_sub : closedBall (⟨x, hxW⟩ : W) R ⊆ (Subtype.val : W → E) ⁻¹' F :=
    fun y hy ↦ hsub ⟨y.2, hy⟩
  let e : W ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hopen : IsOpen (e '' ball (⟨x, hxW⟩ : W) R) := e.toHomeomorph.isOpenMap _ isOpen_ball
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp hopen (e ⟨x, hxW⟩) (mem_image_of_mem e (mem_ball_self hR_pos))
  have hcb_e : closedBall (e ⟨x, hxW⟩) (r / 2) ⊆ e '' closedBall (⟨x, hxW⟩ : W) R :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans
      (hr_sub.trans (image_mono ball_subset_closedBall))
  calc (Module.finrank ℝ W : ℝ≥0∞)
    _ = assouadDim (closedBall (e ⟨x, hxW⟩) (r / 2)) :=
        (assouadDim_closedBall_pi_fin _ (half_pos hr_pos)).symm
    _ ≤ assouadDim (e '' closedBall (⟨x, hxW⟩ : W) R) := assouadDim_mono hcb_e
    _ = assouadDim (closedBall (⟨x, hxW⟩ : W) R) := continuousLinearEquiv_assouadDim_image e _
    _ ≤ assouadDim ((Subtype.val : W → E) ⁻¹' F) := assouadDim_mono hcb_sub
    _ = assouadDim F := assouadDim_preimage_submodule hFW

/-- Linear image Assouad dimension formula via Banach's open mapping theorem: if $T : E \to E'$
is a continuous linear map between finite-dimensional real normed spaces and $F \subseteq W$ has
nonempty relative interior in $W$, then $\dim_{\mathrm{A}}(T(F)) = \mathrm{rank}(T|_W)$. -/
theorem assouadDim_image_continuousLinearMap_eq_finrank {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (T : E →L[ℝ] E') {W : Submodule ℝ E} {F : Set E} (hFW : F ⊆ (W : Set E))
    (hF : (interior ((Subtype.val : W → E) ⁻¹' F)).Nonempty) :
    assouadDim (T '' F) = Module.finrank ℝ (LinearMap.range (T.toLinearMap.domRestrict W)) := by
  let W' : Submodule ℝ E' := LinearMap.range (T.toLinearMap.domRestrict W)
  have hTFW' : T '' F ⊆ (W' : Set E') := by
    rintro _ ⟨x, hxF, rfl⟩; exact ⟨⟨x, hFW hxF⟩, rfl⟩
  let T₀ : W →L[ℝ] W' := (T.comp W.subtypeL).codRestrict W' fun x ↦ ⟨x, rfl⟩
  have hT₀_open : IsOpenMap T₀ := T₀.isOpenMap fun ⟨_, ⟨x, rfl⟩⟩ ↦ ⟨x, rfl⟩
  have hU_sub : T₀ '' interior ((Subtype.val : W → E) ⁻¹' F) ⊆
      (Subtype.val : W' → E') ⁻¹' (T '' F) := by
    rintro _ ⟨x, hx_int, rfl⟩
    exact ⟨x.1, interior_subset (s := (Subtype.val : W → E) ⁻¹' F) hx_int, rfl⟩
  obtain ⟨x, hx⟩ := hF
  exact assouadDim_eq_finrank_of_nonempty_interior hTFW'
    ⟨T₀ x, interior_maximal hU_sub (hT₀_open _ isOpen_interior) (mem_image_of_mem T₀ hx)⟩

/-- Rank-nullity identity (`\label{prop:assouad_equiv_and_linear_images}`) for the restriction
of an orthogonal projection `TauCeti.finiteGrassmannian.starProjectionMap` to a subspace
$W \subseteq \mathbb{R}^d$. -/
theorem finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal {k d : ℕ}
    (V : TauCeti.finiteGrassmannian ℝ k d) (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ
        (LinearMap.range ((TauCeti.finiteGrassmannian.starProjectionMap V).toLinearMap.domRestrict
          W)) +
      Module.finrank ℝ ↥(W ⊓ V.toEuclideanᗮ) = Module.finrank ℝ W := by
  let T := (TauCeti.finiteGrassmannian.starProjectionMap V).toLinearMap.domRestrict W
  have hker : LinearMap.ker T = V.toEuclideanᗮ.comap W.subtype := by
    ext ⟨x, hxW⟩
    simp only [T, LinearMap.mem_ker, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      Submodule.mem_comap, Submodule.coe_subtype]
    change x ∈ LinearMap.ker (TauCeti.finiteGrassmannian.starProjectionMap V).toLinearMap ↔
      x ∈ V.toEuclideanᗮ
    rw [TauCeti.finiteGrassmannian.ker_starProjectionMap]
  have hker_dim :
      Module.finrank ℝ (LinearMap.ker T) = Module.finrank ℝ ↥(W ⊓ V.toEuclideanᗮ) := by
    rw [hker, ← Submodule.finrank_map_subtype_eq W _, Submodule.map_comap_eq,
      Submodule.range_subtype]
  rw [← hker_dim]
  exact T.finrank_range_add_finrank_ker

/-- Equivalence between $W \cap V^\perp = \{0\}$ and full rank $\mathrm{rank}(P_V|_W) = \dim W$. -/
theorem disjoint_orthogonal_iff_finrank_range_starProjection_domRestrict {k d : ℕ}
    (V : TauCeti.finiteGrassmannian ℝ k d) (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    W ⊓ V.toEuclideanᗮ = ⊥ ↔
      Module.finrank ℝ
        (LinearMap.range ((TauCeti.finiteGrassmannian.starProjectionMap V).toLinearMap.domRestrict
          W)) = Module.finrank ℝ W := by
  have h := finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal V W
  have h0 : W ⊓ V.toEuclideanᗮ = ⊥ ↔ Module.finrank ℝ ↥(W ⊓ V.toEuclideanᗮ) = 0 :=
    Submodule.finrank_eq_zero.symm
  rw [h0]
  omega

/-- Specialization of `Metric.assouadDim_image_continuousLinearMap_eq_finrank` to the orthogonal
projection `TauCeti.finiteGrassmannian.starProjectionMap`. -/
theorem assouadDim_starProjection_eq_finrank {k d : ℕ}
    (V : TauCeti.finiteGrassmannian.WithGap ℝ k d)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFW : F ⊆ (W : Set _)) (hF : (interior ((Subtype.val : W → _) ⁻¹' F)).Nonempty) :
    assouadDim
        (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V) '' F) =
      Module.finrank ℝ (LinearMap.range
        ((TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V)).toLinearMap.domRestrict W)) :=
  assouadDim_image_continuousLinearMap_eq_finrank
    (TauCeti.finiteGrassmannian.starProjectionMap (TauCeti.finiteGrassmannian.ofWithGap V))
    hFW hF

/-- For any subset $F \subseteq W$ (with no interior assumption), if $W \cap V^\perp = \{0\}$ then
$P_V|_W$ is bi-Lipschitz onto its image and $\dim_{\mathrm{A}}(P_V F) = \dim_{\mathrm{A}}(F)$. -/
theorem assouadDim_starProjection_eq_self_of_disjoint_orthogonal {k d : ℕ}
    (V : TauCeti.finiteGrassmannian.WithGap ℝ k d)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFW : F ⊆ (W : Set _))
    (hdisj : W ⊓ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ = ⊥) :
    assouadDim
        (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V) '' F) =
      assouadDim F := by
  let P := TauCeti.finiteGrassmannian.starProjectionMap (TauCeti.finiteGrassmannian.ofWithGap V)
  let T : W →L[ℝ] EuclideanSpace ℝ (Fin d) := P.comp W.subtypeL
  have hT_inj : Function.Injective T := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hxW⟩ hx0
    have hx_ker : x ∈ LinearMap.ker P.toLinearMap := hx0
    rw [TauCeti.finiteGrassmannian.ker_starProjectionMap] at hx_ker
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp (hdisj ▸ ⟨hxW, hx_ker⟩))
  let e : W ≃L[ℝ] T.range := T.equivRange hT_inj T.range.isClosed_of_finiteDimensional
  have hbi_W : BiLipschitzOnWith ‖(e.symm : T.range →L[ℝ] W)‖₊ ‖P‖₊ P (W : Set _) :=
    ⟨fun _ hx _ hy ↦ e.antilipschitzWith ⟨_, hx⟩ ⟨_, hy⟩, P.lipschitzWith.lipschitzOnWith⟩
  exact (hbi_W.mono hFW).assouadDim_image

private lemma finrank_sub_orthogonal_in_subspace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W L : Submodule ℝ E) (hLW : L ≤ W) :
    Module.finrank ℝ L + Module.finrank ℝ ↥(W ⊓ Lᗮ) = Module.finrank ℝ W := by
  have hsup : L ⊔ (W ⊓ Lᗮ) = W := le_antisymm (sup_le hLW inf_le_left) fun w hwW ↦
    (add_sub_cancel (L.starProjection w) w) ▸ Submodule.add_mem_sup (L.starProjection_apply_mem w)
      ⟨W.sub_mem hwW (hLW (L.starProjection_apply_mem w)), L.sub_starProjection_mem_orthogonal w⟩
  have hinf : L ⊓ (W ⊓ Lᗮ) = ⊥ := eq_bot_iff.mpr
    ((inf_le_inf_left L inf_le_right).trans (le_of_eq (Submodule.inf_orthogonal_eq_bot L)))
  have h := Submodule.finrank_sup_add_finrank_inf_eq L (W ⊓ Lᗮ)
  rw [hsup, hinf, finrank_bot, add_zero] at h; exact h.symm

/-- In a rank-one projection of a $2$-dimensional subspace $W$, a unit vector $u \in W \cap L^\perp$
is not in the kernel $W \cap V^\perp$. -/
theorem starProjectionMap_ne_zero_of_finrank_one {d : ℕ}
    (V : TauCeti.finiteGrassmannian.WithGap ℝ 1 d)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ W ⊓ (W ⊓ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ)ᗮ)
    (hu_norm : ‖u‖ = 1) :
    TauCeti.finiteGrassmannian.starProjectionMap
      (TauCeti.finiteGrassmannian.ofWithGap V) u ≠ 0 := by
  intro hPu
  have hu_ker : u ∈ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ := by
    rw [← TauCeti.finiteGrassmannian.ker_starProjectionMap]; exact hPu
  have hu_L : u ∈ W ⊓ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ := ⟨hu.1, hu_ker⟩
  have hu0 : u = 0 := (Submodule.mem_bot ℝ).mp ((Submodule.inf_orthogonal_eq_bot _).le ⟨hu_L, hu.2⟩)
  rw [hu0, norm_zero] at hu_norm; exact zero_ne_one hu_norm

/-- Rank-one projection similarity formula (`\label{prop:assouad_equiv_and_linear_images}`): if
$\dim W = 2$, $\dim(W \cap V^\perp) = 1$, and $u \in W \cap L^\perp$ has norm $1$, then every
$w \in W$ projects to $\langle w, u \rangle P_V u$. -/
theorem starProjectionMap_eq_inner_smul_of_finrank_one {d : ℕ}
    (V : TauCeti.finiteGrassmannian.WithGap ℝ 1 d)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hW : Module.finrank ℝ W = 2)
    (hL : Module.finrank ℝ ↥(W ⊓ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ) = 1)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ W ⊓ (W ⊓ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ)ᗮ)
    (hu_norm : ‖u‖ = 1) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    TauCeti.finiteGrassmannian.starProjectionMap (TauCeti.finiteGrassmannian.ofWithGap V) w =
      ⟪w, u⟫_ℝ • TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap V) u := by
  let V' := TauCeti.finiteGrassmannian.ofWithGap V
  let P := TauCeti.finiteGrassmannian.starProjectionMap V'
  let L := W ⊓ V'.toEuclideanᗮ
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hM_dim : Module.finrank ℝ ↥(W ⊓ Lᗮ) = 1 := by
    have hsum := finrank_sub_orthogonal_in_subspace W L inf_le_left
    have hL' : Module.finrank ℝ L = 1 := hL; omega
  have hM_span : Submodule.span ℝ {u} = W ⊓ Lᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hu))
      (by rw [finrank_span_singleton hu_ne, hM_dim])
  let wL := L.starProjection w
  have hwL : wL ∈ L := L.starProjection_apply_mem w
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hM_span.symm.le
    ⟨W.sub_mem hw hwL.1, L.sub_starProjection_mem_orthogonal w⟩)
  have hinner : ⟪w, u⟫_ℝ = c := by
    have hsplit : w = wL + c • u := by rw [hc]; exact (add_sub_cancel _ _).symm
    rw [hsplit, inner_add_left, Submodule.inner_right_of_mem_orthogonal hwL hu.2, zero_add,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hdiff_ker : w - ⟪w, u⟫_ℝ • u ∈ L := by rw [hinner, hc, sub_sub_cancel]; exact hwL
  have hP0 : P (w - ⟪w, u⟫_ℝ • u) = 0 := by
    change (w - ⟪w, u⟫_ℝ • u) ∈ LinearMap.ker P.toLinearMap
    rw [TauCeti.finiteGrassmannian.ker_starProjectionMap]; exact hdiff_ker.2
  rw [map_sub, map_smul, sub_eq_zero] at hP0; exact hP0

/-- Under the rank-one projection hypotheses of
`Metric.starProjectionMap_eq_inner_smul_of_finrank_one`, any subset $F \subseteq W$ satisfies
$\dim_{\mathrm{A}}(P_V F) = \dim_{\mathrm{A}}(\langle \cdot, u \rangle(F))$. -/
theorem assouadDim_starProjection_eq_inner_of_finrank_one {d : ℕ}
    (V : TauCeti.finiteGrassmannian.WithGap ℝ 1 d)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hW : Module.finrank ℝ W = 2)
    (hL : Module.finrank ℝ ↥(W ⊓ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ) = 1)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ W ⊓ (W ⊓ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ)ᗮ)
    (hu_norm : ‖u‖ = 1) {F : Set (EuclideanSpace ℝ (Fin d))} (hFW : F ⊆ (W : Set _)) :
    assouadDim
        (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V) '' F) =
      assouadDim ((fun w ↦ ⟪w, u⟫_ℝ) '' F) := by
  let P := TauCeti.finiteGrassmannian.starProjectionMap (TauCeti.finiteGrassmannian.ofWithGap V)
  have hPu_ne : P u ≠ 0 := starProjectionMap_ne_zero_of_finrank_one V hu hu_norm
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ t • P u
  have hφ_bi : BiLipschitzWith ‖P u‖₊⁻¹ ‖P u‖₊ φ := by
    refine biLipschitzWith_iff_dist.mpr fun t₁ t₂ ↦ ?_
    have hdist : dist (φ t₁) (φ t₂) = ‖P u‖ * dist t₁ t₂ := by
      dsimp [φ]
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm]
    rw [hdist, NNReal.coe_inv, coe_nnNorm, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hPu_ne), one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have himg : P '' F = φ '' ((fun w ↦ ⟪w, u⟫_ℝ) '' F) := by
    ext y; simp only [mem_image, exists_exists_and_eq_and]
    exact exists_congr fun w ↦ and_congr_right fun hwF ↦ by
      rw [starProjectionMap_eq_inner_smul_of_finrank_one V hW hL hu hu_norm (hFW hwF)]
  rw [himg]; exact hφ_bi.biLipschitzOnWith.assouadDim_image

end EuclideanAndSubspace

/-! ### Exceptional Grassmannian Direction Set -/

section ExceptionalSet

/-- The exceptional set $\mathcal{E}_k(F) \subseteq \mathrm{Gr}(k, \mathbb{R}^d)$ of $k$-planes
whose orthogonal projection of $F$ drops Assouad dimension strictly below
$\min(k, \dim_{\mathrm{A}}(F))$. -/
def assouadExceptionalSet (k : ℕ) {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d))) :
    Set (TauCeti.finiteGrassmannian.WithGap ℝ k d) :=
  {V | assouadDim
    (TauCeti.finiteGrassmannian.starProjectionMap (TauCeti.finiteGrassmannian.ofWithGap V) '' F) <
      min (k : ℝ≥0∞) (assouadDim F)}

/-- Definitional unfolding of `Metric.assouadExceptionalSet`. -/
theorem assouadExceptionalSet_def (k : ℕ) {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d))) :
    assouadExceptionalSet k F =
      {V | assouadDim
        (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V) '' F) < min (k : ℝ≥0∞) (assouadDim F)} := rfl

/-- Membership characterization for `Metric.assouadExceptionalSet`. -/
@[simp, grind =]
theorem mem_assouadExceptionalSet_iff {k d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    {V : TauCeti.finiteGrassmannian.WithGap ℝ k d} :
    V ∈ assouadExceptionalSet k F ↔
      assouadDim
        (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V) '' F) < min (k : ℝ≥0∞) (assouadDim F) :=
  Iff.rfl

/-- The exceptional set of the empty set is empty. -/
@[simp]
theorem assouadExceptionalSet_empty (k d : ℕ) :
    assouadExceptionalSet k (∅ : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by ext V; simp

/-- Any subset $F \subseteq \mathbb{R}^d$ of Assouad dimension $0$ has empty exceptional set. -/
theorem assouadExceptionalSet_eq_empty_of_assouadDim_eq_zero {k d : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (h : assouadDim F = 0) :
    assouadExceptionalSet k F = ∅ := by ext V; simp [h]

/-- For rank $k = 0$, the exceptional set is always empty. -/
@[simp]
theorem assouadExceptionalSet_zero {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d))) :
    assouadExceptionalSet 0 F = ∅ := by ext V; simp

/-- Any Euclidean linear isometry equivalence `L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ]
EuclideanSpace ℝ (Fin d)` acts isometrically on `TauCeti.finiteGrassmannian.WithGap ℝ k d`. -/
theorem isometry_withGap_mapLinearIsometryEquiv {k d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Isometry (fun V : TauCeti.finiteGrassmannian.WithGap ℝ k d ↦
      TauCeti.finiteGrassmannian.toWithGap
        (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv L
          (TauCeti.finiteGrassmannian.ofWithGap V))) :=
  Isometry.of_dist_eq fun _ _ ↦ by
    rw [TauCeti.finiteGrassmannian.dist_toWithGap,
      TauCeti.finiteGrassmannian.gapDist_mapLinearIsometryEquiv]; rfl

/-- Isometry equivariance for membership in `Metric.assouadExceptionalSet`. -/
@[grind =]
theorem mem_assouadExceptionalSet_mapLinearIsometryEquiv {k d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {F : Set (EuclideanSpace ℝ (Fin d))} {V : TauCeti.finiteGrassmannian.WithGap ℝ k d} :
    TauCeti.finiteGrassmannian.toWithGap
        (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv L
          (TauCeti.finiteGrassmannian.ofWithGap V)) ∈ assouadExceptionalSet k (L '' F) ↔
      V ∈ assouadExceptionalSet k F := by
  rw [mem_assouadExceptionalSet_iff, mem_assouadExceptionalSet_iff,
    TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
    TauCeti.finiteGrassmannian.starProjectionMap_mapLinearIsometryEquiv]
  have himg :
      (L.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          TauCeti.finiteGrassmannian.starProjectionMap (TauCeti.finiteGrassmannian.ofWithGap V) ∘L
          L.symm.toContinuousLinearEquiv.toContinuousLinearMap) '' (L '' F) =
        L '' (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V) '' F) := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hxF, rfl⟩, rfl⟩
      refine ⟨_, ⟨x, hxF, rfl⟩, ?_⟩
      change _ = L ((TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap V)) (L.symm (L x)))
      rw [L.symm_apply_apply]
    · rintro ⟨_, ⟨x, hxF, rfl⟩, rfl⟩
      refine ⟨L x, ⟨x, hxF, rfl⟩, ?_⟩
      change L ((TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap V)) (L.symm (L x))) = _
      rw [L.symm_apply_apply]
  rw [himg, L.isometry.biLipschitzOnWith.assouadDim_image,
    L.isometry.biLipschitzOnWith.assouadDim_image]

/-- Isometry equivariance of `Metric.assouadExceptionalSet` under Euclidean linear isometry
equivalences `L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
theorem assouadExceptionalSet_mapLinearIsometryEquiv {k d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    assouadExceptionalSet k (L '' F) =
      (fun V : TauCeti.finiteGrassmannian.WithGap ℝ k d ↦
        TauCeti.finiteGrassmannian.toWithGap
          (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv L
            (TauCeti.finiteGrassmannian.ofWithGap V))) '' assouadExceptionalSet k F := by
  ext W; constructor
  · intro hW
    let V : TauCeti.finiteGrassmannian.WithGap ℝ k d :=
      TauCeti.finiteGrassmannian.toWithGap
        ((TauCeti.finiteGrassmannian.mapLinearIsometryEquiv L).symm
          (TauCeti.finiteGrassmannian.ofWithGap W))
    have hLW : TauCeti.finiteGrassmannian.toWithGap
        (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv L
          (TauCeti.finiteGrassmannian.ofWithGap V)) = W := by
      dsimp [V]; rw [TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
        Homeomorph.apply_symm_apply, TauCeti.finiteGrassmannian.toWithGap_ofWithGap]
    exact ⟨V, (mem_assouadExceptionalSet_mapLinearIsometryEquiv L).mp (hLW ▸ hW), hLW⟩
  · rintro ⟨V, hV, rfl⟩; exact (mem_assouadExceptionalSet_mapLinearIsometryEquiv L).mpr hV

end ExceptionalSet

end Metric
