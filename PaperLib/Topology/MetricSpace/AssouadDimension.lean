module

public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Topology.MetricSpace.Doubling

/-!
# Assouad Homogeneity and Assouad Dimension

This module formalizes Assouad homogeneity (`Metric.IsAssouadHomogeneous`) and Assouad dimension
(`Metric.assouadDim`) for subsets of arbitrary pseudometric spaces, together with their relationship
to upper box-counting dimension (`Metric.upperBoxDim`) and metric doubling spaces
(`Metric.IsDoubling`).

Formulating Assouad dimension via local-to-global power-law external covering exponents in
$[0, \infty]$ eliminates logarithmic division singularities at empty and singleton sets while
matching classical multi-scale covering asymptotics. We establish subset monotonicity, vanishing on
finite sets, closure invariance, the comparison
$\overline{\dim}_{\mathrm{B}}(A) \le \dim_{\mathrm{A}}(A)$ on bounded sets, the
Coifman--Weiss--Assouad coincidence theorem (`Metric.isDoubling_iff_assouadDim_univ_lt_top`),
unconditional bi-Lipschitz invariance of Assouad dimension and bi-Lipschitz pullback of metric
doubling, exact scaling by $\alpha^{-1}$ under snowflaking $d \mapsto d^\alpha$, and exact
evaluations on $[0, 1]$, $\mathbb{R}$, and
$\ell^\infty(\mathbb{N}) = (\mathbb{N} \to_b \mathbb{R})$.

## Main declarations

- `Metric.IsAssouadHomogeneous`, `Metric.assouadDim`: $(C, s)$-Assouad homogeneity and Assouad
  dimension in $[0, \infty]$ defined via `Metric.externalCoveringNumber`.
- `Metric.isAssouadHomogeneous_def`, `Metric.isAssouadHomogeneous_iff`, `Metric.assouadDim_def`,
  `Metric.assouadDim_le_of_isAssouadHomogeneous`,
  `Metric.exists_isAssouadHomogeneous_of_assouadDim_lt`, `Metric.IsAssouadHomogeneous.mono_const`:
  foundational API and infimum characterizations.
- `Metric.IsAssouadHomogeneous.mono_set`, `Metric.assouadDim_mono`, `Set.Finite.assouadDim_eq_zero`,
  `Metric.assouadDim_empty`, `Metric.assouadDim_singleton`, `Metric.IsAssouadHomogeneous.closure`,
  `Metric.assouadDim_closure`, `Bornology.IsBounded.upperBoxDim_le_assouadDim`: monotonicity,
  finite-set vanishing, closure invariance, and bounded box--Assouad comparison.
- `Metric.IsDoublingWith.isAssouadHomogeneous_univ`,
  `Metric.isDoubling_iff_assouadDim_univ_lt_top`: quantitative Assouad homogeneity of metric
  doubling spaces and Coifman--Weiss--Assouad coincidence theorem.
- `BiLipschitzOnWith.assouadDim_image`, `BiLipschitzWith.assouadDim_range`,
  `BiLipschitzWith.isDoubling`: unconditional bi-Lipschitz invariance of Assouad dimension and
  pullback of metric doubling.
- `Metric.Snowflaking.isAssouadHomogeneous_image_toSnowflaking_iff`,
  `Metric.Snowflaking.assouadDim_image_toSnowflaking`, `Metric.Snowflaking.assouadDim_univ`:
  snowflaking scaling of Assouad homogeneity and Assouad dimension by $\alpha^{-1}$ for
  $0 < \alpha \le 1$.
- `Metric.isAssouadHomogeneous_two_one_univ_real`, `Metric.assouadDim_Icc_zero_one`,
  `Metric.assouadDim_univ_real`, `Metric.assouadDim_univ_boundedContinuousFunction_nat_real`:
  exact dimension evaluations on $[0, 1]$, $\mathbb{R}$, and $\mathbb{N} \to_b \mathbb{R}$.
-/

@[expose] public section

open Bornology Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Metric

/-! ### Definitions and Infimum Characterizations -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $A \subseteq X$ of a pseudometric space is $(C, s)$-Assouad homogeneous
($C, s \in \mathbb{R}_{\ge 0}$) if for every $x \in A$ and all scales $r, R \in \mathbb{R}_{\ge 0}$
with $0 < r \le R$, the external $r$-covering number of $A \cap \overline{B}(x, R)$ satisfies
$N^{\mathrm{ext}}_r(A \cap \overline{B}(x, R)) \le C \cdot (R / r)^s$ in $[0, \infty]$. -/
def IsAssouadHomogeneous (C s : ℝ≥0) (A : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R →
    (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))

/-- The Assouad dimension $\dim_{\mathrm{A}}(A) \in [0, \infty]$ of a subset $A \subseteq X$ is the
infimum of exponents $s \in \mathbb{R}_{\ge 0}$ for which $A$ is $(C, s)$-Assouad homogeneous for
some $C \in \mathbb{R}_{\ge 0}$. -/
noncomputable def assouadDim (A : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, IsAssouadHomogeneous C s A), (s : ℝ≥0∞)

section BasicAPI

variable {C C' s : ℝ≥0} {A : Set X}

/-- Definitional unfolding of `Metric.IsAssouadHomogeneous`. -/
theorem isAssouadHomogeneous_def :
    IsAssouadHomogeneous C s A =
      (∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R →
        (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))) :=
  rfl

/-- Logical characterization of `Metric.IsAssouadHomogeneous`. -/
@[grind =]
theorem isAssouadHomogeneous_iff :
    IsAssouadHomogeneous C s A ↔
      ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R →
        (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ)) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.assouadDim`. -/
theorem assouadDim_def (A : Set X) :
    assouadDim A = ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, IsAssouadHomogeneous C s A), (s : ℝ≥0∞) :=
  rfl

/-- If $A$ is $(C, s)$-Assouad homogeneous, then $\dim_{\mathrm{A}}(A) \le s$. -/
theorem assouadDim_le_of_isAssouadHomogeneous (h : IsAssouadHomogeneous C s A) :
    assouadDim A ≤ s :=
  iInf₂_le s ⟨C, h⟩

/-- If $\dim_{\mathrm{A}}(A) < t$, there exist $s, C \in \mathbb{R}_{\ge 0}$ with
$(s : \mathbb{R}_{\ge 0\infty}) < t$ such that $A$ is $(C, s)$-Assouad homogeneous. -/
theorem exists_isAssouadHomogeneous_of_assouadDim_lt {t : ℝ≥0∞} (ht : assouadDim A < t) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < t ∧ ∃ C : ℝ≥0, IsAssouadHomogeneous C s A := by
  simp only [assouadDim, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨s, hCs, hst⟩
  exact ⟨s, hst, hCs⟩

/-- Increasing the prefactor $C$ preserves `Metric.IsAssouadHomogeneous`. -/
theorem IsAssouadHomogeneous.mono_const (h : IsAssouadHomogeneous C s A) (hC : C ≤ C') :
    IsAssouadHomogeneous C' s A :=
  fun _ hx _ _ hr hrR ↦
    (h hx hr hrR).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hC zero_le))

end BasicAPI

end Definitions

/-! ### Monotonicity, Finite Sets, Closure Invariance, and Box--Assouad Inequality -/

section MonotonicityAndClosure

variable {X : Type*} [PseudoMetricSpace X] {A B : Set X} {C s : ℝ≥0}

/-- Subset monotonicity of `Metric.IsAssouadHomogeneous`. -/
theorem IsAssouadHomogeneous.mono_set (h : IsAssouadHomogeneous C s B) (hAB : A ⊆ B) :
    IsAssouadHomogeneous C s A := by
  intro x hx r R hr hrR
  have hsub : A ∩ closedBall x R ⊆ B ∩ closedBall x R := inter_subset_inter_left _ hAB
  exact (ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub)).trans (h (hAB hx) hr hrR)

/-- Subset monotonicity of Assouad dimension:
$A \subseteq B \implies \dim_{\mathrm{A}}(A) \le \dim_{\mathrm{A}}(B)$. -/
@[gcongr]
theorem assouadDim_mono (hAB : A ⊆ B) : assouadDim A ≤ assouadDim B :=
  le_iInf₂ fun _ ⟨_, hC⟩ ↦ assouadDim_le_of_isAssouadHomogeneous (hC.mono_set hAB)

/-- Every finite subset $A \subseteq X$ has Assouad dimension $0$. -/
theorem _root_.Set.Finite.assouadDim_eq_zero (hA : A.Finite) : assouadDim A = 0 := by
  refine le_antisymm ?_ zero_le
  suffices h0 : IsAssouadHomogeneous hA.toFinset.card 0 A from
    by simpa only [ENNReal.coe_zero] using assouadDim_le_of_isAssouadHomogeneous h0
  intro x _ r R _ _
  have hencard : (A ∩ closedBall x R).encard ≤ hA.toFinset.card :=
    (encard_le_encard inter_subset_left).trans_eq hA.encard_eq_coe_toFinset_card
  have hcov : externalCoveringNumber r (A ∩ closedBall x R) ≤ hA.toFinset.card :=
    (externalCoveringNumber_le_encard_self _).trans hencard
  simpa only [NNReal.coe_zero, NNReal.rpow_zero, mul_one, ENNReal.coe_natCast,
    ENat.toENNReal_le_natCast] using hcov

/-- The empty set has Assouad dimension $0$. -/
@[simp]
theorem assouadDim_empty : assouadDim (∅ : Set X) = 0 :=
  finite_empty.assouadDim_eq_zero

/-- Every singleton has Assouad dimension $0$. -/
@[simp]
theorem assouadDim_singleton (x : X) : assouadDim ({x} : Set X) = 0 :=
  (finite_singleton x).assouadDim_eq_zero

/-- If $A$ is $(C, s)$-Assouad homogeneous, then $\overline{A}$ is $(6^s C, s)$-Assouad
homogeneous. -/
theorem IsAssouadHomogeneous.closure (h : IsAssouadHomogeneous C s A) :
    IsAssouadHomogeneous (6 ^ (s : ℝ) * C) s (_root_.closure A) := by
  intro x hx r R hr hrR
  have hr_real : (0 : ℝ) < r := hr
  obtain ⟨x₀, hx₀A, hdist_x₀⟩ := Metric.mem_closure_iff.mp hx r hr_real
  have hsub :
      externalCoveringNumber r (_root_.closure A ∩ closedBall x R) ≤
        externalCoveringNumber (r / 2) (A ∩ closedBall x₀ (3 * R)) := by
    refine le_iInf₂ fun D hD ↦ ?_
    have hcov : IsCover r (_root_.closure A ∩ closedBall x R) D := by
      rw [isCover_iff_subset_iUnion_closedBall] at hD ⊢
      rintro z ⟨hz_cl, hz_ball⟩
      obtain ⟨a, haA, hza⟩ := Metric.mem_closure_iff.mp hz_cl (r / 2) (half_pos hr_real)
      have ha_ball : a ∈ closedBall x₀ (3 * R : ℝ≥0) := by
        rw [mem_closedBall, NNReal.coe_mul, NNReal.coe_ofNat]
        rw [mem_closedBall] at hz_ball
        have hrR' : (r : ℝ) ≤ R := hrR
        have htri := dist_triangle4 a z x x₀
        rw [dist_comm a z] at htri
        linarith
      rcases mem_iUnion₂.mp (hD ⟨haA, ha_ball⟩) with ⟨y, hyD, hay⟩
      refine mem_iUnion₂.mpr ⟨y, hyD, ?_⟩
      rw [mem_closedBall] at hay ⊢
      rw [NNReal.coe_div, NNReal.coe_ofNat] at hay
      have htri := dist_triangle z a y
      linarith
    exact hcov.externalCoveringNumber_le_encard
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hr2_le : r / 2 ≤ 3 * R := by
    calc
      r / 2 ≤ r := NNReal.half_le_self r
      _ ≤ R := hrR
      _ = 1 * R := (one_mul R).symm
      _ ≤ 3 * R := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have hratio : (3 * R) / (r / 2) = 6 * (R / r) := by
    ext
    push_cast
    ring
  have hscale : C * ((3 * R) / (r / 2)) ^ (s : ℝ) = (6 ^ (s : ℝ) * C) * (R / r) ^ (s : ℝ) := by
    rw [hratio, NNReal.mul_rpow]
    ring
  exact (ENat.toENNReal_mono hsub).trans
    ((h hx₀A hr2_pos hr2_le).trans_eq (congrArg ENNReal.ofNNReal hscale))

/-- Closure invariance of Assouad dimension:
$\dim_{\mathrm{A}}(\overline{A}) = \dim_{\mathrm{A}}(A)$. -/
@[simp]
theorem assouadDim_closure (A : Set X) : assouadDim (closure A) = assouadDim A := by
  refine le_antisymm ?_ (assouadDim_mono subset_closure)
  exact le_iInf₂ fun _ ⟨_, hC⟩ ↦ assouadDim_le_of_isAssouadHomogeneous hC.closure

/-- Every bounded subset $A \subseteq X$ satisfies
$\overline{\dim}_{\mathrm{B}}(A) \le \dim_{\mathrm{A}}(A)$. -/
theorem _root_.Bornology.IsBounded.upperBoxDim_le_assouadDim (hA : Bornology.IsBounded A) :
    upperBoxDim A ≤ assouadDim A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    obtain ⟨R₀, hR₀_lt, hsub_ball⟩ := hA.subset_closedBall_lt 1 x₀
    lift R₀ to ℝ≥0 using (zero_lt_one.trans hR₀_lt).le
    have h1R₀ : (1 : ℝ≥0) ≤ R₀ := by exact_mod_cast hR₀_lt.le
    have hA_eq : A ∩ closedBall x₀ R₀ = A := inter_eq_left.mpr hsub_ball
    refine upperBoxDim_le_of_hasBoxScaling (C := C * (2 * R₀) ^ (s : ℝ)) <|
      hasBoxScaling_iff.mpr ⟨hA, fun ε hε0 hε1 ↦ ?_⟩
    have hε2_pos : 0 < ε / 2 := half_pos hε0
    have hε2_le_R₀ : ε / 2 ≤ R₀ := ((NNReal.half_le_self ε).trans hε1).trans h1R₀
    have hcov_le : coveringNumber ε A ≤ externalCoveringNumber (ε / 2) (A ∩ closedBall x₀ R₀) := by
      rw [hA_eq]
      have h2 : 2 * (ε / 2) = ε := by
        ext
        push_cast
        ring
      simpa only [h2] using coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) A
    have hscale : C * (R₀ / (ε / 2)) ^ (s : ℝ) = (C * (2 * R₀) ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
      have hdiv : R₀ / (ε / 2) = (2 * R₀) * ε⁻¹ := by
        ext
        push_cast
        ring
      rw [hdiv, NNReal.mul_rpow, mul_assoc]
    exact (ENat.toENNReal_mono hcov_le).trans
      ((hC hx₀ hε2_pos hε2_le_R₀).trans_eq (congrArg ENNReal.ofNNReal hscale))

end MonotonicityAndClosure

/-! ### Doubling--Assouad Coincidence Theorem -/

section DoublingCoincidence

variable {X : Type*} [PseudoMetricSpace X]

/-- Quantitative Assouad homogeneity of a metric doubling space with constant $N$: setting
$M = \max(N, 2)$ and $s = \log M / \log 2$, the whole space $X$ is $(M, s)$-Assouad homogeneous. -/
theorem IsDoublingWith.isAssouadHomogeneous_univ {N : ℕ} (hN : IsDoublingWith N X) :
    let M : ℕ := max N 2
    let s : ℝ≥0 := Real.toNNReal (Real.log M / Real.log 2)
    IsAssouadHomogeneous M s (univ : Set X) := by
  intro M s x _ r R hr hrR
  rw [univ_inter]
  have hM_ge_one : (1 : ℝ) ≤ M := by
    have h2M : (2 : ℝ) ≤ M := by exact_mod_cast le_max_right N 2
    linarith
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hM_doub : IsDoublingWith M X := hN.mono (le_max_left N 2)
  have hs_coe : (s : ℝ) = Real.log M / Real.log 2 :=
    Real.coe_toNNReal _ (div_nonneg (Real.log_nonneg hM_ge_one) (Real.log_nonneg one_le_two))
  have h2_rpow_s : (2 : ℝ≥0) ^ (s : ℝ) = (M : ℝ≥0) := by
    ext
    rw [NNReal.coe_rpow, NNReal.coe_ofNat, NNReal.coe_natCast, hs_coe]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hmul_log : Real.log 2 * (Real.log M / Real.log 2) = Real.log M :=
      mul_div_cancel₀ _ hlog2
    rw [Real.rpow_def_of_pos zero_lt_two, hmul_log, Real.exp_log hM_pos]
  let q : ℝ≥0 := R / r
  have hq1 : (1 : ℝ≥0) ≤ q := (one_le_div hr).mpr hrR
  let n : ℕ := ⌊(q : ℝ)⌋₊
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr <|
    (Nat.floor_pos.mpr (by exact_mod_cast hq1)).ne'
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn_pos
  let ℓ : ℕ := Nat.log 2 n
  let k : ℕ := ℓ + 1
  have h2ℓ_le_n : 2 ^ ℓ ≤ n := Nat.pow_log_le_self 2 hn_ne
  have hn_lt_2k : n < 2 ^ k := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hq_lt_2k : (q : ℝ) < (2 : ℝ) ^ k := by
    have hlt1 : (q : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (q : ℝ)
    have hle2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hn_lt_2k
    exact hlt1.trans_le hle2
  have hrad_le : R / 2 ^ k ≤ r := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hr_pos : (0 : ℝ) < r := hr
    rw [div_le_iff₀ h2k_pos]
    have hRr : (R : ℝ) / r < (2 : ℝ) ^ k := by simpa [q] using hq_lt_2k
    have hmul := (div_lt_iff₀ hr_pos).mp hRr
    linarith
  have hcov : externalCoveringNumber r (closedBall x R) ≤ (M : ℕ∞) ^ k :=
    (externalCoveringNumber_anti hrad_le).trans
      (hM_doub.externalCoveringNumber_closedBall_div_two_pow_le k x (hr.trans_le hrR))
  have h2ℓ_le_q : (2 : ℝ≥0) ^ ℓ ≤ q := by
    have h1 : ((2 ^ ℓ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2ℓ_le_n
    have h2 : (n : ℝ) ≤ (q : ℝ) := Nat.floor_le (q.coe_nonneg)
    rw [← NNReal.coe_le_coe]
    simpa using h1.trans h2
  have hMk_le : ((M : ℝ≥0) ^ k : ℝ≥0) ≤ (M : ℝ≥0) * q ^ (s : ℝ) := by
    calc
      (M : ℝ≥0) ^ k = (M : ℝ≥0) * ((M : ℝ≥0) ^ ℓ) := by rw [pow_succ']
      _ = (M : ℝ≥0) * (((2 : ℝ≥0) ^ (s : ℝ)) ^ ℓ) := by rw [h2_rpow_s]
      _ = (M : ℝ≥0) * (((2 : ℝ≥0) ^ ℓ) ^ (s : ℝ)) := by
        rw [← NNReal.rpow_mul_natCast, mul_comm (s : ℝ), NNReal.rpow_natCast_mul]
      _ ≤ (M : ℝ≥0) * (q ^ (s : ℝ)) :=
        mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow h2ℓ_le_q s.coe_nonneg) zero_le
  calc
    (externalCoveringNumber r (closedBall x R) : ℝ≥0∞)
      ≤ (((M : ℕ∞) ^ k : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hcov
    _ = ↑((M : ℝ≥0) ^ k) := by simp
    _ ≤ ↑((M : ℝ≥0) * (R / r) ^ (s : ℝ)) := ENNReal.coe_le_coe.mpr hMk_le

/-- Coifman--Weiss--Assouad coincidence theorem: a pseudometric space $X$ is metric doubling if and
only if its global Assouad dimension $\dim_{\mathrm{A}}(X)$ is strictly less than $\infty$. -/
theorem isDoubling_iff_assouadDim_univ_lt_top :
    IsDoubling X ↔ assouadDim (univ : Set X) < ⊤ := by
  rw [isDoubling_iff]
  constructor
  · rintro ⟨N, hN⟩
    exact lt_of_le_of_lt (assouadDim_le_of_isAssouadHomogeneous hN.isAssouadHomogeneous_univ)
      ENNReal.coe_lt_top
  · intro hlt
    obtain ⟨s, -, C, hC⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt hlt
    let N : ℕ := ⌊((C * (2 : ℝ≥0) ^ (s : ℝ) : ℝ≥0) : ℝ)⌋₊
    refine ⟨N, isDoublingWith_iff_externalCoveringNumber.mpr fun x {R} hR ↦ ?_⟩
    have hbound := hC (mem_univ x) (half_pos hR) (NNReal.half_le_self R)
    rw [univ_inter] at hbound
    have hratio : R / (R / 2) = 2 := by
      ext
      have hR' : (R : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hR).ne'
      push_cast
      field_simp [hR']
    rw [hratio] at hbound
    by_cases htop : externalCoveringNumber (R / 2) (closedBall x R) = ⊤
    · rw [htop, ENat.toENNReal_top] at hbound
      exact absurd hbound (not_le_of_gt ENNReal.coe_lt_top)
    · lift externalCoveringNumber (R / 2) (closedBall x R) to ℕ using htop with m hm
      rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        NNReal.coe_natCast] at hbound
      exact Nat.cast_le.mpr (Nat.le_floor hbound)

end DoublingCoincidence

/-! ### Bi-Lipschitz Invariance -/

section BiLipschitzInvariance

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Zero-pseudodiameter collapse: if $\mathrm{dist}(x, x') = 0$ for all $x, x' \in S$, then
$\dim_{\mathrm{A}}(S) = 0$. -/
private lemma assouadDim_eq_zero_of_forall_dist_eq_zero {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} (h0 : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0) :
    assouadDim S = 0 := by
  refine le_antisymm ?_ zero_le
  suffices hA : IsAssouadHomogeneous 1 0 S from
    by simpa only [ENNReal.coe_zero] using assouadDim_le_of_isAssouadHomogeneous hA
  intro x _ r R _ _
  have hed0 : ediam (S ∩ closedBall x R) ≤ 0 := by
    refine ediam_le fun a ha b hb ↦ ?_
    rw [edist_dist, h0 a ha.1 b hb.1, ENNReal.ofReal_zero]
  have hed : ediam (S ∩ closedBall x R) ≤ r := hed0.trans zero_le
  simpa using ENat.toENNReal_mono (externalCoveringNumber_le_one_of_ediam_le hed)

/-- Forward Assouad homogeneity transfer under a $(K_1, K_2)$-bi-Lipschitz map with $1 \le K_1$
and $1 \le K_2$. -/
private lemma isAssouadHomogeneous_image_of_biLipschitzOnWith_one_le {L₁ L₂ C s : ℝ≥0} {f : X → Y}
    {A : Set X} (hfL : BiLipschitzOnWith L₁ L₂ f A) (hL₁_one : 1 ≤ L₁) (hL₂_one : 1 ≤ L₂)
    (hC : IsAssouadHomogeneous C s A) :
    IsAssouadHomogeneous (C * (2 * L₁ * L₂) ^ (s : ℝ)) s (f '' A) := by
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans_le hL₂_one
  rintro _ ⟨x, hxA, rfl⟩ r R hr hrR
  have hsub_pre : f '' A ∩ closedBall (f x) R ⊆ f '' (A ∩ closedBall x (L₁ * R : ℝ≥0)) := by
    rintro _ ⟨⟨a, haA, rfl⟩, hfa⟩
    refine ⟨a, ⟨haA, ?_⟩, rfl⟩
    rw [mem_closedBall, NNReal.coe_mul]
    rw [mem_closedBall] at hfa
    exact (hfL.antilipschitzOnWith.le_mul_dist haA hxA).trans
      (mul_le_mul_of_nonneg_left hfa L₁.coe_nonneg)
  let r' : ℝ≥0 := r / (2 * L₂)
  have hr'_pos : 0 < r' := div_pos hr (mul_pos zero_lt_two hL₂_pos)
  have hr'_le : r' ≤ L₁ * R := calc
    r' ≤ r / 1 := div_le_div_of_nonneg_left zero_le zero_lt_one
        (one_le_mul_of_one_le_of_one_le one_le_two hL₂_one)
    _ = 1 * r := by simp
    _ ≤ L₁ * R := mul_le_mul' hL₁_one hrR
  have hcov_chain :
      externalCoveringNumber r (f '' A ∩ closedBall (f x) R) ≤
        externalCoveringNumber r' (A ∩ closedBall x (L₁ * R)) := by
    have hr_eq : r = L₂ * (2 * r') := by
      dsimp [r']
      ext
      have hL₂_ne : (L₂ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL₂_pos).ne'
      push_cast
      field_simp [hL₂_ne]
    calc
      externalCoveringNumber r (f '' A ∩ closedBall (f x) R)
        ≤ externalCoveringNumber r (f '' (A ∩ closedBall x (L₁ * R))) :=
          externalCoveringNumber_mono_set hsub_pre
      _ ≤ coveringNumber r (f '' (A ∩ closedBall x (L₁ * R))) :=
          externalCoveringNumber_le_coveringNumber _ _
      _ = coveringNumber (L₂ * (2 * r')) (f '' (A ∩ closedBall x (L₁ * R))) := by rw [hr_eq]
      _ ≤ coveringNumber (2 * r') (A ∩ closedBall x (L₁ * R)) :=
          coveringNumber_image_le_of_lipschitzOnWith (hfL.lipschitzOnWith.mono inter_subset_left)
      _ ≤ externalCoveringNumber r' (A ∩ closedBall x (L₁ * R)) :=
          coveringNumber_two_mul_le_externalCoveringNumber r' _
  have hscale :
      C * ((L₁ * R) / r') ^ (s : ℝ) = (C * (2 * L₁ * L₂) ^ (s : ℝ)) * (R / r) ^ (s : ℝ) := by
    have hdiv : (L₁ * R) / r' = (2 * L₁ * L₂) * (R / r) := by
      dsimp [r']
      ext
      have hL₂_ne : (L₂ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL₂_pos).ne'
      push_cast
      field_simp [hL₂_ne]
    rw [hdiv, NNReal.mul_rpow, ← mul_assoc]
  exact (ENat.toENNReal_mono hcov_chain).trans
    ((hC hxA hr'_pos hr'_le).trans_eq (congrArg ENNReal.ofNNReal hscale))

/-- Pullback Assouad homogeneity transfer under a $(K_1, K_2)$-bi-Lipschitz map with $1 \le K_1$
and $1 \le K_2$. -/
private lemma isAssouadHomogeneous_of_image_biLipschitzOnWith_one_le {L₁ L₂ C s : ℝ≥0} {f : X → Y}
    {A : Set X} (hfL : BiLipschitzOnWith L₁ L₂ f A) (hL₁_one : 1 ≤ L₁) (hL₂_one : 1 ≤ L₂)
    (hC : IsAssouadHomogeneous C s (f '' A)) :
    IsAssouadHomogeneous (C * (2 * L₁ * L₂) ^ (s : ℝ)) s A := by
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans_le hL₁_one
  intro x hxA r R hr hrR
  have himg_sub : f '' (A ∩ closedBall x R) ⊆ f '' A ∩ closedBall (f x) (L₂ * R : ℝ≥0) := by
    rintro _ ⟨a, ⟨haA, haR⟩, rfl⟩
    refine ⟨mem_image_of_mem f haA, ?_⟩
    rw [mem_closedBall, NNReal.coe_mul]
    rw [mem_closedBall] at haR
    exact (hfL.lipschitzOnWith.dist_le_mul a haA x hxA).trans
      (mul_le_mul_of_nonneg_left haR L₂.coe_nonneg)
  let r' : ℝ≥0 := r / (2 * L₁)
  have hr'_pos : 0 < r' := div_pos hr (mul_pos zero_lt_two hL₁_pos)
  have hr'_le : r' ≤ L₂ * R := calc
    r' ≤ r / 1 := div_le_div_of_nonneg_left zero_le zero_lt_one
        (one_le_mul_of_one_le_of_one_le one_le_two hL₁_one)
    _ = 1 * r := by simp
    _ ≤ L₂ * R := mul_le_mul' hL₂_one hrR
  have hcov_chain :
      externalCoveringNumber r (A ∩ closedBall x R) ≤
        externalCoveringNumber r' (f '' A ∩ closedBall (f x) (L₂ * R)) := by
    have hr_eq : r = L₁ * (2 * r') := by
      dsimp [r']
      ext
      have hL₁_ne : (L₁ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL₁_pos).ne'
      push_cast
      field_simp [hL₁_ne]
    calc
      externalCoveringNumber r (A ∩ closedBall x R)
        ≤ coveringNumber r (A ∩ closedBall x R) := externalCoveringNumber_le_coveringNumber _ _
      _ = coveringNumber (L₁ * (2 * r')) (A ∩ closedBall x R) := by rw [hr_eq]
      _ ≤ coveringNumber (2 * r') (f '' (A ∩ closedBall x R)) :=
          coveringNumber_le_image_of_antilipschitzOnWith
            (hfL.antilipschitzOnWith.mono inter_subset_left)
      _ ≤ externalCoveringNumber r' (f '' (A ∩ closedBall x R)) :=
          coveringNumber_two_mul_le_externalCoveringNumber r' _
      _ ≤ externalCoveringNumber r' (f '' A ∩ closedBall (f x) (L₂ * R)) :=
          externalCoveringNumber_mono_set himg_sub
  have hscale :
      C * ((L₂ * R) / r') ^ (s : ℝ) = (C * (2 * L₁ * L₂) ^ (s : ℝ)) * (R / r) ^ (s : ℝ) := by
    have hdiv : (L₂ * R) / r' = (2 * L₁ * L₂) * (R / r) := by
      dsimp [r']
      ext
      have hL₁_ne : (L₁ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL₁_pos).ne'
      push_cast
      field_simp [hL₁_ne]
    rw [hdiv, NNReal.mul_rpow, ← mul_assoc]
  exact (ENat.toENNReal_mono hcov_chain).trans
    ((hC (mem_image_of_mem f hxA) hr'_pos hr'_le).trans_eq (congrArg ENNReal.ofNNReal hscale))

/-- Bi-Lipschitz invariance of Assouad dimension on subsets: for any
$K_1, K_2 \in \mathbb{R}_{\ge 0}$ and any map $f : X \to Y$ that is $(K_1, K_2)$-bi-Lipschitz on
$A$,
$\dim_{\mathrm{A}}(f(A)) = \dim_{\mathrm{A}}(A)$. -/
theorem _root_.BiLipschitzOnWith.assouadDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) :
    assouadDim (f '' A) = assouadDim A := by
  by_cases hK0 : K₁ = 0 ∨ K₂ = 0
  · obtain ⟨hfA0, hA0⟩ := forall_dist_eq_zero_of_biLipschitzOnWith_zero hf hK0
    rw [assouadDim_eq_zero_of_forall_dist_eq_zero hfA0,
      assouadDim_eq_zero_of_forall_dist_eq_zero hA0]
  · have hfL : BiLipschitzOnWith (max K₁ 1) (max K₂ 1) f A :=
      hf.mono_consts (le_max_left K₁ 1) (le_max_left K₂ 1)
    refine le_antisymm
      (le_iInf₂ fun s ⟨C, hC⟩ ↦ assouadDim_le_of_isAssouadHomogeneous <|
        isAssouadHomogeneous_image_of_biLipschitzOnWith_one_le hfL
          (le_max_right K₁ 1) (le_max_right K₂ 1) hC)
      (le_iInf₂ fun s ⟨C, hC⟩ ↦ assouadDim_le_of_isAssouadHomogeneous <|
        isAssouadHomogeneous_of_image_biLipschitzOnWith_one_le hfL
          (le_max_right K₁ 1) (le_max_right K₂ 1) hC)

/-- For a globally $(K_1, K_2)$-bi-Lipschitz map $f : X \to Y$,
$\dim_{\mathrm{A}}(\mathrm{range}(f)) = \dim_{\mathrm{A}}(X)$. -/
theorem _root_.BiLipschitzWith.assouadDim_range {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hf : BiLipschitzWith K₁ K₂ f) :
    assouadDim (range f) = assouadDim (univ : Set X) := by
  rw [← image_univ]
  exact hf.biLipschitzOnWith.assouadDim_image

/-- Pullback of metric doubling along globally bi-Lipschitz maps: if $f : X \to Y$ is
$(K_1, K_2)$-bi-Lipschitz and $Y$ is metric doubling, then $X$ is metric doubling. -/
theorem _root_.BiLipschitzWith.isDoubling {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hf : BiLipschitzWith K₁ K₂ f) [IsDoubling Y] : IsDoubling X := by
  rw [isDoubling_iff_assouadDim_univ_lt_top, ← hf.assouadDim_range]
  exact lt_of_le_of_lt (assouadDim_mono (subset_univ (range f)))
    (isDoubling_iff_assouadDim_univ_lt_top.mp ‹IsDoubling Y›)

end BiLipschitzInvariance

/-! ### Snowflaking Scaling -/

section SnowflakingScaling

namespace Snowflaking

variable {X : Type*} [PseudoMetricSpace X] {α : ℝ} {hα₀ : 0 < α} {hα₁ : α ≤ 1}

/-- External covering numbers under `Snowflaking.toSnowflaking` transform by raising the scale to
the power $\alpha$. -/
private lemma externalCoveringNumber_image_toSnowflaking_eq (S : Set X) (r : ℝ≥0) :
    externalCoveringNumber (r ^ α)
      (toSnowflaking '' S : Set (Snowflaking X α hα₀ hα₁)) =
      externalCoveringNumber r S := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun D hD ↦ ?_
    have hcov : IsCover (r ^ α) (toSnowflaking '' S : Set (Snowflaking X α hα₀ hα₁))
        (toSnowflaking '' D) := by
      rw [isCover_iff_subset_iUnion_closedBall] at hD ⊢
      rintro _ ⟨z, hzS, rfl⟩
      rcases mem_iUnion₂.mp (hD hzS) with ⟨y, hyD, hzy⟩
      refine mem_iUnion₂.mpr ⟨toSnowflaking y, mem_image_of_mem _ hyD, ?_⟩
      rw [NNReal.coe_rpow, ← image_toSnowflaking_closedBall y r.coe_nonneg]
      exact mem_image_of_mem _ hzy
    exact hcov.externalCoveringNumber_le_encard.trans (encard_image_le _ D)
  · refine le_iInf₂ fun E hE ↦ ?_
    have hcov : IsCover r S (ofSnowflaking '' E) := by
      rw [isCover_iff_subset_iUnion_closedBall] at hE ⊢
      intro z hzS
      rcases mem_iUnion₂.mp (hE (mem_image_of_mem _ hzS)) with ⟨y, hyE, hzy⟩
      refine mem_iUnion₂.mpr ⟨y.ofSnowflaking, mem_image_of_mem _ hyE, ?_⟩
      have hpre : z ∈ toSnowflaking ⁻¹' closedBall y ((r ^ α : ℝ≥0) : ℝ) := hzy
      rw [preimage_toSnowflaking_closedBall y (by positivity), NNReal.coe_rpow,
        Real.rpow_rpow_inv r.coe_nonneg hα₀.ne'] at hpre
      exact hpre
    exact hcov.externalCoveringNumber_le_encard.trans (encard_image_le _ E)

/-- Equivalence between $(C, s)$-Assouad homogeneity in $X$ and $(C, \alpha^{-1} s)$-Assouad
homogeneity in the $\alpha$-snowflaked space. -/
theorem isAssouadHomogeneous_image_toSnowflaking_iff {C s : ℝ≥0} {A : Set X} :
    IsAssouadHomogeneous C (Real.toNNReal α⁻¹ * s)
      (toSnowflaking '' A : Set (Snowflaking X α hα₀ hα₁)) ↔
      IsAssouadHomogeneous C s A := by
  have hα_ne : α ≠ 0 := hα₀.ne'
  have hcoe_exp : ((Real.toNNReal α⁻¹ * s : ℝ≥0) : ℝ) = α⁻¹ * (s : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hα₀.le)]
  constructor
  · intro h x hxA r R hr hrR
    have hrα_pos : 0 < r ^ α := by
      rw [← NNReal.coe_pos, NNReal.coe_rpow]
      exact Real.rpow_pos_of_pos hr α
    have hrRα : r ^ α ≤ R ^ α := NNReal.rpow_le_rpow hrR hα₀.le
    have hball_eq :
        (toSnowflaking '' A : Set (Snowflaking X α hα₀ hα₁)) ∩
            closedBall (toSnowflaking x) ((R ^ α : ℝ≥0) : ℝ) =
          toSnowflaking '' (A ∩ closedBall x R) := by
      rw [NNReal.coe_rpow, ← image_toSnowflaking_closedBall x R.coe_nonneg,
        ← Set.image_inter toSnowflaking.injective]
    have hstep := h (mem_image_of_mem _ hxA) hrα_pos hrRα
    rw [hball_eq, externalCoveringNumber_image_toSnowflaking_eq] at hstep
    have hpow :
        ((R ^ α) / (r ^ α)) ^ (((Real.toNNReal α⁻¹ * s : ℝ≥0) : ℝ)) = (R / r) ^ (s : ℝ) := by
      rw [hcoe_exp, ← NNReal.div_rpow, ← NNReal.rpow_mul, ← mul_assoc, mul_inv_cancel₀ hα_ne,
        one_mul]
    rwa [hpow] at hstep
  · intro h y hy r R hr hrR
    rcases hy with ⟨x, hxA, rfl⟩
    let r₁ : ℝ≥0 := r ^ α⁻¹
    let R₁ : ℝ≥0 := R ^ α⁻¹
    have hr₁_pos : 0 < r₁ := by
      rw [← NNReal.coe_pos, NNReal.coe_rpow]
      exact Real.rpow_pos_of_pos hr α⁻¹
    have hr₁R₁ : r₁ ≤ R₁ := NNReal.rpow_le_rpow hrR (inv_nonneg.mpr hα₀.le)
    have hr_eq : r₁ ^ α = r := by
      dsimp [r₁]
      rw [← NNReal.rpow_mul, inv_mul_cancel₀ hα_ne, NNReal.rpow_one]
    have hR_eq : R₁ ^ α = R := by
      dsimp [R₁]
      rw [← NNReal.rpow_mul, inv_mul_cancel₀ hα_ne, NNReal.rpow_one]
    have hball_eq :
        (toSnowflaking '' A : Set (Snowflaking X α hα₀ hα₁)) ∩
            closedBall (toSnowflaking x) (R : ℝ) =
          toSnowflaking '' (A ∩ closedBall x R₁) := by
      rw [← hR_eq, NNReal.coe_rpow, ← image_toSnowflaking_closedBall x R₁.coe_nonneg,
        ← Set.image_inter toSnowflaking.injective]
    rw [hball_eq, ← hr_eq, externalCoveringNumber_image_toSnowflaking_eq]
    have hpow :
        (R₁ / r₁) ^ (s : ℝ) =
          (R / (r₁ ^ α)) ^ (((Real.toNNReal α⁻¹ * s : ℝ≥0) : ℝ)) := by
      rw [hr_eq, hcoe_exp]
      dsimp [R₁, r₁]
      rw [← NNReal.div_rpow, ← NNReal.rpow_mul]
    exact (h hxA hr₁_pos hr₁R₁).trans_eq (congrArg (fun u ↦ ((C * u : ℝ≥0) : ℝ≥0∞)) hpow)

/-- Snowflaking scaling of Assouad dimension: for any subset $A \subseteq X$ and exponent
$0 < \alpha \le 1$,
$\dim_{\mathrm{A}}(\mathrm{toSnowflaking}(A)) = \alpha^{-1} \dim_{\mathrm{A}}(A)$. -/
theorem assouadDim_image_toSnowflaking (hα₀ : 0 < α) (hα₁ : α ≤ 1) (A : Set X) :
    assouadDim (toSnowflaking '' A : Set (Snowflaking X α hα₀ hα₁)) =
      ENNReal.ofReal α⁻¹ * assouadDim A := by
  let c : ℝ≥0 := Real.toNNReal α⁻¹
  have hc_pos : 0 < c := Real.toNNReal_pos.mpr (inv_pos.mpr hα₀)
  have hc_coe_ne_zero : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hc_eq : ENNReal.ofReal α⁻¹ = (c : ℝ≥0∞) := rfl
  rw [hc_eq, assouadDim_def, assouadDim_def,
    ENNReal.mul_iInf_of_ne hc_coe_ne_zero ENNReal.coe_ne_top]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s ↦ ?_
    by_cases hs : ∃ C : ℝ≥0, IsAssouadHomogeneous C s A
    · rw [iInf_pos hs, ← ENNReal.coe_mul]
      rcases hs with ⟨C, hC⟩
      exact iInf₂_le (c * s) ⟨C, isAssouadHomogeneous_image_toSnowflaking_iff.mpr hC⟩
    · rw [iInf_neg hs, ENNReal.mul_top hc_coe_ne_zero]
      exact le_top
  · refine le_iInf₂ fun t ⟨C, hCt⟩ ↦ ?_
    let s : ℝ≥0 := c⁻¹ * t
    have hcs : c * s = t := mul_inv_cancel_left₀ hc_pos.ne' t
    rw [← hcs] at hCt
    have hs : ∃ C : ℝ≥0, IsAssouadHomogeneous C s A :=
      ⟨C, isAssouadHomogeneous_image_toSnowflaking_iff.mp hCt⟩
    refine (iInf_le _ s).trans ?_
    rw [iInf_pos hs, ← ENNReal.coe_mul, hcs]

/-- Global snowflaking scaling of Assouad dimension on `Set.univ`. -/
theorem assouadDim_univ (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    assouadDim (univ : Set (Snowflaking X α hα₀ hα₁)) =
      ENNReal.ofReal α⁻¹ * assouadDim (univ : Set X) := by
  have huniv : (toSnowflaking '' (univ : Set X) : Set (Snowflaking X α hα₀ hα₁)) = univ :=
    image_univ_of_surjective toSnowflaking.surjective
  rw [← huniv, assouadDim_image_toSnowflaking hα₀ hα₁ univ]

end Snowflaking

end SnowflakingScaling

/-! ### Exact Dimension Evaluations on `[0, 1]`, `ℝ`, and `ℕ →ᵇ ℝ` -/

section ExactEvaluations

/-- The real line $\mathbb{R}$ is $(2, 1)$-Assouad homogeneous: every interval $[x - R, x + R]$ is
covered by $\lfloor R / r \rfloor + 1 \le 2 (R / r)$ closed intervals of radius $r$. -/
theorem isAssouadHomogeneous_two_one_univ_real :
    IsAssouadHomogeneous 2 1 (univ : Set ℝ) := by
  intro x _ r R hr hrR
  rw [univ_inter]
  let n : ℕ := ⌊(R : ℝ) / r⌋₊
  let S : Finset ℝ := (Finset.range (n + 1)).image fun j : ℕ ↦ x - R + (2 * (j : ℝ) + 1) * r
  have hcov : IsCover r (closedBall x R) (S : Set ℝ) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro y hy
    rw [Real.closedBall_eq_Icc] at hy
    have hr_pos : (0 : ℝ) < r := hr
    have h2r_pos : (0 : ℝ) < 2 * r := by linarith
    let j : ℕ := min ⌊(y - (x - R)) / (2 * r)⌋₊ n
    have hj_mem : j ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))
    refine mem_iUnion₂.mpr ⟨x - R + (2 * (j : ℝ) + 1) * r,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj_mem), ?_⟩
    rw [Real.closedBall_eq_Icc]
    have hnonneg : 0 ≤ (y - (x - R)) / (2 * r) := div_nonneg (by linarith [hy.1]) h2r_pos.le
    rcases le_total ⌊(y - (x - R)) / (2 * r)⌋₊ n with hle | hge
    · have hj_eq : j = ⌊(y - (x - R)) / (2 * r)⌋₊ := min_eq_left hle
      have hfl_le : (j : ℝ) ≤ (y - (x - R)) / (2 * r) := by
        rw [hj_eq]
        exact Nat.floor_le hnonneg
      have hlt_fl : (y - (x - R)) / (2 * r) < (j : ℝ) + 1 := by
        rw [hj_eq]
        exact Nat.lt_floor_add_one _
      have h1 := (le_div_iff₀ h2r_pos).mp hfl_le
      have h2 := (div_lt_iff₀ h2r_pos).mp hlt_fl
      exact ⟨by linarith, by linarith⟩
    · have hj_eq : j = n := min_eq_right hge
      have hn_le_fl : (n : ℝ) ≤ (⌊(y - (x - R)) / (2 * r)⌋₊ : ℝ) := by exact_mod_cast hge
      have hfl_le : (⌊(y - (x - R)) / (2 * r)⌋₊ : ℝ) ≤ (y - (x - R)) / (2 * r) :=
        Nat.floor_le hnonneg
      have h1 := (le_div_iff₀ h2r_pos).mp (hn_le_fl.trans hfl_le)
      have hn_gt : (R : ℝ) / r < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hR_lt : (R : ℝ) < ((n : ℝ) + 1) * r := (div_lt_iff₀ hr_pos).mp hn_gt
      rw [hj_eq]
      exact ⟨by linarith, by linarith [hy.2]⟩
  have hcard_le : S.card ≤ n + 1 :=
    Finset.card_image_le.trans_eq (Finset.card_range (n + 1))
  have hext_le : externalCoveringNumber r (closedBall x R) ≤ (n + 1 : ℕ) :=
    hcov.externalCoveringNumber_le_encard.trans <|
      (Set.encard_coe_eq_coe_finsetCard S).trans_le (Nat.cast_le.mpr hcard_le)
  have hreal_le : ((n + 1 : ℕ) : ℝ≥0) ≤ 2 * (R / r) ^ (1 : ℝ) := by
    rw [NNReal.rpow_one, ← NNReal.coe_le_coe]
    push_cast
    have hn_le : (n : ℝ) ≤ (R : ℝ) / r := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ (R : ℝ) / r := (one_le_div (NNReal.coe_pos.mpr hr)).mpr hrR
    linarith
  calc
    (externalCoveringNumber r (closedBall x R) : ℝ≥0∞)
      ≤ ((n + 1 : ℕ) : ℝ≥0∞) := ENat.toENNReal_mono hext_le
    _ = ↑((n + 1 : ℕ) : ℝ≥0) := by simp
    _ ≤ ↑(2 * (R / r) ^ (1 : ℝ)) := ENNReal.coe_le_coe.mpr hreal_le

/-- The Assouad dimension of $[0, 1] \subseteq \mathbb{R}$ is $1$. -/
theorem assouadDim_Icc_zero_one : assouadDim (Icc (0 : ℝ) 1) = 1 := by
  have hle_univ : assouadDim (univ : Set ℝ) ≤ 1 := by
    simpa only [ENNReal.coe_one] using
      assouadDim_le_of_isAssouadHomogeneous isAssouadHomogeneous_two_one_univ_real
  have hge : 1 ≤ assouadDim (Icc (0 : ℝ) 1) :=
    upperBoxDim_Icc_zero_one ▸ (Metric.isBounded_Icc (0 : ℝ) 1).upperBoxDim_le_assouadDim
  exact le_antisymm ((assouadDim_mono (subset_univ _)).trans hle_univ) hge

/-- The Assouad dimension of the real line $\mathbb{R}$ is $1$. -/
theorem assouadDim_univ_real : assouadDim (univ : Set ℝ) = 1 := by
  have hle : assouadDim (univ : Set ℝ) ≤ 1 := by
    simpa only [ENNReal.coe_one] using
      assouadDim_le_of_isAssouadHomogeneous isAssouadHomogeneous_two_one_univ_real
  have hge : 1 ≤ assouadDim (univ : Set ℝ) :=
    assouadDim_Icc_zero_one ▸ assouadDim_mono (subset_univ (Icc (0 : ℝ) 1))
  exact le_antisymm hle hge

/-- The Banach space $\mathbb{N} \to_b \mathbb{R}$ ($\ell^\infty(\mathbb{N})$) has infinite Assouad
dimension $\dim_{\mathrm{A}}(\ell^\infty(\mathbb{N})) = \infty$. -/
theorem assouadDim_univ_boundedContinuousFunction_nat_real :
    assouadDim (univ : Set (ℕ →ᵇ ℝ)) = ⊤ := by
  rw [← not_lt_top_iff]
  exact mt isDoubling_iff_assouadDim_univ_lt_top.mpr
    not_isDoubling_boundedContinuousFunction_nat_real

end ExactEvaluations

end Metric

end
