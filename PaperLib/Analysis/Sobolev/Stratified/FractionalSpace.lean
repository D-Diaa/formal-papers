module

public import PaperLib.Analysis.HomogeneousGroup.PolarDecomposition
public import PaperLib.Analysis.Sobolev.Stratified.Calculus
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Bases
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Fractional Sobolev Spaces $W^{s,p}(\Omega)$ on Stratified Carnot Groups

Constructs Gagliardo–Slobodeckij fractional Sobolev spaces $W^{s,p}(\Omega)$ on a stratified
Carnot group $G$ with homogeneous quasi-norm $N$ and Haar measure $\mu = \mathrm{haarMeasure}\,G$.

## Main declarations

- `PaperLib.CarnotGroup.instIsQuasiNormHomNorm`,
  `PaperLib.CarnotGroup.exists_biLipschitz_of_isQuasiNorm`,
  `PaperLib.CarnotGroup.exists_boundedOverlap_quasiBall_cover`,
  `PaperLib.CarnotGroup.tsum_indicator_quasiBall_le_of_boundedOverlap`: quasi-norm equivalence and
  bounded-overlap covering by quasi-balls.
- `PaperLib.CarnotGroup.gagliardoQuotient`, `PaperLib.CarnotGroup.gagliardoEnergy`,
  `PaperLib.CarnotGroup.gagliardoSeminorm`, `PaperLib.CarnotGroup.MemFracSobolev`,
  `PaperLib.CarnotGroup.lintegral_enorm_rpow_gagliardoQuotient`,
  `PaperLib.CarnotGroup.gagliardoSeminorm_rpow_eq_integral`: Gagliardo difference quotient,
  energy, seminorm, and membership predicate.
- `PaperLib.CarnotGroup.FracSobolevJetLp`, `PaperLib.CarnotGroup.fracSobolevSubmodule`,
  `PaperLib.CarnotGroup.isClosed_fracSobolevSubmodule`, `PaperLib.CarnotGroup.FracSobolev`,
  `PaperLib.CarnotGroup.FracSobolev.norm_rpow_eq_add`,
  `PaperLib.CarnotGroup.FracSobolev.norm_toLp_rpow_eq_integral`,
  `PaperLib.CarnotGroup.FracSobolev.norm_rpow_eq_integral_add_integral`,
  `PaperLib.CarnotGroup.FracSobolev.ofMemFracSobolev`,
  `PaperLib.CarnotGroup.FracSobolev.surjective_inclusionInDoubleDual`,
  `PaperLib.CarnotGroup.FracSobolev.exists_weak_tendsto_subseq`: Banach space $W^{s,p}(\Omega)$
  with $\ell^p$-product norm, reflexivity, and weak sequential compactness ($1 < p < \infty$).
-/

public section

noncomputable section

namespace PaperLib.CarnotGroup

open _root_.CarnotGroup

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma ae_of_ae_restrict_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → Prop} (h : ∀ᵐ x ∂μ.restrict Set.univ, p x) : ∀ᵐ x ∂μ, p x := by
  rwa [Measure.restrict_univ] at h

/-! ### 1. Quasi-Norm Bridge and Bounded-Overlap Covering Lemma -/

section QuasiNormCovering

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- The Carnot metric homogeneous norm `CarnotGroup.homNorm` is a homogeneous quasi-norm. -/
instance instIsQuasiNormHomNorm : HomogeneousGroup.IsQuasiNorm (homNorm : G → ℝ) where
  continuous_norm := continuous_homNorm
  nonneg := homNorm_nonneg
  norm_inv := homNorm_inv
  norm_dilation hr x := homNorm_dilation hr.le x
  eq_zero_iff := homNorm_eq_zero

/-- Any homogeneous quasi-norm `N` on a Carnot group is globally bi-Lipschitz equivalent to
`CarnotGroup.homNorm`. -/
theorem exists_biLipschitz_of_isQuasiNorm (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : G, c₁ * homNorm x ≤ N x ∧ N x ≤ c₂ * homNorm x := by
  obtain ⟨a₁, a₂, ha₁, ha₁₂, hNa⟩ := HomogeneousGroup.IsQuasiNorm.equiv_homNorm (N := N)
  obtain ⟨b₁, b₂, hb₁, hb₂, hhb⟩ := exists_biLipschitz_homNorm (G := G)
  have ha₂ : 0 < a₂ := ha₁.trans_le ha₁₂
  refine ⟨a₁ / b₂, a₂ / b₁, div_pos ha₁ hb₂, div_pos ha₂ hb₁, fun x ↦ ⟨?_, ?_⟩⟩
  · calc a₁ / b₂ * homNorm x ≤ a₁ / b₂ * (b₂ * HomogeneousGroup.homNorm x) :=
          mul_le_mul_of_nonneg_left (hhb x).2 (div_pos ha₁ hb₂).le
      _ = a₁ * HomogeneousGroup.homNorm x := by field_simp [hb₂.ne']
      _ ≤ N x := (hNa x).1
  · calc N x ≤ a₂ * HomogeneousGroup.homNorm x := (hNa x).2
      _ = a₂ / b₁ * (b₁ * HomogeneousGroup.homNorm x) := by field_simp [hb₁.ne']
      _ ≤ a₂ / b₁ * homNorm x := mul_le_mul_of_nonneg_left (hhb x).1 (div_pos ha₂ hb₁).le

/-- **Bounded-overlap covering by quasi-balls**: for any homogeneous quasi-norm `N` and `r > 0`,
there exists `x : ℕ → G` whose `r`-quasi-balls cover `G` with uniformly bounded finite overlap
for every dilated radius `R > 0`. -/
theorem exists_boundedOverlap_quasiBall_cover (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    {r : ℝ} (hr : 0 < r) :
    ∃ x : ℕ → G,
      (⋃ i : ℕ, HomogeneousGroup.quasiBall N (x i) r = Set.univ) ∧
      ∀ {R : ℝ}, 0 < R → ∃ M : ℕ, ∀ y : G,
        {i : ℕ | y ∈ HomogeneousGroup.quasiBall N (x i) R}.Finite ∧
        ∀ F : Finset ℕ,
          (∀ i ∈ F, y ∈ HomogeneousGroup.quasiBall N (x i) R) → F.card ≤ M := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := hN.exists_quasiTriangleConst
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀1
  let sepFamily : Set (Set G) := {S : Set G | S.Pairwise fun a b ↦ r ≤ N (a⁻¹ * b)}
  obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset sepFamily fun c hc hch ↦
    ⟨⋃₀ c, fun a ⟨Sa, hSa, ha⟩ b ⟨Sb, hSb, hb⟩ hab ↦ by
      rcases hch.total hSa hSb with hsub | hsub
      · exact hc hSb (hsub ha) hb hab
      · exact hc hSa ha (hsub hb) hab,
      fun S hS ↦ subset_sUnion_of_mem hS⟩
  have hS_cov : ⋃ a ∈ S, HomogeneousGroup.quasiBall N a r = Set.univ := by
    ext y; simp only [mem_iUnion, HomogeneousGroup.mem_quasiBall_iff, mem_univ, iff_true]
    by_contra hnot; push Not at hnot
    have hins : insert y S ∈ sepFamily := by
      intro a ha b hb hab
      rcases mem_insert_iff.mp ha with rfl | haS <;> rcases mem_insert_iff.mp hb with rfl | hbS
      · exact absurd rfl hab
      · rw [show a⁻¹ * b = (b⁻¹ * a)⁻¹ by simp, hN.norm_inv]; exact hnot b hbS
      · exact hnot a haS
      · exact hS_mem haS hbS hab
    have hle := hnot y (hS_max hins (subset_insert y S) (mem_insert y S))
    rw [inv_mul_cancel, hN.norm_one] at hle; exact not_lt.mpr hle hr
  let ρ : ℝ := r / (2 * C₀)
  have hρ_pos : 0 < ρ := div_pos hr (by positivity)
  have hS_disj : S.PairwiseDisjoint (fun a ↦ HomogeneousGroup.quasiBall N a ρ) := by
    intro a ha b hb hab; change Disjoint _ _; rw [Set.disjoint_left]
    intro z hza hzb; rw [HomogeneousGroup.mem_quasiBall_iff] at hza hzb
    have htri : N (a⁻¹ * b) ≤ C₀ * (N (a⁻¹ * z) + N (b⁻¹ * z)) := by
      rw [show a⁻¹ * b = (a⁻¹ * z) * (b⁻¹ * z)⁻¹ by group]
      simpa only [hN.norm_inv] using hC₀ (a⁻¹ * z) (b⁻¹ * z)⁻¹
    have hlt : N (a⁻¹ * b) < r := calc
      N (a⁻¹ * b) ≤ C₀ * (N (a⁻¹ * z) + N (b⁻¹ * z)) := htri
      _ < C₀ * (ρ + ρ) := mul_lt_mul_of_pos_left (add_lt_add hza hzb) hC₀_pos
      _ = r := by dsimp only [ρ]; field_simp [hC₀_pos.ne']; ring
    exact not_lt.mpr (hS_mem ha hb hab) hlt
  have hS_cnt : S.Countable := hS_disj.countable_of_isOpen
    (fun a _ ↦ HomogeneousGroup.isOpen_quasiBall N a ρ)
    (fun a _ ↦ ⟨a, by simp [HomogeneousGroup.mem_quasiBall_iff, hN.norm_one, hρ_pos]⟩)
  have hS_inf : S.Infinite := by
    intro hfin; obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
    have hx₀_pos : 0 < N x₀ := hN.pos_of_ne_one hx₀
    have hneF : hfin.toFinset.Nonempty := by
      by_contra hemp
      have hS_emp : S = ∅ := by
        ext a; simpa [Set.Finite.mem_toFinset] using fun ha ↦ hemp ⟨a, hfin.mem_toFinset.2 ha⟩
      have h1 : (1 : G) ∈ ⋃ a ∈ S, HomogeneousGroup.quasiBall N a r := hS_cov ▸ mem_univ 1
      simp [hS_emp] at h1
    let M₀ : ℝ := hfin.toFinset.sup' hneF (fun a ↦ N a)
    let y : G := HomogeneousGroup.dilation ((C₀ * (max M₀ 0 + r) + 1) / N x₀) x₀
    obtain ⟨a, haS, hya⟩ := mem_iUnion₂.mp (show y ∈ _ from hS_cov ▸ mem_univ y)
    have ha_le : N a ≤ M₀ := Finset.le_sup' (f := fun a ↦ N a) (hfin.mem_toFinset.2 haS)
    have hya' : N (a⁻¹ * y) < r := hya
    have hNy_le : N y ≤ C₀ * (max M₀ 0 + r) := calc
      N y = N (a * (a⁻¹ * y)) := by rw [mul_inv_cancel_left]
      _ ≤ C₀ * (N a + N (a⁻¹ * y)) := hC₀ a (a⁻¹ * y)
      _ ≤ C₀ * (max M₀ 0 + r) := mul_le_mul_of_nonneg_left
          (add_le_add (ha_le.trans (le_max_left _ _)) hya'.le) hC₀_pos.le
    have hNy_eq : N y = C₀ * (max M₀ 0 + r) + 1 := by
      dsimp only [y]; rw [hN.norm_dilation (div_pos (by positivity) hx₀_pos),
        div_mul_cancel₀ _ hx₀_pos.ne']
    linarith
  have : Countable S := hS_cnt.to_subtype; have : Infinite S := hS_inf.to_subtype
  obtain ⟨hden⟩ := nonempty_denumerable S
  let x : ℕ → G := fun i ↦ ((Denumerable.eqv S).symm i : G)
  have hx_inj : Injective x := Subtype.val_injective.comp (Denumerable.eqv S).symm.injective
  have hx_mem : ∀ i : ℕ, x i ∈ S := fun i ↦ ((Denumerable.eqv S).symm i).2
  refine ⟨x, ?_, fun {R} hR ↦ ?_⟩
  · ext y; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨a, haS, hya⟩ := mem_iUnion₂.mp (show y ∈ _ from hS_cov ▸ mem_univ y)
    exact ⟨Denumerable.eqv S ⟨a, haS⟩, by simpa [x] using hya⟩
  · let R' : ℝ := C₀ * (R + ρ)
    have hR'_pos : 0 < R' := mul_pos hC₀_pos (add_pos hR hρ_pos)
    have hQ_pos : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos (G := G)
    let M : ℕ := ⌈(R' / ρ) ^ HomogeneousGroup.homDim G⌉₊
    refine ⟨M, fun y ↦ ?_⟩
    have hcard_le : ∀ F : Finset ℕ,
        (∀ i ∈ F, y ∈ HomogeneousGroup.quasiBall N (x i) R) → F.card ≤ M := fun F hF ↦ by
      have hsub : (⋃ i ∈ F, HomogeneousGroup.quasiBall N (x i) ρ) ⊆
          HomogeneousGroup.quasiBall N y R' := fun z hz ↦ by
        obtain ⟨i, hiF, hzi⟩ := mem_iUnion₂.mp hz
        have hyi : N (y⁻¹ * x i) < R := by
          rw [show y⁻¹ * x i = ((x i)⁻¹ * y)⁻¹ by simp, hN.norm_inv]; exact hF i hiF
        rw [HomogeneousGroup.mem_quasiBall_iff]
        calc N (y⁻¹ * z) = N ((y⁻¹ * x i) * ((x i)⁻¹ * z)) := by rw [mul_assoc, mul_inv_cancel_left]
          _ ≤ C₀ * (N (y⁻¹ * x i) + N ((x i)⁻¹ * z)) := hC₀ _ _
          _ < C₀ * (R + ρ) := mul_lt_mul_of_pos_left (add_lt_add hyi hzi) hC₀_pos
      have hdisjF : (F : Set ℕ).PairwiseDisjoint (fun i ↦ HomogeneousGroup.quasiBall N (x i) ρ) :=
        fun i _ j _ hij ↦ hS_disj (hx_mem i) (hx_mem j) (fun h ↦ hij (hx_inj h))
      have hmeas : ∑ i ∈ F, HomogeneousGroup.haarMeasure G (HomogeneousGroup.quasiBall N (x i) ρ) ≤
          HomogeneousGroup.haarMeasure G (HomogeneousGroup.quasiBall N y R') := by
        rw [← measure_biUnion_finset hdisjF
          (fun i _ ↦ HomogeneousGroup.measurableSet_quasiBall N (x i) ρ)]
        exact measure_mono hsub
      let σS : ℝ≥0∞ := HomogeneousGroup.unitSphereMeasure N (HomogeneousGroup.unitSphere N)
      have hσ_pos : 0 < σS := HomogeneousGroup.unitSphereMeasure_pos N
      have hσ_ne_top : σS ≠ ⊤ := measure_ne_top _ _
      simp_rw [HomogeneousGroup.haarMeasure_quasiBall N _ hρ_pos] at hmeas
      rw [HomogeneousGroup.haarMeasure_quasiBall N y hR'_pos, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc] at hmeas
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ_ne_top) hmeas
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg hρ_pos.le _) hQ_pos.le),
        ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg hR'_pos.le _) hQ_pos.le)] at hto
      have hreal := le_of_mul_le_mul_right hto (ENNReal.toReal_pos hσ_pos.ne' hσ_ne_top)
      have hcard_real : (F.card : ℝ) ≤ (R' / ρ) ^ HomogeneousGroup.homDim G := by
        rw [Real.div_rpow hR'_pos.le hρ_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos hρ_pos _)]
        have h2 := mul_le_mul_of_nonneg_right hreal hQ_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hQ_pos.ne', div_mul_cancel₀ _ hQ_pos.ne'] at h2
      exact_mod_cast hcard_real.trans (Nat.le_ceil _)
    refine ⟨?_, hcard_le⟩
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (M + 1)
    have hle := hcard_le F (fun i hi ↦ hFsub hi); omega

end QuasiNormCovering

section IndicatorOverlap

variable {G : Type*} [Group G]

/-- Pointwise `tsum` indicator bound derived from a finite-subset overlap bound on quasi-balls. -/
theorem tsum_indicator_quasiBall_le_of_boundedOverlap (N : G → ℝ) (x : ℕ → G) (R : ℝ) {M : ℕ}
    (hM : ∀ y : G, ∀ F : Finset ℕ,
      (∀ i ∈ F, y ∈ HomogeneousGroup.quasiBall N (x i) R) → F.card ≤ M) (y : G) :
    ∑' i : ℕ, (HomogeneousGroup.quasiBall N (x i) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ≤ M := by
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  classical
  let F := (Finset.range n).filter (fun i ↦ y ∈ HomogeneousGroup.quasiBall N (x i) R)
  have hsum : ∑ i ∈ Finset.range n,
      (HomogeneousGroup.quasiBall N (x i) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) y =
        (F.card : ℝ≥0∞) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hy : y ∈ HomogeneousGroup.quasiBall N (x i) R <;> simp [hy]
  rw [hsum]; exact Nat.cast_le.mpr (hM y F fun i hi ↦ (Finset.mem_filter.mp hi).2)

end IndicatorOverlap

/-! ### 2. Gagliardo Difference Quotient, Energy, Seminorm, and `MemFracSobolev` -/

section GagliardoDefinitions

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- The Gagliardo fractional difference quotient
`(u z.1 - u z.2) / N (z.2⁻¹ * z.1) ^ (homDim G / p + s)`. -/
def gagliardoQuotient (N : G → ℝ) (s p : ℝ) (u : G → ℝ) (z : G × G) : ℝ :=
  (u z.1 - u z.2) / N (z.2⁻¹ * z.1) ^ (HomogeneousGroup.homDim G / p + s)

theorem gagliardoQuotient_def (N : G → ℝ) (s p : ℝ) (u : G → ℝ) (z : G × G) :
    gagliardoQuotient N s p u z =
      (u z.1 - u z.2) / N (z.2⁻¹ * z.1) ^ (HomogeneousGroup.homDim G / p + s) := by rfl

@[simp] theorem gagliardoQuotient_zero (N : G → ℝ) (s p : ℝ) (z : G × G) :
    gagliardoQuotient N s p 0 z = 0 := by simp [gagliardoQuotient_def]

@[simp] theorem gagliardoQuotient_neg (N : G → ℝ) (s p : ℝ) (u : G → ℝ) (z : G × G) :
    gagliardoQuotient N s p (-u) z = -gagliardoQuotient N s p u z := by
  simp only [gagliardoQuotient_def, Pi.neg_apply]; ring

@[simp] theorem gagliardoQuotient_add (N : G → ℝ) (s p : ℝ) (u v : G → ℝ) (z : G × G) :
    gagliardoQuotient N s p (u + v) z =
      gagliardoQuotient N s p u z + gagliardoQuotient N s p v z := by
  simp only [gagliardoQuotient_def, Pi.add_apply]; rw [← add_div]; congr 1; ring

@[simp] theorem gagliardoQuotient_sub (N : G → ℝ) (s p : ℝ) (u v : G → ℝ) (z : G × G) :
    gagliardoQuotient N s p (u - v) z =
      gagliardoQuotient N s p u z - gagliardoQuotient N s p v z := by
  simp only [gagliardoQuotient_def, Pi.sub_apply]; rw [← sub_div]; congr 1; ring

@[simp] theorem gagliardoQuotient_smul (N : G → ℝ) (s p : ℝ) (c : ℝ) (u : G → ℝ) (z : G × G) :
    gagliardoQuotient N s p (c • u) z = c * gagliardoQuotient N s p u z := by
  simp only [gagliardoQuotient_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_assoc]

@[simp] theorem gagliardoQuotient_self (N : G → ℝ) (s p : ℝ) (u : G → ℝ) (x : G) :
    gagliardoQuotient N s p u (x, x) = 0 := by simp [gagliardoQuotient_def]

/-- Functions equal a.e. on `Ω` have a.e. equal Gagliardo quotients on `Ω × Ω`. -/
theorem gagliardoQuotient_congr_ae {N : G → ℝ} {s p : ℝ} {Ω : Set G} {u v : G → ℝ}
    (h : u =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] v) :
    gagliardoQuotient N s p u =ᵐ[((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)] gagliardoQuotient N s p v := by
  let μΩ := (HomogeneousGroup.haarMeasure G).restrict Ω
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μΩ) (ν := μΩ)).ae_eq_comp h,
    (Measure.quasiMeasurePreserving_snd (μ := μΩ) (ν := μΩ)).ae_eq_comp h] with z hz1 hz2
  dsimp only [Function.comp_apply] at hz1 hz2; simp only [gagliardoQuotient_def, hz1, hz2]

/-- Measurability of the Gagliardo quotient on `Ω × Ω`. -/
theorem aemeasurable_gagliardoQuotient {N : G → ℝ} [hN : HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} {Ω : Set G} {u : G → ℝ}
    (hu : AEMeasurable u ((HomogeneousGroup.haarMeasure G).restrict Ω)) :
    AEMeasurable (gagliardoQuotient N s p u)
      (((HomogeneousGroup.haarMeasure G).restrict Ω).prod
        ((HomogeneousGroup.haarMeasure G).restrict Ω)) := by
  let μΩ := (HomogeneousGroup.haarMeasure G).restrict Ω
  exact ((hu.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μΩ) (ν := μΩ))).sub
    (hu.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μΩ) (ν := μΩ)))).div
    ((hN.continuous_norm.comp (continuous_snd.inv.mul continuous_fst)).measurable.pow_const
      _).aemeasurable

/-- The Gagliardo fractional energy on `Ω`. -/
def gagliardoEnergy (N : G → ℝ) (s p : ℝ) (Ω : Set G) (u : G → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ∫⁻ y in Ω,
    ENNReal.ofReal (|u x - u y| ^ p / N (y⁻¹ * x) ^ (HomogeneousGroup.homDim G + p * s))
    ∂HomogeneousGroup.haarMeasure G ∂HomogeneousGroup.haarMeasure G

theorem gagliardoEnergy_def (N : G → ℝ) (s p : ℝ) (Ω : Set G) (u : G → ℝ) :
    gagliardoEnergy N s p Ω u =
      ∫⁻ x in Ω, ∫⁻ y in Ω,
        ENNReal.ofReal (|u x - u y| ^ p / N (y⁻¹ * x) ^ (HomogeneousGroup.homDim G + p * s))
        ∂HomogeneousGroup.haarMeasure G ∂HomogeneousGroup.haarMeasure G := by rfl

/-- For `0 < p` and `AEMeasurable u`, `∫⁻ ‖gagliardoQuotient N s p u‖ₑ ^ p` equals
`gagliardoEnergy N s p Ω u`. -/
theorem lintegral_enorm_rpow_gagliardoQuotient (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hp : 0 < p) (Ω : Set G) {u : G → ℝ}
    (hu : AEMeasurable u ((HomogeneousGroup.haarMeasure G).restrict Ω)) :
    ∫⁻ z : G × G, ‖gagliardoQuotient N s p u z‖ₑ ^ p
        ∂(((HomogeneousGroup.haarMeasure G).restrict Ω).prod
          ((HomogeneousGroup.haarMeasure G).restrict Ω)) =
      gagliardoEnergy N s p Ω u := by
  rw [lintegral_prod _ ((aemeasurable_gagliardoQuotient hu).eNorm.pow_const p), gagliardoEnergy_def]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp [gagliardoQuotient_def, ENNReal.zero_rpow_of_pos hp, Real.zero_rpow hp.ne']
  · have hpos : 0 < N (y⁻¹ * x) := hN.pos_of_ne_one fun h ↦ hxy (inv_mul_eq_one.mp h).symm
    set α : ℝ := HomogeneousGroup.homDim G / p + s
    have hden_pos : 0 < N (y⁻¹ * x) ^ α := Real.rpow_pos_of_pos hpos α
    rw [gagliardoQuotient_def]; dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hden_pos,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (abs_nonneg _) hden_pos.le) hp.le,
      Real.div_rpow (abs_nonneg _) hden_pos.le, ← Real.rpow_mul hpos.le,
      show α * p = HomogeneousGroup.homDim G + p * s by dsimp only [α]; field_simp [hp.ne']]

/-- `gagliardoEnergy` is invariant under a.e. equality on `Ω` (`0 < p`). -/
theorem gagliardoEnergy_congr_ae {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {s p : ℝ}
    (hp : 0 < p) {Ω : Set G} {u v : G → ℝ}
    (hu : AEMeasurable u ((HomogeneousGroup.haarMeasure G).restrict Ω))
    (h : u =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] v) :
    gagliardoEnergy N s p Ω u = gagliardoEnergy N s p Ω v := by
  rw [← lintegral_enorm_rpow_gagliardoQuotient N hp Ω hu,
    ← lintegral_enorm_rpow_gagliardoQuotient N hp Ω (hu.congr h)]
  exact lintegral_congr_ae ((gagliardoQuotient_congr_ae h).mono fun z hz ↦ by dsimp only; rw [hz])

@[simp] theorem gagliardoEnergy_zero (N : G → ℝ) (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set G) :
    gagliardoEnergy N s p Ω 0 = 0 := by simp [gagliardoEnergy_def, Real.zero_rpow hp.ne']

@[simp] theorem gagliardoEnergy_neg (N : G → ℝ) (s p : ℝ) (Ω : Set G) (u : G → ℝ) :
    gagliardoEnergy N s p Ω (-u) = gagliardoEnergy N s p Ω u := by
  simp only [gagliardoEnergy_def, Pi.neg_apply]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  rw [show |-u x - -u y| = |u x - u y| by rw [← abs_neg]; congr 1; ring]

/-- Scaling of `gagliardoEnergy` under scalar multiplication. -/
theorem gagliardoEnergy_smul (N : G → ℝ) (s p : ℝ) (Ω : Set G) (c : ℝ) (u : G → ℝ) :
    gagliardoEnergy N s p Ω (c • u) = ENNReal.ofReal (|c| ^ p) * gagliardoEnergy N s p Ω u := by
  simp only [gagliardoEnergy_def, Pi.smul_apply, smul_eq_mul]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _), mul_div_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg c) p)]

/-- Monotonicity of `gagliardoEnergy` with respect to domain inclusion. -/
theorem gagliardoEnergy_mono (N : G → ℝ) (s p : ℝ) {Ω₁ Ω₂ : Set G} (hΩ : Ω₁ ⊆ Ω₂) (u : G → ℝ) :
    gagliardoEnergy N s p Ω₁ u ≤ gagliardoEnergy N s p Ω₂ u := by
  simp only [gagliardoEnergy_def]
  exact (lintegral_mono' (Measure.restrict_mono hΩ le_rfl) le_rfl).trans
    (lintegral_mono fun _ ↦ lintegral_mono' (Measure.restrict_mono hΩ le_rfl) le_rfl)

/-- The Gagliardo fractional seminorm `[u]_{W^{s,p}(Ω)} = (gagliardoEnergy N s p Ω u).toReal ^ p⁻¹`.
-/
def gagliardoSeminorm (N : G → ℝ) (s p : ℝ) (Ω : Set G) (u : G → ℝ) : ℝ :=
  (gagliardoEnergy N s p Ω u).toReal ^ p⁻¹

theorem gagliardoSeminorm_def (N : G → ℝ) (s p : ℝ) (Ω : Set G) (u : G → ℝ) :
    gagliardoSeminorm N s p Ω u = (gagliardoEnergy N s p Ω u).toReal ^ p⁻¹ := by rfl

theorem gagliardoSeminorm_nonneg (N : G → ℝ) (s p : ℝ) (Ω : Set G) (u : G → ℝ) :
    0 ≤ gagliardoSeminorm N s p Ω u := Real.rpow_nonneg ENNReal.toReal_nonneg _

theorem gagliardoSeminorm_congr_ae {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {s p : ℝ}
    (hp : 0 < p) {Ω : Set G} {u v : G → ℝ}
    (hu : AEMeasurable u ((HomogeneousGroup.haarMeasure G).restrict Ω))
    (h : u =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] v) :
    gagliardoSeminorm N s p Ω u = gagliardoSeminorm N s p Ω v := by
  simp only [gagliardoSeminorm_def, gagliardoEnergy_congr_ae hp hu h]

theorem gagliardoSeminorm_rpow (N : G → ℝ) (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set G) (u : G → ℝ) :
    (gagliardoSeminorm N s p Ω u) ^ p = (gagliardoEnergy N s p Ω u).toReal := by
  rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hp.ne',
    Real.rpow_one]

/-- For `0 < p` and `AEMeasurable u`, `(gagliardoSeminorm N s p Ω u) ^ p` equals the Bochner
integral over `(μ|_Ω) × (μ|_Ω)` of the difference-quotient kernel. -/
theorem gagliardoSeminorm_rpow_eq_integral (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hp : 0 < p) (Ω : Set G) {u : G → ℝ}
    (hu : AEMeasurable u ((HomogeneousGroup.haarMeasure G).restrict Ω)) :
    (gagliardoSeminorm N s p Ω u) ^ p =
      ∫ z : G × G,
        |u z.1 - u z.2| ^ p / N (z.2⁻¹ * z.1) ^ (HomogeneousGroup.homDim G + p * s)
        ∂(((HomogeneousGroup.haarMeasure G).restrict Ω).prod
          ((HomogeneousGroup.haarMeasure G).restrict Ω)) := by
  let μΩ := (HomogeneousGroup.haarMeasure G).restrict Ω
  let f : G × G → ℝ := fun z ↦
    |u z.1 - u z.2| ^ p / N (z.2⁻¹ * z.1) ^ (HomogeneousGroup.homDim G + p * s)
  have hf_meas : AEMeasurable f (μΩ.prod μΩ) :=
    (((hu.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μΩ) (ν := μΩ))).sub
      (hu.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μΩ) (ν := μΩ)))).norm.pow_const
      p).div ((hN.continuous_norm.comp
        (continuous_snd.inv.mul continuous_fst)).measurable.pow_const _).aemeasurable
  have hf_nn : 0 ≤ᵐ[μΩ.prod μΩ] f := Filter.Eventually.of_forall fun z ↦
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hN.nonneg _) _)
  rw [gagliardoSeminorm_rpow N s hp Ω u,
    ← show ∫⁻ z : G × G, ENNReal.ofReal (f z) ∂(μΩ.prod μΩ) = gagliardoEnergy N s p Ω u from by
      rw [lintegral_prod _ hf_meas.ennreal_ofReal, gagliardoEnergy_def],
    integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable]

/-- Membership predicate `u ∈ W^{s,p}(Ω)`: `u ∈ L^p(Ω)` and `gagliardoEnergy N s p Ω u < ⊤`. -/
def MemFracSobolev (N : G → ℝ) (s p : ℝ) (Ω : Set G) (u : G → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict Ω) ∧
    gagliardoEnergy N s p Ω u < ⊤

theorem memFracSobolev_def (N : G → ℝ) (s p : ℝ) (Ω : Set G) (u : G → ℝ) :
    MemFracSobolev N s p Ω u =
      (MemLp u (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict Ω) ∧
        gagliardoEnergy N s p Ω u < ⊤) := by rfl

@[simp] theorem memFracSobolev_iff (N : G → ℝ) (s p : ℝ) (Ω : Set G) (u : G → ℝ) :
    MemFracSobolev N s p Ω u ↔
      MemLp u (ENNReal.ofReal p) ((HomogeneousGroup.haarMeasure G).restrict Ω) ∧
        gagliardoEnergy N s p Ω u < ⊤ := by rfl

theorem MemFracSobolev.congr_ae {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {s p : ℝ} (hp : 0 < p)
    {Ω : Set G} {u v : G → ℝ} (hu : MemFracSobolev N s p Ω u)
    (h : u =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] v) : MemFracSobolev N s p Ω v :=
  ⟨hu.1.ae_eq h, by
    rw [← gagliardoEnergy_congr_ae hp hu.1.aestronglyMeasurable.aemeasurable h]; exact hu.2⟩

theorem memFracSobolev_zero (N : G → ℝ) (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set G) :
    MemFracSobolev N s p Ω 0 :=
  ⟨MemLp.zero, by rw [gagliardoEnergy_zero N s hp Ω]; exact ENNReal.zero_lt_top⟩

theorem MemFracSobolev.neg {N : G → ℝ} {s p : ℝ} {Ω : Set G} {u : G → ℝ}
    (hu : MemFracSobolev N s p Ω u) : MemFracSobolev N s p Ω (-u) :=
  ⟨hu.1.neg, by rw [gagliardoEnergy_neg]; exact hu.2⟩

theorem MemFracSobolev.smul {N : G → ℝ} {s p : ℝ} {Ω : Set G} (c : ℝ) {u : G → ℝ}
    (hu : MemFracSobolev N s p Ω u) : MemFracSobolev N s p Ω (c • u) :=
  ⟨hu.1.const_smul c, by
    rw [gagliardoEnergy_smul N s p Ω c u]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2⟩

/-- Closure of `MemFracSobolev` under addition (`0 < p`). -/
theorem MemFracSobolev.add {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {s p : ℝ} (hp : 0 < p)
    {Ω : Set G} {u v : G → ℝ} (hu : MemFracSobolev N s p Ω u) (hv : MemFracSobolev N s p Ω v) :
    MemFracSobolev N s p Ω (u + v) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  let μΩ := (HomogeneousGroup.haarMeasure G).restrict Ω
  rw [← lintegral_enorm_rpow_gagliardoQuotient N hp Ω
    (hu.1.add hv.1).aestronglyMeasurable.aemeasurable]
  have hbound : ∀ z : G × G,
      ‖gagliardoQuotient N s p (u + v) z‖ₑ ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
        (‖gagliardoQuotient N s p u z‖ₑ ^ p + ‖gagliardoQuotient N s p v z‖ₑ ^ p) := fun z ↦ by
    rw [gagliardoQuotient_add]
    set a := gagliardoQuotient N s p u z; set b := gagliardoQuotient N s p v z
    have hreal : |a + b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := calc
      |a + b| ^ p ≤ (|a| + |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) hp.le
      _ ≤ (2 * max |a| |b|) ^ p := Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (by linarith [le_max_left |a| |b|, le_max_right |a| |b|]) hp.le
      _ = (2 : ℝ) ^ p * (max |a| |b|) ^ p :=
          Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))
      _ ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := mul_le_mul_of_nonneg_left (by
          rcases le_total |a| |b| with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg a) p]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg b) p])
          (Real.rpow_nonneg zero_le_two p)
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hm_u :=
    (aemeasurable_gagliardoQuotient (N := N) (s := s) (p := p)
      hu.1.aestronglyMeasurable.aemeasurable).eNorm.pow_const p
  calc ∫⁻ z : G × G, ‖gagliardoQuotient N s p (u + v) z‖ₑ ^ p ∂(μΩ.prod μΩ)
    _ ≤ ∫⁻ z : G × G, ENNReal.ofReal ((2 : ℝ) ^ p) *
          (‖gagliardoQuotient N s p u z‖ₑ ^ p + ‖gagliardoQuotient N s p v z‖ₑ ^ p)
          ∂(μΩ.prod μΩ) := lintegral_mono hbound
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) * (gagliardoEnergy N s p Ω u + gagliardoEnergy N s p Ω v) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm_u,
          lintegral_enorm_rpow_gagliardoQuotient N hp Ω hu.1.aestronglyMeasurable.aemeasurable,
          lintegral_enorm_rpow_gagliardoQuotient N hp Ω hv.1.aestronglyMeasurable.aemeasurable]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hu.2, hv.2⟩)

theorem MemFracSobolev.sub {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {s p : ℝ} (hp : 0 < p)
    {Ω : Set G} {u v : G → ℝ} (hu : MemFracSobolev N s p Ω u) (hv : MemFracSobolev N s p Ω v) :
    MemFracSobolev N s p Ω (u - v) := by simpa only [sub_eq_add_neg] using hu.add hp hv.neg

theorem MemFracSobolev.mono {N : G → ℝ} {s p : ℝ} {Ω₁ Ω₂ : Set G} (hΩ : Ω₁ ⊆ Ω₂) {u : G → ℝ}
    (hu : MemFracSobolev N s p Ω₂ u) : MemFracSobolev N s p Ω₁ u :=
  ⟨hu.1.mono_measure (Measure.restrict_mono hΩ le_rfl),
    (gagliardoEnergy_mono N s p hΩ u).trans_lt hu.2⟩

end GagliardoDefinitions

/-! ### 3. Banach Space `FracSobolev`, Reflexivity, and Weak Sequential Compactness -/

section BanachSpace

/-- The ambient `ℓᵖ`-product jet space `WithLp p (Lᵖ(Ω) × Lᵖ(Ω × Ω))`. -/
abbrev FracSobolevJetLp (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (Ω : Set G) (p : ℝ≥0∞) :=
  WithLp p (Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict Ω) ×
    Lp ℝ p (((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)))

section ClosednessHelpers

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private abbrev μR (Ω : Set G) : Measure G := (HomogeneousGroup.haarMeasure G).restrict Ω

private def diagSet (G : Type*) : Set (G × G) := {z : G × G | z.1 = z.2}

private def annulusSet (N : G → ℝ) (k : ℕ) : Set (G × G) :=
  {z : G × G | (1 : ℝ) / ((k : ℝ) + 1) ≤ N (z.2⁻¹ * z.1) ∧
    N z.1 ≤ (k : ℝ) + 1 ∧ N z.2 ≤ (k : ℝ) + 1}

private theorem diagSet_union_iUnion_annulusSet (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N] :
    diagSet G ∪ ⋃ k : ℕ, annulusSet N k = Set.univ := by
  ext z; simp only [mem_union, mem_iUnion, mem_univ, iff_true]
  by_cases hz : z.1 = z.2
  · exact Or.inl hz
  · right
    have hpos : 0 < N (z.2⁻¹ * z.1) := hN.pos_of_ne_one fun h ↦ hz (inv_mul_eq_one.mp h).symm
    obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / N (z.2⁻¹ * z.1)) (max (N z.1) (N z.2)))
    have hk1 : max (1 / N (z.2⁻¹ * z.1)) (max (N z.1) (N z.2)) ≤ (k : ℝ) + 1 := by linarith
    exact ⟨k, (one_div_le (by positivity) hpos).2 ((le_max_left _ _).trans hk1),
      ((le_max_left _ _).trans (le_max_right _ _)).trans hk1,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hk1⟩

private theorem measurableSet_diagSet : MeasurableSet (diagSet G) :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet

private theorem measurableSet_annulusSet (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N] (k : ℕ) :
    MeasurableSet (annulusSet N k) :=
  ((isClosed_le continuous_const
      (hN.continuous_norm.comp (continuous_snd.inv.mul continuous_fst))).inter
    ((isClosed_le (hN.continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (hN.continuous_norm.comp continuous_snd) continuous_const))).measurableSet

private abbrev diagRestrMap (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    FracSobolevJetLp G Ω p →L[ℝ] Lp ℝ p (((μR Ω).prod (μR Ω)).restrict (diagSet G)) :=
  (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_le_self)).comp (WithLp.sndL p ℝ _ _)

private theorem diagRestrMap_eq_zero_iff (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : FracSobolevJetLp G Ω p) :
    diagRestrMap Ω p J = 0 ↔ J.snd =ᵐ[((μR Ω).prod (μR Ω)).restrict (diagSet G)] 0 := by
  have hcoe := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_le_self (μ := (μR Ω).prod (μR Ω)) (s := diagSet G)) J.snd
  refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext (hcoe.trans (h.trans (Lp.coeFn_zero ℝ p _).symm))⟩
  have h' : Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp)
      (by simpa only [one_smul] using
        Measure.restrict_le_self (μ := (μR Ω).prod (μR Ω)) (s := diagSet G)) J.snd = 0 := h
  exact hcoe.symm.trans (by rw [h']; exact Lp.coeFn_zero ℝ p _)

private theorem annulus_map_fst_le (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] (Ω : Set G)
    (k : ℕ) :
    (((μR Ω).prod (μR Ω)).restrict (annulusSet N k)).map Prod.fst ≤
      μR Ω {x : G | N x ≤ (k : ℝ) + 1} • μR Ω := by
  rw [Measure.le_iff]; intro S hS
  rw [Measure.map_apply measurable_fst hS,
    Measure.restrict_apply' (measurableSet_annulusSet N k), smul_apply, smul_eq_mul]
  let B : Set G := {x : G | N x ≤ (k : ℝ) + 1}
  calc ((μR Ω).prod (μR Ω)) (Prod.fst ⁻¹' S ∩ annulusSet N k)
      ≤ ((μR Ω).prod (μR Ω)) ((S ∩ B) ×ˢ B) :=
        measure_mono fun ⟨_, _⟩ ⟨h1, _, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩
    _ = μR Ω (S ∩ B) * μR Ω B := Measure.prod_prod _ _
    _ ≤ μR Ω S * μR Ω B := mul_le_mul_of_nonneg_right (measure_mono inter_subset_left) zero_le
    _ = μR Ω B * μR Ω S := mul_comm _ _

private theorem annulus_map_snd_le (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] (Ω : Set G)
    (k : ℕ) :
    (((μR Ω).prod (μR Ω)).restrict (annulusSet N k)).map Prod.snd ≤
      μR Ω {x : G | N x ≤ (k : ℝ) + 1} • μR Ω := by
  rw [Measure.le_iff]; intro S hS
  rw [Measure.map_apply measurable_snd hS,
    Measure.restrict_apply' (measurableSet_annulusSet N k), smul_apply, smul_eq_mul]
  let B : Set G := {x : G | N x ≤ (k : ℝ) + 1}
  calc ((μR Ω).prod (μR Ω)) (Prod.snd ⁻¹' S ∩ annulusSet N k)
      ≤ ((μR Ω).prod (μR Ω)) (B ×ˢ (S ∩ B)) :=
        measure_mono fun ⟨_, _⟩ ⟨h1, _, h2, h3⟩ ↦ ⟨h2, ⟨h1, h3⟩⟩
    _ = μR Ω B * μR Ω (S ∩ B) := Measure.prod_prod _ _
    _ ≤ μR Ω B * μR Ω S := mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) zero_le

private theorem restrict_closedQuasiBall_ne_top (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    (Ω : Set G) (r : ℝ) : μR Ω {x : G | N x ≤ r} ≠ ∞ :=
  ((Measure.restrict_le_self _).trans_lt (hN.isCompact_closedBall r).measure_lt_top).ne

private def annulusWeightFun (N : G → ℝ) (p : ℝ≥0∞) (s : ℝ) (k : ℕ) : G × G → ℝ :=
  (annulusSet N k).indicator
    (fun z : G × G ↦ (N (z.2⁻¹ * z.1) ^ (HomogeneousGroup.homDim G / p.toReal + s))⁻¹)

private theorem memLp_annulusWeightFun (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    (Ω : Set G) (p : ℝ≥0∞) (s : ℝ) (k : ℕ) :
    MemLp (annulusWeightFun N p s k) ∞ (((μR Ω).prod (μR Ω)).restrict (annulusSet N k)) := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := hN.exists_quasiTriangleConst
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀1
  set α : ℝ := HomogeneousGroup.homDim G / p.toReal + s
  set M : ℝ := max ((1 / ((k : ℝ) + 1)) ^ (-α)) ((2 * C₀ * ((k : ℝ) + 1)) ^ (-α))
  refine memLp_top_of_bound
    ((((hN.continuous_norm.comp
      (continuous_snd.inv.mul continuous_fst)).measurable.pow_const α).inv).indicator
      (measurableSet_annulusSet N k)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [annulusWeightFun]
  by_cases hz : z ∈ annulusSet N k
  · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      (Real.rpow_nonneg (hN.nonneg _) _)), ← Real.rpow_neg (hN.nonneg _)]
    have hhi : N (z.2⁻¹ * z.1) ≤ 2 * C₀ * ((k : ℝ) + 1) := calc
      N (z.2⁻¹ * z.1) ≤ C₀ * (N z.2⁻¹ + N z.1) := hC₀ z.2⁻¹ z.1
      _ = C₀ * (N z.2 + N z.1) := by rw [hN.norm_inv]
      _ ≤ C₀ * (((k : ℝ) + 1) + ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hz.2.2 hz.2.1) hC₀_pos.le
      _ = 2 * C₀ * ((k : ℝ) + 1) := by ring
    rcases le_total (-α) 0 with hneg | hpos
    · exact (Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr (by positivity)) hz.1 hneg).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow (hN.nonneg _) hhi hpos).trans (le_max_right _ _)
  · rw [indicator_of_notMem hz, norm_zero]
    exact (Real.rpow_nonneg (by positivity) _).trans (le_max_right _ _)

private def annulusWeightLp (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] (Ω : Set G) (p : ℝ≥0∞)
    (s : ℝ) (k : ℕ) : Lp ℝ ∞ (((μR Ω).prod (μR Ω)).restrict (annulusSet N k)) :=
  (memLp_annulusWeightFun N Ω p s k).toLp (annulusWeightFun N p s k)

private theorem annulusWeightLp_ae (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] (Ω : Set G)
    (p : ℝ≥0∞) (s : ℝ) (k : ℕ) :
    (annulusWeightLp N Ω p s k : G × G → ℝ) =ᵐ[((μR Ω).prod (μR Ω)).restrict (annulusSet N k)]
      fun z : G × G ↦ (N (z.2⁻¹ * z.1) ^ (HomogeneousGroup.homDim G / p.toReal + s))⁻¹ := by
  filter_upwards [MemLp.coeFn_toLp (memLp_annulusWeightFun N Ω p s k),
    ae_restrict_mem (measurableSet_annulusSet N k)] with z hz1 hzA
  rw [annulusWeightLp, hz1, annulusWeightFun, indicator_of_mem hzA]

private abbrev annulusRestrMap (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] (Ω : Set G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (s : ℝ) (k : ℕ) :
    FracSobolevJetLp G Ω p →L[ℝ] Lp ℝ p (((μR Ω).prod (μR Ω)).restrict (annulusSet N k)) :=
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_le_self)).comp (WithLp.sndL p ℝ _ _) -
  ((ContinuousLinearMap.mul ℝ ℝ).holderL _ ∞ p p (annulusWeightLp N Ω p s k)).comp
    ((Lp.compOfMapLeSmul ℝ measurable_fst (restrict_closedQuasiBall_ne_top N Ω _)
        (annulus_map_fst_le N Ω k) -
      Lp.compOfMapLeSmul ℝ measurable_snd (restrict_closedQuasiBall_ne_top N Ω _)
        (annulus_map_snd_le N Ω k)).comp (WithLp.fstL p ℝ _ _))

private theorem annulusRestrMap_eq_zero_iff (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (k : ℕ) (J : FracSobolevJetLp G Ω p) :
    annulusRestrMap N Ω p s k J = 0 ↔
      J.snd =ᵐ[((μR Ω).prod (μR Ω)).restrict (annulusSet N k)]
        gagliardoQuotient N s p.toReal J.fst := by
  let νk := ((μR Ω).prod (μR Ω)).restrict (annulusSet N k)
  have hle_νk : νk ≤ (1 : ℝ≥0∞) • ((μR Ω).prod (μR Ω)) := by
    simpa only [one_smul] using Measure.restrict_le_self
  let F1 := Lp.compOfMapLeSmul (E := ℝ) (p := p) ℝ measurable_fst
    (restrict_closedQuasiBall_ne_top N Ω _) (annulus_map_fst_le N Ω k) J.fst
  let F2 := Lp.compOfMapLeSmul (E := ℝ) (p := p) ℝ measurable_snd
    (restrict_closedQuasiBall_ne_top N Ω _) (annulus_map_snd_le N Ω k) J.fst
  have hae : (annulusRestrMap N Ω p s k J : G × G → ℝ) =ᵐ[νk]
      fun z ↦ J.snd z - gagliardoQuotient N s p.toReal J.fst z := by
    filter_upwards [Lp.coeFn_sub (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hle_νk J.snd)
        ((ContinuousLinearMap.mul ℝ ℝ).holder p (annulusWeightLp N Ω p s k) (F1 - F2)),
      Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) (by simp) hle_νk J.snd,
      (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p) (annulusWeightLp N Ω p s k) (F1 - F2),
      Lp.coeFn_sub F1 F2,
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) measurable_fst
        (restrict_closedQuasiBall_ne_top N Ω _) (annulus_map_fst_le N Ω k) J.fst,
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) measurable_snd
        (restrict_closedQuasiBall_ne_top N Ω _) (annulus_map_snd_le N Ω k) J.fst,
      annulusWeightLp_ae N Ω p s k] with z hz1 hz2 hz3 hz4 hz5 hz6 hzw
    change (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hle_νk J.snd -
      (ContinuousLinearMap.mul ℝ ℝ).holder p (annulusWeightLp N Ω p s k) (F1 - F2)) z = _
    rw [hz1, Pi.sub_apply, hz2, hz3, ContinuousLinearMap.mul_apply', hz4, Pi.sub_apply]
    change _ - _ * (F1 z - F2 z) = _
    rw [hz5, hz6, hzw, Function.comp_apply, Function.comp_apply, gagliardoQuotient_def]; ring
  constructor
  · intro h
    filter_upwards [hae, (by simpa only [h] using Lp.coeFn_zero ℝ p νk :
      (annulusRestrMap N Ω p s k J : G × G → ℝ) =ᵐ[νk] 0)] with z hza hz0
    rw [hz0, Pi.zero_apply] at hza; exact sub_eq_zero.mp hza.symm
  · intro h
    refine Lp.ext ((hae.trans ?_).trans (Lp.coeFn_zero ℝ p νk).symm)
    filter_upwards [h] with z hz; simp [hz]

end ClosednessHelpers

section SubmoduleAndSpace

/-- The closed submodule of fractional Sobolev jets `(u, D)` with `D = gagliardoQuotient u` a.e. -/
def fracSobolevSubmodule (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞)
    (s : ℝ) : Submodule ℝ (FracSobolevJetLp G Ω p) where
  carrier := {J | J.snd =ᵐ[((HomogeneousGroup.haarMeasure G).restrict Ω).prod
    ((HomogeneousGroup.haarMeasure G).restrict Ω)] gagliardoQuotient N s p.toReal J.fst}
  zero_mem' := by
    let μΩ := (HomogeneousGroup.haarMeasure G).restrict Ω
    filter_upwards [Lp.coeFn_zero ℝ p (μΩ.prod μΩ),
      gagliardoQuotient_congr_ae (N := N) (s := s) (p := p.toReal) (Lp.coeFn_zero ℝ p μΩ)]
      with z hz2 hqz
    simp only [WithLp.zero_snd, WithLp.zero_fst] at hqz ⊢
    rw [hz2, Pi.zero_apply, ← gagliardoQuotient_zero N s p.toReal z, ← hqz]
  add_mem' {J K} hJ hK := by
    filter_upwards [Lp.coeFn_add J.snd K.snd, hJ, hK,
      gagliardoQuotient_congr_ae (N := N) (s := s) (p := p.toReal) (Lp.coeFn_add J.fst K.fst)]
      with z hz2 hzJ hzK hqz
    simp only [WithLp.add_snd, WithLp.add_fst] at hqz ⊢
    rw [hz2, Pi.add_apply, hzJ, hzK, ← gagliardoQuotient_add, ← hqz]
  smul_mem' c {J} hJ := by
    filter_upwards [Lp.coeFn_smul c J.snd, hJ,
      gagliardoQuotient_congr_ae (N := N) (s := s) (p := p.toReal) (Lp.coeFn_smul c J.fst)]
      with z hz2 hzJ hqz
    simp only [WithLp.smul_snd, WithLp.smul_fst] at hqz ⊢
    rw [hz2, Pi.smul_apply, smul_eq_mul, hzJ, ← gagliardoQuotient_smul, ← hqz]

theorem mem_fracSobolevSubmodule_iff {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞}
    {s : ℝ} (J : FracSobolevJetLp G Ω p) :
    J ∈ fracSobolevSubmodule G N Ω p s ↔
      J.snd =ᵐ[((HomogeneousGroup.haarMeasure G).restrict Ω).prod
        ((HomogeneousGroup.haarMeasure G).restrict Ω)] gagliardoQuotient N s p.toReal J.fst := by
  rfl

/-- `PaperLib.CarnotGroup.fracSobolevSubmodule G N Ω p s` is closed in `FracSobolevJetLp G Ω p`. -/
theorem isClosed_fracSobolevSubmodule (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (N : G → ℝ)
    [HomogeneousGroup.IsQuasiNorm N] (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) :
    IsClosed (fracSobolevSubmodule G N Ω p s : Set (FracSobolevJetLp G Ω p)) := by
  let ν := (μR Ω).prod (μR Ω)
  have hset : (fracSobolevSubmodule G N Ω p s : Set (FracSobolevJetLp G Ω p)) =
      (diagRestrMap Ω p ⁻¹' {0}) ∩ ⋂ k : ℕ, (annulusRestrMap N Ω p s k ⁻¹' {0}) := by
    ext J
    simp only [SetLike.mem_coe, mem_fracSobolevSubmodule_iff, mem_inter_iff, mem_preimage,
      mem_singleton_iff, mem_iInter, diagRestrMap_eq_zero_iff, annulusRestrMap_eq_zero_iff]
    constructor
    · intro hJ
      refine ⟨?_, fun k ↦ hJ.filter_mono (ae_mono Measure.restrict_le_self)⟩
      filter_upwards [hJ.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_diagSet] with z hz hzd
      rw [hz, gagliardoQuotient_def]; change z.1 = z.2 at hzd; simp [hzd]
    · rintro ⟨hdiag, hann⟩
      rw [Filter.EventuallyEq, ae_iff]
      let S : Set (G × G) := {z : G × G | J.snd z ≠ gagliardoQuotient N s p.toReal J.fst z}
      change ν S = 0
      have hS_diag : ν (S ∩ diagSet G) = 0 := by
        have hsub : S ∩ diagSet G ⊆ {z : G × G | J.snd z ≠ 0} ∩ diagSet G := fun z ⟨hzS, hzd⟩ ↦ by
          refine ⟨?_, hzd⟩
          change z.1 = z.2 at hzd
          simpa [S, gagliardoQuotient_def, hzd] using hzS
        refine measure_mono_null hsub ?_
        rw [← Measure.restrict_apply' measurableSet_diagSet]
        exact ae_iff.1 hdiag
      have hS_ann : ∀ k : ℕ, ν (S ∩ annulusSet N k) = 0 := fun k ↦ by
        rw [← Measure.restrict_apply' (measurableSet_annulusSet N k)]; exact ae_iff.1 (hann k)
      have hcov : S ⊆ (S ∩ diagSet G) ∪ ⋃ k : ℕ, (S ∩ annulusSet N k) := fun z hz ↦ by
        rcases (show z ∈ diagSet G ∪ ⋃ k : ℕ, annulusSet N k by
          rw [diagSet_union_iUnion_annulusSet N]; exact mem_univ z) with hzd | hzk
        · exact Or.inl ⟨hz, hzd⟩
        · obtain ⟨k, hzk⟩ := mem_iUnion.1 hzk; exact Or.inr (mem_iUnion.2 ⟨k, hz, hzk⟩)
      exact measure_mono_null hcov (measure_union_null hS_diag (measure_iUnion_null hS_ann))
  rw [hset]
  exact (isClosed_singleton.preimage (diagRestrMap Ω p).continuous).inter
    (isClosed_iInter fun k ↦ isClosed_singleton.preimage (annulusRestrMap N Ω p s k).continuous)

/-- The fractional Sobolev Banach space `W^{s,p}(Ω)` on a Carnot group `G`. -/
def FracSobolev (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞)
    (s : ℝ) : Type _ :=
  fracSobolevSubmodule G N Ω p s

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

instance FracSobolev.instNormedAddCommGroup (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : ℝ) : NormedAddCommGroup (FracSobolev G N Ω p s) :=
  inferInstanceAs (NormedAddCommGroup (fracSobolevSubmodule G N Ω p s))

instance FracSobolev.instNormedSpace (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) :
    NormedSpace ℝ (FracSobolev G N Ω p s) :=
  inferInstanceAs (NormedSpace ℝ (fracSobolevSubmodule G N Ω p s))

instance FracSobolev.instCompleteSpace (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] (Ω : Set G)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) : CompleteSpace (FracSobolev G N Ω p s) :=
  (isClosed_fracSobolevSubmodule G N Ω p s).completeSpace_coe

/-- Continuous linear projection `FracSobolev G N Ω p s →L[ℝ] Lᵖ(Ω)`. -/
def FracSobolev.toLpL {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} :
    FracSobolev G N Ω p s →L[ℝ] Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict Ω) :=
  (WithLp.fstL p ℝ _ _).comp (fracSobolevSubmodule G N Ω p s).subtypeL

/-- The underlying `Lᵖ(Ω)` class of `u : FracSobolev G N Ω p s`. -/
def FracSobolev.toLp {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : FracSobolev G N Ω p s) : Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict Ω) :=
  FracSobolev.toLpL u

@[simp] theorem FracSobolev.toLpL_apply {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : FracSobolev G N Ω p s) : FracSobolev.toLpL u = u.toLp := by rfl

/-- Continuous linear projection `FracSobolev G N Ω p s →L[ℝ] Lᵖ(Ω × Ω)`. -/
def FracSobolev.diffQuotL {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} :
    FracSobolev G N Ω p s →L[ℝ]
      Lp ℝ p (((HomogeneousGroup.haarMeasure G).restrict Ω).prod
        ((HomogeneousGroup.haarMeasure G).restrict Ω)) :=
  (WithLp.sndL p ℝ _ _).comp (fracSobolevSubmodule G N Ω p s).subtypeL

/-- The Gagliardo difference-quotient component of `u : FracSobolev G N Ω p s`. -/
def FracSobolev.diffQuot {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : FracSobolev G N Ω p s) :
    Lp ℝ p (((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)) :=
  FracSobolev.diffQuotL u

@[simp] theorem FracSobolev.diffQuotL_apply {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (u : FracSobolev G N Ω p s) : FracSobolev.diffQuotL u = u.diffQuot := by rfl

/-- Construct an element of `FracSobolev G N Ω p s` from its `Lᵖ(Ω)` class and quotient. -/
def FracSobolev.mk {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} {s : ℝ}
    (u : Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict Ω))
    (D : Lp ℝ p (((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)))
    (h : D =ᵐ[((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)] gagliardoQuotient N s p.toReal u) :
    FracSobolev G N Ω p s := ⟨WithLp.toLp p (u, D), h⟩

@[simp] theorem FracSobolev.toLp_mk {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict Ω))
    (D : Lp ℝ p (((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)))
    (h : D =ᵐ[((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)] gagliardoQuotient N s p.toReal u) :
    (FracSobolev.mk u D h).toLp = u := by rfl

@[simp] theorem FracSobolev.diffQuot_mk {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : Lp ℝ p ((HomogeneousGroup.haarMeasure G).restrict Ω))
    (D : Lp ℝ p (((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)))
    (h : D =ᵐ[((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)] gagliardoQuotient N s p.toReal u) :
    (FracSobolev.mk u D h).diffQuot = D := by rfl

theorem FracSobolev.diffQuot_ae_eq {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : FracSobolev G N Ω p s) :
    u.diffQuot =ᵐ[((HomogeneousGroup.haarMeasure G).restrict Ω).prod
      ((HomogeneousGroup.haarMeasure G).restrict Ω)] gagliardoQuotient N s p.toReal u.toLp :=
  (mem_fracSobolevSubmodule_iff u.1).1 u.2

@[ext] theorem FracSobolev.ext {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    {u v : FracSobolev G N Ω p s} (h : u.toLp = v.toLp) : u = v := by
  refine Subtype.ext ((WithLp.ext_iff p).2 (Prod.ext h ?_))
  refine Lp.ext (u.diffQuot_ae_eq.trans ?_)
  have hq : gagliardoQuotient N s p.toReal u.toLp =
      gagliardoQuotient N s p.toReal v.toLp := by rw [h]
  exact hq ▸ v.diffQuot_ae_eq.symm

@[simp] theorem FracSobolev.toLp_zero {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} :
    (0 : FracSobolev G N Ω p s).toLp = 0 := map_zero FracSobolev.toLpL

@[simp] theorem FracSobolev.toLp_neg {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : FracSobolev G N Ω p s) : (-u).toLp = -u.toLp := map_neg FracSobolev.toLpL u

@[simp] theorem FracSobolev.toLp_add {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u v : FracSobolev G N Ω p s) : (u + v).toLp = u.toLp + v.toLp := map_add FracSobolev.toLpL u v

@[simp] theorem FracSobolev.toLp_sub {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u v : FracSobolev G N Ω p s) : (u - v).toLp = u.toLp - v.toLp := map_sub FracSobolev.toLpL u v

@[simp] theorem FracSobolev.toLp_smul {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (c : ℝ) (u : FracSobolev G N Ω p s) : (c • u).toLp = c • u.toLp :=
  map_smul FracSobolev.toLpL c u

@[simp] theorem FracSobolev.diffQuot_zero {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} : (0 : FracSobolev G N Ω p s).diffQuot = 0 := map_zero FracSobolev.diffQuotL

@[simp] theorem FracSobolev.diffQuot_neg {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (u : FracSobolev G N Ω p s) : (-u).diffQuot = -u.diffQuot :=
  map_neg FracSobolev.diffQuotL u

@[simp] theorem FracSobolev.diffQuot_add {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (u v : FracSobolev G N Ω p s) : (u + v).diffQuot = u.diffQuot + v.diffQuot :=
  map_add FracSobolev.diffQuotL u v

@[simp] theorem FracSobolev.diffQuot_sub {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (u v : FracSobolev G N Ω p s) : (u - v).diffQuot = u.diffQuot - v.diffQuot :=
  map_sub FracSobolev.diffQuotL u v

@[simp] theorem FracSobolev.diffQuot_smul {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (c : ℝ) (u : FracSobolev G N Ω p s) : (c • u).diffQuot = c • u.diffQuot :=
  map_smul FracSobolev.diffQuotL c u

theorem FracSobolev.norm_toLp_le {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : FracSobolev G N Ω p s) : ‖u.toLp‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u.1

theorem FracSobolev.norm_diffQuot_le {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : FracSobolev G N Ω p s) : ‖u.diffQuot‖ ≤ ‖u‖ := WithLp.norm_snd_le _ u.1

/-- The norm on `FracSobolev G N Ω p s` equals the `ℓᵖ`-product norm of `(u.toLp, u.diffQuot)`. -/
theorem FracSobolev.norm_eq_withLp_prod_norm {N : G → ℝ} {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} (u : FracSobolev G N Ω p s) :
    ‖u‖ = ‖WithLp.toLp p (u.toLp, u.diffQuot)‖ := by rfl

/-- For `1 ≤ p < ∞`, `‖u.diffQuot‖` equals `gagliardoSeminorm N s p.toReal Ω u.toLp`. -/
theorem FracSobolev.norm_diffQuot_eq_gagliardoSeminorm {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N]
    {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (u : FracSobolev G N Ω p s) :
    ‖u.diffQuot‖ = gagliardoSeminorm N s p.toReal Ω u.toLp := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hcongr :
      ∫⁻ z : G × G, ‖(u.diffQuot : G × G → ℝ) z‖ₑ ^ p.toReal ∂((μR Ω).prod (μR Ω)) =
        ∫⁻ z : G × G, ‖gagliardoQuotient N s p.toReal u.toLp z‖ₑ ^ p.toReal ∂((μR Ω).prod (μR Ω)) :=
    lintegral_congr_ae (u.diffQuot_ae_eq.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable _),
    ← ENNReal.toReal_rpow, gagliardoSeminorm_def, one_div]
  change (∫⁻ z : G × G, ‖(u.diffQuot : G × G → ℝ) z‖ₑ ^ p.toReal ∂((μR Ω).prod (μR Ω))).toReal ^
      p.toReal⁻¹ = _
  rw [hcongr,
    lintegral_enorm_rpow_gagliardoQuotient N hpr Ω (Lp.aestronglyMeasurable _).aemeasurable]

/-- For `1 ≤ p < ∞`, `‖u‖ ^ p.toReal = ‖u.toLp‖ ^ p.toReal + [u.toLp]^p`. -/
theorem FracSobolev.norm_rpow_eq_add {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (u : FracSobolev G N Ω p s) :
    ‖u‖ ^ p.toReal =
      ‖u.toLp‖ ^ p.toReal + (gagliardoSeminorm N s p.toReal Ω u.toLp) ^ p.toReal := by
  have hpr : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp
  have hnorm : ‖u‖ = (‖u.toLp‖ ^ p.toReal + ‖u.diffQuot‖ ^ p.toReal) ^ (1 / p.toReal) := by
    change ‖u.1‖ = _; exact WithLp.prod_norm_eq_add hpr u.1
  have hnn : 0 ≤ ‖u.toLp‖ ^ p.toReal + ‖u.diffQuot‖ ^ p.toReal :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [hnorm, ← Real.rpow_mul hnn, one_div_mul_cancel hpr.ne', Real.rpow_one,
    FracSobolev.norm_diffQuot_eq_gagliardoSeminorm hp u]

/-- For `1 ≤ p < ∞`, `‖u.toLp‖ ^ p.toReal` equals `∫ x in Ω, |u.toLp x| ^ p.toReal ∂μ`. -/
theorem FracSobolev.norm_toLp_rpow_eq_integral {N : G → ℝ} {Ω : Set G}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (u : FracSobolev G N Ω p s) :
    ‖u.toLp‖ ^ p.toReal = ∫ x in Ω, |u.toLp x| ^ p.toReal ∂HomogeneousGroup.haarMeasure G := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable u.toLp),
    ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hpr.ne',
    Real.rpow_one, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      ((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const p.toReal).aestronglyMeasurable]
  congr 1; exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpr.le]

/-- Every element `u : FracSobolev G N Ω p s` (`1 ≤ p < ∞`) satisfies `MemFracSobolev` on `Ω`. -/
theorem FracSobolev.memFracSobolev_toLp {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (u : FracSobolev G N Ω p s) :
    MemFracSobolev N s p.toReal Ω u.toLp := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine ⟨by rw [ENNReal.ofReal_toReal hp]; exact Lp.memLp u.toLp, ?_⟩
  have hcongr :
      ∫⁻ z : G × G, ‖gagliardoQuotient N s p.toReal u.toLp z‖ₑ ^ p.toReal ∂((μR Ω).prod (μR Ω)) =
        ∫⁻ z : G × G, ‖(u.diffQuot : G × G → ℝ) z‖ₑ ^ p.toReal ∂((μR Ω).prod (μR Ω)) :=
    lintegral_congr_ae (u.diffQuot_ae_eq.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [← lintegral_enorm_rpow_gagliardoQuotient N hpr Ω (Lp.aestronglyMeasurable _).aemeasurable]
  change ∫⁻ z : G × G, ‖gagliardoQuotient N s p.toReal u.toLp z‖ₑ ^ p.toReal ∂((μR Ω).prod (μR Ω)) <
    ⊤
  rw [hcongr]
  have hv := (Lp.memLp u.diffQuot).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable _)] at hv
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpr)] at hv; exact lt_irrefl ⊤ hv

/-- For `1 ≤ p < ∞`, `‖u‖ ^ p.toReal` equals the `Lᵖ(Ω)` integral plus the Gagliardo double
integral. -/
theorem FracSobolev.norm_rpow_eq_integral_add_integral {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N]
    {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (u : FracSobolev G N Ω p s) :
    ‖u‖ ^ p.toReal =
      (∫ x in Ω, |u.toLp x| ^ p.toReal ∂HomogeneousGroup.haarMeasure G) +
        ∫ z : G × G,
          |u.toLp z.1 - u.toLp z.2| ^ p.toReal /
            N (z.2⁻¹ * z.1) ^ (HomogeneousGroup.homDim G + p.toReal * s)
          ∂(((HomogeneousGroup.haarMeasure G).restrict Ω).prod
            ((HomogeneousGroup.haarMeasure G).restrict Ω)) := by
  have hpr : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp
  rw [FracSobolev.norm_rpow_eq_add hp u, FracSobolev.norm_toLp_rpow_eq_integral hp u,
    gagliardoSeminorm_rpow_eq_integral N hpr Ω (Lp.aestronglyMeasurable _).aemeasurable]

/-- Construct an element of `FracSobolev G N Ω p s` from `MemFracSobolev`. -/
def FracSobolev.ofMemFracSobolev {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} {u : G → ℝ}
    (hu : MemFracSobolev N s p.toReal Ω u) : FracSobolev G N Ω p s :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hu_lp : MemLp u p (μR Ω) := by rw [← ENNReal.ofReal_toReal hp]; exact hu.1
  have hq_meas : AEStronglyMeasurable (gagliardoQuotient N s p.toReal u) ((μR Ω).prod (μR Ω)) :=
    (aemeasurable_gagliardoQuotient hu_lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hq_lp : MemLp (gagliardoQuotient N s p.toReal u) p ((μR Ω).prod (μR Ω)) := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hq_meas,
      lintegral_enorm_rpow_gagliardoQuotient N hpr Ω hu_lp.aestronglyMeasurable.aemeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hpr).le hu.2.ne
  FracSobolev.mk (hu_lp.toLp u) (hq_lp.toLp (gagliardoQuotient N s p.toReal u))
    (hq_lp.coeFn_toLp.trans (gagliardoQuotient_congr_ae hu_lp.coeFn_toLp.symm))

@[simp] theorem FracSobolev.toLp_ofMemFracSobolev_ae {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N]
    {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} {u : G → ℝ}
    (hu : MemFracSobolev N s p.toReal Ω u) :
    (FracSobolev.ofMemFracSobolev hp hu).toLp =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω]
      u := by
  rw [FracSobolev.ofMemFracSobolev, FracSobolev.toLp_mk]; exact MemLp.coeFn_toLp _

@[simp] theorem FracSobolev.ofMemFracSobolev_memFracSobolev_toLp {N : G → ℝ}
    [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    (u : FracSobolev G N Ω p s) :
    FracSobolev.ofMemFracSobolev hp (FracSobolev.memFracSobolev_toLp hp u) = u :=
  FracSobolev.ext (Lp.ext (FracSobolev.toLp_ofMemFracSobolev_ae hp _))

theorem FracSobolev.ofMemFracSobolev_congr_ae {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N]
    {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} {u v : G → ℝ}
    (hu : MemFracSobolev N s p.toReal Ω u) (hv : MemFracSobolev N s p.toReal Ω v)
    (h : u =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] v) :
    FracSobolev.ofMemFracSobolev hp hu = FracSobolev.ofMemFracSobolev hp hv :=
  FracSobolev.ext (Lp.ext (((FracSobolev.toLp_ofMemFracSobolev_ae hp hu).trans h).trans
    (FracSobolev.toLp_ofMemFracSobolev_ae hp hv).symm))

theorem memFracSobolev_iff_exists {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (u : G → ℝ) :
    MemFracSobolev N s p.toReal Ω u ↔
      ∃ v : FracSobolev G N Ω p s, v.toLp =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] u := by
  have hpr : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp
  exact ⟨fun hu ↦ ⟨FracSobolev.ofMemFracSobolev hp hu, FracSobolev.toLp_ofMemFracSobolev_ae hp hu⟩,
    fun ⟨v, hv⟩ ↦ (FracSobolev.memFracSobolev_toLp hp v).congr_ae hpr hv⟩

end SubmoduleAndSpace

section ReflexivityAndWeakCompactness

private theorem prod_surjective_inclusionInDoubleDual {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (hY : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y)) :
    Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (X × Y)) := by
  intro Φ
  obtain ⟨x, hx⟩ := hX (Φ.comp ((ContinuousLinearMap.fst 𝕜 X Y).precomp 𝕜))
  obtain ⟨y, hy⟩ := hY (Φ.comp ((ContinuousLinearMap.snd 𝕜 X Y).precomp 𝕜))
  refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = (f.comp (ContinuousLinearMap.inl 𝕜 X Y)).comp (ContinuousLinearMap.fst 𝕜 X Y) +
      (f.comp (ContinuousLinearMap.inr 𝕜 X Y)).comp (ContinuousLinearMap.snd 𝕜 X Y) :=
    ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [← map_add]
  have h1 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inl 𝕜 X Y))) hx
  have h2 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inr 𝕜 X Y))) hy
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  rw [NormedSpace.dual_def]; conv_rhs => rw [hf]
  rw [map_add, ← h1, ← h2, ← map_add]; simp

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- **Reflexivity of `FracSobolev G N Ω p s` for `1 < p < ∞`**. -/
theorem FracSobolev.surjective_inclusionInDoubleDual (N : G → ℝ)
    [HomogeneousGroup.IsQuasiNorm N] (Ω : Set G) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (s : ℝ) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (FracSobolev G N Ω p s)) :=
  (fracSobolevSubmodule G N Ω p s).surjective_inclusionInDoubleDual
    (isClosed_fracSobolevSubmodule G N Ω p s) <|
    (WithLp.prodContinuousLinearEquiv p ℝ _ _).surjective_inclusionInDoubleDual_iff.mpr <|
      prod_surjective_inclusionInDoubleDual
        (MeasureTheory.Lp.surjective_inclusionInDoubleDual hp hp_top)
        (MeasureTheory.Lp.surjective_inclusionInDoubleDual hp hp_top)

/-- **Weak sequential compactness in `FracSobolev G N Ω p s` for `1 < p < ∞`**: every bounded
sequence admits a weakly convergent subsequence. -/
theorem FracSobolev.exists_weak_tendsto_subseq {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N]
    {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {s : ℝ}
    {u : ℕ → FracSobolev G N Ω p s} {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (u₀ : FracSobolev G N Ω p s) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (FracSobolev G N Ω p s) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (FracSobolev G N Ω p s) u₀)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (FracSobolev.surjective_inclusionInDoubleDual (G := G) N Ω hp hp_top s) isBounded_closedBall)
    fun n ↦ mem_closedBall_zero_iff.mpr (hC n)

end ReflexivityAndWeakCompactness

end BanachSpace

end PaperLib.CarnotGroup
