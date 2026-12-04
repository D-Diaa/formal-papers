module

public import PaperLib.Analysis.OperatorTheory.EquivariantOperator.Permutant
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite Permutant Measures, Transitive Representation, and Generalized Permutant Measures

Finite signed measures on the discrete `σ`-algebra of permutation groups and mapping spaces
invariant under conjugation or twisted conjugation, their associated linear GEOs and GENEOs,
Burnside orbit-counting dimension formulas, the Hall-matching representation theorem (with exact
uniform operator-norm attainment) on finite transitive permutation spaces, intransitive sharpness,
and generalized permutant measures between distinct finite domains.

## Main declarations

- Discrete signed measure weight API:
  `signedMeasureOfFun`, `signedMeasureOfFun_def`, `signedMeasureOfFun_singleton`,
  `signedMeasure_eq_sum_dirac`, `signedMeasure_apply_eq_sum`,
  `discreteTotalVariation`, `discreteTotalVariation_def`, `discreteTotalVariation_nonneg`,
  `signedMeasure_totalVariation_real_univ`, `signedMeasureOfFun_totalVariation_real_univ`,
  `signedMeasure_ext_singleton`, `boundedLinearOpNorm`.
- Ordinary finite permutant measures (`IsPermutantMeasure`, `permutantMeasureOp`):
  `IsPermutantMeasure`, `isPermutantMeasure_def`, `isPermutantMeasure_iff_singleton`,
  `isPermutantMeasure_signedMeasureOfFun_iff`, `isPermutantMeasure_zero`,
  `IsPermutantMeasure.add`, `IsPermutantMeasure.neg`, `IsPermutantMeasure.sub`,
  `IsPermutantMeasure.smul`, `IsPermutantMeasure.sup`, `IsPermutantMeasure.inf`,
  `IsPermutantMeasure.abs`, `permInvMeasure`, `permInvMeasure_singleton`,
  `permInvMeasure_permInvMeasure`, `IsPermutantMeasure.permInv`,
  `permInvMeasure_totalVariation_real_univ`, `permutantMeasureSubmodule`, `permConjSetoid`,
  `permutantMeasureEquivFunQuot`, `finrank_permutantMeasureSubmodule`,
  `burnside_permutantMeasureSubmodule`, `finrank_permutantMeasureSubmodule_eq_avg`,
  `permutantMeasureOp`, `permutantMeasureOp_apply`, `permutantMeasureOp_eval`,
  `permutantMeasureOp_eq_sum_precomp`, `permutantMeasureOp_eq_sum_permInv`,
  `permutantMeasureOp_isGEO`, `norm_permutantMeasureOp_le`, `permutantMeasureOp_isGENEO`.
- Transitive representation and sharpness:
  `exists_orbital_permutantMeasure`, `exists_permutantMeasure_of_isGEO`,
  `exists_permutantMeasure_of_isGENEO`, `isGENEO_iff_exists_permutantMeasure`,
  `isGENEO_iff_exists_permutantMeasure_precomp`,
  `exists_linear_geneo_not_permutantMeasure_of_not_transitive`,
  `isPretransitive_iff_forall_isGENEO_exists_permutantMeasure`, `fin2Proj`,
  `fin2Proj_apply_zero`, `fin2Proj_apply_one`, `not_representable_fin2_proj`.
- Generalized permutant measures (`IsGenPermutantMeasure`, `genPermutantMeasureOp`):
  `IsGenPermutantMeasure`, `isGenPermutantMeasure_def`, `isGenPermutantMeasure_iff_singleton`,
  `isGenPermutantMeasure_signedMeasureOfFun_iff`, `isGenPermutantMeasure_zero`,
  `IsGenPermutantMeasure.add`, `IsGenPermutantMeasure.neg`, `IsGenPermutantMeasure.sub`,
  `IsGenPermutantMeasure.smul`, `IsGenPermutantMeasure.sup`, `IsGenPermutantMeasure.inf`,
  `IsGenPermutantMeasure.abs`, `genPermutantMeasureSubmodule`, `genPermutantSetoid`,
  `genPermutantMeasureEquivFunQuot`, `finrank_genPermutantMeasureSubmodule`,
  `burnside_genPermutantMeasureSubmodule`, `finrank_genPermutantMeasureSubmodule_eq_avg`,
  `genPermutantMeasureOp`, `genPermutantMeasureOp_apply`, `genPermutantMeasureOp_eval`,
  `genPermutantMeasureOp_isGEO`, `norm_genPermutantMeasureOp_le`, `genPermutantMeasureOp_isGENEO`.
-/

public section

namespace PaperLib.EquivariantOperator

/-! ### Discrete Signed Measure Weight API and Operator Norm -/

section SignedMeasureWeights

/-- Construct a finite signed measure on `(Ω, ⊤)` from a real-valued singleton weight function
`w`. -/
noncomputable def signedMeasureOfFun {Ω : Type*} [Finite Ω] (w : Ω → ℝ) :
    @MeasureTheory.SignedMeasure Ω ⊤ :=
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : MeasurableSpace Ω := ⊤
  ∑ x : Ω, MeasureTheory.VectorMeasure.dirac x (w x)

theorem signedMeasureOfFun_def {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) :
    signedMeasureOfFun w =
      let _ : MeasurableSpace Ω := ⊤
      ∑ x : Ω, MeasureTheory.VectorMeasure.dirac x (w x) := by
  let _ : MeasurableSpace Ω := ⊤
  unfold signedMeasureOfFun
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

@[simp]
theorem signedMeasureOfFun_singleton {Ω : Type*} [Finite Ω] (w : Ω → ℝ) (x : Ω) :
    signedMeasureOfFun w {x} = w x := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  have := Fintype.ofFinite Ω
  rw [signedMeasureOfFun_def, FunLike.coe_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (fun hx ↦ (hx (Finset.mem_univ x)).elim)).trans
    ?_
  · exact MeasureTheory.VectorMeasure.dirac_apply_of_notMem (Set.mem_singleton_iff.not.mpr hyx)
  · exact MeasureTheory.VectorMeasure.dirac_apply_of_mem
      (MeasurableSet.singleton x) (Set.mem_singleton x)

/-- Every finite signed measure on `(Ω, ⊤)` (`Ω` finite) decomposes as the sum of Dirac masses at
its singletons. -/
theorem signedMeasure_eq_sum_dirac {Ω : Type*} [Fintype Ω]
    (μ : @MeasureTheory.SignedMeasure Ω ⊤) :
    μ =
      let _ : MeasurableSpace Ω := ⊤
      ∑ x : Ω, MeasureTheory.VectorMeasure.dirac x (μ {x}) := by
  let _ : MeasurableSpace Ω := ⊤
  ext s hs
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Ω) : Set Ω)
      (fun x : Ω ↦ if x ∈ s then ({x} : Set Ω) else ∅) := by
    intro x _ y _ hxy
    dsimp [Function.onFun]
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx, hy, hxy]
  have hunion : (⋃ x ∈ (Finset.univ : Finset Ω),
      if x ∈ s then ({x} : Set Ω) else ∅) = s := by
    ext x; simp
  have hmeas : ∀ x ∈ (Finset.univ : Finset Ω),
      MeasurableSet (if x ∈ s then ({x} : Set Ω) else ∅) :=
    fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]
  calc
    μ s = μ (⋃ x ∈ (Finset.univ : Finset Ω), if x ∈ s then ({x} : Set Ω) else ∅) := by
          rw [hunion]
    _ = ∑ x : Ω, μ (if x ∈ s then ({x} : Set Ω) else ∅) :=
          μ.of_biUnion_finset hdisj hmeas
    _ = ∑ x : Ω, MeasureTheory.VectorMeasure.dirac x (μ {x}) s := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs with hx
          · exact (MeasureTheory.VectorMeasure.dirac_apply_of_mem hs hx).symm
          · rw [μ.empty, MeasureTheory.VectorMeasure.dirac_apply_of_notMem hx]
    _ = (∑ x : Ω, MeasureTheory.VectorMeasure.dirac x (μ {x})) s := by
          rw [FunLike.coe_sum, Finset.sum_apply]

/-- Two finite signed measures on `(Ω, ⊤)` (`Ω` finite) agree iff they agree on singletons. -/
theorem signedMeasure_ext_singleton {Ω : Type*} [Finite Ω]
    {μ ν : @MeasureTheory.SignedMeasure Ω ⊤} (h : ∀ x : Ω, μ {x} = ν {x}) : μ = ν := by
  let _ : MeasurableSpace Ω := ⊤
  have := Fintype.ofFinite Ω
  rw [signedMeasure_eq_sum_dirac μ, signedMeasure_eq_sum_dirac ν]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [h x]

/-- Evaluation of a finite signed measure on `(Ω, ⊤)` as the finite sum of singleton weights. -/
theorem signedMeasure_apply_eq_sum {Ω : Type*} [Finite Ω]
    (μ : @MeasureTheory.SignedMeasure Ω ⊤) (s : Set Ω) [Fintype s] :
    μ s = ∑ x ∈ s.toFinset, μ {x} := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  have := Fintype.ofFinite Ω
  have hs : MeasurableSet s := (Set.toFinite s).measurableSet
  conv_lhs => rw [signedMeasure_eq_sum_dirac μ, FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ s.toFinset) fun x _ hx ↦
    MeasureTheory.VectorMeasure.dirac_apply_of_notMem (mt Set.mem_toFinset.mpr hx)]
  exact Finset.sum_congr rfl fun x hx ↦
    MeasureTheory.VectorMeasure.dirac_apply_of_mem hs (Set.mem_toFinset.mp hx)

/-- Total variation norm `‖μ‖₁ = |μ|(Ω)` of a finite signed measure `μ` on `(Ω, ⊤)`. -/
@[expose]
noncomputable def discreteTotalVariation {Ω : Type*}
    (μ : @MeasureTheory.SignedMeasure Ω ⊤) : ℝ :=
  (@MeasureTheory.SignedMeasure.totalVariation Ω ⊤ μ).real Set.univ

theorem discreteTotalVariation_def {Ω : Type*} (μ : @MeasureTheory.SignedMeasure Ω ⊤) :
    discreteTotalVariation μ =
      (@MeasureTheory.SignedMeasure.totalVariation Ω ⊤ μ).real Set.univ := rfl

theorem discreteTotalVariation_nonneg {Ω : Type*} (μ : @MeasureTheory.SignedMeasure Ω ⊤) :
    0 ≤ discreteTotalVariation μ := ENNReal.toReal_nonneg

/-- Total variation norm of a finite signed measure on `(Ω, ⊤)` on `Set.univ`. -/
theorem signedMeasure_totalVariation_real_univ {Ω : Type*} [Fintype Ω]
    (μ : @MeasureTheory.SignedMeasure Ω ⊤) :
    discreteTotalVariation μ = ∑ x : Ω, |μ {x}| := by
  let _ : MeasurableSpace Ω := ⊤
  have huniv : (Set.univ : Set Ω) = ⋃ x ∈ (Finset.univ : Finset Ω), ({x} : Set Ω) := by
    ext x; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Ω) : Set Ω)
      (fun x : Ω ↦ ({x} : Set Ω)) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [discreteTotalVariation_def, MeasureTheory.Measure.real_def,
    MeasureTheory.SignedMeasure.totalVariation_eq_variation,
    huniv, MeasureTheory.measure_biUnion_finset hdisj (fun x _ ↦ MeasurableSet.singleton x),
    ENNReal.toReal_sum (fun x _ ↦ MeasureTheory.measure_ne_top μ.variation {x})]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MeasureTheory.VectorMeasure.variation_apply_singleton, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Total variation norm of `signedMeasureOfFun w` on `Set.univ`. -/
theorem signedMeasureOfFun_totalVariation_real_univ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) :
    discreteTotalVariation (signedMeasureOfFun w) = ∑ x : Ω, |w x| := by
  rw [signedMeasure_totalVariation_real_univ]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [signedMeasureOfFun_singleton]

private lemma signedMeasure_image_eq_of_injective {Ω : Type*} [Finite Ω]
    {μ : @MeasureTheory.SignedMeasure Ω ⊤} {e : Ω → Ω}
    (he : Function.Injective e) (hsingle : ∀ x : Ω, μ {e x} = μ {x}) (H : Set Ω) :
    μ (e '' H) = μ H := by
  classical
  have := Fintype.ofFinite Ω
  have hfin : (e '' H).toFinset = H.toFinset.image e := by ext y; simp
  rw [signedMeasure_apply_eq_sum μ (e '' H), signedMeasure_apply_eq_sum μ H, hfin,
    Finset.sum_image he.injOn]
  exact Finset.sum_congr rfl fun x _ ↦ hsingle x

private lemma lipschitzWith_one_of_norm_le {X Y : Type*}
    (L : BoundedFunction X →ₗ[ℝ] BoundedFunction Y) {C : ℝ} (hC : C ≤ 1)
    (hnorm : ∀ φ : BoundedFunction X, ‖L φ‖ ≤ C * ‖φ‖) :
    LipschitzWith 1 L := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (hnorm (φ₁ - φ₂)).trans
    ((mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans (one_mul _).le)

private lemma burnside_quotient_card {G α : Type*} [Group G] [Finite G] [Finite α]
    (act : G → α → α) (hone : ∀ a, act 1 a = a)
    (hmul : ∀ g₁ g₂ a, act (g₁ * g₂) a = act g₁ (act g₂ a))
    (S : Setoid α) (hS : ∀ a b, S.r a b ↔ ∃ g : G, b = act g a) :
    Nat.card G * Nat.card (Quotient S) = ∑ᶠ g : G, Nat.card { a : α // act g a = a } := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite α
  let _ : MulAction G α := { smul := act, one_smul := hone, mul_smul := hmul }
  let _ : Fintype (Quotient S) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient G α) := Fintype.ofFinite _
  have hq : Nat.card (Quotient S) = Fintype.card (MulAction.orbitRel.Quotient G α) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Quotient.congr (Equiv.refl α) fun a b ↦ ?_)
    change S.r a b ↔ (MulAction.orbitRel G α).r a b
    rw [hS, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩⟩
    · change act g⁻¹ b = a
      rw [hg, ← hmul, inv_mul_cancel, hone]
    · have ha : act g b = a := hg
      rw [← ha, ← hmul, inv_mul_cancel, hone]
  rw [hq, mul_comm, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G α, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.refl _)

private lemma burnside_real_avg_of_nat {G : Type*} [Group G] [Finite G] {d : ℕ}
    {f : G → ℕ} (hburn : Nat.card G * d = ∑ᶠ g : G, f g) :
    (d : ℝ) = ((Nat.card G : ℝ)⁻¹) * ∑ᶠ g : G, (f g : ℝ) := by
  classical
  have := Fintype.ofFinite G
  have hne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [finsum_eq_sum_of_fintype] at hburn ⊢
  rw [eq_inv_mul_iff_mul_eq₀ hne, ← Nat.cast_sum, ← Nat.cast_mul, hburn]

/-- Uniform operator norm `sup { ‖F φ‖ | ‖φ‖ ≤ 1 }` of a linear operator
`F : BoundedFunction X →ₗ[ℝ] BoundedFunction Y`. -/
noncomputable def boundedLinearOpNorm {X Y : Type*}
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction Y) : ℝ :=
  sSup ((fun φ ↦ ‖F φ‖) '' { φ : BoundedFunction X | ‖φ‖ ≤ 1 })

private lemma boundedFunction_eq_sum_indicator {X : Type*} [Fintype X] (φ : BoundedFunction X) :
    φ = ∑ y : X, (φ y) • BoundedFunction.indicator {y} 1 := by
  classical
  ext z
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    BoundedFunction.indicator_apply]
  rw [Finset.sum_eq_single z (fun y _ hy ↦ by simp [hy.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private lemma boundedLinear_bound_of_finite {X : Type*} [Finite X]
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : BoundedFunction X, ‖F φ‖ ≤ C * ‖φ‖ := by
  classical
  have := Fintype.ofFinite X
  let K : X → X → ℝ := fun x y ↦ F (BoundedFunction.indicator {y} 1) x
  let C : ℝ := ∑ x : X, ∑ y : X, |K x y|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ abs_nonneg _
  refine ⟨C, hC0, fun φ ↦
    (BoundedFunction.norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg φ))).mpr fun x ↦ ?_⟩
  have hFx : F φ x = ∑ y : X, K x y * φ y := by
    conv_lhs => rw [boundedFunction_eq_sum_indicator φ, map_sum]
    simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, K, mul_comm]
  rw [hFx]
  calc
    |∑ y : X, K x y * φ y| ≤ ∑ y : X, |K x y * φ y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : X, |K x y| * |φ y| := by simp_rw [abs_mul]
    _ ≤ ∑ y : X, |K x y| * ‖φ‖ := Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero φ y)
        (abs_nonneg _)
    _ = (∑ y : X, |K x y|) * ‖φ‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖φ‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun x' : X ↦ ∑ y : X, |K x' y|)
          (fun x' _ ↦ Finset.sum_nonneg fun y _ ↦ abs_nonneg _) (Finset.mem_univ x))
        (norm_nonneg φ)

private lemma boundedLinearOpNorm_bddAbove {X : Type*} [Finite X]
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction X) :
    BddAbove ((fun φ ↦ ‖F φ‖) '' { φ : BoundedFunction X | ‖φ‖ ≤ 1 }) := by
  obtain ⟨C, hC0, hC⟩ := boundedLinear_bound_of_finite F
  refine ⟨C, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  exact (hC φ).trans ((mul_le_mul_of_nonneg_left hφ hC0).trans (mul_one C).le)

theorem boundedLinearOpNorm_nonneg {X Y : Type*}
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction Y) :
    0 ≤ boundedLinearOpNorm F :=
  Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ norm_nonneg _

theorem norm_apply_le_boundedLinearOpNorm {X : Type*} [Finite X]
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction X) (φ : BoundedFunction X) :
    ‖F φ‖ ≤ boundedLinearOpNorm F * ‖φ‖ := by
  by_cases hφ : ‖φ‖ = 0
  · have hzero : φ = 0 := norm_eq_zero.mp hφ
    simp [hzero]
  · have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ)
    let ψ : BoundedFunction X := (‖φ‖⁻¹) • φ
    have hψ_norm : ‖ψ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hmem : ‖F ψ‖ ∈ (fun f ↦ ‖F f‖) '' { f : BoundedFunction X | ‖f‖ ≤ 1 } :=
      ⟨ψ, hψ_norm, rfl⟩
    have hle : ‖F ψ‖ ≤ boundedLinearOpNorm F :=
      le_csSup (boundedLinearOpNorm_bddAbove F) hmem
    have hscale : ‖F φ‖ = ‖φ‖ * ‖F ψ‖ := by
      dsimp only [ψ]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right hle hpos.le

theorem boundedLinearOpNorm_le_of_bound {X Y : Type*}
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction Y) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ : BoundedFunction X, ‖F φ‖ ≤ C * ‖φ‖) :
    boundedLinearOpNorm F ≤ C :=
  csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ fun _ ⟨φ, hφ, heq⟩ ↦
    heq ▸ (hC φ).trans ((mul_le_mul_of_nonneg_left hφ hC0).trans (mul_one C).le)

end SignedMeasureWeights

/-! ### Ordinary Finite Permutant Measures -/

section PermutantMeasures

/-- A finite signed measure `μ` on `(Equiv.Perm X, ⊤)` is a *permutant measure* with respect to
a subgroup `G ≤ Equiv.Perm X` if `μ` is invariant under conjugation by elements of `G`. -/
@[expose]
def IsPermutantMeasure {X : Type*} (G : Subgroup (Equiv.Perm X))
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) : Prop :=
  ∀ (g : G) (H : Set (Equiv.Perm X)), μ ((fun h ↦ g.1 * h * g.1⁻¹) '' H) = μ H

theorem isPermutantMeasure_def {X : Type*} (G : Subgroup (Equiv.Perm X))
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) :
    IsPermutantMeasure G μ =
      ∀ (g : G) (H : Set (Equiv.Perm X)), μ ((fun h ↦ g.1 * h * g.1⁻¹) '' H) = μ H := rfl

/-- Singleton characterization of ordinary permutant measures on finite permutation groups. -/
theorem isPermutantMeasure_iff_singleton {X : Type*} [Finite X]
    (G : Subgroup (Equiv.Perm X)) (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) :
    IsPermutantMeasure G μ ↔
      ∀ (g : G) (h : Equiv.Perm X), μ {g.1 * h * g.1⁻¹} = μ {h} := by
  refine ⟨fun hμ g h ↦ ?_, fun hμ g H ↦ ?_⟩
  · simpa only [Set.image_singleton] using hμ g {h}
  · refine signedMeasure_image_eq_of_injective (fun h₁ h₂ heq ↦ ?_) (hμ g) H
    simpa [mul_assoc] using congrArg (fun x ↦ g.1⁻¹ * x * g.1) heq

/-- Characterization of `IsPermutantMeasure G (signedMeasureOfFun w)` by conjugation invariance
of `w`. -/
theorem isPermutantMeasure_signedMeasureOfFun_iff {X : Type*} [Finite X]
    (G : Subgroup (Equiv.Perm X)) (w : Equiv.Perm X → ℝ) :
    IsPermutantMeasure G (signedMeasureOfFun w) ↔
      ∀ (g : G) (h : Equiv.Perm X), w (g.1 * h * g.1⁻¹) = w h := by
  simp only [isPermutantMeasure_iff_singleton, signedMeasureOfFun_singleton]

theorem isPermutantMeasure_zero {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    IsPermutantMeasure G (0 : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) :=
  fun _ _ ↦ rfl

theorem IsPermutantMeasure.add {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {μ ν : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤}
    (hμ : IsPermutantMeasure G μ) (hν : IsPermutantMeasure G ν) :
    IsPermutantMeasure G (μ + ν) :=
  fun g H ↦ by simp [hμ g H, hν g H]

theorem IsPermutantMeasure.neg {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤} (hμ : IsPermutantMeasure G μ) :
    IsPermutantMeasure G (-μ) :=
  fun g H ↦ by simp [hμ g H]

theorem IsPermutantMeasure.sub {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {μ ν : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤}
    (hμ : IsPermutantMeasure G μ) (hν : IsPermutantMeasure G ν) :
    IsPermutantMeasure G (μ - ν) :=
  fun g H ↦ by simp [hμ g H, hν g H]

theorem IsPermutantMeasure.smul {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤}
    (c : ℝ) (hμ : IsPermutantMeasure G μ) :
    IsPermutantMeasure G (c • μ) :=
  fun g H ↦ by simp [hμ g H]

/-- The real vector subspace of `G`-permutant measures on `(Equiv.Perm X, ⊤)`. -/
def permutantMeasureSubmodule {X : Type*} (G : Subgroup (Equiv.Perm X)) :
    Submodule ℝ (@MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) where
  carrier := { μ | IsPermutantMeasure G μ }
  zero_mem' := isPermutantMeasure_zero G
  add_mem' hμ hν := hμ.add hν
  smul_mem' c _ hμ := hμ.smul c

theorem IsPermutantMeasure.sup {X : Type*} [Finite X] {G : Subgroup (Equiv.Perm X)}
    {μ ν : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤}
    (hμ : IsPermutantMeasure G μ) (hν : IsPermutantMeasure G ν) :
    IsPermutantMeasure G (signedMeasureOfFun fun h ↦ max (μ {h}) (ν {h})) := by
  rw [isPermutantMeasure_signedMeasureOfFun_iff]
  exact fun g h ↦ by
    rw [(isPermutantMeasure_iff_singleton G μ).mp hμ g h,
      (isPermutantMeasure_iff_singleton G ν).mp hν g h]

theorem IsPermutantMeasure.inf {X : Type*} [Finite X] {G : Subgroup (Equiv.Perm X)}
    {μ ν : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤}
    (hμ : IsPermutantMeasure G μ) (hν : IsPermutantMeasure G ν) :
    IsPermutantMeasure G (signedMeasureOfFun fun h ↦ min (μ {h}) (ν {h})) := by
  rw [isPermutantMeasure_signedMeasureOfFun_iff]
  exact fun g h ↦ by
    rw [(isPermutantMeasure_iff_singleton G μ).mp hμ g h,
      (isPermutantMeasure_iff_singleton G ν).mp hν g h]

theorem IsPermutantMeasure.abs {X : Type*} [Finite X] {G : Subgroup (Equiv.Perm X)}
    {μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤} (hμ : IsPermutantMeasure G μ) :
    IsPermutantMeasure G (signedMeasureOfFun fun h ↦ |μ {h}|) := by
  rw [isPermutantMeasure_signedMeasureOfFun_iff]
  exact fun g h ↦ by rw [(isPermutantMeasure_iff_singleton G μ).mp hμ g h]

/-- Inversion pushforward `μ̌` assigning weight `μ {h⁻¹}` to each `h : Equiv.Perm X`. -/
noncomputable def permInvMeasure {X : Type*} [Finite X]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) :
    @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤ :=
  signedMeasureOfFun fun h ↦ μ {h⁻¹}

@[simp] theorem permInvMeasure_singleton {X : Type*} [Finite X]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) (h : Equiv.Perm X) :
    permInvMeasure μ {h} = μ {h⁻¹} :=
  signedMeasureOfFun_singleton _ h

@[simp] theorem permInvMeasure_permInvMeasure {X : Type*} [Finite X]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) :
    permInvMeasure (permInvMeasure μ) = μ :=
  signedMeasure_ext_singleton fun h ↦ by simp

theorem IsPermutantMeasure.permInv {X : Type*} [Finite X] {G : Subgroup (Equiv.Perm X)}
    {μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤} (hμ : IsPermutantMeasure G μ) :
    IsPermutantMeasure G (permInvMeasure μ) := by
  rw [isPermutantMeasure_iff_singleton] at hμ ⊢
  intro g h
  simp only [permInvMeasure_singleton]
  have hinv : (g.1 * h * g.1⁻¹)⁻¹ = g.1 * h⁻¹ * g.1⁻¹ := by group
  rw [hinv, hμ g h⁻¹]

@[simp] theorem permInvMeasure_totalVariation_real_univ {X : Type*} [Finite X]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) :
    discreteTotalVariation (permInvMeasure μ) = discreteTotalVariation μ := by
  have := Fintype.ofFinite (Equiv.Perm X)
  rw [signedMeasure_totalVariation_real_univ, signedMeasure_totalVariation_real_univ]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm X)) _ _ fun h ↦ by simp

/-- The `G`-conjugacy equivalence relation on `Equiv.Perm X`. -/
def permConjSetoid {X : Type*} (G : Subgroup (Equiv.Perm X)) : Setoid (Equiv.Perm X) where
  r h₁ h₂ := ∃ g : G, h₂ = g.1 * h₁ * g.1⁻¹
  iseqv :=
    { refl := fun h ↦ ⟨1, by simp⟩
      symm := by rintro h₁ h₂ ⟨g, rfl⟩; exact ⟨g⁻¹, by simp [mul_assoc]⟩
      trans := by rintro h₁ h₂ h₃ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₂ * g₁, by simp [mul_assoc]⟩ }

/-- Linear isomorphism identifying `permutantMeasureSubmodule G` with `ℝ^{Aut(X)/G}`. -/
noncomputable def permutantMeasureEquivFunQuot {X : Type*} [Finite X]
    (G : Subgroup (Equiv.Perm X)) :
    permutantMeasureSubmodule G ≃ₗ[ℝ] (Quotient (permConjSetoid G) → ℝ) where
  toFun μ q := Quotient.liftOn' q (fun h ↦ μ.1 {h}) fun h₁ h₂ ⟨g, hg⟩ ↦ by
    subst hg
    exact ((isPermutantMeasure_iff_singleton G μ.1).mp μ.2 g h₁).symm
  invFun c := ⟨signedMeasureOfFun (fun h ↦ c ⟦h⟧),
    (isPermutantMeasure_signedMeasureOfFun_iff G _).mpr fun g h ↦
      congrArg c (Quotient.sound (s := permConjSetoid G) ⟨g, rfl⟩).symm⟩
  left_inv μ := Subtype.ext (signedMeasure_ext_singleton fun h ↦ signedMeasureOfFun_singleton _ h)
  right_inv c := funext fun q ↦ Quotient.inductionOn' q fun h ↦ signedMeasureOfFun_singleton _ h
  map_add' _ _ := funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  map_smul' _ _ := funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl

/-- The dimension of `permutantMeasureSubmodule G` equals the number of `G`-conjugacy orbits in
`Equiv.Perm X`. -/
theorem finrank_permutantMeasureSubmodule {X : Type*} [Finite X] (G : Subgroup (Equiv.Perm X)) :
    Module.finrank ℝ (permutantMeasureSubmodule G) = Nat.card (Quotient (permConjSetoid G)) := by
  classical
  let _ : Fintype (Quotient (permConjSetoid G)) := Fintype.ofFinite _
  rw [(permutantMeasureEquivFunQuot G).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- Burnside's orbit-counting identity for `permutantMeasureSubmodule G` in exact `ℕ` form. -/
theorem burnside_permutantMeasureSubmodule {X : Type*} [Finite X] (G : Subgroup (Equiv.Perm X)) :
    Nat.card G * Module.finrank ℝ (permutantMeasureSubmodule G) =
      ∑ᶠ g : G, Nat.card { h : Equiv.Perm X // g.1 * h * g.1⁻¹ = h } := by
  rw [finrank_permutantMeasureSubmodule]
  exact burnside_quotient_card (fun g : G ↦ fun h ↦ g.1 * h * g.1⁻¹) (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mul_assoc]) (permConjSetoid G) (fun _ _ ↦ Iff.rfl)

/-- Burnside's formula for `dim_ℝ PM(G)` as the group-average fixed-point count. -/
theorem finrank_permutantMeasureSubmodule_eq_avg {X : Type*} [Finite X]
    (G : Subgroup (Equiv.Perm X)) :
    (Module.finrank ℝ (permutantMeasureSubmodule G) : ℝ) =
      ((Nat.card G : ℝ)⁻¹) *
        ∑ᶠ g : G, (Nat.card { h : Equiv.Perm X // g.1 * h * g.1⁻¹ = h } : ℝ) :=
  burnside_real_avg_of_nat (burnside_permutantMeasureSubmodule G)

/-- The linear operator `F_μ(φ) = ∑ h, μ({h}) • (φ ∘ h⁻¹)` associated with a finite signed
measure `μ` on `(Equiv.Perm X, ⊤)`. -/
noncomputable def permutantMeasureOp {X : Type*} [Finite X]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) :
    BoundedFunction X →ₗ[ℝ] BoundedFunction X :=
  let _ : Fintype (Equiv.Perm X) := Fintype.ofFinite (Equiv.Perm X)
  { toFun := fun φ ↦ ∑ h : Equiv.Perm X, (μ {h}) • BoundedFunction.precomp ⇑h⁻¹ φ
    map_add' := fun φ ψ ↦ by
      simp only [BoundedFunction.precomp_add, smul_add, Finset.sum_add_distrib]
    map_smul' := fun c φ ↦ by
      simp only [BoundedFunction.precomp_smul, RingHom.id_apply, Finset.smul_sum, smul_comm c] }

@[simp]
theorem permutantMeasureOp_apply {X : Type*} [Finite X] [Fintype (Equiv.Perm X)]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) (φ : BoundedFunction X) :
    permutantMeasureOp μ φ = ∑ h : Equiv.Perm X, (μ {h}) • BoundedFunction.precomp ⇑h⁻¹ φ := by
  unfold permutantMeasureOp
  exact Finset.sum_congr (by ext h; simp) fun _ _ ↦ rfl

/-- Pointwise evaluation of `permutantMeasureOp μ φ` at `x : X`. -/
theorem permutantMeasureOp_eval {X : Type*} [Finite X] [Fintype (Equiv.Perm X)]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) (φ : BoundedFunction X) (x : X) :
    permutantMeasureOp μ φ x = ∑ h : Equiv.Perm X, μ {h} * φ (h⁻¹ x) := by
  simp only [permutantMeasureOp_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, BoundedFunction.precomp_apply]

/-- Reindexing `permutantMeasureOp μ φ` by inversion `h ↦ h⁻¹`. -/
theorem permutantMeasureOp_eq_sum_precomp {X : Type*} [Finite X] [Fintype (Equiv.Perm X)]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) (φ : BoundedFunction X) :
    permutantMeasureOp μ φ = ∑ h : Equiv.Perm X, (μ {h⁻¹}) • BoundedFunction.precomp h φ := by
  rw [permutantMeasureOp_apply]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm X)) _ _ fun h ↦ by simp

/-- Writing `permutantMeasureOp μ φ` as `∑ h, permInvMeasure μ {h} • (φ ∘ h)`. -/
theorem permutantMeasureOp_eq_sum_permInv {X : Type*} [Finite X] [Fintype (Equiv.Perm X)]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) (φ : BoundedFunction X) :
    permutantMeasureOp μ φ =
      ∑ h : Equiv.Perm X, (permInvMeasure μ {h}) • BoundedFunction.precomp h φ := by
  simp_rw [permInvMeasure_singleton]
  exact permutantMeasureOp_eq_sum_precomp μ φ

private lemma permutantMeasureOp_sum {X ι : Type*} [Finite X]
    (s : Finset ι) (μ : ι → @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤)
    (φ : BoundedFunction X) :
    permutantMeasureOp (∑ i ∈ s, μ i) φ = ∑ i ∈ s, permutantMeasureOp (μ i) φ := by
  have := Fintype.ofFinite (Equiv.Perm X)
  simp only [permutantMeasureOp_apply, FunLike.coe_sum, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

private lemma permutantMeasureOp_smul {X : Type*} [Finite X]
    (c : ℝ) (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) (φ : BoundedFunction X) :
    permutantMeasureOp (c • μ) φ = c • permutantMeasureOp μ φ := by
  have := Fintype.ofFinite (Equiv.Perm X)
  simp only [permutantMeasureOp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

private def permConjEquiv {X : Type*} (g : Equiv.Perm X) : Equiv.Perm X ≃ Equiv.Perm X where
  toFun h := g * h * g⁻¹
  invFun h := g⁻¹ * h * g
  left_inv h := by simp [mul_assoc]
  right_inv h := by simp [mul_assoc]

/-- Every `G`-permutant measure induces an `ℝ`-linear GEO on `(PerceptionPair.ofSubgroup X G,
PerceptionPair.ofSubgroup X G)`. -/
theorem permutantMeasureOp_isGEO {X : Type*} [Finite X] {G : Subgroup (Equiv.Perm X)}
    {μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤} (hμ : IsPermutantMeasure G μ) :
    IsGEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G (permutantMeasureOp μ)) := by
  have := Fintype.ofFinite (Equiv.Perm X)
  rw [isGEO_restrictFullOp_iff]
  intro φ g
  ext x
  simp only [MonoidHom.id_apply, permutantMeasureOp_eval, BoundedFunction.precomp_apply]
  rw [Fintype.sum_equiv (permConjEquiv g.1) _ _ fun h ↦ ?_]
  simp only [permConjEquiv, Equiv.coe_fn_mk]
  have hinv : (g.1 * h * g.1⁻¹)⁻¹ (g.1 x) = g.1 (h⁻¹ x) := by
    have heq : (g.1 * h * g.1⁻¹)⁻¹ = g.1 * h⁻¹ * g.1⁻¹ := by simp [mul_assoc]
    rw [heq]; simp [Equiv.Perm.mul_apply]
  rw [hinv, (isPermutantMeasure_iff_singleton G μ).mp hμ g h]

/-- Uniform operator-norm bound
`‖permutantMeasureOp μ φ‖ ≤ discreteTotalVariation μ * ‖φ‖`. -/
theorem norm_permutantMeasureOp_le {X : Type*} [Finite X]
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) (φ : BoundedFunction X) :
    ‖permutantMeasureOp μ φ‖ ≤ discreteTotalVariation μ * ‖φ‖ := by
  have := Fintype.ofFinite (Equiv.Perm X)
  rw [permutantMeasureOp_apply, signedMeasure_totalVariation_real_univ, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, BoundedFunction.norm_precomp_equiv]

/-- Every `G`-permutant measure with total variation at most `1` induces a linear GENEO. -/
theorem permutantMeasureOp_isGENEO {X : Type*} [Finite X] {G : Subgroup (Equiv.Perm X)}
    {μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤} (hμ : IsPermutantMeasure G μ)
    (hnorm : discreteTotalVariation μ ≤ 1) :
    IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G (permutantMeasureOp μ)) := by
  rw [isGENEO_restrictFullOp_iff]
  exact ⟨isGEO_restrictFullOp_iff.mp (permutantMeasureOp_isGEO hμ),
    lipschitzWith_one_of_norm_le (permutantMeasureOp μ) hnorm (norm_permutantMeasureOp_le μ)⟩

end PermutantMeasures

/-! ### Transitive Representation Theorem and Intransitive Sharpness -/

section TransitiveRepresentation

private noncomputable def orbitalRow {X : Type*} [Fintype X] {G : Subgroup (Equiv.Perm X)}
    (ω : MulAction.orbitRel.Quotient G (X × X)) (x : X) : Finset X := by
  classical
  exact Finset.univ.filter fun y ↦ (x, y) ∈ ω.orbit

private noncomputable def orbitalCol {X : Type*} [Fintype X] {G : Subgroup (Equiv.Perm X)}
    (ω : MulAction.orbitRel.Quotient G (X × X)) (y : X) : Finset X := by
  classical
  exact Finset.univ.filter fun x ↦ (x, y) ∈ ω.orbit

private lemma mem_orbitalRow {X : Type*} [Fintype X] {G : Subgroup (Equiv.Perm X)}
    {ω : MulAction.orbitRel.Quotient G (X × X)} {x y : X} :
    y ∈ orbitalRow ω x ↔ (x, y) ∈ ω.orbit := by classical simp [orbitalRow]

private lemma mem_orbitalCol {X : Type*} [Fintype X] {G : Subgroup (Equiv.Perm X)}
    {ω : MulAction.orbitRel.Quotient G (X × X)} {x y : X} :
    x ∈ orbitalCol ω y ↔ (x, y) ∈ ω.orbit := by classical simp [orbitalCol]

private lemma orbital_mem_smul_iff {X : Type*} {G : Subgroup (Equiv.Perm X)}
    (ω : MulAction.orbitRel.Quotient G (X × X)) (g : G) (x y : X) :
    (g.1 x, g.1 y) ∈ ω.orbit ↔ (x, y) ∈ ω.orbit := by
  change g • (x, y) ∈ ω.orbit ↔ (x, y) ∈ ω.orbit
  have hq : Quotient.mk'' (g • (x, y)) =
      (Quotient.mk'' (x, y) : MulAction.orbitRel.Quotient G (X × X)) :=
    Quotient.sound ⟨g, rfl⟩
  rw [MulAction.orbitRel.Quotient.mem_orbit, MulAction.orbitRel.Quotient.mem_orbit, hq]

private lemma orbitalRow_card_eq {X : Type*} [Fintype X] {G : Subgroup (Equiv.Perm X)}
    [MulAction.IsPretransitive G X] (ω : MulAction.orbitRel.Quotient G (X × X)) (x₁ x₂ : X) :
    (orbitalRow ω x₁).card = (orbitalRow ω x₂).card := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₁ x₂
  refine Finset.card_bij (fun y _ ↦ g.1 y)
    (fun y hy ↦ mem_orbitalRow.mpr ((orbital_mem_smul_iff ω g x₁ y).mpr (mem_orbitalRow.mp hy)))
    (fun _ _ _ _ h ↦ g.1.injective h) (fun z hz ↦ ⟨g.1⁻¹ z, ?_, g.1.apply_symm_apply z⟩)
  rw [mem_orbitalRow] at hz ⊢
  dsimp only [Subgroup.smul_def, Equiv.Perm.smul_def] at hz
  exact (orbital_mem_smul_iff ω g x₁ (g.1⁻¹ z)).mp (by simpa using hz)

private lemma orbitalCol_card_eq {X : Type*} [Fintype X] {G : Subgroup (Equiv.Perm X)}
    [MulAction.IsPretransitive G X] (ω : MulAction.orbitRel.Quotient G (X × X)) (y₁ y₂ : X) :
    (orbitalCol ω y₁).card = (orbitalCol ω y₂).card := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y₁ y₂
  refine Finset.card_bij (fun x _ ↦ g.1 x)
    (fun x hx ↦ mem_orbitalCol.mpr ((orbital_mem_smul_iff ω g x y₁).mpr (mem_orbitalCol.mp hx)))
    (fun _ _ _ _ h ↦ g.1.injective h) (fun z hz ↦ ⟨g.1⁻¹ z, ?_, g.1.apply_symm_apply z⟩)
  rw [mem_orbitalCol] at hz ⊢
  dsimp only [Subgroup.smul_def, Equiv.Perm.smul_def] at hz
  exact (orbital_mem_smul_iff ω g (g.1⁻¹ z) y₁).mp (by simpa using hz)

private lemma orbitalCol_card_eq_orbitalRow_card {X : Type*} [Fintype X]
    {G : Subgroup (Equiv.Perm X)} [MulAction.IsPretransitive G X]
    (ω : MulAction.orbitRel.Quotient G (X × X)) (x₀ : X) :
    (orbitalCol ω x₀).card = (orbitalRow ω x₀).card := by
  classical
  have : Nonempty X := ⟨x₀⟩
  have hrow : ∀ x : X, (orbitalRow ω x).card = (orbitalRow ω x₀).card :=
    fun x ↦ orbitalRow_card_eq ω x x₀
  have hcol : ∀ y : X, (orbitalCol ω y).card = (orbitalCol ω x₀).card :=
    fun y ↦ orbitalCol_card_eq ω y x₀
  have hsum : ∑ x : X, (orbitalRow ω x).card = ∑ y : X, (orbitalCol ω y).card := by
    simp only [orbitalRow, orbitalCol, Finset.card_filter]
    exact Finset.sum_comm
  simp only [hrow, hcol, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hsum.symm

private lemma orbitalRow_card_pos {X : Type*} [Fintype X] {G : Subgroup (Equiv.Perm X)}
    [MulAction.IsPretransitive G X] (ω : MulAction.orbitRel.Quotient G (X × X)) (x₀ : X) :
    0 < (orbitalRow ω x₀).card := by
  obtain ⟨⟨x₁, y₁⟩, hxy⟩ := MulAction.orbitRel.Quotient.nonempty_orbit ω
  rw [orbitalRow_card_eq ω x₀ x₁]
  exact Finset.card_pos.mpr ⟨y₁, mem_orbitalRow.mpr hxy⟩

private lemma exists_hall_perm_of_orbital {X : Type*} [Finite X]
    {G : Subgroup (Equiv.Perm X)} [MulAction.IsPretransitive G X]
    (ω : MulAction.orbitRel.Quotient G (X × X)) :
    ∃ h₀ : Equiv.Perm X, ∀ x : X, (x, h₀⁻¹ x) ∈ ω.orbit := by
  have := Fintype.ofFinite X
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨1, fun x ↦ isEmptyElim x⟩
  obtain ⟨x₀⟩ := hNE
  classical
  let d : ℕ := (orbitalRow ω x₀).card
  have hd : 0 < d := orbitalRow_card_pos ω x₀
  have hhall : ∀ S : Finset X, S.card ≤ (S.biUnion (orbitalRow ω)).card := by
    intro S
    let N : Finset X := S.biUnion (orbitalRow ω)
    have hleft :
        (∑ x ∈ S, ∑ y ∈ N, if (x, y) ∈ ω.orbit then (1 : ℕ) else 0) = S.card * d := by
      have hinner : ∀ x ∈ S,
          (∑ y ∈ N, if (x, y) ∈ ω.orbit then (1 : ℕ) else 0) = (orbitalRow ω x).card := by
        intro x hx
        rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem (orbitalRow ω) hx)
          fun y _ hy ↦ by simp [mem_orbitalRow.not.mp hy]]
        have h1 : ∀ y ∈ orbitalRow ω x, (if (x, y) ∈ ω.orbit then (1 : ℕ) else 0) = 1 :=
          fun y hy ↦ by simp [mem_orbitalRow.mp hy]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hinner]
      simp [d, orbitalRow_card_eq ω _ x₀]
    have hright :
        (∑ x ∈ S, ∑ y ∈ N, if (x, y) ∈ ω.orbit then (1 : ℕ) else 0) ≤ N.card * d := by
      rw [Finset.sum_comm]
      have hinner : ∀ y ∈ N,
          (∑ x ∈ S, if (x, y) ∈ ω.orbit then (1 : ℕ) else 0) ≤ (orbitalCol ω y).card := by
        intro y _
        rw [orbitalCol, Finset.card_filter]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      refine (Finset.sum_le_sum hinner).trans ?_
      simp [d, orbitalCol_card_eq ω _ x₀, orbitalCol_card_eq_orbitalRow_card ω x₀]
    exact Nat.le_of_mul_le_mul_right (hleft ▸ hright) hd
  obtain ⟨σ, hσ_inj, hσ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (orbitalRow ω)).mp hhall
  let e : Equiv.Perm X :=
    Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨e.symm, fun x ↦ ?_⟩
  simpa [e] using mem_orbitalRow.mp (hσ_mem x)

private lemma geo_kernel_inv {X : Type*} {G : Subgroup (Equiv.Perm X)}
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction X)
    (hF : IsGEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G F))
    (g : G) (x y : X) :
    F (BoundedFunction.indicator {g.1 y} 1) (g.1 x) =
      F (BoundedFunction.indicator {y} 1) x := by
  have hgeo := isGEO_restrictFullOp_iff.mp hF (BoundedFunction.indicator {g.1 y} 1) g
  have hpre : BoundedFunction.precomp g.1 (BoundedFunction.indicator {g.1 y} 1) =
      BoundedFunction.indicator {y} 1 := by
    rw [BoundedFunction.precomp_indicator]; congr 1; ext z; simp
  rw [← hpre, hgeo, BoundedFunction.precomp_apply]; rfl

/-- For each diagonal `G`-orbital `ω` on a finite nonempty transitive `G`-set `X`, there exist a
positive slice degree `d ≥ 1` and a probability permutant measure `ν` supported on permutations
sending every `x` into `{y | (x, y) ∈ ω.orbit}` whose operator averages over that slice. -/
theorem exists_orbital_permutantMeasure {X : Type*} [Fintype X] [Nonempty X]
    (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X]
    (ω : MulAction.orbitRel.Quotient G (X × X)) :
    ∃ (d : ℕ) (ν : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤),
      1 ≤ d ∧ IsPermutantMeasure G ν ∧ (∀ h : Equiv.Perm X, 0 ≤ ν {h}) ∧
      discreteTotalVariation ν = 1 ∧
      (∀ h : Equiv.Perm X, ν {h} ≠ 0 → ∀ x : X, (x, h⁻¹ x) ∈ ω.orbit) ∧
      ∀ (φ : BoundedFunction X) (x : X),
        permutantMeasureOp ν φ x =
          (1 / (d : ℝ)) * ∑ y : X, ω.orbit.indicator (fun p : X × X ↦ φ p.2) (x, y) := by
  classical
  have := Fintype.ofFinite (Equiv.Perm X)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨h₀, hh₀⟩ := exists_hall_perm_of_orbital (G := G) ω
  let d : ℕ := (orbitalRow ω x₀).card
  have hd_pos : 0 < d := orbitalRow_card_pos ω x₀
  let C : Set (Equiv.Perm X) := Set.range fun g : G ↦ g.1 * h₀ * g.1⁻¹
  have hC_pos : 0 < C.toFinset.card :=
    Finset.card_pos.mpr ⟨h₀, Set.mem_toFinset.mpr ⟨1, by simp⟩⟩
  have hC_conj : ∀ (g : G) (h : Equiv.Perm X), g.1 * h * g.1⁻¹ ∈ C ↔ h ∈ C := by
    refine fun g h ↦ ⟨fun ⟨g', hg'⟩ ↦ ⟨g⁻¹ * g', ?_⟩,
      fun ⟨g', hg'⟩ ↦ ⟨g * g', by dsimp only at hg' ⊢; rw [← hg']; simp [mul_assoc]⟩⟩
    dsimp only at hg' ⊢
    calc
      (g⁻¹ * g').1 * h₀ * (g⁻¹ * g').1⁻¹ = g.1⁻¹ * (g'.1 * h₀ * g'.1⁻¹) * g.1 := by simp [mul_assoc]
      _ = g.1⁻¹ * (g.1 * h * g.1⁻¹) * g.1 := by rw [hg']
      _ = h := by simp [mul_assoc]
  let w : Equiv.Perm X → ℝ := fun h ↦ if h ∈ C then (1 : ℝ) / (C.toFinset.card : ℝ) else 0
  let ν : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤ := signedMeasureOfFun w
  have hw_nonneg : ∀ h : Equiv.Perm X, 0 ≤ w h := fun h ↦ by by_cases hh : h ∈ C <;> simp [w, hh]
  have hν_pm : IsPermutantMeasure G ν := by
    rw [isPermutantMeasure_signedMeasureOfFun_iff]
    intro g h
    simp only [w, hC_conj g h]
  have hν_tv : discreteTotalVariation ν = 1 := by
    rw [signedMeasureOfFun_totalVariation_real_univ]
    have habs : ∀ h : Equiv.Perm X, |w h| = w h := fun h ↦ abs_of_nonneg (hw_nonneg h)
    simp only [habs, w, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun h : Equiv.Perm X ↦ h ∈ C) = C.toFinset := by ext h; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hC_pos.ne')]
  have hν_supp : ∀ h : Equiv.Perm X, ν {h} ≠ 0 → ∀ x : X, (x, h⁻¹ x) ∈ ω.orbit := by
    intro h hh x
    have hhC : h ∈ C := by by_contra hnot; exact hh (by simp [ν, w, hnot])
    obtain ⟨g, rfl⟩ := hhC
    have hinv : (g.1 * h₀ * g.1⁻¹)⁻¹ x = g.1 (h₀⁻¹ (g.1⁻¹ x)) := by
      have heq : (g.1 * h₀ * g.1⁻¹)⁻¹ = g.1 * h₀⁻¹ * g.1⁻¹ := by simp [mul_assoc]
      rw [heq]; rfl
    rw [hinv]
    simpa using (orbital_mem_smul_iff ω g (g.1⁻¹ x) (h₀⁻¹ (g.1⁻¹ x))).mpr (hh₀ (g.1⁻¹ x))
  let K : X → X → ℝ := fun x y ↦ permutantMeasureOp ν (BoundedFunction.indicator {y} 1) x
  have hK_inv : ∀ (g : G) (x y : X), K (g.1 x) (g.1 y) = K x y :=
    geo_kernel_inv (permutantMeasureOp ν) (permutantMeasureOp_isGEO hν_pm)
  have hK_out : ∀ x y : X, (x, y) ∉ ω.orbit → K x y = 0 := by
    intro x y hxy
    dsimp only [K]
    rw [permutantMeasureOp_eval]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    by_cases hh : ν {h} = 0
    · simp [hh]
    · have hne : h⁻¹ x ≠ y := fun heq ↦ hxy (heq ▸ hν_supp h hh x)
      rw [BoundedFunction.indicator_apply,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  have hK_const : ∀ x y : X, (x, y) ∈ ω.orbit → K x y = K x₀ (h₀⁻¹ x₀) := by
    intro x y hxy
    have hq : (⟦(x, y)⟧ : MulAction.orbitRel.Quotient G (X × X)) = ⟦(x₀, h₀⁻¹ x₀)⟧ :=
      (MulAction.orbitRel.Quotient.mem_orbit.mp hxy).trans
        (MulAction.orbitRel.Quotient.mem_orbit.mp (hh₀ x₀)).symm
    obtain ⟨g, hg⟩ := Quotient.exact hq
    have hg1 : g.1 x₀ = x := congrArg Prod.fst hg
    have hg2 : g.1 (h₀⁻¹ x₀) = y := congrArg Prod.snd hg
    rw [← hg1, ← hg2, hK_inv g x₀ (h₀⁻¹ x₀)]
  have hsum_K : ∑ y : X, K x₀ y = 1 := by
    simp only [K, permutantMeasureOp_eval]
    rw [Finset.sum_comm]
    have h1 : ∀ h : Equiv.Perm X,
        (∑ y : X, ν {h} * BoundedFunction.indicator {y} 1 (h⁻¹ x₀)) = ν {h} := by
      intro h
      rw [← Finset.mul_sum, Finset.sum_eq_single (h⁻¹ x₀)
        (fun y _ hy ↦ by
          rw [BoundedFunction.indicator_apply,
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy.symm)])
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simp
    simp_rw [h1]
    have hsum_w : ∑ h : Equiv.Perm X, w h = ∑ h : Equiv.Perm X, |w h| :=
      Finset.sum_congr rfl fun h _ ↦ (abs_of_nonneg (hw_nonneg h)).symm
    change ∑ h : Equiv.Perm X, (signedMeasureOfFun w) {h} = 1
    simp_rw [signedMeasureOfFun_singleton]
    rw [hsum_w, ← signedMeasureOfFun_totalVariation_real_univ w]
    exact hν_tv
  have hc_eq : K x₀ (h₀⁻¹ x₀) = 1 / (d : ℝ) := by
    have hrow_sum : ∑ y : X, K x₀ y = (d : ℝ) * K x₀ (h₀⁻¹ x₀) := by
      rw [← Finset.sum_subset (orbitalRow ω x₀).subset_univ
        fun y _ hy ↦ hK_out x₀ y (mem_orbitalRow.not.mp hy)]
      rw [Finset.sum_congr rfl fun y hy ↦ hK_const x₀ y (mem_orbitalRow.mp hy),
        Finset.sum_const, nsmul_eq_mul]
    exact eq_one_div_of_mul_eq_one_right (hrow_sum ▸ hsum_K)
  refine ⟨d, ν, hd_pos, hν_pm, fun h ↦ by simpa [ν] using hw_nonneg h, hν_tv, hν_supp, ?_⟩
  intro φ x
  have hlin : permutantMeasureOp ν φ x = ∑ y : X, K x y * φ y := by
    conv_lhs => rw [boundedFunction_eq_sum_indicator φ, map_sum]
    simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, K, mul_comm]
  rw [hlin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : (x, y) ∈ ω.orbit
  · rw [Set.indicator_of_mem hxy, hK_const x y hxy, hc_eq]
  · rw [hK_out x y hxy, Set.indicator_of_notMem hxy]; simp

private lemma abs_sum_of_pairwise_disjoint_support {Ω : Type*} [Fintype Ω] (u : Ω → ℝ)
    (hdisj : ∀ ω₁ ω₂ : Ω, u ω₁ ≠ 0 → u ω₂ ≠ 0 → ω₁ = ω₂) :
    |∑ ω : Ω, u ω| = ∑ ω : Ω, |u ω| := by
  classical
  by_cases hex : ∃ ω₀ : Ω, u ω₀ ≠ 0
  · obtain ⟨ω₀, hω₀⟩ := hex
    have hzero : ∀ ω : Ω, ω ≠ ω₀ → u ω = 0 :=
      fun ω hne ↦ by_contra fun hu ↦ hne (hdisj ω ω₀ hu hω₀)
    rw [Finset.sum_eq_single ω₀ (fun ω _ hne ↦ hzero ω hne)
      (fun h ↦ (h (Finset.mem_univ ω₀)).elim),
      Finset.sum_eq_single ω₀ (fun ω _ hne ↦ by simp [hzero ω hne])
      (fun h ↦ (h (Finset.mem_univ ω₀)).elim)]
  · push Not at hex; simp [hex]

private theorem exists_permutantMeasure_of_isGEO_of_norm_le {X : Type*} [Finite X]
    (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X]
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction X)
    (hF : IsGEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G F))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ φ : BoundedFunction X, ‖F φ‖ ≤ C * ‖φ‖) :
    ∃ μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤,
      IsPermutantMeasure G μ ∧ discreteTotalVariation μ ≤ C ∧
        ∀ φ : BoundedFunction X, F φ = permutantMeasureOp μ φ := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite (Equiv.Perm X)
  rcases isEmpty_or_nonempty X with hE | hNE
  · refine ⟨0, isPermutantMeasure_zero G, ?_, fun φ ↦ ?_⟩
    · simp [signedMeasure_totalVariation_real_univ, hC0]
    · ext x; exact isEmptyElim x
  obtain ⟨x₀⟩ := hNE
  let K : X → X → ℝ := fun x y ↦ F (BoundedFunction.indicator {y} 1) x
  have hK_inv : ∀ (g : G) (x y : X), K (g.1 x) (g.1 y) = K x y := geo_kernel_inv F hF
  have hF_eval : ∀ (φ : BoundedFunction X) (x : X), F φ x = ∑ y : X, K x y * φ y := by
    intro φ x
    conv_lhs => rw [boundedFunction_eq_sum_indicator φ, map_sum]
    simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, K, mul_comm]
  have : Nonempty X := ⟨x₀⟩
  let Ω := MulAction.orbitRel.Quotient G (X × X)
  have hex := fun ω : Ω ↦ exists_orbital_permutantMeasure G ω
  let d : Ω → ℕ := fun ω ↦ (hex ω).choose
  let ν : Ω → @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤ :=
    fun ω ↦ (hex ω).choose_spec.choose
  have hd_pos : ∀ ω : Ω, 1 ≤ d ω := fun ω ↦ (hex ω).choose_spec.choose_spec.1
  have hν_pm : ∀ ω : Ω, IsPermutantMeasure G (ν ω) :=
    fun ω ↦ (hex ω).choose_spec.choose_spec.2.1
  have hν_nonneg : ∀ (ω : Ω) (h : Equiv.Perm X), 0 ≤ ν ω {h} :=
    fun ω ↦ (hex ω).choose_spec.choose_spec.2.2.1
  have hν_tv : ∀ ω : Ω, discreteTotalVariation (ν ω) = 1 :=
    fun ω ↦ (hex ω).choose_spec.choose_spec.2.2.2.1
  have hν_supp : ∀ (ω : Ω) (h : Equiv.Perm X), ν ω {h} ≠ 0 → ∀ x : X, (x, h⁻¹ x) ∈ ω.orbit :=
    fun ω ↦ (hex ω).choose_spec.choose_spec.2.2.2.2.1
  have hν_op : ∀ (ω : Ω) (φ : BoundedFunction X) (x : X),
      permutantMeasureOp (ν ω) φ x =
        (1 / (d ω : ℝ)) * ∑ y : X, ω.orbit.indicator (fun p : X × X ↦ φ p.2) (x, y) :=
    fun ω ↦ (hex ω).choose_spec.choose_spec.2.2.2.2.2
  let a : Ω → ℝ := fun ω ↦ K (Quotient.out ω).1 (Quotient.out ω).2
  have ha_eq : ∀ (ω : Ω) (x y : X), (x, y) ∈ ω.orbit → K x y = a ω := by
    intro ω x y hxy
    have hq : (Quotient.mk'' (x, y) : Ω) = Quotient.mk'' (Quotient.out ω) :=
      (MulAction.orbitRel.Quotient.mem_orbit.mp hxy).trans (Quotient.out_eq' ω).symm
    obtain ⟨g, hg⟩ := Quotient.exact hq
    have hg1 : g.1 (Quotient.out ω).1 = x := congrArg Prod.fst hg
    have hg2 : g.1 (Quotient.out ω).2 = y := congrArg Prod.snd hg
    dsimp only [a]
    rw [← hg1, ← hg2, hK_inv g]
  let μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤ := ∑ ω : Ω, ((d ω : ℝ) * a ω) • ν ω
  refine ⟨μ, (permutantMeasureSubmodule G).sum_mem fun ω _ ↦ (hν_pm ω).smul _, ?_, ?_⟩
  · have hμ_tv : discreteTotalVariation μ = ∑ ω : Ω, (d ω : ℝ) * |a ω| := by
      rw [signedMeasure_totalVariation_real_univ]
      have hterm : ∀ h : Equiv.Perm X, |μ {h}| = ∑ ω : Ω, (d ω : ℝ) * |a ω| * ν ω {h} := by
        intro h
        simp only [μ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [abs_sum_of_pairwise_disjoint_support]
        · refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (hν_nonneg ω h)]
        · intro ω₁ ω₂ h₁ h₂
          have h1' : ν ω₁ {h} ≠ 0 := right_ne_zero_of_mul h₁
          have h2' : ν ω₂ {h} ≠ 0 := right_ne_zero_of_mul h₂
          rw [← MulAction.orbitRel.Quotient.mem_orbit.mp (hν_supp ω₁ h h1' x₀),
            ← MulAction.orbitRel.Quotient.mem_orbit.mp (hν_supp ω₂ h h2' x₀)]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← Finset.mul_sum]
      have hsum1 : ∑ h : Equiv.Perm X, ν ω {h} = 1 := by
        have habs : (∑ h : Equiv.Perm X, ν ω {h}) = ∑ h : Equiv.Perm X, |ν ω {h}| :=
          Finset.sum_congr rfl fun h _ ↦ (abs_of_nonneg (hν_nonneg ω h)).symm
        rw [habs, ← signedMeasure_totalVariation_real_univ, hν_tv ω]
      rw [hsum1, mul_one]
    have hd_sum : ∀ ω : Ω,
        (d ω : ℝ) = ∑ y : X, ω.orbit.indicator (fun _ : X × X ↦ (1 : ℝ)) (x₀, y) := by
      intro ω
      have hop := hν_op ω 1 x₀
      have h1 : permutantMeasureOp (ν ω) 1 x₀ = 1 := by
        rw [permutantMeasureOp_eval]
        have habs : ∀ h : Equiv.Perm X, ν ω {h} * (1 : BoundedFunction X) (h⁻¹ x₀) = |ν ω {h}| :=
          fun h ↦ by rw [lp.infty_coeFn_one, Pi.one_apply, mul_one, abs_of_nonneg (hν_nonneg ω h)]
        simp_rw [habs, ← signedMeasure_totalVariation_real_univ, hν_tv ω]
      rw [h1] at hop
      have hd_ne : (d ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd_pos ω; omega)
      have hmul := congrArg (fun r : ℝ ↦ (d ω : ℝ) * r) hop
      dsimp only at hmul
      rw [mul_one, ← mul_assoc, mul_one_div_cancel hd_ne, one_mul] at hmul
      simpa using hmul
    have hK_l1 : discreteTotalVariation μ = ∑ y : X, |K x₀ y| := by
      rw [hμ_tv]
      have hω_term : ∀ ω : Ω, (d ω : ℝ) * |a ω| =
          ∑ y : X, ω.orbit.indicator (fun p : X × X ↦ |K p.1 p.2|) (x₀, y) := by
        intro ω
        rw [hd_sum ω, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : (x₀, y) ∈ ω.orbit
        · simp [Set.indicator_of_mem hxy, ha_eq ω x₀ y hxy]
        · simp [Set.indicator_of_notMem hxy]
      simp_rw [hω_term]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single (⟦(x₀, y)⟧ : Ω)
        (fun ω _ hne ↦ Set.indicator_of_notMem
          (fun hmem ↦ hne (MulAction.orbitRel.Quotient.mem_orbit.mp hmem).symm) _)
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim),
        Set.indicator_of_mem (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)]
    let φsign : BoundedFunction X := BoundedFunction.ofFinite fun y ↦ if 0 ≤ K x₀ y then 1 else -1
    have hφsign_norm : ‖φsign‖ ≤ 1 := by
      refine (BoundedFunction.norm_le_iff_of_nonneg zero_le_one).mpr fun y ↦ ?_
      simp only [φsign, BoundedFunction.ofFinite_apply]; split_ifs <;> norm_num
    have hK_sign : ∑ y : X, |K x₀ y| = F φsign x₀ := by
      rw [hF_eval]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [φsign, BoundedFunction.ofFinite_apply]
      split_ifs with hpos
      · rw [mul_one, abs_of_nonneg hpos]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hpos)]
    calc
      discreteTotalVariation μ = ∑ y : X, |K x₀ y| := hK_l1
      _ = F φsign x₀ := hK_sign
      _ ≤ |F φsign x₀| := le_abs_self _
      _ ≤ ‖F φsign‖ := by
          simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (F φsign) x₀
      _ ≤ C * ‖φsign‖ := hC φsign
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hφsign_norm hC0
      _ = C := mul_one C
  · intro φ
    ext x
    rw [hF_eval φ x]
    simp only [μ, permutantMeasureOp_sum, permutantMeasureOp_smul, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hν_op]
    have hω_term : ∀ ω : Ω,
        (d ω : ℝ) * a ω * ((1 / (d ω : ℝ)) *
          ∑ y : X, ω.orbit.indicator (fun p : X × X ↦ φ p.2) (x, y)) =
        ∑ y : X, ω.orbit.indicator (fun p : X × X ↦ K p.1 p.2 * φ p.2) (x, y) := by
      intro ω
      have hd_ne : (d ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd_pos ω; omega)
      have hcancel : (d ω : ℝ) * a ω * (1 / (d ω : ℝ)) = a ω := by
        rw [mul_comm (d ω : ℝ) (a ω), mul_assoc, mul_one_div_cancel hd_ne, mul_one]
      rw [← mul_assoc, hcancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : (x, y) ∈ ω.orbit
      · simp [Set.indicator_of_mem hxy, ha_eq ω x y hxy]
      · simp [Set.indicator_of_notMem hxy]
    simp_rw [hω_term]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single (⟦(x, y)⟧ : Ω)
      (fun ω _ hne ↦ Set.indicator_of_notMem
        (fun hmem ↦ hne (MulAction.orbitRel.Quotient.mem_orbit.mp hmem).symm) _)
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim),
      Set.indicator_of_mem (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)]

/-- **Finite Permutant-Measure Representation Theorem (GEO form)**: on a finite transitive
`G`-set `X`, every `ℝ`-linear GEO for `(PerceptionPair.ofSubgroup X G,
PerceptionPair.ofSubgroup X G)` is represented by a `G`-permutant measure whose total variation
attains the exact uniform operator norm `boundedLinearOpNorm F`. -/
theorem exists_permutantMeasure_of_isGEO {X : Type*} [Finite X]
    (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X]
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction X)
    (hF : IsGEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G F)) :
    ∃ μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤,
      IsPermutantMeasure G μ ∧
        discreteTotalVariation μ = boundedLinearOpNorm F ∧
        ∀ φ : BoundedFunction X, F φ = permutantMeasureOp μ φ := by
  obtain ⟨μ, hμ, hle, hrepr⟩ := exists_permutantMeasure_of_isGEO_of_norm_le G F hF
    (boundedLinearOpNorm_nonneg F) (norm_apply_le_boundedLinearOpNorm F)
  refine ⟨μ, hμ, le_antisymm hle
    (boundedLinearOpNorm_le_of_bound F (discreteTotalVariation_nonneg μ) fun φ ↦ ?_), hrepr⟩
  rw [hrepr φ]
  exact norm_permutantMeasureOp_le μ φ

/-- **Finite Permutant-Measure Representation Theorem (GENEO form)**: on a finite transitive
`G`-set `X`, every `ℝ`-linear GENEO for `(PerceptionPair.ofSubgroup X G,
PerceptionPair.ofSubgroup X G)` is represented by a `G`-permutant measure of total variation
at most `1`. -/
theorem exists_permutantMeasure_of_isGENEO {X : Type*} [Finite X]
    (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X]
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction X)
    (hF : IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G F)) :
    ∃ μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤,
      IsPermutantMeasure G μ ∧ discreteTotalVariation μ ≤ 1 ∧
        ∀ φ : BoundedFunction X, F φ = permutantMeasureOp μ φ := by
  obtain ⟨hgeo, hlip⟩ := isGENEO_restrictFullOp_iff.mp hF
  obtain ⟨μ, hμ, hnorm, hrepr⟩ :=
    exists_permutantMeasure_of_isGEO G F (isGEO_restrictFullOp_iff.mpr hgeo)
  refine ⟨μ, hμ, hnorm.le.trans (boundedLinearOpNorm_le_of_bound F zero_le_one fun φ ↦ ?_), hrepr⟩
  simpa [dist_eq_norm] using hlip.dist_le_mul φ 0

/-- Full characterization of `ℝ`-linear GENEOs on a finite transitive `G`-set `X` via permutant
measures of total variation at most `1`. -/
theorem isGENEO_iff_exists_permutantMeasure {X : Type*} [Finite X]
    (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X]
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction X) :
    IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G F) ↔
      ∃ μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤,
        IsPermutantMeasure G μ ∧ discreteTotalVariation μ ≤ 1 ∧
          ∀ φ : BoundedFunction X, F φ = permutantMeasureOp μ φ := by
  refine ⟨exists_permutantMeasure_of_isGENEO G F, ?_⟩
  rintro ⟨μ, hμ, htv, hrepr⟩
  have hfeq : PerceptionPair.restrictFullOp G G F =
      PerceptionPair.restrictFullOp G G (permutantMeasureOp μ) := by
    ext φ
    exact congrArg (fun ψ : BoundedFunction X ↦ ψ _) (hrepr φ.1)
  rw [hfeq]
  exact permutantMeasureOp_isGENEO hμ htv

/-- Equivalent precomposition form of `isGENEO_iff_exists_permutantMeasure` using the inversion
pushforward `ν = permInvMeasure μ` (`F φ = ∑ᶠ h, ν {h} • φ ∘ h`). -/
theorem isGENEO_iff_exists_permutantMeasure_precomp {X : Type*} [Finite X]
    (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X]
    (F : BoundedFunction X →ₗ[ℝ] BoundedFunction X) :
    IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G F) ↔
      ∃ ν : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤,
        IsPermutantMeasure G ν ∧ discreteTotalVariation ν ≤ 1 ∧
          ∀ φ : BoundedFunction X,
            F φ = ∑ᶠ h : Equiv.Perm X, (ν {h}) • BoundedFunction.precomp h φ := by
  have := Fintype.ofFinite (Equiv.Perm X)
  rw [isGENEO_iff_exists_permutantMeasure G F]
  constructor
  · rintro ⟨μ, hμ, htv, hrepr⟩
    refine ⟨permInvMeasure μ, hμ.permInv, ?_, fun φ ↦ ?_⟩
    · simpa [permInvMeasure_totalVariation_real_univ] using htv
    · rw [hrepr φ, permutantMeasureOp_eq_sum_permInv, finsum_eq_sum_of_fintype]
  · rintro ⟨ν, hν, htv, hrepr⟩
    refine ⟨permInvMeasure ν, hν.permInv, ?_, fun φ ↦ ?_⟩
    · simpa [permInvMeasure_totalVariation_real_univ] using htv
    · rw [hrepr φ, permutantMeasureOp_eq_sum_permInv, permInvMeasure_permInvMeasure,
        finsum_eq_sum_of_fintype]

/-- Pointwise multiplication by the indicator `BoundedFunction.indicator s 1` as an `ℝ`-linear
operator on `BoundedFunction X`. -/
noncomputable def indicatorMulLinearMap {X : Type*} (s : Set X) :
    BoundedFunction X →ₗ[ℝ] BoundedFunction X where
  toFun φ := BoundedFunction.indicator s 1 * φ
  map_add' φ ψ := mul_add _ _ _
  map_smul' c φ := by simp

private lemma norm_indicatorMulLinearMap_le {X : Type*} (s : Set X) (φ : BoundedFunction X) :
    ‖indicatorMulLinearMap s φ‖ ≤ 1 * ‖φ‖ := by
  refine (BoundedFunction.norm_le_iff_of_nonneg (by positivity)).mpr fun x ↦ ?_
  classical
  simp only [indicatorMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk, lp.infty_coeFn_mul,
    Pi.mul_apply, BoundedFunction.indicator_apply, abs_mul, one_mul]
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx, abs_one, one_mul]
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero φ x
  · simp [Set.indicator_of_notMem hx, norm_nonneg]

private lemma indicatorMulLinearMap_isGENEO {X : Type*} (G : Subgroup (Equiv.Perm X))
    (s : Set X) (hs : ∀ g : G, g.1 ⁻¹' s = s) :
    IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp G G (indicatorMulLinearMap s)) := by
  rw [isGENEO_restrictFullOp_iff]
  refine ⟨fun φ g ↦ ?_,
    lipschitzWith_one_of_norm_le _ le_rfl (norm_indicatorMulLinearMap_le s)⟩
  simp only [MonoidHom.id_apply, indicatorMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    BoundedFunction.precomp_mul, BoundedFunction.precomp_indicator, hs g]

private lemma indicatorMulLinearMap_not_permutantMeasureOp {X : Type*} [Finite X]
    (s : Set X) {x₀ x₁ : X} (hx₀ : x₀ ∈ s) (hx₁ : x₁ ∉ s)
    (μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤) :
    ∃ φ : BoundedFunction X, indicatorMulLinearMap s φ ≠ permutantMeasureOp μ φ := by
  have := Fintype.ofFinite (Equiv.Perm X)
  refine ⟨1, fun h ↦ ?_⟩
  have h0 := congrArg (fun ψ : BoundedFunction X ↦ ψ x₀) h
  have h1 := congrArg (fun ψ : BoundedFunction X ↦ ψ x₁) h
  simp only [indicatorMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    BoundedFunction.indicator_apply, Set.indicator_of_mem hx₀,
    Set.indicator_of_notMem hx₁, lp.infty_coeFn_one, Pi.one_apply, mul_one,
    permutantMeasureOp_eval] at h0 h1
  exact zero_ne_one (h1.trans h0.symm)

/-- Coordinate projection onto `0 : Fin 2` in `BoundedFunction (Fin 2)`. -/
noncomputable def fin2Proj : BoundedFunction (Fin 2) →ₗ[ℝ] BoundedFunction (Fin 2) :=
  indicatorMulLinearMap {(0 : Fin 2)}

@[simp] theorem fin2Proj_apply_zero (φ : BoundedFunction (Fin 2)) : fin2Proj φ 0 = φ 0 := by
  simp [fin2Proj, indicatorMulLinearMap]

@[simp] theorem fin2Proj_apply_one (φ : BoundedFunction (Fin 2)) : fin2Proj φ 1 = 0 := by
  simp [fin2Proj, indicatorMulLinearMap]

/-- On `Fin 2` with the trivial subgroup `⊥`, the coordinate projection `fin2Proj` is a linear
GENEO that cannot be represented by any signed measure on `(Equiv.Perm (Fin 2), ⊤)`. -/
theorem not_representable_fin2_proj :
    IsGENEO (PerceptionPair.ofSubgroup (Fin 2) ⊥) (PerceptionPair.ofSubgroup (Fin 2) ⊥)
      (MonoidHom.id _) (PerceptionPair.restrictFullOp ⊥ ⊥ fin2Proj) ∧
    ∀ μ : @MeasureTheory.SignedMeasure (Equiv.Perm (Fin 2)) ⊤,
      ∃ φ : BoundedFunction (Fin 2), fin2Proj φ ≠ permutantMeasureOp μ φ := by
  refine ⟨indicatorMulLinearMap_isGENEO ⊥ {(0 : Fin 2)} fun g ↦ ?_, fun μ ↦
    indicatorMulLinearMap_not_permutantMeasureOp {(0 : Fin 2)}
      (Set.mem_singleton (0 : Fin 2)) (by simp : (1 : Fin 2) ∉ {(0 : Fin 2)}) μ⟩
  have hg : g.1 = 1 := Subgroup.mem_bot.mp g.2
  simp [hg]

/-- Sharpness of transitivity: whenever `G ≤ Equiv.Perm X` fails to act transitively on a finite
nonempty set `X`, the orbit indicator projection is a linear GENEO not representable by any
signed measure on `(Equiv.Perm X, ⊤)`. -/
theorem exists_linear_geneo_not_permutantMeasure_of_not_transitive {X : Type*} [Finite X]
    [Nonempty X] (G : Subgroup (Equiv.Perm X)) (hnt : ¬ MulAction.IsPretransitive G X) :
    ∃ F : BoundedFunction X →ₗ[ℝ] BoundedFunction X,
      IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
        (MonoidHom.id _) (PerceptionPair.restrictFullOp G G F) ∧
      ∀ μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤,
        ∃ φ : BoundedFunction X, F φ ≠ permutantMeasureOp μ φ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hex : ∃ x₁ : X, x₁ ∉ MulAction.orbit G x₀ := by
    by_contra h
    push Not at h
    exact hnt (MulAction.IsPretransitive.of_orbit fun x ↦ MulAction.mem_orbit_iff.mp (h x))
  obtain ⟨x₁, hx₁⟩ := hex
  refine ⟨indicatorMulLinearMap (MulAction.orbit G x₀),
    indicatorMulLinearMap_isGENEO G (MulAction.orbit G x₀) fun g ↦ ?_,
    indicatorMulLinearMap_not_permutantMeasureOp (MulAction.orbit G x₀)
      (MulAction.mem_orbit_self x₀) hx₁⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ MulAction.mem_orbit_of_mem_orbit g hx⟩
  have h1 : g⁻¹ • (g • x) ∈ MulAction.orbit G x₀ := MulAction.mem_orbit_of_mem_orbit g⁻¹ hx
  simpa using h1

/-- Necessity and sufficiency of transitivity: every `ℝ`-linear GENEO on `(ℝ^X, G)` is
representable by a `G`-permutant measure of total variation at most `1` if and only if `G` acts
transitively on `X`. -/
theorem isPretransitive_iff_forall_isGENEO_exists_permutantMeasure {X : Type*} [Finite X]
    [Nonempty X] (G : Subgroup (Equiv.Perm X)) :
    MulAction.IsPretransitive G X ↔
      ∀ F : BoundedFunction X →ₗ[ℝ] BoundedFunction X,
        IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup X G)
          (MonoidHom.id _) (PerceptionPair.restrictFullOp G G F) →
        ∃ μ : @MeasureTheory.SignedMeasure (Equiv.Perm X) ⊤,
          IsPermutantMeasure G μ ∧ discreteTotalVariation μ ≤ 1 ∧
            ∀ φ : BoundedFunction X, F φ = permutantMeasureOp μ φ := by
  refine ⟨fun _ F hF ↦ exists_permutantMeasure_of_isGENEO G F hF, fun h ↦ ?_⟩
  by_contra hnt
  obtain ⟨F, hF, hnorepr⟩ := exists_linear_geneo_not_permutantMeasure_of_not_transitive G hnt
  exact let ⟨μ, _, _, hrepr⟩ := h F hF; let ⟨φ, hne⟩ := hnorepr μ; hne (hrepr φ)

end TransitiveRepresentation

/-! ### Generalized Permutant Measures -/

section GeneralizedPermutantMeasures

/-- A finite signed measure `μ` on `(Y → X, ⊤)` is a *generalized permutant measure* with respect
to a group homomorphism `T : G →* K` (`G ≤ Equiv.Perm X`, `K ≤ Equiv.Perm Y`) if `μ` is invariant
under the twisted conjugation action `f ↦ g ∘ f ∘ T(g⁻¹)`. -/
@[expose]
def IsGenPermutantMeasure {X Y : Type*}
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K)
    (μ : @MeasureTheory.SignedMeasure (Y → X) ⊤) : Prop :=
  ∀ (g : G) (H : Set (Y → X)), μ ((fun f ↦ g.1 ∘ f ∘ (T g⁻¹).1) '' H) = μ H

theorem isGenPermutantMeasure_def {X Y : Type*}
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K)
    (μ : @MeasureTheory.SignedMeasure (Y → X) ⊤) :
    IsGenPermutantMeasure G K T μ =
      ∀ (g : G) (H : Set (Y → X)), μ ((fun f ↦ g.1 ∘ f ∘ (T g⁻¹).1) '' H) = μ H := rfl

/-- Singleton characterization of generalized permutant measures on finite mapping spaces. -/
theorem isGenPermutantMeasure_iff_singleton {X Y : Type*} [Finite X] [Finite Y]
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K)
    (μ : @MeasureTheory.SignedMeasure (Y → X) ⊤) :
    IsGenPermutantMeasure G K T μ ↔
      ∀ (g : G) (f : Y → X), μ {g.1 ∘ f ∘ (T g⁻¹).1} = μ {f} := by
  refine ⟨fun hμ g f ↦ ?_, fun hμ g H ↦ ?_⟩
  · simpa only [Set.image_singleton] using hμ g {f}
  · exact signedMeasure_image_eq_of_injective (twistConjEquiv T g).injective (hμ g) H

/-- Characterization of `IsGenPermutantMeasure G K T (signedMeasureOfFun w)` by twisted
conjugation invariance of `w`. -/
theorem isGenPermutantMeasure_signedMeasureOfFun_iff {X Y : Type*} [Finite X] [Finite Y]
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K)
    (w : (Y → X) → ℝ) :
    IsGenPermutantMeasure G K T (signedMeasureOfFun w) ↔
      ∀ (g : G) (f : Y → X), w (g.1 ∘ f ∘ (T g⁻¹).1) = w f := by
  simp only [isGenPermutantMeasure_iff_singleton, signedMeasureOfFun_singleton]

theorem isGenPermutantMeasure_zero {X Y : Type*}
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K) :
    IsGenPermutantMeasure G K T (0 : @MeasureTheory.SignedMeasure (Y → X) ⊤) :=
  fun _ _ ↦ rfl

theorem IsGenPermutantMeasure.add {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {μ ν : @MeasureTheory.SignedMeasure (Y → X) ⊤}
    (hμ : IsGenPermutantMeasure G K T μ) (hν : IsGenPermutantMeasure G K T ν) :
    IsGenPermutantMeasure G K T (μ + ν) :=
  fun g H ↦ by simp only [FunLike.coe_add, Pi.add_apply, hμ g H, hν g H]

theorem IsGenPermutantMeasure.neg {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {μ : @MeasureTheory.SignedMeasure (Y → X) ⊤} (hμ : IsGenPermutantMeasure G K T μ) :
    IsGenPermutantMeasure G K T (-μ) :=
  fun g H ↦ by simp only [FunLike.coe_neg, Pi.neg_apply, hμ g H]

theorem IsGenPermutantMeasure.sub {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {μ ν : @MeasureTheory.SignedMeasure (Y → X) ⊤}
    (hμ : IsGenPermutantMeasure G K T μ) (hν : IsGenPermutantMeasure G K T ν) :
    IsGenPermutantMeasure G K T (μ - ν) :=
  fun g H ↦ by simp only [FunLike.coe_sub, Pi.sub_apply, hμ g H, hν g H]

theorem IsGenPermutantMeasure.smul {X Y : Type*}
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {μ : @MeasureTheory.SignedMeasure (Y → X) ⊤} (c : ℝ)
    (hμ : IsGenPermutantMeasure G K T μ) :
    IsGenPermutantMeasure G K T (c • μ) :=
  fun g H ↦ by simp only [FunLike.coe_smul, Pi.smul_apply, hμ g H]

/-- The real vector subspace of generalized `T`-permutant measures on `(Y → X, ⊤)`. -/
def genPermutantMeasureSubmodule {X Y : Type*}
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K) :
    Submodule ℝ (@MeasureTheory.SignedMeasure (Y → X) ⊤) where
  carrier := { μ | IsGenPermutantMeasure G K T μ }
  zero_mem' := isGenPermutantMeasure_zero G K T
  add_mem' hμ hν := hμ.add hν
  smul_mem' c _ hμ := hμ.smul c

theorem IsGenPermutantMeasure.sup {X Y : Type*} [Finite X] [Finite Y]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {μ ν : @MeasureTheory.SignedMeasure (Y → X) ⊤}
    (hμ : IsGenPermutantMeasure G K T μ) (hν : IsGenPermutantMeasure G K T ν) :
    IsGenPermutantMeasure G K T (signedMeasureOfFun fun f ↦ max (μ {f}) (ν {f})) := by
  rw [isGenPermutantMeasure_signedMeasureOfFun_iff]
  exact fun g f ↦ by
    rw [(isGenPermutantMeasure_iff_singleton G K T μ).mp hμ g f,
      (isGenPermutantMeasure_iff_singleton G K T ν).mp hν g f]

theorem IsGenPermutantMeasure.inf {X Y : Type*} [Finite X] [Finite Y]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {μ ν : @MeasureTheory.SignedMeasure (Y → X) ⊤}
    (hμ : IsGenPermutantMeasure G K T μ) (hν : IsGenPermutantMeasure G K T ν) :
    IsGenPermutantMeasure G K T (signedMeasureOfFun fun f ↦ min (μ {f}) (ν {f})) := by
  rw [isGenPermutantMeasure_signedMeasureOfFun_iff]
  exact fun g f ↦ by
    rw [(isGenPermutantMeasure_iff_singleton G K T μ).mp hμ g f,
      (isGenPermutantMeasure_iff_singleton G K T ν).mp hν g f]

theorem IsGenPermutantMeasure.abs {X Y : Type*} [Finite X] [Finite Y]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {μ : @MeasureTheory.SignedMeasure (Y → X) ⊤} (hμ : IsGenPermutantMeasure G K T μ) :
    IsGenPermutantMeasure G K T (signedMeasureOfFun fun f ↦ |μ {f}|) := by
  rw [isGenPermutantMeasure_signedMeasureOfFun_iff]
  exact fun g f ↦ by rw [(isGenPermutantMeasure_iff_singleton G K T μ).mp hμ g f]

/-- The twisted-conjugation equivalence relation `GenPermutantRel T` on `Y → X` as a `Setoid`. -/
def genPermutantSetoid {X Y : Type*} {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} (T : G →* K) : Setoid (Y → X) where
  r := GenPermutantRel T
  iseqv := genPermutantRel_equivalence T

/-- Linear isomorphism identifying `genPermutantMeasureSubmodule G K T` with `ℝ^{X^Y / G}`. -/
noncomputable def genPermutantMeasureEquivFunQuot {X Y : Type*} [Finite X] [Finite Y]
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K) :
    genPermutantMeasureSubmodule G K T ≃ₗ[ℝ] (Quotient (genPermutantSetoid T) → ℝ) where
  toFun μ q := Quotient.liftOn' q (fun f ↦ μ.1 {f}) fun f₁ f₂ ⟨g, hg⟩ ↦ by
    subst hg
    exact ((isGenPermutantMeasure_iff_singleton G K T μ.1).mp μ.2 g f₁).symm
  invFun c := ⟨signedMeasureOfFun (fun f ↦ c ⟦f⟧),
    (isGenPermutantMeasure_signedMeasureOfFun_iff G K T _).mpr fun g f ↦
      congrArg c (Quotient.sound (s := genPermutantSetoid T) ⟨g, rfl⟩).symm⟩
  left_inv μ := Subtype.ext (signedMeasure_ext_singleton fun f ↦ signedMeasureOfFun_singleton _ f)
  right_inv c := funext fun q ↦ Quotient.inductionOn' q fun f ↦ signedMeasureOfFun_singleton _ f
  map_add' _ _ := funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  map_smul' _ _ := funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl

/-- The dimension of `genPermutantMeasureSubmodule G K T` equals the number of `β_T`-orbits in
`Y → X`. -/
theorem finrank_genPermutantMeasureSubmodule {X Y : Type*} [Finite X] [Finite Y]
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K) :
    Module.finrank ℝ (genPermutantMeasureSubmodule G K T) =
      Nat.card (Quotient (genPermutantSetoid T)) := by
  classical
  let _ : Fintype (Quotient (genPermutantSetoid T)) := Fintype.ofFinite _
  rw [(genPermutantMeasureEquivFunQuot G K T).finrank_eq, Module.finrank_pi,
    Nat.card_eq_fintype_card]

/-- Burnside's orbit-counting identity for `genPermutantMeasureSubmodule G K T` in `ℕ`. -/
theorem burnside_genPermutantMeasureSubmodule {X Y : Type*} [Finite X] [Finite Y]
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K) :
    Nat.card G * Module.finrank ℝ (genPermutantMeasureSubmodule G K T) =
      ∑ᶠ g : G, Nat.card { f : Y → X // twistConj T g f = f } := by
  rw [finrank_genPermutantMeasureSubmodule]
  exact burnside_quotient_card (twistConj T) (twistConj_one T)
    (fun g₁ g₂ f ↦ twistConj_mul T g₁ g₂ f) (genPermutantSetoid T) (fun _ _ ↦ Iff.rfl)

/-- Burnside's formula for `dim_ℝ GPM(T)` as the group-average fixed-point count. -/
theorem finrank_genPermutantMeasureSubmodule_eq_avg {X Y : Type*} [Finite X] [Finite Y]
    (G : Subgroup (Equiv.Perm X)) (K : Subgroup (Equiv.Perm Y)) (T : G →* K) :
    (Module.finrank ℝ (genPermutantMeasureSubmodule G K T) : ℝ) =
      ((Nat.card G : ℝ)⁻¹) *
        ∑ᶠ g : G, (Nat.card { f : Y → X // twistConj T g f = f } : ℝ) :=
  burnside_real_avg_of_nat (burnside_genPermutantMeasureSubmodule G K T)

/-- The linear operator `F_μ(φ) = ∑ f, μ({f}) • (φ ∘ f)` associated with a finite signed
measure `μ` on `(Y → X, ⊤)`. -/
noncomputable def genPermutantMeasureOp {X Y : Type*} [Finite X] [Finite Y]
    (μ : @MeasureTheory.SignedMeasure (Y → X) ⊤) :
    BoundedFunction X →ₗ[ℝ] BoundedFunction Y :=
  let _ : Fintype (Y → X) := Fintype.ofFinite (Y → X)
  { toFun := fun φ ↦ ∑ f : Y → X, (μ {f}) • BoundedFunction.precomp f φ
    map_add' := fun φ ψ ↦ by
      simp only [BoundedFunction.precomp_add, smul_add, Finset.sum_add_distrib]
    map_smul' := fun c φ ↦ by
      simp only [BoundedFunction.precomp_smul, RingHom.id_apply, Finset.smul_sum, smul_comm c] }

@[simp] theorem genPermutantMeasureOp_apply {X Y : Type*} [Finite X] [Finite Y] [Fintype (Y → X)]
    (μ : @MeasureTheory.SignedMeasure (Y → X) ⊤) (φ : BoundedFunction X) :
    genPermutantMeasureOp μ φ = ∑ f : Y → X, (μ {f}) • BoundedFunction.precomp f φ := by
  unfold genPermutantMeasureOp
  exact Finset.sum_congr (by ext f; simp) fun _ _ ↦ rfl

/-- Pointwise evaluation of `genPermutantMeasureOp μ φ` at `y : Y`. -/
theorem genPermutantMeasureOp_eval {X Y : Type*} [Finite X] [Finite Y] [Fintype (Y → X)]
    (μ : @MeasureTheory.SignedMeasure (Y → X) ⊤) (φ : BoundedFunction X) (y : Y) :
    genPermutantMeasureOp μ φ y = ∑ f : Y → X, μ {f} * φ (f y) := by
  simp only [genPermutantMeasureOp_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, BoundedFunction.precomp_apply]

/-- Every generalized `T`-permutant measure induces an `ℝ`-linear GEO from
`PerceptionPair.ofSubgroup X G` to `PerceptionPair.ofSubgroup Y K` with respect to `T`. -/
theorem genPermutantMeasureOp_isGEO {X Y : Type*} [Finite X] [Finite Y]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {μ : @MeasureTheory.SignedMeasure (Y → X) ⊤} (hμ : IsGenPermutantMeasure G K T μ) :
    IsGEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup Y K) T
      (PerceptionPair.restrictFullOp G K (genPermutantMeasureOp μ)) := by
  have := Fintype.ofFinite (Y → X)
  rw [isGEO_restrictFullOp_iff (T := T)]
  intro φ ⟨g, hg⟩
  let g₀ : G := ⟨g, hg⟩
  ext y
  simp only [genPermutantMeasureOp_eval, BoundedFunction.precomp_apply]
  rw [Fintype.sum_equiv (twistConjEquiv T g₀) _ _ fun f ↦ ?_]
  have hT : (T g₀⁻¹).1 ((T g₀).1 y) = y := twistConj_T_inv_apply T g₀ y
  change μ {f} * φ (g₀.1 (f y)) =
    μ {g₀.1 ∘ f ∘ (T g₀⁻¹).1} * φ (g₀.1 (f ((T g₀⁻¹).1 ((T g₀).1 y))))
  rw [hT, (isGenPermutantMeasure_iff_singleton G K T μ).mp hμ g₀ f]

/-- Uniform operator-norm bound
`‖genPermutantMeasureOp μ φ‖ ≤ discreteTotalVariation μ * ‖φ‖`. -/
theorem norm_genPermutantMeasureOp_le {X Y : Type*} [Finite X] [Finite Y]
    (μ : @MeasureTheory.SignedMeasure (Y → X) ⊤) (φ : BoundedFunction X) :
    ‖genPermutantMeasureOp μ φ‖ ≤ discreteTotalVariation μ * ‖φ‖ := by
  have := Fintype.ofFinite (Y → X)
  rw [genPermutantMeasureOp_apply, signedMeasure_totalVariation_real_univ, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (BoundedFunction.norm_precomp_le f φ) (abs_nonneg _)

/-- Every generalized `T`-permutant measure with total variation at most `1` induces a linear
GENEO from `PerceptionPair.ofSubgroup X G` to `PerceptionPair.ofSubgroup Y K` wrt `T`. -/
theorem genPermutantMeasureOp_isGENEO {X Y : Type*} [Finite X] [Finite Y]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {μ : @MeasureTheory.SignedMeasure (Y → X) ⊤} (hμ : IsGenPermutantMeasure G K T μ)
    (hnorm : discreteTotalVariation μ ≤ 1) :
    IsGENEO (PerceptionPair.ofSubgroup X G) (PerceptionPair.ofSubgroup Y K) T
      (PerceptionPair.restrictFullOp G K (genPermutantMeasureOp μ)) := by
  rw [isGENEO_restrictFullOp_iff (T := T)]
  exact ⟨isGEO_restrictFullOp_iff (T := T) |>.mp (genPermutantMeasureOp_isGEO hμ),
    lipschitzWith_one_of_norm_le (genPermutantMeasureOp μ) hnorm (norm_genPermutantMeasureOp_le μ)⟩

end GeneralizedPermutantMeasures

end PaperLib.EquivariantOperator
