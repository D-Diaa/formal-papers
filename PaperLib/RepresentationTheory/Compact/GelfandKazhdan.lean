module

public import PaperLib.Algebra.PolynomialIdentity.StandardIdentity
public import PaperLib.RepresentationTheory.Compact.GelfandPair
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.RepresentationTheory.Algebra.Burnside
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Gelfand–Kazhdan Involution Criterion, Cartan Double-Coset Symmetry, and Godement $n$-Commutativity

This module establishes the Gelfand–Kazhdan involution commutativity criterion for group convolution
algebras on unimodular locally compact and compact topological groups, proves Cartan's real
singular-value and transpose double-coset symmetry for $(\mathrm{GL}_n(\mathbb{R}),
\mathrm{O}(n))$, and develops $n$-commutativity (`TauCeti.IsNCommutative`) together with the
Amitsur–Levitzki $2 \times 2$ theorem, staircase matrix lower bounds, and the finite-dimensional
Godement multiplicity bound via Burnside's density theorem.

## Main declarations

* **Abstract Gelfand–Kazhdan trick**: `TauCeti.mul_comm_of_antiInv`,
  `TauCeti.mul_comm_of_hom_eq_antiHom`, `TauCeti.IsConjInvariant`,
  `TauCeti.involutiveHomeomorph`.
* **Unimodular Haar invariance & Haar convolution criteria**:
  `MeasureTheory.IsUnimodularGroup.isMulRightInvariant_of_regular`,
  `MeasureTheory.IsUnimodularGroup.isInvInvariant_of_regular`,
  `MeasureTheory.Measure.measurePreserving_of_aut_finiteOrder`,
  `MeasureTheory.IsUnimodularGroup.measurePreserving_of_antiAut_finiteOrder`,
  `MeasureTheory.IsUnimodularGroup.measurePreserving_of_antiInv`,
  `TauCeti.IsBiInvariant.haarConv`, `TauCeti.IsConjInvariant.haarConv`,
  `TauCeti.haarConv_comp_aut`, `TauCeti.haarConv_comp_antiAut`,
  `TauCeti.haarConv_comp_antiInv`, `TauCeti.haarConv_comm_of_biInvariant_antiInv`,
  `TauCeti.haarConv_comm_of_biInvariant_antiInv_of_isUnimodularGroup`,
  `TauCeti.haarConv_comm_of_conjInvariant_aut_antiAut`.
* **Compact-group Gelfand–Kazhdan criterion**:
  `TauCeti.measurePreserving_haarProb_of_antiInv`, `TauCeti.continuousConv_comp_antiInv`,
  `TauCeti.continuousConv_comm_of_antiInv`, `TauCeti.isCompactGelfandPair_of_antiInv`,
  `TauCeti.finrank_invariants_le_one_of_antiInv`.
* **Matrix transpose anti-involution & Cartan $K A K$ symmetry**:
  `TauCeti.glTranspose`, `TauCeti.orthogonalGLSubgroup`,
  `TauCeti.glTranspose_mem_orthogonalGLSubgroup_iff`,
  `TauCeti.exists_orthogonal_svd_real`,
  `TauCeti.exists_orthogonal_transpose_eq_mul_mul`,
  `TauCeti.exists_orthogonalGLSubgroup_glTranspose_eq_mul_mul`,
  `TauCeti.exists_orthogonal_transpose_eq_mul_mul_fin_two`.
* **$n$-commutativity & finite-dimensional Godement bound**:
  `TauCeti.IsNCommutative`, `TauCeti.isNCommutative_zero_iff`,
  `TauCeti.isNCommutative_one_iff`, `TauCeti.IsNCommutative.mono`,
  `TauCeti.IsNCommutative.of_ringHom_surjective`, `TauCeti.IsNCommutative.of_algHom_surjective`,
  `TauCeti.IsNCommutative.subalgebra`, `TauCeti.IsNCommutative.prod`,
  `TauCeti.isNCommutative_mulOpposite_iff`, `TauCeti.isNCommutative_two_matrix_fin_two`,
  `TauCeti.not_isNCommutative_matrix_of_lt`, `TauCeti.not_isNCommutative_end_of_lt_finrank`,
  `TauCeti.finrank_le_of_isNCommutative_of_isSimple`,
  `TauCeti.finrank_le_of_compressed_standardIdentity_eq_zero`.
* **Nontrivial witnesses**: `TauCeti.isCompactGelfandPair_diagonal_of_antiInv`,
  `TauCeti.isCompactGelfandPair_permFinThree_swap01`,
  `TauCeti.isNCommutative_two_matrix_fin_two_rat`,
  `TauCeti.not_isNCommutative_two_matrix_fin_three_rat`,
  `TauCeti.not_isNCommutative_one_matrix_fin_two_rat`,
  `TauCeti.exists_nontrivial_isNCommutative_and_not`,
  `TauCeti.godement_finrank_witness_matrix_fin_two_complex`.
-/

@[expose] public section

open MeasureTheory
open scoped CompactlySupported ENNReal Matrix

/-! ### 1. Abstract Gelfand–Kazhdan Trick and Conjugation-Invariant Functions -/

namespace TauCeti

section AbstractGelfandTrick

/-- **Gelfand's abstract anti-involution trick**: if a map `τ : A → A` reverses multiplication on
`(x, y)` and fixes `x`, `y`, and `x * y`, then `x` and `y` commute. -/
theorem mul_comm_of_antiInv {A : Type*} [Mul A] {τ : A → A} {x y : A}
    (hanti : τ (x * y) = τ y * τ x) (hx : τ x = x) (hy : τ y = y) (hxy : τ (x * y) = x * y) :
    x * y = y * x := by rw [← hxy, hanti, hx, hy]

/-- **Two-map Gelfand–Kazhdan trick**: if `σ : A → A` is injective and multiplicative on `(y, x)`,
`τ : A → A` is anti-multiplicative on `(x, y)`, and `τ` agrees with `σ` on `x`, `y`, and `x * y`,
then `x` and `y` commute. -/
theorem mul_comm_of_hom_eq_antiHom {A : Type*} [Mul A] {σ τ : A → A} {x y : A}
    (hσ_inj : Function.Injective σ) (hσ_mul : σ (y * x) = σ y * σ x)
    (hτ_anti : τ (x * y) = τ y * τ x) (hx : τ x = σ x) (hy : τ y = σ y)
    (hxy : τ (x * y) = σ (x * y)) : x * y = y * x :=
  hσ_inj <| by rw [← hxy, hτ_anti, hx, hy, ← hσ_mul]

/-- A function `f : G → E` is *`K`-conjugation-invariant* if `f (k * g * k⁻¹) = f g` for all
`g : G` and `k : K`. -/
def IsConjInvariant {G E : Type*} [Group G] (K : Subgroup G) (f : G → E) : Prop :=
  ∀ (g : G) (k : K), f ((k : G) * g * (k : G)⁻¹) = f g

/-- Definitional characterization of `TauCeti.IsConjInvariant`. -/
theorem isConjInvariant_def {G E : Type*} [Group G] (K : Subgroup G) (f : G → E) :
    IsConjInvariant K f = ∀ (g : G) (k : K), f ((k : G) * g * (k : G)⁻¹) = f g := rfl

/-- Characterization of `TauCeti.IsConjInvariant`. -/
@[simp, grind =] theorem isConjInvariant_iff {G E : Type*} [Group G] {K : Subgroup G} {f : G → E} :
    IsConjInvariant K f ↔ ∀ (g : G) (k : K), f ((k : G) * g * (k : G)⁻¹) = f g := Iff.rfl

/-- Every class function is `K`-conjugation-invariant for every subgroup `K ≤ G`. -/
theorem IsClassFunction.isConjInvariant {G E : Type*} [Group G] {f : G → E}
    (hf : IsClassFunction f) (K : Subgroup G) : IsConjInvariant K f :=
  fun g k ↦ isClassFunction_iff.mp hf g (k : G)

/-- `⊤`-conjugation-invariance coincides with being a class function. -/
theorem isConjInvariant_top_iff_isClassFunction {G E : Type*} [Group G] {f : G → E} :
    IsConjInvariant (⊤ : Subgroup G) f ↔ IsClassFunction f :=
  ⟨fun h ↦ isClassFunction_iff.mpr fun g u ↦ h g ⟨u, trivial⟩, fun h ↦ h.isConjInvariant ⊤⟩

/-- Every `K`-bi-invariant function is `K`-conjugation-invariant. -/
theorem IsBiInvariant.isConjInvariant {G E : Type*} [Group G] {K : Subgroup G} {f : G → E}
    (hf : IsBiInvariant K f) : IsConjInvariant K f :=
  fun g k ↦ by simpa [Subgroup.coe_inv] using hf.apply g k k⁻¹

/-- A continuous involutive self-map `ι : α → α` upgrades to a self-inverse homeomorphism
`α ≃ₜ α`. -/
def involutiveHomeomorph {α : Type*} [TopologicalSpace α] (ι : α → α)
    (hinv : Function.Involutive ι) (hcont : Continuous ι) : α ≃ₜ α where
  toFun := ι
  invFun := ι
  left_inv := hinv
  right_inv := hinv
  continuous_toFun := hcont
  continuous_invFun := hcont

/-- Definitional unfolding of `TauCeti.involutiveHomeomorph`. -/
theorem involutiveHomeomorph_def {α : Type*} [TopologicalSpace α] (ι : α → α)
    (hinv : Function.Involutive ι) (hcont : Continuous ι) :
    (involutiveHomeomorph ι hinv hcont : α → α) = ι := rfl

/-- Pointwise evaluation of `TauCeti.involutiveHomeomorph`. -/
@[simp, grind =] theorem involutiveHomeomorph_apply {α : Type*} [TopologicalSpace α] (ι : α → α)
    (hinv : Function.Involutive ι) (hcont : Continuous ι) (x : α) :
    involutiveHomeomorph ι hinv hcont x = ι x := rfl

/-- `TauCeti.involutiveHomeomorph` is its own inverse. -/
@[simp, grind =] theorem involutiveHomeomorph_symm {α : Type*} [TopologicalSpace α] (ι : α → α)
    (hinv : Function.Involutive ι) (hcont : Continuous ι) :
    (involutiveHomeomorph ι hinv hcont).symm = involutiveHomeomorph ι hinv hcont := rfl

end AbstractGelfandTrick

end TauCeti

/-! ### 2. Unimodular Haar Bridges and Gelfand–Kazhdan Convolution Criteria -/

private lemma antiAut_map_one {G : Type*} [Group G] {τ : G → G}
    (hanti : ∀ x y, τ (x * y) = τ y * τ x) : τ 1 = 1 :=
  mul_left_cancel (by calc τ 1 * τ 1 = τ (1 * 1) := (hanti 1 1).symm
    _ = τ 1 * 1 := by simp)

private lemma antiAut_map_inv {G : Type*} [Group G] {τ : G → G}
    (hanti : ∀ x y, τ (x * y) = τ y * τ x) (x : G) : τ x⁻¹ = (τ x)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by rw [← hanti, inv_mul_cancel, antiAut_map_one hanti]

private lemma aut_map_one {G : Type*} [Group G] {σ : G → G}
    (hmul : ∀ x y, σ (x * y) = σ x * σ y) : σ 1 = 1 :=
  mul_left_cancel (by calc σ 1 * σ 1 = σ (1 * 1) := (hmul 1 1).symm
    _ = σ 1 * 1 := by simp)

private lemma aut_map_inv {G : Type*} [Group G] {σ : G → G}
    (hmul : ∀ x y, σ (x * y) = σ x * σ y) (x : G) : σ x⁻¹ = (σ x)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by rw [← hmul, mul_inv_cancel, aut_map_one hmul]

private lemma map_iterate_eq_pow_smul {α : Type*} [MeasurableSpace α] {f : α → α}
    (hf : Measurable f) {μ : Measure α} {c : ℝ≥0∞} (hmap : μ.map f = c • μ) :
    ∀ n : ℕ, μ.map f^[n] = c ^ n • μ
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ', ← Measure.map_map hf (hf.iterate n),
      map_iterate_eq_pow_smul hf hmap n, Measure.map_smul _ hf.aemeasurable, hmap, smul_smul,
      pow_succ]

namespace MeasureTheory

section UnimodularHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Every regular left Haar measure on a unimodular locally compact group is right-invariant. -/
theorem IsUnimodularGroup.isMulRightInvariant_of_regular
    (huni : IsUnimodularGroup G) (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ g, huni g, one_smul]

/-- Every regular left Haar measure on a unimodular locally compact group is inversion-invariant. -/
theorem IsUnimodularGroup.isInvInvariant_of_regular
    (huni : IsUnimodularGroup G) (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    μ.IsInvInvariant where
  inv_eq_self := by
    rw [Measure.inv_eq_withDensity_modularCharacter_of_regular μ]
    have h1 : (fun x : G ↦ (Measure.modularCharacter x : ℝ≥0∞)) = (1 : G → ℝ≥0∞) :=
      funext fun x ↦ by rw [huni x]; simp
    rw [h1, withDensity_one]

private theorem measurePreserving_of_regular_leftInvariant_finiteOrder
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (e : G ≃ₜ G)
    (hleft : (μ.map e).IsMulLeftInvariant) {n : ℕ} (hn : 0 < n) (hord : (e : G → G)^[n] = id) :
    MeasurePreserving e μ μ := by
  have _ : (μ.map e).Regular := Measure.Regular.map e
  let c : ℝ≥0∞ := Measure.haarScalarFactor (μ.map e) μ
  have hc : μ.map e = c • μ := Measure.isMulLeftInvariant_eq_smul_of_regular (μ.map e) μ
  have hiter : μ = c ^ n • μ := by
    have h := map_iterate_eq_pow_smul e.continuous.measurable hc n
    simpa [hord] using h
  let K : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  have hK : c ^ n * μ K = 1 ^ n * μ K := by
    conv_rhs => rw [one_pow, one_mul, hiter]
    simp
  have hc_pow : c ^ n = 1 ^ n :=
    (ENNReal.mul_left_inj (Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
      K.isCompact.measure_lt_top.ne).mp hK
  have hc1 : c = 1 := (ENNReal.pow_right_strictMono hn.ne').injective hc_pow
  exact ⟨e.continuous.measurable, by rw [hc, hc1, one_smul]⟩

/-- Every continuous finite-order group automorphism of a locally compact group preserves every
regular left Haar measure. -/
theorem Measure.measurePreserving_of_aut_finiteOrder
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (e : G ≃ₜ G)
    (hmul : ∀ x y, e (x * y) = e x * e y) {m : ℕ} (hm : 0 < m) (hord : (e : G → G)^[m] = id) :
    MeasurePreserving e μ μ := by
  have hleft : (μ.map e).IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.map_map (measurable_const_mul g) e.continuous.measurable]
    have hcomp : (fun x : G ↦ g * x) ∘ e = e ∘ (fun x : G ↦ e.symm g * x) := by
      ext x; simp [hmul]
    rw [hcomp, ← Measure.map_map e.continuous.measurable (measurable_const_mul (e.symm g)),
      map_mul_left_eq_self μ (e.symm g)]⟩
  exact measurePreserving_of_regular_leftInvariant_finiteOrder μ e hleft hm hord

/-- Every continuous finite-order group anti-automorphism of a unimodular locally compact group
preserves every regular left Haar measure. -/
theorem IsUnimodularGroup.measurePreserving_of_antiAut_finiteOrder
    (huni : IsUnimodularGroup G) (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (e : G ≃ₜ G)
    (hanti : ∀ x y, e (x * y) = e y * e x) {n : ℕ} (hn : 0 < n) (hord : (e : G → G)^[n] = id) :
    MeasurePreserving e μ μ := by
  have _ : μ.IsMulRightInvariant := huni.isMulRightInvariant_of_regular μ
  have hleft : (μ.map e).IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.map_map (measurable_const_mul g) e.continuous.measurable]
    have hcomp : (fun x : G ↦ g * x) ∘ e = e ∘ (fun x : G ↦ x * e.symm g) := by
      ext x; simp [hanti]
    rw [hcomp, ← Measure.map_map e.continuous.measurable (measurable_mul_const (e.symm g)),
      map_mul_right_eq_self μ (e.symm g)]⟩
  exact measurePreserving_of_regular_leftInvariant_finiteOrder μ e hleft hn hord

/-- Every continuous involutive anti-automorphism of a unimodular locally compact group preserves
every regular left Haar measure. -/
theorem IsUnimodularGroup.measurePreserving_of_antiInv
    (huni : IsUnimodularGroup G) (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {ι : G → G}
    (hanti : ∀ x y, ι (x * y) = ι y * ι x) (hinv : Function.Involutive ι)
    (hcont : Continuous ι) : MeasurePreserving ι μ μ :=
  huni.measurePreserving_of_antiAut_finiteOrder μ (TauCeti.involutiveHomeomorph ι hinv hcont)
    hanti (by omega : 0 < 2) (funext fun x ↦ by simp [Function.iterate_succ, hinv x])

end UnimodularHaar

end MeasureTheory

namespace TauCeti

section HaarConvolutionGelfandKazhdan

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- `K`-bi-invariant functions in `C_c(G, ℂ)` are closed under left-invariant Haar convolution. -/
theorem IsBiInvariant.haarConv (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    {K : Subgroup G} {f g : C_c(G, ℂ)} (hf : IsBiInvariant K f) (hg : IsBiInvariant K g) :
    IsBiInvariant K (MeasureTheory.haarConv μ f g) := by
  rw [isBiInvariant_iff]
  intro x k₁ k₂
  rw [MeasureTheory.haarConv_apply, MeasureTheory.haarConv_apply,
    ← integral_mul_left_eq_self
      (fun t ↦ f t * g (t⁻¹ * ((k₁ : G) * x * (k₂ : G)))) (k₁ : G)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [show ((k₁ : G) * w)⁻¹ * ((k₁ : G) * x * (k₂ : G)) = (w⁻¹ * x) * (k₂ : G) by group,
    hf.mul_left w k₁, hg.mul_right (w⁻¹ * x) k₂]

/-- `K`-conjugation-invariant functions in `C_c(G, ℂ)` are closed under bi-invariant Haar
convolution. -/
theorem IsConjInvariant.haarConv (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {K : Subgroup G} {f g : C_c(G, ℂ)}
    (hf : IsConjInvariant K f) (hg : IsConjInvariant K g) :
    IsConjInvariant K (MeasureTheory.haarConv μ f g) := fun x k ↦ by
  rw [MeasureTheory.haarConv_apply, MeasureTheory.haarConv_apply,
    ← integral_mul_left_eq_self
      (fun t ↦ f t * g (t⁻¹ * ((k : G) * x * (k : G)⁻¹))) (k : G),
    ← integral_mul_right_eq_self
      (fun w ↦ f ((k : G) * w) * g (((k : G) * w)⁻¹ * ((k : G) * x * (k : G)⁻¹))) (k : G)⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [show ((k : G) * (w * (k : G)⁻¹)) = (k : G) * w * (k : G)⁻¹ by group,
    show ((k : G) * w * (k : G)⁻¹)⁻¹ * ((k : G) * x * (k : G)⁻¹) =
      (k : G) * (w⁻¹ * x) * (k : G)⁻¹ by group,
    hf w k, hg (w⁻¹ * x) k]

/-- Precomposition by a measure-preserving homeomorphic group automorphism is an algebra
endomorphism of `(C_c(G, ℂ), haarConv μ)`. -/
theorem haarConv_comp_aut (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (e : G ≃ₜ G) (hmul : ∀ x y, e (x * y) = e x * e y) (hmp : MeasurePreserving e μ μ)
    (f g : C_c(G, ℂ)) :
    MeasureTheory.haarConv μ (f.comp e.toCocompactMap) (g.comp e.toCocompactMap) =
      (MeasureTheory.haarConv μ f g).comp e.toCocompactMap := by
  ext x
  change MeasureTheory.haarConv μ (f.comp e.toCocompactMap) (g.comp e.toCocompactMap) x =
    MeasureTheory.haarConv μ f g (e x)
  rw [MeasureTheory.haarConv_apply, MeasureTheory.haarConv_apply]
  have hrewrite : (fun t : G ↦ (f.comp e.toCocompactMap) t * (g.comp e.toCocompactMap) (t⁻¹ * x)) =
      fun t : G ↦ f (e t) * g ((e t)⁻¹ * e x) :=
    funext fun t ↦ by
      change f (e t) * g (e (t⁻¹ * x)) = f (e t) * g ((e t)⁻¹ * e x)
      rw [hmul, aut_map_inv hmul]
  rw [hrewrite]
  exact hmp.integral_comp e.measurableEmbedding (fun u : G ↦ f u * g (u⁻¹ * e x))

/-- Precomposition by a measure-preserving homeomorphic group anti-automorphism reverses
convolution on `(C_c(G, ℂ), haarConv μ)` whenever `μ` is left- and inversion-invariant. -/
theorem haarConv_comp_antiAut (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (e : G ≃ₜ G)
    (hanti : ∀ x y, e (x * y) = e y * e x) (hmp : MeasurePreserving e μ μ) (f g : C_c(G, ℂ)) :
    MeasureTheory.haarConv μ (f.comp e.toCocompactMap) (g.comp e.toCocompactMap) =
      (MeasureTheory.haarConv μ g f).comp e.toCocompactMap := by
  ext x
  change MeasureTheory.haarConv μ (f.comp e.toCocompactMap) (g.comp e.toCocompactMap) x =
    MeasureTheory.haarConv μ g f (e x)
  rw [MeasureTheory.haarConv_apply, MeasureTheory.haarConv_apply]
  have hrewrite : (fun t : G ↦ (f.comp e.toCocompactMap) t * (g.comp e.toCocompactMap) (t⁻¹ * x)) =
      fun t : G ↦ f (e t) * g (e x * (e t)⁻¹) :=
    funext fun t ↦ by
      change f (e t) * g (e (t⁻¹ * x)) = f (e t) * g (e x * (e t)⁻¹)
      rw [hanti, antiAut_map_inv hanti]
  rw [hrewrite, hmp.integral_comp e.measurableEmbedding (fun u : G ↦ f u * g (e x * u⁻¹)),
    ← integral_inv_eq_self (fun u : G ↦ f u * g (e x * u⁻¹)) μ]
  simp_rw [inv_inv]
  rw [← integral_mul_left_eq_self (fun w : G ↦ f w⁻¹ * g (e x * w)) (e x)⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [show ((e x)⁻¹ * v)⁻¹ = v⁻¹ * e x by group, show e x * ((e x)⁻¹ * v) = v by group, mul_comm]

/-- **Anti-involution reversal law for Haar convolution**: for a continuous involutive
anti-automorphism `ι : G → G` preserving a left- and inversion-invariant measure `μ`,
`(f ∘ ι) ⋆_μ (g ∘ ι) = (g ⋆_μ f) ∘ ι` on `C_c(G, ℂ)`. -/
theorem haarConv_comp_antiInv (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {ι : G → G}
    (hanti : ∀ x y, ι (x * y) = ι y * ι x) (hinv : Function.Involutive ι) (hcont : Continuous ι)
    (hmp : MeasurePreserving ι μ μ) (f g : C_c(G, ℂ)) :
    MeasureTheory.haarConv μ
        (f.comp (involutiveHomeomorph ι hinv hcont).toCocompactMap)
        (g.comp (involutiveHomeomorph ι hinv hcont).toCocompactMap) =
      (MeasureTheory.haarConv μ g f).comp (involutiveHomeomorph ι hinv hcont).toCocompactMap :=
  haarConv_comp_antiAut μ (involutiveHomeomorph ι hinv hcont) hanti hmp f g

/-- **Gelfand–Kazhdan involution commutativity criterion for Haar convolution**: if a continuous
involutive anti-automorphism `ι : G → G` preserves a left- and inversion-invariant measure `μ` and
maps every element `g ∈ G` into its double coset `K g K`, then `haarConv μ` is commutative on
`K`-bi-invariant functions in `C_c(G, ℂ)`. -/
theorem haarConv_comm_of_biInvariant_antiInv (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {K : Subgroup G} {ι : G → G}
    (hanti : ∀ x y, ι (x * y) = ι y * ι x) (hinv : Function.Involutive ι) (hcont : Continuous ι)
    (hmp : MeasurePreserving ι μ μ)
    (hcoset : ∀ g : G, ∃ k₁ k₂ : K, ι g = (k₁ : G) * g * (k₂ : G))
    {f g : C_c(G, ℂ)} (hf : IsBiInvariant K f) (hg : IsBiInvariant K g) :
    MeasureTheory.haarConv μ f g = MeasureTheory.haarConv μ g f := by
  let e := involutiveHomeomorph ι hinv hcont
  have hfix : ∀ {φ : C_c(G, ℂ)}, IsBiInvariant K φ → φ.comp e.toCocompactMap = φ := by
    intro φ hφ
    ext x
    obtain ⟨k₁, k₂, hk⟩ := hcoset x
    change φ (ι x) = φ x
    rw [hk]
    exact hφ.apply x k₁ k₂
  have hrev := haarConv_comp_antiInv μ hanti hinv hcont hmp f g
  rw [hfix hf, hfix hg, hfix (hg.haarConv μ hf)] at hrev
  exact hrev

/-- **Unimodular Gelfand–Kazhdan involution criterion**: on a unimodular locally compact group `G`
with a regular left Haar measure `μ`, any continuous involutive anti-automorphism `ι` preserving
every `K`-double coset automatically preserves `μ` and forces `haarConv μ` to be commutative on
`K`-bi-invariant functions in `C_c(G, ℂ)`. -/
theorem haarConv_comm_of_biInvariant_antiInv_of_isUnimodularGroup [LocallyCompactSpace G]
    (huni : MeasureTheory.IsUnimodularGroup G) (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {K : Subgroup G} {ι : G → G} (hanti : ∀ x y, ι (x * y) = ι y * ι x)
    (hinv : Function.Involutive ι) (hcont : Continuous ι)
    (hcoset : ∀ g : G, ∃ k₁ k₂ : K, ι g = (k₁ : G) * g * (k₂ : G))
    {f g : C_c(G, ℂ)} (hf : IsBiInvariant K f) (hg : IsBiInvariant K g) :
    MeasureTheory.haarConv μ f g = MeasureTheory.haarConv μ g f := by
  have _ : μ.IsInvInvariant := huni.isInvInvariant_of_regular μ
  have hmp : MeasurePreserving ι μ μ := huni.measurePreserving_of_antiInv μ hanti hinv hcont
  exact haarConv_comm_of_biInvariant_antiInv μ hanti hinv hcont hmp hcoset hf hg

/-- **Two-map Gelfand–Kazhdan criterion for `K`-conjugation-invariant functions**: on a unimodular
locally compact group `G` with regular left Haar measure `μ`, if `σ, τ : G ≃ₜ G` are finite-order
homeomorphisms such that `σ` is an automorphism, `τ` is an anti-automorphism, and for every
`g : G` there exists `k : K` with `k * σ g * k⁻¹ = τ g`, then `haarConv μ` is commutative on
`K`-conjugation-invariant functions in `C_c(G, ℂ)`. -/
theorem haarConv_comm_of_conjInvariant_aut_antiAut [LocallyCompactSpace G]
    (huni : MeasureTheory.IsUnimodularGroup G) (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {K : Subgroup G} (σ τ : G ≃ₜ G)
    (hσ_mul : ∀ x y, σ (x * y) = σ x * σ y) {m : ℕ} (hm : 0 < m) (hσ_ord : (σ : G → G)^[m] = id)
    (hτ_anti : ∀ x y, τ (x * y) = τ y * τ x) {n : ℕ} (hn : 0 < n) (hτ_ord : (τ : G → G)^[n] = id)
    (hconj : ∀ g : G, ∃ k : K, (k : G) * σ g * (k : G)⁻¹ = τ g)
    {f g : C_c(G, ℂ)} (hf : IsConjInvariant K f) (hg : IsConjInvariant K g) :
    MeasureTheory.haarConv μ f g = MeasureTheory.haarConv μ g f := by
  have _ : μ.IsMulRightInvariant := huni.isMulRightInvariant_of_regular μ
  have _ : μ.IsInvInvariant := huni.isInvInvariant_of_regular μ
  have hmpσ : MeasurePreserving σ μ μ :=
    MeasureTheory.Measure.measurePreserving_of_aut_finiteOrder μ σ hσ_mul hm hσ_ord
  have hmpτ : MeasurePreserving τ μ μ :=
    huni.measurePreserving_of_antiAut_finiteOrder μ τ hτ_anti hn hτ_ord
  have heq_comp : ∀ {φ : C_c(G, ℂ)}, IsConjInvariant K φ →
      φ.comp τ.toCocompactMap = φ.comp σ.toCocompactMap := by
    intro φ hφ
    ext x
    obtain ⟨k, hk⟩ := hconj x
    change φ (τ x) = φ (σ x)
    rw [← hk]
    exact hφ (σ x) k
  have h1 : (MeasureTheory.haarConv μ f g).comp σ.toCocompactMap =
      (MeasureTheory.haarConv μ g f).comp σ.toCocompactMap := by
    calc (MeasureTheory.haarConv μ f g).comp σ.toCocompactMap
        = MeasureTheory.haarConv μ (f.comp σ.toCocompactMap) (g.comp σ.toCocompactMap) :=
            (haarConv_comp_aut μ σ hσ_mul hmpσ f g).symm
      _ = MeasureTheory.haarConv μ (f.comp τ.toCocompactMap) (g.comp τ.toCocompactMap) := by
            rw [heq_comp hf, heq_comp hg]
      _ = (MeasureTheory.haarConv μ g f).comp τ.toCocompactMap :=
            haarConv_comp_antiAut μ τ hτ_anti hmpτ f g
      _ = (MeasureTheory.haarConv μ g f).comp σ.toCocompactMap :=
            heq_comp (hg.haarConv μ hf)
  ext x
  have hx := DFunLike.congr_fun h1 (σ.symm x)
  change MeasureTheory.haarConv μ f g (σ (σ.symm x)) =
    MeasureTheory.haarConv μ g f (σ (σ.symm x)) at hx
  simpa using hx

end HaarConvolutionGelfandKazhdan

/-! ### 3. Compact-Group Gelfand–Kazhdan Criterion and Multiplicity-Free Corollary -/

section CompactGelfandKazhdan

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Every continuous involutive anti-automorphism of a compact topological group preserves the
normalized Haar probability measure `haarProb G`. -/
theorem measurePreserving_haarProb_of_antiInv {ι : G → G}
    (hanti : ∀ x y, ι (x * y) = ι y * ι x) (hinv : Function.Involutive ι)
    (hcont : Continuous ι) :
    MeasurePreserving ι (haarProb G) (haarProb G) := by
  refine ⟨hcont.measurable, ?_⟩
  have hleft : ((haarProb G).map ι).IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.map_map (measurable_const_mul g) hcont.measurable]
    have hcomp : (fun x : G ↦ g * x) ∘ ι = ι ∘ (fun x : G ↦ x * ι g) := by
      ext x; simp [hanti, hinv g]
    rw [hcomp, ← Measure.map_map hcont.measurable (measurable_mul_const (ι g)),
      map_mul_right_eq_self (haarProb G) (ι g)]⟩
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ (haarProb G) <| by
    rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ]

/-- **Anti-involution reversal law for continuous convolution on compact groups**: for any
continuous involutive anti-automorphism `ι : G → G` and `f, g : C(G, 𝕜)`,
`(f ∘ ι) * (g ∘ ι) = (g * f) ∘ ι`. -/
theorem continuousConv_comp_antiInv {𝕜 : Type*} [RCLike 𝕜] {ι : G → G}
    (hanti : ∀ x y, ι (x * y) = ι y * ι x) (hinv : Function.Involutive ι)
    (hcont : Continuous ι) (f g : C(G, 𝕜)) :
    continuousConv (f.comp ⟨ι, hcont⟩) (g.comp ⟨ι, hcont⟩) =
      (continuousConv g f).comp ⟨ι, hcont⟩ := by
  let e := involutiveHomeomorph ι hinv hcont
  have hmp : MeasurePreserving e (haarProb G) (haarProb G) :=
    measurePreserving_haarProb_of_antiInv hanti hinv hcont
  ext x
  change continuousConv (f.comp ⟨ι, hcont⟩) (g.comp ⟨ι, hcont⟩) x = continuousConv g f (ι x)
  rw [continuousConv_apply_eq_integral_inv_mul, continuousConv_apply_eq_integral_inv_mul]
  have hrewrite : (fun z : G ↦ (f.comp ⟨ι, hcont⟩) z * (g.comp ⟨ι, hcont⟩) (z⁻¹ * x)) =
      fun z : G ↦ f (e z) * g (e x * (e z)⁻¹) :=
    funext fun z ↦ by
      change f (ι z) * g (ι (z⁻¹ * x)) = f (ι z) * g (ι x * (ι z)⁻¹)
      rw [hanti, antiAut_map_inv hanti]
  rw [hrewrite, hmp.integral_comp e.measurableEmbedding (fun u : G ↦ f u * g (e x * u⁻¹)),
    ← integral_inv_eq_self (fun u : G ↦ f u * g (e x * u⁻¹)) (haarProb G)]
  simp_rw [inv_inv]
  rw [← integral_mul_left_eq_self (fun w : G ↦ f w⁻¹ * g (e x * w)) (e x)⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [e, involutiveHomeomorph_apply]
  rw [show ((ι x)⁻¹ * v)⁻¹ = v⁻¹ * ι x by group, show ι x * ((ι x)⁻¹ * v) = v by group, mul_comm]

/-- **Gelfand–Kazhdan involution commutativity criterion for `TauCeti.continuousConv`**: if a
continuous involutive anti-automorphism `ι : G → G` preserves every `K`-double coset, then
`continuousConv` is commutative on continuous `K`-bi-invariant functions. -/
theorem continuousConv_comm_of_antiInv {𝕜 : Type*} [RCLike 𝕜] {K : Subgroup G} {ι : G → G}
    (hanti : ∀ x y, ι (x * y) = ι y * ι x) (hinv : Function.Involutive ι)
    (hcont : Continuous ι) (hcoset : ∀ g : G, ∃ k₁ k₂ : K, ι g = (k₁ : G) * g * (k₂ : G))
    {f g : C(G, 𝕜)} (hf : IsBiInvariant K f) (hg : IsBiInvariant K g) :
    continuousConv f g = continuousConv g f := by
  have hfix : ∀ {φ : C(G, 𝕜)}, IsBiInvariant K φ → φ.comp ⟨ι, hcont⟩ = φ := by
    intro φ hφ
    ext x
    obtain ⟨k₁, k₂, hk⟩ := hcoset x
    change φ (ι x) = φ x
    rw [hk]
    exact hφ.apply x k₁ k₂
  have hrev := continuousConv_comp_antiInv hanti hinv hcont f g
  rw [hfix hf, hfix hg, hfix (hg.continuousConv hf)] at hrev
  exact hrev

/-- **Compact Gelfand pair criterion via an anti-involution**: if `G` is a compact topological
group and `ι : G → G` is a continuous involutive anti-automorphism mapping every `g : G` into its
`K`-double coset `K g K`, then `(G, K)` is a compact Gelfand pair. -/
theorem isCompactGelfandPair_of_antiInv {K : Subgroup G} {ι : G → G}
    (hanti : ∀ x y, ι (x * y) = ι y * ι x) (hinv : Function.Involutive ι)
    (hcont : Continuous ι) (hcoset : ∀ g : G, ∃ k₁ k₂ : K, ι g = (k₁ : G) * g * (k₂ : G)) :
    IsCompactGelfandPair G K :=
  isCompactGelfandPair_iff.mpr fun _ _ hf hg ↦
    continuousConv_comm_of_antiInv hanti hinv hcont hcoset hf hg

/-- **Multiplicity-free corollary of the compact Gelfand–Kazhdan criterion**: if `K ≤ G` is a
closed subgroup of a compact topological group `G` admitting a continuous involutive
anti-automorphism preserving every `K`-double coset, then every finite-dimensional irreducible
continuous unitary representation `(π, V)` of `G` satisfies `dim_ℂ V^K ≤ 1`. -/
theorem finrank_invariants_le_one_of_antiInv {K : Subgroup G} (hK : IsClosed (K : Set G))
    {ι : G → G} (hanti : ∀ x y, ι (x * y) = ι y * ι x) (hinv : Function.Involutive ι)
    (hcont : Continuous ι) (hcoset : ∀ g : G, ∃ k₁ k₂ : K, ι g = (k₁ : G) * g * (k₂ : G))
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (hu : π.IsUnitary)
    (hirr : π.toRepresentation.IsIrreducible) :
    Module.finrank ℂ ((π.restrict K.subtype).invariants) ≤ 1 :=
  (isCompactGelfandPair_iff_forall_finrank_invariants_le_one_of_isClosed hK).mp
    (isCompactGelfandPair_of_antiInv hanti hinv hcont hcoset) V π hπ hu hirr

end CompactGelfandKazhdan

/-! ### 4. Matrix Transpose Anti-Involution and Real Cartan Double-Coset Symmetry -/

section MatrixTransposeAndCartan

variable {n F : Type*} [Fintype n] [DecidableEq n] [CommRing F]

/-- Matrix transposition `g ↦ gᵀ` on `Matrix.GeneralLinearGroup n F`. -/
def glTranspose (g : GL n F) : GL n F where
  val := (g : Matrix n n F)ᵀ
  inv := ((g⁻¹ : GL n F) : Matrix n n F)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Definitional unfolding of the matrix underlying `TauCeti.glTranspose`. -/
theorem glTranspose_def (g : GL n F) : (glTranspose g : Matrix n n F) = (g : Matrix n n F)ᵀ := rfl

/-- Matrix coercion of `TauCeti.glTranspose`. -/
@[simp, grind =] theorem coe_glTranspose (g : GL n F) :
    (glTranspose g : Matrix n n F) = (g : Matrix n n F)ᵀ := rfl

/-- `TauCeti.glTranspose` is an anti-automorphism of `GL n F`. -/
@[simp] theorem glTranspose_mul (a b : GL n F) :
    glTranspose (a * b) = glTranspose b * glTranspose a :=
  Units.ext (Matrix.transpose_mul (a : Matrix n n F) (b : Matrix n n F))

/-- `TauCeti.glTranspose` is an involution on `GL n F`. -/
@[simp] theorem glTranspose_involutive (g : GL n F) : glTranspose (glTranspose g) = g :=
  Units.ext (Matrix.transpose_transpose (g : Matrix n n F))

/-- `TauCeti.glTranspose` fixes every invertible diagonal matrix in `GL n F`. -/
theorem glTranspose_eq_self_of_diagonal {g : GL n F} {d : n → F}
    (hg : (g : Matrix n n F) = Matrix.diagonal d) : glTranspose g = g :=
  Units.ext <| by
    change (g : Matrix n n F)ᵀ = (g : Matrix n n F)
    rw [hg, Matrix.diagonal_transpose]

variable (n F) in
/-- The orthogonal group `O(n, F)` viewed as a subgroup of `GL n F`. -/
def orthogonalGLSubgroup : Subgroup (GL n F) where
  carrier := {g : GL n F | (g : Matrix n n F) ∈ Matrix.orthogonalGroup n F}
  mul_mem' {a b} ha hb := by
    change (a * b : Matrix n n F) ∈ Matrix.orthogonalGroup n F
    exact (Matrix.orthogonalGroup n F).mul_mem ha hb
  one_mem' := by
    change ((1 : GL n F) : Matrix n n F) ∈ Matrix.orthogonalGroup n F
    simp
  inv_mem' {a} ha := by
    change ((a⁻¹ : GL n F) : Matrix n n F) ∈ Matrix.orthogonalGroup n F
    have hinv : ((a⁻¹ : GL n F) : Matrix n n F) = (a : Matrix n n F)ᵀ := by
      have h1 : (a : Matrix n n F)ᵀ * (a : Matrix n n F) = 1 :=
        (Matrix.mem_orthogonalGroup_iff' n F).mp ha
      calc ((a⁻¹ : GL n F) : Matrix n n F)
          = ((a : Matrix n n F)ᵀ * (a : Matrix n n F)) * ((a⁻¹ : GL n F) : Matrix n n F) := by
              rw [h1, Matrix.one_mul]
        _ = (a : Matrix n n F)ᵀ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [hinv, Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' n F).mp ha

/-- Membership characterization for `TauCeti.orthogonalGLSubgroup`. -/
@[simp, grind =] theorem mem_orthogonalGLSubgroup_iff (g : GL n F) :
    g ∈ orthogonalGLSubgroup n F ↔ (g : Matrix n n F) ∈ Matrix.orthogonalGroup n F := Iff.rfl

/-- `TauCeti.glTranspose` preserves `TauCeti.orthogonalGLSubgroup n F`. -/
theorem glTranspose_mem_orthogonalGLSubgroup_iff (g : GL n F) :
    glTranspose g ∈ orthogonalGLSubgroup n F ↔ g ∈ orthogonalGLSubgroup n F := by
  rw [mem_orthogonalGLSubgroup_iff, mem_orthogonalGLSubgroup_iff, coe_glTranspose,
    Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose, ← Matrix.mem_orthogonalGroup_iff']

end MatrixTransposeAndCartan

section RealCartanSymmetry

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posDef_transpose_mul_self_of_gl (g : GL n ℝ) :
    ((g : Matrix n n ℝ)ᵀ * (g : Matrix n n ℝ)).PosDef := by
  let A : Matrix n n ℝ := g
  have hH : (Aᵀ * A).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
  have hAx_ne : A *ᵥ x ≠ 0 := by
    intro hzero
    apply hx
    have h1 := congrArg (((g⁻¹ : GL n ℝ) : Matrix n n ℝ) *ᵥ ·) hzero
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hdot : star x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot, dotProduct]
  obtain ⟨i, hi⟩ : ∃ i, (A *ᵥ x) i ≠ 0 := Function.ne_iff.mp hAx_ne
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- **Real Cartan / singular value decomposition on `GL n ℝ`**: every `g : GL n ℝ` factors as
`g = V * diagonal σ * Uᵀ` with `U, V ∈ O(n, ℝ)` and strictly positive singular values `σ i > 0`. -/
theorem exists_orthogonal_svd_real (g : GL n ℝ) :
    ∃ (U V : Matrix.orthogonalGroup n ℝ) (σ : n → ℝ),
      (∀ i, 0 < σ i) ∧
      (g : Matrix n n ℝ) = (V : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ := by
  let A : Matrix n n ℝ := g
  have hpd : (Aᵀ * A).PosDef := posDef_transpose_mul_self_of_gl g
  have hH : (Aᵀ * A).IsHermitian := hpd.isHermitian
  let U : Matrix.orthogonalGroup n ℝ := hH.eigenvectorUnitary
  let ev : n → ℝ := hH.eigenvalues
  let σ : n → ℝ := fun i ↦ Real.sqrt (ev i)
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hpd.eigenvalues_pos i)
  let D : Matrix n n ℝ := Matrix.diagonal σ
  let Dinv : Matrix n n ℝ := Matrix.diagonal fun i ↦ (σ i)⁻¹
  have hDD : D * D = Matrix.diagonal ev := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hpd.eigenvalues_pos i).le
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j; · subst hij; simp [(hσ_pos i).ne']
    · simp [hij]
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j; · subst hij; simp [(hσ_pos i).ne']
    · simp [hij]
  have hspec : Aᵀ * A = (U : Matrix n n ℝ) * Matrix.diagonal ev * (U : Matrix n n ℝ)ᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hU_orth' : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp U.2
  have hU_orth : (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff n ℝ).mp U.2
  let Vmat : Matrix n n ℝ := A * (U : Matrix n n ℝ) * Dinv
  have hV_mem : Vmat ∈ Matrix.orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have hVtr : Vmatᵀ = Dinv * (U : Matrix n n ℝ)ᵀ * Aᵀ := by
      simp [Vmat, Dinv, Matrix.transpose_mul, Matrix.mul_assoc]
    calc Vmatᵀ * Vmat
        = Dinv * ((U : Matrix n n ℝ)ᵀ * (Aᵀ * A) * (U : Matrix n n ℝ)) * Dinv := by
            rw [hVtr]; simp [Vmat, Matrix.mul_assoc]
      _ = Dinv * ((U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) * Matrix.diagonal ev *
            ((U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ))) * Dinv := by
            rw [hspec]; simp [Matrix.mul_assoc]
      _ = (Dinv * D) * (D * Dinv) := by
            rw [hU_orth', Matrix.one_mul, Matrix.mul_one, ← hDD]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, hDDinv, Matrix.one_mul]
  refine ⟨U, ⟨Vmat, hV_mem⟩, σ, hσ_pos, ?_⟩
  change A = Vmat * D * (U : Matrix n n ℝ)ᵀ
  calc A = A * ((U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ) := by rw [hU_orth, Matrix.mul_one]
    _ = A * (U : Matrix n n ℝ) * (Dinv * D) * (U : Matrix n n ℝ)ᵀ := by
          rw [hDinvD, Matrix.mul_one, Matrix.mul_assoc]
    _ = Vmat * D * (U : Matrix n n ℝ)ᵀ := by simp [Vmat, Matrix.mul_assoc]

/-- **Cartan transpose double-coset symmetry on `GL n ℝ` (matrix form)**: for every `g : GL n ℝ`,
there exist `k₁, k₂ ∈ O(n, ℝ)` (in fact `k₁ = k₂`) such that `gᵀ = k₁ * g * k₂`. -/
theorem exists_orthogonal_transpose_eq_mul_mul (g : GL n ℝ) :
    ∃ k₁ k₂ : Matrix.orthogonalGroup n ℝ,
      (g : Matrix n n ℝ)ᵀ = (k₁ : Matrix n n ℝ) * (g : Matrix n n ℝ) * (k₂ : Matrix n n ℝ) := by
  obtain ⟨U, V, σ, _, hsvd⟩ := exists_orthogonal_svd_real g
  let K : Matrix.orthogonalGroup n ℝ := U * star V
  have hK : (K : Matrix n n ℝ) = (U : Matrix n n ℝ) * (V : Matrix n n ℝ)ᵀ := by
    simp [K, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hV_orth' : (V : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp V.2
  have hU_orth' : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp U.2
  refine ⟨K, K, ?_⟩; rw [hsvd, hK]
  calc ((V : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ)ᵀ
      = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (U : Matrix n n ℝ) * ((V : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ)) * Matrix.diagonal σ *
          ((U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ)) * (V : Matrix n n ℝ)ᵀ := by
          rw [hV_orth', hU_orth', Matrix.mul_one, Matrix.mul_one]
    _ = (U : Matrix n n ℝ) * (V : Matrix n n ℝ)ᵀ *
          ((V : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ) *
          ((U : Matrix n n ℝ) * (V : Matrix n n ℝ)ᵀ) := by simp [Matrix.mul_assoc]

/-- **Cartan transpose double-coset symmetry in `GL n ℝ`**: every `g : GL n ℝ` satisfies
`glTranspose g = k₁ * g * k₂` for some `k₁, k₂ : orthogonalGLSubgroup n ℝ`. -/
theorem exists_orthogonalGLSubgroup_glTranspose_eq_mul_mul (g : GL n ℝ) :
    ∃ k₁ k₂ : orthogonalGLSubgroup n ℝ, glTranspose g = (k₁ : GL n ℝ) * g * (k₂ : GL n ℝ) := by
  obtain ⟨k₁, k₂, hk⟩ := exists_orthogonal_transpose_eq_mul_mul g
  let toGL : Matrix.orthogonalGroup n ℝ → orthogonalGLSubgroup n ℝ := fun k ↦
    ⟨⟨k.1, k.1ᵀ, (Matrix.mem_orthogonalGroup_iff n ℝ).mp k.2,
      (Matrix.mem_orthogonalGroup_iff' n ℝ).mp k.2⟩, k.2⟩
  exact ⟨toGL k₁, toGL k₂, Units.ext hk⟩

/-- **Cartan transpose double-coset symmetry for `(GL₂(ℝ), O(2))`**: every `g : GL (Fin 2) ℝ`
satisfies `gᵀ = k₁ * g * k₂` for some `k₁, k₂ : Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem exists_orthogonal_transpose_eq_mul_mul_fin_two (g : GL (Fin 2) ℝ) :
    ∃ k₁ k₂ : Matrix.orthogonalGroup (Fin 2) ℝ,
      (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
        (k₁ : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
          (k₂ : Matrix (Fin 2) (Fin 2) ℝ) :=
  exists_orthogonal_transpose_eq_mul_mul g

end RealCartanSymmetry

/-! ### 5. $n$-Commutativity, Amitsur–Levitzki $n = 2$, and the Godement Bound -/

section NCommutativity

/-- An associative ring `A` is *`n`-commutative* (in the Amitsur–Levitzki / Godement sense) if the
degree-`2n` standard alternating polynomial `Algebra.standardIdentity (2 * n)` vanishes
identically on `A`. -/
def IsNCommutative (n : ℕ) (A : Type*) [Ring A] : Prop :=
  ∀ x : Fin (2 * n) → A, Algebra.standardIdentity (2 * n) x = 0

/-- Definitional unfolding of `TauCeti.IsNCommutative`. -/
theorem isNCommutative_def (n : ℕ) (A : Type*) [Ring A] :
    IsNCommutative n A = ∀ x : Fin (2 * n) → A, Algebra.standardIdentity (2 * n) x = 0 := rfl

/-- Characterization of `TauCeti.IsNCommutative`. -/
@[simp, grind =] theorem isNCommutative_iff (n : ℕ) (A : Type*) [Ring A] :
    IsNCommutative n A ↔ ∀ x : Fin (2 * n) → A, Algebra.standardIdentity (2 * n) x = 0 := Iff.rfl

/-- A ring `A` is `0`-commutative iff it is subsingleton (`1 = 0`). -/
theorem isNCommutative_zero_iff (A : Type*) [Ring A] : IsNCommutative 0 A ↔ Subsingleton A := by
  rw [isNCommutative_iff]
  refine ⟨fun h ↦ subsingleton_of_zero_eq_one ?_, fun _ x ↦ Subsingleton.elim _ _⟩
  simpa using (h Fin.elim0).symm

/-- A ring `A` is `1`-commutative iff its multiplication is commutative. -/
theorem isNCommutative_one_iff (A : Type*) [Ring A] :
    IsNCommutative 1 A ↔ ∀ x y : A, x * y = y * x := by
  rw [isNCommutative_iff]
  refine ⟨fun h a b ↦ sub_eq_zero.mp ?_, fun h x ↦ ?_⟩
  · simpa using h ![a, b]
  · change Algebra.standardIdentity 2 x = 0
    rw [Algebra.standardIdentity_two, h (x 0) (x 1), sub_self]

/-- Every commutative ring is `n`-commutative for every `n ≥ 1`. -/
theorem isNCommutative_of_commRing (A : Type*) [CommRing A] {n : ℕ} (hn : 1 ≤ n) :
    IsNCommutative n A := fun x ↦ Algebra.standardIdentity_eq_zero_of_commRing (by omega) x

/-- Upward monotonicity of `TauCeti.IsNCommutative`: if `n ≤ m` and `A` is `n`-commutative, then
`A` is `m`-commutative. -/
theorem IsNCommutative.mono {A : Type*} [Ring A] {n m : ℕ} (hnm : n ≤ m)
    (h : IsNCommutative n A) : IsNCommutative m A :=
  fun x ↦ Algebra.standardIdentity_eq_zero_of_le (by omega) h x

/-- Surjective ring homomorphisms preserve `n`-commutativity. -/
theorem IsNCommutative.of_ringHom_surjective {A B : Type*} [Ring A] [Ring B] {n : ℕ}
    (f : A →+* B) (hf : Function.Surjective f) (h : IsNCommutative n A) : IsNCommutative n B := by
  intro y
  choose x hx using fun i ↦ hf (y i)
  have hcomp : f ∘ x = y := funext hx
  rw [← hcomp, ← f.map_standardIdentity, h x, map_zero]

/-- Surjective algebra homomorphisms preserve `n`-commutativity. -/
theorem IsNCommutative.of_algHom_surjective {R A B : Type*} [CommSemiring R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] {n : ℕ} (f : A →ₐ[R] B) (hf : Function.Surjective f)
    (h : IsNCommutative n A) : IsNCommutative n B := h.of_ringHom_surjective f.toRingHom hf

/-- Injective ring homomorphisms reflect `n`-commutativity. -/
theorem IsNCommutative.of_ringHom_injective {A B : Type*} [Ring A] [Ring B] {n : ℕ}
    (f : A →+* B) (hf : Function.Injective f) (h : IsNCommutative n B) : IsNCommutative n A :=
  fun x ↦ hf <| by rw [f.map_standardIdentity, h (f ∘ x), map_zero]

/-- Subrings of an `n`-commutative ring are `n`-commutative. -/
theorem IsNCommutative.subring {A : Type*} [Ring A] {n : ℕ}
    (h : IsNCommutative n A) (S : Subring A) : IsNCommutative n S :=
  h.of_ringHom_injective S.subtype Subtype.val_injective

/-- Subalgebras of an `n`-commutative algebra over a commutative ring are `n`-commutative. -/
theorem IsNCommutative.subalgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (h : IsNCommutative n A) (S : Subalgebra R A) : IsNCommutative n S :=
  h.of_ringHom_injective S.val.toRingHom Subtype.val_injective

/-- Binary products of `n`-commutative rings are `n`-commutative. -/
theorem IsNCommutative.prod {A B : Type*} [Ring A] [Ring B] {n : ℕ}
    (hA : IsNCommutative n A) (hB : IsNCommutative n B) : IsNCommutative n (A × B) := by
  intro x; ext
  · change (RingHom.fst A B) (Algebra.standardIdentity (2 * n) x) = 0
    rw [(RingHom.fst A B).map_standardIdentity, hA]
  · change (RingHom.snd A B) (Algebra.standardIdentity (2 * n) x) = 0
    rw [(RingHom.snd A B).map_standardIdentity, hB]

/-- Arbitrary products of `n`-commutative rings are `n`-commutative. -/
theorem IsNCommutative.pi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] {n : ℕ}
    (hA : ∀ i, IsNCommutative n (A i)) : IsNCommutative n (∀ i, A i) := by
  intro x; ext i
  change (Pi.evalRingHom A i) (Algebra.standardIdentity (2 * n) x) = 0
  rw [(Pi.evalRingHom A i).map_standardIdentity, hA i]

/-- A ring `A` is `n`-commutative iff its opposite ring `Aᵐᵒᵖ` is `n`-commutative. -/
theorem isNCommutative_mulOpposite_iff (n : ℕ) (A : Type*) [Ring A] :
    IsNCommutative n Aᵐᵒᵖ ↔ IsNCommutative n A := by
  refine ⟨fun hop x ↦ ?_, fun hA x ↦ ?_⟩
  · have h := congrArg MulOpposite.unop (hop (MulOpposite.op ∘ x))
    rw [Algebra.unop_standardIdentity_op, MulOpposite.unop_zero] at h
    have hsign : ((-1 : ℤ) ^ (2 * n * (2 * n - 1) / 2)) •
        (((-1 : ℤ) ^ (2 * n * (2 * n - 1) / 2)) • Algebra.standardIdentity (2 * n) x) = 0 := by
      rw [h, smul_zero]
    rwa [smul_smul, ← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow, one_smul] at hsign
  · apply MulOpposite.unop_injective
    have hx : x = MulOpposite.op ∘ (MulOpposite.unop ∘ x) := funext fun i ↦ by simp
    rw [hx, Algebra.unop_standardIdentity_op, hA, smul_zero, MulOpposite.unop_zero]

/-- **Amitsur–Levitzki theorem in size two**: `Matrix (Fin 2) (Fin 2) R` is `2`-commutative over
every commutative ring `R`. -/
theorem isNCommutative_two_matrix_fin_two (R : Type*) [CommRing R] :
    IsNCommutative 2 (Matrix (Fin 2) (Fin 2) R) := Matrix.standardIdentity_four_fin_two

/-- **Staircase lower bound for matrix rings**: over any nontrivial ring `R`,
`Matrix (Fin d) (Fin d) R` is not `n`-commutative whenever `n < d`. -/
theorem not_isNCommutative_matrix_of_lt (R : Type*) [Ring R] [Nontrivial R] {n d : ℕ}
    (hnd : n < d) : ¬ IsNCommutative n (Matrix (Fin d) (Fin d) R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [isNCommutative_zero_iff]; intro hsub
    have h01 : (1 : Matrix (Fin d) (Fin d) R) = 0 := Subsingleton.elim 1 0
    have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) R ↦ M ⟨0, hnd⟩ ⟨0, hnd⟩) h01
    simp at hentry
  · intro hcomm
    obtain ⟨M, hM⟩ :=
      Matrix.exists_standardIdentity_ne_zero_of_lt_two_mul R (n := d) (d := 2 * n)
        (by omega) (by omega)
    exact hM (hcomm M)

/-- Over any field `k`, `Module.End k V` is not `n`-commutative whenever
`n < Module.finrank k V`. -/
theorem not_isNCommutative_end_of_lt_finrank (k V : Type*) [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {n : ℕ} (hn : n < Module.finrank k V) :
    ¬ IsNCommutative n (Module.End k V) := by
  intro hcomm
  let e : Module.End k V ≃ₐ[k] Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
    LinearMap.toMatrixAlgEquiv (Module.finBasis k V)
  exact not_isNCommutative_matrix_of_lt k hn (hcomm.of_algHom_surjective e.toAlgHom e.surjective)

/-- **Finite-dimensional Godement bound**: if an `n`-commutative associative `k`-algebra `A` acts
irreducibly on a finite-dimensional vector space `V` over an algebraically closed field `k`, then
`Module.finrank k V ≤ n`. -/
theorem finrank_le_of_isNCommutative_of_isSimple
    {k A V : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [FiniteDimensional k V] [IsSimpleModule A V] {n : ℕ} (hcomm : IsNCommutative n A) :
    Module.finrank k V ≤ n := by
  by_contra hlt; push Not at hlt
  have hEnd : IsNCommutative n (Module.End k V) :=
    hcomm.of_algHom_surjective (Algebra.lsmul k k V)
      PaperLib.IsSimpleModule.lsmul_surjective_of_isAlgClosed
  exact not_isNCommutative_end_of_lt_finrank k V hlt hEnd

private lemma map_nonempty_list_prod {A B : Type*} [Monoid A] [Monoid B] (Φ : A → B)
    (hmul : ∀ a b, Φ (a * b) = Φ a * Φ b) :
    ∀ {l : List A}, l ≠ [] → Φ l.prod = (l.map Φ).prod
  | [], h => (h rfl).elim
  | [a], _ => by simp
  | a :: b :: t, _ =>
    calc Φ (a :: b :: t).prod = Φ (a * (b :: t).prod) := by rw [List.prod_cons]
      _ = Φ a * Φ (b :: t).prod := hmul a (b :: t).prod
      _ = Φ a * ((b :: t).map Φ).prod := by
            rw [map_nonempty_list_prod Φ hmul (List.cons_ne_nil b t)]
      _ = ((a :: b :: t).map Φ).prod := rfl

/-- **Compressed-operator Godement dimension bound**: if `P : V →L[ℂ] V` is an idempotent
continuous projection onto a finite-dimensional subspace `S ≤ V` and `Algebra.standardIdentity
(2 * n)` (`1 ≤ n`) vanishes on all `2n`-tuples of `P`-compressed operators `T = P ∘L T ∘L P`, then
`Module.finrank ℂ S ≤ n`. -/
theorem finrank_le_of_compressed_standardIdentity_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {S : Submodule ℂ V} [FiniteDimensional ℂ S]
    (P : V →L[ℂ] V) (hP_mem : ∀ v, P v ∈ S) (hP_id : ∀ v ∈ S, P v = v)
    (hP_idem : P.comp P = P) {n : ℕ} (hn : 1 ≤ n)
    (hstd : ∀ f : Fin (2 * n) → (V →L[ℂ] V),
      (∀ i, f i = P.comp ((f i).comp P)) → Algebra.standardIdentity (2 * n) f = 0) :
    Module.finrank ℂ S ≤ n := by
  by_contra hlt; push Not at hlt
  set d := Module.finrank ℂ S; set b := Module.finBasis ℂ S
  let P_toS : V →L[ℂ] S := P.codRestrict S hP_mem
  let Φ : Matrix (Fin d) (Fin d) ℂ → (V →L[ℂ] V) := fun M ↦
    S.subtypeL.comp ((Matrix.toLin b b M).toContinuousLinearMap.comp P_toS)
  have hΦ_apply (M : Matrix (Fin d) (Fin d) ℂ) (v : V) :
      Φ M v = (Matrix.toLin b b M ⟨P v, hP_mem v⟩ : V) := rfl
  have hΦ_comp (M : Matrix (Fin d) (Fin d) ℂ) : Φ M = P.comp ((Φ M).comp P) := by
    ext v
    have hPv : P (P v) = P v := DFunLike.congr_fun hP_idem v
    simp only [ContinuousLinearMap.comp_apply, hΦ_apply, hPv]
    exact (hP_id _ (Matrix.toLin b b M ⟨P v, hP_mem v⟩).2).symm
  have hΦ_zero : Φ 0 = 0 := by ext v; simp [hΦ_apply]
  have hΦ_add (A B : Matrix (Fin d) (Fin d) ℂ) : Φ (A + B) = Φ A + Φ B := by
    ext v; simp [hΦ_apply]
  have hΦ_zsmul (k : ℤ) (A : Matrix (Fin d) (Fin d) ℂ) : Φ (k • A) = k • Φ A := by
    ext v
    change (Matrix.toLin b b (k • A) ⟨P v, hP_mem v⟩ : V) =
      k • (Matrix.toLin b b A ⟨P v, hP_mem v⟩ : V)
    rw [map_zsmul, LinearMap.smul_apply]; rfl
  have hΦ_mul (A B : Matrix (Fin d) (Fin d) ℂ) : Φ (A * B) = Φ A * Φ B := by
    ext v
    change (Matrix.toLin b b (A * B) ⟨P v, hP_mem v⟩ : V) =
      (Matrix.toLin b b A ⟨P (Matrix.toLin b b B ⟨P v, hP_mem v⟩ : V), _⟩ : V)
    have hfix : (⟨P (Matrix.toLin b b B ⟨P v, hP_mem v⟩ : V),
        hP_mem (Matrix.toLin b b B ⟨P v, hP_mem v⟩ : V)⟩ : S) =
        Matrix.toLin b b B ⟨P v, hP_mem v⟩ :=
      Subtype.ext (hP_id _ (Matrix.toLin b b B ⟨P v, hP_mem v⟩).2)
    rw [hfix, Matrix.toLin_mul b b b, LinearMap.comp_apply]
  have hΦ_inj : Function.Injective Φ := fun A B hAB ↦ (Matrix.toLin b b).injective <| by
    ext u
    have h1 := DFunLike.congr_fun hAB (u : V)
    have hu : (⟨P (u : V), hP_mem (u : V)⟩ : S) = u := Subtype.ext (hP_id (u : V) u.2)
    simpa only [hΦ_apply, hu, Subtype.coe_inj] using h1
  let hΦ_addHom : AddMonoidHom (Matrix (Fin d) (Fin d) ℂ) (V →L[ℂ] V) := ⟨⟨Φ, hΦ_zero⟩, hΦ_add⟩
  have hcomm : IsNCommutative n (Matrix (Fin d) (Fin d) ℂ) := fun M ↦ hΦ_inj <| by
    rw [hΦ_zero, ← hstd (Φ ∘ M) (fun i ↦ hΦ_comp (M i)), Algebra.standardIdentity_def,
      Algebra.standardIdentity_def]
    have hsum : Φ (∑ σ : Equiv.Perm (Fin (2 * n)),
        Equiv.Perm.sign σ • (List.ofFn fun i : Fin (2 * n) ↦ M (σ i)).prod) =
        ∑ σ : Equiv.Perm (Fin (2 * n)),
          Φ (Equiv.Perm.sign σ • (List.ofFn fun i : Fin (2 * n) ↦ M (σ i)).prod) :=
      map_sum hΦ_addHom _ _
    rw [hsum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, hΦ_zsmul]
    congr 1
    have hne : (List.ofFn fun i : Fin (2 * n) ↦ M (σ i)) ≠ [] := by
      intro hempty; have hlen := congrArg List.length hempty; simp at hlen; omega
    rw [map_nonempty_list_prod Φ hΦ_mul hne, List.map_ofFn]; rfl
  exact not_isNCommutative_matrix_of_lt ℂ hlt hcomm

end NCommutativity

/-! ### 6. Domain-Authentic Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- **Diagonal Gelfand pair witness via `TauCeti.isCompactGelfandPair_of_antiInv`**: for any
compact topological group `H`, `(H × H, Subgroup.diagonal H)` is a compact Gelfand pair via the
continuous involutive anti-automorphism `(x, y) ↦ (y⁻¹, x⁻¹)`. -/
theorem isCompactGelfandPair_diagonal_of_antiInv (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace (H × H)] [BorelSpace (H × H)] :
    IsCompactGelfandPair (H × H) (Subgroup.diagonal H) := by
  refine isCompactGelfandPair_of_antiInv (ι := fun p : H × H ↦ (p.2⁻¹, p.1⁻¹))
    (fun a b ↦ by ext <;> simp [mul_inv_rev]) (fun p ↦ by ext <;> simp)
    (continuous_snd.inv.prodMk continuous_fst.inv)
    (fun p ↦ ⟨⟨(p.2⁻¹, p.2⁻¹), rfl⟩, ⟨(p.1⁻¹, p.1⁻¹), rfl⟩, ?_⟩)
  ext <;> simp

/-- Discrete topology on `Equiv.Perm (Fin 3)` for the non-abelian Gelfand–Kazhdan witness. -/
local instance instTopologicalSpacePermFinThreeGK : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- `DiscreteTopology` instance on `Equiv.Perm (Fin 3)`. -/
local instance instDiscreteTopologyPermFinThreeGK : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- Borel measurable space on `Equiv.Perm (Fin 3)`. -/
local instance instMeasurableSpacePermFinThreeGK : MeasurableSpace (Equiv.Perm (Fin 3)) :=
  borel (Equiv.Perm (Fin 3))

/-- `BorelSpace` instance on `Equiv.Perm (Fin 3)`. -/
local instance instBorelSpacePermFinThreeGK : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- **Concrete non-abelian, non-diagonal compact Gelfand pair witness via
`TauCeti.isCompactGelfandPair_of_antiInv`**: `(S₃, ⟨(0 1)⟩)` is a compact Gelfand pair under group
inversion `g ↦ g⁻¹`, since every `g ∈ S₃` is conjugate to `g⁻¹` by either `1` or `(0 1)`. -/
theorem isCompactGelfandPair_permFinThree_swap01 :
    IsCompactGelfandPair (Equiv.Perm (Fin 3))
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  have hconj : ∀ g : Equiv.Perm (Fin 3),
      g⁻¹ = g ∨ g⁻¹ = Equiv.swap (0 : Fin 3) 1 * g * Equiv.swap (0 : Fin 3) 1 := by decide
  have hs_mem : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
    Subgroup.mem_zpowers _
  refine isCompactGelfandPair_of_antiInv (ι := Inv.inv)
    (fun x y ↦ mul_inv_rev x y) inv_involutive continuous_inv fun g ↦ ?_
  rcases hconj g with hsq | hsw
  · exact ⟨1, 1, by simp [hsq]⟩
  · exact ⟨⟨Equiv.swap 0 1, hs_mem⟩, ⟨Equiv.swap 0 1, hs_mem⟩, hsw⟩

/-- **Positive `[Nontrivial]` witness for `2`-commutativity**: `Matrix (Fin 2) (Fin 2) ℚ` is
`2`-commutative. -/
theorem isNCommutative_two_matrix_fin_two_rat : IsNCommutative 2 (Matrix (Fin 2) (Fin 2) ℚ) :=
  isNCommutative_two_matrix_fin_two ℚ

/-- **Negative `[Nontrivial]` witness for `2`-commutativity**: `Matrix (Fin 3) (Fin 3) ℚ` is not
`2`-commutative. -/
theorem not_isNCommutative_two_matrix_fin_three_rat :
    ¬ IsNCommutative 2 (Matrix (Fin 3) (Fin 3) ℚ) :=
  not_isNCommutative_matrix_of_lt ℚ (by omega : 2 < 3)

/-- **Sharpness witness**: `Matrix (Fin 2) (Fin 2) ℚ` is `2`-commutative but not `1`-commutative. -/
theorem not_isNCommutative_one_matrix_fin_two_rat :
    ¬ IsNCommutative 1 (Matrix (Fin 2) (Fin 2) ℚ) :=
  not_isNCommutative_matrix_of_lt ℚ (by omega : 1 < 2)

/-- Bundled `[Nontrivial]` positive and negative witness for `TauCeti.IsNCommutative 2`. -/
theorem exists_nontrivial_isNCommutative_and_not :
    (∃ (A : Type) (_ : Ring A) (_ : Nontrivial A), IsNCommutative 2 A) ∧
    (∃ (B : Type) (_ : Ring B) (_ : Nontrivial B), ¬ IsNCommutative 2 B) :=
  ⟨⟨Matrix (Fin 2) (Fin 2) ℚ, inferInstance, inferInstance,
      isNCommutative_two_matrix_fin_two_rat⟩,
   ⟨Matrix (Fin 3) (Fin 3) ℚ, inferInstance, inferInstance,
      not_isNCommutative_two_matrix_fin_three_rat⟩⟩

/-- **Active sharp witness for the finite-dimensional Godement bound**: `Matrix (Fin 2) (Fin 2) ℂ`
is `2`-commutative and acts irreducibly on `Fin 2 → ℂ`, achieving equality `finrank ℂ (Fin 2 → ℂ)
= 2` in `TauCeti.finrank_le_of_isNCommutative_of_isSimple`. -/
theorem godement_finrank_witness_matrix_fin_two_complex :
    IsNCommutative 2 (Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsSimpleModule (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) ∧
      Module.finrank ℂ (Fin 2 → ℂ) = 2 :=
  ⟨isNCommutative_two_matrix_fin_two ℂ, PaperLib.Matrix.isSimpleModule_fin_two ℂ, by simp⟩

end Witnesses

end TauCeti
