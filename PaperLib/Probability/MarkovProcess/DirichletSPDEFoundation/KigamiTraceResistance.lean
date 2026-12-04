module

public import PaperLib.Analysis.PotentialTheory.ResistanceForm.CompactResistanceHunt
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CutSetLaws

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Kigami Trace Conductance Networks and Finite-Network Resistance Metrics

Proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
finite-network Kigami resistance metric and trace conductance theorems (Kigami 2001, Theorems 2.1.6
and 2.1.14), together with the discrete oscillation / resistance Cauchy–Schwarz inequality,
orthogonal harmonic extension on finite subsets, and Green's function inversion for uniqueness of
conductance networks.

## Main definitions

* `PaperLib.Analysis.IsHarmonicOn`: predicate characterizing a potential `h` equal to `u` on
  `A` and `networkDirichlet c`-orthogonal to variations vanishing on `A`.
* `PaperLib.Analysis.harmonicExtension`: the unique harmonic extension of boundary values off a
  nonempty finite subset `A`.
* `PaperLib.Analysis.traceWeight`: explicit trace conductance weights on `A` given by negated
  Dirichlet pairings of harmonic basis extensions.

## Main results

* `PaperLib.Analysis.networkEnergy_eq_zero_iff_const`: on a connected finite network, zero energy
  characterizes constant potentials.
* `PaperLib.Analysis.sq_sub_le_effectiveResistance_mul_networkEnergy`: discrete resistance
  oscillation bound `(f x - f y) ^ 2 ≤ effectiveResistance c x y * networkEnergy c f`.
* `PaperLib.Analysis.existsUnique_isHarmonicOn`: variational harmonic extension onto any nonempty
  subset `A ⊆ V` via Riesz representation on the finite-dimensional Dirichlet inner-product
  space vanishing on `A`.
* `PaperLib.Analysis.networkEnergy_traceWeight_eq`,
  `PaperLib.Analysis.effectiveConductance_traceWeight_eq`,
  `PaperLib.Analysis.effectiveResistance_traceWeight_eq`: trace conductance weights on `A`
  preserve harmonic energy and pairwise effective conductances/resistances.
* `PaperLib.Analysis.eq_of_isZeroDiagConductance_of_effectiveResistance_eq`: Kigami's uniqueness
  theorem for zero-diagonal conductance networks via Green's function inversion.
* `PaperLib.Analysis.effectiveResistance_isKigamiResistanceMetric_and_trace`: full unconditional
  proof of Kigami Theorems 2.1.6 and 2.1.14 (`IsKigamiResistanceMetric`, full-set trace recovery,
  and supremum energy `kigamiResistanceENNReal`).
* `PaperLib.Analysis.kigamiPolarizedEnergy_effectiveResistance_eq`: polarized resistance form
  equals `networkDirichlet c`.
* `PaperLib.Analysis.not_isKigamiResistanceMetric_zero_twoPoint`: negative sharpness witness for
  the disconnected zero-conductance two-point network.

## References

* J. Kigami, *Analysis on Fractals*, Cambridge Tracts in Mathematics 143, Cambridge University
  Press, 2001, Theorems 2.1.6 and 2.1.14.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.Analysis

/-! ### 1. Connectedness, Contraction, and Discrete Resistance Oscillation Bound -/

section ResistanceOscillation

private def deltaFn {V : Type*} (x y : V) : ℝ :=
  @ite ℝ (y = x) (Classical.propDecidable _) 1 0

private lemma deltaFn_self {V : Type*} (x : V) : deltaFn x x = 1 := by
  classical simp [deltaFn]

private lemma deltaFn_of_ne {V : Type*} {x y : V} (h : y ≠ x) : deltaFn x y = 0 := by
  classical simp [deltaFn, h]

private lemma clamp_sub_abs_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  simp only [max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma clamp_sub_sq_le (a b : ℝ) :
    (max 0 (min 1 a) - max 0 (min 1 b)) ^ 2 ≤ (a - b) ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (clamp_sub_abs_le a b) 2

/-- Clamping a potential to `[0, 1]` contracts `networkEnergy c`. -/
theorem networkEnergy_clamp_le {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (f : V → ℝ) :
    networkEnergy c (fun x ↦ max 0 (min 1 (f x))) ≤ networkEnergy c f := by
  rw [networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
    (by norm_num)
  exact mul_le_mul_of_nonneg_left (clamp_sub_sq_le (f x) (f y)) (NNReal.coe_nonneg _)

/-- On a finite nonempty electrically connected network, `networkEnergy c f = 0` holds if and
only if `f` is constant. -/
theorem networkEnergy_eq_zero_iff_const {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    (f : V → ℝ) :
    networkEnergy c f = 0 ↔ ∃ r : ℝ, f = fun _ ↦ r := by
  refine ⟨fun hf ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty V›
    refine ⟨f x₀, funext fun y ↦ ?_⟩
    by_contra hne
    have hyx : y ≠ x₀ := fun h ↦ hne (congrArg f h)
    have hsub : f y - f x₀ ≠ 0 := sub_ne_zero.mpr hne
    let g : V → ℝ := (f y - f x₀)⁻¹ • fun z ↦ f z - f x₀
    have hg_mem : g ∈ voltageSet {y} {x₀} := by
      rw [mem_voltageSet_iff]
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [mem_singleton_iff.mp hz]; simp [g, hsub]
      · rw [mem_singleton_iff.mp hz]; simp [g]
    have hEg : networkEnergy c g = 0 := by
      have hshift : networkEnergy c (fun z ↦ f z - f x₀) = networkEnergy c f := by
        rw [networkEnergy_def, networkEnergy_def,
          show (fun z ↦ f z - f x₀) = fun z ↦ f z + (-f x₀) by ext z; ring,
          networkDirichlet_add_const_left, networkDirichlet_add_const_right]
      rw [networkEnergy_def, networkDirichlet_smul_left, networkDirichlet_smul_right,
        ← networkEnergy_def, hshift, hf, mul_zero, mul_zero]
    have hle := (effectiveConductance_le_networkEnergy c hg_mem).trans_eq hEg
    exact (hc_conn y x₀ hyx).not_ge hle
  · subst hr
    rw [networkEnergy_def, networkDirichlet_const_left]

/-- Discrete resistance Cauchy–Schwarz / oscillation inequality: for any electrically connected
finite network `(V, c)`, any `f : V → ℝ`, and any `x, y : V`,
$(f(x) - f(y))^2 \le R_{\mathrm{eff}}(c; x, y)\,\mathcal{E}_c(f)$. -/
theorem sq_sub_le_effectiveResistance_mul_networkEnergy {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    (f : V → ℝ) (x y : V) :
    (f x - f y) ^ 2 ≤ effectiveResistance c x y * networkEnergy c f := by
  by_cases hxy : x = y
  · subst hxy
    rw [sub_self, zero_pow two_ne_zero]
    exact mul_nonneg (effectiveResistance_nonneg c x x) (networkEnergy_nonneg c f)
  by_cases hfx : f x = f y
  · rw [hfx, sub_self, sq, zero_mul]
    exact mul_nonneg (effectiveResistance_nonneg c x y) (networkEnergy_nonneg c f)
  have hsub : f x - f y ≠ 0 := sub_ne_zero.mpr hfx
  let g : V → ℝ := (f x - f y)⁻¹ • fun z ↦ f z - f y
  have hg_mem : g ∈ voltageSet {x} {y} := by
    rw [mem_voltageSet_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [mem_singleton_iff.mp hz]; simp [g, hsub]
    · rw [mem_singleton_iff.mp hz]; simp [g]
  have hg_en : networkEnergy c g = (f x - f y)⁻¹ ^ 2 * networkEnergy c f := by
    have hshift : networkEnergy c (fun z ↦ f z - f y) = networkEnergy c f := by
      rw [networkEnergy_def, networkEnergy_def,
        show (fun z ↦ f z - f y) = fun z ↦ f z + (-f y) by ext z; ring,
        networkDirichlet_add_const_left, networkDirichlet_add_const_right]
    rw [networkEnergy_def, networkDirichlet_smul_left, networkDirichlet_smul_right,
      ← networkEnergy_def, hshift, sq, mul_assoc]
  have hcond := (effectiveConductance_le_networkEnergy c hg_mem).trans_eq hg_en
  have hpos := hc_conn x y hxy
  rw [effectiveResistance_def]
  have h1 := mul_le_mul_of_nonneg_left hcond (inv_nonneg.mpr hpos.le)
  rw [inv_mul_cancel₀ hpos.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (f x - f y))
  calc (f x - f y) ^ 2
      = 1 * (f x - f y) ^ 2 := (one_mul _).symm
    _ ≤ ((effectiveConductance c {x} {y})⁻¹ *
          ((f x - f y)⁻¹ ^ 2 * networkEnergy c f)) * (f x - f y) ^ 2 := h2
    _ = (effectiveConductance c {x} {y})⁻¹ * networkEnergy c f := by
          field_simp [hsub]

private lemma networkDirichlet_deltaFn_eq {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c) (x : V) (g : V → ℝ) :
    networkDirichlet c (deltaFn x) g = ∑ y : V, (c x y : ℝ) * (g x - g y) := by
  classical
  rw [networkDirichlet_def]
  have hpair : ∀ u v : V,
      (c u v : ℝ) * (deltaFn x u - deltaFn x v) * (g u - g v) =
        deltaFn x u * ((c u v : ℝ) * (g u - g v)) +
          deltaFn x v * ((c v u : ℝ) * (g v - g u)) := fun u v ↦ by
    rw [hc.symm v u]; ring
  simp_rw [hpair, Finset.sum_add_distrib]
  have hL : (∑ u : V, ∑ v : V, deltaFn x u * ((c u v : ℝ) * (g u - g v))) =
      ∑ y : V, (c x y : ℝ) * (g x - g y) := by
    rw [Finset.sum_eq_single x]
    · simp [deltaFn_self]
    · intro u _ hux; simp [deltaFn_of_ne hux]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hR : (∑ u : V, ∑ v : V, deltaFn x v * ((c v u : ℝ) * (g v - g u))) =
      ∑ y : V, (c x y : ℝ) * (g x - g y) := by
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    · simp [deltaFn_self]
    · intro v _ hvx; simp [deltaFn_of_ne hvx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hL, hR]
  ring

private lemma networkEnergy_deltaFn_of_zeroDiag {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c) (x : V) :
    networkEnergy c (deltaFn x) = vertexConductance c x := by
  have hc' := isZeroDiagConductance_iff.mp hc_zero
  rw [networkEnergy_def, networkDirichlet_deltaFn_eq hc'.1 x (deltaFn x), vertexConductance_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hyx : y = x
  · subst hyx; simp [hc'.2 y]
  · simp [deltaFn_self, deltaFn_of_ne hyx]

private lemma vertexConductance_pos_of_ne {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {x y : V} (hxy : x ≠ y) : 0 < vertexConductance c x := by
  have hmem : deltaFn x ∈ voltageSet {x} {y} := by
    rw [mem_voltageSet_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [mem_singleton_iff.mp hz]; exact deltaFn_self x
    · rw [mem_singleton_iff.mp hz]; exact deltaFn_of_ne hxy.symm
  have hle := effectiveConductance_le_networkEnergy c hmem
  rw [networkEnergy_deltaFn_of_zeroDiag hc_zero x] at hle
  exact (hc_conn x y hxy).trans_le hle

end ResistanceOscillation

/-! ### 2. Harmonic Extension onto Nonempty Subsets via Finite-Dimensional Riesz Representation -/

section HarmonicExtension

/-- A potential `h : V → ℝ` is `c`-harmonic extending `u` off `A ⊆ V` if `h = u` on `A` and
`networkDirichlet c g h = 0` for every variation `g` vanishing on `A`. -/
@[expose]
def IsHarmonicOn {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (A : Set V)
    (u h : V → ℝ) : Prop :=
  (∀ a ∈ A, h a = u a) ∧ ∀ g : V → ℝ, (∀ a ∈ A, g a = 0) → networkDirichlet c g h = 0

/-- Unfolding equivalence for `PaperLib.Analysis.IsHarmonicOn`. -/
lemma isHarmonicOn_iff {V : Type*} [Fintype V] {c : V → V → ℝ≥0} {A : Set V}
    {u h : V → ℝ} :
    IsHarmonicOn c A u h ↔
      (∀ a ∈ A, h a = u a) ∧ ∀ g : V → ℝ, (∀ a ∈ A, g a = 0) → networkDirichlet c g h = 0 :=
  Iff.rfl

private def zeroOnSubspace (V : Type*) (A : Set V) : Submodule ℝ (V → ℝ) where
  carrier := {g : V → ℝ | ∀ a ∈ A, g a = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg a ha := by simp [hf a ha, hg a ha]
  smul_mem' r {f} hf a ha := by simp [hf a ha]

@[ext]
private structure DirichletZeroSpace (V : Type*) [Fintype V] (c : V → V → ℝ≥0)
    (A : Set V) where
  toFun : V → ℝ
  vanish : ∀ a ∈ A, toFun a = 0

private instance instAddCommGroupDirichletZeroSpace {V : Type*} [Fintype V]
    (c : V → V → ℝ≥0) (A : Set V) : AddCommGroup (DirichletZeroSpace V c A) where
  add f g := ⟨f.toFun + g.toFun, fun a ha ↦ by simp [f.vanish a ha, g.vanish a ha]⟩
  add_assoc f g h := by ext x; exact add_assoc (f.toFun x) (g.toFun x) (h.toFun x)
  zero := ⟨0, fun _ _ ↦ rfl⟩
  zero_add f := by ext x; exact zero_add (f.toFun x)
  add_zero f := by ext x; exact add_zero (f.toFun x)
  neg f := ⟨-f.toFun, fun a ha ↦ by simp [f.vanish a ha]⟩
  neg_add_cancel f := by ext x; exact neg_add_cancel (f.toFun x)
  nsmul n f := ⟨n • f.toFun, fun a ha ↦ by simp [f.vanish a ha]⟩
  zsmul z f := ⟨z • f.toFun, fun a ha ↦ by simp [f.vanish a ha]⟩
  add_comm f g := by ext x; exact add_comm (f.toFun x) (g.toFun x)
  nsmul_zero f := by ext x; exact zero_nsmul (f.toFun x)
  nsmul_succ n f := by ext x; exact succ_nsmul (f.toFun x) n
  zsmul_zero' f := by ext x; exact zero_zsmul (f.toFun x)
  zsmul_succ' n f := by ext x; exact succ_nsmul (f.toFun x) n
  zsmul_neg' n f := by
    ext x
    change (Int.negSucc n) • f.toFun x = -((n + 1 : ℤ) • f.toFun x)
    rw [Int.negSucc_eq, neg_smul]

private instance instModuleDirichletZeroSpace {V : Type*} [Fintype V]
    (c : V → V → ℝ≥0) (A : Set V) : Module ℝ (DirichletZeroSpace V c A) where
  smul r f := ⟨r • f.toFun, fun a ha ↦ by simp [f.vanish a ha]⟩
  one_smul f := by ext x; exact one_smul ℝ (f.toFun x)
  mul_smul r s f := by ext x; exact mul_smul r s (f.toFun x)
  smul_zero r := by ext x; exact smul_zero r
  smul_add r f g := by ext x; exact smul_add r (f.toFun x) (g.toFun x)
  add_smul r s f := by ext x; exact add_smul r s (f.toFun x)
  zero_smul f := by ext x; exact zero_smul ℝ (f.toFun x)

@[simp]
private lemma toFun_zero_eq {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (A : Set V) :
    (0 : DirichletZeroSpace V c A).toFun = 0 := rfl

@[simp]
private lemma toFun_add_eq {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (A : Set V)
    (f g : DirichletZeroSpace V c A) : (f + g).toFun = f.toFun + g.toFun := rfl

@[simp]
private lemma toFun_smul_eq {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (A : Set V)
    (r : ℝ) (f : DirichletZeroSpace V c A) : (r • f).toFun = r • f.toFun := rfl

private lemma dirichletZeroSpace_definite {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (f : DirichletZeroSpace V c A)
    (hf : networkDirichlet c f.toFun f.toFun = 0) : f = 0 := by
  have hen : networkEnergy c f.toFun = 0 := by rwa [networkEnergy_def]
  obtain ⟨r, hr⟩ := (networkEnergy_eq_zero_iff_const hc_conn f.toFun).mp hen
  have ⟨a, ha⟩ := hA
  have hr0 : r = 0 := by
    have := congr_fun hr a
    simpa [f.vanish a ha] using this.symm
  ext x
  have hx := congr_fun hr x
  rw [hr0] at hx
  simpa using hx

/-- Uniqueness of harmonic extension off any nonempty subset `A`. -/
theorem isHarmonicOn_unique {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) {u h₁ h₂ : V → ℝ}
    (hh₁ : IsHarmonicOn c A u h₁) (hh₂ : IsHarmonicOn c A u h₂) : h₁ = h₂ := by
  have hvan : ∀ a ∈ A, (h₁ - h₂) a = 0 := fun a ha ↦ by
    simp [hh₁.1 a ha, hh₂.1 a ha]
  have hen : networkEnergy c (h₁ - h₂) = 0 := by
    rw [networkEnergy_def, networkDirichlet_sub_right, hh₁.2 _ hvan, hh₂.2 _ hvan, sub_zero]
  obtain ⟨r, hr⟩ := (networkEnergy_eq_zero_iff_const hc_conn _).mp hen
  have ⟨a, ha⟩ := hA
  have hr0 : r = 0 := by
    have := congr_fun hr a
    simpa [hvan a ha] using this.symm
  ext x
  have hx := congr_fun hr x
  rw [hr0] at hx
  exact sub_eq_zero.mp hx

private noncomputable def rieszDirichletFun {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (u : V → ℝ) :
    { h : V → ℝ // IsHarmonicOn c A u h } := by
  let cd : InnerProductSpace.Core ℝ (DirichletZeroSpace V c A) :=
    { inner := fun f g ↦ networkDirichlet c f.toFun g.toFun
      conj_inner_symm := fun f g ↦ by simp [networkDirichlet_symm]
      re_inner_nonneg := fun f ↦ by
        rw [RCLike.re_to_real, ← networkEnergy_def]
        exact networkEnergy_nonneg c f.toFun
      definite := fun f hf ↦ dirichletZeroSpace_definite hc_conn hA f hf
      add_left := fun f g h ↦ networkDirichlet_add_left c f.toFun g.toFun h.toFun
      smul_left := fun f g r ↦ networkDirichlet_smul_left c r f.toFun g.toFun }
  let _ : InnerProductSpace.Core ℝ (DirichletZeroSpace V c A) := cd
  let _ : NormedAddCommGroup (DirichletZeroSpace V c A) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ (DirichletZeroSpace V c A) :=
    InnerProductSpace.ofCore cd.toCore
  let e : DirichletZeroSpace V c A ≃ₗ[ℝ] zeroOnSubspace V A :=
    { toFun := fun g ↦ ⟨g.toFun, g.vanish⟩
      invFun := fun g ↦ ⟨g.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : FiniteDimensional ℝ (DirichletZeroSpace V c A) :=
    LinearEquiv.finiteDimensional e.symm
  have _ : CompleteSpace (DirichletZeroSpace V c A) :=
    FiniteDimensional.completeSpace ℝ (DirichletZeroSpace V c A)
  let L_lin : DirichletZeroSpace V c A →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ networkDirichlet c g.toFun u
      map_add' := fun f g ↦ networkDirichlet_add_left c f.toFun g.toFun u
      map_smul' := fun r f ↦ networkDirichlet_smul_left c r f.toFun u }
  let L : StrongDual ℝ (DirichletZeroSpace V c A) := L_lin.toContinuousLinearMap
  let g₀ : DirichletZeroSpace V c A :=
    (InnerProductSpace.toDual ℝ (DirichletZeroSpace V c A)).symm L
  have hg₀_spec : ∀ g : DirichletZeroSpace V c A,
      ⟪g₀, g⟫_ℝ = networkDirichlet c g.toFun u := fun g ↦ by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨u - g₀.toFun, fun a ha ↦ by simp [g₀.vanish a ha], fun g hg ↦ ?_⟩
  have h0 : networkDirichlet c g₀.toFun g = networkDirichlet c g u := hg₀_spec ⟨g, hg⟩
  rw [networkDirichlet_sub_right, h0.symm, networkDirichlet_symm c g₀.toFun g, sub_self]

/-- Existence and uniqueness of the `c`-harmonic extension onto any nonempty subset `A ⊆ V` of a
finite connected network. -/
theorem existsUnique_isHarmonicOn {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (u : V → ℝ) :
    ∃! h : V → ℝ, IsHarmonicOn c A u h :=
  let ⟨h, hh⟩ := rieszDirichletFun hc_conn hA u
  ⟨h, hh, fun _ hh' ↦ isHarmonicOn_unique hc_conn hA hh' hh⟩

/-- Canonical harmonic extension of `u : V → ℝ` off `A ⊆ V` (returning `0` when no unique
extension exists). -/
def harmonicExtension {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (A : Set V)
    (u : V → ℝ) : V → ℝ :=
  @dite _ (∃! h : V → ℝ, IsHarmonicOn c A u h) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0)

/-- Specification of `PaperLib.Analysis.harmonicExtension` on a finite connected network for
`A.Nonempty`. -/
theorem harmonicExtension_spec {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (u : V → ℝ) :
    IsHarmonicOn c A u (harmonicExtension c A u) := by
  have huniq := existsUnique_isHarmonicOn hc_conn hA u
  have heq : harmonicExtension c A u = Classical.choose huniq.exists := by
    simp [harmonicExtension, huniq]
  exact heq ▸ Classical.choose_spec huniq.exists

/-- Uniqueness characterization of `PaperLib.Analysis.harmonicExtension`. -/
theorem eq_harmonicExtension_of_isHarmonicOn {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) {u h : V → ℝ} (hh : IsHarmonicOn c A u h) :
    h = harmonicExtension c A u :=
  isHarmonicOn_unique hc_conn hA hh (harmonicExtension_spec hc_conn hA u)

/-- Boundary agreement: `harmonicExtension c A u a = u a` for all `a ∈ A`. -/
theorem harmonicExtension_mem {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (u : V → ℝ) {a : V} (ha : a ∈ A) :
    harmonicExtension c A u a = u a :=
  (harmonicExtension_spec hc_conn hA u).1 a ha

/-- Dirichlet orthogonality: `networkDirichlet c g (harmonicExtension c A u) = 0` whenever
`g` vanishes on `A`. -/
theorem networkDirichlet_harmonicExtension_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (u : V → ℝ) {g : V → ℝ} (hg : ∀ a ∈ A, g a = 0) :
    networkDirichlet c g (harmonicExtension c A u) = 0 :=
  (harmonicExtension_spec hc_conn hA u).2 g hg

/-- Pythagorean energy identity for harmonic extension: if `f = u` on `A`, then
`networkEnergy c f =
  networkEnergy c (harmonicExtension c A u) + networkEnergy c (f - harmonicExtension c A u)`. -/
theorem networkEnergy_eq_add_harmonicExtension {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) {u f : V → ℝ} (hf : ∀ a ∈ A, f a = u a) :
    networkEnergy c f =
      networkEnergy c (harmonicExtension c A u) +
        networkEnergy c (f - harmonicExtension c A u) := by
  let h := harmonicExtension c A u
  have hdiff : ∀ a ∈ A, (f - h) a = 0 := fun a ha ↦ by
    simp [h, hf a ha, harmonicExtension_mem hc_conn hA u ha]
  have horth : networkDirichlet c (f - h) h = 0 :=
    networkDirichlet_harmonicExtension_eq_zero hc_conn hA u hdiff
  calc networkEnergy c f
      = networkDirichlet c (h + (f - h)) (h + (f - h)) := by
          rw [networkEnergy_def, add_sub_cancel]
    _ = networkDirichlet c h h + networkDirichlet c h (f - h) +
          (networkDirichlet c (f - h) h + networkDirichlet c (f - h) (f - h)) := by
          rw [networkDirichlet_add_left, networkDirichlet_add_right, networkDirichlet_add_right]
    _ = networkEnergy c h + networkEnergy c (f - h) := by
          rw [networkDirichlet_symm c h (f - h), horth]
          simp [networkEnergy_def]

/-- Variational minimization: `harmonicExtension c A u` minimizes `networkEnergy c` among all
functions agreeing with `u` on `A`. -/
theorem networkEnergy_harmonicExtension_le {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) {u f : V → ℝ} (hf : ∀ a ∈ A, f a = u a) :
    networkEnergy c (harmonicExtension c A u) ≤ networkEnergy c f := by
  rw [networkEnergy_eq_add_harmonicExtension hc_conn hA hf]
  exact le_add_of_nonneg_right (networkEnergy_nonneg c _)

/-- Discrete harmonicity off `A`:
`networkTransitionOp c (harmonicExtension c A u) x = harmonicExtension c A u x` for `x ∉ A`. -/
theorem networkTransitionOp_harmonicExtension_of_notMem {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (u : V → ℝ) {x : V} (hx : x ∉ A) :
    networkTransitionOp c (harmonicExtension c A u) x = harmonicExtension c A u x := by
  have hvan : ∀ a ∈ A, deltaFn x a = 0 := fun a ha ↦ deltaFn_of_ne (fun h ↦ hx (h ▸ ha))
  have h0 := networkDirichlet_harmonicExtension_eq_zero hc_conn hA u hvan
  rw [networkDirichlet_eq_sum_vertexConductance_mul (isZeroDiagConductance_iff.mp hc_zero).1] at h0
  have hsum : ∑ y : V, vertexConductance c y * deltaFn x y *
      (harmonicExtension c A u y - networkTransitionOp c (harmonicExtension c A u) y) =
      vertexConductance c x *
        (harmonicExtension c A u x - networkTransitionOp c (harmonicExtension c A u) x) := by
    rw [Finset.sum_eq_single x]
    · simp [deltaFn_self]
    · intro y _ hyx; simp [deltaFn_of_ne hyx]
    · intro hmem; exact absurd (Finset.mem_univ x) hmem
  rw [hsum] at h0
  have ⟨a, ha⟩ := hA
  have hxa : x ≠ a := fun h ↦ hx (h ▸ ha)
  have hvpos := vertexConductance_pos_of_ne hc_zero hc_conn hxa
  have hsub := (mul_eq_zero.mp h0).resolve_left hvpos.ne'
  exact (sub_eq_zero.mp hsub).symm

/-- Linearity: `harmonicExtension c A (r • u) = r • harmonicExtension c A u`. -/
theorem harmonicExtension_smul {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (r : ℝ) (u : V → ℝ) :
    harmonicExtension c A (r • u) = r • harmonicExtension c A u := by
  refine (eq_harmonicExtension_of_isHarmonicOn hc_conn hA ⟨fun a ha ↦ ?_, fun g hg ↦ ?_⟩).symm
  · simp [harmonicExtension_mem hc_conn hA u ha]
  · rw [networkDirichlet_smul_right, networkDirichlet_harmonicExtension_eq_zero hc_conn hA u hg,
      mul_zero]

/-- Additivity: `harmonicExtension c A (u + v) = harmonicExtension c A u + harmonicExtension c A v`.
-/
theorem harmonicExtension_add {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (u v : V → ℝ) :
    harmonicExtension c A (u + v) = harmonicExtension c A u + harmonicExtension c A v := by
  refine (eq_harmonicExtension_of_isHarmonicOn hc_conn hA ⟨fun a ha ↦ ?_, fun g hg ↦ ?_⟩).symm
  · simp [harmonicExtension_mem hc_conn hA u ha, harmonicExtension_mem hc_conn hA v ha]
  · rw [networkDirichlet_add_right, networkDirichlet_harmonicExtension_eq_zero hc_conn hA u hg,
      networkDirichlet_harmonicExtension_eq_zero hc_conn hA v hg, add_zero]

/-- Dependence only on boundary values on `A`. -/
theorem harmonicExtension_congr {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) {u v : V → ℝ} (huv : ∀ a ∈ A, u a = v a) :
    harmonicExtension c A u = harmonicExtension c A v := by
  refine eq_harmonicExtension_of_isHarmonicOn hc_conn hA ⟨fun a ha ↦ ?_, fun g hg ↦ ?_⟩
  · rw [harmonicExtension_mem hc_conn hA u ha, huv a ha]
  · exact networkDirichlet_harmonicExtension_eq_zero hc_conn hA u hg

/-- Constant preservation: `harmonicExtension c A (fun _ ↦ r) = fun _ ↦ r`. -/
theorem harmonicExtension_const {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) (r : ℝ) :
    harmonicExtension c A (fun _ ↦ r) = fun _ ↦ r :=
  (eq_harmonicExtension_of_isHarmonicOn hc_conn hA
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ networkDirichlet_const_right c _ r⟩).symm

/-- Maximum principle: if `0 ≤ u a ≤ 1` for all `a ∈ A`, then
`0 ≤ harmonicExtension c A u x ≤ 1` for all `x : V`. -/
theorem harmonicExtension_mem_Icc_unit {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Set V} (hA : A.Nonempty) {u : V → ℝ} (hu : ∀ a ∈ A, u a ∈ Icc (0 : ℝ) 1) (x : V) :
    harmonicExtension c A u x ∈ Icc (0 : ℝ) 1 := by
  let h := harmonicExtension c A u
  let h' : V → ℝ := fun y ↦ max 0 (min 1 (h y))
  have hh'_eq : ∀ a ∈ A, h' a = u a := fun a ha ↦ by
    have hha : h a = u a := harmonicExtension_mem hc_conn hA u ha
    have hua := hu a ha
    dsimp [h']
    rw [hha, min_eq_right hua.2, max_eq_right hua.1]
  have hpyth := networkEnergy_eq_add_harmonicExtension hc_conn hA hh'_eq
  have hclamp := networkEnergy_clamp_le c h
  have hen0 : networkEnergy c (h' - h) = 0 := by
    have hnn := networkEnergy_nonneg c (h' - h)
    linarith
  obtain ⟨r, hr⟩ := (networkEnergy_eq_zero_iff_const hc_conn _).mp hen0
  have ⟨a, ha⟩ := hA
  have hr0 : r = 0 := by
    have ha' := congr_fun hr a
    have ha0 : (h' - h) a = 0 := by
      change h' a - h a = 0
      rw [hh'_eq a ha, show h a = u a from harmonicExtension_mem hc_conn hA u ha, sub_self]
    linarith
  have hh'_eq_h : h' = h := by
    ext y
    have hy := congr_fun hr y
    rw [hr0] at hy
    exact sub_eq_zero.mp hy
  change h x ∈ Icc (0 : ℝ) 1
  rw [← hh'_eq_h]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

end HarmonicExtension

/-! ### 3. Trace Conductance Weight on Any Nonempty Finite Subset -/

section TraceConductance

private def extendZero {V : Type*} (A : Finset V) (φ : A → ℝ) (x : V) : ℝ :=
  @dite ℝ (x ∈ A) (Classical.propDecidable _) (fun hx ↦ φ ⟨x, hx⟩) (fun _ ↦ 0)

private lemma extendZero_mem {V : Type*} {A : Finset V} (φ : A → ℝ) (a : A) :
    extendZero A φ a.1 = φ a := by
  classical
  simp [extendZero, a.2]

private lemma extendZero_sum_delta {V : Type*} (A : Finset V) (φ : A → ℝ) :
    ∀ x : V, extendZero A φ x = ∑ a : A, φ a * deltaFn a.1 x := fun x ↦ by
  classical
  by_cases hx : x ∈ A
  · simp only [extendZero, hx, ↓reduceDIte]
    let a₀ : A := ⟨x, hx⟩
    have hterm : ∀ a : A, φ a * deltaFn a.1 x = if a = a₀ then φ a₀ else 0 := fun a ↦ by
      by_cases ha : a = a₀
      · subst ha; simp [a₀, deltaFn_self]
      · have hne : x ≠ a.1 := fun h ↦ ha (Subtype.ext h.symm)
        simp [deltaFn_of_ne hne, ha]
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_ite_eq']
    simp [a₀]
  · simp only [extendZero, hx, ↓reduceDIte]
    refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
    have hne : x ≠ a.1 := fun h ↦ hx (h ▸ a.2)
    simp [deltaFn_of_ne hne]

private def traceLift {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (A : Finset V)
    (φ : A → ℝ) : V → ℝ :=
  harmonicExtension c (A : Set V) (extendZero A φ)

private lemma traceLift_mem {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) (φ : A → ℝ) (a : A) :
    traceLift c A φ a.1 = φ a := by
  have ha : a.1 ∈ (A : Set V) := a.2
  rw [traceLift, harmonicExtension_mem hc_conn (Finset.coe_nonempty.mpr hA) _ ha,
    extendZero_mem]

private lemma traceLift_eq_sum_delta {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) (φ : A → ℝ) :
    traceLift c A φ = ∑ a : A, φ a • harmonicExtension c (A : Set V) (deltaFn a.1) := by
  classical
  have hA' : (A : Set V).Nonempty := Finset.coe_nonempty.mpr hA
  refine (eq_harmonicExtension_of_isHarmonicOn hc_conn hA' ⟨fun x hx ↦ ?_, fun g hg ↦ ?_⟩).symm
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [extendZero_sum_delta A φ x]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [harmonicExtension_mem hc_conn hA' _ hx]
  · have hdir :
        networkDirichlet c g (∑ a : A, φ a • harmonicExtension c (A : Set V) (deltaFn a.1)) =
        ∑ a : A, φ a * networkDirichlet c g (harmonicExtension c (A : Set V) (deltaFn a.1)) := by
      have hlin : ∀ (s : Finset A),
          networkDirichlet c g (∑ a ∈ s, φ a • harmonicExtension c (A : Set V) (deltaFn a.1)) =
            ∑ a ∈ s, φ a * networkDirichlet c g (harmonicExtension c (A : Set V) (deltaFn a.1)) :=
          fun s ↦ by
        induction s using Finset.induction with
        | empty => simp [networkDirichlet_def]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, networkDirichlet_add_right, networkDirichlet_smul_right,
            ih, Finset.sum_insert ha]
      exact hlin Finset.univ
    rw [hdir]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [networkDirichlet_harmonicExtension_eq_zero hc_conn hA' _ hg, mul_zero]

private lemma traceLift_one {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) :
    traceLift c A (fun _ ↦ 1) = fun _ ↦ 1 := by
  classical
  have hA' : (A : Set V).Nonempty := Finset.coe_nonempty.mpr hA
  refine (eq_harmonicExtension_of_isHarmonicOn hc_conn hA' ⟨fun x hx ↦ ?_, fun g _ ↦ ?_⟩).symm
  · simp [extendZero, Finset.mem_coe.mp hx]
  · exact networkDirichlet_const_right c g 1

private lemma traceWeightReal_eq_sum {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) {a b : A} (hab : a ≠ b) :
    -networkDirichlet c (harmonicExtension c (A : Set V) (deltaFn a.1))
        (harmonicExtension c (A : Set V) (deltaFn b.1)) =
      ∑ y : V, (c b.1 y : ℝ) * harmonicExtension c (A : Set V) (deltaFn a.1) y := by
  have hc' := isZeroDiagConductance_iff.mp hc_zero
  have hA' : (A : Set V).Nonempty := Finset.coe_nonempty.mpr hA
  have hvan : ∀ x ∈ (A : Set V),
      (deltaFn b.1 - harmonicExtension c (A : Set V) (deltaFn b.1)) x = 0 := by
    intro x hx
    simp only [Pi.sub_apply]
    rw [harmonicExtension_mem hc_conn hA' _ hx, sub_self]
  have horth := networkDirichlet_harmonicExtension_eq_zero hc_conn hA' (deltaFn a.1) hvan
  rw [networkDirichlet_sub_left] at horth
  have heq : networkDirichlet c (harmonicExtension c (A : Set V) (deltaFn a.1))
        (harmonicExtension c (A : Set V) (deltaFn b.1)) =
      networkDirichlet c (deltaFn b.1) (harmonicExtension c (A : Set V) (deltaFn a.1)) := by
    rw [networkDirichlet_symm c (harmonicExtension c (A : Set V) (deltaFn a.1))]
    exact (sub_eq_zero.mp horth).symm
  rw [heq, networkDirichlet_deltaFn_eq hc'.1 b.1]
  have hzero_at_b : harmonicExtension c (A : Set V) (deltaFn a.1) b.1 = 0 := by
    rw [harmonicExtension_mem hc_conn hA' _ b.2, deltaFn_of_ne (fun h ↦ hab (Subtype.ext h.symm))]
  simp only [hzero_at_b, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]

/-- Explicit Kigami trace conductance weight on a nonempty subset `A : Finset V` of a finite
network `(V, c)`. -/
def traceWeight {V : Type*} [Fintype V] (c : V → V → ℝ≥0) (A : Finset V) (a b : A) : ℝ≥0 :=
  @dite _ (IsZeroDiagConductance c ∧ (∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y}) ∧
    A.Nonempty) (Classical.propDecidable _)
    (fun h ↦
      @dite _ (a = b) (Classical.propDecidable _) (fun _ ↦ 0) fun hab ↦
        ⟨-networkDirichlet c (harmonicExtension c (A : Set V) (deltaFn a.1))
          (harmonicExtension c (A : Set V) (deltaFn b.1)), by
          obtain ⟨hc_zero, hc_conn, hA⟩ := h
          have hnt : Nonempty V := ⟨a.1⟩
          rw [traceWeightReal_eq_sum hc_zero hc_conn hA hab]
          refine Finset.sum_nonneg fun y _ ↦ mul_nonneg (NNReal.coe_nonneg _) ?_
          have hunit : ∀ z ∈ (A : Set V), deltaFn a.1 z ∈ Icc (0 : ℝ) 1 := by
            intro z _
            by_cases haz : z = a.1
            · rw [haz, deltaFn_self]; exact ⟨zero_le_one, le_rfl⟩
            · rw [deltaFn_of_ne haz]; exact ⟨le_rfl, zero_le_one⟩
          exact (harmonicExtension_mem_Icc_unit hc_conn (Finset.coe_nonempty.mpr hA) hunit y).1⟩)
    (fun _ ↦ 0)

private lemma traceWeight_coe_eq {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) (a b : A) :
    (traceWeight c A a b : ℝ) =
      @ite ℝ (a = b) (Classical.propDecidable _) 0
        (-networkDirichlet c (harmonicExtension c (A : Set V) (deltaFn a.1))
          (harmonicExtension c (A : Set V) (deltaFn b.1))) := by
  classical
  dsimp only [traceWeight]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hc_zero, hc_conn, hA⟩)]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab]; rfl

/-- `PaperLib.Analysis.traceWeight c A` is a symmetric zero-diagonal conductance network on `A`.
-/
theorem isZeroDiagConductance_traceWeight {V : Type*} [Fintype V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) :
    IsZeroDiagConductance (traceWeight c A) := by
  classical
  rw [isZeroDiagConductance_iff]
  refine ⟨isConductanceNetwork_iff.mpr fun a b ↦ ?_, fun a ↦ ?_⟩
  · ext
    rw [traceWeight_coe_eq hc_zero hc_conn hA a b, traceWeight_coe_eq hc_zero hc_conn hA b a]
    split_ifs <;> simp_all [eq_comm, networkDirichlet_symm]
  · ext
    rw [traceWeight_coe_eq hc_zero hc_conn hA a a]
    simp

/-- Exact energy preservation: for every `φ : A → ℝ`,
`networkEnergy (traceWeight c A) φ = networkEnergy c (traceLift c A φ)`. -/
private theorem networkEnergy_traceWeight_eq_traceLift {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) (φ : A → ℝ) :
    networkEnergy (traceWeight c A) φ = networkEnergy c (traceLift c A φ) := by
  classical
  have htr_diag :=
    isZeroDiagConductance_iff.mp (isZeroDiagConductance_traceWeight hc_zero hc_conn hA)
  let e : A → V → ℝ := fun a ↦ harmonicExtension c (A : Set V) (deltaFn a.1)
  have hsum1_e : (∑ b : A, e b) = fun _ ↦ 1 := by
    have h := traceLift_eq_sum_delta hc_conn hA (fun _ ↦ (1 : ℝ))
    simpa [traceLift_one hc_conn hA] using h.symm
  have hrow_sum : ∀ a : A, ∑ b : A, networkDirichlet c (e a) (e b) = 0 := fun a ↦ by
    have hlin : ∀ s : Finset A,
        (∑ b ∈ s, networkDirichlet c (e a) (e b)) = networkDirichlet c (e a) (∑ b ∈ s, e b) :=
      fun s ↦ by
        induction s using Finset.induction with
        | empty => simp [networkDirichlet_def]
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb, networkDirichlet_add_right, ih]
    rw [hlin Finset.univ, hsum1_e, networkDirichlet_const_right]
  have hoff : ∀ {a b : A}, a ≠ b →
      (traceWeight c A a b : ℝ) = -networkDirichlet c (e a) (e b) := fun {a b} hab ↦ by
    rw [traceWeight_coe_eq hc_zero hc_conn hA a b]
    simp [hab, e]
  have hdiag : ∀ a : A, networkDirichlet c (e a) (e a) = ∑ b : A, (traceWeight c A a b : ℝ) :=
    fun a ↦ by
      have h1 := hrow_sum a
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ networkDirichlet c (e a) (e b))
        (Finset.mem_univ a)] at h1
      have heq : networkDirichlet c (e a) (e a) =
          ∑ b ∈ Finset.univ.erase a, -networkDirichlet c (e a) (e b) := by
        rw [Finset.sum_neg_distrib]; linarith
      rw [heq, ← Finset.add_sum_erase Finset.univ (fun b ↦ (traceWeight c A a b : ℝ))
        (Finset.mem_univ a)]
      have h0 : (traceWeight c A a a : ℝ) = 0 := by simp [htr_diag.2 a]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      exact (hoff (Finset.mem_erase.mp hb).1.symm).symm
  have hexpand : networkEnergy c (traceLift c A φ) =
      ∑ a : A, ∑ b : A, φ a * φ b * networkDirichlet c (e a) (e b) := by
    rw [traceLift_eq_sum_delta hc_conn hA φ, networkEnergy_def]
    have hlinL : ∀ (s : Finset A) (v : V → ℝ),
        networkDirichlet c (∑ a ∈ s, φ a • e a) v =
          ∑ a ∈ s, φ a * networkDirichlet c (e a) v := fun s v ↦ by
      induction s using Finset.induction with
      | empty => simp [networkDirichlet_def]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, networkDirichlet_add_left, networkDirichlet_smul_left, ih,
          Finset.sum_insert ha]
    have hlinR : ∀ (a : A) (s : Finset A),
        networkDirichlet c (e a) (∑ b ∈ s, φ b • e b) =
          ∑ b ∈ s, φ b * networkDirichlet c (e a) (e b) := fun a s ↦ by
      induction s using Finset.induction with
      | empty => simp [networkDirichlet_def]
      | insert b s hb ih =>
        rw [Finset.sum_insert hb, networkDirichlet_add_right, networkDirichlet_smul_right, ih,
          Finset.sum_insert hb]
    rw [hlinL Finset.univ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hlinR a Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexpand, networkEnergy_eq_half_sum_sq]
  have hpair : ∀ a b : A,
      φ a * φ b * networkDirichlet c (e a) (e b) =
        if a = b then φ a ^ 2 * ∑ b' : A, (traceWeight c A a b' : ℝ)
        else -((traceWeight c A a b : ℝ) * (φ a * φ b)) := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, hdiag a]; ring
    · simp only [hab, ↓reduceIte, hoff hab]; ring
  have h1 : (∑ a : A, ∑ b : A, φ a * φ b * networkDirichlet c (e a) (e b)) =
      (∑ a : A, ∑ b : A, (traceWeight c A a b : ℝ) * φ a ^ 2) -
        ∑ a : A, ∑ b : A, (traceWeight c A a b : ℝ) * (φ a * φ b) := by
    have hterm : ∀ a : A,
        (∑ b : A, φ a * φ b * networkDirichlet c (e a) (e b)) =
          (∑ b : A, (traceWeight c A a b : ℝ) * φ a ^ 2) -
            ∑ b : A, (traceWeight c A a b : ℝ) * (φ a * φ b) := fun a ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hsub : (∑ b ∈ Finset.univ.erase a, φ a * φ b * networkDirichlet c (e a) (e b)) =
          -∑ b ∈ Finset.univ.erase a, (traceWeight c A a b : ℝ) * (φ a * φ b) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        simp [hpair a b, hab]
      have haa := hpair a a
      simp only [↓reduceIte] at haa
      rw [haa, hsub]
      have ha0 : (traceWeight c A a a : ℝ) * (φ a * φ a) = 0 := by
        simp [htr_diag.2 a]
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ (traceWeight c A a b : ℝ) * (φ a * φ b))
        (Finset.mem_univ a), ha0, zero_add]
      have hcomm : (∑ b : A, (traceWeight c A a b : ℝ) * φ a ^ 2) =
          φ a ^ 2 * ∑ b : A, (traceWeight c A a b : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]; ring
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_sub_distrib]
  have hsymm : (∑ a : A, ∑ b : A, (traceWeight c A a b : ℝ) * φ b ^ 2) =
      ∑ a : A, ∑ b : A, (traceWeight c A a b : ℝ) * φ a ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [htr_diag.1.symm b a]
  rw [h1]
  have hsq_exp : (1 / 2 : ℝ) * ∑ a : A, ∑ b : A, (traceWeight c A a b : ℝ) * (φ a - φ b) ^ 2 =
      (1 / 2 : ℝ) * ((∑ a : A, ∑ b : A, (traceWeight c A a b : ℝ) * φ a ^ 2) +
        (∑ a : A, ∑ b : A, (traceWeight c A a b : ℝ) * φ b ^ 2) -
        2 * ∑ a : A, ∑ b : A, (traceWeight c A a b : ℝ) * (φ a * φ b)) := by
    congr 1
    simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have htwo : (∑ x : A, ∑ y : A, (traceWeight c A x y : ℝ) * (2 * φ x * φ y)) =
        2 * ∑ x : A, ∑ y : A, (traceWeight c A x y : ℝ) * (φ x * φ y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [htwo]
    ring
  rw [hsq_exp, hsymm]
  ring

/-- Public energy preservation identity for `traceWeight c A`: for any `f : V → ℝ`,
`networkEnergy (traceWeight c A) (fun a ↦ f a.1) = networkEnergy c (harmonicExtension c A f)`. -/
theorem networkEnergy_traceWeight_eq {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) (f : V → ℝ) :
    networkEnergy (traceWeight c A) (fun a : A ↦ f a.1) =
      networkEnergy c (harmonicExtension c (A : Set V) f) := by
  classical
  have heq := networkEnergy_traceWeight_eq_traceLift hc_zero hc_conn hA (fun a : A ↦ f a.1)
  have hcongr : traceLift c A (fun a : A ↦ f a.1) = harmonicExtension c (A : Set V) f := by
    refine harmonicExtension_congr hc_conn (Finset.coe_nonempty.mpr hA) fun x hx ↦ ?_
    simp [extendZero, Finset.mem_coe.mp hx]
  rwa [hcongr] at heq

/-- On `Finset.univ`, `traceWeight c Finset.univ` equals `c`. -/
theorem traceWeight_univ_eq {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    (a b : ↥(Finset.univ : Finset V)) :
    traceWeight c Finset.univ a b = c a.1 b.1 := by
  classical
  have hc' := isZeroDiagConductance_iff.mp hc_zero
  ext
  rw [traceWeight_coe_eq hc_zero hc_conn Finset.univ_nonempty a b]
  by_cases hab : a = b
  · subst hab; simp [hc'.2 a.1]
  · simp only [hab, ↓reduceIte]
    rw [traceWeightReal_eq_sum hc_zero hc_conn Finset.univ_nonempty hab]
    have hlift : harmonicExtension c ((Finset.univ : Finset V) : Set V) (deltaFn a.1) =
        deltaFn a.1 := by
      refine (eq_harmonicExtension_of_isHarmonicOn hc_conn
        (Finset.coe_nonempty.mpr Finset.univ_nonempty) ⟨fun _ _ ↦ rfl, fun g hg ↦ ?_⟩).symm
      have hg0 : g = 0 := funext fun x ↦ hg x (Finset.mem_univ x)
      simp [hg0, networkDirichlet_def]
    rw [hlift]
    have hsum : ∑ y : V, (c b.1 y : ℝ) * deltaFn a.1 y = (c b.1 a.1 : ℝ) := by
      rw [Finset.sum_eq_single a.1]
      · simp [deltaFn_self]
      · intro y _ hya; simp [deltaFn_of_ne hya]
      · intro hmem; exact absurd (Finset.mem_univ a.1) hmem
    rw [hsum, hc'.1.symm b.1 a.1]

/-- Preservation of pairwise effective conductances on `A`: for every `a ≠ b : A`,
`effectiveConductance (traceWeight c A) {a} {b} = effectiveConductance c {a.1} {b.1}`. -/
theorem effectiveConductance_traceWeight_eq {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) {a b : A} (hab : a ≠ b) :
    effectiveConductance (traceWeight c A) {a} {b} = effectiveConductance c {a.1} {b.1} := by
  classical
  have hab_v : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have hle₁ :
      effectiveConductance (traceWeight c A) {a} {b} ≤ effectiveConductance c {a.1} {b.1} := by
    rw [effectiveConductance_def c ({a.1} : Set V) ({b.1} : Set V)]
    refine le_csInf
      (Set.Nonempty.image (networkEnergy c)
        (voltageSet_nonempty (Set.disjoint_singleton.mpr hab_v))) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf' := mem_voltageSet_iff.mp hf
    let φ : A → ℝ := fun z ↦ f z.1
    have hφ : φ ∈ voltageSet {a} {b} := by
      rw [mem_voltageSet_iff]
      exact ⟨fun z hz ↦ hf'.1 z.1 (by simp [mem_singleton_iff.mp hz]),
        fun z hz ↦ hf'.2 z.1 (by simp [mem_singleton_iff.mp hz])⟩
    have hbound := effectiveConductance_le_networkEnergy (traceWeight c A) hφ
    rw [networkEnergy_traceWeight_eq_traceLift hc_zero hc_conn hA φ] at hbound
    refine hbound.trans (networkEnergy_harmonicExtension_le hc_conn (Finset.coe_nonempty.mpr hA) ?_)
    intro z hz
    simp [extendZero, Finset.mem_coe.mp hz, φ]
  have hle₂ :
      effectiveConductance c {a.1} {b.1} ≤ effectiveConductance (traceWeight c A) {a} {b} := by
    rw [effectiveConductance_def (traceWeight c A) ({a} : Set A) ({b} : Set A)]
    refine le_csInf
      (Set.Nonempty.image (networkEnergy (traceWeight c A))
        (voltageSet_nonempty (Set.disjoint_singleton.mpr hab))) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hφ' := mem_voltageSet_iff.mp hφ
    have hlift_mem : traceLift c A φ ∈ voltageSet {a.1} {b.1} := by
      rw [mem_voltageSet_iff]
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [mem_singleton_iff.mp hz, traceLift_mem hc_conn hA φ a, hφ'.1 a rfl]
      · rw [mem_singleton_iff.mp hz, traceLift_mem hc_conn hA φ b, hφ'.2 b rfl]
    rw [networkEnergy_traceWeight_eq_traceLift hc_zero hc_conn hA φ]
    exact effectiveConductance_le_networkEnergy c hlift_mem
  exact le_antisymm hle₁ hle₂

/-- Preservation of pairwise effective resistances on `A`. -/
theorem effectiveResistance_traceWeight_eq {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ≥0} (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) (a b : A) :
    effectiveResistance (traceWeight c A) a b = effectiveResistance c a.1 b.1 := by
  by_cases hab : a = b
  · subst hab; simp [effectiveResistance_self]
  · rw [effectiveResistance_def, effectiveResistance_def,
      effectiveConductance_traceWeight_eq hc_zero hc_conn hA hab]

end TraceConductance

/-! ### 4. Green's Function Inversion and Uniqueness of Conductance Networks (Kigami 2.1.6) -/

section GreenFunctionUniqueness

private def greenKernel {A : Type*} [Fintype A] (w : A → A → ℝ≥0) (p x : A) : A → ℝ :=
  @dite _ (x = p) (Classical.propDecidable _) (fun _ ↦ 0) fun _ ↦
    effectiveResistance w x p • harmonicExtension w ({x, p} : Set A) (deltaFn x)

private lemma greenKernel_base {A : Type*} [Fintype A] [Nonempty A]
    {w : A → A → ℝ≥0} (hw_conn : ∀ a b : A, a ≠ b → 0 < effectiveConductance w {a} {b})
    (p x : A) : greenKernel w p x p = 0 := by
  classical
  by_cases hxp : x = p
  · simp [greenKernel, hxp]
  · simp [greenKernel, hxp,
      harmonicExtension_mem hw_conn ⟨x, Set.mem_insert x _⟩ _
        (Set.mem_insert_of_mem x (Set.mem_singleton p)),
      deltaFn_of_ne (fun h ↦ hxp h.symm)]

private lemma networkEnergy_harmonicExtension_pair {A : Type*} [Fintype A] [Nonempty A]
    {w : A → A → ℝ≥0} (hw_conn : ∀ a b : A, a ≠ b → 0 < effectiveConductance w {a} {b})
    {x p : A} (hxp : x ≠ p) :
    networkEnergy w (harmonicExtension w ({x, p} : Set A) (deltaFn x)) =
      effectiveConductance w {x} {p} := by
  have hmem : harmonicExtension w ({x, p} : Set A) (deltaFn x) ∈ voltageSet {x} {p} := by
    rw [mem_voltageSet_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [mem_singleton_iff.mp hz,
        harmonicExtension_mem hw_conn ⟨x, Set.mem_insert x _⟩ _ (Set.mem_insert x _),
        deltaFn_self]
    · rw [mem_singleton_iff.mp hz,
        harmonicExtension_mem hw_conn ⟨x, Set.mem_insert x _⟩ _
          (Set.mem_insert_of_mem x (Set.mem_singleton p)),
        deltaFn_of_ne hxp.symm]
  refine le_antisymm ?_ (effectiveConductance_le_networkEnergy w hmem)
  rw [effectiveConductance_def]
  refine le_csInf (Set.Nonempty.image _ (voltageSet_nonempty (Set.disjoint_singleton.mpr hxp))) ?_
  rintro _ ⟨f, hf, rfl⟩
  have hf' := mem_voltageSet_iff.mp hf
  refine networkEnergy_harmonicExtension_le hw_conn ⟨x, Set.mem_insert x _⟩ ?_
  rintro z (rfl | hz)
  · rw [hf'.1 z rfl, deltaFn_self]
  · rw [mem_singleton_iff.mp hz, hf'.2 p rfl, deltaFn_of_ne hxp.symm]

private lemma greenKernel_reproducing {A : Type*} [Fintype A] [Nonempty A]
    {w : A → A → ℝ≥0} (hw_conn : ∀ a b : A, a ≠ b → 0 < effectiveConductance w {a} {b})
    (p x : A) {φ : A → ℝ} (hφp : φ p = 0) :
    networkDirichlet w (greenKernel w p x) φ = φ x := by
  classical
  by_cases hxp : x = p
  · subst hxp; simp [greenKernel, hφp, networkDirichlet_def]
  · let h := harmonicExtension w ({x, p} : Set A) (deltaFn x)
    let ψ : A → ℝ := φ - φ x • h
    have hψ_van : ∀ z ∈ ({x, p} : Set A), ψ z = 0 := by
      rintro z (rfl | hz)
      · simp [ψ, h, harmonicExtension_mem hw_conn ⟨z, Set.mem_insert z _⟩ _ (Set.mem_insert z _),
          deltaFn_self]
      · rw [mem_singleton_iff.mp hz]
        simp only [ψ, h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hφp]
        rw [harmonicExtension_mem hw_conn ⟨x, Set.mem_insert x _⟩ _
          (Set.mem_insert_of_mem x (Set.mem_singleton p)), deltaFn_of_ne (Ne.symm hxp), mul_zero,
          sub_zero]
    have horth : networkDirichlet w h ψ = 0 := by
      rw [networkDirichlet_symm]
      exact networkDirichlet_harmonicExtension_eq_zero hw_conn ⟨x, Set.mem_insert x _⟩ _ hψ_van
    have hsplit : φ = φ x • h + ψ := by simp [ψ]
    have hg_eq : greenKernel w p x = effectiveResistance w x p • h := by
      simp [greenKernel, hxp, h]
    rw [hg_eq, networkDirichlet_smul_left]
    conv_lhs => rw [hsplit]
    rw [networkDirichlet_add_right, horth, add_zero, networkDirichlet_smul_right,
      ← networkEnergy_def, networkEnergy_harmonicExtension_pair hw_conn hxp,
      effectiveResistance_def, mul_left_comm, inv_mul_cancel₀ (hw_conn x p hxp).ne', mul_one]

private lemma greenKernel_eq_effectiveResistance {A : Type*} [Fintype A] [Nonempty A]
    {w : A → A → ℝ≥0} (hw_conn : ∀ a b : A, a ≠ b → 0 < effectiveConductance w {a} {b})
    (p x y : A) :
    greenKernel w p x y =
      (effectiveResistance w x p + effectiveResistance w y p - effectiveResistance w x y) / 2 := by
  classical
  by_cases hxp : x = p
  · subst hxp
    simp [greenKernel, effectiveResistance_self, effectiveResistance_symm]
  by_cases hyp : y = p
  · subst hyp
    rw [greenKernel_base hw_conn y x, effectiveResistance_self, effectiveResistance_symm,
      add_zero, sub_self, zero_div]
  have hsymm_G : greenKernel w p x y = greenKernel w p y x := by
    have h1 := greenKernel_reproducing hw_conn p y (greenKernel_base hw_conn p x)
    have h2 := greenKernel_reproducing hw_conn p x (greenKernel_base hw_conn p y)
    rw [← h1, networkDirichlet_symm, h2]
  have hself : ∀ z : A, z ≠ p → greenKernel w p z z = effectiveResistance w z p := fun z hzp ↦ by
    simp [greenKernel, hzp,
      harmonicExtension_mem hw_conn ⟨z, Set.mem_insert z _⟩ _ (Set.mem_insert z _), deltaFn_self]
  by_cases hxy : x = y
  · subst hxy
    rw [hself x hxp, effectiveResistance_self]
    ring
  have hxx : greenKernel w p x x = effectiveResistance w x p := hself x hxp
  have hyy : greenKernel w p y y = effectiveResistance w y p := hself y hyp
  let d : A → ℝ := greenKernel w p x - greenKernel w p y
  have hd_p : d p = 0 := by simp [d, greenKernel_base hw_conn p x, greenKernel_base hw_conn p y]
  have hd_en : networkEnergy w d = d x - d y := by
    rw [networkEnergy_def, show d = greenKernel w p x - greenKernel w p y from rfl,
      networkDirichlet_sub_left, greenKernel_reproducing hw_conn p x hd_p,
      greenKernel_reproducing hw_conn p y hd_p]
  have hd_pos : 0 < d x - d y := by
    refine lt_of_le_of_ne (hd_en ▸ networkEnergy_nonneg w d) ?_
    intro h0
    have hen0 : networkEnergy w d = 0 := hd_en.trans h0.symm
    obtain ⟨r, hr⟩ := (networkEnergy_eq_zero_iff_const hw_conn _).mp hen0
    have hr0 : r = 0 := by
      have := congr_fun hr p
      simpa [hd_p] using this.symm
    have hd0 : d = 0 := by ext z; simp [hr, hr0]
    have hrep := greenKernel_reproducing hw_conn p x (φ := deltaFn x)
      (deltaFn_of_ne (Ne.symm hxp))
    have hrep' := greenKernel_reproducing hw_conn p y (φ := deltaFn x)
      (deltaFn_of_ne (Ne.symm hxp))
    have hdiff0 : networkDirichlet w d (deltaFn x) = 0 := by simp [hd0, networkDirichlet_def]
    rw [show d = greenKernel w p x - greenKernel w p y from rfl, networkDirichlet_sub_left,
      hrep, hrep', deltaFn_self, deltaFn_of_ne (Ne.symm hxy), sub_zero] at hdiff0
    exact one_ne_zero hdiff0
  have hd_harm : IsHarmonicOn w ({x, y} : Set A) ((d x - d y) • deltaFn x) (d - fun _ ↦ d y) := by
    refine ⟨?_, fun ψ hψ ↦ ?_⟩
    · rintro z (rfl | hz)
      · simp [deltaFn_self]
      · rw [mem_singleton_iff.mp hz]; simp [deltaFn_of_ne (Ne.symm hxy)]
    · let ψ₀ : A → ℝ := ψ - fun _ ↦ ψ p
      have hψ₀p : ψ₀ p = 0 := by simp [ψ₀]
      have hψ₀x : ψ₀ x = -ψ p := by simp [ψ₀, hψ x (Set.mem_insert x _)]
      have hψ₀y : ψ₀ y = -ψ p := by
        simp [ψ₀, hψ y (Set.mem_insert_of_mem x (Set.mem_singleton y))]
      rw [networkDirichlet_sub_right, networkDirichlet_const_right, sub_zero,
        ← show networkDirichlet w ψ₀ d = networkDirichlet w ψ d by
          rw [networkDirichlet_sub_left, networkDirichlet_const_left, sub_zero],
        networkDirichlet_symm, show d = greenKernel w p x - greenKernel w p y from rfl,
        networkDirichlet_sub_left, greenKernel_reproducing hw_conn p x hψ₀p,
        greenKernel_reproducing hw_conn p y hψ₀p, hψ₀x, hψ₀y, sub_self]
  have hd_eq := eq_harmonicExtension_of_isHarmonicOn hw_conn ⟨x, Set.mem_insert x _⟩ hd_harm
  have hd_eq' : d - (fun _ ↦ d y) = (d x - d y) • harmonicExtension w ({x, y} : Set A)
      (deltaFn x) := by
    rw [hd_eq, harmonicExtension_smul hw_conn ⟨x, Set.mem_insert x _⟩]
  have hen_shift : networkEnergy w (d - fun _ ↦ d y) = networkEnergy w d := by
    rw [networkEnergy_def, networkEnergy_def,
      show d - (fun _ ↦ d y) = fun z ↦ d z + (-d y) by
        ext z; dsimp only [Pi.sub_apply]; ring,
      networkDirichlet_add_const_left, networkDirichlet_add_const_right]
  have hd_quad : d x - d y = (d x - d y) ^ 2 * effectiveConductance w {x} {y} := by
    calc d x - d y = networkEnergy w d := hd_en.symm
      _ = networkEnergy w (d - fun _ ↦ d y) := hen_shift.symm
      _ = networkEnergy w ((d x - d y) • harmonicExtension w ({x, y} : Set A) (deltaFn x)) := by
          rw [hd_eq']
      _ = (d x - d y) ^ 2 * effectiveConductance w {x} {y} := by
          rw [networkEnergy_def, networkDirichlet_smul_left, networkDirichlet_smul_right,
            ← networkEnergy_def, networkEnergy_harmonicExtension_pair hw_conn hxy, sq, mul_assoc]
  have hR_eq : d x - d y = effectiveResistance w x y := by
    have hc_pos := hw_conn x y hxy
    rw [effectiveResistance_def]
    have hsq_eq :
        (d x - d y) * 1 = (d x - d y) * ((d x - d y) * effectiveConductance w {x} {y}) := by
      linarith [sq (d x - d y)]
    have hmul : (d x - d y) * effectiveConductance w {x} {y} = 1 :=
      (mul_left_cancel₀ hd_pos.ne' hsq_eq).symm
    exact eq_inv_of_mul_eq_one_left hmul
  have hexpand : d x - d y = effectiveResistance w x p + effectiveResistance w y p -
      2 * greenKernel w p x y := by
    dsimp [d]
    rw [hxx, hyy, hsymm_G]
    ring
  linarith

private noncomputable def spanGreenEquiv {A : Type*} [Fintype A] [Nonempty A]
    {w₁ w₂ : A → A → ℝ≥0}
    (hc₁ : ∀ a b : A, a ≠ b → 0 < effectiveConductance w₁ {a} {b})
    (hc₂ : ∀ a b : A, a ≠ b → 0 < effectiveConductance w₂ {a} {b})
    (hR : ∀ a b : A, effectiveResistance w₁ a b = effectiveResistance w₂ a b)
    (p : A) :
    { _h : Unit // ∀ φ ψ : A → ℝ, φ p = 0 → ψ p = 0 →
      networkDirichlet w₁ φ ψ = networkDirichlet w₂ φ ψ } := by
  have hG : ∀ x y : A, greenKernel w₁ p x y = greenKernel w₂ p x y := fun x y ↦ by
    rw [greenKernel_eq_effectiveResistance hc₁, greenKernel_eq_effectiveResistance hc₂,
      hR x p, hR y p, hR x y]
  let cd : InnerProductSpace.Core ℝ (DirichletZeroSpace A w₁ ({p} : Set A)) :=
    { inner := fun f g ↦ networkDirichlet w₁ f.toFun g.toFun
      conj_inner_symm := fun f g ↦ by simp [networkDirichlet_symm]
      re_inner_nonneg := fun f ↦ by
        rw [RCLike.re_to_real, ← networkEnergy_def]
        exact networkEnergy_nonneg w₁ f.toFun
      definite := fun f hf ↦ dirichletZeroSpace_definite hc₁ ⟨p, rfl⟩ f hf
      add_left := fun f g h ↦ networkDirichlet_add_left w₁ f.toFun g.toFun h.toFun
      smul_left := fun f g r ↦ networkDirichlet_smul_left w₁ r f.toFun g.toFun }
  let _ : InnerProductSpace.Core ℝ (DirichletZeroSpace A w₁ ({p} : Set A)) := cd
  let _ : NormedAddCommGroup (DirichletZeroSpace A w₁ ({p} : Set A)) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ (DirichletZeroSpace A w₁ ({p} : Set A)) :=
    InnerProductSpace.ofCore cd.toCore
  let e : DirichletZeroSpace A w₁ ({p} : Set A) ≃ₗ[ℝ] zeroOnSubspace A ({p} : Set A) :=
    { toFun := fun g ↦ ⟨g.toFun, g.vanish⟩
      invFun := fun g ↦ ⟨g.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : FiniteDimensional ℝ (DirichletZeroSpace A w₁ ({p} : Set A)) :=
    LinearEquiv.finiteDimensional e.symm
  have _ : CompleteSpace (DirichletZeroSpace A w₁ ({p} : Set A)) :=
    FiniteDimensional.completeSpace ℝ _
  let gVec : A → DirichletZeroSpace A w₁ ({p} : Set A) :=
    fun x ↦ ⟨greenKernel w₁ p x, fun z hz ↦ by
      rw [mem_singleton_iff.mp hz]; exact greenKernel_base hc₁ p x⟩
  let S : Submodule ℝ (DirichletZeroSpace A w₁ ({p} : Set A)) :=
    Submodule.span ℝ (Set.range gVec)
  have hS_orth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    have hvan : ∀ x : A, φ.toFun x = 0 := fun x ↦ by
      have h0 := (Submodule.mem_orthogonal S φ).mp hφ (gVec x)
        (Submodule.subset_span (Set.mem_range_self x))
      have hrep := greenKernel_reproducing hc₁ p x (φ := φ.toFun) (φ.vanish p rfl)
      have hinn : ⟪gVec x, φ⟫_ℝ = networkDirichlet w₁ (greenKernel w₁ p x) φ.toFun := rfl
      rw [h0] at hinn
      exact hrep.symm.trans hinn.symm
    ext x
    exact hvan x
  have hbot_orth : (⊥ : Submodule ℝ (DirichletZeroSpace A w₁ ({p} : Set A)))ᗮ = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ (Submodule.mem_orthogonal _ x).mpr fun y hy ↦ by
      simp only [Submodule.mem_bot] at hy
      rw [hy, inner_zero_left]
  have hS_top : S = ⊤ :=
    (Submodule.orthogonal_orthogonal S).symm.trans (by rw [hS_orth, hbot_orth])
  refine ⟨(), fun φ ψ hφ hψ ↦ ?_⟩
  let φ' : DirichletZeroSpace A w₁ ({p} : Set A) := ⟨φ, fun z hz ↦ (mem_singleton_iff.mp hz) ▸ hφ⟩
  let ψ' : DirichletZeroSpace A w₁ ({p} : Set A) := ⟨ψ, fun z hz ↦ (mem_singleton_iff.mp hz) ▸ hψ⟩
  have hmemφ : φ' ∈ S := hS_top ▸ Submodule.mem_top
  have hmemψ : ψ' ∈ S := hS_top ▸ Submodule.mem_top
  have hstepL : ∀ v ∈ S, ∀ u ∈ S,
      networkDirichlet w₁ v.toFun u.toFun = networkDirichlet w₂ v.toFun u.toFun := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ ↦ ∀ u ∈ S,
      networkDirichlet w₁ v.toFun u.toFun = networkDirichlet w₂ v.toFun u.toFun) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, rfl⟩ u hu
      refine Submodule.span_induction (p := fun u _ ↦
        networkDirichlet w₁ (gVec x).toFun u.toFun =
          networkDirichlet w₂ (gVec x).toFun u.toFun) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨y, rfl⟩
        have h1 := greenKernel_reproducing hc₁ p x (φ := greenKernel w₁ p y)
          (greenKernel_base hc₁ p y)
        have h2 := greenKernel_reproducing hc₂ p x (φ := greenKernel w₂ p y)
          (greenKernel_base hc₂ p y)
        change networkDirichlet w₁ (greenKernel w₁ p x) (greenKernel w₁ p y) =
          networkDirichlet w₂ (greenKernel w₁ p x) (greenKernel w₁ p y)
        rw [h1, show greenKernel w₁ p x = greenKernel w₂ p x from funext (hG x),
          show greenKernel w₁ p y = greenKernel w₂ p y from funext (hG y), h2]
      · simp [networkDirichlet_def]
      · intro u₁ u₂ _ _ ih₁ ih₂
        change networkDirichlet w₁ (gVec x).toFun (u₁.toFun + u₂.toFun) =
          networkDirichlet w₂ (gVec x).toFun (u₁.toFun + u₂.toFun)
        rw [networkDirichlet_add_right, networkDirichlet_add_right, ih₁, ih₂]
      · intro r u _ ih
        change networkDirichlet w₁ (gVec x).toFun (r • u.toFun) =
          networkDirichlet w₂ (gVec x).toFun (r • u.toFun)
        rw [networkDirichlet_smul_right, networkDirichlet_smul_right, ih]
    · intro u _
      simp [networkDirichlet_def]
    · intro v₁ v₂ _ _ ih₁ ih₂ u hu
      change networkDirichlet w₁ (v₁.toFun + v₂.toFun) u.toFun =
        networkDirichlet w₂ (v₁.toFun + v₂.toFun) u.toFun
      rw [networkDirichlet_add_left, networkDirichlet_add_left, ih₁ u hu, ih₂ u hu]
    · intro r v _ ih u hu
      change networkDirichlet w₁ (r • v.toFun) u.toFun =
        networkDirichlet w₂ (r • v.toFun) u.toFun
      rw [networkDirichlet_smul_left, networkDirichlet_smul_left, ih u hu]
  exact hstepL φ' hmemφ ψ' hmemψ

/-- **Kigami's Uniqueness Theorem for Resistance Metrics (Kigami 2001, Theorem 2.1.6)**:
any two symmetric zero-diagonal connected conductance networks `w₁, w₂` on a finite nonempty space
`A` inducing the same effective resistances are identical (`w₁ = w₂`). -/
theorem eq_of_isZeroDiagConductance_of_effectiveResistance_eq {A : Type*} [Fintype A] [Nonempty A]
    {w₁ w₂ : A → A → ℝ≥0}
    (hw₁ : IsZeroDiagConductance w₁) (hw₂ : IsZeroDiagConductance w₂)
    (hc₁ : ∀ a b : A, a ≠ b → 0 < effectiveConductance w₁ {a} {b})
    (hc₂ : ∀ a b : A, a ≠ b → 0 < effectiveConductance w₂ {a} {b})
    (hR : ∀ a b : A, effectiveResistance w₁ a b = effectiveResistance w₂ a b) :
    w₁ = w₂ := by
  have hw₁' := isZeroDiagConductance_iff.mp hw₁
  have hw₂' := isZeroDiagConductance_iff.mp hw₂
  let p : A := Classical.arbitrary A
  have hdir_zero := (spanGreenEquiv hc₁ hc₂ hR p).2
  have hdir_all : ∀ φ ψ : A → ℝ, networkDirichlet w₁ φ ψ = networkDirichlet w₂ φ ψ := by
    intro φ ψ
    have h1 := hdir_zero (fun z ↦ φ z - φ p) (fun z ↦ ψ z - ψ p) (sub_self _) (sub_self _)
    have hL : networkDirichlet w₁ (fun z ↦ φ z - φ p) (fun z ↦ ψ z - ψ p) =
        networkDirichlet w₁ φ ψ := by
      rw [show (fun z ↦ φ z - φ p) = fun z ↦ φ z + (-φ p) by ext z; ring,
        show (fun z ↦ ψ z - ψ p) = fun z ↦ ψ z + (-ψ p) by ext z; ring,
        networkDirichlet_add_const_left, networkDirichlet_add_const_right]
    have hR' : networkDirichlet w₂ (fun z ↦ φ z - φ p) (fun z ↦ ψ z - ψ p) =
        networkDirichlet w₂ φ ψ := by
      rw [show (fun z ↦ φ z - φ p) = fun z ↦ φ z + (-φ p) by ext z; ring,
        show (fun z ↦ ψ z - ψ p) = fun z ↦ ψ z + (-ψ p) by ext z; ring,
        networkDirichlet_add_const_left, networkDirichlet_add_const_right]
    rwa [hL, hR'] at h1
  ext a b
  by_cases hab : a = b
  · subst hab; simp [hw₁'.2 a, hw₂'.2 a]
  · have heval : ∀ (w : A → A → ℝ≥0), IsZeroDiagConductance w →
        networkDirichlet w (deltaFn a) (deltaFn b) = -(w b a : ℝ) := by
      intro w hw
      have hw' := isZeroDiagConductance_iff.mp hw
      rw [networkDirichlet_symm, networkDirichlet_deltaFn_eq hw'.1 b (deltaFn a)]
      have hzero : deltaFn a b = 0 := deltaFn_of_ne (Ne.symm hab)
      simp only [hzero, zero_sub, mul_neg, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp [deltaFn_self]
      · intro y _ hya; simp [deltaFn_of_ne hya]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    have hd := hdir_all (deltaFn a) (deltaFn b)
    rw [heval w₁ hw₁, heval w₂ hw₂, hw₁'.1.symm b a, hw₂'.1.symm b a] at hd
    exact neg_inj.mp hd

end GreenFunctionUniqueness

/-! ### 5. Kigami Theorems 2.1.6 and 2.1.14 and Polarized Resistance Form -/

section KigamiFiniteNetwork

/-- **Kigami's Finite-Network Resistance Metric and Trace Conductance Theorems (Kigami 2001,
Theorems 2.1.6 and 2.1.14)** proved unconditionally under standard Lean axioms: for every finite
nonempty electrically connected zero-diagonal conductance network `(V, c)`,
1. `effectiveResistance c` satisfies `IsKigamiResistanceMetric (effectiveResistance c)`,
2. `traceConductanceWeight (effectiveResistance c) Finset.univ` recovers `c`, and
3. `kigamiResistanceENNReal (effectiveResistance c) f = ENNReal.ofReal (networkEnergy c f)`
   for every `f : V → ℝ`. -/
theorem effectiveResistance_isKigamiResistanceMetric_and_trace
    {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ≥0}
    (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y}) :
    IsKigamiResistanceMetric (effectiveResistance c) ∧
      (∀ a b : ↥(Finset.univ : Finset V),
        traceConductanceWeight (effectiveResistance c) Finset.univ a b = c a.1 b.1) ∧
      ∀ f : V → ℝ,
        kigamiResistanceENNReal (effectiveResistance c) f = ENNReal.ofReal (networkEnergy c f) := by
  have hmetric : IsKigamiResistanceMetric (effectiveResistance c) := by
    rw [isKigamiResistanceMetric_def]
    refine ⟨effectiveResistance_self c, effectiveResistance_symm c, fun x y hxy ↦ ?_,
      fun A hA ↦ ?_⟩
    · rw [effectiveResistance_def]
      exact inv_pos.mpr (hc_conn x y hxy)
    · refine ⟨traceWeight c A, ⟨isZeroDiagConductance_traceWeight hc_zero hc_conn hA,
        fun a b hab ↦ ?_⟩, fun w ⟨hw_zero, hw_eff⟩ ↦ ?_⟩
      · have hpos : 0 < effectiveConductance (traceWeight c A) {a} {b} := by
          rw [effectiveConductance_traceWeight_eq hc_zero hc_conn hA hab]
          exact hc_conn a.1 b.1 (fun h ↦ hab (Subtype.ext h))
        exact ⟨hpos, (effectiveResistance_traceWeight_eq hc_zero hc_conn hA a b).symm⟩
      · have _ : Nonempty A := Finset.Nonempty.coe_sort hA
        have hc_tr : ∀ a b : A, a ≠ b → 0 < effectiveConductance (traceWeight c A) {a} {b} :=
          fun a b hab ↦ by
            rw [effectiveConductance_traceWeight_eq hc_zero hc_conn hA hab]
            exact hc_conn a.1 b.1 (fun h ↦ hab (Subtype.ext h))
        refine eq_of_isZeroDiagConductance_of_effectiveResistance_eq
          hw_zero (isZeroDiagConductance_traceWeight hc_zero hc_conn hA)
          (fun a b hab ↦ (hw_eff a b hab).1) hc_tr fun a b ↦ ?_
        by_cases hab : a = b
        · subst hab; simp [effectiveResistance_self]
        · rw [← (hw_eff a b hab).2, effectiveResistance_traceWeight_eq hc_zero hc_conn hA a b]
  have htrace_eq : ∀ {A : Finset V} (hA : A.Nonempty),
      traceConductanceWeight (effectiveResistance c) A = traceWeight c A := fun {A} hA ↦ by
    refine (eq_traceConductanceWeight_of_realizes hmetric hA
      (isZeroDiagConductance_traceWeight hc_zero hc_conn hA) fun a b hab ↦ ?_).symm
    have hpos : 0 < effectiveConductance (traceWeight c A) {a} {b} := by
      rw [effectiveConductance_traceWeight_eq hc_zero hc_conn hA hab]
      exact hc_conn a.1 b.1 (fun h ↦ hab (Subtype.ext h))
    exact ⟨hpos, (effectiveResistance_traceWeight_eq hc_zero hc_conn hA a b).symm⟩
  refine ⟨hmetric, fun a b ↦ ?_, fun f ↦ ?_⟩
  · rw [htrace_eq Finset.univ_nonempty, traceWeight_univ_eq hc_zero hc_conn a b]
  · rw [kigamiResistanceENNReal_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun A hA ↦ ?_
      rw [htrace_eq hA, networkEnergy_traceWeight_eq hc_zero hc_conn hA f]
      refine ENNReal.ofReal_le_ofReal
        (networkEnergy_harmonicExtension_le hc_conn (Finset.coe_nonempty.mpr hA) fun _ _ ↦ rfl)
    · refine le_iSup₂_of_le (Finset.univ : Finset V) Finset.univ_nonempty ?_
      have huniv : networkEnergy (traceConductanceWeight (effectiveResistance c) Finset.univ)
          (fun a : ↥(Finset.univ : Finset V) ↦ f a.1) = networkEnergy c f := by
        rw [htrace_eq Finset.univ_nonempty,
          networkEnergy_eq_half_sum_sq, networkEnergy_eq_half_sum_sq]
        congr 1
        let e : ↥(Finset.univ : Finset V) ≃ V := Equiv.subtypeUnivEquiv Finset.mem_univ
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [traceWeight_univ_eq hc_zero hc_conn a b]
        rfl
      rw [huniv]

/-- Identification of `traceConductanceWeight (effectiveResistance c) A` with `traceWeight c A`. -/
theorem traceConductanceWeight_effectiveResistance_eq
    {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ≥0}
    (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    {A : Finset V} (hA : A.Nonempty) :
    traceConductanceWeight (effectiveResistance c) A = traceWeight c A := by
  have h := effectiveResistance_isKigamiResistanceMetric_and_trace hc_zero hc_conn
  refine (eq_traceConductanceWeight_of_realizes h.1 hA
    (isZeroDiagConductance_traceWeight hc_zero hc_conn hA) fun a b hab ↦ ?_).symm
  have hpos : 0 < effectiveConductance (traceWeight c A) {a} {b} := by
    rw [effectiveConductance_traceWeight_eq hc_zero hc_conn hA hab]
    exact hc_conn a.1 b.1 (fun h' ↦ hab (Subtype.ext h'))
  exact ⟨hpos, (effectiveResistance_traceWeight_eq hc_zero hc_conn hA a b).symm⟩

/-- Polarization identity:
`kigamiPolarizedEnergy (effectiveResistance c) f g = networkDirichlet c f g`. -/
theorem kigamiPolarizedEnergy_effectiveResistance_eq
    {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ≥0}
    (hc_zero : IsZeroDiagConductance c)
    (hc_conn : ∀ x y : V, x ≠ y → 0 < effectiveConductance c {x} {y})
    (f g : V → ℝ) :
    kigamiPolarizedEnergy (effectiveResistance c) f g = networkDirichlet c f g := by
  have h := (effectiveResistance_isKigamiResistanceMetric_and_trace hc_zero hc_conn).2.2
  rw [kigamiPolarizedEnergy_def, h (f + g), h (f - g),
    ENNReal.toReal_ofReal (networkEnergy_nonneg c _),
    ENNReal.toReal_ofReal (networkEnergy_nonneg c _),
    networkEnergy_def, networkEnergy_def,
    networkDirichlet_add_left, networkDirichlet_add_right, networkDirichlet_add_right,
    networkDirichlet_sub_left, networkDirichlet_sub_right, networkDirichlet_sub_right,
    networkDirichlet_symm c g f]
  ring

end KigamiFiniteNetwork

/-! ### 6. Non-Degenerate Witnesses and Disconnected Counterexample -/

section Witnesses

/-- Non-degenerate 3-vertex path witness (`SimpleGraph.pathGraph 3`): verifies
`IsKigamiResistanceMetric`, trace weight on `{0, 2}` (`traceConductanceWeight` equals `1 / 2`
between endpoints `0` and `2`), and exact energy recovery `networkEnergy`. -/
private theorem witness_kigamiTraceResistance_pathThree :
    let G := SimpleGraph.pathGraph 3
    let c := G.unitConductance
    let A : Finset (Fin 3) := {0, 2}
    let a0 : A := ⟨0, by simp [A]⟩
    let a2 : A := ⟨2, by simp [A]⟩
    IsKigamiResistanceMetric (effectiveResistance c) ∧
      (∀ a b : ↥(Finset.univ : Finset (Fin 3)),
        traceConductanceWeight (effectiveResistance c) Finset.univ a b = c a.1 b.1) ∧
      traceConductanceWeight (effectiveResistance c) A a0 a2 = 1 / 2 ∧
      ∀ f : Fin 3 → ℝ,
        kigamiResistanceENNReal (effectiveResistance c) f = ENNReal.ofReal (networkEnergy c f) := by
  intro G c A a0 a2
  have hc_zero : IsZeroDiagConductance c := isZeroDiagConductance_unitConductance G
  have hc_conn : ∀ x y : Fin 3, x ≠ y → 0 < effectiveConductance c {x} {y} := fun x y hxy ↦
    G.effectiveConductance_singleton_pos_of_reachable
      (SimpleGraph.connected_pathGraph_add_one 2 x y) hxy
  have hmain := effectiveResistance_isKigamiResistanceMetric_and_trace hc_zero hc_conn
  have hA : A.Nonempty := ⟨0, by simp [A]⟩
  have hspec := traceConductanceWeight_spec hmain.1 hA
  have ha02 : a0 ≠ a2 := by decide
  have h02 : effectiveResistance (traceConductanceWeight (effectiveResistance c) A) a0 a2 = 2 := by
    rw [← (hspec.2 a0 a2 ha02).2]
    exact SimpleGraph.pathGraph_three_series_witness.2.2.1
  have htwo_pts : ∀ w : A → A → ℝ≥0, IsZeroDiagConductance w →
      effectiveResistance w a0 a2 = 2 → w a0 a2 = 1 / 2 := by
    intro w hw hR2
    have hw' := isZeroDiagConductance_iff.mp hw
    have hcard : ∀ z : A, z = a0 ∨ z = a2 := fun ⟨z, hz⟩ ↦ by
      fin_cases z
      · exact Or.inl (Subtype.ext rfl)
      · exfalso; simp [A] at hz
      · exact Or.inr (Subtype.ext rfl)
    have hen_eq : ∀ f ∈ voltageSet {a0} {a2}, networkEnergy w f = (w a0 a2 : ℝ) := fun f hf ↦ by
      have hf' := mem_voltageSet_iff.mp hf
      have hf0 : f a0 = 1 := hf'.1 a0 rfl
      have hf2 : f a2 = 0 := hf'.2 a2 rfl
      rw [networkEnergy_eq_half_sum_sq]
      have hsum_A : ∀ F : A → ℝ, ∑ z : A, F z = F a0 + F a2 := fun F ↦ by
        have hdisj : ({a0} ∪ {a2} : Finset A) = Finset.univ := by
          ext z; rcases hcard z with rfl | rfl <;> simp
        rw [← hdisj, Finset.sum_union (Finset.disjoint_singleton.mpr ha02),
          Finset.sum_singleton, Finset.sum_singleton]
      rw [hsum_A, hsum_A, hsum_A, hw'.2 a0, hw'.2 a2, hw'.1.symm a2 a0, hf0, hf2]
      norm_num
      ring
    have heff : effectiveConductance w {a0} {a2} = (w a0 a2 : ℝ) := by
      rw [effectiveConductance_def]
      have hne : (networkEnergy w '' voltageSet {a0} {a2}).Nonempty :=
        Set.Nonempty.image _ (voltageSet_nonempty (Set.disjoint_singleton.mpr ha02))
      refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨f, hf, rfl⟩; exact (hen_eq f hf).ge))
      obtain ⟨f, hf⟩ := voltageSet_nonempty (Set.disjoint_singleton.mpr ha02)
      exact (csInf_le (bddBelow_image_networkEnergy w _) ⟨f, hf, rfl⟩).trans_eq (hen_eq f hf)
    rw [effectiveResistance_def, heff] at hR2
    ext
    have hinv := congrArg Inv.inv hR2
    rw [inv_inv] at hinv
    simpa [one_div] using hinv
  exact ⟨hmain.1, hmain.2.1, htwo_pts _ hspec.1 h02, hmain.2.2⟩

/-- Negative sharpness witness: on `Fin 2` with identically zero conductance `c = 0`,
`effectiveResistance 0` vanishes everywhere and hence fails `IsKigamiResistanceMetric`. -/
theorem not_isKigamiResistanceMetric_zero_twoPoint :
    ¬ IsKigamiResistanceMetric (effectiveResistance (0 : Fin 2 → Fin 2 → ℝ≥0)) := by
  intro hR
  have hpos := (isKigamiResistanceMetric_def _ ▸ hR).2.2.1 0 1 (by decide)
  have h0 : effectiveConductance (0 : Fin 2 → Fin 2 → ℝ≥0) {0} {1} = 0 := by
    refine le_antisymm ?_ (effectiveConductance_nonneg _ (Set.disjoint_singleton.mpr (by decide)))
    obtain ⟨f, hf⟩ := voltageSet_nonempty (V := Fin 2) (A := {0}) (B := {1})
      (Set.disjoint_singleton.mpr (by decide))
    refine (effectiveConductance_le_networkEnergy 0 hf).trans_eq ?_
    simp [networkEnergy_eq_half_sum_sq]
  rw [effectiveResistance_def, h0, inv_zero] at hpos
  exact lt_irrefl 0 hpos

end Witnesses

end PaperLib.Analysis

end
