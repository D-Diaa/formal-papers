/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SimsTrichotomy.BoundaryDisks

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sims's Weyl Trichotomy and Solution-Subspace Dimensions

Sims's three-way endpoint classification (`ODE.SimsEndpointCase`: Limit Point I, Limit Point II,
Limit Circle), the `L²_w([a, b))` and finite-Sims-energy solution subspaces with
`Module.finrank ℂ (complexSLSolSpace p q w lam a b) = 2`, the main trichotomy theorem
`ODE.sims_trichotomy` (relating endpoint cases, limit radius `r_∞(λ)`, `ψ_λ ∈ L²_w`, mutual
exclusivity, exhaustiveness, and subspace dimensions), and an explicit Limit Point I witness
on `[0, ∞)` proved under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace ODE

/-! ### 1. Sims endpoint classification, solution subspaces, and `finrank = 2` -/

section ClassificationAndSpaces

/-- The three mutually exclusive endpoint cases in Sims's Weyl trichotomy. -/
inductive SimsEndpointCase : Type
  | limitPointI
  | limitPointII
  | limitCircle
  deriving DecidableEq, Repr

/-- **Sims Limit Point I**: up to scalar multiples there is a unique nonzero complex Sturm–Liouville
solution in `L²_w([a, b))`, and it has finite Sims Dirichlet energy at `(θ, K)`. -/
def IsSimsLimitPointI (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) : Prop :=
  ∃ y : ℝ → ℂ, IsComplexSLSolOn p q w lam a b y ∧ ¬ EqOn y 0 (sturmInterval a b) ∧
    HasFiniteSimsEnergyOn p q w θ K a b y ∧
    ∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → MemWeightedL2On w a b z →
      ∃ c : ℂ, EqOn z (c • y) (sturmInterval a b)

/-- Definitional unfolding of `ODE.IsSimsLimitPointI`. -/
theorem isSimsLimitPointI_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) :
    IsSimsLimitPointI p q w θ K lam a b =
      (∃ y : ℝ → ℂ, IsComplexSLSolOn p q w lam a b y ∧ ¬ EqOn y 0 (sturmInterval a b) ∧
        HasFiniteSimsEnergyOn p q w θ K a b y ∧
        ∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → MemWeightedL2On w a b z →
          ∃ c : ℂ, EqOn z (c • y) (sturmInterval a b)) := by rfl

@[simp, grind =] theorem isSimsLimitPointI_iff {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K lam : ℂ}
    {a : ℝ} {b : WithTop ℝ} :
    IsSimsLimitPointI p q w θ K lam a b ↔
      ∃ y : ℝ → ℂ, IsComplexSLSolOn p q w lam a b y ∧ ¬ EqOn y 0 (sturmInterval a b) ∧
        HasFiniteSimsEnergyOn p q w θ K a b y ∧
        ∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → MemWeightedL2On w a b z →
          ∃ c : ℂ, EqOn z (c • y) (sturmInterval a b) := Iff.rfl

/-- **Sims Limit Point II**: every complex Sturm–Liouville solution lies in `L²_w([a, b))`, while
up to scalar multiples there is a unique nonzero solution with finite Sims Dirichlet energy. -/
def IsSimsLimitPointII (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) : Prop :=
  (∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → MemWeightedL2On w a b z) ∧
    ∃ y : ℝ → ℂ, IsComplexSLSolOn p q w lam a b y ∧ ¬ EqOn y 0 (sturmInterval a b) ∧
      HasFiniteSimsEnergyOn p q w θ K a b y ∧
      ∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → HasFiniteSimsEnergyOn p q w θ K a b z →
        ∃ c : ℂ, EqOn z (c • y) (sturmInterval a b)

/-- Definitional unfolding of `ODE.IsSimsLimitPointII`. -/
theorem isSimsLimitPointII_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) :
    IsSimsLimitPointII p q w θ K lam a b =
      ((∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → MemWeightedL2On w a b z) ∧
        ∃ y : ℝ → ℂ, IsComplexSLSolOn p q w lam a b y ∧ ¬ EqOn y 0 (sturmInterval a b) ∧
          HasFiniteSimsEnergyOn p q w θ K a b y ∧
          ∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → HasFiniteSimsEnergyOn p q w θ K a b z →
            ∃ c : ℂ, EqOn z (c • y) (sturmInterval a b)) := by rfl

@[simp, grind =] theorem isSimsLimitPointII_iff {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K lam : ℂ}
    {a : ℝ} {b : WithTop ℝ} :
    IsSimsLimitPointII p q w θ K lam a b ↔
      (∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → MemWeightedL2On w a b z) ∧
        ∃ y : ℝ → ℂ, IsComplexSLSolOn p q w lam a b y ∧ ¬ EqOn y 0 (sturmInterval a b) ∧
          HasFiniteSimsEnergyOn p q w θ K a b y ∧
          ∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → HasFiniteSimsEnergyOn p q w θ K a b z →
            ∃ c : ℂ, EqOn z (c • y) (sturmInterval a b) := Iff.rfl

/-- **Sims Limit Circle**: every complex Sturm–Liouville solution has finite Sims Dirichlet energy
at `(θ, K)` on `[a, b)` (and therefore belongs to `L²_w([a, b))`). -/
def IsSimsLimitCircle (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) : Prop :=
  ∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → HasFiniteSimsEnergyOn p q w θ K a b z

/-- Definitional unfolding of `ODE.IsSimsLimitCircle`. -/
theorem isSimsLimitCircle_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) :
    IsSimsLimitCircle p q w θ K lam a b =
      (∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → HasFiniteSimsEnergyOn p q w θ K a b z) :=
  by rfl

@[simp, grind =] theorem isSimsLimitCircle_iff {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K lam : ℂ}
    {a : ℝ} {b : WithTop ℝ} :
    IsSimsLimitCircle p q w θ K lam a b ↔
      ∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z → HasFiniteSimsEnergyOn p q w θ K a b z :=
  Iff.rfl

/-- The complex vector subspace of Sturm–Liouville solutions restricted to `sturmInterval a b`. -/
def complexSLSolSpace (p q : ℝ → ℂ) (w : ℝ → ℝ) (lam : ℂ) (a : ℝ) (b : WithTop ℝ) :
    Submodule ℂ (sturmInterval a b → ℂ) where
  carrier :=
    {u | ∃ y : ℝ → ℂ, IsComplexSLSolOn p q w lam a b y ∧ ∀ x : sturmInterval a b, y x = u x}
  add_mem' := fun ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩ ↦
    ⟨y + z, hy.add hz, fun x ↦ by simp [hyu x, hzv x]⟩
  zero_mem' := ⟨0, isComplexSLSolOn_zero p q w lam a b, fun _ ↦ rfl⟩
  smul_mem' := fun c _ ⟨y, hy, hyu⟩ ↦ ⟨c • y, hy.smul c, fun x ↦ by simp [hyu x]⟩

/-- The complex vector subspace of `L²_w([a, b))` Sturm–Liouville solutions on `[a, b)`. -/
def complexSLWeightedL2Space (p q : ℝ → ℂ) (w : ℝ → ℝ) (lam : ℂ) (a : ℝ) (b : WithTop ℝ) :
    Submodule ℂ (sturmInterval a b → ℂ) where
  carrier := {u | ∃ y : ℝ → ℂ, IsComplexSLSolOn p q w lam a b y ∧ MemWeightedL2On w a b y ∧
    ∀ x : sturmInterval a b, y x = u x}
  add_mem' := fun ⟨y, hy, hyL, hyu⟩ ⟨z, hz, hzL, hzv⟩ ↦
    ⟨y + z, hy.add hz,
      hyL.add (hy.continuousOn.aestronglyMeasurable (measurableSet_sturmInterval a b))
        (hz.continuousOn.aestronglyMeasurable (measurableSet_sturmInterval a b)) hzL,
      fun x ↦ by simp [hyu x, hzv x]⟩
  zero_mem' := ⟨0, isComplexSLSolOn_zero p q w lam a b, memWeightedL2On_zero w a b, fun _ ↦ rfl⟩
  smul_mem' := fun c _ ⟨y, hy, hyL, hyu⟩ ↦
    ⟨c • y, hy.smul c, hyL.smul c, fun x ↦ by simp [hyu x]⟩

/-- The complex vector subspace of finite-Sims-energy Sturm–Liouville solutions on `[a, b)`. -/
def complexSLFiniteEnergySpace (p q : ℝ → ℂ) (w : ℝ → ℝ) (θ : ℝ) (K lam : ℂ)
    (a : ℝ) (b : WithTop ℝ) : Submodule ℂ (sturmInterval a b → ℂ) where
  carrier := {u | ∃ y : ℝ → ℂ, IsComplexSLSolOn p q w lam a b y ∧
    HasFiniteSimsEnergyOn p q w θ K a b y ∧ ∀ x : sturmInterval a b, y x = u x}
  add_mem' := fun ⟨y, hy, hyE, hyu⟩ ⟨z, hz, hzE, hzv⟩ ↦
    ⟨y + z, hy.add hz, hyE.add hzE, fun x ↦ by simp [hyu x, hzv x]⟩
  zero_mem' := ⟨0, isComplexSLSolOn_zero p q w lam a b,
    hasFiniteSimsEnergyOn_zero p q w θ K a b, fun _ ↦ rfl⟩
  smul_mem' := fun c _ ⟨y, hy, hyE, hyu⟩ ↦
    ⟨c • y, hy.smul c, hyE.smul c, fun x ↦ by simp [hyu x]⟩

private lemma basis₂_not_eqOn_zero {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ} {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume) :
    ¬ EqOn (complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a) 0 (sturmInterval a b) := by
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  have hs := locallyIntegrableOn_sub_ofReal_mul hq hw_loc lam
  have hψ := isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hs
  intro h0
  have hψ0 : IsComplexQuasiDerivPairOn p s 0 a b 0 (complexQuasiDerivBasis₂Deriv p s a) :=
    hψ.congr h0 (eqOn_refl _ _)
  have h1 := hψ0.eqOn_snd hp₀ (isComplexQuasiDerivPairOn_zero p s a b) (left_mem_sturmInterval hab)
  rw [complexQuasiDerivBasis₂Deriv_initial] at h1
  exact one_ne_zero h1

private lemma linearIndependent_basis_restrict {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ}
    {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume) :
    ∀ c₁ c₂ : ℂ,
      (∀ x ∈ sturmInterval a b,
        c₁ * complexQuasiDerivBasis₁ p (fun x ↦ q x - (w x : ℂ) * lam) a x +
          c₂ * complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a x = 0) →
      c₁ = 0 ∧ c₂ = 0 := by
  intro c₁ c₂ hcomb
  have hc₁ : c₁ = 0 := by
    have ha := hcomb a (left_mem_sturmInterval hab)
    simpa [complexQuasiDerivBasis₁_initial, complexQuasiDerivBasis₂_initial] using ha
  refine ⟨hc₁, ?_⟩
  subst hc₁
  by_contra hc₂
  refine basis₂_not_eqOn_zero (lam := lam) hab hp hp₀ hq hw_loc fun x hx ↦ ?_
  have hx0 := hcomb x hx
  simp only [zero_mul, zero_add, Pi.zero_apply] at hx0 ⊢
  exact (mul_eq_zero.mp hx0).resolve_left hc₂

/-- The full solution space `ODE.complexSLSolSpace` on `[a, b)` has complex `Module.finrank` equal
to `2`. -/
theorem finrank_complexSLSolSpace {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ} {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume) :
    Module.finrank ℂ (complexSLSolSpace p q w lam a b) = 2 := by
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  have hs := locallyIntegrableOn_sub_ofReal_mul hq hw_loc lam
  let e : (ℂ × ℂ) ≃ₗ[ℂ] complexSLSolSpace p q w lam a b :=
    { toFun := fun v ↦
        ⟨fun x ↦ v.1 * complexQuasiDerivBasis₁ p s a x + v.2 * complexQuasiDerivBasis₂ p s a x,
          ⟨v.1 • complexQuasiDerivBasis₁ p s a + v.2 • complexQuasiDerivBasis₂ p s a,
            ((isComplexSLSolOn_iff.mpr
                ⟨_, isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ hp hs⟩).smul v.1).add
              ((isComplexSLSolOn_iff.mpr
                ⟨_, isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hs⟩).smul v.2),
            fun _ ↦ rfl⟩⟩
      map_add' := fun u v ↦ by ext x; dsimp; ring
      map_smul' := fun c v ↦ by ext x; dsimp; ring
      invFun := fun u ↦
        let y := u.2.choose
        let y₁ := (isComplexSLSolOn_iff.mp u.2.choose_spec.1).choose
        (y a, y₁ a)
      left_inv := fun v ↦ by
        dsimp only
        let u : complexSLSolSpace p q w lam a b :=
          ⟨fun x ↦ v.1 * complexQuasiDerivBasis₁ p s a x + v.2 * complexQuasiDerivBasis₂ p s a x,
            ⟨v.1 • complexQuasiDerivBasis₁ p s a + v.2 • complexQuasiDerivBasis₂ p s a,
              ((isComplexSLSolOn_iff.mpr
                  ⟨_, isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ hp hs⟩).smul v.1).add
                ((isComplexSLSolOn_iff.mpr
                  ⟨_, isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hs⟩).smul v.2),
              fun _ ↦ rfl⟩⟩
        have hy_pair : IsComplexQuasiDerivPairOn p s 0 a b u.2.choose
            (isComplexSLSolOn_iff.mp u.2.choose_spec.1).choose :=
          (isComplexSLSolOn_iff.mp u.2.choose_spec.1).choose_spec
        have hlin : ∀ x ∈ sturmInterval a b,
            (u.2.choose a - v.1) * complexQuasiDerivBasis₁ p s a x +
              ((isComplexSLSolOn_iff.mp u.2.choose_spec.1).choose a - v.2) *
                complexQuasiDerivBasis₂ p s a x = 0 := fun x hx ↦ by
          have hexp := (eq_linear_combination_complexQuasiDerivBasis hp hs hy_pair hx).1
          have heq := u.2.choose_spec.2 ⟨x, hx⟩
          change u.2.choose x = v.1 * complexQuasiDerivBasis₁ p s a x +
            v.2 * complexQuasiDerivBasis₂ p s a x at heq
          linear_combination -hexp + heq
        obtain ⟨h1, h2⟩ :=
          linearIndependent_basis_restrict (lam := lam) hab hp hp₀ hq hw_loc _ _ hlin
        exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
      right_inv := fun u ↦ by
        ext x
        have hy_pair : IsComplexQuasiDerivPairOn p s 0 a b u.2.choose
            (isComplexSLSolOn_iff.mp u.2.choose_spec.1).choose :=
          (isComplexSLSolOn_iff.mp u.2.choose_spec.1).choose_spec
        have hexp := (eq_linear_combination_complexQuasiDerivBasis hp hs hy_pair x.2).1
        have hxu := u.2.choose_spec.2 x
        dsimp only
        change u.2.choose a * complexQuasiDerivBasis₁ p s a ↑x +
            (isComplexSLSolOn_iff.mp u.2.choose_spec.1).choose a *
              complexQuasiDerivBasis₂ p s a ↑x = u.1 x
        rw [← hexp]; exact hxu }
  rw [← e.finrank_eq]; simp

end ClassificationAndSpaces

/-! ### 2. Sims's Weyl trichotomy and concrete Limit Point I witness -/

section Trichotomy

private lemma hasFiniteSimsEnergyOn_congr_eqOn {p q : ℝ → ℂ} {w : ℝ → ℝ} {θ : ℝ} {K : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y z : ℝ → ℂ}
    (hy : HasFiniteSimsEnergyOn p q w θ K a b y) (heq : EqOn y z (sturmInterval a b)) :
    HasFiniteSimsEnergyOn p q w θ K a b z := by
  obtain ⟨hy_ac, hy_p, hy_q, hy_L2⟩ := hasFiniteSimsEnergyOn_iff.mp hy
  have hac : LocallyAbsolutelyContinuousOn z (sturmInterval a b) := by
    rw [locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc] at hy_ac ⊢
    intro c hc
    have hsub := Icc_subset_sturmInterval hc
    refine (hy_ac c hc).congr fun t ht ↦ ?_
    rw [uIcc_of_le (mem_sturmInterval.mp hc).1] at ht
    exact heq (hsub ht)
  have hderiv_ae : deriv z =ᵐ[volume.restrict (sturmInterval a b)] deriv y := by
    rw [← restrict_sturmOpenInterval_eq_restrict_sturmInterval]
    filter_upwards [ae_restrict_mem (measurableSet_sturmOpenInterval a b)] with x hx
    have hnhds : z =ᶠ[𝓝 x] y := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨sturmOpenInterval a b, (isOpen_sturmOpenInterval a b).mem_nhds hx,
        fun t ht ↦ (heq (sturmOpenInterval_subset_sturmInterval a b ht)).symm⟩
    exact hnhds.deriv_eq
  have hae_eq : y =ᵐ[volume.restrict (sturmInterval a b)] z := by
    filter_upwards [ae_restrict_mem (measurableSet_sturmInterval a b)] with x hx
    exact heq hx
  refine hasFiniteSimsEnergyOn_iff.mpr ⟨hac, ?_, ?_, hy_L2.congr_ae hae_eq⟩
  · refine hy_p.congr_fun_ae ?_
    filter_upwards [hderiv_ae] with x hdx; rw [hdx]
  · refine hy_q.congr_fun_ae ?_
    filter_upwards [hae_eq] with x hx; rw [hx]

private lemma finrank_one_of_span_nonzero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) {u : V} (hu_mem : u ∈ S) (hu_ne : u ≠ 0)
    (hspan : ∀ v ∈ S, ∃ c : ℂ, v = c • u) : Module.finrank ℂ S = 1 := by
  let e : ℂ ≃ₗ[ℂ] S :=
    { toFun := fun c ↦ ⟨c • u, S.smul_mem c hu_mem⟩
      map_add' := fun a b ↦ by ext; simp [add_smul]
      map_smul' := fun a b ↦ by ext; simp [mul_smul]
      invFun := fun v ↦ (hspan v.1 v.2).choose
      left_inv := fun c ↦ by
        have h := (hspan (c • u) (S.smul_mem c hu_mem)).choose_spec
        exact smul_left_injective ℂ hu_ne h.symm
      right_inv := fun v ↦ by ext; exact (hspan v.1 v.2).choose_spec.symm }
  rw [← e.finrank_eq, Module.finrank_self]

private lemma not_basis_both_smul {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ} {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    {y : ℝ → ℂ}
    (h1 : ∃ c₁ : ℂ, EqOn (complexQuasiDerivBasis₁ p (fun x ↦ q x - (w x : ℂ) * lam) a)
      (c₁ • y) (sturmInterval a b))
    (h2 : ∃ c₂ : ℂ, EqOn (complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a)
      (c₂ • y) (sturmInterval a b)) : False := by
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  let φ := complexQuasiDerivBasis₁ p s a
  let ψ := complexQuasiDerivBasis₂ p s a
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  have hdep : ∀ x ∈ sturmInterval a b, c₂ * φ x + (-c₁) * ψ x = 0 := fun x hx ↦ by
    have ha := hc₁ hx; have hb := hc₂ hx
    simp only [Pi.smul_apply, smul_eq_mul] at ha hb
    dsimp only [φ, ψ, s]
    rw [ha, hb]; ring
  obtain ⟨hc₂0, _⟩ := linearIndependent_basis_restrict (lam := lam) hab hp hp₀ hq hw_loc _ _ hdep
  refine basis₂_not_eqOn_zero (lam := lam) hab hp hp₀ hq hw_loc fun x hx ↦ ?_
  simpa only [hc₂0, zero_smul, Pi.zero_apply] using hc₂ hx

/-- **Sims's Weyl Trichotomy** (radius/solution characterizations, mutual exclusivity,
exhaustiveness, and `Module.finrank` table for complex Sturm–Liouville equations). -/
theorem sims_trichotomy {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ} {θ : ℝ} {K lam : ℂ}
    {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K) (hlam : lam ∈ separatingHalfPlane θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x) :
    let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
    let ψ := complexQuasiDerivBasis₂ p s a
    (IsSimsLimitPointI p q w θ K lam a b ↔
      weylSimsLimitRadius p q w θ lam a b = 0 ∧ ¬ MemWeightedL2On w a b ψ) ∧
    (IsSimsLimitPointII p q w θ K lam a b ↔
      weylSimsLimitRadius p q w θ lam a b = 0 ∧ MemWeightedL2On w a b ψ) ∧
    (IsSimsLimitCircle p q w θ K lam a b ↔
      0 < weylSimsLimitRadius p q w θ lam a b) ∧
    (IsSimsLimitPointI p q w θ K lam a b →
      Module.finrank ℂ (complexSLWeightedL2Space p q w lam a b) = 1 ∧
      Module.finrank ℂ (complexSLFiniteEnergySpace p q w θ K lam a b) = 1) ∧
    (IsSimsLimitPointII p q w θ K lam a b →
      Module.finrank ℂ (complexSLWeightedL2Space p q w lam a b) = 2 ∧
      Module.finrank ℂ (complexSLFiniteEnergySpace p q w θ K lam a b) = 1) ∧
    (IsSimsLimitCircle p q w θ K lam a b →
      Module.finrank ℂ (complexSLWeightedL2Space p q w lam a b) = 2 ∧
      Module.finrank ℂ (complexSLFiniteEnergySpace p q w θ K lam a b) = 2) ∧
    (∃! k : SimsEndpointCase,
      match k with
      | .limitPointI => IsSimsLimitPointI p q w θ K lam a b
      | .limitPointII => IsSimsLimitPointII p q w θ K lam a b
      | .limitCircle => IsSimsLimitCircle p q w θ K lam a b) := by
  let s : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam
  let φ := complexQuasiDerivBasis₁ p s a
  let ψ := complexQuasiDerivBasis₂ p s a
  have hs := locallyIntegrableOn_sub_ofReal_mul hq hw_loc lam
  have hφ_sol : IsComplexSLSolOn p q w lam a b φ :=
    isComplexSLSolOn_iff.mpr ⟨_, isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ hp hs⟩
  have hψ_sol : IsComplexSLSolOn p q w lam a b ψ :=
    isComplexSLSolOn_iff.mpr ⟨_, isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hs⟩
  obtain ⟨hne, _, hr_nonneg, ⟨m₀, hball_lim⟩, henergy⟩ :=
    weylSimsLimitDisk_nonempty_isCompact_and_energy hab hp hp₀ hq hw_loc hS hlam hE_ae hw_pos
  obtain ⟨mstar, hmstar⟩ := hne
  let ystar := φ + mstar • ψ
  have hystar_sol : IsComplexSLSolOn p q w lam a b ystar := hφ_sol.add (hψ_sol.smul mstar)
  have hystar_en : HasFiniteSimsEnergyOn p q w θ K a b ystar := henergy mstar hmstar
  have hystar_ne : ¬ EqOn ystar 0 (sturmInterval a b) := fun h0 ↦ by
    have ha := h0 (left_mem_sturmInterval hab)
    simp [ystar, φ, ψ, complexQuasiDerivBasis₁_initial, complexQuasiDerivBasis₂_initial] at ha
  have hspan_z : ∀ z : ℝ → ℂ, IsComplexSLSolOn p q w lam a b z →
      ∃ c₁ c₂ : ℂ, EqOn z (c₁ • ystar + c₂ • ψ) (sturmInterval a b) := fun z hz ↦ by
    obtain ⟨z₁, hz₁⟩ := isComplexSLSolOn_iff.mp hz
    refine ⟨z a, z₁ a - z a * mstar, fun x hx ↦ ?_⟩
    have hexp := (eq_linear_combination_complexQuasiDerivBasis hp hs hz₁ hx).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ystar, φ, ψ]
    rw [hexp]; ring
  have hnot_en_of_r0 : weylSimsLimitRadius p q w θ lam a b = 0 →
      ¬ HasFiniteSimsEnergyOn p q w θ K a b ψ := fun hr0 hψ_en ↦ by
    obtain ⟨_, hψ_p, hψ_q, hψ_L2⟩ := hasFiniteSimsEnergyOn_iff.mp hψ_en
    obtain ⟨c, _, hc_mem, hc_tend⟩ := exists_seq_strictMono_tendsto_sturmEndpointFilter hab
    have hS_ae := ae_re_nonneg_of_isAdmissibleSeparatingPair hS hE_ae hw_pos
    have hη : 0 < -(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re :=
      neg_pos.mpr (mem_separatingHalfPlane.mp hlam)
    let M : ℝ := (∫ x in sturmInterval a b,
        (Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv ψ x‖ ^ 2) +
      (∫ x in sturmInterval a b,
        (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re * ‖ψ x‖ ^ 2) +
      -(Complex.exp ((θ : ℂ) * Complex.I) * (lam - K)).re *
        (∫ x in sturmInterval a b, ‖ψ x‖ ^ 2 * w x)
    have hle_M : ∀ x ∈ sturmOpenInterval a b, simsEnergyOn p q w θ K lam a x ψ ≤ M := fun x hx ↦ by
      have hx_cl := sturmOpenInterval_subset_sturmInterval a b hx
      have hax := (mem_sturmOpenInterval.mp hx).1.le
      have hsub : Ioc a x ⊆ sturmInterval a b :=
        Ioc_subset_Icc_self.trans (Icc_subset_sturmInterval hx_cl)
      have h1 : (∫ t in a..x,
            (Complex.exp ((θ : ℂ) * Complex.I) * p t).re * ‖deriv ψ t‖ ^ 2) ≤
          ∫ t in sturmInterval a b,
            (Complex.exp ((θ : ℂ) * Complex.I) * p t).re * ‖deriv ψ t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hax]
        exact setIntegral_mono_set hψ_p (hS_ae.mono fun t ht ↦ mul_nonneg ht.1 (sq_nonneg _))
          (Eventually.of_forall hsub)
      have h2 : (∫ t in a..x, (Complex.exp ((θ : ℂ) * Complex.I) * (q t - (w t : ℂ) * K)).re *
            ‖ψ t‖ ^ 2) ≤
          ∫ t in sturmInterval a b, (Complex.exp ((θ : ℂ) * Complex.I) * (q t - (w t : ℂ) * K)).re *
            ‖ψ t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hax]
        exact setIntegral_mono_set hψ_q (hS_ae.mono fun t ht ↦ mul_nonneg ht.2 (sq_nonneg _))
          (Eventually.of_forall hsub)
      have h3 : (∫ t in a..x, ‖ψ t‖ ^ 2 * w t) ≤
          ∫ t in sturmInterval a b, ‖ψ t‖ ^ 2 * w t := by
        rw [intervalIntegral.integral_of_le hax]
        exact setIntegral_mono_set (memWeightedL2On_iff.mp hψ_L2)
          (hw_pos.mono fun t ht ↦ mul_nonneg (sq_nonneg _) ht.le)
          (Eventually.of_forall hsub)
      rw [simsEnergyOn_def]; nlinarith
    have hc0 : c 0 ∈ sturmOpenInterval a b :=
      mem_sturmOpenInterval.mpr ⟨(hc_mem 0).1, (mem_sturmInterval.mp (hc_mem 0).2).2⟩
    have hM_pos : 0 < M := lt_of_lt_of_le
      (simsEnergyOn_basis₂_pos hp hp₀ hq hw_loc hS hlam hE_ae hw_pos hc0).1
      (hle_M (c 0) hc0)
    have hr_ge : (2 * M)⁻¹ ≤ weylSimsLimitRadius p q w θ lam a b := by
      rw [weylSimsLimitRadius_def]
      have : Nonempty (sturmOpenInterval a b) := ⟨⟨c 0, hc0⟩⟩
      refine le_ciInf fun x ↦ ?_
      have hrad := (weylSimsDisk_eq_closedBall hp hp₀ hq hw_loc hS hlam hE_ae hw_pos x.2).2.2.1
      have hEx_pos := (simsEnergyOn_basis₂_pos hp hp₀ hq hw_loc hS hlam hE_ae hw_pos x.2).1
      rw [hrad]
      exact inv_anti₀ (by positivity) (by linarith [hle_M x.1 x.2])
    rw [hr0] at hr_ge; have : (0 : ℝ) < (2 * M)⁻¹ := by positivity
    linarith
  have hall_en_of_rpos : 0 < weylSimsLimitRadius p q w θ lam a b →
      IsSimsLimitCircle p q w θ K lam a b := fun hrpos z hz ↦ by
    have hm1 : m₀ ∈ weylSimsLimitDisk p q w θ lam a b := by
      rw [hball_lim]; exact Metric.mem_closedBall_self hrpos.le
    have hm2 : m₀ + (weylSimsLimitRadius p q w θ lam a b : ℂ) ∈
        weylSimsLimitDisk p q w θ lam a b := by
      rw [hball_lim, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le]
    have h1 := henergy m₀ hm1
    have h2 := henergy (m₀ + (weylSimsLimitRadius p q w θ lam a b : ℂ)) hm2
    have hψ_en : HasFiniteSimsEnergyOn p q w θ K a b ψ := by
      have hdiff := (h2.sub h1).smul ((weylSimsLimitRadius p q w θ lam a b : ℂ)⁻¹)
      have hne_r : (weylSimsLimitRadius p q w θ lam a b : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hrpos.ne'
      have heq : ((weylSimsLimitRadius p q w θ lam a b : ℂ)⁻¹ •
          ((φ + (m₀ + (weylSimsLimitRadius p q w θ lam a b : ℂ)) • ψ) - (φ + m₀ • ψ))) = ψ := by
        ext x; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hne_r]; ring
      rwa [heq] at hdiff
    obtain ⟨c₁, c₂, hzeq⟩ := hspan_z z hz
    exact hasFiniteSimsEnergyOn_congr_eqOn ((hystar_en.smul c₁).add (hψ_en.smul c₂)) hzeq.symm
  have hI_of : weylSimsLimitRadius p q w θ lam a b = 0 ∧ ¬ MemWeightedL2On w a b ψ →
      IsSimsLimitPointI p q w θ K lam a b := fun ⟨_, hnotL2⟩ ↦ by
    refine ⟨ystar, hystar_sol, hystar_ne, hystar_en, fun z hz hzL2 ↦ ?_⟩
    obtain ⟨c₁, c₂, hzeq⟩ := hspan_z z hz
    by_cases hc₂ : c₂ = 0
    · refine ⟨c₁, fun x hx ↦ ?_⟩
      simpa only [hc₂, zero_smul, add_zero] using hzeq hx
    · exfalso; refine hnotL2 ?_
      have hcomb_L2 : MemWeightedL2On w a b (c₁ • ystar + c₂ • ψ) := by
        refine hzL2.congr_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_sturmInterval a b)] with x hx
        exact hzeq hx
      have hsub_L2 : MemWeightedL2On w a b ((c₁ • ystar + c₂ • ψ) - c₁ • ystar) :=
        hcomb_L2.sub (((hystar_sol.smul c₁).add (hψ_sol.smul c₂)).continuousOn.aestronglyMeasurable
            (measurableSet_sturmInterval a b))
          ((hystar_sol.smul c₁).continuousOn.aestronglyMeasurable (measurableSet_sturmInterval a b))
          (hystar_en.memWeightedL2On.smul c₁)
      have hψ_L2 := hsub_L2.smul c₂⁻¹
      have heq_ψ : c₂⁻¹ • ((c₁ • ystar + c₂ • ψ) - c₁ • ystar) = ψ := by
        ext x; simp [hc₂]
      rwa [heq_ψ] at hψ_L2
  have hII_of : weylSimsLimitRadius p q w θ lam a b = 0 ∧ MemWeightedL2On w a b ψ →
      IsSimsLimitPointII p q w θ K lam a b := fun ⟨hr0, hψL2⟩ ↦ by
    refine ⟨fun z hz ↦ ?_, ystar, hystar_sol, hystar_ne, hystar_en, fun z hz hzEn ↦ ?_⟩
    · obtain ⟨c₁, c₂, hzeq⟩ := hspan_z z hz
      have hcomb_L2 : MemWeightedL2On w a b (c₁ • ystar + c₂ • ψ) :=
        (hystar_en.memWeightedL2On.smul c₁).add
          ((hystar_sol.smul c₁).continuousOn.aestronglyMeasurable (measurableSet_sturmInterval a b))
          ((hψ_sol.smul c₂).continuousOn.aestronglyMeasurable (measurableSet_sturmInterval a b))
          (hψL2.smul c₂)
      refine hcomb_L2.congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_sturmInterval a b)] with x hx
      exact (hzeq hx).symm
    · obtain ⟨c₁, c₂, hzeq⟩ := hspan_z z hz
      by_cases hc₂ : c₂ = 0
      · refine ⟨c₁, fun x hx ↦ ?_⟩
        simpa only [hc₂, zero_smul, add_zero] using hzeq hx
      · exfalso; refine hnot_en_of_r0 hr0 ?_
        have hcomb_en := hasFiniteSimsEnergyOn_congr_eqOn hzEn hzeq
        have hψ_en := (hcomb_en.sub (hystar_en.smul c₁)).smul c₂⁻¹
        have heq_ψ : c₂⁻¹ • ((c₁ • ystar + c₂ • ψ) - c₁ • ystar) = ψ := by
          ext x; simp [hc₂]
        rwa [heq_ψ] at hψ_en
  have hnot_I_and_II :
      ¬ (IsSimsLimitPointI p q w θ K lam a b ∧ IsSimsLimitPointII p q w θ K lam a b) := by
    rintro ⟨⟨y, _, _, _, hy_uniq⟩, ⟨hallL2, _⟩⟩
    exact not_basis_both_smul (lam := lam) hab hp hp₀ hq hw_loc
      (hy_uniq φ hφ_sol (hallL2 φ hφ_sol)) (hy_uniq ψ hψ_sol (hallL2 ψ hψ_sol))
  have hnot_II_and_III :
      ¬ (IsSimsLimitPointII p q w θ K lam a b ∧ IsSimsLimitCircle p q w θ K lam a b) := by
    rintro ⟨⟨_, y, _, _, _, hy_uniq⟩, hcirc⟩
    exact not_basis_both_smul (lam := lam) hab hp hp₀ hq hw_loc
      (hy_uniq φ hφ_sol (hcirc φ hφ_sol)) (hy_uniq ψ hψ_sol (hcirc ψ hψ_sol))
  have hnot_I_and_III :
      ¬ (IsSimsLimitPointI p q w θ K lam a b ∧ IsSimsLimitCircle p q w θ K lam a b) := by
    rintro ⟨⟨y, _, _, _, hy_uniq⟩, hcirc⟩
    exact not_basis_both_smul (lam := lam) hab hp hp₀ hq hw_loc
      (hy_uniq φ hφ_sol (hcirc φ hφ_sol).memWeightedL2On)
      (hy_uniq ψ hψ_sol (hcirc ψ hψ_sol).memWeightedL2On)
  have hiff_I : IsSimsLimitPointI p q w θ K lam a b ↔
      weylSimsLimitRadius p q w θ lam a b = 0 ∧ ¬ MemWeightedL2On w a b ψ := by
    refine ⟨fun hI ↦ ?_, hI_of⟩
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
    · by_cases hψL2 : MemWeightedL2On w a b ψ
      · exact False.elim (hnot_I_and_II ⟨hI, hII_of ⟨hr0.symm, hψL2⟩⟩)
      · exact ⟨hr0.symm, hψL2⟩
    · exact False.elim (hnot_I_and_III ⟨hI, hall_en_of_rpos hrpos⟩)
  have hiff_II : IsSimsLimitPointII p q w θ K lam a b ↔
      weylSimsLimitRadius p q w θ lam a b = 0 ∧ MemWeightedL2On w a b ψ := by
    refine ⟨fun hII ↦ ?_, hII_of⟩
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
    · exact ⟨hr0.symm, hII.1 ψ hψ_sol⟩
    · exact False.elim (hnot_II_and_III ⟨hII, hall_en_of_rpos hrpos⟩)
  have hiff_III : IsSimsLimitCircle p q w θ K lam a b ↔
      0 < weylSimsLimitRadius p q w θ lam a b := by
    refine ⟨fun hIII ↦ ?_, hall_en_of_rpos⟩
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
    · exact False.elim (hnot_en_of_r0 hr0.symm (hIII ψ hψ_sol))
    · exact hrpos
  have hfin_full := finrank_complexSLSolSpace (lam := lam) hab hp hp₀ hq hw_loc
  have hfin_I : IsSimsLimitPointI p q w θ K lam a b →
      Module.finrank ℂ (complexSLWeightedL2Space p q w lam a b) = 1 ∧
      Module.finrank ℂ (complexSLFiniteEnergySpace p q w θ K lam a b) = 1 := by
    rintro ⟨y, hy_sol, hy_ne, hy_en, hy_uniq⟩
    let u : sturmInterval a b → ℂ := fun x ↦ y x.1
    have hu_ne : u ≠ 0 := fun h0 ↦ hy_ne fun x hx ↦ congr_fun h0 ⟨x, hx⟩
    refine ⟨finrank_one_of_span_nonzero _ ⟨y, hy_sol, hy_en.memWeightedL2On, fun _ ↦ rfl⟩ hu_ne ?_,
      finrank_one_of_span_nonzero _ ⟨y, hy_sol, hy_en, fun _ ↦ rfl⟩ hu_ne ?_⟩
    · rintro v ⟨z, hz_sol, hz_L2, hzv⟩
      obtain ⟨c, hc⟩ := hy_uniq z hz_sol hz_L2
      exact ⟨c, funext fun x ↦ by rw [← hzv x, hc x.2]; rfl⟩
    · rintro v ⟨z, hz_sol, hz_en, hzv⟩
      obtain ⟨c, hc⟩ := hy_uniq z hz_sol hz_en.memWeightedL2On
      exact ⟨c, funext fun x ↦ by rw [← hzv x, hc x.2]; rfl⟩
  have hfin_II : IsSimsLimitPointII p q w θ K lam a b →
      Module.finrank ℂ (complexSLWeightedL2Space p q w lam a b) = 2 ∧
      Module.finrank ℂ (complexSLFiniteEnergySpace p q w θ K lam a b) = 1 := by
    rintro ⟨hallL2, y, hy_sol, hy_ne, hy_en, hy_uniq⟩
    have hL2_eq : complexSLWeightedL2Space p q w lam a b = complexSLSolSpace p q w lam a b := by
      ext v
      exact ⟨fun ⟨z, hz, _, hzv⟩ ↦ ⟨z, hz, hzv⟩, fun ⟨z, hz, hzv⟩ ↦ ⟨z, hz, hallL2 z hz, hzv⟩⟩
    let u : sturmInterval a b → ℂ := fun x ↦ y x.1
    have hu_ne : u ≠ 0 := fun h0 ↦ hy_ne fun x hx ↦ congr_fun h0 ⟨x, hx⟩
    refine ⟨by rw [hL2_eq, hfin_full],
      finrank_one_of_span_nonzero _ ⟨y, hy_sol, hy_en, fun _ ↦ rfl⟩ hu_ne ?_⟩
    rintro v ⟨z, hz_sol, hz_en, hzv⟩
    obtain ⟨c, hc⟩ := hy_uniq z hz_sol hz_en
    exact ⟨c, funext fun x ↦ by rw [← hzv x, hc x.2]; rfl⟩
  have hfin_III : IsSimsLimitCircle p q w θ K lam a b →
      Module.finrank ℂ (complexSLWeightedL2Space p q w lam a b) = 2 ∧
      Module.finrank ℂ (complexSLFiniteEnergySpace p q w θ K lam a b) = 2 := fun hcirc ↦ by
    have hL2_eq : complexSLWeightedL2Space p q w lam a b = complexSLSolSpace p q w lam a b := by
      ext v; exact ⟨fun ⟨z, hz, _, hzv⟩ ↦ ⟨z, hz, hzv⟩,
        fun ⟨z, hz, hzv⟩ ↦ ⟨z, hz, (hcirc z hz).memWeightedL2On, hzv⟩⟩
    have hEn_eq :
        complexSLFiniteEnergySpace p q w θ K lam a b = complexSLSolSpace p q w lam a b := by
      ext v; exact ⟨fun ⟨z, hz, _, hzv⟩ ↦ ⟨z, hz, hzv⟩,
        fun ⟨z, hz, hzv⟩ ↦ ⟨z, hz, hcirc z hz, hzv⟩⟩
    rw [hL2_eq, hEn_eq]; exact ⟨hfin_full, hfin_full⟩
  have hex_uniq : ∃! k : SimsEndpointCase,
      match k with
      | .limitPointI => IsSimsLimitPointI p q w θ K lam a b
      | .limitPointII => IsSimsLimitPointII p q w θ K lam a b
      | .limitCircle => IsSimsLimitCircle p q w θ K lam a b := by
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
    · by_cases hψL2 : MemWeightedL2On w a b ψ
      · refine ⟨.limitPointII, hII_of ⟨hr0.symm, hψL2⟩, fun k hk ↦ ?_⟩
        cases k with
        | limitPointI => exact False.elim (hnot_I_and_II ⟨hk, hII_of ⟨hr0.symm, hψL2⟩⟩)
        | limitPointII => rfl
        | limitCircle => exact False.elim (hnot_II_and_III ⟨hII_of ⟨hr0.symm, hψL2⟩, hk⟩)
      · refine ⟨.limitPointI, hI_of ⟨hr0.symm, hψL2⟩, fun k hk ↦ ?_⟩
        cases k with
        | limitPointI => rfl
        | limitPointII => exact False.elim (hnot_I_and_II ⟨hI_of ⟨hr0.symm, hψL2⟩, hk⟩)
        | limitCircle => exact False.elim (hnot_I_and_III ⟨hI_of ⟨hr0.symm, hψL2⟩, hk⟩)
    · refine ⟨.limitCircle, hall_en_of_rpos hrpos, fun k hk ↦ ?_⟩
      cases k with
      | limitPointI => exact False.elim (hnot_I_and_III ⟨hk, hall_en_of_rpos hrpos⟩)
      | limitPointII => exact False.elim (hnot_II_and_III ⟨hk, hall_en_of_rpos hrpos⟩)
      | limitCircle => rfl
  exact ⟨hiff_I, hiff_II, hiff_III, hfin_I, hfin_II, hfin_III, hex_uniq⟩

/-- Concrete non-degenerate Limit Point I witness: on `[0, ∞)` with `p = 1`, `q = i`, `w = 1`,
`(θ, K) = (0, i)`, and `λ = i - 1`, the equation `-y'' + i y = (i - 1) y` (i.e. `y'' = y`) is
in Limit Point I (and neither Limit Point II nor Limit Circle). -/
theorem isSimsLimitPointI_const_I :
    IsSimsLimitPointI (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) 0 Complex.I (Complex.I - 1) 0 ⊤ ∧
      ¬ IsSimsLimitPointII (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) 0 Complex.I
        (Complex.I - 1) 0 ⊤ ∧
      ¬ IsSimsLimitCircle (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) 0 Complex.I
        (Complex.I - 1) 0 ⊤ := by
  let p : ℝ → ℂ := 1
  let q : ℝ → ℂ := fun _ ↦ Complex.I
  let w : ℝ → ℝ := 1
  let lam : ℂ := Complex.I - 1
  have hab : ((0 : ℝ) : WithTop ℝ) < ⊤ := WithTop.coe_lt_top 0
  have hp_loc : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval 0 ⊤) volume := by
    simpa [p] using locallyIntegrableOn_const (1 : ℂ)
  have hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval 0 ⊤), p x ≠ 0 :=
    Eventually.of_forall fun _ ↦ one_ne_zero
  have hq_loc : LocallyIntegrableOn q (sturmInterval 0 ⊤) volume :=
    locallyIntegrableOn_const Complex.I
  have hw_loc : LocallyIntegrableOn w (sturmInterval 0 ⊤) volume :=
    locallyIntegrableOn_const (1 : ℝ)
  have hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval 0 ⊤), 0 < w x :=
    Eventually.of_forall fun _ ↦ zero_lt_one
  have hS := isAdmissibleSeparatingPair_const_I
  have hlam := mem_separatingHalfPlane_I_sub_one.1
  have hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval 0 ⊤), x ∈ sturmInterval 0 ⊤ :=
    ae_restrict_mem (measurableSet_sturmInterval 0 ⊤)
  have hsl_pos : IsComplexSLPairOn p q w lam 0 ⊤
      (fun x : ℝ ↦ Complex.exp (x : ℂ)) (fun x : ℝ ↦ Complex.exp (x : ℂ)) :=
    isComplexSLPairOn_iff.mpr (isComplexQuasiDerivPairOn_exp.congr_ae_coeffs
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by simp [q, w, lam]) EventuallyEq.rfl)
  have hnotL2_pos : ¬ MemWeightedL2On w 0 ⊤ (fun x : ℝ ↦ Complex.exp (x : ℂ)) := fun hL2 ↦ by
    refine not_memWeightedL2On_one_Ici_zero ?_
    rw [memWeightedL2On_iff] at hL2 ⊢
    refine hL2.mono' (by simpa using aestronglyMeasurable_const) ?_
    filter_upwards [ae_restrict_mem (measurableSet_sturmInterval 0 ⊤)] with x hx
    have hx0 : 0 ≤ x := (mem_sturmInterval.mp hx).1
    have hnorm : ‖Complex.exp (x : ℂ)‖ = Real.exp x := by
      rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_ge : 1 ≤ Real.exp x := Real.one_le_exp hx0
    simp only [Pi.one_apply, norm_one, one_pow, mul_one, hnorm, w]
    nlinarith
  have htri := sims_trichotomy hab hp_loc hp₀ hq_loc hw_loc hS hlam hE_ae hw_pos
  obtain ⟨k, hk, huniq⟩ := htri.2.2.2.2.2.2
  have hI : IsSimsLimitPointI p q w 0 Complex.I lam 0 ⊤ := by
    cases k with
    | limitPointI => exact hk
    | limitPointII =>
      exact False.elim (hnotL2_pos
        (hk.1 _ (isComplexSLSolOn_iff_exists_isComplexSLPairOn.mpr ⟨_, hsl_pos⟩)))
    | limitCircle =>
      exact False.elim (hnotL2_pos
        (hk _ (isComplexSLSolOn_iff_exists_isComplexSLPairOn.mpr ⟨_, hsl_pos⟩)).memWeightedL2On)
  refine ⟨hI, fun hII ↦ ?_, fun hC ↦ ?_⟩
  · exact SimsEndpointCase.noConfusion
      ((huniq .limitPointI hI).trans (huniq .limitPointII hII).symm)
  · exact SimsEndpointCase.noConfusion
      ((huniq .limitPointI hI).trans (huniq .limitCircle hC).symm)

end Trichotomy

end ODE

end
