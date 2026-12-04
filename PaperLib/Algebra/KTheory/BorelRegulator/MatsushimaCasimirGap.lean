/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex
public import PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaEigenvalueBound
public import PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap

import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matsushima–Casimir Inequality, Reid–Halmos Contraction, and Cochain Coercivity

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`CartanHodgeComplex`, `MatsushimaEigenvalueBound`, and `LieSpectralGap`:

1. **Exact Matsushima–Casimir Inequality for Hilbert Representations**:
   lifts the scalar curvature positivity bounds (`realMatsushimaForm_ge`,
   `complexMatsushimaForm_ge`)
   via finite-dimensional Parseval decomposition to arbitrary Hilbert representations of `SL(N, ℝ)`
   (`matsushima_casimir_real`) and `SL(N, ℂ)` (`matsushima_casimir_complex`).
2. **Closedness, Frobenius Mollifiers, Reid–Halmos Contraction, and Coercivity**:
   proves closedness of `lieDeriv` (`hasLieDeriv_closed`), defines the Frobenius mollifier
   `mollOpCochain`, proves the Reid–Halmos Casimir contraction `casimir_moll_le`, and derives
   uniform $H^1$ coercivity in the Matsushima range (`cochain_coercive_real`,
   `cochain_coercive_complex`).
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCurvatureSpectrum
open PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex
open PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaEigenvalueBound
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix Matrix.Norms.Operator
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex.CartanCochain
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaCasimirGap

/-! ### 1. Basis Independence and Exact Matsushima–Casimir Inequalities -/

section MatsushimaCasimir

variable {𝕜 : Type} [RCLike 𝕜] {N q : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}

private lemma tendsto_sum_finset {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
      simp only [Finset.sum_insert hit]
      exact (h i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Canonical linear isometry `SymLie ℝ N ≃ₗᵢ[ℝ] RealCartanTangent N`. -/
@[expose]
def symLieEquivRealCartan (N : ℕ) : SymLie ℝ N ≃ₗᵢ[ℝ] RealCartanTangent N where
  toFun X := ⟨X.val, X.herm.eq, X.tr⟩
  invFun X := ⟨X.mat, X.isSymm.eq, X.trace_zero⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' X := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, SymLie.inner_def, realCartan_inner_eq, RCLike.re_to_real]
    rfl

/-- Canonical linear isometry `SymLie ℂ N ≃ₗᵢ[ℝ] ComplexCartanTangent N`. -/
@[expose]
def symLieEquivComplexCartan (N : ℕ) : SymLie ℂ N ≃ₗᵢ[ℝ] ComplexCartanTangent N where
  toFun X := ⟨X.val, X.herm, X.tr⟩
  invFun X := ⟨X.mat, X.isHermitian, X.trace_zero⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' X := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, SymLie.inner_def, complexCartan_inner_eq, RCLike.re_to_complex]
    rfl

private lemma sum_bilin_orthonormalBasis_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (c : OrthonormalBasis ι ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ k : ι, B (c k) (c k) =
      ∑ a : Fin (Module.finrank ℝ V),
        B (stdOrthonormalBasis ℝ V a) (stdOrthonormalBasis ℝ V a) := by
  let b' := stdOrthonormalBasis ℝ V
  have hexp : ∀ k : ι, c k = ∑ a : Fin (Module.finrank ℝ V), inner ℝ (b' a) (c k) • b' a :=
    fun k ↦ (b'.sum_repr' (c k)).symm
  calc ∑ k : ι, B (c k) (c k)
      = ∑ k : ι, ∑ a, ∑ d, (inner ℝ (b' a) (c k) * inner ℝ (b' d) (c k)) * B (b' a) (b' d) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        conv_lhs => arg 1; arg 2; rw [hexp k]
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        conv_lhs => arg 2; arg 2; rw [hexp k]
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by rw [map_smul, smul_eq_mul]; ring
    _ = ∑ a, ∑ d, (∑ k : ι, inner ℝ (b' a) (c k) * inner ℝ (c k) (b' d)) * B (b' a) (b' d) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (b' d) (c k)]
    _ = ∑ a, ∑ d, (if a = d then (1 : ℝ) else 0) * B (b' a) (b' d) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [c.sum_inner_mul_inner, orthonormal_iff_ite.mp b'.orthonormal a d]
    _ = ∑ a, B (b' a) (b' a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro d _ hda; simp [Ne.symm hda]
        · intro h; exact absurd (Finset.mem_univ a) h

private lemma alt_inner_basis_indep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ V) (q : ℕ)
    (α β : AlternatingMap ℝ V ℝ (Fin q)) :
    ∑ J : Fin q → ι, α (c ∘ J) * β (c ∘ J) = altFormInner V q α β := by
  let b' := stdOrthonormalBasis ℝ V
  induction q with
  | zero =>
      simp only [altFormInner_eq_sum, Fintype.sum_unique]
      congr 1 <;> exact congrArg _ (funext fun x ↦ Fin.elim0 x)
  | succ q' ih =>
      let e1 : (Fin (q' + 1) → ι) ≃ ι × (Fin q' → ι) :=
        { toFun := fun J ↦ (J 0, J ∘ Fin.succ), invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun J ↦ by
            funext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩ <;> simp
          right_inv := fun _ ↦ Prod.ext rfl rfl }
      let e2 : (Fin (q' + 1) → Fin (Module.finrank ℝ V)) ≃
          Fin (Module.finrank ℝ V) × (Fin q' → Fin (Module.finrank ℝ V)) :=
        { toFun := fun J ↦ (J 0, J ∘ Fin.succ), invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun J ↦ by
            funext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩ <;> simp
          right_inv := fun _ ↦ Prod.ext rfl rfl }
      rw [← e1.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have hstep : ∀ I : Fin q' → ι,
          ∑ a : ι, α (c ∘ e1.symm (a, I)) * β (c ∘ e1.symm (a, I)) =
          ∑ a' : Fin (Module.finrank ℝ V),
            α (Fin.cons (b' a') (c ∘ I)) * β (Fin.cons (b' a') (c ∘ I)) := fun I ↦ by
        have hcons_add : ∀ (γ : AlternatingMap ℝ V ℝ (Fin (q' + 1))) (U₁ U₂ : V),
            γ (Fin.cons (U₁ + U₂) (c ∘ I)) =
              γ (Fin.cons U₁ (c ∘ I)) + γ (Fin.cons U₂ (c ∘ I)) := fun γ U₁ U₂ ↦ by
          rw [cons_eq_update_zero, AlternatingMap.map_update_add, ← cons_eq_update_zero,
            ← cons_eq_update_zero]
        have hcons_smul : ∀ (γ : AlternatingMap ℝ V ℝ (Fin (q' + 1))) (r : ℝ) (U : V),
            γ (Fin.cons (r • U) (c ∘ I)) = r * γ (Fin.cons U (c ∘ I)) := fun γ r U ↦ by
          rw [cons_eq_update_zero, AlternatingMap.map_update_smul, ← cons_eq_update_zero,
            smul_eq_mul]
        let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
          { toFun := fun X ↦
              { toFun := fun Y ↦ α (Fin.cons X (c ∘ I)) * β (Fin.cons Y (c ∘ I))
                map_add' := fun Y₁ Y₂ ↦ by rw [hcons_add β Y₁ Y₂, mul_add]
                map_smul' := fun r Y ↦ by
                  rw [hcons_smul β r Y, RingHom.id_apply, smul_eq_mul]; ring }
            map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ by
              change α (Fin.cons (X₁ + X₂) (c ∘ I)) * β (Fin.cons Y (c ∘ I)) = _
              rw [hcons_add α X₁ X₂, add_mul]; rfl
            map_smul' := fun r X ↦ LinearMap.ext fun Y ↦ by
              change α (Fin.cons (r • X) (c ∘ I)) * β (Fin.cons Y (c ∘ I)) =
                r * (α (Fin.cons X (c ∘ I)) * β (Fin.cons Y (c ∘ I)))
              rw [hcons_smul α r X, mul_assoc] }
        have hc_eq : ∀ a : ι, c ∘ e1.symm (a, I) = Fin.cons (c a) (c ∘ I) := fun a ↦ by
          funext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩ <;> simp [e1]
        simp_rw [hc_eq]; exact sum_bilin_orthonormalBasis_eq c B
      simp_rw [hstep]
      rw [Finset.sum_comm, altFormInner_eq_sum, ← e2.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      let mkSub (γ : AlternatingMap ℝ V ℝ (Fin (q' + 1))) : AlternatingMap ℝ V ℝ (Fin q') :=
        { toFun := fun v ↦ γ (Fin.cons (b' a') v)
          map_update_add' := @fun inst v i x y ↦ by
            obtain rfl : inst = instDecidableEqFin q' := Subsingleton.elim _ _
            rw [cons_update_eq_update_succ, cons_update_eq_update_succ, cons_update_eq_update_succ,
              AlternatingMap.map_update_add]
          map_update_smul' := @fun inst v i r x ↦ by
            obtain rfl : inst = instDecidableEqFin q' := Subsingleton.elim _ _
            rw [cons_update_eq_update_succ, cons_update_eq_update_succ,
              AlternatingMap.map_update_smul]; rfl
          map_eq_zero_of_eq' := fun v i j hv hij ↦
            γ.map_eq_zero_of_eq _ (i := i.succ) (j := j.succ) (by simpa using hv)
              ((Fin.succ_injective _).ne hij) }
      have hih := ih (mkSub α) (mkSub β); rw [altFormInner_eq_sum] at hih
      have hr : ∑ I, α (b' ∘ e2.symm (a', I)) * β (b' ∘ e2.symm (a', I)) =
          ∑ I, mkSub α (b' ∘ I) * mkSub β (b' ∘ I) := Finset.sum_congr rfl fun I _ ↦ by
        have h : b' ∘ e2.symm (a', I) = Fin.cons (b' a') (b' ∘ I) := by
          funext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩ <;> simp [e2]
        rw [h]; rfl
      rw [hr]; exact hih

private lemma covFormNormSq_basis_indep {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (c : OrthonormalBasis ι ℝ V) (q : ℕ) (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) :
    ∑ k : ι, ∑ J : Fin q → ι, (ξ (c k) (c ∘ J)) ^ 2 = covFormNormSq V q ξ := by
  have h1 : ∀ k : ι, ∑ J : Fin q → ι, (ξ (c k) (c ∘ J)) ^ 2 = altFormNormSq V q (ξ (c k)) :=
    fun k ↦ by
      change ∑ J : Fin q → ι, (ξ (c k) (c ∘ J)) ^ 2 = altFormInner V q (ξ (c k)) (ξ (c k))
      simpa [sq] using alt_inner_basis_indep c q (ξ (c k)) (ξ (c k))
  simp_rw [h1, altFormNormSq_eq_sum]
  rw [Finset.sum_comm, covFormNormSq_eq_sum]; simp_rw [altFormNormSq_eq_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ ξ X (stdOrthonormalBasis ℝ V ∘ J) * ξ Y (stdOrthonormalBasis ℝ V ∘ J)
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp [smul_eq_mul]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_eq_mul]; ring }
  exact sum_bilin_orthonormalBasis_eq c B

private lemma curvInteraction_basis_indep {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (c : OrthonormalBasis ι ℝ V) (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (q : ℕ)
    (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) :
    ∑ k : ι, ∑ i : ι, ∑ J : Fin q → ι,
        altMapDeriv q (R (c k) (c i)) (ξ (c k)) (c ∘ J) * ξ (c i) (c ∘ J) =
    ∑ k : Fin (Module.finrank ℝ V), ∑ i : Fin (Module.finrank ℝ V),
      altFormInner V q
        (altMapDeriv q (R (stdOrthonormalBasis ℝ V k) (stdOrthonormalBasis ℝ V i))
          (ξ (stdOrthonormalBasis ℝ V k)))
        (ξ (stdOrthonormalBasis ℝ V i)) := by
  set b' := stdOrthonormalBasis ℝ V
  have h1 : ∀ k i : ι,
      ∑ J : Fin q → ι, altMapDeriv q (R (c k) (c i)) (ξ (c k)) (c ∘ J) * ξ (c i) (c ∘ J) =
      altFormInner V q (altMapDeriv q (R (c k) (c i)) (ξ (c k))) (ξ (c i)) :=
    fun k i ↦ alt_inner_basis_indep c q _ _
  simp_rw [h1, altFormInner_eq_sum]
  change ∑ k, ∑ i, ∑ J, altMapDeriv q (R (c k) (c i)) (ξ (c k)) (b' ∘ J) * ξ (c i) (b' ∘ J) =
    ∑ k, ∑ i, ∑ J, altMapDeriv q (R (b' k) (b' i)) (ξ (b' k)) (b' ∘ J) * ξ (b' i) (b' ∘ J)
  have hrotL : ∑ k, ∑ i, ∑ J,
        altMapDeriv q (R (c k) (c i)) (ξ (c k)) (b' ∘ J) * ξ (c i) (b' ∘ J) =
      ∑ J, ∑ k, ∑ i,
        altMapDeriv q (R (c k) (c i)) (ξ (c k)) (b' ∘ J) * ξ (c i) (b' ∘ J) :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hrotR : ∑ k, ∑ i, ∑ J,
        altMapDeriv q (R (b' k) (b' i)) (ξ (b' k)) (b' ∘ J) * ξ (b' i) (b' ∘ J) =
      ∑ J, ∑ k, ∑ i,
        altMapDeriv q (R (b' k) (b' i)) (ξ (b' k)) (b' ∘ J) * ξ (b' i) (b' ∘ J) :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hrotL, hrotR]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hswap1 : ∀ X : V,
      ∑ i : ι, altMapDeriv q (R X (c i)) (ξ X) (b' ∘ J) * ξ (c i) (b' ∘ J) =
      ∑ i' : Fin (Module.finrank ℝ V),
        altMapDeriv q (R X (b' i')) (ξ X) (b' ∘ J) * ξ (b' i') (b' ∘ J) := fun X ↦ by
    let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      { toFun := fun Y₁ ↦
          { toFun := fun Y₂ ↦ altMapDeriv q (R X Y₁) (ξ X) (b' ∘ J) * ξ Y₂ (b' ∘ J)
            map_add' := fun _ _ ↦ by simp [mul_add]
            map_smul' := fun _ _ ↦ by simp [smul_eq_mul]; ring }
        map_add' := fun Y₁ Y₂ ↦ LinearMap.ext fun Z ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, altMapDeriv_apply,
            map_add, AlternatingMap.map_update_add, Finset.sum_add_distrib, neg_add, add_mul]
        map_smul' := fun r Y ↦ LinearMap.ext fun Z ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            altMapDeriv_apply, map_smul, AlternatingMap.map_update_smul, smul_eq_mul,
            ← Finset.mul_sum, ← mul_neg]; ring }
    exact sum_bilin_orthonormalBasis_eq c B
  simp_rw [hswap1]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  let B2 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun X₁ ↦
        { toFun := fun X₂ ↦ altMapDeriv q (R X₁ (b' i')) (ξ X₂) (b' ∘ J) * ξ (b' i') (b' ∘ J)
          map_add' := fun _ _ ↦ by
            simp only [altMapDeriv_apply, map_add, add_apply, Finset.sum_add_distrib, neg_add,
              add_mul]
          map_smul' := fun _ _ ↦ by
            simp only [altMapDeriv_apply, map_smul, smul_apply, smul_eq_mul, ← Finset.mul_sum,
              ← mul_neg, RingHom.id_apply]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, altMapDeriv_apply,
          map_add, AlternatingMap.map_update_add, Finset.sum_add_distrib, neg_add, add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          altMapDeriv_apply, map_smul, AlternatingMap.map_update_smul, smul_eq_mul,
          ← Finset.mul_sum, ← mul_neg]; ring }
  exact sum_bilin_orthonormalBasis_eq c B2

private lemma curvInteraction_eq_casimir_skew
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (cK : ℝ)
    (hcas : ∀ A B : SkewLie 𝕜 N,
      ∑ a, inner ℝ (bracketKP A (symBasis 𝕜 N a)) (bracketKP B (symBasis 𝕜 N a)) =
        cK * inner ℝ A B)
    (ω : CartanCochain q ρ) (hω : IsSmoothCochain μ ρ ω) :
    ∑ k : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      ∑ i : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          inner ℝ
            (-∑ r : Fin q, lieDeriv ρ (symBasis 𝕜 N k).val (symBasis 𝕜 N k).tr
              (ω.toAlt (Function.update (symBasis 𝕜 N ∘ J) r
                (-bracketKP (bracketPP (symBasis 𝕜 N k) (symBasis 𝕜 N i))
                  (symBasis 𝕜 N (J r))))))
            (lieDeriv ρ (symBasis 𝕜 N i).val (symBasis 𝕜 N i).tr
              (ω.toAlt (symBasis 𝕜 N ∘ J))) =
      -(cK / 2) * ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ s : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          ‖lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr
            (ω.toAlt (symBasis 𝕜 N ∘ J))‖ ^ 2 := by
  set b := symBasis 𝕜 N
  set aK := skewBasis 𝕜 N
  have h1 : ∀ k i J,
      (-∑ r : Fin q, lieDeriv ρ (b k).val (b k).tr
        (ω.toAlt (Function.update (b ∘ J) r (-bracketKP (bracketPP (b k) (b i)) (b (J r)))))) =
      lieDeriv ρ (b k).val (b k).tr
        (lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr (ω.toAlt (b ∘ J))) :=
    fun k i J ↦ by
      rw [(hasLieDeriv_skew_of_cochain ω (bracketPP (b k) (b i)) (b ∘ J)).eq_lieDeriv,
        lieDeriv_vec_sum Finset.univ _ fun r _ ↦ garding_isDiffVec μ hunit hsc (hω _),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [AlternatingMap.map_update_neg, lieDeriv_vec_neg (garding_isDiffVec μ hunit hsc (hω _)),
        neg_neg]; rfl
  simp_rw [h1]
  have hrot : ∀ (f : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → Fin (Module.finrank ℝ (SymLie 𝕜 N)) →
      (Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N))) → ℝ),
      ∑ k, ∑ i, ∑ J, f k i J = ∑ J, ∑ k, ∑ i, f k i J := fun f ↦
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hrot]
  have hJ : ∀ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      ∑ k, ∑ i, inner ℝ
          (lieDeriv ρ (b k).val (b k).tr
            (lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr (ω.toAlt (b ∘ J))))
          (lieDeriv ρ (b i).val (b i).tr (ω.toAlt (b ∘ J))) =
      -(cK / 2) * ∑ s : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        ‖lieDeriv ρ (aK s).val (aK s).tr (ω.toAlt (b ∘ J))‖ ^ 2 := fun J ↦ by
    set v := ω.toAlt (b ∘ J)
    have hv : v ∈ gardingSub μ ρ := hω (b ∘ J)
    have hibp : ∀ k i,
        inner ℝ (lieDeriv ρ (b k).val (b k).tr
            (lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v))
          (lieDeriv ρ (b i).val (b i).tr v) =
        -inner ℝ (lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v)
          (lieDeriv ρ (b k).val (b k).tr (lieDeriv ρ (b i).val (b i).tr v)) := fun k i ↦ by
      have hsk := hasLieDeriv_skew hunit
        (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
          (garding_lieDeriv μ hunit hsc (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr hv))
          (b k).val (b k).tr)
        (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
          (garding_lieDeriv μ hunit hsc (b i).val (b i).tr hv))
          (b k).val (b k).tr)
      linarith
    simp_rw [hibp]
    have havg : ∑ k, ∑ i, -inner ℝ
          (lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v)
          (lieDeriv ρ (b k).val (b k).tr (lieDeriv ρ (b i).val (b i).tr v)) =
        -(1 / 2 : ℝ) * ∑ k, ∑ i,
          ‖lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v‖ ^ 2 := by
      have hswap : ∑ k, ∑ i, -inner ℝ
            (lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v)
            (lieDeriv ρ (b k).val (b k).tr (lieDeriv ρ (b i).val (b i).tr v)) =
          ∑ k, ∑ i, inner ℝ
            (lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v)
            (lieDeriv ρ (b i).val (b i).tr (lieDeriv ρ (b k).val (b k).tr v)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hanti : (bracketPP (b i) (b k)).val = (-1 : ℝ) • (bracketPP (b k) (b i)).val := by
          simp [bracketPP_val]
        have hld : lieDeriv ρ (bracketPP (b i) (b k)).val (bracketPP (b i) (b k)).tr v =
            -lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v := by
          rw [lieDeriv_congr hanti (hY := by rw [Matrix.trace_smul, (bracketPP (b k) (b i)).tr,
            smul_zero]), lieDeriv_mat_smul (garding_isDiffVec μ hunit hsc hv) (-1), neg_one_smul]
        rw [hld, inner_neg_left, neg_neg]
      have hsum2 : (2 : ℝ) * ∑ k, ∑ i, -inner ℝ
            (lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v)
            (lieDeriv ρ (b k).val (b k).tr (lieDeriv ρ (b i).val (b i).tr v)) =
          -(∑ k, ∑ i,
            ‖lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v‖ ^ 2) := by
        conv_lhs => rw [two_mul]; arg 2; rw [hswap]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hbr := garding_bracket μ hunit hsc (b k).val (b i).val (b k).tr (b i).tr hv
        rw [← real_inner_self_eq_norm_sq,
          lieDeriv_congr (bracketPP_val (b k) (b i))
            (hY := by rw [← bracketPP_val]; exact (bracketPP (b k) (b i)).tr) v,
          ← hbr, inner_sub_right]; ring
      linarith
    rw [havg]
    have hexp : ∀ k i,
        lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v =
        ∑ s : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          inner ℝ (aK s) (bracketPP (b k) (b i)) • lieDeriv ρ (aK s).val (aK s).tr v := fun k i ↦ by
      have hrep := congrArg SkewLie.val (aK.sum_repr' (bracketPP (b k) (b i))).symm
      have hsum_val : ∀ t : Finset (Fin (Module.finrank ℝ (SkewLie 𝕜 N))),
          (∑ s ∈ t, inner ℝ (aK s) (bracketPP (b k) (b i)) • aK s).val =
          ∑ s ∈ t, inner ℝ (aK s) (bracketPP (b k) (b i)) • (aK s).val := by
        intro t; induction t using Finset.induction_on with
        | empty => simp
        | insert s t hst ih =>
            rw [Finset.sum_insert hst, Finset.sum_insert hst, SkewLie.val_add, ih,
              SkewLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      rw [hsum_val] at hrep
      have htr : ∀ s : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          (inner ℝ (aK s) (bracketPP (b k) (b i)) • (aK s).val).trace = 0 := fun s ↦ by
        rw [Matrix.trace_smul, (aK s).tr, smul_zero]
      rw [lieDeriv_congr hrep (hY := by
            rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun s _ ↦ htr s),
        lieDeriv_mat_sum Finset.univ (garding_isDiffVec μ hunit hsc hv) _ htr]
      exact Finset.sum_congr rfl fun s _ ↦ lieDeriv_mat_smul (garding_isDiffVec μ hunit hsc hv) _ _
    have hcoeff : ∀ r s : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        ∑ k, ∑ i, inner ℝ (aK r) (bracketPP (b k) (b i)) *
          inner ℝ (aK s) (bracketPP (b k) (b i)) =
        if r = s then cK else 0 := fun r s ↦ by
      have hki : ∀ k i, inner ℝ (aK r) (bracketPP (b k) (b i)) *
            inner ℝ (aK s) (bracketPP (b k) (b i)) =
          inner ℝ (bracketKP (aK r) (b k)) (b i) *
            inner ℝ (b i) (bracketKP (aK s) (b k)) := fun k i ↦ by
        have h1 := inner_bracketKP (aK r) (b k) (b i)
        have h2 := inner_bracketKP (aK s) (b k) (b i)
        rw [real_inner_comm (bracketKP (aK s) (b k)) (b i), h1, h2]; ring
      simp_rw [hki, b.sum_inner_mul_inner, hcas, orthonormal_iff_ite.mp aK.orthonormal r s]
      by_cases hrs : r = s <;> simp [hrs]
    have hnorm_sum : ∑ k, ∑ i,
          ‖lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v‖ ^ 2 =
        cK * ∑ s : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          ‖lieDeriv ρ (aK s).val (aK s).tr v‖ ^ 2 := by
      calc ∑ k, ∑ i, ‖lieDeriv ρ (bracketPP (b k) (b i)).val (bracketPP (b k) (b i)).tr v‖ ^ 2
          = ∑ k, ∑ i, ∑ r, ∑ s,
              (inner ℝ (aK r) (bracketPP (b k) (b i)) * inner ℝ (aK s) (bracketPP (b k) (b i))) *
              inner ℝ (lieDeriv ρ (aK r).val (aK r).tr v) (lieDeriv ρ (aK s).val (aK s).tr v) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← real_inner_self_eq_norm_sq, hexp k i, sum_inner]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [inner_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [real_inner_smul_left, real_inner_smul_right]; ring
        _ = ∑ k, ∑ r, ∑ i, ∑ s,
              (inner ℝ (aK r) (bracketPP (b k) (b i)) * inner ℝ (aK s) (bracketPP (b k) (b i))) *
              inner ℝ (lieDeriv ρ (aK r).val (aK r).tr v) (lieDeriv ρ (aK s).val (aK s).tr v) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r, ∑ k, ∑ i, ∑ s,
              (inner ℝ (aK r) (bracketPP (b k) (b i)) * inner ℝ (aK s) (bracketPP (b k) (b i))) *
              inner ℝ (lieDeriv ρ (aK r).val (aK r).tr v) (lieDeriv ρ (aK s).val (aK s).tr v) :=
            Finset.sum_comm
        _ = ∑ r, ∑ k, ∑ s, ∑ i,
              (inner ℝ (aK r) (bracketPP (b k) (b i)) * inner ℝ (aK s) (bracketPP (b k) (b i))) *
              inner ℝ (lieDeriv ρ (aK r).val (aK r).tr v) (lieDeriv ρ (aK s).val (aK s).tr v) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r, ∑ s, ∑ k, ∑ i,
              (inner ℝ (aK r) (bracketPP (b k) (b i)) * inner ℝ (aK s) (bracketPP (b k) (b i))) *
              inner ℝ (lieDeriv ρ (aK r).val (aK r).tr v) (lieDeriv ρ (aK s).val (aK s).tr v) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r, ∑ s,
              (∑ k, ∑ i, inner ℝ (aK r) (bracketPP (b k) (b i)) *
                inner ℝ (aK s) (bracketPP (b k) (b i))) *
              inner ℝ (lieDeriv ρ (aK r).val (aK r).tr v) (lieDeriv ρ (aK s).val (aK s).tr v) := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
        _ = cK * ∑ r, ‖lieDeriv ρ (aK r).val (aK r).tr v‖ ^ 2 := by
            simp_rw [hcoeff]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_eq_single r]
            · simp
            · intro s _ hsr; simp [Ne.symm hsr]
            · intro h; exact absurd (Finset.mem_univ r) h
    rw [hnorm_sum]; ring
  simp_rw [hJ, ← Finset.mul_sum]

/-- Unified Hilbert Parseval lift of a scalar Matsushima curvature bound to arbitrary Hilbert
representations of `SL(N, 𝕜)`. -/
private theorem matsushima_casimir_of_scalar
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (e : SymLie 𝕜 N ≃ₗᵢ[ℝ] V) (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hR : ∀ X Y Z : SymLie 𝕜 N,
      e.symm (R (e X) (e Y) (e Z)) = -bracketKP (bracketPP X Y) Z)
    (cK κ : ℝ)
    (hcas : ∀ A B : SkewLie 𝕜 N,
      ∑ a, inner ℝ (bracketKP A (symBasis 𝕜 N a)) (bracketKP B (symBasis 𝕜 N a)) =
        cK * inner ℝ A B)
    (hscalar : ∀ ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q),
      κ * covFormNormSq V q ξ ≤
        (cK / 2) * covFormNormSq V q ξ +
        ∑ k : Fin (Module.finrank ℝ V), ∑ i : Fin (Module.finrank ℝ V),
          altFormInner V q
            (altMapDeriv q (R (stdOrthonormalBasis ℝ V k) (stdOrthonormalBasis ℝ V i))
              (ξ (stdOrthonormalBasis ℝ V k)))
            (ξ (stdOrthonormalBasis ℝ V i)))
    (ω : CartanCochain q ρ) (hω : IsSmoothCochain μ ρ ω) :
    κ * (∑ k : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          ‖lieDeriv ρ (symBasis 𝕜 N k).val (symBasis 𝕜 N k).tr
            (ω.toAlt (symBasis 𝕜 N ∘ J))‖ ^ 2) ≤
    (cK / 2) * (∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (casimirOp ρ (ω.toAlt (symBasis 𝕜 N ∘ J)))
          (ω.toAlt (symBasis 𝕜 N ∘ J))) := by
  let b := symBasis 𝕜 N
  let c := b.map e
  let S : Set W := Set.range fun p : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
      (Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N))) ↦
    lieDeriv ρ (b p.1).val (b p.1).tr (ω.toAlt (b ∘ p.2))
  let U : Submodule ℝ W := Submodule.span ℝ S
  have _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let u := stdOrthonormalBasis ℝ U
  have hmemU : ∀ (k : Fin (Module.finrank ℝ (SymLie 𝕜 N))) (v : Fin q → SymLie 𝕜 N),
      lieDeriv ρ (b k).val (b k).tr (ω.toAlt v) ∈ U := fun k v ↦ by
    rw [alt_expand_basis, lieDeriv_vec_sum Finset.univ _ fun J _ ↦
      isDiffVec_smul _ (garding_isDiffVec μ hunit hsc (hω _))]
    refine Submodule.sum_mem U fun J _ ↦ ?_
    rw [lieDeriv_vec_smul _ (garding_isDiffVec μ hunit hsc (hω _))]
    exact Submodule.smul_mem U _ (Submodule.subset_span ⟨(k, J), rfl⟩)
  let ξ (m : Fin (Module.finrank ℝ U)) : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q) :=
    { toFun := fun X ↦
        { toFun := fun v ↦
            inner ℝ (lieDeriv ρ (e.symm X).val (e.symm X).tr (ω.toAlt (e.symm ∘ v))) (u m : W)
          map_update_add' := @fun inst v r x y ↦ by
            obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
            have hu : ∀ z : V, e.symm ∘ Function.update v r z =
                Function.update (e.symm ∘ v) r (e.symm z) := fun z ↦ by
              funext s; by_cases hs : s = r <;> simp [hs]
            rw [hu (x + y), hu x, hu y, map_add, AlternatingMap.map_update_add,
              lieDeriv_vec_add (garding_isDiffVec μ hunit hsc (hω _))
                (garding_isDiffVec μ hunit hsc (hω _)), inner_add_left]
          map_update_smul' := @fun inst v r t x ↦ by
            obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
            have hu : ∀ z : V, e.symm ∘ Function.update v r z =
                Function.update (e.symm ∘ v) r (e.symm z) := fun z ↦ by
              funext s; by_cases hs : s = r <;> simp [hs]
            rw [hu (t • x), hu x, map_smul, AlternatingMap.map_update_smul,
              lieDeriv_vec_smul t (garding_isDiffVec μ hunit hsc (hω _)), real_inner_smul_left]
            rfl
          map_eq_zero_of_eq' := fun v r s hv hrs ↦ by
            rw [ω.toAlt.map_eq_zero_of_eq (e.symm ∘ v) (by simp [hv]) hrs,
              lieDeriv_vec_zero, inner_zero_left] }
      map_add' := fun X Y ↦ AlternatingMap.ext fun v ↦ by
        change inner ℝ (lieDeriv ρ (e.symm (X + Y)).val (e.symm (X + Y)).tr _) _ = _
        have hadd : (e.symm (X + Y)).val = (e.symm X).val + (e.symm Y).val := by
          rw [map_add, SymLie.val_add]
        rw [lieDeriv_congr hadd (hY := by rw [Matrix.trace_add, (e.symm X).tr, (e.symm Y).tr,
            add_zero]), lieDeriv_mat_add (garding_isDiffVec μ hunit hsc (hω _))
          (e.symm X).tr (e.symm Y).tr, inner_add_left]; rfl
      map_smul' := fun t X ↦ AlternatingMap.ext fun v ↦ by
        change inner ℝ (lieDeriv ρ (e.symm (t • X)).val (e.symm (t • X)).tr _) _ = _
        have hsm : (e.symm (t • X)).val = t • (e.symm X).val := by
          rw [map_smul, SymLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        rw [lieDeriv_congr hsm (hY := by rw [Matrix.trace_smul, (e.symm X).tr, smul_zero]),
          lieDeriv_mat_smul (garding_isDiffVec μ hunit hsc (hω _)) t (e.symm X).tr,
          real_inner_smul_left]; rfl }
  have hnorm_eq : ∑ m : Fin (Module.finrank ℝ U), covFormNormSq V q (ξ m) =
      ∑ k : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          ‖lieDeriv ρ (b k).val (b k).tr (ω.toAlt (b ∘ J))‖ ^ 2 := by
    simp_rw [← covFormNormSq_basis_indep c q]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    let wU : U := ⟨lieDeriv ρ (b k).val (b k).tr (ω.toAlt (b ∘ J)), hmemU k (b ∘ J)⟩
    have hparse : ∑ m, (inner ℝ wU (u m)) ^ 2 = ‖(wU : W)‖ ^ 2 := by
      have h := u.sum_inner_mul_inner wU wU; rw [real_inner_self_eq_norm_sq] at h
      calc ∑ m, (inner ℝ wU (u m)) ^ 2
          = ∑ m, inner ℝ wU (u m) * inner ℝ (u m) wU :=
            Finset.sum_congr rfl fun m _ ↦ by rw [real_inner_comm (u m) wU, sq]
        _ = ‖(wU : W)‖ ^ 2 := h
    rw [← hparse]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [ξ, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.coe_mk, MultilinearMap.coe_mk]
    have hk : (e.symm (c k)).val = (b k).val := congrArg SymLie.val (e.symm_apply_apply (b k))
    have hJ : e.symm ∘ c ∘ J = b ∘ J := funext fun r ↦ e.symm_apply_apply (b (J r))
    rw [lieDeriv_congr hk (hY := (b k).tr), hJ]; rfl
  have hcurv_eq : ∑ m : Fin (Module.finrank ℝ U),
        ∑ k : Fin (Module.finrank ℝ V), ∑ i : Fin (Module.finrank ℝ V),
          altFormInner V q
            (altMapDeriv q (R (stdOrthonormalBasis ℝ V k) (stdOrthonormalBasis ℝ V i))
              (ξ m (stdOrthonormalBasis ℝ V k)))
            (ξ m (stdOrthonormalBasis ℝ V i)) =
      -(cK / 2) * ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ s : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          ‖lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr (ω.toAlt (b ∘ J))‖ ^ 2 := by
    simp_rw [← curvInteraction_basis_indep c R q]
    have hrearr : ∑ m, ∑ k, ∑ i, ∑ J,
          altMapDeriv q (R (c k) (c i)) (ξ m (c k)) (c ∘ J) * ξ m (c i) (c ∘ J) =
        ∑ k, ∑ i, ∑ J, ∑ m,
          altMapDeriv q (R (c k) (c i)) (ξ m (c k)) (c ∘ J) * ξ m (c i) (c ∘ J) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hrearr]
    have hinner_m : ∀ k i J,
        ∑ m : Fin (Module.finrank ℝ U),
          altMapDeriv q (R (c k) (c i)) (ξ m (c k)) (c ∘ J) * ξ m (c i) (c ∘ J) =
        inner ℝ
          (-∑ r : Fin q, lieDeriv ρ (b k).val (b k).tr
            (ω.toAlt (Function.update (b ∘ J) r (-bracketKP (bracketPP (b k) (b i)) (b (J r))))))
          (lieDeriv ρ (b i).val (b i).tr (ω.toAlt (b ∘ J))) := fun k i J ↦ by
      let w1 : U := ⟨-∑ r : Fin q, lieDeriv ρ (b k).val (b k).tr
        (ω.toAlt (Function.update (b ∘ J) r (-bracketKP (bracketPP (b k) (b i)) (b (J r))))),
        Submodule.neg_mem U (Submodule.sum_mem U fun r _ ↦ hmemU k _)⟩
      let w2 : U := ⟨lieDeriv ρ (b i).val (b i).tr (ω.toAlt (b ∘ J)), hmemU i (b ∘ J)⟩
      have hp := u.sum_inner_mul_inner w1 w2
      change ∑ m, inner ℝ w1 (u m) * inner ℝ (u m) w2 = inner ℝ (w1 : W) (w2 : W) at hp
      rw [← hp]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [real_inner_comm w2 (u m)]; congr 1
      · dsimp only [altMapDeriv_apply, ξ, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.coe_mk,
          MultilinearMap.coe_mk]
        change -∑ r : Fin q, _ = inner ℝ (w1 : W) (u m : W)
        rw [inner_neg_left, sum_inner]; congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hk : (e.symm (c k)).val = (b k).val := congrArg SymLie.val (e.symm_apply_apply (b k))
        have hupd : e.symm ∘ Function.update (c ∘ J) r (R (c k) (c i) ((c ∘ J) r)) =
            Function.update (b ∘ J) r (-bracketKP (bracketPP (b k) (b i)) (b (J r))) := by
          funext s; simp only [Function.comp_apply]
          by_cases hsr : s = r
          · subst hsr; simp [c, hR]
          · simp [hsr, c, e.symm_apply_apply]
        rw [lieDeriv_congr hk (hY := (b k).tr), hupd]
      · dsimp only [ξ, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.coe_mk,
          MultilinearMap.coe_mk]
        have hi : (e.symm (c i)).val = (b i).val := congrArg SymLie.val (e.symm_apply_apply (b i))
        have hJ : e.symm ∘ c ∘ J = b ∘ J := funext fun r ↦ e.symm_apply_apply (b (J r))
        rw [lieDeriv_congr hi (hY := (b i).tr), hJ]; rfl
    simp_rw [hinner_m]
    exact curvInteraction_eq_casimir_skew μ hunit hsc cK hcas ω hω
  have hge := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hscalar (ξ m)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_eq, hcurv_eq] at hge
  have hcas_eq : ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (casimirOp ρ (ω.toAlt (b ∘ J))) (ω.toAlt (b ∘ J)) =
      (∑ k, ∑ J, ‖lieDeriv ρ (b k).val (b k).tr (ω.toAlt (b ∘ J))‖ ^ 2) -
      (∑ J, ∑ s, ‖lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr
        (ω.toAlt (b ∘ J))‖ ^ 2) := by
    simp_rw [fun J ↦ casimir_inner μ hunit hsc (hω (b ∘ J)) (hω (b ∘ J)),
      real_inner_self_eq_norm_sq, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  rw [hcas_eq]; linarith

private def realCurvBilin (N : ℕ) :
    RealCartanTangent N →ₗ[ℝ] RealCartanTangent N →ₗ[ℝ]
      RealCartanTangent N →ₗ[ℝ] RealCartanTangent N where
  toFun X :=
    { toFun := fun Y ↦ realCurvatureLin X Y
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ RealCartanTangent.ext (by
        change -matBracket (matBracket X.mat (_ + _)) _ = _
        rw [matBracket_add_right, matBracket_add_left, neg_add]; rfl)
      map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ RealCartanTangent.ext (by
        change -matBracket (matBracket X.mat (r • _)) _ = r • (-matBracket (matBracket X.mat _) _)
        rw [matBracket_smul_right, matBracket_smul_left, smul_neg]) }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ RealCartanTangent.ext (by
    change -matBracket (matBracket (_ + _) _) _ = _
    rw [matBracket_add_left, matBracket_add_left, neg_add]; rfl)
  map_smul' r _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ RealCartanTangent.ext (by
    change -matBracket (matBracket (r • _) _) _ = r • (-matBracket (matBracket _ _) _)
    rw [matBracket_smul_left, matBracket_smul_left, smul_neg])

private def complexCurvBilin (N : ℕ) :
    ComplexCartanTangent N →ₗ[ℝ] ComplexCartanTangent N →ₗ[ℝ]
      ComplexCartanTangent N →ₗ[ℝ] ComplexCartanTangent N where
  toFun X :=
    { toFun := fun Y ↦ complexCurvatureLin X Y
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ ComplexCartanTangent.ext (by
        change -matBracket (matBracket X.mat (_ + _)) _ = _
        rw [matBracket_add_right, matBracket_add_left, neg_add]; rfl)
      map_smul' := fun r _ ↦ LinearMap.ext fun _ ↦ ComplexCartanTangent.ext (by
        change -matBracket (matBracket X.mat ((r : ℂ) • _)) _ =
          (r : ℂ) • (-matBracket (matBracket X.mat _) _)
        rw [matBracket_smul_right, matBracket_smul_left, smul_neg]) }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ ComplexCartanTangent.ext (by
    change -matBracket (matBracket (_ + _) _) _ = _
    rw [matBracket_add_left, matBracket_add_left, neg_add]; rfl)
  map_smul' r _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ ComplexCartanTangent.ext (by
    change -matBracket (matBracket ((r : ℂ) • _) _) _ =
      (r : ℂ) • (-matBracket (matBracket _ _) _)
    rw [matBracket_smul_left, matBracket_smul_left, smul_neg])

end MatsushimaCasimir

/-- Exact **Matsushima–Casimir Inequality** for real representations (`1 ≤ N`, all `q : ℕ`)
(`\label{thm:br-mcg-matsushima}`). -/
theorem matsushima_casimir_real {N q : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℝ) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (ω : CartanCochain q ρ) (hω : IsSmoothCochain μ ρ ω) :
    (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) *
      (∑ k : Fin (Module.finrank ℝ (SymLie ℝ N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie ℝ N)),
          ‖lieDeriv ρ (symBasis ℝ N k).val (symBasis ℝ N k).tr
            (ω.toAlt (symBasis ℝ N ∘ J))‖ ^ 2) ≤
    (((N : ℝ) + 2) / 2) *
      (∑ J : Fin q → Fin (Module.finrank ℝ (SymLie ℝ N)),
        inner ℝ (casimirOp ρ (ω.toAlt (symBasis ℝ N ∘ J)))
          (ω.toAlt (symBasis ℝ N ∘ J))) :=
  matsushima_casimir_of_scalar μ hunit hsc (symLieEquivRealCartan N) (realCurvBilin N)
    (fun X Y Z ↦ by
      ext i j
      change (-(bracketKP (bracketPP X Y) Z)).val i j =
        (-matBracket (matBracket X.val Y.val) Z.val) i j
      rw [SymLie.val_neg, bracketKP_val, bracketPP_val]
      rfl)
    ((N : ℝ) + 2) (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) (casimir_sum_real hN)
    (fun ξ ↦ by
      have h := realMatsushimaForm_ge N q ξ
      rw [realMatsushimaForm_eq] at h; exact h) ω hω

/-- Exact **Matsushima–Casimir Inequality** for complex representations (`1 ≤ N`, all `q : ℕ`)
(`\label{thm:br-mcg-matsushima}`). -/
theorem matsushima_casimir_complex {N q : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℂ) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (ω : CartanCochain q ρ) (hω : IsSmoothCochain μ ρ ω) :
    ((N : ℝ) - 2 * (q : ℝ)) *
      (∑ k : Fin (Module.finrank ℝ (SymLie ℂ N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie ℂ N)),
          ‖lieDeriv ρ (symBasis ℂ N k).val (symBasis ℂ N k).tr
            (ω.toAlt (symBasis ℂ N ∘ J))‖ ^ 2) ≤
    (N : ℝ) *
      (∑ J : Fin q → Fin (Module.finrank ℝ (SymLie ℂ N)),
        inner ℝ (casimirOp ρ (ω.toAlt (symBasis ℂ N ∘ J)))
          (ω.toAlt (symBasis ℂ N ∘ J))) := by
  have h := matsushima_casimir_of_scalar μ hunit hsc (symLieEquivComplexCartan N)
    (complexCurvBilin N)
    (fun X Y Z ↦ by
      ext i j
      change (-(bracketKP (bracketPP X Y) Z)).val i j =
        (-matBracket (matBracket X.val Y.val) Z.val) i j
      rw [SymLie.val_neg, bracketKP_val, bracketPP_val]
      rfl)
    (2 * (N : ℝ)) ((N : ℝ) - 2 * (q : ℝ)) (casimir_sum_complex hN)
    (fun ξ ↦ by
      have h' := complexMatsushimaForm_ge N q ξ
      rw [complexMatsushimaForm_eq] at h'
      rw [show (2 * (N : ℝ)) / 2 = (N : ℝ) by ring]; exact h') ω hω
  simpa only [show (2 * (N : ℝ)) / 2 = (N : ℝ) by ring] using h

/-! ### 2. Closedness, Mollifiers, Reid–Halmos Contraction, and Coercivity -/

section MollifierAndCoercivity

variable {𝕜 : Type} [RCLike 𝕜] {N q : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}

/-- Closedness of the infinitesimal generator `lieDeriv` on a complete unitary representation
(`\label{lem:br-mcg-closed}`). -/
theorem hasLieDeriv_closed (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    {u u' : ℕ → W} {v w : W}
    (hd : ∀ n, HasLieDeriv ρ Y hY (u n) (u' n))
    (hu : Tendsto u atTop (𝓝 v)) (hu' : Tendsto u' atTop (𝓝 w)) :
    HasLieDeriv ρ Y hY v w := by
  have hftc_n : ∀ (n : ℕ) (t : ℝ),
      ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (u n) - u n =
        ∫ s in (0 : ℝ)..t, ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (u' n) := by
    intro n t
    let f : ℝ → W := fun s ↦ ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (u n)
    let f' : ℝ → W := fun s ↦ ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (u' n)
    have hf_d : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt f (f' s) s := fun s _ ↦ by
      let eS := slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])
      have hcomp : HasDerivAt (fun r : ℝ ↦
          ρ eS (ρ (slExp (r • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (u n)))
          (ρ eS (u' n)) (s - s) := by
        simpa only [Function.comp_def, sub_self] using (ρ eS).hasFDerivAt.comp_hasDerivAt 0 (hd n)
      have hcomp2 := HasDerivAt.scomp (h := fun r : ℝ ↦ r - s) s hcomp
        (by simpa only [id_eq] using (hasDerivAt_id s).sub_const s)
      rw [one_smul] at hcomp2
      refine hcomp2.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
      symm; dsimp only [Function.comp_def, f, eS]
      rw [← rep_mul_apply, ← slExp_add (hY := hY)]
      congr 2; ext i j; rw [slExp_val, slExp_val, add_sub_cancel]
    have h0 : f 0 = u n := by
      dsimp only [f]
      rw [show slExp ((0 : ℝ) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) = 1 by
        ext i j; rw [slExp_val, zero_smul, NormedSpace.exp_zero,
          Matrix.SpecialLinearGroup.coe_one], rep_one_apply]
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_d
      (((hsc.continuous_apply (u' n)).comp (cont_slExp Y hY)).intervalIntegrable 0 t)
    rw [h0] at heq; exact heq.symm
  have hftc_v : ∀ t : ℝ,
      ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) v =
        v + ∫ s in (0 : ℝ)..t, ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) w := by
    intro t
    have hlhs : Tendsto (fun n ↦
        ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (u n) - u n)
        atTop (𝓝 (ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) v - v)) :=
      (((ρ _).continuous.tendsto v).comp hu).sub hu
    have hrhs : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t,
          ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (u' n))
        atTop (𝓝 (∫ s in (0 : ℝ)..t,
          ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) w)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hu').mul_const |t - 0|)
      have hint1 : IntervalIntegrable
          (fun s : ℝ ↦ ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (u' n))
          volume 0 t :=
        ((hsc.continuous_apply (u' n)).comp (cont_slExp Y hY)).intervalIntegrable 0 t
      have hint2 : IntervalIntegrable
          (fun s : ℝ ↦ ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) w)
          volume 0 t :=
        ((hsc.continuous_apply w).comp (cont_slExp Y hY)).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_sub hint1 hint2]
      simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ‖u' n - w‖) (a := 0) (b := t) fun s _ ↦ by rw [← map_sub, hunit.norm_map]
    simp_rw [fun n ↦ hftc_n n t] at hlhs
    exact eq_add_of_sub_eq' (tendsto_nhds_unique hlhs hrhs)
  change HasDerivAt
    (fun t : ℝ ↦ ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) v) w 0
  rw [show (fun t : ℝ ↦ ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) v) =
    fun t ↦ v + ∫ s in (0 : ℝ)..t,
      ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) w from funext hftc_v]
  have hcont : Continuous (fun s : ℝ ↦
      ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) w) :=
    (hsc.continuous_apply w).comp (cont_slExp Y hY)
  have hd_int := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 0)) hcont.continuousAt
  rw [show ρ (slExp ((0 : ℝ) • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) w = w by
    rw [show slExp ((0 : ℝ) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) = 1 by
      ext i j; rw [slExp_val, zero_smul, NormedSpace.exp_zero, Matrix.SpecialLinearGroup.coe_one],
      rep_one_apply]] at hd_int
  exact hd_int.const_add v

/-- Smooth Frobenius mollifier acting on `CartanCochain q ρ` (`3 ≤ N`)
(`\label{def:br-mcg-moll}`). -/
def mollOpCochain (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r) (α : CartanCochain q ρ) :
    CartanCochain q ρ where
  toAlt :=
    { toFun := fun v ↦ mollOp μ ρ r (α.toAlt v)
      map_update_add' := @fun inst v i x y ↦ by
        obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
        rw [AlternatingMap.map_update_add]
        exact convOp_add μ hsc ((contDiff_bumpMat μ r).continuous.comp continuous_subtype_val)
          (compact_bumpMat μ hr) _ _
      map_update_smul' := @fun inst v i c x ↦ by
        obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
        rw [AlternatingMap.map_update_smul]; exact convOp_smul μ ρ (bumpMat μ r) c _
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        change convOp μ ρ (bumpMat μ r) (α.toAlt v) = 0
        conv_lhs => rw [α.toAlt.map_eq_zero_of_eq v hv hij, ← zero_smul ℝ (0 : W)]
        rw [convOp_smul, zero_smul] }
  equivariant k hk v := by
    change mollOp μ ρ r (α.toAlt (fun i ↦ conjSym k hk (v i))) = ρ k (mollOp μ ρ r (α.toAlt v))
    rw [α.equivariant k hk v, mollOp_comm_unit hN μ hsc hr k hk]

@[simp]
theorem mollOpCochain_apply (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r) (α : CartanCochain q ρ)
    (v : Fin q → SymLie 𝕜 N) :
    (mollOpCochain hN μ hsc hr α).toAlt v = mollOp μ ρ r (α.toAlt v) := by
  unfold mollOpCochain; rfl

theorem mollOpCochain_smooth (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r) (α : CartanCochain q ρ) :
    IsSmoothCochain μ ρ (mollOpCochain hN μ hsc hr α) := fun v ↦ by
  rw [mollOpCochain_apply]; exact mem_garding_moll μ ρ hr (α.toAlt v)

theorem mollOpCochain_adj (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    (α β : CartanCochain q ρ) :
    inner ℝ (mollOpCochain hN μ hsc hr α) β = inner ℝ α (mollOpCochain hN μ hsc hr β) := by
  rw [CartanCochain.inner_def, CartanCochain.inner_def]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mollOpCochain_apply, mollOpCochain_apply, mollOp_adj hN μ hunit hsc hr]

theorem mollOpCochain_norm_le (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    (α : CartanCochain q ρ) :
    ‖mollOpCochain hN μ hsc hr α‖ ≤ ‖α‖ := by
  have hsq : ‖mollOpCochain hN μ hsc hr α‖ ^ 2 ≤ ‖α‖ ^ 2 := by
    rw [CartanCochain.norm_sq_eq, CartanCochain.norm_sq_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [mollOpCochain_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (mollOp_norm_le μ hunit hr _) 2
  nlinarith [norm_nonneg (mollOpCochain hN μ hsc hr α), norm_nonneg α]

theorem mollOpCochain_tendsto (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous) (α : CartanCochain q ρ) :
    Tendsto (fun r : ℝ ↦ if hr : 0 < r then mollOpCochain hN μ hsc hr α else 0)
      (𝓝[>] 0) (𝓝 α) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun r : ℝ ↦
      ‖(if hr : 0 < r then mollOpCochain hN μ hsc hr α else 0) - α‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hzero : ((q.factorial : ℝ)⁻¹) *
        ∑ _J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)), (0 : ℝ) ^ 2 = 0 := by simp
    conv_rhs => rw [← hzero]
    refine Filter.Tendsto.congr' ?_ ((tendsto_sum_finset fun J _ ↦
      (tendsto_iff_norm_sub_tendsto_zero.mp
        (mollOp_tendsto μ hsc (α.toAlt (symBasis 𝕜 N ∘ J)))).pow 2).const_mul _)
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Set.mem_Ioi.mp hr, ↓reduceDIte, CartanCochain.norm_sq_eq, CartanCochain.toAlt_sub,
      sub_apply, mollOpCochain_apply]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- **Reid–Halmos Casimir Contraction**: on Gårding smooth cochains `u`, the Frobenius mollifier
decreases Casimir energy `∑_J ⟪T u_J, C(T u_J)⟫ ≤ ∑_J ⟪u_J, C u_J⟫`
(`\label{lem:br-mcg-reid-halmos}`). -/
theorem casimir_moll_le (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    (u : CartanCochain q ρ) (hu : IsSmoothCochain μ ρ u) :
    (∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      inner ℝ (casimirOp ρ ((mollOpCochain hN μ hsc hr u).toAlt (symBasis 𝕜 N ∘ J)))
        ((mollOpCochain hN μ hsc hr u).toAlt (symBasis 𝕜 N ∘ J))) ≤
    (∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      inner ℝ (casimirOp ρ (u.toAlt (symBasis 𝕜 N ∘ J))) (u.toAlt (symBasis 𝕜 N ∘ J))) := by
  let b := symBasis 𝕜 N
  let T : CartanCochain q ρ → CartanCochain q ρ := mollOpCochain hN μ hsc hr
  let B (x y : CartanCochain q ρ) : ℝ :=
    ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      inner ℝ (casimirOp ρ (x.toAlt (b ∘ J))) (y.toAlt (b ∘ J))
  have hT_smooth : ∀ n : ℕ, IsSmoothCochain μ ρ (T^[n] u) := by
    intro n; induction n with
    | zero => exact hu
    | succ n _ => rw [Function.iterate_succ_apply']; exact mollOpCochain_smooth hN μ hsc hr _
  have hB_nn : ∀ (x : CartanCochain q ρ), IsSmoothCochain μ ρ x → 0 ≤ B x x := fun x hx ↦ by
    have hk := kuga_energy_eq μ hunit hsc x hx
    have hlhs_nn : 0 ≤ ‖cartanDeriv ρ x (isSmoothCochain_isDiff μ hunit hsc hx)‖ ^ 2 +
        cartanCoderivNormSq x (isSmoothCochain_isDiff μ hunit hsc hx) := by
      cases q with
      | zero => simp only [cartanCoderivNormSq_zero, add_zero]; positivity
      | succ _ => simp only [cartanCoderivNormSq_succ]; positivity
    rw [hk] at hlhs_nn
    exact nonneg_of_mul_nonneg_right hlhs_nn
      (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos q)))
  have hB_symm : ∀ (x y : CartanCochain q ρ),
      IsSmoothCochain μ ρ x → IsSmoothCochain μ ρ y → B x y = B y x := fun x y hx hy ↦
    Finset.sum_congr rfl fun J _ ↦ by
      rw [casimir_inner μ hunit hsc (hx (b ∘ J)) (hy (b ∘ J)),
        casimir_inner μ hunit hsc (hy (b ∘ J)) (hx (b ∘ J))]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  have hB_cs : ∀ (x y : CartanCochain q ρ),
      IsSmoothCochain μ ρ x → IsSmoothCochain μ ρ y →
        B x y ^ 2 ≤ B x x * B y y := fun x y hx hy ↦ by
    have hquad : ∀ t : ℝ, 0 ≤ B x x + 2 * t * B x y + t ^ 2 * B y y := fun t ↦ by
      have hnn := hB_nn (x + t • y) fun v ↦
        Submodule.add_mem _ (hx v) (Submodule.smul_mem _ t (hy v))
      have hlin : ∀ v, casimirOp ρ ((x + t • y).toAlt v) =
          casimirOp ρ (x.toAlt v) + t • casimirOp ρ (y.toAlt v) := fun v ↦ by
        have hadd_ld : ∀ (Z : Matrix (Fin N) (Fin N) 𝕜) (hZ : Z.trace = 0) (v₁ v₂ : W),
            v₁ ∈ gardingSub μ ρ → v₂ ∈ gardingSub μ ρ →
            lieDeriv ρ Z hZ (lieDeriv ρ Z hZ (v₁ + t • v₂)) =
              lieDeriv ρ Z hZ (lieDeriv ρ Z hZ v₁) +
                t • lieDeriv ρ Z hZ (lieDeriv ρ Z hZ v₂) :=
          fun Z hZ _ _ h1 h2 ↦ by
            rw [lieDeriv_vec_add (garding_isDiffVec μ hunit hsc h1)
                (isDiffVec_smul t (garding_isDiffVec μ hunit hsc h2)),
              lieDeriv_vec_smul t (garding_isDiffVec μ hunit hsc h2),
              lieDeriv_vec_add (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc _ _ h1))
                (isDiffVec_smul t
                  (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc _ _ h2))),
              lieDeriv_vec_smul t
                (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc _ _ h2))]
        change -(∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
            (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr ((x + t • y).toAlt v))) +
          ∑ s, lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr
            (lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr ((x + t • y).toAlt v)) =
          (-(∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
              (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (x.toAlt v))) +
            ∑ s, lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr
              (lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr (x.toAlt v))) +
          t • (-(∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
              (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (y.toAlt v))) +
            ∑ s, lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr
              (lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr (y.toAlt v)))
        simp only [CartanCochain.toAlt_add, CartanCochain.toAlt_smul, add_apply, smul_apply]
        simp_rw [fun a ↦ hadd_ld (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr _ _ (hx v) (hy v),
          fun s ↦ hadd_ld (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr _ _ (hx v) (hy v),
          Finset.sum_add_distrib, ← Finset.smul_sum, neg_add, smul_add, smul_neg]
        abel
      have hexp : B (x + t • y) (x + t • y) = B x x + 2 * t * B x y + t ^ 2 * B y y := by
        dsimp only [B]
        simp_rw [hlin, CartanCochain.toAlt_add, CartanCochain.toAlt_smul, add_apply, smul_apply,
          inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs := hB_symm x y hx hy; dsimp only [B] at hs; rw [← hs]; ring
      linarith
    by_cases h0 : B y y = 0
    · have hb0 : B x y = 0 := by
        by_contra hne
        have := hquad (-(B x x + 1) / (2 * B x y))
        rw [h0, mul_zero, add_zero, show 2 * (-(B x x + 1) / (2 * B x y)) * B x y =
          -(B x x + 1) by field_simp [hne]] at this; linarith
      rw [hb0, h0]; norm_num
    · have hpos : 0 < B y y := lt_of_le_of_ne (hB_nn y hy) (Ne.symm h0)
      have hmin := hquad (-B x y / B y y)
      rw [show B x x + 2 * (-B x y / B y y) * B x y + (-B x y / B y y) ^ 2 * B y y =
        (B x x * B y y - B x y ^ 2) / B y y by field_simp [hpos.ne']; ring] at hmin
      have := (div_nonneg_iff.mp hmin).resolve_right (fun h ↦ not_lt_of_ge h.2 hpos)
      linarith
  have hB_T : ∀ (x y : CartanCochain q ρ), IsSmoothCochain μ ρ x → IsSmoothCochain μ ρ y →
      B (T x) y = B x (T y) := fun x y hx _ ↦ Finset.sum_congr rfl fun J _ ↦ by
    dsimp only [T]
    rw [mollOpCochain_apply, mollOpCochain_apply, casimir_comm_moll μ hunit hsc hr (hx (b ∘ J)),
      mollOp_adj hN μ hunit hsc hr]
  have hB_pow : ∀ (m : ℕ) (x y : CartanCochain q ρ),
      IsSmoothCochain μ ρ x → IsSmoothCochain μ ρ y → B (T^[m] x) y = B x (T^[m] y) := by
    intro m; induction m with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
        intro x y hx hy
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
          hB_T _ _ (by clear ih; induction m with
            | zero => exact hx
            | succ _ _ =>
                rw [Function.iterate_succ_apply']; exact mollOpCochain_smooth hN μ hsc hr _)
            hy]
        exact ih x (T y) hx (mollOpCochain_smooth hN μ hsc hr y)
  let a : ℕ → ℝ := fun n ↦ B (T^[n] u) (T^[n] u)
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ hB_nn (T^[n] u) (hT_smooth n)
  have hstep_sq : ∀ k : ℕ, a (2 ^ k) ^ 2 ≤ a 0 * a (2 ^ (k + 1)) := fun k ↦ by
    have heq : a (2 ^ k) = B u (T^[2 ^ (k + 1)] u) := by
      dsimp only [a]
      rw [hB_pow (2 ^ k) u (T^[2 ^ k] u) hu (hT_smooth _), ← Function.iterate_add_apply,
        show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
    rw [heq]; exact hB_cs u (T^[2 ^ (k + 1)] u) hu (hT_smooth _)
  have hind : ∀ k : ℕ, a 1 ^ (2 ^ k) ≤ a 0 ^ (2 ^ k - 1) * a (2 ^ k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        have hsq := pow_le_pow_left₀ (pow_nonneg (ha_nn 1) _) ih 2
        rw [← pow_mul, mul_pow, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring] at hsq
        have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        calc a 1 ^ 2 ^ (k + 1)
            ≤ a 0 ^ ((2 ^ k - 1) * 2) * a (2 ^ k) ^ 2 := hsq
          _ ≤ a 0 ^ ((2 ^ k - 1) * 2) * (a 0 * a (2 ^ (k + 1))) :=
              mul_le_mul_of_nonneg_left (hstep_sq k) (pow_nonneg (ha_nn 0) _)
          _ = a 0 ^ ((2 ^ k - 1) * 2 + 1) * a (2 ^ (k + 1)) := by rw [pow_succ]; ring
          _ = a 0 ^ (2 ^ (k + 1) - 1) * a (2 ^ (k + 1)) := by
              rw [show (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 by omega]
  let M : ℝ := ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
    ‖casimirOp ρ (u.toAlt (b ∘ J))‖ * ‖u.toAlt (b ∘ J)‖
  have ha_bd : ∀ n : ℕ, a n ≤ M := fun n ↦ by
    dsimp only [a, M]
    rw [hB_pow n u (T^[n] u) hu (hT_smooth n), ← Function.iterate_add_apply]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    have hTnorm : ∀ m (v : W), ‖(mollOp μ ρ r)^[m] v‖ ≤ ‖v‖ := by
      intro m; induction m with
      | zero => intro _; exact le_rfl
      | succ m ih => intro v; rw [Function.iterate_succ_apply']
                     exact (mollOp_norm_le μ hunit hr _).trans (ih v)
    have heqJ : ∀ m, (T^[m] u).toAlt (b ∘ J) = (mollOp μ ρ r)^[m] (u.toAlt (b ∘ J)) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          dsimp only [T]; rw [mollOpCochain_apply, ih]
    rw [heqJ (n + n)]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hTnorm (n + n) _) (norm_nonneg _))
  change a 1 ≤ a 0
  by_contra hlt; push Not at hlt
  by_cases ha0 : a 0 = 0
  · have h2 := hstep_sq 0; rw [pow_zero, ha0, zero_mul] at h2; nlinarith [ha_nn 1]
  · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha_nn 0) (Ne.symm ha0)
    have hbd_all : ∀ k : ℕ, (a 1 / a 0) ^ (2 ^ k) ≤ M / a 0 := fun k ↦ by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [div_pow, div_le_div_iff₀ (pow_pos ha0_pos _) ha0_pos]
      calc a 1 ^ 2 ^ k * a 0
          ≤ (a 0 ^ (2 ^ k - 1) * a (2 ^ k)) * a 0 := mul_le_mul_of_nonneg_right (hind k) ha0_pos.le
        _ = a (2 ^ k) * a 0 ^ 2 ^ k := by
            rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp]; ring
        _ ≤ M * a 0 ^ 2 ^ k := mul_le_mul_of_nonneg_right (ha_bd _) (pow_nonneg ha0_pos.le _)
    have hpow2 : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
      Filter.tendsto_atTop_mono (fun k ↦ (Nat.lt_two_pow_self (n := k)).le) tendsto_id
    have hgrow : Tendsto (fun k : ℕ ↦ (a 1 / a 0) ^ (2 ^ k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha0_pos).mpr hlt)).comp hpow2
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hgrow (M / a 0 + 1)).exists
    linarith [hbd_all k]

private theorem cochain_coercive_of_alpha (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {α : ℝ} (hα : 0 < α) (ω : CartanCochain q ρ) (hω : IsSmoothCochain μ ρ ω)
    (hmat : α * (∑ k : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          ‖lieDeriv ρ (symBasis 𝕜 N k).val (symBasis 𝕜 N k).tr
            (ω.toAlt (symBasis 𝕜 N ∘ J))‖ ^ 2) ≤
      ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (casimirOp ρ (ω.toAlt (symBasis 𝕜 N ∘ J))) (ω.toAlt (symBasis 𝕜 N ∘ J))) :
    let b := symBasis 𝕜 N
    let cK : ℝ := 3600 * (2 * (3 * Real.log 4) ^ 2 + 1)
    (α / (2 * cK + 1)) * (‖ω‖ ^ 2 + ((q.factorial : ℝ)⁻¹) *
      ∑ k : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          ‖lieDeriv ρ (b k).val (b k).tr (ω.toAlt (b ∘ J))‖ ^ 2) ≤
    ‖cartanDeriv ρ ω (isSmoothCochain_isDiff μ hunit hsc hω)‖ ^ 2 +
      cartanCoderivNormSq ω (isSmoothCochain_isDiff μ hunit hsc hω) := by
  intro b cK
  have hcK_pos : 0 < cK := by dsimp only [cK]; positivity
  set E : ℝ := ‖cartanDeriv ρ ω (isSmoothCochain_isDiff μ hunit hsc hω)‖ ^ 2 +
    cartanCoderivNormSq ω (isSmoothCochain_isDiff μ hunit hsc hω)
  set Gp : ℝ := ((q.factorial : ℝ)⁻¹) *
    ∑ k, ∑ J, ‖lieDeriv ρ (b k).val (b k).tr (ω.toAlt (b ∘ J))‖ ^ 2
  set Gk : ℝ := ((q.factorial : ℝ)⁻¹) * ∑ J, ∑ s,
    ‖lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr (ω.toAlt (b ∘ J))‖ ^ 2
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hE_eq : E = Gp - Gk := by
    dsimp only [E, Gp, Gk]
    rw [kuga_energy_eq μ hunit hsc ω hω, ← mul_sub]; congr 1
    simp_rw [fun J ↦ casimir_inner μ hunit hsc (hω (symBasis 𝕜 N ∘ J)) (hω (symBasis 𝕜 N ∘ J)),
      real_inner_self_eq_norm_sq, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_comm
  have hGp_le : α * Gp ≤ E := by
    rw [show E = (q.factorial : ℝ)⁻¹ * ∑ J, inner ℝ (casimirOp ρ (ω.toAlt (b ∘ J)))
      (ω.toAlt (b ∘ J)) from kuga_energy_eq μ hunit hsc ω hω]
    have hmul := mul_le_mul_of_nonneg_left hmat (inv_nonneg.mpr hfac.le)
    linarith [show α * Gp = (q.factorial : ℝ)⁻¹ * (α * ∑ k, ∑ J,
      ‖lieDeriv ρ (b k).val (b k).tr (ω.toAlt (b ∘ J))‖ ^ 2) by dsimp only [Gp]; ring]
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    cases q with
    | zero => simp only [cartanCoderivNormSq_zero, add_zero]; positivity
    | succ _ => simp only [cartanCoderivNormSq_succ]; positivity
  have hGk_le : Gk ≤ Gp := by linarith [hE_eq, hE_nn]
  have hgap : ‖ω‖ ^ 2 ≤ cK * (Gp + Gk) := by
    rw [CartanCochain.norm_sq_eq]
    have hsum := Finset.sum_le_sum fun J (_ : J ∈ Finset.univ) ↦
      lie_gap_bound hN hunit hsc hinv (garding_isDiffVec μ hunit hsc (hω (b ∘ J)))
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hfac.le)
    dsimp only [Gp, Gk, cK]; rw [Finset.sum_comm] at hmul; linarith
  have htot : ‖ω‖ ^ 2 + Gp ≤ (2 * cK + 1) * Gp := by nlinarith [hgap, hGk_le]
  have hfinal : (α / (2 * cK + 1)) * (‖ω‖ ^ 2 + Gp) ≤ α * Gp := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2 * cK + 1)]
    nlinarith [htot, hα]
  exact hfinal.trans hGp_le

end MollifierAndCoercivity

/-- Coercive Matsushima–Kazhdan energy lower bound on Gårding smooth cochains for `SL(N, ℝ)`
(`3 ≤ N`, `4 * q < N + 2`) (`\label{thm:br-mcg-coercive}`). -/
theorem cochain_coercive_real {N q : ℕ} (hN : 3 ≤ N) (hq : 4 * q < N + 2)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℝ) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    (ω : CartanCochain q ρ) (hω : IsSmoothCochain μ ρ ω) :
    let b := symBasis ℝ N
    let cK : ℝ := 3600 * (2 * (3 * Real.log 4) ^ 2 + 1)
    let α : ℝ := ((N : ℝ) + 2 - 4 * (q : ℝ)) / ((N : ℝ) + 2)
    (α / (2 * cK + 1)) * (‖ω‖ ^ 2 + ((q.factorial : ℝ)⁻¹) *
      ∑ k : Fin (Module.finrank ℝ (SymLie ℝ N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie ℝ N)),
          ‖lieDeriv ρ (b k).val (b k).tr (ω.toAlt (b ∘ J))‖ ^ 2) ≤
    ‖cartanDeriv ρ ω (isSmoothCochain_isDiff μ hunit hsc hω)‖ ^ 2 +
      cartanCoderivNormSq ω (isSmoothCochain_isDiff μ hunit hsc hω) := by
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hqR : (4 * q : ℝ) < (N : ℝ) + 2 := by exact_mod_cast hq
  refine cochain_coercive_of_alpha hN μ hunit hsc hinv (div_pos (by linarith) hN2) ω hω ?_
  have hmat := matsushima_casimir_real (by omega : 1 ≤ N) μ hunit hsc ω hω
  have hdiv := div_le_div_of_nonneg_right hmat (show (0 : ℝ) ≤ ((N : ℝ) + 2) / 2 by positivity)
  have hL : ((((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) *
      ∑ k, ∑ J, ‖lieDeriv ρ (symBasis ℝ N k).val (symBasis ℝ N k).tr
        (ω.toAlt (symBasis ℝ N ∘ J))‖ ^ 2) / (((N : ℝ) + 2) / 2) =
      (((N : ℝ) + 2 - 4 * (q : ℝ)) / ((N : ℝ) + 2)) *
      ∑ k, ∑ J, ‖lieDeriv ρ (symBasis ℝ N k).val (symBasis ℝ N k).tr
        (ω.toAlt (symBasis ℝ N ∘ J))‖ ^ 2 := by field_simp [hN2.ne']
  have hR : ((((N : ℝ) + 2) / 2) *
      ∑ J, inner ℝ (casimirOp ρ (ω.toAlt (symBasis ℝ N ∘ J))) (ω.toAlt (symBasis ℝ N ∘ J))) /
      (((N : ℝ) + 2) / 2) =
      ∑ J, inner ℝ (casimirOp ρ (ω.toAlt (symBasis ℝ N ∘ J))) (ω.toAlt (symBasis ℝ N ∘ J)) := by
    field_simp [hN2.ne']
  linarith

/-- Coercive Matsushima–Kazhdan energy lower bound on Gårding smooth cochains for `SL(N, ℂ)`
(`3 ≤ N`, `2 * q < N`) (`\label{thm:br-mcg-coercive}`). -/
theorem cochain_coercive_complex {N q : ℕ} (hN : 3 ≤ N) (hq : 2 * q < N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) ℂ) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    (ω : CartanCochain q ρ) (hω : IsSmoothCochain μ ρ ω) :
    let b := symBasis ℂ N
    let cK : ℝ := 3600 * (2 * (3 * Real.log 4) ^ 2 + 1)
    let α : ℝ := ((N : ℝ) - 2 * (q : ℝ)) / (N : ℝ)
    (α / (2 * cK + 1)) * (‖ω‖ ^ 2 + ((q.factorial : ℝ)⁻¹) *
      ∑ k : Fin (Module.finrank ℝ (SymLie ℂ N)),
        ∑ J : Fin q → Fin (Module.finrank ℝ (SymLie ℂ N)),
          ‖lieDeriv ρ (b k).val (b k).tr (ω.toAlt (b ∘ J))‖ ^ 2) ≤
    ‖cartanDeriv ρ ω (isSmoothCochain_isDiff μ hunit hsc hω)‖ ^ 2 +
      cartanCoderivNormSq ω (isSmoothCochain_isDiff μ hunit hsc hω) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  have hqR : (2 * q : ℝ) < (N : ℝ) := by exact_mod_cast hq
  refine cochain_coercive_of_alpha hN μ hunit hsc hinv (div_pos (by linarith) hN0) ω hω ?_
  have hmat := matsushima_casimir_complex (by omega : 1 ≤ N) μ hunit hsc ω hω
  have hdiv := div_le_div_of_nonneg_right hmat hN0.le
  have hL : (((N : ℝ) - 2 * (q : ℝ)) *
      ∑ k, ∑ J, ‖lieDeriv ρ (symBasis ℂ N k).val (symBasis ℂ N k).tr
        (ω.toAlt (symBasis ℂ N ∘ J))‖ ^ 2) / (N : ℝ) =
      (((N : ℝ) - 2 * (q : ℝ)) / (N : ℝ)) *
      ∑ k, ∑ J, ‖lieDeriv ρ (symBasis ℂ N k).val (symBasis ℂ N k).tr
        (ω.toAlt (symBasis ℂ N ∘ J))‖ ^ 2 := by field_simp [hN0.ne']
  have hR : ((N : ℝ) *
      ∑ J, inner ℝ (casimirOp ρ (ω.toAlt (symBasis ℂ N ∘ J))) (ω.toAlt (symBasis ℂ N ∘ J))) /
      (N : ℝ) =
      ∑ J, inner ℝ (casimirOp ρ (ω.toAlt (symBasis ℂ N ∘ J))) (ω.toAlt (symBasis ℂ N ∘ J)) := by
    field_simp [hN0.ne']
  linarith

end PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaCasimirGap

end
