module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoMacroDual

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Torus Integration by Parts, Macroscopic $C^2$ Regularity, and Korn Inequality

1. Pure-torus smoothness, integration by parts (`integral_torusOnlyDeriv_eq_zero`,
   `integral_torusOnlyDeriv_mul_eq_neg`), and second-derivative symmetry (`torusOnlyDeriv_comm`)
   for `torusOnlyDeriv`.
2. `HasPhaseBoundedDerivs.torusDeriv_one` and $C^2$ torus regularity `macroPairing_contDiff_two`.
3. Trace-free torus Korn inequality `torus_korn_inequality` for $d \ge 2$, macroscopic Poincaré
   inequalities, and microscopic transport residual bounds.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

section TorusIntegrationByParts

private lemma isPhaseSmooth_of_torus {d : ℕ} {k : WithTop ℕ∞}
    {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ k
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u))) :
    IsPhaseSmooth d k (fun x (_ : EuclideanSpace ℝ (Fin d)) ↦ φ x) :=
  fun x₀ ↦ (hφ x₀).comp contDiff_fst

lemma continuous_of_torus {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ (0 : ℕ)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u))) :
    Continuous φ :=
  (isPhaseSmooth_of_torus hφ).continuous.comp
    (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))

lemma torusOnlyDeriv_smooth {d k : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ (k + 1 : ℕ)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)))
    (i : Fin d) :
    ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ k
      (fun u : EuclideanSpace ℝ (Fin d) ↦ torusOnlyDeriv i φ (x₀ + toUnitAddTorus u)) :=
  fun x₀ ↦
    ((isPhaseSmooth_of_torus hφ).torusDeriv_smooth i x₀).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d)))))

lemma integral_torusOnlyDeriv_eq_zero {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ 1
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)))
    (i : Fin d) :
    (∫ x : UnitAddTorus (Fin d), torusOnlyDeriv i φ x) = 0 := by
  let F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x v ↦ φ x * standardMaxwellian d v
  have hM_sm : IsPhaseSmooth d (1 : ℕ) (fun _ v ↦ standardMaxwellian d v) := fun _ ↦
    ((contDiff_standardMaxwellian d).of_le (by simp)).comp contDiff_snd
  have hF_sm : IsPhaseSmooth d (1 : ℕ) F :=
    (isPhaseSmooth_of_torus hφ).mul hM_sm
  have hM_deriv : torusDeriv i (fun _ v ↦ standardMaxwellian d v) = 0 := by
    ext x v; simp [torusDeriv_def]
  have hF_deriv : torusDeriv i F = fun x v ↦ torusOnlyDeriv i φ x * standardMaxwellian d v := by
    rw [torusDeriv_mul (isPhaseSmooth_of_torus hφ) hM_sm i, hM_deriv]
    ext x v
    simp only [Pi.zero_apply, mul_zero, add_zero]
    rfl
  have hφ'_cont : Continuous (torusOnlyDeriv i φ) :=
    continuous_of_torus (torusOnlyDeriv_smooth hφ i)
  have hφ'_int : Integrable (torusOnlyDeriv i φ) volume :=
    hφ'_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hM_int : Integrable (standardMaxwellian d) volume := integrable_standardMaxwellian d
  have hint_prod : Integrable (Function.uncurry (torusDeriv i F)) (volume.prod volume) := by
    rw [hF_deriv]
    exact hφ'_int.mul_prod hM_int
  have h0 := integral_torusDeriv_eq_zero hF_sm i hint_prod
  rw [hF_deriv] at h0
  dsimp only at h0
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_standardMaxwellian d, mul_one] at h0
  exact h0

lemma integral_torusOnlyDeriv_mul_eq_neg {d : ℕ} {φ ψ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ 1
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)))
    (hψ : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ 1
      (fun u : EuclideanSpace ℝ (Fin d) ↦ ψ (x₀ + toUnitAddTorus u)))
    (i : Fin d) :
    (∫ x : UnitAddTorus (Fin d), torusOnlyDeriv i φ x * ψ x) =
      - ∫ x : UnitAddTorus (Fin d), φ x * torusOnlyDeriv i ψ x := by
  have hprod : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ 1
      (fun u : EuclideanSpace ℝ (Fin d) ↦ (φ * ψ) (x₀ + toUnitAddTorus u)) :=
    fun x₀ ↦ (hφ x₀).mul (hψ x₀)
  have h0 := integral_torusOnlyDeriv_eq_zero hprod i
  have hleib : torusOnlyDeriv i (φ * ψ) =
      fun x ↦ torusOnlyDeriv i φ x * ψ x + φ x * torusOnlyDeriv i ψ x := by
    ext x
    have htd := congrFun (congrFun
      (torusDeriv_mul (isPhaseSmooth_of_torus hφ) (isPhaseSmooth_of_torus hψ) i) x) 0
    exact htd
  have hφ_cont : Continuous φ :=
    continuous_of_torus (fun x₀ ↦ (hφ x₀).of_le (by norm_num))
  have hψ_cont : Continuous ψ :=
    continuous_of_torus (fun x₀ ↦ (hψ x₀).of_le (by norm_num))
  have hφ'_cont : Continuous (torusOnlyDeriv i φ) :=
    continuous_of_torus (torusOnlyDeriv_smooth hφ i)
  have hψ'_cont : Continuous (torusOnlyDeriv i ψ) :=
    continuous_of_torus (torusOnlyDeriv_smooth hψ i)
  have h1_int : Integrable (fun x ↦ torusOnlyDeriv i φ x * ψ x) volume :=
    (hφ'_cont.mul hψ_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2_int : Integrable (fun x ↦ φ x * torusOnlyDeriv i ψ x) volume :=
    (hφ_cont.mul hψ'_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hleib, integral_add h1_int h2_int] at h0
  linarith

lemma torusOnlyDeriv_comm {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ (2 : ℕ)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)))
    (i j : Fin d) :
    torusOnlyDeriv i (torusOnlyDeriv j φ) = torusOnlyDeriv j (torusOnlyDeriv i φ) := by
  ext x
  exact congrFun (congrFun (torusDeriv_comm (isPhaseSmooth_of_torus hφ) i j) x) 0

end TorusIntegrationByParts

section MacroC2AndKorn

private lemma foldr_zero_korn {A : Type*} :
    ∀ (n : ℕ) (D : Fin n → A → A) (g : A),
      Fin.foldr n (fun k r ↦ (D k)^[(0 : Fin n → ℕ) k] r) g = g
  | 0, _, g => rfl
  | n + 1, D, g => by
    rw [Fin.foldr_succ, Pi.zero_apply, Function.iterate_zero, id_eq]
    exact foldr_zero_korn n (fun k ↦ D k.succ) g

private lemma foldr_single_one_korn {A : Type*} :
    ∀ (n : ℕ) (D : Fin n → A → A) (i : Fin n) (g : A),
      Fin.foldr n (fun k r ↦ (D k)^[(Pi.single i 1 : Fin n → ℕ) k] r) g = D i g
  | 0, _, i, _ => i.elim0
  | n + 1, D, i, g => by
    rw [Fin.foldr_succ]
    refine Fin.cases ?_ ?_ i
    · have h0 : Fin.foldr n
          (fun k r ↦ (D k.succ)^[(Pi.single (0 : Fin (n + 1)) 1 : Fin (n + 1) → ℕ) k.succ] r)
          g = g := by
        have h1 : ∀ {m : ℕ} (F : Fin m → A → A),
            (∀ k r, F k r = r) → Fin.foldr m F g = g := by
          intro m F hF
          induction m with
          | zero => rfl
          | succ p ihp =>
            rw [Fin.foldr_succ, hF 0 _, ihp (fun k ↦ F k.succ) (fun k ↦ hF k.succ)]
        exact h1 _ fun k r ↦ by simp [Fin.succ_ne_zero]
      rw [h0]; simp
    · intro i'
      have hz0 : (Pi.single i'.succ (1 : ℕ) : Fin (n + 1) → ℕ) 0 = 0 := by
        simp [(Fin.succ_ne_zero i').symm]
      rw [hz0, Function.iterate_zero, id_eq]
      have hsucc : (fun k : Fin n ↦ fun r : A ↦
            (D k.succ)^[(Pi.single i'.succ (1 : ℕ) : Fin (n + 1) → ℕ) k.succ] r) =
          fun k : Fin n ↦ fun r : A ↦
            (D k.succ)^[(Pi.single i' (1 : ℕ) : Fin n → ℕ) k] r := by
        ext k r; simp [Pi.single_apply, Fin.succ_inj]
      rw [hsucc]
      exact foldr_single_one_korn n (fun k ↦ D k.succ) i' g

private lemma foldr_single_two_korn {A : Type*} :
    ∀ (n : ℕ) (D : Fin n → A → A) (i : Fin n) (g : A),
      Fin.foldr n (fun k r ↦ (D k)^[(Pi.single i 2 : Fin n → ℕ) k] r) g = D i (D i g)
  | 0, _, i, _ => i.elim0
  | n + 1, D, i, g => by
    rw [Fin.foldr_succ]
    refine Fin.cases ?_ ?_ i
    · have h0 : Fin.foldr n
          (fun k r ↦ (D k.succ)^[(Pi.single (0 : Fin (n + 1)) 2 : Fin (n + 1) → ℕ) k.succ] r)
          g = g := by
        have h1 : ∀ {m : ℕ} (F : Fin m → A → A),
            (∀ k r, F k r = r) → Fin.foldr m F g = g := by
          intro m F hF
          induction m with
          | zero => rfl
          | succ p ihp =>
            rw [Fin.foldr_succ, hF 0 _, ihp (fun k ↦ F k.succ) (fun k ↦ hF k.succ)]
        exact h1 _ fun k r ↦ by simp [Fin.succ_ne_zero]
      rw [h0]
      simp [Function.iterate_succ_apply']
    · intro i'
      have hz0 : (Pi.single i'.succ (2 : ℕ) : Fin (n + 1) → ℕ) 0 = 0 := by
        simp [(Fin.succ_ne_zero i').symm]
      rw [hz0, Function.iterate_zero, id_eq]
      have hsucc : (fun k : Fin n ↦ fun r : A ↦
            (D k.succ)^[(Pi.single i'.succ (2 : ℕ) : Fin (n + 1) → ℕ) k.succ] r) =
          fun k : Fin n ↦ fun r : A ↦
            (D k.succ)^[(Pi.single i' (2 : ℕ) : Fin n → ℕ) k] r := by
        ext k r; simp [Pi.single_apply, Fin.succ_inj]
      rw [hsucc]
      exact foldr_single_two_korn n (fun k ↦ D k.succ) i' g

private lemma foldr_two_single_korn {A : Type*} :
    ∀ (n : ℕ) (D : Fin n → A → A) (a b : Fin n), a ≠ b → ∀ (g : A),
      Fin.foldr n (fun r f ↦ (D r)^[(Pi.single a 1 + Pi.single b 1 : Fin n → ℕ) r] f) g =
        if a < b then D a (D b g) else D b (D a g)
  | 0, _, a, _, _, _ => a.elim0
  | n + 1, D, a, b, hab, g => by
    rw [Fin.foldr_succ]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · exact absurd rfl hab
    · have hlt : (0 : Fin (n + 1)) < b'.succ := Fin.succ_pos b'
      have h0 : (Pi.single (0 : Fin (n + 1)) 1 + Pi.single b'.succ 1 : Fin (n + 1) → ℕ) 0 =
          1 := by
        simp [(Fin.succ_ne_zero b').symm]
      have htail : (fun k : Fin n ↦ fun f : A ↦
            (D k.succ)^[(Pi.single (0 : Fin (n + 1)) 1 +
              Pi.single b'.succ 1 : Fin (n + 1) → ℕ) k.succ] f) =
          fun k : Fin n ↦ fun f : A ↦
            (D k.succ)^[(Pi.single b' (1 : ℕ) : Fin n → ℕ) k] f := by
        ext k f; simp [Fin.succ_ne_zero, Fin.succ_inj, Pi.single_apply]
      simp only [hlt, ↓reduceIte]
      rw [h0, Function.iterate_one, htail,
        foldr_single_one_korn n (fun k ↦ D k.succ) b' g]
    · have hlt : ¬ (a'.succ < (0 : Fin (n + 1))) := Fin.not_lt_zero _
      have h0 : (Pi.single a'.succ 1 + Pi.single (0 : Fin (n + 1)) 1 : Fin (n + 1) → ℕ) 0 =
          1 := by
        simp [(Fin.succ_ne_zero a').symm]
      have htail : (fun k : Fin n ↦ fun f : A ↦
            (D k.succ)^[(Pi.single a'.succ 1 +
              Pi.single (0 : Fin (n + 1)) 1 : Fin (n + 1) → ℕ) k.succ] f) =
          fun k : Fin n ↦ fun f : A ↦
            (D k.succ)^[(Pi.single a' (1 : ℕ) : Fin n → ℕ) k] f := by
        ext k f; simp [Fin.succ_ne_zero, Fin.succ_inj, Pi.single_apply]
      simp only [hlt, ↓reduceIte]
      rw [h0, Function.iterate_one, htail,
        foldr_single_one_korn n (fun k ↦ D k.succ) a' g]
    · have hab'' : a' ≠ b' := fun h ↦ hab (congrArg Fin.succ h)
      have h0 : (Pi.single a'.succ 1 + Pi.single b'.succ 1 : Fin (n + 1) → ℕ) 0 = 0 := by
        simp [(Fin.succ_ne_zero a').symm, (Fin.succ_ne_zero b').symm]
      have htail : (fun k : Fin n ↦ fun f : A ↦
            (D k.succ)^[(Pi.single a'.succ 1 +
              Pi.single b'.succ 1 : Fin (n + 1) → ℕ) k.succ] f) =
          fun k : Fin n ↦ fun f : A ↦
            (D k.succ)^[(Pi.single a' 1 + Pi.single b' 1 : Fin n → ℕ) k] f := by
        ext k f; simp [Pi.single_apply, Fin.succ_inj]
      rw [h0, Function.iterate_zero, id_eq, htail,
        foldr_two_single_korn n (fun k ↦ D k.succ) a' b' hab'' g]
      simp only [Fin.succ_lt_succ_iff]

private lemma sum_eq_one_exists_single {d : ℕ} {α : Fin d → ℕ} (hsum : ∑ r, α r = 1) :
    ∃ j : Fin d, α = Pi.single j 1 := by
  have hne : ∃ j : Fin d, α j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ r : Fin d, α r = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
    omega
  obtain ⟨j, hj⟩ := hne
  have hle : α j ≤ ∑ r : Fin d, α r :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have haj : α j = 1 := by omega
  have hrest : ∑ r ∈ Finset.univ.erase j, α r = 0 := by
    have hadd := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
    omega
  have h0_other : ∀ r ≠ j, α r = 0 := fun r hr ↦
    (Finset.sum_eq_zero_iff.mp hrest) r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  refine ⟨j, ?_⟩
  ext r
  by_cases hr : r = j
  · subst hr; simp [haj]
  · simp [hr, h0_other r hr]

lemma HasPhaseBoundedDerivs.torusDeriv_one {d : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 2 H) (i : Fin d) :
    HasPhaseBoundedDerivs d 1 (torusDeriv i H) := by
  refine ⟨(hh.1.of_le (by norm_num)).torusDeriv_smooth i, fun α β hsum ↦ ?_⟩
  have hα_cases : ∑ r, α r = 0 ∨ ∑ r, α r = 1 := by omega
  rcases hα_cases with hα0 | hα1
  · have hα_eq : α = 0 := by
      ext r; exact (Finset.sum_eq_zero_iff.mp hα0) r (Finset.mem_univ r)
    subst hα_eq
    have hβ_cases : ∑ r, β r = 0 ∨ ∑ r, β r = 1 := by simp at hsum; omega
    rcases hβ_cases with hβ0 | hβ1
    · have hβ_eq : β = 0 := by
        ext r; exact (Finset.sum_eq_zero_iff.mp hβ0) r (Finset.mem_univ r)
      subst hβ_eq
      obtain ⟨C, hC, hbd⟩ := hh.2 (Pi.single i 1) 0 (by simp)
      refine ⟨C, hC, fun x v ↦ ?_⟩
      rw [phasePartialDeriv_zero_zero, ← phasePartialDeriv_single_left i H]
      exact hbd x v
    · obtain ⟨j, hβ_eq⟩ := sum_eq_one_exists_single hβ1
      subst hβ_eq
      obtain ⟨C, hC, hbd⟩ := hh.2 (Pi.single i 1) (Pi.single j 1) (by simp)
      refine ⟨C, hC, fun x v ↦ ?_⟩
      have hL : phasePartialDeriv 0 (Pi.single j 1) (torusDeriv i H) =
          torusDeriv i (velDeriv j H) := by
        rw [phasePartialDeriv_single_right, torusDeriv_velDeriv_comm hh.1 i j]
      have hR : phasePartialDeriv (Pi.single i 1) (Pi.single j 1) H =
          torusDeriv i (velDeriv j H) := by
        rw [phasePartialDeriv_eq_foldr, foldr_single_one_korn, foldr_single_one_korn]
      rw [hL, ← hR]
      exact hbd x v
  · have hβ_eq : β = 0 := by
      ext r; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ r, β r = 0)) r (Finset.mem_univ r)
    subst hβ_eq
    obtain ⟨j, hα_eq⟩ := sum_eq_one_exists_single hα1
    subst hα_eq
    obtain ⟨C, hC, hbd⟩ := hh.2 (Pi.single i 1 + Pi.single j 1) 0 (by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte]; norm_num)
    refine ⟨C, hC, fun x v ↦ ?_⟩
    have hL : phasePartialDeriv (Pi.single j 1) 0 (torusDeriv i H) =
        torusDeriv j (torusDeriv i H) := phasePartialDeriv_single_left j (torusDeriv i H)
    have hR : phasePartialDeriv (Pi.single i 1 + Pi.single j 1) 0 H =
        if i = j then torusDeriv i (torusDeriv i H)
        else if i < j then torusDeriv i (torusDeriv j H)
        else torusDeriv j (torusDeriv i H) := by
      rw [phasePartialDeriv_eq_foldr, foldr_zero_korn]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hadd : (Pi.single i 1 + Pi.single i 1 : Fin d → ℕ) = Pi.single i 2 := by
          ext r; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> rfl
        rw [hadd]
        exact foldr_single_two_korn d torusDeriv i H
      · simp only [hij, ↓reduceIte]
        exact foldr_two_single_korn d torusDeriv i j hij H
    rw [hL]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at hR; rw [← hR]; exact hbd x v
    · by_cases hlt : i < j
      · simp only [hij, hlt, ↓reduceIte] at hR
        rw [torusDeriv_comm hh.1 j i, ← hR]
        exact hbd x v
      · simp only [hij, hlt, ↓reduceIte] at hR
        rw [← hR]
        exact hbd x v

lemma macroPairing_contDiff_two {d : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 2 H)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume)
    (hζ_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ |ζ w|) volume) :
    ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ 2
      (fun u : EuclideanSpace ℝ (Fin d) ↦ macroPairing d H ζ (x₀ + toUnitAddTorus u)) := by
  intro x₀
  have hh1 : HasPhaseBoundedDerivs d 1 H := hh.of_le (by norm_num)
  have h1 := (macroPairing_contDiff_one hh1 hζ_meas hζ_int).1 x₀
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨h1.differentiable one_ne_zero, by simp, ?_⟩
  have hfd : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
        macroPairing d H ζ (x₀ + toUnitAddTorus u)) =
      fun u ↦ ∑ k : Fin d,
        (macroPairing d (torusDeriv k H) ζ (x₀ + toUnitAddTorus u)) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
    ext u du
    have hcd1 : ∀ k : Fin d, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦
        macroPairing d (torusDeriv k H) ζ (x₀ + toUnitAddTorus y)) := fun k ↦
      (macroPairing_contDiff_one (hh.torusDeriv_one k) hζ_meas hζ_int).1 x₀
    have heq_f : ∀ y, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
          macroPairing d H ζ (x₀ + toUnitAddTorus z)) y du =
        ∑ k : Fin d, (du k) *
          torusOnlyDeriv k (macroPairing d H ζ) (x₀ + toUnitAddTorus y) := fun y ↦ by
      have hfd_y := (h1.differentiable one_ne_zero y).hasFDerivAt
      have hdu : du = ∑ k : Fin d, du k • EuclideanSpace.single k (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hdu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      have hs0 : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single k 1) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add y
      have hfd_y' : HasFDerivAt (fun z ↦ macroPairing d H ζ (x₀ + toUnitAddTorus z))
          (fderiv ℝ (fun z ↦ macroPairing d H ζ (x₀ + toUnitAddTorus z)) y)
          (y + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by simpa using hfd_y
      have hc := hfd_y'.comp_hasDerivAt 0 hs0
      have heq_s : (fun s : ℝ ↦
            macroPairing d H ζ (x₀ + toUnitAddTorus (y + s • EuclideanSpace.single k 1))) =
          fun s ↦ macroPairing d H ζ
            ((x₀ + toUnitAddTorus y) + toUnitAddTorus (s • EuclideanSpace.single k 1)) := by
        ext s; rw [toUnitAddTorus_add, add_assoc]
      dsimp only [Function.comp_def] at hc
      rw [heq_s] at hc
      exact hc.deriv.symm
    rw [heq_f u]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, PiLp.proj_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(macroPairing_contDiff_one hh1 hζ_meas hζ_int).2 k (x₀ + toUnitAddTorus u)]
    ring
  rw [hfd]
  have hterm : ∀ k : Fin d, ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin d) ↦
      (macroPairing d (torusDeriv k H) ζ (x₀ + toUnitAddTorus u)) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := fun k ↦
    ((macroPairing_contDiff_one (hh.torusDeriv_one k) hζ_meas hζ_int).1 x₀).smul contDiff_const
  suffices hsum : ∀ s : Finset (Fin d), ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin d) ↦
      ∑ k ∈ s, (macroPairing d (torusDeriv k H) ζ (x₀ + toUnitAddTorus u)) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) from
    hsum Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih

lemma torus_korn_inequality {d : ℕ} (hd : 2 ≤ d)
    {b : Fin d → UnitAddTorus (Fin d) → ℝ}
    (hb : ∀ i x₀, ContDiff ℝ (2 : ℕ)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ b i (x₀ + toUnitAddTorus u))) :
    2 * ∑ i : Fin d, ∑ j : Fin d,
        ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (b j) x) ^ 2 ≤
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x : UnitAddTorus (Fin d),
          (torusOnlyDeriv i (b j) x + torusOnlyDeriv j (b i) x -
            (if i = j then
              (2 / (d : ℝ)) * ∑ k : Fin d, torusOnlyDeriv k (b k) x else 0)) ^ 2 := by
  let A : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ := fun i j x ↦ torusOnlyDeriv i (b j) x
  let divB : UnitAddTorus (Fin d) → ℝ := fun x ↦ ∑ k : Fin d, A k k x
  have hb1 : ∀ i x₀, ContDiff ℝ 1
      (fun u : EuclideanSpace ℝ (Fin d) ↦ b i (x₀ + toUnitAddTorus u)) :=
    fun i x₀ ↦ (hb i x₀).of_le (by norm_num)
  have hA_sm : ∀ i j x₀, ContDiff ℝ 1
      (fun u : EuclideanSpace ℝ (Fin d) ↦ A i j (x₀ + toUnitAddTorus u)) :=
    fun i j ↦ torusOnlyDeriv_smooth (hb j) i
  have hA_cont : ∀ i j, Continuous (A i j) := fun i j ↦
    continuous_of_torus (fun x₀ ↦ (hA_sm i j x₀).of_le (by norm_num))
  have hdiv_cont : Continuous divB := by
    suffices h : ∀ s : Finset (Fin d), Continuous (fun x ↦ ∑ k ∈ s, A k k x) from
      h Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hA_cont a a).add ih
  have hcross : ∀ i j : Fin d,
      (∫ x : UnitAddTorus (Fin d), A i j x * A j i x) =
        ∫ x : UnitAddTorus (Fin d), A j j x * A i i x := fun i j ↦ by
    have h1 := integral_torusOnlyDeriv_mul_eq_neg (hb1 j) (hA_sm j i) i
    have hcomm : torusOnlyDeriv i (torusOnlyDeriv j (b i)) =
        torusOnlyDeriv j (torusOnlyDeriv i (b i)) := torusOnlyDeriv_comm (hb i) i j
    have h2 := integral_torusOnlyDeriv_mul_eq_neg (hb1 j) (hA_sm i i) j
    change (∫ x, torusOnlyDeriv i (b j) x * A j i x) =
      ∫ x, torusOnlyDeriv j (b j) x * A i i x
    rw [h1]
    change -(∫ x, b j x * torusOnlyDeriv i (torusOnlyDeriv j (b i)) x) = _
    rw [hcomm, h2]
  have hpt : ∀ x : UnitAddTorus (Fin d),
      (∑ i : Fin d, ∑ j : Fin d,
        (A i j x + A j i x - (if i = j then (2 / (d : ℝ)) * divB x else 0)) ^ 2) =
      2 * (∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2) +
        2 * (∑ i : Fin d, ∑ j : Fin d, A i j x * A j i x) -
        (4 / (d : ℝ)) * (divB x) ^ 2 := fun x ↦ by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : ∀ i j : Fin d,
        (A i j x + A j i x - (if i = j then (2 / (d : ℝ)) * divB x else 0)) ^ 2 =
          (A i j x) ^ 2 + (A j i x) ^ 2 + 2 * (A i j x * A j i x) -
            (if i = j then (8 / (d : ℝ)) * (A i i x * divB x) else 0) +
            (if i = j then (4 / (d : ℝ) ^ 2) * (divB x) ^ 2 else 0) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, ↓reduceIte]; ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hswap : (∑ i : Fin d, ∑ j : Fin d, (A j i x) ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2 := Finset.sum_comm
    have hdiag1 : (∑ i : Fin d, ∑ j : Fin d,
          if i = j then (8 / (d : ℝ)) * (A i i x * divB x) else 0) =
        (8 / (d : ℝ)) * (divB x) ^ 2 := by
      have hinner : ∀ i : Fin d, (∑ j : Fin d,
            if i = j then (8 / (d : ℝ)) * (A i i x * divB x) else 0) =
          (8 / (d : ℝ)) * (A i i x * divB x) := fun i ↦ by
        have : ∀ j, (if i = j then (8 / (d : ℝ)) * (A i i x * divB x) else 0) =
            if j = i then (8 / (d : ℝ)) * (A i i x * divB x) else 0 := fun j ↦ by
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ]; simp
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
      change (8 / (d : ℝ)) * (divB x * divB x) = _
      ring
    have hdiag2 : (∑ i : Fin d, ∑ j : Fin d,
          if i = j then (4 / (d : ℝ) ^ 2) * (divB x) ^ 2 else 0) =
        (4 / (d : ℝ)) * (divB x) ^ 2 := by
      have hinner : ∀ i : Fin d, (∑ j : Fin d,
            if i = j then (4 / (d : ℝ) ^ 2) * (divB x) ^ 2 else 0) =
          (4 / (d : ℝ) ^ 2) * (divB x) ^ 2 := fun i ↦ by
        have : ∀ j, (if i = j then (4 / (d : ℝ) ^ 2) * (divB x) ^ 2 else 0) =
            if j = i then (4 / (d : ℝ) ^ 2) * (divB x) ^ 2 else 0 := fun j ↦ by
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ]; simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_ne]
    have h2_sum : (∑ i : Fin d, ∑ j : Fin d, 2 * (A i j x * A j i x)) =
        2 * ∑ i : Fin d, ∑ j : Fin d, A i j x * A j i x := by
      simp only [← Finset.mul_sum]
    rw [hswap, hdiag1, hdiag2, h2_sum]
    ring
  have hint_sq : ∀ i j : Fin d, Integrable (fun x ↦ (A i j x) ^ 2) volume := fun i j ↦
    ((hA_cont i j).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_cr : ∀ i j : Fin d, Integrable (fun x ↦ A i j x * A j i x) volume := fun i j ↦
    ((hA_cont i j).mul (hA_cont j i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_d : Integrable (fun x ↦ (divB x) ^ 2) volume :=
    (hdiv_cont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_term : ∀ i j : Fin d, Integrable (fun x ↦
      (A i j x + A j i x - (if i = j then (2 / (d : ℝ)) * divB x else 0)) ^ 2) volume := by
    intro i j
    have hdiv_term : Continuous (fun x ↦ if i = j then (2 / (d : ℝ)) * divB x else 0) := by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact continuous_const.mul hdiv_cont
      · simp only [hij, ↓reduceIte]; exact continuous_const
    exact ((((hA_cont i j).add (hA_cont j i)).sub hdiv_term).pow 2
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrhs : (∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
        (A i j x + A j i x - (if i = j then (2 / (d : ℝ)) * divB x else 0)) ^ 2) =
      2 * (∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d), (A i j x) ^ 2) +
        (2 - 4 / (d : ℝ)) * ∫ x : UnitAddTorus (Fin d), (divB x) ^ 2 := by
    have h1 : (∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
          (A i j x + A j i x - (if i = j then (2 / (d : ℝ)) * divB x else 0)) ^ 2) =
        ∫ x : UnitAddTorus (Fin d), ∑ i : Fin d, ∑ j : Fin d,
          (A i j x + A j i x - (if i = j then (2 / (d : ℝ)) * divB x else 0)) ^ 2 := by
      have h1_in : ∀ i : Fin d, (∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
            (A i j x + A j i x - (if i = j then (2 / (d : ℝ)) * divB x else 0)) ^ 2) =
          ∫ x : UnitAddTorus (Fin d), ∑ j : Fin d,
            (A i j x + A j i x - (if i = j then (2 / (d : ℝ)) * divB x else 0)) ^ 2 := fun i ↦
        (integral_finset_sum_macro Finset.univ fun j _ ↦ hint_term i j).symm
      simp_rw [h1_in]
      exact (integral_finset_sum_macro Finset.univ fun i _ ↦
        integrable_finset_sum_macro Finset.univ fun j _ ↦ hint_term i j).symm
    rw [h1]
    simp_rw [hpt]
    have hI1 : Integrable (fun x ↦ 2 * ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2) volume :=
      (integrable_finset_sum_macro Finset.univ fun i _ ↦
        integrable_finset_sum_macro Finset.univ fun j _ ↦ hint_sq i j).const_mul 2
    have hI2 : Integrable (fun x ↦ 2 * ∑ i : Fin d, ∑ j : Fin d, A i j x * A j i x) volume :=
      (integrable_finset_sum_macro Finset.univ fun i _ ↦
        integrable_finset_sum_macro Finset.univ fun j _ ↦ hint_cr i j).const_mul 2
    have hI3 : Integrable (fun x ↦ (4 / (d : ℝ)) * (divB x) ^ 2) volume := hint_d.const_mul _
    have hI12 : Integrable (fun x ↦ 2 * ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2 +
        2 * ∑ i : Fin d, ∑ j : Fin d, A i j x * A j i x) volume := hI1.add hI2
    change (∫ x : UnitAddTorus (Fin d),
        (2 * ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2 +
          2 * ∑ i : Fin d, ∑ j : Fin d, A i j x * A j i x) -
        (4 / (d : ℝ)) * (divB x) ^ 2) = _
    rw [integral_sub hI12 hI3, integral_add hI1 hI2, integral_const_mul,
      integral_const_mul, integral_const_mul]
    have hsq_eq : (∫ x : UnitAddTorus (Fin d), ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d), (A i j x) ^ 2 := by
      rw [integral_finset_sum_macro Finset.univ fun i _ ↦
        integrable_finset_sum_macro Finset.univ fun j _ ↦ hint_sq i j]
      refine Finset.sum_congr rfl fun i _ ↦
        integral_finset_sum_macro Finset.univ fun j _ ↦ hint_sq i j
    have hcr_eq : (∫ x : UnitAddTorus (Fin d), ∑ i : Fin d, ∑ j : Fin d, A i j x * A j i x) =
        ∫ x : UnitAddTorus (Fin d), (divB x) ^ 2 := by
      rw [integral_finset_sum_macro Finset.univ fun i _ ↦
        integrable_finset_sum_macro Finset.univ fun j _ ↦ hint_cr i j]
      have hcr1 : (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), ∑ j : Fin d, A i j x * A j i x) =
          ∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d), A j j x * A i i x :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_finset_sum_macro Finset.univ fun j _ ↦ hint_cr i j]
          exact Finset.sum_congr rfl fun j _ ↦ hcross i j
      change (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), ∑ j : Fin d, A i j x * A j i x) = _
      rw [hcr1]
      have hdiv_sq : (fun x ↦ (divB x) ^ 2) =
          fun x ↦ ∑ i : Fin d, ∑ j : Fin d, A j j x * A i i x := by
        ext x
        dsimp only [divB]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiv_sq]
      have hsum_i :
          (∫ x : UnitAddTorus (Fin d), ∑ i : Fin d, ∑ j : Fin d, A j j x * A i i x) =
            ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), ∑ j : Fin d, A j j x * A i i x :=
        integral_finset_sum_macro (f := fun i x ↦ ∑ j : Fin d, A j j x * A i i x)
          Finset.univ fun i _ ↦
            integrable_finset_sum_macro (f := fun j x ↦ A j j x * A i i x) Finset.univ
              fun j _ ↦
                ((hA_cont j j).mul (hA_cont i i)).integrable_of_hasCompactSupport
                  (.of_compactSpace _)
      rw [hsum_i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (integral_finset_sum_macro (f := fun j x ↦ A j j x * A i i x) Finset.univ
        fun j _ ↦
          ((hA_cont j j).mul (hA_cont i i)).integrable_of_hasCompactSupport
            (.of_compactSpace _)).symm
    rw [hsq_eq, hcr_eq]
    ring
  rw [hrhs]
  have hcoeff : 0 ≤ 2 - 4 / (d : ℝ) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
    have hdiv : 4 / (d : ℝ) ≤ 2 := by rw [div_le_iff₀ hdpos]; linarith
    linarith
  have hint_nn : 0 ≤ ∫ x : UnitAddTorus (Fin d), (divB x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith [mul_nonneg hcoeff hint_nn]

end MacroC2AndKorn

section ZeroMeanMoments

lemma integrable_phase_mul_guoBasis {d : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 0 h) (j : Fin (d + 2)) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h q.1 q.2 * guoBasis d j q.2) (volume.prod volume) := by
  obtain ⟨C0, hC0_nn, hC0⟩ := hh.2 0 0 (by simp)
  obtain ⟨Cj, _, hbj⟩ := guoBasis_abs_le_qM d j
  have hm : AEStronglyMeasurable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h q.1 q.2 * guoBasis d j q.2) (volume.prod volume) :=
    (hh.1.continuous.aestronglyMeasurable).mul
      ((measurable_guoBasis d j).aestronglyMeasurable.comp_measurable measurable_snd)
  have hbase : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (C0 * Cj) * qM d q.2) (volume.prod volume) :=
    (integrable_const (C0 * Cj)).mul_prod
      (by simpa only [Real.rpow_zero, one_mul] using integrable_rpow_norm_qM d 0)
  refine hbase.mono' hm (.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h0 : |h q.1 q.2| ≤ C0 := by simpa [phasePartialDeriv_zero_zero] using hC0 q.1 q.2
  calc |h q.1 q.2| * |guoBasis d j q.2|
      ≤ C0 * (Cj * qM d q.2) := mul_le_mul h0 (hbj q.2) (abs_nonneg _) hC0_nn
    _ = (C0 * Cj) * qM d q.2 := by ring

private lemma integral_one_unitAddTorus (d : ℕ) :
    (∫ _x : UnitAddTorus (Fin d), (1 : ℝ)) = 1 := by
  rw [integral_const, measureReal_def, volume_pi, Measure.pi_univ]
  simp [AddCircle.volume_eq_smul_haarAddCircle]

lemma macroA_integral_eq_zero {d : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 0 h)
    (hint_F : Integrable (Function.uncurry (maxwellianPerturbation h)) (volume.prod volume))
    (hmass : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      maxwellianPerturbation h p.1 p.2) = 1) :
    (∫ x : UnitAddTorus (Fin d), macroA d h x) = 0 := by
  have hint_prod : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h q.1 q.2 * guoBasis d 0 q.2) (volume.prod volume) :=
    integrable_phase_mul_guoBasis hh 0
  have heq : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h p.1 p.2 * guoBasis d 0 p.2) =
      fun p ↦ maxwellianPerturbation h p.1 p.2 - standardMaxwellian d p.2 := by
    ext ⟨x, v⟩
    rw [maxwellianPerturbation_apply, guoBasis_zero]
    ring
  have hint_M : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      standardMaxwellian d p.2) (volume.prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod (integrable_standardMaxwellian d)).congr
      (.of_forall fun p ↦ one_mul (standardMaxwellian d p.2))
  have hint_M' : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      standardMaxwellian d p.2) = 1 := by
    have hprod := integral_prod_mul (μ := (volume : Measure (UnitAddTorus (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun _ ↦ (1 : ℝ)) (standardMaxwellian d)
    have h1 : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        standardMaxwellian d p.2) = fun p ↦ (1 : ℝ) * standardMaxwellian d p.2 := by
      ext; ring
    rw [Measure.volume_eq_prod, h1, hprod, integral_one_unitAddTorus d, one_mul,
      integral_standardMaxwellian d]
  have hint_F' : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      maxwellianPerturbation h p.1 p.2) (volume.prod volume) := hint_F
  have hzero : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      h p.1 p.2 * guoBasis d 0 p.2) = 0 := by
    rw [heq, Measure.volume_eq_prod, integral_sub hint_F' hint_M]
    simp_rw [← Measure.volume_eq_prod]
    rw [hmass, hint_M', sub_self]
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod] at hzero
  exact hzero

lemma macroB_integral_eq_zero {d : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 0 h)
    (hint_vF : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      maxwellianPerturbation h p.1 p.2 • p.2) (volume.prod volume))
    (hmom : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      maxwellianPerturbation h p.1 p.2 • p.2) = 0)
    (i : Fin d) :
    (∫ x : UnitAddTorus (Fin d), macroB d h i x) = 0 := by
  have hint_prod : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h q.1 q.2 * guoBasis d ⟨i.1 + 1, by omega⟩ q.2) (volume.prod volume) :=
    integrable_phase_mul_guoBasis hh ⟨i.1 + 1, by omega⟩
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hmom_i : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      maxwellianPerturbation h p.1 p.2 * p.2 i) = 0 := by
    have hcomp := proj.integral_comp_comm hint_vF
    rw [← Measure.volume_eq_prod, hmom, map_zero] at hcomp
    have hrew : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        proj (maxwellianPerturbation h p.1 p.2 • p.2)) =
        fun p ↦ maxwellianPerturbation h p.1 p.2 * p.2 i := by
      ext p; change (maxwellianPerturbation h p.1 p.2 • p.2) i = _; simp
    rw [hrew] at hcomp
    exact hcomp
  have hint_viF : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      maxwellianPerturbation h p.1 p.2 * p.2 i) (volume.prod volume) := by
    refine (proj.integrable_comp hint_vF).congr (.of_forall fun p ↦ ?_)
    change (maxwellianPerturbation h p.1 p.2 • p.2) i = _
    simp
  have hint_viM : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      standardMaxwellian d p.2 * p.2 i) (volume.prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod
      (integrable_poly_mul_standardMaxwellian 1 (C := 1)
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable fun v ↦ by
        have hv : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
        rw [pow_one, one_mul]
        nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)])).congr
      (.of_forall fun p ↦ by dsimp only; rw [one_mul, mul_comm])
  have hviM_zero : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      standardMaxwellian d p.2 * p.2 i) = 0 := by
    have hprod := integral_prod_mul (μ := (volume : Measure (UnitAddTorus (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun _ ↦ (1 : ℝ)) (fun v ↦ standardMaxwellian d v * v i)
    have h1 : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        standardMaxwellian d p.2 * p.2 i) =
        fun p ↦ (1 : ℝ) * (standardMaxwellian d p.2 * p.2 i) := by ext; ring
    rw [Measure.volume_eq_prod, h1, hprod, integral_one_unitAddTorus d, one_mul]
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ standardMaxwellian d v * v i) =
        fun v ↦ v i * standardMaxwellian d v := by ext v; ring
    rw [heq, integral_coord_standardMaxwellian]
  have heq : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h p.1 p.2 * guoBasis d ⟨i.1 + 1, by omega⟩ p.2) =
      fun p ↦ maxwellianPerturbation h p.1 p.2 * p.2 i -
        standardMaxwellian d p.2 * p.2 i := by
    ext ⟨x, v⟩
    rw [maxwellianPerturbation_apply, guoBasis_coord]
    ring
  have hzero : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      h p.1 p.2 * guoBasis d ⟨i.1 + 1, by omega⟩ p.2) = 0 := by
    rw [heq, Measure.volume_eq_prod, integral_sub hint_viF hint_viM]
    simp_rw [← Measure.volume_eq_prod]
    rw [hmom_i, hviM_zero, sub_self]
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod] at hzero
  exact hzero

lemma macroC_integral_eq_zero {d : ℕ} (_hd : 2 ≤ d)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 0 h)
    (hint_F : Integrable (Function.uncurry (maxwellianPerturbation h)) (volume.prod volume))
    (hmass : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      maxwellianPerturbation h p.1 p.2) = 1)
    (hint_eF : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * maxwellianPerturbation h p.1 p.2) (volume.prod volume))
    (henerg : (1 / 2 : ℝ) * (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p.2‖ ^ 2 * maxwellianPerturbation h p.1 p.2) = (d : ℝ) / 2) :
    (∫ x : UnitAddTorus (Fin d), macroC d h x) = 0 := by
  have hint_prod : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h q.1 q.2 * guoBasis d ⟨d + 1, by omega⟩ q.2) (volume.prod volume) :=
    integrable_phase_mul_guoBasis hh ⟨d + 1, by omega⟩
  have heq : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h p.1 p.2 * guoBasis d ⟨d + 1, by omega⟩ p.2) =
      fun p ↦ (Real.sqrt (2 * (d : ℝ)))⁻¹ *
        ((‖p.2‖ ^ 2 * maxwellianPerturbation h p.1 p.2 -
            (d : ℝ) * maxwellianPerturbation h p.1 p.2) -
          (‖p.2‖ ^ 2 * standardMaxwellian d p.2 -
            (d : ℝ) * standardMaxwellian d p.2)) := by
    ext ⟨x, v⟩
    rw [maxwellianPerturbation_apply, guoBasis_energy]
    ring
  have hint_eM_v : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ‖v‖ ^ 2 * standardMaxwellian d v) volume :=
    integrable_poly_mul_standardMaxwellian 1 (C := 1)
      (continuous_norm.measurable.pow_const 2) fun w ↦ by
      rw [abs_of_nonneg (sq_nonneg _), pow_one, one_mul]; linarith
  have hint_eM : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * standardMaxwellian d p.2) (volume.prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod hint_eM_v).congr
      (.of_forall fun p ↦ one_mul (‖p.2‖ ^ 2 * standardMaxwellian d p.2))
  have hint_M : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      standardMaxwellian d p.2) (volume.prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod (integrable_standardMaxwellian d)).congr
      (.of_forall fun p ↦ one_mul (standardMaxwellian d p.2))
  have heM_val : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p.2‖ ^ 2 * standardMaxwellian d p.2) = d := by
    have hprod := integral_prod_mul (μ := (volume : Measure (UnitAddTorus (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun _ ↦ (1 : ℝ)) (fun v ↦ ‖v‖ ^ 2 * standardMaxwellian d v)
    have h1 : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.2‖ ^ 2 * standardMaxwellian d p.2) =
        fun p ↦ (1 : ℝ) * (‖p.2‖ ^ 2 * standardMaxwellian d p.2) := by ext; ring
    rw [Measure.volume_eq_prod, h1, hprod, integral_one_unitAddTorus d, one_mul,
      integral_norm_sq_standardMaxwellian d]
  have hM_val : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      standardMaxwellian d p.2) = 1 := by
    have hprod := integral_prod_mul (μ := (volume : Measure (UnitAddTorus (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun _ ↦ (1 : ℝ)) (standardMaxwellian d)
    have h1 : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        standardMaxwellian d p.2) = fun p ↦ (1 : ℝ) * standardMaxwellian d p.2 := by ext; ring
    rw [Measure.volume_eq_prod, h1, hprod, integral_one_unitAddTorus d, one_mul,
      integral_standardMaxwellian d]
  have hint_F' : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      maxwellianPerturbation h p.1 p.2) (volume.prod volume) := hint_F
  have hint_diff1 : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * maxwellianPerturbation h p.1 p.2 -
        (d : ℝ) * maxwellianPerturbation h p.1 p.2) (volume.prod volume) :=
    hint_eF.sub (hint_F'.const_mul _)
  have hint_diff2 : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2 * standardMaxwellian d p.2 -
        (d : ℝ) * standardMaxwellian d p.2) (volume.prod volume) :=
    hint_eM.sub (hint_M.const_mul _)
  have hzero : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      h p.1 p.2 * guoBasis d ⟨d + 1, by omega⟩ p.2) = 0 := by
    rw [heq, Measure.volume_eq_prod]
    rw [integral_const_mul, integral_sub hint_diff1 hint_diff2,
      integral_sub hint_eF (hint_F'.const_mul _), integral_sub hint_eM (hint_M.const_mul _),
      integral_const_mul, integral_const_mul]
    simp_rw [← Measure.volume_eq_prod]
    have hF_en : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.2‖ ^ 2 * maxwellianPerturbation h p.1 p.2) = d := by linarith
    rw [hF_en, hmass, heM_val, hM_val]
    ring
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod] at hzero
  exact hzero

lemma conserved_moments_zero_of_isVillaniGuoInitialPerturbation {d N : ℕ} (hd : 2 ≤ d)
    {δN : ℝ} {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₀ : IsVillaniGuoInitialPerturbation N δN h₀) :
    (∫ x : UnitAddTorus (Fin d), macroA d h₀ x) = 0 ∧
      (∀ i : Fin d, (∫ x : UnitAddTorus (Fin d), macroB d h₀ i x) = 0) ∧
      (∫ x : UnitAddTorus (Fin d), macroC d h₀ x) = 0 := by
  have hh_sm : IsPhaseSmooth d (0 + (d + 3) : ℕ) h₀ := fun x₀ ↦
    (hh₀.2.1 x₀).of_le (WithTop.coe_le_coe.mpr le_top)
  have hh_bdd := HasPhaseBoundedDerivs.of_phaseSobolevENorm_lt_top (N := 0 + (d + 3))
    le_rfl hh_sm (hh₀.2.2.2.2.2.2.2.2.1 (0 + (d + 3)))
  refine ⟨macroA_integral_eq_zero hh_bdd hh₀.2.2.1 hh₀.2.2.2.1,
    fun i ↦ macroB_integral_eq_zero hh_bdd hh₀.2.2.2.2.1 hh₀.2.2.2.2.2.1 i,
    macroC_integral_eq_zero hd hh_bdd hh₀.2.2.1 hh₀.2.2.2.1 hh₀.2.2.2.2.2.2.1
      hh₀.2.2.2.2.2.2.2.1⟩

end ZeroMeanMoments

section MacroPoincareAndDiss

private lemma phasePartialDeriv_shift_torus {d : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : Fin d → ℕ} (hα : 1 ≤ ∑ i, α i) (hh : IsPhaseSmooth d (∑ i, α i : ℕ) H) :
    ∃ (j₀ : Fin d) (α' : Fin d → ℕ),
      ∑ i, α' i + 1 = ∑ i, α i ∧
      phasePartialDeriv α 0 H = torusDeriv j₀ (phasePartialDeriv α' 0 H) := by
  have hex : ∃ j₀ : Fin d, α j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos : 1 ≤ α j₀ := Nat.one_le_iff_ne_zero.mpr hj₀
  let α' : Fin d → ℕ := fun i ↦ if i = j₀ then α i - 1 else α i
  have hα_eq : α = α' + Pi.single j₀ 1 := by
    ext i
    simp only [Pi.add_apply, Pi.single_apply, α']
    split_ifs with hij
    · subst hij; omega
    · simp
  have hsum : ∑ i, α' i + 1 = ∑ i, α i := by
    have hs1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j₀)
    have hs2 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ j₀)
    have hrest : ∑ x ∈ Finset.univ.erase j₀, α' x = ∑ x ∈ Finset.univ.erase j₀, α x :=
      Finset.sum_congr rfl fun x hx ↦ by simp [α', (Finset.mem_erase.mp hx).1]
    have hj' : α' j₀ = α j₀ - 1 := by simp [α']
    omega
  refine ⟨j₀, α', hsum, ?_⟩
  rw [hα_eq]
  have hh' : IsPhaseSmooth d (∑ k, α' k + ∑ k, (0 : Fin d → ℕ) k + 1 : ℕ) H := by
    simpa only [Pi.zero_apply, Finset.sum_const_zero, add_zero, hsum] using hh
  exact phasePartialDeriv_add_single_left_sharp α' 0 j₀ hh'

/-- Sum of squared spatial gradients of the hydrodynamic moments `(a, b, c)` of `H`. -/
noncomputable def macroGradSq (d : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
    (torusOnlyDeriv i (macroA d H) x) ^ 2 +
      (∑ j : Fin d, (torusOnlyDeriv i (macroB d H j) x) ^ 2) +
      (torusOnlyDeriv i (macroC d H) x) ^ 2

lemma macroGradSq_def (d : ℕ) (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    macroGradSq d H = ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
      (torusOnlyDeriv i (macroA d H) x) ^ 2 +
        (∑ j : Fin d, (torusOnlyDeriv i (macroB d H j) x) ^ 2) +
        (torusOnlyDeriv i (macroC d H) x) ^ 2 := rfl

lemma macroGradSq_nonneg (d : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ macroGradSq d H := by
  refine Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ ?_
  exact add_nonneg (add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

lemma macroGradSq_eq_split {d : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d 1 H) :
    macroGradSq d H =
      (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d H) x) ^ 2) +
      (∑ i : Fin d, ∑ j : Fin d,
        ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d H j) x) ^ 2) +
      (∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d H) x) ^ 2) := by
  have hcA : ∀ i : Fin d,
      Integrable (fun x ↦ (torusOnlyDeriv i (macroA d H) x) ^ 2) volume := fun i ↦ by
    have hsm := (macroPairing_contDiff_one hh (measurable_guoBasis d 0).aestronglyMeasurable
      (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d 0
       integrable_abs_of_le_qM (measurable_guoBasis d 0).aestronglyMeasurable hbd)).1
    exact ((continuous_of_torus (torusOnlyDeriv_smooth hsm i)).pow 2
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcB : ∀ i j : Fin d,
      Integrable (fun x ↦ (torusOnlyDeriv i (macroB d H j) x) ^ 2) volume := fun i j ↦ by
    have hsm := (macroPairing_contDiff_one hh
      (measurable_guoBasis d ⟨j.1 + 1, by omega⟩).aestronglyMeasurable
      (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨j.1 + 1, by omega⟩
       integrable_abs_of_le_qM
         (measurable_guoBasis d ⟨j.1 + 1, by omega⟩).aestronglyMeasurable hbd)).1
    exact ((continuous_of_torus (torusOnlyDeriv_smooth hsm i)).pow 2
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcC : ∀ i : Fin d,
      Integrable (fun x ↦ (torusOnlyDeriv i (macroC d H) x) ^ 2) volume := fun i ↦ by
    have hsm := (macroPairing_contDiff_one hh
      (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable
      (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
       integrable_abs_of_le_qM
         (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable hbd)).1
    exact ((continuous_of_torus (torusOnlyDeriv_smooth hsm i)).pow 2
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [macroGradSq_def]
  have hterm : ∀ i : Fin d,
      (∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d H) x) ^ 2 +
        (∑ j : Fin d, (torusOnlyDeriv i (macroB d H j) x) ^ 2) +
        (torusOnlyDeriv i (macroC d H) x) ^ 2) =
      (∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d H) x) ^ 2) +
        (∑ j : Fin d, ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d H j) x) ^ 2) +
        (∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d H) x) ^ 2) := fun i ↦ by
    have hsumB : Integrable (fun x ↦ ∑ j : Fin d, (torusOnlyDeriv i (macroB d H j) x) ^ 2)
        volume := integrable_finset_sum_macro Finset.univ fun j _ ↦ hcB i j
    have h12 : Integrable (fun x ↦ (torusOnlyDeriv i (macroA d H) x) ^ 2 +
        ∑ j : Fin d, (torusOnlyDeriv i (macroB d H j) x) ^ 2) volume := (hcA i).add hsumB
    rw [integral_add h12 (hcC i), integral_add (hcA i) hsumB,
      integral_finset_sum_macro Finset.univ fun j _ ↦ hcB i j]
  simp_rw [hterm, Finset.sum_add_distrib]

private lemma continuous_macroPairing_of_bdd {d : ℕ}
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : HasPhaseBoundedDerivs d 0 G)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume)
    (hζ_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ |ζ w|) volume) :
    Continuous (macroPairing d G ζ) := by
  obtain ⟨C₀, _, hC₀⟩ := hG.2 0 0 (by simp)
  have hC₀' : ∀ x w, |G x w| ≤ C₀ := fun x w ↦ by
    simpa [phasePartialDeriv_zero_zero] using hC₀ x w
  refine continuous_of_dominated
    (F := fun (x : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) ↦ G x w * ζ w)
    (bound := fun w ↦ C₀ * |ζ w|) ?_ ?_ (hζ_int.const_mul C₀) ?_
  · intro x
    exact ((hG.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      hζ_meas
  · intro x
    refine Filter.Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC₀' x w) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    exact (hG.1.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const

private lemma continuous_guoBasis_korn (d : ℕ) (j : Fin (d + 2)) :
    Continuous (guoBasis d j) := by
  have hsqrtM : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d v)) :=
    (contDiff_standardMaxwellian d).continuous.sqrt
  by_cases hj0 : j.1 = 0
  · obtain rfl : j = 0 := Fin.ext hj0
    have heq : guoBasis d 0 = fun v ↦ Real.sqrt (standardMaxwellian d v) :=
      funext (guoBasis_zero d)
    rw [heq]
    exact hsqrtM
  · by_cases hjd : j.1 ≤ d
    · let i : Fin d := ⟨j.1 - 1, by omega⟩
      have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hj']
      have heq : guoBasis d ⟨i.1 + 1, by omega⟩ =
          fun v ↦ v i * Real.sqrt (standardMaxwellian d v) := funext (guoBasis_coord i)
      rw [heq]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).mul hsqrtM
    · have hj_lt := j.isLt
      have hj_eq : j.1 = d + 1 := by omega
      have hj' : j = ⟨d + 1, by omega⟩ := Fin.ext hj_eq
      rw [hj']
      have heq : guoBasis d ⟨d + 1, by omega⟩ = fun v ↦
          ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
            Real.sqrt (standardMaxwellian d v) := funext (guoBasis_energy d)
      rw [heq]
      exact (((continuous_norm.pow 2).sub continuous_const).div_const _).mul hsqrtM

private lemma sq_sum_le_card_mul_sum_sq_korn {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hcross : 2 * f a * ∑ i ∈ s, f i ≤
        (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
      rw [Finset.mul_sum]
      calc (∑ i ∈ s, 2 * f a * f i)
          ≤ ∑ i ∈ s, ((f a) ^ 2 + (f i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (f a - f i)]
        _ = (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith [sq_nonneg (f a), ih]

private lemma integrable_sq_guoMacroProj_of_bdd {d : ℕ}
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : HasPhaseBoundedDerivs d 0 G) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoMacroProj d (G q.1) q.2) ^ 2) (volume.prod volume) := by
  have hmc_cont : ∀ j : Fin (d + 2), Continuous (fun x ↦ macroCoord d j G x) := fun j ↦
    continuous_macroPairing_of_bdd hG (measurable_guoBasis d j).aestronglyMeasurable
      (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d j
       integrable_abs_of_le_qM (measurable_guoBasis d j).aestronglyMeasurable hbd)
  have hP_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoMacroProj d (G q.1) q.2) := by
    have hsum : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoMacroProj d (G q.1) q.2) =
        fun q ↦ ∑ j : Fin (d + 2), macroCoord d j G q.1 * guoBasis d j q.2 := rfl
    rw [hsum]
    have hsub : ∀ s : Finset (Fin (d + 2)),
        Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∑ j ∈ s, macroCoord d j G q.1 * guoBasis d j q.2) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (((hmc_cont a).comp continuous_fst).mul
          ((continuous_guoBasis_korn d a).comp continuous_snd)).add ih
    exact hsub Finset.univ
  have hterm_sq_int : ∀ j : Fin (d + 2),
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (macroCoord d j G q.1 * guoBasis d j q.2) ^ 2) (volume.prod volume) := fun j ↦ by
    obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn
      isCompact_univ (hmc_cont j).continuousOn
    obtain ⟨Cj, _, hbj⟩ := guoBasis_abs_le_qM d j
    have hbj_sq : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (guoBasis d j v) ^ 2) volume :=
      integrable_sq_of_le_qM (measurable_guoBasis d j).aestronglyMeasurable hbj
    have hmaj : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B ^ 2 * (guoBasis d j q.2) ^ 2) (volume.prod volume) :=
      (integrable_const (B ^ 2)).mul_prod hbj_sq
    refine hmaj.mono' (((((hmc_cont j).comp continuous_fst).mul
      ((continuous_guoBasis_korn d j).comp continuous_snd)).pow 2).aestronglyMeasurable)
      (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hq := hB q.1 (Set.mem_univ q.1)
    rw [Real.norm_eq_abs] at hq
    rw [← sq_abs (macroCoord d j G q.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hq 2
  have hmaj : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((d : ℝ) + 2) * ∑ j : Fin (d + 2),
        (macroCoord d j G q.1 * guoBasis d j q.2) ^ 2) (volume.prod volume) :=
    (integrable_finset_sum_macro Finset.univ fun j _ ↦ hterm_sq_int j).const_mul _
  refine hmaj.mono' ((hP_cont.pow 2).aestronglyMeasurable) (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hP_def : guoMacroProj d (G q.1) q.2 =
      ∑ j : Fin (d + 2), macroCoord d j G q.1 * guoBasis d j q.2 := rfl
  rw [hP_def]
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] using
    sq_sum_le_card_mul_sum_sq_korn Finset.univ
      (fun j : Fin (d + 2) ↦ macroCoord d j G q.1 * guoBasis d j q.2)

lemma phaseMacroNormSq_le_macroGrad {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseBoundedDerivs d (N + 1) H)
    (ha0 : (∫ x : UnitAddTorus (Fin d), macroA d H x) = 0)
    (hb0 : ∀ j : Fin d, (∫ x : UnitAddTorus (Fin d), macroB d H j x) = 0)
    (hc0 : (∫ x : UnitAddTorus (Fin d), macroC d H x) = 0) :
    phaseMacroNormSq d N H ≤
      ((torusMultiIndices d N).card : ℝ) * max 1 (4 * π ^ 2)⁻¹ *
        ∑ α ∈ torusMultiIndices d (N - 1), macroGradSq d (phasePartialDeriv α 0 H) := by
  have hsingle : ∀ α ∈ torusMultiIndices d N,
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoMacroProj d (phasePartialDeriv α 0 H q.1) q.2) ^ 2) ≤
      max 1 (4 * π ^ 2)⁻¹ *
        ∑ α' ∈ torusMultiIndices d (N - 1), macroGradSq d (phasePartialDeriv α' 0 H) := by
    intro α hα
    have hord : ∑ i, α i ≤ N := mem_torusMultiIndices.mp hα
    let Hα := phasePartialDeriv α 0 H
    have hHα_ord : 0 + (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤ N + 1 := by
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_add]; omega
    have hHα_bdd : HasPhaseBoundedDerivs d 0 Hα :=
      (hh.of_le hHα_ord).phasePartialDeriv_bdd α 0
    have hP_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoMacroProj d (Hα q.1) q.2) ^ 2) (volume.prod volume) :=
      integrable_sq_guoMacroProj_of_bdd hHα_bdd
    have hprod_eq :
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoMacroProj d (Hα q.1) q.2) ^ 2) =
        ∫ x : UnitAddTorus (Fin d),
          (macroA d Hα x) ^ 2 + (∑ j : Fin d, (macroB d Hα j x) ^ 2) +
            (macroC d Hα x) ^ 2 := by
      rw [Measure.volume_eq_prod, integral_prod _ hP_int]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact integral_guoMacroProj_sq_eq hd Hα x
    rw [hprod_eq]
    by_cases hsum0 : ∑ i, α i = 0
    · have hα_zero : α = 0 :=
        funext fun i ↦ Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
      subst hα_zero
      have hHα_eq : Hα = H := phasePartialDeriv_zero_zero H
      have hh1 : HasPhaseBoundedDerivs d 1 H := hh.of_le (by omega)
      have hcA : ∀ x₀, ContDiff ℝ 1
          (fun u : EuclideanSpace ℝ (Fin d) ↦ macroA d H (x₀ + toUnitAddTorus u)) :=
        (macroPairing_contDiff_one hh1 (measurable_guoBasis d 0).aestronglyMeasurable
          (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d 0
           integrable_abs_of_le_qM (measurable_guoBasis d 0).aestronglyMeasurable hbd)).1
      have hcB : ∀ j : Fin d, ∀ x₀, ContDiff ℝ 1
          (fun u : EuclideanSpace ℝ (Fin d) ↦
            macroB d H j (x₀ + toUnitAddTorus u)) := fun j ↦
        (macroPairing_contDiff_one hh1
          (measurable_guoBasis d ⟨j.1 + 1, by omega⟩).aestronglyMeasurable
          (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨j.1 + 1, by omega⟩
           integrable_abs_of_le_qM
             (measurable_guoBasis d ⟨j.1 + 1, by omega⟩).aestronglyMeasurable hbd)).1
      have hcC : ∀ x₀, ContDiff ℝ 1
          (fun u : EuclideanSpace ℝ (Fin d) ↦ macroC d H (x₀ + toUnitAddTorus u)) :=
        (macroPairing_contDiff_one hh1
          (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable
          (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
           integrable_abs_of_le_qM
             (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable hbd)).1
      have hA_int : Integrable (fun x ↦ (macroA d H x) ^ 2) volume :=
        ((continuous_of_torus (fun x₀ ↦ (hcA x₀).of_le (by norm_num))).pow 2
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hB_int : ∀ j : Fin d, Integrable (fun x ↦ (macroB d H j x) ^ 2) volume := fun j ↦
        ((continuous_of_torus (fun x₀ ↦ (hcB j x₀).of_le (by norm_num))).pow 2
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hC_int : Integrable (fun x ↦ (macroC d H x) ^ 2) volume :=
        ((continuous_of_torus (fun x₀ ↦ (hcC x₀).of_le (by norm_num))).pow 2
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hB_sum_int : Integrable (fun x ↦ ∑ j : Fin d, (macroB d H j x) ^ 2) volume :=
        integrable_finset_sum_macro Finset.univ fun j _ ↦ hB_int j
      have h12_int : Integrable (fun x ↦
          (macroA d H x) ^ 2 + ∑ j : Fin d, (macroB d H j x) ^ 2) volume :=
        hA_int.add hB_sum_int
      have hsplit : (∫ x : UnitAddTorus (Fin d),
            (macroA d H x) ^ 2 + (∑ j : Fin d, (macroB d H j x) ^ 2) + (macroC d H x) ^ 2) =
          (∫ x, (macroA d H x) ^ 2) + (∑ j : Fin d, ∫ x, (macroB d H j x) ^ 2) +
            ∫ x, (macroC d H x) ^ 2 := by
        rw [integral_add h12_int hC_int, integral_add hA_int hB_sum_int,
          integral_finset_sum_macro Finset.univ fun j _ ↦ hB_int j]
      have hpA := torus_poincare_zero_mean hcA ha0
      have hpB : ∀ j : Fin d, (∫ x, (macroB d H j x) ^ 2) ≤
          (4 * π ^ 2)⁻¹ * ∑ i : Fin d, ∫ x, (torusOnlyDeriv i (macroB d H j) x) ^ 2 :=
        fun j ↦ torus_poincare_zero_mean (hcB j) (hb0 j)
      have hpC := torus_poincare_zero_mean hcC hc0
      have hle_grad : (∫ x : UnitAddTorus (Fin d),
            (macroA d Hα x) ^ 2 + (∑ j : Fin d, (macroB d Hα j x) ^ 2) +
              (macroC d Hα x) ^ 2) ≤
          (4 * π ^ 2)⁻¹ * macroGradSq d H := by
        rw [hHα_eq, hsplit, macroGradSq_eq_split hh1]
        have hsumB : (∑ j : Fin d, ∫ x, (macroB d H j x) ^ 2) ≤
            (4 * π ^ 2)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
              ∫ x, (torusOnlyDeriv i (macroB d H j) x) ^ 2 := by
          calc (∑ j : Fin d, ∫ x, (macroB d H j x) ^ 2)
              ≤ ∑ j : Fin d, (4 * π ^ 2)⁻¹ *
                  ∑ i : Fin d, ∫ x, (torusOnlyDeriv i (macroB d H j) x) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ hpB j
            _ = (4 * π ^ 2)⁻¹ * ∑ j : Fin d, ∑ i : Fin d,
                  ∫ x, (torusOnlyDeriv i (macroB d H j) x) ^ 2 := by
                rw [← Finset.mul_sum]
            _ = (4 * π ^ 2)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
                  ∫ x, (torusOnlyDeriv i (macroB d H j) x) ^ 2 := by
                rw [Finset.sum_comm]
        linarith
      have h0_mem : (0 : Fin d → ℕ) ∈ torusMultiIndices d (N - 1) :=
        mem_torusMultiIndices.mpr (by simp)
      have hsum_ge : macroGradSq d H ≤
          ∑ α' ∈ torusMultiIndices d (N - 1), macroGradSq d (phasePartialDeriv α' 0 H) := by
        have h0_eq : macroGradSq d (phasePartialDeriv 0 0 H) = macroGradSq d H := by
          rw [phasePartialDeriv_zero_zero]
        rw [← h0_eq]
        exact Finset.single_le_sum
          (f := fun α' ↦ macroGradSq d (phasePartialDeriv α' 0 H))
          (fun α' _ ↦ macroGradSq_nonneg d (phasePartialDeriv α' 0 H)) h0_mem
      calc (∫ x : UnitAddTorus (Fin d),
            (macroA d Hα x) ^ 2 + (∑ j : Fin d, (macroB d Hα j x) ^ 2) +
              (macroC d Hα x) ^ 2)
          ≤ (4 * π ^ 2)⁻¹ * macroGradSq d H := hle_grad
        _ ≤ max 1 (4 * π ^ 2)⁻¹ * macroGradSq d H :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (macroGradSq_nonneg d H)
        _ ≤ max 1 (4 * π ^ 2)⁻¹ *
              ∑ α' ∈ torusMultiIndices d (N - 1), macroGradSq d (phasePartialDeriv α' 0 H) :=
            mul_le_mul_of_nonneg_left hsum_ge (le_trans zero_le_one (le_max_left _ _))
    · have hpos : 1 ≤ ∑ i, α i := Nat.one_le_iff_ne_zero.mpr hsum0
      have hh_sm : IsPhaseSmooth d (∑ i, α i : ℕ) H :=
        (hh.of_le (by exact_mod_cast (by omega : ∑ i, α i ≤ N + 1))).1
      obtain ⟨j₀, α', hsum_eq, hshift⟩ := phasePartialDeriv_shift_torus hpos hh_sm
      let Hα' := phasePartialDeriv α' 0 H
      have hα'_ord : ∑ i, α' i ≤ N - 1 := by omega
      have hα'_mem : α' ∈ torusMultiIndices d (N - 1) := mem_torusMultiIndices.mpr hα'_ord
      have hHα'_ord : 1 + (∑ i, α' i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤ N + 1 := by
        simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
      have hHα'_bdd : HasPhaseBoundedDerivs d 1 Hα' :=
        (hh.of_le hHα'_ord).phasePartialDeriv_bdd α' 0
      have hA_eq : macroA d Hα = torusOnlyDeriv j₀ (macroA d Hα') := by
        ext x
        have hderiv := (macroPairing_contDiff_one hHα'_bdd
          (measurable_guoBasis d 0).aestronglyMeasurable
          (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d 0
           integrable_abs_of_le_qM (measurable_guoBasis d 0).aestronglyMeasurable hbd)).2 j₀ x
        have hH : Hα = torusDeriv j₀ Hα' := hshift
        change macroPairing d Hα (guoBasis d 0) x =
          torusOnlyDeriv j₀ (macroPairing d Hα' (guoBasis d 0)) x
        rw [hH, ← hderiv]
      have hB_eq : ∀ j : Fin d,
          macroB d Hα j = torusOnlyDeriv j₀ (macroB d Hα' j) := fun j ↦ by
        ext x
        have hderiv := (macroPairing_contDiff_one hHα'_bdd
          (measurable_guoBasis d ⟨j.1 + 1, by omega⟩).aestronglyMeasurable
          (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨j.1 + 1, by omega⟩
           integrable_abs_of_le_qM
             (measurable_guoBasis d ⟨j.1 + 1, by omega⟩).aestronglyMeasurable hbd)).2 j₀ x
        have hH : Hα = torusDeriv j₀ Hα' := hshift
        change macroPairing d Hα (guoBasis d ⟨j.1 + 1, by omega⟩) x =
          torusOnlyDeriv j₀ (macroPairing d Hα' (guoBasis d ⟨j.1 + 1, by omega⟩)) x
        rw [hH, ← hderiv]
      have hC_eq : macroC d Hα = torusOnlyDeriv j₀ (macroC d Hα') := by
        ext x
        have hderiv := (macroPairing_contDiff_one hHα'_bdd
          (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable
          (let ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
           integrable_abs_of_le_qM
             (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable hbd)).2 j₀ x
        have hH : Hα = torusDeriv j₀ Hα' := hshift
        change macroPairing d Hα (guoBasis d ⟨d + 1, by omega⟩) x =
          torusOnlyDeriv j₀ (macroPairing d Hα' (guoBasis d ⟨d + 1, by omega⟩)) x
        rw [hH, ← hderiv]
      simp_rw [hA_eq, hB_eq, hC_eq]
      have hle_j0 :
          (∫ x : UnitAddTorus (Fin d),
            (torusOnlyDeriv j₀ (macroA d Hα') x) ^ 2 +
              (∑ j : Fin d, (torusOnlyDeriv j₀ (macroB d Hα' j) x) ^ 2) +
              (torusOnlyDeriv j₀ (macroC d Hα') x) ^ 2) ≤ macroGradSq d Hα' := by
        rw [macroGradSq_def]
        exact Finset.single_le_sum
          (f := fun i : Fin d ↦ ∫ x : UnitAddTorus (Fin d),
            (torusOnlyDeriv i (macroA d Hα') x) ^ 2 +
              (∑ j : Fin d, (torusOnlyDeriv i (macroB d Hα' j) x) ^ 2) +
              (torusOnlyDeriv i (macroC d Hα') x) ^ 2)
          (fun i _ ↦ integral_nonneg fun x ↦
            add_nonneg (add_nonneg (sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
          (Finset.mem_univ j₀)
      have hsum_ge : macroGradSq d Hα' ≤
          ∑ β ∈ torusMultiIndices d (N - 1), macroGradSq d (phasePartialDeriv β 0 H) :=
        Finset.single_le_sum
          (f := fun β ↦ macroGradSq d (phasePartialDeriv β 0 H))
          (fun β _ ↦ macroGradSq_nonneg d (phasePartialDeriv β 0 H)) hα'_mem
      calc (∫ x : UnitAddTorus (Fin d),
            (torusOnlyDeriv j₀ (macroA d Hα') x) ^ 2 +
              (∑ j : Fin d, (torusOnlyDeriv j₀ (macroB d Hα' j) x) ^ 2) +
              (torusOnlyDeriv j₀ (macroC d Hα') x) ^ 2)
          ≤ 1 * macroGradSq d Hα' := by linarith
        _ ≤ max 1 (4 * π ^ 2)⁻¹ * macroGradSq d Hα' :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (macroGradSq_nonneg d Hα')
        _ ≤ max 1 (4 * π ^ 2)⁻¹ *
              ∑ β ∈ torusMultiIndices d (N - 1), macroGradSq d (phasePartialDeriv β 0 H) :=
            mul_le_mul_of_nonneg_left hsum_ge (le_trans zero_le_one (le_max_left _ _))
  rw [phaseMacroNormSq_def]
  calc ∑ α ∈ torusMultiIndices d N,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoMacroProj d (phasePartialDeriv α 0 H q.1) q.2) ^ 2
      ≤ ∑ _α ∈ torusMultiIndices d N, max 1 (4 * π ^ 2)⁻¹ *
          ∑ α' ∈ torusMultiIndices d (N - 1), macroGradSq d (phasePartialDeriv α' 0 H) :=
        Finset.sum_le_sum fun α hα ↦ hsingle α hα
    _ = ((torusMultiIndices d N).card : ℝ) * max 1 (4 * π ^ 2)⁻¹ *
          ∑ α' ∈ torusMultiIndices d (N - 1), macroGradSq d (phasePartialDeriv α' 0 H) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end MacroPoincareAndDiss

end MeasureTheory
