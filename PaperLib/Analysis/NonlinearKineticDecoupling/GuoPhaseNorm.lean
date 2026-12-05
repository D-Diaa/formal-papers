module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelR

/-!
# Phase-Space Norms, Sharp Torus Commutation, Embeddings, and Macroscopic Projection

1. Sharp `+ 1` derivative commutation (`phasePartialDeriv_add_single_left_sharp`,
   `phasePartialDeriv_add_single_right_sharp`, `torusDeriv_phasePartialDeriv_comm_sharp`,
   `iterate_torusDeriv_phasePartialDeriv`, `velOnlyMultiDeriv_eq_phasePartialDeriv`).
2. Phase-space Sobolev and weighted $L^2_\nu$ norms (`phaseNormSq`, `phaseNuNormSq`,
   `phaseMicroDissSq`, `phaseMacroNormSq`, `HasPhaseNuNorm`), equivalence with `phaseSobolevNorm`,
   and $L^\infty_x L^2_v$ / $L^\infty_x L^2_\nu$ Sobolev embeddings for derivatives of order
   $\le N / 2$ ($N \ge d + 2$, $d \ge 2$).
3. Connection between `HasPhaseBoundedDerivs` / `phaseSobolevENorm` and `HasBoundedVelDerivs`
   (`hasPhaseBoundedDerivs_of_infty`, `hasBoundedVelDerivs_phasePartialDeriv`), and macroscopic
   projection $L^2_\nu$ bounds (`guoNuNormSq_guoMacroProj_le_sq`, `guoMacroProj_nuNormSq_le`).
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Sharp Spatial Commutation for `phasePartialDeriv` -/

section SharpPhaseCommutation

variable {d : ℕ}

private lemma iterate_torus_smooth_sharp {k : ℕ}
    (T : (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hT : ∀ r g, IsPhaseSmooth d (r + 1 : ℕ) g → IsPhaseSmooth d r (T g)) :
    ∀ (a : ℕ) (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsPhaseSmooth d (k + a : ℕ) g → IsPhaseSmooth d k (T^[a] g)
  | 0, _, hg => by simpa using hg
  | a + 1, g, hg => by
    rw [Function.iterate_succ_apply']
    exact hT k _ (iterate_torus_smooth_sharp (k := k + 1) T hT a g
      (hg.of_le (by exact_mod_cast (by omega : (k + 1) + a ≤ k + (a + 1)))))

private lemma foldr_smooth_sharp {k : ℕ} :
    ∀ (n : ℕ) (m : Fin n → ℕ)
      (D : Fin n → (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
        UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ (r : ℕ) (i : Fin n) (g), IsPhaseSmooth d (r + 1 : ℕ) g →
        IsPhaseSmooth d r (D i g)) →
      IsPhaseSmooth d (k + ∑ i : Fin n, m i : ℕ) h →
      IsPhaseSmooth d k (Fin.foldr n (fun i g ↦ (D i)^[m i] g) h)
  | 0, _, _, _, _, hh => by simpa using hh
  | n + 1, m, D, h, hD, hh => by
    rw [Fin.foldr_succ]
    have hsum : ∑ i : Fin (n + 1), m i = m 0 + ∑ i : Fin n, m i.succ := Fin.sum_univ_succ m
    have hh' : IsPhaseSmooth d ((k + m 0) + ∑ i : Fin n, m i.succ : ℕ) h :=
      hh.of_le (by exact_mod_cast by rw [hsum]; omega)
    have ih := foldr_smooth_sharp (k := k + m 0) n (fun i ↦ m i.succ) (fun i ↦ D i.succ)
      (fun r i g hg ↦ hD r i.succ g hg) hh'
    exact iterate_torus_smooth_sharp (D 0) (fun r g hg ↦ hD r 0 g hg) (m 0) _ ih

private lemma torusDeriv_iterate_torusDeriv_sharp {i j : Fin d} :
    ∀ (a : ℕ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (a + 1 : ℕ) h →
      torusDeriv i ((torusDeriv j)^[a] h) = (torusDeriv j)^[a] (torusDeriv i h)
  | 0, _, _ => rfl
  | 1, h, hh => by
    simpa only [Function.iterate_one] using torusDeriv_comm hh i j
  | a + 2, h, hh => by
    nth_rw 1 [Function.iterate_succ_apply']
    nth_rw 2 [Function.iterate_succ_apply']
    have ha_smooth : IsPhaseSmooth d 2 ((torusDeriv j)^[a + 1] h) :=
      iterate_torus_smooth_sharp (torusDeriv j) (fun q g hg ↦ hg.torusDeriv_smooth j) (a + 1) h
        (hh.of_le (by exact_mod_cast (by omega : 2 + (a + 1) ≤ (a + 2) + 1)))
    rw [torusDeriv_comm ha_smooth i j]
    congr 1
    exact torusDeriv_iterate_torusDeriv_sharp (a + 1)
      (hh.of_le (by exact_mod_cast (by omega : (a + 1) + 1 ≤ (a + 2) + 1)))

private lemma velDeriv_iterate_velDeriv_sharp {i j : Fin d} :
    ∀ (a : ℕ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (a + 1 : ℕ) h →
      velDeriv i ((velDeriv j)^[a] h) = (velDeriv j)^[a] (velDeriv i h)
  | 0, _, _ => rfl
  | 1, h, hh => by
    simpa only [Function.iterate_one] using velDeriv_comm hh i j
  | a + 2, h, hh => by
    nth_rw 1 [Function.iterate_succ_apply']
    nth_rw 2 [Function.iterate_succ_apply']
    have ha_smooth : IsPhaseSmooth d 2 ((velDeriv j)^[a + 1] h) :=
      iterate_torus_smooth_sharp (velDeriv j) (fun q g hg ↦ hg.velDeriv_smooth j) (a + 1) h
        (hh.of_le (by exact_mod_cast (by omega : 2 + (a + 1) ≤ (a + 2) + 1)))
    rw [velDeriv_comm ha_smooth i j]
    congr 1
    exact velDeriv_iterate_velDeriv_sharp (a + 1)
      (hh.of_le (by exact_mod_cast (by omega : (a + 1) + 1 ≤ (a + 2) + 1)))

private lemma torusDeriv_iterate_velDeriv_sharp {i j : Fin d} :
    ∀ (a : ℕ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (a + 1 : ℕ) h →
      torusDeriv i ((velDeriv j)^[a] h) = (velDeriv j)^[a] (torusDeriv i h)
  | 0, _, _ => rfl
  | 1, h, hh => by
    simpa only [Function.iterate_one] using torusDeriv_velDeriv_comm hh i j
  | a + 2, h, hh => by
    nth_rw 1 [Function.iterate_succ_apply']
    nth_rw 2 [Function.iterate_succ_apply']
    have ha_smooth : IsPhaseSmooth d 2 ((velDeriv j)^[a + 1] h) :=
      iterate_torus_smooth_sharp (velDeriv j) (fun q g hg ↦ hg.velDeriv_smooth j) (a + 1) h
        (hh.of_le (by exact_mod_cast (by omega : 2 + (a + 1) ≤ (a + 2) + 1)))
    rw [torusDeriv_velDeriv_comm ha_smooth i j]
    congr 1
    exact torusDeriv_iterate_velDeriv_sharp (a + 1)
      (hh.of_le (by exact_mod_cast (by omega : (a + 1) + 1 ≤ (a + 2) + 1)))

private lemma velDeriv_iterate_torusDeriv_sharp {i j : Fin d} :
    ∀ (a : ℕ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (a + 1 : ℕ) h →
      velDeriv i ((torusDeriv j)^[a] h) = (torusDeriv j)^[a] (velDeriv i h)
  | 0, _, _ => rfl
  | 1, h, hh => by
    simpa only [Function.iterate_one] using (torusDeriv_velDeriv_comm hh j i).symm
  | a + 2, h, hh => by
    nth_rw 1 [Function.iterate_succ_apply']
    nth_rw 2 [Function.iterate_succ_apply']
    have ha_smooth : IsPhaseSmooth d 2 ((torusDeriv j)^[a + 1] h) :=
      iterate_torus_smooth_sharp (torusDeriv j) (fun q g hg ↦ hg.torusDeriv_smooth j) (a + 1) h
        (hh.of_le (by exact_mod_cast (by omega : 2 + (a + 1) ≤ (a + 2) + 1)))
    rw [← torusDeriv_velDeriv_comm ha_smooth j i]
    congr 1
    exact velDeriv_iterate_torusDeriv_sharp (a + 1)
      (hh.of_le (by exact_mod_cast (by omega : (a + 1) + 1 ≤ (a + 2) + 1)))

private lemma foldr_comm_gen_sharp
    (T : (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ (n : ℕ) (m : Fin n → ℕ)
      (D : Fin n → (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
        UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (_hD : ∀ r (k : Fin n) g, IsPhaseSmooth d (r + 1 : ℕ) g → IsPhaseSmooth d r (D k g))
      (_hT : ∀ (k : Fin n) (a : ℕ) g, IsPhaseSmooth d (a + 1 : ℕ) g →
        T ((D k)^[a] g) = (D k)^[a] (T g))
      {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (∑ k : Fin n, m k + 1 : ℕ) h →
      T (Fin.foldr n (fun k g ↦ (D k)^[m k] g) h) =
        Fin.foldr n (fun k g ↦ (D k)^[m k] g) (T h)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, m, D, hD, hT, h, hh => by
    rw [Fin.foldr_succ, Fin.foldr_succ]
    have hsum : ∑ k : Fin (n + 1), m k = m 0 + ∑ k : Fin n, m k.succ := Fin.sum_univ_succ m
    have hh1 : IsPhaseSmooth d (∑ k : Fin n, m k.succ + 1 : ℕ) h :=
      hh.of_le (by exact_mod_cast by rw [hsum]; omega)
    have hfold_sm : IsPhaseSmooth d (m 0 + 1 : ℕ)
        (Fin.foldr n (fun k g ↦ (D k.succ)^[m k.succ] g) h) := by
      have h' : IsPhaseSmooth d ((m 0 + 1) + ∑ k : Fin n, m k.succ : ℕ) h :=
        hh.of_le (by exact_mod_cast by rw [hsum]; omega)
      exact foldr_smooth_sharp (k := m 0 + 1) n (fun k ↦ m k.succ)
        (fun k ↦ D k.succ) (fun r k g hg ↦ hD r k.succ g hg) h'
    rw [hT 0 (m 0) _ hfold_sm,
      foldr_comm_gen_sharp T n (fun k ↦ m k.succ) (fun k ↦ D k.succ)
        (fun r k g hg ↦ hD r k.succ g hg) (fun k a g hg ↦ hT k.succ a g hg) hh1]

private lemma foldr_congr_fn_sharp {A : Type*} :
    ∀ (n : ℕ) (F₁ F₂ : Fin n → A → A) (h : A),
      (∀ k a, F₁ k a = F₂ k a) → Fin.foldr n F₁ h = Fin.foldr n F₂ h
  | 0, _, _, _, _ => rfl
  | n + 1, F₁, F₂, h, hF => by
    rw [Fin.foldr_succ, Fin.foldr_succ,
      foldr_congr_fn_sharp n (fun k ↦ F₁ k.succ) (fun k ↦ F₂ k.succ) h (fun k ↦ hF k.succ),
      hF 0]

private lemma foldr_add_single_gen_sharp :
    ∀ (n : ℕ) (m : Fin n → ℕ)
      (D : Fin n → (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
        UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (_hcomm : ∀ (i j : Fin n) (a : ℕ) g, IsPhaseSmooth d (a + 1 : ℕ) g →
        D i ((D j)^[a] g) = (D j)^[a] (D i g))
      (_hsmooth : ∀ (r : ℕ) (j : Fin n) (g), IsPhaseSmooth d (r + 1 : ℕ) g →
        IsPhaseSmooth d r (D j g))
      (k₀ : Fin n)
      (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsPhaseSmooth d (∑ k : Fin n, m k + 1 : ℕ) g →
      Fin.foldr n (fun k r ↦ (D k)^[m k + if k = k₀ then 1 else 0] r) g =
        D k₀ (Fin.foldr n (fun k r ↦ (D k)^[m k] r) g)
  | 0, _, _, _, _, k₀, _, _ => k₀.elim0
  | n + 1, m, D, hcomm, hsmooth, k₀, g, hg => by
    rw [Fin.foldr_succ, Fin.foldr_succ]
    have hsum : ∑ k : Fin (n + 1), m k = m 0 + ∑ k : Fin n, m k.succ := Fin.sum_univ_succ m
    refine Fin.cases ?_ ?_ k₀
    · simp only [↓reduceIte, Function.iterate_succ_apply']
      have heq0 : Fin.foldr n (fun k r ↦
          (D k.succ)^[m k.succ + if k.succ = 0 then 1 else 0] r) g =
          Fin.foldr n (fun k r ↦ (D k.succ)^[m k.succ] r) g :=
        foldr_congr_fn_sharp n _ _ g fun k _ ↦ by simp [Fin.succ_ne_zero]
      rw [heq0]
    · intro k₀'
      simp only [(Fin.succ_ne_zero k₀').symm, ↓reduceIte, add_zero]
      have hg_sub : IsPhaseSmooth d (∑ k : Fin n, m k.succ + 1 : ℕ) g :=
        hg.of_le (by exact_mod_cast by rw [hsum]; omega)
      have ih := foldr_add_single_gen_sharp n (fun k ↦ m k.succ) (fun k ↦ D k.succ)
        (fun i j a q hq ↦ hcomm i.succ j.succ a q hq)
        (fun r j q hq ↦ hsmooth r j.succ q hq) k₀' g hg_sub
      have heq_sub : Fin.foldr n (fun k r ↦
          (D k.succ)^[m k.succ + if k.succ = k₀'.succ then 1 else 0] r) g =
          Fin.foldr n (fun k r ↦
          (D k.succ)^[m k.succ + if k = k₀' then 1 else 0] r) g :=
        foldr_congr_fn_sharp n _ _ g fun k _ ↦ by simp [Fin.succ_inj]
      rw [heq_sub, ih]
      have hg_fold : IsPhaseSmooth d (m 0 + 1 : ℕ)
          (Fin.foldr n (fun k r ↦ (D k.succ)^[m k.succ] r) g) := by
        have h' : IsPhaseSmooth d ((m 0 + 1) + ∑ k : Fin n, m k.succ : ℕ) g :=
          hg.of_le (by exact_mod_cast by rw [hsum]; omega)
        exact foldr_smooth_sharp (k := m 0 + 1) n (fun k ↦ m k.succ)
          (fun k ↦ D k.succ) (fun r k ↦ hsmooth r k.succ) h'
      exact (hcomm k₀'.succ 0 (m 0) _ hg_fold).symm

lemma phasePartialDeriv_add_single_left_sharp (α β : Fin d → ℕ) (i : Fin d)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 1 : ℕ) h) :
    phasePartialDeriv (α + Pi.single i 1) β h = torusDeriv i (phasePartialDeriv α β h) := by
  let α' : Fin d → ℕ := α + Pi.single i 1
  change phasePartialDeriv α' β h = _
  rw [phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  have htor_eq1 : (fun k g ↦ (torusDeriv k)^[α' k] g) =
      fun k g ↦ (torusDeriv k)^[α k + if k = i then 1 else 0] g := by
    ext k g x v
    dsimp only [α']
    rw [Pi.add_apply, Pi.single_apply, eq_comm]
  rw [htor_eq1]
  have hv : IsPhaseSmooth d (∑ k, α k + 1 : ℕ)
      (Fin.foldr d (fun k g ↦ (velDeriv k)^[β k] g) h) :=
    foldr_smooth_sharp (k := ∑ k, α k + 1) d β velDeriv (fun r k g hg ↦ hg.velDeriv_smooth k)
      (hh.of_le (by exact_mod_cast by omega))
  exact foldr_add_single_gen_sharp d α torusDeriv
    (fun k₁ k₂ a q hq ↦ torusDeriv_iterate_torusDeriv_sharp a hq)
    (fun r j g hg ↦ hg.torusDeriv_smooth j) i _ hv

lemma phasePartialDeriv_add_single_right_sharp (α β : Fin d → ℕ) (i : Fin d)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 1 : ℕ) h) :
    phasePartialDeriv α (β + Pi.single i 1) h = velDeriv i (phasePartialDeriv α β h) := by
  let β' : Fin d → ℕ := β + Pi.single i 1
  change phasePartialDeriv α β' h = _
  rw [phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  have hvel_eq1 : (fun k g ↦ (velDeriv k)^[β' k] g) =
      fun k g ↦ (velDeriv k)^[β k + if k = i then 1 else 0] g := by
    ext k g x v
    dsimp only [β']
    rw [Pi.add_apply, Pi.single_apply, eq_comm]
  rw [hvel_eq1]
  rw [foldr_add_single_gen_sharp d β velDeriv
    (fun k₁ k₂ a q hq ↦ velDeriv_iterate_velDeriv_sharp a hq)
    (fun r j g hg ↦ hg.velDeriv_smooth j) i h (hh.of_le (by exact_mod_cast by omega))]
  have hv : IsPhaseSmooth d (∑ k, α k + 1 : ℕ)
      (Fin.foldr d (fun k g ↦ (velDeriv k)^[β k] g) h) :=
    foldr_smooth_sharp (k := ∑ k, α k + 1) d β velDeriv (fun r k g hg ↦ hg.velDeriv_smooth k)
      (hh.of_le (by exact_mod_cast by omega))
  exact (foldr_comm_gen_sharp (velDeriv i) d α torusDeriv
    (fun r k q hq ↦ hq.torusDeriv_smooth k)
    (fun k a q hq ↦ velDeriv_iterate_torusDeriv_sharp a hq) hv).symm

lemma torusDeriv_phasePartialDeriv_comm_sharp (α β : Fin d → ℕ) (i : Fin d)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 1 : ℕ) h) :
    torusDeriv i (phasePartialDeriv α β h) = phasePartialDeriv α β (torusDeriv i h) := by
  rw [phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  have hfv : IsPhaseSmooth d (∑ k, α k + 1 : ℕ)
      (Fin.foldr d (fun k g ↦ (velDeriv k)^[β k] g) h) :=
    foldr_smooth_sharp (k := ∑ k, α k + 1) d β velDeriv (fun r k g hg ↦ hg.velDeriv_smooth k)
      (hh.of_le (by exact_mod_cast by omega))
  rw [foldr_comm_gen_sharp (torusDeriv i) d α torusDeriv
    (fun r k q hq ↦ hq.torusDeriv_smooth k)
    (fun k a q hq ↦ torusDeriv_iterate_torusDeriv_sharp a hq) hfv]
  congr 1
  exact foldr_comm_gen_sharp (torusDeriv i) d β velDeriv
    (fun r k q hq ↦ hq.velDeriv_smooth k)
    (fun k a q hq ↦ torusDeriv_iterate_velDeriv_sharp a hq)
    (hh.of_le (by exact_mod_cast by omega))

lemma iterate_torusDeriv_phasePartialDeriv (α β : Fin d → ℕ) (j : Fin d) :
    ∀ (r : ℕ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (∑ k, α k + ∑ k, β k + r : ℕ) h →
      (torusDeriv j)^[r] (phasePartialDeriv α β h) =
        phasePartialDeriv (α + r • Pi.single j 1) β h
  | 0, _, _ => by simp
  | r + 1, h, hh => by
    have hstep_sm : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + r : ℕ) h :=
      hh.of_le (by exact_mod_cast
        (by omega : ∑ k, α k + ∑ k, β k + r ≤ ∑ k, α k + ∑ k, β k + (r + 1)))
    have ih := iterate_torusDeriv_phasePartialDeriv α β j r hstep_sm
    let α' : Fin d → ℕ := α + r • Pi.single j 1
    have hord : ∑ k, α' k + ∑ k, β k + 1 ≤ ∑ k, α k + ∑ k, β k + (r + 1) := by
      dsimp only [α']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
      omega
    have hsm : IsPhaseSmooth d (∑ k, α' k + ∑ k, β k + 1 : ℕ) h :=
      hh.of_le (by exact_mod_cast hord)
    have hstep := (phasePartialDeriv_add_single_left_sharp α' β j hsm).symm
    have hidx : α' + Pi.single j 1 = α + (r + 1) • Pi.single j 1 := by
      ext k; dsimp only [α']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [Function.iterate_succ_apply', ih, hstep, hidx]

lemma velOnlyMultiDeriv_eq_phasePartialDeriv (β : Fin d → ℕ)
    (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyMultiDeriv β (g x) v = phasePartialDeriv 0 β g x v := by
  have hfold_vel : ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      (q : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (y : UnitAddTorus (Fin d)),
      Fin.foldr n (fun k r ↦ (velDeriv (idx k))^[m k] r) (fun _ w ↦ q x w) y =
        fun w ↦ Fin.foldr n (fun k r ↦ (velDeriv (idx k))^[m k] r) q x w := by
    intro n
    induction n with
    | zero => intro m idx q y; rfl
    | succ n ih =>
      intro m idx q y
      have hit : ∀ (a : ℕ) (j : Fin d)
          (f₁ f₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ y', f₁ y' = f₂ x) →
          ∀ y', (velDeriv j)^[a] f₁ y' = (velDeriv j)^[a] f₂ x := by
        intro a
        induction a with
        | zero => intro j f₁ f₂ h12 y'; exact h12 y'
        | succ a iha =>
          intro j f₁ f₂ h12 y'
          ext w
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            velDeriv_def, velDeriv_def]
          congr 1; ext s
          exact congrFun (iha j f₁ f₂ h12 y') (w + s • EuclideanSpace.single j 1)
      rw [Fin.foldr_succ, Fin.foldr_succ]
      exact hit (m 0) (idx 0) _ _
        (fun y' ↦ ih (fun k ↦ m k.succ) (fun k ↦ idx k.succ) q y') y
  have h0_tor : ∀ (n : ℕ)
      (D : Fin n → (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
        UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      Fin.foldr n (fun k g ↦ (D k)^[0] g) f = f := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro D f
      rw [Fin.foldr_succ, Function.iterate_zero, id_eq]
      exact ih (fun k ↦ D k.succ) f
  rw [velOnlyMultiDeriv_def, phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  simp only [Pi.zero_apply]
  rw [h0_tor d torusDeriv _, h0_tor d torusDeriv _]
  exact congrFun (hfold_vel d β id g 0) v

end SharpPhaseCommutation

/-! ### Section 2: Phase-Space Sobolev / $\nu$-Weighted Norms and Embeddings -/

section PhaseNormsAndEmbeddings

/-- Pure spatial multi-index finset $\{\alpha \in \mathbb{N}^d : |\alpha| \le N\}$. -/
def torusMultiIndices (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter fun α ↦ ∑ i, α i ≤ N

lemma torusMultiIndices_def (d N : ℕ) :
    torusMultiIndices d N =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter
        fun α ↦ ∑ i, α i ≤ N := rfl

@[simp]
lemma mem_torusMultiIndices {d N : ℕ} {α : Fin d → ℕ} :
    α ∈ torusMultiIndices d N ↔ ∑ i, α i ≤ N := by
  simp only [torusMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h)

/-- Squared $H^N(\mathbb{T}^d \times \mathbb{R}^d)$ norm
$\sum_{|\alpha| + |\beta| \le N} \lVert \partial_x^\alpha \partial_v^\beta h \rVert_{L^2}^2$. -/
noncomputable def phaseNormSq (d N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ p ∈ phaseMultiIndices d N,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2

lemma phaseNormSq_def (d N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseNormSq d N h =
      ∑ p ∈ phaseMultiIndices d N,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2 := rfl

lemma phaseNormSq_nonneg (d N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ phaseNormSq d N h :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

lemma phaseNormSq_mono {d N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseNormSq d N₁ h ≤ phaseNormSq d N₂ h := by
  rw [phaseNormSq_def, phaseNormSq_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ mem_phaseMultiIndices.mpr ((mem_phaseMultiIndices.mp hp).trans hN))
    (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Squared $\nu$-weighted $H^N_\nu(\mathbb{T}^d \times \mathbb{R}^d)$ norm
$\sum_{|\alpha| + |\beta| \le N} \int_{\mathbb{T}^d \times \mathbb{R}^d}
\nu(v) (\partial_x^\alpha \partial_v^\beta h)^2$. -/
noncomputable def phaseNuNormSq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ p ∈ phaseMultiIndices d N,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2

lemma phaseNuNormSq_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseNuNormSq d γ b N h =
      ∑ p ∈ phaseMultiIndices d N,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2 := rfl

lemma phaseNuNormSq_nonneg {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ phaseNuNormSq d γ b N h := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  refine Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg ?_ (sq_nonneg _)
  exact (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd q.2).1

lemma phaseNuNormSq_mono {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseNuNormSq d γ b N₁ h ≤ phaseNuNormSq d γ b N₂ h := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  rw [phaseNuNormSq_def, phaseNuNormSq_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ mem_phaseMultiIndices.mpr ((mem_phaseMultiIndices.mp hp).trans hN)) ?_
  intro p _ _
  refine integral_nonneg fun q ↦ mul_nonneg ?_ (sq_nonneg _)
  exact (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd q.2).1

/-- Squared microscopic dissipation norm
$\sum_{|\alpha|+|\beta| \le N} \int \nu(v) ((I - P)\partial_x^\alpha \partial_v^\beta h)^2$. -/
noncomputable def phaseMicroDissSq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ p ∈ phaseMultiIndices d N,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 *
        (phasePartialDeriv p.1 p.2 h q.1 q.2 -
          guoMacroProj d (phasePartialDeriv p.1 p.2 h q.1) q.2) ^ 2

lemma phaseMicroDissSq_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseMicroDissSq d γ b N h =
      ∑ p ∈ phaseMultiIndices d N,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv p.1 p.2 h q.1 q.2 -
              guoMacroProj d (phasePartialDeriv p.1 p.2 h q.1) q.2) ^ 2 := rfl

lemma phaseMicroDissSq_nonneg {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ phaseMicroDissSq d γ b N h := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  refine Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg ?_ (sq_nonneg _)
  exact (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd q.2).1

/-- Squared macroscopic norm
$\sum_{|\alpha| \le N} \int \|P(\partial_x^\alpha h)(x, v)\|^2$. -/
noncomputable def phaseMacroNormSq (d N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ α ∈ torusMultiIndices d N,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoMacroProj d (phasePartialDeriv α 0 h q.1) q.2) ^ 2

lemma phaseMacroNormSq_def (d N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseMacroNormSq d N h =
      ∑ α ∈ torusMultiIndices d N,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoMacroProj d (phasePartialDeriv α 0 h q.1) q.2) ^ 2 := rfl

lemma phaseMacroNormSq_nonneg (d N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ phaseMacroNormSq d N h :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Finite $H^N_\nu(\mathbb{T}^d \times \mathbb{R}^d)$ integrability predicate. -/
def HasPhaseNuNorm (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ p ∈ phaseMultiIndices d N,
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2)
      (volume.prod volume)

lemma hasPhaseNuNorm_iff (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (N : ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPhaseNuNorm d γ b N h ↔
      ∀ p ∈ phaseMultiIndices d N,
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2)
          (volume.prod volume) := Iff.rfl

lemma HasPhaseNuNorm.of_le {d : ℕ} {γ : ℝ} {b : ℝ → ℝ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HasPhaseNuNorm d γ b N₂ h) : HasPhaseNuNorm d γ b N₁ h :=
  fun p hp ↦ hh p (mem_phaseMultiIndices.mpr ((mem_phaseMultiIndices.mp hp).trans hN))

lemma HasPhaseNuNorm.ae_guoNuMem {d N : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d N h) (hh_nu : HasPhaseNuNorm d γ b N h)
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ N) :
    ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
      guoNuMem d γ b (phasePartialDeriv α β h x) := by
  have hint := hh_nu (α, β) (mem_phaseMultiIndices.mpr hord)
  have hint_prod : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β h q.1 q.2) ^ 2)
      (volume.prod volume) := hint
  have hsm_ab : IsPhaseSmooth d 0 (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β
      (hh_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, α i + ∑ i, β i ≤ N)))
  filter_upwards [hint_prod.prod_right_ae] with x hx
  refine ⟨(hsm_ab.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
    hx⟩

lemma HasPhaseNuNorm.integrable_sq {d N : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d N h) (hh_nu : HasPhaseNuNorm d γ b N h)
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ N) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h q.1 q.2) ^ 2) (volume.prod volume) := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hsm_ab : IsPhaseSmooth d 0 (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β
      (hh_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, α i + ∑ i, β i ≤ N)))
  have hint := hh_nu (α, β) (mem_phaseMultiIndices.mpr hord)
  refine (hint.const_mul ν₀⁻¹).mono' (hsm_ab.continuous.pow 2).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ν₀ ≤ guoCollisionFreq d γ b q.2 := by
    have hp : (1 : ℝ) ≤ (1 + ‖q.2‖) ^ γ := Real.one_le_rpow (by linarith [norm_nonneg q.2]) hγ₀
    calc ν₀ = ν₀ * 1 := (mul_one ν₀).symm
      _ ≤ ν₀ * (1 + ‖q.2‖) ^ γ := mul_le_mul_of_nonneg_left hp hν₀.le
      _ ≤ guoCollisionFreq d γ b q.2 := (hbd q.2).1
  calc (phasePartialDeriv α β h q.1 q.2) ^ 2
      = ν₀⁻¹ * (ν₀ * (phasePartialDeriv α β h q.1 q.2) ^ 2) := by field_simp [hν₀.ne']
    _ ≤ ν₀⁻¹ * (guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β h q.1 q.2) ^ 2) := by
        gcongr

lemma phaseNormSq_le_inv_nu_mul_phaseNuNormSq {d N : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d N h → HasPhaseNuNorm d γ b N h →
        phaseNormSq d N h ≤ ν₀⁻¹ * phaseNuNormSq d γ b N h := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  refine ⟨ν₀, hν₀, fun {h} hh_sm hh_nu ↦ ?_⟩
  rw [phaseNormSq_def, phaseNuNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hord : ∑ i, p.1 i + ∑ i, p.2 i ≤ N := mem_phaseMultiIndices.mp hp
  have hl2 := hh_nu.integrable_sq hd hγ₀ hγ₁ hb hh_sm hord
  have hnu := hh_nu p hp
  rw [← integral_const_mul]
  refine integral_mono hl2 (hnu.const_mul ν₀⁻¹) fun q ↦ ?_
  have h1 : ν₀ ≤ guoCollisionFreq d γ b q.2 := by
    have hpow : (1 : ℝ) ≤ (1 + ‖q.2‖) ^ γ := Real.one_le_rpow (by linarith [norm_nonneg q.2]) hγ₀
    calc ν₀ = ν₀ * 1 := (mul_one ν₀).symm
      _ ≤ ν₀ * (1 + ‖q.2‖) ^ γ := mul_le_mul_of_nonneg_left hpow hν₀.le
      _ ≤ guoCollisionFreq d γ b q.2 := (hbd q.2).1
  calc (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
      = ν₀⁻¹ * (ν₀ * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) := by field_simp [hν₀.ne']
    _ ≤ ν₀⁻¹ * (guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) := by
        gcongr

private lemma sq_sum_le_card_mul_sum_sq_phase {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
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

lemma phaseNormSq_le_phaseSobolevNorm_sq {d N : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d N h)
    (hh_l2 : ∀ p ∈ phaseMultiIndices d N,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume)) :
    phaseNormSq d N h ≤ (phaseSobolevNorm N h) ^ 2 ∧
    phaseSobolevNorm N h ≤
      Real.sqrt (((phaseMultiIndices d N).card : ℝ) * phaseNormSq d N h) := by
  have heq_norm : ∀ p ∈ phaseMultiIndices d N,
      (eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume)).toReal ^ 2 =
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2 ∧
      eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume) < ⊤ := by
    intro p hp
    have hord := mem_phaseMultiIndices.mp hp
    have hsm_p : IsPhaseSmooth d 0 (phasePartialDeriv p.1 p.2 h) :=
      IsPhaseSmooth.phasePartialDeriv_smooth p.1 p.2
        (hh_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, p.1 i + ∑ i, p.2 i ≤ N)))
    have haes : AEStronglyMeasurable
        (Function.uncurry (phasePartialDeriv p.1 p.2 h)) (volume.prod volume) :=
      hsm_p.continuous.aestronglyMeasurable
    have hsq : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (Function.uncurry (phasePartialDeriv p.1 p.2 h) q) ^ 2) (volume.prod volume) :=
      hh_l2 p hp
    have hmem : MemLp (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume) :=
      (memLp_two_iff_integrable_sq haes).mpr hsq
    refine ⟨?_, hmem.eLpNorm_lt_top⟩
    rw [eLpNorm_two_toReal_sq haes hsq]
    rfl
  have hS_eq : phaseSobolevNorm N h =
      ∑ p ∈ phaseMultiIndices d N,
        (eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2
          (volume.prod volume)).toReal := by
    rw [phaseSobolevNorm_def, phaseSobolevENorm_def, ENNReal.toReal_sum]
    intro p hp; exact (heq_norm p hp).2.ne
  have hN_eq : phaseNormSq d N h =
      ∑ p ∈ phaseMultiIndices d N,
        (eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume)).toReal ^
          2 := by
    rw [phaseNormSq_def]
    exact Finset.sum_congr rfl fun p hp ↦ (heq_norm p hp).1.symm
  let a : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    (eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume)).toReal
  have ha_nn : ∀ p, 0 ≤ a p := fun _ ↦ ENNReal.toReal_nonneg
  have h1 : (∑ p ∈ phaseMultiIndices d N, (a p) ^ 2) ≤
      (∑ p ∈ phaseMultiIndices d N, a p) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (s := phaseMultiIndices d N) (f := a) fun p _ ↦ ha_nn p
  have h2 : (∑ p ∈ phaseMultiIndices d N, a p) ^ 2 ≤
      ((phaseMultiIndices d N).card : ℝ) * ∑ p ∈ phaseMultiIndices d N, (a p) ^ 2 :=
    sq_sum_le_card_mul_sum_sq_phase (phaseMultiIndices d N) a
  rw [hS_eq, hN_eq]
  refine ⟨h1, ?_⟩
  calc ∑ p ∈ phaseMultiIndices d N, a p
      = Real.sqrt ((∑ p ∈ phaseMultiIndices d N, a p) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun p _ ↦ ha_nn p)).symm
    _ ≤ Real.sqrt (((phaseMultiIndices d N).card : ℝ) *
          ∑ p ∈ phaseMultiIndices d N, (a p) ^ 2) :=
        Real.sqrt_le_sqrt h2

lemma phaseSobolevENorm_lt_top_of_l2 {d N : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d N h)
    (hh_l2 : ∀ p ∈ phaseMultiIndices d N,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume)) :
    phaseSobolevENorm N h < ⊤ := by
  rw [phaseSobolevENorm_def]
  refine ENNReal.sum_lt_top.mpr fun p hp ↦ ?_
  have hord := mem_phaseMultiIndices.mp hp
  have hsm_p : IsPhaseSmooth d 0 (phasePartialDeriv p.1 p.2 h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth p.1 p.2
      (hh_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, p.1 i + ∑ i, p.2 i ≤ N)))
  have hmem : MemLp (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume) :=
    (memLp_two_iff_integrable_sq hsm_p.continuous.aestronglyMeasurable).mpr (hh_l2 p hp)
  exact hmem.eLpNorm_lt_top

lemma integral_vel_sq_phasePartialDeriv_le {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d N h)
    (hh_l2 : ∀ p ∈ phaseMultiIndices d N,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume))
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ N / 2)
    (x : UnitAddTorus (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h x v) ^ 2) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d), (phasePartialDeriv α β h x v) ^ 2) ≤
      torusSobolevConst d * phaseNormSq d N h := by
  have hk0 : d / 2 + 1 + ∑ i, α i + ∑ i, β i ≤ N := by omega
  have hsm_ab : IsPhaseSmooth d (d / 2 + 1 : ℕ) (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β (hh_sm.of_le (by exact_mod_cast hk0))
  have hint0 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h q.1 q.2) ^ 2) (volume.prod volume) :=
    hh_l2 (α, β) (mem_phaseMultiIndices.mpr (by dsimp; omega))
  have hder_eq : ∀ j : Fin d,
      (torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) =
        phasePartialDeriv (α + (d / 2 + 1) • Pi.single j 1) β h := fun j ↦
    iterate_torusDeriv_phasePartialDeriv α β j (d / 2 + 1)
      (hh_sm.of_le (by exact_mod_cast (by omega : ∑ i, α i + ∑ i, β i + (d / 2 + 1) ≤ N)))
  have hmem_j : ∀ j : Fin d,
      (α + (d / 2 + 1) • Pi.single j 1, β) ∈ phaseMultiIndices d N := fun j ↦ by
    rw [mem_phaseMultiIndices]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
    omega
  have hintj : ∀ j : Fin d,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2)
        (volume.prod volume) := fun j ↦ by
    simpa only [hder_eq j] using hh_l2 _ (hmem_j j)
  obtain ⟨hx_int, hx_le⟩ := integral_vel_sq_le_torus hsm_ab hint0 hintj x
  refine ⟨hx_int, hx_le.trans ?_⟩
  let g : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
  have hsum_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α β h q.1 q.2) ^ 2) +
      ∑ j : Fin d, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ((torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2 =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp only [g, hder_eq j]
  let S : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    insert (α, β) (Finset.univ.image fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β))
  have hinj : Function.Injective (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    intro j₁ j₂ heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j₁
    by_contra hne
    have hne' : j₁ ≠ j₂ := hne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one,
      hne'] at hfst
    omega
  have hnot : (α, β) ∉
      Finset.univ.image (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
      mul_one] at hfst
    omega
  have hsub : S ⊆ phaseMultiIndices d N := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨j, rfl⟩
    · exact mem_phaseMultiIndices.mpr (by dsimp; omega)
    · exact hmem_j j
  have hS_eq : ∑ p ∈ S, g p =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    rw [Finset.sum_insert hnot, Finset.sum_image (fun j₁ _ j₂ _ heq ↦ hinj heq)]
  rw [hsum_eq, ← hS_eq, phaseNormSq_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (torusSobolevConst_pos d).le

lemma integral_nu_mul_sq_phasePartialDeriv_le {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d N h) (hh_nu : HasPhaseNuNorm d γ b N h)
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ N / 2)
    (x : UnitAddTorus (Fin d)) :
    guoNuMem d γ b (phasePartialDeriv α β h x) ∧
    guoNuNormSq d γ b (phasePartialDeriv α β h x) ≤
      torusSobolevConst d * phaseNuNormSq d γ b N h := by
  have hk0 : d / 2 + 1 + ∑ i, α i + ∑ i, β i ≤ N := by omega
  have hsm_ab : IsPhaseSmooth d (d / 2 + 1 : ℕ) (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β (hh_sm.of_le (by exact_mod_cast hk0))
  have hint0 := hh_nu (α, β) (mem_phaseMultiIndices.mpr (by dsimp; omega))
  have hder_eq : ∀ j : Fin d,
      (torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) =
        phasePartialDeriv (α + (d / 2 + 1) • Pi.single j 1) β h := fun j ↦
    iterate_torusDeriv_phasePartialDeriv α β j (d / 2 + 1)
      (hh_sm.of_le (by exact_mod_cast (by omega : ∑ i, α i + ∑ i, β i + (d / 2 + 1) ≤ N)))
  have hmem_j : ∀ j : Fin d,
      (α + (d / 2 + 1) • Pi.single j 1, β) ∈ phaseMultiIndices d N := fun j ↦ by
    rw [mem_phaseMultiIndices]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
    omega
  have hintj : ∀ j : Fin d,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 *
          ((torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2)
        (volume.prod volume) := fun j ↦ by
    simpa only [hder_eq j] using hh_nu _ (hmem_j j)
  obtain ⟨hx_int, hx_le⟩ := integral_nu_mul_sq_le_torus hd hγ₀ hγ₁ hb hsm_ab hint0 hintj x
  have hx_aem : AEStronglyMeasurable (phasePartialDeriv α β h x) volume :=
    (hsm_ab.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  refine ⟨⟨hx_aem, hx_int⟩, ?_⟩
  rw [guoNuNormSq_def]
  refine hx_le.trans ?_
  let g : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
  have hsum_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β h q.1 q.2) ^ 2) +
      ∑ j : Fin d, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          ((torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2 =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp only [g, hder_eq j]
  let S : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    insert (α, β) (Finset.univ.image fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β))
  have hinj : Function.Injective (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    intro j₁ j₂ heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j₁
    by_contra hne
    have hne' : j₁ ≠ j₂ := hne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one,
      hne'] at hfst
    omega
  have hnot : (α, β) ∉
      Finset.univ.image (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
      mul_one] at hfst
    omega
  have hsub : S ⊆ phaseMultiIndices d N := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨j, rfl⟩
    · exact mem_phaseMultiIndices.mpr (by dsimp; omega)
    · exact hmem_j j
  have hS_eq : ∑ p ∈ S, g p =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    rw [Finset.sum_insert hnot, Finset.sum_image (fun j₁ _ j₂ _ heq ↦ hinj heq)]
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hg_nn : ∀ p : (Fin d → ℕ) × (Fin d → ℕ), 0 ≤ g p := fun p ↦
    integral_nonneg fun q ↦ mul_nonneg
      ((mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd q.2).1)
      (sq_nonneg _)
  rw [hsum_eq, ← hS_eq, phaseNuNormSq_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hg_nn p)
    (torusSobolevConst_pos d).le

end PhaseNormsAndEmbeddings

/-! ### Section 3: Bounded Velocity Derivatives and Macroscopic Projection -/

section IntegratedCoerciveL

lemma IsPhaseSmooth.of_infty {d : ℕ} {k : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d ∞ h) : IsPhaseSmooth d k h :=
  hh.of_le (by simp)

lemma hasPhaseBoundedDerivs_of_infty {d : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d ∞ h)
    (hfin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤) (k : ℕ) :
    HasPhaseBoundedDerivs d k h :=
  HasPhaseBoundedDerivs.of_phaseSobolevENorm_lt_top (N := k + (d + 3)) le_rfl
    hh.of_infty (hfin (k + (d + 3)))

lemma hasBoundedVelDerivs_phasePartialDeriv {d : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d ∞ h) (hfin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤)
    (α β : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    HasBoundedVelDerivs d (phasePartialDeriv α β h x) := by
  refine ⟨contDiff_infty.mpr fun m ↦ ?_, fun β' ↦ ?_⟩
  · have hsm : IsPhaseSmooth d m (phasePartialDeriv α β h) :=
      IsPhaseSmooth.phasePartialDeriv_smooth α β hh.of_infty
    have hc := (hsm x).comp
      ((contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d)))).prodMk contDiff_id)
    simpa [Function.comp_def, toUnitAddTorus_zero] using hc
  · let N := (∑ i, β' i) + (∑ i, α i + ∑ i, β i) + 1
    have hbd := hasPhaseBoundedDerivs_of_infty hh hfin N
    obtain ⟨C, hC, hbd'⟩ := hbd.2 (0 + α) (β' + β) (by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.zero_apply, zero_add]; omega)
    refine ⟨C, hC, fun v ↦ ?_⟩
    rw [velOnlyMultiDeriv_eq_phasePartialDeriv,
      phasePartialDeriv_comp_phasePartialDeriv 0 β' α β hh.of_infty]
    exact hbd' x v

private lemma integrable_finset_sum_phase {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.add hfs).congr (.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_phase {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_phase s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_guoBasis_mul_guoBasis {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (j k : Fin (d + 2)) :
    Integrable (fun v ↦ guoBasis d j v * guoBasis d k v) volume :=
  integrable_mul_of_sq_integrable (measurable_guoBasis d j).aestronglyMeasurable
    (measurable_guoBasis d k).aestronglyMeasurable
    ((guoNuMem_guoBasis hd hγ₀ hγ₁ hb j).mem_l2 hd hγ₀ hγ₁ hb)
    ((guoNuMem_guoBasis hd hγ₀ hγ₁ hb k).mem_l2 hd hγ₀ hγ₁ hb)

lemma guoNuNormSq_guoMacroProj_le_sq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
        guoNuNormSq d γ b (guoMacroProj d g) ≤ C * ∫ v, (guoMacroProj d g v) ^ 2 := by
  have hC_j : ∀ j : Fin (d + 2), ∃ Cj : ℝ, 0 ≤ Cj ∧
      guoNuNormSq d γ b (guoBasis d j) ≤ Cj := fun j ↦
    ⟨guoNuNormSq d γ b (guoBasis d j), guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _, le_rfl⟩
  choose Cj hCj_nn hCj_le using hC_j
  let C : ℝ := ((d : ℝ) + 2) * ∑ j : Fin (d + 2), Cj j
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hCj_nn j)
  refine ⟨C, hC_nn, fun g ↦ ?_⟩
  let c : Fin (d + 2) → ℝ := fun j ↦ ∫ w, g w * guoBasis d j w
  have hP_def : ∀ v, guoMacroProj d g v = ∑ j : Fin (d + 2), c j * guoBasis d j v := fun _ ↦ rfl
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hnu_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  have hpt : ∀ v : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b v * (guoMacroProj d g v) ^ 2 ≤
        ((d : ℝ) + 2) * ∑ j : Fin (d + 2),
          (c j) ^ 2 * (guoCollisionFreq d γ b v * (guoBasis d j v) ^ 2) := fun v ↦ by
    have hsq_le : (guoMacroProj d g v) ^ 2 ≤ ((d : ℝ) + 2) *
        ∑ j : Fin (d + 2), (c j * guoBasis d j v) ^ 2 := by
      rw [hP_def v]
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] using
        (sq_sum_le_card_mul_sum_sq_phase Finset.univ
          (fun j : Fin (d + 2) ↦ c j * guoBasis d j v))
    calc guoCollisionFreq d γ b v * (guoMacroProj d g v) ^ 2
        ≤ guoCollisionFreq d γ b v *
            (((d : ℝ) + 2) * ∑ j : Fin (d + 2), (c j * guoBasis d j v) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (hnu_nn v)
      _ = ((d : ℝ) + 2) * ∑ j : Fin (d + 2),
            (c j) ^ 2 * (guoCollisionFreq d γ b v * (guoBasis d j v) ^ 2) := by
          rw [← mul_assoc, mul_comm (guoCollisionFreq d γ b v), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hP_nu := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb g
  have hterm_int : ∀ j : Fin (d + 2), Integrable (fun v ↦
      (c j) ^ 2 * (guoCollisionFreq d γ b v * (guoBasis d j v) ^ 2)) volume := fun j ↦
    (guoNuMem_guoBasis hd hγ₀ hγ₁ hb j).2.const_mul _
  have hmaj_int : Integrable (fun v ↦ ((d : ℝ) + 2) * ∑ j : Fin (d + 2),
      (c j) ^ 2 * (guoCollisionFreq d γ b v * (guoBasis d j v) ^ 2)) volume :=
    (integrable_finset_sum_phase Finset.univ fun j _ ↦ hterm_int j).const_mul _
  have hmono : guoNuNormSq d γ b (guoMacroProj d g) ≤
      ((d : ℝ) + 2) * ∑ j : Fin (d + 2), (c j) ^ 2 * guoNuNormSq d γ b (guoBasis d j) := by
    rw [guoNuNormSq_def]
    calc (∫ v, guoCollisionFreq d γ b v * (guoMacroProj d g v) ^ 2)
        ≤ ∫ v, ((d : ℝ) + 2) * ∑ j : Fin (d + 2),
            (c j) ^ 2 * (guoCollisionFreq d γ b v * (guoBasis d j v) ^ 2) :=
          integral_mono hP_nu.2 hmaj_int hpt
      _ = ((d : ℝ) + 2) * ∑ j : Fin (d + 2), (c j) ^ 2 * guoNuNormSq d γ b (guoBasis d j) := by
          rw [integral_const_mul, integral_finset_sum_phase Finset.univ fun j _ ↦ hterm_int j]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, guoNuNormSq_def]
  have hsum_sq_eq : (∫ v, (guoMacroProj d g v) ^ 2) = ∑ j : Fin (d + 2), (c j) ^ 2 := by
    have heq_sq : (fun v ↦ (guoMacroProj d g v) ^ 2) = fun v ↦
        ∑ j : Fin (d + 2), ∑ k : Fin (d + 2),
          (c j * c k) * (guoBasis d j v * guoBasis d k v) := by
      ext v
      rw [hP_def v, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_jk : ∀ j k : Fin (d + 2),
        Integrable (fun v ↦ (c j * c k) * (guoBasis d j v * guoBasis d k v)) volume :=
      fun j k ↦ (integrable_guoBasis_mul_guoBasis hd hγ₀ hγ₁ hb j k).const_mul _
    rw [heq_sq, integral_finset_sum_phase Finset.univ fun j _ ↦
      integrable_finset_sum_phase Finset.univ fun k _ ↦ hint_jk j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finset_sum_phase Finset.univ fun k _ ↦ hint_jk j k]
    have hinner : (fun k : Fin (d + 2) ↦
          ∫ v, (c j * c k) * (guoBasis d j v * guoBasis d k v)) =
        fun k ↦ if j = k then (c j) ^ 2 else 0 := by
      ext k
      rw [integral_const_mul, integral_guoBasis_mul_eq hd j k]
      split_ifs with hjk
      · subst hjk; ring
      · ring
    simp [hinner]
  have hcj_le : ∀ j : Fin (d + 2), (c j) ^ 2 ≤ ∫ v, (guoMacroProj d g v) ^ 2 := fun j ↦ by
    rw [hsum_sq_eq]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k)) (Finset.mem_univ j)
  refine hmono.trans ?_
  calc ((d : ℝ) + 2) * ∑ j : Fin (d + 2), (c j) ^ 2 * guoNuNormSq d γ b (guoBasis d j)
      ≤ ((d : ℝ) + 2) * ∑ j : Fin (d + 2), (∫ v, (guoMacroProj d g v) ^ 2) * Cj j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        exact mul_le_mul (hcj_le j) (hCj_le j)
          (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _) (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = C * ∫ v, (guoMacroProj d g v) ^ 2 := by
        rw [← Finset.mul_sum]; dsimp only [C]; ring

lemma guoMacroProj_nuNormSq_le {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
        AEStronglyMeasurable g volume →
        Integrable (fun v ↦ (g v) ^ 2) volume →
        guoNuNormSq d γ b (guoMacroProj d g) ≤ C * ∫ v, (g v) ^ 2 := by
  obtain ⟨C, hC_nn, hbd⟩ := guoNuNormSq_guoMacroProj_le_sq hd hγ₀ hγ₁ hb
  refine ⟨C, hC_nn, fun {g} hg_aem hg_l2 ↦ ?_⟩
  have hP_le : (∫ v, (guoMacroProj d g v) ^ 2) ≤ ∫ v, (g v) ^ 2 := by
    have hP_nu := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb g
    have hP_l2 : Integrable (fun v ↦ (guoMacroProj d g v) ^ 2) volume :=
      hP_nu.mem_l2 hd hγ₀ hγ₁ hb
    have hsub_l2 : Integrable (fun v ↦ (g v - guoMacroProj d g v) ^ 2) volume := by
      have hm : AEStronglyMeasurable (fun v ↦ g v - guoMacroProj d g v) volume :=
        hg_aem.sub hP_nu.1
      refine ((hg_l2.add hP_l2).const_mul 2).mono' (hm.pow 2) (.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (g v + guoMacroProj d g v)]
    have hcross_int : Integrable (fun v ↦ (g v - guoMacroProj d g v) * guoMacroProj d g v)
        volume :=
      integrable_mul_of_sq_integrable (hg_aem.sub hP_nu.1) hP_nu.1 hsub_l2 hP_l2
    have hg_basis_int : ∀ j : Fin (d + 2), Integrable (fun v ↦ g v * guoBasis d j v) volume :=
      fun j ↦ integrable_mul_of_sq_integrable hg_aem (measurable_guoBasis d j).aestronglyMeasurable
        hg_l2 ((guoNuMem_guoBasis hd hγ₀ hγ₁ hb j).mem_l2 hd hγ₀ hγ₁ hb)
    have hcross0 : (∫ v, (g v - guoMacroProj d g v) * guoMacroProj d g v) = 0 :=
      integral_sub_guoMacroProj_mul_guoMacroProj hd hg_basis_int
    have hpyth : (∫ v, (g v) ^ 2) =
        (∫ v, (g v - guoMacroProj d g v) ^ 2) + ∫ v, (guoMacroProj d g v) ^ 2 := by
      have hid1 : (fun v ↦ (g v) ^ 2) = fun v ↦
          ((g v - guoMacroProj d g v) ^ 2 + (guoMacroProj d g v) ^ 2) +
            2 * ((g v - guoMacroProj d g v) * guoMacroProj d g v) := by
        ext v; ring
      have hint12 : Integrable
          (fun v ↦ (g v - guoMacroProj d g v) ^ 2 + (guoMacroProj d g v) ^ 2) volume :=
        (hsub_l2.add hP_l2).congr (.of_forall fun _ ↦ rfl)
      rw [hid1, integral_add hint12 (hcross_int.const_mul 2),
        integral_add hsub_l2 hP_l2, integral_const_mul, hcross0, mul_zero, add_zero]
    linarith [integral_nonneg (μ := volume) fun v ↦ sq_nonneg (g v - guoMacroProj d g v)]
  exact (hbd g).trans (mul_le_mul_of_nonneg_left hP_le hC_nn)

end IntegratedCoerciveL

end MeasureTheory
