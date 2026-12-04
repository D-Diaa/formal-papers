/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianPerron

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra

/-!
# Perron Collar Barrier and Subadditive Comparison Bounds (under standard Lean axioms)

Under standard Lean axioms, comparison estimates for global Perron solutions
(`TauCeti.PDE.perronSol`) and local ball
viscosity solutions (`TauCeti.PDE.IsBallKHessianSol`) of the $k$-Hessian equation on bounded
uniformly $(k - 1)$-convex $C^2$ domains $\Omega \subseteq \mathbb{R}^{n+1}$ ($1 \le k \le n + 1$):

1. Uniform linear defining-function collar barrier (`TauCeti.PDE.perronSol_ge_collar_barrier`):
   upgrades an $L^\infty$ collar lower bound on `perronSol` to a linear defining-function barrier
   $A \Psi \le \mathrm{perronSol}$.
2. Global Perron subadditivity (`TauCeti.PDE.perronSol_add_le_of_le_add`): if
   $0 \le h \le h_1 + h_2$ on $\Omega$, then
   `perronSol k Ω h₁ + perronSol k Ω h₂ ≤ perronSol k Ω h` on $\overline{\Omega}$.
3. Local ball subadditive lower bound against the $k$-harmonic replacement
   (`TauCeti.PDE.isBallKHessianSol_subadd_ball_lower_bound`).

## Main declarations

* `TauCeti.PDE.perronSol_ge_collar_barrier`: uniform linear defining-function collar barrier for
  `perronSol`.
* `TauCeti.PDE.perronSol_add_le_of_le_add`: global subadditivity of `perronSol` under density
  dominance $h \le h_1 + h_2$.
* `TauCeti.PDE.isBallKHessianSol_subadd_ball_lower_bound`: local subadditive comparison against the
  $k$-harmonic replacement on balls.
-/

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff

namespace TauCeti.PDE

section PerronSubadditivity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

public section

/-- **Uniform linear collar barrier** for `perronSol`: if `perronSol k Ω h ≥ -M₁` on the collar
`{-c₃ ≤ Ψ}` where `h ≤ F_k[A Ψ]` and `M₁ ≤ A c₃`, then `A * Ψ ≤ perronSol k Ω h` on the collar. -/
theorem perronSol_ge_collar_barrier {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    {Ψ : E → ℝ} (hΨ_c2 : ContDiff ℝ 2 Ψ)
    (hΨ_zero : ∀ x ∈ frontier Ω, Ψ x = 0)
    (hΨ_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian Ψ x))
    {c₃ A M₁ : ℝ} (hA : 0 < A) (hM₁ : 0 ≤ M₁)
    {h : E → ℝ} (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    (hW_lo : ∀ x ∈ Ω, -c₃ ≤ Ψ x → -M₁ ≤ perronSol k Ω h x)
    (hA_deep : M₁ ≤ A * c₃)
    (hA_op : ∀ x ∈ Ω, -c₃ < Ψ x → h x ≤ kHessianOp k (fun y ↦ A * Ψ y) x) :
    ∀ x ∈ closure Ω, -c₃ ≤ Ψ x → A * Ψ x ≤ perronSol k Ω h x := by
  classical
  let W : E → ℝ := perronSol k Ω h
  have hW_sub := (isKHessianSubsol_iff k Ω h W).mp
    (isKHessianSubsol_perronSol hk1 hkN hΩ hh_cont hh_nn)
  have hW_cont : ContinuousOn W (closure Ω) := hW_sub.1
  have hW_fr : ∀ x ∈ frontier Ω, W x = 0 := fun _ hx ↦
    perronSol_eq_zero_frontier hk1 hkN hΩ hh_cont hh_nn hx
  have hW_lo_cl : ∀ x ∈ closure Ω, -c₃ ≤ Ψ x → -M₁ ≤ W x := fun x hx hΨx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact hW_lo x hxΩ hΨx
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
      rw [hW_fr x hxfr]; linarith
  let ψ : E → ℝ := fun x ↦ if -c₃ ≤ Ψ x then max (W x) (A * Ψ x) else W x
  have hψ_cont : ContinuousOn ψ (closure Ω) := by
    let F₁ : Set E := {x ∈ closure Ω | Ψ x ≤ -c₃}
    let F₂ : Set E := {x ∈ closure Ω | -c₃ ≤ Ψ x}
    have hF₁_cl : IsClosed F₁ :=
      isClosed_closure.inter (isClosed_le hΨ_c2.continuous continuous_const)
    have hF₂_cl : IsClosed F₂ :=
      isClosed_closure.inter (isClosed_le continuous_const hΨ_c2.continuous)
    have hunion : F₁ ∪ F₂ = closure Ω := by
      ext x; simp only [F₁, F₂, mem_union, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ (le_total (Ψ x) (-c₃)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
    have hcont₁ : ContinuousOn ψ F₁ := by
      refine (hW_cont.mono (fun x (hx : x ∈ F₁) ↦ hx.1)).congr fun x hx ↦ ?_
      dsimp only [ψ]
      by_cases hge : -c₃ ≤ Ψ x
      · simp only [hge, ↓reduceIte]
        have heq : Ψ x = -c₃ := le_antisymm hx.2 hge
        have hle : A * Ψ x ≤ W x := by
          have h1 := hW_lo_cl x hx.1 hge
          rw [heq]; linarith
        exact max_eq_left hle
      · simp only [hge, ↓reduceIte]
    have hcont₂ : ContinuousOn ψ F₂ := by
      have hmax_cont : ContinuousOn (fun x ↦ max (W x) (A * Ψ x)) F₂ :=
        (hW_cont.mono (fun x (hx : x ∈ F₂) ↦ hx.1)).sup
          (continuous_const.mul hΨ_c2.continuous).continuousOn
      refine hmax_cont.congr fun x hx ↦ ?_
      dsimp only [ψ]
      have hge : -c₃ ≤ Ψ x := hx.2
      simp only [hge, ↓reduceIte]
    rw [← hunion]
    exact hcont₁.union_of_isClosed hcont₂ hF₁_cl hF₂_cl
  have hψ_fr : ∀ x ∈ frontier Ω, ψ x ≤ 0 := fun x hx ↦ by
    dsimp only [ψ]
    rw [hΨ_zero x hx, hW_fr x hx, mul_zero]
    split_ifs <;> simp
  have hW_le_ψ : ∀ x : E, W x ≤ ψ x := fun x ↦ by
    dsimp only [ψ]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hψ_sub : IsKHessianSubsol k Ω h ψ := by
    refine (isKHessianSubsol_iff k Ω h ψ).mpr ⟨hψ_cont, hψ_fr, fun x₀ R hR hball x hx ↦ ?_⟩
    let v : E → ℝ := ballKHessianSol k x₀ R ψ h
    have hv : IsBallKHessianSol k x₀ R ψ h v :=
      isBallKHessianSol_ballKHessianSol hk1 hkN hR
        (hψ_cont.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
        (fun y hy ↦ hh_nn y (subset_closure (hball hy)))
    have hv_unp := isBallKHessianSol_iff.mp hv
    have hvW : IsBallKHessianSol k x₀ R W h (ballKHessianSol k x₀ R W h) :=
      isBallKHessianSol_ballKHessianSol hk1 hkN hR
        (hW_cont.mono (hball.trans subset_closure)) (hh_cont.mono (hball.trans subset_closure))
        (fun y hy ↦ hh_nn y (subset_closure (hball hy)))
    have hW_le_v : ∀ y ∈ closedBall x₀ R, W y ≤ v y := fun y hy ↦
      (hW_sub.2.2 x₀ R hR hball y hy).trans
        (isBallKHessianSol_mono hk1 hkN hR hvW hv (fun _ _ ↦ le_rfl) (fun q _ ↦ hW_le_ψ q) y hy)
    dsimp only [ψ]
    by_cases hge : -c₃ ≤ Ψ x
    · simp only [hge, ↓reduceIte]
      refine max_le (hW_le_v x hx) ?_
      by_cases hxs : x ∈ sphere x₀ R
      · change A * Ψ x ≤ v x
        rw [hv_unp.2.1 x hxs]; dsimp only [ψ]; simp only [hge, ↓reduceIte]; exact le_max_right _ _
      · have hxb : x ∈ ball x₀ R := by
          rw [mem_ball]; rw [mem_closedBall] at hx; rw [mem_sphere] at hxs
          exact lt_of_le_of_ne hx hxs
        by_cases hstrict : -c₃ < Ψ x
        · let D : Set E := ball x₀ R ∩ {y : E | -c₃ < Ψ y}
          have hDo : IsOpen D := isOpen_ball.inter (isOpen_lt continuous_const hΨ_c2.continuous)
          have hD_cl : closure D ⊆ closedBall x₀ R :=
            (closure_mono inter_subset_left).trans (by rw [closure_ball x₀ hR.ne'])
          have hD_ge : ∀ q ∈ closure D, -c₃ ≤ Ψ q := fun q hq ↦
            (isClosed_le continuous_const hΨ_c2.continuous).closure_subset_iff.mpr
              (fun y hy ↦ le_of_lt hy)
              (closure_mono (inter_subset_right : D ⊆ {y | -c₃ < Ψ y}) hq)
          have hfr_le : ∀ q ∈ frontier D, A * Ψ q ≤ v q := fun q hq ↦ by
            have hq_cl : q ∈ closedBall x₀ R := hD_cl hq.1
            have hq_ge : -c₃ ≤ Ψ q := hD_ge q hq.1
            by_cases hqb : q ∈ ball x₀ R
            · have hnot : ¬ (-c₃ < Ψ q) := fun hlt ↦ hq.2 (hDo.interior_eq.symm ▸ ⟨hqb, hlt⟩)
              have heq : Ψ q = -c₃ := le_antisymm (not_lt.mp hnot) hq_ge
              have h1 := hW_lo q (hball hq_cl) hq_ge
              have h2 := hW_le_v q hq_cl
              rw [heq]; linarith
            · have hqs : q ∈ sphere x₀ R := by
                rw [mem_sphere]; rw [mem_closedBall] at hq_cl; rw [mem_ball] at hqb
                exact le_antisymm hq_cl (not_lt.mp hqb)
              rw [hv_unp.2.1 q hqs]; dsimp only [ψ]; simp only [hq_ge, ↓reduceIte]
              exact le_max_right _ _
          have hk_ne : ((1 : ℝ) / k) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          have hbd : ∀ ε : ℝ, 0 < ε →
              A * Ψ x ≤ v x + 2 * ε + (1 / 2 : ℝ) *
                (ε / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := fun ε hε ↦ by
            obtain ⟨_, g', w, _, _, _, hw_cont, hw_c4, hw_adm, hw_pde, _, hw_app⟩ :=
              hv_unp.2.2 ε hε
            have hstab := kHessian_classical_stability hk1 hkN hR hDo hD_cl
              (u := fun y ↦ A * Ψ y) (v := w)
              (contDiff_const.mul hΨ_c2).contDiffOn
              (continuous_const.mul hΨ_c2.continuous).continuousOn
              ((hw_c4.of_le (by norm_num)).mono inter_subset_left) (hw_cont.mono hD_cl)
              (fun y hy ↦ by
                rw [hessianMatrix_const_mul_on hDo hy hΨ_c2.contDiffOn A]
                exact (hΨ_adm y (hball (ball_subset_closedBall hy.1))).smulPV hA.le)
              (fun y hy ↦ (hw_adm y hy.1).isKAdmissible)
              (C := ε) (δ := ε) hε.le
              (fun y hy ↦ by
                rw [hw_pde y hy.1]
                have h1 := (abs_lt.mp (hw_app y (ball_subset_closedBall hy.1)).2.1).2
                have h2 := hA_op y (hball (ball_subset_closedBall hy.1)) hy.2
                linarith)
              (fun q hq ↦ by
                have h1 := (abs_lt.mp (hw_app q (hD_cl hq.1)).2.2).1
                linarith [hfr_le q hq])
              x (subset_closure ⟨hxb, hstrict⟩)
            have hx1 := (abs_lt.mp (hw_app x hx).2.2).2
            linarith
          have hlim : Tendsto (fun t : ℝ ↦ v x + 2 * t + (1 / 2 : ℝ) *
                (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)
              (𝓝[>] 0) (𝓝 (v x)) := by
            have hc : Continuous (fun t : ℝ ↦ v x + 2 * t + (1 / 2 : ℝ) *
                (t / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) :=
              (continuous_const.add (continuous_const.mul continuous_id)).add
                ((continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
                  (continuous_id.div_const _))).mul continuous_const)
            have h0 : v x + 2 * (0 : ℝ) + (1 / 2 : ℝ) *
                ((0 : ℝ) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 = v x := by
              simp only [zero_div, Real.zero_rpow hk_ne, mul_zero, zero_mul, add_zero]
            have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            rwa [h0] at ht
          exact ge_of_tendsto hlim
            (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hbd t ht)
        · have heq : Ψ x = -c₃ := le_antisymm (not_lt.mp hstrict) hge
          have h1 := hW_lo x (hball hx) hge
          have h2 := hW_le_v x hx
          rw [heq]; linarith
    · simp only [hge, ↓reduceIte]
      exact hW_le_v x hx
  intro x hx hΨx
  have hle :=
    le_perronSol_of_isKHessianSubsol hk1 hkN hΩ.isOpen hΩ.isBounded hh_cont hh_nn hψ_sub hx
  dsimp only [ψ] at hle
  simp only [hΨx, ↓reduceIte] at hle
  exact (le_max_right _ _).trans hle

/-- **Global Perron subadditivity**: if $0 \le h \le h_1 + h_2$ on $\Omega$ for continuous
nonnegative densities on $\overline{\Omega}$, then
`perronSol k Ω h₁ + perronSol k Ω h₂ ≤ perronSol k Ω h` on $\overline{\Omega}$. -/
theorem perronSol_add_le_of_le_add {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    {h h₁ h₂ : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hh_nn : ∀ x ∈ closure Ω, 0 ≤ h x)
    (hh₁_cont : ContinuousOn h₁ (closure Ω)) (hh₁_nn : ∀ x ∈ closure Ω, 0 ≤ h₁ x)
    (hh₂_cont : ContinuousOn h₂ (closure Ω)) (hh₂_nn : ∀ x ∈ closure Ω, 0 ≤ h₂ x)
    (hle : ∀ x ∈ Ω, h x ≤ h₁ x + h₂ x) :
    ∀ x ∈ closure Ω, perronSol k Ω h₁ x + perronSol k Ω h₂ x ≤ perronSol k Ω h x := by
  let W₁ : E → ℝ := perronSol k Ω h₁
  let W₂ : E → ℝ := perronSol k Ω h₂
  have hW₁_cont : ContinuousOn W₁ (closure Ω) := continuousOn_perronSol hk1 hkN hΩ hh₁_cont hh₁_nn
  have hW₂_cont : ContinuousOn W₂ (closure Ω) := continuousOn_perronSol hk1 hkN hΩ hh₂_cont hh₂_nn
  have hW₁_fr : ∀ x ∈ frontier Ω, W₁ x = 0 := fun _ hx ↦
    perronSol_eq_zero_frontier hk1 hkN hΩ hh₁_cont hh₁_nn hx
  have hW₂_fr : ∀ x ∈ frontier Ω, W₂ x = 0 := fun _ hx ↦
    perronSol_eq_zero_frontier hk1 hkN hΩ hh₂_cont hh₂_nn hx
  have hsub : IsKHessianSubsol k Ω h (fun x ↦ W₁ x + W₂ x) := by
    refine (isKHessianSubsol_iff k Ω h (fun x ↦ W₁ x + W₂ x)).mpr
      ⟨hW₁_cont.add hW₂_cont, fun x hx ↦ by rw [hW₁_fr x hx, hW₂_fr x hx, add_zero],
      fun x₀ R hR hball x hx ↦ ?_⟩
    let v : E → ℝ := ballKHessianSol k x₀ R (fun y ↦ W₁ y + W₂ y) h
    have hv : IsBallKHessianSol k x₀ R (fun y ↦ W₁ y + W₂ y) h v :=
      isBallKHessianSol_ballKHessianSol hk1 hkN hR
        ((hW₁_cont.add hW₂_cont).mono (hball.trans subset_closure))
        (hh_cont.mono (hball.trans subset_closure))
        (fun y hy ↦ hh_nn y (subset_closure (hball hy)))
    have hW₁_b : IsBallKHessianSol k x₀ R W₁ h₁ W₁ :=
      isBallKHessianSol_perronSol hk1 hkN hΩ hh₁_cont hh₁_nn hR hball
    have hW₂_b : IsBallKHessianSol k x₀ R W₂ h₂ W₂ :=
      isBallKHessianSol_perronSol hk1 hkN hΩ hh₂_cont hh₂_nn hR hball
    have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
    have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
    have hk_ne : ((1 : ℝ) / k) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hbd : ∀ ε : ℝ, 0 < ε →
        W₁ x + W₂ x ≤ v x + 6 * ε + (1 / 2 : ℝ) *
          ((3 * ε) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := fun ε hε ↦ by
      obtain ⟨_, g₁', w₁, _, _, _, hw₁_cont, hw₁_c4, hw₁_adm, hw₁_pde, _, hw₁_app⟩ :=
        (isBallKHessianSol_iff.mp hW₁_b).2.2 ε hε
      obtain ⟨_, g₂', w₂, _, _, _, hw₂_cont, hw₂_c4, hw₂_adm, hw₂_pde, _, hw₂_app⟩ :=
        (isBallKHessianSol_iff.mp hW₂_b).2.2 ε hε
      obtain ⟨φ', g', w, _, _, _, hw_cont, hw_c4, hw_adm, hw_pde, hw_bdry, hw_app⟩ :=
        (isBallKHessianSol_iff.mp hv).2.2 ε hε
      have hstab := kHessian_classical_stability hk1 hkN hR isOpen_ball (by rw [hcl])
        (u := fun y ↦ w₁ y + w₂ y) (v := w)
        ((hw₁_c4.of_le (by norm_num)).add (hw₂_c4.of_le (by norm_num)))
        (by rw [hcl]; exact hw₁_cont.add hw₂_cont)
        (hw_c4.of_le (by norm_num)) (by rwa [hcl])
        (fun y hy ↦ (kHessianOp_add_ge hk1 hkN isOpen_ball hy (hw₁_c4.of_le (by norm_num))
          (hw₂_c4.of_le (by norm_num)) (hw₁_adm y hy).isKAdmissible
          (hw₂_adm y hy).isKAdmissible).1)
        (fun y hy ↦ (hw_adm y hy).isKAdmissible)
        (C := 3 * ε) (δ := 3 * ε) (by linarith)
        (fun y hy ↦ by
          have hge := (kHessianOp_add_ge hk1 hkN isOpen_ball hy (hw₁_c4.of_le (by norm_num))
            (hw₂_c4.of_le (by norm_num)) (hw₁_adm y hy).isKAdmissible
            (hw₂_adm y hy).isKAdmissible).2
          rw [hw₁_pde y hy, hw₂_pde y hy] at hge
          rw [hw_pde y hy]
          have h1 := (abs_lt.mp (hw₁_app y (ball_subset_closedBall hy)).2.1).1
          have h2 := (abs_lt.mp (hw₂_app y (ball_subset_closedBall hy)).2.1).1
          have h3 := (abs_lt.mp (hw_app y (ball_subset_closedBall hy)).2.1).2
          have h4 := hle y (hball (ball_subset_closedBall hy))
          linarith)
        (fun q hq ↦ by
          rw [hfr] at hq
          rw [hw_bdry q hq]
          have h1 := (abs_lt.mp (hw₁_app q (sphere_subset_closedBall hq)).2.2).2
          have h2 := (abs_lt.mp (hw₂_app q (sphere_subset_closedBall hq)).2.2).2
          have h3 := (abs_lt.mp (hw_app q (sphere_subset_closedBall hq)).1).1
          linarith)
        x (by rwa [hcl])
      have hx1 := (abs_lt.mp (hw₁_app x hx).2.2).1
      have hx2 := (abs_lt.mp (hw₂_app x hx).2.2).1
      have hx3 := (abs_lt.mp (hw_app x hx).2.2).2
      linarith
    have hlim : Tendsto (fun t : ℝ ↦ v x + 6 * t + (1 / 2 : ℝ) *
          ((3 * t) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)
        (𝓝[>] 0) (𝓝 (v x)) := by
      have hc : Continuous (fun t : ℝ ↦ v x + 6 * t + (1 / 2 : ℝ) *
          ((3 * t) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) :=
        (continuous_const.add (continuous_const.mul continuous_id)).add
          ((continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
            ((continuous_const.mul continuous_id).div_const _))).mul continuous_const)
      have h0 : v x + 6 * (0 : ℝ) + (1 / 2 : ℝ) *
          ((3 * (0 : ℝ)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 = v x := by
        simp only [mul_zero, zero_div, Real.zero_rpow hk_ne, zero_mul, add_zero]
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [h0] at ht
    exact ge_of_tendsto hlim
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hbd t ht)
  exact fun _ hx ↦ le_perronSol_of_isKHessianSubsol hk1 hkN hΩ.isOpen hΩ.isBounded hh_cont hh_nn
    hsub hx

/-- **Subadditive ball comparison against the $k$-harmonic replacement**: if $v$ solves
$F_k[v] = h$ with trace $\psi$, $h_0$ solves $F_k[h_0] = 0$ with trace $\psi$, $v_1$ solves
$F_k[v_1] = h_1$ with trace $\varphi_1 \le 0$, $q \in C^2(B_R(x_0)) \cap C(\overline{B_R(x_0)})$
is $k$-admissible with $q \le 0$ on $\partial B_R(x_0)$, and $0 \le h \le F_k[q] + h_1$, then
$h_0 + q + v_1 \le v \le h_0$ on $\overline{B_R(x_0)}$. -/
theorem isBallKHessianSol_subadd_ball_lower_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {ψ h v h₀ φ₁ h₁ v₁ q : E → ℝ}
    (hv : IsBallKHessianSol k x₀ R ψ h v) (hh₀ : IsBallKHessianSol k x₀ R ψ 0 h₀)
    (hv₁ : IsBallKHessianSol k x₀ R φ₁ h₁ v₁)
    (hh_nn : ∀ x ∈ ball x₀ R, 0 ≤ h x)
    (hq_c2 : ContDiffOn ℝ 2 q (ball x₀ R)) (hq_cont : ContinuousOn q (closedBall x₀ R))
    (hq_adm : ∀ x ∈ ball x₀ R, IsKAdmissibleMatrix k (euclidHessian q x))
    (hq_fr : ∀ y ∈ sphere x₀ R, q y ≤ 0)
    (hφ₁_fr : ∀ y ∈ sphere x₀ R, φ₁ y ≤ 0)
    (hh_le : ∀ x ∈ ball x₀ R, h x ≤ kHessianOp k q x + h₁ x) :
    ∀ x ∈ closedBall x₀ R, h₀ x + q x + v₁ x ≤ v x ∧ v x ≤ h₀ x := by
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hk_ne : ((1 : ℝ) / k) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  intro x hx
  refine ⟨?_, isBallKHessianSol_mono hk1 hkN hR hv hh₀ hh_nn (fun _ _ ↦ le_rfl) x hx⟩
  have hbd : ∀ ε : ℝ, 0 < ε →
      h₀ x + q x + v₁ x ≤ v x + 6 * ε + (1 / 2 : ℝ) *
        ((2 * ε) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 := fun ε hε ↦ by
    obtain ⟨_, _, w₀, _, _, _, hw₀_cont, hw₀_c4, hw₀_adm, _, hw₀_bdry, hw₀_app⟩ :=
      (isBallKHessianSol_iff.mp hh₀).2.2 ε hε
    obtain ⟨_, _, w₁, _, _, _, hw₁_cont, hw₁_c4, hw₁_adm, hw₁_pde, hw₁_bdry, hw₁_app⟩ :=
      (isBallKHessianSol_iff.mp hv₁).2.2 ε hε
    obtain ⟨_, _, w, _, _, _, hw_cont, hw_c4, hw_adm, hw_pde, hw_bdry, hw_app⟩ :=
      (isBallKHessianSol_iff.mp hv).2.2 ε hε
    have hstab := kHessian_classical_stability hk1 hkN hR isOpen_ball (by rw [hcl])
      (u := fun y ↦ w₀ y + (q y + w₁ y)) (v := w)
      ((hw₀_c4.of_le (by norm_num)).add (hq_c2.add (hw₁_c4.of_le (by norm_num))))
      (by rw [hcl]; exact hw₀_cont.add (hq_cont.add hw₁_cont))
      (hw_c4.of_le (by norm_num)) (by rwa [hcl])
      (fun y hy ↦ by
        have h12 := (kHessianOp_add_ge hk1 hkN isOpen_ball hy hq_c2 (hw₁_c4.of_le (by norm_num))
          (hq_adm y hy) (hw₁_adm y hy).isKAdmissible).1
        exact (kHessianOp_add_ge hk1 hkN isOpen_ball hy (hw₀_c4.of_le (by norm_num))
          (hq_c2.add (hw₁_c4.of_le (by norm_num))) (hw₀_adm y hy).isKAdmissible h12).1)
      (fun y hy ↦ (hw_adm y hy).isKAdmissible)
      (C := 3 * ε) (δ := 2 * ε) (by linarith)
      (fun y hy ↦ by
        have h12 := kHessianOp_add_ge hk1 hkN isOpen_ball hy hq_c2 (hw₁_c4.of_le (by norm_num))
          (hq_adm y hy) (hw₁_adm y hy).isKAdmissible
        have hall := kHessianOp_add_ge hk1 hkN isOpen_ball hy (hw₀_c4.of_le (by norm_num))
          (hq_c2.add (hw₁_c4.of_le (by norm_num))) (hw₀_adm y hy).isKAdmissible h12.1
        have hw₀_nn : 0 ≤ kHessianOp k w₀ y := by
          rw [kHessianOp_def]
          exact ((isKAdmissibleMatrix_iff k _).mp (hw₀_adm y hy).isKAdmissible).2 k hk1 le_rfl
        rw [hw₁_pde y hy] at h12
        rw [hw_pde y hy]
        have h1 := (abs_lt.mp (hw₁_app y (ball_subset_closedBall hy)).2.1).1
        have h2 := (abs_lt.mp (hw_app y (ball_subset_closedBall hy)).2.1).2
        have h3 := hh_le y hy
        linarith [h12.2, hall.2])
      (fun y hy ↦ by
        rw [hfr] at hy
        rw [hw₀_bdry y hy, hw₁_bdry y hy, hw_bdry y hy]
        have h1 := (abs_lt.mp (hw₀_app y (sphere_subset_closedBall hy)).1).2
        have h2 := (abs_lt.mp (hw₁_app y (sphere_subset_closedBall hy)).1).2
        have h3 := (abs_lt.mp (hw_app y (sphere_subset_closedBall hy)).1).1
        have h4 := hq_fr y hy
        have h5 := hφ₁_fr y hy
        linarith)
      x (by rwa [hcl])
    have hx0 := (abs_lt.mp (hw₀_app x hx).2.2).1
    have hx1 := (abs_lt.mp (hw₁_app x hx).2.2).1
    have hx2 := (abs_lt.mp (hw_app x hx).2.2).2
    linarith
  have hlim : Tendsto (fun t : ℝ ↦ v x + 6 * t + (1 / 2 : ℝ) *
        ((2 * t) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2)
      (𝓝[>] 0) (𝓝 (v x)) := by
    have hc : Continuous (fun t : ℝ ↦ v x + 6 * t + (1 / 2 : ℝ) *
        ((2 * t) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2) :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        ((continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
          ((continuous_const.mul continuous_id).div_const _))).mul continuous_const)
    have h0 : v x + 6 * (0 : ℝ) + (1 / 2 : ℝ) *
        ((2 * (0 : ℝ)) / (Nat.choose (n + 1) k : ℝ)) ^ ((1 : ℝ) / k) * R ^ 2 = v x := by
      simp only [mul_zero, zero_div, Real.zero_rpow hk_ne, zero_mul, add_zero]
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at ht
  exact ge_of_tendsto hlim
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hbd t ht)

end

end PerronSubadditivity

end TauCeti.PDE
