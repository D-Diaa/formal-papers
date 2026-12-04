module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.FreeBoundary.BoundaryHolder
import PaperLib.Analysis.FreeBoundary.SmoothDomain
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Morse.Basic
import TauCeti.Analysis.Calculus.Morse.Generic
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Fursikov--Imanuvilov Global Morse Carleman Phase Functions

This module proves Fursikov--Imanuvilov (1996, Ch. 1, Lemma 1.1) and Imanuvilov (1995) in every
dimension $n \ge 1$: for any smooth bounded connected domain $\Omega \subset \mathbb{R}^n$, any
nonempty relatively open boundary observation patch $\Gamma \subseteq \partial\Omega$, and any
compact subset $K \subseteq \Omega \cup \Gamma$, there exists a global $C^4$ (in fact $C^\infty$)
weight function $d : \mathbb{R}^n \to \mathbb{R}$ satisfying:

* uniform non-degeneracy $\|\nabla d(x)\| \ge c_d > 0$ on $\overline{\Omega}$,
* strict positivity $d(x) > 0$ on $\Omega \cup K$, and
* homogeneous Dirichlet vanishing $d(x) = 0$ on $\partial\Omega \setminus \Gamma$.

## Main declarations

* `ParabolicInverseSource.exists_Ioo_of_isSmoothConnectedDomain_oneDim`: every one-dimensional
  smooth bounded connected domain in `EuclideanSpace ℝ (Fin 1)` is a bounded open interval
  `{x | a < x 0 ∧ x 0 < b}` with `a < b`.
* `ParabolicInverseSource.exists_fursikov_imanuvilov_morsePhase`: constructs the global
  boundary-adapted critical-point-free Morse weight `d` and gradient lower bound `c_d > 0` for all
  `1 ≤ n`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

namespace ParabolicInverseSource

/-! ### One-Dimensional Domain Classification and Phase Construction -/

section OneDim

/-- Every one-dimensional smooth bounded connected domain $\Omega \subset \mathbb{R}^1$ is a
nonempty bounded open interval $\{x \mid a < x_0 < b\}$ with $a < b$. -/
theorem exists_Ioo_of_isSmoothConnectedDomain_oneDim
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) :
    ∃ a b : ℝ, a < b ∧ Ω = {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin 1), e x = x 0 := fun _ ↦ rfl
  let S : Set ℝ := e '' Ω
  have hS_open : IsOpen S := e.isOpenMap _ hΩ.isOpen
  have hS_ne : S.Nonempty := hΩ.nonempty.image e
  have hS_conn : IsConnected S := hΩ.isConnected.image e e.continuous.continuousOn
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨R, fun y ⟨x, hx, hyx⟩ ↦ ?_⟩
    subst hyx
    have hx_norm : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hx
    have hx0 : |x 0| = ‖x‖ := by
      have hsq : |x 0| ^ 2 = ‖x‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
      nlinarith [abs_nonneg (x 0), norm_nonneg x]
    simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs, he_apply, hx0] using hx_norm
  have hS_low : BddBelow S := hS_bdd.bddBelow
  have hS_up : BddAbove S := hS_bdd.bddAbove
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have ⟨y₀, hy₀⟩ := hS_ne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hS_open y₀ hy₀
  have hy_low : a ≤ y₀ - r / 2 := csInf_le hS_low (hr_ball (by
    rw [mem_ball, Real.dist_eq, show y₀ - r / 2 - y₀ = -(r / 2) by ring, abs_neg,
      abs_of_pos (half_pos hr_pos)]
    linarith))
  have hy_up : y₀ + r / 2 ≤ b := le_csSup hS_up (hr_ball (by
    rw [mem_ball, Real.dist_eq, show y₀ + r / 2 - y₀ = r / 2 by ring,
      abs_of_pos (half_pos hr_pos)]
    linarith))
  have hab : a < b := by linarith
  refine ⟨a, b, hab, ?_⟩
  have hS_eq : S = Ioo a b := by
    ext y
    constructor
    · intro hy
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hS_open y hy
      have hy_minus : y - δ / 2 ∈ S := hδ_ball (by
        rw [mem_ball, Real.dist_eq, show y - δ / 2 - y = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        linarith)
      have hy_plus : y + δ / 2 ∈ S := hδ_ball (by
        rw [mem_ball, Real.dist_eq, show y + δ / 2 - y = δ / 2 by ring,
          abs_of_pos (half_pos hδ_pos)]
        linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hS_low hy_minus) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hS_up hy_plus)⟩
    · intro ⟨hay, hyb⟩
      obtain ⟨y₁, hy₁, hy₁_lt⟩ := (csInf_lt_iff hS_low hS_ne).mp hay
      obtain ⟨y₂, hy₂, hy₂_gt⟩ := (lt_csSup_iff hS_up hS_ne).mp hyb
      exact hS_conn.isPreconnected.ordConnected.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩
  ext x
  have hxS : x ∈ Ω ↔ e x ∈ S := e.injective.mem_set_image.symm
  rw [hxS, hS_eq]
  rfl

private lemma morsePhase_oneDim
    {Ω Γ K : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    (hΓ_ne : Γ.Nonempty)
    (hΓ_open : ∃ U_Γ : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω)
    (hK_sub : K ⊆ Ω ∪ Γ) :
    ∃ (d : EuclideanSpace ℝ (Fin 1) → ℝ) (c_d : ℝ),
      ContDiff ℝ 4 d ∧ 0 < c_d ∧
      (∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖) ∧
      (∀ x ∈ Ω ∪ K, 0 < d x) ∧
      (∀ x ∈ frontier Ω \ Γ, d x = 0) := by
  obtain ⟨a, b, hab, hΩ_eq⟩ := exists_Ioo_of_isSmoothConnectedDomain_oneDim hΩ
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin 1), e x = x 0 := fun _ ↦ rfl
  have hΩ_pre : Ω = e ⁻¹' Ioo a b := by rw [hΩ_eq]; rfl
  have hcl_eq : closure Ω = {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
    rw [hΩ_pre, ← e.preimage_closure, closure_Ioo hab.ne]
    rfl
  have hfr_eq : frontier Ω = {x : EuclideanSpace ℝ (Fin 1) | x 0 = a ∨ x 0 = b} := by
    rw [hΩ_pre, ← e.preimage_frontier, frontier_Ioo hab]
    rfl
  rcases hΓ_open with ⟨_, _, hΓ_eq⟩
  have hΓ_sub : Γ ⊆ frontier Ω := hΓ_eq ▸ inter_subset_right
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hgrad_p₀_add : ∀ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖gradient (fun y ↦ y 0 + c) x‖ = 1 := fun c x ↦ by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 + c) = fun y ↦ p₀ y + c := rfl
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 + c) p₀ x := by
      simpa [hfn] using p₀.hasFDerivAt.add_const c
    rw [gradient, hfd.fderiv]
    have hnorm_p0 : ‖p₀‖ = 1 := by
      have hp0_eq : p₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.single (0 : Fin 1) 1) := by
        ext y
        simp [p₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      rw [hp0_eq, LinearIsometryEquiv.norm_map]
      simp
    rwa [LinearIsometryEquiv.norm_map]
  have hgrad_sub_p₀ : ∀ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖gradient (fun y ↦ c - y 0) x‖ = 1 := fun c x ↦ by
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ c - y 0) (-p₀) x :=
      ((hasFDerivAt_const c x).sub p₀.hasFDerivAt).congr_fderiv (zero_sub p₀)
    rw [gradient, hfd.fderiv, LinearIsometryEquiv.norm_map, norm_neg]
    have hnorm_p0 : ‖p₀‖ = 1 := by
      have hp0_eq : p₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.single (0 : Fin 1) 1) := by
        ext y
        simp [p₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      rw [hp0_eq, LinearIsometryEquiv.norm_map]
      simp
    exact hnorm_p0
  let ptA : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) a
  let ptB : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) b
  have hptA_val : ptA 0 = a := by simp [ptA]
  have hptB_val : ptB 0 = b := by simp [ptB]
  by_cases hA : ptA ∈ Γ
  · by_cases hB : ptB ∈ Γ
    · refine ⟨fun x ↦ x 0 + (1 - a), 1,
        (p₀.contDiff.add contDiff_const).of_le le_top, zero_lt_one,
        fun x _ ↦ le_of_eq (hgrad_p₀_add (1 - a) x).symm, ?_, ?_⟩
      · intro x hx
        have hx_cl : x ∈ closure Ω := by
          rcases hx with hxΩ | hxK
          · exact subset_closure hxΩ
          · rcases hK_sub hxK with hxΩ | hxΓ
            · exact subset_closure hxΩ
            · exact frontier_subset_closure (hΓ_sub hxΓ)
        rw [hcl_eq] at hx_cl
        linarith [hx_cl.1]
      · intro x ⟨hx_fr, hx_not⟩
        exfalso
        rw [hfr_eq] at hx_fr
        rcases hx_fr with hxa | hxb
        · have hxA : x = ptA := by ext i; fin_cases i; exact hxa.trans hptA_val.symm
          exact hx_not (hxA ▸ hA)
        · have hxB : x = ptB := by ext i; fin_cases i; exact hxb.trans hptB_val.symm
          exact hx_not (hxB ▸ hB)
    · refine ⟨fun x ↦ b - x 0, 1,
        (contDiff_const.sub p₀.contDiff).of_le le_top, zero_lt_one,
        fun x _ ↦ le_of_eq (hgrad_sub_p₀ b x).symm, ?_, ?_⟩
      · intro x hx
        rcases hx with hxΩ | hxK
        · rw [hΩ_eq] at hxΩ; exact sub_pos.mpr hxΩ.2
        · rcases hK_sub hxK with hxΩ | hxΓ
          · rw [hΩ_eq] at hxΩ; exact sub_pos.mpr hxΩ.2
          · have hx_fr := hΓ_sub hxΓ
            rw [hfr_eq] at hx_fr
            rcases hx_fr with hxa | hxb
            · linarith
            · exfalso
              have hxB : x = ptB := by ext i; fin_cases i; exact hxb.trans hptB_val.symm
              exact hB (hxB ▸ hxΓ)
      · intro x ⟨hx_fr, hx_not⟩
        rw [hfr_eq] at hx_fr
        rcases hx_fr with hxa | hxb
        · exfalso
          have hxA : x = ptA := by ext i; fin_cases i; exact hxa.trans hptA_val.symm
          exact hx_not (hxA ▸ hA)
        · linarith
  · have hB : ptB ∈ Γ := by
      obtain ⟨x, hxΓ⟩ := hΓ_ne
      have hx_fr := hΓ_sub hxΓ
      rw [hfr_eq] at hx_fr
      rcases hx_fr with hxa | hxb
      · exfalso
        have hxA : x = ptA := by ext i; fin_cases i; exact hxa.trans hptA_val.symm
        exact hA (hxA ▸ hxΓ)
      · have hxB : x = ptB := by ext i; fin_cases i; exact hxb.trans hptB_val.symm
        exact hxB ▸ hxΓ
    refine ⟨fun x ↦ x 0 + (-a), 1,
      (p₀.contDiff.add contDiff_const).of_le le_top, zero_lt_one,
      fun x _ ↦ le_of_eq (hgrad_p₀_add (-a) x).symm, ?_, ?_⟩
    · intro x hx
      rcases hx with hxΩ | hxK
      · rw [hΩ_eq] at hxΩ; linarith [hxΩ.1]
      · rcases hK_sub hxK with hxΩ | hxΓ
        · rw [hΩ_eq] at hxΩ; linarith [hxΩ.1]
        · have hx_fr := hΓ_sub hxΓ
          rw [hfr_eq] at hx_fr
          rcases hx_fr with hxa | hxb
          · exfalso
            have hxA : x = ptA := by ext i; fin_cases i; exact hxa.trans hptA_val.symm
            exact hA (hxA ▸ hxΓ)
          · linarith
    · intro x ⟨hx_fr, hx_not⟩
      rw [hfr_eq] at hx_fr
      rcases hx_fr with hxa | hxb
      · linarith
      · exfalso
        have hxB : x = ptB := by ext i; fin_cases i; exact hxb.trans hptB_val.symm
        exact hx_not (hxB ▸ hB)

end OneDim

/-! ### Topological Connectivity After Point Removals and Transitive Flows ($n \ge 2$) -/

section FlowPushing

private lemma nonempty_exists_notMem_finset {n : ℕ} (hn : 1 ≤ n)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_open : IsOpen B) (hB_ne : B.Nonempty)
    (G : Finset (EuclideanSpace ℝ (Fin n))) :
    ∃ q ∈ B, q ∉ G := by
  obtain ⟨y, hy⟩ := hB_ne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hB_open y hy
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ y + (r / ((k : ℝ) + 2)) • e₀
  have hseq_inj : Function.Injective seq := by
    intro k₁ k₂ heq
    have hsub : ((r / ((k₁ : ℝ) + 2)) - (r / ((k₂ : ℝ) + 2))) • e₀ = 0 := by
      have h0 : seq k₁ - seq k₂ = 0 := sub_eq_zero.mpr heq
      dsimp only [seq] at h0
      rw [show (y + (r / ((k₁ : ℝ) + 2)) • e₀) - (y + (r / ((k₂ : ℝ) + 2)) • e₀) =
        ((r / ((k₁ : ℝ) + 2)) - (r / ((k₂ : ℝ) + 2))) • e₀ by module] at h0
      exact h0
    rcases smul_eq_zero.mp hsub with hcoef | he0
    · have hk_eq : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
        have h1 : r / ((k₁ : ℝ) + 2) = r / ((k₂ : ℝ) + 2) := sub_eq_zero.mp hcoef
        have hd1 : (k₁ : ℝ) + 2 ≠ 0 := by positivity
        have hd2 : (k₂ : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hr_pos.ne'] at h1
        linarith
      have hk_nat : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
      exact Nat.cast_injective hk_nat
    · exfalso; have := congrArg norm he0; rw [he₀, norm_zero] at this; norm_num at this
  have hnot : ¬ ∀ k ∈ Finset.range (G.card + 1), seq k ∈ G := by
    intro hall
    have hinjOn : Set.InjOn seq ↑(Finset.range (G.card + 1)) := fun i _ j _ h ↦ hseq_inj h
    have hcard_eq : (Finset.image seq (Finset.range (G.card + 1))).card = G.card + 1 := by
      rw [Finset.card_image_of_injOn hinjOn, Finset.card_range]
    have hsub : Finset.image seq (Finset.range (G.card + 1)) ⊆ G := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      exact hall k hk
    have hle := Finset.card_le_card hsub
    omega
  push Not at hnot
  obtain ⟨k, _, hkG⟩ := hnot
  refine ⟨seq k, hr_ball ?_, hkG⟩
  rw [mem_ball, dist_eq_norm, show seq k - y = (r / ((k : ℝ) + 2)) • e₀ by dsimp [seq]; module,
    norm_smul, Real.norm_eq_abs, he₀, mul_one, abs_of_pos (by positivity),
    div_lt_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

private lemma isConnected_ball_sdiff_center {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r \ {c}) := by
  let E := EuclideanSpace ℝ (Fin n)
  let half : ℝ := r / 2
  have hhalf_pos : 0 < half := half_pos hr
  have hhalf_lt : half < r := half_lt_self hr
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let p₀ : E := c + half • e₀
  have hp₀_mem : p₀ ∈ Metric.ball c r \ {c} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, show p₀ - c = half • e₀ by dsimp [p₀]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos hhalf_pos, he₀_norm, mul_one]
      exact hhalf_lt
    · intro heq
      have h0 : half • e₀ = 0 := by
        have := sub_eq_zero.mpr heq
        dsimp only [p₀] at this
        rwa [add_sub_cancel_left] at this
      have := congrArg norm h0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhalf_pos, he₀_norm, mul_one, norm_zero] at this
      linarith
  have hseg_ray : ∀ x ∈ Metric.ball c r \ {c},
      let y : E := c + (half / ‖x - c‖) • (x - c)
      JoinedIn (Metric.ball c r \ {c}) x y := by
    intro x ⟨hx_ball, hx_ne⟩ y
    have hxn : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
    have hx_lt : ‖x - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hx_ball
    let γ : Path x y :=
      { toFun := fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    refine ⟨γ, fun t ↦ ?_⟩
    let α : ℝ := (1 - (t : ℝ)) + (t : ℝ) * (half / ‖x - c‖)
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hα_pos : 0 < α := by
      have hpos1 : 0 < half / ‖x - c‖ := div_pos hhalf_pos hxn
      rcases eq_or_lt_of_le ht0 with h0 | hpos_t
      · dsimp [α]; rw [← h0]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht1) (mul_pos hpos_t hpos1)
    have hγ_t : γ t = (1 - (t : ℝ)) • x + (t : ℝ) • y := rfl
    have hγ_eq : γ t - c = α • (x - c) := by
      rw [hγ_t]; dsimp only [y, α]; module
    have hα_le : α * ‖x - c‖ < r := by
      have h1 : α * ‖x - c‖ = (1 - (t : ℝ)) * ‖x - c‖ + (t : ℝ) * half := by
        dsimp only [α]; field_simp [hxn.ne']
      rw [h1]
      by_cases ht0' : (t : ℝ) = 0
      · rw [ht0', sub_zero, one_mul, zero_mul, add_zero]; exact hx_lt
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht0')
        have ha := mul_le_mul_of_nonneg_left hx_lt.le (sub_nonneg.mpr ht1)
        have hb := mul_lt_mul_of_pos_left hhalf_lt ht_pos
        linarith
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hγ_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      exact hα_le
    · intro heq
      have h0 : α • (x - c) = 0 := by rw [← hγ_eq, Set.mem_singleton_iff.mp heq, sub_self]
      rcases smul_eq_zero.mp h0 with hα0 | hxc0
      · linarith
      · exact hx_ne (sub_eq_zero.mp hxc0)
  have hseg_sphere : ∀ u v : E, ‖u‖ = half → ‖v‖ = half → u + v ≠ 0 →
      JoinedIn (Metric.ball c r \ {c}) (c + u) (c + v) := by
    intro u v hu hv huv
    let γ : Path (c + u) (c + v) :=
      { toFun := fun t ↦ c + ((1 - (t : ℝ)) • u + (t : ℝ) • v)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    refine ⟨γ, fun t ↦ ?_⟩
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    let w : E := (1 - (t : ℝ)) • u + (t : ℝ) • v
    have hγ_t : γ t - c = w := by dsimp [γ, w]; module
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hγ_t]
      calc ‖w‖ ≤ ‖(1 - (t : ℝ)) • u‖ + ‖(t : ℝ) • v‖ := norm_add_le _ _
        _ = (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
        _ = half := by rw [hu, hv]; ring
        _ < r := hhalf_lt
    · intro heq
      have hw0 : w = 0 := by rw [← hγ_t, Set.mem_singleton_iff.mp heq, sub_self]
      have h1 : (1 - (t : ℝ)) • u = -((t : ℝ) • v) := eq_neg_of_add_eq_zero_left hw0
      have hnorm := congrArg norm h1
      rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0, hu, hv] at hnorm
      have ht_half : (t : ℝ) = 1 / 2 := by nlinarith [hhalf_pos]
      have h2 : (1 / 2 : ℝ) • (u + v) = 0 := by
        rw [smul_add]
        have h1' := h1
        rw [ht_half] at h1'
        norm_num at h1'
        rw [h1']
        exact neg_add_cancel _
      rcases smul_eq_zero.mp h2 with hzero | huv0
      · norm_num at hzero
      · exact huv huv0
  refine (isPathConnected_iff_pathConnectedSpace.mpr ?_).isConnected
  refine ⟨⟨⟨p₀, hp₀_mem⟩⟩, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  suffices hmain : ∀ z ∈ Metric.ball c r \ {c}, JoinedIn (Metric.ball c r \ {c}) p₀ z by
    have hpx := hmain x hx
    have hpy := hmain y hy
    have htot := hpx.symm.trans hpy
    exact htot.joined_subtype
  intro z hz
  let u : E := half • e₀
  let v : E := (half / ‖z - c‖) • (z - c)
  have hu_norm : ‖u‖ = half := by
    dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhalf_pos, he₀_norm, mul_one]
  have hv_norm : ‖v‖ = half := by
    have hzn : ‖z - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2)
    dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hzn]
  have hp₀_eq : p₀ = c + u := rfl
  have hz_ray := hseg_ray z hz
  have hmid : JoinedIn (Metric.ball c r \ {c}) (c + u) (c + v) := by
    by_cases huv : u + v = 0
    · have hsub_ort : (ℝ ∙ u)ᗮ ≠ ⊥ := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
        have hspan : Module.finrank ℝ (ℝ ∙ u) = 1 := by
          refine finrank_span_singleton fun h ↦ ?_
          have h0 := congrArg norm h
          rw [hu_norm, norm_zero] at h0
          linarith
        have hfull : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
        intro hbot
        rw [hbot, finrank_bot, add_zero, hspan, hfull] at hadd
        omega
      obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ort
      have hw₀_inn : ⟪u, w₀⟫_ℝ = 0 := by
        have h := Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_span_singleton_self u) hw₀_mem
        simpa [real_inner_comm] using h
      let w : E := (half / ‖w₀‖) • w₀
      have hw_norm : ‖w‖ = half := by
        have hwn : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀_ne
        dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ hwn]
      have hw_inn : ⟪u, w⟫_ℝ = 0 := by
        dsimp [w]; rw [inner_smul_right, hw₀_inn, mul_zero]
      have huw_ne : u + w ≠ 0 := by
        intro heq
        have h1 := congrArg (fun ξ : E ↦ ⟪u, ξ⟫_ℝ) heq
        simp only [inner_add_right, hw_inn, add_zero, inner_zero_right, real_inner_self_eq_norm_sq,
          hu_norm] at h1
        nlinarith [hhalf_pos]
      have hwv_ne : w + v ≠ 0 := by
        have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
        intro heq
        have h1 := congrArg (fun ξ : E ↦ ⟪u, ξ⟫_ℝ) heq
        rw [hv_eq, inner_add_right, hw_inn, zero_add, inner_neg_right, real_inner_self_eq_norm_sq,
          inner_zero_right, hu_norm] at h1
        nlinarith [hhalf_pos]
      exact (hseg_sphere u w hu_norm hw_norm huw_ne).trans
        (hseg_sphere w v hw_norm hv_norm hwv_ne)
    · exact hseg_sphere u v hu_norm hv_norm huv
  exact (hp₀_eq ▸ hmid).trans hz_ray.symm

private lemma isConnected_sdiff_singleton {n : ℕ} (hn : 2 ≤ n)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsConnected (W \ {z}) := by
  by_cases hzW : z ∈ W
  · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hW_open z hzW
    have hV_conn := isConnected_ball_sdiff_center hn z hr_pos
    have hV_sub : Metric.ball z r \ {z} ⊆ W \ {z} := fun x hx ↦ ⟨hr_ball hx.1, hx.2⟩
    refine ⟨hV_conn.nonempty.mono hV_sub, ?_⟩
    rw [isPreconnected_iff_subset_of_disjoint]
    intro U₁ U₂ hU₁ hU₂ hcov hdisj
    have hdisj' : ∀ x ∈ W \ {z}, x ∈ U₁ → x ∈ U₂ → False := fun x hx hx1 hx2 ↦
      (Set.eq_empty_iff_forall_notMem.mp hdisj) x ⟨hx, hx1, hx2⟩
    have hV_disj : (Metric.ball z r \ {z}) ∩ (U₁ ∩ U₂) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxV, hx1, hx2⟩ ↦ hdisj' x (hV_sub hxV) hx1 hx2
    have hV_pre := isPreconnected_iff_subset_of_disjoint.mp hV_conn.isPreconnected U₁ U₂
      hU₁ hU₂ (hV_sub.trans hcov) hV_disj
    rcases hV_pre with hV₁ | hV₂
    · let U₁' : Set (EuclideanSpace ℝ (Fin n)) := U₁ ∪ Metric.ball z r
      let U₂' : Set (EuclideanSpace ℝ (Fin n)) := U₂ \ {z}
      have hU₁'_open : IsOpen U₁' := hU₁.union isOpen_ball
      have hU₂'_open : IsOpen U₂' := hU₂.sdiff isClosed_singleton
      have hW_cov : W ⊆ U₁' ∪ U₂' := fun x hx ↦ by
        by_cases hxz : x = z
        · subst hxz; exact Or.inl (Or.inr (mem_ball_self hr_pos))
        · rcases hcov ⟨hx, hxz⟩ with hx₁ | hx₂
          · exact Or.inl (Or.inl hx₁)
          · exact Or.inr ⟨hx₂, hxz⟩
      have hW_disj : W ∩ (U₁' ∩ U₂') = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro x ⟨hxW, hxU₁ | hxB, hxU₂, hxz⟩
        · exact hdisj' x ⟨hxW, hxz⟩ hxU₁ hxU₂
        · exact hdisj' x (hV_sub ⟨hxB, hxz⟩) (hV₁ ⟨hxB, hxz⟩) hxU₂
      rcases isPreconnected_iff_subset_of_disjoint.mp hW_conn.isPreconnected U₁' U₂'
          hU₁'_open hU₂'_open hW_cov hW_disj with hW₁ | hW₂
      · left; intro x hx
        rcases hW₁ hx.1 with hxU₁ | hxB
        · exact hxU₁
        · exact hV₁ ⟨hxB, hx.2⟩
      · exfalso
        have hz2 : z ∈ U₂' := hW₂ hzW
        exact hz2.2 rfl
    · let U₁' : Set (EuclideanSpace ℝ (Fin n)) := U₁ \ {z}
      let U₂' : Set (EuclideanSpace ℝ (Fin n)) := U₂ ∪ Metric.ball z r
      have hU₁'_open : IsOpen U₁' := hU₁.sdiff isClosed_singleton
      have hU₂'_open : IsOpen U₂' := hU₂.union isOpen_ball
      have hW_cov : W ⊆ U₁' ∪ U₂' := fun x hx ↦ by
        by_cases hxz : x = z
        · subst hxz; exact Or.inr (Or.inr (mem_ball_self hr_pos))
        · rcases hcov ⟨hx, hxz⟩ with hx₁ | hx₂
          · exact Or.inl ⟨hx₁, hxz⟩
          · exact Or.inr (Or.inl hx₂)
      have hW_disj : W ∩ (U₁' ∩ U₂') = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro x ⟨hxW, ⟨hxU₁, hxz⟩, hxU₂ | hxB⟩
        · exact hdisj' x ⟨hxW, hxz⟩ hxU₁ hxU₂
        · exact hdisj' x ⟨hxW, hxz⟩ hxU₁ (hV₂ ⟨hxB, hxz⟩)
      rcases isPreconnected_iff_subset_of_disjoint.mp hW_conn.isPreconnected U₁' U₂'
          hU₁'_open hU₂'_open hW_cov hW_disj with hW₁ | hW₂
      · exfalso
        have hz1 : z ∈ U₁' := hW₁ hzW
        exact hz1.2 rfl
      · right; intro x hx
        rcases hW₂ hx.1 with hxU₂ | hxB
        · exact hxU₂
        · exact hV₂ ⟨hxB, hx.2⟩
  · have heq : W \ {z} = W := Set.sdiff_singleton_eq_self hzW
    rwa [heq]

private lemma isConnected_sdiff_finset {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (G : Finset (EuclideanSpace ℝ (Fin n))) :
    IsConnected (U \ (G : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  induction G using Finset.induction_on with
  | empty => simpa using hU_conn
  | @insert z G' _ ih =>
    have hG_open : IsOpen (U \ (G' : Set (EuclideanSpace ℝ (Fin n)))) :=
      hU_open.sdiff G'.finite_toSet.isClosed
    have heq : U \ (insert z G' : Finset (EuclideanSpace ℝ (Fin n))) =
        (U \ (G' : Set (EuclideanSpace ℝ (Fin n)))) \ {z} := by
      ext x
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, mem_singleton_iff, not_or]
      tauto
    rw [heq]
    exact isConnected_sdiff_singleton hn hG_open ih z

private lemma exists_flow_diffeo_point_to_ball {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW_open : IsOpen W) (hW_conn : IsConnected W)
    {p₀ q₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ W) (hq₀ : q₀ ∈ W) :
    ∃ Ψ Ψ_inv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ_inv ∧
      (∀ x, Ψ (Ψ_inv x) = x) ∧ (∀ x, Ψ_inv (Ψ x) = x) ∧
      (∀ x ∉ W, Ψ x = x ∧ Ψ_inv x = x) ∧
      Ψ p₀ = q₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  let Rel (x y : E) : Prop := x ∈ W ∧ y ∈ W ∧
    ∃ Ψ Ψ_inv : E → E,
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ_inv ∧
      (∀ z, Ψ (Ψ_inv z) = z) ∧ (∀ z, Ψ_inv (Ψ z) = z) ∧
      (∀ z ∉ W, Ψ z = z ∧ Ψ_inv z = z) ∧ Ψ x = y
  have hRel_refl : ∀ x ∈ W, Rel x x := fun x hx ↦
    ⟨hx, hx, id, id, contDiff_id, contDiff_id, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ _ ↦ ⟨rfl, rfl⟩, rfl⟩
  have hRel_symm : ∀ {x y}, Rel x y → Rel y x := by
    rintro x y ⟨hx, hy, Ψ, Ψ_inv, hΨ, hΨ_inv, hlr, hrl, hfix, hxy⟩
    exact ⟨hy, hx, Ψ_inv, Ψ, hΨ_inv, hΨ, hrl, hlr, fun z hz ↦ (hfix z hz).symm, by rw [← hxy, hrl]⟩
  have hRel_trans : ∀ {x y z}, Rel x y → Rel y z → Rel x z := by
    rintro x y z ⟨hx, _, Ψ₁, Ψ₁_inv, hΨ₁, hΨ₁_inv, hlr₁, hrl₁, hfix₁, hxy⟩
      ⟨_, hz, Ψ₂, Ψ₂_inv, hΨ₂, hΨ₂_inv, hlr₂, hrl₂, hfix₂, hyz⟩
    refine ⟨hx, hz, Ψ₂ ∘ Ψ₁, Ψ₁_inv ∘ Ψ₂_inv, hΨ₂.comp hΨ₁, hΨ₁_inv.comp hΨ₂_inv,
      fun w ↦ by simp [hlr₂, hlr₁], fun w ↦ by simp [hrl₁, hrl₂],
      fun w hw ↦ ⟨by rw [Function.comp_apply, (hfix₁ w hw).1, (hfix₂ w hw).1],
        by rw [Function.comp_apply, (hfix₂ w hw).2, (hfix₁ w hw).2]⟩,
      by simp [hxy, hyz]⟩
  have hstep_ball : ∀ y ∈ W, ∃ r > 0, ∀ z ∈ Metric.ball y r, Rel y z := by
    intro y hy
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hW_open y hy
    refine ⟨r / 2, half_pos hr_pos, fun z hz ↦ ?_⟩
    have hz_ball : z ∈ Metric.ball y r :=
      Metric.ball_subset_ball (half_le_self hr_pos.le) hz
    have hzW : z ∈ W := hr_ball hz_ball
    obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_ts⟩ :=
      (isCompact_closedBall y (r / 2)).exists_contDiff_cutoff hW_open
        ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_ball)
    let v : E → E := fun w ↦ χ w • (z - y)
    have hv_cd : ContDiff ℝ ∞ v := hχ_cd.smul contDiff_const
    have hv_cpt : HasCompactSupport v := hχ_cpt.smul_right
    have hv_ts : tsupport v ⊆ W :=
      (closure_mono (support_subset_iff'.mpr fun w hw ↦ by
        dsimp [v]; rw [Function.notMem_support.mp hw, zero_smul])).trans hχ_ts
    obtain ⟨K_v, hK_v_hol, _⟩ :=
      (hv_cd.of_le (by norm_num)).exists_holderWith_and_norm_le_of_hasCompactSupport
        hv_cpt le_rfl
    have hv_lip : LipschitzWith K_v v := holderWith_one.mp hK_v_hol
    let Φ := TauCeti.flowOfLipschitz v hv_lip
    refine ⟨hy, hzW, Φ 1, Φ (-1),
      contDiff_infty.mpr (fun m ↦
        (TauCeti.contDiff_flowOfLipschitz_apply m v hv_lip (hv_cd.of_le (by simp)) 1).of_le
          le_self_add),
      contDiff_infty.mpr (fun m ↦
        (TauCeti.contDiff_flowOfLipschitz_apply m v hv_lip (hv_cd.of_le (by simp)) (-1)).of_le
          le_self_add),
      fun w ↦ by rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply],
      fun w ↦ by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply],
      fun w hw ↦ ?_, ?_⟩
    · have hw0 : v w = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hv_ts h))
      have hrest := (TauCeti.forall_flowOfLipschitz_eq_self_iff hv_lip w).mpr hw0
      exact ⟨hrest 1, hrest (-1)⟩
    · let γ : ℝ → E := fun t ↦ y + t • (z - y)
      have hγ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall y (r / 2) := by
        intro t ⟨ht0, ht1⟩
        rw [mem_closedBall, dist_eq_norm, show γ t - y = t • (z - y) by dsimp [γ]; module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        have hzy : ‖z - y‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hz
        nlinarith
      have hγ_deriv : ∀ t, HasDerivAt γ (z - y) t := fun t ↦ by
        simpa [γ] using ((hasDerivAt_id t).smul_const (z - y)).const_add y
      have hγ_ic : IsIntegralCurveOn γ (fun _ w ↦ v w) (uIcc 0 1) := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hχ1 : χ (γ t) = 1 := interior_subset (hχ_one (hγ_seg t ht))
        have hv_eq : v (γ t) = z - y := by simp [v, hχ1]
        dsimp only
        rw [hv_eq]
        exact (hγ_deriv t).hasDerivWithinAt
      have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv_lip hγ_ic le_rfl
      change TauCeti.flowOfLipschitz v hv_lip 1 y = z
      rw [show y = γ 0 by simp [γ], ← heq]
      simp [γ]
  let U_orbit : Set E := {q ∈ W | Rel p₀ q}
  have hU_open : IsOpen U_orbit := by
    rw [Metric.isOpen_iff]
    intro q ⟨hqW, hrel_pq⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := hstep_ball q hqW
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hW_open q hqW
    refine ⟨min r r₀, lt_min hr_pos hr₀_pos, fun z hz ↦ ?_⟩
    exact ⟨hr₀_ball (Metric.ball_subset_ball (min_le_right _ _) hz),
      hRel_trans hrel_pq (hr_sub z (Metric.ball_subset_ball (min_le_left _ _) hz))⟩
  let V_other : Set E := {q ∈ W | ¬ Rel p₀ q}
  have hV_open : IsOpen V_other := by
    rw [Metric.isOpen_iff]
    intro q ⟨hqW, hnot_rel⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := hstep_ball q hqW
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hW_open q hqW
    refine ⟨min r r₀, lt_min hr_pos hr₀_pos, fun z hz ↦ ?_⟩
    refine ⟨hr₀_ball (Metric.ball_subset_ball (min_le_right _ _) hz), fun hrel_pz ↦ ?_⟩
    have hz_ball : z ∈ Metric.ball q r := Metric.ball_subset_ball (min_le_left _ _) hz
    exact hnot_rel (hRel_trans hrel_pz (hRel_symm (hr_sub z hz_ball)))
  have hcov : W ⊆ U_orbit ∪ V_other := fun q hqW ↦ by
    by_cases h : Rel p₀ q
    · exact Or.inl ⟨hqW, h⟩
    · exact Or.inr ⟨hqW, h⟩
  have hdisj : W ∩ (U_orbit ∩ V_other) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2⟩ ↦ h2.2 h1.2
  rcases isPreconnected_iff_subset_of_disjoint.mp hW_conn.isPreconnected
      U_orbit V_other hU_open hV_open hcov hdisj with hWU | hWV
  · obtain ⟨_, hrel⟩ := hWU hq₀
    exact hrel.2.2
  · exfalso
    have hp_mem : p₀ ∈ V_other := hWV hp₀
    exact hp_mem.2 (hRel_refl p₀ hp₀)

private lemma exists_diffeo_finset_into_open {n : ℕ} (hn : 2 ≤ n)
    {U B₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hB_open : IsOpen B₀) (hB_ne : B₀.Nonempty) (hB_sub : B₀ ⊆ U)
    (F : Finset (EuclideanSpace ℝ (Fin n))) (hF_sub : (F : Set (EuclideanSpace ℝ (Fin n))) ⊆ U) :
    ∃ Ψ Ψ_inv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ_inv ∧
      (∀ x, Ψ (Ψ_inv x) = x) ∧ (∀ x, Ψ_inv (Ψ x) = x) ∧
      (∀ x ∉ U, Ψ x = x ∧ Ψ_inv x = x) ∧
      (∀ p ∈ F, Ψ p ∈ B₀) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨id, id, contDiff_id, contDiff_id, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
  | @insert p F' hpF ih =>
    have hpU : p ∈ U := hF_sub (Finset.mem_insert_self p F')
    have hF'_sub : (F' : Set (EuclideanSpace ℝ (Fin n))) ⊆ U := fun x hx ↦
      hF_sub (Finset.mem_insert_of_mem hx)
    obtain ⟨Ψ₁, Ψ₁_inv, hΨ₁, hΨ₁_inv, hlr₁, hrl₁, hfix₁, hF'B⟩ := ih hF'_sub
    let G : Finset (EuclideanSpace ℝ (Fin n)) := F'.image Ψ₁
    have hp'_mem_U : Ψ₁ p ∈ U := by
      by_contra hnot
      have heq := (hfix₁ (Ψ₁ p) hnot).2
      rw [hrl₁] at heq
      exact hnot (heq ▸ hpU)
    have hp'_not_G : Ψ₁ p ∉ G := by
      intro hpG
      obtain ⟨q, hqF', hqp⟩ := Finset.mem_image.mp hpG
      have hqp_eq : q = p := by
        have := congrArg Ψ₁_inv hqp
        simpa [hrl₁] using this
      exact hpF (hqp_eq ▸ hqF')
    obtain ⟨q₀, hq₀B, hq₀G⟩ := nonempty_exists_notMem_finset (by omega : 1 ≤ n) hB_open hB_ne G
    have hW_conn : IsConnected (U \ (G : Set (EuclideanSpace ℝ (Fin n)))) :=
      isConnected_sdiff_finset hn hU_open hU_conn G
    have hW_open : IsOpen (U \ (G : Set (EuclideanSpace ℝ (Fin n)))) :=
      hU_open.sdiff G.finite_toSet.isClosed
    obtain ⟨Ψ₂, Ψ₂_inv, hΨ₂, hΨ₂_inv, hlr₂, hrl₂, hfix₂, hpq⟩ :=
      exists_flow_diffeo_point_to_ball hW_open hW_conn
        ⟨hp'_mem_U, hp'_not_G⟩ ⟨hB_sub hq₀B, hq₀G⟩
    refine ⟨Ψ₂ ∘ Ψ₁, Ψ₁_inv ∘ Ψ₂_inv, hΨ₂.comp hΨ₁, hΨ₁_inv.comp hΨ₂_inv,
      fun x ↦ by simp [hlr₂, hlr₁], fun x ↦ by simp [hrl₁, hrl₂],
      fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · have hnotW : x ∉ U \ (G : Set (EuclideanSpace ℝ (Fin n))) := fun h ↦ hx h.1
      exact ⟨by rw [Function.comp_apply, (hfix₁ x hx).1, (hfix₂ x hnotW).1],
        by rw [Function.comp_apply, (hfix₂ x hnotW).2, (hfix₁ x hx).2]⟩
    · rcases Finset.mem_insert.mp hz with rfl | hzF'
      · simp [hpq, hq₀B]
      · have hzG : Ψ₁ z ∈ (G : Set (EuclideanSpace ℝ (Fin n))) := Finset.mem_image_of_mem _ hzF'
        have hnotW : Ψ₁ z ∉ U \ (G : Set (EuclideanSpace ℝ (Fin n))) := fun h ↦ h.2 hzG
        rw [Function.comp_apply, (hfix₂ (Ψ₁ z) hnotW).1]
        exact hF'B z hzF'

end FlowPushing

/-! ### Higher-Dimensional Construction ($n \ge 2$) and Public Theorem -/

section HigherDim

private lemma morsePhase_two_le {n : ℕ} (hn : 2 ≤ n)
    {Ω Γ K : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    (hΓ_ne : Γ.Nonempty)
    (hΓ_open : ∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω)
    (hK_compact : IsCompact K) (hK_sub : K ⊆ Ω ∪ Γ) :
    ∃ (d : EuclideanSpace ℝ (Fin n) → ℝ) (c_d : ℝ),
      ContDiff ℝ 4 d ∧ 0 < c_d ∧
      (∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖) ∧
      (∀ x ∈ Ω ∪ K, 0 < d x) ∧
      (∀ x ∈ frontier Ω \ Γ, d x = 0) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  rcases hΓ_open with ⟨U_Γ, hU_Γ_open, hΓ_eq⟩
  have hΓ_sub : Γ ⊆ frontier Ω := hΓ_eq ▸ inter_subset_right
  -- Step A: global defining function ρ and localized collar extension across Γ
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_fr, hρ_neg, hρ_grad⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ.isSmoothBoundedDomain
  let δ₀ : ℝ := TauCeti.PDE.tubularCollarRadius hn hΩ
  let T : Set E := TauCeti.PDE.tubularCollar hn hΩ
  let P : E → E := TauCeti.PDE.tubularProj hn hΩ
  let d_s : E → ℝ := TauCeti.PDE.tubularSignedDist hn hΩ
  have hδ₀ : 0 < δ₀ := TauCeti.PDE.tubularCollarRadius_pos hn hΩ
  have hT_open : IsOpen T := TauCeti.PDE.isOpen_tubularCollar hn hΩ
  have hP_cd : ContDiffOn ℝ ∞ P T := TauCeti.PDE.contDiffOn_tubularProj hn hΩ
  have hd_s_cd : ContDiffOn ℝ ∞ d_s T := TauCeti.PDE.contDiffOn_tubularSignedDist hn hΩ
  have hc1_eq : ∀ z ∈ frontier Ω,
      TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) Ω z = -gradient ρ z := fun z hz ↦
    TauCeti.PDE.c1OutwardNormal_eq_neg_gradient_of_definingFunction hn (hΩ.isC1Domain hn)
      hρ_cd hρ_fr (fun y hy ↦ (hρ_grad y hy).2 (gradient ρ y) |>.mpr rfl) hz
  obtain ⟨x_Γ, hx_Γ⟩ := hΓ_ne
  let K_fr : Set E := (K ∩ frontier Ω) ∪ {x_Γ}
  have hK_fr_cpt : IsCompact K_fr :=
    (hK_compact.inter_right isClosed_frontier).union isCompact_singleton
  have hK_fr_sub : K_fr ⊆ U_Γ := by
    rintro x (⟨hxK, hxfr⟩ | rfl)
    · have hxΓ : x ∈ Γ := by
        rcases hK_sub hxK with hxΩ | hxΓ
        · exact absurd hxΩ (by rw [frontier, hΩ.isOpen.interior_eq] at hxfr; exact hxfr.2)
        · exact hxΓ
      rw [hΓ_eq] at hxΓ
      exact hxΓ.1
    · rw [hΓ_eq] at hx_Γ
      exact hx_Γ.1
  obtain ⟨χ₀, hχ₀_cd, hχ₀_rng, hχ₀_one, hχ₀_cpt, hχ₀_ts⟩ :=
    hK_fr_cpt.exists_contDiff_cutoff hU_Γ_open hK_fr_sub
  let C₀ : Set E := tsupport χ₀ ∩ frontier Ω
  have hC₀_cpt : IsCompact C₀ := hχ₀_cpt.inter_right isClosed_frontier
  have hC₀_sub : C₀ ⊆ U_Γ := fun x hx ↦ hχ₀_ts hx.1
  have hgradρ_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  let F_flow : E × ℝ → E := fun p ↦ p.1 + p.2 • (-gradient ρ p.1)
  have hF_flow_cont : Continuous F_flow :=
    continuous_fst.add (continuous_snd.smul (hgradρ_cd.continuous.neg.comp continuous_fst))
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isSmoothBoundedDomain.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  have hr₂ : ∃ r₂ > 0, ∀ z ∈ frontier Ω, ∀ s ∈ Set.Icc (-r₂) r₂,
      (1 / 2 : ℝ) < ⟪gradient ρ (F_flow (z, s)), gradient ρ z⟫_ℝ := by
    let g_in : E × ℝ → ℝ := fun p ↦ ⟪gradient ρ (F_flow p), gradient ρ p.1⟫_ℝ
    have hg_cont : Continuous g_in :=
      continuous_inner.comp ((hgradρ_cd.continuous.comp hF_flow_cont).prodMk
        (hgradρ_cd.continuous.comp continuous_fst))
    have hW_open : IsOpen {p : E × ℝ | (1 / 2 : ℝ) < g_in p} :=
      isOpen_lt continuous_const hg_cont
    have hsub_W : frontier Ω ×ˢ ({0} : Set ℝ) ⊆ {p : E × ℝ | (1 / 2 : ℝ) < g_in p} := by
      rintro ⟨z, s⟩ ⟨hz, rfl⟩
      change (1 / 2 : ℝ) < ⟪gradient ρ (z + (0 : ℝ) • (-gradient ρ z)), gradient ρ z⟫_ℝ
      rw [zero_smul, add_zero, real_inner_self_eq_norm_sq, (hρ_grad z hz).1]
      norm_num
    obtain ⟨U₂, I₂, hU₂_open, hI₂_open, hfr_U₂, h0_I₂, hUI_sub⟩ :=
      generalized_tube_lemma hfr_cpt isCompact_singleton hW_open hsub_W
    obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ :=
      Metric.isOpen_iff.mp hI₂_open (0 : ℝ) (h0_I₂ (Set.mem_singleton 0))
    refine ⟨r₂ / 2, half_pos hr₂_pos, fun z hz s hs ↦ ?_⟩
    exact hUI_sub ⟨hfr_U₂ hz, hr₂_ball (by
      rw [mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hs).trans_lt (half_lt_self hr₂_pos))⟩
  obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ :
      ∃ r₁ > 0, ∀ z ∈ C₀, ∀ s ∈ Set.Icc (-r₁) r₁, F_flow (z, s) ∈ U_Γ := by
    have hW_open : IsOpen {p : E × ℝ | F_flow p ∈ U_Γ} := hU_Γ_open.preimage hF_flow_cont
    have hsub_W : C₀ ×ˢ ({0} : Set ℝ) ⊆ {p : E × ℝ | F_flow p ∈ U_Γ} := by
      rintro ⟨z, s⟩ ⟨hz, rfl⟩
      simpa [F_flow] using hC₀_sub hz
    obtain ⟨U₁, I₁, hU₁_open, hI₁_open, hC₀_U₁, h0_I₁, hUI_sub⟩ :=
      generalized_tube_lemma hC₀_cpt isCompact_singleton hW_open hsub_W
    obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
      Metric.isOpen_iff.mp hI₁_open (0 : ℝ) (h0_I₁ (Set.mem_singleton 0))
    refine ⟨r₁ / 2, half_pos hr₁_pos, fun z hz s hs ↦ ?_⟩
    exact hUI_sub ⟨hC₀_U₁ hz, hr₁_ball (by
      rw [mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hs).trans_lt (half_lt_self hr₁_pos))⟩
  obtain ⟨r₂, hr₂_pos, hr₂_spec⟩ := hr₂
  let δ₁ : ℝ := min (δ₀ / 2) (min r₁ r₂)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (lt_min hr₁_pos hr₂_pos)
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ₁_le_r₁ : δ₁ ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_le_r₂ : δ₁ ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  let S : Set E := F_flow '' (C₀ ×ˢ Set.Icc (-δ₁) δ₁)
  have hS_cpt : IsCompact S := (hC₀_cpt.prod isCompact_Icc).image hF_flow_cont
  have hS_sub_UΓ : S ⊆ U_Γ := by
    rintro _ ⟨⟨z, s⟩, ⟨hzC₀, hsI⟩, rfl⟩
    exact hr₁_spec z hzC₀ s ⟨le_trans (neg_le_neg hδ₁_le_r₁) hsI.1, le_trans hsI.2 hδ₁_le_r₁⟩
  have hS_sub_T : S ⊆ T := by
    rintro _ ⟨⟨z, s⟩, ⟨hzC₀, hsI⟩, rfl⟩
    refine (TauCeti.PDE.mem_tubularCollar_iff hn hΩ).mpr ⟨z, hzC₀.2, s, ?_, ?_⟩
    · exact ⟨by linarith [hsI.1, hδ₁_lt_δ₀], by linarith [hsI.2, hδ₁_lt_δ₀]⟩
    · rw [hc1_eq z hzC₀.2]
  let ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition (2 - (4 / δ₁ ^ 2) * s ^ 2)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  have hψ_rng : ∀ s, ψ s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hψ_zero : ψ 0 = 1 := by
    dsimp [ψ]
    norm_num
  have hψ_out : ∀ s, δ₁ ≤ |s| → ψ s = 0 := fun s hs ↦ by
    apply Real.smoothTransition.zero_of_nonpos
    have hsq : δ₁ ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; nlinarith [hδ₁_pos]
    have h4 : 4 ≤ (4 / δ₁ ^ 2) * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (4 : ℝ) / δ₁ ^ 2)
      have hne : δ₁ ^ 2 ≠ 0 := (sq_pos_of_pos hδ₁_pos).ne'
      rwa [show (4 / δ₁ ^ 2) * δ₁ ^ 2 = 4 by field_simp] at this
    linarith
  let χ : E → ℝ := fun x ↦ if hx : x ∈ T then χ₀ (P x) * ψ (d_s x) else 0
  have hχ_not_S : ∀ x ∉ S, χ x = 0 := fun x hxS ↦ by
    by_cases hxT : x ∈ T
    · dsimp only [χ]; split_ifs
      by_cases hxP : P x ∈ tsupport χ₀
      · by_cases hxd : d_s x ∈ Set.Icc (-δ₁) δ₁
        · exfalso
          apply hxS
          have hPfr : P x ∈ frontier Ω := TauCeti.PDE.tubularProj_mem_frontier hn hΩ hxT
          refine ⟨(P x, d_s x), ⟨⟨hxP, hPfr⟩, hxd⟩, ?_⟩
          have heq := TauCeti.PDE.eq_tubularProj_add_smul hn hΩ hxT
          rw [hc1_eq (P x) hPfr] at heq
          exact heq.symm
        · have hge : δ₁ ≤ |d_s x| := by
            by_contra hlt; push Not at hlt
            exact hxd (abs_lt.mp hlt |>.imp le_of_lt le_of_lt)
          rw [hψ_out (d_s x) hge, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hxP, zero_mul]
    · dsimp only [χ]; split_ifs; rfl
  have hχ_cd : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxT : x ∈ T
    · have hev : χ =ᶠ[𝓝 x] fun y ↦ χ₀ (P y) * ψ (d_s y) := by
        filter_upwards [hT_open.mem_nhds hxT] with y hy
        dsimp only [χ]; split_ifs; rfl
      have hcd_at : ContDiffAt ℝ ∞ (fun y ↦ χ₀ (P y) * ψ (d_s y)) x :=
        (hχ₀_cd.contDiffAt.comp x (hP_cd.contDiffAt (hT_open.mem_nhds hxT))).mul
          (hψ_cd.contDiffAt.comp x (hd_s_cd.contDiffAt (hT_open.mem_nhds hxT)))
      exact hcd_at.congr_of_eventuallyEq hev
    · have hxS : x ∉ S := fun h ↦ hxT (hS_sub_T h)
      have hev : χ =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hS_cpt.isClosed.isOpen_compl.mem_nhds hxS] with y hy
        exact hχ_not_S y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hχ_cpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hS_cpt fun x hx ↦ by
      by_contra hxS; exact hx (hχ_not_S x hxS)
  have hχ_rng : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hxT : x ∈ T
    · dsimp only [χ]; split_ifs
      have h1 := hχ₀_rng (mem_range_self (P x))
      have h2 := hψ_rng (d_s x)
      exact ⟨mul_nonneg h1.1 h2.1,
        (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)⟩
    · dsimp only [χ]; split_ifs; exact ⟨le_rfl, zero_le_one⟩
  have hχ_Kfr : ∀ x ∈ K_fr, χ x = 1 := fun x hx ↦ by
    have hxfr : x ∈ frontier Ω := by
      rcases hx with ⟨_, hxfr⟩ | rfl
      · exact hxfr
      · exact hΓ_sub hx_Γ
    have hxT : x ∈ T := TauCeti.PDE.frontier_subset_tubularCollar hn hΩ hxfr
    dsimp only [χ, P, d_s]; split_ifs
    rw [TauCeti.PDE.tubularProj_of_mem_frontier hn hΩ hxfr,
      TauCeti.PDE.tubularSignedDist_of_mem_frontier hn hΩ hxfr, hψ_zero, mul_one]
    exact interior_subset (hχ₀_one hx)
  obtain ⟨M_χ, hM_χ_nn, _, hM_χ_grad⟩ :=
    (hχ_cd.of_le (by norm_num)).exists_abs_le_and_norm_gradient_le hχ_cpt
  let ε : ℝ := 1 / (4 * (M_χ + 1))
  have hε_pos : 0 < ε := by positivity
  let d₀ : E → ℝ := fun x ↦ ρ x + ε * χ x
  have hd₀_cd : ContDiff ℝ ∞ d₀ := hρ_cd.add (contDiff_const.mul hχ_cd)
  let Ω' : Set E := {x | 0 < d₀ x}
  have hΩ'_open : IsOpen Ω' := isOpen_lt continuous_const hd₀_cd.continuous
  have hOK_sub : Ω ∪ K ⊆ Ω' := by
    intro x hx
    rcases hx with hxΩ | hxK
    · have h1 : 0 < ρ x := hρ_pos x hxΩ
      have h2 : 0 ≤ ε * χ x := mul_nonneg hε_pos.le (hχ_rng x).1
      change 0 < ρ x + ε * χ x; linarith
    · by_cases hxΩ : x ∈ Ω
      · have h1 : 0 < ρ x := hρ_pos x hxΩ
        have h2 : 0 ≤ ε * χ x := mul_nonneg hε_pos.le (hχ_rng x).1
        change 0 < ρ x + ε * χ x; linarith
      · have hxΓ : x ∈ Γ := (hK_sub hxK).resolve_left hxΩ
        have hxfr : x ∈ frontier Ω := hΓ_sub hxΓ
        have hxKfr : x ∈ K_fr := Or.inl ⟨hxK, hxfr⟩
        change 0 < ρ x + ε * χ x
        rw [hρ_fr x hxfr, hχ_Kfr x hxKfr, zero_add, mul_one]
        exact hε_pos
  have hd₀_fr_zero : ∀ x ∈ frontier Ω \ Γ, d₀ x = 0 := fun x ⟨hxfr, hxnotΓ⟩ ↦ by
    have hx_not_UΓ : x ∉ U_Γ := fun hxU ↦ hxnotΓ (hΓ_eq ▸ ⟨hxU, hxfr⟩)
    have hx_not_S : x ∉ S := fun hxS ↦ hx_not_UΓ (hS_sub_UΓ hxS)
    dsimp only [d₀]
    rw [hρ_fr x hxfr, hχ_not_S x hx_not_S, mul_zero, add_zero]
  have hgrad_d₀_S : ∀ x ∈ S, (1 / 4 : ℝ) ≤ ⟪gradient d₀ x, gradient ρ (P x)⟫_ℝ := fun x hxS ↦ by
    have hxT : x ∈ T := hS_sub_T hxS
    have hPfr : P x ∈ frontier Ω := TauCeti.PDE.tubularProj_mem_frontier hn hΩ hxT
    have hdsI : d_s x ∈ Set.Icc (-r₂) r₂ := by
      obtain ⟨⟨z, s⟩, ⟨hzC₀, hsI⟩, hxz⟩ := hxS
      have hxz' : z + s • TauCeti.PDE.c1OutwardNormal (by omega) Ω z = x := by
        rw [hc1_eq z hzC₀.2]; exact hxz
      have hsI_δ₀ : s ∈ Set.Ioo (-δ₀) δ₀ :=
        ⟨by linarith [hsI.1, hδ₁_lt_δ₀], by linarith [hsI.2, hδ₁_lt_δ₀]⟩
      have heq_ds := TauCeti.PDE.tubularSignedDist_add_smul hn hΩ hzC₀.2 hsI_δ₀
      rw [hxz'] at heq_ds
      dsimp only [d_s]
      rw [heq_ds]
      exact ⟨le_trans (neg_le_neg hδ₁_le_r₂) hsI.1, le_trans hsI.2 hδ₁_le_r₂⟩
    have hrec : x = F_flow (P x, d_s x) := by
      have heq := TauCeti.PDE.eq_tubularProj_add_smul hn hΩ hxT
      rw [hc1_eq (P x) hPfr] at heq
      exact heq
    have h1 : (1 / 2 : ℝ) < ⟪gradient ρ x, gradient ρ (P x)⟫_ℝ := by
      have := hr₂_spec (P x) hPfr (d_s x) hdsI
      rwa [← hrec] at this
    have hgd_eq : gradient d₀ x = gradient ρ x + ε • gradient χ x := by
      have hdρ : DifferentiableAt ℝ ρ x := hρ_cd.differentiable (by simp) x
      have hdχ : DifferentiableAt ℝ χ x := hχ_cd.differentiable (by simp) x
      have heq : d₀ = ρ + fun y ↦ ε * χ y := rfl
      rw [heq, TauCeti.gradient_add hdρ (hdχ.const_mul ε)]
      congr 1
      have hfn : (fun y ↦ ε * χ y) = ε • χ := rfl
      rw [hfn, gradient, fderiv_const_smul hdχ ε, map_smul]; rfl
    rw [hgd_eq, inner_add_left, real_inner_smul_left]
    have hnormP : ‖gradient ρ (P x)‖ = 1 := (hρ_grad (P x) hPfr).1
    have hcs : |⟪gradient χ x, gradient ρ (P x)⟫_ℝ| ≤ M_χ := by
      calc |⟪gradient χ x, gradient ρ (P x)⟫_ℝ|
          ≤ ‖gradient χ x‖ * ‖gradient ρ (P x)‖ := abs_real_inner_le_norm _ _
        _ ≤ M_χ * 1 := by rw [hnormP]; exact mul_le_mul_of_nonneg_right (hM_χ_grad x) zero_le_one
        _ = M_χ := mul_one _
    have hεM : ε * M_χ ≤ 1 / 4 := by
      dsimp only [ε]
      rw [mul_comm, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [neg_le_of_abs_le hcs, mul_le_mul_of_nonneg_left (neg_le_of_abs_le hcs) hε_pos.le]
  have hgrad_d₀_out : ∀ x ∉ S, gradient d₀ x = gradient ρ x := fun x hxS ↦ by
    have hev : d₀ =ᶠ[𝓝 x] ρ := by
      filter_upwards [hS_cpt.isClosed.isOpen_compl.mem_nhds hxS] with y hy
      dsimp only [d₀]; rw [hχ_not_S y hy, mul_zero, add_zero]
    rw [gradient, hev.fderiv_eq, gradient]
  have hd₀_reg : ∀ x, d₀ x = 0 → gradient d₀ x ≠ 0 := fun x hx0 ↦ by
    by_cases hxS : x ∈ S
    · intro hg0
      have hge := hgrad_d₀_S x hxS
      rw [hg0, inner_zero_left] at hge
      norm_num at hge
    · have heq_ρ : ρ x = 0 := by
        dsimp only [d₀] at hx0; rw [hχ_not_S x hxS, mul_zero, add_zero] at hx0; exact hx0
      have hxfr : x ∈ frontier Ω := by
        by_contra hnot
        by_cases hxΩ : x ∈ Ω
        · linarith [hρ_pos x hxΩ]
        · have hxcomp : x ∈ (closure Ω)ᶜ := fun hxcl ↦
            hnot ⟨hxcl, by rwa [hΩ.isOpen.interior_eq]⟩
          linarith [hρ_neg x hxcomp]
      rw [hgrad_d₀_out x hxS]
      intro hg0
      have := (hρ_grad x hxfr).1
      rw [hg0, norm_zero] at this
      norm_num at this
  have hΩ'_bdd : Bornology.IsBounded Ω' := by
    have hclS_bdd : Bornology.IsBounded (closure Ω ∪ S) :=
      hΩ.isSmoothBoundedDomain.isBounded.closure.union hS_cpt.isBounded
    refine hclS_bdd.subset fun x hx ↦ ?_
    by_contra hnot
    have hx_comp : x ∈ (closure Ω)ᶜ := fun hxcl ↦ hnot (Or.inl hxcl)
    have hx_notS : x ∉ S := fun hxS ↦ hnot (Or.inr hxS)
    have hd0_neg : d₀ x < 0 := by
      dsimp only [d₀]; rw [hχ_not_S x hx_notS, mul_zero, add_zero]
      exact hρ_neg x hx_comp
    have hd0_pos : 0 < d₀ x := hx
    linarith
  have hΩ'_conn : IsConnected Ω' := by
    refine ⟨hΩ.nonempty.mono fun x hx ↦ hOK_sub (Or.inl hx), ?_⟩
    have hpre : ∀ x ∈ Ω', ∃ C : Set E, IsConnected C ∧ C ⊆ Ω' ∧ x ∈ C ∧ (C ∩ Ω).Nonempty := by
      intro x hxΩ'
      by_cases hxΩ : x ∈ Ω
      · exact ⟨Ω, hΩ.isConnected, fun y hy ↦ hOK_sub (Or.inl hy), hxΩ, ⟨x, hxΩ, hxΩ⟩⟩
      · have hx_not_neg : ¬ d₀ x ≤ 0 := not_le.mpr hxΩ'
        have hxS : x ∈ S := by
          by_contra hx_notS
          have hρx : d₀ x = ρ x := by dsimp [d₀]; rw [hχ_not_S x hx_notS, mul_zero, add_zero]
          have hx_comp : x ∈ (closure Ω)ᶜ := by
            intro hxcl
            by_cases hxfr : x ∈ frontier Ω
            · have := hρ_fr x hxfr; linarith [hρx, hxΩ']
            · rw [frontier, hΩ.isOpen.interior_eq] at hxfr
              exact hxΩ (by_contra fun hnot ↦ hxfr ⟨hxcl, hnot⟩)
          linarith [hρ_neg x hx_comp, hxΩ']
        have hxT : x ∈ T := hS_sub_T hxS
        let z : E := P x
        let s : ℝ := d_s x
        have hz_fr : z ∈ frontier Ω := TauCeti.PDE.tubularProj_mem_frontier hn hΩ hxT
        have hsI : s ∈ Set.Icc (-δ₁) δ₁ := by
          obtain ⟨⟨z', s'⟩, ⟨hz'C₀, hs'I⟩, hxz⟩ := hxS
          have hxz' : z' + s' • TauCeti.PDE.c1OutwardNormal (by omega) Ω z' = x := by
            rw [hc1_eq z' hz'C₀.2]; exact hxz
          have hs'I_δ₀ : s' ∈ Set.Ioo (-δ₀) δ₀ :=
            ⟨by linarith [hs'I.1, hδ₁_lt_δ₀], by linarith [hs'I.2, hδ₁_lt_δ₀]⟩
          have heq_ds := TauCeti.PDE.tubularSignedDist_add_smul hn hΩ hz'C₀.2 hs'I_δ₀
          rw [hxz'] at heq_ds
          dsimp only [s, d_s]; rw [heq_ds]; exact hs'I
        have hs_nn : 0 ≤ s := by
          by_contra hlt; push Not at hlt
          have hxΩ_mem := (TauCeti.PDE.mem_domain_iff_tubularSignedDist_neg hn hΩ hxT).mpr hlt
          exact hxΩ hxΩ_mem
        let ray : ℝ → E := fun τ ↦ F_flow (z, τ)
        have hray_cont : Continuous ray := hF_flow_cont.comp (continuous_const.prodMk continuous_id)
        let seg : Set E := ray '' Set.Icc (-δ₁) s
        have hseg_conn : IsConnected seg :=
          (isConnected_Icc (by linarith [hδ₁_pos, hs_nn] : -δ₁ ≤ s)).image
            ray hray_cont.continuousOn
        have hray_deriv : ∀ τ ∈ Set.Icc (-δ₁) δ₁,
            HasDerivAt (fun t ↦ d₀ (ray t)) (⟪gradient d₀ (ray τ), -gradient ρ z⟫_ℝ) τ :=
          fun τ _ ↦ by
            have hd_at : HasFDerivAt d₀ (InnerProductSpace.toDual ℝ E (gradient d₀ (ray τ)))
                (ray τ) :=
              hasGradientAt_iff_hasFDerivAt.mp
                (hd₀_cd.differentiable (by simp) (ray τ)).hasGradientAt
            have hr_at : HasDerivAt ray (-gradient ρ z) τ := by
              dsimp only [ray, F_flow]
              exact (((hasDerivAt_id τ).smul_const (-gradient ρ z)).const_add z).congr_deriv
                (one_smul ℝ _)
            exact (hd_at.comp_hasDerivAt τ hr_at).congr_deriv
              InnerProductSpace.toDual_apply_apply
        have hray_anti : ∀ τ ∈ Set.Icc (-δ₁) δ₁,
            deriv (fun t ↦ d₀ (ray t)) τ < 0 := fun τ hτ ↦ by
          rw [(hray_deriv τ hτ).deriv, inner_neg_right, neg_lt_zero]
          by_cases hτS : ray τ ∈ S
          · have hτT : ray τ ∈ T := hS_sub_T hτS
            have hτ_eq : P (ray τ) = z := by
              have hτI : τ ∈ Set.Ioo (-δ₀) δ₀ :=
                ⟨by linarith [hτ.1, hδ₁_lt_δ₀], by linarith [hτ.2, hδ₁_lt_δ₀]⟩
              have heq := TauCeti.PDE.tubularProj_add_smul hn hΩ hz_fr hτI
              rw [hc1_eq z hz_fr] at heq; exact heq
            have hge := hgrad_d₀_S (ray τ) hτS
            rw [hτ_eq] at hge
            linarith
          · rw [hgrad_d₀_out (ray τ) hτS]
            have hτr₂ : τ ∈ Set.Icc (-r₂) r₂ :=
              ⟨le_trans (neg_le_neg hδ₁_le_r₂) hτ.1, le_trans hτ.2 hδ₁_le_r₂⟩
            linarith [hr₂_spec z hz_fr τ hτr₂]
        have hray_strictAnti : StrictAntiOn (fun t ↦ d₀ (ray t)) (Set.Icc (-δ₁) δ₁) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc (-δ₁) δ₁)
            (hd₀_cd.continuous.comp hray_cont).continuousOn fun τ hτ ↦ ?_
          rw [interior_Icc] at hτ
          exact hray_anti τ ⟨hτ.1.le, hτ.2.le⟩
        have hseg_sub : seg ⊆ Ω' := by
          rintro _ ⟨τ, hτ_seg, rfl⟩
          have hτI : τ ∈ Set.Icc (-δ₁) δ₁ := ⟨hτ_seg.1, hτ_seg.2.trans hsI.2⟩
          have hsI_mem : s ∈ Set.Icc (-δ₁) δ₁ := hsI
          have hx_ray : ray s = x := by
            have heq := TauCeti.PDE.eq_tubularProj_add_smul hn hΩ hxT
            rw [hc1_eq z hz_fr] at heq
            exact heq.symm
          change 0 < (fun t ↦ d₀ (ray t)) τ
          rcases eq_or_lt_of_le hτ_seg.2 with rfl | hτ_lt
          · dsimp only; rwa [hx_ray]
          · have hxs : 0 < (fun t ↦ d₀ (ray t)) s := by dsimp only; rwa [hx_ray]
            exact lt_trans hxs (hray_strictAnti hτI hsI_mem hτ_lt)
        have hseg_x : x ∈ seg := ⟨s, ⟨by linarith [hδ₁_pos, hs_nn], le_rfl⟩, by
          have heq := TauCeti.PDE.eq_tubularProj_add_smul hn hΩ hxT
          rw [hc1_eq z hz_fr] at heq; exact heq.symm⟩
        have hleft_mem : ray (-δ₁) ∈ Ω := by
          have hI : (-δ₁) ∈ Set.Ioo (-δ₀) δ₀ :=
            ⟨by linarith [hδ₁_lt_δ₀], by linarith [hδ₁_pos, hδ₁_lt_δ₀]⟩
          have hmemT : ray (-δ₁) ∈ T := (TauCeti.PDE.mem_tubularCollar_iff hn hΩ).mpr
            ⟨z, hz_fr, -δ₁, hI, by rw [hc1_eq z hz_fr]⟩
          refine (TauCeti.PDE.mem_domain_iff_tubularSignedDist_neg hn hΩ hmemT).mpr ?_
          have hds := TauCeti.PDE.tubularSignedDist_add_smul hn hΩ hz_fr hI
          rw [hc1_eq z hz_fr] at hds
          dsimp only [ray, F_flow]
          rw [hds]; linarith [hδ₁_pos]
        have hleft_seg : ray (-δ₁) ∈ seg := ⟨-δ₁, ⟨le_rfl, by linarith [hδ₁_pos, hs_nn]⟩, rfl⟩
        exact ⟨seg, hseg_conn, hseg_sub, hseg_x, ⟨ray (-δ₁), hleft_seg, hleft_mem⟩⟩
    rw [isPreconnected_iff_subset_of_disjoint]
    intro U₁ U₂ hU₁ hU₂ hcov hdisj
    have hdisj' : ∀ x ∈ Ω', x ∈ U₁ → x ∈ U₂ → False := fun x hx hx1 hx2 ↦
      (Set.eq_empty_iff_forall_notMem.mp hdisj) x ⟨hx, hx1, hx2⟩
    have hΩ_disj : Ω ∩ (U₁ ∩ U₂) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxΩ, hx1, hx2⟩ ↦
        hdisj' x (hOK_sub (Or.inl hxΩ)) hx1 hx2
    rcases isPreconnected_iff_subset_of_disjoint.mp hΩ.isConnected.isPreconnected U₁ U₂
        hU₁ hU₂ (Set.Subset.trans (fun x hx ↦ hOK_sub (Or.inl hx)) hcov) hΩ_disj with
        hΩ₁ | hΩ₂
    · left
      intro x hxΩ'
      obtain ⟨C, hC_conn, hC_sub, hxC, ⟨y, hyC, hyΩ⟩⟩ := hpre x hxΩ'
      have hC_disj : C ∩ (U₁ ∩ U₂) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzC, hz1, hz2⟩ ↦
          hdisj' z (hC_sub hzC) hz1 hz2
      rcases isPreconnected_iff_subset_of_disjoint.mp hC_conn.isPreconnected U₁ U₂
          hU₁ hU₂ (hC_sub.trans hcov) hC_disj with hC₁ | hC₂
      · exact hC₁ hxC
      · exfalso
        exact hdisj' y (hOK_sub (Or.inl hyΩ)) (hΩ₁ hyΩ) (hC₂ hyC)
    · right
      intro x hxΩ'
      obtain ⟨C, hC_conn, hC_sub, hxC, ⟨y, hyC, hyΩ⟩⟩ := hpre x hxΩ'
      have hC_disj : C ∩ (U₁ ∩ U₂) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzC, hz1, hz2⟩ ↦
          hdisj' z (hC_sub hzC) hz1 hz2
      rcases isPreconnected_iff_subset_of_disjoint.mp hC_conn.isPreconnected U₁ U₂
          hU₁ hU₂ (hC_sub.trans hcov) hC_disj with hC₁ | hC₂
      · exfalso
        exact hdisj' y (hOK_sub (Or.inl hyΩ)) (hC₁ hyC) (hΩ₂ hyΩ)
      · exact hC₂ hxC
  -- Construct nonempty open ball B₀ ⊆ Ω' \ closure Ω near x_Γ ∈ Γ
  have hxΓ_mem_Ω' : x_Γ ∈ Ω' := by
    change 0 < ρ x_Γ + ε * χ x_Γ
    rw [hρ_fr x_Γ (hΓ_sub hx_Γ), hχ_Kfr x_Γ (Or.inr rfl), zero_add, mul_one]
    exact hε_pos
  obtain ⟨r_ext, hr_ext_pos, hr_ext_ball⟩ := Metric.isOpen_iff.mp hΩ'_open x_Γ hxΓ_mem_Ω'
  let s_ext : ℝ := min (r_ext / 2) (δ₀ / 2)
  have hs_ext_pos : 0 < s_ext := lt_min (half_pos hr_ext_pos) (half_pos hδ₀)
  let y_ext : E := x_Γ + s_ext • TauCeti.PDE.c1OutwardNormal (by omega) Ω x_Γ
  have hy_ext_I : s_ext ∈ Set.Ioo (-δ₀) δ₀ :=
    ⟨by linarith [hs_ext_pos, hδ₀], by linarith [min_le_right (r_ext / 2) (δ₀ / 2), hδ₀]⟩
  have hy_ext_T : y_ext ∈ T := (TauCeti.PDE.mem_tubularCollar_iff hn hΩ).mpr
    ⟨x_Γ, hΓ_sub hx_Γ, s_ext, hy_ext_I, rfl⟩
  have hy_ext_ds : TauCeti.PDE.tubularSignedDist hn hΩ y_ext = s_ext :=
    TauCeti.PDE.tubularSignedDist_add_smul hn hΩ (hΓ_sub hx_Γ) hy_ext_I
  have hy_ext_out : y_ext ∈ (closure Ω)ᶜ :=
    (TauCeti.PDE.mem_compl_closure_iff_tubularSignedDist_pos hn hΩ hy_ext_T).mpr
      (hy_ext_ds ▸ hs_ext_pos)
  have hy_ext_Ω' : y_ext ∈ Ω' := by
    refine hr_ext_ball ?_
    have hsub_y : y_ext - x_Γ = s_ext • TauCeti.PDE.c1OutwardNormal (by omega) Ω x_Γ := by
      dsimp [y_ext]; module
    rw [mem_ball, dist_eq_norm, hsub_y, norm_smul, Real.norm_eq_abs, abs_of_pos hs_ext_pos,
      hc1_eq x_Γ (hΓ_sub hx_Γ), norm_neg, (hρ_grad x_Γ (hΓ_sub hx_Γ)).1, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_ext_pos)
  have hB₀_open : IsOpen (Ω' ∩ (closure Ω)ᶜ) := hΩ'_open.inter isClosed_closure.isOpen_compl
  have hB₀_ne : (Ω' ∩ (closure Ω)ᶜ).Nonempty := ⟨y_ext, hy_ext_Ω', hy_ext_out⟩
  -- Step B: Morse perturbation on Ω' isolating finitely many critical points inside Ω'
  let K_crit : Set E := {x ∈ closure Ω' | fderiv ℝ d₀ x = 0}
  have hclΩ'_cpt : IsCompact (closure Ω') := hΩ'_bdd.isCompact_closure
  have hK_crit_closed : IsClosed K_crit :=
    isClosed_closure.inter (isClosed_eq (hd₀_cd.continuous_fderiv (by simp)) continuous_const)
  have hK_crit_cpt : IsCompact K_crit :=
    hclΩ'_cpt.of_isClosed_subset hK_crit_closed fun _ hx ↦ hx.1
  have hK_crit_sub : K_crit ⊆ Ω' := by
    rintro x ⟨hxcl, hfd⟩
    have hx_nonneg : 0 ≤ d₀ x :=
      closure_minimal (s := Ω') (fun y (hy : y ∈ Ω') ↦ (show (0 : ℝ) < d₀ y from hy).le)
        (isClosed_le continuous_const hd₀_cd.continuous) hxcl
    have hx_ne0 : d₀ x ≠ 0 := fun h0 ↦ by
      apply hd₀_reg x h0
      rw [gradient, hfd, map_zero]
    exact lt_of_le_of_ne hx_nonneg hx_ne0.symm
  -- Branch cleanly if K_crit is empty vs nonempty
  obtain ⟨d₁, hd₁_cd, hd₁_pos, hd₁_zero, F, hF_fin, hF_sub⟩ :
      ∃ d₁ : E → ℝ, ContDiff ℝ ∞ d₁ ∧
        (∀ x ∈ Ω', 0 < d₁ x) ∧
        (∀ x ∈ frontier Ω \ Γ, d₁ x = 0) ∧
        ∃ F : Finset E, (∀ x ∈ closure Ω', gradient d₁ x = 0 → x ∈ F) ∧
          (F : Set E) ⊆ Ω' := by
    by_cases hcrit_empty : K_crit = ∅
    · refine ⟨d₀, hd₀_cd, fun _ hx ↦ hx, hd₀_fr_zero, ∅, fun x hxcl hg0 ↦ ?_,
        by simp⟩
      exfalso
      have hmem : x ∈ K_crit := ⟨hxcl, by rw [← TauCeti.gradient_eq_zero_iff]; exact hg0⟩
      rw [hcrit_empty] at hmem
      exact hmem
    · obtain ⟨ζ, hζ_cd, hζ_rng, hζ_one, hζ_cpt, hζ_ts⟩ :=
        hK_crit_cpt.exists_contDiff_cutoff hΩ'_open hK_crit_sub
      let U_ζ : Set E := interior (ζ ⁻¹' {1})
      have hU_ζ_open : IsOpen U_ζ := isOpen_interior
      have hU_ζ_sub : U_ζ ⊆ Ω' := (interior_subset.trans fun x hx ↦ by
        by_contra hnot
        have : x ∉ tsupport ζ := fun h ↦ hnot (hζ_ts h)
        have h0 := image_eq_zero_of_notMem_tsupport this
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
        linarith).trans Subset.rfl
      have hts_ne : (tsupport ζ).Nonempty := by
        obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hcrit_empty
        exact ⟨x₀, subset_closure (by
          have : ζ x₀ = 1 := interior_subset (hζ_one hx₀)
          simp [this])⟩
      obtain ⟨x_min, hx_min_mem, hx_min_le⟩ :=
        hζ_cpt.exists_isMinOn hts_ne hd₀_cd.continuous.continuousOn
      have hm_ζ : 0 < d₀ x_min := hζ_ts hx_min_mem
      let C_rest : Set E := closure Ω' \ U_ζ
      have hC_rest_cpt : IsCompact C_rest := hclΩ'_cpt.diff hU_ζ_open
      obtain ⟨M_ζ, hM_ζ_nn, hM_ζ_abs, hM_ζ_grad⟩ :=
        (hζ_cd.of_le (by norm_num)).exists_abs_le_and_norm_gradient_le hζ_cpt
      obtain ⟨R_ts, hR_ts_pos, hR_ts⟩ : ∃ R_ts > 0, ∀ x ∈ tsupport ζ, ‖x‖ ≤ R_ts := by
        obtain ⟨R, hR⟩ := hζ_cpt.isBounded.subset_closedBall 0
        refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
        have h1 : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hx
        exact h1.trans (le_max_left _ _)
      have hg_min_ex : ∃ g_min > 0, ∀ x ∈ C_rest, g_min ≤ ‖fderiv ℝ d₀ x‖ := by
        by_cases hC_ne : C_rest.Nonempty
        · obtain ⟨x_g, hx_g_mem, hx_g_le⟩ :=
            hC_rest_cpt.exists_isMinOn hC_ne (hd₀_cd.continuous_fderiv (by simp)).norm.continuousOn
          have hgnz : fderiv ℝ d₀ x_g ≠ 0 := fun h0 ↦ hx_g_mem.2 (hζ_one ⟨hx_g_mem.1, h0⟩)
          exact ⟨‖fderiv ℝ d₀ x_g‖, norm_pos_iff.mpr hgnz, fun x hx ↦ hx_g_le hx⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
          exact ⟨1, zero_lt_one, fun x hx ↦ by rw [hC_ne] at hx; exact hx.elim⟩
      obtain ⟨g_min, hg_min_pos, hg_min_le⟩ := hg_min_ex
      let ε_m : ℝ := min (d₀ x_min / (2 * (R_ts + 1))) (g_min / (2 * (M_ζ * R_ts + M_ζ + 1)))
      have hε_m_pos : 0 < ε_m := by positivity
      obtain ⟨a, ha_norm, ha_morse⟩ := TauCeti.exists_norm_lt_hasNondegenerateCriticalPointsOn_sub
        hU_ζ_open (hd₀_cd.contDiffOn.of_le (by norm_num)) hε_m_pos
      let d₁ : E → ℝ := fun x ↦ d₀ x - ζ x * a x
      have hd₁_cd : ContDiff ℝ ∞ d₁ := hd₀_cd.sub (hζ_cd.mul a.contDiff)
      have hd₁_pos : ∀ x ∈ Ω', 0 < d₁ x := fun x hxΩ' ↦ by
        by_cases hxts : x ∈ tsupport ζ
        · have hax : |ζ x * a x| ≤ ε_m * R_ts := by
            have h1 : |ζ x| ≤ 1 := by
              have h := hζ_rng (mem_range_self x)
              exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
            have h2 : |a x| ≤ ‖a‖ * ‖x‖ := a.le_opNorm x
            rw [abs_mul]
            calc |ζ x| * |a x| ≤ 1 * (‖a‖ * ‖x‖) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ ≤ 1 * (ε_m * R_ts) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul ha_norm.le (hR_ts x hxts) (norm_nonneg _) hε_m_pos.le) zero_le_one
              _ = ε_m * R_ts := one_mul _
          have hlt : ε_m * R_ts ≤ d₀ x_min / 2 := by
            have hle1 : ε_m ≤ d₀ x_min / (2 * (R_ts + 1)) := min_le_left _ _
            have h1 := mul_le_mul_of_nonneg_right hle1 hR_ts_pos.le
            have h2 : d₀ x_min / (2 * (R_ts + 1)) * R_ts ≤ d₀ x_min / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
              nlinarith [hm_ζ]
            exact h1.trans h2
          have hd₀_ge : d₀ x_min ≤ d₀ x := hx_min_le hxts
          dsimp only [d₁]
          linarith [abs_le.mp hax]
        · have h0 := image_eq_zero_of_notMem_tsupport hxts
          dsimp only [d₁]; rw [h0, zero_mul, sub_zero]; exact hxΩ'
      have hd₁_zero : ∀ x ∈ frontier Ω \ Γ, d₁ x = 0 := fun x hx ↦ by
        have hx_not_Ω' : x ∉ Ω' := fun hxΩ' ↦ by
          have : d₀ x = 0 := hd₀_fr_zero x hx
          have : 0 < d₀ x := hxΩ'
          linarith
        have hx_not_ts : x ∉ tsupport ζ := fun h ↦ hx_not_Ω' (hζ_ts h)
        dsimp only [d₁]; rw [image_eq_zero_of_notMem_tsupport hx_not_ts, zero_mul, sub_zero]
        exact hd₀_fr_zero x hx
      have hd₁_rest : ∀ x ∈ C_rest, fderiv ℝ d₁ x ≠ 0 := fun x hxC ↦ by
        by_cases hxts : x ∈ tsupport ζ
        · have hfd_ζ : fderiv ℝ ζ x = InnerProductSpace.toDual ℝ E (gradient ζ x) :=
            (hasGradientAt_iff_hasFDerivAt.mp
              (hζ_cd.differentiable (by simp) x).hasGradientAt).fderiv
          have hfd_mul : fderiv ℝ (fun y ↦ ζ y * a y) x =
              ζ x • (a : E →L[ℝ] ℝ) +
                a x • InnerProductSpace.toDual ℝ E (gradient ζ x) := by
            have h1 := fderiv_fun_mul (hζ_cd.differentiable (by simp) x) a.differentiableAt
            rw [h1, hfd_ζ, a.hasFDerivAt.fderiv]
          have hfd_d₁ : fderiv ℝ d₁ x =
              fderiv ℝ d₀ x - (ζ x • (a : E →L[ℝ] ℝ) +
                a x • InnerProductSpace.toDual ℝ E (gradient ζ x)) := by
            change fderiv ℝ (fun y ↦ d₀ y - ζ y * a y) x = _
            rw [fderiv_fun_sub (hd₀_cd.differentiable (by simp) x)
              ((hζ_cd.differentiable (by simp) x).fun_mul a.differentiableAt), hfd_mul]
          have hpert_norm :
              ‖ζ x • a + a x • (InnerProductSpace.toDual ℝ E (gradient ζ x))‖ ≤
                ‖a‖ * (M_ζ + M_ζ * R_ts) := by
            have h1 : ‖ζ x • a‖ ≤ ‖a‖ * M_ζ := by
              rw [norm_smul, Real.norm_eq_abs, mul_comm]
              exact mul_le_mul_of_nonneg_left (hM_ζ_abs x) (norm_nonneg a)
            have h2 : ‖a x • (InnerProductSpace.toDual ℝ E (gradient ζ x))‖ ≤
                ‖a‖ * (M_ζ * R_ts) := by
              rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
              calc |a x| * ‖gradient ζ x‖
                  ≤ (‖a‖ * ‖x‖) * M_ζ :=
                    mul_le_mul (a.le_opNorm x) (hM_ζ_grad x) (norm_nonneg _)
                      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                _ ≤ (‖a‖ * R_ts) * M_ζ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hR_ts x hxts) (norm_nonneg _)) hM_ζ_nn
                _ = ‖a‖ * (M_ζ * R_ts) := by ring
            calc ‖ζ x • a + a x • (InnerProductSpace.toDual ℝ E (gradient ζ x))‖
                ≤ ‖ζ x • a‖ + ‖a x • (InnerProductSpace.toDual ℝ E (gradient ζ x))‖ :=
                  norm_add_le _ _
              _ ≤ ‖a‖ * M_ζ + ‖a‖ * (M_ζ * R_ts) := add_le_add h1 h2
              _ = ‖a‖ * (M_ζ + M_ζ * R_ts) := by ring
          have hsmall : ‖a‖ * (M_ζ + M_ζ * R_ts) < g_min / 2 := by
            have hle1 : ε_m ≤ g_min / (2 * (M_ζ * R_ts + M_ζ + 1)) := min_le_right _ _
            have h1 : ‖a‖ * (M_ζ + M_ζ * R_ts) < ε_m * (M_ζ + M_ζ * R_ts + 1) := by
              have hpos : 0 < M_ζ + M_ζ * R_ts + 1 := by positivity
              calc ‖a‖ * (M_ζ + M_ζ * R_ts)
                  ≤ ‖a‖ * (M_ζ + M_ζ * R_ts + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
                _ < ε_m * (M_ζ + M_ζ * R_ts + 1) :=
                    mul_lt_mul_of_pos_right ha_norm hpos
            have h2 : ε_m * (M_ζ + M_ζ * R_ts + 1) ≤ g_min / 2 := by
              have h1' := mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ M_ζ + M_ζ * R_ts + 1)
              have hrew : g_min / (2 * (M_ζ * R_ts + M_ζ + 1)) * (M_ζ + M_ζ * R_ts + 1) =
                  g_min / 2 := by
                have hne : M_ζ * R_ts + M_ζ + 1 ≠ 0 := by positivity
                field_simp; ring
              exact h1'.trans_eq hrew
            exact h1.trans_le h2
          intro h0
          rw [hfd_d₁, sub_eq_zero] at h0
          have hn1 := hg_min_le x hxC
          rw [h0] at hn1
          linarith [hpert_norm, hsmall]
        · have hev : d₁ =ᶠ[𝓝 x] d₀ := by
            filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hxts] with y hy
            dsimp only [d₁]; rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, sub_zero]
          rw [hev.fderiv_eq]
          intro h0
          exact hxC.2 (hζ_one ⟨hxC.1, h0⟩)
      let K_crit₁ : Set E := {x ∈ closure Ω' | fderiv ℝ d₁ x = 0}
      have hK₁_closed : IsClosed K_crit₁ :=
        isClosed_closure.inter (isClosed_eq (hd₁_cd.continuous_fderiv (by simp)) continuous_const)
      have hK₁_cpt : IsCompact K_crit₁ := hclΩ'_cpt.of_isClosed_subset hK₁_closed fun _ hx ↦ hx.1
      have hK₁_sub_Uζ : K_crit₁ ⊆ U_ζ := fun x ⟨hxcl, hfd⟩ ↦ by
        by_contra hnot
        exact hd₁_rest x ⟨hxcl, hnot⟩ hfd
      have hK₁_fin : K_crit₁.Finite := by
        have hfin_sub := TauCeti.finite_setOfPred_fderiv_sub_eq_zero hK₁_cpt
          (hd₀_cd.continuous_fderiv (by simp)).continuousOn ha_morse hK₁_sub_Uζ
        refine hfin_sub.subset fun x hx ↦ ⟨hx, ?_⟩
        have hxU : x ∈ U_ζ := hK₁_sub_Uζ hx
        have hev : d₁ =ᶠ[𝓝 x] fun y ↦ d₀ y - a y := by
          filter_upwards [hU_ζ_open.mem_nhds hxU] with y hy
          have hy1 : ζ y = 1 := interior_subset hy
          dsimp only [d₁]; rw [hy1, one_mul]
        rw [← hev.fderiv_eq]
        exact hx.2
      refine ⟨d₁, hd₁_cd, hd₁_pos, hd₁_zero, hK₁_fin.toFinset, fun x hxcl hg0 ↦ ?_,
        fun x hx ↦ hU_ζ_sub (hK₁_sub_Uζ (hK₁_fin.mem_toFinset.mp hx))⟩
      exact hK₁_fin.mem_toFinset.mpr ⟨hxcl, by rw [← TauCeti.gradient_eq_zero_iff]; exact hg0⟩
  -- Step C: Push all critical points F into B₀ = Ω' \ closure Ω via C^∞ diffeomorphism Ψ
  obtain ⟨Ψ, Ψ_inv, hΨ_cd, hΨ_inv_cd, hlr, hrl, hfix, hF_to_B₀⟩ :=
    exists_diffeo_finset_into_open hn hΩ'_open hΩ'_conn hB₀_open hB₀_ne inter_subset_left F hF_sub
  let d : E → ℝ := d₁ ∘ Ψ_inv
  have hd_cd : ContDiff ℝ ∞ d := hd₁_cd.comp hΨ_inv_cd
  have hinv_Ω' : ∀ x ∈ Ω', Ψ_inv x ∈ Ω' := fun x hxΩ' ↦ by
    by_contra hnot
    have h1 := (hfix (Ψ_inv x) hnot).1
    rw [hlr] at h1
    exact hnot (h1 ▸ hxΩ')
  have hd_grad_nz : ∀ x ∈ closure Ω, gradient d x ≠ 0 := by
    intro x hxcl hg0
    have hfd0 : fderiv ℝ d x = 0 := TauCeti.gradient_eq_zero_iff.mp hg0
    have hx_inv_cl : Ψ_inv x ∈ closure Ω' := by
      have hxcl' : x ∈ closure Ω' := closure_mono (fun y hy ↦ hOK_sub (Or.inl hy)) hxcl
      by_cases hxΩ' : x ∈ Ω'
      · exact subset_closure (hinv_Ω' x hxΩ')
      · rw [(hfix x hxΩ').2]
        exact hxcl'
    have hcomp_id : fderiv ℝ Ψ_inv x ∘L fderiv ℝ Ψ (Ψ_inv x) = ContinuousLinearMap.id ℝ E := by
      have hΨ_inv_at : HasFDerivAt Ψ_inv (fderiv ℝ Ψ_inv x) (Ψ (Ψ_inv x)) := by
        rw [hlr x]
        exact (hΨ_inv_cd.differentiable (by simp) x).hasFDerivAt
      have hid := hΨ_inv_at.comp (Ψ_inv x)
        (hΨ_cd.differentiable (by simp) (Ψ_inv x)).hasFDerivAt
      have heq_id : Ψ_inv ∘ Ψ = id := funext hrl
      rw [heq_id] at hid
      exact hid.unique (hasFDerivAt_id (Ψ_inv x))
    have hd_fderiv : fderiv ℝ d x = fderiv ℝ d₁ (Ψ_inv x) ∘L fderiv ℝ Ψ_inv x :=
      ((hd₁_cd.differentiable (by simp) (Ψ_inv x)).hasFDerivAt.comp x
        (hΨ_inv_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    have hfd_d₁ : fderiv ℝ d₁ (Ψ_inv x) = 0 := by
      ext v
      have hcomp_v := congrArg (fun L : E →L[ℝ] E ↦ L v) hcomp_id
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp_v
      have h1 := congrArg (fun L : E →L[ℝ] ℝ ↦ L (fderiv ℝ Ψ (Ψ_inv x) v)) hfd0
      rw [hd_fderiv, ContinuousLinearMap.comp_apply, zero_apply, hcomp_v] at h1
      simpa using h1
    have hg_d₁ : gradient d₁ (Ψ_inv x) = 0 := TauCeti.gradient_eq_zero_iff.mpr hfd_d₁
    have hyF : Ψ_inv x ∈ F := hF_fin (Ψ_inv x) hx_inv_cl hg_d₁
    have hxB : x ∈ Ω' ∩ (closure Ω)ᶜ := by
      have hmem := hF_to_B₀ (Ψ_inv x) hyF
      rwa [hlr] at hmem
    exact hxB.2 hxcl
  have hcl_ne : (closure Ω).Nonempty := hΩ.nonempty.mono subset_closure
  have hgrad_d_cont : Continuous (fun x ↦ ‖gradient d x‖) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hd_cd.continuous_fderiv (by simp))).norm
  obtain ⟨x_cd, hx_cd_cl, hx_cd_min⟩ :=
    hΩ.isSmoothBoundedDomain.isCompact_closure.exists_isMinOn hcl_ne hgrad_d_cont.continuousOn
  have hc_d_pos : 0 < ‖gradient d x_cd‖ := norm_pos_iff.mpr (hd_grad_nz x_cd hx_cd_cl)
  refine ⟨d, ‖gradient d x_cd‖, hd_cd.of_le (by simp), hc_d_pos,
    fun x hx ↦ hx_cd_min hx, fun x hx ↦ hd₁_pos (Ψ_inv x) (hinv_Ω' x (hOK_sub hx)),
    fun x hx ↦ ?_⟩
  have hx_not_Ω' : x ∉ Ω' := fun hxΩ' ↦ by
    have h0 : d₀ x = 0 := hd₀_fr_zero x hx
    have hpos : 0 < d₀ x := hxΩ'
    linarith
  change d₁ (Ψ_inv x) = 0
  rw [(hfix x hx_not_Ω').2]
  exact hd₁_zero x hx

/-- **Global Fursikov--Imanuvilov Morse Carleman phase construction (Lemma 1.1).**
For every dimension $n \ge 1$, smooth bounded connected domain $\Omega \subset \mathbb{R}^n$,
nonempty relatively open boundary patch $\Gamma \subseteq \partial\Omega$, and compact subset
$K \subseteq \Omega \cup \Gamma$, there exist $d \in C^4(\mathbb{R}^n)$ and $c_d > 0$ such that
$\|\nabla d(x)\| \ge c_d$ on $\overline{\Omega}$, $d > 0$ on $\Omega \cup K$, and $d = 0$ on
$\partial\Omega \setminus \Gamma$. -/
theorem exists_fursikov_imanuvilov_morsePhase
    {n : ℕ} (hn : 1 ≤ n)
    {Ω Γ K : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    (hΓ_ne : Γ.Nonempty)
    (hΓ_open : ∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω)
    (hK_compact : IsCompact K) (hK_sub : K ⊆ Ω ∪ Γ) :
    ∃ (d : EuclideanSpace ℝ (Fin n) → ℝ) (c_d : ℝ),
      ContDiff ℝ 4 d ∧ 0 < c_d ∧
      (∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖) ∧
      (∀ x ∈ Ω ∪ K, 0 < d x) ∧
      (∀ x ∈ frontier Ω \ Γ, d x = 0) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact morsePhase_oneDim hΩ hΓ_ne hΓ_open hK_sub
  · exact morsePhase_two_le hgt hΩ hΓ_ne hΓ_open hK_compact hK_sub

end HigherDim

end ParabolicInverseSource

end
