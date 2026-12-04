module

public import PaperLib.Dynamics.PlanarPolynomial.EquilibriumClassification
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Star-Monotone Lyapunov Conjugacy to Linear Nodes

## Main definitions

This module works with the canonical planar equilibrium predicates
`Dynamics.LocallyTopologicallyEquivalentAt`, `PaperLib.Dynamics.IsLocallyAsymptoticallyStableAt`,
`PaperLib.Dynamics.IsLocallyRepellingAt`, `PaperLib.Dynamics.IsAttractingNodePortraitAt`, and
`PaperLib.Dynamics.IsRepellingNodePortraitAt`.

## Main results

* `PaperLib.Dynamics.locallyTopologicallyEquivalentAt_neg`: time reversal preserves local
  topological equivalence between planar vector fields.
* `PaperLib.Dynamics.isLocallyAsymptoticallyStableAt_of_fderiv_lt`: a $C^1$ strict Lyapunov
  function satisfying $DW(x)(V(x)) < 0$ near an equilibrium yields local asymptotic stability.
* `PaperLib.Dynamics.isLocallyRepellingAt_of_fderiv_gt`: the time-reversed criterion for
  locally repelling equilibria.
* `PaperLib.Dynamics.isAttractingNodePortraitAt_of_starLyapunov`: a $C^1$ strict Lyapunov function
  satisfying the star-monotonicity condition $DW(x)(x - x_0) > 0$ yields both local asymptotic
  stability and local topological equivalence to `Dynamics.stdAttractingNodeField`.
* `PaperLib.Dynamics.isRepellingNodePortraitAt_of_starLyapunov`: time-reversed counterpart for
  `Dynamics.stdRepellingNodeField`.

## References

* L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer, 2001, Ch. 2.
  DOI `10.1007/978-1-4613-0003-8`, ISBN `978-0-387-95116-4`.
* F. Dumortier, J. Llibre, J. C. Artés, *Qualitative Theory of Planar Differential Systems*,
  Springer, 2006, Ch. 1--2. DOI `10.1007/978-3-540-32902-2`.
-/

public section

open Dynamics Filter Topology Metric
open scoped NNReal

namespace PaperLib.Dynamics

private lemma isOpen_and_convex_image_neg {I : Set ℝ} (hI : IsOpen I ∧ Convex ℝ I) :
    IsOpen (Neg.neg '' I) ∧ Convex ℝ (Neg.neg '' I) :=
  ⟨(Homeomorph.neg ℝ).isOpenMap I hI.1,
    (hI.2.isPreconnected.image Neg.neg continuous_neg.continuousOn).convex⟩

private lemma neg_transport_helper {V₁ V₂ : (ℝ × ℝ) → (ℝ × ℝ)} {U₁ U₂ : Set (ℝ × ℝ)}
    {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {τ τ' : ℝ ≃ₜ ℝ}
    (hτ' : ∀ t : ℝ, τ' t = -τ (-t)) (hτ'_symm : ∀ s : ℝ, τ'.symm s = -τ.symm (-s))
    (hfwd : ∀ (I : Set ℝ) (γ : ℝ → ℝ × ℝ), IsOpen I ∧ Convex ℝ I →
      ((∀ t ∈ I, HasDerivAt γ (V₁ (γ t)) t) ∧ Set.MapsTo γ I U₁) →
      (∀ s ∈ τ '' I,
        HasDerivAt (fun u ↦ φ (γ (τ.symm u))) (V₂ (φ (γ (τ.symm s)))) s) ∧
        Set.MapsTo (fun u ↦ φ (γ (τ.symm u))) (τ '' I) U₂) :
    ∀ (I : Set ℝ) (γ : ℝ → ℝ × ℝ), IsOpen I ∧ Convex ℝ I →
      ((∀ t ∈ I, HasDerivAt γ (-V₁ (γ t)) t) ∧ Set.MapsTo γ I U₁) →
      (∀ s ∈ τ' '' I,
        HasDerivAt (fun u ↦ φ (γ (τ'.symm u))) (-V₂ (φ (γ (τ'.symm s)))) s) ∧
        Set.MapsTo (fun u ↦ φ (γ (τ'.symm u))) (τ' '' I) U₂ := by
  intro I γ hI ⟨hγd, hγm⟩
  let I₁ : Set ℝ := Neg.neg '' I
  let γ₁ : ℝ → ℝ × ℝ := fun t ↦ γ (-t)
  have hγ₁d : ∀ u ∈ I₁, HasDerivAt γ₁ (V₁ (γ₁ u)) u := by
    rintro u ⟨t, ht, rfl⟩
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) (-t) := (hasDerivAt_id (-t)).neg
    have hγ' : HasDerivAt γ (-V₁ (γ (-(-t)))) (-(-t)) := by
      simpa only [neg_neg] using hγd t ht
    exact ((hγ'.scomp (-t) hneg).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_deriv (by simp [γ₁])
  have hγ₁m : Set.MapsTo γ₁ I₁ U₁ := by
    rintro u ⟨t, ht, rfl⟩; simpa [γ₁] using hγm ht
  obtain ⟨hηd, hηm⟩ := hfwd I₁ γ₁ (isOpen_and_convex_image_neg hI) ⟨hγ₁d, hγ₁m⟩
  refine ⟨?_, ?_⟩
  · rintro s ⟨t, ht, rfl⟩
    have hs_mem : -(τ' t) ∈ τ '' I₁ := ⟨-t, ⟨t, ht, rfl⟩, by simp [hτ']⟩
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) (τ' t) := (hasDerivAt_id (τ' t)).neg
    have hd := (hηd (-(τ' t)) hs_mem).scomp (τ' t) hneg
    exact (hd.congr_of_eventuallyEq
      (.of_forall fun u ↦ by simp [γ₁, hτ'_symm])).congr_deriv
      (by simp [γ₁, hτ'_symm, hτ'])
  · rintro s ⟨t, ht, rfl⟩
    have hs_mem : -(τ' t) ∈ τ '' I₁ := ⟨-t, ⟨t, ht, rfl⟩, by simp [hτ']⟩
    simpa [γ₁, hτ'_symm, hτ'] using hηm hs_mem

/-- Time reversal preserves local topological equivalence between planar vector fields. -/
theorem locallyTopologicallyEquivalentAt_neg
    {V₁ V₂ : (ℝ × ℝ) → (ℝ × ℝ)} {x₁ x₂ : ℝ × ℝ}
    (h : LocallyTopologicallyEquivalentAt V₁ x₁ V₂ x₂) :
    LocallyTopologicallyEquivalentAt (fun x ↦ -V₁ x) x₁ (fun x ↦ -V₂ x) x₂ := by
  rcases h with ⟨U₁, U₂, φ, τ, hU₁, hU₂, hx₁, hx₂, hφx, hφU, hτ, hτ0, hfwd, hbwd⟩
  let τ' : ℝ ≃ₜ ℝ :=
    { toFun := fun t ↦ -τ (-t)
      invFun := fun s ↦ -τ.symm (-s)
      left_inv := fun t ↦ by simp
      right_inv := fun s ↦ by simp
      continuous_toFun := (τ.continuous.comp continuous_neg).neg
      continuous_invFun := (τ.symm.continuous.comp continuous_neg).neg }
  refine ⟨U₁, U₂, φ, τ', hU₁, hU₂, hx₁, hx₂, hφx, hφU,
    fun _ _ hab ↦ neg_lt_neg (hτ (neg_lt_neg hab)), by simp [τ', hτ0], ?_, ?_⟩
  · exact neg_transport_helper (fun _ ↦ rfl) (fun _ ↦ rfl) hfwd
  · exact neg_transport_helper (φ := φ.symm) (τ := τ.symm) (τ' := τ'.symm)
      (fun _ ↦ rfl) (fun _ ↦ rfl) hbwd

private def clampBox (x₀ : ℝ × ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max (x₀.1 - r) (min (x₀.1 + r) p.1), max (x₀.2 - r) (min (x₀.2 + r) p.2))

private lemma continuous_clampBox (x₀ : ℝ × ℝ) (r : ℝ) : Continuous (clampBox x₀ r) :=
  ((continuous_const.max (continuous_const.min continuous_fst))).prodMk
    (continuous_const.max (continuous_const.min continuous_snd))

private lemma mem_closedBall_prod_iff {p x₀ : ℝ × ℝ} {r : ℝ} :
    p ∈ closedBall x₀ r ↔ |p.1 - x₀.1| ≤ r ∧ |p.2 - x₀.2| ≤ r := by
  simp only [mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff, Prod.fst_sub,
    Prod.snd_sub, Real.norm_eq_abs]

private lemma clampBox_mem_closedBall (x₀ : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) (p : ℝ × ℝ) :
    clampBox x₀ r p ∈ closedBall x₀ r := by
  rw [mem_closedBall_prod_iff]
  dsimp [clampBox]
  refine ⟨abs_sub_le_iff.mpr ⟨?_, ?_⟩, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have := min_le_left (x₀.1 + r) p.1
    linarith [max_le (by linarith : x₀.1 - r ≤ x₀.1 + r) this]
  · linarith [le_max_left (x₀.1 - r) (min (x₀.1 + r) p.1)]
  · have := min_le_left (x₀.2 + r) p.2
    linarith [max_le (by linarith : x₀.2 - r ≤ x₀.2 + r) this]
  · linarith [le_max_left (x₀.2 - r) (min (x₀.2 + r) p.2)]

private lemma clampBox_eq_self {x₀ p : ℝ × ℝ} {r : ℝ} (hp : p ∈ closedBall x₀ r) :
    clampBox x₀ r p = p := by
  rw [mem_closedBall_prod_iff] at hp
  rcases hp with ⟨h1, h2⟩
  rw [abs_sub_le_iff] at h1 h2
  ext <;> dsimp [clampBox]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma abs_max_sub_max_le (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 := le_max_left c v; have h2 := le_max_right c v
    have h3 := le_abs_self (u - v); have h4 : 0 ≤ |u - v| := abs_nonneg _
    exact sub_le_iff_le_add'.mpr (max_le (by linarith) (by linarith))
  · have h1 := le_max_left c u; have h2 := le_max_right c u
    have h3 := neg_le_abs (u - v); have h4 : 0 ≤ |u - v| := abs_nonneg _
    exact sub_le_iff_le_add'.mpr (max_le (by linarith) (by linarith))

private lemma abs_min_sub_min_le (d u v : ℝ) : |min d u - min d v| ≤ |u - v| := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 := min_le_left d u; have h2 := min_le_right d u
    have h3 := le_abs_self (u - v); have h4 : 0 ≤ |u - v| := abs_nonneg _
    exact sub_le_comm.mp (le_min (by linarith) (by linarith))
  · have h1 := min_le_left d v; have h2 := min_le_right d v
    have h3 := neg_le_abs (u - v); have h4 : 0 ≤ |u - v| := abs_nonneg _
    exact sub_le_comm.mp (le_min (by linarith) (by linarith))

private lemma lipschitzWith_clampBox (x₀ : ℝ × ℝ) (r : ℝ) :
    LipschitzWith 1 (clampBox x₀ r) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, clampBox]
  refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  · exact (abs_max_sub_max_le _ _ _).trans (abs_min_sub_min_le _ _ _)
  · exact (abs_max_sub_max_le _ _ _).trans (abs_min_sub_min_le _ _ _)

/-- A $C^1$ strict Lyapunov function satisfying $DW(x)(V(x)) < 0$ on a deleted closed ball
around an equilibrium $x_0$ guarantees local asymptotic stability. -/
theorem isLocallyAsymptoticallyStableAt_of_fderiv_lt
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (hballU : closedBall x₀ r ⊆ U)
    (hV : ContDiffOn ℝ 1 V U) (hV0 : V x₀ = 0)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U) (hW0 : W x₀ = 0)
    (hW_pos : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → 0 < W x)
    (hW_dec : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → fderiv ℝ W x (V x) < 0) :
    IsLocallyAsymptoticallyStableAt V x₀ := by
  let Wc : (ℝ × ℝ) → ℝ := fun x ↦ W (clampBox x₀ r x)
  let D : (ℝ × ℝ) → ℝ := fun x ↦ -(fderiv ℝ W (clampBox x₀ r x) (V (clampBox x₀ r x)))
  have hclamp_mem : ∀ x, clampBox x₀ r x ∈ U :=
    fun x ↦ hballU (clampBox_mem_closedBall x₀ hr.le x)
  have hWc_cont : Continuous Wc :=
    hW.continuousOn.comp_continuous (continuous_clampBox x₀ r) hclamp_mem
  have hfd_cont : Continuous fun x ↦ fderiv ℝ W (clampBox x₀ r x) :=
    (hW.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous (continuous_clampBox x₀ r)
      hclamp_mem
  have hVc_cont : Continuous fun x ↦ V (clampBox x₀ r x) :=
    hV.continuousOn.comp_continuous (continuous_clampBox x₀ r) hclamp_mem
  have hD_cont : Continuous D :=
    (isBoundedBilinearMap_apply.continuous.comp (hfd_cont.prodMk hVc_cont)).neg
  have hsub : closedBall x₀ (r / 2) ⊆ closedBall x₀ r :=
    closedBall_subset_closedBall (half_le_self hr.le)
  refine isLocallyAsymptoticallyStableAt_of_lyapunov hV0 (half_pos hr)
    (hV.continuousOn.mono (hsub.trans hballU)) hWc_cont
    (by simp [Wc, clampBox_eq_self (mem_closedBall_self hr.le), hW0])
    (fun x hx hne ↦ by simpa [Wc, clampBox_eq_self (hsub hx)] using hW_pos x (hsub hx) hne)
    hD_cont (fun x hx hne ↦ by simpa [D, clampBox_eq_self (hsub hx)] using hW_dec x (hsub hx) hne)
    ?_
  intro T _ γ hγ hball t ht
  have hγt_U : γ t ∈ U := hballU (hsub (hball t ht))
  have hW_fd_at : HasFDerivAt W (fderiv ℝ W (γ t)) (γ t) :=
    ((hW.contDiffAt (hU.mem_nhds hγt_U)).differentiableAt_one).hasFDerivAt
  have hderiv_W : HasDerivWithinAt (fun s ↦ W (γ s)) (fderiv ℝ W (γ t) (V (γ t)))
      (Set.Icc 0 T) t :=
    hW_fd_at.comp_hasDerivWithinAt t (hγ t ht)
  have hcongr : ∀ s ∈ Set.Icc (0 : ℝ) T, Wc (γ s) = W (γ s) := fun s hs ↦ by
    simp [Wc, clampBox_eq_self (hsub (hball s hs))]
  exact (hderiv_W.congr hcongr (hcongr t ht)).congr_deriv
    (by simp [D, clampBox_eq_self (hsub (hball t ht))])

/-- Time-reversed Fréchet Lyapunov criterion for locally repelling equilibria. -/
theorem isLocallyRepellingAt_of_fderiv_gt
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (hballU : closedBall x₀ r ⊆ U)
    (hV : ContDiffOn ℝ 1 V U) (hV0 : V x₀ = 0)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U) (hW0 : W x₀ = 0)
    (hW_pos : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → 0 < W x)
    (hW_inc : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → 0 < fderiv ℝ W x (V x)) :
    IsLocallyRepellingAt V x₀ := by
  refine isLocallyAsymptoticallyStableAt_of_fderiv_lt hU hr hballU hV.neg (by simp [hV0])
    hW hW0 hW_pos fun x hx hne ↦ ?_
  simpa using hW_inc x hx hne

private lemma continuous_ite_of_isClosed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {K L : Set α} (hK : IsClosed K) (hL : IsClosed L) (hKL : K ∪ L = Set.univ)
    {f g : α → β} (hf : ContinuousOn f K) (hg : ContinuousOn g L)
    (hfg : ∀ x ∈ K ∩ L, f x = g x) :
    Continuous (fun x ↦ @ite _ (x ∈ K) (Classical.propDecidable _) (f x) (g x)) := by
  classical
  refine continuous_iff_isClosed.mpr fun C hC ↦ ?_
  have hpre :
      (fun x ↦ if x ∈ K then f x else g x) ⁻¹' C = (K ∩ f ⁻¹' C) ∪ (L ∩ g ⁻¹' C) := by
    ext x
    by_cases hxK : x ∈ K
    · by_cases hxL : x ∈ L
      · simp [hxK, hxL, hfg x ⟨hxK, hxL⟩]
      · simp [hxK, hxL]
    · have hxL : x ∈ L := (hKL ▸ Set.mem_univ x).resolve_left hxK
      simp [hxK, hxL]
  rw [hpre]
  exact (hf.preimage_isClosed_of_isClosed hK hC).union (hg.preimage_isClosed_of_isClosed hL hC)

private lemma eq_globalSolution_of_mem_closedBall
    {V Vc : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0} (hLip : LipschitzWith K Vc) {r : ℝ}
    (hVc_eq : ∀ x ∈ closedBall (0 : ℝ × ℝ) r, Vc x = V x)
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    {γ : ℝ → ℝ × ℝ} (hγd : ∀ t ∈ I, HasDerivAt γ (V (γ t)) t)
    (hγm : Set.MapsTo γ I (closedBall (0 : ℝ × ℝ) r))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    γ t = ODE.globalSolution Vc hLip (γ t₀) (t - t₀) := by
  let η : ℝ → ℝ × ℝ := fun s ↦ ODE.globalSolution Vc hLip (γ t₀) (s - t₀)
  have hγd' : ∀ s ∈ I, HasDerivAt γ (Vc (γ s)) s := fun s hs ↦
    (hγd s hs).congr_deriv (hVc_eq (γ s) (hγm hs)).symm
  have hηd : ∀ s : ℝ, HasDerivAt η (Vc (η s)) s := fun s ↦ by
    simpa [η, Function.comp_def, one_smul] using
      (ODE.hasDerivAt_globalSolution Vc hLip (γ t₀) (s - t₀)).scomp s
        ((hasDerivAt_id s).sub_const t₀)
  rcases le_total t₀ t with hle | hle
  · have hIcc : Set.Icc t₀ t ⊆ I := hI_conv.ordConnected.out ht₀ ht
    have hdist := dist_le_of_trajectories_ODE (v := fun _ ↦ Vc) (K := K) (a := t₀) (b := t)
      (f := γ) (g := η) (δ := 0) (fun _ ↦ hLip)
      (fun s hs ↦ (hγd' s (hIcc hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hγd' s (hIcc (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (fun s _ ↦ (hηd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hηd s).hasDerivWithinAt) (by simp [η]) t ⟨hle, le_rfl⟩
    rw [zero_mul, dist_le_zero] at hdist; exact hdist
  · let f₁ : ℝ → ℝ × ℝ := fun u ↦ γ (t₀ - u)
    let g₁ : ℝ → ℝ × ℝ := fun u ↦ η (t₀ - u)
    have hIcc : Set.Icc t t₀ ⊆ I := hI_conv.ordConnected.out ht ht₀
    have hf₁d : ∀ u ∈ Set.Icc (0 : ℝ) (t₀ - t), HasDerivAt f₁ (-Vc (f₁ u)) u := fun u hu ↦ by
      have hm : t₀ - u ∈ I := hIcc ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simpa [f₁, Function.comp_def] using
        (hγd' (t₀ - u) hm).scomp u ((hasDerivAt_const u t₀).sub (hasDerivAt_id u))
    have hg₁d : ∀ u : ℝ, HasDerivAt g₁ (-Vc (g₁ u)) u := fun u ↦ by
      simpa [g₁, Function.comp_def] using
        (hηd (t₀ - u)).scomp u ((hasDerivAt_const u t₀).sub (hasDerivAt_id u))
    have hdist := dist_le_of_trajectories_ODE (v := fun _ z ↦ -Vc z) (K := K) (a := 0)
      (b := t₀ - t) (f := f₁) (g := g₁) (δ := 0) (fun _ ↦ hLip.neg)
      (fun u hu ↦ (hf₁d u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hf₁d u (Set.Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u _ ↦ (hg₁d u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg₁d u).hasDerivWithinAt) (by simp [f₁, g₁, η]) (t₀ - t)
      ⟨sub_nonneg.mpr hle, le_rfl⟩
    rw [zero_mul, dist_le_zero] at hdist
    simpa [f₁, g₁] using hdist

private lemma eq_of_deriv_eq_stdAttractingNode {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {η : ℝ → ℝ × ℝ}
    (hη : ∀ t ∈ J, HasDerivAt η (stdAttractingNodeField (η t)) t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    η t = Real.exp (s - t) • η s := by
  let g₁ : ℝ → ℝ := fun u ↦ Real.exp u * (η u).1
  let g₂ : ℝ → ℝ := fun u ↦ Real.exp u * (η u).2
  have hg₁ : ∀ u ∈ J, HasDerivAt g₁ 0 u := fun u hu ↦ by
    have h1 : HasDerivAt (fun v ↦ (η v).1) (-(η u).1) u :=
      (hasFDerivAt_fst.comp_hasDerivAt u (hη u hu)).congr_deriv
        (by simp [stdAttractingNodeField_apply])
    convert (Real.hasDerivAt_exp u).mul h1 using 1; ring
  have hg₂ : ∀ u ∈ J, HasDerivAt g₂ 0 u := fun u hu ↦ by
    have h2 : HasDerivAt (fun v ↦ (η v).2) (-(η u).2) u :=
      (hasFDerivAt_snd.comp_hasDerivAt u (hη u hu)).congr_deriv
        (by simp [stdAttractingNodeField_apply])
    convert (Real.hasDerivAt_exp u).mul h2 using 1; ring
  have hconst : ∀ {g : ℝ → ℝ}, (∀ u ∈ J, HasDerivAt g 0 u) → g t = g s := fun hg ↦
    hJ_conv.is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hg u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hg u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hJ_open.uniqueDiffWithinAt hu)]
        simp)
      ht hs
  ext
  · have h1 := congrArg (fun a ↦ Real.exp (-t) * a) (hconst hg₁)
    dsimp [g₁] at h1
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add, neg_add_eq_sub] at h1
    simpa [smul_eq_mul] using h1
  · have h2 := congrArg (fun a ↦ Real.exp (-t) * a) (hconst hg₂)
    dsimp [g₂] at h2
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add, neg_add_eq_sub] at h2
    simpa [smul_eq_mul] using h2

private def starSublevel (W : (ℝ × ℝ) → ℝ) (r ρ₀ : ℝ) : Set (ℝ × ℝ) :=
  {x ∈ closedBall (0 : ℝ × ℝ) r | W x ≤ ρ₀}

private def starOpen (W : (ℝ × ℝ) → ℝ) (r ρ₀ : ℝ) : Set (ℝ × ℝ) :=
  {x ∈ ball (0 : ℝ × ℝ) r | W x < ρ₀}

private def starLevel (W : (ℝ × ℝ) → ℝ) (r ρ₀ : ℝ) : Set (ℝ × ℝ) :=
  {x ∈ closedBall (0 : ℝ × ℝ) r | W x = ρ₀}

private lemma starSublevel_subset_ball {W : (ℝ × ℝ) → ℝ} {r ρ₀ : ℝ}
    (hρ₀_lt : ∀ x ∈ sphere (0 : ℝ × ℝ) r, ρ₀ < W x) :
    starSublevel W r ρ₀ ⊆ ball (0 : ℝ × ℝ) r := by
  intro x hx
  rcases lt_or_eq_of_le (mem_closedBall.mp hx.1) with hlt | heq
  · exact mem_ball.mpr hlt
  · exact absurd (hρ₀_lt x (mem_sphere.mpr heq)) (not_lt.mpr hx.2)

private lemma starOpen_subset_starSublevel (W : (ℝ × ℝ) → ℝ) (r ρ₀ : ℝ) :
    starOpen W r ρ₀ ⊆ starSublevel W r ρ₀ := fun _ hx ↦ ⟨ball_subset_closedBall hx.1, hx.2.le⟩

private lemma starSublevel_union_compl_starOpen (W : (ℝ × ℝ) → ℝ) (r ρ₀ : ℝ) :
    starSublevel W r ρ₀ ∪ (starOpen W r ρ₀)ᶜ = Set.univ := by
  ext x; by_cases hx : x ∈ starOpen W r ρ₀
  · simp [starOpen_subset_starSublevel W r ρ₀ hx]
  · simp [hx]

private lemma starSublevel_inter_compl_starOpen {W : (ℝ × ℝ) → ℝ} {r ρ₀ : ℝ}
    (hρ₀_lt : ∀ x ∈ sphere (0 : ℝ × ℝ) r, ρ₀ < W x) :
    starSublevel W r ρ₀ ∩ (starOpen W r ρ₀)ᶜ = starLevel W r ρ₀ := by
  ext x; constructor
  · rintro ⟨hxK, hxU⟩
    refine ⟨hxK.1, le_antisymm hxK.2 ?_⟩
    by_contra hlt; exact hxU ⟨starSublevel_subset_ball hρ₀_lt hxK, not_le.mp hlt⟩
  · rintro ⟨hxcb, hxW⟩; exact ⟨⟨hxcb, hxW.le⟩, fun hxU ↦ (hxW ▸ hxU.2).false⟩

private lemma isClosed_starSublevel {W : (ℝ × ℝ) → ℝ} {r : ℝ} (ρ₀ : ℝ)
    (hW_cont : ContinuousOn W (closedBall (0 : ℝ × ℝ) r)) : IsClosed (starSublevel W r ρ₀) :=
  hW_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic

private lemma isCompact_starSublevel {W : (ℝ × ℝ) → ℝ} {r : ℝ} (ρ₀ : ℝ)
    (hW_cont : ContinuousOn W (closedBall (0 : ℝ × ℝ) r)) : IsCompact (starSublevel W r ρ₀) :=
  (isCompact_closedBall (0 : ℝ × ℝ) r).of_isClosed_subset
    (isClosed_starSublevel ρ₀ hW_cont) (fun _ hx ↦ hx.1)

private lemma isCompact_starLevel {W : (ℝ × ℝ) → ℝ} {r : ℝ} (ρ₀ : ℝ)
    (hW_cont : ContinuousOn W (closedBall (0 : ℝ × ℝ) r)) : IsCompact (starLevel W r ρ₀) :=
  (isCompact_closedBall (0 : ℝ × ℝ) r).of_isClosed_subset
    (hW_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
    (fun _ hx ↦ hx.1)

private lemma isOpen_starOpen {U : Set (ℝ × ℝ)} (hU : IsOpen U) {W : (ℝ × ℝ) → ℝ}
    {r : ℝ} (ρ₀ : ℝ) (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U)
    (hW : ContDiffOn ℝ 1 W U) : IsOpen (starOpen W r ρ₀) := by
  refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
  have hcont : ContinuousAt W x :=
    (hW.contDiffAt (hU.mem_nhds (hballU (ball_subset_closedBall hx.1)))).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds hx.1)
      (hcont.eventually (isOpen_Iio.mem_nhds hx.2)))
  exact ⟨δ, hδ, fun y hy ↦ hball hy⟩

private lemma globalSolution_zero_eq {V Vc : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hLip : LipschitzWith K Vc) (hV0 : V 0 = 0) (hVc0 : Vc 0 = V 0) (t : ℝ) :
    ODE.globalSolution Vc hLip (0 : ℝ × ℝ) t = 0 := by
  have h0 : (fun _ : ℝ ↦ (0 : ℝ × ℝ)) = ODE.globalSolution Vc hLip (0 : ℝ × ℝ) :=
    ODE.eq_globalSolution Vc hLip (γ := fun _ ↦ 0) fun s ↦ by
      simpa [hVc0, hV0] using hasDerivAt_const s (0 : ℝ × ℝ)
  exact (congrFun h0 t).symm

private lemma globalSolution_eq_zero_iff {V Vc : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hLip : LipschitzWith K Vc) (hV0 : V 0 = 0) (hVc0 : Vc 0 = V 0)
    {x : ℝ × ℝ} {t : ℝ} : ODE.globalSolution Vc hLip x t = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ globalSolution_zero_eq hLip hV0 hVc0 t⟩
  calc
    x = ODE.globalSolution Vc hLip x (t + -t) := by simp
    _ = ODE.globalSolution Vc hLip (ODE.globalSolution Vc hLip x t) (-t) :=
      ODE.globalSolution_add Vc hLip x t (-t)
    _ = 0 := by rw [h, globalSolution_zero_eq hLip hV0 hVc0 (-t)]

private lemma hasDerivAt_W_comp_flow {V Vc : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hLip : LipschitzWith K Vc) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r : ℝ} (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U)
    (hVc_eq : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, Vc z = V z)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U)
    {x : ℝ × ℝ} {s : ℝ} (hmem : ODE.globalSolution Vc hLip x s ∈ closedBall (0 : ℝ × ℝ) r) :
    HasDerivAt (fun u ↦ W (ODE.globalSolution Vc hLip x u))
      (fderiv ℝ W (ODE.globalSolution Vc hLip x s)
        (V (ODE.globalSolution Vc hLip x s))) s := by
  have hfd : HasFDerivAt W (fderiv ℝ W (ODE.globalSolution Vc hLip x s))
      (ODE.globalSolution Vc hLip x s) :=
    ((hW.contDiffAt (hU.mem_nhds (hballU hmem))).differentiableAt_one).hasFDerivAt
  exact (hfd.comp_hasDerivAt s (ODE.hasDerivAt_globalSolution Vc hLip x s)).congr_deriv
    (by rw [hVc_eq _ hmem])

private lemma antitoneOn_W_comp_flow {V Vc : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hLip : LipschitzWith K Vc) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r : ℝ} (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U)
    (hV0 : V 0 = 0) (hVc_eq : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, Vc z = V z)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U)
    (hW_dec : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, z ≠ 0 → fderiv ℝ W z (V z) < 0)
    {x : ℝ × ℝ} {a b : ℝ}
    (hmem : ∀ s ∈ Set.Icc a b, ODE.globalSolution Vc hLip x s ∈ closedBall (0 : ℝ × ℝ) r) :
    AntitoneOn (fun s ↦ W (ODE.globalSolution Vc hLip x s)) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun s ↦ W (ODE.globalSolution Vc hLip x s)) (Set.Icc a b) :=
    hW.continuousOn.comp (ODE.continuous_globalSolution_apply Vc hLip x).continuousOn
      fun s hs ↦ hballU (hmem s hs)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
    (fun s hs ↦ (hasDerivAt_W_comp_flow hLip hU hballU hVc_eq hW
      (hmem s (interior_subset hs))).differentiableAt.differentiableWithinAt)
    fun s hs ↦ ?_
  have hs' := interior_subset hs
  rw [(hasDerivAt_W_comp_flow hLip hU hballU hVc_eq hW (hmem s hs')).deriv]
  by_cases h0 : ODE.globalSolution Vc hLip x s = 0
  · simp [h0, hV0]
  · exact (hW_dec _ (hmem s hs') h0).le

private lemma strictAntiOn_W_comp_flow {V Vc : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hLip : LipschitzWith K Vc) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U)
    (hV0 : V 0 = 0) (hVc_eq : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, Vc z = V z)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U)
    (hW_dec : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, z ≠ 0 → fderiv ℝ W z (V z) < 0)
    {x : ℝ × ℝ} (hx : x ≠ 0) {a b : ℝ}
    (hmem : ∀ s ∈ Set.Icc a b, ODE.globalSolution Vc hLip x s ∈ closedBall (0 : ℝ × ℝ) r) :
    StrictAntiOn (fun s ↦ W (ODE.globalSolution Vc hLip x s)) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun s ↦ W (ODE.globalSolution Vc hLip x s)) (Set.Icc a b) :=
    hW.continuousOn.comp (ODE.continuous_globalSolution_apply Vc hLip x).continuousOn
      fun s hs ↦ hballU (hmem s hs)
  have hVc0 : Vc 0 = V 0 := hVc_eq 0 (mem_closedBall_self hr.le)
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun s hs ↦ ?_
  have hs' := interior_subset hs
  rw [(hasDerivAt_W_comp_flow hLip hU hballU hVc_eq hW (hmem s hs')).deriv]
  exact hW_dec _ (hmem s hs') (mt (globalSolution_eq_zero_iff hLip hV0 hVc0).mp hx)

private lemma globalSolution_mem_starSublevel_of_nonneg
    {V Vc : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0} (hLip : LipschitzWith K Vc)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {r ρ₀ : ℝ} (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U)
    (hV0 : V 0 = 0) (hVc_eq : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, Vc z = V z)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U)
    (hW_dec : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, z ≠ 0 → fderiv ℝ W z (V z) < 0)
    (hρ₀_lt : ∀ z ∈ sphere (0 : ℝ × ℝ) r, ρ₀ < W z)
    {x : ℝ × ℝ} (hx : x ∈ starSublevel W r ρ₀) {t : ℝ} (ht : 0 ≤ t) :
    (∀ s ∈ Set.Icc 0 t, ODE.globalSolution Vc hLip x s ∈ closedBall (0 : ℝ × ℝ) r) ∧
      ODE.globalSolution Vc hLip x t ∈ starSublevel W r ρ₀ ∧
      W (ODE.globalSolution Vc hLip x t) ≤ W x := by
  have hstay : ∀ s ∈ Set.Icc 0 t,
      ODE.globalSolution Vc hLip x s ∈ closedBall (0 : ℝ × ℝ) r := by
    by_contra hexit; push Not at hexit
    rcases hexit with ⟨s₁, hs₁, hs₁_out⟩
    rw [mem_closedBall, not_le] at hs₁_out
    let E : Set ℝ := {s ∈ Set.Icc 0 t | r ≤ dist (ODE.globalSolution Vc hLip x s) 0}
    have hφ_cont : Continuous fun s ↦ dist (ODE.globalSolution Vc hLip x s) (0 : ℝ × ℝ) :=
      (ODE.continuous_globalSolution_apply Vc hLip x).dist continuous_const
    have hE_closed : IsClosed E := isClosed_Icc.inter (isClosed_le continuous_const hφ_cont)
    have hE_bdd : BddBelow E := ⟨0, fun _ hz ↦ hz.1.1⟩
    let T₁ : ℝ := sInf E
    have hT₁_mem : T₁ ∈ E := hE_closed.csInf_mem ⟨s₁, hs₁, hs₁_out.le⟩ hE_bdd
    have hT₁_pos : 0 < T₁ := lt_of_le_of_ne hT₁_mem.1.1 fun h0 ↦ by
      have hle : r ≤ dist (ODE.globalSolution Vc hLip x 0) 0 := h0 ▸ hT₁_mem.2
      rw [ODE.globalSolution_zero] at hle
      linarith [mem_ball.mp (starSublevel_subset_ball hρ₀_lt hx)]
    have hT₁_le : ∀ s ∈ Set.Ico 0 T₁, dist (ODE.globalSolution Vc hLip x s) 0 < r := by
      intro s hs; by_contra hge; rw [not_lt] at hge
      have hs_mem : s ∈ E := ⟨⟨hs.1, hs.2.le.trans hT₁_mem.1.2⟩, hge⟩
      exact not_lt.mpr (csInf_le hE_bdd hs_mem) hs.2
    have hT₁_cb : dist (ODE.globalSolution Vc hLip x T₁) 0 ≤ r := by
      refine le_of_tendsto
        (hφ_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio T₁))) ?_
      filter_upwards [Ico_mem_nhdsLT hT₁_pos] with s hs; exact (hT₁_le s hs).le
    have hIcc_T₁ : ∀ s ∈ Set.Icc 0 T₁,
        ODE.globalSolution Vc hLip x s ∈ closedBall (0 : ℝ × ℝ) r := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact mem_closedBall.mpr hT₁_cb
      · exact mem_closedBall.mpr (hT₁_le s ⟨hs.1, hlt⟩).le
    have hWle := (antitoneOn_W_comp_flow hLip hU hballU hV0 hVc_eq hW hW_dec hIcc_T₁)
      ⟨le_rfl, hT₁_mem.1.1⟩ ⟨hT₁_mem.1.1, le_rfl⟩ hT₁_mem.1.1
    dsimp only at hWle; rw [ODE.globalSolution_zero] at hWle
    linarith [hx.2, hρ₀_lt _ (mem_sphere.mpr (le_antisymm hT₁_cb hT₁_mem.2))]
  have hWle := (antitoneOn_W_comp_flow hLip hU hballU hV0 hVc_eq hW hW_dec hstay)
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only at hWle; rw [ODE.globalSolution_zero] at hWle
  exact ⟨hstay, ⟨hstay t ⟨ht, le_rfl⟩, hWle.trans hx.2⟩, hWle⟩

private noncomputable def unitDir (x : ℝ × ℝ) : sphere (0 : ℝ × ℝ) 1 :=
  if hx : x = 0 then ⟨(1, 0), by simp⟩
  else ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma unitDir_coe_of_ne_zero {x : ℝ × ℝ} (hx : x ≠ 0) :
    (unitDir x : ℝ × ℝ) = ‖x‖⁻¹ • x := by simp [unitDir, hx]

private lemma unitDir_smul_of_pos {c : ℝ} (hc : 0 < c) (x : ℝ × ℝ) :
    unitDir (c • x) = unitDir x := by
  by_cases hx : x = 0
  · simp [hx]
  · apply Subtype.ext
    rw [unitDir_coe_of_ne_zero (smul_ne_zero hc.ne' hx), unitDir_coe_of_ne_zero hx, norm_smul,
      Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
    congr 1; field_simp [hc.ne']

private lemma continuousOn_unitDir : ContinuousOn unitDir ({(0 : ℝ × ℝ)}ᶜ) := by
  have hnorm : ContinuousOn (fun x : ℝ × ℝ ↦ ‖x‖⁻¹ • x) ({(0 : ℝ × ℝ)}ᶜ) :=
    (continuous_norm.continuousOn.inv₀ fun x hx ↦ norm_ne_zero_iff.mpr hx).smul
      continuousOn_id
  have hcoe : ContinuousOn (fun x : ℝ × ℝ ↦ (unitDir x : ℝ × ℝ)) ({(0 : ℝ × ℝ)}ᶜ) :=
    hnorm.congr fun x hx ↦ unitDir_coe_of_ne_zero hx
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  exact continuousOn_iff_continuous_domRestrict.mp hcoe

private lemma strictMonoOn_W_smul {U : Set (ℝ × ℝ)} (hU : IsOpen U) {r : ℝ}
    (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U) {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U)
    (hW_star : ∀ x ∈ closedBall (0 : ℝ × ℝ) r, x ≠ 0 → 0 < fderiv ℝ W x (x - 0))
    (u : sphere (0 : ℝ × ℝ) 1) :
    StrictMonoOn (fun t ↦ W (t • (u : ℝ × ℝ))) (Set.Icc 0 r) := by
  have hu_norm : ‖(u : ℝ × ℝ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hcont : ContinuousOn (fun t ↦ W (t • (u : ℝ × ℝ))) (Set.Icc 0 r) :=
    hW.continuousOn.comp (continuous_id.smul continuous_const).continuousOn fun t ht ↦ by
      apply hballU
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
      exact ht.2
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 r) hcont fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have htu_cb : t • (u : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le, hu_norm, mul_one]
    exact ht.2.le
  have htu_ne : t • (u : ℝ × ℝ) ≠ 0 := by
    intro h0
    have hnorm0 : ‖t • (u : ℝ × ℝ)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg ht.1.le, hu_norm, mul_one] at hnorm0
    exact ht.1.ne' hnorm0
  have hfd : HasFDerivAt W (fderiv ℝ W (t • (u : ℝ × ℝ))) (t • (u : ℝ × ℝ)) :=
    ((hW.contDiffAt (hU.mem_nhds (hballU htu_cb))).differentiableAt_one).hasFDerivAt
  have hd : HasDerivAt (fun s ↦ W (s • (u : ℝ × ℝ)))
      (fderiv ℝ W (t • (u : ℝ × ℝ)) (u : ℝ × ℝ)) t :=
    (hfd.comp_hasDerivAt t ((hasDerivAt_id t).smul_const (u : ℝ × ℝ))).congr_deriv (by simp)
  have hu_eq : (u : ℝ × ℝ) = t⁻¹ • (t • (u : ℝ × ℝ)) := (inv_smul_smul₀ ht.1.ne' _).symm
  have hmap : fderiv ℝ W (t • (u : ℝ × ℝ)) (u : ℝ × ℝ) =
      t⁻¹ * fderiv ℝ W (t • (u : ℝ × ℝ)) (t • (u : ℝ × ℝ)) := by
    conv_lhs => arg 2; rw [hu_eq]
    rw [map_smul, smul_eq_mul]
  rw [hd.deriv, hmap]
  have hstar := hW_star (t • (u : ℝ × ℝ)) htu_cb htu_ne
  rw [sub_zero] at hstar
  exact mul_pos (inv_pos.mpr ht.1) hstar

private lemma exists_radialHomeo {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r ρ₀ : ℝ} (hr : 0 < r) (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U) (hW0 : W 0 = 0)
    (hW_star : ∀ x ∈ closedBall (0 : ℝ × ℝ) r, x ≠ 0 → 0 < fderiv ℝ W x (x - 0))
    (hρ₀_pos : 0 < ρ₀) (hρ₀_lt : ∀ x ∈ sphere (0 : ℝ × ℝ) r, ρ₀ < W x) :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), F 0 = 0 ∧
      (∀ x, x ∈ starSublevel W r ρ₀ ↔ ‖F x‖ ≤ 1) ∧
      (∀ x, x ∈ starLevel W r ρ₀ ↔ ‖F x‖ = 1) := by
  classical
  have hray_ex : ∀ u : sphere (0 : ℝ × ℝ) 1,
      ∃ t ∈ Set.Ioo 0 r, W (t • (u : ℝ × ℝ)) = ρ₀ := by
    intro u
    have hu_norm : ‖(u : ℝ × ℝ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hcont : ContinuousOn (fun t ↦ W (t • (u : ℝ × ℝ))) (Set.Icc 0 r) :=
      hW.continuousOn.comp (continuous_id.smul continuous_const).continuousOn fun t ht ↦ by
        apply hballU
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
        exact ht.2
    have hr_sph : r • (u : ℝ × ℝ) ∈ sphere (0 : ℝ × ℝ) r := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le, hu_norm, mul_one]
    obtain ⟨t, htIcc, htW⟩ := intermediate_value_Icc hr.le hcont
      ⟨by rw [zero_smul, hW0]; exact hρ₀_pos.le, (hρ₀_lt _ hr_sph).le⟩
    dsimp only at htW
    exact ⟨t, ⟨lt_of_le_of_ne htIcc.1 fun h0 ↦ by rw [← h0, zero_smul, hW0] at htW; linarith,
      lt_of_le_of_ne htIcc.2 fun hreq ↦ by rw [hreq] at htW; linarith [hρ₀_lt _ hr_sph]⟩, htW⟩
  let R : sphere (0 : ℝ × ℝ) 1 → ℝ := fun u ↦ Classical.choose (hray_ex u)
  have hR_Ioo : ∀ u, R u ∈ Set.Ioo 0 r := fun u ↦ (Classical.choose_spec (hray_ex u)).1
  have hWR : ∀ u, W (R u • (u : ℝ × ℝ)) = ρ₀ := fun u ↦ (Classical.choose_spec (hray_ex u)).2
  have hR_cont : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro u₀; rw [Metric.continuousAt_iff]; intro ε hε
    have hR0 := hR_Ioo u₀
    let a : ℝ := max 0 (R u₀ - ε); let b : ℝ := min r (R u₀ + ε)
    have ha_Icc : a ∈ Set.Icc 0 r :=
      ⟨le_max_left _ _, (max_lt hR0.1 (by linarith)).le.trans hR0.2.le⟩
    have hb_Icc : b ∈ Set.Icc 0 r :=
      ⟨hR0.1.le.trans (lt_min hR0.2 (by linarith)).le, min_le_left _ _⟩
    have hsmono0 := strictMonoOn_W_smul hU hballU hW hW_star u₀
    have hWa_lt : W (a • (u₀ : ℝ × ℝ)) < ρ₀ :=
      hWR u₀ ▸ hsmono0 ha_Icc ⟨hR0.1.le, hR0.2.le⟩ (max_lt hR0.1 (by linarith))
    have hWb_gt : ρ₀ < W (b • (u₀ : ℝ × ℝ)) :=
      hWR u₀ ▸ hsmono0 ⟨hR0.1.le, hR0.2.le⟩ hb_Icc (lt_min hR0.2 (by linarith))
    have hcont_ray : ∀ c ∈ Set.Icc 0 r,
        Continuous fun u : sphere (0 : ℝ × ℝ) 1 ↦ W (c • (u : ℝ × ℝ)) := fun c hc ↦
      hW.continuousOn.comp_continuous
        ((continuous_const : Continuous fun _ : sphere (0 : ℝ × ℝ) 1 ↦ c).smul
          continuous_subtype_val)
        fun u ↦ by
          apply hballU
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc.1,
            mem_sphere_zero_iff_norm.mp u.2, mul_one]
          exact hc.2
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (((hcont_ray a ha_Icc).continuousAt.eventually (isOpen_Iio.mem_nhds hWa_lt)).and
        ((hcont_ray b hb_Icc).continuousAt.eventually (isOpen_Ioi.mem_nhds hWb_gt)))
    refine ⟨δ, hδ, fun {u} hu ↦ ?_⟩
    obtain ⟨hWa, hWb⟩ := hball hu
    have hRu := hR_Ioo u; have hsmono := strictMonoOn_W_smul hU hballU hW hW_star u
    have h1 : a < R u := by
      by_contra hle; rw [not_lt] at hle
      linarith [hsmono.monotoneOn ⟨hRu.1.le, hRu.2.le⟩ ha_Icc hle, hWR u]
    have h2 : R u < b := by
      by_contra hle; rw [not_lt] at hle
      linarith [hsmono.monotoneOn hb_Icc ⟨hRu.1.le, hRu.2.le⟩ hle, hWR u]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (R u₀ - ε)], by linarith [min_le_right r (R u₀ + ε)]⟩
  have : CompactSpace (sphere (0 : ℝ × ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℝ × ℝ) 1)
  have : Nonempty (sphere (0 : ℝ × ℝ) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hR_cont.continuousOn
  let rmin : ℝ := R u₀
  have hrmin : 0 < rmin := (hR_Ioo u₀).1
  let f : (ℝ × ℝ) → (ℝ × ℝ) := fun x ↦ if x = 0 then 0 else (R (unitDir x))⁻¹ • x
  let g : (ℝ × ℝ) → (ℝ × ℝ) := fun y ↦ if y = 0 then 0 else R (unitDir y) • y
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro x; by_cases hx : x = 0
    · subst hx
      refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε * rmin, mul_pos hε hrmin, fun {y} hy ↦ ?_⟩
      have hf0 : f 0 = 0 := by simp [f]
      rw [dist_zero_right] at hy; rw [hf0, dist_zero_right]
      by_cases hy0 : y = 0
      · simpa [f, hy0] using hε
      · have hyf : ‖f y‖ = (R (unitDir y))⁻¹ * ‖y‖ := by
          simp [f, hy0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_Ioo _).1.le)]
        calc
          ‖f y‖ ≤ rmin⁻¹ * ‖y‖ := by
            rw [hyf]; exact mul_le_mul_of_nonneg_right
              ((inv_le_inv₀ (hR_Ioo _).1 hrmin).mpr (hu₀ (Set.mem_univ _))) (norm_nonneg _)
          _ < rmin⁻¹ * (ε * rmin) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hrmin)
          _ = ε := by field_simp [hrmin.ne']
    · have hf_on : ContinuousOn f ({(0 : ℝ × ℝ)}ᶜ) :=
        (((hR_cont.comp_continuousOn continuousOn_unitDir).inv₀
          fun z _ ↦ (hR_Ioo _).1.ne').smul continuousOn_id).congr
          fun z hz ↦ by have hzn : z ≠ 0 := hz; simp [f, hzn]
      exact (hf_on x hx).continuousAt (isOpen_compl_singleton.mem_nhds hx)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro y; by_cases hy : y = 0
    · subst hy
      refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / r, div_pos hε hr, fun {z} hz ↦ ?_⟩
      have hg0 : g 0 = 0 := by simp [g]
      rw [dist_zero_right] at hz; rw [hg0, dist_zero_right]
      by_cases hz0 : z = 0
      · simpa [g, hz0] using hε
      · have hzg : ‖g z‖ = R (unitDir z) * ‖z‖ := by
          simp [g, hz0, norm_smul, Real.norm_of_nonneg (hR_Ioo _).1.le]
        calc
          ‖g z‖ ≤ r * ‖z‖ := by
            rw [hzg]; exact mul_le_mul_of_nonneg_right (hR_Ioo _).2.le (norm_nonneg _)
          _ < r * (ε / r) := mul_lt_mul_of_pos_left hz hr
          _ = ε := mul_div_cancel₀ ε hr.ne'
    · have hg_on : ContinuousOn g ({(0 : ℝ × ℝ)}ᶜ) :=
        ((hR_cont.comp_continuousOn continuousOn_unitDir).smul continuousOn_id).congr
          fun z hz ↦ by have hzn : z ≠ 0 := hz; simp [g, hzn]
      exact (hg_on y hy).continuousAt (isOpen_compl_singleton.mem_nhds hy)
  let F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := f, invFun := g, continuous_toFun := hf_cont, continuous_invFun := hg_cont
      left_inv := fun x ↦ by
        by_cases hx : x = 0
        · simp [f, g, hx]
        · have hpos : 0 < (R (unitDir x))⁻¹ := inv_pos.mpr (hR_Ioo _).1
          simp [f, g, hx, smul_ne_zero hpos.ne' hx, unitDir_smul_of_pos hpos, smul_smul,
            mul_inv_cancel₀ (hR_Ioo _).1.ne']
      right_inv := fun y ↦ by
        by_cases hy : y = 0
        · simp [f, g, hy]
        · have hpos : 0 < R (unitDir y) := (hR_Ioo _).1
          simp [f, g, hy, smul_ne_zero hpos.ne' hy, unitDir_smul_of_pos hpos, smul_smul,
            inv_mul_cancel₀ hpos.ne'] }
  refine ⟨F, by simp [F, f], ?_, ?_⟩
  · intro x; by_cases hx : x = 0
    · subst hx; simp [starSublevel, hr.le, hW0, hρ₀_pos.le, F, f]
    · have hR := hR_Ioo (unitDir x)
      have hnormF : ‖F x‖ = (R (unitDir x))⁻¹ * ‖x‖ := by
        simp [F, f, hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.1.le)]
      rw [hnormF, inv_mul_le_one₀ hR.1]
      have hx_eq : x = ‖x‖ • (unitDir x : ℝ × ℝ) := by
        rw [unitDir_coe_of_ne_zero hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
          one_smul]
      have hsmono := strictMonoOn_W_smul hU hballU hW hW_star (unitDir x)
      constructor
      · intro hxK; by_contra hlt; rw [not_le] at hlt
        have hWgt : ρ₀ < W x := by
          rw [hx_eq, ← hWR (unitDir x)]
          exact hsmono ⟨hR.1.le, hR.2.le⟩ ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hxK.1⟩ hlt
        exact not_lt.mpr hxK.2 hWgt
      · intro hx_le
        refine ⟨mem_closedBall_zero_iff.mpr (hx_le.trans hR.2.le), ?_⟩
        rw [hx_eq, ← hWR (unitDir x)]
        exact hsmono.monotoneOn ⟨norm_nonneg x, hx_le.trans hR.2.le⟩ ⟨hR.1.le, hR.2.le⟩ hx_le
  · intro x; by_cases hx : x = 0
    · subst hx; simp [starLevel, hW0, hρ₀_pos.ne, F, f]
    · have hR := hR_Ioo (unitDir x)
      have hnormF : ‖F x‖ = (R (unitDir x))⁻¹ * ‖x‖ := by
        simp [F, f, hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.1.le)]
      rw [hnormF, inv_mul_eq_iff_eq_mul₀ hR.1.ne', mul_one]
      have hx_eq : x = ‖x‖ • (unitDir x : ℝ × ℝ) := by
        rw [unitDir_coe_of_ne_zero hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
          one_smul]
      have hsmono := strictMonoOn_W_smul hU hballU hW hW_star (unitDir x)
      constructor
      · intro hxS
        refine hsmono.injOn ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hxS.1⟩
          ⟨hR.1.le, hR.2.le⟩ ?_
        rw [← hx_eq, hxS.2, hWR (unitDir x)]
      · intro hnorm_eq
        refine ⟨mem_closedBall_zero_iff.mpr (hnorm_eq ▸ hR.2.le), ?_⟩
        rw [hx_eq, hnorm_eq, hWR (unitDir x)]

private noncomputable def hittingSet (Φ : (ℝ × ℝ) → ℝ → (ℝ × ℝ))
    (K₀ : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Set ℝ :=
  {t : ℝ | t ≤ 0 ∧ ∀ s ∈ Set.Icc t 0, Φ x s ∈ K₀}

private noncomputable def hittingTime (Φ : (ℝ × ℝ) → ℝ → (ℝ × ℝ))
    (K₀ : Set (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  sInf (hittingSet Φ K₀ x)

private lemma hittingSet_nonempty {Φ : (ℝ × ℝ) → ℝ → (ℝ × ℝ)} {K₀ : Set (ℝ × ℝ)}
    (hΦ0 : ∀ x, Φ x 0 = x) {x : ℝ × ℝ} (hx : x ∈ K₀) : (hittingSet Φ K₀ x).Nonempty :=
  ⟨0, le_rfl, fun s hs ↦ by have hs0 : s = 0 := le_antisymm hs.2 hs.1; simpa [hs0, hΦ0 x] using hx⟩

private lemma hittingTime_mem_hittingSet {Φ : (ℝ × ℝ) → ℝ → (ℝ × ℝ)} {K₀ : Set (ℝ × ℝ)}
    (hΦ_cont : ∀ x, Continuous (Φ x)) (hΦ0 : ∀ x, Φ x 0 = x) (hK₀ : IsClosed K₀)
    {x : ℝ × ℝ} (hx : x ∈ K₀) (hbdd : BddBelow (hittingSet Φ K₀ x)) :
    hittingTime Φ K₀ x ∈ hittingSet Φ K₀ x := by
  let T := hittingTime Φ K₀ x
  have hT_le : T ≤ 0 := csInf_le hbdd ⟨le_rfl, fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1; simpa [hs0, hΦ0 x] using hx⟩
  refine ⟨hT_le, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · rcases eq_or_lt_of_le hT_le with hT0 | hT_neg
    · dsimp [T] at hT0; rw [hT0, hΦ0 x]; exact hx
    · refine hK₀.mem_of_tendsto
        ((hΦ_cont x).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi T))) ?_
      filter_upwards [Ioc_mem_nhdsGT hT_neg] with u hu
      obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt (hittingSet_nonempty hΦ0 hx) hu.1
      exact ht.2 u ⟨htu.le, hu.2⟩
  · obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt (hittingSet_nonempty hΦ0 hx) hlt
    exact ht.2 s ⟨hts.le, hs.2⟩

private lemma exists_hittingTime_props
    {V Vc : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0} (hLip : LipschitzWith K Vc)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {r ρ₀ : ℝ} (hr : 0 < r)
    (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U)
    (hV : ContDiffOn ℝ 1 V U) (hV0 : V 0 = 0)
    (hVc_eq : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, Vc z = V z)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U) (hW0 : W 0 = 0)
    (hW_pos : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, z ≠ 0 → 0 < W z)
    (hW_dec : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, z ≠ 0 → fderiv ℝ W z (V z) < 0)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_lt : ∀ z ∈ sphere (0 : ℝ × ℝ) r, ρ₀ < W z)
    {F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hF_level : ∀ x, x ∈ starLevel W r ρ₀ ↔ ‖F x‖ = 1) :
    let Φ := ODE.globalSolution Vc hLip
    let K₀ := starSublevel W r ρ₀
    let T := hittingTime Φ K₀
    (∀ x ∈ K₀ \ {0}, T x ≤ 0) ∧
      (∀ x ∈ K₀ \ {0}, Φ x (T x) ∈ starLevel W r ρ₀) ∧
      (∀ x ∈ K₀ \ {0}, ∀ t ≤ 0, Φ x t ∈ starLevel W r ρ₀ → t = T x) ∧
      ContinuousOn T (K₀ \ {0}) ∧
      Tendsto T (𝓝[K₀ \ {0}] 0) atBot := by
  let Φ := ODE.globalSolution Vc hLip
  let K₀ := starSublevel W r ρ₀; let S := starLevel W r ρ₀; let U₁ := starOpen W r ρ₀
  let T := hittingTime Φ K₀
  have hW_cb : ContinuousOn W (closedBall (0 : ℝ × ℝ) r) := hW.continuousOn.mono hballU
  have hK₀_closed : IsClosed K₀ := isClosed_starSublevel ρ₀ hW_cb
  have hK₀_comp : IsCompact K₀ := isCompact_starSublevel ρ₀ hW_cb
  have hU₁_open : IsOpen U₁ := isOpen_starOpen hU ρ₀ hballU hW
  have hbdd : ∀ x ∈ K₀ \ {0}, BddBelow (hittingSet Φ K₀ x) := by
    rintro x ⟨hxK, hx0⟩
    let A : Set (ℝ × ℝ) := {z ∈ K₀ | W x ≤ W z}
    have hA_closed : IsClosed A :=
      (hW_cb.mono fun _ (hz : _ ∈ K₀) ↦ hz.1).preimage_isClosed_of_isClosed hK₀_closed isClosed_Ici
    have hA_comp : IsCompact A := hK₀_comp.of_isClosed_subset hA_closed (fun _ hz ↦ hz.1)
    let D : (ℝ × ℝ) → ℝ := fun z ↦ -(fderiv ℝ W z (V z))
    have hfdW_A : ContinuousOn (fderiv ℝ W) A :=
      (hW.continuousOn_fderiv_of_isOpen hU le_rfl).mono fun _ hz ↦ hballU hz.1.1
    have hV_A : ContinuousOn V A := hV.continuousOn.mono fun _ hz ↦ hballU hz.1.1
    have hD_cont : ContinuousOn D A :=
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn (hfdW_A.prodMk hV_A)).neg
    have hD_pos : ∀ z ∈ A, 0 < D z := fun z hz ↦
      neg_pos.mpr (hW_dec z hz.1.1 fun h0 ↦ by
        have := hz.2; rw [h0, hW0] at this; linarith [hW_pos x hxK.1 hx0])
    obtain ⟨z₀, hz₀, hz₀_min⟩ := hA_comp.exists_isMinOn ⟨x, hxK, le_rfl⟩ hD_cont
    let c : ℝ := D z₀; have hc : 0 < c := hD_pos z₀ hz₀
    refine ⟨-(ρ₀ / c), fun t ht ↦ ?_⟩
    have hstay_cb : ∀ s ∈ Set.Icc t 0, Φ x s ∈ closedBall (0 : ℝ × ℝ) r := fun s hs ↦ (ht.2 s hs).1
    have hW_ant := antitoneOn_W_comp_flow hLip hU hballU hV0 hVc_eq hW hW_dec hstay_cb
    have hcont_W : ContinuousOn (fun u ↦ W (Φ x u)) (Set.Icc t 0) :=
      hW.continuousOn.comp (ODE.continuous_globalSolution_apply Vc hLip x).continuousOn
        fun s hs ↦ hballU (hstay_cb s hs)
    have hdiff_W : DifferentiableOn ℝ (fun u ↦ W (Φ x u)) (interior (Set.Icc t 0)) :=
      fun s hs ↦ ((hasDerivAt_W_comp_flow hLip hU hballU hVc_eq hW
        (hstay_cb s (interior_subset hs))).differentiableAt).differentiableWithinAt
    have hbound_deriv : ∀ s ∈ interior (Set.Icc t 0), deriv (fun u ↦ W (Φ x u)) s ≤ -c :=
      fun s hs ↦ by
        have hs' := interior_subset hs
        rw [(hasDerivAt_W_comp_flow hLip hU hballU hVc_eq hW (hstay_cb s hs')).deriv]
        have hle : c ≤ D (Φ x s) :=
          hz₀_min ⟨ht.2 s hs', by simpa [Φ] using hW_ant hs' ⟨ht.1, le_rfl⟩ hs'.2⟩
        dsimp [D, c] at hle; linarith
    have hsub := (convex_Icc t 0).image_sub_le_mul_sub_of_deriv_le hcont_W hdiff_W hbound_deriv
      t ⟨le_rfl, ht.1⟩ 0 ⟨ht.1, le_rfl⟩ ht.1
    dsimp only [Φ] at hsub; rw [ODE.globalSolution_zero] at hsub
    have hWt_le : W (ODE.globalSolution Vc hLip x t) ≤ ρ₀ := (ht.2 t ⟨le_rfl, ht.1⟩).2
    have hWx_pos : 0 < W x := hW_pos x hxK.1 hx0
    rw [neg_le]; exact (le_div_iff₀' hc).mpr (by linarith)
  have hT_mem : ∀ x ∈ K₀ \ {0}, T x ∈ hittingSet Φ K₀ x := fun x hx ↦
    hittingTime_mem_hittingSet (ODE.continuous_globalSolution_apply Vc hLip)
      (ODE.globalSolution_zero Vc hLip) hK₀_closed hx.1 (hbdd x hx)
  have hT_nonpos : ∀ x ∈ K₀ \ {0}, T x ≤ 0 := fun x hx ↦ (hT_mem x hx).1
  have hΦT_mem : ∀ x ∈ K₀ \ {0}, Φ x (T x) ∈ S := by
    intro x hx
    dsimp only [S]; rw [← starSublevel_inter_compl_starOpen hρ₀_lt]
    refine ⟨(hT_mem x hx).2 (T x) ⟨le_rfl, hT_nonpos x hx⟩, fun hU₁_mem ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((ODE.continuous_globalSolution_apply Vc hLip x).continuousAt.eventually
        (hU₁_open.mem_nhds hU₁_mem))
    have ht'_mem : T x - δ / 2 ∈ hittingSet Φ K₀ x := by
      refine ⟨by linarith [hT_nonpos x hx], fun s hs ↦ ?_⟩
      rcases le_or_gt s (T x) with hsT | hTs
      · refine starOpen_subset_starSublevel W r ρ₀ (hball (y := s) ?_)
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith⟩
      · exact (hT_mem x hx).2 s ⟨hTs.le, hs.2⟩
    have hle : T x ≤ T x - δ / 2 := csInf_le (hbdd x hx) ht'_mem
    linarith
  have hT_le_of_mem : ∀ x ∈ K₀ \ {0}, ∀ t ≤ 0, Φ x t ∈ K₀ → T x ≤ t := fun x hx t ht hmem ↦
    csInf_le (hbdd x hx) ⟨ht, fun s hs ↦ by
      have hfwd := globalSolution_mem_starSublevel_of_nonneg hLip hU hballU hV0 hVc_eq hW hW_dec
        hρ₀_lt hmem (sub_nonneg.mpr hs.1)
      have hadd : Φ (Φ x t) (s - t) = Φ x s := by
        dsimp only [Φ]; rw [← ODE.globalSolution_add]; congr 1; ring
      exact hadd ▸ hfwd.2.1⟩
  have heq_of_mem : ∀ x ∈ K₀ \ {0}, ∀ t ≤ 0, Φ x t ∈ S → t = T x := by
    intro x hx t ht hmem
    rcases eq_or_lt_of_le (hT_le_of_mem x hx t ht ⟨hmem.1, hmem.2.le⟩) with heq | hlt
    · exact heq.symm
    · exfalso
      have hsanti := strictAntiOn_W_comp_flow hLip hU hr hballU hV0 hVc_eq hW hW_dec hx.2
        fun s hs ↦ ((hT_mem x hx).2 s hs).1
      have hW_lt := hsanti ⟨le_rfl, hT_nonpos x hx⟩ ⟨hlt.le, ht⟩ hlt
      have hW_T : W (ODE.globalSolution Vc hLip x (T x)) = ρ₀ := (hΦT_mem x hx).2
      have hW_t : W (ODE.globalSolution Vc hLip x t) = ρ₀ := hmem.2
      dsimp only at hW_lt
      rw [hW_T, hW_t] at hW_lt; exact lt_irrefl _ hW_lt
  have hlt_iff : ∀ x ∈ K₀ \ {0}, ∀ t ≤ 0, T x < t ↔ Φ x t ∈ U₁ := by
    intro x hx t ht
    have hsanti := strictAntiOn_W_comp_flow hLip hU hr hballU hV0 hVc_eq hW hW_dec hx.2
      fun s hs ↦ ((hT_mem x hx).2 s hs).1
    constructor
    · intro hlt
      refine ⟨starSublevel_subset_ball hρ₀_lt ((hT_mem x hx).2 t ⟨hlt.le, ht⟩), ?_⟩
      rw [← (hΦT_mem x hx).2]; exact hsanti ⟨le_rfl, hT_nonpos x hx⟩ ⟨hlt.le, ht⟩ hlt
    · intro hU₁
      rcases eq_or_lt_of_le (hT_le_of_mem x hx t ht (starOpen_subset_starSublevel W r ρ₀ hU₁))
        with heq | hlt
      · exfalso; linarith [hU₁.2, (heq ▸ (hΦT_mem x hx).2 : W (Φ x t) = ρ₀)]
      · exact hlt
  have hT_cont : ContinuousOn T (K₀ \ {0}) := by
    intro x₀ hx₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    let t₁ : ℝ := T x₀ - ε / 2
    have ht₁_le : t₁ ≤ 0 := by dsimp [t₁]; linarith [hT_nonpos x₀ hx₀]
    have hΦ_t₁_out : Φ x₀ t₁ ∉ K₀ := fun hm ↦ by
      have hle : T x₀ ≤ t₁ := hT_le_of_mem x₀ hx₀ t₁ ht₁_le hm
      dsimp [t₁] at hle; linarith
    have hev₁ : ∀ᶠ z in 𝓝[K₀ \ {0}] x₀, Φ z t₁ ∉ K₀ :=
      (((ODE.continuous_globalSolution Vc hLip).comp
        (continuous_const.prodMk continuous_id)).continuousAt.eventually
          (hK₀_closed.isOpen_compl.mem_nhds hΦ_t₁_out)).filter_mono nhdsWithin_le_nhds
    have hev_lo : ∀ᶠ z in 𝓝[K₀ \ {0}] x₀, T x₀ - ε < T z := by
      filter_upwards [eventually_mem_nhdsWithin, hev₁] with z hz hnot
      have ht₁_lt_Tz : t₁ < T z := by
        by_contra hle; rw [not_lt] at hle; exact hnot ((hT_mem z hz).2 t₁ ⟨hle, ht₁_le⟩)
      dsimp [t₁] at ht₁_lt_Tz; linarith
    have hev_hi : ∀ᶠ z in 𝓝[K₀ \ {0}] x₀, T z < T x₀ + ε := by
      rcases eq_or_lt_of_le (hT_nonpos x₀ hx₀) with hT0 | hT_neg
      · filter_upwards [eventually_mem_nhdsWithin] with z hz; linarith [hT_nonpos z hz]
      · let t₂ : ℝ := min 0 (T x₀ + ε / 2)
        have ht₂_le : t₂ ≤ 0 := min_le_left _ _
        have hΦ_t₂_in : Φ x₀ t₂ ∈ U₁ :=
          (hlt_iff x₀ hx₀ t₂ ht₂_le).mp (lt_min hT_neg (by linarith))
        have hev₂ : ∀ᶠ z in 𝓝[K₀ \ {0}] x₀, Φ z t₂ ∈ U₁ :=
          (((ODE.continuous_globalSolution Vc hLip).comp
            (continuous_const.prodMk continuous_id)).continuousAt.eventually
              (hU₁_open.mem_nhds hΦ_t₂_in)).filter_mono nhdsWithin_le_nhds
        filter_upwards [eventually_mem_nhdsWithin, hev₂] with z hz hin
        linarith [(hlt_iff z hz t₂ ht₂_le).mpr hin, min_le_right 0 (T x₀ + ε / 2)]
    filter_upwards [hev_lo, hev_hi] with z hlo hhi
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hT_atBot : Tendsto T (𝓝[K₀ \ {0}] 0) atBot := by
    have hS_ne : S.Nonempty := ⟨F.symm (1, 0), (hF_level _).mpr (by simp)⟩
    obtain ⟨σ₀, hσ₀, hσ₀_min⟩ := (isCompact_starLevel ρ₀ hW_cb).exists_isMinOn hS_ne
      continuous_norm.continuousOn
    let δS : ℝ := ‖σ₀‖
    have hδS : 0 < δS := norm_pos_iff.mpr fun h0 ↦ by
      have := hσ₀.2; rw [h0, hW0] at this; linarith
    have hVc0 : Vc 0 = V 0 := hVc_eq 0 (mem_closedBall_self hr.le)
    rw [tendsto_atBot]; intro M
    let K₁ : ℝ := (K : ℝ) + 1; have hK₁ : 0 < K₁ := by positivity
    let η : ℝ := δS * Real.exp (K₁ * M)
    rw [eventually_nhdsWithin_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨η, mul_pos hδS (Real.exp_pos _), fun {x} hx hxK ↦ ?_⟩
    have hT_le := hT_nonpos x hxK
    have hgron := ODE.dist_globalSolution_le Vc hLip x 0 (T x)
    rw [globalSolution_zero_eq hLip hV0 hVc0, dist_zero_right, dist_zero_right,
      abs_of_nonpos hT_le] at hgron
    have hexp_le : Real.exp ((K : ℝ) * (-T x)) ≤ Real.exp (K₁ * (-T x)) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (neg_nonneg.mpr hT_le))
    have hbound : δS < η * Real.exp (K₁ * (-T x)) := calc
      δS ≤ ‖Φ x (T x)‖ := hσ₀_min (hΦT_mem x hxK)
      _ ≤ ‖x‖ * Real.exp ((K : ℝ) * (-T x)) := hgron
      _ ≤ ‖x‖ * Real.exp (K₁ * (-T x)) := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg x)
      _ < η * Real.exp (K₁ * (-T x)) :=
        mul_lt_mul_of_pos_right (by simpa [dist_zero_right] using hx) (Real.exp_pos _)
    have hmul : η * Real.exp (K₁ * (-T x)) = δS * Real.exp (K₁ * (M - T x)) := by
      dsimp [η]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hmul] at hbound
    have hpos : 0 < K₁ * (M - T x) :=
      Real.one_lt_exp_iff.mp ((lt_mul_iff_one_lt_right hδS).mp hbound)
    linarith [(mul_pos_iff_of_pos_left hK₁).mp hpos]
  exact ⟨hT_nonpos, hΦT_mem, heq_of_mem, hT_cont, hT_atBot⟩

private lemma uniform_decay_on_starLevel
    {V Vc : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0} (hLip : LipschitzWith K Vc)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {r ρ₀ : ℝ} (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U)
    (hV : ContDiffOn ℝ 1 V U) (hV0 : V 0 = 0)
    (hVc_eq : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, Vc z = V z)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U) (hW0 : W 0 = 0)
    (hW_pos : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, z ≠ 0 → 0 < W z)
    (hW_dec : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, z ≠ 0 → fderiv ℝ W z (V z) < 0)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_lt : ∀ z ∈ sphere (0 : ℝ × ℝ) r, ρ₀ < W z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ ≥ 0, ∀ σ ∈ starLevel W r ρ₀, ∀ t ≥ T₀, ‖ODE.globalSolution Vc hLip σ t‖ < ε := by
  let Φ := ODE.globalSolution Vc hLip; let K₀ := starSublevel W r ρ₀
  have hW_cb : ContinuousOn W (closedBall (0 : ℝ × ℝ) r) := hW.continuousOn.mono hballU
  have hK₀_closed : IsClosed K₀ := isClosed_starSublevel ρ₀ hW_cb
  have hK₀_comp : IsCompact K₀ := isCompact_starSublevel ρ₀ hW_cb
  let Bε : Set (ℝ × ℝ) := {z ∈ K₀ | ε ≤ ‖z‖}
  by_cases hB_empty : Bε = ∅
  · refine ⟨0, le_rfl, fun σ hσ t ht ↦ ?_⟩
    have hmem : Φ σ t ∈ K₀ := (globalSolution_mem_starSublevel_of_nonneg hLip hU hballU hV0 hVc_eq
      hW hW_dec hρ₀_lt ⟨hσ.1, hσ.2.le⟩ ht).2.1
    by_contra hle; rw [not_lt] at hle
    have hBmem : Φ σ t ∈ Bε := ⟨hmem, hle⟩; rw [hB_empty] at hBmem; exact hBmem
  · have hB_ne : Bε.Nonempty := Set.nonempty_iff_ne_empty.mpr hB_empty
    have hB_comp : IsCompact Bε := hK₀_comp.of_isClosed_subset
      (hK₀_closed.inter (isClosed_le continuous_const continuous_norm)) (fun _ hz ↦ hz.1)
    obtain ⟨z₁, hz₁, hz₁_min⟩ := hB_comp.exists_isMinOn hB_ne (hW_cb.mono fun _ hz ↦ hz.1.1)
    let η : ℝ := W z₁
    have hη_pos : 0 < η := hW_pos z₁ hz₁.1.1 fun h0 ↦ by
      have := hz₁.2; rw [h0, norm_zero] at this; linarith
    have hlt_of_W_lt : ∀ z ∈ K₀, W z < η → ‖z‖ < ε := fun z hz hWz ↦ by
      dsimp [η] at hWz
      by_contra hle; rw [not_lt] at hle
      have hmin : W z₁ ≤ W z := hz₁_min ⟨hz, hle⟩
      linarith
    let Aη : Set (ℝ × ℝ) := {z ∈ K₀ | η ≤ W z}
    by_cases hA_empty : Aη = ∅
    · refine ⟨0, le_rfl, fun σ hσ t ht ↦ ?_⟩
      have hmem : Φ σ t ∈ K₀ := (globalSolution_mem_starSublevel_of_nonneg hLip hU hballU hV0 hVc_eq
        hW hW_dec hρ₀_lt ⟨hσ.1, hσ.2.le⟩ ht).2.1
      refine hlt_of_W_lt _ hmem ?_
      by_contra hle; rw [not_lt] at hle
      have hAmem : Φ σ t ∈ Aη := ⟨hmem, hle⟩; rw [hA_empty] at hAmem; exact hAmem
    · have hA_ne : Aη.Nonempty := Set.nonempty_iff_ne_empty.mpr hA_empty
      have hA_closed : IsClosed Aη :=
        (hW_cb.mono fun _ (hz : _ ∈ K₀) ↦ hz.1).preimage_isClosed_of_isClosed
          hK₀_closed isClosed_Ici
      have hA_comp : IsCompact Aη := hK₀_comp.of_isClosed_subset hA_closed (fun _ hz ↦ hz.1)
      let D : (ℝ × ℝ) → ℝ := fun z ↦ -(fderiv ℝ W z (V z))
      have hfdW_Aη : ContinuousOn (fderiv ℝ W) Aη :=
        (hW.continuousOn_fderiv_of_isOpen hU le_rfl).mono fun _ hz ↦ hballU hz.1.1
      have hV_Aη : ContinuousOn V Aη := hV.continuousOn.mono fun _ hz ↦ hballU hz.1.1
      have hD_cont : ContinuousOn D Aη :=
        (isBoundedBilinearMap_apply.continuous.comp_continuousOn (hfdW_Aη.prodMk hV_Aη)).neg
      obtain ⟨z₂, hz₂, hz₂_min⟩ := hA_comp.exists_isMinOn hA_ne hD_cont
      let c : ℝ := D z₂
      have hc : 0 < c := neg_pos.mpr (hW_dec z₂ hz₂.1.1 fun h0 ↦ by
        have := hz₂.2; rw [h0, hW0] at this; linarith)
      let T₀ : ℝ := ρ₀ / c + 1
      have hT₀ : 0 ≤ T₀ := add_nonneg (div_nonneg hρ₀_pos.le hc.le) zero_le_one
      refine ⟨T₀, hT₀, fun σ hσ t ht ↦ ?_⟩
      have hfwd := globalSolution_mem_starSublevel_of_nonneg hLip hU hballU hV0 hVc_eq
        hW hW_dec hρ₀_lt ⟨hσ.1, hσ.2.le⟩ (hT₀.trans ht)
      refine hlt_of_W_lt _ hfwd.2.1 ?_
      by_contra hge; rw [not_lt] at hge
      have hW_ant := antitoneOn_W_comp_flow hLip hU hballU hV0 hVc_eq hW hW_dec hfwd.1
      have hcont_W : ContinuousOn (fun u ↦ W (Φ σ u)) (Set.Icc 0 t) :=
        hW.continuousOn.comp (ODE.continuous_globalSolution_apply Vc hLip σ).continuousOn
          fun s hs ↦ hballU (hfwd.1 s hs)
      have hdiff_W : DifferentiableOn ℝ (fun u ↦ W (Φ σ u)) (interior (Set.Icc 0 t)) :=
        fun s hs ↦ ((hasDerivAt_W_comp_flow hLip hU hballU hVc_eq hW
          (hfwd.1 s (interior_subset hs))).differentiableAt).differentiableWithinAt
      have hbound_deriv : ∀ s ∈ interior (Set.Icc 0 t), deriv (fun u ↦ W (Φ σ u)) s ≤ -c :=
        fun s hs ↦ by
          have hs' := interior_subset hs
          rw [(hasDerivAt_W_comp_flow hLip hU hballU hVc_eq hW (hfwd.1 s hs')).deriv]
          have hs_K₀ : Φ σ s ∈ K₀ := (globalSolution_mem_starSublevel_of_nonneg hLip hU hballU
            hV0 hVc_eq hW hW_dec hρ₀_lt ⟨hσ.1, hσ.2.le⟩ hs'.1).2.1
          have hle : c ≤ D (Φ σ s) :=
            hz₂_min ⟨hs_K₀, hge.trans (hW_ant hs' ⟨hT₀.trans ht, le_rfl⟩ hs'.2)⟩
          dsimp [D, c] at hle; linarith
      have hsub := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le hcont_W hdiff_W hbound_deriv
        0 ⟨le_rfl, hT₀.trans ht⟩ t ⟨hT₀.trans ht, le_rfl⟩ (hT₀.trans ht)
      dsimp only [Φ] at hsub
      rw [ODE.globalSolution_zero, hσ.2, sub_zero] at hsub
      have ht_lt : t < ρ₀ / c := (lt_div_iff₀' hc).mpr (by linarith)
      linarith

private lemma isAttractingNodePortraitAt_zero_of_starLyapunov
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (hballU : closedBall (0 : ℝ × ℝ) r ⊆ U)
    (hV : ContDiffOn ℝ 1 V U) (hV0 : V 0 = 0)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U) (hW0 : W 0 = 0)
    (hW_pos : ∀ x ∈ closedBall (0 : ℝ × ℝ) r, x ≠ 0 → 0 < W x)
    (hW_dec : ∀ x ∈ closedBall (0 : ℝ × ℝ) r, x ≠ 0 → fderiv ℝ W x (V x) < 0)
    (hW_star : ∀ x ∈ closedBall (0 : ℝ × ℝ) r, x ≠ 0 → 0 < fderiv ℝ W x (x - 0)) :
    IsAttractingNodePortraitAt V 0 := by
  classical
  have hS_ne : (sphere (0 : ℝ × ℝ) r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  obtain ⟨zₘ, hzₘ, hzₘ_min⟩ := (isCompact_sphere (0 : ℝ × ℝ) r).exists_isMinOn hS_ne
    (hW.continuousOn.mono fun _ hz ↦ hballU (sphere_subset_closedBall hz))
  have hm_pos : 0 < W zₘ := hW_pos zₘ (sphere_subset_closedBall hzₘ)
    fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hzₘ; exact hr.ne hzₘ
  let ρ₀ : ℝ := W zₘ / 2
  have hρ₀_pos : 0 < ρ₀ := half_pos hm_pos
  have hρ₀_lt : ∀ z ∈ sphere (0 : ℝ × ℝ) r, ρ₀ < W z := fun z hz ↦ by
    have hle : W zₘ ≤ W z := hzₘ_min hz
    dsimp [ρ₀]; linarith
  obtain ⟨zK, _, hzK_max⟩ := (isCompact_closedBall (0 : ℝ × ℝ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr.le⟩
    (continuous_nnNorm.comp_continuousOn ((hV.continuousOn_fderiv_of_isOpen hU le_rfl).mono hballU))
  let K : ℝ≥0 := ‖fderiv ℝ V zK‖₊
  have hLipV : LipschitzOnWith K V (closedBall (0 : ℝ × ℝ) r) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (hV.contDiffAt (hU.mem_nhds (hballU hz))).differentiableAt_one)
      (fun z hz ↦ hzK_max hz) (convex_closedBall (0 : ℝ × ℝ) r)
  let Vc : (ℝ × ℝ) → (ℝ × ℝ) := fun x ↦ V (clampBox 0 r x)
  have hVc_eq : ∀ z ∈ closedBall (0 : ℝ × ℝ) r, Vc z = V z := fun z hz ↦ by
    simp [Vc, clampBox_eq_self hz]
  have hLipVc : LipschitzWith K Vc := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    calc
      dist (Vc p) (Vc q) ≤ K * dist (clampBox 0 r p) (clampBox 0 r q) :=
        hLipV.dist_le_mul _ (clampBox_mem_closedBall 0 hr.le p) _
          (clampBox_mem_closedBall 0 hr.le q)
      _ ≤ K * ((1 : ℝ≥0) * dist p q) :=
        mul_le_mul_of_nonneg_left ((lipschitzWith_clampBox 0 r).dist_le_mul p q) K.coe_nonneg
      _ = K * dist p q := by rw [NNReal.coe_one, one_mul]
  let Φ := ODE.globalSolution Vc hLipVc
  let K₀ := starSublevel W r ρ₀; let U₁ := starOpen W r ρ₀; let S := starLevel W r ρ₀
  let T := hittingTime Φ K₀
  have hW_cb : ContinuousOn W (closedBall (0 : ℝ × ℝ) r) := hW.continuousOn.mono hballU
  have hK₀_closed : IsClosed K₀ := isClosed_starSublevel ρ₀ hW_cb
  have hU₁_open : IsOpen U₁ := isOpen_starOpen hU ρ₀ hballU hW
  have hVc0 : Vc 0 = V 0 := hVc_eq 0 (mem_closedBall_self hr.le)
  obtain ⟨F, _, hF_le, hF_eq⟩ :=
    exists_radialHomeo hU hr hballU hW hW0 hW_star hρ₀_pos hρ₀_lt
  obtain ⟨hT_nonpos, hΦT_mem, heq_T, hT_cont, hT_atBot⟩ :=
    exists_hittingTime_props hLipVc hU hr hballU hV hV0 hVc_eq hW hW0 hW_pos hW_dec hρ₀_pos
      hρ₀_lt hF_eq
  let hFun : (ℝ × ℝ) → (ℝ × ℝ) :=
    fun x ↦ if x ∈ K₀ then (if x = 0 then 0 else Real.exp (T x) • F (Φ x (T x))) else F x
  let hInv : (ℝ × ℝ) → (ℝ × ℝ) :=
    fun y ↦ if ‖y‖ ≤ 1 then (if y = 0 then 0 else Φ (F.symm (‖y‖⁻¹ • y)) (-Real.log ‖y‖))
      else F.symm y
  have hh_on_S : ∀ x ∈ S, hFun x = F x := fun x hx ↦ by
    have hxK : x ∈ K₀ := ⟨hx.1, hx.2.le⟩
    have hx0 : x ≠ 0 := fun h0 ↦ by have := hx.2; rw [h0, hW0] at this; linarith
    have hT0 : T x = 0 := (heq_T x ⟨hxK, hx0⟩ 0 le_rfl (by simpa [Φ] using hx)).symm
    simp [hFun, hxK, hx0, hT0, Φ]
  have hh_left : ∀ x, hInv (hFun x) = x := fun x ↦ by
    by_cases hxK : x ∈ K₀
    · by_cases hx0 : x = 0
      · subst hx0; simp [hFun, hInv, hxK]
      · have hnorm_F : ‖F (Φ x (T x))‖ = 1 := (hF_eq _).mp (hΦT_mem x ⟨hxK, hx0⟩)
        have hnorm_h : ‖hFun x‖ = Real.exp (T x) := by
          simp [hFun, hxK, hx0, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hnorm_F]
        have hle1 : ‖hFun x‖ ≤ 1 := hnorm_h ▸ Real.exp_le_one_iff.mpr (hT_nonpos x ⟨hxK, hx0⟩)
        have hh0 : hFun x ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_h]; exact (Real.exp_pos _).ne')
        have hsmul : ‖hFun x‖⁻¹ • hFun x = F (Φ x (T x)) := by
          rw [hnorm_h]
          simp [hFun, hxK, hx0, smul_smul]
        simp only [hInv, hle1, ↓reduceIte, hh0, hsmul, F.symm_apply_apply]
        rw [hnorm_h, Real.log_exp]; dsimp only [Φ]; rw [← ODE.globalSolution_add]; simp
    · simp [hFun, hInv, hxK, mt (hF_le x).mpr hxK]
  have hh_right : ∀ y, hFun (hInv y) = y := fun y ↦ by
    by_cases hy1 : ‖y‖ ≤ 1
    · by_cases hy0 : y = 0
      · subst hy0; simp [hFun, hInv, hr.le, hW0, hρ₀_pos.le, K₀, starSublevel]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
        let σ : ℝ × ℝ := F.symm (‖y‖⁻¹ • y)
        have hσ_S : σ ∈ S := (hF_eq σ).mpr (by simp [σ, hunit])
        have hσ0 : σ ≠ 0 := fun h0 ↦ by have := hσ_S.2; rw [h0, hW0] at this; linarith
        let t : ℝ := -Real.log ‖y‖
        have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hy_pos.le hy1)
        have hfwd := globalSolution_mem_starSublevel_of_nonneg hLipVc hU hballU hV0 hVc_eq
          hW hW_dec hρ₀_lt ⟨hσ_S.1, hσ_S.2.le⟩ ht
        have hΦ0 : Φ σ t ≠ 0 := mt (globalSolution_eq_zero_iff hLipVc hV0 hVc0).mp hσ0
        have hT_eq : -t = T (Φ σ t) := heq_T (Φ σ t) ⟨hfwd.2.1, hΦ0⟩ (-t) (neg_nonpos.mpr ht)
          (by rw [← ODE.globalSolution_add]; simpa [Φ] using hσ_S)
        have hΦT_eq : Φ (Φ σ t) (T (Φ σ t)) = σ := by
          rw [← hT_eq]; dsimp only [Φ]; rw [← ODE.globalSolution_add]; simp
        have hhInv_eq : hInv y = Φ σ t := by simp [hInv, hy1, hy0, σ, t, Φ]
        have hmemK : Φ σ t ∈ K₀ := hfwd.2.1
        have hFt : F (Φ (Φ σ t) (T (Φ σ t))) = ‖y‖⁻¹ • y := by rw [hΦT_eq]; simp [σ]
        have ht_neg : Real.exp (-t) = ‖y‖ := by simp [t, Real.exp_log hy_pos]
        have hh_eq : hFun (Φ σ t) = Real.exp (T (Φ σ t)) • F (Φ (Φ σ t) (T (Φ σ t))) := by
          simp [hFun, hmemK, hΦ0]
        rw [hhInv_eq, hh_eq, hFt, ← hT_eq, ht_neg, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
    · have hnotK : F.symm y ∉ K₀ := fun hK ↦ hy1 (by simpa using (hF_le (F.symm y)).mp hK)
      simp [hFun, hInv, hy1, hnotK]
  have hh_cont : Continuous hFun := by
    refine continuous_ite_of_isClosed hK₀_closed hU₁_open.isClosed_compl
      (starSublevel_union_compl_starOpen W r ρ₀) ?_ F.continuous.continuousOn ?_
    · intro x hx; by_cases hx0 : x = 0
      · subst hx0; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
          ((Real.tendsto_exp_atBot.comp hT_atBot).eventually (gt_mem_nhds hε)))
        refine eventually_nhdsWithin_iff.mpr
          (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {z} hz hzK ↦ ?_⟩)
        by_cases hz0 : z = 0
        · simpa [hz0] using hε
        · have hF1 : ‖F (Φ z (T z))‖ = 1 := (hF_eq _).mp (hΦT_mem z ⟨hzK, hz0⟩)
          have hnorm_fz : ‖Real.exp (T z) • F (Φ z (T z))‖ = Real.exp (T z) := by
            simp [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hF1]
          simpa [hz0, dist_zero_right, hnorm_fz] using hball hz ⟨hzK, hz0⟩
      · have hcont_del : ContinuousOn (fun z ↦ Real.exp (T z) • F (Φ z (T z))) (K₀ \ {0}) :=
          (Real.continuous_exp.comp_continuousOn hT_cont).smul
            (F.continuous.comp_continuousOn
              ((ODE.continuous_globalSolution Vc hLipVc).comp_continuousOn
                (hT_cont.prodMk continuousOn_id)))
        have hcont_f : ContinuousOn
            (fun z ↦ if z = 0 then 0 else Real.exp (T z) • F (Φ z (T z))) (K₀ \ {0}) :=
          hcont_del.congr fun z hz ↦ by have hzn : z ≠ 0 := hz.2; simp [hzn]
        have hnhds : 𝓝[K₀ \ {0}] x = 𝓝[K₀] x :=
          nhdsWithin_inter_of_mem'
            (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx0))
        have hcw := hcont_f x ⟨hx, hx0⟩
        rwa [ContinuousWithinAt, hnhds] at hcw
    · intro x hx
      have hxS : x ∈ S := by dsimp only [S]; rwa [← starSublevel_inter_compl_starOpen hρ₀_lt]
      simpa [hFun, hx.1] using hh_on_S x hxS
  have hhInv_cont : Continuous hInv := by
    have huniv : closedBall (0 : ℝ × ℝ) 1 ∪ (ball (0 : ℝ × ℝ) 1)ᶜ = Set.univ := by
      ext y; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hy : y ∈ ball (0 : ℝ × ℝ) 1
      · exact Or.inl (ball_subset_closedBall hy)
      · exact Or.inr hy
    have hcont_ite := continuous_ite_of_isClosed isClosed_closedBall isOpen_ball.isClosed_compl
      huniv
      (f := fun y ↦ if y = 0 then 0 else Φ (F.symm (‖y‖⁻¹ • y)) (-Real.log ‖y‖))
      (g := F.symm) ?_ F.symm.continuous.continuousOn ?_
    · convert hcont_ite using 1; funext y; simp [hInv]
    · intro y hy; by_cases hy0 : y = 0
      · subst hy0; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
        obtain ⟨T₀, _, hdecay⟩ := uniform_decay_on_starLevel hLipVc hU hballU hV hV0 hVc_eq
          hW hW0 hW_pos hW_dec hρ₀_pos hρ₀_lt hε
        refine eventually_nhdsWithin_iff.mpr
          (Metric.eventually_nhds_iff.mpr ⟨Real.exp (-T₀), Real.exp_pos _, fun {z} hz _ ↦ ?_⟩)
        by_cases hz0 : z = 0
        · simp [hz0, hε]
        · have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hT₀_le : T₀ ≤ -Real.log ‖z‖ := by
            linarith [(Real.log_lt_iff_lt_exp hz_norm).mpr (by simpa [dist_zero_right] using hz)]
          have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_norm.le),
              inv_mul_cancel₀ hz_norm.ne']
          simpa [hz0, dist_zero_right] using
            hdecay _ ((hF_eq _).mpr (by simp [hunit])) _ hT₀_le
      · have hnorm_nz : ∀ z ∈ closedBall (0 : ℝ × ℝ) 1 \ {0}, ‖z‖ ≠ 0 :=
          fun z hz ↦ norm_ne_zero_iff.mpr hz.2
        have hcont_del : ContinuousOn (fun z ↦ Φ (F.symm (‖z‖⁻¹ • z)) (-Real.log ‖z‖))
            (closedBall (0 : ℝ × ℝ) 1 \ {0}) :=
          (ODE.continuous_globalSolution Vc hLipVc).comp_continuousOn
            ((Real.continuousOn_log.comp continuous_norm.continuousOn hnorm_nz).neg.prodMk
              (F.symm.continuous.comp_continuousOn
                ((continuous_norm.continuousOn.inv₀ hnorm_nz).smul continuousOn_id)))
        have hcont_f : ContinuousOn
            (fun z ↦ if z = 0 then 0 else Φ (F.symm (‖z‖⁻¹ • z)) (-Real.log ‖z‖))
            (closedBall (0 : ℝ × ℝ) 1 \ {0}) :=
          hcont_del.congr fun z hz ↦ by have hzn : z ≠ 0 := hz.2; simp [hzn]
        have hnhds : 𝓝[closedBall (0 : ℝ × ℝ) 1 \ {0}] y = 𝓝[closedBall (0 : ℝ × ℝ) 1] y :=
          nhdsWithin_inter_of_mem'
            (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hy0))
        have hcw := hcont_f y ⟨hy, hy0⟩
        rwa [ContinuousWithinAt, hnhds] at hcw
    · intro y hy
      have hy_sph : ‖y‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp hy.1) (not_lt.mp (mt mem_ball_zero_iff.mpr hy.2))
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_sph]; exact one_ne_zero)
      simp [hy0, hy_sph, Φ]
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := hFun, invFun := hInv, left_inv := hh_left, right_inv := hh_right,
      continuous_toFun := hh_cont, continuous_invFun := hhInv_cont }
  have hh0 : h 0 = 0 := by simp [h, hFun, K₀, starSublevel, hr.le, hW0, hρ₀_pos.le]
  have hh_img : h '' U₁ = ball (0 : ℝ × ℝ) 1 := by
    ext y; constructor
    · rintro ⟨x, hxU, rfl⟩
      have hxK : x ∈ K₀ := starOpen_subset_starSublevel W r ρ₀ hxU
      by_cases hx0 : x = 0
      · subst hx0; simp [h, hFun, hxK]
      · have hT_neg : T x < 0 := lt_of_le_of_ne (hT_nonpos x ⟨hxK, hx0⟩) fun hT0 ↦ by
          have hΦ0 : Φ x (T x) ∈ S := hΦT_mem x ⟨hxK, hx0⟩
          rw [hT0] at hΦ0; dsimp only [Φ] at hΦ0; rw [ODE.globalSolution_zero] at hΦ0
          linarith [hxU.2, hΦ0.2]
        have hnorm_h : ‖h x‖ = Real.exp (T x) := by
          have hF1 : ‖F (Φ x (T x))‖ = 1 := (hF_eq _).mp (hΦT_mem x ⟨hxK, hx0⟩)
          simp [h, hFun, hxK, hx0, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hF1]
        rw [mem_ball_zero_iff, hnorm_h]
        exact Real.exp_lt_one_iff.mpr hT_neg
    · intro hy; refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
      have hy1 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
      by_cases hy0 : y = 0
      · subst hy0; simp [h, hInv, U₁, starOpen, hr, hW0, hρ₀_pos]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
        let σ : ℝ × ℝ := F.symm (‖y‖⁻¹ • y)
        have hσ_S : σ ∈ S := (hF_eq σ).mpr (by simp [σ, hunit])
        have hσ0 : σ ≠ 0 := fun h0 ↦ by have := hσ_S.2; rw [h0, hW0] at this; linarith
        let t : ℝ := -Real.log ‖y‖
        have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg hy_pos (mem_ball_zero_iff.mp hy))
        have hfwd := globalSolution_mem_starSublevel_of_nonneg hLipVc hU hballU hV0 hVc_eq
          hW hW_dec hρ₀_lt ⟨hσ_S.1, hσ_S.2.le⟩ ht_pos.le
        have hsanti := strictAntiOn_W_comp_flow hLipVc hU hr hballU hV0 hVc_eq hW hW_dec hσ0 hfwd.1
        have hW_lt : W (Φ σ t) < ρ₀ := by
          rw [← hσ_S.2]; simpa [Φ] using hsanti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos
        have h_eq : h.symm y = Φ σ t := by simp [h, hInv, hy1, hy0, σ, t, Φ]
        rw [h_eq]; exact ⟨starSublevel_subset_ball hρ₀_lt hfwd.2.1, hW_lt⟩
  refine ⟨U₁, ball (0 : ℝ × ℝ) 1, h, Homeomorph.refl ℝ, hU₁_open, isOpen_ball,
    ⟨mem_ball_self hr, by simpa [hW0] using hρ₀_pos⟩, mem_ball_self zero_lt_one, hh0, hh_img,
    strictMono_id, rfl, ?_, ?_⟩
  · intro I γ ⟨hI_open, hI_conv⟩ ⟨hγd, hγm⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, Set.image_id]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ hh_img ▸ Set.mem_image_of_mem h (hγm hs)⟩
    have heq_flow : ∀ t ∈ I, γ t = Φ (γ s) (t - s) := fun t ht ↦
      eq_globalSolution_of_mem_closedBall hLipVc hVc_eq hI_conv hγd
        (fun u hu ↦ ball_subset_closedBall (hγm hu).1) hs ht
    by_cases hγs0 : γ s = 0
    · have hev : (fun u ↦ h (γ u)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ × ℝ) := by
        filter_upwards [hI_open.mem_nhds hs] with u hu
        rw [heq_flow u hu, hγs0]; dsimp only [Φ]
        rw [globalSolution_zero_eq hLipVc hV0 hVc0, hh0]
      have hstd0 : (0 : ℝ × ℝ) = stdAttractingNodeField (h (γ s)) := by
        ext <;> simp [hγs0, hh0, stdAttractingNodeField_apply]
      exact ((hasDerivAt_const s (0 : ℝ × ℝ)).congr_of_eventuallyEq hev).congr_deriv hstd0
    · have hγs_K₀ : γ s ∈ K₀ := starOpen_subset_starSublevel W r ρ₀ (hγm hs)
      have hrel : ∀ t ∈ I, T (γ t) = T (γ s) - (t - s) ∧
          Φ (γ t) (T (γ t)) = Φ (γ s) (T (γ s)) := fun t ht ↦ by
        have hγt_K₀ : γ t ∈ K₀ := starOpen_subset_starSublevel W r ρ₀ (hγm ht)
        have hγt0 : γ t ≠ 0 :=
          (heq_flow t ht) ▸ mt (globalSolution_eq_zero_iff hLipVc hV0 hVc0).mp hγs0
        rcases le_total s t with hst | hts
        · have hmem : Φ (γ t) (T (γ s) - (t - s)) ∈ S := by
            rw [heq_flow t ht]; dsimp only [Φ]; rw [← ODE.globalSolution_add]
            convert hΦT_mem (γ s) ⟨hγs_K₀, hγs0⟩ using 2; ring
          have hTeq : T (γ s) - (t - s) = T (γ t) := heq_T (γ t) ⟨hγt_K₀, hγt0⟩ _
            (by linarith [hT_nonpos (γ s) ⟨hγs_K₀, hγs0⟩]) hmem
          refine ⟨hTeq.symm, ?_⟩
          rw [← hTeq, heq_flow t ht]; dsimp only [Φ]; rw [← ODE.globalSolution_add]; congr 1; ring
        · have hgs_eq : γ s = Φ (γ t) (s - t) := by
            rw [heq_flow t ht]; dsimp only [Φ]; rw [← ODE.globalSolution_add]; simp
          have hmem : Φ (γ s) (T (γ t) - (s - t)) ∈ S := by
            rw [hgs_eq]; dsimp only [Φ]; rw [← ODE.globalSolution_add]
            convert hΦT_mem (γ t) ⟨hγt_K₀, hγt0⟩ using 2; ring
          have hTeq : T (γ t) - (s - t) = T (γ s) := heq_T (γ s) ⟨hγs_K₀, hγs0⟩ _
            (by linarith [hT_nonpos (γ t) ⟨hγt_K₀, hγt0⟩]) hmem
          refine ⟨by linarith, ?_⟩
          rw [← hTeq, hgs_eq]; dsimp only [Φ]; rw [← ODE.globalSolution_add]; congr 1; ring
      have hev : (fun u ↦ h (γ u)) =ᶠ[𝓝 s] fun u ↦ Real.exp (-(u - s)) • h (γ s) := by
        filter_upwards [hI_open.mem_nhds hs] with u hu
        have hγu_K₀ : γ u ∈ K₀ := starOpen_subset_starSublevel W r ρ₀ (hγm hu)
        have hγu0 : γ u ≠ 0 :=
          (heq_flow u hu) ▸ mt (globalSolution_eq_zero_iff hLipVc hV0 hVc0).mp hγs0
        obtain ⟨hTu, hΦu⟩ := hrel u hu
        calc
          h (γ u) = Real.exp (T (γ u)) • F (Φ (γ u) (T (γ u))) := by
            simp [h, hFun, hγu_K₀, hγu0]
          _ = Real.exp (-(u - s) + T (γ s)) • F (Φ (γ s) (T (γ s))) := by
            rw [hΦu, hTu]; congr 2; ring
          _ = Real.exp (-(u - s)) • h (γ s) := by
            rw [Real.exp_add, mul_smul]; simp [h, hFun, hγs_K₀, hγs0]
      have hd_exp : HasDerivAt (fun u ↦ Real.exp (-(u - s))) (-1) s := by
        simpa using ((hasDerivAt_id s).sub_const s).neg.exp
      have hstd : (-1 : ℝ) • h (γ s) = stdAttractingNodeField (h (γ s)) := by
        ext <;> simp [stdAttractingNodeField_apply]
      exact ((hd_exp.smul_const (h (γ s))).congr_of_eventuallyEq hev).congr_deriv hstd
  · intro J η ⟨hJ_open, hJ_conv⟩ ⟨hηd, hηm⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, Set.image_id, id_eq]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have heq_η : ∀ t ∈ J, η t = Real.exp (s - t) • η s := fun t ht ↦
        eq_of_deriv_eq_stdAttractingNode hJ_open hJ_conv hηd hs ht
      by_cases hηs0 : η s = 0
      · have hsymm0 : h.symm 0 = 0 := h.symm_apply_eq.mpr hh0.symm
        have hev : (fun u ↦ h.symm (η u)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ × ℝ) := by
          filter_upwards [hJ_open.mem_nhds hs] with u hu
          rw [heq_η u hu, hηs0, smul_zero, hsymm0]
        simpa [hηs0, hsymm0, hV0] using
          (hasDerivAt_const s (0 : ℝ × ℝ)).congr_of_eventuallyEq hev
      · let y₀ : ℝ × ℝ := η s; let σ : ℝ × ℝ := F.symm (‖y₀‖⁻¹ • y₀)
        let t₀ : ℝ := -Real.log ‖y₀‖
        have hsymm_eq : ∀ z, h.symm z = hInv z := fun _ ↦ rfl
        have hev : (fun u ↦ h.symm (η u)) =ᶠ[𝓝 s] fun u ↦ Φ σ (t₀ + (u - s)) := by
          filter_upwards [hJ_open.mem_nhds hs] with u hu
          have hyu_le : ‖η u‖ ≤ 1 := (mem_ball_zero_iff.mp (hηm hu)).le
          have hyu_eq : η u = Real.exp (s - u) • y₀ := heq_η u hu
          have hyu0 : η u ≠ 0 := hyu_eq ▸ smul_ne_zero (Real.exp_pos _).ne' hηs0
          have hnorm_u : ‖η u‖ = Real.exp (s - u) * ‖y₀‖ := by
            rw [hyu_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hunit_u : ‖η u‖⁻¹ • η u = ‖y₀‖⁻¹ • y₀ := by
            rw [hnorm_u, hyu_eq, smul_smul]; congr 1; field_simp [(Real.exp_pos _).ne']
          have hlog_u : -Real.log ‖η u‖ = t₀ + (u - s) := by
            rw [hnorm_u, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hηs0),
              Real.log_exp]
            dsimp [t₀]; ring
          rw [hsymm_eq]
          simp only [hInv, hyu_le, ↓reduceIte, hyu0, hunit_u, hlog_u, σ, Φ]
        have hhs_mem : h.symm (η s) ∈ U₁ := by
          have := hh_img ▸ hηm hs
          rcases this with ⟨x, hxU, hxeq⟩; rwa [← hxeq, h.symm_apply_apply]
        have hhs_eq : Φ σ (t₀ + (s - s)) = h.symm (η s) := (hev.self_of_nhds).symm
        have hhs_cb : Φ σ (t₀ + (s - s)) ∈ closedBall (0 : ℝ × ℝ) r :=
          hhs_eq ▸ ball_subset_closedBall hhs_mem.1
        have hd_flow : HasDerivAt (fun u ↦ Φ σ (t₀ + (u - s))) (Vc (Φ σ (t₀ + (s - s)))) s := by
          simpa [Function.comp_def, one_smul] using
            (ODE.hasDerivAt_globalSolution Vc hLipVc σ (t₀ + (s - s))).scomp s
              (((hasDerivAt_id s).sub_const s).const_add t₀)
        exact (hd_flow.congr_of_eventuallyEq hev).congr_deriv (by rw [hVc_eq _ hhs_cb, hhs_eq])
    · dsimp only
      rcases (hh_img.symm ▸ hηm hs) with ⟨x, hxU, hxeq⟩; rwa [← hxeq, h.symm_apply_apply]

/-- **Star-monotone Lyapunov node conjugacy**: a $C^1$ strict Lyapunov function whose radial
derivative $DW(x)(x - x_0)$ is positive on $\overline{B}(x_0, r) \setminus \{x_0\}$ yields both
local asymptotic stability and a topological phase portrait equivalent to `stdAttractingNodeField`
at `0`. -/
theorem isAttractingNodePortraitAt_of_starLyapunov
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (hballU : closedBall x₀ r ⊆ U)
    (hV : ContDiffOn ℝ 1 V U) (hV0 : V x₀ = 0)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U) (hW0 : W x₀ = 0)
    (hW_pos : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → 0 < W x)
    (hW_dec : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → fderiv ℝ W x (V x) < 0)
    (hW_star : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → 0 < fderiv ℝ W x (x - x₀)) :
    IsLocallyAsymptoticallyStableAt V x₀ ∧ IsAttractingNodePortraitAt V x₀ := by
  refine ⟨isLocallyAsymptoticallyStableAt_of_fderiv_lt hU hr hballU hV hV0 hW hW0 hW_pos hW_dec,
    ?_⟩
  let φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun x ↦ x - x₀
      invFun := fun y ↦ y + x₀
      left_inv := fun x ↦ sub_add_cancel x x₀
      right_inv := fun y ↦ add_sub_cancel_right y x₀
      continuous_toFun := continuous_id.sub continuous_const
      continuous_invFun := continuous_id.add continuous_const }
  let V₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun y ↦ V (y + x₀)
  let W₀ : (ℝ × ℝ) → ℝ := fun y ↦ W (y + x₀)
  let U₀ : Set (ℝ × ℝ) := (fun y ↦ y + x₀) ⁻¹' U
  have hU₀ : IsOpen U₀ := hU.preimage (continuous_id.add continuous_const)
  have hballU₀ : closedBall (0 : ℝ × ℝ) r ⊆ U₀ := fun y hy ↦ hballU (by
    simpa [mem_closedBall, dist_eq_norm] using hy)
  have hadd_cd : ContDiff ℝ 1 (fun y : ℝ × ℝ ↦ y + x₀) := contDiff_id.add contDiff_const
  have hV₀ : ContDiffOn ℝ 1 V₀ U₀ := hV.comp hadd_cd.contDiffOn fun _ hy ↦ hy
  have hW₀ : ContDiffOn ℝ 1 W₀ U₀ := hW.comp hadd_cd.contDiffOn fun _ hy ↦ hy
  have hW₀_fd : ∀ y ∈ closedBall (0 : ℝ × ℝ) r, fderiv ℝ W₀ y = fderiv ℝ W (y + x₀) :=
    fun y hy ↦ by
      have hfdW : HasFDerivAt W (fderiv ℝ W (y + x₀)) (y + x₀) :=
        ((hW.contDiffAt (hU.mem_nhds (hballU₀ hy))).differentiableAt_one).hasFDerivAt
      have hfd_add : HasFDerivAt (fun z : ℝ × ℝ ↦ z + x₀)
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) y :=
        (hasFDerivAt_id y).add_const x₀
      simpa [W₀, Function.comp_def] using (hfdW.comp y hfd_add).fderiv
  have h0_eq : IsAttractingNodePortraitAt V₀ 0 :=
    isAttractingNodePortraitAt_zero_of_starLyapunov hU₀ hr hballU₀ hV₀ (by simpa [V₀] using hV0)
      hW₀ (by simpa [W₀] using hW0)
      (fun y hy hne ↦ hW_pos (y + x₀) (by simpa [mem_closedBall, dist_eq_norm] using hy)
        (fun h ↦ hne (add_eq_right.mp h)))
      (fun y hy hne ↦ by
        rw [hW₀_fd y hy]
        exact hW_dec (y + x₀) (by simpa [mem_closedBall, dist_eq_norm] using hy)
          (fun h ↦ hne (add_eq_right.mp h)))
      (fun y hy hne ↦ by
        rw [hW₀_fd y hy, sub_zero]
        simpa [add_sub_cancel_right] using
          hW_star (y + x₀) (by simpa [mem_closedBall, dist_eq_norm] using hy)
            (fun h ↦ hne (add_eq_right.mp h)))
  have hx₀U : x₀ ∈ U := hballU (mem_closedBall_self hr.le)
  have hconj_eq : LocallyTopologicallyEquivalentAt V x₀ V₀ 0 := by
    refine locallyTopologicallyEquivalentAt_of_diffConj φ hU hx₀U (sub_self x₀)
      (fun x _ ↦ ((hasFDerivAt_id x).sub_const x₀).differentiableAt)
      (fun y _ ↦ ((hasFDerivAt_id y).add_const x₀).differentiableAt) zero_lt_one ?_
    intro x _
    have hfd : fderiv ℝ (fun z : ℝ × ℝ ↦ z - x₀) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      ((hasFDerivAt_id x).sub_const x₀).fderiv
    change fderiv ℝ (fun z : ℝ × ℝ ↦ z - x₀) x (V x) = (1 : ℝ) • V₀ (φ x)
    rw [hfd]
    simp [φ, V₀, sub_add_cancel]
  exact hconj_eq.trans h0_eq

/-- Time-reversed star-monotone Lyapunov criterion for repelling nodes. -/
theorem isRepellingNodePortraitAt_of_starLyapunov
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) (hballU : closedBall x₀ r ⊆ U)
    (hV : ContDiffOn ℝ 1 V U) (hV0 : V x₀ = 0)
    {W : (ℝ × ℝ) → ℝ} (hW : ContDiffOn ℝ 1 W U) (hW0 : W x₀ = 0)
    (hW_pos : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → 0 < W x)
    (hW_inc : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → 0 < fderiv ℝ W x (V x))
    (hW_star : ∀ x ∈ closedBall x₀ r, x ≠ x₀ → 0 < fderiv ℝ W x (x - x₀)) :
    IsLocallyRepellingAt V x₀ ∧ IsRepellingNodePortraitAt V x₀ := by
  obtain ⟨hstab, hport⟩ := isAttractingNodePortraitAt_of_starLyapunov hU hr hballU hV.neg
    (by simp [hV0]) hW hW0 hW_pos (fun x hx hne ↦ by simpa using hW_inc x hx hne) hW_star
  refine ⟨hstab, ?_⟩
  have hneg := locallyTopologicallyEquivalentAt_neg hport
  have hV_eq : (fun x ↦ -(-V x)) = V := funext fun x ↦ neg_neg (V x)
  have hstd_eq : (fun p : ℝ × ℝ ↦ -stdAttractingNodeField p) = stdRepellingNodeField := by
    ext p <;> simp [stdAttractingNodeField_apply, stdRepellingNodeField_apply]
  rw [hV_eq, hstd_eq] at hneg
  exact hneg

end PaperLib.Dynamics
