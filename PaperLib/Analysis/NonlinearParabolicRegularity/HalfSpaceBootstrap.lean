module

public import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBootstrap

/-!
# Higher-Order Half-Space Quasilinear Parabolic Bootstrap

This module extends the interior all-order Schauder bootstrap (`QuasilinearBootstrap`) to the
flat-boundary half-space cylinder `halfParCyl hn r` for solutions vanishing on `{x | x_{n-1} = 0}`.

The weight-increment step (`W → W + 1`, `W ≥ 2`) uses an inner induction on the number
`N = normCount i_last L` of normal derivatives:
* **Case 1** (`N ≤ 2`, non-pure-time-plus-normal): factor `L.Perm (M ++ L')` with `qbPWeight M = 2`
  and `normCount i_last L' = 0`, apply `linear_schauder_halfSpace_radii` to `qbPDeriv L' u`.
* **Case 2** (`L.Perm (some i_last :: List.replicate m none)`, `W = 2 * m`): differentiate the PDE
  by `L' = List.replicate m none`, use `parDeriv_timePow_comp_split` to absorb the top-weight
  derivatives of `a, b` into lower-order linear coefficients `b_lin, c_lin`, and apply
  `linear_schauder_halfSpace_radii` to `qbPDeriv L' u`.
* **Case 3** (`N ≥ 3`): factor `L.Perm (some i_last :: some i_last :: L'')` and algebraically solve
  the `qbPDeriv L''`-differentiated PDE for `∂_{n-1}² (qbPDeriv L'' u)` using `a_{n-1,n-1} ≥ lam`.

## Main results
* `parDeriv_quasilinear_pde_on_halfParCyl`: differentiated quasilinear PDE on `halfParCyl hn r`.
* `parDeriv_zero_on_halfParCyl_bdry`: tangential/time derivatives vanish on `{x_{n-1} = 0}`.
* `quasilinear_halfSpace_parDeriv_bound`: uniform `HolderBoundOn β` bounds on `qbPDeriv L u` for
  all `qbPWeight L ≤ W_max` on `halfParCyl hn r_in`.
* `quasilinear_halfSpace_iteratedFDeriv_bound`: uniform `‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m`
  bounds on `halfParCyl hn r_in`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal

variable {n : ℕ}

section HalfSpaceHelpers

private lemma convex_halfBall (hn : 0 < n) (r : ℝ) :
    Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) := by
  refine (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).inter fun x hx y hy a b ha hb _ ↦ ?_
  change 0 ≤ (a • x + b • y) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private lemma halfParCyl_subset_of_le (hn : 0 < n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    halfParCyl hn r₁ ⊆ halfParCyl hn r₂ := by
  have hsq : -r₂ ^ 2 ≤ -r₁ ^ 2 := by nlinarith
  exact fun z hz ↦
    ⟨⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1.1).trans hle), hz.1.2⟩,
      ⟨hsq.trans hz.2.1, hz.2.2⟩⟩

/-- Two functions continuous at every point of `halfParCyl hn r` (`0 < r < r_out`) that agree on
the open half-cylinder `(ball 0 r_out ∩ {0 < x_{n-1}}) × (-r_out^2, 0)` agree on all of
`halfParCyl hn r`. -/
lemma eq_of_eq_on_open_halfParCyl (hn : 0 < n) {r r_out : ℝ} (hr : 0 < r) (hlt : r < r_out)
    {f g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ∀ z ∈ halfParCyl hn r, ContinuousAt f z)
    (hg : ∀ z ∈ halfParCyl hn r, ContinuousAt g z)
    (heq : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
        {x : EuclideanSpace ℝ (Fin n) | 0 < x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ
        Ioo (-r_out ^ 2) 0, f z = g z) :
    ∀ z ∈ halfParCyl hn r, f z = g z := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let δ : ℝ := (r_out - r) / 2
  let η : ℝ := (r_out ^ 2 - r ^ 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hη : 0 < η := by dsimp only [η]; nlinarith
  intro z hz
  let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ := fun k ↦
    (z.1 + (δ / ((k : ℝ) + 2)) • EuclideanSpace.single i_last (1 : ℝ), z.2 - η / ((k : ℝ) + 2))
  have hmem : ∀ k : ℕ, seq k ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
      {x : EuclideanSpace ℝ (Fin n) | 0 < x i_last}) ×ˢ Ioo (-r_out ^ 2) 0 := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hδk_pos : 0 < δ / ((k : ℝ) + 2) := div_pos hδ hk_pos
    have hδk_le : δ / ((k : ℝ) + 2) ≤ δ / 2 :=
      div_le_div_of_nonneg_left hδ.le (by norm_num) hk_ge
    have hηk_pos : 0 < η / ((k : ℝ) + 2) := div_pos hη hk_pos
    have hηk_le : η / ((k : ℝ) + 2) ≤ η / 2 :=
      div_le_div_of_nonneg_left hη.le (by norm_num) hk_ge
    refine ⟨⟨mem_ball_zero_iff.mpr ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have hnorm_e : ‖EuclideanSpace.single i_last (1 : ℝ)‖ = 1 :=
        EuclideanSpace.orthonormal_single.1 i_last
      have hz1 : ‖z.1‖ ≤ r := mem_closedBall_zero_iff.mp hz.1.1
      calc ‖(seq k).1‖ ≤ ‖z.1‖ + ‖(δ / ((k : ℝ) + 2)) • EuclideanSpace.single i_last (1 : ℝ)‖ :=
            norm_add_le _ _
        _ = ‖z.1‖ + δ / ((k : ℝ) + 2) := by
            rw [norm_smul, Real.norm_of_nonneg hδk_pos.le, hnorm_e, mul_one]
        _ < r_out := by dsimp only [δ] at hδk_le ⊢; linarith
    · change 0 < (z.1 + (δ / ((k : ℝ) + 2)) • EuclideanSpace.single i_last (1 : ℝ)) i_last
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
        mul_one]
      have hz0 : 0 ≤ z.1 i_last := hz.1.2
      linarith
    · change -r_out ^ 2 < z.2 - η / ((k : ℝ) + 2)
      have hz2 : -r ^ 2 ≤ z.2 := hz.2.1
      dsimp only [η] at hηk_le ⊢; linarith
    · change z.2 - η / ((k : ℝ) + 2) < 0
      linarith [hz.2.2]
  have hseq : Tendsto seq atTop (𝓝 z) := by
    have h0 : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ η / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hx : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 z.1) := by
      simpa [seq] using tendsto_const_nhds.add
        (h0.smul (tendsto_const_nhds (x := EuclideanSpace.single i_last (1 : ℝ))))
    have ht : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 z.2) := by
      simpa [seq] using tendsto_const_nhds.sub h1
    exact hx.prodMk_nhds ht
  have hf_t : Tendsto (fun k ↦ f (seq k)) atTop (𝓝 (f z)) := (hf z hz).tendsto.comp hseq
  have hg_t : Tendsto (fun k ↦ f (seq k)) atTop (𝓝 (g z)) :=
    ((hg z hz).tendsto.comp hseq).congr fun k ↦ (heq (seq k) (hmem k)).symm
  exact tendsto_nhds_unique hf_t hg_t

/-- Differentiated quasilinear PDE extended by continuity to all of `halfParCyl hn r`
(`0 < r < r_out`). -/
lemma parDeriv_quasilinear_pde_on_halfParCyl (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r r_out : ℝ} (hr : 0 < r) (hlt : r < r_out)
    (L' : List (Option (Fin n)))
    {u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (L'.length + 3 : ℕ) (uncurry u) z)
    (hF_cd : ∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (L'.length : ℕ) (uncurry F) z)
    (hpde : ∀ z ∈ halfParCyl hn r_out,
      deriv (u z.1) z.2 =
        (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
          hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
        b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) :
    ∀ z ∈ halfParCyl hn r,
      deriv (qbPDeriv L' u z.1) z.2 -
        ∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2)) z.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (∑ i, ∑ j, ((leibnizRem L').map fun p ↦
            qbPDeriv p.1 (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) z.1 z.2 *
            qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum) +
        qbPDeriv L' (fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x)) z.1 z.2 +
        qbPDeriv L' F z.1 z.2 := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hopen : IsOpen ((ball (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
      {x : EuclideanSpace ℝ (Fin n) | 0 < x i_last}) ×ˢ Ioo (-r_out ^ 2) 0) :=
    (isOpen_ball.inter (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i_last))).prod isOpen_Ioo
  have hsub_open : (ball (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
      {x : EuclideanSpace ℝ (Fin n) | 0 < x i_last}) ×ˢ Ioo (-r_out ^ 2) 0 ⊆
      halfParCyl hn r_out := fun z hz ↦
    ⟨⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz.1.1).le,
        Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz.1.2))⟩,
      Ioo_subset_Icc_self hz.2⟩
  have hsub_r : halfParCyl hn r ⊆ halfParCyl hn r_out :=
    halfParCyl_subset_of_le hn hr hlt.le
  refine eq_of_eq_on_open_halfParCyl hn hr hlt (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hcd := hu_cd z (hsub_r hz)
    have hcd_v : ContDiffAt ℝ (3 : ℕ) (uncurry (qbPDeriv L' u)) z := by
      have heq : ((3 + L'.length : ℕ) : WithTop ℕ∞) = ((L'.length + 3 : ℕ) : WithTop ℕ∞) := by
        congr 1; omega
      exact contDiffAt_parDeriv_nat L' (heq ▸ hcd)
    have hdt_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        deriv (qbPDeriv L' u w.1) w.2) z := by
      have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (uncurry (qbPDeriv L' u)) w :=
        (hcd_v.eventually (by decide : (3 : WithTop ℕ∞) ≠ ∞)).mono fun _ hw ↦
          hw.differentiableAt (by decide)
      have hfeq : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (qbPDeriv L' u w.1) w.2) =ᶠ[𝓝 z]
          uncurry (parDeriv1 none (qbPDeriv L' u)) :=
        hev.mono fun w hw ↦ (parDeriv1_none_eq_deriv hw).symm
      exact ((contDiffAt_parDeriv1 (k := 2) hcd_v none).continuousAt).congr hfeq.symm
    have hsum_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∑ i, ∑ j, a w.1 (u w.1 w.2) (gradient (fun y ↦ u y w.2) w.1) i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y w.2)) w.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) z := by
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
      have ha_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
          a w.1 (u w.1 w.2) (gradient (fun y ↦ u y w.2) w.1) i j) z :=
        continuousAt_parDeriv_comp_parJet (ha_sm i j) []
          (hcd.of_le (by exact_mod_cast (by omega : 1 ≤ L'.length + 3)))
      have hd2_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y w.2)) w.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) z := by
        have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 (uncurry (qbPDeriv L' u)) w :=
          (hcd_v.eventually (by decide : (3 : WithTop ℕ∞) ≠ ∞)).mono fun _ hw ↦
            hw.of_le (by decide)
        have hfeq : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y w.2)) w.1
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =ᶠ[𝓝 z]
            uncurry (qbPDeriv [some i, some j] (qbPDeriv L' u)) :=
          hev.mono fun w hw ↦ by
            change _ = qbPDeriv [some i, some j] (qbPDeriv L' u) w.1 w.2
            rw [parDeriv_some_some_eq_hessian hw i j, hessianMatrix_apply]
        have hcd2 : ContDiffAt ℝ (1 + [some i, some j].length : ℕ)
            (uncurry (qbPDeriv L' u)) z := hcd_v
        exact ((contDiffAt_parDeriv_nat (k := 1) [some i, some j] hcd2).continuousAt).congr
          hfeq.symm
      exact ha_c.mul hd2_c
    exact hdt_c.sub hsum_c
  · have hcd := hu_cd z (hsub_r hz)
    have hcdF := hF_cd z (hsub_r hz)
    have hrem_c : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∑ i, ∑ j, ((leibnizRem L').map fun p ↦
          qbPDeriv p.1 (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) w.1 w.2 *
          qbPDeriv (some i :: some j :: p.2) u w.1 w.2).sum) z := by
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
      have hlist : ∀ l : List (List (Option (Fin n)) × List (Option (Fin n))),
          (∀ p ∈ l, p ∈ leibnizRem L') →
          ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
            (l.map fun p ↦
              qbPDeriv p.1 (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) w.1 w.2 *
              qbPDeriv (some i :: some j :: p.2) u w.1 w.2).sum) z := by
        intro l hl
        induction l with
        | nil => simpa using continuousAt_const
        | cons p ps ih =>
          have hp := leibnizRem_mem_props (hl p List.mem_cons_self)
          have h1 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              qbPDeriv p.1 (fun x t ↦ a x (u x t)
                (gradient (fun y ↦ u y t) x) i j) w.1 w.2) z :=
            continuousAt_parDeriv_comp_parJet (ha_sm i j) p.1
              (hcd.of_le (by exact_mod_cast (by omega : p.1.length + 1 ≤ L'.length + 3)))
          have h2 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              qbPDeriv (some i :: some j :: p.2) u w.1 w.2) z := by
            have hcd2 : ContDiffAt ℝ (0 + (some i :: some j :: p.2).length : ℕ) (uncurry u) z :=
              hcd.of_le (by
                exact_mod_cast (by simp; omega :
                  0 + (some i :: some j :: p.2).length ≤ L'.length + 3))
            exact (contDiffAt_parDeriv_nat (k := 0) (some i :: some j :: p.2) hcd2).continuousAt
          have htail := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
          simp only [List.map_cons, List.sum_cons]
          exact Filter.Tendsto.add (Filter.Tendsto.mul h1 h2) htail
      exact hlist (leibnizRem L') (fun _ h ↦ h)
    have hb_c : ContinuousAt (uncurry (qbPDeriv L'
        (fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x)))) z :=
      continuousAt_parDeriv_comp_parJet hb_sm L'
        (hcd.of_le (by exact_mod_cast (by omega : L'.length + 1 ≤ L'.length + 3)))
    have hF_c : ContinuousAt (uncurry (qbPDeriv L' F)) z := by
      have hcd0 : ContDiffAt ℝ (0 + L'.length : ℕ) (uncurry F) z := by
        simpa only [zero_add] using hcdF
      exact (contDiffAt_parDeriv_nat (k := 0) L' hcd0).continuousAt
    exact (hrem_c.add hb_c).add hF_c
  · exact parDeriv_quasilinear_pde_on_open ha_sm hb_sm hopen L'
      (fun w hw ↦ hu_cd w (hsub_open hw)) (fun w hw ↦ hF_cd w (hsub_open hw))
      (fun w hw ↦ hpde w (hsub_open hw)) hz

/-- Tangential and time derivatives `qbPDeriv L u` (`normCount i_last L = 0`) vanish on
`{x | x_{n-1} = 0} ∩ halfParCyl hn r` (`0 < r < r_out`) whenever `u` vanishes on
`{x | x_{n-1} = 0} ∩ halfParCyl hn r_out`. -/
lemma parDeriv_zero_on_halfParCyl_bdry (hn : 0 < n) {r r_out : ℝ} (hr : 0 < r) (hlt : r < r_out)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {L : List (Option (Fin n))}
    (hnorm : normCount ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ L = 0)
    (hu_cd : ∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (L.length : ℕ) (uncurry u) z)
    (hu_zero : ∀ z ∈ halfParCyl hn r_out,
      z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → u z.1 z.2 = 0) :
    ∀ z ∈ halfParCyl hn r,
      z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → qbPDeriv L u z.1 z.2 = 0 := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let η : ℝ := (r_out ^ 2 - r ^ 2) / 2
  have hη : 0 < η := by dsimp only [η]; nlinarith
  have hsub_r : halfParCyl hn r ⊆ halfParCyl hn r_out := halfParCyl_subset_of_le hn hr hlt.le
  intro z hz hz0
  let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ := fun k ↦ (z.1, z.2 - η / ((k : ℝ) + 2))
  have hval : ∀ k : ℕ, qbPDeriv L u (seq k).1 (seq k).2 = 0 := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hηk_pos : 0 < η / ((k : ℝ) + 2) := div_pos hη hk_pos
    have hηk_le : η / ((k : ℝ) + 2) ≤ η / 2 :=
      div_le_div_of_nonneg_left hη.le (by norm_num) hk_ge
    have hseq_open : seq k ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_out ×ˢ Ioo (-r_out ^ 2) 0 := by
      refine ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1.1).trans_lt hlt), ?_, ?_⟩
      · change -r_out ^ 2 < z.2 - η / ((k : ℝ) + 2)
        have hz2 : -r ^ 2 ≤ z.2 := hz.2.1
        dsimp only [η] at hηk_le ⊢; linarith
      · change z.2 - η / ((k : ℝ) + 2) < 0
        linarith [hz.2.2]
    have hseq_mem : seq k ∈ halfParCyl hn r_out :=
      ⟨⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hseq_open.1).le, hz.1.2⟩,
        Ioo_subset_Icc_self hseq_open.2⟩
    have hev_zero : ∀ᶠ w in 𝓝 (seq k), w.1 i_last = 0 → u w.1 w.2 = 0 := by
      filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hseq_open] with w hw hw0
      exact hu_zero w ⟨⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hw.1).le,
        le_of_eq hw0.symm⟩, Ioo_subset_Icc_self hw.2⟩ hw0
    exact (parDeriv_zero_on_hyperplane hnorm (hu_cd (seq k) hseq_mem) hev_zero).self_of_nhds hz0
  have hseq : Tendsto seq atTop (𝓝 z) := by
    have h1 : Tendsto (fun k : ℕ ↦ η / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 z.2) := by
      simpa [seq] using tendsto_const_nhds.sub h1
    exact tendsto_const_nhds.prodMk_nhds ht
  have hcont : ContinuousAt (uncurry (qbPDeriv L u)) z := by
    have hcd0 : ContDiffAt ℝ (0 + L.length : ℕ) (uncurry u) z := by
      simpa only [zero_add] using hu_cd z (hsub_r hz)
    exact (contDiffAt_parDeriv_nat (k := 0) L hcd0).continuousAt
  have ht1 : Tendsto (fun k ↦ uncurry (qbPDeriv L u) (seq k)) atTop (𝓝 (qbPDeriv L u z.1 z.2)) :=
    hcont.tendsto.comp hseq
  have ht2 : Tendsto (fun k ↦ uncurry (qbPDeriv L u) (seq k)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr fun k ↦ (hval k).symm
  exact tendsto_nhds_unique ht1 ht2

end HalfSpaceHelpers

/-! ### Combinatorial splitting and Leibniz-middle lemmas -/

section HalfSpaceCombinatorics

private lemma normCount_nil (i_last : Fin n) : normCount i_last [] = 0 := rfl

private lemma normCount_cons (i_last : Fin n) (d : Option (Fin n)) (L : List (Option (Fin n))) :
    normCount i_last (d :: L) = (if d = some i_last then 1 else 0) + normCount i_last L := rfl

private lemma exists_split_weight_two_hs {L : List (Option (Fin n))} (hwt : 2 ≤ qbPWeight L) :
    ∃ M L' : List (Option (Fin n)), L.Perm (M ++ L') ∧ qbPWeight M = 2 := by
  by_cases hnone : (none : Option (Fin n)) ∈ L
  · exact ⟨[none], L.erase none, List.perm_cons_erase hnone, by simp⟩
  · cases L with
    | nil => simp at hwt
    | cons d₁ L₁ =>
      cases d₁ with
      | none => exact absurd List.mem_cons_self hnone
      | some i =>
        cases L₁ with
        | nil => simp at hwt
        | cons d₂ L₂ =>
          cases d₂ with
          | none => exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnone
          | some j => exact ⟨[some i, some j], L₂, List.Perm.refl _, by simp⟩

private lemma normCount_le_length (i_last : Fin n) (L : List (Option (Fin n))) :
    normCount i_last L ≤ L.length := by
  induction L with
  | nil => simp [normCount_nil]
  | cons d L ih =>
    simp only [normCount_cons, List.length_cons]
    split_ifs <;> omega

private lemma list_perm_cons_of_normCount_pos {i_last : Fin n} {L : List (Option (Fin n))}
    (h : 0 < normCount i_last L) :
    ∃ L', L.Perm (some i_last :: L') ∧ normCount i_last L' + 1 = normCount i_last L := by
  induction L with
  | nil => simp [normCount_nil] at h
  | cons d L ih =>
    by_cases hd : d = some i_last
    · subst hd
      refine ⟨L, List.Perm.refl _, ?_⟩
      simp [normCount_cons]; omega
    · have hL : 0 < normCount i_last L := by
        simpa [normCount_cons, hd] using h
      obtain ⟨L', hperm, hcnt⟩ := ih hL
      refine ⟨d :: L', (hperm.cons d).trans (List.Perm.swap _ _ _), ?_⟩
      simp only [normCount_cons, hd, ↓reduceIte] at hcnt ⊢
      omega

private lemma exists_split_two_normals (i_last : Fin n) {L : List (Option (Fin n))}
    (hN : 2 ≤ normCount i_last L) :
    ∃ L'', L.Perm (some i_last :: some i_last :: L'') ∧
      qbPWeight L'' + 2 = qbPWeight L ∧ normCount i_last L'' + 2 = normCount i_last L := by
  obtain ⟨L₁, hperm1, hcnt1⟩ := list_perm_cons_of_normCount_pos (by omega : 0 < normCount i_last L)
  obtain ⟨L'', hperm2, hcnt2⟩ :=
    list_perm_cons_of_normCount_pos (by omega : 0 < normCount i_last L₁)
  have hperm : L.Perm (some i_last :: some i_last :: L'') := hperm1.trans (hperm2.cons _)
  have hwt : qbPWeight L = qbPWeight (some i_last :: some i_last :: L'') := qbPWeight_perm hperm
  simp only [parWeight_cons_some] at hwt
  exact ⟨L'', hperm, by omega, by omega⟩

private lemma exists_halfSpace_split (i_last : Fin n) {L : List (Option (Fin n))}
    (hwt : 3 ≤ qbPWeight L) (hN : normCount i_last L ≤ 2) :
    (∃ M L', L.Perm (M ++ L') ∧ qbPWeight M = 2 ∧ normCount i_last L' = 0) ∨
    (∃ m : ℕ, 1 ≤ m ∧ L.Perm (some i_last :: List.replicate m none)) := by
  by_cases h0 : normCount i_last L = 0
  · obtain ⟨M, L', hperm, hM⟩ := exists_split_weight_two_hs (by omega : 2 ≤ qbPWeight L)
    have hcnt := normCount_perm i_last hperm
    rw [normCount_append] at hcnt
    exact Or.inl ⟨M, L', hperm, hM, by omega⟩
  · by_cases h2 : normCount i_last L = 2
    · obtain ⟨L', hperm, _, hcnt⟩ := exists_split_two_normals i_last (L := L) (by omega)
      exact Or.inl ⟨[some i_last, some i_last], L', hperm, by simp, by omega⟩
    · have h1 : normCount i_last L = 1 := by omega
      obtain ⟨L₁, hperm1, hcnt1⟩ :=
        list_perm_cons_of_normCount_pos (i_last := i_last) (L := L) (by omega)
      have hL₁_norm : normCount i_last L₁ = 0 := by omega
      by_cases hsp : ∃ j : Fin n, some j ∈ L₁
      · obtain ⟨j, hj⟩ := hsp
        classical
        have hperm2 : L₁.Perm (some j :: L₁.erase (some j)) := List.perm_cons_erase hj
        have hperm : L.Perm ([some i_last, some j] ++ L₁.erase (some j)) :=
          hperm1.trans (hperm2.cons _)
        have hcnt := normCount_perm i_last hperm2
        simp only [normCount_cons] at hcnt
        have h_erase : normCount i_last (L₁.erase (some j)) = 0 := by
          split_ifs at hcnt <;> omega
        exact Or.inl ⟨[some i_last, some j], L₁.erase (some j), hperm, by simp, h_erase⟩
      · push Not at hsp
        have hall_none : ∀ d ∈ L₁, d = none := fun d hd ↦ by
          cases d with
          | none => rfl
          | some j => exact (hsp j hd).elim
        have hL₁_eq : L₁ = List.replicate L₁.length none :=
          List.eq_replicate_iff.mpr ⟨rfl, hall_none⟩
        have hwt_eq := qbPWeight_perm hperm1
        rw [parWeight_cons_some, hL₁_eq, parWeight_replicate_none] at hwt_eq
        exact Or.inr ⟨L₁.length, by omega, hL₁_eq ▸ hperm1⟩

/-- Leibniz splits excluding the `(L, [])` term. -/
private def leibnizNoFull : List (Option (Fin n)) →
    List (List (Option (Fin n)) × List (Option (Fin n)))
  | [] => []
  | d :: L =>
    (leibnizNoFull L).map (fun p ↦ (d :: p.1, p.2)) ++
    (leibnizSplits L).map (fun p ↦ (p.1, d :: p.2))

private lemma leibnizSplits_perm_cons_noFull (L : List (Option (Fin n))) :
    (leibnizSplits L).Perm ((L, []) :: leibnizNoFull L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons d L ih => exact (ih.map (fun p ↦ (d :: p.1, p.2))).append (List.Perm.refl _)

private lemma leibnizNoFull_snd_ne_nil {L L₁ L₂ : List (Option (Fin n))}
    (h : (L₁, L₂) ∈ leibnizNoFull L) : L₂ ≠ [] := by
  induction L generalizing L₁ L₂ with
  | nil => simp [leibnizNoFull] at h
  | cons d L ih =>
    simp only [leibnizNoFull, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq] at h
    rcases h with ⟨a, b, hmem, rfl, rfl⟩ | ⟨a, b, _, rfl, rfl⟩
    · exact ih hmem
    · simp

/-- Interior Leibniz splits where both factors are nonempty. -/
private def leibnizMid : List (Option (Fin n)) →
    List (List (Option (Fin n)) × List (Option (Fin n)))
  | [] => []
  | d :: L =>
    (leibnizNoFull L).map (fun p ↦ (d :: p.1, p.2)) ++
    (leibnizRem L).map (fun p ↦ (p.1, d :: p.2))

private lemma leibnizRem_perm_cons_mid (d : Option (Fin n)) (L : List (Option (Fin n))) :
    (leibnizRem (d :: L)).Perm ((d :: L, []) :: leibnizMid (d :: L)) :=
  ((leibnizSplits_perm_cons_noFull L).map (fun p ↦ (d :: p.1, p.2))).append (List.Perm.refl _)

private lemma leibnizMid_mem_props {d : Option (Fin n)} {L L₁ L₂ : List (Option (Fin n))}
    (h : (L₁, L₂) ∈ leibnizMid (d :: L)) :
    (L₁, L₂) ∈ leibnizRem (d :: L) ∧ L₁ ≠ [] ∧ L₂ ≠ [] := by
  have hrem : (L₁, L₂) ∈ leibnizRem (d :: L) :=
    (leibnizRem_perm_cons_mid d L).mem_iff.mpr (List.mem_cons_of_mem _ h)
  refine ⟨hrem, (leibnizRem_mem_props hrem).1, ?_⟩
  simp only [leibnizMid, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq] at h
  rcases h with ⟨a, b, hmem, rfl, rfl⟩ | ⟨a, b, _, rfl, rfl⟩
  · exact leibnizNoFull_snd_ne_nil hmem
  · simp

private lemma exists_uniform_parWeight_norm_bound (i_last : Fin n) (W K : ℕ) {α : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {P : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → Prop}
    (hper : ∀ L : List (Option (Fin n)), qbPWeight L ≤ W → normCount i_last L ≤ K →
      ∃ C ≥ 0, ∀ u F, P u F → HolderBoundOn α S C (qbPDeriv L u)) :
    ∃ B ≥ 0, ∀ u F, P u F → ∀ L : List (Option (Fin n)),
      qbPWeight L ≤ W → normCount i_last L ≤ K → HolderBoundOn α S B (qbPDeriv L u) := by
  have hper' : ∀ L : List (Option (Fin n)),
      ∃ C ≥ 0, (qbPWeight L ≤ W ∧ normCount i_last L ≤ K) →
        ∀ u F, P u F → HolderBoundOn α S C (qbPDeriv L u) := fun L ↦ by
    by_cases h : qbPWeight L ≤ W ∧ normCount i_last L ≤ K
    · obtain ⟨C, hC, hbd⟩ := hper L h.1 h.2
      exact ⟨C, hC, fun _ ↦ hbd⟩
    · exact ⟨0, le_rfl, fun h' ↦ (h h').elim⟩
  choose C hC_nn hC_bd using hper'
  let B : ℝ := ∑ k ∈ Finset.range (W + 1), ∑ σ : Fin k → Option (Fin n), C (List.ofFn σ)
  have hB_nn : 0 ≤ B :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC_nn _
  refine ⟨B, hB_nn, fun u F hP L hLW hLN ↦ ?_⟩
  have hlen : L.length < W + 1 := Nat.lt_succ_of_le ((length_le_parWeight L).trans hLW)
  have hle_inner : C (List.ofFn L.get) ≤
      ∑ σ : Fin L.length → Option (Fin n), C (List.ofFn σ) :=
    Finset.single_le_sum (fun σ _ ↦ hC_nn (List.ofFn σ)) (Finset.mem_univ L.get)
  have hle_outer : (∑ σ : Fin L.length → Option (Fin n), C (List.ofFn σ)) ≤ B :=
    Finset.single_le_sum (f := fun k ↦ ∑ σ : Fin k → Option (Fin n), C (List.ofFn σ))
      (fun k _ ↦ Finset.sum_nonneg fun σ _ ↦ hC_nn (List.ofFn σ))
      (Finset.mem_range.mpr hlen)
  have hCL_le : C L ≤ B := by
    rw [← List.ofFn_get L]
    exact hle_inner.trans hle_outer
  exact (hC_bd L ⟨hLW, hLN⟩ u F hP).mono Subset.rfl hCL_le

end HalfSpaceCombinatorics

/-! ### Half-space bootstrap cases and weight-increment step -/

section HalfSpaceBootstrapStep

/-- Shared hypothesis bundle for one half-space bootstrap step `W → W + 1`. -/
private def HalfSpaceStepHyp (hn : 0 < n)
    (a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (r_prev r_out β lam Lam B_prev M_F : ℝ) (W : ℕ)
    (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (W + 3 : ℕ) (uncurry u) z) ∧
  (∀ z ∈ halfParCyl hn r_out, z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → u z.1 z.2 = 0) ∧
  (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (W + 1 : ℕ) (uncurry F) z) ∧
  (∀ z ∈ halfParCyl hn r_out,
    IsUniformlyParabolicMatrix lam Lam
      (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) ∧
  (∀ z ∈ halfParCyl hn r_out,
    deriv (u z.1) z.2 =
      (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
        hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
      b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) ∧
  (∀ M : List (Option (Fin n)), qbPWeight M ≤ W →
    HolderBoundOn β (halfParCyl hn r_prev) B_prev (qbPDeriv M u)) ∧
  (∀ M : List (Option (Fin n)), M.length ≤ W + 1 →
    ∀ z ∈ halfParCyl hn r_out, |qbPDeriv M F z.1 z.2| ≤ M_F)

private lemma halfParCyl_nested (hn : 0 < n) {r_new r_prev r_out : ℝ}
    (hr_new : 0 < r_new) (hr_lt : r_new < r_prev) (hr_prev_out : r_prev < r_out) :
    0 < r_prev ∧ halfParCyl hn r_new ⊆ halfParCyl hn r_prev ∧
      halfParCyl hn r_prev ⊆ halfParCyl hn r_out :=
  ⟨hr_new.trans hr_lt, halfParCyl_subset_of_le hn hr_new hr_lt.le,
    halfParCyl_subset_of_le hn (hr_new.trans hr_lt) hr_prev_out.le⟩

private lemma halfSpace_step_case1 (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_new r_prev r_out β lam Lam B_prev M_F : ℝ}
    (hr_new : 0 < r_new) (hr_lt : r_new < r_prev) (hr_prev_out : r_prev < r_out)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hBprev : 0 ≤ B_prev) (hMF : 0 ≤ M_F) {W : ℕ} (hW : 2 ≤ W)
    {L M L' : List (Option (Fin n))} (hL_wt : qbPWeight L = W + 1)
    (hperm : L.Perm (M ++ L')) (hM_wt : qbPWeight M = 2)
    (hL'_norm : normCount ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ L' = 0) :
    ∃ C ≥ 0, ∀ u F, HalfSpaceStepHyp hn a b r_prev r_out β lam Lam B_prev M_F W u F →
      HolderBoundOn β (halfParCyl hn r_new) C (qbPDeriv L u) := by
  obtain ⟨hr_prev, hsub_np, hsub_po⟩ := halfParCyl_nested hn hr_new hr_lt hr_prev_out
  have hL'_wt : qbPWeight L' + 2 = W + 1 := by
    have h := qbPWeight_perm hperm
    rw [parWeight_append, hM_wt] at h; omega
  have hL'_le : qbPWeight L' + 1 ≤ W := by omega
  have hL'_len : L'.length ≤ W := (length_le_parWeight L').trans (by omega)
  let α : ℝ≥0 := ⟨β, hβ0.le⟩
  have hα0 : 0 < α := by exact_mod_cast hβ0
  have hα1 : α < 1 := by exact_mod_cast hβ1
  have ha_hex : ∀ p : Fin n × Fin n,
      ∃ C ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_prev, DifferentiableAt ℝ (uncurry u) z) →
        HolderBoundOn β (halfParCyl hn r_prev) B_prev u →
        (∀ k : Fin n, HolderBoundOn β (halfParCyl hn r_prev) B_prev (parDeriv1 (some k) u)) →
        HolderBoundOn β (halfParCyl hn r_prev) C
          (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) p.1 p.2) := fun p ↦ by
    obtain ⟨C, hC, hbd⟩ := holder_comp_parJet hr_prev hβ0.le hβ1.le hBprev (ha_sm p.1 p.2)
    exact ⟨C, hC, fun u ↦ hbd (halfParCyl hn r_prev) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u⟩
  choose C_a hCa_nn hCa_bd using ha_hex
  let M_a : ℝ := Finset.univ.sum C_a
  have hMa_nn : 0 ≤ M_a := Finset.sum_nonneg fun p _ ↦ hCa_nn p
  obtain ⟨C_S, hCS_pos, hsch⟩ :=
    linear_schauder_halfSpace_radii (n := n) hn hα0 hα1 hr_new hr_lt hlam hLam hMa_nn
  obtain ⟨M_rhs, hMrhs_nn, hrhs⟩ :=
    holderBoundOn_diff_pde_rhs hr_prev hβ0.le hβ1.le hBprev hMF ha_sm hb_sm L' hL'_le
  let B_S : ℝ := C_S * (B_prev + M_rhs + M_rhs)
  let B_base : ℝ := max B_prev B_S
  let C_L : ℝ := B_base * (1 + (3 * r_new) ^ (1 - β) + (3 * r_new) ^ (2 - β))
  have hBS_nn : 0 ≤ B_S := mul_nonneg hCS_pos.le (by linarith)
  have hBbase_nn : 0 ≤ B_base := hBprev.trans (le_max_left _ _)
  have hCL_nn : 0 ≤ C_L := by
    dsimp only [C_L]
    have h1 : 0 ≤ (3 * r_new) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r_new) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg hBbase_nn (by linarith)
  refine ⟨C_L, hCL_nn, fun u F ⟨hu_cd, hu_zero, hF_cd, hellip, hpde, hu_h, hF_bd⟩ ↦ ?_⟩
  have ha_h : ∀ i j, HolderBoundOn β (halfParCyl hn r_prev) M_a
      (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) := fun i j ↦ by
    have hle : C_a (i, j) ≤ M_a :=
      Finset.single_le_sum (fun p _ ↦ hCa_nn p) (Finset.mem_univ (i, j))
    exact (hCa_bd (i, j) u
      (fun z hz ↦ (hu_cd z (hsub_po hz)).differentiableAt
        (by exact_mod_cast (by omega : W + 3 ≠ 0)))
      (hu_h [] (by simp)) (fun k ↦ hu_h [some k] (by simp; omega))).mono Subset.rfl hle
  have hf_h := hrhs _ inter_subset_left (convex_halfBall hn r_prev) u F
    (fun z hz ↦ (hu_cd z (hsub_po hz)).of_le
      (by exact_mod_cast (by omega : L'.length + 2 ≤ W + 3)))
    (fun z hz ↦ (hF_cd z (hsub_po hz)).of_le
      (by exact_mod_cast (by omega : L'.length + 1 ≤ W + 1)))
    hu_h (fun M' hM' z hz ↦ hF_bd M' (by omega) z (hsub_po hz))
  have hv_cd : ∀ z ∈ halfParCyl hn r_prev, ContDiffAt ℝ (3 : ℕ) (uncurry (qbPDeriv L' u)) z :=
      fun z hz ↦ by
    have hcd' : ContDiffAt ℝ (3 + L'.length : ℕ) (uncurry u) z :=
      (hu_cd z (hsub_po hz)).of_le (by exact_mod_cast (by omega : 3 + L'.length ≤ W + 3))
    exact contDiffAt_parDeriv_nat L' hcd'
  have hv_zero : ∀ z ∈ halfParCyl hn r_prev,
      z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → qbPDeriv L' u z.1 z.2 = 0 :=
    parDeriv_zero_on_halfParCyl_bdry hn hr_prev hr_prev_out hL'_norm
      (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : L'.length ≤ W + 3))) hu_zero
  have hv_pde := parDeriv_quasilinear_pde_on_halfParCyl hn ha_sm hb_sm hr_prev hr_prev_out L'
    (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : L'.length + 3 ≤ W + 3)))
    (fun z hz ↦ (hF_cd z hz).of_le (by exact_mod_cast (by omega : L'.length ≤ W + 1))) hpde
  have hS := hsch
    (a := fun i j x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j)
    (b := fun _ _ _ ↦ 0) (c := fun _ _ ↦ 0)
    (f := fun x t ↦
      (∑ i, ∑ j, ((leibnizRem L').map fun p ↦
          qbPDeriv p.1 (fun y s ↦ a y (u y s) (gradient (fun w ↦ u w s) y) i j) x t *
          qbPDeriv (some i :: some j :: p.2) u x t).sum) +
      qbPDeriv L' (fun y s ↦ b y (u y s) (gradient (fun w ↦ u w s) y)) x t +
      qbPDeriv L' F x t)
    (u := qbPDeriv L' u)
    hBprev hMrhs_nn hMrhs_nn hv_cd hv_zero
    (fun z hz ξ ↦ (isUniformlyParabolicMatrix_iff.mp (hellip z (hsub_po hz))).2.2.2 ξ)
    ha_h
    (fun _ ↦ (HolderBoundOn.zero β (halfParCyl hn r_prev)).mono Subset.rfl hMa_nn)
    ((HolderBoundOn.zero β (halfParCyl hn r_prev)).mono Subset.rfl hMa_nn)
    (fun z hz ↦ by simpa only [zero_mul, Finset.sum_const_zero, add_zero] using hv_pde z hz)
    (fun z hz ↦ (hu_h L' (by omega)).2.1 z hz)
    hf_h.2.1 hf_h.2.2
  have hv_h := holderBoundOn_weight_le_two_of_schauder hr_new hβ0.le hβ1.le hBbase_nn
    inter_subset_left (convex_halfBall hn r_new)
    (fun z hz ↦ (hv_cd z (hsub_np hz)).of_le (by decide))
    (fun z hz ↦ ((hu_h L' (by omega)).2.1 z (hsub_np hz)).trans (le_max_left _ _))
    (fun z hz ↦ (hS.1 z hz).trans (le_max_right _ _))
    (fun z hz ↦ (hS.2.1 z hz).trans (le_max_right _ _))
    (fun z hz ↦ (hS.2.2.1 z hz).trans (le_max_right _ _))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.2 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    M hM_wt.le
  refine hv_h.congr fun z hz ↦ ?_
  rw [← parDeriv_append]
  have hlen_eq : (M ++ L').length = L.length := hperm.symm.length_eq
  have hcd_L : ContDiffAt ℝ ((M ++ L').length : ℕ) (uncurry u) z :=
    (hu_cd z (hsub_po (hsub_np hz))).of_le
      (by exact_mod_cast (by
        have h1 : L.length ≤ qbPWeight L := length_le_parWeight L
        omega : (M ++ L').length ≤ W + 3))
  exact qbPDeriv_perm hperm.symm hcd_L

/-- Helper bounding the `leibnizMid (List.replicate m none)` remainder in Case 2. -/
private lemma holderBoundOn_leibnizMid_timePow {R β B_u : ℝ}
    (hR : 0 < R) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hBu : 0 ≤ B_u)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ M_mid ≥ 0, ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ S, ContDiffAt ℝ (m + 1 : ℕ) (uncurry u) z) →
        (∀ M : List (Option (Fin n)), qbPWeight M ≤ 2 * m →
          HolderBoundOn β S B_u (qbPDeriv M u)) →
        HolderBoundOn β S M_mid (fun x t ↦
          ∑ i, ∑ j, ((leibnizMid (List.replicate m none)).map fun p ↦
            qbPDeriv p.1 (fun y s ↦ a y (u y s) (gradient (fun w ↦ u w s) y) i j) x t *
            qbPDeriv (some i :: some j :: p.2) u x t).sum) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  let L' : List (Option (Fin n)) := List.replicate (m' + 1) none
  have hL'_eq : L' = none :: List.replicate m' none := List.replicate_succ
  have hL'_none : ∀ d ∈ L', d = none := fun d hd ↦ (List.mem_replicate.mp hd).2
  have hL'_wt : qbPWeight L' = 2 * (m' + 1) := parWeight_replicate_none (m' + 1)
  have hL'_len : L'.length = m' + 1 := List.length_replicate
  have hmid_props : ∀ p ∈ leibnizMid L',
      p.1.length ≤ m' + 1 ∧ qbPWeight p.1 + 1 ≤ 2 * (m' + 1) ∧
      qbPWeight p.2 + 2 ≤ 2 * (m' + 1) := fun p hp ↦ by
    rw [hL'_eq] at hp
    obtain ⟨hrem, hne1, hne2⟩ := leibnizMid_mem_props hp
    rw [← hL'_eq] at hrem
    obtain ⟨_, hlen, hwt, _, hall⟩ := leibnizRem_mem_props hrem
    obtain ⟨h1_none, h2_none⟩ := hall hL'_none
    have hw1 : 2 ≤ qbPWeight p.1 := by
      cases hp1 : p.1 with
      | nil => exact (hne1 hp1).elim
      | cons d rest =>
        have hd : d = none := h1_none d (by simp [hp1])
        subst hd; simp
    have hw2 : 2 ≤ qbPWeight p.2 := by
      cases hp2 : p.2 with
      | nil => exact (hne2 hp2).elim
      | cons d rest =>
        have hd : d = none := h2_none d (by simp [hp2])
        subst hd; simp
    omega
  have ha_hex : ∀ q : (Fin n × Fin n) × (List (Option (Fin n)) × List (Option (Fin n))),
      ∃ C ≥ 0, q.2 ∈ leibnizMid L' →
        ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
          S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
            (∀ z ∈ S, ContDiffAt ℝ (m' + 1 + 1 : ℕ) (uncurry u) z) →
            (∀ M, qbPWeight M ≤ 2 * (m' + 1) → HolderBoundOn β S B_u (qbPDeriv M u)) →
            HolderBoundOn β S C (qbPDeriv q.2.1 (fun x t ↦
              a x (u x t) (gradient (fun y ↦ u y t) x) q.1.1 q.1.2)) := fun ⟨⟨i, j⟩, p⟩ ↦ by
    by_cases hp : p ∈ leibnizMid L'
    · obtain ⟨hlen, hw1, _⟩ := hmid_props p hp
      obtain ⟨C, hC, hbd⟩ := holder_parDeriv_comp hR hβ0 hβ1 hBu p.1.length p.1 rfl
        (fun q' ↦ a q'.1 q'.2.1 q'.2.2 i j) (ha_sm i j)
      refine ⟨C, hC, fun _ S hS u hu_cd hu_h ↦ hbd S hS u
        (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : p.1.length + 1 ≤ m' + 1 + 1)))
        (fun M hM ↦ hu_h M (by omega))⟩
    · exact ⟨0, le_rfl, fun h ↦ (hp h).elim⟩
  choose C_a hCa_nn hCa_bd using ha_hex
  let M_mid : ℝ := ∑ i : Fin n, ∑ j : Fin n,
    ((leibnizMid L').map fun p ↦ 2 * C_a ((i, j), p) * B_u).sum
  have hMmid_nn : 0 ≤ M_mid :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      List.sum_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
        exact mul_nonneg (mul_nonneg (by norm_num) (hCa_nn ((i, j), p))) hBu
  refine ⟨M_mid, hMmid_nn, fun S hS u hu_cd hu_h ↦ ?_⟩
  refine HolderBoundOn.finset_sum Finset.univ _ _ fun i _ ↦
    HolderBoundOn.finset_sum Finset.univ _ _ fun j _ ↦
      HolderBoundOn.list_sum (leibnizMid L') _ _ fun p hp ↦ ?_
  have hw2 := (hmid_props p hp).2.2
  have h1 := hCa_bd ((i, j), p) hp S hS u hu_cd hu_h
  have h2 := hu_h (some i :: some j :: p.2) (by simp; omega)
  exact h1.mul h2

private lemma halfSpace_step_case2 (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_new r_prev r_out β lam Lam B_prev M_F : ℝ}
    (hr_new : 0 < r_new) (hr_lt : r_new < r_prev) (hr_prev_out : r_prev < r_out)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hBprev : 0 ≤ B_prev) (hMF : 0 ≤ M_F) {W m : ℕ}
    {L : List (Option (Fin n))} (hL_wt : qbPWeight L = W + 1)
    (hm : 1 ≤ m)
    (hperm : L.Perm (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :: List.replicate m none)) :
    ∃ C ≥ 0, ∀ u F, HalfSpaceStepHyp hn a b r_prev r_out β lam Lam B_prev M_F W u F →
      HolderBoundOn β (halfParCyl hn r_new) C (qbPDeriv L u) := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let L' : List (Option (Fin n)) := List.replicate m none
  have h2m : 2 * m = W := by
    have h := qbPWeight_perm hperm
    rw [parWeight_cons_some, parWeight_replicate_none] at h; omega
  have hL'_wt : qbPWeight L' = W := by rw [parWeight_replicate_none, h2m]
  have hL'_len : L'.length = m := List.length_replicate
  have hL'_norm : normCount i_last L' = 0 := normCount_replicate_none i_last m
  obtain ⟨hr_prev, hsub_np, hsub_po⟩ := halfParCyl_nested hn hr_new hr_lt hr_prev_out
  let Φ_a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i j q ↦ a q.1 q.2.1 q.2.2 i j
  let Φ_b : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ b q.1 q.2.1 q.2.2
  have ha_hex : ∀ p : Fin n × Fin n,
      ∃ C ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_prev, DifferentiableAt ℝ (uncurry u) z) →
        HolderBoundOn β (halfParCyl hn r_prev) B_prev u →
        (∀ k : Fin n, HolderBoundOn β (halfParCyl hn r_prev) B_prev (parDeriv1 (some k) u)) →
        HolderBoundOn β (halfParCyl hn r_prev) C
          (fun x t ↦ Φ_a p.1 p.2 (parJet u (x, t))) := fun p ↦ by
    obtain ⟨C, hC, hbd⟩ := holder_comp_parJet hr_prev hβ0.le hβ1.le hBprev (ha_sm p.1 p.2)
    exact ⟨C, hC, fun u ↦ hbd (halfParCyl hn r_prev) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u⟩
  choose C_a hCa_nn hCa_bd using ha_hex
  have haz_hex : ∀ p : Fin n × Fin n,
      ∃ C ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_prev, DifferentiableAt ℝ (uncurry u) z) →
        HolderBoundOn β (halfParCyl hn r_prev) B_prev u →
        (∀ k : Fin n, HolderBoundOn β (halfParCyl hn r_prev) B_prev (parDeriv1 (some k) u)) →
        HolderBoundOn β (halfParCyl hn r_prev) C
          (fun x t ↦ coeffDerivZ (Φ_a p.1 p.2) (parJet u (x, t))) := fun p ↦ by
    obtain ⟨C, hC, hbd⟩ :=
      holder_comp_parJet hr_prev hβ0.le hβ1.le hBprev (contDiff_coeffDerivZ (ha_sm p.1 p.2))
    exact ⟨C, hC, fun u ↦ hbd (halfParCyl hn r_prev) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u⟩
  choose C_az hCaz_nn hCaz_bd using haz_hex
  have hap_hex : ∀ p : (Fin n × Fin n) × Fin n,
      ∃ C ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_prev, DifferentiableAt ℝ (uncurry u) z) →
        HolderBoundOn β (halfParCyl hn r_prev) B_prev u →
        (∀ k : Fin n, HolderBoundOn β (halfParCyl hn r_prev) B_prev (parDeriv1 (some k) u)) →
        HolderBoundOn β (halfParCyl hn r_prev) C
          (fun x t ↦ coeffDerivP (Φ_a p.1.1 p.1.2) p.2 (parJet u (x, t))) := fun p ↦ by
    obtain ⟨C, hC, hbd⟩ := holder_comp_parJet hr_prev hβ0.le hβ1.le hBprev
      (contDiff_coeffDerivP (ha_sm p.1.1 p.1.2) p.2)
    exact ⟨C, hC, fun u ↦ hbd (halfParCyl hn r_prev) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u⟩
  choose C_ap hCap_nn hCap_bd using hap_hex
  obtain ⟨C_bz, hCbz_nn, hCbz_bd⟩ :=
    holder_comp_parJet hr_prev hβ0.le hβ1.le hBprev (contDiff_coeffDerivZ hb_sm)
  have hbp_hex : ∀ k : Fin n,
      ∃ C ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_prev, DifferentiableAt ℝ (uncurry u) z) →
        HolderBoundOn β (halfParCyl hn r_prev) B_prev u →
        (∀ j : Fin n, HolderBoundOn β (halfParCyl hn r_prev) B_prev (parDeriv1 (some j) u)) →
        HolderBoundOn β (halfParCyl hn r_prev) C
          (fun x t ↦ coeffDerivP Φ_b k (parJet u (x, t))) := fun k ↦ by
    obtain ⟨C, hC, hbd⟩ :=
      holder_comp_parJet hr_prev hβ0.le hβ1.le hBprev (contDiff_coeffDerivP hb_sm k)
    exact ⟨C, hC, fun u ↦ hbd (halfParCyl hn r_prev) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u⟩
  choose C_bp hCbp_nn hCbp_bd using hbp_hex
  have hRa_hex : ∀ p : Fin n × Fin n,
      ∃ C ≥ 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ halfParCyl hn r_prev, ContDiffAt ℝ (m + 1 : ℕ) (uncurry u) z) →
        (∀ M, qbPWeight M ≤ 2 * m - 1 →
          HolderBoundOn β (halfParCyl hn r_prev) B_prev (qbPDeriv M u)) →
        HolderBoundOn β (halfParCyl hn r_prev) C (fun x t ↦
          qbPDeriv L' (fun y s ↦ Φ_a p.1 p.2 (parJet u (y, s))) x t -
          (coeffDerivZ (Φ_a p.1 p.2) (parJet u (x, t)) * qbPDeriv L' u x t +
            ∑ k : Fin n, coeffDerivP (Φ_a p.1 p.2) k (parJet u (x, t)) *
              qbPDeriv (some k :: L') u x t)) := fun p ↦ by
    obtain ⟨C, hC, hbd⟩ :=
      parDeriv_timePow_comp_split hr_prev hβ0.le hβ1.le hBprev hm (ha_sm p.1 p.2)
    exact ⟨C, hC, fun u ↦ hbd (halfParCyl hn r_prev) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u⟩
  choose C_Ra hCRa_nn hCRa_bd using hRa_hex
  obtain ⟨C_Rb, hCRb_nn, hCRb_bd⟩ :=
    parDeriv_timePow_comp_split hr_prev hβ0.le hβ1.le hBprev hm hb_sm
  obtain ⟨M_mid, hMmid_nn, hmid_bd⟩ :=
    holderBoundOn_leibnizMid_timePow hr_prev hβ0.le hβ1.le hBprev ha_sm hm
  let M_a : ℝ := Finset.univ.sum C_a
  let M_c : ℝ := (∑ i : Fin n, ∑ j : Fin n, 2 * C_az (i, j) * B_prev) + C_bz
  let M_b : ℝ := ∑ k : Fin n,
    ((∑ i : Fin n, ∑ j : Fin n, 2 * C_ap ((i, j), k) * B_prev) + C_bp k)
  let M_coeff : ℝ := max M_a (max M_b M_c)
  have hMa_nn : 0 ≤ M_a := Finset.sum_nonneg fun p _ ↦ hCa_nn p
  have hMc_nn : 0 ≤ M_c := add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by norm_num) (hCaz_nn (i, j))) hBprev) hCbz_nn
  have hMb_nn : 0 ≤ M_b := Finset.sum_nonneg fun k _ ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by norm_num) (hCap_nn ((i, j), k))) hBprev) (hCbp_nn k)
  have hMcoeff_nn : 0 ≤ M_coeff := hMa_nn.trans (le_max_left _ _)
  let M_F_h : ℝ := ((n + 1 : ℝ) * M_F) * (1 + (3 * r_prev) ^ (1 - β) + (3 * r_prev) ^ (2 - β))
  let M_rhs : ℝ := (∑ i : Fin n, ∑ j : Fin n, 2 * C_Ra (i, j) * B_prev) + M_mid + C_Rb + M_F_h
  have hMFh_nn : 0 ≤ M_F_h := by
    dsimp only [M_F_h]
    have h1 : 0 ≤ (3 * r_prev) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r_prev) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg (by positivity) hMF) (by linarith)
  have hMrhs_nn : 0 ≤ M_rhs := by
    dsimp only [M_rhs]
    have hRa_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, 2 * C_Ra (i, j) * B_prev :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (by norm_num) (hCRa_nn (i, j))) hBprev
    linarith
  let α : ℝ≥0 := ⟨β, hβ0.le⟩
  have hα0 : 0 < α := by exact_mod_cast hβ0
  have hα1 : α < 1 := by exact_mod_cast hβ1
  obtain ⟨C_S, hCS_pos, hsch⟩ :=
    linear_schauder_halfSpace_radii (n := n) hn hα0 hα1 hr_new hr_lt hlam hLam hMcoeff_nn
  let B_S : ℝ := C_S * (B_prev + M_rhs + M_rhs)
  let B_base : ℝ := max B_prev B_S
  let C_L : ℝ := B_base * (1 + (3 * r_new) ^ (1 - β) + (3 * r_new) ^ (2 - β))
  have hBS_nn : 0 ≤ B_S := mul_nonneg hCS_pos.le (by linarith)
  have hBbase_nn : 0 ≤ B_base := hBprev.trans (le_max_left _ _)
  have hCL_nn : 0 ≤ C_L := by
    dsimp only [C_L]
    have h1 : 0 ≤ (3 * r_new) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r_new) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg hBbase_nn (by linarith)
  refine ⟨C_L, hCL_nn, fun u F ⟨hu_cd, hu_zero, hF_cd, hellip, hpde, hu_h, hF_bd⟩ ↦ ?_⟩
  have hu_diff : ∀ z ∈ halfParCyl hn r_prev, DifferentiableAt ℝ (uncurry u) z := fun z hz ↦
    (hu_cd z (hsub_po hz)).differentiableAt (by exact_mod_cast (by omega : W + 3 ≠ 0))
  have hu0_h : HolderBoundOn β (halfParCyl hn r_prev) B_prev u := hu_h [] (by simp)
  have hu1_h : ∀ k : Fin n, HolderBoundOn β (halfParCyl hn r_prev) B_prev (parDeriv1 (some k) u) :=
    fun k ↦ hu_h [some k] (by simp; omega)
  have hu2_h : ∀ i j : Fin n,
      HolderBoundOn β (halfParCyl hn r_prev) B_prev (qbPDeriv [some i, some j] u) := fun i j ↦
    hu_h [some i, some j] (by simp; omega)
  have ha_h : ∀ i j, HolderBoundOn β (halfParCyl hn r_prev) M_coeff
      (fun x t ↦ Φ_a i j (parJet u (x, t))) := fun i j ↦
    (hCa_bd (i, j) u hu_diff hu0_h hu1_h).mono Subset.rfl
      ((Finset.single_le_sum (fun p _ ↦ hCa_nn p) (Finset.mem_univ (i, j))).trans (le_max_left _ _))
  let c_lin : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    (∑ i : Fin n, ∑ j : Fin n,
      coeffDerivZ (Φ_a i j) (parJet u (x, t)) * qbPDeriv [some i, some j] u x t) +
    coeffDerivZ Φ_b (parJet u (x, t))
  let b_lin : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun k x t ↦
    (∑ i : Fin n, ∑ j : Fin n,
      coeffDerivP (Φ_a i j) k (parJet u (x, t)) * qbPDeriv [some i, some j] u x t) +
    coeffDerivP Φ_b k (parJet u (x, t))
  have hc_h : HolderBoundOn β (halfParCyl hn r_prev) M_coeff c_lin := by
    have h1 := HolderBoundOn.finset_sum Finset.univ _ _ fun i _ ↦
      HolderBoundOn.finset_sum Finset.univ _ _ fun j _ ↦
        (hCaz_bd (i, j) u hu_diff hu0_h hu1_h).mul (hu2_h i j)
    have h2 := hCbz_bd (halfParCyl hn r_prev) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u hu_diff hu0_h hu1_h
    exact (h1.add h2).mono Subset.rfl ((le_max_right _ _).trans (le_max_right _ _))
  have hb_h : ∀ k : Fin n, HolderBoundOn β (halfParCyl hn r_prev) M_coeff (b_lin k) := fun k ↦ by
    have h1 := HolderBoundOn.finset_sum Finset.univ _ _ fun i _ ↦
      HolderBoundOn.finset_sum Finset.univ _ _ fun j _ ↦
        (hCap_bd ((i, j), k) u hu_diff hu0_h hu1_h).mul (hu2_h i j)
    have h2 := hCbp_bd k u hu_diff hu0_h hu1_h
    have hle : (∑ i : Fin n, ∑ j : Fin n, 2 * C_ap ((i, j), k) * B_prev) + C_bp k ≤ M_b :=
      Finset.single_le_sum (fun j _ ↦ add_nonneg
        (Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun i₂ _ ↦
          mul_nonneg (mul_nonneg (by norm_num) (hCap_nn ((i₁, i₂), j))) hBprev)
        (hCbp_nn j)) (Finset.mem_univ k)
    exact (h1.add h2).mono Subset.rfl (hle.trans ((le_max_left _ _).trans (le_max_right _ _)))
  let R_a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun i j x t ↦
    qbPDeriv L' (fun y s ↦ Φ_a i j (parJet u (y, s))) x t -
    (coeffDerivZ (Φ_a i j) (parJet u (x, t)) * qbPDeriv L' u x t +
      ∑ k : Fin n, coeffDerivP (Φ_a i j) k (parJet u (x, t)) * qbPDeriv (some k :: L') u x t)
  let R_b : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    qbPDeriv L' (fun y s ↦ Φ_b (parJet u (y, s))) x t -
    (coeffDerivZ Φ_b (parJet u (x, t)) * qbPDeriv L' u x t +
      ∑ k : Fin n, coeffDerivP Φ_b k (parJet u (x, t)) * qbPDeriv (some k :: L') u x t)
  let f_rhs : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    (∑ i : Fin n, ∑ j : Fin n, R_a i j x t * qbPDeriv [some i, some j] u x t) +
    (∑ i : Fin n, ∑ j : Fin n, ((leibnizMid L').map fun p ↦
      qbPDeriv p.1 (fun y s ↦ Φ_a i j (parJet u (y, s))) x t *
      qbPDeriv (some i :: some j :: p.2) u x t).sum) +
    R_b x t + qbPDeriv L' F x t
  have hfrhs_h : HolderBoundOn β (halfParCyl hn r_prev) M_rhs f_rhs := by
    have hcd_m1 : ∀ z ∈ halfParCyl hn r_prev, ContDiffAt ℝ (m + 1 : ℕ) (uncurry u) z :=
      fun z hz ↦ (hu_cd z (hsub_po hz)).of_le (by exact_mod_cast (by omega : m + 1 ≤ W + 3))
    have h1 : HolderBoundOn β (halfParCyl hn r_prev)
        (∑ i : Fin n, ∑ j : Fin n, 2 * C_Ra (i, j) * B_prev)
        (fun x t ↦ ∑ i : Fin n, ∑ j : Fin n, R_a i j x t * qbPDeriv [some i, some j] u x t) :=
      HolderBoundOn.finset_sum Finset.univ _ _ fun i _ ↦
        HolderBoundOn.finset_sum Finset.univ _ _ fun j _ ↦
          (hCRa_bd (i, j) u hcd_m1 (fun M hM ↦ hu_h M (by omega))).mul (hu2_h i j)
    have h2 := hmid_bd (halfParCyl hn r_prev) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u hcd_m1
      (fun M hM ↦ hu_h M (by omega))
    have h3 := hCRb_bd (halfParCyl hn r_prev) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u hcd_m1
      (fun M hM ↦ hu_h M (by omega))
    have h4 := holderBoundOn_parDeriv_F hr_prev hβ0.le hβ1.le hMF inter_subset_left
      (convex_halfBall hn r_prev) L'
      (fun z hz ↦ (hF_cd z (hsub_po hz)).of_le
        (by exact_mod_cast (by omega : L'.length + 1 ≤ W + 1)))
      (fun M hM z hz ↦ hF_bd M (by omega) z (hsub_po hz))
    exact ((h1.add h2).add h3).add h4
  have hv_cd : ∀ z ∈ halfParCyl hn r_prev, ContDiffAt ℝ (3 : ℕ) (uncurry (qbPDeriv L' u)) z :=
      fun z hz ↦ by
    have hcd' : ContDiffAt ℝ (3 + L'.length : ℕ) (uncurry u) z :=
      (hu_cd z (hsub_po hz)).of_le (by exact_mod_cast (by omega : 3 + L'.length ≤ W + 3))
    exact contDiffAt_parDeriv_nat L' hcd'
  have hv_zero : ∀ z ∈ halfParCyl hn r_prev,
      z.1 i_last = 0 → qbPDeriv L' u z.1 z.2 = 0 :=
    parDeriv_zero_on_halfParCyl_bdry hn hr_prev hr_prev_out hL'_norm
      (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : L'.length ≤ W + 3))) hu_zero
  have hv_pde_raw := parDeriv_quasilinear_pde_on_halfParCyl hn ha_sm hb_sm hr_prev hr_prev_out L'
    (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : L'.length + 3 ≤ W + 3)))
    (fun z hz ↦ (hF_cd z hz).of_le (by exact_mod_cast (by omega : L'.length ≤ W + 1))) hpde
  have hv_pde : ∀ z ∈ halfParCyl hn r_prev,
      deriv (qbPDeriv L' u z.1) z.2 -
        (∑ i, ∑ j, Φ_a i j (parJet u z) *
            fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2)) z.1
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ k, b_lin k z.1 z.2 *
            fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2) z.1 (EuclideanSpace.single k 1) +
          c_lin z.1 z.2 * qbPDeriv L' u z.1 z.2) = f_rhs z.1 z.2 := fun z hz ↦ by
    have hraw := hv_pde_raw z hz
    have hv_diff : DifferentiableAt ℝ (uncurry (qbPDeriv L' u)) z :=
      (hv_cd z hz).differentiableAt (by decide)
    have hdk : ∀ k : Fin n,
        fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2) z.1 (EuclideanSpace.single k 1) =
          qbPDeriv (some k :: L') u z.1 z.2 := fun k ↦ by
      rw [parDeriv_cons, ← parDeriv1_some_eq_fderiv hv_diff k]
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm
    have hL'_cons : L' = none :: List.replicate m' none := by
      dsimp only [L']; rw [hm', List.replicate_succ]
    have hrem_split : ∀ i j : Fin n,
        ((leibnizRem L').map fun p ↦
          qbPDeriv p.1 (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
          qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum =
        qbPDeriv L' (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
          qbPDeriv [some i, some j] u z.1 z.2 +
        ((leibnizMid L').map fun p ↦
          qbPDeriv p.1 (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
          qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum := fun i j ↦ by
      have hpm : (leibnizRem L').Perm ((L', []) :: leibnizMid L') := by
        rw [hL'_cons]; exact leibnizRem_perm_cons_mid none (List.replicate m' none)
      simpa [List.map_cons, List.sum_cons] using (hpm.map (fun p ↦
        qbPDeriv p.1 (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
        qbPDeriv (some i :: some j :: p.2) u z.1 z.2)).sum_eq
    have hsum_a :
        (∑ i : Fin n, ∑ j : Fin n,
          qbPDeriv L' (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
            qbPDeriv [some i, some j] u z.1 z.2) =
        (∑ i : Fin n, ∑ j : Fin n, R_a i j z.1 z.2 * qbPDeriv [some i, some j] u z.1 z.2) +
        (∑ i : Fin n, ∑ j : Fin n, coeffDerivZ (Φ_a i j) (parJet u z) *
            qbPDeriv [some i, some j] u z.1 z.2) * qbPDeriv L' u z.1 z.2 +
        ∑ k : Fin n, (∑ i : Fin n, ∑ j : Fin n, coeffDerivP (Φ_a i j) k (parJet u z) *
            qbPDeriv [some i, some j] u z.1 z.2) * qbPDeriv (some k :: L') u z.1 z.2 := by
      have hpt : ∀ i j : Fin n,
          qbPDeriv L' (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
            qbPDeriv [some i, some j] u z.1 z.2 =
          R_a i j z.1 z.2 * qbPDeriv [some i, some j] u z.1 z.2 +
          coeffDerivZ (Φ_a i j) (parJet u z) * qbPDeriv [some i, some j] u z.1 z.2 *
            qbPDeriv L' u z.1 z.2 +
          ∑ k : Fin n, coeffDerivP (Φ_a i j) k (parJet u z) *
            qbPDeriv [some i, some j] u z.1 z.2 * qbPDeriv (some k :: L') u z.1 z.2 := fun i j ↦ by
        dsimp only [R_a]
        rw [sub_mul, add_mul, Finset.sum_mul]
        have hsum_eq : ∑ k : Fin n, coeffDerivP (Φ_a i j) k (parJet u z) *
            qbPDeriv (some k :: L') u z.1 z.2 * qbPDeriv [some i, some j] u z.1 z.2 =
          ∑ k : Fin n, coeffDerivP (Φ_a i j) k (parJet u z) *
            qbPDeriv [some i, some j] u z.1 z.2 * qbPDeriv (some k :: L') u z.1 z.2 :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        linarith
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      symm; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hsplit_b : qbPDeriv L' (fun x t ↦ Φ_b (parJet u (x, t))) z.1 z.2 =
        R_b z.1 z.2 + coeffDerivZ Φ_b (parJet u z) * qbPDeriv L' u z.1 z.2 +
        ∑ k : Fin n, coeffDerivP Φ_b k (parJet u z) * qbPDeriv (some k :: L') u z.1 z.2 := by
      dsimp only [R_b]; ring
    have hlin_b : ∑ k : Fin n, b_lin k z.1 z.2 *
        fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2) z.1 (EuclideanSpace.single k 1) =
        (∑ k : Fin n, (∑ i : Fin n, ∑ j : Fin n, coeffDerivP (Φ_a i j) k (parJet u z) *
            qbPDeriv [some i, some j] u z.1 z.2) * qbPDeriv (some k :: L') u z.1 z.2) +
        ∑ k : Fin n, coeffDerivP Φ_b k (parJet u z) * qbPDeriv (some k :: L') u z.1 z.2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [hdk k]; dsimp only [b_lin]; ring
    have hlin_c : c_lin z.1 z.2 * qbPDeriv L' u z.1 z.2 =
        (∑ i : Fin n, ∑ j : Fin n, coeffDerivZ (Φ_a i j) (parJet u z) *
            qbPDeriv [some i, some j] u z.1 z.2) * qbPDeriv L' u z.1 z.2 +
        coeffDerivZ Φ_b (parJet u z) * qbPDeriv L' u z.1 z.2 := by
      dsimp only [c_lin]; ring
    have hrem_tot : (∑ i : Fin n, ∑ j : Fin n, ((leibnizRem L').map fun p ↦
          qbPDeriv p.1 (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
          qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum) =
        (∑ i : Fin n, ∑ j : Fin n,
          qbPDeriv L' (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
            qbPDeriv [some i, some j] u z.1 z.2) +
        ∑ i : Fin n, ∑ j : Fin n, ((leibnizMid L').map fun p ↦
          qbPDeriv p.1 (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
          qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum := by
      simp_rw [hrem_split, Finset.sum_add_distrib]
    change deriv (qbPDeriv L' u z.1) z.2 -
      ∑ i, ∑ j, Φ_a i j (parJet u z) *
        fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L' u y z.2)) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (∑ i, ∑ j, ((leibnizRem L').map fun p ↦
          qbPDeriv p.1 (fun x t ↦ Φ_a i j (parJet u (x, t))) z.1 z.2 *
          qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum) +
      qbPDeriv L' (fun x t ↦ Φ_b (parJet u (x, t))) z.1 z.2 +
      qbPDeriv L' F z.1 z.2 at hraw
    dsimp only [f_rhs]
    linarith
  have hS := hsch
    (a := fun i j x t ↦ Φ_a i j (parJet u (x, t)))
    (b := b_lin) (c := c_lin) (f := f_rhs) (u := qbPDeriv L' u)
    hBprev hMrhs_nn hMrhs_nn hv_cd hv_zero
    (fun z hz ξ ↦ (isUniformlyParabolicMatrix_iff.mp (hellip z (hsub_po hz))).2.2.2 ξ)
    ha_h hb_h hc_h hv_pde
    (fun z hz ↦ (hu_h L' hL'_wt.le).2.1 z hz)
    hfrhs_h.2.1 hfrhs_h.2.2
  have hv_h := holderBoundOn_weight_le_two_of_schauder hr_new hβ0.le hβ1.le hBbase_nn
    inter_subset_left (convex_halfBall hn r_new)
    (fun z hz ↦ (hv_cd z (hsub_np hz)).of_le (by decide))
    (fun z hz ↦ ((hu_h L' hL'_wt.le).2.1 z (hsub_np hz)).trans (le_max_left _ _))
    (fun z hz ↦ (hS.1 z hz).trans (le_max_right _ _))
    (fun z hz ↦ (hS.2.1 z hz).trans (le_max_right _ _))
    (fun z hz ↦ (hS.2.2.1 z hz).trans (le_max_right _ _))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.2 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    [some i_last] (by simp)
  refine hv_h.congr fun z hz ↦ ?_
  rw [← parDeriv_append]
  have hlen_eq : (some i_last :: L').length = L.length := hperm.symm.length_eq
  have hcd_L : ContDiffAt ℝ ((some i_last :: L').length : ℕ) (uncurry u) z :=
    (hu_cd z (hsub_po (hsub_np hz))).of_le
      (by exact_mod_cast (by
        have h1 : L.length ≤ qbPWeight L := length_le_parWeight L
        omega : (some i_last :: L').length ≤ W + 3))
  exact qbPDeriv_perm hperm.symm hcd_L

private lemma halfSpace_step_case3 (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_new r_prev r_out β lam Lam B_prev M_F B_lt : ℝ}
    (hr_new : 0 < r_new) (hr_lt : r_new < r_prev) (hr_prev_out : r_prev < r_out)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam)
    (hBprev : 0 ≤ B_prev) (hMF : 0 ≤ M_F) (hBlt : 0 ≤ B_lt) {W N : ℕ} (hW : 2 ≤ W)
    {L : List (Option (Fin n))} (hL_wt : qbPWeight L = W + 1)
    (hN_ge : 3 ≤ N) (hL_norm : normCount ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ L = N) :
    ∃ C ≥ 0, ∀ u F, HalfSpaceStepHyp hn a b r_prev r_out β lam Lam B_prev M_F W u F →
      (∀ M : List (Option (Fin n)), qbPWeight M ≤ W + 1 →
        normCount ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ M < N →
        HolderBoundOn β (halfParCyl hn r_new) B_lt (qbPDeriv M u)) →
      HolderBoundOn β (halfParCyl hn r_new) C (qbPDeriv L u) := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  obtain ⟨hr_prev, hsub_np, hsub_po⟩ := halfParCyl_nested hn hr_new hr_lt hr_prev_out
  obtain ⟨L'', hperm, hL''_wt, hL''_norm⟩ :=
    exists_split_two_normals i_last (by dsimp only [i_last]; omega : 2 ≤ normCount i_last L)
  have hL''_le : qbPWeight L'' + 1 ≤ W := by omega
  have hL''_len : L''.length ≤ W := (length_le_parWeight L'').trans (by omega)
  have ha_hex : ∀ p : Fin n × Fin n,
      ∃ C ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_new, DifferentiableAt ℝ (uncurry u) z) →
        HolderBoundOn β (halfParCyl hn r_new) B_prev u →
        (∀ k : Fin n, HolderBoundOn β (halfParCyl hn r_new) B_prev (parDeriv1 (some k) u)) →
        HolderBoundOn β (halfParCyl hn r_new) C
          (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) p.1 p.2) := fun p ↦ by
    obtain ⟨C, hC, hbd⟩ := holder_comp_parJet hr_new hβ0.le hβ1.le hBprev (ha_sm p.1 p.2)
    exact ⟨C, hC, fun u ↦ hbd (halfParCyl hn r_new) (fun z hz ↦ ⟨hz.1.1, hz.2⟩) u⟩
  choose C_a hCa_nn hCa_bd using ha_hex
  let M_a : ℝ := Finset.univ.sum C_a
  have hMa_nn : 0 ≤ M_a := Finset.sum_nonneg fun p _ ↦ hCa_nn p
  obtain ⟨M_rhs, hMrhs_nn, hrhs⟩ :=
    holderBoundOn_diff_pde_rhs hr_new hβ0.le hβ1.le hBprev hMF ha_sm hb_sm L'' hL''_le
  let M_inv : ℝ := 1 / lam + M_a / lam ^ 2
  let M_other : ℝ := ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (i_last, i_last),
    2 * M_a * B_lt
  let C_L : ℝ := 2 * M_inv * (B_lt + M_rhs + M_other)
  have hMinv_nn : 0 ≤ M_inv := add_nonneg (by positivity) (div_nonneg hMa_nn (sq_nonneg lam))
  have hMother_nn : 0 ≤ M_other := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (by norm_num) hMa_nn) hBlt
  have hCL_nn : 0 ≤ C_L := mul_nonneg (mul_nonneg (by norm_num) hMinv_nn) (by linarith)
  refine ⟨C_L, hCL_nn, fun u F ⟨hu_cd, _, hF_cd, hellip, hpde, hu_h, hF_bd⟩ hlt_bd ↦ ?_⟩
  have hsub_no : halfParCyl hn r_new ⊆ halfParCyl hn r_out := hsub_np.trans hsub_po
  have ha_h : ∀ i j, HolderBoundOn β (halfParCyl hn r_new) M_a
      (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) := fun i j ↦ by
    have hle : C_a (i, j) ≤ M_a :=
      Finset.single_le_sum (fun p _ ↦ hCa_nn p) (Finset.mem_univ (i, j))
    exact (hCa_bd (i, j) u
      (fun z hz ↦ (hu_cd z (hsub_no hz)).differentiableAt
        (by exact_mod_cast (by omega : W + 3 ≠ 0)))
      ((hu_h [] (by simp)).mono hsub_np le_rfl)
      (fun k ↦ (hu_h [some k] (by simp; omega)).mono hsub_np le_rfl)).mono Subset.rfl hle
  have ha_pos : ∀ z ∈ halfParCyl hn r_new,
      lam ≤ a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i_last i_last := fun z hz ↦ by
    have h1 := ((isUniformlyParabolicMatrix_iff.mp (hellip z (hsub_no hz))).2.2.2
      (EuclideanSpace.single i_last (1 : ℝ))).1
    have hnorm : ‖EuclideanSpace.single i_last (1 : ℝ)‖ = 1 :=
      EuclideanSpace.orthonormal_single.1 i_last
    rw [hnorm, one_pow, mul_one] at h1
    have hsum : ∑ i : Fin n, ∑ j : Fin n,
        a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
          (EuclideanSpace.single i_last (1 : ℝ)).ofLp i *
          (EuclideanSpace.single i_last (1 : ℝ)).ofLp j =
        a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i_last i_last := by
      simp [EuclideanSpace.single]
    linarith
  have hinv_h : HolderBoundOn β (halfParCyl hn r_new) M_inv
      (fun x t ↦ (a x (u x t) (gradient (fun y ↦ u y t) x) i_last i_last)⁻¹) :=
    (ha_h i_last i_last).inv_of_pos hlam ha_pos
  have hL_norm' : normCount i_last L = N := hL_norm
  have hdt_h : HolderBoundOn β (halfParCyl hn r_new) B_lt (qbPDeriv (none :: L'') u) :=
    hlt_bd (none :: L'') (by simp; omega)
      (by change normCount i_last _ < N; simp [normCount_cons]; omega)
  have hf_h := hrhs _ inter_subset_left (convex_halfBall hn r_new) u F
    (fun z hz ↦ (hu_cd z (hsub_no hz)).of_le
      (by exact_mod_cast (by omega : L''.length + 2 ≤ W + 3)))
    (fun z hz ↦ (hF_cd z (hsub_no hz)).of_le
      (by exact_mod_cast (by omega : L''.length + 1 ≤ W + 1)))
    (fun M hM ↦ (hu_h M hM).mono hsub_np le_rfl)
    (fun M hM z hz ↦ hF_bd M (by omega) z (hsub_no hz))
  have hother_h : HolderBoundOn β (halfParCyl hn r_new) M_other (fun x t ↦
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (i_last, i_last),
        a x (u x t) (gradient (fun y ↦ u y t) x) p.1 p.2 *
        qbPDeriv (some p.1 :: some p.2 :: L'') u x t) := by
    refine HolderBoundOn.finset_sum _ _ _ fun p hp ↦ ?_
    have hne : p ≠ (i_last, i_last) := Finset.ne_of_mem_erase hp
    have hcnt : normCount i_last (some p.1 :: some p.2 :: L'') < N := by
      simp only [normCount_cons]
      by_cases h1 : p.1 = i_last <;> by_cases h2 : p.2 = i_last
      · exact (hne (Prod.ext h1 h2)).elim
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega
    exact (ha_h p.1 p.2).mul (hlt_bd (some p.1 :: some p.2 :: L'') (by simp; omega) hcnt)
  have hprod := hinv_h.mul ((hdt_h.sub hf_h).sub hother_h)
  have hv_pde := parDeriv_quasilinear_pde_on_halfParCyl hn ha_sm hb_sm hr_new
    (hr_lt.trans hr_prev_out) L''
    (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : L''.length + 3 ≤ W + 3)))
    (fun z hz ↦ (hF_cd z hz).of_le (by exact_mod_cast (by omega : L''.length ≤ W + 1))) hpde
  refine hprod.congr fun z hz ↦ ?_
  have hcd_v : ContDiffAt ℝ (3 : ℕ) (uncurry (qbPDeriv L'' u)) z := by
    have hcd' : ContDiffAt ℝ (3 + L''.length : ℕ) (uncurry u) z :=
      (hu_cd z (hsub_no hz)).of_le (by exact_mod_cast (by omega : 3 + L''.length ≤ W + 3))
    exact contDiffAt_parDeriv_nat L'' hcd'
  have hdt_eq : deriv (qbPDeriv L'' u z.1) z.2 = qbPDeriv (none :: L'') u z.1 z.2 := by
    rw [parDeriv_cons, parDeriv1_none_eq_deriv (hcd_v.differentiableAt (by decide))]
  have hd2_eq : ∀ i j : Fin n,
      fderiv ℝ (fderiv ℝ (fun y ↦ qbPDeriv L'' u y z.2)) z.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        qbPDeriv (some i :: some j :: L'') u z.1 z.2 := fun i j ↦ by
    have h := parDeriv_some_some_eq_hessian (hcd_v.of_le (by decide)) i j
    rw [hessianMatrix_apply] at h
    simpa only [parDeriv_cons, qbPDeriv_nil] using h.symm
  have hraw := hv_pde z hz
  rw [hdt_eq] at hraw
  simp_rw [hd2_eq] at hraw
  have hsplit : (∑ i : Fin n, ∑ j : Fin n,
      a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
        qbPDeriv (some i :: some j :: L'') u z.1 z.2) =
      a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i_last i_last *
        qbPDeriv (some i_last :: some i_last :: L'') u z.1 z.2 +
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (i_last, i_last),
        a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) p.1 p.2 *
        qbPDeriv (some p.1 :: some p.2 :: L'') u z.1 z.2 := by
    rw [← Fintype.sum_prod_type',
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i_last, i_last))]
  have hne0 : a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i_last i_last ≠ 0 :=
    (hlam.trans_le (ha_pos z hz)).ne'
  have hsolve : (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i_last i_last)⁻¹ *
      (qbPDeriv (none :: L'') u z.1 z.2 -
        ((∑ i, ∑ j, ((leibnizRem L'').map fun p ↦
            qbPDeriv p.1 (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) z.1 z.2 *
            qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum) +
          qbPDeriv L'' (fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x)) z.1 z.2 +
          qbPDeriv L'' F z.1 z.2) -
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (i_last, i_last),
          a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) p.1 p.2 *
          qbPDeriv (some p.1 :: some p.2 :: L'') u z.1 z.2) =
      qbPDeriv (some i_last :: some i_last :: L'') u z.1 z.2 := by
    have hmul : a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i_last i_last *
        qbPDeriv (some i_last :: some i_last :: L'') u z.1 z.2 =
      qbPDeriv (none :: L'') u z.1 z.2 -
        ((∑ i, ∑ j, ((leibnizRem L'').map fun p ↦
            qbPDeriv p.1 (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) z.1 z.2 *
            qbPDeriv (some i :: some j :: p.2) u z.1 z.2).sum) +
          qbPDeriv L'' (fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x)) z.1 z.2 +
          qbPDeriv L'' F z.1 z.2) -
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (i_last, i_last),
          a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) p.1 p.2 *
          qbPDeriv (some p.1 :: some p.2 :: L'') u z.1 z.2 := by linarith
    rw [← hmul, inv_mul_cancel_left₀ hne0]
  have hlen_eq : (some i_last :: some i_last :: L'').length = L.length := hperm.symm.length_eq
  have hcd_L : ContDiffAt ℝ ((some i_last :: some i_last :: L'').length : ℕ) (uncurry u) z :=
    (hu_cd z (hsub_no hz)).of_le
      (by exact_mod_cast (by
        have h1 : L.length ≤ qbPWeight L := length_le_parWeight L
        omega : (some i_last :: some i_last :: L'').length ≤ W + 3))
  exact hsolve.trans (qbPDeriv_perm hperm.symm hcd_L)

/-- Single weight-increment step (`W → W + 1`, `W ≥ 2`) for the half-space quasilinear bootstrap on
`halfParCyl hn r_new ⊂ halfParCyl hn r_prev ⊂ halfParCyl hn r_out`. -/
private lemma halfSpace_bootstrap_step (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_new r_prev r_out β lam Lam B_prev M_F : ℝ}
    (hr_new : 0 < r_new) (hr_lt : r_new < r_prev) (hr_prev_out : r_prev < r_out)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hBprev : 0 ≤ B_prev) (hMF : 0 ≤ M_F) {W : ℕ} (hW : 2 ≤ W) :
    ∃ B_new ≥ 0,
      ∀ u F, HalfSpaceStepHyp hn a b r_prev r_out β lam Lam B_prev M_F W u F →
        ∀ L : List (Option (Fin n)), qbPWeight L ≤ W + 1 →
          HolderBoundOn β (halfParCyl hn r_new) B_new (qbPDeriv L u) := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hsub_np : halfParCyl hn r_new ⊆ halfParCyl hn r_prev :=
    halfParCyl_subset_of_le hn hr_new hr_lt.le
  have hind : ∀ K : ℕ, ∃ B_K ≥ 0,
      ∀ u F, HalfSpaceStepHyp hn a b r_prev r_out β lam Lam B_prev M_F W u F →
        ∀ L : List (Option (Fin n)), qbPWeight L ≤ W + 1 → normCount i_last L ≤ K →
          HolderBoundOn β (halfParCyl hn r_new) B_K (qbPDeriv L u) := by
    intro K
    induction K with
    | zero =>
      refine exists_uniform_parWeight_norm_bound i_last (W + 1) 0 fun L hL_wt hL_n ↦ ?_
      by_cases hleW : qbPWeight L ≤ W
      · exact ⟨B_prev, hBprev, fun u F hP ↦ (hP.2.2.2.2.2.1 L hleW).mono hsub_np le_rfl⟩
      · have hL_eq : qbPWeight L = W + 1 := by omega
        rcases exists_halfSpace_split i_last (by omega : 3 ≤ qbPWeight L) (by omega) with
          ⟨M, L', hperm, hM_wt, hL'_norm⟩ | ⟨m, hm, hperm⟩
        · exact halfSpace_step_case1 hn ha_sm hb_sm hr_new hr_lt hr_prev_out hβ0 hβ1 hlam hLam
            hBprev hMF hW hL_eq hperm hM_wt hL'_norm
        · exact halfSpace_step_case2 hn ha_sm hb_sm hr_new hr_lt hr_prev_out hβ0 hβ1 hlam hLam
            hBprev hMF hL_eq hm hperm
    | succ K ih =>
      obtain ⟨B_K, hBK_nn, hbd_K⟩ := ih
      refine exists_uniform_parWeight_norm_bound i_last (W + 1) (K + 1) fun L hL_wt hL_n ↦ ?_
      by_cases hleW : qbPWeight L ≤ W
      · exact ⟨B_prev, hBprev, fun u F hP ↦ (hP.2.2.2.2.2.1 L hleW).mono hsub_np le_rfl⟩
      · have hL_eq : qbPWeight L = W + 1 := by omega
        by_cases hleK : normCount i_last L ≤ K
        · exact ⟨B_K, hBK_nn, fun u F hP ↦ hbd_K u F hP L hL_wt hleK⟩
        · have hN_eq : normCount i_last L = K + 1 := by omega
          by_cases hK2 : K + 1 ≤ 2
          · rcases exists_halfSpace_split i_last (by omega : 3 ≤ qbPWeight L) (by omega) with
              ⟨M, L', hperm, hM_wt, hL'_norm⟩ | ⟨m, hm, hperm⟩
            · exact halfSpace_step_case1 hn ha_sm hb_sm hr_new hr_lt hr_prev_out hβ0 hβ1 hlam hLam
                hBprev hMF hW hL_eq hperm hM_wt hL'_norm
            · exact halfSpace_step_case2 hn ha_sm hb_sm hr_new hr_lt hr_prev_out hβ0 hβ1 hlam hLam
                hBprev hMF hL_eq hm hperm
          · obtain ⟨C, hC_nn, hC_bd⟩ := halfSpace_step_case3 hn ha_sm hb_sm hr_new hr_lt
              hr_prev_out hβ0 hβ1 hlam hBprev hMF hBK_nn hW hL_eq (by omega : 3 ≤ K + 1) hN_eq
            exact ⟨C, hC_nn, fun u F hP ↦
              hC_bd u F hP fun M hM_wt hM_n ↦
                hbd_K u F hP M hM_wt (by dsimp only [i_last]; omega)⟩
  obtain ⟨B_new, hBnew_nn, hbd⟩ := hind (W + 1)
  refine ⟨B_new, hBnew_nn, fun u F hP L hL_wt ↦ hbd u F hP L hL_wt ?_⟩
  exact (normCount_le_length i_last L).trans ((length_le_parWeight L).trans hL_wt)

end HalfSpaceBootstrapStep

/-! ### Half-space all-order `qbPDeriv` and `iteratedFDeriv` theorems -/

section HalfSpaceMainTheorems

/-- **Half-space all-order `qbPDeriv` bootstrap**: for smooth `a, b`, `0 < r_in`,
`4 * r_in < r_out`, uniform parabolicity `(lam, Lam)`, `C¹` bounds `M₁`, and forcing derivative
bounds `M_F`, every smooth solution `u` on `halfParCyl hn r_out` vanishing on `{x_{n-1} = 0}`
satisfies a uniform `HolderBoundOn β (halfParCyl hn r_in) B (qbPDeriv L u)` for all
`qbPWeight L ≤ W_max`. -/
theorem quasilinear_halfSpace_parDeriv_bound (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_in r_out lam Lam M₁ M_F : ℝ}
    (hr_in : 0 < r_in) (hr_lt : 4 * r_in < r_out)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₁ : 0 ≤ M₁) (hMF : 0 ≤ M_F) (W_max : ℕ) :
    ∃ β B : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ B ∧
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (W_max + 3 : ℕ) (uncurry u) z) →
        (∀ z ∈ halfParCyl hn r_out,
          z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → u z.1 z.2 = 0) →
        (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (W_max + 1 : ℕ) (uncurry F) z) →
        (∀ z ∈ halfParCyl hn r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ halfParCyl hn r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ halfParCyl hn r_out,
          |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁ ∧ |deriv (u z.1) z.2| ≤ M₁) →
        (∀ M : List (Option (Fin n)), M.length ≤ W_max + 1 →
          ∀ z ∈ halfParCyl hn r_out, |qbPDeriv M F z.1 z.2| ≤ M_F) →
        ∀ L : List (Option (Fin n)), qbPWeight L ≤ W_max →
          HolderBoundOn β (halfParCyl hn r_in) B (qbPDeriv L u) := by
  let M_F1 : ℝ := (n + 1 : ℝ) * M_F
  have hMF1 : 0 ≤ M_F1 := by positivity
  obtain ⟨β, _, B₂, hβ0, hβ1, _, hB₂_nn, hc2⟩ :=
    quasilinear_halfSpace_c2beta hn ha_sm hb_sm hr_in hr_lt hlam hLam hM₁ hMF1
  let r_mid : ℝ := (r_in + r_out / 4) / 2
  have hr_in_mid : r_in < r_mid := by dsimp only [r_mid]; linarith
  have hr_mid_out : r_mid < r_out := by dsimp only [r_mid]; linarith
  let r_step : ℕ → ℝ := fun k ↦
    r_in + (r_mid - r_in) * (1 - (k : ℝ) / ((W_max : ℝ) + 1))
  have hr_step_gt : ∀ k ≤ W_max, r_in < r_step k := fun k hk ↦ by
    dsimp only [r_step]
    have h1 : (k : ℝ) / ((W_max : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast Nat.lt_succ_of_le hk
    have : 0 < (r_mid - r_in) * (1 - (k : ℝ) / ((W_max : ℝ) + 1)) :=
      mul_pos (sub_pos.mpr hr_in_mid) (sub_pos.mpr h1)
    linarith
  have hr_step_dec : ∀ k, r_step (k + 1) < r_step k := fun k ↦ by
    dsimp only [r_step]
    have hden : (0 : ℝ) < (W_max : ℝ) + 1 := by positivity
    have h1 : ((k : ℝ) / ((W_max : ℝ) + 1)) < (((k + 1 : ℕ) : ℝ) / ((W_max : ℝ) + 1)) := by
      apply div_lt_div_of_pos_right _ hden
      exact_mod_cast Nat.lt_succ_self k
    nlinarith [sub_pos.mpr hr_in_mid]
  have hr_step_le_mid : ∀ k, r_step k ≤ r_mid := fun k ↦ by
    dsimp only [r_step]
    have hnn : 0 ≤ (k : ℝ) / ((W_max : ℝ) + 1) := by positivity
    nlinarith [sub_pos.mpr hr_in_mid]
  have hr_step_lt_out : ∀ k, r_step k < r_out := fun k ↦ (hr_step_le_mid k).trans_lt hr_mid_out
  have hind : ∀ k ≤ W_max, ∃ B_k ≥ 0,
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (W_max + 3 : ℕ) (uncurry u) z) →
        (∀ z ∈ halfParCyl hn r_out,
          z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → u z.1 z.2 = 0) →
        (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (W_max + 1 : ℕ) (uncurry F) z) →
        (∀ z ∈ halfParCyl hn r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ halfParCyl hn r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ halfParCyl hn r_out,
          |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁ ∧ |deriv (u z.1) z.2| ≤ M₁) →
        (∀ M : List (Option (Fin n)), M.length ≤ W_max + 1 →
          ∀ z ∈ halfParCyl hn r_out, |qbPDeriv M F z.1 z.2| ≤ M_F) →
        ∀ L : List (Option (Fin n)), qbPWeight L ≤ max 2 k →
          HolderBoundOn β (halfParCyl hn (r_step k)) B_k (qbPDeriv L u) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨B₂, hB₂_nn, fun u F hu_cd hu_zero hF_cd hellip hpde hu_bd hF_bd L hL ↦ ?_⟩
      have h1_le : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
      have hres := hc2 u F
        (fun z hz ↦ (hu_cd z hz).of_le (by exact_mod_cast (by omega : 3 ≤ W_max + 3)))
        hu_zero
        (fun z hz ↦ ((hF_cd z hz).of_le
          (by exact_mod_cast (by omega : 1 ≤ W_max + 1))).differentiableAt one_ne_zero)
        hellip hpde hu_bd
        (fun z hz ↦ ⟨(hF_bd [] (by simp) z hz).trans (le_mul_of_one_le_left hMF h1_le),
          norm_fderiv_uncurry_le_of_parDeriv1 hMF fun d ↦ by
            simpa only [parDeriv_cons, qbPDeriv_nil] using hF_bd [d] (by simp) z hz⟩)
      have hr0 : r_step 0 = r_mid := by dsimp only [r_step]; simp
      rw [hr0]
      exact hres.2 L (by simpa using hL)
    | succ k ih =>
      intro hk_le
      obtain ⟨B_k, hBk_nn, hbd_k⟩ := ih (Nat.le_of_succ_le hk_le)
      by_cases hk2 : k < 2
      · refine ⟨B_k, hBk_nn, fun u F h1 h2 h3 h4 h5 h6 h7 L hL ↦ ?_⟩
        have hsub : halfParCyl hn (r_step (k + 1)) ⊆ halfParCyl hn (r_step k) :=
          halfParCyl_subset_of_le hn (hr_in.trans (hr_step_gt (k + 1) hk_le)) (hr_step_dec k).le
        exact (hbd_k u F h1 h2 h3 h4 h5 h6 h7 L (by omega)).mono hsub le_rfl
      · have hk_ge2 : 2 ≤ k := by omega
        obtain ⟨B_new, hBnew_nn, hstep⟩ :=
          halfSpace_bootstrap_step hn ha_sm hb_sm (hr_in.trans (hr_step_gt (k + 1) hk_le))
            (hr_step_dec k) (hr_step_lt_out k) hβ0 hβ1 hlam hLam hBk_nn hMF hk_ge2
        refine ⟨B_new, hBnew_nn, fun u F h1 h2 h3 h4 h5 h6 h7 L hL ↦ ?_⟩
        exact hstep u F
          ⟨fun z hz ↦ (h1 z hz).of_le (by exact_mod_cast (by omega : k + 3 ≤ W_max + 3)),
            h2,
            fun z hz ↦ (h3 z hz).of_le (by exact_mod_cast (by omega : k + 1 ≤ W_max + 1)),
            h4, h5,
            fun M hM ↦ hbd_k u F h1 h2 h3 h4 h5 h6 h7 M (by omega),
            fun M hM z hz ↦ h7 M (by omega) z hz⟩
          L (by omega)
  obtain ⟨B, hB_nn, hbd⟩ := hind W_max le_rfl
  refine ⟨β, B, hβ0, hβ1, hB_nn, fun u F h1 h2 h3 h4 h5 h6 h7 L hL ↦ ?_⟩
  have hsub : halfParCyl hn r_in ⊆ halfParCyl hn (r_step W_max) :=
    halfParCyl_subset_of_le hn hr_in (hr_step_gt W_max le_rfl).le
  exact (hbd u F h1 h2 h3 h4 h5 h6 h7 L (hL.trans (le_max_right _ _))).mono hsub le_rfl

/-- **Half-space all-order `iteratedFDeriv` estimate** on `halfParCyl hn r_in` for smooth
quasilinear parabolic solutions on `halfParCyl hn r_out` (`0 < r_in`, `4 * r_in < r_out`)
vanishing on `{x | x_{n-1} = 0}`. -/
theorem quasilinear_halfSpace_iteratedFDeriv_bound (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_in r_out lam Lam M₁ M_F : ℝ}
    (hr_in : 0 < r_in) (hr_lt : 4 * r_in < r_out)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₁ : 0 ≤ M₁) (hMF : 0 ≤ M_F) (m : ℕ) :
    ∃ C_m ≥ 0,
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (2 * m + 3 : ℕ) (uncurry u) z) →
        (∀ z ∈ halfParCyl hn r_out,
          z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → u z.1 z.2 = 0) →
        (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ (2 * m + 1 : ℕ) (uncurry F) z) →
        (∀ z ∈ halfParCyl hn r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ halfParCyl hn r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ halfParCyl hn r_out,
          |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁ ∧ |deriv (u z.1) z.2| ≤ M₁) →
        (∀ M : List (Option (Fin n)), M.length ≤ 2 * m + 1 →
          ∀ z ∈ halfParCyl hn r_out, |qbPDeriv M F z.1 z.2| ≤ M_F) →
        ∀ z ∈ halfParCyl hn r_in, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  obtain ⟨_, B, _, _, hB_nn, hbd⟩ :=
    quasilinear_halfSpace_parDeriv_bound hn ha_sm hb_sm hr_in hr_lt hlam hLam hM₁ hMF (2 * m)
  refine ⟨(n + 1 : ℝ) ^ m * B, by positivity, fun u F h1 h2 h3 h4 h5 h6 h7 z hz ↦ ?_⟩
  have hsub : halfParCyl hn r_in ⊆ halfParCyl hn r_out :=
    halfParCyl_subset_of_le hn hr_in (by linarith)
  refine norm_iteratedFDeriv_le_of_parDeriv_bound hB_nn
    ((h1 z (hsub hz)).of_le (by exact_mod_cast (by omega : m ≤ 2 * m + 3))) fun L hL ↦ ?_
  have hwt : qbPWeight L ≤ 2 * m := (parWeight_le_two_mul_length L).trans (by omega)
  exact (hbd u F h1 h2 h3 h4 h5 h6 h7 L hwt).2.1 z hz

end HalfSpaceMainTheorems

end TauCeti.PDE

end
