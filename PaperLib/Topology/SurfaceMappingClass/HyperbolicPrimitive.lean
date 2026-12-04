module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.ConnectedComponents

/-!
# Primitivity of Simple Closed Curves on Hyperbolic Surfaces

Proves that any injective non-null-homotopic loop `f : C(Circle, HyperbolicSurface g hg)` (`g ≥ 2`)
lifts to a **primitive** deck element (`IsPrimitiveHyp g hg γ`):
* `mem_zpowers_of_smul_range_inter_nonempty` — deck translates meeting a lifted simple loop belong
  to `Subgroup.zpowers γ`.
* `isPrimitiveHyp_of_injective_circleMap` — if `γ = γ₀ ^ k` with `k ≥ 2`, wrapping the normalized
  lift in polar coordinates around the axis yields a Jordan curve `J ⊆ ℂ` enclosing `0` that is
  disjoint from its `2π/k`-rotation, producing an impossible nested sequence of filled hulls.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

section Primitivity

private lemma filledHull_mul_circle (ζ : Circle) (K : Set ℂ) :
    ((fun w : ℂ ↦ (ζ : ℂ) * w) '' TauCeti.filledHull K) =
      TauCeti.filledHull ((fun w : ℂ ↦ (ζ : ℂ) * w) '' K) := by
  let R : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (ζ : ℂ) (Circle.coe_ne_zero ζ)
  have hR_eq : ∀ w : ℂ, R w = (ζ : ℂ) * w := fun _ ↦ rfl
  have hR_img : ∀ S : Set ℂ, (fun w : ℂ ↦ (ζ : ℂ) * w) '' S = R '' S := fun _ ↦ rfl
  have hR_iso : Isometry R := Isometry.of_dist_eq fun x y ↦ by
    rw [Complex.dist_eq, Complex.dist_eq, hR_eq, hR_eq, ← mul_sub, norm_mul, Circle.norm_coe,
      one_mul]
  have hcomp : ∀ x : ℂ,
      R '' connectedComponentIn Kᶜ x = connectedComponentIn (R '' K)ᶜ (R x) := fun x ↦ by
    have hcompl : R '' Kᶜ = (R '' K)ᶜ := R.toEquiv.image_compl K
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have hconn : IsPreconnected (R '' connectedComponentIn Kᶜ x) :=
        isPreconnected_connectedComponentIn.image R R.continuous.continuousOn
      have hsub : R '' connectedComponentIn Kᶜ x ⊆ (R '' K)ᶜ := by
        rw [← hcompl]; exact Set.image_mono (connectedComponentIn_subset Kᶜ x)
      have hxK : x ∈ Kᶜ := connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩
      exact hconn.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hxK, rfl⟩ hsub
        ⟨z, hz, rfl⟩
    · intro hy
      refine ⟨R.symm y, ?_, R.apply_symm_apply y⟩
      have hconn : IsPreconnected (R.symm '' connectedComponentIn (R '' K)ᶜ (R x)) :=
        isPreconnected_connectedComponentIn.image R.symm R.symm.continuous.continuousOn
      have hsub : R.symm '' connectedComponentIn (R '' K)ᶜ (R x) ⊆ Kᶜ := by
        rintro _ ⟨w, hw, rfl⟩
        have hw' : w ∈ (R '' K)ᶜ := connectedComponentIn_subset (R '' K)ᶜ (R x) hw
        intro hmem; exact hw' ⟨R.symm w, hmem, R.apply_symm_apply w⟩
      have hRx : R x ∈ (R '' K)ᶜ := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
      exact hconn.subset_connectedComponentIn
        ⟨R x, mem_connectedComponentIn hRx, R.symm_apply_apply x⟩ hsub ⟨y, hy, rfl⟩
  rw [hR_img, hR_img]
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [TauCeti.mem_filledHull_iff] at hx ⊢
    rw [← hcomp x]; exact hR_iso.lipschitzWith.isBounded_image hx
  · intro hy
    refine ⟨R.symm y, ?_, R.apply_symm_apply y⟩
    rw [TauCeti.mem_filledHull_iff] at hy ⊢
    have h1 : Bornology.IsBounded (R '' connectedComponentIn Kᶜ (R.symm y)) := by
      rw [hcomp (R.symm y), R.apply_symm_apply]; exact hy
    have h2 : connectedComponentIn Kᶜ (R.symm y) =
        R.symm '' (R '' connectedComponentIn Kᶜ (R.symm y)) :=
      (R.toEquiv.symm_image_image _).symm
    have hRinv_iso : Isometry R.symm := Isometry.of_dist_eq fun a b ↦ by
      have := hR_iso.dist_eq (R.symm a) (R.symm b)
      simpa [R.apply_symm_apply] using this.symm
    rw [h2]; exact hRinv_iso.lipschitzWith.isBounded_image h1

private lemma not_rotation_image_subset_filledHull_sdiff {ζ : Circle} {k : ℕ} (hk : 1 ≤ k)
    (hζk : ζ ^ k = 1) {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hsub : ((fun w : ℂ ↦ (ζ : ℂ) * w) '' J) ⊆ TauCeti.filledHull J \ J) : False := by
  let R : ℂ → ℂ := fun w ↦ (ζ : ℂ) * w
  have hJcomp : IsCompact J := by
    obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hJ
    have hrg : J = Set.range (fun z : Circle ↦ (e.symm z : ℂ)) := by
      ext x; exact ⟨fun hx ↦ ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩,
        fun ⟨z, hz⟩ ↦ hz ▸ (e.symm z).2⟩
    rw [hrg]; exact isCompact_range (continuous_subtype_val.comp e.symm.continuous)
  have hJcl : IsClosed J := hJcomp.isClosed
  have hJne : J.Nonempty := by
    obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hJ
    exact ⟨(e.symm 1 : ℂ), (e.symm 1).2⟩
  have hRJ_disj : Disjoint (R '' J) J :=
    Set.disjoint_left.mpr fun _ hx hmem ↦ (hsub hx).2 hmem
  have hR_step : R '' TauCeti.filledHull J ⊆ TauCeti.filledHull J \ J := by
    rw [filledHull_mul_circle ζ J]
    have hRJ_sub : R '' J ⊆ TauCeti.filledHull J := hsub.trans Set.sdiff_subset
    have hcompl_sub : (TauCeti.filledHull J)ᶜ ⊆ (R '' J)ᶜ :=
      Set.compl_subset_compl.mpr hRJ_sub
    have hcompl_ne : (TauCeti.filledHull J)ᶜ.Nonempty := by
      obtain ⟨R0, hR0⟩ := hJcomp.isBounded.subset_closedBall 0
      let r : ℝ → ℂ := fun t ↦ ((max R0 0 + 1 + t : ℝ) : ℂ)
      have hr_out : r '' Set.Ici 0 ⊆ Jᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hmem
        have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
        have hle : ‖r t‖ ≤ R0 := mem_closedBall_zero_iff.mp (hR0 hmem)
        have hval : ‖r t‖ = max R0 0 + 1 + t := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right R0 0])]
        linarith [le_max_left R0 0]
      have hout : r 0 ∉ TauCeti.filledHull J := by
        rw [TauCeti.mem_filledHull_iff]
        intro hb
        have hinc : r '' Set.Ici 0 ⊆ connectedComponentIn Jᶜ (r 0) :=
          (isPreconnected_Ici.image r (Complex.continuous_ofReal.comp
            (continuous_const.add continuous_id)).continuousOn).subset_connectedComponentIn
            ⟨0, le_rfl, rfl⟩ hr_out
        obtain ⟨M, hM⟩ := (hb.subset hinc).subset_closedBall 0
        have hM_mem : max M 0 + 1 ∈ Set.Ici (0 : ℝ) :=
          Set.mem_Ici.mpr (by linarith [le_max_right M 0])
        have hle : ‖r (max M 0 + 1)‖ ≤ M :=
          mem_closedBall_zero_iff.mp (hM ⟨max M 0 + 1, hM_mem, rfl⟩)
        have hval : ‖r (max M 0 + 1)‖ = max R0 0 + 1 + (max M 0 + 1) := by
          rw [Complex.norm_real,
            Real.norm_of_nonneg (by linarith [le_max_right R0 0, le_max_right M 0])]
        linarith [le_max_right R0 0, le_max_left M 0]
      exact ⟨r 0, hout⟩
    have hcompl_conn : IsConnected (TauCeti.filledHull J)ᶜ := by
      obtain ⟨p, hp⟩ := hcompl_ne
      have hpJ : p ∉ J := fun h ↦ hp (TauCeti.subset_filledHull h)
      rcases hJ.connectedComponentIn_eq_filledHull_sdiff_or_compl hpJ with h1 | h1
      · exfalso
        have hmem : p ∈ connectedComponentIn Jᶜ p := mem_connectedComponentIn hpJ
        rw [h1] at hmem; exact hp hmem.1
      · rw [← h1]; exact isConnected_connectedComponentIn_iff.mpr hpJ
    have hcompl_unb : ¬ Bornology.IsBounded (TauCeti.filledHull J)ᶜ := by
      intro hb
      obtain ⟨p, hp⟩ := hcompl_ne
      have hpJ : p ∉ J := fun h ↦ hp (TauCeti.subset_filledHull h)
      rcases hJ.connectedComponentIn_eq_filledHull_sdiff_or_compl hpJ with h1 | h1
      · have hmem : p ∈ connectedComponentIn Jᶜ p := mem_connectedComponentIn hpJ
        rw [h1] at hmem; exact hp hmem.1
      · rw [← h1] at hb; exact hp ((TauCeti.mem_filledHull_iff).mpr hb)
    have hfh_sub : TauCeti.filledHull (R '' J) ⊆ TauCeti.filledHull J := by
      intro x hx
      by_contra hxout
      rw [TauCeti.mem_filledHull_iff] at hx
      have hinc : (TauCeti.filledHull J)ᶜ ⊆ connectedComponentIn (R '' J)ᶜ x :=
        hcompl_conn.isPreconnected.subset_connectedComponentIn hxout hcompl_sub
      exact hcompl_unb (hx.subset hinc)
    intro x hx
    refine ⟨hfh_sub hx, fun hxJ ↦ ?_⟩
    have hxRJ : x ∉ R '' J := Set.disjoint_right.mp hRJ_disj hxJ
    have hRJcl : IsClosed (R '' J) :=
      (Homeomorph.mulLeft₀ (ζ : ℂ) (Circle.coe_ne_zero ζ)).isClosed_image.mpr hJcl
    have hopen : IsOpen (TauCeti.filledHull (R '' J) \ (R '' J)) := hRJcl.isOpen_filledHull_sdiff
    have hxint : x ∈ interior (TauCeti.filledHull J) :=
      mem_interior.mpr ⟨TauCeti.filledHull (R '' J) \ (R '' J),
        Set.sdiff_subset.trans hfh_sub, hopen, ⟨hx, hxRJ⟩⟩
    rw [hJ.interior_filledHull] at hxint
    exact hxint.2 hxJ
  have hiter : ∀ m : ℕ, 1 ≤ m → (R^[m]) '' TauCeti.filledHull J ⊆ TauCeti.filledHull J \ J := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · simpa using hR_step
      · rw [Function.iterate_succ', Set.image_comp]
        exact (Set.image_mono ((ih hn).trans Set.sdiff_subset)).trans hR_step
  have hRk : ∀ w : ℂ, (R^[k]) w = w := by
    have hpow : ∀ (m : ℕ) (w : ℂ), (R^[m]) w = ((ζ ^ m : Circle) : ℂ) * w := by
      intro m; induction m with
      | zero => intro w; simp
      | succ n ih =>
        intro w; rw [Function.iterate_succ', Function.comp_apply, ih]
        change (ζ : ℂ) * (((ζ ^ n : Circle) : ℂ) * w) = _
        rw [← mul_assoc, pow_succ', Circle.coe_mul]
    intro w; rw [hpow k w, hζk, Circle.coe_one, one_mul]
  have hid : (R^[k]) '' TauCeti.filledHull J = TauCeti.filledHull J := by
    ext w; simp [hRk]
  have hbad := hiter k hk
  rw [hid] at hbad
  obtain ⟨w, hw⟩ := hJne
  exact (hbad (TauCeti.subset_filledHull hw)).2 hw

private lemma arg_pos_and_lt_pi_of_upperHalfPlane (z : ℍ) :
    0 < Complex.arg (z : ℂ) ∧ Complex.arg (z : ℂ) < Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr z.im_pos.le) fun h0 ↦ ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr z.im_pos.ne')⟩
  have := (Complex.arg_eq_zero_iff.mp h0.symm).2
  exact z.im_pos.ne' this

private lemma zero_mem_filledHull_polar_wrap {τ : C(ℝ, ℍ)} {L : ℝ} (hL : 0 < L)
    (hscale : ∀ t : ℝ, (τ (t + 1) : ℂ) = Real.exp L * (τ t : ℂ))
    (hclosed : IsClosed (Set.range τ))
    (hend : closure (cayleyEmbed '' Set.range τ) ∩ Metric.sphere (0 : ℂ) 1 =
      {(onePointCayleyEquiv ((0 : ℝ) : OnePoint ℝ) : ℂ),
       (onePointCayleyEquiv (∞ : OnePoint ℝ) : ℂ)}) :
    let Φ : ℍ → ℂ := fun z ↦
      (Real.exp (Complex.arg (z : ℂ)) : ℂ) *
        (Circle.exp (2 * Real.pi * Real.log ‖(z : ℂ)‖ / L) : ℂ)
    (0 : ℂ) ∈ TauCeti.filledHull (Set.range (Φ ∘ τ)) := by
  intro Φ
  have hΦ_norm : ∀ z : ℍ, ‖Φ z‖ = Real.exp (Complex.arg (z : ℂ)) := fun z ↦ by
    dsimp only [Φ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Circle.norm_coe, mul_one]
  have hΦ_cont : Continuous Φ := by
    have harg_cont : Continuous (fun z : ℍ ↦ Complex.arg (z : ℂ)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (Complex.continuousAt_arg (Or.inr z.im_pos.ne')).comp
          UpperHalfPlane.continuous_coe.continuousAt
    have hlog_cont : Continuous (fun z : ℍ ↦ Real.log ‖(z : ℂ)‖) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (Real.continuousAt_log (norm_ne_zero_iff.mpr z.ne_zero)).comp
          (f := fun w : ℍ ↦ ‖(w : ℂ)‖) UpperHalfPlane.continuous_coe.norm.continuousAt
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp harg_cont)).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp
        ((continuous_const.mul hlog_cont).div_const L)))
  have hΦ_per : ∀ t : ℝ, Φ (τ (t + 1)) = Φ (τ t) := fun t ↦ by
    dsimp only [Φ]
    rw [hscale t, Complex.arg_real_mul _ (Real.exp_pos L), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos L).le,
      Real.log_mul (Real.exp_ne_zero L) (norm_ne_zero_iff.mpr (τ t).ne_zero), Real.log_exp]
    congr 2
    have h1 : 2 * Real.pi * (L + Real.log ‖(τ t : ℂ)‖) / L =
        2 * Real.pi * Real.log ‖(τ t : ℂ)‖ / L + 2 * Real.pi := by
      field_simp [hL.ne']; ring
    rw [h1, Circle.exp_add, Circle.exp_two_pi, mul_one]
  set J : Set ℂ := Set.range (Φ ∘ τ)
  have hJ_ann : ∀ w ∈ J, 1 < ‖w‖ ∧ ‖w‖ < Real.exp Real.pi := by
    rintro _ ⟨t, rfl⟩
    rw [Function.comp_apply, hΦ_norm]
    exact ⟨Real.one_lt_exp_iff.mpr (arg_pos_and_lt_pi_of_upperHalfPlane (τ t)).1,
      Real.exp_lt_exp.mpr (arg_pos_and_lt_pi_of_upperHalfPlane (τ t)).2⟩
  have hJ_compact : IsCompact J := by
    have hEq : J = (Φ ∘ τ) '' Set.Icc (0 : ℝ) 1 := by
      ext w; constructor
      · rintro ⟨t, rfl⟩
        have hz : ∀ (m : ℤ) (s : ℝ), Φ (τ (s + m)) = Φ (τ s) := fun m ↦ by
          induction m using Int.induction_on with
          | zero => intro s; simp
          | succ k ih => intro s; rw [Int.cast_add, Int.cast_one, ← add_assoc, hΦ_per, ih]
          | pred k ih =>
            intro s
            have h1 := hΦ_per (s + (-k : ℤ) - 1)
            rw [sub_add_cancel] at h1
            rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, ← h1, ih]
        refine ⟨t - (⌊t⌋ : ℝ), ⟨sub_nonneg.mpr (Int.floor_le t),
          by linarith [Int.lt_floor_add_one t]⟩, ?_⟩
        have hsum : (t - (⌊t⌋ : ℝ)) + (⌊t⌋ : ℝ) = t := sub_add_cancel t _
        simpa [Function.comp_apply, hsum] using (hz ⌊t⌋ (t - (⌊t⌋ : ℝ))).symm
      · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    rw [hEq]; exact isCompact_Icc.image (hΦ_cont.comp τ.continuous)
  by_contra h0
  rw [TauCeti.mem_filledHull_iff] at h0
  have h0J : (0 : ℂ) ∈ Jᶜ := fun hmem ↦ by
    have := (hJ_ann 0 hmem).1; simp at this; linarith
  have hU_open : IsOpen (connectedComponentIn Jᶜ (0 : ℂ)) :=
    hJ_compact.isClosed.isOpen_compl.connectedComponentIn
  have hU_pc : IsPathConnected (connectedComponentIn Jᶜ (0 : ℂ)) :=
    hU_open.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr h0J)
  obtain ⟨q, hqU, hq_norm⟩ : ∃ q ∈ connectedComponentIn Jᶜ (0 : ℂ), Real.exp Real.pi < ‖q‖ := by
    by_contra hall; push Not at hall
    exact h0 (Metric.isBounded_iff_subset_closedBall 0 |>.mpr
      ⟨Real.exp Real.pi, fun w hw ↦ mem_closedBall_zero_iff.mpr (hall w hw)⟩)
  obtain ⟨α, hα_sub⟩ := hU_pc.joinedIn 0 (mem_connectedComponentIn h0J) q hqU
  have hα_nJ : ∀ t : I, α t ∉ J := fun t ↦ connectedComponentIn_subset Jᶜ 0 (hα_sub t)
  let S₁ : Set ℝ := {t : ℝ | ∃ ht : t ∈ I, ‖α ⟨t, ht⟩‖ ≤ 1}
  have hS₁_ne : S₁.Nonempty := ⟨0, ⟨Set.left_mem_Icc.mpr zero_le_one, by simp [α.source]⟩⟩
  have hS₁_bdd : BddAbove S₁ := ⟨1, fun t ⟨ht, _⟩ ↦ ht.2⟩
  set t₁ : ℝ := sSup S₁
  have ht₁_memI : t₁ ∈ I :=
    ⟨le_csSup hS₁_bdd ⟨Set.left_mem_Icc.mpr zero_le_one, by simp [α.source]⟩,
     csSup_le hS₁_ne (fun t ⟨ht, _⟩ ↦ ht.2)⟩
  have ht₁_in : ‖α ⟨t₁, ht₁_memI⟩‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
      (α.continuous.norm.continuousAt (x := ⟨t₁, ht₁_memI⟩)) (‖α ⟨t₁, ht₁_memI⟩‖ - 1) (by linarith)
    obtain ⟨t, ⟨htI, ht_le⟩, hlt⟩ := exists_lt_of_lt_csSup hS₁_ne (show t₁ - δ < t₁ by linarith)
    have ht_le_t1 : t ≤ t₁ := le_csSup hS₁_bdd ⟨htI, ht_le⟩
    have hdist : dist (⟨t, htI⟩ : I) ⟨t₁, ht₁_memI⟩ < δ := by
      change |t - t₁| < δ; rw [abs_of_nonpos (sub_nonpos.mpr ht_le_t1)]; linarith
    have hnd := hδ hdist
    rw [Real.dist_eq] at hnd
    linarith [(abs_lt.mp hnd).1]
  have ht₁_lt1 : t₁ < 1 := lt_of_le_of_ne ht₁_memI.2 fun h1 ↦ by
    have heq1 : (⟨t₁, ht₁_memI⟩ : I) = 1 := Subtype.ext h1
    have hle1 : ‖α 1‖ ≤ 1 := heq1 ▸ ht₁_in
    rw [α.target] at hle1
    have h1lt : (1 : ℝ) < Real.exp Real.pi := Real.one_lt_exp_iff.mpr Real.pi_pos
    linarith
  have hgt_t₁ : ∀ t : ℝ, ∀ ht : t ∈ I, t₁ < t → 1 < ‖α ⟨t, ht⟩‖ := fun t ht hlt ↦ by
    by_contra hle; push Not at hle
    exact not_le.mpr hlt (le_csSup hS₁_bdd ⟨ht, hle⟩)
  have ht₁_norm : ‖α ⟨t₁, ht₁_memI⟩‖ = 1 := by
    apply le_antisymm ht₁_in
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
      (α.continuous.norm.continuousAt (x := ⟨t₁, ht₁_memI⟩)) (1 - ‖α ⟨t₁, ht₁_memI⟩‖) (by linarith)
    set s := min 1 (t₁ + δ / 2)
    have hsI : s ∈ I :=
      ⟨by linarith [ht₁_memI.1, le_min (le_of_lt ht₁_lt1) (by linarith : t₁ ≤ t₁ + δ / 2)],
       min_le_left _ _⟩
    have hs_gt : t₁ < s := lt_min ht₁_lt1 (by linarith)
    have hdist : dist (⟨s, hsI⟩ : I) ⟨t₁, ht₁_memI⟩ < δ := by
      change |s - t₁| < δ
      rw [abs_of_pos (sub_pos.mpr hs_gt)]
      linarith [min_le_right 1 (t₁ + δ / 2)]
    have hnd := hδ hdist
    rw [Real.dist_eq] at hnd
    linarith [(abs_lt.mp hnd).2, hgt_t₁ s hsI hs_gt]
  let S₂ : Set ℝ := {t : ℝ | ∃ ht : t ∈ I, t₁ ≤ t ∧ Real.exp Real.pi ≤ ‖α ⟨t, ht⟩‖}
  have hS₂_ne : S₂.Nonempty := ⟨1, ⟨Set.right_mem_Icc.mpr zero_le_one, ht₁_memI.2, by
    have h1 : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : I) = 1 := rfl
    rw [h1, α.target]; exact hq_norm.le⟩⟩
  have hS₂_bdd : BddBelow S₂ := ⟨t₁, fun t ⟨_, ht1, _⟩ ↦ ht1⟩
  set t₂ : ℝ := sInf S₂
  have ht₂_memI : t₂ ∈ I :=
    ⟨ht₁_memI.1.trans (le_csInf hS₂_ne fun _ ⟨_, ht1, _⟩ ↦ ht1),
     (csInf_le hS₂_bdd hS₂_ne.choose_spec).trans hS₂_ne.choose_spec.1.2⟩
  have ht₁_le_t₂ : t₁ ≤ t₂ := le_csInf hS₂_ne fun _ ⟨_, ht1, _⟩ ↦ ht1
  have ht₂_ge : Real.exp Real.pi ≤ ‖α ⟨t₂, ht₂_memI⟩‖ := by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
      (α.continuous.norm.continuousAt (x := ⟨t₂, ht₂_memI⟩))
      (Real.exp Real.pi - ‖α ⟨t₂, ht₂_memI⟩‖) (by linarith)
    obtain ⟨t, ⟨htI, _, ht_ge⟩, hlt'⟩ :=
      exists_lt_of_csInf_lt hS₂_ne (show t₂ < t₂ + δ by linarith)
    have ht2_le : t₂ ≤ t := csInf_le hS₂_bdd ⟨htI, by linarith [ht₁_le_t₂], ht_ge⟩
    have hdist : dist (⟨t, htI⟩ : I) ⟨t₂, ht₂_memI⟩ < δ := by
      change |t - t₂| < δ; rw [abs_of_nonneg (sub_nonneg.mpr ht2_le)]; linarith
    have hnd := hδ hdist
    rw [Real.dist_eq] at hnd
    linarith [(abs_lt.mp hnd).2]
  have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_le_t₂ fun h12 ↦ by
    have : ‖α ⟨t₁, ht₁_memI⟩‖ = ‖α ⟨t₂, ht₂_memI⟩‖ := by congr 2; exact Subtype.ext h12
    have h1lt : (1 : ℝ) < Real.exp Real.pi := Real.one_lt_exp_iff.mpr Real.pi_pos
    linarith
  have hlt_t₂ : ∀ t : ℝ, ∀ ht : t ∈ I, t₁ ≤ t → t < t₂ → ‖α ⟨t, ht⟩‖ < Real.exp Real.pi :=
    fun t ht ht1 hlt ↦ by
      by_contra hge; push Not at hge
      exact not_le.mpr hlt (csInf_le hS₂_bdd ⟨ht, ht1, hge⟩)
  have ht₂_norm : ‖α ⟨t₂, ht₂_memI⟩‖ = Real.exp Real.pi := by
    apply le_antisymm _ ht₂_ge
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
      (α.continuous.norm.continuousAt (x := ⟨t₂, ht₂_memI⟩))
      (‖α ⟨t₂, ht₂_memI⟩‖ - Real.exp Real.pi) (by linarith)
    set s := max t₁ (t₂ - δ / 2)
    have hsI : s ∈ I := ⟨ht₁_memI.1.trans (le_max_left _ _),
      max_le ht₁_memI.2 (by linarith [ht₂_memI.2])⟩
    have hs_lt : s < t₂ := max_lt ht₁_lt_t₂ (by linarith)
    have hdist : dist (⟨s, hsI⟩ : I) ⟨t₂, ht₂_memI⟩ < δ := by
      change |s - t₂| < δ
      rw [abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right t₁ (t₂ - δ / 2)]
    have hnd := hδ hdist
    rw [Real.dist_eq] at hnd
    linarith [(abs_lt.mp hnd).1, hlt_t₂ s hsI (le_max_left _ _) hs_lt]
  have hsegI : ∀ u : I, t₁ + (u : ℝ) * (t₂ - t₁) ∈ I := fun u ↦
    ⟨by nlinarith [ht₁_memI.1, u.2.1, ht₁_lt_t₂], by nlinarith [ht₂_memI.2, u.2.2, ht₁_lt_t₂]⟩
  let α' : I → ℂ := fun u ↦ α ⟨t₁ + (u : ℝ) * (t₂ - t₁), hsegI u⟩
  have hα'_cont : Continuous α' :=
    α.continuous.comp (Continuous.subtype_mk
      (continuous_const.add (continuous_subtype_val.mul continuous_const)) hsegI)
  have hα'_ge1 : ∀ u : I, 1 ≤ ‖α' u‖ := fun u ↦ by
    rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
    · have h0 : (⟨t₁ + (u : ℝ) * (t₂ - t₁), hsegI u⟩ : I) = ⟨t₁, ht₁_memI⟩ :=
        Subtype.ext (by simp [← hu0])
      change 1 ≤ ‖α ⟨t₁ + (u : ℝ) * (t₂ - t₁), hsegI u⟩‖
      rw [h0, ht₁_norm]
    · exact (hgt_t₁ _ (hsegI u) (by nlinarith [ht₁_lt_t₂])).le
  have hα'_ne0 : ∀ u : I, α' u ≠ 0 := fun u h0 ↦ by
    have := hα'_ge1 u; rw [h0, norm_zero] at this; linarith
  have hα'_oo : ∀ u : I, (0 : ℝ) < u → (u : ℝ) < 1 → 1 < ‖α' u‖ ∧ ‖α' u‖ < Real.exp Real.pi :=
    fun u hu0 hu1 ↦
      ⟨hgt_t₁ _ (hsegI u) (by nlinarith [ht₁_lt_t₂]),
       hlt_t₂ _ (hsegI u) (by nlinarith [ht₁_lt_t₂]) (by nlinarith [ht₁_lt_t₂])⟩
  have hγC_mem : ∀ u : I, α' u / (‖α' u‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun u ↦ by
    change α' u / (‖α' u‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hα'_ne0 u))]
  let γC : C(I, Circle) :=
    ⟨fun u ↦ ⟨α' u / (‖α' u‖ : ℂ), hγC_mem u⟩,
     Continuous.subtype_mk (hα'_cont.div (Complex.continuous_ofReal.comp hα'_cont.norm)
       (fun u ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hα'_ne0 u)))) hγC_mem⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (γC 0)
  let θ : C(I, ℝ) := Circle.isCoveringMap_exp.liftPath γC θ₀ hθ₀.symm
  have hθ_lift : ∀ u : I, Circle.exp (θ u) = γC u := fun u ↦
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts γC θ₀ hθ₀.symm) u
  let β : I → ℂ := fun u ↦
    (Real.exp (L * θ u / (2 * Real.pi)) : ℂ) *
      Complex.exp ((Real.log ‖α' u‖ : ℂ) * Complex.I)
  have hβ_cont : Continuous β := by
    have h1 : Continuous (fun u : I ↦ (Real.exp (L * θ u / (2 * Real.pi)) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_const.mul θ.continuous).div_const (2 * Real.pi)))
    have hlog : Continuous (fun u : I ↦ Real.log ‖α' u‖) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (Real.continuousAt_log (norm_ne_zero_iff.mpr (hα'_ne0 u))).comp
          (f := fun v : I ↦ ‖α' v‖) hα'_cont.norm.continuousAt
    have h2 : Continuous (fun u : I ↦ Complex.exp ((Real.log ‖α' u‖ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hlog).mul continuous_const)
    exact h1.mul h2
  have hβ_im : ∀ u : I,
      (β u).im = Real.exp (L * θ u / (2 * Real.pi)) * Real.sin (Real.log ‖α' u‖) :=
    fun u ↦ by
      dsimp only [β]
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hβ0 : β 0 = (Real.exp (L * θ 0 / (2 * Real.pi)) : ℂ) := by
    have hn0 : ‖α' 0‖ = 1 := by
      have : (⟨t₁ + ((0 : I) : ℝ) * (t₂ - t₁), hsegI 0⟩ : I) = ⟨t₁, ht₁_memI⟩ :=
        Subtype.ext (by simp)
      change ‖α ⟨t₁ + ((0 : I) : ℝ) * (t₂ - t₁), hsegI 0⟩‖ = 1
      rw [this, ht₁_norm]
    dsimp only [β]; rw [hn0, Real.log_one]; simp
  have hβ1 : β 1 = (-Real.exp (L * θ 1 / (2 * Real.pi)) : ℂ) := by
    have hn1 : ‖α' 1‖ = Real.exp Real.pi := by
      have : (⟨t₁ + ((1 : I) : ℝ) * (t₂ - t₁), hsegI 1⟩ : I) = ⟨t₂, ht₂_memI⟩ :=
        Subtype.ext (by simp)
      change ‖α ⟨t₁ + ((1 : I) : ℝ) * (t₂ - t₁), hsegI 1⟩‖ = Real.exp Real.pi
      rw [this, ht₂_norm]
    dsimp only [β]; rw [hn1, Real.log_exp, Complex.exp_pi_mul_I]; ring
  have hβ_im_pos : ∀ u : I, (0 : ℝ) < u → (u : ℝ) < 1 → 0 < (β u).im := fun u hu0 hu1 ↦ by
    rw [hβ_im u]
    have ⟨hlo, hhi⟩ := hα'_oo u hu0 hu1
    have hlog0 : 0 < Real.log ‖α' u‖ := Real.log_pos hlo
    have hlogπ : Real.log ‖α' u‖ < Real.pi := by
      rw [← Real.log_exp Real.pi]; exact Real.log_lt_log (by linarith) hhi
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hlog0 hlogπ)
  have hβ_im_nonneg : ∀ u : I, 0 ≤ (β u).im := fun u ↦ by
    rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
    · have : u = 0 := Subtype.ext hu0.symm; rw [this, hβ0, Complex.ofReal_im]
    · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
      · have : u = 1 := Subtype.ext hu1
        rw [this, hβ1, Complex.neg_im, Complex.ofReal_im, neg_zero]
      · exact (hβ_im_pos u hu0 hu1).le
  let C₂ : Set ℍ := UpperHalfPlane.coe ⁻¹' (β '' Set.univ)
  have hC₂_closed : IsClosed C₂ :=
    (isCompact_univ.image hβ_cont).isClosed.preimage UpperHalfPlane.continuous_coe
  have hC₂_eq : C₂ = {z : ℍ | ∃ u : I, (0 : ℝ) < u ∧ (u : ℝ) < 1 ∧ (z : ℂ) = β u} := by
    ext z; simp only [C₂, Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu⟩
      have hu0 : (0 : ℝ) < u := lt_of_le_of_ne u.2.1 fun h0 ↦ by
        have hEq0 : u = 0 := Subtype.ext h0.symm
        have him := congrArg Complex.im hu
        rw [hEq0, hβ0, Complex.ofReal_im] at him
        exact z.im_pos.ne' (by simpa [UpperHalfPlane.coe_im] using him.symm)
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h1 ↦ by
        have hEq1 : u = 1 := Subtype.ext h1
        have him := congrArg Complex.im hu
        rw [hEq1, hβ1] at him
        simp only [Complex.neg_im, Complex.ofReal_im, neg_zero] at him
        exact z.im_pos.ne' (by simpa [UpperHalfPlane.coe_im] using him.symm)
      exact ⟨u, hu0, hu1, hu.symm⟩
    · rintro ⟨u, _, _, hu⟩; exact ⟨u, hu.symm⟩
  have hC₂_conn : IsConnected C₂ := by
    let IooI : Set I := {u : I | (0 : ℝ) < u ∧ (u : ℝ) < 1}
    have hIoo_conn : IsConnected IooI := by
      have himg : IooI = (fun t : ℝ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one t) '' Set.Ioo 0 1 := by
        ext u; simp only [IooI, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioo]
        constructor
        · intro ⟨h0, h1⟩
          exact ⟨(u : ℝ), ⟨h0, h1⟩, Set.projIcc_of_mem zero_le_one u.2⟩
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
          simpa [Set.projIcc_of_mem zero_le_one hmem] using And.intro ht0 ht1
      rw [himg]
      exact (isConnected_Ioo zero_lt_one).image _ continuous_projIcc.continuousOn
    let g : IooI → ℍ := fun u ↦ UpperHalfPlane.mk (β u.1) (hβ_im_pos u.1 u.2.1 u.2.2)
    have hg_cont : Continuous g :=
      continuous_induced_rng.mpr (hβ_cont.comp continuous_subtype_val)
    have hrange : Set.range g = C₂ := by
      ext z; rw [hC₂_eq]; simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨u, hu0, hu1⟩, rfl⟩; exact ⟨u, hu0, hu1, rfl⟩
      · rintro ⟨u, hu0, hu1, hz⟩; exact ⟨⟨u, hu0, hu1⟩, UpperHalfPlane.coe_injective hz.symm⟩
    rw [← hrange]
    let _ : ConnectedSpace IooI := isConnected_iff_connectedSpace.mp hIoo_conn
    exact isConnected_range hg_cont
  have hC₂_disj : Disjoint (Set.range τ) C₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ hz
    rw [hC₂_eq] at hz
    obtain ⟨u, hu0, hu1, hτu⟩ := hz
    have ⟨hlo, hhi⟩ := hα'_oo u hu0 hu1
    have hlog0 : 0 < Real.log ‖α' u‖ := Real.log_pos hlo
    have hlogπ : Real.log ‖α' u‖ < Real.pi := by
      rw [← Real.log_exp Real.pi]; exact Real.log_lt_log (by linarith) hhi
    have hnorm_β : ‖(τ t : ℂ)‖ = Real.exp (L * θ u / (2 * Real.pi)) := by
      rw [hτu]; dsimp only [β]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg_β : Complex.arg (τ t : ℂ) = Real.log ‖α' u‖ := by
      rw [hτu]; dsimp only [β]
      rw [Complex.arg_real_mul _ (Real.exp_pos _), Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hlogπ.le⟩]
    have hΦ_eq : Φ (τ t) = α' u := by
      dsimp only [Φ]
      rw [hnorm_β, harg_β, Real.log_exp, Real.exp_log (by linarith : 0 < ‖α' u‖)]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hangle : 2 * Real.pi * (L * θ u / (2 * Real.pi)) / L = θ u := by
        field_simp [h2pi, hL.ne']
      rw [hangle, hθ_lift u]
      change (‖α' u‖ : ℂ) * (α' u / (‖α' u‖ : ℂ)) = α' u
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hα'_ne0 u)))
    exact hα_nJ ⟨t₁ + (u : ℝ) * (t₂ - t₁), hsegI u⟩ ⟨t, hΦ_eq⟩
  let F : I → ℂ := fun u ↦ (β u - Complex.I) / (β u + Complex.I)
  have hdenom_ne : ∀ u : I, β u + Complex.I ≠ 0 := fun u h0 ↦ by
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
    linarith [hβ_im_nonneg u]
  have hF_cont : Continuous F :=
    (hβ_cont.sub continuous_const).div (hβ_cont.add continuous_const) hdenom_ne
  set x₁ : ℝ := Real.exp (L * θ 0 / (2 * Real.pi))
  set x₂ : ℝ := -Real.exp (L * θ 1 / (2 * Real.pi))
  have hx₁_pos : 0 < x₁ := Real.exp_pos _
  have hx₂_neg : x₂ < 0 := neg_lt_zero.mpr (Real.exp_pos _)
  have hF0 : F 0 = (onePointCayleyEquiv (x₁ : OnePoint ℝ) : ℂ) := by
    dsimp only [F]; rw [hβ0, coe_onePointCayleyEquiv_coe]
  have hF1 : F 1 = (onePointCayleyEquiv (x₂ : OnePoint ℝ) : ℂ) := by
    dsimp only [F]; rw [hβ1, coe_onePointCayleyEquiv_coe]; simp [x₂]
  have hF_oo : ∀ (u : I) (hu0 : (0 : ℝ) < u) (hu1 : (u : ℝ) < 1),
      F u = cayleyEmbed (UpperHalfPlane.mk (β u) (hβ_im_pos u hu0 hu1)) := fun _ _ _ ↦ by
    rw [cayleyEmbed_apply, coe_cayleyBallHomeomorph]
  have hC₂_end : closure (cayleyEmbed '' C₂) ∩ Metric.sphere (0 : ℂ) 1 =
      {(onePointCayleyEquiv (x₁ : OnePoint ℝ) : ℂ),
       (onePointCayleyEquiv (x₂ : OnePoint ℝ) : ℂ)} := by
    have hcl_eq : closure (cayleyEmbed '' C₂) = F '' Set.univ := by
      have himg_sub : cayleyEmbed '' C₂ ⊆ F '' Set.univ := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hC₂_eq] at hz; obtain ⟨u, hu0, hu1, hz⟩ := hz
        refine ⟨u, trivial, ?_⟩
        rw [hF_oo u hu0 hu1]; congr 1; exact UpperHalfPlane.coe_injective hz.symm
      apply subset_antisymm
      · exact closure_minimal himg_sub (isCompact_univ.image hF_cont).isClosed
      · rintro _ ⟨u, _, rfl⟩
        rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
        · have hu0' : u = 0 := Subtype.ext hu0.symm; subst hu0'
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := 0)) ε hε
          set s := min (1 / 2 : ℝ) (δ / 2)
          have hsI : s ∈ I :=
            ⟨le_min (by norm_num) (by linarith), (min_le_left _ _).trans (by norm_num)⟩
          have hs0 : (0 : ℝ) < s := lt_min (by norm_num) (by linarith)
          have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
          refine ⟨F ⟨s, hsI⟩, ?_, by rw [dist_comm]; exact hδ (by
            change |s - 0| < δ; rw [sub_zero, abs_of_pos hs0]
            linarith [min_le_right (1 / 2 : ℝ) (δ / 2)])⟩
          rw [hF_oo ⟨s, hsI⟩ hs0 hs1]
          exact ⟨UpperHalfPlane.mk (β ⟨s, hsI⟩) (hβ_im_pos ⟨s, hsI⟩ hs0 hs1),
            by rw [hC₂_eq]; exact ⟨⟨s, hsI⟩, hs0, hs1, rfl⟩, rfl⟩
        · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
          · have hu1' : u = 1 := Subtype.ext hu1; subst hu1'
            rw [Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := 1)) ε hε
            set s := max (1 / 2 : ℝ) (1 - δ / 2)
            have hsI : s ∈ I := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _),
              max_le (by norm_num) (by linarith)⟩
            have hs0 : (0 : ℝ) < s := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
            have hs1 : s < 1 := max_lt (by norm_num) (by linarith)
            refine ⟨F ⟨s, hsI⟩, ?_, by rw [dist_comm]; exact hδ (by
              change |s - 1| < δ; rw [abs_of_neg (sub_neg.mpr hs1)]
              linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)])⟩
            rw [hF_oo ⟨s, hsI⟩ hs0 hs1]
            exact ⟨UpperHalfPlane.mk (β ⟨s, hsI⟩) (hβ_im_pos ⟨s, hsI⟩ hs0 hs1),
              by rw [hC₂_eq]; exact ⟨⟨s, hsI⟩, hs0, hs1, rfl⟩, rfl⟩
          · exact subset_closure (by
              rw [hF_oo u hu0 hu1]
              exact ⟨UpperHalfPlane.mk (β u) (hβ_im_pos u hu0 hu1),
                by rw [hC₂_eq]; exact ⟨u, hu0, hu1, rfl⟩, rfl⟩)
    rw [hcl_eq]; ext w; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, rfl⟩, hwS⟩
      rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
      · left; rw [show u = 0 from Subtype.ext hu0.symm, hF0]
      · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
        · right; rw [show u = 1 from Subtype.ext hu1, hF1]
        · exfalso
          rw [hF_oo u hu0 hu1] at hwS
          have hlt : ‖cayleyEmbed (UpperHalfPlane.mk (β u) (hβ_im_pos u hu0 hu1))‖ < 1 :=
            mem_ball_zero_iff.mp (cayleyBallHomeomorph _).2
          rw [mem_sphere_zero_iff_norm] at hwS; linarith
    · rintro (rfl | rfl)
      · exact ⟨⟨0, hF0⟩, (onePointCayleyEquiv (x₁ : OnePoint ℝ)).2⟩
      · exact ⟨⟨1, hF1⟩, (onePointCayleyEquiv (x₂ : OnePoint ℝ)).2⟩
  have hlink : EndpointsLink (onePointCayleyEquiv ((0 : ℝ) : OnePoint ℝ))
      (onePointCayleyEquiv (∞ : OnePoint ℝ)) (onePointCayleyEquiv (x₁ : OnePoint ℝ))
      (onePointCayleyEquiv (x₂ : OnePoint ℝ)) :=
    endpointsLink_zero_infty_iff.mpr ⟨x₁, x₂, rfl, rfl, mul_neg_of_pos_of_neg hx₁_pos hx₂_neg⟩
  obtain ⟨z, hzτ, hzC₂⟩ := nonempty_inter_of_endpointsLink_of_isClosed hclosed hC₂_closed
    (isConnected_range τ.continuous) hC₂_conn hlink hend hC₂_end
  exact Set.disjoint_left.mp hC₂_disj hzτ hzC₂

/-- For an injective continuous loop `f : C(Circle, S)` with `γ`-equivariant lift `c : C(ℝ, ℍ)`
(`γ ≠ 1`), any deck translate `δ • Set.range c` meeting `Set.range c` satisfies `δ ∈ zpowers γ`. -/
theorem mem_zpowers_of_smul_range_inter_nonempty {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg}
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) {δ : hyperbolicSurfaceGroup g hg}
    (hinter : (δ • Set.range c ∩ Set.range c).Nonempty) :
    (δ : PSL(2, ℝ)) ∈ Subgroup.zpowers (γ : PSL(2, ℝ)) := by
  obtain ⟨w, ⟨_, ⟨t₁, rfl⟩, hδ⟩, ⟨t₂, ht₂⟩⟩ := hinter
  have hδ' : δ • c t₁ = w := hδ
  have hfeq : f (Circle.exp (2 * Real.pi * t₁)) = f (Circle.exp (2 * Real.pi * t₂)) := by
    rw [← hproj t₁, ← hproj t₂, ← hyperbolicSurfaceProj_smul g hg δ (c t₁), hδ', ht₂]
  obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp (hf_inj hfeq)
  have hcm : c t₁ = (γ ^ m) • c t₂ := by rw [hm]; exact eq_zpow_smul_of_add_one hper m t₂
  have hfix : (δ * γ ^ m) • c t₂ = c t₂ := by rw [mul_smul, ← hcm, hδ', ht₂]
  have h1 : δ * γ ^ m = 1 :=
    (Subgroup.eq_bot_iff_forall _).mp (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c t₂)) _ hfix
  have hδeq : δ = γ ^ (-m) := by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1
  exact Subgroup.mem_zpowers_iff.mpr ⟨-m, by rw [hδeq]; simp⟩

/-- **Primitivity of simple closed curves**: any injective non-null-homotopic loop
`f : C(Circle, HyperbolicSurface g hg)` lifts to a **primitive** deck element
(`IsPrimitiveHyp g hg γ`). -/
theorem isPrimitiveHyp_of_injective_circleMap {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    IsPrimitiveHyp g hg (γ : PSL(2, ℝ)) := by
  obtain ⟨⟨γ₀, k⟩, ⟨hγ₀prim, hk1, hγ₀k⟩, _⟩ := exists_unique_primitive_pow_eq hg γ.2 hne
  by_cases hk : k = 1
  · subst hk; rw [pow_one] at hγ₀k; rwa [← hγ₀k]
  exfalso
  have hk2 : 2 ≤ k := by omega
  have hγ₀_mem : γ₀ ∈ hyperbolicSurfaceGroup g hg := hγ₀prim.1
  have hγ₀_ne : γ₀ ≠ 1 := hγ₀prim.2.1
  set h := hyperbolicAxisFrame g hg γ₀ hγ₀_mem hγ₀_ne
  set ℓ₀ := hyperbolicTranslationLength g hg γ₀ hγ₀_mem hγ₀_ne
  have hℓ₀ : 0 < ℓ₀ := hyperbolicTranslationLength_pos g hg γ₀ hγ₀_mem hγ₀_ne
  set L : ℝ := (k : ℝ) * ℓ₀
  have hL : 0 < L := mul_pos (by exact_mod_cast (by omega : 0 < k)) hℓ₀
  have hconj_scale : ∀ (n : ℤ) (z : ℍ),
      (((h⁻¹ * (γ₀ ^ n) * h) • z : ℍ) : ℂ) = Real.exp ((n : ℝ) * ℓ₀) * (z : ℂ) := fun n z ↦
    coe_conj_zpow_smul_hyperbolicAxisFrame hg hγ₀_mem hγ₀_ne n z
  let τ : C(ℝ, ℍ) := ⟨fun t ↦ h⁻¹ • c t, (continuous_const_smul h⁻¹).comp c.continuous⟩
  have hτ_scale : ∀ t : ℝ, (τ (t + 1) : ℂ) = Real.exp L * (τ t : ℂ) := fun t ↦ by
    have h1 : τ (t + 1) = (h⁻¹ * (γ₀ ^ (k : ℤ)) * h) • τ t := by
      dsimp only [τ, ContinuousMap.coe_mk]
      rw [hper t, Subgroup.smul_def, ← hγ₀k, zpow_natCast, mul_smul, mul_smul, smul_inv_smul]
    rw [h1, hconj_scale (k : ℤ) (τ t)]; simp [L]
  have hτ_inj : Function.Injective τ := fun t₁ t₂ h12 ↦ by
    have hc12 : c t₁ = c t₂ := (MulAction.injective h⁻¹) h12
    have hfeq : f (Circle.exp (2 * Real.pi * t₁)) = f (Circle.exp (2 * Real.pi * t₂)) := by
      rw [← hproj t₁, ← hproj t₂, hc12]
    obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp (hf_inj hfeq)
    have hfix : (γ ^ m) • c t₂ = c t₂ := by
      rw [← eq_zpow_smul_of_add_one hper m t₂, ← hm, hc12]
    have hm0 : m = 0 := by
      by_contra hmn
      have h1 : γ ^ m = 1 :=
        (Subgroup.eq_bot_iff_forall _).mp (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c t₂)) _
          hfix
      exact zpow_ne_one_of_mem_hyperbolicSurfaceGroup hg γ.2 hne hmn (congrArg Subtype.val h1)
    rw [hm, hm0, Int.cast_zero, add_zero]
  have hτ_closed : IsClosed (Set.range τ) := by
    have heq : Set.range τ = (Homeomorph.smul h⁻¹) '' Set.range c := by
      ext z
      simp only [Set.mem_range, Set.mem_image, Homeomorph.smul_apply, τ, ContinuousMap.coe_mk]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨c t, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩
    rw [heq]
    exact (Homeomorph.smul h⁻¹).isClosed_image.mpr (isClosed_range_of_equivariant hg hne hper)
  have hτ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, dist (τ t) (geodesicLine 1 (t * L)) ≤ M := by
    let d : ℝ → ℝ := fun t ↦ dist (τ t) (geodesicLine 1 (t * L))
    have hd_cont : Continuous d :=
      τ.continuous.dist
        ((isometry_geodesicLine 1).continuous.comp (continuous_id.mul continuous_const))
    obtain ⟨u₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      hd_cont.continuousOn
    refine ⟨max 0 (d u₀), le_max_left _ _, fun t ↦ ?_⟩
    set n : ℤ := ⌊t⌋; set u : ℝ := t - (n : ℝ)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have hdt : d t = d u := by
      dsimp only [d]
      have hτn : τ t = (h⁻¹ * γ₀ ^ (n * (k : ℤ)) * h) • τ u := by
        have ht : t = u + (n : ℝ) := by dsimp [u]; ring
        dsimp only [τ, ContinuousMap.coe_mk]
        rw [ht, eq_zpow_smul_of_add_one hper n u, Subgroup.smul_def, Subgroup.coe_zpow, ← hγ₀k,
          ← zpow_natCast, ← zpow_mul, mul_comm (k : ℤ) n, mul_smul, mul_smul, smul_inv_smul]
      have hgn : geodesicLine 1 (t * L) =
          (h⁻¹ * γ₀ ^ (n * (k : ℤ)) * h) • geodesicLine 1 (u * L) := by
        apply UpperHalfPlane.coe_injective
        rw [hconj_scale (n * (k : ℤ)), geodesicLine_one_apply, geodesicLine_one_apply,
          UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk]
        apply Complex.ext
        · simp only [Complex.re_ofReal_mul, mul_zero]
        · have hexp : t * L = ((n * (k : ℤ) : ℤ) : ℝ) * ℓ₀ + u * L := by
            dsimp [u, L]; push_cast; ring
          simp only [Complex.im_ofReal_mul, hexp, Real.exp_add]
      rw [hτn, hgn, dist_smul]
    exact (hdt.trans_le (hmax hu)).trans (le_max_right 0 (d u₀))
  have hτ_end : closure (cayleyEmbed '' Set.range τ) ∩ Metric.sphere (0 : ℂ) 1 =
      {(onePointCayleyEquiv ((0 : ℝ) : OnePoint ℝ) : ℂ),
       (onePointCayleyEquiv (∞ : OnePoint ℝ) : ℂ)} := by
    obtain ⟨M, hM0, hM⟩ := hτ_bdd
    have hM' : ∀ R : ℝ, dist (τ (R / L)) (geodesicLine 1 R) ≤ M := fun R ↦ by
      simpa [div_mul_cancel₀ R hL.ne'] using hM (R / L)
    have hcl : closure (cayleyEmbed '' Set.range τ) ∩ Metric.sphere (0 : ℂ) 1 =
        {(onePointCayleyEquiv ((1 : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
         (onePointCayleyEquiv ((1 : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) : ℂ)} :=
      closure_cayleyEmbed_inter_sphere_of_bounded_dist hM0
        (fun _ ⟨t, ht⟩ ↦ ⟨t * L, ht ▸ hM t⟩)
        (fun R ↦ ⟨τ (R / L), ⟨R / L, rfl⟩, R, le_rfl, hM' R⟩)
        (fun R ↦ ⟨τ (R / L), ⟨R / L, rfl⟩, R, le_rfl, hM' R⟩)
    simpa only [one_smul] using hcl
  let Φ : ℍ → ℂ := fun z ↦
    (Real.exp (Complex.arg (z : ℂ)) : ℂ) *
      (Circle.exp (2 * Real.pi * Real.log ‖(z : ℂ)‖ / L) : ℂ)
  have hΦ_cont : Continuous Φ := by
    have harg_cont : Continuous (fun z : ℍ ↦ Complex.arg (z : ℂ)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (Complex.continuousAt_arg (Or.inr z.im_pos.ne')).comp
          UpperHalfPlane.continuous_coe.continuousAt
    have hlog_cont : Continuous (fun z : ℍ ↦ Real.log ‖(z : ℂ)‖) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (Real.continuousAt_log (norm_ne_zero_iff.mpr z.ne_zero)).comp
          (f := fun w : ℍ ↦ ‖(w : ℂ)‖) UpperHalfPlane.continuous_coe.norm.continuousAt
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp harg_cont)).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp
        ((continuous_const.mul hlog_cont).div_const L)))
  have hΦ_eq_imp : ∀ {z₁ z₂ : ℍ}, Φ z₁ = Φ z₂ →
      ∃ m : ℤ, (z₁ : ℂ) = Real.exp ((m : ℝ) * L) * (z₂ : ℂ) := by
    intro z₁ z₂ heq
    have hnorm_Φ : ∀ z : ℍ, ‖Φ z‖ = Real.exp (Complex.arg (z : ℂ)) := fun z ↦ by
      dsimp only [Φ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Circle.norm_coe, mul_one]
    have harg : Complex.arg (z₁ : ℂ) = Complex.arg (z₂ : ℂ) :=
      Real.exp_injective (by rw [← hnorm_Φ z₁, ← hnorm_Φ z₂, heq])
    have hexp_eq : Circle.exp (2 * Real.pi * Real.log ‖(z₁ : ℂ)‖ / L) =
        Circle.exp (2 * Real.pi * Real.log ‖(z₂ : ℂ)‖ / L) := by
      apply Subtype.ext
      have h2 := heq; dsimp only [Φ] at h2; rw [harg] at h2
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) h2
    have hexp2 : Circle.exp (2 * Real.pi * (Real.log ‖(z₁ : ℂ)‖ / L)) =
        Circle.exp (2 * Real.pi * (Real.log ‖(z₂ : ℂ)‖ / L)) := by
      simpa [mul_div_assoc] using hexp_eq
    obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp hexp2
    have hlog_eq : Real.log ‖(z₁ : ℂ)‖ = Real.log ‖(z₂ : ℂ)‖ + (m : ℝ) * L := by
      have := congrArg (· * L) hm; field_simp [hL.ne'] at this; linarith
    have hnorm_eq : ‖(z₁ : ℂ)‖ = Real.exp ((m : ℝ) * L) * ‖(z₂ : ℂ)‖ := by
      rw [← Real.exp_log (norm_pos_iff.mpr z₁.ne_zero), hlog_eq, Real.exp_add,
        Real.exp_log (norm_pos_iff.mpr z₂.ne_zero), mul_comm]
    refine ⟨m, ?_⟩
    rw [← Complex.norm_mul_exp_arg_mul_I (z₁ : ℂ), ← Complex.norm_mul_exp_arg_mul_I (z₂ : ℂ),
      hnorm_eq, harg, Complex.ofReal_mul, mul_assoc]
  have hΦ_per : ∀ t : ℝ, Φ (τ (t + 1)) = Φ (τ t) := fun t ↦ by
    dsimp only [Φ]
    rw [hτ_scale t, Complex.arg_real_mul _ (Real.exp_pos L), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos L).le,
      Real.log_mul (Real.exp_ne_zero L) (norm_ne_zero_iff.mpr (τ t).ne_zero), Real.log_exp]
    congr 2
    have h1 : 2 * Real.pi * (L + Real.log ‖(τ t : ℂ)‖) / L =
        2 * Real.pi * Real.log ‖(τ t : ℂ)‖ / L + 2 * Real.pi := by
      field_simp [hL.ne']; ring
    rw [h1, Circle.exp_add, Circle.exp_two_pi, mul_one]
  let ψ : C(Circle, ℂ) := descendPeriodicCircle (Φ ∘ τ) (hΦ_cont.comp τ.continuous) hΦ_per
  have hψ_inj : Function.Injective ψ := by
    intro u₁ u₂ hu
    obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective u₁
    obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective u₂
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    set t₁ := θ₁ / (2 * Real.pi); set t₂ := θ₂ / (2 * Real.pi)
    have hθ₁ : θ₁ = 2 * Real.pi * t₁ := by dsimp [t₁]; field_simp [h2pi]
    have hθ₂ : θ₂ = 2 * Real.pi * t₂ := by dsimp [t₂]; field_simp [h2pi]
    rw [hθ₁, hθ₂, descendPeriodicCircle_apply_exp, descendPeriodicCircle_apply_exp] at hu
    obtain ⟨m, hm⟩ := hΦ_eq_imp hu
    have hτ_eq : τ t₁ = τ (t₂ + m) := by
      apply UpperHalfPlane.coe_injective; rw [hm]
      have h1 : τ (t₂ + m) = (h⁻¹ * γ₀ ^ (m * (k : ℤ)) * h) • τ t₂ := by
        dsimp only [τ, ContinuousMap.coe_mk]
        rw [eq_zpow_smul_of_add_one hper m t₂, Subgroup.smul_def, Subgroup.coe_zpow, ← hγ₀k,
          ← zpow_natCast, ← zpow_mul, mul_comm (k : ℤ) m, mul_smul, mul_smul, smul_inv_smul]
      rw [h1, hconj_scale (m * (k : ℤ))]
      congr 2; dsimp [L]; push_cast; ring
    have ht : t₁ = t₂ + m := hτ_inj hτ_eq
    rw [hθ₁, hθ₂, circleExp2Pi_eq_iff]; exact ⟨m, ht⟩
  set J : Set ℂ := Set.range (Φ ∘ τ)
  have hJ_eq_ψ : J = Set.range ψ := by
    ext w; constructor
    · rintro ⟨t, rfl⟩; exact ⟨Circle.exp (2 * Real.pi * t), descendPeriodicCircle_apply_exp _ _ _ t⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [h2pi],
        descendPeriodicCircle_apply_exp]
      exact ⟨θ / (2 * Real.pi), rfl⟩
  have hJ_jordan : TauCeti.IsJordanCurve J := by
    rw [hJ_eq_ψ, TauCeti.isJordanCurve_iff]
    let e : Circle ≃ Set.range ψ := Equiv.ofInjective ψ hψ_inj
    have hcont : Continuous e := ψ.continuous.subtype_mk (fun u ↦ Set.mem_range_self u)
    exact ⟨hcont.homeoOfEquivCompactToT2.symm⟩
  have h0_mem : (0 : ℂ) ∈ TauCeti.filledHull J :=
    zero_mem_filledHull_polar_wrap hL hτ_scale hτ_closed hτ_end
  have h0_notJ : (0 : ℂ) ∉ J := by
    rintro ⟨t, ht⟩
    have hnorm : ‖Φ (τ t)‖ = Real.exp (Complex.arg (τ t : ℂ)) := by
      dsimp only [Φ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Circle.norm_coe, mul_one]
    have hpos : 0 < ‖Φ (τ t)‖ := hnorm ▸ Real.exp_pos _
    rw [Function.comp_apply] at ht; rw [ht, norm_zero] at hpos; exact lt_irrefl 0 hpos
  let ζ : Circle := Circle.exp (2 * Real.pi / (k : ℝ))
  have hζk : ζ ^ k = 1 := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hk0, Circle.exp_two_pi]
  let R : ℂ → ℂ := fun w ↦ (ζ : ℂ) * w
  have hR_Φ : ∀ z : ℍ, R (Φ z) = Φ ((h⁻¹ * γ₀ * h) • z) := fun z ↦ by
    have hsc := hconj_scale 1 z
    simp only [zpow_one, Int.cast_one, one_mul] at hsc
    dsimp only [R, Φ, ζ]
    rw [hsc, Complex.arg_real_mul _ (Real.exp_pos _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr z.ne_zero), Real.log_exp]
    rw [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add]
    congr 1; apply congrArg Subtype.val; apply congrArg Circle.exp
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    dsimp [L]; field_simp [hℓ₀.ne', hk0]
  have hRJ_disj : Disjoint (R '' J) J := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨t₁, rfl⟩, rfl⟩ ⟨t₂, ht₂⟩
    simp only [Function.comp_apply] at ht₂
    rw [hR_Φ] at ht₂
    obtain ⟨m, hm⟩ := hΦ_eq_imp ht₂.symm
    have hγ₀_smul : ((⟨γ₀, hγ₀_mem⟩ : hyperbolicSurfaceGroup g hg) ^ (1 - m * (k : ℤ))) • c t₁ =
        c t₂ := by
      have h1 : (h⁻¹ * γ₀ ^ (1 - m * (k : ℤ)) * h) • τ t₁ = τ t₂ := by
        apply UpperHalfPlane.coe_injective
        rw [hconj_scale (1 - m * (k : ℤ))]
        have hsc := hconj_scale 1 (τ t₁)
        simp only [zpow_one, Int.cast_one, one_mul] at hsc
        rw [hsc] at hm
        have hexp : Real.exp (((1 - m * (k : ℤ) : ℤ) : ℝ) * ℓ₀) * Real.exp ((m : ℝ) * L) =
            Real.exp ℓ₀ := by
          rw [← Real.exp_add]; congr 1; dsimp [L]; push_cast; ring
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero ((m : ℝ) * L)))
        rw [← mul_assoc, mul_comm (Real.exp ((m : ℝ) * L) : ℂ), ← Complex.ofReal_mul, hexp, hm]
      have h2 := congrArg (h • ·) h1
      dsimp only [τ, ContinuousMap.coe_mk] at h2
      rw [← mul_smul, ← mul_smul, smul_inv_smul] at h2
      have hgrp : h * (h⁻¹ * γ₀ ^ (1 - m * (k : ℤ)) * h) * h⁻¹ = γ₀ ^ (1 - m * (k : ℤ)) := by
        group
      rw [hgrp] at h2
      simpa [Subgroup.smul_def, Subgroup.coe_zpow] using h2
    have hmem_zp := mem_zpowers_of_smul_range_inter_nonempty hg hf_inj hproj hper
      (δ := (⟨γ₀, hγ₀_mem⟩ : hyperbolicSurfaceGroup g hg) ^ (1 - m * (k : ℤ)))
      ⟨c t₂, ⟨c t₁, ⟨t₁, rfl⟩, hγ₀_smul⟩, ⟨t₂, rfl⟩⟩
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp hmem_zp
    have hpow_eq : γ₀ ^ (q * (k : ℤ) - (1 - m * (k : ℤ))) = 1 := by
      rw [zpow_sub, mul_comm q (k : ℤ), zpow_mul, zpow_natCast, hγ₀k]
      have hq' : (γ : PSL(2, ℝ)) ^ q = γ₀ ^ (1 - m * (k : ℤ)) := by
        simpa [Subgroup.coe_zpow] using hq
      rw [hq', mul_inv_cancel]
    have hexp0 : q * (k : ℤ) - (1 - m * (k : ℤ)) = 0 := by
      by_contra hne0
      exact zpow_ne_one_of_mem_hyperbolicSurfaceGroup hg hγ₀_mem hγ₀_ne hne0 hpow_eq
    have hdiv : (k : ℤ) ∣ 1 := ⟨q + m, by linarith⟩
    have hkle1 : k ≤ 1 := Int.le_of_dvd zero_lt_one hdiv |> fun h ↦ by omega
    omega
  have hRJ_conn : IsConnected (R '' J) := by
    obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hJ_jordan
    have hJc : IsConnected J := by
      have hrg : J = Set.range (fun z : Circle ↦ (e.symm z : ℂ)) := by
        ext x; exact ⟨fun hx ↦ ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩,
          fun ⟨z, hz⟩ ↦ hz ▸ (e.symm z).2⟩
      rw [hrg]; exact isConnected_range (continuous_subtype_val.comp e.symm.continuous)
    exact hJc.image R (continuous_const.mul continuous_id).continuousOn
  obtain ⟨w₀, hw₀⟩ := hRJ_conn.nonempty
  have hw₀J : w₀ ∉ J := Set.disjoint_left.mp hRJ_disj hw₀
  have hRJ_sub_cc : R '' J ⊆ connectedComponentIn Jᶜ w₀ :=
    hRJ_conn.isPreconnected.subset_connectedComponentIn hw₀ (Set.disjoint_left.mp hRJ_disj)
  rcases hJ_jordan.connectedComponentIn_eq_filledHull_sdiff_or_compl hw₀J with hcase | hcase
  · exact not_rotation_image_subset_filledHull_sdiff (by omega : 1 ≤ k) hζk hJ_jordan
      (hcase ▸ hRJ_sub_cc)
  · have hRJ_out : R '' J ⊆ (TauCeti.filledHull J)ᶜ := hcase ▸ hRJ_sub_cc
    have hfh_disj : Disjoint (TauCeti.filledHull J) (R '' J) :=
      Set.disjoint_right.mpr fun _ hw ↦ hRJ_out hw
    have hfh_conn : IsConnected (TauCeti.filledHull J) := by
      rw [← hJ_jordan.closure_filledHull_sdiff]
      exact hJ_jordan.isConnected_filledHull_sdiff.closure
    have hRJ_jordan : TauCeti.IsJordanCurve (R '' J) := by
      obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hJ_jordan
      let hR : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (ζ : ℂ) (Circle.coe_ne_zero ζ)
      rw [TauCeti.isJordanCurve_iff]
      exact ⟨(hR.image J).symm.trans e⟩
    have h0_in_RJ : (0 : ℂ) ∈ TauCeti.filledHull (R '' J) \ (R '' J) := by
      rw [← filledHull_mul_circle ζ J]
      refine ⟨⟨0, h0_mem, by simp⟩, fun ⟨w, hwJ, hw0⟩ ↦ ?_⟩
      have hw0' : w = 0 := (mul_eq_zero.mp hw0).resolve_left (Circle.coe_ne_zero ζ)
      exact h0_notJ (hw0' ▸ hwJ)
    have hfh_sub_cc : TauCeti.filledHull J ⊆ connectedComponentIn (R '' J)ᶜ (0 : ℂ) :=
      hfh_conn.isPreconnected.subset_connectedComponentIn h0_mem
        (Set.disjoint_left.mp hfh_disj)
    have hcc0 : connectedComponentIn (R '' J)ᶜ (0 : ℂ) =
        TauCeti.filledHull (R '' J) \ (R '' J) :=
      (hRJ_jordan.filledHull_sdiff_eq_connectedComponentIn h0_in_RJ).symm
    have hJ_in_RJ : J ⊆ TauCeti.filledHull (R '' J) \ (R '' J) :=
      TauCeti.subset_filledHull.trans (hcc0 ▸ hfh_sub_cc)
    have hRinv_sub : ((fun w : ℂ ↦ ((ζ⁻¹ : Circle) : ℂ) * w) '' J) ⊆ TauCeti.filledHull J \ J := by
      rintro _ ⟨w, hwJ, rfl⟩
      have hw' := hJ_in_RJ hwJ
      rw [← filledHull_mul_circle ζ J] at hw'
      obtain ⟨⟨u, hu_fh, hu_eq⟩, hw_notRJ⟩ := hw'
      have heq : ((ζ⁻¹ : Circle) : ℂ) * w = u := by
        rw [← hu_eq, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
      change ((ζ⁻¹ : Circle) : ℂ) * w ∈ TauCeti.filledHull J \ J
      rw [heq]
      exact ⟨hu_fh, fun huJ ↦ hw_notRJ ⟨u, huJ, hu_eq⟩⟩
    exact not_rotation_image_subset_filledHull_sdiff (by omega : 1 ≤ k)
      (by rw [inv_pow, hζk, inv_one]) hJ_jordan hRinv_sub

end Primitivity

end TopologicalSpace
