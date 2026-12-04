module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralSemiconj

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Order.Zorn

/-!
# Dense Linear Leaves, Recurrence, and Dense Stable/Unstable Manifolds

This module proves that the stable and unstable eigenspaces `Fs, Fu` of a Euclidean hyperbolic
integer matrix project densely onto `𝕋^n`, develops `ω`-limit recurrence via Zorn's lemma, and
shows that the distinguished fixed point `p₀ ∈ Fix(g)` over `0` of the finite-cover iterate `g`
has dense stable and unstable manifolds `W^s(g, p₀)` and `W^u(g, p₀)`.

## Main declarations

- `Dynamics.dense_euclideanTorusMk_image_Fu`, `Dynamics.dense_euclideanTorusMk_image_Fs`:
  density of the projections of `Fu` and `Fs` in `𝕋^n`.
- `Dynamics.unstableSet_subset_closure_periodicPts_of_subset_closure_stableSet`:
  periodic-shadowing splicing showing `W^u(g, p₀) ⊆ closure (Per(g))`.
- `Dynamics.exists_toralSemiconj_periodic_and_dense_leaves`: full semiconjugacy package on the
  finite-cover iterate `g` with periodic injectivity and dense stable/unstable manifolds at `p₀`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set TauCeti Topology


section DenseLeaves

variable {n : ℕ}

/-- For a Euclidean hyperbolic matrix `C`, the unstable subspace `Fu` projects densely
onto `𝕋^n`. -/
theorem dense_euclideanTorusMk_image_Fu
    {C : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C_hyp lam : ℝ}
    (hC : IsEuclideanHyperbolicMatrixWith C Fs Fu C_hyp lam) :
    Dense (euclideanTorusMk n '' (Fu : Set (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨hdet, _, hlam0, hlam1, hcompl, _, _, _, _, hconFs, _⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp hC
  let S : AddSubgroup E := Fu.toAddSubgroup ⊔ euclideanIntLattice n
  let H : Set E := closure (S : Set E)
  have hH_closed : IsClosed H := isClosed_closure
  have hH_zero : (0 : E) ∈ H := subset_closure S.zero_mem
  have hH_add : ∀ {a b : E}, a ∈ H → b ∈ H → a + b ∈ H := fun {a b} ha hb ↦ by
    rw [Metric.mem_closure_iff] at ha hb ⊢
    intro ε hε
    obtain ⟨a', ha', hda⟩ := ha (ε / 2) (half_pos hε)
    obtain ⟨b', hb', hdb⟩ := hb (ε / 2) (half_pos hε)
    refine ⟨a' + b', S.add_mem ha' hb', ?_⟩
    calc dist (a + b) (a' + b') ≤ dist a a' + dist b b' := dist_add_add_le _ _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hda hdb
      _ = ε := add_halves ε
  have hH_neg : ∀ {a : E}, a ∈ H → -a ∈ H := fun {a} ha ↦ by
    rw [Metric.mem_closure_iff] at ha ⊢
    intro ε hε
    obtain ⟨a', ha', hda⟩ := ha ε hε
    exact ⟨-a', S.neg_mem ha', by simpa using hda⟩
  have hH_sub : ∀ {a b : E}, a ∈ H → b ∈ H → a - b ∈ H := fun ha hb ↦ by
    rw [sub_eq_add_neg]; exact hH_add ha (hH_neg hb)
  have hH_zsmul : ∀ (m : ℤ) {a : E}, a ∈ H → m • a ∈ H := fun m {a} ha ↦ by
    have hnat : ∀ k : ℕ, k • a ∈ H := fun k ↦ by
      induction k with
      | zero => simpa using hH_zero
      | succ k ih => rw [add_nsmul, one_nsmul]; exact hH_add ih ha
    cases m with
    | ofNat k => simpa [Int.ofNat_eq_natCast] using hnat k
    | negSucc k =>
      rw [negSucc_zsmul]
      exact hH_neg (hnat (k + 1))
  have hLC_S : ∀ x ∈ S, euclideanMatrixCLM C x ∈ S := fun x hx ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [map_add]
    exact S.add_mem
      (AddSubgroup.mem_sup_left (by
        have h1 := map_A_pow_Fu_mem hC 1 hu
        change _ ∈ Fu
        simpa only [pow_one] using h1))
      (AddSubgroup.mem_sup_right (euclideanMatrixCLM_mem_euclideanIntLattice C hv))
  have hLC_inv_S : ∀ x ∈ S, euclideanMatrixCLM (unimodularInvMatrix C) x ∈ S := fun x hx ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [map_add]
    exact S.add_mem
      (AddSubgroup.mem_sup_left (by
        have h1 := map_pow_Fu_mem hC 1 hu
        change _ ∈ Fu
        simpa only [pow_one] using h1))
      (AddSubgroup.mem_sup_right
        (euclideanMatrixCLM_mem_euclideanIntLattice (unimodularInvMatrix C) hv))
  have hLC_H : ∀ {x : E}, x ∈ H → euclideanMatrixCLM C x ∈ H := fun {x} hx ↦
    closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hLC_S z hz)
      (image_closure_subset_closure_image (euclideanMatrixCLM C).continuous ⟨x, hx, rfl⟩)
  have hLC_inv_H : ∀ {x : E}, x ∈ H → euclideanMatrixCLM (unimodularInvMatrix C) x ∈ H :=
    fun {x} hx ↦
      closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hLC_inv_S z hz)
        (image_closure_subset_closure_image
          (euclideanMatrixCLM (unimodularInvMatrix C)).continuous ⟨x, hx, rfl⟩)
  let V : Submodule ℝ E :=
    { carrier := {v : E | ∀ t : ℝ, t • v ∈ H}
      zero_mem' := fun t ↦ by rw [smul_zero]; exact hH_zero
      add_mem' := fun ha hb t ↦ by rw [smul_add]; exact hH_add (ha t) (hb t)
      smul_mem' := fun r _ ha t ↦ by rw [smul_smul]; exact ha (t * r) }
  have hFu_le_V : Fu ≤ V := fun u hu t ↦
    subset_closure (AddSubgroup.mem_sup_left (Fu.smul_mem t hu))
  have hLC_V_iff : ∀ v : E, euclideanMatrixCLM C v ∈ V ↔ v ∈ V := fun v ↦ by
    constructor
    · intro hv t
      have h1 := hLC_inv_H (hv t)
      rw [← map_smul, ← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
        unimodularInvMatrix_mul_of_abs_det_eq_one hdet, euclideanMatrixCLM_one,
        ContinuousLinearMap.id_apply] at h1
      exact h1
    · intro hv t
      rw [← map_smul]
      exact hLC_H (hv t)
  have hLC_pow_V_iff : ∀ (m : ℕ) (v : E), euclideanMatrixCLM (C ^ m) v ∈ V ↔ v ∈ V := fun m v ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply, hLC_V_iff, ih]
  -- Orthogonal projection onto `Vᗮ`: points of `H \ V` stay uniformly bounded away from `V`.
  have hgap : ∃ δ > 0, ∀ h ∈ H, h ∉ V → δ ≤ ‖Vᗮ.starProjection h‖ := by
    by_contra hnot
    push Not at hnot
    have hseq : ∀ k : ℕ, ∃ h ∈ H, h ∉ V ∧ ‖Vᗮ.starProjection h‖ < 1 / ((k : ℝ) + 1) :=
      fun k ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
    choose h hh_H hh_nV hh_norm using hseq
    let w : ℕ → E := fun k ↦ Vᗮ.starProjection (h k)
    have hw_H : ∀ k, w k ∈ H := fun k ↦ by
      have hv : V.starProjection (h k) ∈ H := by
        have hmem : V.starProjection (h k) ∈ V := Submodule.starProjection_apply_mem V (h k)
        simpa using hmem 1
      have hsub : w k = h k - V.starProjection (h k) := by
        have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := V) (h k)
        exact eq_sub_of_add_eq' hsum
      rw [hsub]
      exact hH_sub (hh_H k) hv
    have hw_ne : ∀ k, w k ≠ 0 := fun k h0 ↦ by
      have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := V) (h k)
      change V.starProjection (h k) + w k = h k at hsum
      rw [h0, add_zero] at hsum
      exact hh_nV k (hsum ▸ Submodule.starProjection_apply_mem V (h k))
    have hw_pos : ∀ k, 0 < ‖w k‖ := fun k ↦ norm_pos_iff.mpr (hw_ne k)
    let e : ℕ → E := fun k ↦ (‖w k‖)⁻¹ • w k
    have he_sphere : ∀ k, e k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (hw_pos k).ne']
    have he_orth : ∀ k, e k ∈ Vᗮ := fun k ↦
      Vᗮ.smul_mem _ (Submodule.starProjection_apply_mem Vᗮ (h k))
    obtain ⟨u, hu_sph, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : E) 1).tendsto_subseq he_sphere
    have hu_orth : u ∈ Vᗮ :=
      (Submodule.isClosed_of_finiteDimensional Vᗮ).mem_of_tendsto hφ_lim
        (Eventually.of_forall fun j ↦ he_orth (φ j))
    have hu_V : u ∈ V := fun t ↦ by
      let m : ℕ → ℤ := fun j ↦ ⌊t / ‖w (φ j)‖⌋
      have hm_H : ∀ j, (m j) • w (φ j) ∈ H := fun j ↦ hH_zsmul (m j) (hw_H (φ j))
      have hm_lim : Tendsto (fun j ↦ (m j) • w (φ j)) atTop (𝓝 (t • u)) := by
        have hte : Tendsto (fun j ↦ t • e (φ j)) atTop (𝓝 (t • u)) := hφ_lim.const_smul t
        rw [Metric.tendsto_atTop] at hte ⊢
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := hte (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
        refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
        have h1 : dist (t • e (φ j)) (t • u) < ε / 2 := hN₁ j (le_trans (le_max_left _ _) hj)
        have h2 : dist ((m j) • w (φ j)) (t • e (φ j)) < ε / 2 := by
          have hmw : (m j) • w (φ j) = ((m j : ℝ) * ‖w (φ j)‖) • e (φ j) := by
            rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_assoc,
              mul_inv_cancel₀ (hw_pos (φ j)).ne', mul_one]
          rw [hmw, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
          have he1 : ‖e (φ j)‖ = 1 := by
            have := Metric.mem_sphere.mp (he_sphere (φ j))
            rwa [dist_zero_right] at this
          rw [he1, mul_one]
          have habs : |(m j : ℝ) * ‖w (φ j)‖ - t| ≤ ‖w (φ j)‖ := by
            have hfl1 : (m j : ℝ) ≤ t / ‖w (φ j)‖ := Int.floor_le _
            have hfl2 : t / ‖w (φ j)‖ < (m j : ℝ) + 1 := Int.lt_floor_add_one _
            have hpos := hw_pos (φ j)
            have hmul1 : (m j : ℝ) * ‖w (φ j)‖ ≤ t := (le_div_iff₀ hpos).mp hfl1
            have hmul2 : t < ((m j : ℝ) + 1) * ‖w (φ j)‖ := (div_lt_iff₀ hpos).mp hfl2
            rw [abs_le]
            constructor <;> linarith
          have hj_ge : N₂ ≤ φ j := le_trans (le_trans (le_max_right N₁ N₂) hj) (hφ_mono.id_le j)
          have hlt_inv : 1 / ((φ j : ℝ) + 1) < ε / 2 := by
            have hN2_lt : (2 / ε) < (φ j : ℝ) + 1 := by
              have hcast : (N₂ : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hj_ge
              linarith
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (φ j : ℝ) + 1)]
            have hmul := mul_lt_mul_of_pos_left hN2_lt (half_pos hε)
            have hsimp : ε / 2 * (2 / ε) = 1 := by field_simp [hε.ne']
            linarith
          exact lt_of_le_of_lt habs ((hh_norm (φ j)).trans hlt_inv)
        calc dist ((m j) • w (φ j)) (t • u)
            ≤ dist ((m j) • w (φ j)) (t • e (φ j)) + dist (t • e (φ j)) (t • u) :=
              dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add h2 h1
          _ = ε := add_halves ε
      exact hH_closed.mem_of_tendsto hm_lim (Eventually.of_forall hm_H)
    have hu0 : u = 0 := by
      have hmem : u ∈ V ⊓ Vᗮ := ⟨hu_V, hu_orth⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    have hu1 : ‖u‖ = 1 := by
      have := Metric.mem_sphere.mp hu_sph
      rwa [dist_zero_right] at this
    rw [hu0, norm_zero] at hu1
    norm_num at hu1
  obtain ⟨δ, hδ_pos, hδ⟩ := hgap
  -- Show `V = ⊤` by testing standard lattice basis vectors.
  have hV_top : V = ⊤ := by
    by_contra hne
    have hex : ∃ i : Fin n, euclideanIntCastHom n (Pi.single i 1) ∉ V := by
      by_contra hall
      push Not at hall
      apply hne
      rw [eq_top_iff]
      intro x _
      have hx_sum : x = ∑ i : Fin n, x.ofLp i • euclideanIntCastHom n (Pi.single i 1) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hx_sum]
      exact V.sum_mem fun i _ ↦ V.smul_mem _ (hall i)
    obtain ⟨i, hi_nV⟩ := hex
    let v₀ : E := euclideanIntCastHom n (Pi.single i 1)
    have hv₀_H : v₀ ∈ H :=
      subset_closure (AddSubgroup.mem_sup_right (euclideanIntCastHom_mem_euclideanIntLattice n _))
    have hv₀_top : v₀ ∈ Fs ⊔ Fu := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨vs, hvs, vu, hvu, hv₀_eq⟩ := Submodule.mem_sup.mp hv₀_top
    have hbd : ∀ m : ℕ, δ ≤ (‖Vᗮ.starProjection‖ * C_hyp * ‖vs‖) * lam ^ m := fun m ↦ by
      have hm_H : euclideanMatrixCLM (C ^ m) v₀ ∈ H := by
        induction m with
        | zero => simpa using hv₀_H
        | succ m ih =>
          rw [pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply]
          exact hLC_H ih
      have hm_nV : euclideanMatrixCLM (C ^ m) v₀ ∉ V := by
        rwa [hLC_pow_V_iff]
      have hge := hδ _ hm_H hm_nV
      have hproj_vu : Vᗮ.starProjection (euclideanMatrixCLM (C ^ m) vu) = 0 := by
        have hmemV : euclideanMatrixCLM (C ^ m) vu ∈ V :=
          hFu_le_V (map_A_pow_Fu_mem hC m hvu)
        exact V.starProjection_orthogonal_apply_eq_zero hmemV
      have hproj_eq : Vᗮ.starProjection (euclideanMatrixCLM (C ^ m) v₀) =
          Vᗮ.starProjection (euclideanMatrixCLM (C ^ m) vs) := by
        rw [← hv₀_eq, map_add, map_add, hproj_vu, add_zero]
      rw [hproj_eq] at hge
      calc δ ≤ ‖Vᗮ.starProjection (euclideanMatrixCLM (C ^ m) vs)‖ := hge
        _ ≤ ‖Vᗮ.starProjection‖ * ‖euclideanMatrixCLM (C ^ m) vs‖ :=
            Vᗮ.starProjection.le_opNorm _
        _ ≤ ‖Vᗮ.starProjection‖ * (C_hyp * lam ^ m * ‖vs‖) :=
            mul_le_mul_of_nonneg_left (hconFs m vs hvs) (norm_nonneg _)
        _ = (‖Vᗮ.starProjection‖ * C_hyp * ‖vs‖) * lam ^ m := by ring
    have htend : Tendsto (fun m : ℕ ↦ (‖Vᗮ.starProjection‖ * C_hyp * ‖vs‖) * lam ^ m)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul
          (‖Vᗮ.starProjection‖ * C_hyp * ‖vs‖)
    linarith [ge_of_tendsto htend (Eventually.of_forall hbd)]
  have hH_univ : H = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    have hxV : x ∈ V := hV_top ▸ trivial
    simpa using hxV 1
  -- Conclude density of `π '' Fu` in `𝕋^n`.
  rw [Metric.dense_iff]
  intro q r hr
  obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk n q
  have hxH : x ∈ H := hH_univ ▸ trivial
  obtain ⟨y, hyS, hdy⟩ := Metric.mem_closure_iff.mp hxH r hr
  obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hyS
  refine ⟨euclideanTorusMk n u, ?_, ⟨u, hu, rfl⟩⟩
  rw [Metric.mem_ball]
  have hmk : euclideanTorusMk n (u + v) = euclideanTorusMk n u := by
    have hv0 : euclideanTorusMk n v = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hv
    rw [map_add, hv0, add_zero]
  rw [← hmk]
  calc dist (euclideanTorusMk n (u + v)) (euclideanTorusMk n x)
      ≤ dist (u + v) x := by
        rw [dist_eq_norm, ← map_sub, euclideanTorusMk_apply, dist_eq_norm]
        exact QuotientAddGroup.norm_mk_le_norm
    _ < r := by rwa [dist_comm]

/-- For a Euclidean hyperbolic matrix `C`, the stable subspace `Fs` projects densely onto `𝕋^n`. -/
theorem dense_euclideanTorusMk_image_Fs
    {C : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C_hyp lam : ℝ}
    (hC : IsEuclideanHyperbolicMatrixWith C Fs Fu C_hyp lam) :
    Dense (euclideanTorusMk n '' (Fs : Set (EuclideanSpace ℝ (Fin n)))) :=
  dense_euclideanTorusMk_image_Fu hC.unimodularInvMatrix

private def omegaLimitSet {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) (u : X) : Set X :=
  ⋂ N : ℕ, closure {y : X | ∃ k : ℕ, N ≤ k ∧ (g ^ (k : ℤ)) u = y}

private lemma mem_omegaLimitSet_iff {X : Type*} [MetricSpace X] {g : X ≃ₜ X} {u z : X} :
    z ∈ omegaLimitSet g u ↔
      ∀ (N : ℕ) (r : ℝ), 0 < r → ∃ k : ℕ, N ≤ k ∧ dist ((g ^ (k : ℤ)) u) z < r := by
  simp only [omegaLimitSet, Set.mem_iInter, Metric.mem_closure_iff]
  constructor
  · intro h N r hr
    obtain ⟨y, ⟨k, hkN, rfl⟩, hdy⟩ := h N r hr
    exact ⟨k, hkN, by rwa [dist_comm]⟩
  · intro h N r hr
    obtain ⟨k, hkN, hdk⟩ := h N r hr
    exact ⟨(g ^ (k : ℤ)) u, ⟨k, hkN, rfl⟩, by rwa [dist_comm]⟩

private lemma isClosed_omegaLimitSet {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) (u : X) :
    IsClosed (omegaLimitSet g u) :=
  isClosed_iInter fun _ ↦ isClosed_closure

private lemma nonempty_omegaLimitSet {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : X ≃ₜ X) (u : X) : (omegaLimitSet g u).Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun N ↦ closure {y : X | ∃ k : ℕ, N ≤ k ∧ (g ^ (k : ℤ)) u = y})
    (fun N ↦ closure_mono fun y ⟨k, hk, hy⟩ ↦ ⟨k, Nat.le_of_succ_le hk, hy⟩)
    (fun N ↦ ⟨(g ^ (N : ℤ)) u, subset_closure ⟨N, le_rfl, rfl⟩⟩)
    isClosed_closure.isCompact
    (fun _ ↦ isClosed_closure)

private lemma image_omegaLimitSet_subset {X : Type*} [MetricSpace X] (g : X ≃ₜ X) (u : X) :
    g '' omegaLimitSet g u ⊆ omegaLimitSet g u := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_omegaLimitSet_iff] at hz ⊢
  intro N r hr
  obtain ⟨r', hr'_pos, hr'⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt r hr
  obtain ⟨k, hkN, hdk⟩ := hz N r' hr'_pos
  refine ⟨k + 1, Nat.le_succ_of_le hkN, ?_⟩
  have hstep : (g ^ ((k + 1 : ℕ) : ℤ)) u = g ((g ^ (k : ℤ)) u) := by
    rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_one_add, Homeomorph.mul_apply]
  rw [hstep]
  exact hr' hdk

private lemma omegaLimitSet_subset_of_closed_invariant {X : Type*} [TopologicalSpace X]
    {g : X ≃ₜ X} {K : Set X} (hK_cl : IsClosed K) (hK_inv : g '' K ⊆ K) {z : X} (hz : z ∈ K) :
    omegaLimitSet g z ⊆ K := by
  have horb : ∀ k : ℕ, (g ^ (k : ℤ)) z ∈ K := fun k ↦ by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_one_add, Homeomorph.mul_apply]
      exact hK_inv ⟨_, ih, rfl⟩
  intro y hy
  have h0 := Set.mem_iInter.mp hy 0
  exact closure_minimal (by rintro _ ⟨k, _, rfl⟩; exact horb k) hK_cl h0

private lemma homeomorph_iterate_eq_pow {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X)
    (k : ℕ) (x : X) : (⇑g)^[k] x = (g ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', pow_succ', Homeomorph.mul_apply, ih]

/-- Every point `u` in a compact metric space has a forward-recurrent point `z` in its
`ω`-limit set `omegaLimitSet g u`. -/
private lemma exists_recurrent_in_omegaLimitSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (g : X ≃ₜ X) (u : X) :
    ∃ z ∈ omegaLimitSet g u, z ∈ omegaLimitSet g z := by
  let ℱ : Set (Set X) :=
    {S : Set X | S ⊆ omegaLimitSet g u ∧ S.Nonempty ∧ IsClosed S ∧ g '' S ⊆ S}
  have hω_mem : omegaLimitSet g u ∈ ℱ :=
    ⟨Set.Subset.rfl, nonempty_omegaLimitSet g u, isClosed_omegaLimitSet g u,
      image_omegaLimitSet_subset g u⟩
  have hzorn : ∃ K, K ⊆ omegaLimitSet g u ∧ Minimal (· ∈ ℱ) K := by
    refine zorn_superset_nonempty ℱ (fun c hc_sub hc_chain hc_ne ↦ ?_) (omegaLimitSet g u) hω_mem
    have hdir : DirectedOn (· ⊇ ·) c := fun A hA B hB ↦ by
      rcases hc_chain.total hA hB with hAB | hBA
      · exact ⟨A, hA, Set.Subset.rfl, hAB⟩
      · exact ⟨B, hB, hBA, Set.Subset.rfl⟩
    obtain ⟨S₀, hS₀⟩ := hc_ne
    have : Nonempty c := ⟨⟨S₀, hS₀⟩⟩
    have hne_int : (⋂₀ c).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun S hS ↦ (hc_sub hS).2.1)
        (fun S hS ↦ (hc_sub hS).2.2.1.isCompact) (fun S hS ↦ (hc_sub hS).2.2.1)
    refine ⟨⋂₀ c, ⟨(Set.sInter_subset_of_mem hS₀).trans (hc_sub hS₀).1, hne_int,
      isClosed_sInter fun S hS ↦ (hc_sub hS).2.2.1, ?_⟩, fun S hS ↦ Set.sInter_subset_of_mem hS⟩
    rintro _ ⟨x, hx, rfl⟩ S hS
    exact (hc_sub hS).2.2.2 ⟨x, hx S hS, rfl⟩
  obtain ⟨K, -, hK_min⟩ := hzorn
  obtain ⟨z, hzK⟩ := hK_min.prop.2.1
  have hωz_sub : omegaLimitSet g z ⊆ K :=
    omegaLimitSet_subset_of_closed_invariant hK_min.prop.2.2.1 hK_min.prop.2.2.2 hzK
  have hωz_mem : omegaLimitSet g z ∈ ℱ :=
    ⟨hωz_sub.trans hK_min.prop.1, nonempty_omegaLimitSet g z, isClosed_omegaLimitSet g z,
      image_omegaLimitSet_subset g z⟩
  have hK_sub : K ⊆ omegaLimitSet g z := hK_min.le_of_le hωz_mem hωz_sub
  exact ⟨z, hK_min.prop.1 hzK, hK_sub hzK⟩

/-- If `g` is topological Anosov on a compact metric space, `p₀ ∈ Fix(g)`, and
`closure (Per(g)) ⊆ closure (stableSet g p₀)`, then `unstableSet g p₀ ⊆ closure (Per(g))`. -/
theorem unstableSet_subset_closure_periodicPts_of_subset_closure_stableSet
    {X : Type*} [MetricSpace X] [CompactSpace X] {g : X ≃ₜ X}
    (hg_TA : IsTopologicalAnosov g) {p₀ : X} (hp₀ : p₀ ∈ Function.fixedPoints ⇑g)
    (hP_sub : closure (Function.periodicPts ⇑g) ⊆ closure (stableSet g p₀)) :
    unstableSet g p₀ ⊆ closure (Function.periodicPts ⇑g) := by
  obtain ⟨c_g, hc_g_pos, hc_g⟩ := hg_TA.1
  have hp₀_zpow : ∀ t : ℤ, (g ^ t) p₀ = p₀ := fun t ↦ by
    have hnat : ∀ k : ℕ, (g ^ k) p₀ = p₀ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Homeomorph.mul_apply, ih]; exact hp₀
    cases t with
    | ofNat k => simpa [Int.ofNat_eq_natCast] using hnat k
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      have hsym : g.symm p₀ = p₀ := g.injective (by rw [g.apply_symm_apply]; exact hp₀.symm)
      have hnat' : ∀ r : ℕ, (g.symm ^ r) p₀ = p₀ := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Homeomorph.mul_apply, ih]; exact hsym
      exact hnat' (k + 1)
  have hmem_per : ∀ {r : ℕ} {q : X}, 1 ≤ r → q ∈ Function.fixedPoints ⇑(g ^ r) →
      q ∈ Function.periodicPts ⇑g := fun {r q} hr hq ↦ by
    refine ⟨r, by omega, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, homeomorph_iterate_eq_pow]
    exact hq
  intro u hu
  obtain ⟨z, hz_ωu, hz_ωz⟩ := exists_recurrent_in_omegaLimitSet g u
  -- Show `z ∈ closure (Per(g))`, hence `z ∈ closure (stableSet g p₀)`.
  have hz_P : z ∈ closure (Function.periodicPts ⇑g) := by
    rw [Metric.mem_closure_iff]
    intro ε₀ hε₀
    let ε : ℝ := min ε₀ (c_g / 2)
    have hε_pos : 0 < ε := lt_min hε₀ (half_pos hc_g_pos)
    have h2ε : 2 * ε ≤ c_g := by linarith [min_le_right ε₀ (c_g / 2)]
    obtain ⟨δ, hδ_pos, hδ_shad⟩ :=
      exists_fixedPoint_shadowing_periodic ⟨hc_g_pos, hc_g⟩ hg_TA.2 hε_pos h2ε
    obtain ⟨m, hm_pos, hm_dist⟩ := mem_omegaLimitSet_iff.mp hz_ωz 1 δ hδ_pos
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
    let ξ : ℤ → X := fun t ↦ (g ^ (t % (m : ℤ))) z
    have hξ_per : ∀ t : ℤ, ξ (t + (m : ℤ)) = ξ t := fun t ↦ by
      dsimp only [ξ]; rw [Int.add_emod_right]
    have hξ_po : IsTwoSidedPseudoOrbit g δ ξ := by
      refine ⟨hδ_pos, fun t ↦ ?_⟩
      dsimp only [ξ]
      have hnn : 0 ≤ t % (m : ℤ) := Int.emod_nonneg t hm_int_pos.ne'
      have hlt : t % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos t hm_int_pos
      have hstep : g ((g ^ (t % (m : ℤ))) z) = (g ^ (t % (m : ℤ) + 1)) z := by
        rw [add_comm _ (1 : ℤ), zpow_one_add, Homeomorph.mul_apply]
      rw [hstep]
      by_cases htop : t % (m : ℤ) + 1 = (m : ℤ)
      · have hmod1 : (t + 1) % (m : ℤ) = 0 := by
          have : (t + 1) % (m : ℤ) = (t % (m : ℤ) + 1) % (m : ℤ) := by
            rw [Int.add_emod, Int.add_emod (t % (m : ℤ)) 1, Int.emod_emod]
          rw [this, htop, Int.emod_self]
        rw [hmod1, zpow_zero, Homeomorph.one_apply, htop]
        exact hm_dist
      · have hmod1 : (t + 1) % (m : ℤ) = t % (m : ℤ) + 1 := by
          have : (t + 1) % (m : ℤ) = (t % (m : ℤ) + 1) % (m : ℤ) := by
            rw [Int.add_emod, Int.add_emod (t % (m : ℤ)) 1, Int.emod_emod]
          rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod1, dist_self]
        exact hδ_pos
    obtain ⟨q, hq_fix, hq_shad⟩ := hδ_shad hm_pos ξ hξ_po hξ_per
    refine ⟨q, hmem_per hm_pos hq_fix, ?_⟩
    have h0 := hq_shad.2 0
    simp only [zpow_zero, Homeomorph.one_apply, ξ, Int.zero_emod] at h0
    rw [dist_comm] at h0
    exact h0.trans_le (min_le_left _ _)
  have hz_S : z ∈ closure (stableSet g p₀) := hP_sub hz_P
  -- Splice `u` forward to `z ≈ s ∈ stableSet g p₀` and back through `p₀` to `u`.
  rw [Metric.mem_closure_iff]
  intro ε₀ hε₀
  let ε : ℝ := min ε₀ (c_g / 2)
  have hε_pos : 0 < ε := lt_min hε₀ (half_pos hc_g_pos)
  have h2ε : 2 * ε ≤ c_g := by linarith [min_le_right ε₀ (c_g / 2)]
  obtain ⟨δ, hδ_pos, hδ_shad⟩ :=
    exists_fixedPoint_shadowing_periodic ⟨hc_g_pos, hc_g⟩ hg_TA.2 hε_pos h2ε
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := mem_omegaLimitSet_iff.mp hz_ωu 1 (δ / 2) (half_pos hδ_pos)
  obtain ⟨s, hs_mem, hds⟩ := Metric.mem_closure_iff.mp hz_S (δ / 2) (half_pos hδ_pos)
  have hjump1 : dist ((g ^ (N₁ : ℤ)) u) s < δ := by
    calc dist ((g ^ (N₁ : ℤ)) u) s
        ≤ dist ((g ^ (N₁ : ℤ)) u) z + dist z s := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hN₁ hds
      _ = δ := add_halves δ
  obtain ⟨M₁', hM₁'⟩ :=
    Metric.tendsto_atTop.mp (mem_stableSet_iff.mp hs_mem) (δ / 2) (half_pos hδ_pos)
  let M₁ : ℕ := max M₁' 1
  have hM₁_pos : 1 ≤ M₁ := le_max_right _ _
  have hM₁_dist : dist ((g ^ (M₁ : ℤ)) s) p₀ < δ / 2 := by
    have h1 := hM₁' M₁ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hp₀_zpow, dist_comm] at h1
    exact h1
  obtain ⟨N₂', hN₂'⟩ :=
    Metric.tendsto_atTop.mp (mem_unstableSet_iff.mp hu) (δ / 2) (half_pos hδ_pos)
  let N₂ : ℕ := max N₂' 1
  have hN₂_pos : 1 ≤ N₂ := le_max_right _ _
  have hN₂_dist : dist p₀ ((g ^ (-(N₂ : ℤ))) u) < δ / 2 := by
    have h1 := hN₂' N₂ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hp₀_zpow] at h1
    exact h1
  have hjump2 : dist ((g ^ (M₁ : ℤ)) s) ((g ^ (-(N₂ : ℤ))) u) < δ := by
    calc dist ((g ^ (M₁ : ℤ)) s) ((g ^ (-(N₂ : ℤ))) u)
        ≤ dist ((g ^ (M₁ : ℤ)) s) p₀ + dist p₀ ((g ^ (-(N₂ : ℤ))) u) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hM₁_dist hN₂_dist
      _ = δ := add_halves δ
  let L₁ : ℕ := N₁ + N₂
  let R : ℕ := L₁ + M₁
  have hR_pos : 1 ≤ R := by omega
  have hR_int_pos : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hR_pos
  let ξ : ℤ → X := fun t ↦
    let r : ℤ := (t + (N₂ : ℤ)) % (R : ℤ)
    if r < (L₁ : ℤ) then (g ^ (r - (N₂ : ℤ))) u
    else (g ^ (r - (L₁ : ℤ))) s
  have hξ_per : ∀ t : ℤ, ξ (t + (R : ℤ)) = ξ t := fun t ↦ by
    dsimp only [ξ]
    rw [show t + (R : ℤ) + (N₂ : ℤ) = (t + (N₂ : ℤ)) + (R : ℤ) by ring, Int.add_emod_right]
  have hξ_po : IsTwoSidedPseudoOrbit g δ ξ := by
    refine ⟨hδ_pos, fun t ↦ ?_⟩
    let r : ℤ := (t + (N₂ : ℤ)) % (R : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ hR_int_pos.ne'
    have hr_lt : r < (R : ℤ) := Int.emod_lt_of_pos _ hR_int_pos
    have hmod_step : (t + 1 + (N₂ : ℤ)) % (R : ℤ) = (r + 1) % (R : ℤ) := by
      rw [show t + 1 + (N₂ : ℤ) = (t + (N₂ : ℤ)) + 1 by ring]
      dsimp only [r]
      rw [Int.add_emod, Int.add_emod ((t + (N₂ : ℤ)) % (R : ℤ)) 1, Int.emod_emod]
    change dist (g (if r < (L₁ : ℤ) then (g ^ (r - (N₂ : ℤ))) u else (g ^ (r - (L₁ : ℤ))) s))
      (if (t + 1 + (N₂ : ℤ)) % (R : ℤ) < (L₁ : ℤ)
        then (g ^ ((t + 1 + (N₂ : ℤ)) % (R : ℤ) - (N₂ : ℤ))) u
        else (g ^ ((t + 1 + (N₂ : ℤ)) % (R : ℤ) - (L₁ : ℤ))) s) < δ
    rw [hmod_step]
    by_cases h1 : r + 1 < (L₁ : ℤ)
    · have hrL : r < (L₁ : ℤ) := by omega
      have hr1_lt : r + 1 < (R : ℤ) := by omega
      rw [ite_eq_left hrL, Int.emod_eq_of_lt (by omega) hr1_lt, ite_eq_left h1,
        show r + 1 - (N₂ : ℤ) = 1 + (r - (N₂ : ℤ)) by ring, zpow_one_add, Homeomorph.mul_apply,
        dist_self]
      exact hδ_pos
    · by_cases h2 : r + 1 = (L₁ : ℤ)
      · have hrL : r < (L₁ : ℤ) := by omega
        have hr1_lt : r + 1 < (R : ℤ) := by omega
        rw [ite_eq_left hrL, Int.emod_eq_of_lt (by omega) hr1_lt, h2, ite_eq_right (lt_irrefl _),
          sub_self, zpow_zero, Homeomorph.one_apply,
          show (g ((g ^ (r - (N₂ : ℤ))) u)) = (g ^ ((r + 1) - (N₂ : ℤ))) u by
            rw [show r + 1 - (N₂ : ℤ) = 1 + (r - (N₂ : ℤ)) by ring, zpow_one_add,
              Homeomorph.mul_apply],
          h2, show (L₁ : ℤ) - (N₂ : ℤ) = (N₁ : ℤ) by omega]
        exact hjump1
      · have hr_ge : (L₁ : ℤ) ≤ r := by omega
        have hrL : ¬ r < (L₁ : ℤ) := not_lt.mpr hr_ge
        by_cases h3 : r + 1 = (R : ℤ)
        · have h0L : (0 : ℤ) < (L₁ : ℤ) := by omega
          rw [ite_eq_right hrL, h3, Int.emod_self, ite_eq_left h0L, zero_sub,
            show (g ((g ^ (r - (L₁ : ℤ))) s)) = (g ^ ((r + 1) - (L₁ : ℤ))) s by
              rw [show r + 1 - (L₁ : ℤ) = 1 + (r - (L₁ : ℤ)) by ring, zpow_one_add,
                Homeomorph.mul_apply],
            h3, show (R : ℤ) - (L₁ : ℤ) = (M₁ : ℤ) by omega]
          exact hjump2
        · have hr1_lt : r + 1 < (R : ℤ) := by omega
          have hr1_nL : ¬ r + 1 < (L₁ : ℤ) := by omega
          rw [ite_eq_right hrL, Int.emod_eq_of_lt (by omega) hr1_lt, ite_eq_right hr1_nL,
            show r + 1 - (L₁ : ℤ) = 1 + (r - (L₁ : ℤ)) by ring, zpow_one_add, Homeomorph.mul_apply,
            dist_self]
          exact hδ_pos
  obtain ⟨q, hq_fix, hq_shad⟩ := hδ_shad hR_pos ξ hξ_po hξ_per
  refine ⟨q, hmem_per hR_pos hq_fix, ?_⟩
  have h0 := hq_shad.2 0
  have hξ0 : ξ 0 = u := by
    dsimp only [ξ]
    rw [zero_add, Int.emod_eq_of_lt (by positivity) (by omega),
      ite_eq_left (by omega : (N₂ : ℤ) < (L₁ : ℤ)), sub_self, zpow_zero, Homeomorph.one_apply]
  rw [zpow_zero, Homeomorph.one_apply, hξ0, dist_comm] at h0
  exact h0.trans_le (min_le_left _ _)

/-- **Full semiconjugacy package on the finite-cover iterate**: given a topological Anosov
homeomorphism `g : 𝕋^n ≃ₜ 𝕋^n` with universal-cover lift `gLift`, hyperbolic induced matrix `C`,
and exact fixed-point counts `#Fix(g^m) = |det(I - C^m)|` for all `m ≥ 1`, its Franks
semiconjugacy `h` is injective on `Fix(g^m)` for every `m ≥ 1`, and there exists `p₀ ∈ Fix(g)`
with `Dense (stableSet g p₀)` and `Dense (unstableSet g p₀)`. -/
theorem exists_toralSemiconj_periodic_and_dense_leaves (hn : 1 ≤ n)
    {g : EuclideanTorus n ≃ₜ EuclideanTorus n}
    {gLift : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)}
    {C : Matrix (Fin n) (Fin n) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {C_hyp lam : ℝ}
    (hC : IsEuclideanHyperbolicMatrixWith C Fs Fu C_hyp lam)
    (hlift : ∀ x, euclideanTorusMk n (gLift x) = g (euclideanTorusMk n x))
    (heq : ∀ x k,
      gLift (x + euclideanIntCastHom n k) = gLift x + euclideanIntCastHom n (C.mulVec k))
    (hg_TA : IsTopologicalAnosov g)
    (hcard : ∀ m : ℕ, 1 ≤ m →
      Nat.card (Function.fixedPoints ⇑(g ^ m)) =
        (((1 : Matrix (Fin n) (Fin n) ℤ) - C ^ m).det).natAbs) :
    ∃ (h : C(EuclideanTorus n, EuclideanTorus n))
      (hLift : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))) (B : ℝ)
      (p₀ : EuclideanTorus n),
      0 ≤ B ∧
      (∀ x, euclideanTorusMk n (hLift x) = h (euclideanTorusMk n x)) ∧
      (∀ x k, hLift (x + euclideanIntCastHom n k) = hLift x + euclideanIntCastHom n k) ∧
      (∀ x, ‖hLift x - x‖ ≤ B) ∧
      (∀ x, hLift (gLift x) = euclideanMatrixCLM C (hLift x)) ∧
      Function.Semiconj h g (toralAuto hC.abs_det_eq_one) ∧
      (∀ m : ℕ, 1 ≤ m → Set.InjOn h (Function.fixedPoints ⇑(g ^ m))) ∧
      p₀ ∈ Function.fixedPoints ⇑g ∧
      Dense (stableSet g p₀) ∧
      Dense (unstableSet g p₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  let oE := euclideanOrientation n hn
  let F := toralAuto hC.abs_det_eq_one
  have hF_exp : IsTwoSidedExpansive F :=
    IsEuclideanHyperbolicMatrix.isTwoSidedExpansive_toralAuto ⟨Fs, Fu, C_hyp, lam, hC⟩
  obtain ⟨h, hLift, B, hB_nn, hh_lift, hLift_eq, hbd, hLift_sem, hh_sem⟩ :=
    exists_toralSemiconj hC hlift heq
  -- Injectivity of `h` on `Fix(g^m)` for every `m ≥ 1`.
  have hinj_fix : ∀ m : ℕ, 1 ≤ m → Set.InjOn h (Function.fixedPoints ⇑(g ^ m)) := by
    intro m hm
    have hfin_g : (Function.fixedPoints ⇑(g ^ m)).Finite :=
      finite_fixedPoints_pow_of_isTopologicalAnosov hg_TA hm
    have hcard_eq : Nat.card (Function.fixedPoints ⇑(g ^ m)) =
        Nat.card (Function.fixedPoints ⇑(F ^ m)) := by
      rw [hcard m hm, card_fixedPoints_toralAuto_eq_abs_det hn hC hm]
    have himg : h '' Function.fixedPoints ⇑(g ^ m) = Function.fixedPoints ⇑(F ^ m) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        change (F ^ m) (h q) = h q
        have hsem_all : ∀ (r : ℕ) (z : EuclideanTorus n), h ((g ^ r) z) = (F ^ r) (h z) :=
          fun r ↦ by
            induction r with
            | zero => intro z; rfl
            | succ k ih =>
              intro z
              rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hh_sem, ih]
        rw [← hsem_all m q]
        exact congrArg h hq
      · intro hy
        obtain ⟨yL, rfl⟩ := surjective_euclideanTorusMk n y
        have hy_mk : euclideanTorusMk n (euclideanMatrixCLM (C ^ m) yL) =
            euclideanTorusMk n yL := by
          have hFm : (F ^ m) (euclideanTorusMk n yL) =
              euclideanTorusMk n (euclideanMatrixCLM (C ^ m) yL) := by
            rw [← toralEndo_mk, toralEndo_pow, ← homeomorph_iterate_eq_pow]
            have hiter : ∀ (r : ℕ) (z : EuclideanTorus n),
                (⇑F)^[r] z = (⇑(toralEndo C))^[r] z := fun r ↦ by
              induction r with
              | zero => intro z; rfl
              | succ k ih =>
                intro z
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, coe_toralAuto]
            exact hiter m _
          rw [← hFm]
          exact hy
        obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp hy_mk
        have hyL_eq : euclideanMatrixCLM (C ^ m) yL = yL + euclideanIntCastHom n k := by
          rw [hk]; abel
        obtain ⟨xL, _, hxL_fix, hxL_h⟩ :=
          exists_fixedPoint_lift_over_periodic hn hC hlift heq hLift_eq hLift_sem hm hyL_eq
        exact ⟨euclideanTorusMk n xL, hxL_fix, by rw [← hh_lift xL, hxL_h]⟩
    exact injOn_of_image_eq_of_natCard_eq hfin_g himg hcard_eq
  -- Distinguished fixed point `p0L` with `gLift p0L = p0L` and `hLift p0L = 0`.
  obtain ⟨p0L, hp0L_fix, hp₀_fix_pow, hp0L_h⟩ :=
    exists_fixedPoint_lift_over_periodic hn hC hlift heq hLift_eq hLift_sem
      (m := 1) le_rfl (yL := 0) (k := 0) (by simp)
  have hp0L_gLift : gLift p0L = p0L := by simpa only [pow_one, map_zero, add_zero] using hp0L_fix
  let p₀ : EuclideanTorus n := euclideanTorusMk n p0L
  have hp₀_fix : p₀ ∈ Function.fixedPoints ⇑g := by simpa only [pow_one] using hp₀_fix_pow
  -- Unique preimage `hLift⁻¹({0}) = {p0L}`.
  have hLift_zero_uniq : ∀ z : E, hLift z = 0 → z = p0L := fun z hz ↦ by
    have hmk_eq : h (euclideanTorusMk n z) = h p₀ := by
      rw [← hh_lift z, ← hh_lift p0L, hz, hp0L_h]
    have hpi_eq : euclideanTorusMk n z = p₀ :=
      eq_of_semiconj_eq_periodic hg_TA hF_exp h.continuous hh_sem hinj_fix
        (m := 1) le_rfl (by simpa only [pow_one] using hp₀_fix) hmk_eq
    obtain ⟨k, hk⟩ := euclideanTorusMk_eq_iff.mp hpi_eq
    have hz_eq : z = p0L + euclideanIntCastHom n k := by rw [hk]; abel
    have hk0 : euclideanIntCastHom n k = 0 := by
      rw [hz_eq, hLift_eq, hp0L_h, zero_add] at hz
      exact hz
    have hk_zero : k = 0 := injective_euclideanIntCastHom n (by simpa using hk0)
    rw [hz_eq, hk_zero, map_zero, add_zero]
  -- Local index of `hLift` at `p0L` equals `1`.
  have hLift_idx : oE.localIndex oE hLift p0L = 1 := by
    let R : ℝ := B + ‖p0L‖ + 1
    have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg p0L]
    let f₁ : C(E, E) := ContinuousMap.addRight (-p0L)
    let H : hLift.Homotopy f₁ :=
      { toFun := fun p ↦ (1 - (p.1 : ℝ)) • hLift p.2 + (p.1 : ℝ) • (p.2 + (-p0L))
        continuous_toFun := by fun_prop
        map_zero_left := fun z ↦ by simp
        map_one_left := fun z ↦ by simp [f₁] }
    have hbdry : ∀ (t : unitInterval) (z : E), z ∈ Metric.sphere p0L R → H (t, z) ≠ 0 := by
      intro t z hz h0
      have hzR : ‖z - p0L‖ = R := by
        have := Metric.mem_sphere.mp hz
        rwa [dist_eq_norm] at this
      have hdiff : H (t, z) - (z - p0L) = (1 - (t : ℝ)) • (hLift z - z + p0L) := by
        change (1 - (t : ℝ)) • hLift z + (t : ℝ) • (z + (-p0L)) - (z - p0L) =
          (1 - (t : ℝ)) • (hLift z - z + p0L)
        simp only [smul_add, smul_sub, smul_neg, sub_smul, one_smul]
        abel
      have hle : ‖H (t, z) - (z - p0L)‖ ≤ B + ‖p0L‖ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
        have h1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
        have h2 : ‖hLift z - z + p0L‖ ≤ B + ‖p0L‖ :=
          (norm_add_le _ _).trans (add_le_add (hbd z) le_rfl)
        calc (1 - (t : ℝ)) * ‖hLift z - z + p0L‖
            ≤ 1 * (B + ‖p0L‖) :=
              mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = B + ‖p0L‖ := one_mul _
      rw [h0, zero_sub, norm_neg, hzR] at hle
      dsimp only [R] at hle
      linarith
    have heq_idx := localIndex_eq_of_boundary_homotopy hn H hR_pos hbdry
      hp0L_h (fun z _ hz ↦ hLift_zero_uniq z hz)
      (by simp [f₁]) (fun z _ hz ↦ by
        have h1 : z + (-p0L) = 0 := hz
        calc z = z + (-p0L) + p0L := by abel
          _ = p0L := by rw [h1, zero_add])
    rw [heq_idx]
    exact HomologicalOrientation.localIndex_addRight oE (finrank_euclidean n) (-p0L) p0L
  -- Obtain canonical local bracket `D` for `(g, gLift, C)` and show `Fu ⊆ hLift '' W^u(p0L)` and
  -- `Fs ⊆ hLift '' W^s(p0L)`.
  obtain ⟨D⟩ := exists_toralBracketData hC.abs_det_eq_one hlift heq hg_TA
  obtain ⟨ρ, hρ_pos, hρ⟩ := exists_ball_subset_image_of_localIndex_ne_zero hn hLift
    (by rw [hLift_idx]; decide) (half_pos D.hδ₀_pos)
  rw [hp0L_h] at hρ
  obtain ⟨hdet, _, hlam0, hlam1, hcompl, _, _, _, _, hconFs, hconFu⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp hC
  have hLift_zpow_sem : ∀ (t : ℤ) (z : E),
      hLift ((gLift ^ t) z) = (euclideanLinearHomeomorph hdet ^ t) (hLift z) := fun t ↦ by
    have hnat : ∀ (k : ℕ) (z : E),
        hLift ((gLift ^ k) z) = (euclideanLinearHomeomorph hdet ^ k) (hLift z) := fun k ↦ by
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hLift_sem, ih]
        rfl
    cases t with
    | ofNat k => simpa [Int.ofNat_eq_natCast] using hnat k
    | negSucc k =>
      have hsem_symm : ∀ z : E,
          hLift (gLift.symm z) = (euclideanLinearHomeomorph hdet).symm (hLift z) := fun z ↦ by
        apply (euclideanLinearHomeomorph hdet).injective
        rw [(euclideanLinearHomeomorph hdet).apply_symm_apply]
        change euclideanMatrixCLM C (hLift (gLift.symm z)) = hLift z
        rw [← hLift_sem, gLift.apply_symm_apply]
      have hnat' : ∀ (r : ℕ) (z : E),
          hLift ((gLift.symm ^ r) z) =
            ((euclideanLinearHomeomorph hdet).symm ^ r) (hLift z) := fun r ↦ by
        induction r with
        | zero => intro z; rfl
        | succ r ih =>
          intro z
          rw [pow_succ', pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hsem_symm, ih]
      intro z
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      exact hnat' (k + 1) z
  have hlocalU_sub : ∀ x w : E, w ∈ localUnstableSet gLift D.ε₀ x → w ∈ unstableSet gLift x := by
    intro x w hw
    rw [mem_unstableSet_iff, Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := D.exists_uniform_plaque_contraction hη
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    exact (hN m hm x w).2 hw
  have hlocalS_sub : ∀ x w : E, w ∈ localStableSet gLift D.ε₀ x → w ∈ stableSet gLift x := by
    intro x w hw
    rw [mem_stableSet_iff, Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := D.exists_uniform_plaque_contraction hη
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    exact (hN m hm x w).1 hw
  have hp0L_zpow : ∀ t : ℤ, (gLift ^ t) p0L = p0L := fun t ↦ by
    have hnat : ∀ k : ℕ, (gLift ^ k) p0L = p0L := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Homeomorph.mul_apply, ih, hp0L_gLift]
    cases t with
    | ofNat k => simpa [Int.ofNat_eq_natCast] using hnat k
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      have hsym : gLift.symm p0L = p0L :=
        gLift.injective (by rw [gLift.apply_symm_apply, hp0L_gLift])
      have hnat' : ∀ r : ℕ, (gLift.symm ^ r) p0L = p0L := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Homeomorph.mul_apply, ih, hsym]
      exact hnat' (k + 1)
  have hFu_sub : (Fu : Set E) ⊆ hLift '' unstableSet gLift p0L := by
    intro w hw
    have htend : Tendsto (fun k : ℕ ↦ C_hyp * ‖w‖ * lam ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul (C_hyp * ‖w‖)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend ρ hρ_pos)
    let w' : E := euclideanMatrixCLM (unimodularInvMatrix C ^ k) w
    have hw'_Fu : w' ∈ Fu := map_pow_Fu_mem hC k hw
    have hw'_ball : w' ∈ Metric.ball (0 : E) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      calc ‖w'‖ ≤ C_hyp * lam ^ k * ‖w‖ := hconFu k w hw
        _ = C_hyp * ‖w‖ * lam ^ k := by ring
        _ < ρ := h1
    obtain ⟨z, hz_ball, hz_h⟩ := hρ hw'_ball
    have hz_dist : dist z p0L < D.δ₀ :=
      (Metric.mem_ball.mp hz_ball).trans (half_lt_self D.hδ₀_pos)
    let u : E := D.br z p0L
    have hu_mem : u ∈ unstableSet gLift p0L :=
      hlocalU_sub p0L u (D.hbr_mem z p0L hz_dist).2
    have hu_h : hLift u = w' := by
      rw [semiconj_br_eq hC D hbd hLift_sem hz_dist, hp0L_h, map_zero, zero_add, hz_h]
      have hPs0 : Fs.projection Fu hcompl w' = 0 := by
        have hmem : Fs.projection Fu hcompl w' ∈ Fs ⊓ Fu := by
          refine ⟨Submodule.projection_apply_mem hcompl w', ?_⟩
          have hsum := Submodule.projection_add_projection_eq_self hcompl w'
          rw [eq_sub_of_add_eq hsum]
          exact Fu.sub_mem hw'_Fu (Submodule.projection_apply_mem hcompl.symm w')
        rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have hsum := Submodule.projection_add_projection_eq_self hcompl w'
      rw [hPs0, zero_add] at hsum
      exact hsum
    let u' : E := (gLift ^ (k : ℤ)) u
    refine ⟨u', ?_, ?_⟩
    · have := (zpow_mem_unstableSet_zpow_iff (k : ℤ) (f := gLift) (x := p0L) (y := u)).mpr hu_mem
      rwa [hp0L_zpow] at this
    · rw [hLift_zpow_sem (k : ℤ) u, hu_h]
      have hlin : ∀ (r : ℕ) (v : E),
          (euclideanLinearHomeomorph hdet ^ r) v = euclideanMatrixCLM (C ^ r) v := fun r ↦ by
        induction r with
        | zero => intro v; simp
        | succ r ih =>
          intro v
          rw [pow_succ', Homeomorph.mul_apply, ih, euclideanLinearHomeomorph_apply,
            pow_succ', euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply]
      rw [zpow_natCast, hlin k w']
      dsimp only [w']
      rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
        mul_pow_eq_one_of_mul_eq_one' (mul_unimodularInvMatrix_of_abs_det_eq_one hdet) k,
        euclideanMatrixCLM_one, ContinuousLinearMap.id_apply]
  have hFs_sub : (Fs : Set E) ⊆ hLift '' stableSet gLift p0L := by
    intro w hw
    have htend : Tendsto (fun k : ℕ ↦ C_hyp * ‖w‖ * lam ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul (C_hyp * ‖w‖)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend ρ hρ_pos)
    let w' : E := euclideanMatrixCLM (C ^ k) w
    have hw'_Fs : w' ∈ Fs := map_pow_Fs_mem hC k hw
    have hw'_ball : w' ∈ Metric.ball (0 : E) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      calc ‖w'‖ ≤ C_hyp * lam ^ k * ‖w‖ := hconFs k w hw
        _ = C_hyp * ‖w‖ * lam ^ k := by ring
        _ < ρ := h1
    obtain ⟨z, hz_ball, hz_h⟩ := hρ hw'_ball
    have hz_dist : dist p0L z < D.δ₀ := by
      rw [dist_comm]
      exact (Metric.mem_ball.mp hz_ball).trans (half_lt_self D.hδ₀_pos)
    let s : E := D.br p0L z
    have hs_mem : s ∈ stableSet gLift p0L :=
      hlocalS_sub p0L s (D.hbr_mem p0L z hz_dist).1
    have hs_h : hLift s = w' := by
      rw [semiconj_br_eq hC D hbd hLift_sem hz_dist, hp0L_h, map_zero, add_zero, hz_h]
      have hPu0 : Fu.projection Fs hcompl.symm w' = 0 := by
        have hmem : Fu.projection Fs hcompl.symm w' ∈ Fs ⊓ Fu := by
          refine ⟨?_, Submodule.projection_apply_mem hcompl.symm w'⟩
          have hsum := Submodule.projection_add_projection_eq_self hcompl w'
          rw [eq_sub_of_add_eq' hsum]
          exact Fs.sub_mem hw'_Fs (Submodule.projection_apply_mem hcompl w')
        rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have hsum := Submodule.projection_add_projection_eq_self hcompl w'
      rw [hPu0, add_zero] at hsum
      exact hsum
    let s' : E := (gLift ^ (-(k : ℤ))) s
    refine ⟨s', ?_, ?_⟩
    · have := (zpow_mem_stableSet_zpow_iff (-(k : ℤ)) (f := gLift) (x := p0L) (y := s)).mpr hs_mem
      rwa [hp0L_zpow] at this
    · rw [hLift_zpow_sem (-(k : ℤ)) s, hs_h]
      have hlin : ∀ (r : ℕ) (v : E),
          ((euclideanLinearHomeomorph hdet)⁻¹ ^ r) v =
            euclideanMatrixCLM (unimodularInvMatrix C ^ r) v := fun r ↦ by
        induction r with
        | zero => intro v; simp
        | succ r ih =>
          intro v
          rw [pow_succ', Homeomorph.mul_apply, ih]
          change euclideanMatrixCLM (unimodularInvMatrix C)
            (euclideanMatrixCLM (unimodularInvMatrix C ^ r) v) = _
          rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul, pow_succ']
      rw [zpow_neg, ← inv_zpow, zpow_natCast, hlin k w']
      dsimp only [w']
      rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
        mul_pow_eq_one_of_mul_eq_one' (unimodularInvMatrix_mul_of_abs_det_eq_one hdet) k,
        euclideanMatrixCLM_one, ContinuousLinearMap.id_apply]
  -- Project leaves to `𝕋^n` and conclude `h '' U_p = univ` and `h '' S_p = univ`.
  have hmk_unstable : ∀ {x y : E}, y ∈ unstableSet gLift x →
      euclideanTorusMk n y ∈ unstableSet g (euclideanTorusMk n x) := fun {x y} hy ↦ by
    rw [mem_unstableSet_iff] at hy ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hy
    rw [← toralLift_zpow_semiconj hlift (-(k : ℤ)) x,
      ← toralLift_zpow_semiconj hlift (-(k : ℤ)) y, dist_eq_norm, ← map_sub,
      euclideanTorusMk_apply, dist_eq_norm]
    exact QuotientAddGroup.norm_mk_le_norm
  have hmk_stable : ∀ {x y : E}, y ∈ stableSet gLift x →
      euclideanTorusMk n y ∈ stableSet g (euclideanTorusMk n x) := fun {x y} hy ↦ by
    rw [mem_stableSet_iff] at hy ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hy
    rw [← toralLift_zpow_semiconj hlift (k : ℤ) x,
      ← toralLift_zpow_semiconj hlift (k : ℤ) y, dist_eq_norm, ← map_sub,
      euclideanTorusMk_apply, dist_eq_norm]
    exact QuotientAddGroup.norm_mk_le_norm
  let U_p : Set (EuclideanTorus n) := closure (unstableSet g p₀)
  let S_p : Set (EuclideanTorus n) := closure (stableSet g p₀)
  let P : Set (EuclideanTorus n) := closure (Function.periodicPts ⇑g)
  have hU_surj : h '' U_p = Set.univ := by
    have hsub : euclideanTorusMk n '' (Fu : Set E) ⊆ h '' U_p := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hFu_sub hw
      exact ⟨euclideanTorusMk n u, subset_closure (hmk_unstable hu), (hh_lift u).symm⟩
    have hcl : IsClosed (h '' U_p) := (isClosed_closure.isCompact.image h.continuous).isClosed
    exact Set.eq_univ_of_subset (closure_minimal hsub hcl)
      (dense_euclideanTorusMk_image_Fu hC).closure_eq
  have hS_surj : h '' S_p = Set.univ := by
    have hsub : euclideanTorusMk n '' (Fs : Set E) ⊆ h '' S_p := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hFs_sub hw
      exact ⟨euclideanTorusMk n s, subset_closure (hmk_stable hs), (hh_lift s).symm⟩
    have hcl : IsClosed (h '' S_p) := (isClosed_closure.isCompact.image h.continuous).isClosed
    exact Set.eq_univ_of_subset (closure_minimal hsub hcl)
      (dense_euclideanTorusMk_image_Fs hC).closure_eq
  -- Deduce `P ⊆ U_p` and `P ⊆ S_p` via singleton fibers over periodic points.
  have hPer_sub : ∀ (K : Set (EuclideanTorus n)), h '' K = Set.univ →
      Function.periodicPts ⇑g ⊆ K := by
    intro K hK q ⟨m, hm_pos, hqm⟩
    have hq_fix : q ∈ Function.fixedPoints ⇑(g ^ m) := by
      change (g ^ m) q = q
      rw [← homeomorph_iterate_eq_pow]
      exact hqm
    have hmem : h q ∈ h '' K := hK ▸ trivial
    obtain ⟨x, hxK, hxq⟩ := hmem
    have hxeq : x = q :=
      eq_of_semiconj_eq_periodic hg_TA hF_exp h.continuous hh_sem hinj_fix
        (Nat.succ_le_of_lt hm_pos) hq_fix hxq
    rwa [← hxeq]
  have hP_sub_U : P ⊆ U_p := closure_minimal (hPer_sub U_p hU_surj) isClosed_closure
  have hP_sub_S : P ⊆ S_p := closure_minimal (hPer_sub S_p hS_surj) isClosed_closure
  -- Reverse inclusions `U_p ⊆ P` and `S_p ⊆ P` via `ω`-limit recurrence + periodic shadowing.
  have hU_sub_P : U_p ⊆ P :=
    closure_minimal
      (unstableSet_subset_closure_periodicPts_of_subset_closure_stableSet hg_TA hp₀_fix hP_sub_S)
      isClosed_closure
  have hS_sub_P : S_p ⊆ P := by
    have hp₀_symm : p₀ ∈ Function.fixedPoints ⇑g.symm := by
      change g.symm p₀ = p₀
      exact g.injective (by rw [g.apply_symm_apply]; exact hp₀_fix.symm)
    have hPer_symm : Function.periodicPts ⇑g.symm = Function.periodicPts ⇑g := by
      ext q
      constructor <;> rintro ⟨m, hm, hqm⟩ <;> refine ⟨m, hm, ?_⟩
      · have h1 : (g.symm ^ m) q = q := by
          rwa [← homeomorph_iterate_eq_pow]
        have h2 := congrArg (⇑(g ^ m)) h1
        have hgs : g * g.symm = 1 := mul_inv_cancel g
        rw [← Homeomorph.mul_apply, mul_pow_eq_one_of_mul_eq_one' hgs m] at h2
        rw [Function.IsPeriodicPt, Function.IsFixedPt, homeomorph_iterate_eq_pow]
        exact h2.symm
      · have h1 : (g ^ m) q = q := by
          rwa [← homeomorph_iterate_eq_pow]
        have h2 := congrArg (⇑(g.symm ^ m)) h1
        have hsg : g.symm * g = 1 := inv_mul_cancel g
        rw [← Homeomorph.mul_apply, mul_pow_eq_one_of_mul_eq_one' hsg m] at h2
        rw [Function.IsPeriodicPt, Function.IsFixedPt, homeomorph_iterate_eq_pow]
        exact h2.symm
    have hP_sub_U' : closure (Function.periodicPts ⇑g.symm) ⊆ closure (stableSet g.symm p₀) := by
      rw [hPer_symm, ← unstableSet_eq_stableSet_symm]
      exact hP_sub_U
    have hsub := unstableSet_subset_closure_periodicPts_of_subset_closure_stableSet
      hg_TA.symm hp₀_symm hP_sub_U'
    rw [hPer_symm, unstableSet_eq_stableSet_symm, Homeomorph.symm_symm] at hsub
    exact closure_minimal hsub isClosed_closure
  have hUP : U_p = P := Set.Subset.antisymm hU_sub_P hP_sub_U
  have hSP : S_p = P := Set.Subset.antisymm hS_sub_P hP_sub_S
  have hP_cl : IsClosed P := isClosed_closure
  -- Show `P` is open in `𝕋^n` using the local bracket, hence `P = univ` by connectedness.
  have hP_open : IsOpen P := by
    rw [isOpen_iff_forall_mem_open]
    intro x hxP
    obtain ⟨xL, rfl⟩ := surjective_euclideanTorusMk n x
    let r : ℝ := min D.ηDom (1 / 4)
    have hr_pos : 0 < r := lt_min D.hηDom_pos (by norm_num)
    refine ⟨euclideanTorusMk n '' Metric.ball xL r, ?_,
      QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ Metric.isOpen_ball,
      ⟨xL, Metric.mem_ball_self hr_pos, rfl⟩⟩
    rintro _ ⟨z, hz_ball, rfl⟩
    have hzx : dist z xL < D.ηDom := (Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _)
    have hxz_2η : dist xL z < 2 * D.ηDom := by rw [dist_comm]; linarith [D.hηDom_pos]
    have hxz_δ₀ : dist xL z < D.δ₀ := by
      have := D.hηDom_le
      rw [dist_comm]
      linarith [D.hηDom_pos]
    let w : E := D.br xL z
    obtain ⟨hwx, hwz⟩ := D.hηDom_br xL z hxz_2η
    -- Step 1: `π w ∈ P` by approximating `xL` with points of `stableSet g p₀`.
    have hw_P : euclideanTorusMk n w ∈ P := by
      rw [← hP_cl.closure_eq, Metric.mem_closure_iff]
      intro η hη
      obtain ⟨δ', hδ'_pos, hδ'⟩ := D.hbr_unif η hη
      let ρ' : ℝ := min (min δ' (D.δ₀ / 4)) (1 / 4)
      have hρ'_pos : 0 < ρ' := lt_min (lt_min hδ'_pos (by linarith [D.hδ₀_pos])) (by norm_num)
      have hx_S : euclideanTorusMk n xL ∈ S_p := hSP.symm ▸ hxP
      obtain ⟨q, hq_S, hqd⟩ := Metric.mem_closure_iff.mp hx_S ρ' hρ'_pos
      have hq_ball : q ∈ Metric.ball (euclideanTorusMk n xL) ρ' := by
        rw [Metric.mem_ball, dist_comm]; exact hqd
      obtain ⟨a, ha_ball, ha_mk⟩ :=
        (bijOn_euclideanTorusMk_ball xL (min_le_right _ _)).surjOn hq_ball
      have hax : dist a xL < δ' :=
        (Metric.mem_ball.mp ha_ball).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have haz : dist a z < D.δ₀ := by
        have ha4 : dist a xL < D.δ₀ / 4 :=
          (Metric.mem_ball.mp ha_ball).trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hx4 : dist xL z < D.δ₀ / 4 := by
          rw [dist_comm]; exact hzx.trans_le D.hηDom_le
        linarith [dist_triangle a xL z, D.hδ₀_pos]
      have hbr_lt : dist (D.br a z) w < η :=
        hδ' a xL z z haz hxz_δ₀ hax (by simp [hδ'_pos])
      have hbr_S : euclideanTorusMk n (D.br a z) ∈ stableSet g p₀ := by
        have h1 := hmk_stable (hlocalS_sub a (D.br a z) (D.hbr_mem a z haz).1)
        rw [ha_mk] at h1
        exact mem_stableSet_trans hq_S h1
      refine ⟨euclideanTorusMk n (D.br a z), hSP ▸ subset_closure hbr_S, ?_⟩
      calc dist (euclideanTorusMk n w) (euclideanTorusMk n (D.br a z))
          ≤ dist w (D.br a z) := by
            rw [dist_eq_norm, ← map_sub, euclideanTorusMk_apply, dist_eq_norm]
            exact QuotientAddGroup.norm_mk_le_norm
        _ < η := by rwa [dist_comm]
    -- Step 2: `D.br z w = z`, and approximate `w` with points of `unstableSet g p₀` ⇒ `π z ∈ P`.
    have hzw_δ₀ : dist z w < D.δ₀ := by rw [dist_comm]; linarith [D.hδ₀_pos]
    have hbr_zw : D.br z w = z := by
      refine (D.hbr_uniq z w z hzw_δ₀ ?_ ?_).symm
      · exact mem_localStableSet_self (by linarith [D.hc₀_pos]) z
      · have hw_u := (D.hbr_mem xL z hxz_δ₀).2
        exact localUnstableSet_mono (by linarith [D.hε₀_le, D.hε₀_pos]) w
          (mem_localUnstableSet_comm.mp hw_u)
    rw [← hP_cl.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨δ', hδ'_pos, hδ'⟩ := D.hbr_unif η hη
    let ρ' : ℝ := min (min δ' (D.δ₀ / 4)) (1 / 4)
    have hρ'_pos : 0 < ρ' := lt_min (lt_min hδ'_pos (by linarith [D.hδ₀_pos])) (by norm_num)
    have hw_U : euclideanTorusMk n w ∈ U_p := hUP.symm ▸ hw_P
    obtain ⟨q, hq_U, hqd⟩ := Metric.mem_closure_iff.mp hw_U ρ' hρ'_pos
    have hq_ball : q ∈ Metric.ball (euclideanTorusMk n w) ρ' := by
      rw [Metric.mem_ball, dist_comm]; exact hqd
    obtain ⟨b, hb_ball, hb_mk⟩ :=
      (bijOn_euclideanTorusMk_ball w (min_le_right _ _)).surjOn hq_ball
    have hbw : dist b w < δ' :=
      (Metric.mem_ball.mp hb_ball).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hzb : dist z b < D.δ₀ := by
      have hb4 : dist b w < D.δ₀ / 4 :=
        (Metric.mem_ball.mp hb_ball).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      linarith [dist_triangle z w b, dist_comm w z, dist_comm b w, D.hδ₀_pos]
    have hbr_lt : dist (D.br z b) z < η := by
      have h := hδ' z z b w hzb hzw_δ₀ (by simp [hδ'_pos]) hbw
      rwa [hbr_zw] at h
    have hbr_U : euclideanTorusMk n (D.br z b) ∈ unstableSet g p₀ := by
      have h1 := hmk_unstable (hlocalU_sub b (D.br z b) (D.hbr_mem z b hzb).2)
      rw [hb_mk] at h1
      exact mem_unstableSet_trans hq_U h1
    refine ⟨euclideanTorusMk n (D.br z b), hUP ▸ subset_closure hbr_U, ?_⟩
    calc dist (euclideanTorusMk n z) (euclideanTorusMk n (D.br z b))
        ≤ dist z (D.br z b) := by
          rw [dist_eq_norm, ← map_sub, euclideanTorusMk_apply, dist_eq_norm]
          exact QuotientAddGroup.norm_mk_le_norm
      _ < η := by rwa [dist_comm]
  have hP_ne : P.Nonempty := ⟨p₀, subset_closure ⟨1, zero_lt_one, hp₀_fix.isPeriodicPt 1⟩⟩
  have hP_univ : P = Set.univ := IsClopen.eq_univ ⟨isClosed_closure, hP_open⟩ hP_ne
  have hS_dense : Dense (stableSet g p₀) := by
    rw [dense_iff_closure_eq]; exact hSP.trans hP_univ
  have hU_dense : Dense (unstableSet g p₀) := by
    rw [dense_iff_closure_eq]; exact hUP.trans hP_univ
  exact ⟨h, hLift, B, p₀, hB_nn, hh_lift, hLift_eq, hbd, hLift_sem, hh_sem, hinj_fix, hp₀_fix,
    hS_dense, hU_dense⟩

end DenseLeaves

end Dynamics
