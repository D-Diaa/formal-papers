module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Sparse-Fibre Nonseparation and Constructive Brehm Polyhedral Extension

This module establishes two self-contained geometric foundations:
1. **Sparse-fibre nonseparation**
   (`InnerProductSpace.isConnected_and_dense_sdiff_of_sparse_fibres`): in a real inner product
   space $H$ with a $2$-dimensional subspace $W$, removing a relatively closed subset
   $S \subseteq O$ meeting every affine plane parallel to $W$ in at most one point preserves
   connectedness and density in a connected open set $O$.
2. **Constructive Brehm polyhedral extension** (`EuclideanGeometry.brehm_polyhedral_extension`):
   every $1$-Lipschitz map on a finite subset of `EuclideanSpace ℝ (Fin m)` extends to a globally
   $1$-Lipschitz map agreeing with an affine isometry on each piece of a finite bounded-polyhedral
   cover of `closedBox N` and on every exterior `unitCube`.

## Main declarations

- `InnerProductSpace.isConnected_and_dense_sdiff_of_sparse_fibres`
- `EuclideanGeometry.unitCube`, `EuclideanGeometry.closedBox`,
  `EuclideanGeometry.IsBoundedHalfSpacePolyhedron`
- `EuclideanGeometry.sawtooth`, `EuclideanGeometry.brehmBaseMap`
- `EuclideanGeometry.brehm_one_point_step`, `EuclideanGeometry.brehm_polyhedral_extension`
-/

@[expose] public section

open scoped RealInnerProductSpace

/-! ### Part A: Sparse-Fibre Nonseparation in Real Inner Product Spaces -/

namespace InnerProductSpace

section SparseFibre

private lemma isConnected_ball_sdiff_subsingleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : 1 < Module.rank ℝ E) {c : E} {r : ℝ} (hr : 0 < r)
    {T : Set E} (hT : T.Subsingleton) : IsConnected (Metric.ball c r \ T) := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hE)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hne : (Metric.ball c r \ T).Nonempty := by
    by_cases h1 : c ∈ T
    · let p₂ : E := c + ((r / 2) / ‖v‖) • v
      have hp₂ : p₂ ∈ Metric.ball c r := by
        rw [Metric.mem_ball, dist_eq_norm, show p₂ - c = ((r / 2) / ‖v‖) • v by simp [p₂],
          norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv_pos.le),
          div_mul_cancel₀ _ hv_pos.ne']; linarith
      have hneq : c ≠ p₂ := fun h ↦ hv ((smul_eq_zero.mp
        (by simpa [p₂] using (congrArg (· - c) h).symm)).resolve_left
          (div_pos (by linarith) hv_pos).ne')
      exact ⟨p₂, hp₂, fun h2 ↦ hneq (hT h1 h2)⟩
    · exact ⟨c, Metric.mem_ball_self hr, h1⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simpa using Metric.isConnected_ball hr
  rw [hT.eq_singleton_of_mem hp] at hne ⊢
  obtain ⟨x₀, hx₀⟩ := hne
  refine IsPathConnected.isConnected ⟨x₀, hx₀, fun a ha ↦ ?_⟩
  rcases eq_or_ne x₀ a with rfl | hne_xa
  · exact JoinedIn.refl hx₀
  by_cases hp_seg : p ∈ segment ℝ x₀ a
  swap
  · exact JoinedIn.of_segment_subset fun w hw ↦
      ⟨(convex_ball c r).segment_subset hx₀.1 ha.1 hw, fun hwp ↦ hp_seg (hwp ▸ hw)⟩
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank hE (sub_ne_zero.mpr hne_xa.symm)
  have hm_mem : (2 : ℝ)⁻¹ • (x₀ + a) ∈ Metric.ball c r := by
    simpa [smul_add] using convex_ball c r hx₀.1 ha.1
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hcont : Continuous fun t : ℝ ↦ (2 : ℝ)⁻¹ • (x₀ + a) + t • y :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.mp
    ((Metric.isOpen_ball.preimage hcont).mem_nhds (x := (0 : ℝ)) (by simpa using hm_mem))
  let ε : ℝ := δ / 2; have hε : 0 < ε := by positivity
  set z : E := (2 : ℝ)⁻¹ • (x₀ + a) + ε • y
  have hz_mem : z ∈ Metric.ball c r := hball_δ (show ε ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; dsimp only [ε]; linarith)
  obtain ⟨s, -, hps⟩ := (segment_eq_image' ℝ x₀ a).subset hp_seg; dsimp only at hps
  have hs_ne0 : s ≠ 0 := fun h0 ↦ hx₀.2 (by simpa [h0] using hps)
  have hs_ne1 : s ≠ 1 := fun h1 ↦ ha.2 (by simpa [h1] using hps)
  have hzero : ∀ α β : ℝ, α • (a - x₀) + β • y = 0 → α = 0 ∧ β = 0 := fun α β hrel ↦
    let hc := (Fintype.linearIndependent_iff.mp hy) ![α, β] (by simpa [Fin.sum_univ_two] using hrel)
    ⟨hc 0, hc 1⟩
  have hp_not_left : p ∉ segment ℝ x₀ z := fun hpz ↦ by
    obtain ⟨t, -, hpt⟩ := (segment_eq_image' ℝ x₀ z).subset hpz
    obtain ⟨h0, h1⟩ := hzero (s - t * 2⁻¹) (-(t * ε)) (by
      rw [← sub_eq_zero.mpr (hps.trans hpt.symm)]; simp only [z]; module)
    have ht0 : t = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hε.ne'
    exact hs_ne0 (by linarith)
  have hp_not_right : p ∉ segment ℝ z a := fun hpz ↦ by
    obtain ⟨t, -, hpt⟩ := (segment_eq_image' ℝ z a).subset hpz
    obtain ⟨h0, h1⟩ := hzero (s - 1 + (1 - t) * 2⁻¹) (-((1 - t) * ε)) (by
      rw [← sub_eq_zero.mpr (hps.trans hpt.symm)]; simp only [z]; module)
    have ht1 : 1 - t = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hε.ne'
    exact hs_ne1 (by linarith)
  exact JoinedIn.trans
    (JoinedIn.of_segment_subset (s := Metric.ball c r \ {p}) fun w hw ↦
      ⟨(convex_ball c r).segment_subset hx₀.1 hz_mem hw, fun hwp ↦ hp_not_left (hwp ▸ hw)⟩)
    (JoinedIn.of_segment_subset (s := Metric.ball c r \ {p}) fun w hw ↦
      ⟨(convex_ball c r).segment_subset hz_mem ha.1 hw, fun hwp ↦ hp_not_right (hwp ▸ hw)⟩)

private lemma exists_mem_ball_sdiff_of_sparse_fibres {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {W : Submodule ℝ H} (hW : Module.finrank ℝ W = 2)
    {S : Set H} (hS_sparse : ∀ x : H, (S ∩ (fun w : W ↦ x + (w : H)) '' Set.univ).Subsingleton)
    {c : H} {r : ℝ} (hr : 0 < r) : (Metric.ball c r \ S).Nonempty := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  have hrank : 1 < Module.rank ℝ W := by rw [← Module.finrank_eq_rank, hW]; norm_num
  let φ : W → H := fun w ↦ c + (w : H)
  have hT_sub : (φ ⁻¹' S).Subsingleton := fun w₁ hw₁ w₂ hw₂ ↦ Subtype.ext <| add_left_cancel <|
    hS_sparse c ⟨hw₁, ⟨w₁, Set.mem_univ _, rfl⟩⟩ ⟨hw₂, ⟨w₂, Set.mem_univ _, rfl⟩⟩
  obtain ⟨w, hw_ball, hw_not⟩ :=
    (isConnected_ball_sdiff_subsingleton hrank hr (c := (0 : W)) hT_sub).nonempty
  exact ⟨φ w, by simpa [Metric.mem_ball, dist_eq_norm, φ] using hw_ball, hw_not⟩

private lemma isConnected_ball_sdiff_of_sparse_fibres {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {W : Submodule ℝ H} (hW : Module.finrank ℝ W = 2)
    {O S : Set H} (hS_closed : ∃ F : Set H, IsClosed F ∧ S = O ∩ F)
    (hS_sparse : ∀ x : H, (S ∩ (fun w : W ↦ x + (w : H)) '' Set.univ).Subsingleton)
    {c : H} {r : ℝ} (hr : 0 < r) (hB : Metric.ball c r ⊆ O) :
    IsConnected (Metric.ball c r \ S) := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  have hrank : 1 < Module.rank ℝ W := by rw [← Module.finrank_eq_rank, hW]; norm_num
  have : W.HasOrthogonalProjection := inferInstance
  have : Wᗮ.HasOrthogonalProjection := inferInstance
  let P : H →L[ℝ] Wᗮ := Wᗮ.orthogonalProjectionOnto
  let B : Set H := Metric.ball c r; let U : Set H := B \ S
  obtain ⟨F, hF_closed, hSF⟩ := hS_closed
  have hU_open : IsOpen U := by
    have hEq : U = B \ F := Set.ext fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hF ↦ h2 (hSF ▸ ⟨hB h1, hF⟩)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun hS ↦ h2 (hSF ▸ hS).2⟩⟩
    exact hEq ▸ Metric.isOpen_ball.sdiff hF_closed
  have hP_open : IsOpenMap P := fun V hV ↦ Metric.isOpen_iff.mpr fun _ ⟨x, hxV, hx_eq⟩ ↦ by
    subst hx_eq; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV x hxV
    refine ⟨δ, hδ, fun q hq ↦ ⟨x + ((q - P x : Wᗮ) : H),
      hball (by simpa [Metric.mem_ball, dist_eq_norm] using hq), ?_⟩⟩
    have hPq : P ((q - P x : Wᗮ) : H) = q - P x := Subtype.ext <|
      Submodule.starProjection_eq_self_iff.mpr (q - P x).2
    simp only [map_add, hPq, add_sub_cancel]
  have hfibre_conn : ∀ q ∈ P '' B, IsConnected (U ∩ P ⁻¹' {q}) := by
    rintro _ ⟨x₀, hx₀B, rfl⟩
    let qH : H := (P x₀ : H); let cW : W := W.orthogonalProjectionOnto c; let cP : Wᗮ := P c
    have hPyth : ∀ w : W, ‖qH + (w : H) - c‖ ^ 2 = ‖P x₀ - cP‖ ^ 2 + ‖w - cW‖ ^ 2 := fun w ↦ by
      have hc : c = (cP : H) + (cW : H) := by
        simp [cP, cW, P, Submodule.starProjection_orthogonal_val]
      have hdec : qH + (w : H) - c = ((P x₀ - cP : Wᗮ) : H) + ((w - cW : W) : H) := by
        nth_rw 1 [hc]; simp only [qH, Submodule.coe_sub]; abel
      have horth : ⟪((P x₀ - cP : Wᗮ) : H), ((w - cW : W) : H)⟫ = 0 := by
        rw [real_inner_comm]; exact (P x₀ - cP).2 _ (w - cW).2
      rw [hdec, norm_add_sq_real, horth, mul_zero, add_zero]; rfl
    have hρ_pos : 0 < r ^ 2 - ‖P x₀ - cP‖ ^ 2 := by
      let w₀ : W := W.orthogonalProjectionOnto x₀; have hP0 := hPyth w₀
      rw [show qH + (w₀ : H) = x₀ by simp [qH, w₀, P, Submodule.starProjection_orthogonal_val]]
        at hP0
      have hlt : ‖x₀ - c‖ < r := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx₀B
      nlinarith [norm_nonneg (x₀ - c), sq_nonneg ‖w₀ - cW‖]
    let ρ : ℝ := Real.sqrt (r ^ 2 - ‖P x₀ - cP‖ ^ 2); let φ : W → H := fun w ↦ qH + (w : H)
    have hT_sub : (φ ⁻¹' S).Subsingleton := fun w₁ hw₁ w₂ hw₂ ↦ Subtype.ext <| add_left_cancel <|
      hS_sparse qH ⟨hw₁, ⟨w₁, Set.mem_univ _, rfl⟩⟩ ⟨hw₂, ⟨w₂, Set.mem_univ _, rfl⟩⟩
    have himg : φ '' (Metric.ball cW ρ \ φ ⁻¹' S) = U ∩ P ⁻¹' {P x₀} := Set.ext fun z ↦ by
      refine ⟨?_, ?_⟩
      · rintro ⟨w, ⟨hwB, hwS⟩, rfl⟩; refine ⟨⟨?_, hwS⟩, Subtype.ext ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm] at hwB ⊢
          have hsq : ‖w - cW‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg (w - cW)]
          rw [Real.sq_sqrt hρ_pos.le] at hsq; nlinarith [hPyth w, norm_nonneg (φ w - c)]
        · change Wᗮ.starProjection (qH + (w : H)) = qH
          rw [map_add, Submodule.starProjection_eq_self_iff.mpr (P x₀).2,
            Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr w.2,
            sub_self, add_zero]
      · rintro ⟨⟨hzB, hzS⟩, hzP⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff] at hzP
        let w : W := W.orthogonalProjectionOnto z
        have hφw : qH + (w : H) = z := by
          have : (P z : H) + (w : H) = z := by simp [P, w, Submodule.starProjection_orthogonal_val]
          simpa [qH, hzP] using this
        refine ⟨w, ⟨?_, by simpa [Set.mem_preimage, φ, hφw] using hzS⟩, hφw⟩
        rw [Metric.mem_ball, dist_eq_norm] at hzB ⊢; have hPy := hPyth w; rw [hφw] at hPy
        have hsq : ‖w - cW‖ ^ 2 < ρ ^ 2 := by
          rw [Real.sq_sqrt hρ_pos.le]; nlinarith [norm_nonneg (z - c)]
        nlinarith [norm_nonneg (w - cW), Real.sqrt_pos.mpr hρ_pos]
    rw [← himg]
    exact (isConnected_ball_sdiff_subsingleton hrank (Real.sqrt_pos.mpr hρ_pos) hT_sub).image
      φ (continuous_const.add continuous_subtype_val).continuousOn
  have hPU_eq : P '' U = P '' B := Set.Subset.antisymm (Set.image_mono Set.sdiff_subset)
    fun q hq ↦ by obtain ⟨z, hzU, hzP⟩ := (hfibre_conn q hq).nonempty; exact ⟨z, hzU, hzP⟩
  have hPU_pre : IsPreconnected (P '' U) :=
    hPU_eq ▸ ((convex_ball c r).linear_image P.toLinearMap).isPreconnected
  refine ⟨exists_mem_ball_sdiff_of_sparse_fibres hW hS_sparse hr, fun V₁ V₂ hV₁ hV₂ hsub h1 h2 ↦ ?_⟩
  have hPU_sub : P '' U ⊆ P '' (U ∩ V₁) ∪ P '' (U ∩ V₂) := fun _ ⟨x, hxU, hx⟩ ↦
    hx ▸ (hsub hxU).imp (fun h ↦ ⟨x, ⟨hxU, h⟩, rfl⟩) (fun h ↦ ⟨x, ⟨hxU, h⟩, rfl⟩)
  obtain ⟨x₁, hx₁U, hx₁V₁⟩ := h1; obtain ⟨x₂, hx₂U, hx₂V₂⟩ := h2
  obtain ⟨q, hqPU, ⟨a₁, ⟨ha₁U, ha₁V₁⟩, hPa₁⟩, ⟨a₂, ⟨ha₂U, ha₂V₂⟩, hPa₂⟩⟩ :=
    hPU_pre _ _ (hP_open _ (hU_open.inter hV₁)) (hP_open _ (hU_open.inter hV₂)) hPU_sub
      ⟨P x₁, ⟨x₁, hx₁U, rfl⟩, ⟨x₁, ⟨hx₁U, hx₁V₁⟩, rfl⟩⟩
      ⟨P x₂, ⟨x₂, hx₂U, rfl⟩, ⟨x₂, ⟨hx₂U, hx₂V₂⟩, rfl⟩⟩
  obtain ⟨z, ⟨hzU, -⟩, hz12⟩ := (hfibre_conn q (hPU_eq ▸ hqPU)).isPreconnected V₁ V₂ hV₁ hV₂
    (fun x hx ↦ hsub hx.1) ⟨a₁, ⟨ha₁U, hPa₁⟩, ha₁V₁⟩ ⟨a₂, ⟨ha₂U, hPa₂⟩, ha₂V₂⟩
  exact ⟨z, hzU, hz12⟩

/-- **Sparse-fibre nonseparation**: let `H` be a real inner product space, `W ⊆ H` a `2`-dimensional
linear subspace, `O ⊆ H` a connected open set, and `S ⊆ O` a relatively closed subset meeting
every affine plane parallel to `W` in at most one point. Then `O \ S` is connected and dense
in `O`. -/
theorem isConnected_and_dense_sdiff_of_sparse_fibres {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {W : Submodule ℝ H} (hW : Module.finrank ℝ W = 2)
    {O S : Set H} (hO_open : IsOpen O) (hO_conn : IsConnected O)
    (hS_closed : ∃ F : Set H, IsClosed F ∧ S = O ∩ F)
    (hS_sparse : ∀ x : H, (S ∩ (fun w : W ↦ x + (w : H)) '' Set.univ).Subsingleton) :
    IsConnected (O \ S) ∧ O ⊆ closure (O \ S) := by
  have hdense : O ⊆ closure (O \ S) := fun x hxO ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO_open x hxO
    obtain ⟨y, hyB, hyS⟩ := exists_mem_ball_sdiff_of_sparse_fibres hW hS_sparse (lt_min hε hδ)
    exact ⟨y, ⟨hball (Metric.ball_subset_ball (min_le_right _ _) hyB), hyS⟩,
      by rw [dist_comm]; exact lt_of_lt_of_le (Metric.mem_ball.mp hyB) (min_le_left _ _)⟩
  have hne : (O \ S).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hO_conn.nonempty
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO_open x₀ hx₀
    obtain ⟨y, hyB, hyS⟩ := exists_mem_ball_sdiff_of_sparse_fibres hW hS_sparse hr
    exact ⟨y, hball hyB, hyS⟩
  obtain ⟨F, hF_closed, hSF⟩ := hS_closed
  have hOS_open : IsOpen (O \ S) := by
    have hEq : O \ S = O \ F := Set.ext fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hF ↦ h2 (hSF ▸ ⟨h1, hF⟩)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun hS ↦ h2 (hSF ▸ hS).2⟩⟩
    exact hEq ▸ hO_open.sdiff hF_closed
  refine ⟨⟨hne, fun V₁ V₂ hV₁ hV₂ hOS_sub hOV₁ hOV₂ ↦ ?_⟩, hdense⟩; by_contra hdisj
  let mkW : Set H → Set H :=
    fun V ↦ {x ∈ O | ∃ r > 0, Metric.ball x r ⊆ O ∧ Metric.ball x r \ S ⊆ V}
  have hW_open : ∀ V, IsOpen (mkW V) := fun V ↦
    Metric.isOpen_iff.mpr fun x ⟨_, r, hr, hBO, hBV⟩ ↦ by
      refine ⟨r, hr, fun y hy ↦ ⟨hBO hy, r - dist y x, sub_pos.mpr (Metric.mem_ball.mp hy), ?_, ?_⟩⟩
      all_goals
        have hsub : Metric.ball y (r - dist y x) ⊆ Metric.ball x r := fun z hz ↦ by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x]
      · exact hsub.trans hBO
      · exact (Set.sdiff_subset_sdiff_left hsub).trans hBV
  have hOW : ∀ V, IsOpen V → ((O \ S) ∩ V).Nonempty → (O ∩ mkW V).Nonempty := by
    rintro V hV ⟨x, ⟨hxO, hxS⟩, hxV⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hOS_open.inter hV) x ⟨⟨hxO, hxS⟩, hxV⟩
    exact ⟨x, hxO, hxO, r, hr, fun z hz ↦ (hball hz).1.1, fun z hz ↦ (hball hz.1).2⟩
  have hO_sub : O ⊆ mkW V₁ ∪ mkW V₂ := fun x hxO ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO_open x hxO
    have hB_conn :=
      isConnected_ball_sdiff_of_sparse_fibres hW ⟨F, hF_closed, hSF⟩ hS_sparse hr hball
    have hB_sub : Metric.ball x r \ S ⊆ V₁ ∪ V₂ := (Set.sdiff_subset_sdiff_left hball).trans hOS_sub
    by_cases h1 : ((Metric.ball x r \ S) ∩ V₁).Nonempty
    · by_cases h2 : ((Metric.ball x r \ S) ∩ V₂).Nonempty
      · obtain ⟨z, hzB, hz12⟩ := hB_conn.isPreconnected V₁ V₂ hV₁ hV₂ hB_sub h1 h2
        exact False.elim (hdisj ⟨z, ⟨hball hzB.1, hzB.2⟩, hz12⟩)
      · exact Or.inl ⟨hxO, r, hr, hball, fun z hz ↦ (hB_sub hz).resolve_right fun h ↦ h2 ⟨z, hz, h⟩⟩
    · exact Or.inr ⟨hxO, r, hr, hball, fun z hz ↦ (hB_sub hz).resolve_left fun h ↦ h1 ⟨z, hz, h⟩⟩
  obtain ⟨x, -, ⟨-, r₁, hr₁, hB₁O, hB₁V₁⟩, ⟨-, r₂, hr₂, -, hB₂V₂⟩⟩ :=
    hO_conn.isPreconnected (mkW V₁) (mkW V₂) (hW_open V₁) (hW_open V₂) hO_sub
      (hOW V₁ hV₁ hOV₁) (hOW V₂ hV₂ hOV₂)
  obtain ⟨y, hyB, hyS⟩ := exists_mem_ball_sdiff_of_sparse_fibres hW hS_sparse (lt_min hr₁ hr₂)
  exact hdisj ⟨y, ⟨hB₁O (Metric.ball_subset_ball (min_le_left _ _) hyB), hyS⟩,
    hB₁V₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hyB, hyS⟩,
    hB₂V₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hyB, hyS⟩⟩

end SparseFibre

end InnerProductSpace

/-! ### Part B: Core Constructive Brehm Extension Theorem -/

namespace EuclideanGeometry

section Polyhedra

/-- The closed unit lattice cube `[k i, k i + 1]` in `EuclideanSpace ℝ (Fin m)`. -/
def unitCube {m : ℕ} (k : Fin m → ℤ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, (k i : ℝ) ≤ x i ∧ x i ≤ (k i : ℝ) + 1}

lemma unitCube_def {m : ℕ} (k : Fin m → ℤ) :
    unitCube k = {x | ∀ i : Fin m, (k i : ℝ) ≤ x i ∧ x i ≤ (k i : ℝ) + 1} := rfl

/-- Membership characterization of `unitCube`. -/
lemma mem_unitCube_iff {m : ℕ} {k : Fin m → ℤ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ unitCube k ↔ ∀ i : Fin m, (k i : ℝ) ≤ x i ∧ x i ≤ (k i : ℝ) + 1 := Iff.rfl

/-- The symmetric closed box `[-N, N]^m` in `EuclideanSpace ℝ (Fin m)`. -/
def closedBox {m : ℕ} (N : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)}

lemma closedBox_def {m : ℕ} (N : ℕ) :
    closedBox (m := m) N = {x | ∀ i : Fin m, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ)} := rfl

/-- Membership characterization of `closedBox`. -/
lemma mem_closedBox_iff {m : ℕ} {N : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ closedBox N ↔ ∀ i : Fin m, -(N : ℝ) ≤ x i ∧ x i ≤ (N : ℝ) := Iff.rfl

/-- A subset of `EuclideanSpace ℝ (Fin m)` is a bounded half-space polyhedron if it is bounded
and equals a finite intersection of closed half-spaces `{x | ⟪a, x⟫ ≤ b}`. -/
def IsBoundedHalfSpacePolyhedron {m : ℕ} (P : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  Bornology.IsBounded P ∧
    ∃ ℋ : Finset (EuclideanSpace ℝ (Fin m) × ℝ), P = ⋂ h ∈ ℋ, {x | ⟪h.1, x⟫ ≤ h.2}

/-- Unfolding characterization of `IsBoundedHalfSpacePolyhedron`. -/
lemma isBoundedHalfSpacePolyhedron_def {m : ℕ} (P : Set (EuclideanSpace ℝ (Fin m))) :
    IsBoundedHalfSpacePolyhedron P ↔ Bornology.IsBounded P ∧
      ∃ ℋ : Finset (EuclideanSpace ℝ (Fin m) × ℝ), P = ⋂ h ∈ ℋ, {x | ⟪h.1, x⟫ ≤ h.2} := Iff.rfl

/-- Every bounded half-space polyhedron is bounded. -/
lemma IsBoundedHalfSpacePolyhedron.isBounded {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hP : IsBoundedHalfSpacePolyhedron P) : Bornology.IsBounded P := hP.1

/-- Every bounded half-space polyhedron is closed. -/
lemma IsBoundedHalfSpacePolyhedron.isClosed {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hP : IsBoundedHalfSpacePolyhedron P) : IsClosed P := by
  obtain ⟨-, ℋ, rfl⟩ := hP
  exact isClosed_biInter fun _ _ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Intersecting a bounded half-space polyhedron with a closed half-space yields a bounded
half-space polyhedron. -/
lemma IsBoundedHalfSpacePolyhedron.inter_halfSpace {m : ℕ} {P : Set (EuclideanSpace ℝ (Fin m))}
    (hP : IsBoundedHalfSpacePolyhedron P) (a : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    IsBoundedHalfSpacePolyhedron (P ∩ {x | ⟪a, x⟫ ≤ b}) := by
  classical
  obtain ⟨hbdd, ℋ, rfl⟩ := hP
  exact ⟨hbdd.subset Set.inter_subset_left, insert (a, b) ℋ,
    by ext x; simp [Set.mem_iInter, and_comm]⟩

private lemma isBoundedHalfSpacePolyhedron_box {m : ℕ} (lo hi : Fin m → ℝ) :
    IsBoundedHalfSpacePolyhedron {x : EuclideanSpace ℝ (Fin m) | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} := by
  classical
  refine ⟨(Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨Real.sqrt (∑ i : Fin m, (max |lo i| |hi i|) ^ 2), fun x hx ↦ ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hxi : |x i| ≤ max |lo i| |hi i| := abs_le.mpr
      ⟨by linarith [(hx i).1, neg_abs_le (lo i), le_max_left |lo i| |hi i|],
       by linarith [(hx i).2, le_abs_self (hi i), le_max_right |lo i| |hi i|]⟩
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxi 2
  · refine ⟨(Finset.univ.image fun i : Fin m ↦ (EuclideanSpace.single i (1 : ℝ), hi i)) ∪
      (Finset.univ.image fun i : Fin m ↦ (EuclideanSpace.single i (-1 : ℝ), -lo i)),
      Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun hx h hh ↦ hh.elim
      (fun ⟨i, hi'⟩ ↦ hi' ▸ by simpa [EuclideanSpace.inner_single_left] using (hx i).2)
      (fun ⟨i, hi'⟩ ↦ hi' ▸ by
        simp only [EuclideanSpace.inner_single_left, conj_trivial, neg_mul, one_mul]
        linarith [(hx i).1]), fun hx i ↦ ?_⟩
    have hhi := hx (EuclideanSpace.single i 1, hi i) (Or.inl ⟨i, rfl⟩)
    have hlo := hx (EuclideanSpace.single i (-1), -lo i) (Or.inr ⟨i, rfl⟩)
    simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul, neg_mul] at hhi hlo
    exact ⟨by linarith, hhi⟩

/-- Every lattice unit cube is a bounded half-space polyhedron. -/
lemma isBoundedHalfSpacePolyhedron_unitCube {m : ℕ} (k : Fin m → ℤ) :
    IsBoundedHalfSpacePolyhedron (unitCube k) :=
  isBoundedHalfSpacePolyhedron_box (fun i ↦ (k i : ℝ)) (fun i ↦ (k i : ℝ) + 1)

/-- Every symmetric closed box `[-N, N]^m` is a bounded half-space polyhedron. -/
lemma isBoundedHalfSpacePolyhedron_closedBox {m : ℕ} (N : ℕ) :
    IsBoundedHalfSpacePolyhedron (closedBox (m := m) N) :=
  isBoundedHalfSpacePolyhedron_box (fun _ ↦ -(N : ℝ)) (fun _ ↦ (N : ℝ))

/-- Monotonicity of `closedBox` in the side-length parameter `N`. -/
lemma closedBox_mono {m : ℕ} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    closedBox (m := m) N₁ ⊆ closedBox N₂ := fun _ hx i ↦
  ⟨by linarith [(hx i).1, (Nat.cast_le.mpr h : (N₁ : ℝ) ≤ N₂)],
   by linarith [(hx i).2, (Nat.cast_le.mpr h : (N₁ : ℝ) ≤ N₂)]⟩

/-- The Euclidean closed ball of radius `N` around `0` is contained in `closedBox N`. -/
lemma closedBall_subset_closedBox {m : ℕ} {N : ℕ} :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) N ⊆ closedBox N := fun x hx i ↦ by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hcoord : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact abs_le.mp (hcoord.trans hx)

/-- There exists a bounded half-space polyhedron in `EuclideanSpace ℝ (Fin 2)`. -/
lemma exists_isBoundedHalfSpacePolyhedron :
    ∃ P : Set (EuclideanSpace ℝ (Fin 2)), IsBoundedHalfSpacePolyhedron P :=
  ⟨unitCube 0, isBoundedHalfSpacePolyhedron_unitCube 0⟩

/-- Not every subset of `EuclideanSpace ℝ (Fin 2)` is a bounded half-space polyhedron. -/
lemma exists_not_isBoundedHalfSpacePolyhedron :
    ∃ P : Set (EuclideanSpace ℝ (Fin 2)), ¬ IsBoundedHalfSpacePolyhedron P := ⟨Set.univ, fun h ↦ by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.mp h.1
  have hpos : 0 < max R 0 + 1 := by linarith [le_max_right R 0]
  have hx := hR (Set.mem_univ (EuclideanSpace.single 0 (max R 0 + 1)))
  simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.single, PiLp.norm_single,
    Real.norm_eq_abs, abs_of_pos hpos] at hx
  linarith [le_max_left R 0]⟩

private lemma exists_unitCube_mem_of_mem_closedBox {m : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ closedBox N) :
    ∃ k : Fin m → ℤ, (∀ i, -(N : ℤ) ≤ k i ∧ k i < N) ∧ x ∈ unitCube k := by
  classical
  refine ⟨fun i ↦ if x i < N then ⌊x i⌋ else (N : ℤ) - 1, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only; split_ifs with h
    · exact ⟨Int.le_floor.mpr (by simpa using (hx i).1), Int.floor_lt.mpr (by simpa using h)⟩
    · omega
  · dsimp only; split_ifs with h
    · exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    · rw [le_antisymm (hx i).2 (not_lt.mp h)]; push_cast; exact ⟨by linarith, by linarith⟩

private lemma disjoint_unitCube_of_not_subset_closedBox {m : ℕ} {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : ∀ x ∈ S, ‖x‖ < (N : ℝ))
    {k : Fin m → ℤ} (hk : ¬ (unitCube k ⊆ closedBox N)) : Disjoint (unitCube k) S :=
  Set.disjoint_left.mpr fun x hxk hxS ↦ by
    have hex : ∃ i : Fin m, k i < -(N : ℤ) ∨ (N : ℤ) ≤ k i := by
      by_contra hall; push Not at hall; refine hk fun z hz i ↦
        ⟨((by exact_mod_cast (hall i).1 : -(N : ℝ) ≤ (k i : ℝ))).trans (hz i).1,
         (hz i).2.trans (by exact_mod_cast (Int.add_one_le_iff.mpr (hall i).2))⟩
    obtain ⟨i, hi | hi⟩ := hex <;>
      have hcoord : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    · have h1 : (k i : ℝ) + 1 ≤ -(N : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hi)
      linarith [(hxk i).2, neg_abs_le (x i), hS x hxS]
    · have h1 : (N : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hi
      linarith [(hxk i).1, le_abs_self (x i), hS x hxS]

end Polyhedra

section BaseMap

/-- The `2`-periodic `1`-Lipschitz triangle wave taking values in `[0, 1]`. -/
noncomputable def sawtooth (t : ℝ) : ℝ :=
  if ⌊t⌋ % 2 = 0 then t - (⌊t⌋ : ℝ) else (⌊t⌋ : ℝ) + 1 - t

/-- Unfolding characterization of `sawtooth`. -/
lemma sawtooth_def (t : ℝ) :
    sawtooth t = if ⌊t⌋ % 2 = 0 then t - (⌊t⌋ : ℝ) else (⌊t⌋ : ℝ) + 1 - t := rfl

/-- `sawtooth` is everywhere nonnegative. -/
lemma sawtooth_nonneg (t : ℝ) : 0 ≤ sawtooth t := by
  rw [sawtooth_def]; split_ifs <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]

/-- `sawtooth` is everywhere bounded above by `1`. -/
lemma sawtooth_le_one (t : ℝ) : sawtooth t ≤ 1 := by
  rw [sawtooth_def]; split_ifs <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]

/-- On every unit interval `[k, k + 1]`, `sawtooth` coincides with `t - k` or `k + 1 - t`
according to the parity of `k`. -/
lemma sawtooth_eq_of_mem_Icc {k : ℤ} {t : ℝ} (ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    sawtooth t = if k % 2 = 0 then t - (k : ℝ) else (k : ℝ) + 1 - t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [sawtooth_def, show ⌊(k : ℝ) + 1⌋ = k + 1 by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]
  · rw [sawtooth_def, Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩]

private lemma abs_sawtooth_sub_le_of_le {a b : ℝ} (hab : a ≤ b) :
    |sawtooth a - sawtooth b| ≤ b - a := by
  have hcell : ∀ k : ℤ, ∀ x y : ℝ, x ≤ y → x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) →
      y ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) → |sawtooth x - sawtooth y| ≤ y - x :=
    fun k x y hxy hx hy ↦ by
      rw [sawtooth_eq_of_mem_Icc hx, sawtooth_eq_of_mem_Icc hy]; split_ifs
      · rw [show x - (k : ℝ) - (y - (k : ℝ)) = -(y - x) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hxy)]
      · rw [show (k : ℝ) + 1 - x - ((k : ℝ) + 1 - y) = y - x by ring,
          abs_of_nonneg (sub_nonneg.mpr hxy)]
  have haux : ∀ n : ℕ, ∀ x y : ℝ, x ≤ y → (⌊y⌋ - ⌊x⌋).toNat = n →
      |sawtooth x - sawtooth y| ≤ y - x := fun n ↦ by
    induction n with
    | zero =>
      intro x y hxy hn; have hfl : ⌊x⌋ = ⌊y⌋ := by have := Int.floor_mono hxy; omega
      exact hcell ⌊x⌋ x y hxy ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
        (hfl ▸ ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩)
    | succ n ih =>
      intro x y hxy hn; let c : ℝ := (⌊x⌋ : ℝ) + 1
      have hxc : x ≤ c := (Int.lt_floor_add_one x).le
      have hcy : c ≤ y := ((by push_cast [c]; ring : c = ((⌊x⌋ + 1 : ℤ) : ℝ)).trans_le
        (Int.cast_le.mpr (Int.add_one_le_iff.mpr (by omega)))).trans (Int.floor_le y)
      have hflc : ⌊c⌋ = ⌊x⌋ + 1 := by
        rw [show c = ((⌊x⌋ + 1 : ℤ) : ℝ) by push_cast [c]; ring, Int.floor_intCast]
      have h1 := hcell ⌊x⌋ x c hxc ⟨Int.floor_le x, hxc⟩ ⟨by linarith, le_rfl⟩
      have h2 := ih c y hcy (by rw [hflc]; omega)
      exact (by ring_nf : |sawtooth x - sawtooth y| =
        |(sawtooth x - sawtooth c) + (sawtooth c - sawtooth y)|).trans_le
        ((abs_add_le _ _).trans (by linarith))
  exact haux (⌊b⌋ - ⌊a⌋).toNat a b hab rfl

/-- `sawtooth` is `1`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_sawtooth : LipschitzWith 1 sawtooth :=
  lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total a b with hab | hba
    · exact (abs_sawtooth_sub_le_of_le hab).trans
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)])
    · rw [abs_sub_comm]
      exact (abs_sawtooth_sub_le_of_le hba).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hba)])

/-- The coordinatewise periodic sawtooth base map on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def brehmBaseMap (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ sawtooth (x i)

/-- Unfolding characterization of `brehmBaseMap`. -/
lemma brehmBaseMap_def (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    brehmBaseMap m x = WithLp.toLp 2 fun i ↦ sawtooth (x i) := rfl

@[simp, grind =]
lemma brehmBaseMap_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    brehmBaseMap m x i = sawtooth (x i) := rfl

/-- `brehmBaseMap m` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin m)`. -/
lemma lipschitzWith_brehmBaseMap (m : ℕ) : LipschitzWith 1 (brehmBaseMap m) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi : |sawtooth (x i) - sawtooth (y i)| ≤ |x i - y i| := by
      simpa [Real.dist_eq] using lipschitzWith_sawtooth.dist_le_mul (x i) (y i)
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2

/-- `brehmBaseMap m` is globally bounded in norm by `√m`. -/
lemma norm_brehmBaseMap_le (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖brehmBaseMap m x‖ ≤ Real.sqrt m := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt <|
    (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by simp)
  rw [brehmBaseMap_apply, Real.norm_eq_abs, abs_of_nonneg (sawtooth_nonneg (x i))]
  nlinarith [sawtooth_nonneg (x i), sawtooth_le_one (x i)]

/-- On every lattice unit cube `unitCube k`, `brehmBaseMap m` agrees with an affine isometry. -/
lemma exists_isometryEquiv_eqOn_brehmBaseMap_unitCube {m : ℕ} (k : Fin m → ℤ) :
    ∃ e : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m),
      Set.EqOn (brehmBaseMap m) e (unitCube k) := by
  let fwd : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ if k i % 2 = 0 then x i - (k i : ℝ) else (k i : ℝ) + 1 - x i
  let inv : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun y ↦ WithLp.toLp 2 fun i ↦ if k i % 2 = 0 then y i + (k i : ℝ) else (k i : ℝ) + 1 - y i
  have hiso : Isometry fwd := isometry_iff_dist_eq.mpr fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [fwd, PiLp.sub_apply, Real.norm_eq_abs]; split_ifs
    · ring_nf
    · rw [show (k i : ℝ) + 1 - x i - ((k i : ℝ) + 1 - y i) = -(x i - y i) by ring, abs_neg]
  exact ⟨⟨⟨fwd, inv, fun x ↦ by ext i; simp only [inv, fwd]; split_ifs <;> ring,
    fun y ↦ by ext i; simp only [inv, fwd]; split_ifs <;> ring⟩, hiso⟩,
    fun x hx ↦ by ext i; exact sawtooth_eq_of_mem_Icc (hx i)⟩

end BaseMap

section BrehmStep

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

private noncomputable def hyperplaneRefl {m : ℕ} (p₀ r₀ : E m) : E m ≃ᵢ E m := by
  let u := p₀ - r₀; let m₀ := (2 : ℝ)⁻¹ • (p₀ + r₀)
  let fwd : E m → E m := fun z ↦ z - (2 * ⟪u, z - m₀⟫ / ‖u‖ ^ 2) • u
  have hinv : Function.Involutive fwd := fun z ↦ by
    by_cases hu : u = 0
    · simp [fwd, hu]
    · have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      have hinn : ⟪u, fwd z - m₀⟫ = -⟪u, z - m₀⟫ := by
        rw [show fwd z - m₀ = (z - m₀) - (2 * ⟪u, z - m₀⟫ / ‖u‖ ^ 2) • u by simp only [fwd]; abel,
          inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]
        ring
      simp only [fwd, hinn, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hiso : Isometry fwd := isometry_iff_dist_eq.mpr fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    by_cases hu : u = 0
    · simp [fwd, hu]
    · have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      have hdiff : fwd x - fwd y = (x - y) - (2 * ⟪u, x - y⟫ / ‖u‖ ^ 2) • u := by
        rw [show ⟪u, x - y⟫ = ⟪u, x - m₀⟫ - ⟪u, y - m₀⟫ by
          rw [← inner_sub_right, sub_sub_sub_cancel_right]]; simp only [fwd]; module
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
        real_inner_comm (x - y) u]; field_simp [hu2]; ring
  exact ⟨⟨fwd, fwd, hinv, hinv⟩, hiso⟩

private lemma hyperplaneRefl_p0 {m : ℕ} {p₀ r₀ : E m} (hr : r₀ ≠ p₀) :
    hyperplaneRefl p₀ r₀ p₀ = r₀ := by
  have hu2 : ‖p₀ - r₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr.symm))
  change p₀ - (2 * ⟪p₀ - r₀, p₀ - (2 : ℝ)⁻¹ • (p₀ + r₀)⟫ / ‖p₀ - r₀‖ ^ 2) • (p₀ - r₀) = r₀
  rw [show p₀ - (2 : ℝ)⁻¹ • (p₀ + r₀) = (2 : ℝ)⁻¹ • (p₀ - r₀) by module, inner_smul_right,
    real_inner_self_eq_norm_sq, show 2 * ((2 : ℝ)⁻¹ * ‖p₀ - r₀‖ ^ 2) / ‖p₀ - r₀‖ ^ 2 = 1 by
      field_simp [hu2]; exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr.symm)),
    one_smul, sub_sub_cancel]

private lemma hyperplaneRefl_fix {m : ℕ} {p₀ r₀ y : E m}
    (hy : ⟪p₀ - r₀, y⟫ = (‖p₀‖ ^ 2 - ‖r₀‖ ^ 2) / 2) : hyperplaneRefl p₀ r₀ y = y := by
  change y - (2 * ⟪p₀ - r₀, y - (2 : ℝ)⁻¹ • (p₀ + r₀)⟫ / ‖p₀ - r₀‖ ^ 2) • (p₀ - r₀) = y
  have hpm : ⟪p₀ - r₀, p₀ + r₀⟫ = ‖p₀‖ ^ 2 - ‖r₀‖ ^ 2 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm r₀ p₀]; ring
  rw [show ⟪p₀ - r₀, y - (2 : ℝ)⁻¹ • (p₀ + r₀)⟫ = 0 by
      rw [inner_sub_right, inner_smul_right, hpm, hy]; ring,
    mul_zero, zero_div, zero_smul, sub_zero]

private lemma isometryEquiv_combo {m : ℕ} (e : E m ≃ᵢ E m) (t : ℝ) (x y : E m) :
    e ((1 - t) • x + t • y) = (1 - t) • e x + t • e y := by
  have hL : ∀ z, e z = e.toRealLinearIsometryEquiv z + e 0 := fun z ↦ by
    rw [e.toRealLinearIsometryEquiv_apply z, sub_add_cancel]
  rw [hL ((1 - t) • x + t • y), map_add, map_smul, map_smul, hL x, hL y]; module

private lemma norm_combo_sq {m : ℕ} (t : ℝ) (a b : E m) :
    ‖(1 - t) • a + t • b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖b - a‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_comm b a]; ring

private lemma eq_combo_of_lipschitz_ray {m : ℕ} {f : E m → E m} (hf : LipschitzWith 1 f)
    {p₀ q₀ y : E m} (hy : ‖f y - q₀‖ = ‖y - p₀‖) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : ‖f ((1 - t) • p₀ + t • y) - q₀‖ ≤ ‖((1 - t) • p₀ + t • y) - p₀‖) :
    f ((1 - t) • p₀ + t • y) = (1 - t) • q₀ + t • f y := by
  set z := (1 - t) • p₀ + t • y; let a := f z - q₀; let b := f y - f z
  have ha : ‖a‖ ≤ t * ‖y - p₀‖ := by
    simpa [a, show z - p₀ = t • (y - p₀) by simp only [z]; module, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0] using hz
  have hb : ‖b‖ ≤ (1 - t) * ‖y - p₀‖ := by
    simpa [b, show y - z = (1 - t) • (y - p₀) by simp only [z]; module, dist_eq_norm, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)] using hf.dist_le_mul y z
  have hle : ‖(1 - t) • a - t • b‖ ^ 2 ≤ 0 := by
    have ha2 : ‖a‖ ^ 2 ≤ (t * ‖y - p₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hb2 : ‖b‖ ^ 2 ≤ ((1 - t) * ‖y - p₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hid : ‖(1 - t) • a - t • b‖ ^ 2 =
        (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a + b‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        conj_trivial]; ring
    rw [hid, show a + b = f y - q₀ by simp only [a, b]; abel, hy]; nlinarith [sub_nonneg.mpr ht1]
  exact sub_eq_zero.mp <|
    (show f z - ((1 - t) • q₀ + t • f y) = (1 - t) • a - t • b by simp only [a, b]; module).trans
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))

private lemma exists_cone_polyhedron {m : ℕ} {Q : Set (E m)}
    (hQ : IsBoundedHalfSpacePolyhedron Q) {p₀ r₀ : E m} (hr : r₀ ≠ p₀)
    (hne : ∃ y ∈ Q, ⟪p₀ - r₀, y⟫ = (‖p₀‖ ^ 2 - ‖r₀‖ ^ 2) / 2) :
    ∃ C : Set (E m), IsBoundedHalfSpacePolyhedron C ∧
      ∀ x, x ∈ C ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Q,
        ⟪p₀ - r₀, y⟫ = (‖p₀‖ ^ 2 - ‖r₀‖ ^ 2) / 2 ∧ x = (1 - t) • p₀ + t • y := by
  classical
  obtain ⟨hbdd, ℋ, rfl⟩ := hQ; obtain ⟨y₀, hy₀Q, hy₀H⟩ := hne
  let u : E m := p₀ - r₀; have hu : u ≠ 0 := sub_ne_zero.mpr hr.symm
  let d : ℝ := ‖u‖ ^ 2 / 2; have hd : 0 < d := by positivity
  have hd_eq : ⟪u, p₀⟫ - (‖p₀‖ ^ 2 - ‖r₀‖ ^ 2) / 2 = d := by
    have := norm_sub_sq_real p₀ r₀
    have hcomm : ⟪r₀, p₀⟫ = ⟪p₀, r₀⟫ := real_inner_comm p₀ r₀
    simp only [u, d, inner_sub_left, real_inner_self_eq_norm_sq, hcomm]; linarith
  let t : E m → ℝ := fun x ↦ ⟪u, p₀ - x⟫ / d
  let ℋ_cone : Finset (E m × ℝ) := insert (u, ⟪u, p₀⟫) (insert (-u, d - ⟪u, p₀⟫)
    (ℋ.image fun h ↦
      let c := (h.2 - ⟪h.1, p₀⟫) / d; (h.1 + c • u, ⟪h.1, p₀⟫ + c * ⟪u, p₀⟫)))
  let C : Set (E m) := ⋂ h ∈ ℋ_cone, {x | ⟪h.1, x⟫ ≤ h.2}
  have hmem_C : ∀ x, x ∈ C ↔
      0 ≤ t x ∧ t x ≤ 1 ∧ ∀ h ∈ ℋ, ⟪h.1, x - p₀⟫ ≤ t x * (h.2 - ⟪h.1, p₀⟫) := fun x ↦ by
    simp only [C, ℋ_cone, Set.mem_iInter, Finset.mem_insert, Finset.mem_image, Set.mem_ofPred_eq]
    have hmul : ∀ h : E m × ℝ, (⟪u, p₀⟫ - ⟪u, x⟫) / d * (h.2 - ⟪h.1, p₀⟫) =
        (h.2 - ⟪h.1, p₀⟫) / d * (⟪u, p₀⟫ - ⟪u, x⟫) := fun _ ↦ by ring
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have h1 : ⟪u, x⟫ ≤ ⟪u, p₀⟫ := hx (u, ⟪u, p₀⟫) (Or.inl rfl)
      have h2 : -⟪u, x⟫ ≤ d - ⟪u, p₀⟫ := by
        simpa [inner_neg_left] using hx (-u, d - ⟪u, p₀⟫) (Or.inr (Or.inl rfl))
      refine ⟨by dsimp only [t]; rw [inner_sub_right]; exact div_nonneg (by linarith) hd.le,
        by dsimp only [t]; rw [inner_sub_right, div_le_one hd]; linarith, fun h hh ↦ ?_⟩
      have h3 := hx _ (Or.inr (Or.inr ⟨h, hh, rfl⟩)); dsimp only [t] at h3 ⊢
      rw [inner_add_left, inner_smul_left, conj_trivial] at h3
      rw [inner_sub_right, inner_sub_right]; linarith [hmul h]
    · rintro ⟨ht0, ht1, hℋ⟩ h' (rfl | rfl | ⟨h, hh, rfl⟩)
      · have h0 : 0 ≤ ⟪u, p₀ - x⟫ :=
          (div_nonneg_iff.mp ht0).elim (·.1) fun h ↦ absurd h.2 hd.not_ge
        rw [inner_sub_right] at h0; linarith
      · have h1 : ⟪u, p₀ - x⟫ ≤ d := (div_le_one hd).mp ht1
        rw [inner_sub_right] at h1; rw [inner_neg_left]; linarith
      · have h3 := hℋ h hh; dsimp only [t] at h3; rw [inner_sub_right, inner_sub_right] at h3
        rw [inner_add_left, inner_smul_left, conj_trivial]; linarith [hmul h]
  have hchar : ∀ x, x ∈ C ↔ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ ⋂ h ∈ ℋ, {z | ⟪h.1, z⟫ ≤ h.2},
      ⟪p₀ - r₀, y⟫ = (‖p₀‖ ^ 2 - ‖r₀‖ ^ 2) / 2 ∧ x = (1 - s) • p₀ + s • y := fun x ↦ by
    rw [hmem_C]; refine ⟨?_, ?_⟩
    · rintro ⟨ht0, ht1, hℋ⟩
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · have hx_eq : x = p₀ := by
          obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd
          by_contra hne_x
          have hpos : 0 < ‖x - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_x)
          let lam : ℝ := (max R 0 + ‖y₀‖ + 1) / ‖x - p₀‖
          have hlam : 0 ≤ lam := div_nonneg (by linarith [le_max_right R 0, norm_nonneg y₀]) hpos.le
          have hmem : y₀ + lam • (x - p₀) ∈ ⋂ h ∈ ℋ, {z | ⟪h.1, z⟫ ≤ h.2} := by
            simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy₀Q ⊢; intro h hh
            have hle : ⟪h.1, x - p₀⟫ ≤ 0 := by simpa [← ht_zero] using hℋ h hh
            rw [inner_add_right, inner_smul_right]; nlinarith [hy₀Q h hh]
          have hRmem : ‖y₀ + lam • (x - p₀)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
          have htri : lam * ‖x - p₀‖ ≤ ‖y₀ + lam • (x - p₀)‖ + ‖y₀‖ := by
            simpa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam] using
              norm_sub_le (y₀ + lam • (x - p₀)) y₀
          linarith [div_mul_cancel₀ (max R 0 + ‖y₀‖ + 1) hpos.ne', le_max_left R 0]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, y₀, hy₀Q, hy₀H, by simp [hx_eq]⟩
      · let y : E m := p₀ + (t x)⁻¹ • (x - p₀)
        have hyQ : y ∈ ⋂ h ∈ ℋ, {z | ⟪h.1, z⟫ ≤ h.2} := by
          simp only [Set.mem_iInter, Set.mem_ofPred_eq, y, inner_add_right, inner_smul_right]
          intro h hh
          have h4 := mul_le_mul_of_nonneg_left (hℋ h hh) (inv_nonneg.mpr ht_pos.le)
          rw [inv_mul_cancel_left₀ ht_pos.ne'] at h4; linarith
        have hyH : ⟪p₀ - r₀, y⟫ = (‖p₀‖ ^ 2 - ‖r₀‖ ^ 2) / 2 := by
          have hux_ne : ⟪u, p₀ - x⟫ ≠ 0 := fun h0 ↦ ht_pos.ne' (by simp [t, h0])
          have hty : ⟪u, p₀ - y⟫ = d := by
            rw [show p₀ - y = (t x)⁻¹ • (p₀ - x) by simp only [y]; module, inner_smul_right]
            dsimp only [t]; field_simp [hux_ne, hd.ne']
          rw [inner_sub_right] at hty; dsimp only [u] at hty hd_eq; linarith
        exact ⟨t x, ⟨ht_pos.le, ht1⟩, y, hyQ, hyH, by
          simp only [y, smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; module⟩
    · rintro ⟨s, ⟨hs0, hs1⟩, y, hyQ, hyH, rfl⟩
      have hts : t ((1 - s) • p₀ + s • y) = s := by
        dsimp only [t]
        rw [show p₀ - ((1 - s) • p₀ + s • y) = s • (p₀ - y) by module, inner_smul_right,
          inner_sub_right, show ⟪u, p₀⟫ - ⟪u, y⟫ = d by dsimp only [u] at hd_eq ⊢; linarith,
          mul_div_cancel_right₀ _ hd.ne']
      rw [hts]; refine ⟨hs0, hs1, fun h hh ↦ ?_⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hyQ
      rw [show (1 - s) • p₀ + s • y - p₀ = s • (y - p₀) by module, inner_smul_right,
        inner_sub_right]
      exact mul_le_mul_of_nonneg_left (by linarith [hyQ h hh]) hs0
  have hC_bdd : Bornology.IsBounded C := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max ‖p₀‖ R, fun x hx ↦ ?_⟩
    obtain ⟨s, ⟨hs0, hs1⟩, y, hyQ, -, rfl⟩ := (hchar x).mp hx
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hyQ
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le ((1 - s) • p₀) (s • y)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0] at htri
    nlinarith [le_max_left ‖p₀‖ R, le_max_right ‖p₀‖ R, sub_nonneg.mpr hs1]
  exact ⟨C, ⟨hC_bdd, ℋ_cone, rfl⟩, hchar⟩

private def brehmDomain {m : ℕ} (f : E m → E m) (p₀ q₀ : E m) : Set (E m) :=
  {x | ‖x - p₀‖ < ‖f x - q₀‖}

private noncomputable def brehmRayParam {m : ℕ} (f : E m → E m) (p₀ q₀ x : E m) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ p₀ + s • (x - p₀) ∈ brehmDomain f p₀ q₀}

private noncomputable def brehmStepMap {m : ℕ} (f : E m → E m) (p₀ q₀ x : E m) : E m := by
  classical
  exact if x ∈ brehmDomain f p₀ q₀ then
    if x = p₀ then q₀
    else q₀ + (brehmRayParam f p₀ q₀ x)⁻¹ • (f (p₀ + brehmRayParam f p₀ q₀ x • (x - p₀)) - q₀)
  else f x

private lemma brehmDomain_star {m : ℕ} {f : E m → E m} (hf : LipschitzWith 1 f)
    {p₀ q₀ y : E m} (hy : y ∉ brehmDomain f p₀ q₀) {c : ℝ} (hc : 1 ≤ c) :
    p₀ + c • (y - p₀) ∉ brehmDomain f p₀ q₀ := by
  have hy' : ‖f y - q₀‖ ≤ ‖y - p₀‖ := not_lt.mp hy
  change ¬ (‖p₀ + c • (y - p₀) - p₀‖ < ‖f (p₀ + c • (y - p₀)) - q₀‖); rw [not_lt]
  have hlip : ‖f (p₀ + c • (y - p₀)) - f y‖ ≤ ‖(p₀ + c • (y - p₀)) - y‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul _ _
  have h1 : ‖p₀ + c • (y - p₀) - p₀‖ = c * ‖y - p₀‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h2 : ‖(p₀ + c • (y - p₀)) - y‖ = (c - 1) * ‖y - p₀‖ := by
    rw [show p₀ + c • (y - p₀) - y = (c - 1) • (y - p₀) by module, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  linarith [norm_sub_le_norm_sub_add_norm_sub (f (p₀ + c • (y - p₀))) (f y) q₀]

private lemma brehmRayParam_spec {m : ℕ} {f : E m → E m} (hf : LipschitzWith 1 f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {p₀ q₀ x : E m} (hp₀ : p₀ ∈ brehmDomain f p₀ q₀)
    (hxS : x ∈ brehmDomain f p₀ q₀) (hxp : x ≠ p₀) :
    let s := brehmRayParam f p₀ q₀ x
    1 < s ∧ (∀ t ∈ Set.Ico (0 : ℝ) s, p₀ + t • (x - p₀) ∈ brehmDomain f p₀ q₀) ∧
    p₀ + s • (x - p₀) ∉ brehmDomain f p₀ q₀ ∧
    ‖f (p₀ + s • (x - p₀)) - q₀‖ = ‖(p₀ + s • (x - p₀)) - p₀‖ := by
  intro s
  have hS_open : IsOpen (brehmDomain f p₀ q₀) :=
    isOpen_lt (continuous_id.sub continuous_const).norm (hf.continuous.sub continuous_const).norm
  let rayS : Set ℝ := {t : ℝ | 0 ≤ t ∧ p₀ + t • (x - p₀) ∈ brehmDomain f p₀ q₀}
  have hv_pos : 0 < ‖x - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  have hne : rayS.Nonempty := ⟨1, zero_le_one, by simpa [rayS] using hxS⟩
  have hbdd : BddAbove rayS := ⟨(M + ‖q₀‖) / ‖x - p₀‖, fun t ht ↦ by
    have hlt : ‖p₀ + t • (x - p₀) - p₀‖ < M + ‖q₀‖ :=
      lt_of_lt_of_le ht.2 ((norm_sub_le _ _).trans (add_le_add (hM _) le_rfl))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hlt
    exact (le_div_iff₀ hv_pos).mpr hlt.le⟩
  have hcont : Continuous fun t : ℝ ↦ p₀ + t • (x - p₀) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hgt1 : 1 < s := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((hS_open.preimage hcont).mem_nhds (x := (1 : ℝ)) (by simpa using hxS))
    have hmem : 1 + δ / 2 ∈ rayS := ⟨by linarith, hball (show 1 + δ / 2 ∈ Metric.ball (1 : ℝ) δ by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)⟩
    exact lt_of_lt_of_le (by linarith) (le_csSup hbdd hmem)
  have hIco : ∀ t ∈ Set.Ico (0 : ℝ) s, p₀ + t • (x - p₀) ∈ brehmDomain f p₀ q₀ := by
    rintro t ⟨ht0, htlt⟩; rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using hp₀
    obtain ⟨t', ht'mem, htt'⟩ := exists_lt_of_lt_csSup hne htlt; by_contra hnot
    have hrew : p₀ + t' • (x - p₀) = p₀ + (t' / t) • ((p₀ + t • (x - p₀)) - p₀) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht_pos.ne']
    exact (hrew ▸ brehmDomain_star hf hnot ((one_le_div ht_pos).mpr htt'.le)) ht'mem.2
  have hnotS : p₀ + s • (x - p₀) ∉ brehmDomain f p₀ q₀ := fun hin ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hS_open.preimage hcont).mem_nhds (x := s) hin)
    have hmem : s + δ / 2 ∈ rayS := ⟨by linarith, hball (show s + δ / 2 ∈ Metric.ball s δ by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)⟩
    have hle : s + δ / 2 ≤ s := le_csSup hbdd hmem; linarith
  have heq : ‖f (p₀ + s • (x - p₀)) - q₀‖ = ‖(p₀ + s • (x - p₀)) - p₀‖ := by
    apply le_antisymm (not_lt.mp hnotS); by_contra hlt; push Not at hlt
    let g : ℝ → ℝ := fun t ↦ ‖(p₀ + t • (x - p₀)) - p₀‖ - ‖f (p₀ + t • (x - p₀)) - q₀‖
    have hg : Continuous g :=
      (hcont.sub continuous_const).norm.sub ((hf.continuous.comp hcont).sub continuous_const).norm
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp ((isOpen_Ioi.preimage hg).mem_nhds (x := s) (sub_pos.mpr hlt))
    let t₁ : ℝ := max 0 (s - δ / 2); have ht₁_lt : t₁ < s := max_lt (by linarith) (by linarith)
    have ht₁_ball : t₁ ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (s - δ / 2)], by linarith⟩
    exact not_lt.mpr (sub_pos.mp (hball ht₁_ball)).le (hIco t₁ ⟨le_max_left _ _, ht₁_lt⟩)
  exact ⟨hgt1, hIco, hnotS, heq⟩

private lemma brehmStepMap_norm_eq {m : ℕ} {f : E m → E m} (hf : LipschitzWith 1 f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {p₀ q₀ x : E m} (hp₀ : p₀ ∈ brehmDomain f p₀ q₀)
    (hxS : x ∈ brehmDomain f p₀ q₀) : ‖brehmStepMap f p₀ q₀ x - q₀‖ = ‖x - p₀‖ := by
  classical
  by_cases hxp : x = p₀
  · subst hxp; simp [brehmStepMap, hp₀]
  · obtain ⟨hgt1, -, -, heq⟩ := brehmRayParam_spec hf hM hp₀ hxS hxp
    have hs_pos : 0 < brehmRayParam f p₀ q₀ x := by linarith
    simp only [brehmStepMap, hxS, hxp, ↓reduceIte, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs_pos.le), heq]
    rw [abs_of_nonneg hs_pos.le, inv_mul_cancel_left₀ hs_pos.ne']

private lemma lipschitzWith_brehmStepMap {m : ℕ} {f : E m → E m} (hf : LipschitzWith 1 f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {p₀ q₀ : E m} (hp₀ : p₀ ∈ brehmDomain f p₀ q₀) :
    LipschitzWith 1 (brehmStepMap f p₀ q₀) := by
  classical
  rw [lipschitzWith_iff_dist_le_mul]; intro x₁ x₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hf_p0 : brehmStepMap f p₀ q₀ p₀ = q₀ := by simp [brehmStepMap, hp₀]
  have hcase_in_out : ∀ a b, a ∈ brehmDomain f p₀ q₀ → b ∉ brehmDomain f p₀ q₀ →
      ‖brehmStepMap f p₀ q₀ a - brehmStepMap f p₀ q₀ b‖ ≤ ‖a - b‖ := fun a b haS hbS ↦ by
    rw [show brehmStepMap f p₀ q₀ b = f b by simp [brehmStepMap, hbS]]
    by_cases hap : a = p₀
    · rw [hap, hf_p0, norm_sub_rev, norm_sub_rev p₀ b]; exact not_lt.mp hbS
    · obtain ⟨hgt1, -, -, heq⟩ := brehmRayParam_spec hf hM hp₀ haS hap
      have hs_pos : 0 < brehmRayParam f p₀ q₀ a := by linarith
      set y := p₀ + brehmRayParam f p₀ q₀ a • (a - p₀)
      let t : ℝ := (brehmRayParam f p₀ q₀ a)⁻¹
      have ht0 : 0 ≤ t := inv_nonneg.mpr hs_pos.le
      have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hgt1.le
      have hfa : brehmStepMap f p₀ q₀ a - f b = (1 - t) • (q₀ - f b) + t • (f y - f b) := by
        rw [show brehmStepMap f p₀ q₀ a = q₀ + t • (f y - q₀) by
          simp [brehmStepMap, haS, hap, t, y]]; module
      have hab : a - b = (1 - t) • (p₀ - b) + t • (y - b) := by
        have ha_eq : a - p₀ = t • (y - p₀) := by
          simp only [y, t, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
        calc a - b = t • (y - p₀) + (p₀ - b) := by rw [← ha_eq]; abel
          _ = (1 - t) • (p₀ - b) + t • (y - b) := by module
      have h1 : ‖q₀ - f b‖ ^ 2 ≤ ‖p₀ - b‖ ^ 2 := by
        rw [norm_sub_rev q₀ (f b), norm_sub_rev p₀ b]
        exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hbS) 2
      have h2 : ‖f y - f b‖ ^ 2 ≤ ‖y - b‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hf.dist_le_mul y b) 2
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hfa, hab, norm_combo_sq, norm_combo_sq, sub_sub_sub_cancel_right,
        sub_sub_sub_cancel_right, heq]; nlinarith [sub_nonneg.mpr ht1]
  by_cases h1 : x₁ ∈ brehmDomain f p₀ q₀ <;> by_cases h2 : x₂ ∈ brehmDomain f p₀ q₀
  · by_cases hx₁ : x₁ = p₀
    · rw [hx₁, hf_p0, norm_sub_rev, norm_sub_rev p₀ x₂, brehmStepMap_norm_eq hf hM hp₀ h2]
    · by_cases hx₂ : x₂ = p₀
      · rw [hx₂, hf_p0, brehmStepMap_norm_eq hf hM hp₀ h1]
      · obtain ⟨hgt1, -, -, heq1⟩ := brehmRayParam_spec hf hM hp₀ h1 hx₁
        obtain ⟨hgt2, -, -, heq2⟩ := brehmRayParam_spec hf hM hp₀ h2 hx₂
        have hs1 : 0 < brehmRayParam f p₀ q₀ x₁ := by linarith
        have hs2 : 0 < brehmRayParam f p₀ q₀ x₂ := by linarith
        set y₁ := p₀ + brehmRayParam f p₀ q₀ x₁ • (x₁ - p₀)
        set y₂ := p₀ + brehmRayParam f p₀ q₀ x₂ • (x₂ - p₀)
        let t₁ : ℝ := (brehmRayParam f p₀ q₀ x₁)⁻¹; let t₂ : ℝ := (brehmRayParam f p₀ q₀ x₂)⁻¹
        have ht1 : 0 ≤ t₁ := inv_nonneg.mpr hs1.le; have ht2 : 0 ≤ t₂ := inv_nonneg.mpr hs2.le
        have hlip_y : ‖(f y₁ - q₀) - (f y₂ - q₀)‖ ^ 2 ≤ ‖(y₁ - p₀) - (y₂ - p₀)‖ ^ 2 := by
          rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [dist_eq_norm] using hf.dist_le_mul y₁ y₂) 2
        rw [norm_sub_sq_real (f y₁ - q₀), norm_sub_sq_real (y₁ - p₀), heq1, heq2] at hlip_y
        have hfx : brehmStepMap f p₀ q₀ x₁ - brehmStepMap f p₀ q₀ x₂ =
            t₁ • (f y₁ - q₀) - t₂ • (f y₂ - q₀) := by
          simp only [brehmStepMap, h1, h2, hx₁, hx₂, ↓reduceIte, t₁, t₂, y₁, y₂]; abel
        have hxx : x₁ - x₂ = t₁ • (y₁ - p₀) - t₂ • (y₂ - p₀) := by
          rw [show t₁ • (y₁ - p₀) = x₁ - p₀ by
              simp only [y₁, t₁, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs1.ne', one_smul],
            show t₂ • (y₂ - p₀) = x₂ - p₀ by
              simp only [y₂, t₂, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs2.ne', one_smul]]
          abel
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [hfx, hxx, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul,
          norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht1, abs_of_nonneg ht2,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
          heq1, heq2]; nlinarith [mul_nonneg ht1 ht2]
  · exact hcase_in_out x₁ x₂ h1 h2
  · rw [norm_sub_rev, norm_sub_rev x₁ x₂]; exact hcase_in_out x₂ x₁ h2 h1
  · simp only [brehmStepMap, h1, h2, ↓reduceIte]; simpa [dist_eq_norm] using hf.dist_le_mul x₁ x₂

private lemma brehmStepMap_eq_on_cone_point {m : ℕ} {f : E m → E m} (hf : LipschitzWith 1 f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {p₀ q₀ y : E m} (hp₀ : p₀ ∈ brehmDomain f p₀ q₀)
    (hy_eq : ‖f y - q₀‖ = ‖y - p₀‖) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    brehmStepMap f p₀ q₀ ((1 - t) • p₀ + t • y) = (1 - t) • q₀ + t • f y := by
  classical
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [brehmStepMap, hp₀]
  by_cases hxS : (1 - t) • p₀ + t • y ∈ brehmDomain f p₀ q₀
  · have hxp : (1 - t) • p₀ + t • y ≠ p₀ := fun heq ↦ by
      have hyp : y = p₀ := sub_eq_zero.mp <| (smul_eq_zero.mp <|
        (show t • (y - p₀) = (1 - t) • p₀ + t • y - p₀ by module).trans
          (sub_eq_zero.mpr heq)).resolve_left ht_pos.ne'
      rw [hyp] at hy_eq
      exact (by simp [show ‖f p₀ - q₀‖ = 0 by simpa using hy_eq] :
        ¬ (‖p₀ - p₀‖ < ‖f p₀ - q₀‖)) hp₀
    obtain ⟨hgt1, hIco, hnotS', -⟩ := brehmRayParam_spec hf hM hp₀ hxS hxp
    set s := brehmRayParam f p₀ q₀ ((1 - t) • p₀ + t • y); have hs_pos : 0 < s := by linarith
    let lam : ℝ := s * t
    have hlam1 : lam ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hy_in := hIco t⁻¹ ⟨inv_nonneg.mpr ht_pos.le, (inv_lt_iff_one_lt_mul₀ ht_pos).mpr hgt⟩
      have hy_rew : p₀ + t⁻¹ • ((1 - t) • p₀ + t • y - p₀) = y := by
        rw [show (1 - t) • p₀ + t • y - p₀ = t • (y - p₀) by module, smul_smul,
          inv_mul_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
      exact (not_lt.mpr hy_eq.le) (hy_rew ▸ hy_in)
    have hy'_eq : p₀ + s • ((1 - t) • p₀ + t • y - p₀) = (1 - lam) • p₀ + lam • y := by
      simp only [lam]; module
    have hfy' := eq_combo_of_lipschitz_ray hf hy_eq (mul_nonneg hs_pos.le ht_pos.le) hlam1
      (hy'_eq ▸ not_lt.mp hnotS')
    rw [show brehmStepMap f p₀ q₀ ((1 - t) • p₀ + t • y) =
        q₀ + s⁻¹ • (f (p₀ + s • ((1 - t) • p₀ + t • y - p₀)) - q₀) by
          simp [brehmStepMap, hxS, hxp, s],
      hy'_eq, hfy', show (1 - lam) • q₀ + lam • f y - q₀ = lam • (f y - q₀) by module,
      smul_smul, show s⁻¹ * lam = t by dsimp only [lam]; field_simp [hs_pos.ne']]; module
  · simp only [brehmStepMap, hxS, ↓reduceIte]
    exact eq_combo_of_lipschitz_ray hf hy_eq ht_pos.le ht1 (not_lt.mp hxS)

private lemma exists_ne_mem_open {m : ℕ} {U : Set (E m)} (hU : IsOpen U) {p₀ : E m} (hp₀ : p₀ ∈ U)
    [Nontrivial (E m)] : ∃ x₁ ∈ U, x₁ ≠ p₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E m)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨p₀ + ((δ / 2) / ‖v‖) • v, hball ?_, fun h ↦
    hv ((smul_eq_zero.mp (by simpa using congrArg (· - p₀) h)).resolve_left
      (div_pos (by linarith) hv_pos).ne')⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith) hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']; linarith

private lemma exists_closed_cover_limit {m : ℕ} {Qs : Finset (Set (E m))}
    (hclosed : ∀ Q ∈ Qs, IsClosed Q) {p₀ x : E m} {s : ℝ}
    (hseq : ∀ n : ℕ, p₀ + (s - ((n : ℝ) + 1)⁻¹) • (x - p₀) ∈ ⋃ Q ∈ Qs, Q) :
    ∃ Q ∈ Qs, p₀ + s • (x - p₀) ∈ Q ∧ ∃ n : ℕ, p₀ + (s - ((n : ℝ) + 1)⁻¹) • (x - p₀) ∈ Q := by
  classical
  let seq : ℕ → E m := fun n ↦ p₀ + (s - ((n : ℝ) + 1)⁻¹) • (x - p₀)
  choose Qseq hQseq using fun n ↦ show ∃ Q : Qs, seq n ∈ Q.1 from
    let ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp (hseq n); ⟨⟨Q, hQ⟩, hmem⟩
  have hinf : ∃ Q : Qs, ∀ k : ℕ, ∃ n ≥ k, Qseq n = Q := by
    by_contra hnone; push Not at hnone; choose bound hbound using hnone
    exact hbound (Qseq (Finset.univ.sup bound)) _ (Finset.le_sup (Finset.mem_univ _)) rfl
  obtain ⟨Q, hQinf⟩ := hinf; obtain ⟨n₀, -, hQn₀⟩ := hQinf 0
  refine ⟨Q.1, Q.2, ?_, n₀, hQn₀ ▸ hQseq n₀⟩
  rw [← (hclosed Q.1 Q.2).closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (‖x - p₀‖ / ε); obtain ⟨n, hnk, hQn⟩ := hQinf k
  refine ⟨seq n, hQn ▸ hQseq n, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [dist_eq_norm, show p₀ + s • (x - p₀) - seq n = (((n : ℝ) + 1)⁻¹) • (x - p₀) by
      simp only [seq]; module, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
    inv_mul_eq_div, div_lt_iff₀ hn_pos]
  have hlt : ‖x - p₀‖ / ε < (n : ℝ) + 1 := by linarith [(Nat.cast_le.mpr hnk : (k : ℝ) ≤ (n : ℝ))]
  linarith [(div_lt_iff₀ hε).mp hlt]

private lemma expand_box_cover {m : ℕ} {f : E m → E m} {N N' : ℕ} (hN : 1 ≤ N) (hNN' : N ≤ N')
    {Ps : Finset (Set (E m))} (hPs_poly : ∀ P ∈ Ps, IsBoundedHalfSpacePolyhedron P)
    (hPs_cov : closedBox N ⊆ ⋃ P ∈ Ps, P) (hPs_iso : ∀ P ∈ Ps, ∃ e : E m ≃ᵢ E m, Set.EqOn f e P)
    (h_out : ∀ k : Fin m → ℤ, ¬ (unitCube k ⊆ closedBox N) →
      ∃ e : E m ≃ᵢ E m, Set.EqOn f e (unitCube k)) :
    ∃ Qs : Finset (Set (E m)), (∀ Q ∈ Qs, IsBoundedHalfSpacePolyhedron Q) ∧
      closedBox N' ⊆ ⋃ Q ∈ Qs, Q ∧ (∀ Q ∈ Qs, ∃ e : E m ≃ᵢ E m, Set.EqOn f e Q) := by
  classical
  let extCubes : Finset (Set (E m)) :=
    ((Finset.univ : Finset (Fin m → Finset.Ico (-(N' : ℤ)) (N' : ℤ))).image
      fun g ↦ unitCube (fun i ↦ (g i : ℤ))).filter fun Q ↦ ¬ (Q ⊆ closedBox N)
  refine ⟨Ps ∪ extCubes, fun Q hQ ↦ (Finset.mem_union.mp hQ).elim (hPs_poly Q) fun h ↦ ?_,
    fun x hx ↦ ?_, fun Q hQ ↦ (Finset.mem_union.mp hQ).elim (hPs_iso Q) fun h ↦ ?_⟩
  · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact isBoundedHalfSpacePolyhedron_unitCube _
  · obtain ⟨k, hk_bnd, hxk⟩ := exists_unitCube_mem_of_mem_closedBox (hN.trans hNN') hx
    by_cases hkN : unitCube k ⊆ closedBox N
    · obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp (hPs_cov (hkN hxk))
      exact Set.mem_iUnion₂.mpr ⟨P, Finset.mem_union_left _ hP, hxP⟩
    · exact Set.mem_iUnion₂.mpr ⟨unitCube k, Finset.mem_union_right _ <| Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨fun i ↦ ⟨k i, Finset.mem_Ico.mpr (hk_bnd i)⟩, Finset.mem_univ _,
          rfl⟩, hkN⟩, hxk⟩
  · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact h_out _ (Finset.mem_filter.mp h).2

/-- **One-point cone-reflection extension step (Brehm)**: given a bounded `1`-Lipschitz map `f`
that is piecewise isometric on a finite bounded-polyhedral cover of `closedBox N` and on all
exterior unit cubes, and any target pair `(p₀, q₀)`, there exists a bounded `1`-Lipschitz
modification `f'` sending `p₀ ↦ q₀`, leaving `f` unchanged wherever `‖f x - q₀‖ ≤ ‖x - p₀‖`,
and admitting an expanded box `closedBox N'` (`N ≤ N'`) with a finite bounded-polyhedral
piecewise-isometric cover and unchanged exterior unit cubes. -/
theorem brehm_one_point_step {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf_lip : LipschitzWith 1 f) (hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M)
    {N : ℕ} (hN : 1 ≤ N) {Ps : Finset (Set (EuclideanSpace ℝ (Fin m)))}
    (hPs_poly : ∀ P ∈ Ps, IsBoundedHalfSpacePolyhedron P) (hPs_cov : closedBox N ⊆ ⋃ P ∈ Ps, P)
    (hPs_iso : ∀ P ∈ Ps, ∃ e : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m),
      Set.EqOn f e P)
    (h_out : ∀ k : Fin m → ℤ, ¬ (unitCube k ⊆ closedBox N) →
      ∃ e : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m), Set.EqOn f e (unitCube k))
    (p₀ q₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ (f' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (N' : ℕ) (Ps' : Finset (Set (EuclideanSpace ℝ (Fin m)))),
      f' p₀ = q₀ ∧ (∀ x, ‖f x - q₀‖ ≤ ‖x - p₀‖ → f' x = f x) ∧ LipschitzWith 1 f' ∧
      (∃ M' : ℝ, ∀ x, ‖f' x‖ ≤ M') ∧ N ≤ N' ∧
      (∀ P ∈ Ps', IsBoundedHalfSpacePolyhedron P) ∧ closedBox N' ⊆ ⋃ P ∈ Ps', P ∧
      (∀ P ∈ Ps', ∃ e : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m), Set.EqOn f' e P) ∧
      (∀ k : Fin m → ℤ, ¬ (unitCube k ⊆ closedBox N') →
        ∃ e : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m),
          Set.EqOn f' e (unitCube k)) := by
  classical
  by_cases hp₀ : p₀ ∈ brehmDomain f p₀ q₀
  swap
  · have hfp₀ : f p₀ = q₀ := sub_eq_zero.mp <| norm_eq_zero.mp <|
      le_antisymm (by simpa using not_lt.mp (show ¬ (‖p₀ - p₀‖ < ‖f p₀ - q₀‖) from hp₀))
        (norm_nonneg _)
    exact ⟨f, N, Ps, hfp₀, fun _ _ ↦ rfl, hf_lip, hf_bdd, le_rfl, hPs_poly, hPs_cov, hPs_iso, h_out⟩
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  let M : ℝ := max M₀ 0; have hM : ∀ x, ‖f x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  let f' := brehmStepMap f p₀ q₀
  have hS_open : IsOpen (brehmDomain f p₀ q₀) := isOpen_lt
    (continuous_id.sub continuous_const).norm (hf_lip.continuous.sub continuous_const).norm
  have hS_bdd : ∀ x ∈ brehmDomain f p₀ q₀, ‖x - p₀‖ < M + ‖q₀‖ := fun x hx ↦
    lt_of_lt_of_le hx ((norm_sub_le (f x) q₀).trans (add_le_add (hM x) le_rfl))
  let N' : ℕ := max N (Nat.ceil (M + ‖q₀‖ + ‖p₀‖) + 1); have hNN' : N ≤ N' := le_max_left _ _
  have hS_norm_lt : ∀ x ∈ brehmDomain f p₀ q₀, ‖x‖ < (N' : ℝ) := fun x hxS ↦ by
    have h3 : (Nat.ceil (M + ‖q₀‖ + ‖p₀‖) + 1 : ℝ) ≤ (N' : ℝ) := by
      exact_mod_cast le_max_right N (Nat.ceil (M + ‖q₀‖ + ‖p₀‖) + 1)
    linarith [norm_le_norm_sub_add x p₀, hS_bdd x hxS, Nat.le_ceil (M + ‖q₀‖ + ‖p₀‖)]
  obtain ⟨Qs, hQs_poly, hQs_cov, hQs_iso⟩ :=
    expand_box_cover hN hNN' hPs_poly hPs_cov hPs_iso h_out
  choose eQ heQ using fun (Q : Qs) ↦ hQs_iso Q.1 Q.2
  let rQ : Qs → E m := fun Q ↦ (eQ Q).symm q₀
  have hdist_Q : ∀ (Q : Qs) {x}, x ∈ Q.1 → ‖f x - q₀‖ = ‖x - rQ Q‖ := fun Q x hxQ ↦ by
    rw [heQ Q hxQ, show q₀ = eQ Q (rQ Q) by simp [rQ]]
    simpa [dist_eq_norm] using (eQ Q).dist_eq x (rQ Q)
  have hbisec : ∀ (Q : Qs) {x}, x ∈ Q.1 →
      (x ∉ brehmDomain f p₀ q₀ ↔ ⟪p₀ - rQ Q, x⟫ ≤ (‖p₀‖ ^ 2 - ‖rQ Q‖ ^ 2) / 2) := fun Q x hxQ ↦ by
    change ¬ (‖x - p₀‖ < ‖f x - q₀‖) ↔ _
    rw [not_lt, hdist_Q Q hxQ, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
      norm_sub_sq_real, inner_sub_left, real_inner_comm x (rQ Q), real_inner_comm x p₀]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hbisec_eq : ∀ (Q : Qs) {x}, x ∈ Q.1 →
      (‖f x - q₀‖ = ‖x - p₀‖ ↔ ⟪p₀ - rQ Q, x⟫ = (‖p₀‖ ^ 2 - ‖rQ Q‖ ^ 2) / 2) := fun Q x hxQ ↦ by
    rw [hdist_Q Q hxQ, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
      norm_sub_sq_real, inner_sub_left, real_inner_comm x (rQ Q), real_inner_comm x p₀]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let outPiece : Qs → Set (E m) := fun Q ↦ Q.1 ∩ {x | ⟪p₀ - rQ Q, x⟫ ≤ (‖p₀‖ ^ 2 - ‖rQ Q‖ ^ 2) / 2}
  let conePred : Qs → Prop :=
    fun Q ↦ rQ Q ≠ p₀ ∧ ∃ y ∈ Q.1, ⟪p₀ - rQ Q, y⟫ = (‖p₀‖ ^ 2 - ‖rQ Q‖ ^ 2) / 2
  have hcone_ex : ∀ Q : Qs, conePred Q → ∃ C : Set (E m), IsBoundedHalfSpacePolyhedron C ∧
      ∀ x, x ∈ C ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Q.1,
        ⟪p₀ - rQ Q, y⟫ = (‖p₀‖ ^ 2 - ‖rQ Q‖ ^ 2) / 2 ∧ x = (1 - t) • p₀ + t • y :=
    fun Q hQ ↦ exists_cone_polyhedron (hQs_poly Q.1 Q.2) hQ.1 hQ.2
  let conePiece : Qs → Set (E m) :=
    fun Q ↦ if h : conePred Q then Classical.choose (hcone_ex Q h) else ∅
  let Ps' : Finset (Set (E m)) :=
    (Finset.univ.image outPiece) ∪ ((Finset.univ.filter conePred).image conePiece)
  have hS_covered : ∀ x ∈ brehmDomain f p₀ q₀, x ≠ p₀ → x ∈ ⋃ P ∈ Ps', P := fun x hxS hxp ↦ by
    obtain ⟨hgt1, hIco, -, heq⟩ := brehmRayParam_spec hf_lip hM hp₀ hxS hxp
    let s := brehmRayParam f p₀ q₀ x
    have hseq_S : ∀ n : ℕ, p₀ + (s - ((n : ℝ) + 1)⁻¹) • (x - p₀) ∈ brehmDomain f p₀ q₀ := fun n ↦
      hIco _ ⟨by linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)],
        by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]⟩
    obtain ⟨Q, hQ, hyQ, n, hnQ⟩ := exists_closed_cover_limit (fun Q hQ ↦ (hQs_poly Q hQ).isClosed)
      fun n ↦ hQs_cov <| closedBall_subset_closedBox
        (by simpa [Metric.mem_closedBall, dist_zero_right] using (hS_norm_lt _ (hseq_S n)).le)
    let Q' : Qs := ⟨Q, hQ⟩; have hyH := (hbisec_eq Q' hyQ).mp heq
    have hrQ_ne : rQ Q' ≠ p₀ := fun hr_eq ↦
      (not_lt.mpr (show ‖f _ - q₀‖ = ‖_ - p₀‖ by rw [hdist_Q Q' hnQ, hr_eq]).le) (hseq_S n)
    have hpred : conePred Q' := ⟨hrQ_ne, p₀ + s • (x - p₀), hyQ, hyH⟩
    have hs_pos : 0 < s := by linarith
    refine Set.mem_iUnion₂.mpr ⟨conePiece Q', Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨Q', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred⟩, rfl⟩), ?_⟩
    simp only [conePiece, hpred, ↓reduceDIte]
    exact ((Classical.choose_spec (hcone_ex Q' hpred)).2 x).mpr
      ⟨s⁻¹, ⟨inv_nonneg.mpr hs_pos.le, inv_le_one_of_one_le₀ hgt1.le⟩, _, hyQ, hyH, by
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]; module⟩
  refine ⟨f', N', Ps', by simp [f', brehmStepMap, hp₀],
    fun x hx ↦ by simp [f', brehmStepMap, show x ∉ brehmDomain f p₀ q₀ from not_lt.mpr hx],
    lipschitzWith_brehmStepMap hf_lip hM hp₀, ⟨M + 2 * ‖q₀‖, fun x ↦ ?_⟩, hNN', ?_, ?_, ?_, ?_⟩
  · by_cases hxS : x ∈ brehmDomain f p₀ q₀
    · have hfn := brehmStepMap_norm_eq hf_lip hM hp₀ hxS
      linarith [norm_le_norm_sub_add (f' x) q₀, hfn, hS_bdd x hxS]
    · simp only [f', brehmStepMap, hxS, ↓reduceIte]; linarith [hM x, norm_nonneg q₀]
  · intro P hP; rcases Finset.mem_union.mp hP with hP | hP
    · obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hP; exact (hQs_poly Q.1 Q.2).inter_halfSpace _ _
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      have hpred : conePred Q := (Finset.mem_filter.mp hQ).2
      simpa [conePiece, hpred] using (Classical.choose_spec (hcone_ex Q hpred)).1
  · intro x hx; by_cases hxS : x ∈ brehmDomain f p₀ q₀
    · by_cases hxp : x = p₀
      · rw [hxp]
        have : Nontrivial (E m) :=
          ⟨⟨f p₀, q₀, fun h ↦ by have : ‖p₀ - p₀‖ < ‖f p₀ - q₀‖ := hp₀; simp [h] at this⟩⟩
        obtain ⟨x₁, hx₁S, hx₁_ne⟩ := exists_ne_mem_open hS_open hp₀
        obtain ⟨P, hP, hx₁P⟩ := Set.mem_iUnion₂.mp (hS_covered x₁ hx₁S hx₁_ne)
        rcases Finset.mem_union.mp hP with hP | hP
        · obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hP
          exact absurd hx₁S ((hbisec Q hx₁P.1).mpr hx₁P.2)
        · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
          have hpred : conePred Q := (Finset.mem_filter.mp hQ).2
          obtain ⟨y₀, hy₀Q, hy₀H⟩ := hpred.2
          refine Set.mem_iUnion₂.mpr ⟨conePiece Q, Finset.mem_union_right _ hP, ?_⟩
          simp only [conePiece, hpred, ↓reduceDIte]
          exact ((Classical.choose_spec (hcone_ex Q hpred)).2 p₀).mpr
            ⟨0, ⟨le_rfl, zero_le_one⟩, y₀, hy₀Q, hy₀H, by simp⟩
      · exact hS_covered x hxS hxp
    · obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp (hQs_cov hx)
      exact Set.mem_iUnion₂.mpr ⟨outPiece ⟨Q, hQ⟩,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨Q, hQ⟩, Finset.mem_univ _, rfl⟩),
        hxQ, (hbisec ⟨Q, hQ⟩ hxQ).mp hxS⟩
  · intro P hP; rcases Finset.mem_union.mp hP with hP | hP
    · obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hP
      exact ⟨eQ Q, fun x hx ↦ by
        simp only [f', brehmStepMap, (hbisec Q hx.1).mpr hx.2, ↓reduceIte]; exact heQ Q hx.1⟩
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      have hpred : conePred Q := (Finset.mem_filter.mp hQ).2
      refine ⟨(hyperplaneRefl p₀ (rQ Q)).trans (eQ Q), fun x hx ↦ ?_⟩
      simp only [conePiece, hpred, ↓reduceDIte] at hx
      obtain ⟨t, ⟨ht0, ht1⟩, y, hyQ, hyH, rfl⟩ :=
        (Classical.choose_spec (hcone_ex Q hpred)).2 x |>.mp hx
      dsimp only [f']
      rw [brehmStepMap_eq_on_cone_point hf_lip hM hp₀ ((hbisec_eq Q hyQ).mpr hyH) ht0 ht1,
        isometryEquiv_combo]
      simp only [IsometryEquiv.trans_apply, hyperplaneRefl_p0 hpred.1, hyperplaneRefl_fix hyH,
        rQ, IsometryEquiv.apply_symm_apply, heQ Q hyQ]
  · intro k hk; obtain ⟨e, he⟩ := h_out k fun h ↦ hk (h.trans (closedBox_mono hNN'))
    exact ⟨e, fun x hxk ↦ by
      have hxS : x ∉ brehmDomain f p₀ q₀ :=
        Set.disjoint_left.mp (disjoint_unitCube_of_not_subset_closedBox hS_norm_lt hk) hxk
      simp only [f', brehmStepMap, hxS, ↓reduceIte]; exact he hxk⟩

/-- **Constructive Brehm polyhedral extension theorem**: every `1`-Lipschitz map `u` on a finite
subset `P` of `EuclideanSpace ℝ (Fin m)` extends to a globally `1`-Lipschitz map `f` that agrees
with an affine isometry on each piece of a finite bounded-polyhedral cover of `closedBox N`
(`1 ≤ N`) and on every exterior unit cube `unitCube k`. -/
theorem brehm_polyhedral_extension {m : ℕ} (P : Finset (EuclideanSpace ℝ (Fin m)))
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hu : LipschitzOnWith 1 u (P : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (N : ℕ) (Ps : Finset (Set (EuclideanSpace ℝ (Fin m)))),
      1 ≤ N ∧ LipschitzWith 1 f ∧ Set.EqOn f u (P : Set (EuclideanSpace ℝ (Fin m))) ∧
      (∀ Q ∈ Ps, IsBoundedHalfSpacePolyhedron Q) ∧ closedBox N ⊆ ⋃ Q ∈ Ps, Q ∧
      (∀ Q ∈ Ps, ∃ e : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m), Set.EqOn f e Q) ∧
      (∀ k : Fin m → ℤ, ¬ (unitCube k ⊆ closedBox N) →
        ∃ e : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m),
          Set.EqOn f e (unitCube k)) := by
  classical
  suffices hstrong : ∃ (f : E m → E m) (N : ℕ) (Ps : Finset (Set (E m))),
      1 ≤ N ∧ LipschitzWith 1 f ∧ (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧ Set.EqOn f u (P : Set (E m)) ∧
      (∀ Q ∈ Ps, IsBoundedHalfSpacePolyhedron Q) ∧ closedBox N ⊆ ⋃ Q ∈ Ps, Q ∧
      (∀ Q ∈ Ps, ∃ e : E m ≃ᵢ E m, Set.EqOn f e Q) ∧
      (∀ k : Fin m → ℤ, ¬ (unitCube k ⊆ closedBox N) →
        ∃ e : E m ≃ᵢ E m, Set.EqOn f e (unitCube k)) by
    obtain ⟨f, N, Ps, hN, hlip, -, heq, hpoly, hcov, hiso, hout⟩ := hstrong
    exact ⟨f, N, Ps, hN, hlip, heq, hpoly, hcov, hiso, hout⟩
  induction P using Finset.induction with
  | empty =>
    let Ps₀ : Finset (Set (E m)) :=
      (Finset.univ : Finset (Fin m → Finset.Ico (-(1 : ℤ)) (1 : ℤ))).image
        fun g ↦ unitCube (fun i ↦ (g i : ℤ))
    refine ⟨brehmBaseMap m, 1, Ps₀, le_rfl, lipschitzWith_brehmBaseMap m,
      ⟨Real.sqrt m, norm_brehmBaseMap_le m⟩, by simp,
      fun Q hQ ↦ ?_, fun x hx ↦ ?_, fun Q hQ ↦ ?_,
      fun k _ ↦ exists_isometryEquiv_eqOn_brehmBaseMap_unitCube k⟩
    · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hQ; exact isBoundedHalfSpacePolyhedron_unitCube _
    · obtain ⟨k, hk_bnd, hxk⟩ := exists_unitCube_mem_of_mem_closedBox le_rfl hx
      exact Set.mem_iUnion₂.mpr ⟨unitCube k, Finset.mem_image.mpr
        ⟨fun i ↦ ⟨k i, Finset.mem_Ico.mpr (hk_bnd i)⟩, Finset.mem_univ _, rfl⟩, hxk⟩
    · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hQ
      exact exists_isometryEquiv_eqOn_brehmBaseMap_unitCube _
  | @insert p₀ P' hp₀ ih =>
    obtain ⟨f, N, Ps, hN, hlip, hbdd, heq, hpoly, hcov, hiso, hout⟩ := ih (hu.mono (by simp))
    obtain ⟨f', N', Ps', hf'_p0, hf'_eq, hlip', hbdd', hNN', hpoly', hcov', hiso', hout'⟩ :=
      brehm_one_point_step hlip hbdd hN hpoly hcov hiso hout p₀ (u p₀)
    refine ⟨f', N', Ps', hN.trans hNN', hlip', hbdd', fun x hx ↦ ?_, hpoly', hcov', hiso', hout'⟩
    rcases Finset.mem_insert.mp hx with rfl | hxP'
    · exact hf'_p0
    · have hfx : f x = u x := heq hxP'
      have hdist : ‖f x - u p₀‖ ≤ ‖x - p₀‖ := by
        rw [hfx]; simpa [dist_eq_norm] using
          hu.dist_le_mul x (Finset.mem_insert_of_mem hxP') p₀ (Finset.mem_insert_self p₀ P')
      rw [hf'_eq x hdist, hfx]

end BrehmStep

end EuclideanGeometry
