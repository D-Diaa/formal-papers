module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.NilpotentCore

/-!
# Connected Nilpotent Lie Groups and Central Lie Directions

This module develops the structure theory of a connected locally compact Hausdorff first-countable
nilpotent group `L` equipped with a `Group.GleasonFrame L`:

* `Group.LieSpace.tendsto_trotter_pow_small`: Trotter product convergence on small times.
* `Group.LieSpace.exists_countable_cover_and_secondCountable`: σ-compactness and
  second-countability of any connected locally compact Hausdorff first-countable group carrying a
  `GleasonFrame`.
* `Group.LieSpace.isClosed_upperCentralSeries`, `Group.LieSpace.Ad_sub_id_pow_eq_zero`, and
  `Group.LieSpace.isCentral_of_isCompact_subgroup`: every compact subgroup of a connected
  nilpotent Lie group is central.
* `Group.LieSpace.centralLieSpace`, `Group.LieSpace.exists_nonzero_mem_centralLieSpace`,
  `Group.LieSpace.exp_add_of_central`, and
  `Group.LieSpace.mem_centralLieSpace_of_exp_mem_center`: the central Lie subalgebra and exact
  additivity of `exp` against central directions.
-/

@[expose] public section

open Filter Topology Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

namespace LieSpace

/-! ### Trotter Product Limit and Second-Countability -/

section TrotterAndTopology

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

private lemma oneParam_map_natMul_aux {G : Type*} [Group G] [TopologicalSpace G]
    (γ : OneParam G) (n : ℕ) (s : ℝ) : γ ((n : ℝ) * s) = γ s ^ n := by
  induction n with
  | zero => simp [γ.map_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, γ.map_add, ih, pow_succ]

/-- For small `t`, `(x.val (t / n) * y.val (t / n)) ^ n → (x + y).val t` in `L`. -/
theorem tendsto_trotter_pow_small (D : GleasonFrame L) (x y : LieSpace D) {t : ℝ}
    (ht : (‖x‖ + ‖y‖) * |t| < D.δ / 2) :
    Tendsto (fun n : ℕ ↦ (x.val (t / ((n + 1 : ℕ) : ℝ)) *
      y.val (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) atTop (𝓝 ((x + y).val t)) := by
  let α : OneParam L := x.val
  let β : OneParam L := y.val
  let γ : OneParam L := D.trotterAdd α β
  have hγ_eq : (x + y).val = γ := add_val x y
  have hαn : oneParamNorm D.U₀ α = ‖x‖ := (norm_def x).symm
  have hβn : oneParamNorm D.U₀ β = ‖y‖ := (norm_def y).symm
  have hγn : oneParamNorm D.U₀ γ ≤ ‖x‖ + ‖y‖ := by
    rw [← hγ_eq, ← norm_def]
    exact norm_add_le x y
  rw [hγ_eq]
  have h_err : Tendsto (fun n : ℕ ↦ gleasonNorm D.U₀ (γ t *
      ((α (t / ((n + 1 : ℕ) : ℝ)) * β (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1))⁻¹))
      atTop (𝓝 0) := by
    let C : ℝ := D.cConj * (D.cConj ^ 2 * D.cComm * ‖x‖ * ‖y‖ * t ^ 2)
    have hCnn : 0 ≤ C := by
      have h1 : 0 ≤ D.cConj := by linarith [D.one_le_cConj]
      exact mul_nonneg h1 (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos)) (norm_nonneg x)) (norm_nonneg y))
        (sq_nonneg t))
    have hbound : ∀ n : ℕ, gleasonNorm D.U₀ (γ t *
        ((α (t / ((n + 1 : ℕ) : ℝ)) * β (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1))⁻¹) ≤
        C / ((n + 1 : ℕ) : ℝ) := by
      intro n
      set m : ℕ := n + 1
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
      have htm : (oneParamNorm D.U₀ α + oneParamNorm D.U₀ β) * |t / (m : ℝ)| ≤ D.δ / 2 := by
        rw [hαn, hβn, abs_div, abs_of_pos hmpos]
        have h1 : |t| / (m : ℝ) ≤ |t| :=
          div_le_self (abs_nonneg t) (by exact_mod_cast Nat.succ_pos n)
        have h2 : (‖x‖ + ‖y‖) * (|t| / (m : ℝ)) ≤ (‖x‖ + ‖y‖) * |t| :=
          mul_le_mul_of_nonneg_left h1 (add_nonneg (norm_nonneg x) (norm_nonneg y))
        linarith
      have happ := D.trotterAdd_approx α β htm
      rw [hαn, hβn] at happ
      have hpow_u : (γ (t / (m : ℝ))) ^ m = γ t := by
        have hmul_t : (m : ℝ) * (t / (m : ℝ)) = t := by field_simp [hmne]
        rw [← oneParam_map_natMul_aux, hmul_t]
      have hu_mem : ∀ j < m, (γ (t / (m : ℝ))) ^ j ∈ D.U₀ := by
        intro j hj
        refine D.mem_of_norm_lt ?_
        rw [← oneParam_map_natMul_aux]
        have hle := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ γ ((j : ℝ) * (t / (m : ℝ)))
        have hjm : (j : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hmpos]
          exact_mod_cast le_of_lt hj
        have habs : |(j : ℝ) * (t / (m : ℝ))| ≤ |t| := by
          rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hmpos]
          calc (j : ℝ) * (|t| / (m : ℝ)) = ((j : ℝ) / (m : ℝ)) * |t| := by ring
            _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hjm (abs_nonneg t)
            _ = |t| := one_mul _
        have h1 : gleasonNorm D.U₀ (γ ((j : ℝ) * (t / (m : ℝ)))) ≤
            oneParamNorm D.U₀ γ * |t| :=
          le_trans hle (mul_le_mul_of_nonneg_left habs (oneParamNorm_nonneg D.mem_nhds_U₀ γ))
        have h2 : oneParamNorm D.U₀ γ * |t| ≤ (‖x‖ + ‖y‖) * |t| :=
          mul_le_mul_of_nonneg_right hγn (abs_nonneg t)
        have h3 : gleasonNorm D.U₀ (γ ((j : ℝ) * (t / (m : ℝ)))) < D.δ / 2 :=
          lt_of_le_of_lt (le_trans h1 h2) ht
        linarith [D.δ_pos]
      have htel := D.norm_pow_mul_inv_pow_le (u := γ (t / (m : ℝ)))
        (v := α (t / (m : ℝ)) * β (t / (m : ℝ))) (N := m) hu_mem
      rw [hpow_u] at htel
      have hfac_nn : 0 ≤ (m : ℝ) * D.cConj :=
        mul_nonneg (le_of_lt hmpos) (by linarith [D.one_le_cConj])
      have h2 := le_trans htel (mul_le_mul_of_nonneg_left happ hfac_nn)
      have heqC : (m : ℝ) * D.cConj *
          (D.cConj ^ 2 * D.cComm * ‖x‖ * ‖y‖ * (t / (m : ℝ)) ^ 2) = C / (m : ℝ) := by
        dsimp only [C]; field_simp [hmne]
      exact heqC ▸ h2
    have hC_lim : Tendsto (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hmul := (tendsto_const_nhds (x := C)).mul hinv
      rw [mul_zero] at hmul
      refine hmul.congr fun n ↦ ?_
      push_cast; ring
    exact squeeze_zero (fun _ ↦ gleasonNorm_nonneg _ _) hbound hC_lim
  refine D.tendsto_of_tendsto_gleasonNorm (h_err.congr fun n ↦ ?_)
  rw [← gleasonNorm_inv D.inv_U₀, mul_inv_rev, inv_inv]

/-- Every connected locally compact Hausdorff first-countable group carrying a `GleasonFrame` is
covered by countably many translates of any open identity neighborhood and is second-countable. -/
theorem exists_countable_cover_and_secondCountable [LocallyCompactSpace L]
    [FirstCountableTopology L] [ConnectedSpace L] (D : GleasonFrame L)
    {W : Set L} (hWo : IsOpen W) (h1W : (1 : L) ∈ W) :
    (∃ a : ℕ → L, ⋃ n : ℕ, (a n • W) = Set.univ) ∧ SecondCountableTopology L := by
  obtain ⟨r₁, logL, hr₁_pos, -, hBo, h1B, -, -, hlog_exp, hexp_log, hlog_cont, -⟩ :=
    exists_exp_localHomeomorph D
  -- Step 1: Compact symmetric neighborhood `K` with `1 ∈ interior K` generates `L`.
  obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds (1 : L)
  let K₀ : Set L := K ∩ K⁻¹
  have hK₀c : IsCompact K₀ := hKc.inter_right hKc.inv.isClosed
  have hKinv_nhds : K⁻¹ ∈ 𝓝 (1 : L) :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hKnhds)
  have hK₀nhds : K₀ ∈ 𝓝 (1 : L) := Filter.inter_mem hKnhds hKinv_nhds
  have h1K₀ : (1 : L) ∈ K₀ := mem_of_mem_nhds hK₀nhds
  have hK₀inv : K₀⁻¹ = K₀ := by
    ext g; simp [K₀, and_comm]
  have hunion_univ : ⋃ m : ℕ, K₀ ^ (m + 1) = Set.univ := by
    let H : Subgroup L := Subgroup.closure (interior K₀)
    have hHopen : IsOpen (H : Set L) :=
      Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset
        (interior_mem_nhds.mpr hK₀nhds) Subgroup.subset_closure)
    have hHclopen : IsClopen (H : Set L) := ⟨Subgroup.isClosed_of_isOpen H hHopen, hHopen⟩
    have hHuniv : (H : Set L) = Set.univ := by
      rcases isClopen_iff.mp hHclopen with hemp | hall
      · exfalso
        have h1 : (1 : L) ∈ (H : Set L) := H.one_mem
        rw [hemp] at h1
        exact h1
      · exact hall
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hgH : g ∈ H := by change g ∈ (H : Set L); rw [hHuniv]; trivial
    have hsub : H ≤ Subgroup.closure K₀ := Subgroup.closure_mono interior_subset
    have hgK : g ∈ Subgroup.closure K₀ := hsub hgH
    refine Subgroup.closure_induction
      (p := fun x _ ↦ ∃ m : ℕ, x ∈ K₀ ^ (m + 1))
      (fun x hx ↦ ⟨0, by simpa using hx⟩)
      ⟨0, by simpa using h1K₀⟩
      (fun a b _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₁ + m₂ + 1, by
        have hadd : m₁ + m₂ + 1 + 1 = (m₁ + 1) + (m₂ + 1) := by omega
        rw [hadd, pow_add]
        exact Set.mul_mem_mul hm₁ hm₂⟩)
      (fun a _ ⟨m, hm⟩ ↦ ⟨m, by
        have hinv_pow : (K₀ ^ (m + 1))⁻¹ = K₀ ^ (m + 1) := by
          rw [← inv_pow, hK₀inv]
        rw [← hinv_pow]
        exact Set.inv_mem_inv.mpr hm⟩) hgK
  -- Step 2: Each compact `K₀ ^ (m + 1)` is covered by finitely many translates of any open `U ∋ 1`.
  have hcover_open : ∀ U : Set L, IsOpen U → (1 : L) ∈ U →
      ∃ a : ℕ → L, ⋃ n : ℕ, (a n • U) = Set.univ := by
    intro U hUo h1U
    have hfin_m : ∀ m : ℕ, ∃ F : Set L, F.Finite ∧ K₀ ^ (m + 1) ⊆ ⋃ x ∈ F, (x • U) := by
      intro m
      have hcm : IsCompact (K₀ ^ (m + 1)) := by
        clear * - hK₀c
        induction m with
        | zero => simpa using hK₀c
        | succ m ih => rw [pow_succ]; exact ih.mul hK₀c
      have hcov : K₀ ^ (m + 1) ⊆ ⋃ x ∈ K₀ ^ (m + 1), (x • U) := by
        intro x hx
        exact Set.mem_biUnion hx ⟨1, h1U, mul_one x⟩
      obtain ⟨F, -, hFfin, hFsub⟩ := hcm.elim_finite_subcover_image
        (fun x _ ↦ hUo.smul x) hcov
      exact ⟨F, hFfin, hFsub⟩
    let S_all : Set L := ⋃ m : ℕ, (hfin_m m).choose
    have hS_count : S_all.Countable :=
      Set.countable_iUnion fun m ↦ (hfin_m m).choose_spec.1.countable
    have hS_ne : S_all.Nonempty := by
      have h1mem : (1 : L) ∈ K₀ ^ 1 := by simpa using h1K₀
      have h1cov := (hfin_m 0).choose_spec.2 h1mem
      simp only [Set.mem_iUnion, exists_prop] at h1cov
      obtain ⟨x, hxF, -⟩ := h1cov
      exact ⟨x, Set.mem_iUnion.mpr ⟨0, hxF⟩⟩
    obtain ⟨a, ha_range⟩ := hS_count.exists_eq_range hS_ne
    refine ⟨a, ?_⟩
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hg : g ∈ ⋃ m : ℕ, K₀ ^ (m + 1) := by rw [hunion_univ]; trivial
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hg
    have hmcov := (hfin_m m).choose_spec.2 hm
    simp only [Set.mem_iUnion, exists_prop] at hmcov
    obtain ⟨x, hxF, hgx⟩ := hmcov
    have hxS : x ∈ S_all := Set.mem_iUnion.mpr ⟨m, hxF⟩
    rw [ha_range] at hxS
    obtain ⟨n, rfl⟩ := hxS
    exact ⟨n, hgx⟩
  obtain ⟨aW, haW⟩ := hcover_open W hWo h1W
  -- Step 3: Build a countable basis using translates of the local `exp` chart `exp '' ball 0 r₁`.
  let E : Set L := exp '' Metric.ball (0 : LieSpace D) r₁
  obtain ⟨aE, haE⟩ := hcover_open E hBo h1B
  have h2nd_Lie : SecondCountableTopology (LieSpace D) := inferInstance
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ :=
    TopologicalSpace.exists_countable_basis (LieSpace D)
  let ℬ_ball : Set (Set (LieSpace D)) := {V ∈ ℬ | V ⊆ Metric.ball (0 : LieSpace D) r₁}
  have hℬ_ball_count : ℬ_ball.Countable := hℬ_count.mono fun _ h ↦ h.1
  let 𝒞 : Set (Set L) := ⋃ n : ℕ, (fun V ↦ aE n • (exp '' V)) '' ℬ_ball
  have h𝒞_count : 𝒞.Countable := Set.countable_iUnion fun _ ↦ hℬ_ball_count.image _
  have h𝒞_basis : TopologicalSpace.IsTopologicalBasis 𝒞 := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro U hU
      obtain ⟨n, V, ⟨hVℬ, hVsub⟩, rfl⟩ := Set.mem_iUnion.mp hU
      have hVo : IsOpen V := hℬ_basis.isOpen hVℬ
      have hexpV_eq : exp '' V = E ∩ (logL ⁻¹' V) := by
        ext g
        constructor
        · rintro ⟨x, hxV, rfl⟩
          have hxB : x ∈ Metric.ball (0 : LieSpace D) r₁ := hVsub hxV
          refine ⟨⟨x, hxB, rfl⟩, ?_⟩
          change logL (exp x) ∈ V
          rwa [hlog_exp x (Metric.ball_subset_closedBall hxB)]
        · rintro ⟨⟨x, hxB, rfl⟩, hxlog⟩
          change logL (exp x) ∈ V at hxlog
          rw [hlog_exp x (Metric.ball_subset_closedBall hxB)] at hxlog
          exact ⟨x, hxlog, rfl⟩
      have hexpV_open : IsOpen (exp '' V) := by
        rw [hexpV_eq]
        have hcontE : ContinuousOn logL E :=
          hlog_cont.mono (Set.image_mono Metric.ball_subset_closedBall)
        exact hcontE.isOpen_inter_preimage hBo hVo
      exact hexpV_open.smul (aE n)
    · intro g U hgU hUo
      have hgcov : g ∈ ⋃ n : ℕ, (aE n • E) := by rw [haE]; trivial
      obtain ⟨n, hgn⟩ := Set.mem_iUnion.mp hgcov
      obtain ⟨y, hyE, rfl⟩ := hgn
      obtain ⟨x, hxB, rfl⟩ := hyE
      have hpre_open : IsOpen (Metric.ball (0 : LieSpace D) r₁ ∩
          (fun z : LieSpace D ↦ aE n * exp z) ⁻¹' U) :=
        Metric.isOpen_ball.inter (hUo.preimage ((continuous_const.mul (continuous_exp D))))
      have hx_mem : x ∈ Metric.ball (0 : LieSpace D) r₁ ∩
          (fun z : LieSpace D ↦ aE n * exp z) ⁻¹' U := ⟨hxB, hgU⟩
      obtain ⟨V, hVℬ, hxV, hVsub⟩ := hℬ_basis.mem_nhds_iff.mp (hpre_open.mem_nhds hx_mem)
      refine ⟨aE n • (exp '' V), ?_, ⟨exp x, ⟨x, hxV, rfl⟩, rfl⟩, ?_⟩
      · exact Set.mem_iUnion.mpr ⟨n, V, ⟨hVℬ, hVsub.trans Set.inter_subset_left⟩, rfl⟩
      · rintro _ ⟨_, ⟨z, hzV, rfl⟩, rfl⟩
        exact (hVsub hzV).2
  exact ⟨⟨aW, haW⟩, ⟨⟨𝒞, h𝒞_count, h𝒞_basis.eq_generateFrom⟩⟩⟩

end TrotterAndTopology

/-! ### Centrality of Compact Subgroups and Nonzero Central Lie Directions -/

section NilpotentAdjoint

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

/-- Every term of the upper central series of a Hausdorff topological group is closed. -/
theorem isClosed_upperCentralSeries (j : ℕ) :
    IsClosed (upperCentralSeries L j : Set L) := by
  induction j with
  | zero =>
    rw [upperCentralSeries_zero]
    exact isClosed_singleton
  | succ j ih =>
    have heq : (upperCentralSeries L (j + 1) : Set L) =
        ⋂ g : L, (fun x : L ↦ ⁅x, g⁆) ⁻¹' (upperCentralSeries L j : Set L) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, mem_upperCentralSeries_succ_iff]
    rw [heq]
    refine isClosed_iInter fun g ↦ ih.preimage ?_
    change Continuous fun x : L ↦ x * g * x⁻¹ * g⁻¹
    fun_prop

/-- If `exp (t • x) ∈ upperCentralSeries L (j + 1)` for all `t : ℝ`, then
`exp (t • (Ad g x - x)) ∈ upperCentralSeries L j` for all `g : L` and `t : ℝ`. -/
theorem Ad_sub_id_mem_upperCentralSeries_lie (D : GleasonFrame L) {j : ℕ} {x : LieSpace D}
    (hx : ∀ t : ℝ, exp (t • x) ∈ upperCentralSeries L (j + 1)) (g : L) :
    ∀ t : ℝ, exp (t • (Ad g x - x)) ∈ upperCentralSeries L j := by
  let y : LieSpace D := Ad g x - x
  have hsmall : ∀ t : ℝ, (‖Ad g x‖ + ‖-x‖) * |t| < D.δ / 2 →
      exp (t • y) ∈ upperCentralSeries L j := by
    intro t ht
    have hlim := tendsto_trotter_pow_small D (Ad g x) (-x) ht
    have hval : (Ad g x + -x).val t = exp (t • y) := by
      rw [← sub_eq_add_neg, exp_smul]
    rw [hval] at hlim
    refine (isClosed_upperCentralSeries j).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hterm : (Ad g x).val (t / ((n + 1 : ℕ) : ℝ)) * (-x).val (t / ((n + 1 : ℕ) : ℝ)) =
        ⁅g, exp ((t / ((n + 1 : ℕ) : ℝ)) • x)⁆ := by
      rw [← exp_smul, ← exp_smul, smul_neg, exp_neg, ← map_smul, exp_Ad, commutatorElement_def]
    rw [hterm]
    have hcomm : ⁅g, exp ((t / ((n + 1 : ℕ) : ℝ)) • x)⁆ ∈ upperCentralSeries L j := by
      have h1 : ⁅exp ((t / ((n + 1 : ℕ) : ℝ)) • x), g⁆ ∈ upperCentralSeries L j :=
        mem_upperCentralSeries_succ_iff.mp (hx _) g
      have hinv : ⁅g, exp ((t / ((n + 1 : ℕ) : ℝ)) • x)⁆ =
          ⁅exp ((t / ((n + 1 : ℕ) : ℝ)) • x), g⁆⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [hinv]
      exact (upperCentralSeries L j).inv_mem h1
    exact (upperCentralSeries L j).pow_mem hcomm (n + 1)
  intro t
  let M : ℝ := ‖Ad g x‖ + ‖-x‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * M * |t| / D.δ)
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have ht_small : (‖Ad g x‖ + ‖-x‖) * |t / ((m + 1 : ℕ) : ℝ)| < D.δ / 2 := by
    rw [abs_div, abs_of_pos hmpos]
    have h1 : 2 * M * |t| < D.δ * ((m + 1 : ℕ) : ℝ) := by
      have h2 := (div_lt_iff₀ D.δ_pos).mp hm
      have h3 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
      nlinarith [D.δ_pos]
    have h2 : M * (|t| / ((m + 1 : ℕ) : ℝ)) < D.δ / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hmpos]; linarith
    have h3 : (‖Ad g x‖ + ‖-x‖) * (|t| / ((m + 1 : ℕ) : ℝ)) ≤
        M * (|t| / ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
        (div_nonneg (abs_nonneg t) (le_of_lt hmpos))
    linarith
  have hstep := hsmall (t / ((m + 1 : ℕ) : ℝ)) ht_small
  have hpow : exp (t • y) = exp ((t / ((m + 1 : ℕ) : ℝ)) • y) ^ (m + 1) := by
    rw [← exp_nsmul_pow, smul_smul]
    congr 2
    field_simp [ne_of_gt hmpos]
  rw [hpow]
  exact (upperCentralSeries L j).pow_mem hstep (m + 1)

/-- In a step-`s` nilpotent Lie group, `(Ad g - id) ^ s = 0` for every `g : L`. -/
theorem Ad_sub_id_pow_eq_zero (D : GleasonFrame L) {s : ℕ} (hnil : IsNilpotentOfStep L s)
    (g : L) :
    (Ad (D := D) g - ContinuousLinearMap.id ℝ (LieSpace D)) ^ s = 0 := by
  let A : LieSpace D →L[ℝ] LieSpace D := Ad (D := D) g - ContinuousLinearMap.id ℝ (LieSpace D)
  have huc : upperCentralSeries L s = ⊤ :=
    (isNilpotentOfStep_iff_upperCentralSeries_eq_top L s).mp hnil
  have hind : ∀ k : ℕ, k ≤ s → ∀ x : LieSpace D,
      ∀ t : ℝ, exp (t • ((A ^ k) x)) ∈ upperCentralSeries L (s - k) := by
    intro k
    induction k with
    | zero =>
      intro _ x t
      simp only [pow_zero, one_apply_eq_self, Nat.sub_zero, huc]
      trivial
    | succ k ih =>
      intro hk x t
      have hk' : k ≤ s := Nat.le_of_succ_le hk
      have hprev := ih hk' x
      have hsub : s - k = (s - (k + 1)) + 1 := by omega
      rw [hsub] at hprev
      have hstep := Ad_sub_id_mem_upperCentralSeries_lie D hprev g t
      have heq : (A ^ (k + 1)) x = Ad g ((A ^ k) x) - (A ^ k) x := by
        rw [pow_succ']
        rfl
      rwa [heq]
  apply ContinuousLinearMap.ext
  intro x
  have h0 := hind s le_rfl x
  rw [Nat.sub_self, upperCentralSeries_zero] at h0
  change (A ^ s) x = 0
  apply LieSpace.ext
  ext t
  have ht := h0 t
  rw [Subgroup.mem_bot, exp_smul] at ht
  exact ht

/-- **Centrality of Compact Subgroups**: every compact subgroup of a connected nilpotent Lie group
is contained in the center. -/
theorem isCentral_of_isCompact_subgroup [FirstCountableTopology L] [ConnectedSpace L]
    (D : GleasonFrame L) {s : ℕ} (hnil : IsNilpotentOfStep L s)
    {C : Subgroup L} (hCc : IsCompact (C : Set L)) :
    C ≤ Subgroup.center L := by
  intro c hcC
  -- Step 1: `Ad c` has uniformly bounded powers since `Ad '' C` is compact.
  have hAdC : IsCompact ((Ad (D := D)) '' (C : Set L)) := hCc.image (continuous_Ad D)
  obtain ⟨B, hB⟩ := hAdC.isBounded.subset_closedBall (0 : LieSpace D →L[ℝ] LieSpace D)
  have hpow_bd : ∀ k : ℕ, ‖(Ad (D := D) c) ^ k‖ ≤ B := fun k ↦ by
    have hAd_pow : (Ad (D := D) c) ^ k = Ad (D := D) (c ^ k) := by
      induction k with
      | zero => rw [pow_zero, pow_zero, Ad_one]; rfl
      | succ k ih => rw [pow_succ, pow_succ, ih, Ad_mul]; rfl
    have hck : c ^ k ∈ (C : Set L) := C.pow_mem hcC k
    rw [hAd_pow]
    have hmem : Ad (D := D) (c ^ k) ∈ Metric.closedBall 0 B := hB ⟨c ^ k, hck, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  -- Step 2: Unipotent `(Ad c - id) ^ s = 0` plus bounded powers forces `Ad c = id`.
  let N : LieSpace D →L[ℝ] LieSpace D := Ad c - ContinuousLinearMap.id ℝ (LieSpace D)
  have hNs : N ^ s = 0 := Ad_sub_id_pow_eq_zero D hnil c
  have hN0 : N = 0 := by
    by_contra hNne
    have hex_nz : ∃ r : ℕ, 1 ≤ r ∧ r < s ∧ N ^ r ≠ 0 := by
      rcases s with _ | s
      · exfalso
        rw [pow_zero] at hNs
        apply hNne
        apply ContinuousLinearMap.ext
        intro x
        have hx : x = 0 := by simpa using congrArg (fun f ↦ f x) hNs
        simp [hx]
      · rcases s with _ | s
        · rw [pow_one] at hNs; exact absurd hNs hNne
        · exact ⟨1, le_rfl, Nat.succ_lt_succ (Nat.succ_pos s), by rwa [pow_one]⟩
    -- Take the largest `r < s` with `N ^ r ≠ 0`.
    classical
    let S_nz : Finset ℕ := (Finset.range s).filter (fun r ↦ 1 ≤ r ∧ N ^ r ≠ 0)
    have hS_ne : S_nz.Nonempty := by
      obtain ⟨r, hr1, hrs, hrnz⟩ := hex_nz
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrs, hr1, hrnz⟩⟩
    let r : ℕ := S_nz.max' hS_ne
    have hr_mem : r ∈ S_nz := Finset.max'_mem S_nz hS_ne
    have hr_lt : r < s := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
    have hr1 : 1 ≤ r := (Finset.mem_filter.mp hr_mem).2.1
    have hr_nz : N ^ r ≠ 0 := (Finset.mem_filter.mp hr_mem).2.2
    have hr_max : ∀ j : ℕ, r < j → N ^ j = 0 := by
      intro j hj
      by_cases hjs : j < s
      · by_contra hjnz
        have hj_mem : j ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjs, by omega, hjnz⟩
        have hle := Finset.le_max' S_nz j hj_mem
        omega
      · have hle : s ≤ j := by omega
        rw [← Nat.add_sub_of_le hle, pow_add, hNs, zero_mul]
    -- Binomial expansion: `(id + N) ^ k = ∑ j ∈ range (r + 1), (k.choose j : ℝ) • N ^ j`.
    have hbinom : ∀ k : ℕ, (Ad (D := D) c) ^ k =
        ∑ j ∈ Finset.range (r + 1), (k.choose j : ℝ) • N ^ j := by
      intro k
      have hAd_eq : Ad (D := D) c = N + 1 := by
        change Ad (D := D) c = (Ad c - ContinuousLinearMap.id ℝ (LieSpace D)) +
          ContinuousLinearMap.id ℝ (LieSpace D)
        abel
      rw [hAd_eq, (Commute.one_right N).add_pow k]
      have hsplit : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) • N ^ j =
          ∑ j ∈ Finset.range (r + 1), (k.choose j : ℝ) • N ^ j := by
        by_cases hkr : k ≤ r
        · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkr)) ?_
          intro j _ hjnot
          rw [Finset.mem_range] at hjnot
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
        · refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
          intro j _ hjnot
          rw [Finset.mem_range] at hjnot
          rw [hr_max j (by omega), smul_zero]
      rw [← hsplit]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
    -- Bound `‖N ^ r‖ * k.choose r ≤ B + ∑ j < r, k.choose j * ‖N ^ j‖` for large `k`.
    have hnorm_pos : 0 < ‖N ^ r‖ := norm_pos_iff.mpr hr_nz
    let A : ℝ := ∑ j ∈ Finset.range r, ‖N ^ j‖
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hchoose_le : ∀ k : ℕ, 2 * r ≤ k → ∀ j ∈ Finset.range r,
        (k.choose j : ℝ) ≤ ((r : ℝ) / ((k - r : ℕ) : ℝ)) * (k.choose r : ℝ) := by
      intro k hk j hj
      rw [Finset.mem_range] at hj
      have hstep : ∀ m : ℕ, m < r →
          (k.choose m : ℝ) ≤ ((r : ℝ) / ((k - r : ℕ) : ℝ)) * (k.choose (m + 1) : ℝ) := by
        intro m hm
        have hid : k.choose (m + 1) * (m + 1) = k.choose m * (k - m) := by
          have := Nat.add_one_mul_choose_eq k m
          have hsub : k - m = k - m := rfl
          -- Use `Nat.choose_succ_right_eq`: `k.choose (m + 1) * (m + 1) = k.choose m * (k - m)`.
          simpa [mul_comm] using Nat.choose_succ_right_eq k m
        have hkm : (k - r : ℕ) ≤ k - m := by omega
        have hm1 : m + 1 ≤ r := by omega
        have hpos_kr : (0 : ℝ) < ((k - r : ℕ) : ℝ) := by
          have : 0 < k - r := by omega
          exact_mod_cast this
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos_kr]
        have h1 : (k.choose m : ℝ) * ((k - r : ℕ) : ℝ) ≤ (k.choose m : ℝ) * ((k - m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hkm) (Nat.cast_nonneg _)
        have h2 : (k.choose m : ℝ) * ((k - m : ℕ) : ℝ) =
            (k.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hid.symm
        have h3 : (k.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
            (k.choose (m + 1) : ℝ) * (r : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hm1) (Nat.cast_nonneg _)
        linarith
      have hmono : ∀ m : ℕ, m ≤ r → (k.choose m : ℝ) ≤ (k.choose r : ℝ) := by
        intro m hm
        have : ∀ d : ℕ, m + d ≤ r → (k.choose m : ℝ) ≤ (k.choose (m + d) : ℝ) := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hmd
            have hprev := ih (by omega)
            have hst := hstep (m + d) (by omega)
            have hfrac : (r : ℝ) / ((k - r : ℕ) : ℝ) ≤ 1 := by
              have hpos_nat : 0 < k - r := by omega
              have hpos_r : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_nat
              rw [div_le_one hpos_r]
              exact_mod_cast (by omega : r ≤ k - r)
            have hle1 : (k.choose (m + d) : ℝ) ≤ (k.choose (m + d + 1) : ℝ) :=
              hst.trans (by
                calc ((r : ℝ) / ((k - r : ℕ) : ℝ)) * (k.choose (m + d + 1) : ℝ)
                    ≤ 1 * (k.choose (m + d + 1) : ℝ) :=
                      mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
                  _ = (k.choose (m + d + 1) : ℝ) := one_mul _)
            exact hprev.trans hle1
        simpa [Nat.add_sub_of_le hm] using this (r - m) (by omega)
      have hst := hstep j hj
      have hmon := hmono (j + 1) (by omega)
      have hfrac_nn : 0 ≤ (r : ℝ) / ((k - r : ℕ) : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact hst.trans (mul_le_mul_of_nonneg_left hmon hfrac_nn)
    -- Pick `k` large enough to violate `‖N ^ r‖ ≤ B / k.choose r + (r / (k - r)) * A`.
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (2 * (|B| + 1) / ‖N ^ r‖)
      (2 * (r : ℝ) * (A + 1) / ‖N ^ r‖))
    let k : ℕ := max (2 * r) (K₀ + r + 1)
    have hk_2r : 2 * r ≤ k := le_max_left _ _
    have hk_kr : K₀ < k - r := by omega
    have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := by
      have : 0 < k - r := by omega
      exact_mod_cast this
    have hchoose_ge : (k - r : ℕ) ≤ k.choose r := by
      have h1 : k ≤ k.choose r := by
        have hstep1 : k = k.choose 1 := (Nat.choose_one_right k).symm
        conv_lhs => rw [hstep1]
        have hmono_nat : ∀ m : ℕ, 1 ≤ m → m ≤ r → k.choose 1 ≤ k.choose m := by
          intro m hm1 hmr
          induction m with
          | zero => omega
          | succ m ih =>
            rcases eq_or_lt_of_le hm1 with h1 | hgt
            · rw [← h1]
            · have hprev := ih (by omega) (by omega)
              have hid := Nat.choose_succ_right_eq k m
              have hle : m + 1 ≤ k - m := by omega
              have hmul : k.choose m * (m + 1) ≤ k.choose (m + 1) * (m + 1) := by
                rw [hid]
                exact Nat.mul_le_mul_left _ hle
              exact hprev.trans (Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m))
        exact hmono_nat r hr1 le_rfl
      omega
    have hkr_pos_choose : (0 : ℝ) < (k.choose r : ℝ) :=
      lt_of_lt_of_le hkr_pos (by exact_mod_cast hchoose_ge)
    have hsum_eq : (k.choose r : ℝ) • N ^ r =
        (Ad (D := D) c) ^ k - ∑ j ∈ Finset.range r, (k.choose j : ℝ) • N ^ j := by
      rw [hbinom k, Finset.sum_range_succ]
      abel
    have htri : (k.choose r : ℝ) * ‖N ^ r‖ ≤
        B + ∑ j ∈ Finset.range r, (k.choose j : ℝ) * ‖N ^ j‖ := by
      have h1 : ‖(k.choose r : ℝ) • N ^ r‖ = (k.choose r : ℝ) * ‖N ^ r‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [← h1, hsum_eq]
      calc ‖(Ad (D := D) c) ^ k - ∑ j ∈ Finset.range r, (k.choose j : ℝ) • N ^ j‖
          ≤ ‖(Ad (D := D) c) ^ k‖ + ‖∑ j ∈ Finset.range r, (k.choose j : ℝ) • N ^ j‖ :=
            norm_sub_le _ _
        _ ≤ B + ∑ j ∈ Finset.range r, ‖(k.choose j : ℝ) • N ^ j‖ :=
            add_le_add (hpow_bd k) (norm_sum_le _ _)
        _ = B + ∑ j ∈ Finset.range r, (k.choose j : ℝ) * ‖N ^ j‖ := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hsum_bd : ∑ j ∈ Finset.range r, (k.choose j : ℝ) * ‖N ^ j‖ ≤
        ((r : ℝ) / ((k - r : ℕ) : ℝ)) * (k.choose r : ℝ) * A := by
      dsimp only [A]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact mul_le_mul_of_nonneg_right (hchoose_le k hk_2r j hj) (norm_nonneg _)
    have hB_small : B / (k.choose r : ℝ) < ‖N ^ r‖ / 2 := by
      have h1 : 2 * (|B| + 1) / ‖N ^ r‖ < ((k - r : ℕ) : ℝ) :=
        lt_trans (lt_of_le_of_lt (le_max_left _ _) hK₀) (by exact_mod_cast hk_kr)
      have h2 : 2 * (|B| + 1) < ‖N ^ r‖ * ((k - r : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hnorm_pos).mp h1
        linarith
      have h3 : B ≤ |B| := le_abs_self B
      have h4 : ((k - r : ℕ) : ℝ) ≤ (k.choose r : ℝ) := by exact_mod_cast hchoose_ge
      rw [div_lt_iff₀ hkr_pos_choose]
      nlinarith
    have hA_small : ((r : ℝ) / ((k - r : ℕ) : ℝ)) * A < ‖N ^ r‖ / 2 := by
      have h1 : 2 * (r : ℝ) * (A + 1) / ‖N ^ r‖ < ((k - r : ℕ) : ℝ) :=
        lt_trans (lt_of_le_of_lt (le_max_right _ _) hK₀) (by exact_mod_cast hk_kr)
      have h2 : 2 * (r : ℝ) * (A + 1) < ‖N ^ r‖ * ((k - r : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hnorm_pos).mp h1
        linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hkr_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hdiv : ‖N ^ r‖ ≤ B / (k.choose r : ℝ) + ((r : ℝ) / ((k - r : ℕ) : ℝ)) * A := by
      have h1 := le_trans htri (add_le_add le_rfl hsum_bd)
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hkr_pos_choose)
      have h3 : (k.choose r : ℝ) * ‖N ^ r‖ / (k.choose r : ℝ) = ‖N ^ r‖ :=
        mul_div_cancel_left₀ _ (ne_of_gt hkr_pos_choose)
      have h4 : (B + ((r : ℝ) / ((k - r : ℕ) : ℝ)) * (k.choose r : ℝ) * A) /
          (k.choose r : ℝ) = B / (k.choose r : ℝ) + ((r : ℝ) / ((k - r : ℕ) : ℝ)) * A := by
        field_simp [ne_of_gt hkr_pos_choose]
      linarith
    linarith
  have hAd_eq : Ad (D := D) c = ContinuousLinearMap.id ℝ (LieSpace D) := sub_eq_zero.mp hN0
  -- Step 3: `c` commutes with an open neighborhood of `1`, hence with all of connected `L`.
  obtain ⟨r₁, -, hr₁_pos, -, hBo, h1B, -, -, -, -, -, -⟩ := exists_exp_localHomeomorph D
  let S_cent : Subgroup L :=
    { carrier := {g : L | g * c = c * g}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change a * b * c = c * (a * b)
        calc a * b * c = a * (b * c) := by group
          _ = a * (c * b) := by rw [hb]
          _ = (a * c) * b := by group
          _ = (c * a) * b := by rw [ha]
          _ = c * (a * b) := by group
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ * c = c * a⁻¹
        calc a⁻¹ * c = a⁻¹ * (c * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * c) * a⁻¹ := by rw [ha]
          _ = c * a⁻¹ := by group }
  have hB_sub : exp '' Metric.ball (0 : LieSpace D) r₁ ⊆ (S_cent : Set L) := by
    rintro _ ⟨x, -, rfl⟩
    change exp x * c = c * exp x
    have h1 := exp_Ad c x
    rw [hAd_eq, ContinuousLinearMap.id_apply] at h1
    calc exp x * c = (c * exp x * c⁻¹) * c := by rw [← h1]
      _ = c * exp x := by group
  have hS_open : IsOpen (S_cent : Set L) :=
    Subgroup.isOpen_of_mem_nhds S_cent (Filter.mem_of_superset (hBo.mem_nhds h1B) hB_sub)
  have hS_clopen : IsClopen (S_cent : Set L) :=
    ⟨Subgroup.isClosed_of_isOpen S_cent hS_open, hS_open⟩
  have hS_univ : (S_cent : Set L) = Set.univ := by
    rcases isClopen_iff.mp hS_clopen with hemp | hall
    · exfalso; have h1 : (1 : L) ∈ (S_cent : Set L) := S_cent.one_mem; rw [hemp] at h1; exact h1
    · exact hall
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ (S_cent : Set L) := by rw [hS_univ]; trivial
  exact hg

end NilpotentAdjoint

/-! ### Central Lie Subalgebra and Exact Additivity of `exp` -/

section CentralLie

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

/-- Exact additivity of `exp` against any central direction: if `exp (t • y) ∈ center L` for all
`t : ℝ`, then `(x + y).val t = x.val t * y.val t` for every `x : LieSpace D` and `t : ℝ`. -/
theorem add_val_of_central (D : GleasonFrame L) (x y : LieSpace D)
    (hy : ∀ t : ℝ, exp (t • y) ∈ Subgroup.center L) (t : ℝ) :
    (x + y).val t = x.val t * y.val t := by
  let γ : OneParam L :=
    { toFun := fun s ↦ x.val s * y.val s
      map_add' := fun a b ↦ by
        rw [x.val.map_add, y.val.map_add]
        have hcomm : x.val b * y.val a = y.val a * x.val b := by
          have ha : y.val a ∈ Subgroup.center L := by simpa [exp_smul] using hy a
          exact Subgroup.mem_center_iff.mp ha (x.val b)
        calc x.val a * x.val b * (y.val a * y.val b)
            = x.val a * (x.val b * y.val a) * y.val b := by group
          _ = x.val a * (y.val a * x.val b) * y.val b := by rw [hcomm]
          _ = x.val a * y.val a * (x.val b * y.val b) := by group
      continuous' := x.val.continuous.mul y.val.continuous }
  have heq : γ = D.trotterAdd x.val y.val :=
    D.eq_trotterAdd_of_O_sq (B := 0) (r := 1) zero_lt_one fun s _ ↦ by
      change gleasonNorm D.U₀ ((x.val s * y.val s) * (x.val s * y.val s)⁻¹) ≤ 0 * s ^ 2
      simp [gleasonNorm_one]
  exact (congrFun (congrArg DFunLike.coe heq) t).symm

/-- Exact exponential addition against a central Lie direction. -/
theorem exp_add_of_central (D : GleasonFrame L) (x y : LieSpace D)
    (hy : ∀ t : ℝ, exp (t • y) ∈ Subgroup.center L) :
    exp (x + y) = exp x * exp y :=
  add_val_of_central D x y hy 1

/-- The central Lie subalgebra `{x : LieSpace D | ∀ t : ℝ, exp (t • x) ∈ Subgroup.center L}`. -/
def centralLieSpace (D : GleasonFrame L) : Submodule ℝ (LieSpace D) where
  carrier := {x : LieSpace D | ∀ t : ℝ, exp (t • x) ∈ Subgroup.center L}
  zero_mem' t := by simp
  add_mem' {x y} hx hy t := by
    rw [exp_smul, add_val_of_central D x y hy t, ← exp_smul, ← exp_smul]
    exact (Subgroup.center L).mul_mem (hx t) (hy t)
  smul_mem' c {x} hx t := by
    rw [smul_smul]
    exact hx (t * c)

/-- Every nontrivial connected nilpotent Lie group has a nonzero central Lie direction. -/
theorem exists_nonzero_mem_centralLieSpace (D : GleasonFrame L) {s : ℕ}
    (hnil : IsNilpotentOfStep L s) (hdim : 0 < Module.finrank ℝ (LieSpace D)) :
    ∃ v ∈ centralLieSpace D, v ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hW1 : ∀ x : LieSpace D, (∀ t : ℝ, exp (t • x) ∈ upperCentralSeries L 1) → x = 0 := by
    intro x hx
    rw [upperCentralSeries_one] at hx
    exact hnone x hx
  have hWj : ∀ j : ℕ, ∀ x : LieSpace D,
      (∀ t : ℝ, exp (t • x) ∈ upperCentralSeries L j) → x = 0 := by
    intro j
    induction j with
    | zero =>
      intro x hx
      apply LieSpace.ext
      ext t
      have ht := hx t
      rw [upperCentralSeries_zero, Subgroup.mem_bot, exp_smul] at ht
      exact ht
    | succ j ih =>
      intro x hx
      refine hW1 x fun t ↦ ?_
      rw [upperCentralSeries_one, Subgroup.mem_center_iff]
      intro g
      have hAd0 : Ad g x - x = 0 := ih _ (Ad_sub_id_mem_upperCentralSeries_lie D hx g)
      have hAd : Ad g x = x := sub_eq_zero.mp hAd0
      have heq := exp_Ad g (t • x)
      rw [map_smul, hAd] at heq
      calc g * exp (t • x) = (g * exp (t • x) * g⁻¹) * g := by group
        _ = exp (t • x) * g := by rw [← heq]
  have huc : upperCentralSeries L s = ⊤ :=
    (isNilpotentOfStep_iff_upperCentralSeries_eq_top L s).mp hnil
  have hsub : Subsingleton (LieSpace D) :=
    ⟨fun x y ↦ by
      have hx : x = 0 := hWj s x fun t ↦ by rw [huc]; trivial
      have hy : y = 0 := hWj s y fun t ↦ by rw [huc]; trivial
      rw [hx, hy]⟩
  have h0 : Module.finrank ℝ (LieSpace D) = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- On the local homeomorphism ball of `exp`, any `x` with `exp x ∈ center L` lies in
`centralLieSpace D`. -/
theorem mem_centralLieSpace_of_exp_mem_center [ConnectedSpace L]
    (D : GleasonFrame L) {r₁ : ℝ} {logL : L → LieSpace D}
    (hlog_exp : ∀ x ∈ Metric.closedBall (0 : LieSpace D) r₁, logL (exp x) = x)
    {x : LieSpace D} (hx : x ∈ Metric.ball (0 : LieSpace D) r₁)
    (hcent : exp x ∈ Subgroup.center L) :
    x ∈ centralLieSpace D := by
  let S_fix : Subgroup L :=
    { carrier := {g : L | Ad g x = x}
      one_mem' := by simp [Ad_one]
      mul_mem' := fun {a b} ha hb ↦ by
        change Ad (a * b) x = x
        rw [Ad_mul, ContinuousLinearMap.comp_apply, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change Ad a⁻¹ x = x
        have h2 : (Ad (D := D) a⁻¹ ∘L Ad (D := D) a) x = Ad (D := D) a⁻¹ x := by
          rw [ContinuousLinearMap.comp_apply, ha]
        rw [← Ad_mul, inv_mul_cancel, Ad_one, ContinuousLinearMap.id_apply] at h2
        exact h2.symm }
  let U : Set L := {g : L | Ad g x ∈ Metric.ball (0 : LieSpace D) r₁}
  have hUo : IsOpen U := Metric.isOpen_ball.preimage (continuous_Ad_apply x)
  have h1U : (1 : L) ∈ U := by
    change Ad (1 : L) x ∈ Metric.ball 0 r₁
    simpa [Ad_one] using hx
  have hU_sub : U ⊆ (S_fix : Set L) := by
    intro g hg
    change Ad g x = x
    have hexp_eq : exp (Ad g x) = exp x := by
      rw [exp_Ad]
      have hcomm := Subgroup.mem_center_iff.mp hcent g
      calc g * exp x * g⁻¹ = (exp x * g) * g⁻¹ := by rw [hcomm]
        _ = exp x := mul_inv_cancel_right _ _
    have h1 := hlog_exp (Ad g x) (Metric.ball_subset_closedBall hg)
    have h2 := hlog_exp x (Metric.ball_subset_closedBall hx)
    rw [← h1, hexp_eq, h2]
  have hS_open : IsOpen (S_fix : Set L) :=
    Subgroup.isOpen_of_mem_nhds S_fix (Filter.mem_of_superset (hUo.mem_nhds h1U) hU_sub)
  have hS_clopen : IsClopen (S_fix : Set L) :=
    ⟨Subgroup.isClosed_of_isOpen S_fix hS_open, hS_open⟩
  have hS_univ : (S_fix : Set L) = Set.univ := by
    rcases isClopen_iff.mp hS_clopen with hemp | hall
    · exfalso; have h1 : (1 : L) ∈ (S_fix : Set L) := S_fix.one_mem; rw [hemp] at h1; exact h1
    · exact hall
  intro t
  rw [Subgroup.mem_center_iff]
  intro g
  have hAdg : Ad g x = x := by
    change g ∈ (S_fix : Set L); rw [hS_univ]; trivial
  have heq := exp_Ad g (t • x)
  rw [map_smul, hAdg] at heq
  calc g * exp (t • x) = (g * exp (t • x) * g⁻¹) * g := by group
    _ = exp (t • x) * g := by rw [← heq]

/-- Subtraction formula for `exp` against a central direction. -/
theorem exp_sub_of_central (D : GleasonFrame L) {x y : LieSpace D}
    (hy : y ∈ centralLieSpace D) :
    exp (x - y) = exp x * (exp y)⁻¹ := by
  rw [sub_eq_add_neg, exp_add_of_central D x (-y) ((centralLieSpace D).neg_mem hy), exp_neg]

end CentralLie


end LieSpace

end Group
