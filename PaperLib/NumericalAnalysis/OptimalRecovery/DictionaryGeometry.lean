module

public import PaperLib.NumericalAnalysis.OptimalRecovery.SubspaceAngle

/-!
# Dictionary $\ell^1$ Geometry and Orthogonal Matching Pursuit for Subspaces

Reusable Hilbert-space infrastructure for complete unit-norm dictionaries, minimal sensor counts,
collective $\ell^1(\mathcal{D})$ norms, Hilbert–Schmidt projection residuals, and weak Collective
and Worst-Case Orthogonal Matching Pursuit (OMP), without finite-dimensionality on `V`.

## Main declarations

- `OptimalRecovery.IsUnitCompleteDict`, `OptimalRecovery.isUnitCompleteDict_def`,
  `OptimalRecovery.isUnitCompleteDict_iff`,
  `OptimalRecovery.isUnitCompleteDict_iff_forall_inner_eq_zero`,
  `OptimalRecovery.minSensorCount`, `OptimalRecovery.minSensorCount_def`,
  `OptimalRecovery.exists_fin_infSupCos_ge_of_isUnitCompleteDict`,
  `OptimalRecovery.exists_pos_minSensorCount_eq_finrank`,
  `OptimalRecovery.minSensorCount_le_finrank_top`,
  `OptimalRecovery.exists_isUnitCompleteDict_minSensorCount_gt`.
- `OptimalRecovery.dictL1Norm`, `OptimalRecovery.dictL1Norm_def`,
  `OptimalRecovery.dictL1Norm_zero`, `OptimalRecovery.dictL1Norm_lt_top_of_mem_span`,
  `OptimalRecovery.dictL1Norm_orthogonal_comp`, `OptimalRecovery.subspaceDictNorm`,
  `OptimalRecovery.subspaceDictNorm_def`, `OptimalRecovery.dictL1Norm_orthonormalBasis_eq`,
  `OptimalRecovery.sqrt_sum_norm_sq_le_dictL1Norm`,
  `OptimalRecovery.sqrt_finrank_le_subspaceDictNorm`.
- `OptimalRecovery.ompSpan`, `OptimalRecovery.ompSubspace`, `OptimalRecovery.ompSubspace_def`,
  `OptimalRecovery.ompResidual`, `OptimalRecovery.ompResidual_def`,
  `OptimalRecovery.ompResidual_orthonormalBasis_eq`,
  `OptimalRecovery.subspaceAngleSin_le_sqrt_ompResidual`,
  `OptimalRecovery.ompResidual_le_mul_subspaceAngleSin_sq`,
  `OptimalRecovery.ompResidual_le_iff_infSupCos`,
  `OptimalRecovery.exists_norm_eq_one_norm_sub_starProjection_eq_subspaceAngleSin`,
  `OptimalRecovery.sum_inner_sub_starProjection_sq`.

## References

- P. Binev, A. Cohen, O. Mula, and J. Nichols, "Greedy algorithms for optimal measurements
  selection in state estimation using reduced models", *SIAM/ASA J. Uncertainty Quantification*
  6(3):1101–1126, 2018.
- R. A. DeVore and V. N. Temlyakov, "Some remarks on greedy algorithms", *Adv. Comput. Math.*
  5(1):173–187, 1996.
- A. R. Barron, A. Cohen, W. Dahmen, and R. A. DeVore, "Approximation and learning by greedy
  algorithms", *Ann. Statist.* 36(1):64–94, 2008.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Matrix BigOperators

namespace OptimalRecovery

/-- Finset Cauchy–Schwarz inequality for absolute products. -/
theorem cs_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, |a i| * |b i| ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, b i ^ 2) := by
  have h1 : (∑ i ∈ s, |a i| * |b i|) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ |a i|) (fun i ↦ |b i|)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2

/-! ### Complete unit-norm dictionaries and extreme sensor-count regimes -/

section Dictionary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A subset `D ⊆ V` of a real inner product space is a *complete unit-norm dictionary* if every
element of `D` has unit norm and `Submodule.span ℝ D` is dense in `V` (Binev, Cohen, Mula, and
Nichols, 2018). -/
def IsUnitCompleteDict (D : Set V) : Prop :=
  (∀ ω ∈ D, ‖ω‖ = 1) ∧ Dense (Submodule.span ℝ D : Set V)

/-- Definitional unfolding of `OptimalRecovery.IsUnitCompleteDict`. -/
theorem isUnitCompleteDict_def (D : Set V) :
    IsUnitCompleteDict D = ((∀ ω ∈ D, ‖ω‖ = 1) ∧ Dense (Submodule.span ℝ D : Set V)) := rfl

/-- Characterization of `OptimalRecovery.IsUnitCompleteDict`. -/
theorem isUnitCompleteDict_iff (D : Set V) :
    IsUnitCompleteDict D ↔ (∀ ω ∈ D, ‖ω‖ = 1) ∧ Dense (Submodule.span ℝ D : Set V) := Iff.rfl

/-- Every element of a complete unit-norm dictionary has norm at most `1`. -/
theorem IsUnitCompleteDict.norm_le_one {D : Set V} (hD : IsUnitCompleteDict D) {ω : V}
    (hω : ω ∈ D) : ‖ω‖ ≤ 1 := (hD.1 ω hω).le

/-- If `D` has dense linear span, any vector orthogonal to all of `D` vanishes. -/
theorem IsUnitCompleteDict.eq_zero_of_forall_inner_eq_zero {D : Set V}
    (hD : IsUnitCompleteDict D) {v : V} (hv : ∀ ω ∈ D, ⟪ω, v⟫_ℝ = 0) : v = 0 := by
  have hspan : ∀ x ∈ (Submodule.span ℝ D : Set V), ⟪x, v⟫_ℝ = 0 := fun x hx ↦
    Submodule.span_induction hv (inner_zero_left v)
      (fun _ _ _ _ hx₁ hx₂ ↦ by rw [inner_add_left, hx₁, hx₂, add_zero])
      (fun a _ _ hx₁ ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx₁, mul_zero]) hx
  exact inner_self_eq_zero.mp (congrFun
    (Continuous.ext_on hD.2 (continuous_id.inner continuous_const) continuous_const hspan) v)

/-- In a complete real inner product space, `IsUnitCompleteDict D` is equivalent to unit
normalization together with `(∀ ω ∈ D, ⟪ω, v⟫_ℝ = 0) → v = 0`. -/
theorem isUnitCompleteDict_iff_forall_inner_eq_zero [CompleteSpace V] (D : Set V) :
    IsUnitCompleteDict D ↔
      (∀ ω ∈ D, ‖ω‖ = 1) ∧ ∀ v : V, (∀ ω ∈ D, ⟪ω, v⟫_ℝ = 0) → v = 0 := by
  refine ⟨fun hD ↦ ⟨hD.1, fun v hv ↦ hD.eq_zero_of_forall_inner_eq_zero hv⟩,
    fun ⟨hnorm, hann⟩ ↦ ⟨hnorm, ?_⟩⟩
  let K : Submodule ℝ V := (Submodule.span ℝ D).topologicalClosure
  have : CompleteSpace K := (Submodule.span ℝ D).isClosed_topologicalClosure.completeSpace_coe
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro x
  have hv0 : x - K.starProjection x = 0 := hann _ fun ω hω ↦ by
    rw [real_inner_comm]; exact K.starProjection_inner_eq_zero x ω
      ((Submodule.span ℝ D).le_topologicalClosure (Submodule.subset_span hω))
  have hxK : x ∈ (K : Set V) := sub_eq_zero.mp hv0 ▸ K.starProjection_apply_mem x
  rwa [(Submodule.span ℝ D).topologicalClosure_coe] at hxK

/-- In a nontrivial space `V`, every complete unit-norm dictionary is nonempty. -/
theorem IsUnitCompleteDict.nonempty [Nontrivial V] {D : Set V} (hD : IsUnitCompleteDict D) :
    D.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (hD.eq_zero_of_forall_inner_eq_zero fun _ h ↦ False.elim h)

/-- The span of any finitely indexed family in `V` is finite-dimensional over `ℝ`. -/
scoped instance instFiniteDimensionalSpanRange {ι : Type*} [Finite ι] (ω : ι → V) :
    FiniteDimensional ℝ (Submodule.span ℝ (Set.range ω)) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range ω)

/-- Minimal number of dictionary elements `ω₁, ..., ωₘ ∈ D` required for `U.infSupCos` to reach
`βstar` (Binev, Cohen, Mula, and Nichols, 2018). -/
noncomputable def minSensorCount (βstar : ℝ) (D : Set V) (U : Submodule ℝ V) : ℕ :=
  sInf { m : ℕ | ∃ ω : Fin m → V, (∀ j, ω j ∈ D) ∧
    βstar ≤ U.infSupCos (Submodule.span ℝ (Set.range ω)) }

/-- Definitional unfolding of `OptimalRecovery.minSensorCount`. -/
theorem minSensorCount_def (βstar : ℝ) (D : Set V) (U : Submodule ℝ V) :
    minSensorCount βstar D U =
      sInf { m : ℕ | ∃ ω : Fin m → V, (∀ j, ω j ∈ D) ∧
        βstar ≤ U.infSupCos (Submodule.span ℝ (Set.range ω)) } := rfl

/-- Any `m`-sensor tuple in `D` achieving `βstar ≤ U.infSupCos (span (range ω))` bounds
`minSensorCount βstar D U` above by `m`. -/
theorem minSensorCount_le_of_exists {βstar : ℝ} {D : Set V} {U : Submodule ℝ V} {m : ℕ}
    {ω : Fin m → V} (hD : ∀ j, ω j ∈ D)
    (hβ : βstar ≤ U.infSupCos (Submodule.span ℝ (Set.range ω))) :
    minSensorCount βstar D U ≤ m := Nat.sInf_le ⟨ω, hD, hβ⟩

private lemma exists_independent_proj_tuple {D : Set V} (hD : IsUnitCompleteDict D)
    (U : Submodule ℝ V) [Module.Finite ℝ U] :
    ∀ k ≤ Module.finrank ℝ U, ∃ ω : Fin k → V,
      (∀ j, ω j ∈ D) ∧ LinearIndependent ℝ (fun j : Fin k ↦ U.orthogonalProjectionOnto (ω j))
  | 0, _ => ⟨Fin.elim0, fun j ↦ j.elim0, linearIndependent_empty_type⟩
  | k + 1, hk => by
    obtain ⟨ω₀, hω₀D, hli⟩ := exists_independent_proj_tuple hD U k (Nat.le_of_succ_le hk)
    let f : Fin k → U := fun j ↦ U.orthogonalProjectionOnto (ω₀ j)
    let S : Submodule ℝ U := Submodule.span ℝ (Set.range f)
    have hdimS : Module.finrank ℝ S = k := by simpa using finrank_span_eq_card hli
    have hS_ne_top : S ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hdimS; omega
    obtain ⟨u₀, hu₀⟩ : ∃ u : U, u ∉ S := by
      by_contra! hall; exact hS_ne_top (eq_top_iff.mpr fun u _ ↦ hall u)
    let v : U := u₀ - S.starProjection u₀
    have hv_ne : v ≠ 0 := fun h0 ↦
      hu₀ (by rw [sub_eq_zero.mp h0]; exact S.starProjection_apply_mem u₀)
    have hv_coe_ne : (v : V) ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
    obtain ⟨d, hdD, hdv⟩ : ∃ d ∈ D, ⟪d, (v : V)⟫_ℝ ≠ 0 := by
      by_contra! hall; exact hv_coe_ne (hD.eq_zero_of_forall_inner_eq_zero hall)
    have hproj_not_mem : U.orthogonalProjectionOnto d ∉ S := fun hmem ↦ hdv <| by
      have heq : ⟪(U.orthogonalProjectionOnto d : U), v⟫_ℝ = ⟪d, (v : V)⟫_ℝ := by
        change ⟪U.starProjection d, (v : V)⟫_ℝ = ⟪d, (v : V)⟫_ℝ
        rw [U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr v.2]
      rw [← heq, real_inner_comm]; exact S.starProjection_inner_eq_zero u₀ _ hmem
    let ω' : Fin (k + 1) → V := Fin.snoc (α := fun _ ↦ V) ω₀ d
    refine ⟨ω', fun j ↦ ?_, ?_⟩
    · refine Fin.lastCases (by simpa [ω'] using hdD) (fun i ↦ by simpa [ω'] using hω₀D i) j
    · have hfn : (fun j : Fin (k + 1) ↦ U.orthogonalProjectionOnto (ω' j)) =
          Fin.snoc (α := fun _ ↦ U) f (U.orthogonalProjectionOnto d) := by
        ext j; refine Fin.lastCases (by simp [ω']) (fun i ↦ by simp [ω', f]) j
      rw [hfn]; exact hli.finSnoc hproj_not_mem

/-- **Minimal `finrank`-sensor positivity**: for any complete unit-norm dictionary `D ⊆ V` and any
finite-dimensional subspace `U ≤ V`, there exist `βstar > 0` and `finrank ℝ U` sensors in `D`
achieving `βstar ≤ U.infSupCos (span (range ω))`, with `minSensorCount βstar D U = finrank ℝ U`
(Binev, Cohen, Mula, and Nichols, 2018). -/
theorem exists_pos_minSensorCount_eq_finrank {D : Set V} (hD : IsUnitCompleteDict D)
    (U : Submodule ℝ V) [Module.Finite ℝ U] :
    ∃ βstar > 0,
      (∃ ω : Fin (Module.finrank ℝ U) → V, (∀ j, ω j ∈ D) ∧
        βstar ≤ U.infSupCos (Submodule.span ℝ (Set.range ω))) ∧
      minSensorCount βstar D U = Module.finrank ℝ U := by
  set n := Module.finrank ℝ U
  by_cases hn : n = 0
  · have hU_bot : U = ⊥ := Submodule.finrank_eq_zero.mp hn
    let ω₀ : Fin n → V := fun j ↦ (Fin.cast hn j).elim0
    have hω₀_cos : U.infSupCos (Submodule.span ℝ (Set.range ω₀)) = 1 := by
      rw [hU_bot, Submodule.infSupCos_bot]
    refine ⟨1 / 2, by positivity, ⟨ω₀, fun j ↦ (Fin.cast hn j).elim0, ?_⟩, ?_⟩
    · rw [hω₀_cos]; norm_num
    · have hle : minSensorCount (1 / 2) D U ≤ n :=
        minSensorCount_le_of_exists (D := D) (ω := ω₀) (fun j ↦ (Fin.cast hn j).elim0)
          (by rw [hω₀_cos]; norm_num)
      omega
  · obtain ⟨ω, hωD, hli⟩ := exists_independent_proj_tuple hD U n le_rfl
    let W := Submodule.span ℝ (Set.range ω)
    let f : Fin n → U := fun j ↦ U.orthogonalProjectionOnto (ω j)
    have hS_top : Submodule.span ℝ (Set.range f) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [n] using finrank_span_eq_card hli)
    have hUW : U ⊓ Wᗮ = ⊥ := eq_bot_iff.mpr fun u ⟨huU, huW⟩ ↦ by
      have hu0 : (⟨u, huU⟩ : U) = 0 := inner_self_eq_zero.mp <| by
        have hmem : (⟨u, huU⟩ : U) ∈ Submodule.span ℝ (Set.range f) := hS_top ▸ trivial
        refine Submodule.span_induction (p := fun z _ ↦ ⟪z, (⟨u, huU⟩ : U)⟫_ℝ = 0)
          (fun z hz ↦ ?_) (inner_zero_left _)
          (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun a _ _ hx ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]) hmem
        obtain ⟨j, rfl⟩ := hz
        change ⟪U.starProjection (ω j), u⟫_ℝ = 0
        rw [U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr huU]
        exact (Submodule.mem_orthogonal W u).mp huW (ω j)
          (Submodule.subset_span (Set.mem_range.mpr ⟨j, rfl⟩))
      exact congrArg Subtype.val hu0
    have hβ_pos : 0 < U.infSupCos W :=
      (Submodule.infSupCos_pos_iff_inf_orthogonal_eq_bot U W).mpr hUW
    refine ⟨U.infSupCos W, hβ_pos, ⟨ω, hωD, le_rfl⟩,
      le_antisymm (minSensorCount_le_of_exists hωD le_rfl) ?_⟩
    refine le_csInf ⟨n, ω, hωD, le_rfl⟩ fun m ⟨ω', _, hβ'⟩ ↦ ?_
    let W' := Submodule.span ℝ (Set.range ω')
    have hUW' : U ⊓ W'ᗮ = ⊥ :=
      (Submodule.infSupCos_pos_iff_inf_orthogonal_eq_bot U W').mp (hβ_pos.trans_le hβ')
    classical
    have hcard : Module.finrank ℝ W' ≤ m := by
      calc Module.finrank ℝ W' ≤ (Set.range ω').toFinset.card := finrank_span_le_card _
        _ = (Finset.univ.image ω').card := by congr 1; ext; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = m := Finset.card_fin m
    exact (Submodule.finrank_le_of_inf_orthogonal_eq_bot hUW').trans hcard

/-- In a finite-dimensional ambient space `V`, every complete unit-norm dictionary achieves
`minSensorCount βstar D U ≤ Module.finrank ℝ V` for any threshold `βstar ≤ 1`. -/
theorem minSensorCount_le_finrank_top [FiniteDimensional ℝ V] {D : Set V}
    (hD : IsUnitCompleteDict D) (U : Submodule ℝ V) {βstar : ℝ} (hβ : βstar ≤ 1) :
    minSensorCount βstar D U ≤ Module.finrank ℝ V := by
  have hfin_top : Module.finrank ℝ (⊤ : Submodule ℝ V) = Module.finrank ℝ V := finrank_top ℝ V
  obtain ⟨ω, hωD, hli⟩ :=
    exists_independent_proj_tuple hD (⊤ : Submodule ℝ V) (Module.finrank ℝ V) hfin_top.ge
  let e : (⊤ : Submodule ℝ V) ≃ₗ[ℝ] V := Submodule.topEquiv
  have hliV : LinearIndependent ℝ ω := by
    have hcomp : ω = e ∘ fun j ↦ (⊤ : Submodule ℝ V).orthogonalProjectionOnto (ω j) := by
      ext j; simp [e, Submodule.starProjection_top]
    rw [hcomp]; exact hli.map' e.toLinearMap e.ker
  have hspan_top : Submodule.span ℝ (Set.range ω) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa using finrank_span_eq_card hliV)
  refine minSensorCount_le_of_exists hωD ?_
  rw [congrArg (fun S : Submodule ℝ V ↦ U.infSupCos S) hspan_top]
  by_cases hU : U = ⊥
  · rw [hU, Submodule.infSupCos_bot]; exact hβ
  · have htop : U.infSupCos ⊤ = 1 := le_antisymm (U.infSupCos_le_one ⊤) <|
      (U.le_infSupCos_iff ⊤ hU).mpr fun u _ ↦ by simp [Submodule.starProjection_top]
    exact htop ▸ hβ

end Dictionary

/-! ### Collective dictionary $\ell^1(\mathcal{D})$ norm and subspace $\ell^1$ constant -/

section DictNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The collective dictionary $\ell^1(\mathcal{D})$ norm of `Ψ : Fin n → V`, valued in `ENNReal`
(Binev, Cohen, Mula, and Nichols, 2018; Barron, Cohen, Dahmen, and DeVore, 2008). -/
noncomputable def dictL1Norm (D : Set V) {n : ℕ} (Ψ : Fin n → V) : ENNReal :=
  sInf { r : ENNReal | ∃ c : D → EuclideanSpace ℝ (Fin n),
    Summable (fun ω : D ↦ ‖c ω‖) ∧
    (∀ i : Fin n, Ψ i = ∑' ω : D, (c ω i) • (ω : V)) ∧
    ENNReal.ofReal (∑' ω : D, ‖c ω‖) = r }

/-- Definitional unfolding of `OptimalRecovery.dictL1Norm`. -/
theorem dictL1Norm_def (D : Set V) {n : ℕ} (Ψ : Fin n → V) :
    dictL1Norm D Ψ =
      sInf { r : ENNReal | ∃ c : D → EuclideanSpace ℝ (Fin n),
        Summable (fun ω : D ↦ ‖c ω‖) ∧
        (∀ i : Fin n, Ψ i = ∑' ω : D, (c ω i) • (ω : V)) ∧
        ENNReal.ofReal (∑' ω : D, ‖c ω‖) = r } := rfl

@[simp, grind =]
theorem dictL1Norm_zero (D : Set V) (n : ℕ) :
    dictL1Norm D (0 : Fin n → V) = 0 := by
  have hmem : (0 : ENNReal) ∈ { r : ENNReal | ∃ c : D → EuclideanSpace ℝ (Fin n),
      Summable (fun ω : D ↦ ‖c ω‖) ∧
      (∀ i : Fin n, (0 : Fin n → V) i = ∑' ω : D, (c ω i) • (ω : V)) ∧
      ENNReal.ofReal (∑' ω : D, ‖c ω‖) = r } := ⟨0, by simp, fun _ ↦ by simp, by simp⟩
  exact le_antisymm (sInf_le hmem) zero_le

private lemma summable_smul_of_summable_norm [CompleteSpace V] {D : Set V}
    (hD : ∀ ω ∈ D, ‖ω‖ ≤ 1) {n : ℕ} {c : D → EuclideanSpace ℝ (Fin n)}
    (hc : Summable (fun ω : D ↦ ‖c ω‖)) (i : Fin n) :
    Summable (fun ω : D ↦ (c ω i) • (ω : V)) :=
  Summable.of_norm_bounded hc fun ω ↦ by
    calc ‖(c ω i) • (ω : V)‖ = ‖c ω i‖ * ‖(ω : V)‖ := norm_smul _ _
      _ ≤ ‖c ω i‖ * 1 := mul_le_mul_of_nonneg_left (hD ω.1 ω.2) (norm_nonneg _)
      _ ≤ ‖c ω‖ := (mul_one _).trans_le (PiLp.norm_apply_le (c ω) i)

/-- Every finite tuple `Ψ : Fin n → V` lying in `Submodule.span ℝ D` has `dictL1Norm D Ψ < ⊤`. -/
theorem dictL1Norm_lt_top_of_mem_span {D : Set V} {n : ℕ} {Ψ : Fin n → V}
    (hΨ : ∀ i : Fin n, Ψ i ∈ Submodule.span ℝ D) :
    dictL1Norm D Ψ < ⊤ := by
  classical
  have hrep : ∀ i : Fin n, ∃ f : D →₀ ℝ, (∑ ω ∈ f.support, f ω • (ω : V)) = Ψ i := fun i ↦ by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      (Finsupp.mem_span_iff_linearCombination ℝ D (Ψ i)).mp (hΨ i)
  choose f hf using hrep
  let S : Finset D := Finset.univ.biUnion fun i ↦ (f i).support
  let c : D → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ f i ω
  have hc_sum : Summable (fun ω : D ↦ ‖c ω‖) := summable_of_ne_finset_zero (s := S) fun ω hω ↦ by
    have h0 : c ω = 0 := by
      ext i
      have hnot : ω ∉ (f i).support := fun hm ↦
        hω (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)
      simpa [c] using Finsupp.notMem_support_iff.mp hnot
    simp [h0]
  have hΨ_sum : ∀ i : Fin n, Ψ i = ∑' ω : D, (c ω i) • (ω : V) := fun i ↦ by
    rw [tsum_eq_sum (s := (f i).support) fun ω hω ↦ by simp [c, Finsupp.notMem_support_iff.mp hω]]
    exact (hf i).symm
  have hmem : ENNReal.ofReal (∑' ω : D, ‖c ω‖) ∈ { r : ENNReal |
      ∃ c : D → EuclideanSpace ℝ (Fin n), Summable (fun ω : D ↦ ‖c ω‖) ∧
      (∀ i : Fin n, Ψ i = ∑' ω : D, (c ω i) • (ω : V)) ∧
      ENNReal.ofReal (∑' ω : D, ‖c ω‖) = r } := ⟨c, hc_sum, hΨ_sum, rfl⟩
  exact (sInf_le hmem).trans_lt ENNReal.ofReal_lt_top

/-- Reindexing `Fin m ≃ Fin n` preserves `OptimalRecovery.dictL1Norm`. -/
theorem dictL1Norm_comp_equiv (D : Set V) {m n : ℕ} (Ψ : Fin n → V) (e : Fin m ≃ Fin n) :
    dictL1Norm D (Ψ ∘ e) = dictL1Norm D Ψ := by
  have hle : ∀ {p q : ℕ} (Φ : Fin q → V) (σ : Fin p ≃ Fin q),
      dictL1Norm D (Φ ∘ σ) ≤ dictL1Norm D Φ := fun {p q} Φ σ ↦ by
    refine le_sInf fun r ⟨c, hc, hΦ, hr⟩ ↦ ?_
    let c' : D → EuclideanSpace ℝ (Fin p) := fun ω ↦ WithLp.toLp 2 fun j ↦ c ω (σ j)
    have hnorm : ∀ ω : D, ‖c' ω‖ = ‖c ω‖ := fun ω ↦ by
      have hsq : ‖c' ω‖ ^ 2 = ‖c ω‖ ^ 2 := by
        simp only [c', PiLp.norm_sq_eq_of_L2]; exact σ.sum_comp fun i ↦ ‖c ω i‖ ^ 2
      rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hsq
    have hmem : r ∈ { r' : ENNReal | ∃ c'' : D → EuclideanSpace ℝ (Fin p),
        Summable (fun ω : D ↦ ‖c'' ω‖) ∧
        (∀ j : Fin p, (Φ ∘ σ) j = ∑' ω : D, (c'' ω j) • (ω : V)) ∧
        ENNReal.ofReal (∑' ω : D, ‖c'' ω‖) = r' } :=
      ⟨c', by simpa [hnorm] using hc, fun j ↦ hΦ (σ j), by simpa [hnorm] using hr⟩
    exact sInf_le hmem
  refine le_antisymm (hle Ψ e) ?_
  have hcomp : (Ψ ∘ e) ∘ e.symm = Ψ := by ext i; simp
  simpa [hcomp] using hle (Ψ ∘ e) e.symm

/-- **Orthogonal-matrix invariance of `OptimalRecovery.dictL1Norm`**: in `[CompleteSpace V]` with
`∀ ω ∈ D, ‖ω‖ ≤ 1`, acting on `Ψ` by `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` preserves
`dictL1Norm D`. -/
theorem dictL1Norm_orthogonal_comp [CompleteSpace V] {D : Set V} (hD : ∀ ω ∈ D, ‖ω‖ ≤ 1)
    {n : ℕ} (Ψ : Fin n → V) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    dictL1Norm D (fun i ↦ ∑ j : Fin n, Q i j • Ψ j) = dictL1Norm D Ψ := by
  have hle : ∀ (Φ : Fin n → V) {M : Matrix (Fin n) (Fin n) ℝ},
      M ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      dictL1Norm D (fun i ↦ ∑ j : Fin n, M i j • Φ j) ≤ dictL1Norm D Φ := fun Φ {M} hM ↦ by
    have hMtM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hM
    refine le_sInf fun r ⟨c, hc, hΦ, hr⟩ ↦ ?_
    let c' : D → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (M *ᵥ (c ω).ofLp)
    have hnorm : ∀ ω : D, ‖c' ω‖ = ‖c ω‖ := fun ω ↦ by
      have hsq : ‖c' ω‖ ^ 2 = ‖c ω‖ ^ 2 := by
        simp only [c', PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
        have hdot : ∀ v : Fin n → ℝ, ∑ i : Fin n, v i ^ 2 = v ⬝ᵥ v := fun v ↦ by
          simp [dotProduct, sq]
        rw [hdot, hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hMtM, Matrix.vecMul_one]
      rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hsq
    have hrep : ∀ i : Fin n, ∑ j : Fin n, M i j • Φ j = ∑' ω : D, (c' ω i) • (ω : V) := fun i ↦ by
      have hsum_j : ∀ j : Fin n, M i j • Φ j = ∑' ω : D, (M i j * c ω j) • (ω : V) := fun j ↦ by
        rw [hΦ j, ← (summable_smul_of_summable_norm hD hc j).tsum_const_smul (M i j)]
        exact tsum_congr fun ω ↦ (mul_smul (M i j) (c ω j) (ω : V)).symm
      simp_rw [hsum_j]
      rw [(Summable.tsum_finsetSum fun j _ ↦ by
        simpa [mul_smul] using (summable_smul_of_summable_norm hD hc j).const_smul (M i j)).symm]
      exact tsum_congr fun ω ↦ by simp [c', Matrix.mulVec, dotProduct, Finset.sum_smul]
    have hmem : r ∈ { r' : ENNReal | ∃ c'' : D → EuclideanSpace ℝ (Fin n),
        Summable (fun ω : D ↦ ‖c'' ω‖) ∧
        (∀ i : Fin n, ∑ j : Fin n, M i j • Φ j = ∑' ω : D, (c'' ω i) • (ω : V)) ∧
        ENNReal.ofReal (∑' ω : D, ‖c'' ω‖) = r' } :=
      ⟨c', by simpa [hnorm] using hc, hrep, by simpa [hnorm] using hr⟩
    exact sInf_le hmem
  refine le_antisymm (hle Ψ hQ) ?_
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by simpa using hQtQ)
  have hinvol : (fun i ↦ ∑ k : Fin n, Qᵀ i k • ∑ j : Fin n, Q k j • Ψ j) = Ψ := by
    ext i; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    calc ∑ j : Fin n, ∑ k : Fin n, (Qᵀ i k * Q k j) • Ψ j
        = ∑ j : Fin n, (Qᵀ * Q) i j • Ψ j := by simp [Finset.sum_smul, Matrix.mul_apply]
      _ = Ψ i := by rw [hQtQ]; simp [Matrix.one_apply]
  have h := hle (fun k ↦ ∑ j : Fin n, Q k j • Ψ j) hQt
  rwa [hinvol] at h

/-- The basis-invariant collective dictionary $\ell^1(\mathcal{D})$ constant $J_{\mathcal{D}}(U)$
of a finite-dimensional subspace `U ≤ V` (Binev, Cohen, Mula, and Nichols, 2018). -/
noncomputable def subspaceDictNorm (D : Set V) (U : Submodule ℝ V) [Module.Finite ℝ U] :
    ENNReal :=
  dictL1Norm D (fun i ↦ ((stdOrthonormalBasis ℝ U) i : V))

/-- Definitional unfolding of `OptimalRecovery.subspaceDictNorm`. -/
theorem subspaceDictNorm_def (D : Set V) (U : Submodule ℝ V) [Module.Finite ℝ U] :
    subspaceDictNorm D U = dictL1Norm D (fun i ↦ ((stdOrthonormalBasis ℝ U) i : V)) := rfl

/-- **Orthonormal-basis invariance of `OptimalRecovery.subspaceDictNorm`**: in `[CompleteSpace V]`
with `∀ ω ∈ D, ‖ω‖ ≤ 1`, `dictL1Norm D (fun i ↦ (bU i : V)) = subspaceDictNorm D U` for every
orthonormal basis `bU : OrthonormalBasis (Fin n) ℝ U`. -/
theorem dictL1Norm_orthonormalBasis_eq [CompleteSpace V] {D : Set V} (hD : ∀ ω ∈ D, ‖ω‖ ≤ 1)
    {n : ℕ} {U : Submodule ℝ V} [Module.Finite ℝ U] (bU : OrthonormalBasis (Fin n) ℝ U) :
    dictL1Norm D (fun i ↦ (bU i : V)) = subspaceDictNorm D U := by
  have hn : n = Module.finrank ℝ U := by
    simpa using (Module.finrank_eq_card_basis bU.toBasis).symm
  let bStd : OrthonormalBasis (Fin n) ℝ U := (stdOrthonormalBasis ℝ U).reindex (finCongr hn.symm)
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪bStd j, bU i⟫_ℝ
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i k; simp only [Matrix.mul_apply, Q, Matrix.of_apply, Matrix.one_apply]
    calc ∑ j : Fin n, ⟪bStd j, bU i⟫_ℝ * (Qᵀ) j k
        = ∑ j : Fin n, ⟪bU i, bStd j⟫_ℝ * ⟪bStd j, bU k⟫_ℝ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]; rfl
      _ = ⟪bU i, bU k⟫_ℝ := bStd.sum_inner_mul_inner (bU i) (bU k)
      _ = if i = k then 1 else 0 := by
            by_cases hik : i = k
            · subst hik; simp [bU.orthonormal.1]
            · simp [hik, bU.orthonormal.2 hik]
  have hrel : (fun i : Fin n ↦ (bU i : V)) =
      fun i : Fin n ↦ ∑ j : Fin n, Q i j • (bStd j : V) := by
    ext i; simpa only [Q, Matrix.of_apply, map_sum, map_smul, Submodule.coe_subtype] using
      (congrArg U.subtype (bStd.sum_repr' (bU i))).symm
  rw [hrel, dictL1Norm_orthogonal_comp hD _ hQ, subspaceDictNorm_def]
  have hbStd_eq : (fun j : Fin n ↦ (bStd j : V)) =
      (fun i ↦ ((stdOrthonormalBasis ℝ U) i : V)) ∘ finCongr hn := by ext j; simp [bStd]
  rw [hbStd_eq]
  exact dictL1Norm_comp_equiv D (fun i ↦ ((stdOrthonormalBasis ℝ U) i : V)) (finCongr hn)

@[simp, grind =]
theorem subspaceDictNorm_bot (D : Set V) :
    subspaceDictNorm D (⊥ : Submodule ℝ V) = 0 := by
  rw [subspaceDictNorm_def]
  have h0 : (fun i : Fin (Module.finrank ℝ (⊥ : Submodule ℝ V)) ↦
      ((stdOrthonormalBasis ℝ (⊥ : Submodule ℝ V)) i : V)) = 0 := by
    ext i; exact False.elim ((Fin.cast (finrank_bot ℝ V) i).elim0)
  rw [h0, dictL1Norm_zero]

/-- Collective dictionary duality inner-product bound in a Hilbert space. -/
theorem sum_inner_dictL1_le [CompleteSpace V] {D : Set V} (hD : ∀ ω ∈ D, ‖ω‖ ≤ 1)
    {n : ℕ} {Ψ : Fin n → V} (hfin : dictL1Norm D Ψ < ⊤) (g : Fin n → V) {S : ℝ}
    (hS0 : 0 ≤ S) (hS : ∀ d ∈ D, √(∑ i : Fin n, ⟪g i, d⟫_ℝ ^ 2) ≤ S) :
    ∑ i : Fin n, ⟪g i, Ψ i⟫_ℝ ≤ (dictL1Norm D Ψ).toReal * S := by
  have hrep_le : ∀ {c : D → EuclideanSpace ℝ (Fin n)}, Summable (fun ω : D ↦ ‖c ω‖) →
      (∀ i : Fin n, Ψ i = ∑' ω : D, (c ω i) • (ω : V)) →
      ∑ i : Fin n, ⟪g i, Ψ i⟫_ℝ ≤ (∑' ω : D, ‖c ω‖) * S := fun {c} hc hΨ ↦ by
    have hinner_i : ∀ i : Fin n, ⟪g i, Ψ i⟫_ℝ = ∑' ω : D, (c ω i) * ⟪g i, (ω : V)⟫_ℝ := fun i ↦ by
      let f : V →L[ℝ] ℝ := innerSL ℝ (g i)
      rw [hΨ i]
      calc ⟪g i, ∑' ω : D, (c ω i) • (ω : V)⟫_ℝ
          = f (∑' ω : D, (c ω i) • (ω : V)) := rfl
        _ = ∑' ω : D, f ((c ω i) • (ω : V)) := f.map_tsum (summable_smul_of_summable_norm hD hc i)
        _ = ∑' ω : D, (c ω i) * ⟪g i, (ω : V)⟫_ℝ := tsum_congr fun ω ↦ by simp [f]
    have hsum_term : ∀ i : Fin n, Summable (fun ω : D ↦ (c ω i) * ⟪g i, (ω : V)⟫_ℝ) := fun i ↦ by
      have hs := (innerSL ℝ (g i)).summable (summable_smul_of_summable_norm hD hc i)
      simpa using hs
    have htsum_eq : ∑ i : Fin n, ⟪g i, Ψ i⟫_ℝ =
        ∑' ω : D, ∑ i : Fin n, (c ω i) * ⟪g i, (ω : V)⟫_ℝ := by
      calc ∑ i : Fin n, ⟪g i, Ψ i⟫_ℝ
          = ∑ i : Fin n, ∑' ω : D, (c ω i) * ⟪g i, (ω : V)⟫_ℝ :=
              Finset.sum_congr rfl fun i _ ↦ hinner_i i
        _ = ∑' ω : D, ∑ i : Fin n, (c ω i) * ⟪g i, (ω : V)⟫_ℝ :=
              (Summable.tsum_finsetSum fun i _ ↦ hsum_term i).symm
    have hpt : ∀ ω : D, ∑ i : Fin n, (c ω i) * ⟪g i, (ω : V)⟫_ℝ ≤ ‖c ω‖ * S := fun ω ↦ by
      have hcs := (Finset.sum_le_sum fun i _ ↦ by
        simpa [abs_mul] using le_abs_self ((c ω i) * ⟪g i, (ω : V)⟫_ℝ)).trans
        (cs_finset Finset.univ (fun i ↦ c ω i) (fun i ↦ ⟪g i, (ω : V)⟫_ℝ))
      have hcω : √(∑ i : Fin n, (c ω i) ^ 2) = ‖c ω‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (c ω)), PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
      exact hcs.trans (by rw [hcω]; exact mul_le_mul_of_nonneg_left (hS ω.1 ω.2) (norm_nonneg _))
    rw [htsum_eq, ← tsum_mul_right]
    exact (hasSum_sum fun i _ ↦ (hsum_term i).hasSum).summable.tsum_le_tsum hpt (hc.mul_right S)
  rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
  · have hne : { r : ENNReal | ∃ c : D → EuclideanSpace ℝ (Fin n),
        Summable (fun ω : D ↦ ‖c ω‖) ∧
        (∀ i : Fin n, Ψ i = ∑' ω : D, (c ω i) • (ω : V)) ∧
        ENNReal.ofReal (∑' ω : D, ‖c ω‖) = r }.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hfin.ne (by rw [dictL1Norm_def, hemp, sInf_empty])
    obtain ⟨_, c, hc, hΨ, _⟩ := hne
    have h := hrep_le hc hΨ; rw [← hS_eq, mul_zero] at h ⊢; exact h
  · have hdiv_le : ENNReal.ofReal ((∑ i : Fin n, ⟪g i, Ψ i⟫_ℝ) / S) ≤ dictL1Norm D Ψ :=
      le_sInf fun r ⟨c, hc, hΨ, hr⟩ ↦ hr ▸ ENNReal.ofReal_le_ofReal
        ((div_le_iff₀ hS_pos).mpr (hrep_le hc hΨ))
    exact (div_le_iff₀ hS_pos).mp ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hdiv_le)

/-- Real-valued Hilbert-norm lower bound `√(∑ i, ‖Ψ i‖ ^ 2) ≤ (dictL1Norm D Ψ).toReal` when
`dictL1Norm D Ψ < ⊤`. -/
theorem sqrt_sum_norm_sq_le_dictL1Norm [CompleteSpace V] {D : Set V} (hD : ∀ ω ∈ D, ‖ω‖ ≤ 1)
    {n : ℕ} {Ψ : Fin n → V} (hfin : dictL1Norm D Ψ < ⊤) :
    √(∑ i : Fin n, ‖Ψ i‖ ^ 2) ≤ (dictL1Norm D Ψ).toReal := by
  set R : ℝ := √(∑ i : Fin n, ‖Ψ i‖ ^ 2)
  by_cases hR0 : R = 0
  · rw [hR0]; exact ENNReal.toReal_nonneg
  have hR_pos : 0 < R := (Real.sqrt_nonneg _).lt_of_ne' hR0
  have h := sum_inner_dictL1_le hD hfin Ψ hR_pos.le fun d hd ↦ by
    have hle : ∑ i : Fin n, ⟪Ψ i, d⟫_ℝ ^ 2 ≤ ∑ i : Fin n, ‖Ψ i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        have h1 : |⟪Ψ i, d⟫_ℝ| ≤ ‖Ψ i‖ := (abs_real_inner_le_norm _ _).trans <| by
          simpa using mul_le_mul_of_nonneg_left (hD d hd) (norm_nonneg _)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact Real.sqrt_le_sqrt hle
  have hR2 : ∑ i : Fin n, ⟪Ψ i, Ψ i⟫_ℝ = R * R := by
    simp_rw [real_inner_self_eq_norm_sq]
    rw [← sq]; exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  exact le_of_mul_le_mul_right (hR2 ▸ h) hR_pos

/-- **Dimension lower bound for `OptimalRecovery.subspaceDictNorm`**: whenever
`∀ ω ∈ D, ‖ω‖ ≤ 1` in `[CompleteSpace V]` and `subspaceDictNorm D U < ⊤`,
`√(Module.finrank ℝ U) ≤ (subspaceDictNorm D U).toReal`. -/
theorem sqrt_finrank_le_subspaceDictNorm [CompleteSpace V] {D : Set V} (hD : ∀ ω ∈ D, ‖ω‖ ≤ 1)
    {U : Submodule ℝ V} [Module.Finite ℝ U] (hfin : subspaceDictNorm D U < ⊤) :
    √(Module.finrank ℝ U) ≤ (subspaceDictNorm D U).toReal := by
  have h := sqrt_sum_norm_sq_le_dictL1Norm hD hfin
  have hsum : (∑ i : Fin (Module.finrank ℝ U), ‖((stdOrthonormalBasis ℝ U) i : V)‖ ^ 2) =
      (Module.finrank ℝ U : ℝ) := by
    have h1 : ∀ i : Fin (Module.finrank ℝ U), ‖((stdOrthonormalBasis ℝ U) i : V)‖ = 1 :=
      fun i ↦ (stdOrthonormalBasis ℝ U).orthonormal.1 i
    simp [h1]
  rwa [hsum] at h

end DictNorm

/-! ### OMP subspaces and Hilbert–Schmidt projection residual -/

section OmpResidual

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cold-started `m`-sensor OMP observation subspace `Submodule.span ℝ (ω '' Set.Iio m)`. -/
def ompSpan (ω : ℕ → V) (m : ℕ) : Submodule ℝ V := Submodule.span ℝ (ω '' Set.Iio m)

/-- Definitional unfolding of `OptimalRecovery.ompSpan`. -/
theorem ompSpan_def (ω : ℕ → V) (m : ℕ) :
    ompSpan ω m = Submodule.span ℝ (ω '' Set.Iio m) := rfl

@[simp, grind =]
theorem ompSpan_zero (ω : ℕ → V) : ompSpan ω 0 = ⊥ := by simp [ompSpan_def]

/-- Every `ompSpan ω m` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalOmpSpan (ω : ℕ → V) (m : ℕ) :
    FiniteDimensional ℝ (ompSpan ω m) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio m).image ω)

/-- Every `ompSpan ω m` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionOmpSpan (ω : ℕ → V) (m : ℕ) :
    (ompSpan ω m).HasOrthogonalProjection :=
  inferInstance

/-- The warm-started `m`-sensor OMP observation subspace
`W₀ ⊔ Submodule.span ℝ (ω '' Set.Iio m)`. -/
def ompSubspace (W₀ : Submodule ℝ V) (ω : ℕ → V) (m : ℕ) : Submodule ℝ V :=
  W₀ ⊔ Submodule.span ℝ (ω '' Set.Iio m)

/-- Definitional unfolding of `OptimalRecovery.ompSubspace`. -/
theorem ompSubspace_def (W₀ : Submodule ℝ V) (ω : ℕ → V) (m : ℕ) :
    ompSubspace W₀ ω m = W₀ ⊔ Submodule.span ℝ (ω '' Set.Iio m) := rfl

/-- When `W₀` is finite-dimensional, `ompSubspace W₀ ω m` is finite-dimensional. -/
instance instFiniteDimensionalOmpSubspace (W₀ : Submodule ℝ V) [Module.Finite ℝ W₀]
    (ω : ℕ → V) (m : ℕ) : FiniteDimensional ℝ (ompSubspace W₀ ω m) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ‹_›).sup
    (Module.Finite.iff_fg.mp
      (FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio m).image ω))))

/-- Whenever `W₀` admits an orthogonal projection and `F` is finite-dimensional, `W₀ ⊔ F` admits an
orthogonal projection (without requiring completeness of `V`). -/
scoped instance instHasOrthogonalProjectionSupFinite (W₀ F : Submodule ℝ V)
    [W₀.HasOrthogonalProjection] [FiniteDimensional ℝ F] :
    (W₀ ⊔ F).HasOrthogonalProjection where
  exists_orthogonal v := by
    let F' : Submodule ℝ V := F.map W₀ᗮ.starProjection.toLinearMap
    have hF'_le : F' ≤ W₀ᗮ := by rintro _ ⟨f, _, rfl⟩; exact W₀ᗮ.starProjection_apply_mem f
    let w : V := W₀.starProjection v + F'.starProjection v
    have hw_mem : w ∈ W₀ ⊔ F := by
      obtain ⟨f, hf, hf_eq⟩ := F'.starProjection_apply_mem v
      have hsplit : (W₀ᗮ.starProjection.toLinearMap f : V) = f - W₀.starProjection f :=
        W₀.starProjection_orthogonal_val f
      have hw_eq : w = (W₀.starProjection v - W₀.starProjection f) + f := by
        dsimp only [w]; rw [← hf_eq, hsplit]; abel
      rw [hw_eq]
      exact Submodule.add_mem_sup
        (W₀.sub_mem (W₀.starProjection_apply_mem v) (W₀.starProjection_apply_mem f)) hf
    refine ⟨w, hw_mem, (Submodule.mem_orthogonal _ _).mpr fun z hz ↦ ?_⟩
    rcases Submodule.mem_sup.mp hz with ⟨w₀, hw₀, f, hf, rfl⟩
    have hf_decomp : f = W₀.starProjection f + W₀ᗮ.starProjection f := by
      rw [W₀.starProjection_orthogonal_val, add_sub_cancel]
    have hW₀_orth : ∀ u₀ ∈ W₀, ⟪u₀, v - w⟫_ℝ = 0 := fun u₀ hu₀ ↦ by
      have h1 : ⟪u₀, v - W₀.starProjection v⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact W₀.starProjection_inner_eq_zero v u₀ hu₀
      have h2 : ⟪u₀, F'.starProjection v⟫_ℝ = 0 :=
        W₀.inner_right_of_mem_orthogonal hu₀ (hF'_le (F'.starProjection_apply_mem v))
      rw [show v - w = (v - W₀.starProjection v) - F'.starProjection v from by dsimp only [w]; abel,
        inner_sub_right, h1, h2, sub_zero]
    have hF'_orth : ∀ u' ∈ F', ⟪u', v - w⟫_ℝ = 0 := fun u' hu' ↦ by
      have h1 : ⟪u', v - F'.starProjection v⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact F'.starProjection_inner_eq_zero v u' hu'
      have h2 : ⟪u', W₀.starProjection v⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (W₀.starProjection_apply_mem v) (hF'_le hu')
      rw [show v - w = (v - F'.starProjection v) - W₀.starProjection v from by dsimp only [w]; abel,
        inner_sub_right, h1, h2, sub_zero]
    have hz_eq : w₀ + f = (w₀ + W₀.starProjection f) + W₀ᗮ.starProjection f := by
      conv_lhs => rw [hf_decomp]
      abel
    have hf'_mem : W₀ᗮ.starProjection f ∈ F' := ⟨f, hf, rfl⟩
    rw [hz_eq, inner_add_left,
      hW₀_orth _ (W₀.add_mem hw₀ (W₀.starProjection_apply_mem f)), hF'_orth _ hf'_mem, add_zero]

/-- Whenever `W₀` admits an orthogonal projection, `ompSubspace W₀ ω m` admits an orthogonal
projection. -/
instance instHasOrthogonalProjectionOmpSubspace (W₀ : Submodule ℝ V)
    [W₀.HasOrthogonalProjection] (ω : ℕ → V) (m : ℕ) :
    (ompSubspace W₀ ω m).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (ω '' Set.Iio m)) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio m).image ω)
  exact instHasOrthogonalProjectionSupFinite W₀ (Submodule.span ℝ (ω '' Set.Iio m))

@[simp, grind =]
theorem ompSubspace_zero (W₀ : Submodule ℝ V) (ω : ℕ → V) :
    ompSubspace W₀ ω 0 = W₀ := by simp [ompSubspace_def]

@[simp, grind =]
theorem ompSubspace_bot (ω : ℕ → V) (m : ℕ) :
    ompSubspace ⊥ ω m = ompSpan ω m := by simp [ompSubspace_def, ompSpan_def]

/-- Stepwise recurrence `ompSubspace W₀ ω (k + 1) = ompSubspace W₀ ω k ⊔ (ℝ ∙ ω k)`. -/
theorem ompSubspace_succ (W₀ : Submodule ℝ V) (ω : ℕ → V) (k : ℕ) :
    ompSubspace W₀ ω (k + 1) = ompSubspace W₀ ω k ⊔ (ℝ ∙ ω k) := by
  have hIio : Set.Iio (k + 1) = insert k (Set.Iio k) := by
    ext j; simp only [Set.mem_Iio, Set.mem_insert_iff]; omega
  rw [ompSubspace_def, ompSubspace_def, hIio, Set.image_insert_eq, Submodule.span_insert,
    sup_comm (ℝ ∙ ω k), sup_assoc]

/-- Monotonicity of `ompSubspace W₀ ω` in the sensor count `m`. -/
theorem ompSubspace_mono (W₀ : Submodule ℝ V) (ω : ℕ → V) :
    Monotone (ompSubspace W₀ ω) := fun _ _ hmn ↦
  sup_le_sup_left (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))) W₀

/-- Monotonicity of `ompSpan ω` in the sensor count `m`. -/
theorem ompSpan_mono (ω : ℕ → V) : Monotone (ompSpan ω) := fun _ _ hmn ↦
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))

/-- `ompSubspace W₀ ω m` depends only on the values of `ω` at indices `< m`. -/
theorem ompSubspace_congr (W₀ : Submodule ℝ V) {ω₁ ω₂ : ℕ → V} {m : ℕ}
    (h : ∀ j < m, ω₁ j = ω₂ j) :
    ompSubspace W₀ ω₁ m = ompSubspace W₀ ω₂ m := by
  rw [ompSubspace_def, ompSubspace_def, Set.image_congr fun j hj ↦ h j (Set.mem_Iio.mp hj)]

/-- The Hilbert–Schmidt squared projection residual
$\sum_{i=1}^n \|\Phi_i - P_W \Phi_i\|^2$ of `Φ : Fin n → V` onto `W`
(Binev, Cohen, Mula, and Nichols, 2018). -/
noncomputable def ompResidual {n : ℕ} (Φ : Fin n → V) (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] : ℝ :=
  ∑ i : Fin n, ‖Φ i - W.starProjection (Φ i)‖ ^ 2

/-- Definitional unfolding of `OptimalRecovery.ompResidual`. -/
theorem ompResidual_def {n : ℕ} (Φ : Fin n → V) (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] :
    ompResidual Φ W = ∑ i : Fin n, ‖Φ i - W.starProjection (Φ i)‖ ^ 2 := rfl

/-- `OptimalRecovery.ompResidual` is nonnegative. -/
theorem ompResidual_nonneg {n : ℕ} (Φ : Fin n → V) (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] : 0 ≤ ompResidual Φ W :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem ompResidual_top {n : ℕ} (Φ : Fin n → V) : ompResidual Φ ⊤ = 0 := by
  simp [ompResidual_def, Submodule.starProjection_top]

@[simp, grind =]
theorem ompResidual_bot {n : ℕ} (Φ : Fin n → V) :
    ompResidual Φ ⊥ = ∑ i : Fin n, ‖Φ i‖ ^ 2 := by simp [ompResidual_def]

/-- Antitonicity of `OptimalRecovery.ompResidual` in the observation subspace `W`. -/
theorem ompResidual_anti {n : ℕ} (Φ : Fin n → V) {W₁ W₂ : Submodule ℝ V}
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection] (hW : W₁ ≤ W₂) :
    ompResidual Φ W₂ ≤ ompResidual Φ W₁ := by
  refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← W₂.starProjection_orthogonal_val, ← W₁.starProjection_orthogonal_val]
  have heq : W₂ᗮ.starProjection (Φ i) = W₂ᗮ.starProjection (W₁ᗮ.starProjection (Φ i)) := by
    rw [W₁.starProjection_orthogonal_val, map_sub, (W₂ᗮ.starProjection_apply_eq_zero_iff).mpr
      (W₂.le_orthogonal_orthogonal (hW (W₁.starProjection_apply_mem (Φ i)))), sub_zero]
  rw [heq]; exact W₂ᗮ.norm_starProjection_apply_le _

/-- **Orthonormal-basis invariance of `OptimalRecovery.ompResidual`**: for any two orthonormal
bases `b₁ : OrthonormalBasis (Fin n) ℝ U` and `b₂ : OrthonormalBasis (Fin m) ℝ U` of `U`,
`ompResidual` takes the same value. -/
theorem ompResidual_orthonormalBasis_eq {n m : ℕ} {U : Submodule ℝ V}
    (b₁ : OrthonormalBasis (Fin n) ℝ U) (b₂ : OrthonormalBasis (Fin m) ℝ U)
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    ompResidual (fun i ↦ (b₁ i : V)) W = ompResidual (fun j ↦ (b₂ j : V)) W := by
  have hexpand : ∀ i : Fin n, Wᗮ.starProjection (b₁ i : V) =
      ∑ j : Fin m, ⟪b₂ j, b₁ i⟫_ℝ • Wᗮ.starProjection (b₂ j : V) := fun i ↦ by
    have hb : (b₁ i : V) = ∑ j : Fin m, ⟪b₂ j, b₁ i⟫_ℝ • (b₂ j : V) := by
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using
        (congrArg U.subtype (b₂.sum_repr' (b₁ i))).symm
    conv_lhs => rw [hb]
    simp only [map_sum, map_smul]
  simp only [ompResidual_def, ← W.starProjection_orthogonal_val]
  calc ∑ i : Fin n, ‖Wᗮ.starProjection (b₁ i : V)‖ ^ 2
      = ∑ i : Fin n, ⟪Wᗮ.starProjection (b₁ i : V), Wᗮ.starProjection (b₁ i : V)⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq _).symm
    _ = ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m,
          (⟪b₂ j, b₁ i⟫_ℝ * ⟪b₁ i, b₂ k⟫_ℝ) *
            ⟪Wᗮ.starProjection (b₂ j : V), Wᗮ.starProjection (b₂ k : V)⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hexpand i, sum_inner]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm (b₂ k)]
            ring
    _ = ∑ j : Fin m, ∑ k : Fin m, (∑ i : Fin n, ⟪b₂ j, b₁ i⟫_ℝ * ⟪b₁ i, b₂ k⟫_ℝ) *
          ⟪Wᗮ.starProjection (b₂ j : V), Wᗮ.starProjection (b₂ k : V)⟫_ℝ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin m, ‖Wᗮ.starProjection (b₂ j : V)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp_rw [b₁.sum_inner_mul_inner]
            rw [Finset.sum_eq_single j]
            · rw [real_inner_self_eq_norm_sq (b₂ j), b₂.orthonormal.1 j, one_pow, one_mul,
                real_inner_self_eq_norm_sq]
            · intro k _ hkj; rw [b₂.orthonormal.2 (Ne.symm hkj), zero_mul]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Squared projection angle bound `U.subspaceAngleSin W ^ 2 ≤ ompResidual (fun i ↦ (bU i : V)) W`.
-/
theorem subspaceAngleSin_sq_le_ompResidual {n : ℕ} {U : Submodule ℝ V}
    (bU : OrthonormalBasis (Fin n) ℝ U) (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    U.subspaceAngleSin W ^ 2 ≤ ompResidual (fun i ↦ (bU i : V)) W := by
  have hle : U.subspaceAngleSin W ≤ √(ompResidual (fun i ↦ (bU i : V)) W) :=
    (U.subspaceAngleSin_le_iff W (Real.sqrt_nonneg _)).mpr fun u hu ↦ by
      let u' : U := ⟨u, hu⟩
      have hu_sum : u = ∑ i : Fin n, ⟪bU i, u'⟫_ℝ • (bU i : V) := by
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using
          (congrArg U.subtype (bU.sum_repr' u')).symm
      have hu_norm_sq : ∑ i : Fin n, ⟪bU i, u'⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using bU.sum_sq_norm_inner_right u'
      have hsub : u - W.starProjection u =
          ∑ i : Fin n, ⟪bU i, u'⟫_ℝ • ((bU i : V) - W.starProjection (bU i : V)) := by
        conv_lhs => rw [hu_sum]
        simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
      calc ‖u - W.starProjection u‖
          ≤ ∑ i : Fin n, |⟪bU i, u'⟫_ℝ| * |‖(bU i : V) - W.starProjection (bU i : V)‖| := by
              rw [hsub]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
        _ ≤ √(∑ i : Fin n, ⟪bU i, u'⟫_ℝ ^ 2) *
              √(∑ i : Fin n, ‖(bU i : V) - W.starProjection (bU i : V)‖ ^ 2) :=
              cs_finset Finset.univ (fun i ↦ ⟪bU i, u'⟫_ℝ)
                (fun i ↦ ‖(bU i : V) - W.starProjection (bU i : V)‖)
        _ = √(ompResidual (fun i ↦ (bU i : V)) W) * ‖u‖ := by
              rw [ompResidual_def, mul_comm, hu_norm_sq, Real.sqrt_sq (norm_nonneg u)]
  have hsq := pow_le_pow_left₀ (U.subspaceAngleSin_nonneg W) hle 2
  rwa [Real.sq_sqrt (ompResidual_nonneg _ W)] at hsq

/-- Operator-norm vs Hilbert–Schmidt residual bound
`U.subspaceAngleSin W ≤ √(ompResidual (fun i ↦ (bU i : V)) W)`. -/
theorem subspaceAngleSin_le_sqrt_ompResidual {n : ℕ} {U : Submodule ℝ V}
    (bU : OrthonormalBasis (Fin n) ℝ U) (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    U.subspaceAngleSin W ≤ √(ompResidual (fun i ↦ (bU i : V)) W) := by
  rw [← Real.sqrt_sq (U.subspaceAngleSin_nonneg W)]
  exact Real.sqrt_le_sqrt (subspaceAngleSin_sq_le_ompResidual bU W)

/-- Upper framing `ompResidual (fun i ↦ (bU i : V)) W ≤ n * U.subspaceAngleSin W ^ 2`. -/
theorem ompResidual_le_mul_subspaceAngleSin_sq {n : ℕ} {U : Submodule ℝ V}
    (bU : OrthonormalBasis (Fin n) ℝ U) (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    ompResidual (fun i ↦ (bU i : V)) W ≤ (n : ℝ) * U.subspaceAngleSin W ^ 2 := by
  rw [ompResidual_def]
  calc ∑ i : Fin n, ‖(bU i : V) - W.starProjection (bU i : V)‖ ^ 2
      ≤ ∑ _i : Fin n, U.subspaceAngleSin W ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (by
            have h1 : ‖(bU i : V)‖ = 1 := bU.orthonormal.1 i
            simpa [h1] using U.norm_sub_starProjection_le_subspaceAngleSin_mul_norm W (bU i).2) 2
    _ = (n : ℝ) * U.subspaceAngleSin W ^ 2 := by simp

/-- Sufficient residual threshold criterion for inf–sup stability: if `0 ≤ γ` and
`ompResidual (fun i ↦ (bU i : V)) W ≤ 1 - γ ^ 2`, then `γ ≤ U.infSupCos W`. -/
theorem ompResidual_le_iff_infSupCos {n : ℕ} {U : Submodule ℝ V}
    (bU : OrthonormalBasis (Fin n) ℝ U) (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hres : ompResidual (fun i ↦ (bU i : V)) W ≤ 1 - γ ^ 2) :
    γ ≤ U.infSupCos W := by
  have hsin : U.subspaceAngleSin W ^ 2 ≤ 1 - γ ^ 2 :=
    (subspaceAngleSin_sq_le_ompResidual bU W).trans hres
  rw [U.infSupCos_eq_sqrt_one_sub_subspaceAngleSin_sq W, ← Real.sqrt_sq hγ₀]
  exact Real.sqrt_le_sqrt (by linarith)

/-- For any complete unit-norm dictionary `D`, any finite-dimensional subspace `U`, and any
threshold `βstar < 1`, finitely many dictionary elements achieve
`βstar ≤ U.infSupCos (span (range ω))`. -/
theorem exists_fin_infSupCos_ge_of_isUnitCompleteDict {D : Set V} (hD : IsUnitCompleteDict D)
    (U : Submodule ℝ V) [Module.Finite ℝ U] {βstar : ℝ} (hβ : βstar < 1) :
    ∃ (m : ℕ) (ω : Fin m → V), (∀ j, ω j ∈ D) ∧
      βstar ≤ U.infSupCos (Submodule.span ℝ (Set.range ω)) := by
  classical
  by_cases hU : U = ⊥
  · refine ⟨0, Fin.elim0, fun j ↦ j.elim0, ?_⟩; rw [hU, Submodule.infSupCos_bot]; exact hβ.le
  set n := Module.finrank ℝ U
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hU (Submodule.finrank_eq_zero.mp h0)
  let bU : OrthonormalBasis (Fin n) ℝ U := stdOrthonormalBasis ℝ U
  let γ : ℝ := max βstar 0
  have hγ1 : γ < 1 := max_lt hβ zero_lt_one
  have h1γ : 0 < 1 - γ ^ 2 := by
    have hγ_nonneg : 0 ≤ γ := le_max_right _ _
    nlinarith
  let δ : ℝ := √((1 - γ ^ 2) / n)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos h1γ (Nat.cast_pos.mpr hn_pos))
  have happrox : ∀ i : Fin n, ∃ ψ ∈ Submodule.span ℝ D, ‖(bU i : V) - ψ‖ < δ := fun i ↦ by
    obtain ⟨ψ, hψ, hdist⟩ := Metric.mem_closure_iff.mp (hD.2 (bU i : V)) δ hδ_pos
    exact ⟨ψ, hψ, by simpa [dist_eq_norm] using hdist⟩
  choose ψ hψ_mem hψ_norm using happrox
  choose S hSD hψS using fun i ↦ Submodule.mem_span_finite_of_mem_span (hψ_mem i)
  let T : Finset V := Finset.univ.biUnion S
  let e : Fin T.card ≃ T := T.equivFin.symm
  let ω : Fin T.card → V := fun j ↦ (e j : V)
  have hrange : Set.range ω = (↑T : Set V) := by
    ext x; simp only [Set.mem_range, ω, Finset.mem_coe]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  let W := Submodule.span ℝ (Set.range ω)
  have hψW : ∀ i : Fin n, ψ i ∈ W := fun i ↦ by
    change ψ i ∈ Submodule.span ℝ (Set.range ω); rw [hrange]
    exact Submodule.span_mono
      (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem S (Finset.mem_univ i))) (hψS i)
  have hres : ompResidual (fun i ↦ (bU i : V)) W ≤ 1 - γ ^ 2 := by
    rw [ompResidual_def]
    calc ∑ i : Fin n, ‖(bU i : V) - W.starProjection (bU i : V)‖ ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (by
            rw [← W.starProjection_orthogonal_val]
            have heq : Wᗮ.starProjection (bU i : V) = Wᗮ.starProjection ((bU i : V) - ψ i) := by
              rw [map_sub, (Wᗮ.starProjection_apply_eq_zero_iff).mpr
                (W.le_orthogonal_orthogonal (hψW i)), sub_zero]
            have hle_p : ‖Wᗮ.starProjection ((bU i : V) - ψ i)‖ ≤ ‖(bU i : V) - ψ i‖ :=
              Wᗮ.norm_starProjection_apply_le _
            exact (heq ▸ hle_p).trans (hψ_norm i).le) 2
      _ = (n : ℝ) * ((1 - γ ^ 2) / n) := by
            have hδ2 : δ ^ 2 = (1 - γ ^ 2) / n := Real.sq_sqrt (by positivity)
            simp [hδ2]
      _ = 1 - γ ^ 2 := mul_div_cancel₀ _ (Nat.cast_pos.mpr hn_pos).ne'
  have hTD : (↑T : Set V) ⊆ D := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨i, _, hxS⟩; exact hSD i hxS
  exact ⟨T.card, ω, fun j ↦ hTD (e j).2,
    (le_max_left βstar 0).trans (ompResidual_le_iff_infSupCos bU W (le_max_right _ _) hres)⟩

private lemma infinite_dim_ne_top (hV : ¬ FiniteDimensional ℝ V)
    {F : Submodule ℝ V} (hF : FiniteDimensional ℝ F) : F ≠ ⊤ := fun htop ↦ hV <| by
  have : Module.Finite ℝ (⊤ : Submodule ℝ V) := htop ▸ hF
  exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := V))

private noncomputable def infiniteOrthonormalSeq (hV : ¬ FiniteDimensional ℝ V) (φ₁ : V) : ℕ → V :=
  WellFounded.fix (C := fun _ ↦ V) Nat.lt_wfRel.wf fun k prev ↦
    let F : Submodule ℝ V := Submodule.span ℝ (insert φ₁ (Set.range fun j : Fin k ↦ prev j.1 j.2))
    let hF : FiniteDimensional ℝ F :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert φ₁)
    let hF_ex : ∃ x : V, x ∉ F := by
      by_contra! hall; exact infinite_dim_ne_top hV hF (eq_top_iff.mpr fun x _ ↦ hall x)
    let x := Classical.choose hF_ex
    let y := x - F.starProjection x
    ‖y‖⁻¹ • y

private lemma infiniteOrthonormalSeq_spec (hV : ¬ FiniteDimensional ℝ V) (φ₁ : V) :
    Orthonormal ℝ (infiniteOrthonormalSeq hV φ₁) ∧
      ∀ k : ℕ, ⟪φ₁, infiniteOrthonormalSeq hV φ₁ k⟫_ℝ = 0 := by
  set ψ := infiniteOrthonormalSeq hV φ₁
  have hstep : ∀ k : ℕ, ‖ψ k‖ = 1 ∧
      ψ k ∈ (Submodule.span ℝ (insert φ₁ (Set.range fun j : Fin k ↦ ψ j.1)))ᗮ := fun k ↦ by
    have hfix : ψ k = (let F : Submodule ℝ V :=
          Submodule.span ℝ (insert φ₁ (Set.range fun j : Fin k ↦ ψ j.1))
        let hF : FiniteDimensional ℝ F :=
          FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert φ₁)
        let hF_ex : ∃ x : V, x ∉ F := by
          by_contra! hall; exact infinite_dim_ne_top hV hF (eq_top_iff.mpr fun x _ ↦ hall x)
        let x := Classical.choose hF_ex
        let y := x - F.starProjection x
        ‖y‖⁻¹ • y) := WellFounded.fix_eq Nat.lt_wfRel.wf _ k
    set F : Submodule ℝ V := Submodule.span ℝ (insert φ₁ (Set.range fun j : Fin k ↦ ψ j.1))
    let hF : FiniteDimensional ℝ F :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert φ₁)
    have hF_ex : ∃ x : V, x ∉ F := by
      by_contra! hall; exact infinite_dim_ne_top hV hF (eq_top_iff.mpr fun x _ ↦ hall x)
    set x := Classical.choose hF_ex
    have hx : x ∉ F := Classical.choose_spec hF_ex
    set y := x - F.starProjection x
    have hy_ne : y ≠ 0 := sub_ne_zero.mpr fun heq ↦ hx (heq ▸ F.starProjection_apply_mem x)
    rw [hfix, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
    exact ⟨rfl, Fᗮ.smul_mem _ (F.sub_starProjection_mem_orthogonal x)⟩
  refine ⟨⟨fun k ↦ (hstep k).1, fun i j hij ↦ ?_⟩, fun k ↦ ?_⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmem : ψ i ∈ Submodule.span ℝ (insert φ₁ (Set.range fun l : Fin j ↦ ψ l.1)) :=
        Submodule.subset_span (Set.mem_insert_of_mem φ₁ (Set.mem_range.mpr ⟨⟨i, hlt⟩, rfl⟩))
      exact (Submodule.mem_orthogonal _ _).mp (hstep j).2 _ hmem
    · have hmem : ψ j ∈ Submodule.span ℝ (insert φ₁ (Set.range fun l : Fin i ↦ ψ l.1)) :=
        Submodule.subset_span (Set.mem_insert_of_mem φ₁ (Set.mem_range.mpr ⟨⟨j, hgt⟩, rfl⟩))
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp (hstep i).2 _ hmem
  · have hmem : φ₁ ∈ Submodule.span ℝ (insert φ₁ (Set.range fun l : Fin k ↦ ψ l.1)) :=
      Submodule.subset_span (Set.mem_insert φ₁ _)
    exact (Submodule.mem_orthogonal _ _).mp (hstep k).2 _ hmem

/-- **Arbitrarily large minimal sensor count in infinite dimension**: if `V` is a complete
infinite-dimensional real inner product space, `U ≤ V` is a nontrivial finite-dimensional subspace,
`0 < βstar < 1`, and `M : ℕ`, there exists a complete unit-norm dictionary `D ⊆ V` such that every
`m ≤ M` sensors `ω : Fin m → V` in `D` satisfy `U.infSupCos (span (range ω)) < βstar`, and hence
`M < minSensorCount βstar D U` (Binev, Cohen, Mula, and Nichols, 2018). -/
theorem exists_isUnitCompleteDict_minSensorCount_gt [CompleteSpace V]
    (hV : ¬ FiniteDimensional ℝ V) {U : Submodule ℝ V} [Module.Finite ℝ U] (hU : U ≠ ⊥)
    {βstar : ℝ} (hβ₀ : 0 < βstar) (hβ₁ : βstar < 1) (M : ℕ) :
    ∃ D : Set V, IsUnitCompleteDict D ∧
      (∀ m ≤ M, ∀ ω : Fin m → V, (∀ j, ω j ∈ D) →
        U.infSupCos (Submodule.span ℝ (Set.range ω)) < βstar) ∧
      M < minSensorCount βstar D U := by
  classical
  obtain ⟨u₀, hu₀U, hu₀_ne⟩ := U.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨φ₁, hφ₁U, hφ₁_norm⟩ : ∃ φ₁ ∈ U, ‖φ₁‖ = 1 :=
    ⟨‖u₀‖⁻¹ • u₀, U.smul_mem _ hu₀U, by simp [norm_smul, norm_ne_zero_iff.mpr hu₀_ne]⟩
  obtain ⟨hψ_orth, hφψ⟩ := infiniteOrthonormalSeq_spec hV φ₁
  set ψ := infiniteOrthonormalSeq hV φ₁
  let R : Submodule ℝ V := (Submodule.span ℝ (insert φ₁ (Set.range ψ)))ᗮ
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  obtain ⟨ε, hε_pos, h1ε_pos, hε_bound⟩ :
      ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - ε ^ 2 ∧ ε ^ 2 * ((M : ℝ) + 1) < βstar ^ 2 * (1 - ε ^ 2) := by
    refine ⟨βstar / (2 * ((M : ℝ) + 1)), div_pos hβ₀ (by positivity), ?_, ?_⟩
    · have hlt : βstar / (2 * ((M : ℝ) + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      nlinarith [div_pos hβ₀ (show (0 : ℝ) < 2 * ((M : ℝ) + 1) by positivity)]
    · have hsq : (βstar / (2 * ((M : ℝ) + 1))) ^ 2 * ((M : ℝ) + 1) =
          βstar ^ 2 / (4 * ((M : ℝ) + 1)) := by field_simp; ring
      have hle1 : βstar ^ 2 / (4 * ((M : ℝ) + 1)) ≤ βstar ^ 2 / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) M])
      have hlt : βstar / (2 * ((M : ℝ) + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hgt : (3 / 4 : ℝ) < 1 - (βstar / (2 * ((M : ℝ) + 1))) ^ 2 := by
        nlinarith [div_pos hβ₀ (show (0 : ℝ) < 2 * ((M : ℝ) + 1) by positivity)]
      nlinarith
  obtain ⟨sε, hsε_pos, hsε_sq⟩ : ∃ sε : ℝ, 0 < sε ∧ sε ^ 2 = 1 - ε ^ 2 :=
    ⟨√(1 - ε ^ 2), Real.sqrt_pos.mpr h1ε_pos, Real.sq_sqrt h1ε_pos.le⟩
  let dSeq : ℕ → V := fun k ↦ ε • φ₁ + sε • ψ k
  let D : Set V := Set.range dSeq ∪ { r ∈ (R : Set V) | ‖r‖ = 1 }
  have hD_complete : IsUnitCompleteDict D := by
    rw [isUnitCompleteDict_iff_forall_inner_eq_zero]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rintro d (⟨k, rfl⟩ | ⟨_, hr_norm⟩)
      · have hsq : ‖dSeq k‖ ^ 2 = 1 := by
          dsimp only [dSeq]
          rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hφψ k,
            mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs, hφ₁_norm, hψ_orth.1 k, mul_one, mul_one, sq_abs, sq_abs, hsε_sq]
          ring
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
      · exact hr_norm
    · have hvR : ∀ r ∈ R, ⟪r, v⟫_ℝ = 0 := fun r hr ↦ by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hr_unit : ‖r‖⁻¹ • r ∈ D := Or.inr ⟨R.smul_mem _ hr,
            by simp [norm_smul, norm_ne_zero_iff.mpr hr0]⟩
          have h0 := hv _ hr_unit
          rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at h0
          exact h0.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hr0))
      have hψv : ∀ k : ℕ, ⟪ψ k, v⟫_ℝ = -(ε / sε) * ⟪φ₁, v⟫_ℝ := fun k ↦ by
        have hk := hv (dSeq k) (Or.inl ⟨k, rfl⟩)
        dsimp only [dSeq] at hk
        rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real] at hk
        have hs : sε * ⟪ψ k, v⟫_ℝ = -(ε * ⟪φ₁, v⟫_ℝ) := by linarith
        calc ⟪ψ k, v⟫_ℝ = sε⁻¹ * (sε * ⟪ψ k, v⟫_ℝ) := by rw [inv_mul_cancel_left₀ hsε_pos.ne']
          _ = -(ε / sε) * ⟪φ₁, v⟫_ℝ := by rw [hs]; ring
      have hφv : ⟪φ₁, v⟫_ℝ = 0 := by
        by_contra hne
        let c : ℝ := ((ε / sε) * ⟪φ₁, v⟫_ℝ) ^ 2
        have hc_pos : 0 < c := sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero hε_pos.ne' hsε_pos.ne')
          hne)
        obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ ^ 2 / c)
        have hbessel := hψ_orth.sum_inner_products_le (s := Finset.range N) v
        have hsum_eq : (∑ k ∈ Finset.range N, ‖⟪ψ k, v⟫_ℝ‖ ^ 2) = N * c := by
          have hterm : ∀ k : ℕ, ‖⟪ψ k, v⟫_ℝ‖ ^ 2 = c := fun k ↦ by
            rw [Real.norm_eq_abs, sq_abs, hψv k]; dsimp only [c]; ring
          simp_rw [hterm]; simp
        rw [hsum_eq] at hbessel
        exact ((div_lt_iff₀ hc_pos).mp hN).not_ge hbessel
      have hv_mem_R : v ∈ R := (Submodule.mem_orthogonal _ _).mpr fun x hx ↦
        Submodule.span_induction (fun y hy ↦ by
          rcases Set.mem_insert_iff.mp hy with rfl | ⟨k, rfl⟩
          · exact hφv
          · rw [hψv k, hφv, mul_zero])
          (inner_zero_left v)
          (fun _ _ _ _ hx₁ hx₂ ↦ by rw [inner_add_left, hx₁, hx₂, add_zero])
          (fun a _ _ hx₁ ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx₁, mul_zero]) hx
      exact inner_self_eq_zero.mp (hvR v hv_mem_R)
  have hsmall : ∀ m ≤ M, ∀ ω : Fin m → V, (∀ j, ω j ∈ D) →
      U.infSupCos (Submodule.span ℝ (Set.range ω)) < βstar := fun m hm ω hωD ↦ by
    let W := Submodule.span ℝ (Set.range ω)
    have hco : U.infSupCos W ≤ ‖W.starProjection φ₁‖ := by
      simpa [hφ₁_norm] using U.infSupCos_mul_norm_le_norm_starProjection W hφ₁U
    refine hco.trans_lt ?_
    set w := W.starProjection φ₁
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]; exact hβ₀
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (W.starProjection_apply_mem φ₁)
    have hw_sum : w = ∑ i : Fin m, a i • ω i := ha.symm
    let J₁ : Finset (Fin m) := Finset.univ.filter fun j ↦ ω j ∈ Set.range dSeq
    have hidx_ex : ∀ j : Fin m, ∃ k : ℕ, j ∈ J₁ → ω j = dSeq k := fun j ↦ by
      by_cases hj : j ∈ J₁
      · obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2; exact ⟨k, fun _ ↦ hk.symm⟩
      · exact ⟨0, fun h ↦ False.elim (hj h)⟩
    choose idx hidx using hidx_ex
    have hnotJ₁ : ∀ j : Fin m, j ∉ J₁ → ω j ∈ R := fun j hj ↦ by
      rcases hωD j with hmem | ⟨hrR, _⟩
      · exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩))
      · exact hrR
    have hφw : ⟪φ₁, w⟫_ℝ = ε * ∑ j ∈ J₁, a j := by
      conv_lhs => rw [hw_sum, inner_sum]
      rw [(Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j ↦ ω j ∈ Set.range dSeq) (fun j ↦ ⟪φ₁, a j • ω j⟫_ℝ)).symm]
      have h1 : ∑ j ∈ J₁, ⟪φ₁, a j • ω j⟫_ℝ = ε * ∑ j ∈ J₁, a j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hidx j hj]; dsimp only [dSeq]
        rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hφ₁_norm, hφψ, mul_zero, add_zero, one_pow, mul_one,
          mul_comm]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ω j ∉ Set.range dSeq), ⟪φ₁, a j • ω j⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjnot : j ∉ J₁ := by simpa [J₁] using (Finset.mem_filter.mp hj).2
          rw [inner_smul_right, real_inner_comm, Submodule.inner_left_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_insert φ₁ _)) (hnotJ₁ j hjnot), mul_zero]
      change ∑ j ∈ J₁, _ + _ = _; rw [h1, h2, add_zero]
    let K : Finset ℕ := J₁.image idx
    let b : ℕ → ℝ := fun k ↦ ∑ j ∈ J₁ with idx j = k, a j
    have hψw : ∀ k ∈ K, ⟪ψ k, w⟫_ℝ = sε * b k := fun k _ ↦ by
      conv_lhs => rw [hw_sum, inner_sum]
      rw [(Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j ↦ ω j ∈ Set.range dSeq) (fun j ↦ ⟪ψ k, a j • ω j⟫_ℝ)).symm]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ω j ∉ Set.range dSeq), ⟪ψ k, a j • ω j⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjnot : j ∉ J₁ := by simpa [J₁] using (Finset.mem_filter.mp hj).2
          have hmem : ψ k ∈ Submodule.span ℝ (insert φ₁ (Set.range ψ)) :=
            Submodule.subset_span (Set.mem_insert_of_mem φ₁ (Set.mem_range.mpr ⟨k, rfl⟩))
          rw [inner_smul_right, real_inner_comm,
            Submodule.inner_left_of_mem_orthogonal hmem (hnotJ₁ j hjnot), mul_zero]
      change ∑ j ∈ J₁, _ + _ = _
      have hb_def : sε * b k = ∑ j ∈ J₁, if idx j = k then sε * a j else 0 := by
        dsimp only [b]; rw [Finset.mul_sum, Finset.sum_filter]
      rw [h2, add_zero, hb_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hidx j hj]; dsimp only [dSeq]
      rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
      have hφk : ⟪ψ k, φ₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hφψ k
      rw [hφk, mul_zero, zero_add]
      by_cases hjk : idx j = k
      · subst hjk; simp [hψ_orth.1, mul_comm]
      · simp [hjk, hψ_orth.2 (Ne.symm hjk)]
    have hbessel' : (1 - ε ^ 2) * ∑ k ∈ K, b k ^ 2 ≤ ‖w‖ ^ 2 := by
      have hbessel := hψ_orth.sum_inner_products_le (s := K) w
      have hsum_eq : ∑ i ∈ K, ‖⟪ψ i, w⟫_ℝ‖ ^ 2 = (1 - ε ^ 2) * ∑ k ∈ K, b k ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, hψw k hk, mul_pow, hsε_sq]
      exact hsum_eq ▸ hbessel
    have hcs : (∑ j ∈ J₁, a j) ^ 2 ≤ K.card * ∑ k ∈ K, b k ^ 2 := by
      have hfiber : ∑ k ∈ K, b k = ∑ j ∈ J₁, a j :=
        Finset.sum_fiberwise_of_maps_to (fun _ hj ↦ Finset.mem_image_of_mem idx hj) a
      rw [← hfiber]
      have h1 : |∑ k ∈ K, b k| ≤ √(∑ k ∈ K, b k ^ 2) * √(∑ _k ∈ K, (1 : ℝ) ^ 2) :=
        ((Finset.abs_sum_le_sum_abs b K).trans <| by simp [abs_one]).trans
          (cs_finset K b (fun _ ↦ 1))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Finset.sum_const, nsmul_eq_mul, one_pow, mul_one, Real.sq_sqrt (Nat.cast_nonneg _),
        mul_comm] at hsq
      exact hsq
    have hcard_le : (K.card : ℝ) ≤ (M : ℝ) + 1 := by
      have hc : K.card ≤ M + 1 :=
        Finset.card_image_le.trans ((Finset.card_le_univ J₁).trans (by simp; omega))
      exact_mod_cast hc
    have hS_sq : (1 - ε ^ 2) * (∑ j ∈ J₁, a j) ^ 2 ≤ ((M : ℝ) + 1) * ‖w‖ ^ 2 := by
      have h1 : (∑ j ∈ J₁, a j) ^ 2 ≤ ((M : ℝ) + 1) * ∑ k ∈ K, b k ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      linarith [mul_le_mul_of_nonneg_left h1 h1ε_pos.le,
        mul_le_mul_of_nonneg_left hbessel' hM1_pos.le]
    have hφw_eq : ⟪φ₁, w⟫_ℝ = ‖w‖ ^ 2 := by
      dsimp only [w]
      rw [← W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem φ₁),
        ← W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr
          (W.starProjection_apply_mem φ₁), real_inner_self_eq_norm_sq]
    have hp4 : (1 - ε ^ 2) * ‖w‖ ^ 4 ≤ ε ^ 2 * ((M : ℝ) + 1) * ‖w‖ ^ 2 := by
      have h1 : ‖w‖ ^ 4 = ε ^ 2 * (∑ j ∈ J₁, a j) ^ 2 := by
        calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
          _ = ⟪φ₁, w⟫_ℝ ^ 2 := by rw [hφw_eq]
          _ = ε ^ 2 * (∑ j ∈ J₁, a j) ^ 2 := by rw [hφw, mul_pow]
      nlinarith [sq_nonneg ε]
    have hp2 : (1 - ε ^ 2) * ‖w‖ ^ 2 ≤ ε ^ 2 * ((M : ℝ) + 1) :=
      le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos hw_pos)
    have hlt_sq : ‖w‖ ^ 2 < βstar ^ 2 := by nlinarith [mul_lt_mul_of_pos_left hε_bound h1ε_pos]
    nlinarith [norm_nonneg w]
  refine ⟨D, hD_complete, hsmall, ?_⟩
  obtain ⟨m₀, ω₀, hω₀D, hβ₀'⟩ := exists_fin_infSupCos_ge_of_isUnitCompleteDict hD_complete U hβ₁
  have hmem := Nat.sInf_mem (s := { m : ℕ | ∃ ω : Fin m → V, (∀ j, ω j ∈ D) ∧
    βstar ≤ U.infSupCos (Submodule.span ℝ (Set.range ω)) }) ⟨m₀, ω₀, hω₀D, hβ₀'⟩
  change ∃ ω : Fin (minSensorCount βstar D U) → V, (∀ j, ω j ∈ D) ∧
    βstar ≤ U.infSupCos (Submodule.span ℝ (Set.range ω)) at hmem
  rcases hmem with ⟨ω_min, hω_minD, hβ_min⟩
  by_contra! hle
  exact (hsmall _ hle ω_min hω_minD).not_ge hβ_min

/-- Compactness attainment of `Submodule.subspaceAngleSin` on the unit sphere of any nontrivial
finite-dimensional subspace `U`. -/
theorem exists_norm_eq_one_norm_sub_starProjection_eq_subspaceAngleSin
    {U : Submodule ℝ V} (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    [Module.Finite ℝ U] (hU : U ≠ ⊥) :
    ∃ v ∈ U, ‖v‖ = 1 ∧ ‖v - W.starProjection v‖ = U.subspaceAngleSin W := by
  obtain ⟨v, hvU, hv1, hv_cos⟩ := U.exists_norm_eq_one_norm_starProjection_eq_infSupCos W hU
  refine ⟨v, hvU, hv1, ?_⟩
  have hpy := W.norm_sq_eq_add_norm_sq_starProjection v
  rw [W.starProjection_orthogonal_val, hv1, one_pow, hv_cos] at hpy
  have htrig := U.infSupCos_sq_add_subspaceAngleSin_sq W
  exact (sq_eq_sq₀ (norm_nonneg _) (U.subspaceAngleSin_nonneg W)).mp (by linarith)

/-- **Stepwise Parseval identity**: for an orthonormal basis `bU : OrthonormalBasis (Fin n) ℝ U`
and `ω : V`, `∑ i, ⟪(bU i : V) - W.starProjection (bU i : V), ω⟫_ℝ ^ 2` equals
`‖U.starProjection (ω - W.starProjection ω)‖ ^ 2`. -/
theorem sum_inner_sub_starProjection_sq {n : ℕ} {U W : Submodule ℝ V}
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (bU : OrthonormalBasis (Fin n) ℝ U) (ω : V) :
    ∑ i : Fin n, ⟪(bU i : V) - W.starProjection (bU i : V), ω⟫_ℝ ^ 2 =
      ‖U.starProjection (ω - W.starProjection ω)‖ ^ 2 := by
  let u : U := U.orthogonalProjectionOnto (ω - W.starProjection ω)
  have hterm : ∀ i : Fin n,
      ⟪(bU i : V) - W.starProjection (bU i : V), ω⟫_ℝ = ⟪bU i, u⟫_ℝ := fun i ↦ by
    calc ⟪(bU i : V) - W.starProjection (bU i : V), ω⟫_ℝ
        = ⟪Wᗮ.starProjection (bU i : V), ω⟫_ℝ := by rw [W.starProjection_orthogonal_val]
      _ = ⟪(bU i : V), Wᗮ.starProjection ω⟫_ℝ := Wᗮ.inner_starProjection_left_eq_right _ _
      _ = ⟪U.starProjection (bU i : V), ω - W.starProjection ω⟫_ℝ := by
            rw [W.starProjection_orthogonal_val, U.starProjection_eq_self_iff.mpr (bU i).2]
      _ = ⟪bU i, u⟫_ℝ := U.inner_starProjection_left_eq_right _ _
  simp_rw [hterm]
  simpa [u, Real.norm_eq_abs, sq_abs] using bU.sum_sq_norm_inner_right u

end OmpResidual

end OptimalRecovery
