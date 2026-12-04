module

public import PaperLib.Analysis.InnerProductSpace.DataWeakProjection

/-!
# Subspace Inf–Sup Angles, Restricted Orthogonal Projections, and Gram–Rayleigh Identities

Reusable numerical analysis and functional analysis infrastructure for subspace angles, inf–sup
observability constants, restricted orthogonal projections, normal projection operators, and
cross-Gram / Rayleigh-quotient algebraic representations in arbitrary real inner product spaces
(without any finite-dimensionality assumption on the ambient space `V`):

1. **Subspace inf–sup cosine (`Submodule.infSupCos`)**: $\beta(U, W)$ equal to $1$ on `⊥` and
   $\inf_{u \in U \setminus \{0\}} \|P_W u\| / \|u\|$ on nontrivial $U$, with coercivity
   $\beta(U, W) \|u\| \le \|P_W u\|$, greatest-lower-bound characterization, inner-product
   variational formulas, monotonicity in $W$, antitonicity in $U$, finite-dimensional unit-sphere
   attainment, positivity criterion $0 < \beta(U, W) \iff U \sqcap W^{\perp} = \perp$, and
   dimension inequality $\dim U \le \dim W$.
2. **Inverse inf–sup constant (`Submodule.invInfSup`) and complementary sine
   (`Submodule.subspaceAngleSin`)**: $\mu(U, W) = \beta(U, W)^{-1}$ and
   $\sin \theta(U, W) = \sup_{\|u\| = 1, u \in U} \|u - P_W u\|$, with reconstruction bound
   $\|u - P_W u\| \le \sin \theta(U, W) \|u\|$, operator-norm identification
   $\|(I - P_W)|_U\|$, bridge to `Submodule.directedProjectionGap`, and exact Pythagorean
   identities $\beta(U, W)^2 + \sin^2 \theta(U, W) = 1$,
   $\sin \theta(U, W) = \sqrt{1 - \beta(U, W)^2}$, and
   $\beta(U, W) = \sqrt{1 - \sin^2 \theta(U, W)}$.
3. **Restricted orthogonal projections and normal operator**: `Submodule.restrictProj`
   ($P_{X \mid Y} : Y \to X$), unique Galerkin orthogonality characterization, Hilbert-adjoint
   duality $(P_{W \mid U})^* = P_{U \mid W}$, `Submodule.normalProjOp`
   ($P_{U \mid W} \circ P_{W \mid U} : U \to U$) with quadratic form $\|P_W u\|^2$, symmetry,
   injectivity equivalence, and finite-dimensional `ContinuousLinearEquiv`
   `Submodule.normalProjEquiv`.
4. **Cross-Gram matrices and Rayleigh quotient identity**: `Submodule.crossGramMatrix`, positive
   definiteness and invertibility under linear independence, coordinate representation of
   `Submodule.restrictProj` in finite bases, matrix factorization
   $M(v, W) = G(w, v)^{\mathsf{T}} G(w, w)^{-1} G(w, v)$ of `Submodule.projectedGramMatrix`,
   the sharp Rayleigh-quotient identity
   $\inf_{c \neq 0} (c^{\mathsf{T}} M c) / (c^{\mathsf{T}} G c) = \beta(U, W)^2$, and a concrete
   $(3/5, 4/5)$ witness on `EuclideanSpace ℝ (Fin 2)` separating $\beta(U, W) = 3/5$ from
   $\beta(U, W)^2 = 9/25$.

## Main declarations

- `Submodule.infSupCos`, `Submodule.infSupCos_def`, `Submodule.infSupCos_of_ne_bot`,
  `Submodule.infSupCos_eq_subspaceInfSup`, `Submodule.infSupCos_bot`,
  `Submodule.infSupCos_bot_right`, `Submodule.infSupCos_nonneg`, `Submodule.infSupCos_le_one`,
  `Submodule.infSupCos_self`, `Submodule.infSupCos_mul_norm_le_norm_starProjection`,
  `Submodule.le_infSupCos_iff`, `Submodule.sSup_inner_div_norm_eq_norm_starProjection`,
  `Submodule.infSupCos_eq_sInf_sSup_inner`, `Submodule.infSupCos_mono_right`,
  `Submodule.infSupCos_anti_left`.
- `Submodule.exists_norm_eq_one_norm_starProjection_eq_infSupCos`,
  `Submodule.infSupCos_pos_iff_inf_orthogonal_eq_bot`,
  `Submodule.infSupCos_eq_zero_iff_inf_orthogonal_ne_bot`,
  `Submodule.finrank_le_of_inf_orthogonal_eq_bot`.
- `Submodule.invInfSup`, `Submodule.invInfSup_def`, `Submodule.invInfSup_bot`,
  `Submodule.invInfSup_self`, `Submodule.one_le_invInfSup`,
  `Submodule.norm_le_invInfSup_mul_norm_starProjection_of_pos`,
  `Submodule.norm_le_invInfSup_mul_norm_starProjection`.
- `Submodule.subspaceAngleSin`, `Submodule.subspaceAngleSin_def`,
  `Submodule.subspaceAngleSin_bot`, `Submodule.subspaceAngleSin_self`,
  `Submodule.subspaceAngleSin_nonneg`, `Submodule.subspaceAngleSin_le_one`,
  `Submodule.norm_sub_starProjection_le_subspaceAngleSin_mul_norm`,
  `Submodule.subspaceAngleSin_le_iff`, `Submodule.subspaceAngleSin_eq_opNorm`,
  `Submodule.subspaceAngleSin_eq_directedProjectionGap`,
  `Submodule.infSupCos_sq_add_subspaceAngleSin_sq`,
  `Submodule.subspaceAngleSin_eq_sqrt_one_sub_infSupCos_sq`,
  `Submodule.infSupCos_eq_sqrt_one_sub_subspaceAngleSin_sq`.
- `Submodule.restrictProj`, `Submodule.restrictProj_def`, `Submodule.coe_restrictProj_apply`,
  `Submodule.eq_restrictProj_iff_forall_inner_eq_zero`, `Submodule.inner_restrictProj_left`,
  `Submodule.inner_restrictProj_right`, `Submodule.adjoint_restrictProj`.
- `Submodule.normalProjOp`, `Submodule.normalProjOp_def`, `Submodule.coe_normalProjOp_apply`,
  `Submodule.inner_normalProjOp_self`, `Submodule.inner_normalProjOp_left`,
  `Submodule.injective_normalProjOp_iff`, `Submodule.normalProjEquiv`,
  `Submodule.toContinuousLinearMap_normalProjEquiv`, `Submodule.normalProjEquiv_apply`,
  `Submodule.normalProjOp_normalProjEquiv_symm_apply`,
  `Submodule.normalProjEquiv_symm_normalProjOp_apply`,
  `Submodule.normalProjEquiv_symm_apply_eq_iff`.
- `Submodule.crossGramMatrix`, `Submodule.crossGramMatrix_def`, `Submodule.crossGramMatrix_apply`,
  `Submodule.crossGramMatrix_self_eq_gram`, `Submodule.transpose_crossGramMatrix`,
  `Submodule.dotProduct_crossGramMatrix_mulVec`,
  `Submodule.dotProduct_crossGramMatrix_self_mulVec`,
  `Submodule.posDef_crossGramMatrix_of_linearIndependent`,
  `Submodule.isUnit_crossGramMatrix_of_linearIndependent`,
  `Submodule.equivFun_restrictProj_apply`,
  `Submodule.projectedGramMatrix_eq_crossGramMatrix`,
  `Submodule.projectedGramMatrix_eq_transpose_crossGramMatrix_mul_inv_mul`,
  `Submodule.dotProduct_projectedGramMatrix_mulVec`,
  `Submodule.sInf_rayleigh_projectedGramMatrix_eq_infSupCos_sq`,
  `Submodule.infSupCos_finTwo_three_fifths_witness`.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Matrix BigOperators

namespace Submodule

/-! ### Subspace inf–sup cosine -/

section InfSupCos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The subspace inf–sup cosine $\beta(U, W)$ between subspaces $U$ and $W$ of a real inner product
space $V$: equal to $1$ when $U = \perp$, and otherwise
$\inf_{u \in U \setminus \{0\}} \|P_W u\| / \|u\|$. -/
noncomputable def infSupCos (U W : Submodule ℝ V) [W.HasOrthogonalProjection] : ℝ :=
  if U = ⊥ then 1
  else sInf ((fun u : U ↦ ‖W.starProjection (u : V)‖ / ‖(u : V)‖) '' {u : U | u ≠ 0})

/-- Definitional unfolding of `Submodule.infSupCos`. -/
theorem infSupCos_def (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    infSupCos U W =
      if U = ⊥ then 1
      else sInf ((fun u : U ↦ ‖W.starProjection (u : V)‖ / ‖(u : V)‖) '' {u : U | u ≠ 0}) := rfl

/-- Unfolding formula for `Submodule.infSupCos` when `U ≠ ⊥`. -/
theorem infSupCos_of_ne_bot {U : Submodule ℝ V} (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (hU : U ≠ ⊥) :
    infSupCos U W =
      sInf ((fun u : U ↦ ‖W.starProjection (u : V)‖ / ‖(u : V)‖) '' {u : U | u ≠ 0}) := by
  simp [infSupCos_def, hU]

private lemma image_ratio_subtype_eq (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    ((fun u : U ↦ ‖W.starProjection (u : V)‖ / ‖(u : V)‖) '' {u : U | u ≠ 0}) =
      ((fun v : V ↦ ‖W.starProjection v‖ / ‖v‖) '' {v ∈ (U : Set V) | v ≠ 0}) := by
  ext r; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨(u : V), ⟨u.2, fun h0 ↦ hu (Subtype.ext h0)⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩; exact ⟨⟨v, hv⟩, fun h0 ↦ hv0 (congrArg Subtype.val h0), rfl⟩

/-- On any nontrivial subspace `U ≠ ⊥`, `Submodule.infSupCos` agrees with
`Submodule.subspaceInfSup`. -/
theorem infSupCos_eq_subspaceInfSup {U : Submodule ℝ V} (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (hU : U ≠ ⊥) :
    infSupCos U W = U.subspaceInfSup W := by
  rw [infSupCos_of_ne_bot W hU, image_ratio_subtype_eq, subspaceInfSup_def]

@[simp, grind =]
theorem infSupCos_bot (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    infSupCos (⊥ : Submodule ℝ V) W = 1 := by simp [infSupCos_def]

/-- When `U ≠ ⊥`, projecting onto `⊥` yields inf–sup cosine `0`. -/
@[simp, grind =]
theorem infSupCos_bot_right {U : Submodule ℝ V} (hU : U ≠ ⊥) :
    infSupCos U (⊥ : Submodule ℝ V) = 0 := by
  rw [infSupCos_eq_subspaceInfSup ⊥ hU, subspaceInfSup_bot_right]

/-- The subspace inf–sup cosine is nonnegative. -/
theorem infSupCos_nonneg (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    0 ≤ infSupCos U W := by
  by_cases hU : U = ⊥
  · simp [hU]
  · rw [infSupCos_eq_subspaceInfSup W hU]; exact U.subspaceInfSup_nonneg W

/-- The subspace inf–sup cosine is at most `1`. -/
theorem infSupCos_le_one (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    infSupCos U W ≤ 1 := by
  by_cases hU : U = ⊥
  · simp [hU]
  · rw [infSupCos_eq_subspaceInfSup W hU]; exact U.subspaceInfSup_le_one W

@[simp, grind =]
theorem infSupCos_self (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    infSupCos W W = 1 := by
  by_cases hW : W = ⊥
  · simp [hW]
  · rw [infSupCos_eq_subspaceInfSup W hW]; exact W.subspaceInfSup_self hW

/-- Fundamental coercivity inequality `infSupCos U W * ‖u‖ ≤ ‖W.starProjection u‖` for all
`u ∈ U` (valid including `U = ⊥`). -/
theorem infSupCos_mul_norm_le_norm_starProjection (U W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {u : V} (hu : u ∈ U) :
    infSupCos U W * ‖u‖ ≤ ‖W.starProjection u‖ := by
  by_cases hU : U = ⊥
  · subst hU; rw [(Submodule.mem_bot ℝ).mp hu, norm_zero, mul_zero, map_zero, norm_zero]
  · rw [infSupCos_eq_subspaceInfSup W hU]; exact U.subspaceInfSup_mul_norm_le W hu

/-- Greatest-lower-bound characterization of `Submodule.infSupCos` for `U ≠ ⊥`:
`c ≤ infSupCos U W` if and only if `c * ‖u‖ ≤ ‖W.starProjection u‖` for all `u ∈ U`. -/
theorem le_infSupCos_iff {U : Submodule ℝ V} (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (hU : U ≠ ⊥) {c : ℝ} :
    c ≤ infSupCos U W ↔ ∀ u ∈ U, c * ‖u‖ ≤ ‖W.starProjection u‖ := by
  rw [infSupCos_eq_subspaceInfSup W hU]; exact U.le_subspaceInfSup_iff W hU

/-- Variational inner-product characterization of the orthogonal projection norm when `W ≠ ⊥`:
`sup_{w ∈ W \ {0}} ⟪v, w⟫ / ‖w‖ = ‖W.starProjection v‖`. -/
theorem sSup_inner_div_norm_eq_norm_starProjection {W : Submodule ℝ V} [W.HasOrthogonalProjection]
    (hW : W ≠ ⊥) (v : V) :
    sSup ((fun w : W ↦ ⟪v, (w : V)⟫_ℝ / ‖(w : V)‖) '' {w : W | w ≠ 0}) =
      ‖W.starProjection v‖ := by
  have himg : ((fun w : W ↦ ⟪v, (w : V)⟫_ℝ / ‖(w : V)‖) '' {w : W | w ≠ 0}) =
      ((fun w : V ↦ ⟪v, w⟫_ℝ / ‖w‖) '' {w ∈ (W : Set V) | w ≠ 0}) := by
    ext r; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨(w : V), ⟨w.2, fun h0 ↦ hw (Subtype.ext h0)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩; exact ⟨⟨w, hw⟩, fun h0 ↦ hw0 (congrArg Subtype.val h0), rfl⟩
  rw [himg, ← W.norm_starProjection_eq_sSup_inner_div hW v]

/-- Inf–sup variational inner-product representation of `Submodule.infSupCos` when `U ≠ ⊥` and
`W ≠ ⊥`. -/
theorem infSupCos_eq_sInf_sSup_inner {U W : Submodule ℝ V} [W.HasOrthogonalProjection]
    (hU : U ≠ ⊥) (hW : W ≠ ⊥) :
    infSupCos U W =
      sInf ((fun u : U ↦
        sSup ((fun w : W ↦ ⟪(u : V), (w : V)⟫_ℝ / (‖(u : V)‖ * ‖(w : V)‖)) ''
          {w : W | w ≠ 0})) '' {u : U | u ≠ 0}) := by
  have hpt : ∀ u : U, u ≠ 0 →
      sSup ((fun w : W ↦ ⟪(u : V), (w : V)⟫_ℝ / (‖(u : V)‖ * ‖(w : V)‖)) '' {w : W | w ≠ 0}) =
        ‖W.starProjection (u : V)‖ / ‖(u : V)‖ := fun u hu ↦ by
    have hu_pos : 0 < ‖(u : V)‖ := norm_pos_iff.mpr fun h0 ↦ hu (Subtype.ext h0)
    have himg :
        ((fun w : W ↦ ⟪(u : V), (w : V)⟫_ℝ / (‖(u : V)‖ * ‖(w : V)‖)) '' {w : W | w ≠ 0}) =
          (fun x : ℝ ↦ x / ‖(u : V)‖) ''
            ((fun w : W ↦ ⟪(u : V), (w : V)⟫_ℝ / ‖(w : V)‖) '' {w : W | w ≠ 0}) := by
      ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
      refine ⟨fun ⟨w, hw, hy⟩ ↦ ⟨w, hw, ?_⟩, fun ⟨w, hw, hy⟩ ↦ ⟨w, hw, ?_⟩⟩ <;>
        rw [← hy, div_div, mul_comm]
    rw [himg, ← sSup_inner_div_norm_eq_norm_starProjection hW (u : V)]
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := exists_mem_ne_zero_of_ne_bot hW
    let S := (fun w : W ↦ ⟪(u : V), (w : V)⟫_ℝ / ‖(w : V)‖) '' {w : W | w ≠ 0}
    have hSne : S.Nonempty := ⟨_, ⟨w₀, hw₀⟩, fun h ↦ hw₀_ne (congrArg Subtype.val h), rfl⟩
    have hSbdd : BddAbove S := ⟨‖(u : V)‖, by
      rintro _ ⟨w, hw, rfl⟩
      have hw_pos : 0 < ‖(w : V)‖ := norm_pos_iff.mpr fun h0 ↦ hw (Subtype.ext h0)
      exact (div_le_iff₀ hw_pos).mpr (real_inner_le_norm (u : V) (w : V))⟩
    have hSdiv_bdd : BddAbove ((fun x : ℝ ↦ x / ‖(u : V)‖) '' S) := by
      obtain ⟨M, hM⟩ := hSbdd
      exact ⟨M / ‖(u : V)‖, by
        rintro _ ⟨x, hx, rfl⟩; exact div_le_div_of_nonneg_right (hM hx) hu_pos.le⟩
    refine le_antisymm (csSup_le (hSne.image _) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact div_le_div_of_nonneg_right (le_csSup hSbdd hx) hu_pos.le
    · rw [div_le_iff₀ hu_pos]
      refine csSup_le hSne fun x hx ↦ ?_
      rw [← div_le_iff₀ hu_pos]; exact le_csSup hSdiv_bdd ⟨x, hx, rfl⟩
  rw [infSupCos_of_ne_bot W hU]; congr 1; ext r; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by dsimp only; exact hpt u hu⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by dsimp only; exact (hpt u hu).symm⟩

/-- Monotonicity of `Submodule.infSupCos` in the observation subspace `W`:
if `W₁ ≤ W₂`, then `infSupCos U W₁ ≤ infSupCos U W₂`. -/
theorem infSupCos_mono_right (U : Submodule ℝ V) {W₁ W₂ : Submodule ℝ V}
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection] (hW : W₁ ≤ W₂) :
    infSupCos U W₁ ≤ infSupCos U W₂ := by
  by_cases hU : U = ⊥
  · simp [hU]
  · rw [infSupCos_eq_subspaceInfSup W₁ hU, infSupCos_eq_subspaceInfSup W₂ hU]
    exact U.subspaceInfSup_mono_right hW

/-- Antitonicity of `Submodule.infSupCos` in the approximation subspace `U`:
if `U₁ ≠ ⊥` and `U₁ ≤ U₂`, then `infSupCos U₂ W ≤ infSupCos U₁ W`. -/
theorem infSupCos_anti_left {U₁ U₂ : Submodule ℝ V} (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (hU₁ : U₁ ≠ ⊥) (hU : U₁ ≤ U₂) :
    infSupCos U₂ W ≤ infSupCos U₁ W :=
  (le_infSupCos_iff W hU₁).mpr fun _ hu ↦
    infSupCos_mul_norm_le_norm_starProjection U₂ W (hU hu)

end InfSupCos

/-! ### Finite-dimensional attainment, positivity, and dimension bound -/

section FiniteDimensionalInfSup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Compactness attainment on the unit sphere: for a nontrivial finite-dimensional subspace `U`,
there exists a unit vector `u ∈ U` achieving `‖W.starProjection u‖ = infSupCos U W`. -/
theorem exists_norm_eq_one_norm_starProjection_eq_infSupCos {U : Submodule ℝ V}
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] [Module.Finite ℝ U] (hU : U ≠ ⊥) :
    ∃ u ∈ U, ‖u‖ = 1 ∧ ‖W.starProjection u‖ = infSupCos U W := by
  obtain ⟨u₀, hu₀, hu₀_ne⟩ := exists_mem_ne_zero_of_ne_bot hU
  let S : Set U := Metric.sphere (0 : U) 1
  have hS_ne : S.Nonempty := ⟨‖u₀‖⁻¹ • ⟨u₀, hu₀⟩, by
    simp [S, norm_smul, norm_ne_zero_iff.mpr hu₀_ne]⟩
  let g : U → ℝ := fun u ↦ ‖W.starProjection (u : V)‖
  have hg : Continuous g := (W.starProjection.comp U.subtypeL).continuous.norm
  obtain ⟨u, huS, hu_min⟩ := (isCompact_sphere (0 : U) 1).exists_isMinOn hS_ne hg.continuousOn
  have hu_norm : ‖(u : V)‖ = 1 := by simpa [S] using huS
  refine ⟨(u : V), u.2, hu_norm, le_antisymm ?_ ?_⟩
  · refine (le_infSupCos_iff W hU).mpr fun v hv ↦ ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let w : U := ‖v‖⁻¹ • ⟨v, hv⟩
      have hwS : w ∈ S := by simp [S, w, norm_smul, hv_pos.ne']
      have hgw : g w = ‖W.starProjection v‖ / ‖v‖ := by
        simp [g, w, map_smul, norm_smul, div_eq_inv_mul]
      exact (le_div_iff₀ hv_pos).mp (hgw ▸ hu_min hwS)
  · simpa [hu_norm] using (infSupCos_mul_norm_le_norm_starProjection U W u.2)

/-- For a finite-dimensional subspace `U`, `0 < infSupCos U W` holds if and only if
`U ⊓ Wᗮ = ⊥` (valid including `U = ⊥`). -/
theorem infSupCos_pos_iff_inf_orthogonal_eq_bot (U W : Submodule ℝ V)
    [W.HasOrthogonalProjection] [Module.Finite ℝ U] :
    0 < infSupCos U W ↔ U ⊓ Wᗮ = ⊥ := by
  by_cases hU : U = ⊥
  · subst hU; simp
  · rw [infSupCos_eq_subspaceInfSup W hU, U.subspaceInfSup_pos_iff_disjoint_orthogonal W hU,
      disjoint_iff]

/-- For a finite-dimensional subspace `U`, `infSupCos U W = 0` holds if and only if
`U ⊓ Wᗮ ≠ ⊥`. -/
theorem infSupCos_eq_zero_iff_inf_orthogonal_ne_bot (U W : Submodule ℝ V)
    [W.HasOrthogonalProjection] [Module.Finite ℝ U] :
    infSupCos U W = 0 ↔ U ⊓ Wᗮ ≠ ⊥ := by
  rw [← not_iff_not, not_ne_iff, ← infSupCos_pos_iff_inf_orthogonal_eq_bot U W]
  exact ⟨fun h ↦ (infSupCos_nonneg U W).lt_of_ne' h, ne_of_gt⟩

/-- Dimension necessity: if `W` is a finite-dimensional subspace with `U ⊓ Wᗮ = ⊥`, then
`Module.finrank ℝ U ≤ Module.finrank ℝ W` since `W.orthogonalProjectionOnto ∘ U.subtype` is
injective. -/
theorem finrank_le_of_inf_orthogonal_eq_bot {U W : Submodule ℝ V}
    [Module.Finite ℝ W] (hUW : U ⊓ Wᗮ = ⊥) :
    Module.finrank ℝ U ≤ Module.finrank ℝ W := by
  let f : U →ₗ[ℝ] W := (W.orthogonalProjectionOnto.comp U.subtypeL).toLinearMap
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hproj : W.starProjection (u : V) = 0 := by
      simpa [f] using congrArg (Subtype.val : W → V) hu
    have hmem : (u : V) ∈ U ⊓ Wᗮ := ⟨u.2, (W.starProjection_apply_eq_zero_iff).mp hproj⟩
    rw [hUW, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
  exact LinearMap.finrank_le_finrank_of_injective hf

end FiniteDimensionalInfSup

/-! ### Inverse inf–sup constant and complementary angle sine -/

section InvInfSupAndAngleSin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inverse inf–sup stability constant $\mu(U, W) = \beta(U, W)^{-1}$. -/
noncomputable def invInfSup (U W : Submodule ℝ V) [W.HasOrthogonalProjection] : ℝ :=
  (infSupCos U W)⁻¹

/-- Definitional unfolding of `Submodule.invInfSup`. -/
theorem invInfSup_def (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    invInfSup U W = (infSupCos U W)⁻¹ := rfl

@[simp, grind =]
theorem invInfSup_bot (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    invInfSup (⊥ : Submodule ℝ V) W = 1 := by rw [invInfSup_def, infSupCos_bot, inv_one]

@[simp, grind =]
theorem invInfSup_self (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    invInfSup W W = 1 := by rw [invInfSup_def, infSupCos_self, inv_one]

/-- When `0 < infSupCos U W`, the inverse inf–sup constant satisfies `1 ≤ invInfSup U W`. -/
theorem one_le_invInfSup {U W : Submodule ℝ V} [W.HasOrthogonalProjection]
    (h : 0 < infSupCos U W) : 1 ≤ invInfSup U W := by
  rw [invInfSup_def]; exact (one_le_inv₀ h).mpr (infSupCos_le_one U W)

/-- Stability estimate `‖u‖ ≤ invInfSup U W * ‖W.starProjection u‖` for all `u ∈ U` whenever
`0 < infSupCos U W`. -/
theorem norm_le_invInfSup_mul_norm_starProjection_of_pos {U W : Submodule ℝ V}
    [W.HasOrthogonalProjection] (h : 0 < infSupCos U W) {u : V} (hu : u ∈ U) :
    ‖u‖ ≤ invInfSup U W * ‖W.starProjection u‖ := by
  rw [invInfSup_def, le_inv_mul_iff₀ h]
  exact infSupCos_mul_norm_le_norm_starProjection U W hu

/-- Stability estimate `‖u‖ ≤ invInfSup U W * ‖W.starProjection u‖` for all `u ∈ U` when `U` is
finite-dimensional and `U ⊓ Wᗮ = ⊥`. -/
theorem norm_le_invInfSup_mul_norm_starProjection {U W : Submodule ℝ V}
    [W.HasOrthogonalProjection] [Module.Finite ℝ U] (hUW : U ⊓ Wᗮ = ⊥) {u : V} (hu : u ∈ U) :
    ‖u‖ ≤ invInfSup U W * ‖W.starProjection u‖ :=
  norm_le_invInfSup_mul_norm_starProjection_of_pos
    ((infSupCos_pos_iff_inf_orthogonal_eq_bot U W).mpr hUW) hu

/-- The complementary subspace angle sine
$\sin \theta(U, W) = \sup_{u \in U, \|u\| = 1} \|u - P_W u\|$. -/
noncomputable def subspaceAngleSin (U W : Submodule ℝ V) [W.HasOrthogonalProjection] : ℝ :=
  sSup ((fun u : U ↦ ‖(u : V) - W.starProjection (u : V)‖) '' {u : U | ‖(u : V)‖ = 1})

/-- Definitional unfolding of `Submodule.subspaceAngleSin`. -/
theorem subspaceAngleSin_def (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    subspaceAngleSin U W =
      sSup ((fun u : U ↦ ‖(u : V) - W.starProjection (u : V)‖) '' {u : U | ‖(u : V)‖ = 1}) := rfl

private lemma bddAbove_subspaceAngleSin_set (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    BddAbove ((fun u : U ↦ ‖(u : V) - W.starProjection (u : V)‖) '' {u : U | ‖(u : V)‖ = 1}) := by
  refine ⟨1, ?_⟩; rintro _ ⟨u, hu : ‖(u : V)‖ = 1, rfl⟩; dsimp only
  rw [← W.starProjection_orthogonal_val (u : V)]
  exact (Wᗮ.norm_starProjection_apply_le (u : V)).trans_eq hu

@[simp, grind =]
theorem subspaceAngleSin_bot (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    subspaceAngleSin (⊥ : Submodule ℝ V) W = 0 := by
  have hemp : {u : (⊥ : Submodule ℝ V) | ‖(u : V)‖ = 1} = ∅ := by
    ext u; simp [Subsingleton.elim u 0]
  rw [subspaceAngleSin_def, hemp, Set.image_empty, Real.sSup_empty]

@[simp, grind =]
theorem subspaceAngleSin_self (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    subspaceAngleSin W W = 0 := by
  refine le_antisymm ?_ (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _)
  refine Real.sSup_le (fun _ ⟨u, _, hr⟩ ↦ ?_) le_rfl
  rw [← hr]; dsimp only; rw [W.starProjection_eq_self_iff.mpr u.2, sub_self, norm_zero]

/-- The complementary subspace angle sine is nonnegative. -/
theorem subspaceAngleSin_nonneg (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    0 ≤ subspaceAngleSin U W :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- The complementary subspace angle sine is at most `1`. -/
theorem subspaceAngleSin_le_one (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    subspaceAngleSin U W ≤ 1 := by
  refine Real.sSup_le (fun _ ⟨u, hu, hr⟩ ↦ ?_) zero_le_one
  have hu1 : ‖(u : V)‖ = 1 := hu
  rw [← hr]; dsimp only; rw [← W.starProjection_orthogonal_val (u : V)]
  exact (Wᗮ.norm_starProjection_apply_le (u : V)).trans_eq hu1

/-- Orthogonal residual bound `‖u - W.starProjection u‖ ≤ subspaceAngleSin U W * ‖u‖` for all
`u ∈ U`. -/
theorem norm_sub_starProjection_le_subspaceAngleSin_mul_norm (U W : Submodule ℝ V)
    [W.HasOrthogonalProjection] {u : V} (hu : u ∈ U) :
    ‖u - W.starProjection u‖ ≤ subspaceAngleSin U W * ‖u‖ := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let w : U := ‖u‖⁻¹ • ⟨u, hu⟩
    have hw_norm : ‖(w : V)‖ = 1 := by simp [w, norm_smul, hu_pos.ne']
    have hle : ‖(w : V) - W.starProjection (w : V)‖ ≤ subspaceAngleSin U W :=
      le_csSup (bddAbove_subspaceAngleSin_set U W) ⟨w, hw_norm, rfl⟩
    have hw_sub : ‖(w : V) - W.starProjection (w : V)‖ = ‖u‖⁻¹ * ‖u - W.starProjection u‖ := by
      change ‖‖u‖⁻¹ • u - W.starProjection (‖u‖⁻¹ • u)‖ = _
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)]
    rw [hw_sub, inv_mul_le_iff₀ hu_pos, mul_comm] at hle; exact hle

/-- Least-upper-bound characterization of `Submodule.subspaceAngleSin` for `0 ≤ c`. -/
theorem subspaceAngleSin_le_iff (U W : Submodule ℝ V) [W.HasOrthogonalProjection]
    {c : ℝ} (hc : 0 ≤ c) :
    subspaceAngleSin U W ≤ c ↔ ∀ u ∈ U, ‖u - W.starProjection u‖ ≤ c * ‖u‖ := by
  refine ⟨fun h u hu ↦ (norm_sub_starProjection_le_subspaceAngleSin_mul_norm U W hu).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg u)), fun h ↦ ?_⟩
  refine Real.sSup_le (fun _ ⟨u, hu, hr⟩ ↦ ?_) hc
  have h1 : ‖(u : V)‖ = 1 := hu
  simpa [← hr, h1] using h (u : V) u.2

/-- Operator-norm identity: `subspaceAngleSin U W` equals the operator norm of the restricted
orthogonal residual `(I - P_W)|_U : U →L[ℝ] V`. -/
theorem subspaceAngleSin_eq_opNorm (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    subspaceAngleSin U W =
      ‖(ContinuousLinearMap.id ℝ V - W.starProjection).comp U.subtypeL‖ := by
  set T : U →L[ℝ] V := (ContinuousLinearMap.id ℝ V - W.starProjection).comp U.subtypeL
  refine le_antisymm ?_ ?_
  · refine (subspaceAngleSin_le_iff U W (norm_nonneg T)).mpr fun u hu ↦ ?_
    simpa [T] using T.le_opNorm ⟨u, hu⟩
  · refine T.opNorm_le_bound (subspaceAngleSin_nonneg U W) fun u ↦ ?_
    simpa [T] using norm_sub_starProjection_le_subspaceAngleSin_mul_norm U W u.2

/-- When `U` also admits an orthogonal projection, `Submodule.subspaceAngleSin U W` coincides
with `Submodule.directedProjectionGap U W`. -/
theorem subspaceAngleSin_eq_directedProjectionGap (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] :
    subspaceAngleSin U W = U.directedProjectionGap W := by
  refine le_antisymm ?_ ?_
  · refine (subspaceAngleSin_le_iff U W (U.directedProjectionGap_nonneg W)).mpr fun u hu ↦ ?_
    rw [← W.starProjection_orthogonal_val u]
    exact (U.directedProjectionGap_le_iff W (U.directedProjectionGap_nonneg W)).mp le_rfl u hu
  · refine (U.directedProjectionGap_le_iff W (subspaceAngleSin_nonneg U W)).mpr fun u hu ↦ ?_
    rw [W.starProjection_orthogonal_val u]
    exact norm_sub_starProjection_le_subspaceAngleSin_mul_norm U W hu

/-- Exact Pythagorean identity `(infSupCos U W) ^ 2 + (subspaceAngleSin U W) ^ 2 = 1`
(valid for all subspaces `U`, including `U = ⊥`, without requiring `U.HasOrthogonalProjection`). -/
theorem infSupCos_sq_add_subspaceAngleSin_sq (U W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    infSupCos U W ^ 2 + subspaceAngleSin U W ^ 2 = 1 := by
  by_cases hU : U = ⊥
  · subst hU; simp
  · set β := infSupCos U W
    set s := subspaceAngleSin U W
    have hβ0 : 0 ≤ β := infSupCos_nonneg U W
    have hs0 : 0 ≤ s := subspaceAngleSin_nonneg U W
    have h1β : 0 ≤ 1 - β ^ 2 := by nlinarith [infSupCos_le_one U W]
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [subspaceAngleSin_le_one U W]
    have hle : β ^ 2 + s ^ 2 ≤ 1 := by
      have hs_le : s ≤ √(1 - β ^ 2) := (subspaceAngleSin_le_iff U W (Real.sqrt_nonneg _)).mpr
        fun u hu ↦ (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
          have hpy := norm_sq_eq_add_norm_sq_starProjection u W
          rw [W.starProjection_orthogonal_val] at hpy
          have hco : (β * ‖u‖) ^ 2 ≤ ‖W.starProjection u‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) (infSupCos_mul_norm_le_norm_starProjection U W hu) 2
          rw [mul_pow, Real.sq_sqrt h1β]; rw [mul_pow] at hco; linarith
      have hsq := pow_le_pow_left₀ hs0 hs_le 2
      rw [Real.sq_sqrt h1β] at hsq; linarith
    have hge : 1 ≤ β ^ 2 + s ^ 2 := by
      have hβ_ge : √(1 - s ^ 2) ≤ β := (le_infSupCos_iff W hU).mpr fun u hu ↦
        (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp <| by
          have hpy := norm_sq_eq_add_norm_sq_starProjection u W
          rw [W.starProjection_orthogonal_val] at hpy
          have hsin : ‖u - W.starProjection u‖ ^ 2 ≤ (s * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_sub_starProjection_le_subspaceAngleSin_mul_norm U W hu) 2
          rw [mul_pow, Real.sq_sqrt h1s]; rw [mul_pow] at hsin; linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hβ_ge 2
      rw [Real.sq_sqrt h1s] at hsq; linarith
    exact le_antisymm hle hge

/-- Trigonometric formula expressing `Submodule.subspaceAngleSin` via `Submodule.infSupCos`:
`subspaceAngleSin U W = √(1 - (infSupCos U W) ^ 2)`. -/
theorem subspaceAngleSin_eq_sqrt_one_sub_infSupCos_sq (U W : Submodule ℝ V)
    [W.HasOrthogonalProjection] :
    subspaceAngleSin U W = √(1 - (infSupCos U W) ^ 2) := by
  have hpy := infSupCos_sq_add_subspaceAngleSin_sq U W
  rw [show 1 - (infSupCos U W) ^ 2 = (subspaceAngleSin U W) ^ 2 by linarith,
    Real.sqrt_sq (subspaceAngleSin_nonneg U W)]

/-- Trigonometric formula expressing `Submodule.infSupCos` via `Submodule.subspaceAngleSin`:
`infSupCos U W = √(1 - (subspaceAngleSin U W) ^ 2)`. -/
theorem infSupCos_eq_sqrt_one_sub_subspaceAngleSin_sq (U W : Submodule ℝ V)
    [W.HasOrthogonalProjection] :
    infSupCos U W = √(1 - (subspaceAngleSin U W) ^ 2) := by
  have hpy := infSupCos_sq_add_subspaceAngleSin_sq U W
  rw [show 1 - (subspaceAngleSin U W) ^ 2 = (infSupCos U W) ^ 2 by linarith,
    Real.sqrt_sq (infSupCos_nonneg U W)]

end InvInfSupAndAngleSin

/-! ### Restricted orthogonal projections and normal projection operator -/

section RestrictAndNormalProj

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The orthogonal projection onto `X` restricted to `Y`, denoted $P_{X \mid Y} : Y \to X$. -/
noncomputable def restrictProj (X Y : Submodule ℝ V) [X.HasOrthogonalProjection] : Y →L[ℝ] X :=
  X.orthogonalProjectionOnto.comp Y.subtypeL

/-- Definitional unfolding of `Submodule.restrictProj`. -/
theorem restrictProj_def (X Y : Submodule ℝ V) [X.HasOrthogonalProjection] :
    restrictProj X Y = X.orthogonalProjectionOnto.comp Y.subtypeL := rfl

@[simp, grind =]
theorem coe_restrictProj_apply (X Y : Submodule ℝ V) [X.HasOrthogonalProjection] (y : Y) :
    (restrictProj X Y y : V) = X.starProjection (y : V) := rfl

/-- Unique Galerkin orthogonality characterization of `Submodule.restrictProj`:
`x = restrictProj X Y y` if and only if `⟪(y : V) - (x : V), x'⟫_ℝ = 0` for all `x' ∈ X`. -/
theorem eq_restrictProj_iff_forall_inner_eq_zero (X Y : Submodule ℝ V)
    [X.HasOrthogonalProjection] {y : Y} {x : X} :
    x = restrictProj X Y y ↔ ∀ x' ∈ X, ⟪(y : V) - (x : V), x'⟫_ℝ = 0 := by
  refine ⟨?_, fun h ↦ Subtype.ext (X.eq_starProjection_of_mem_of_inner_eq_zero x.2 h).symm⟩
  rintro rfl x' hx'
  rw [coe_restrictProj_apply]; exact X.starProjection_inner_eq_zero (y : V) x' hx'

/-- Inner-product identity `⟪(restrictProj W U u : V), (w : V)⟫_ℝ = ⟪(u : V), (w : V)⟫_ℝ`. -/
theorem inner_restrictProj_left (U W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (u : U) (w : W) :
    ⟪(restrictProj W U u : V), (w : V)⟫_ℝ = ⟪(u : V), (w : V)⟫_ℝ := by
  rw [coe_restrictProj_apply, W.inner_starProjection_left_eq_right,
    W.starProjection_eq_self_iff.mpr w.2]

/-- Inner-product identity `⟪(u : V), (restrictProj U W w : V)⟫_ℝ = ⟪(u : V), (w : V)⟫_ℝ`. -/
theorem inner_restrictProj_right (U W : Submodule ℝ V) [U.HasOrthogonalProjection]
    (u : U) (w : W) :
    ⟪(u : V), (restrictProj U W w : V)⟫_ℝ = ⟪(u : V), (w : V)⟫_ℝ := by
  rw [coe_restrictProj_apply, ← U.inner_starProjection_left_eq_right,
    U.starProjection_eq_self_iff.mpr u.2]

/-- Hilbert-adjoint duality for restricted orthogonal projections between complete subspaces
(without requiring completeness of the ambient space `V`):
`ContinuousLinearMap.adjoint (restrictProj W U) = restrictProj U W`. -/
@[simp]
theorem adjoint_restrictProj (U W : Submodule ℝ V) [CompleteSpace U] [CompleteSpace W] :
    ContinuousLinearMap.adjoint (restrictProj W U) = restrictProj U W := by
  ext1 w; refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(restrictProj W U u : V), (w : V)⟫_ℝ = ⟪(u : V), (restrictProj U W w : V)⟫_ℝ
  rw [inner_restrictProj_left, inner_restrictProj_right]

/-- The normal projection operator $P_{U \mid W} \circ P_{W \mid U} : U \to U$. -/
noncomputable def normalProjOp (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] : U →L[ℝ] U :=
  (restrictProj U W).comp (restrictProj W U)

/-- Definitional unfolding of `Submodule.normalProjOp`. -/
theorem normalProjOp_def (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] :
    normalProjOp U W = (restrictProj U W).comp (restrictProj W U) := rfl

@[simp, grind =]
theorem coe_normalProjOp_apply (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (u : U) :
    (normalProjOp U W u : V) = U.starProjection (W.starProjection (u : V)) := rfl

/-- Quadratic-form identity for `Submodule.normalProjOp`:
`⟪u, normalProjOp U W u⟫_ℝ = ‖W.starProjection (u : V)‖ ^ 2`. -/
theorem inner_normalProjOp_self (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (u : U) :
    ⟪u, normalProjOp U W u⟫_ℝ = ‖W.starProjection (u : V)‖ ^ 2 := by
  change ⟪(u : V), (restrictProj U W (restrictProj W U u) : V)⟫_ℝ = _
  rw [inner_restrictProj_right, coe_restrictProj_apply]
  calc
    ⟪(u : V), W.starProjection (u : V)⟫_ℝ =
        ⟪(u : V), W.starProjection (W.starProjection (u : V))⟫_ℝ := by
      rw [W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)]
    _ = ⟪W.starProjection (u : V), W.starProjection (u : V)⟫_ℝ :=
      (W.inner_starProjection_left_eq_right _ _).symm
    _ = ‖W.starProjection (u : V)‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Symmetry of `Submodule.normalProjOp`:
`⟪normalProjOp U W u₁, u₂⟫_ℝ = ⟪u₁, normalProjOp U W u₂⟫_ℝ`. -/
theorem inner_normalProjOp_left (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (u₁ u₂ : U) :
    ⟪normalProjOp U W u₁, u₂⟫_ℝ = ⟪u₁, normalProjOp U W u₂⟫_ℝ := by
  change ⟪(restrictProj U W (restrictProj W U u₁) : V), (u₂ : V)⟫_ℝ =
    ⟪(u₁ : V), (restrictProj U W (restrictProj W U u₂) : V)⟫_ℝ
  rw [coe_restrictProj_apply U W, U.inner_starProjection_left_eq_right,
    U.starProjection_eq_self_iff.mpr u₂.2, coe_restrictProj_apply W U,
    W.inner_starProjection_left_eq_right, inner_restrictProj_right, coe_restrictProj_apply]

/-- Injectivity equivalence for `Submodule.normalProjOp`:
`Function.Injective (normalProjOp U W)` holds if and only if `U ⊓ Wᗮ = ⊥`. -/
theorem injective_normalProjOp_iff (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] :
    Function.Injective (normalProjOp U W) ↔ U ⊓ Wᗮ = ⊥ := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h ↦ eq_bot_iff.mpr fun v ⟨hvU, hvW⟩ ↦ ?_, fun hUW u hu ↦ ?_⟩
  · have hproj : W.starProjection v = 0 := (W.starProjection_apply_eq_zero_iff).mpr hvW
    have hzero : normalProjOp U W ⟨v, hvU⟩ = 0 := by ext; simp [hproj]
    simpa [Submodule.mem_bot] using congrArg Subtype.val (h ⟨v, hvU⟩ hzero)
  · have hsq : ‖W.starProjection (u : V)‖ ^ 2 = 0 := by
      rw [← inner_normalProjOp_self U W u, hu, inner_zero_right]
    have hproj : W.starProjection (u : V) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hmem : (u : V) ∈ U ⊓ Wᗮ := ⟨u.2, (W.starProjection_apply_eq_zero_iff).mp hproj⟩
    rw [hUW, Submodule.mem_bot] at hmem; exact Subtype.ext hmem

/-- When `U` is finite-dimensional and `U ⊓ Wᗮ = ⊥`, `Submodule.normalProjOp U W` is a continuous
linear equivalence `U ≃L[ℝ] U`. -/
noncomputable def normalProjEquiv (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [Module.Finite ℝ U]
    (hUW : U ⊓ Wᗮ = ⊥) : U ≃L[ℝ] U :=
  have hinj : Function.Injective (normalProjOp U W).toLinearMap :=
    (injective_normalProjOp_iff U W).mpr hUW
  (LinearEquiv.ofBijective (normalProjOp U W).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

@[simp]
theorem toContinuousLinearMap_normalProjEquiv (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [Module.Finite ℝ U]
    (hUW : U ⊓ Wᗮ = ⊥) :
    (normalProjEquiv U W hUW : U →L[ℝ] U) = normalProjOp U W := by ext u; rfl

@[simp, grind =]
theorem normalProjEquiv_apply (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [Module.Finite ℝ U]
    (hUW : U ⊓ Wᗮ = ⊥) (u : U) :
    normalProjEquiv U W hUW u = normalProjOp U W u := rfl

@[simp, grind =]
theorem normalProjOp_normalProjEquiv_symm_apply (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [Module.Finite ℝ U]
    (hUW : U ⊓ Wᗮ = ⊥) (u : U) :
    normalProjOp U W ((normalProjEquiv U W hUW).symm u) = u :=
  (normalProjEquiv U W hUW).apply_symm_apply u

@[simp, grind =]
theorem normalProjEquiv_symm_normalProjOp_apply (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [Module.Finite ℝ U]
    (hUW : U ⊓ Wᗮ = ⊥) (u : U) :
    (normalProjEquiv U W hUW).symm (normalProjOp U W u) = u :=
  (normalProjEquiv U W hUW).symm_apply_apply u

/-- Characterization of `(normalProjEquiv U W hUW).symm`: `(normalProjEquiv U W hUW).symm u = v`
if and only if `normalProjOp U W v = u`. -/
theorem normalProjEquiv_symm_apply_eq_iff (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [Module.Finite ℝ U]
    (hUW : U ⊓ Wᗮ = ⊥) {u v : U} :
    (normalProjEquiv U W hUW).symm u = v ↔ normalProjOp U W v = u := by
  rw [(normalProjEquiv U W hUW).symm_apply_eq, normalProjEquiv_apply, eq_comm]

end RestrictAndNormalProj

/-! ### Cross-Gram matrices, basis representations, and Rayleigh quotient -/

section CrossGramAndRayleigh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cross-Gram matrix $G(f, g)_{i, j} = \langle f_i, g_j \rangle_{\mathbb{R}}$ associated with
two indexed families `f : ι → V` and `g : κ → V`. -/
def crossGramMatrix {ι κ : Type*} (f : ι → V) (g : κ → V) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ⟪f i, g j⟫_ℝ

/-- Definitional unfolding of `Submodule.crossGramMatrix`. -/
theorem crossGramMatrix_def {ι κ : Type*} (f : ι → V) (g : κ → V) :
    crossGramMatrix f g = Matrix.of fun i j ↦ ⟪f i, g j⟫_ℝ := rfl

@[simp, grind =]
theorem crossGramMatrix_apply {ι κ : Type*} (f : ι → V) (g : κ → V) (i : ι) (j : κ) :
    crossGramMatrix f g i j = ⟪f i, g j⟫_ℝ := rfl

/-- Diagonal cross-Gram matrices coincide with `Matrix.gram ℝ`. -/
theorem crossGramMatrix_self_eq_gram {ι : Type*} (f : ι → V) :
    crossGramMatrix f f = Matrix.gram ℝ f := rfl

@[simp]
theorem transpose_crossGramMatrix {ι κ : Type*} (f : ι → V) (g : κ → V) :
    (crossGramMatrix f g)ᵀ = crossGramMatrix g f := by ext i j; simp [real_inner_comm]

/-- Bilinear-form evaluation of `Submodule.crossGramMatrix` on finite coordinate vectors. -/
theorem dotProduct_crossGramMatrix_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → V) (g : κ → V) (c : ι → ℝ) (d : κ → ℝ) :
    c ⬝ᵥ (crossGramMatrix f g *ᵥ d) = ⟪∑ i, c i • f i, ∑ j, d j • g j⟫_ℝ := by
  calc
    c ⬝ᵥ (crossGramMatrix f g *ᵥ d) = ∑ i, ∑ j, c i * d j * ⟪f i, g j⟫_ℝ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [crossGramMatrix_apply]; ring
    _ = ⟪∑ i, c i • f i, ∑ j, d j • g j⟫_ℝ := by
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        mul_assoc]

/-- Quadratic-form evaluation `c ⬝ᵥ (crossGramMatrix f f *ᵥ c) = ‖∑ i, c i • f i‖ ^ 2`. -/
theorem dotProduct_crossGramMatrix_self_mulVec {ι : Type*} [Fintype ι]
    (f : ι → V) (c : ι → ℝ) :
    c ⬝ᵥ (crossGramMatrix f f *ᵥ c) = ‖∑ i, c i • f i‖ ^ 2 := by
  rw [dotProduct_crossGramMatrix_mulVec, real_inner_self_eq_norm_sq]

/-- Positive definiteness of the Gram matrix `crossGramMatrix f f` of a linearly independent
finite family `f : ι → V`. -/
theorem posDef_crossGramMatrix_of_linearIndependent {ι : Type*} [Finite ι]
    {f : ι → V} (hf : LinearIndependent ℝ f) :
    (crossGramMatrix f f).PosDef :=
  Matrix.posDef_gram_of_linearIndependent hf

/-- Invertibility (`IsUnit`) of `crossGramMatrix f f` for a linearly independent family
`f : ι → V` over a finite index type. -/
theorem isUnit_crossGramMatrix_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → V} (hf : LinearIndependent ℝ f) :
    IsUnit (crossGramMatrix f f) :=
  (posDef_crossGramMatrix_of_linearIndependent hf).isUnit

private lemma crossGramMatrix_mulVec_equivFun_orthogonalProjectionOnto
    {n : ℕ} {F : Submodule ℝ V} [F.HasOrthogonalProjection]
    (bF : Module.Basis (Fin n) ℝ F) (x : V) :
    crossGramMatrix (fun i ↦ (bF i : V)) (fun i ↦ (bF i : V)) *ᵥ
        bF.equivFun (F.orthogonalProjectionOnto x) =
      fun i ↦ ⟪(bF i : V), x⟫_ℝ := by
  ext i
  set c := bF.equivFun (F.orthogonalProjectionOnto x)
  have hsum : (∑ j, c j • (bF j : V)) = F.starProjection x := by
    rw [← F.coe_orthogonalProjectionOnto_apply x]
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      congrArg F.subtype (bF.sum_equivFun (F.orthogonalProjectionOnto x))
  calc
    (crossGramMatrix (fun k ↦ (bF k : V)) (fun k ↦ (bF k : V)) *ᵥ c) i
        = ∑ j, ⟪(bF i : V), (bF j : V)⟫_ℝ * c j := rfl
    _ = ⟪(bF i : V), ∑ j, c j • (bF j : V)⟫_ℝ := by simp [inner_sum, inner_smul_right, mul_comm]
    _ = ⟪(bF i : V), F.starProjection x⟫_ℝ := by rw [hsum]
    _ = ⟪(bF i : V), x⟫_ℝ := by
        rw [← F.inner_starProjection_left_eq_right, F.starProjection_eq_self_iff.mpr (bF i).2]

private lemma equivFun_orthogonalProjectionOnto_eq_inv_mulVec
    {n : ℕ} {F : Submodule ℝ V} [F.HasOrthogonalProjection]
    (bF : Module.Basis (Fin n) ℝ F) (x : V) :
    bF.equivFun (F.orthogonalProjectionOnto x) =
      (crossGramMatrix (fun i ↦ (bF i : V)) (fun i ↦ (bF i : V)))⁻¹ *ᵥ
        fun i ↦ ⟪(bF i : V), x⟫_ℝ := by
  have hli : LinearIndependent ℝ (fun i ↦ (bF i : V)) :=
    bF.linearIndependent.map' F.subtype F.ker_subtype
  have hunit : IsUnit (crossGramMatrix (fun i ↦ (bF i : V)) (fun i ↦ (bF i : V))) :=
    isUnit_crossGramMatrix_of_linearIndependent hli
  rw [← crossGramMatrix_mulVec_equivFun_orthogonalProjectionOnto bF x,
    Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Coordinate matrix representation of `Submodule.restrictProj F H` in finite bases `bF` of `F`
and `bH` of `H`:
`bF.equivFun (restrictProj F H y) = G(bF, bF)⁻¹ *ᵥ (G(bF, bH) *ᵥ bH.equivFun y)`. -/
theorem equivFun_restrictProj_apply {n m : ℕ} {F H : Submodule ℝ V} [F.HasOrthogonalProjection]
    (bF : Module.Basis (Fin n) ℝ F) (bH : Module.Basis (Fin m) ℝ H) (y : H) :
    bF.equivFun (restrictProj F H y) =
      (crossGramMatrix (fun i ↦ (bF i : V)) (fun i ↦ (bF i : V)))⁻¹ *ᵥ
        (crossGramMatrix (fun i ↦ (bF i : V)) (fun j ↦ (bH j : V)) *ᵥ bH.equivFun y) := by
  change bF.equivFun (F.orthogonalProjectionOnto (y : V)) = _
  rw [equivFun_orthogonalProjectionOnto_eq_inv_mulVec bF (y : V)]
  congr 1; ext i
  have hy : (y : V) = ∑ j, bH.equivFun y j • (bH j : V) := by
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      (congrArg H.subtype (bH.sum_equivFun y)).symm
  conv_lhs => rw [hy]
  simp only [Matrix.mulVec, dotProduct, crossGramMatrix_apply, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- `Submodule.projectedGramMatrix W v` equals `crossGramMatrix (W.starProjection ∘ v)
(W.starProjection ∘ v)`. -/
theorem projectedGramMatrix_eq_crossGramMatrix {ι : Type*} (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (v : ι → V) :
    W.projectedGramMatrix v = crossGramMatrix (W.starProjection ∘ v) (W.starProjection ∘ v) := by
  ext i j; simp

/-- Matrix factorization of `Submodule.projectedGramMatrix` in terms of a basis `bW` of `W`:
`W.projectedGramMatrix v = G(w, v)ᵀ * G(w, w)⁻¹ * G(w, v)` for `w j = (bW j : V)`. -/
theorem projectedGramMatrix_eq_transpose_crossGramMatrix_mul_inv_mul {ι : Type*} {m : ℕ}
    (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (bW : Module.Basis (Fin m) ℝ W) (v : ι → V) :
    W.projectedGramMatrix v =
      (crossGramMatrix (fun j ↦ (bW j : V)) v)ᵀ *
        (crossGramMatrix (fun j ↦ (bW j : V)) (fun j ↦ (bW j : V)))⁻¹ *
          crossGramMatrix (fun j ↦ (bW j : V)) v := by
  set w : Fin m → V := fun j ↦ (bW j : V)
  set Gww : Matrix (Fin m) (Fin m) ℝ := crossGramMatrix w w
  have hGww_symm : Gww.IsSymm := transpose_crossGramMatrix w w
  have hinv_symm : (Gww⁻¹)ᵀ = Gww⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGww_symm.eq]
  ext i j; rw [projectedGramMatrix_apply]
  set pi := bW.equivFun (W.orthogonalProjectionOnto (v i))
  set pj := bW.equivFun (W.orthogonalProjectionOnto (v j))
  have hvi : W.starProjection (v i) = ∑ k, pi k • w k := by
    rw [← W.coe_orthogonalProjectionOnto_apply (v i)]
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      (congrArg W.subtype (bW.sum_equivFun (W.orthogonalProjectionOnto (v i)))).symm
  have hvj : W.starProjection (v j) = ∑ l, pj l • w l := by
    rw [← W.coe_orthogonalProjectionOnto_apply (v j)]
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      (congrArg W.subtype (bW.sum_equivFun (W.orthogonalProjectionOnto (v j)))).symm
  let ci : Fin m → ℝ := fun k ↦ ⟪w k, v i⟫_ℝ
  let cj : Fin m → ℝ := fun k ↦ ⟪w k, v j⟫_ℝ
  have hpi : pi = Gww⁻¹ *ᵥ ci := equivFun_orthogonalProjectionOnto_eq_inv_mulVec bW (v i)
  have hGpj : Gww *ᵥ pj = cj := crossGramMatrix_mulVec_equivFun_orthogonalProjectionOnto bW (v j)
  rw [hvi, hvj, ← dotProduct_crossGramMatrix_mulVec w w pi pj]
  change (pi ⬝ᵥ (Gww *ᵥ pj)) = _; rw [hGpj, hpi]
  calc
    (Gww⁻¹ *ᵥ ci) ⬝ᵥ cj = ∑ k, (∑ l, Gww⁻¹ k l * ci l) * cj k := rfl
    _ = ∑ l, ci l * ∑ k, Gww⁻¹ l k * cj k := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hsymm_entry : Gww⁻¹ k l = Gww⁻¹ l k := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_symm l) k
        rw [hsymm_entry]; ring
    _ = (((crossGramMatrix w v)ᵀ * Gww⁻¹) * crossGramMatrix w v) i j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, crossGramMatrix_apply, ci, cj,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring

/-- Quadratic-form identity for `Submodule.projectedGramMatrix`:
`c ⬝ᵥ (W.projectedGramMatrix v *ᵥ c) = ‖W.starProjection (∑ i, c i • v i)‖ ^ 2`. -/
theorem dotProduct_projectedGramMatrix_mulVec {ι : Type*} [Fintype ι]
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] (v : ι → V) (c : ι → ℝ) :
    c ⬝ᵥ (W.projectedGramMatrix v *ᵥ c) = ‖W.starProjection (∑ i, c i • v i)‖ ^ 2 := by
  rw [projectedGramMatrix_eq_crossGramMatrix, dotProduct_crossGramMatrix_self_mulVec]
  simp [map_sum, map_smul]

/-- **Sharp Rayleigh-quotient identity**: for `[NeZero n]` and a basis `bU : Module.Basis (Fin n)
ℝ U` with `v i = (bU i : V)`, the minimum Rayleigh quotient of `W.projectedGramMatrix v` with
respect to `crossGramMatrix v v` over nonzero `c : Fin n → ℝ` equals `(infSupCos U W) ^ 2`. -/
theorem sInf_rayleigh_projectedGramMatrix_eq_infSupCos_sq {n : ℕ} [NeZero n]
    {U : Submodule ℝ V} (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (bU : Module.Basis (Fin n) ℝ U) :
    sInf ((fun c : Fin n → ℝ ↦
        (c ⬝ᵥ (W.projectedGramMatrix (fun i ↦ (bU i : V)) *ᵥ c)) /
          (c ⬝ᵥ (crossGramMatrix (fun i ↦ (bU i : V)) (fun i ↦ (bU i : V)) *ᵥ c))) ''
      {c | c ≠ 0}) = (infSupCos U W) ^ 2 := by
  set v : Fin n → V := fun i ↦ (bU i : V)
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hU : U ≠ ⊥ := fun hbot ↦ by
    have : Subsingleton U := hbot ▸ inferInstance
    exact bU.ne_zero i₀ (Subsingleton.elim _ _)
  let A : Set ℝ := (fun u : U ↦ ‖W.starProjection (u : V)‖ / ‖(u : V)‖) '' {u : U | u ≠ 0}
  have himg :
      ((fun c : Fin n → ℝ ↦
          (c ⬝ᵥ (W.projectedGramMatrix v *ᵥ c)) / (c ⬝ᵥ (crossGramMatrix v v *ᵥ c))) ''
        {c | c ≠ 0}) = (fun x : ℝ ↦ x ^ 2) '' A := by
    ext r; constructor
    · rintro ⟨c, hc, rfl⟩
      let u : U := bU.equivFun.symm c
      have hu_ne : u ≠ 0 := (bU.equivFun.symm.map_eq_zero_iff).not.mpr hc
      have hu_coe : (u : V) = ∑ i, c i • v i := by
        have hsum : u = ∑ i, c i • bU i := by
          conv_lhs => rw [← bU.sum_equivFun u]
          rw [bU.equivFun.apply_symm_apply]
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using congrArg U.subtype hsum
      refine ⟨‖W.starProjection (u : V)‖ / ‖(u : V)‖, ⟨u, hu_ne, rfl⟩, ?_⟩
      dsimp only
      rw [dotProduct_projectedGramMatrix_mulVec, dotProduct_crossGramMatrix_self_mulVec,
        ← hu_coe, div_pow]
    · rintro ⟨_, ⟨u, hu_ne, rfl⟩, rfl⟩
      let c : Fin n → ℝ := bU.equivFun u
      have hc : c ≠ 0 := (bU.equivFun.map_eq_zero_iff).not.mpr hu_ne
      have hu_coe : ∑ i, c i • v i = (u : V) := by
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using
          congrArg U.subtype (bU.sum_equivFun u)
      refine ⟨c, hc, ?_⟩
      dsimp only
      rw [dotProduct_projectedGramMatrix_mulVec, dotProduct_crossGramMatrix_self_mulVec,
        hu_coe, div_pow]
  rw [himg, infSupCos_of_ne_bot W hU]
  have hA_ne : A.Nonempty := ⟨_, bU i₀, bU.ne_zero i₀, rfl⟩
  have hA_nonneg : ∀ a ∈ A, 0 ≤ a := by rintro _ ⟨u, _, rfl⟩; positivity
  have hA_bdd : BddBelow A := ⟨0, hA_nonneg⟩
  have hSq_bdd : BddBelow ((fun x : ℝ ↦ x ^ 2) '' A) := ⟨0, by rintro _ ⟨a, _, rfl⟩; positivity⟩
  have hsInfA_nonneg : 0 ≤ sInf A := Real.sInf_nonneg hA_nonneg
  have hsInfSq_nonneg : 0 ≤ sInf ((fun x : ℝ ↦ x ^ 2) '' A) :=
    Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _
  refine le_antisymm ?_ ?_
  · have hsqrt_le : √(sInf ((fun x : ℝ ↦ x ^ 2) '' A)) ≤ sInf A := by
      refine le_csInf hA_ne fun a ha ↦ ?_
      rw [← Real.sqrt_sq (hA_nonneg a ha)]
      exact Real.sqrt_le_sqrt (csInf_le hSq_bdd ⟨a, ha, rfl⟩)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hsInfSq_nonneg] at hsq
  · refine le_csInf (hA_ne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact pow_le_pow_left₀ hsInfA_nonneg (csInf_le hA_bdd ha) 2

end CrossGramAndRayleigh

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` Pythagorean witness -/

section Witness

/-- Concrete `(3/5, 4/5)` subspace-angle witness in `EuclideanSpace ℝ (Fin 2)` with
`U = span {(3/5, 4/5)}` and `W = span {(1, 0)}`, establishing `infSupCos U W = 3 / 5`,
`subspaceAngleSin U W = 4 / 5`, `invInfSup U W = 5 / 3`, and
`(infSupCos U W) ^ 2 = 9 / 25 ≠ infSupCos U W`. -/
theorem infSupCos_finTwo_three_fifths_witness :
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u₀}
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {w₀}
    infSupCos U W = 3 / 5 ∧
      subspaceAngleSin U W = 4 / 5 ∧
      invInfSup U W = 5 / 3 ∧
      (infSupCos U W) ^ 2 = 9 / 25 ∧
      (infSupCos U W) ^ 2 ≠ infSupCos U W := by
  extract_lets u₀ w₀ U W
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      simp [u₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg u₀), hsq, Real.sqrt_one]
  have hw₀_norm : ‖w₀‖ = 1 := by
    have hsq : ‖w₀‖ ^ 2 = 1 := by simp [w₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rw [← Real.sqrt_sq (norm_nonneg w₀), hsq, Real.sqrt_one]
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hU_ne : U ≠ ⊥ := fun hbot ↦
    hu₀_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ subset_span (Set.mem_singleton u₀)))
  have hproj_u₀ : W.starProjection u₀ = (3 / 5 : ℝ) • w₀ := by
    change (ℝ ∙ w₀).starProjection u₀ = _
    rw [starProjection_unit_singleton ℝ hw₀_norm]; congr 1
    simp [u₀, w₀, PiLp.inner_apply, Fin.sum_univ_two]
  have hproj_norm : ‖W.starProjection u₀‖ = 3 / 5 := by
    rw [hproj_u₀, norm_smul, hw₀_norm, Real.norm_eq_abs]; norm_num
  have hcos : infSupCos U W = 3 / 5 := by
    refine le_antisymm ?_ ((le_infSupCos_iff W hU_ne).mpr fun v hv ↦ ?_)
    · have hco :=
        infSupCos_mul_norm_le_norm_starProjection U W (subset_span (Set.mem_singleton u₀))
      rwa [hu₀_norm, mul_one, hproj_norm] at hco
    · obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
      rw [map_smul, norm_smul, norm_smul, hu₀_norm, hproj_norm, mul_one]
      linarith [norm_nonneg c]
  have hsin : subspaceAngleSin U W = 4 / 5 := by
    rw [subspaceAngleSin_eq_sqrt_one_sub_infSupCos_sq, hcos,
      show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv : invInfSup U W = 5 / 3 := by rw [invInfSup_def, hcos]; norm_num
  have hsq : (infSupCos U W) ^ 2 = 9 / 25 := by rw [hcos]; norm_num
  have hne : (infSupCos U W) ^ 2 ≠ infSupCos U W := by rw [hsq, hcos]; norm_num
  exact ⟨hcos, hsin, hinv, hsq, hne⟩

end Witness

end Submodule
