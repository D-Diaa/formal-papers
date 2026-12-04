module

public import PaperLib.Analysis.Normed.HomogeneousPoly.Lindenstrauss
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Singular Functionals, Dual Decomposition of `ℓ∞(ℕ, 𝕜)`, and Closed Hyperplanes

This module develops the isometric dual decomposition of `ℓ∞(ℕ, 𝕜)` over `ℝ` or `ℂ` (`[RCLike 𝕜]`),
the norm-attainment theory of singular functionals in `c₀(ℕ, 𝕜)^⊥`, the quotient duality
`(ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜))* ≃ₗᵢ[𝕜] c₀(ℕ, 𝕜)^⊥` and non-reflexivity of `ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜)`, and the
topological linear isomorphism between every closed hyperplane of `ℓ∞(ℕ, 𝕜)` and `ℓ∞(ℕ, 𝕜)`.

## Main declarations

* `PaperLib.lp.c0Submodule`, `PaperLib.lp.mem_c0Submodule_iff`,
  `PaperLib.lp.isClosed_c0Submodule`: the closed subspace `c₀(ℕ, 𝕜) ⊆ ℓ∞(ℕ, 𝕜)` of sequences
  tending to `0` at infinity.
* `PaperLib.lp.c0Annihilator`, `PaperLib.lp.mem_c0Annihilator_iff`,
  `PaperLib.lp.isClosed_c0Annihilator`, `PaperLib.lp.isBoundedUnder_norm_atTop`,
  `PaperLib.lp.isCoboundedUnder_norm_atTop`,
  `PaperLib.lp.norm_apply_le_mul_limsup_of_mem_c0Annihilator`: the singular annihilator
  `c₀(ℕ, 𝕜)^⊥` and its `limsup` bound.
* `PaperLib.lp.toInftyOfOne`, `PaperLib.lp.norm_toInftyOfOne_le`,
  `PaperLib.lp.norm_toInftyOfOne_lt_iff`: the canonical coordinate-preserving inclusion
  `ℓ¹(ℕ, 𝕜) →L[𝕜] ℓ∞(ℕ, 𝕜)` and its strict coordinatewise norm characterization.
* `PaperLib.lp.l1ToStrongDualInfty`, `PaperLib.lp.norm_l1ToStrongDualInfty_add_c0Annihilator`,
  `PaperLib.lp.strongDualInftyDecomp`, `PaperLib.lp.existsUnique_l1_add_c0Annihilator`: the
  isometric `ℓ¹`-direct-sum decomposition `ℓ∞(ℕ, 𝕜)* ≃ₗᵢ[𝕜] ℓ¹(ℕ, 𝕜) ⊕₁ c₀(ℕ, 𝕜)^⊥`.
* `PaperLib.lp.isNormAttaining_iff_exists_limsup_eq_one`: `limsup` characterization of norm
  attainment in `c₀(ℕ, 𝕜)^⊥`.
* `PaperLib.lp.quotientC0DualEquiv`, `PaperLib.lp.isNormAttaining_comp_mkQ_c0Submodule_iff`,
  `PaperLib.lp.exists_mem_c0Annihilator_norm_one_isNormAttaining`,
  `PaperLib.lp.exists_mem_c0Annihilator_norm_one_not_isNormAttaining`,
  `PaperLib.lp.exists_quotientC0_norm_one_not_isNormAttaining`,
  `PaperLib.NormedSpace.isNormAttaining_of_surjective_inclusionInDoubleDual`,
  `PaperLib.lp.not_surjective_inclusionInDoubleDual_quotient_c0Submodule`: quotient dual
  isometry, explicit norm-one singular functionals attaining and failing to attain their norm, and
  non-reflexivity of `ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜)`.
* `PaperLib.lp.not_finiteDimensional_lp_infty`, `PaperLib.lp.lpEvenOddEquiv`,
  `PaperLib.lp.lpConsEquiv`, `PaperLib.lp.nonempty_continuousLinearEquiv_ker_lp_infty`:
  infinite-dimensionality, even/odd and head/tail isometries, and isomorphism of every closed
  hyperplane of `ℓ∞(ℕ, 𝕜)` with `ℓ∞(ℕ, 𝕜)`.
-/

public section

open Filter Metric Topology
open PaperLib.ContinuousLinearMap (IsNormAttaining isNormAttaining_iff)
open scoped ENNReal ZeroAtInfty ComplexConjugate

namespace PaperLib

/-! ### Reflexivity consequence of norm attainment -/

namespace NormedSpace

/-- If the canonical embedding of a normed space `E` over `ℝ` or `ℂ` into its double dual `E**` is
surjective, then every continuous linear functional on `E` is norm-attaining. -/
theorem isNormAttaining_of_surjective_inclusionInDoubleDual
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hsurj : Function.Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 E))
    (φ : StrongDual 𝕜 E) :
    IsNormAttaining φ := by
  rcases (norm_nonneg φ).eq_or_lt with hφ0 | hφ_pos
  · exact (isNormAttaining_iff φ).mpr ⟨0, by simp, by simp [← hφ0]⟩
  · obtain ⟨Ψ, hΨ_norm, hΨφ⟩ := exists_dual_vector 𝕜 φ hφ_pos.ne'
    obtain ⟨x, hx⟩ := hsurj Ψ
    have hx_norm : ‖x‖ = 1 := by
      rw [← (_root_.NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map x]
      change ‖_root_.NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = 1
      rw [hx, hΨ_norm]
    refine (isNormAttaining_iff φ).mpr ⟨x, hx_norm.le, ?_⟩
    have hval : φ x = (‖φ‖ : 𝕜) := by
      change _root_.NormedSpace.inclusionInDoubleDual 𝕜 E x φ = (‖φ‖ : 𝕜)
      rw [hx, hΨφ]
    rw [hval, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg φ)]

end NormedSpace

namespace lp

/-! ### The subspace `c₀(ℕ, 𝕜) ⊆ ℓ∞(ℕ, 𝕜)` and its annihilator `c₀(ℕ, 𝕜)^⊥` -/

section C0Submodule

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The subspace `c₀(ℕ, 𝕜)` inside `ℓ∞(ℕ, 𝕜)` consisting of bounded scalar sequences tending to
zero at infinity, realized as the range of `ZeroAtInftyContinuousMap.toLpInfty`. -/
noncomputable def c0Submodule : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  LinearMap.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)).toLinearMap

theorem c0Submodule_def :
    c0Submodule 𝕜 =
      LinearMap.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)).toLinearMap := by rfl

/-- The subspace `c₀(ℕ, 𝕜)` is norm-closed in `ℓ∞(ℕ, 𝕜)`. -/
instance isClosed_c0Submodule : IsClosed (c0Submodule 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) := by
  change IsClosed (Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)))
  exact (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)).isometry.isClosedEmbedding
    |>.isClosed_range

variable {𝕜}

@[simp, grind =]
theorem mem_c0Submodule_iff {x : lp (fun _ : ℕ ↦ 𝕜) ∞} :
    x ∈ c0Submodule 𝕜 ↔ Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0) := by
  constructor
  · rintro ⟨f, hf⟩
    have hcoe : (fun n : ℕ ↦ x n) = f := funext fun n ↦ by simp [← hf]
    rw [hcoe, ← Nat.cofinite_eq_atTop]
    exact f.tendsto_cofinite
  · intro hx
    have hxc : Tendsto (fun n : ℕ ↦ x n) cofinite (𝓝 0) := by rwa [Nat.cofinite_eq_atTop]
    exact ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ x n) hxc, by ext n; simp⟩

/-- Every coordinate vector `lp.single ∞ n c` belongs to `c₀(ℕ, 𝕜)`. -/
theorem single_mem_c0Submodule (n : ℕ) (c : 𝕜) : _root_.lp.single ∞ n c ∈ c0Submodule 𝕜 := by
  rw [mem_c0Submodule_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop n] with m hm
  rw [_root_.lp.single_apply, Pi.single_eq_of_ne hm.ne']

/-- Every finite linear combination of coordinate vectors belongs to `c₀(ℕ, 𝕜)`. -/
theorem finset_sum_single_mem_c0Submodule (s : Finset ℕ) (f : ℕ → 𝕜) :
    (∑ i ∈ s, _root_.lp.single ∞ i (f i)) ∈ c0Submodule 𝕜 :=
  (c0Submodule 𝕜).sum_mem fun i _ ↦ single_mem_c0Submodule i (f i)

/-- Two sequences in `ℓ∞(ℕ, 𝕜)` that agree from some index onward differ by an element of
`c₀(ℕ, 𝕜)`. -/
theorem sub_mem_c0Submodule_of_eventually_eq {x y : lp (fun _ : ℕ ↦ 𝕜) ∞} {N : ℕ}
    (h : ∀ n ≥ N, x n = y n) : x - y ∈ c0Submodule 𝕜 := by
  rw [mem_c0Submodule_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [h n hn]

end C0Submodule

section C0Annihilator

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The annihilator `c₀(ℕ, 𝕜)^⊥` in `ℓ∞(ℕ, 𝕜)*`, consisting of all continuous linear functionals on
`ℓ∞(ℕ, 𝕜)` that vanish on `c₀(ℕ, 𝕜)`. -/
def c0Annihilator : Submodule 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) where
  carrier := {g | ∀ x ∈ c0Submodule 𝕜, g x = 0}
  add_mem' hg₁ hg₂ x hx := by simp [hg₁ x hx, hg₂ x hx]
  zero_mem' _ _ := rfl
  smul_mem' c g hg x hx := by simp [hg x hx]

theorem c0Annihilator_def :
    (c0Annihilator 𝕜 : Set (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))) =
      {g | ∀ x ∈ c0Submodule 𝕜, g x = 0} := by rfl

/-- The annihilator `c₀(ℕ, 𝕜)^⊥` is norm-closed in `ℓ∞(ℕ, 𝕜)*`. -/
instance isClosed_c0Annihilator :
    IsClosed (c0Annihilator 𝕜 : Set (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))) := by
  have heq : (c0Annihilator 𝕜 : Set (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))) =
      ⋂ x ∈ c0Submodule 𝕜, {g | g x = 0} := by ext g; simp [c0Annihilator_def]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_eq (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous continuous_const

variable {𝕜}

@[grind =]
theorem mem_c0Annihilator_iff {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} :
    g ∈ c0Annihilator 𝕜 ↔ ∀ x ∈ c0Submodule 𝕜, g x = 0 := Iff.rfl

/-- A singular functional in `c₀(ℕ, 𝕜)^⊥` assigns the same value to any two sequences that agree
eventually. -/
theorem apply_eq_of_mem_c0Annihilator_of_eventually_eq
    {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hg : g ∈ c0Annihilator 𝕜)
    {x y : lp (fun _ : ℕ ↦ 𝕜) ∞} {N : ℕ} (h : ∀ n ≥ N, x n = y n) : g x = g y := by
  rw [← sub_eq_zero, ← map_sub]
  exact mem_c0Annihilator_iff.mp hg (x - y) (sub_mem_c0Submodule_of_eventually_eq h)

/-- For any `y ∈ ℓ∞(ℕ, 𝕜)`, the coordinate norms `j ↦ ‖y j‖` are bounded above along `atTop`. -/
theorem isBoundedUnder_norm_atTop (y : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    IsBoundedUnder (· ≤ ·) atTop (fun j : ℕ ↦ ‖y j‖) :=
  isBoundedUnder_of ⟨‖y‖, fun j ↦ _root_.lp.norm_apply_le_norm (by simp) y j⟩

/-- For any `y ∈ ℓ∞(ℕ, 𝕜)`, the coordinate norms `j ↦ ‖y j‖` are cobounded under `(· ≤ ·)` along
`atTop` (since they are bounded below by `0`). -/
theorem isCoboundedUnder_norm_atTop (y : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    IsCoboundedUnder (· ≤ ·) atTop (fun j : ℕ ↦ ‖y j‖) :=
  IsCoboundedUnder.of_frequently_ge <| Frequently.of_forall fun j ↦ norm_nonneg (y j)

/-- Every singular functional `g ∈ c₀(ℕ, 𝕜)^⊥` satisfies the asymptotic bound
`‖g y‖ ≤ ‖g‖ * limsup_{j → ∞} ‖y j‖` for all `y ∈ ℓ∞(ℕ, 𝕜)`. -/
theorem norm_apply_le_mul_limsup_of_mem_c0Annihilator
    {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hg : g ∈ c0Annihilator 𝕜)
    (y : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    ‖g y‖ ≤ ‖g‖ * limsup (fun j : ℕ ↦ ‖y j‖) atTop := by
  rcases (norm_nonneg g).eq_or_lt with hg0 | hg_pos
  · have hle : ‖g y‖ ≤ 0 := by simpa [← hg0] using g.le_opNorm y
    simp [le_antisymm hle (norm_nonneg _), ← hg0]
  set L := limsup (fun j : ℕ ↦ ‖y j‖) atTop
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := δ / ‖g‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    eventually_lt_of_limsup_lt (lt_add_of_pos_right L (div_pos hδ hg_pos))
      (isBoundedUnder_norm_atTop y)
  have hLε_nn : 0 ≤ L + ε := (norm_nonneg (y N)).trans (hN N le_rfl).le
  have htail_le (n : ℕ) : ‖if N ≤ n then y n else (0 : 𝕜)‖ ≤ L + ε := by
    split_ifs with hn; exacts [(hN n hn).le, by simpa using hLε_nn]
  obtain ⟨yN, hyN_apply, hyN_norm⟩ :
      ∃ yN : lp (fun _ : ℕ ↦ 𝕜) ∞, (∀ n, yN n = if N ≤ n then y n else 0) ∧ ‖yN‖ ≤ L + ε :=
    ⟨⟨_, memℓp_infty ⟨L + ε, by rintro _ ⟨n, rfl⟩; exact htail_le n⟩⟩,
      fun _ ↦ rfl, _root_.lp.norm_le_of_forall_le hLε_nn htail_le⟩
  have hyN_eq : g y = g yN := apply_eq_of_mem_c0Annihilator_of_eventually_eq hg (N := N)
    fun n hn ↦ by rw [hyN_apply n, ite_eq_left hn]
  calc ‖g y‖ = ‖g yN‖ := by rw [hyN_eq]
    _ ≤ ‖g‖ * ‖yN‖ := g.le_opNorm yN
    _ ≤ ‖g‖ * (L + ε) := mul_le_mul_of_nonneg_left hyN_norm (norm_nonneg g)
    _ = ‖g‖ * L + δ := by rw [mul_add, mul_div_cancel₀ δ hg_pos.ne']

end C0Annihilator

/-! ### Canonical inclusion `ℓ¹(ℕ, 𝕜) →L[𝕜] ℓ∞(ℕ, 𝕜)` -/

section ToInftyOfOne

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The canonical coordinate-preserving continuous linear inclusion `ℓ¹(ℕ, 𝕜) →L[𝕜] ℓ∞(ℕ, 𝕜)`. -/
noncomputable def toInftyOfOne : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨⇑h, (_root_.lp.memℓp h).of_exponent_ge le_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1
    fun h ↦ by
      rw [one_mul]
      exact _root_.lp.norm_le_of_forall_le (norm_nonneg h) fun k ↦
        _root_.lp.norm_apply_le_norm (by norm_num) h k

theorem toInftyOfOne_def (h : lp (fun _ : ℕ ↦ 𝕜) 1) : (toInftyOfOne h : ℕ → 𝕜) = ⇑h := by rfl

@[simp, grind =]
theorem toInftyOfOne_apply (h : lp (fun _ : ℕ ↦ 𝕜) 1) (k : ℕ) : toInftyOfOne h k = h k := by rfl

/-- The inclusion `ℓ¹(ℕ, 𝕜) →L[𝕜] ℓ∞(ℕ, 𝕜)` is norm-nonincreasing. -/
theorem norm_toInftyOfOne_le (h : lp (fun _ : ℕ ↦ 𝕜) 1) : ‖toInftyOfOne h‖ ≤ ‖h‖ :=
  _root_.lp.norm_le_of_forall_le (norm_nonneg h) fun k ↦
    _root_.lp.norm_apply_le_norm (by norm_num) h k

/-- Every sequence in `ℓ¹(ℕ, 𝕜)` lands inside `c₀(ℕ, 𝕜)` under
`PaperLib.lp.toInftyOfOne`. -/
theorem toInftyOfOne_mem_c0Submodule (h : lp (fun _ : ℕ ↦ 𝕜) 1) :
    toInftyOfOne h ∈ c0Submodule 𝕜 := by
  rw [mem_c0Submodule_iff, tendsto_zero_iff_norm_tendsto_zero]
  exact (_root_.lp.hasSum_norm_one h).summable.tendsto_atTop_zero

/-- Because `h ∈ ℓ¹(ℕ, 𝕜)` vanishes at infinity, its supremum norm is strictly below `C > 0` if and
only if every individual coordinate has norm strictly below `C`. -/
theorem norm_toInftyOfOne_lt_iff {h : lp (fun _ : ℕ ↦ 𝕜) 1} {C : ℝ} (hC : 0 < C) :
    ‖toInftyOfOne h‖ < C ↔ ∀ k : ℕ, ‖h k‖ < C := by
  refine ⟨fun hlt k ↦
    (_root_.lp.norm_apply_le_norm (by simp) (toInftyOfOne h) k).trans_lt hlt, fun hall ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (_root_.lp.hasSum_norm_one h).summable.tendsto_atTop_zero.eventually
      (Iio_mem_nhds (half_pos hC))
  let s : Finset ℕ := insert 0 (Finset.range N)
  have hs : s.Nonempty := Finset.insert_nonempty 0 _
  let M : ℝ := max (C / 2) (s.sup' hs fun k ↦ ‖h k‖)
  have hM_lt : M < C := max_lt (half_lt_self hC) ((Finset.sup'_lt_iff hs).mpr fun k _ ↦ hall k)
  refine (_root_.lp.norm_le_of_forall_le
    ((half_pos hC).le.trans (le_max_left _ _)) fun k ↦ ?_).trans_lt hM_lt
  rw [toInftyOfOne_apply]
  by_cases hk : k < N
  · exact (Finset.le_sup' (f := fun i ↦ ‖h i‖)
      (Finset.mem_insert_of_mem (Finset.mem_range.mpr hk))).trans (le_max_right _ _)
  · exact (hN k (not_lt.mp hk)).le.trans (le_max_left _ _)

end ToInftyOfOne

/-! ### Isometric dual decomposition `ℓ∞(ℕ, 𝕜)* ≃ₗᵢ[𝕜] ℓ¹(ℕ, 𝕜) ⊕₁ c₀(ℕ, 𝕜)^⊥` -/

section DualDecomp

variable (𝕜 : Type*) [RCLike 𝕜]

private lemma norm_mul_clm_le_one : ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : NNReal) : ℝ) := by
  simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜

/-- The canonical linear isometric embedding `ℓ¹(ℕ, 𝕜) →ₗᵢ[𝕜] ℓ∞(ℕ, 𝕜)*` sending `h` to the
series functional `x ↦ ∑' k, h k * x k`. -/
noncomputable def l1ToStrongDualInfty :
    lp (fun _ : ℕ ↦ 𝕜) 1 →ₗᵢ[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  let D := _root_.lp.dualPairing (𝕜 := 𝕜) 1 ∞
    (fun _ : ℕ ↦ ContinuousLinearMap.mul 𝕜 𝕜) (fun _ ↦ norm_mul_clm_le_one 𝕜)
  { D.toLinearMap with
    norm_map' := fun h ↦ by
      have hD : ‖D‖ ≤ 1 := by
        simpa only [NNReal.coe_one] using _root_.lp.norm_dualPairing (p := 1) (q := ∞)
          (fun _ : ℕ ↦ ContinuousLinearMap.mul 𝕜 𝕜) (fun _ ↦ norm_mul_clm_le_one 𝕜)
      refine le_antisymm ((D.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) hD)) ?_
      let J := (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)).toContinuousLinearMap
      have hcomp : (D h).comp J = ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ h := by
        ext f
        simp [D, J, _root_.lp.dualPairing_apply, ZeroAtInftyContinuousMap.dualEquiv_apply]
      calc ‖h‖ = ‖(D h).comp J‖ := by
            rw [hcomp, (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).norm_map]
        _ ≤ ‖D h‖ * ‖J‖ := (D h).opNorm_comp_le J
        _ ≤ ‖D h‖ := mul_le_of_le_one_right (norm_nonneg _)
            (LinearIsometry.norm_toContinuousLinearMap_le _) }

variable {𝕜}

theorem l1ToStrongDualInfty_def (h : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ⇑(l1ToStrongDualInfty 𝕜 h) = fun x : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ ∑' k, h k * x k := by rfl

@[simp, grind =]
theorem l1ToStrongDualInfty_apply (h : lp (fun _ : ℕ ↦ 𝕜) 1) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    l1ToStrongDualInfty 𝕜 h x = ∑' k, h k * x k := by rfl

@[simp]
theorem l1ToStrongDualInfty_single (n : ℕ) (c : 𝕜) :
    l1ToStrongDualInfty 𝕜 (_root_.lp.single 1 n c) =
      c • _root_.lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) ∞ n := by
  ext x; simp [l1ToStrongDualInfty_apply, _root_.lp.single_apply, Pi.single_apply]

/-- Evaluating `PaperLib.lp.l1ToStrongDualInfty 𝕜 h` on a coordinate vector `lp.single ∞ n c`
picks out `h n * c`. -/
theorem l1ToStrongDualInfty_apply_single (h : lp (fun _ : ℕ ↦ 𝕜) 1) (n : ℕ) (c : 𝕜) :
    l1ToStrongDualInfty 𝕜 h (_root_.lp.single ∞ n c) = h n * c := by
  simp [l1ToStrongDualInfty_apply, _root_.lp.single_apply, Pi.single_apply]

private lemma exists_norm_le_one_and_apply_eq_real
    (g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, ∃ y : lp (fun _ : ℕ ↦ 𝕜) ∞, ‖y‖ ≤ 1 ∧ ‖g‖ - δ ≤ r ∧ 0 ≤ r ∧ g y = (r : 𝕜) := by
  rcases (norm_nonneg g).eq_or_lt with hg0 | hg_pos
  · exact ⟨0, 0, by simp, by linarith, le_rfl, by simp⟩
  have hex : ∃ z : lp (fun _ : ℕ ↦ 𝕜) ∞, ‖z‖ ≤ 1 ∧ ‖g‖ - δ ≤ ‖g z‖ := by
    by_contra h; push Not at h
    have hle : ‖g‖ ≤ max (‖g‖ - δ) 0 := g.opNorm_le_bound (le_max_right _ _) fun w ↦ by
      by_cases hw : w = 0
      · simp [hw]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set z : lp (fun _ : ℕ ↦ 𝕜) ∞ := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
      have hz : ‖z‖ ≤ 1 := by simp [z, norm_smul, inv_mul_cancel₀ hw_pos.ne']
      have hgz : ‖w‖⁻¹ * ‖g w‖ ≤ max (‖g‖ - δ) 0 := by
        simpa [z, map_smul, norm_smul] using (h z hz).le.trans (le_max_left _ _)
      rwa [inv_mul_le_iff₀ hw_pos, mul_comm] at hgz
    rcases le_max_iff.mp hle with h1 | h2 <;> linarith
  obtain ⟨z, hz, hgz⟩ := hex
  set u : 𝕜 := conj (g z) / (‖g z‖ : 𝕜)
  have hu : ‖u‖ ≤ 1 := by simpa [u] using div_self_le_one ‖g z‖
  have hgu : g (u • z) = (‖g z‖ : 𝕜) := by
    rw [map_smul, smul_eq_mul]; dsimp only [u]; rw [div_mul_eq_mul_div, RCLike.conj_mul]
    rcases eq_or_ne (‖g z‖ : 𝕜) 0 with h0 | h0; · simp [h0]
    field_simp
  refine ⟨‖g z‖, u • z, ?_, hgz, norm_nonneg _, hgu⟩
  exact (norm_smul u z).trans_le ((mul_le_mul hu hz (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1))

/-- **Isometric `ℓ¹`-direct-sum norm identity on `ℓ∞(ℕ, 𝕜)*`**: for every `h ∈ ℓ¹(ℕ, 𝕜)` and every
singular functional `g ∈ c₀(ℕ, 𝕜)^⊥`, `‖PaperLib.lp.l1ToStrongDualInfty 𝕜 h + g‖ = ‖h‖ + ‖g‖`. -/
theorem norm_l1ToStrongDualInfty_add_c0Annihilator
    {h : lp (fun _ : ℕ ↦ 𝕜) 1} {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hg : g ∈ c0Annihilator 𝕜) :
    ‖l1ToStrongDualInfty 𝕜 h + g‖ = ‖h‖ + ‖g‖ := by
  refine le_antisymm ((norm_add_le _ _).trans_eq (by rw [(l1ToStrongDualInfty 𝕜).norm_map]))
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (_root_.lp.hasSum_norm_one h).tendsto_sum_nat.eventually
      (Ioi_mem_nhds (sub_lt_self ‖h‖ hε3))
  have hsum_gt : ‖h‖ - ε / 3 < ∑ k ∈ Finset.range N, ‖h k‖ := hN N le_rfl
  obtain ⟨hHead, hhHead_eq⟩ :
      ∃ hHead : lp (fun _ : ℕ ↦ 𝕜) 1,
        hHead = ∑ k ∈ Finset.range N, _root_.lp.single 1 k (h k) := ⟨_, rfl⟩
  obtain ⟨hTail, hhTail_eq⟩ : ∃ hTail : lp (fun _ : ℕ ↦ 𝕜) 1, hTail = h - hHead := ⟨_, rfl⟩
  have hHead_norm : ‖hHead‖ = ∑ k ∈ Finset.range N, ‖h k‖ := by
    rw [hhHead_eq]
    simpa using _root_.lp.norm_sum_single (p := 1) (by simp) (fun k ↦ h k) (Finset.range N)
  have hTail_norm : ‖hTail‖ < ε / 3 := by
    have hpt : (fun k : ℕ ↦ ‖hHead k‖ + ‖hTail k‖) = fun k ↦ ‖h k‖ := by
      ext k
      have h1 : hHead k = if k < N then h k else 0 := by
        change _root_.lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k hHead = _
        rw [hhHead_eq, map_sum]; simp [_root_.lp.single_apply, Pi.single_apply]
      have h2 : hTail k = h k - hHead k := by
        change _root_.lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k hTail = _
        rw [hhTail_eq, map_sub, _root_.lp.evalCLM_apply, _root_.lp.evalCLM_apply]
      rw [h2, h1]; split_ifs <;> simp
    have hadd := (_root_.lp.hasSum_norm_one hHead).add (_root_.lp.hasSum_norm_one hTail)
    rw [hpt] at hadd
    linarith [hadd.unique (_root_.lp.hasSum_norm_one h)]
  obtain ⟨r, y, hy_norm, hr_ge, hr_nn, hgy⟩ := exists_norm_le_one_and_apply_eq_real g hε3
  set u : ℕ → 𝕜 := fun k ↦ conj (h k) / (‖h k‖ : 𝕜)
  have hu_norm (k : ℕ) : ‖u k‖ ≤ 1 := by simpa [u] using div_self_le_one ‖h k‖
  have hhu (k : ℕ) : h k * u k = (‖h k‖ : 𝕜) := by
    dsimp only [u]; rw [mul_comm, div_mul_eq_mul_div, RCLike.conj_mul]
    rcases eq_or_ne (‖h k‖ : 𝕜) 0 with h0 | h0; · simp [h0]
    field_simp
  have hw_le (k : ℕ) : ‖if k < N then u k else y k‖ ≤ 1 := by
    split_ifs; exacts [hu_norm k, (_root_.lp.norm_apply_le_norm (by simp) y k).trans hy_norm]
  obtain ⟨x, hx_apply, hx_norm⟩ :
      ∃ x : lp (fun _ : ℕ ↦ 𝕜) ∞, (∀ k, x k = if k < N then u k else y k) ∧ ‖x‖ ≤ 1 :=
    ⟨⟨_, memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; exact hw_le k⟩⟩,
      fun _ ↦ rfl, _root_.lp.norm_le_of_forall_le zero_le_one hw_le⟩
  have hgx : g x = (r : 𝕜) := by
    rw [apply_eq_of_mem_c0Annihilator_of_eventually_eq hg (y := y) (N := N) fun k hk ↦ by
      rw [hx_apply k, ite_eq_right (not_lt.mpr hk)], hgy]
  have hHead_x : l1ToStrongDualInfty 𝕜 hHead x = ((∑ k ∈ Finset.range N, ‖h k‖ : ℝ) : 𝕜) := by
    rw [hhHead_eq, RCLike.ofReal_sum]
    simp only [map_sum, sum_apply, l1ToStrongDualInfty_single, smul_apply,
      _root_.lp.evalCLM_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hx_apply k, ite_eq_left (Finset.mem_range.mp hk), hhu k]
  have hTail_x : ‖l1ToStrongDualInfty 𝕜 hTail x‖ ≤ ‖hTail‖ :=
    ((l1ToStrongDualInfty 𝕜 hTail).le_opNorm x).trans <| by
      rw [(l1ToStrongDualInfty 𝕜).norm_map]; exact mul_le_of_le_one_right (norm_nonneg _) hx_norm
  set M : ℝ := (∑ k ∈ Finset.range N, ‖h k‖) + r
  have hsplit : (l1ToStrongDualInfty 𝕜 h + g) x = (M : 𝕜) + l1ToStrongDualInfty 𝕜 hTail x := by
    conv_lhs => rw [show h = hHead + hTail by rw [hhTail_eq, add_sub_cancel]]
    simp only [map_add, add_apply, hHead_x, hgx, M]; push_cast; abel
  have hM_norm : ‖(M : 𝕜)‖ = M := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      hr_nn)]
  have htri := norm_sub_le ((l1ToStrongDualInfty 𝕜 h + g) x) (l1ToStrongDualInfty 𝕜 hTail x)
  rw [show (l1ToStrongDualInfty 𝕜 h + g) x - l1ToStrongDualInfty 𝕜 hTail x = (M : 𝕜) by
    rw [hsplit, add_sub_cancel_right], hM_norm] at htri
  have hop : ‖(l1ToStrongDualInfty 𝕜 h + g) x‖ ≤ ‖l1ToStrongDualInfty 𝕜 h + g‖ :=
    ((l1ToStrongDualInfty 𝕜 h + g).le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx_norm)
  linarith

private noncomputable def coordPart (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    lp (fun _ : ℕ ↦ 𝕜) 1 :=
  (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm
    (f.comp (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)).toContinuousLinearMap)

private lemma sub_l1ToStrongDualInfty_coordPart_mem_c0Annihilator
    (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    f - l1ToStrongDualInfty 𝕜 (coordPart f) ∈ c0Annihilator 𝕜 := by
  rw [mem_c0Annihilator_iff]
  rintro x ⟨φ, rfl⟩
  simp only [sub_apply, l1ToStrongDualInfty_apply, LinearIsometry.coe_toLinearMap,
    ZeroAtInftyContinuousMap.toLpInfty_apply]
  have h1 := congrArg (fun Λ : StrongDual 𝕜 C₀(ℕ, 𝕜) ↦ Λ φ)
    ((ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).apply_symm_apply
      (f.comp (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)).toContinuousLinearMap))
  rw [ZeroAtInftyContinuousMap.dualEquiv_apply, ContinuousLinearMap.comp_apply] at h1
  exact sub_eq_zero.mpr h1.symm

variable (𝕜) in
/-- **Canonical `ℓ¹`-direct-sum decomposition of `ℓ∞(ℕ, 𝕜)*`**: every continuous linear functional
on `ℓ∞(ℕ, 𝕜)` decomposes uniquely and isometrically as an `ℓ¹(ℕ, 𝕜)` series functional plus a
singular functional in `c₀(ℕ, 𝕜)^⊥`, giving `StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) ≃ₗᵢ[𝕜]
WithLp 1 (lp (fun _ : ℕ ↦ 𝕜) 1 × PaperLib.lp.c0Annihilator 𝕜)`. -/
noncomputable def strongDualInftyDecomp :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) ≃ₗᵢ[𝕜]
      WithLp 1 (lp (fun _ : ℕ ↦ 𝕜) 1 × c0Annihilator 𝕜) :=
  let F : WithLp 1 (lp (fun _ : ℕ ↦ 𝕜) 1 × c0Annihilator 𝕜) →ₗ[𝕜]
      StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    { toFun := fun p ↦ l1ToStrongDualInfty 𝕜 p.fst + (p.snd : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
      map_add' := fun p q ↦ by
        change l1ToStrongDualInfty 𝕜 (p.fst + q.fst) +
          ((p.snd : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) +
            (q.snd : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))) = _
        rw [map_add]; abel
      map_smul' := fun c p ↦ by
        change l1ToStrongDualInfty 𝕜 (c • p.fst) +
          c • (p.snd : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) = _
        rw [map_smul, RingHom.id_apply, smul_add] }
  (LinearIsometryEquiv.ofSurjective
    { F with
      norm_map' := fun p ↦ by
        change ‖l1ToStrongDualInfty 𝕜 p.fst + (p.snd : StrongDual 𝕜 _)‖ = ‖p‖
        rw [norm_l1ToStrongDualInfty_add_c0Annihilator p.snd.2, WithLp.prod_norm_eq_of_L1]; rfl }
    fun f ↦ ⟨WithLp.toLp 1 (coordPart f,
        ⟨f - l1ToStrongDualInfty 𝕜 (coordPart f),
          sub_l1ToStrongDualInfty_coordPart_mem_c0Annihilator f⟩), by
      change l1ToStrongDualInfty 𝕜 (coordPart f) + (f - l1ToStrongDualInfty 𝕜 (coordPart f)) = f
      abel⟩).symm

@[simp, grind =]
theorem strongDualInftyDecomp_symm_apply
    (p : WithLp 1 (lp (fun _ : ℕ ↦ 𝕜) 1 × c0Annihilator 𝕜)) :
    (strongDualInftyDecomp 𝕜).symm p =
      l1ToStrongDualInfty 𝕜 p.fst + (p.snd : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) := by rfl

/-- Reconstructing `f` from its `ℓ¹` and `c₀^⊥` components under
`PaperLib.lp.strongDualInftyDecomp`. -/
theorem l1ToStrongDualInfty_fst_add_snd_strongDualInftyDecomp
    (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    l1ToStrongDualInfty 𝕜 (strongDualInftyDecomp 𝕜 f).fst +
        ((strongDualInftyDecomp 𝕜 f).snd : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) = f :=
  (strongDualInftyDecomp 𝕜).symm_apply_apply f

@[simp, grind =]
theorem strongDualInftyDecomp_fst_apply (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) (n : ℕ) :
    (strongDualInftyDecomp 𝕜 f).fst n = f (_root_.lp.single ∞ n 1) := by
  conv_rhs => rw [← l1ToStrongDualInfty_fst_add_snd_strongDualInftyDecomp f]
  rw [add_apply, l1ToStrongDualInfty_apply_single, mul_one,
    mem_c0Annihilator_iff.mp (strongDualInftyDecomp 𝕜 f).snd.2 _ (single_mem_c0Submodule n 1),
    add_zero]

@[simp, grind =]
theorem strongDualInftyDecomp_snd_coe (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    ((strongDualInftyDecomp 𝕜 f).snd : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) =
      f - l1ToStrongDualInfty 𝕜 (strongDualInftyDecomp 𝕜 f).fst :=
  eq_sub_of_add_eq' (l1ToStrongDualInfty_fst_add_snd_strongDualInftyDecomp f)

@[simp]
theorem strongDualInftyDecomp_l1ToStrongDualInfty (h : lp (fun _ : ℕ ↦ 𝕜) 1) :
    strongDualInftyDecomp 𝕜 (l1ToStrongDualInfty 𝕜 h) = WithLp.toLp 1 (h, 0) :=
  (strongDualInftyDecomp 𝕜).symm.injective (by simp)

@[simp]
theorem strongDualInftyDecomp_coe_c0Annihilator (g : c0Annihilator 𝕜) :
    strongDualInftyDecomp 𝕜 (g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) = WithLp.toLp 1 (0, g) :=
  (strongDualInftyDecomp 𝕜).symm.injective (by simp)

/-- Every continuous linear functional on `ℓ∞(ℕ, 𝕜)` admits a unique decomposition as `h + g` with
`h ∈ ℓ¹(ℕ, 𝕜)` and `g ∈ c₀(ℕ, 𝕜)^⊥`. -/
theorem existsUnique_l1_add_c0Annihilator (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    ∃! p : lp (fun _ : ℕ ↦ 𝕜) 1 × c0Annihilator 𝕜,
      l1ToStrongDualInfty 𝕜 p.1 + (p.2 : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) = f :=
  ((strongDualInftyDecomp 𝕜).symm.bijective.comp (WithLp.equiv 1 _).symm.bijective).existsUnique f

end DualDecomp

/-! ### Norm attainment on `c₀(ℕ, 𝕜)^⊥` and quotient dual `(ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜))* ≃ₗᵢ c₀(ℕ, 𝕜)^⊥` -/

section SingularNormAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def radialClipScalar (z : 𝕜) : 𝕜 :=
  if ‖z‖ ≤ 1 then z else ((‖z‖⁻¹ : ℝ) : 𝕜) * z

private lemma norm_radialClipScalar_le (z : 𝕜) : ‖radialClipScalar z‖ ≤ 1 := by
  dsimp only [radialClipScalar]; split_ifs with hz; · exact hz
  have hz_pos : 0 < ‖z‖ := zero_le_one.trans_lt (not_le.mp hz)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz_pos.ne']

private lemma norm_sub_radialClipScalar (z : 𝕜) : ‖z - radialClipScalar z‖ = max (‖z‖ - 1) 0 := by
  dsimp only [radialClipScalar]; split_ifs with hz
  · rw [sub_self, _root_.norm_zero, max_eq_right (sub_nonpos.mpr hz)]
  · have hz1 : 1 < ‖z‖ := not_le.mp hz
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
    have h1 : z - ((‖z‖⁻¹ : ℝ) : 𝕜) * z = (((1 - ‖z‖⁻¹ : ℝ) : 𝕜)) * z := by push_cast; ring
    rw [h1, norm_mul, RCLike.norm_ofReal, abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hz1)),
      sub_mul, one_mul, inv_mul_cancel₀ hz_pos.ne', max_eq_left (sub_nonneg.mpr hz1.le)]

private lemma exists_norm_le_one_and_sub_mem_c0Submodule_of_limsup_le_one
    {y : lp (fun _ : ℕ ↦ 𝕜) ∞} (hy : limsup (fun j : ℕ ↦ ‖y j‖) atTop ≤ 1) :
    ∃ x : lp (fun _ : ℕ ↦ 𝕜) ∞, ‖x‖ ≤ 1 ∧ y - x ∈ c0Submodule 𝕜 := by
  obtain ⟨x, hx_apply, hx_norm⟩ :
      ∃ x : lp (fun _ : ℕ ↦ 𝕜) ∞, (∀ j, x j = radialClipScalar (y j)) ∧ ‖x‖ ≤ 1 :=
    ⟨⟨_, memℓp_infty ⟨1, by rintro _ ⟨j, rfl⟩; exact norm_radialClipScalar_le (y j)⟩⟩,
      fun _ ↦ rfl,
      _root_.lp.norm_le_of_forall_le zero_le_one fun j ↦ norm_radialClipScalar_le (y j)⟩
  have hdiff_norm (j : ℕ) : ‖(y - x) j‖ = max (‖y j‖ - 1) 0 := by
    have hsub : (y - x) j = y j - radialClipScalar (y j) := by
      change _root_.lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) ∞ j (y - x) = _
      rw [map_sub, _root_.lp.evalCLM_apply, _root_.lp.evalCLM_apply, hx_apply j]
    rw [hsub, norm_sub_radialClipScalar]
  refine ⟨x, hx_norm, ?_⟩
  rw [mem_c0Submodule_iff, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_lt_of_limsup_lt (hy.trans_lt (lt_add_of_pos_right 1 hε))
    (isBoundedUnder_norm_atTop y)] with j hj
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _), hdiff_norm j]
  exact max_lt (by linarith) hε

/-- **Limsup characterization of norm attainment on `c₀(ℕ, 𝕜)^⊥`**: a norm-one singular functional
`g ∈ c₀(ℕ, 𝕜)^⊥` attains its norm on the closed unit ball of `ℓ∞(ℕ, 𝕜)` if and only if there exists
`y ∈ ℓ∞(ℕ, 𝕜)` with `g y = 1` and `limsup_{j → ∞} ‖y j‖ = 1`. -/
theorem isNormAttaining_iff_exists_limsup_eq_one
    {g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hg : g ∈ c0Annihilator 𝕜) (hg1 : ‖g‖ = 1) :
    IsNormAttaining g ↔
      ∃ y : lp (fun _ : ℕ ↦ 𝕜) ∞, g y = 1 ∧ limsup (fun j : ℕ ↦ ‖y j‖) atTop = 1 := by
  constructor
  · intro hna
    obtain ⟨x, hx_le, hgx⟩ := (isNormAttaining_iff g).mp hna
    rw [hg1] at hgx
    set u : 𝕜 := conj (g x)
    have hu_norm : ‖u‖ = 1 := by simp [u, hgx]
    let y : lp (fun _ : ℕ ↦ 𝕜) ∞ := u • x
    have hgy : g y = 1 := by simp only [y, u, map_smul, smul_eq_mul, RCLike.conj_mul, hgx]; norm_num
    have hy_le : limsup (fun j : ℕ ↦ ‖y j‖) atTop ≤ 1 :=
      limsup_le_of_le (isCoboundedUnder_norm_atTop y) <| Eventually.of_forall fun j ↦
        (_root_.lp.norm_apply_le_norm (by simp) y j).trans <| by
          rw [norm_smul, hu_norm, one_mul]; exact hx_le
    have hy_ge : 1 ≤ limsup (fun j : ℕ ↦ ‖y j‖) atTop := by
      simpa [hgy, hg1] using norm_apply_le_mul_limsup_of_mem_c0Annihilator hg y
    exact ⟨y, hgy, le_antisymm hy_le hy_ge⟩
  · rintro ⟨y, hgy, hlim⟩
    obtain ⟨x, hx_le, hyx⟩ := exists_norm_le_one_and_sub_mem_c0Submodule_of_limsup_le_one hlim.le
    have h0 : g (y - x) = 0 := mem_c0Annihilator_iff.mp hg (y - x) hyx
    rw [map_sub, sub_eq_zero] at h0
    exact (isNormAttaining_iff g).mpr ⟨x, hx_le, by simp [← h0, hgy, hg1]⟩

variable (𝕜) in
/-- Pullback along the quotient map `(PaperLib.lp.c0Submodule 𝕜).mkQL` identifies the continuous
dual of `ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜)` linearly and isometrically with `c₀(ℕ, 𝕜)^⊥`. -/
noncomputable def quotientC0DualEquiv :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞ ⧸ c0Submodule 𝕜) ≃ₗᵢ[𝕜] c0Annihilator 𝕜 where
  toFun φ := ⟨φ.comp (c0Submodule 𝕜).mkQL, fun x hx ↦ by
    rw [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]⟩
  invFun g := (c0Submodule 𝕜).liftQL (g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) fun x hx ↦ g.2 x hx
  left_inv φ := by ext q; obtain ⟨x, rfl⟩ := (c0Submodule 𝕜).mkQ_surjective q; rfl
  right_inv g := by ext x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' φ := (c0Submodule 𝕜).norm_comp_mkQL φ

@[simp, grind =]
theorem quotientC0DualEquiv_coe
    (φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞ ⧸ c0Submodule 𝕜)) :
    ((quotientC0DualEquiv 𝕜 φ : c0Annihilator 𝕜) : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) =
      φ.comp (c0Submodule 𝕜).mkQL := by rfl

@[simp, grind =]
theorem quotientC0DualEquiv_symm_mk (g : c0Annihilator 𝕜) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    (quotientC0DualEquiv 𝕜).symm g (Submodule.Quotient.mk x) =
      (g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) x := by rfl

/-- Evaluating `(PaperLib.lp.quotientC0DualEquiv 𝕜).symm g` on
`(PaperLib.lp.c0Submodule 𝕜).mkQL x`. -/
theorem quotientC0DualEquiv_symm_mkQL (g : c0Annihilator 𝕜) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    (quotientC0DualEquiv 𝕜).symm g ((c0Submodule 𝕜).mkQL x) =
      (g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) x := by rfl

/-- Precomposing a functional on `ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜)` with the quotient map
`(PaperLib.lp.c0Submodule 𝕜).mkQL` preserves and reflects norm attainment. -/
@[simp, grind =]
theorem isNormAttaining_comp_mkQ_c0Submodule_iff
    (φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞ ⧸ c0Submodule 𝕜)) :
    IsNormAttaining (φ.comp (c0Submodule 𝕜).mkQL) ↔ IsNormAttaining φ := by
  constructor
  · intro hcomp
    obtain ⟨x, hx_le, hval⟩ := (isNormAttaining_iff (φ.comp (c0Submodule 𝕜).mkQL)).mp hcomp
    rw [(c0Submodule 𝕜).norm_comp_mkQL φ] at hval
    exact (isNormAttaining_iff φ).mpr
      ⟨(c0Submodule 𝕜).mkQL x, (Submodule.Quotient.norm_mk_le (c0Submodule 𝕜) x).trans hx_le, hval⟩
  · intro hφ
    obtain ⟨q, hq_le, hval⟩ := (isNormAttaining_iff φ).mp hφ
    obtain ⟨y, rfl⟩ := (c0Submodule 𝕜).mkQ_surjective q
    have hlim : limsup (fun j : ℕ ↦ ‖y j‖) atTop ≤ 1 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨w, hw_mk, hw_norm⟩ := Submodule.Quotient.norm_mk_lt
        (Submodule.Quotient.mk y : lp (fun _ : ℕ ↦ 𝕜) ∞ ⧸ c0Submodule 𝕜) (half_pos hε)
      have hyw_t : Tendsto (fun j : ℕ ↦ ‖(y - w) j‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (mem_c0Submodule_iff.mp ((Submodule.Quotient.eq (c0Submodule 𝕜)).mp hw_mk.symm))
      refine limsup_le_of_le (isCoboundedUnder_norm_atTop y) ?_
      filter_upwards [hyw_t.eventually (Iio_mem_nhds (half_pos hε))] with j hj
      have hj' : ‖y j - w j‖ < ε / 2 := by
        simpa [congr_fun (_root_.lp.coeFn_sub y w) j] using hj
      have hwj : ‖w j‖ ≤ ‖w‖ := _root_.lp.norm_apply_le_norm (by simp) w j
      have htri : ‖y j‖ ≤ ‖w j‖ + ‖y j - w j‖ := by
        simpa [add_comm] using norm_add_le (y j - w j) (w j)
      have hq_le' : ‖(Submodule.Quotient.mk y : lp (fun _ : ℕ ↦ 𝕜) ∞ ⧸ c0Submodule 𝕜)‖ ≤ 1 := hq_le
      linarith
    obtain ⟨x, hx_le, hyx⟩ := exists_norm_le_one_and_sub_mem_c0Submodule_of_limsup_le_one hlim
    have hmk_eq : (c0Submodule 𝕜).mkQL x = (c0Submodule 𝕜).mkQ y :=
      ((Submodule.Quotient.eq (c0Submodule 𝕜)).mpr hyx).symm
    refine (isNormAttaining_iff (φ.comp (c0Submodule 𝕜).mkQL)).mpr ⟨x, hx_le, ?_⟩
    rw [ContinuousLinearMap.comp_apply, hmk_eq, (c0Submodule 𝕜).norm_comp_mkQL φ, hval]

/-- If `φ ∈ (ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜))*` does not attain its norm, then its pullback to `ℓ∞(ℕ, 𝕜)*`
does not attain its norm. -/
theorem not_isNormAttaining_comp_mkQ_c0Submodule_of_not_isNormAttaining
    {φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞ ⧸ c0Submodule 𝕜)} (hφ : ¬ IsNormAttaining φ) :
    ¬ IsNormAttaining (φ.comp (c0Submodule 𝕜).mkQL) :=
  mt (isNormAttaining_comp_mkQ_c0Submodule_iff φ).mp hφ

end SingularNormAttainment

/-! ### Ultrafilter construction of norm-attaining and non-norm-attaining singular functionals -/

section UltrafilterWitnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma exists_ultrafilter_functional
    (u : lp (fun _ : ℕ ↦ 𝕜) ∞ → ℕ → 𝕜)
    (hu_add : ∀ x y m, u (x + y) m = u x m + u y m)
    (hu_smul : ∀ (c : 𝕜) x m, u (c • x) m = c * u x m)
    (hu_bound : ∀ x m, ‖u x m‖ ≤ ‖x‖)
    (hu_c0 : ∀ x ∈ c0Submodule 𝕜, Tendsto (u x) (Filter.hyperfilter ℕ) (𝓝 0)) :
    ∃ φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      φ ∈ c0Annihilator 𝕜 ∧ ‖φ‖ ≤ 1 ∧
        ∀ x, Tendsto (u x) (Filter.hyperfilter ℕ) (𝓝 (φ x)) := by
  have hlim (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
      ∃ c ∈ closedBall (0 : 𝕜) ‖x‖, Tendsto (u x) (Filter.hyperfilter ℕ) (𝓝 c) :=
    (isCompact_closedBall (0 : 𝕜) ‖x‖).ultrafilter_le_nhds ((Filter.hyperfilter ℕ).map (u x)) <|
      Filter.le_principal_iff.mpr <| Filter.mem_map.mpr <| Eventually.of_forall fun m ↦
        mem_closedBall_zero_iff.mpr (hu_bound x m)
  let φFun : lp (fun _ : ℕ ↦ 𝕜) ∞ → 𝕜 := fun x ↦ (hlim x).choose
  have hφ_t (x : lp (fun _ : ℕ ↦ 𝕜) ∞) : Tendsto (u x) (Filter.hyperfilter ℕ) (𝓝 (φFun x)) :=
    (hlim x).choose_spec.2
  let φLin : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗ[𝕜] 𝕜 :=
    { toFun := φFun
      map_add' := fun x y ↦ tendsto_nhds_unique (hφ_t (x + y))
        (by simpa only [← hu_add] using (hφ_t x).add (hφ_t y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hφ_t (c • x))
        (by simpa only [← hu_smul, RingHom.id_apply, smul_eq_mul] using (hφ_t x).const_mul c) }
  let φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := φLin.mkContinuous 1 fun x ↦ by
    simpa [φLin, φFun] using mem_closedBall_zero_iff.mp (hlim x).choose_spec.1
  exact ⟨φ, mem_c0Annihilator_iff.mpr fun x hx ↦ tendsto_nhds_unique (hφ_t x) (hu_c0 x hx),
    φLin.mkContinuous_norm_le zero_le_one _, hφ_t⟩

private lemma exists_row_ultrafilter_family :
    ∃ φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      (∀ k, φ k ∈ c0Annihilator 𝕜) ∧ (∀ k, ‖φ k‖ ≤ 1) ∧
        ∀ k x, Tendsto (fun m ↦ x (Nat.pair k m)) (Filter.hyperfilter ℕ) (𝓝 (φ k x)) := by
  have hex (k : ℕ) := exists_ultrafilter_functional (𝕜 := 𝕜) (fun x m ↦ x (Nat.pair k m))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun x m ↦ _root_.lp.norm_apply_le_norm (by simp) x (Nat.pair k m))
    (fun x hx ↦ ((mem_c0Submodule_iff.mp hx).comp
      (tendsto_atTop_mono (Nat.right_le_pair k) tendsto_id)).mono_left Nat.hyperfilter_le_atTop)
  choose φ hmem hnorm ht using hex
  exact ⟨φ, hmem, hnorm, ht⟩

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) := by
  simp_rw [pow_succ]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (2⁻¹ : ℝ)

private lemma tsum_half_pow_succ : (∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1)) = 1 := by
  rw [show (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) = fun k ↦ (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ k by ext k; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma tsum_half_pow_succ_rclike :
    (∑' k : ℕ, (((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜)) = 1 := by
  have h := ((RCLike.ofRealCLM (K := 𝕜)).hasSum summable_half_pow_succ.hasSum).tsum_eq
  change (∑' k : ℕ, (((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜)) =
    ((∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) at h
  rw [h, tsum_half_pow_succ, RCLike.ofReal_one]

private lemma sum_range_half_pow_succ (N : ℕ) :
    (∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1)) = 1 - (2⁻¹ : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private lemma weighted_apply_norm_le
    {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφ : ∀ k, ‖φ k‖ ≤ 1)
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (k : ℕ) :
    ‖(((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) * φ k x‖ ≤ (2⁻¹ : ℝ) ^ (k + 1) * ‖x‖ := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (((φ k).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hφ k))) (by positivity)

private lemma summable_weighted_apply
    {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφ : ∀ k, ‖φ k‖ ≤ 1)
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    Summable (fun k : ℕ ↦ (((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) * φ k x) :=
  Summable.of_norm_bounded (summable_half_pow_succ.mul_right ‖x‖) (weighted_apply_norm_le hφ x)

private noncomputable def mkSingularSeries
    {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφ : ∀ k, ‖φ k‖ ≤ 1) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' k : ℕ, (((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) * φ k x
      map_add' := fun x y ↦ by
        simp_rw [map_add, mul_add]
        exact (summable_weighted_apply hφ x).tsum_add (summable_weighted_apply hφ y)
      map_smul' := fun c x ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [show (fun k : ℕ ↦ (((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) * (c * φ k x)) =
          fun k ↦ c * ((((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) * φ k x) by ext k; ring, tsum_mul_left] } 1
    fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hsn := (summable_half_pow_succ.mul_right ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (weighted_apply_norm_le hφ x)
      exact (norm_tsum_le_tsum_norm hsn).trans <|
        (hsn.tsum_le_tsum (weighted_apply_norm_le hφ x)
          (summable_half_pow_succ.mul_right ‖x‖)).trans_eq
          (by rw [tsum_mul_right, tsum_half_pow_succ, one_mul])

private lemma mkSingularSeries_apply
    {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφ : ∀ k, ‖φ k‖ ≤ 1)
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    mkSingularSeries hφ x = ∑' k : ℕ, (((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) * φ k x := rfl

private lemma norm_mkSingularSeries_le
    {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφ : ∀ k, ‖φ k‖ ≤ 1) :
    ‖mkSingularSeries hφ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma mkSingularSeries_mem_c0Annihilator
    {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφ_mem : ∀ k, φ k ∈ c0Annihilator 𝕜) (hφ : ∀ k, ‖φ k‖ ≤ 1) :
    mkSingularSeries hφ ∈ c0Annihilator 𝕜 :=
  mem_c0Annihilator_iff.mpr fun x hx ↦ by
    rw [mkSingularSeries_apply]; simp [fun k ↦ mem_c0Annihilator_iff.mp (hφ_mem k) x hx]

private lemma norm_ge_one_of_row_and_limit
    {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφ : ∀ k, ‖φ k‖ ≤ 1)
    (hφ_t : ∀ k x, Tendsto (fun m ↦ x (Nat.pair k m)) (Filter.hyperfilter ℕ) (𝓝 (φ k x)))
    {φInf : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφInf_t : ∀ x, Tendsto (fun k ↦ φ k x) (Filter.hyperfilter ℕ) (𝓝 (φInf x))) :
    1 ≤ ‖(((2⁻¹ : ℝ) : 𝕜) • (mkSingularSeries hφ - φInf))‖ := by
  set g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := ((2⁻¹ : ℝ) : 𝕜) • (mkSingularSeries hφ - φInf)
  have hbound (N : ℕ) : 1 - (2⁻¹ : ℝ) ^ N ≤ ‖g‖ := by
    have hxNFun (n : ℕ) : ‖if (Nat.unpair n).1 < N then (1 : 𝕜) else -1‖ ≤ 1 := by
      split_ifs <;> simp
    obtain ⟨xN, hxN_apply, hxN_le⟩ :
        ∃ xN : lp (fun _ : ℕ ↦ 𝕜) ∞,
          (∀ n, xN n = if (Nat.unpair n).1 < N then (1 : 𝕜) else -1) ∧ ‖xN‖ ≤ 1 :=
      ⟨⟨_, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact hxNFun n⟩⟩,
        fun _ ↦ rfl, _root_.lp.norm_le_of_forall_le zero_le_one hxNFun⟩
    have hrow (k : ℕ) : φ k xN = if k < N then (1 : 𝕜) else -1 := by
      have ht := hφ_t k xN
      rw [show (fun m : ℕ ↦ xN (Nat.pair k m)) = fun _ ↦ if k < N then (1 : 𝕜) else -1 by
        ext m; simp [hxN_apply]] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hlim_val : φInf xN = -1 := tendsto_nhds_unique (hφInf_t xN) <|
      tendsto_const_nhds.congr' <| Nat.hyperfilter_le_atTop <|
        (eventually_ge_atTop N).mono fun k hk ↦ by simp [hrow k, not_lt.mpr hk]
    have hser_val : mkSingularSeries hφ xN = ((1 - 2 * (2⁻¹ : ℝ) ^ N : ℝ) : 𝕜) := by
      rw [mkSingularSeries_apply]
      have hterm (k : ℕ) : (((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) * φ k xN =
          -(((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) +
            if k < N then ((2 * (2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) else 0 := by
        rw [hrow k]; split_ifs <;> push_cast <;> ring
      simp_rw [hterm]
      have hs1 : Summable (fun k : ℕ ↦ -(((2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜)) :=
        ((RCLike.ofRealCLM (K := 𝕜)).summable summable_half_pow_succ).neg
      have hs2 : Summable (fun k : ℕ ↦
          if k < N then ((2 * (2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦
          ite_eq_right (Finset.mem_range.not.mp hk)
      rw [hs1.tsum_add hs2, tsum_neg, tsum_half_pow_succ_rclike,
        tsum_eq_sum (s := Finset.range N) fun k hk ↦ ite_eq_right (Finset.mem_range.not.mp hk)]
      have hfin : (∑ k ∈ Finset.range N,
          if k < N then ((2 * (2⁻¹ : ℝ) ^ (k + 1) : ℝ) : 𝕜) else 0) =
          ((2 * (1 - (2⁻¹ : ℝ) ^ N) : ℝ) : 𝕜) := by
        rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk),
          ← RCLike.ofReal_sum, ← Finset.mul_sum, sum_range_half_pow_succ]
      rw [hfin]; push_cast; ring
    have hg_val : g xN = ((1 - (2⁻¹ : ℝ) ^ N : ℝ) : 𝕜) := by
      simp only [g, smul_apply, sub_apply, hser_val, hlim_val, smul_eq_mul]; push_cast; ring
    have hnn : 0 ≤ 1 - (2⁻¹ : ℝ) ^ N :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    calc 1 - (2⁻¹ : ℝ) ^ N = ‖g xN‖ := by rw [hg_val, RCLike.norm_ofReal, abs_of_nonneg hnn]
      _ ≤ ‖g‖ * ‖xN‖ := g.le_opNorm xN
      _ ≤ ‖g‖ := mul_le_of_le_one_right (norm_nonneg g) hxN_le
  have hten : Tendsto (fun N : ℕ ↦ 1 - (2⁻¹ : ℝ) ^ N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
  exact le_of_tendsto_of_tendsto' hten tendsto_const_nhds hbound

private lemma not_apply_eq_one_of_norm_le_one
    {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφ : ∀ k, ‖φ k‖ ≤ 1)
    {φInf : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hφInf_norm : ‖φInf‖ ≤ 1)
    (hφInf_t : ∀ x, Tendsto (fun k ↦ φ k x) (Filter.hyperfilter ℕ) (𝓝 (φInf x)))
    {x : lp (fun _ : ℕ ↦ 𝕜) ∞} (hx_le : ‖x‖ ≤ 1) :
    (((2⁻¹ : ℝ) : 𝕜) • (mkSingularSeries hφ - φInf)) x ≠ 1 := by
  intro hgx
  have hrow_re_le (k : ℕ) : RCLike.re (φ k x) ≤ 1 :=
    (RCLike.re_le_norm _).trans <| ((φ k).le_opNorm x).trans <|
      (mul_le_mul (hφ k) hx_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hlim_re_ge : -1 ≤ RCLike.re (φInf x) := by
    have hnorm : ‖φInf x‖ ≤ 1 := (φInf.le_opNorm x).trans <|
      (mul_le_mul hφInf_norm hx_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith [(RCLike.abs_re_le_norm (φInf x)).trans hnorm, neg_abs_le (RCLike.re (φInf x))]
  have hsum_prod := summable_weighted_apply hφ x
  have hser_re : RCLike.re (mkSingularSeries hφ x) =
      ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * RCLike.re (φ k x) := by
    rw [mkSingularSeries_apply]
    simpa only [Function.comp_def, RCLike.reCLM_apply, RCLike.re_ofReal_mul] using
      (hsum_prod.hasSum.mapL RCLike.reCLM).tsum_eq.symm
  have hsum_re : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * RCLike.re (φ k x)) := by
    simpa only [Function.comp_def, RCLike.reCLM_apply, RCLike.re_ofReal_mul] using
      RCLike.reCLM.summable hsum_prod
  have hser_re_le : RCLike.re (mkSingularSeries hφ x) ≤ 1 := by
    rw [hser_re, ← tsum_half_pow_succ]
    exact hsum_re.tsum_le_tsum
      (fun k ↦ mul_le_of_le_one_right (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) _) (hrow_re_le k))
      summable_half_pow_succ
  have hre_eq : (2⁻¹ : ℝ) * (RCLike.re (mkSingularSeries hφ x) - RCLike.re (φInf x)) = 1 := by
    simpa only [smul_apply, sub_apply, smul_eq_mul, RCLike.re_ofReal_mul, map_sub,
      RCLike.one_re] using congrArg RCLike.re hgx
  have hlim_re_eq : RCLike.re (φInf x) = -1 := by linarith
  have hser_re_eq : RCLike.re (mkSingularSeries hφ x) = 1 := by linarith
  have hall_one (k : ℕ) : RCLike.re (φ k x) = 1 := by
    by_contra hne
    have hpos_k : 0 < (2⁻¹ : ℝ) ^ (k + 1) * (1 - RCLike.re (φ k x)) :=
      mul_pos (by positivity) (sub_pos.mpr (lt_of_le_of_ne (hrow_re_le k) hne))
    have heq_fn : (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + 1) * (1 - RCLike.re (φ j x))) =
        fun j ↦ (2⁻¹ : ℝ) ^ (j + 1) - (2⁻¹ : ℝ) ^ (j + 1) * RCLike.re (φ j x) := by ext j; ring
    have hs_diff : Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + 1) * (1 - RCLike.re (φ j x))) :=
      heq_fn ▸ (summable_half_pow_succ.sub hsum_re)
    have htsum_zero : (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * (1 - RCLike.re (φ j x))) = 0 := by
      rw [heq_fn, summable_half_pow_succ.tsum_sub hsum_re, tsum_half_pow_succ, ← hser_re,
        hser_re_eq, sub_self]
    linarith [hs_diff.le_tsum k fun j _ ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr (hrow_re_le j))]
  have ht_re : Tendsto (fun k ↦ RCLike.re (φ k x)) (Filter.hyperfilter ℕ)
      (𝓝 (RCLike.re (φInf x))) :=
    (RCLike.reCLM.continuous.tendsto _).comp (hφInf_t x)
  rw [show (fun k : ℕ ↦ RCLike.re (φ k x)) = fun _ ↦ 1 from funext hall_one] at ht_re
  linarith [tendsto_nhds_unique ht_re tendsto_const_nhds]

variable (𝕜)

/-- **Positive witness on `c₀(ℕ, 𝕜)^⊥`**: there exists a norm-one singular functional in
`c₀(ℕ, 𝕜)^⊥` that attains its norm on the closed unit ball of `ℓ∞(ℕ, 𝕜)`. -/
theorem exists_mem_c0Annihilator_norm_one_isNormAttaining :
    ∃ g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      g ∈ c0Annihilator 𝕜 ∧ ‖g‖ = 1 ∧ IsNormAttaining g := by
  obtain ⟨φ, hφ_mem, hφ_norm, hφ_t⟩ := exists_row_ultrafilter_family (𝕜 := 𝕜)
  obtain ⟨oneSeq, hone_apply, hone_le⟩ :
      ∃ oneSeq : lp (fun _ : ℕ ↦ 𝕜) ∞, (∀ n, oneSeq n = 1) ∧ ‖oneSeq‖ ≤ 1 :=
    ⟨⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩,
      fun _ ↦ rfl, _root_.lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp⟩
  have hval : φ 0 oneSeq = 1 := by
    have ht := hφ_t 0 oneSeq; simp_rw [hone_apply] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hge : 1 ≤ ‖φ 0‖ := by
    have h := (φ 0).le_opNorm oneSeq; rw [hval, norm_one] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hone_le)
  have hnorm : ‖φ 0‖ = 1 := le_antisymm (hφ_norm 0) hge
  exact ⟨φ 0, hφ_mem 0, hnorm,
    (isNormAttaining_iff (φ 0)).mpr ⟨oneSeq, hone_le, by simp [hval, hnorm]⟩⟩

/-- **Negative witness on `c₀(ℕ, 𝕜)^⊥`**: there exists a norm-one singular functional in
`c₀(ℕ, 𝕜)^⊥` that does not attain its norm on the closed unit ball of `ℓ∞(ℕ, 𝕜)`. -/
theorem exists_mem_c0Annihilator_norm_one_not_isNormAttaining :
    ∃ g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      g ∈ c0Annihilator 𝕜 ∧ ‖g‖ = 1 ∧ ¬ IsNormAttaining g := by
  obtain ⟨φ, hφ_mem, hφ_norm, hφ_t⟩ := exists_row_ultrafilter_family (𝕜 := 𝕜)
  obtain ⟨φInf, hφInf_mem, hφInf_norm, hφInf_t⟩ := exists_ultrafilter_functional (𝕜 := 𝕜)
    (fun x k ↦ φ k x) (fun x y k ↦ map_add (φ k) x y) (fun c x k ↦ by simp)
    (fun x k ↦ ((φ k).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hφ_norm k)))
    (fun x hx ↦ by
      rw [show (fun k : ℕ ↦ φ k x) = fun _ ↦ 0 from
        funext fun k ↦ mem_c0Annihilator_iff.mp (hφ_mem k) x hx]
      exact tendsto_const_nhds)
  let g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    ((2⁻¹ : ℝ) : 𝕜) • (mkSingularSeries hφ_norm - φInf)
  have hg_mem : g ∈ c0Annihilator 𝕜 :=
    (c0Annihilator 𝕜).smul_mem _
      ((c0Annihilator 𝕜).sub_mem (mkSingularSeries_mem_c0Annihilator hφ_mem hφ_norm) hφInf_mem)
  have hg_le : ‖g‖ ≤ 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by norm_num)]
    linarith [norm_sub_le (mkSingularSeries hφ_norm) φInf, norm_mkSingularSeries_le hφ_norm]
  have hg_norm : ‖g‖ = 1 :=
    le_antisymm hg_le (norm_ge_one_of_row_and_limit hφ_norm hφ_t hφInf_t)
  refine ⟨g, hg_mem, hg_norm, fun hna ↦ ?_⟩
  obtain ⟨y, hgy, hlim_y⟩ := (isNormAttaining_iff_exists_limsup_eq_one hg_mem hg_norm).mp hna
  obtain ⟨x, hx_le, hyx⟩ := exists_norm_le_one_and_sub_mem_c0Submodule_of_limsup_le_one hlim_y.le
  have h0 := mem_c0Annihilator_iff.mp hg_mem (y - x) hyx
  rw [map_sub, sub_eq_zero] at h0
  exact not_apply_eq_one_of_norm_le_one hφ_norm hφInf_norm hφInf_t hx_le (h0.symm.trans hgy)

/-- There exists a norm-one continuous linear functional on the quotient Banach space
`ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜)` that does not attain its norm. -/
theorem exists_quotientC0_norm_one_not_isNormAttaining :
    ∃ φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞ ⧸ c0Submodule 𝕜),
      ‖φ‖ = 1 ∧ ¬ IsNormAttaining φ := by
  obtain ⟨g, hg_mem, hg_norm, hg_not⟩ := exists_mem_c0Annihilator_norm_one_not_isNormAttaining 𝕜
  let φ := (quotientC0DualEquiv 𝕜).symm ⟨g, hg_mem⟩
  have hφ_comp : φ.comp (c0Submodule 𝕜).mkQL = g :=
    congrArg Subtype.val ((quotientC0DualEquiv 𝕜).apply_symm_apply ⟨g, hg_mem⟩)
  refine ⟨φ, ?_, fun hφ ↦ hg_not (hφ_comp ▸ (isNormAttaining_comp_mkQ_c0Submodule_iff φ).mpr hφ)⟩
  rw [← (quotientC0DualEquiv 𝕜).norm_map φ, (quotientC0DualEquiv 𝕜).apply_symm_apply]
  exact hg_norm

/-- **Non-reflexivity of `ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜)`**: the canonical bidual embedding of
`ℓ∞(ℕ, 𝕜) ⧸ c₀(ℕ, 𝕜)` into its double dual is not surjective. -/
theorem not_surjective_inclusionInDoubleDual_quotient_c0Submodule :
    ¬ Function.Surjective
      (_root_.NormedSpace.inclusionInDoubleDual 𝕜
        (lp (fun _ : ℕ ↦ 𝕜) ∞ ⧸ c0Submodule 𝕜)) := by
  intro hsurj
  obtain ⟨φ, -, hφ_not⟩ := exists_quotientC0_norm_one_not_isNormAttaining 𝕜
  exact hφ_not (NormedSpace.isNormAttaining_of_surjective_inclusionInDoubleDual hsurj φ)

end UltrafilterWitnesses

/-! ### Closed hyperplanes of `ℓ∞(ℕ, 𝕜)` are topologically isomorphic to `ℓ∞(ℕ, 𝕜)` -/

section Hyperplanes

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The Banach space `ℓ∞(ℕ, 𝕜)` is infinite-dimensional over `𝕜`. -/
theorem not_finiteDimensional_lp_infty : ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  intro hfd
  have : Finite ℕ := (_root_.lp.linearIndependent_single_one (𝕜 := 𝕜) (ι := ℕ) (p := ∞)).finite
  exact _root_.not_finite ℕ

variable {𝕜} in
private noncomputable def lpSubseq (f : ℕ → ℕ)
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  ⟨fun n ↦ x (f n), memℓp_infty
    ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact _root_.lp.norm_apply_le_norm (by simp) x (f n)⟩⟩

/-- Splitting sequences into even and odd indices gives a linear isometric equivalence
`ℓ∞(ℕ, 𝕜) ≃ₗᵢ[𝕜] ℓ∞(ℕ, 𝕜) × ℓ∞(ℕ, 𝕜)`. -/
noncomputable def lpEvenOddEquiv :
    lp (fun _ : ℕ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ × lp (fun _ : ℕ ↦ 𝕜) ∞ where
  toFun x := (lpSubseq (2 * ·) x, lpSubseq (2 * · + 1) x)
  invFun y :=
    ⟨fun k ↦ if k % 2 = 0 then y.1 (k / 2) else y.2 (k / 2),
      memℓp_infty ⟨‖y‖, by
        rintro _ ⟨k, rfl⟩; dsimp only; rw [Prod.norm_def]; split_ifs
        · exact (_root_.lp.norm_apply_le_norm (by simp) y.1 _).trans (le_max_left _ _)
        · exact (_root_.lp.norm_apply_le_norm (by simp) y.2 _).trans (le_max_right _ _)⟩⟩
  left_inv x := by
    ext k
    change (if k % 2 = 0 then x (2 * (k / 2)) else x (2 * (k / 2) + 1)) = x k
    split_ifs with hk
    · rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk)]
    · rw [← Nat.mod_two_ne_zero.mp hk, Nat.div_add_mod]
  right_inv y := by
    ext n
    · change (if (2 * n) % 2 = 0 then y.1 ((2 * n) / 2) else y.2 ((2 * n) / 2)) = y.1 n
      rw [ite_eq_left (Nat.mul_mod_right 2 n), Nat.mul_div_right n two_pos]
    · change (if (2 * n + 1) % 2 = 0 then y.1 ((2 * n + 1) / 2) else y.2 ((2 * n + 1) / 2)) = y.2 n
      rw [ite_eq_right (by omega : (2 * n + 1) % 2 ≠ 0), show (2 * n + 1) / 2 = n by omega]
  map_add' _ _ := by ext n <;> rfl
  map_smul' _ _ := by ext n <;> rfl
  norm_map' x := by
    change ‖(lpSubseq (2 * ·) x, lpSubseq (2 * · + 1) x)‖ = ‖x‖
    rw [Prod.norm_def]
    refine le_antisymm (max_le ?_ ?_)
      (_root_.lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_)
    · exact _root_.lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦
        _root_.lp.norm_apply_le_norm (by simp) x _
    · exact _root_.lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦
        _root_.lp.norm_apply_le_norm (by simp) x _
    · by_cases hk : k % 2 = 0
      · have heq : x k = lpSubseq (2 * ·) x (k / 2) := by
          change x k = x (2 * (k / 2)); rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk)]
        exact heq ▸ (_root_.lp.norm_apply_le_norm (by simp) _ (k / 2)).trans (le_max_left _ _)
      · have heq : x k = lpSubseq (2 * · + 1) x (k / 2) := by
          change x k = x (2 * (k / 2) + 1); rw [← Nat.mod_two_ne_zero.mp hk, Nat.div_add_mod]
        exact heq ▸ (_root_.lp.norm_apply_le_norm (by simp) _ (k / 2)).trans (le_max_right _ _)

variable {𝕜}

@[simp, grind =]
theorem lpEvenOddEquiv_fst_apply (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) :
    (lpEvenOddEquiv 𝕜 x).1 n = x (2 * n) := by rfl

@[simp, grind =]
theorem lpEvenOddEquiv_snd_apply (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) :
    (lpEvenOddEquiv 𝕜 x).2 n = x (2 * n + 1) := by rfl

@[simp, grind =]
theorem lpEvenOddEquiv_symm_apply
    (y : lp (fun _ : ℕ ↦ 𝕜) ∞ × lp (fun _ : ℕ ↦ 𝕜) ∞) (k : ℕ) :
    (lpEvenOddEquiv 𝕜).symm y k = if k % 2 = 0 then y.1 (k / 2) else y.2 (k / 2) := by rfl

private noncomputable def lpConsSeq (p : 𝕜 × lp (fun _ : ℕ ↦ 𝕜) ∞) : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  ⟨Nat.rec p.1 (fun n _ ↦ p.2 n),
    memℓp_infty ⟨‖p‖, by
      rintro _ ⟨k, rfl⟩; rw [Prod.norm_def]
      cases k with
      | zero => exact le_max_left _ _
      | succ n =>
          exact (_root_.lp.norm_apply_le_norm (by simp) p.2 n).trans (le_max_right _ _)⟩⟩

variable (𝕜) in
/-- Prepending a head scalar to a sequence gives a linear isometric equivalence
`𝕜 × ℓ∞(ℕ, 𝕜) ≃ₗᵢ[𝕜] ℓ∞(ℕ, 𝕜)`. -/
noncomputable def lpConsEquiv :
    𝕜 × lp (fun _ : ℕ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ where
  toFun := lpConsSeq
  invFun x := (x 0, lpSubseq (· + 1) x)
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext k; cases k <;> rfl
  map_add' _ _ := by ext k; cases k <;> rfl
  map_smul' _ _ := by ext k; cases k <;> rfl
  norm_map' p := by
    change ‖lpConsSeq p‖ = ‖p‖
    rw [Prod.norm_def]
    refine le_antisymm (_root_.lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_)
      (max_le (_root_.lp.norm_apply_le_norm (by simp) (lpConsSeq p) 0)
        (_root_.lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦
          _root_.lp.norm_apply_le_norm (by simp) (lpConsSeq p) (n + 1)))
    cases k with
    | zero => exact le_max_left _ _
    | succ n => exact (_root_.lp.norm_apply_le_norm (by simp) p.2 n).trans (le_max_right _ _)

@[simp, grind =]
theorem lpConsEquiv_apply_zero (p : 𝕜 × lp (fun _ : ℕ ↦ 𝕜) ∞) : lpConsEquiv 𝕜 p 0 = p.1 := by rfl

@[simp, grind =]
theorem lpConsEquiv_apply_succ (p : 𝕜 × lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) :
    lpConsEquiv 𝕜 p (n + 1) = p.2 n := by rfl

@[simp, grind =]
theorem lpConsEquiv_symm_fst (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    ((lpConsEquiv 𝕜).symm x).1 = x 0 := by rfl

@[simp, grind =]
theorem lpConsEquiv_symm_snd_apply (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) :
    ((lpConsEquiv 𝕜).symm x).2 n = x (n + 1) := by rfl

private noncomputable def equivOfProdFieldZero
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (Φ : (𝕜 × A) ≃L[𝕜] (𝕜 × B)) (h0 : ∀ a : A, (Φ (0, a)).1 = 0) : A ≃L[𝕜] B := by
  have hc0 : (Φ (1, 0)).1 ≠ 0 := fun hc ↦ by
    obtain ⟨⟨d, a⟩, hda⟩ := Φ.surjective (1, 0)
    rw [show (d, a) = d • ((1 : 𝕜), (0 : A)) + (0, a) by ext <;> simp, map_add, map_smul] at hda
    simpa [hc, h0 a] using congrArg Prod.fst hda
  have hsymm0 (b : B) : (Φ.symm (0, b)).1 = 0 := by
    set p := Φ.symm (0, b)
    have hp : Φ p = (0, b) := Φ.apply_symm_apply (0, b)
    rw [show p = p.1 • ((1 : 𝕜), (0 : A)) + (0, p.2) by ext <;> simp, map_add, map_smul] at hp
    have h1 := congrArg Prod.fst hp
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, h0 p.2, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hc0
  refine ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.snd 𝕜 𝕜 B).comp
      (Φ.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝕜 𝕜 A)))
    ((ContinuousLinearMap.snd 𝕜 𝕜 A).comp
      (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝕜 𝕜 B)))
    (fun a ↦ ?_) (fun b ↦ ?_)
  · change (Φ.symm (0, (Φ (0, a)).2)).2 = a
    rw [show ((0 : 𝕜), (Φ (0, a)).2) = Φ (0, a) from Prod.ext (h0 a).symm rfl, Φ.symm_apply_apply]
  · change (Φ (0, (Φ.symm (0, b)).2)).2 = b
    rw [show ((0 : 𝕜), (Φ.symm (0, b)).2) = Φ.symm (0, b) from Prod.ext (hsymm0 b).symm rfl,
      Φ.apply_symm_apply]

private noncomputable def equivOfProdFieldAux
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (Φ : (𝕜 × A) ≃L[𝕜] (𝕜 × B)) (a₁ : A) (ha₁ : (Φ (0, a₁)).1 = 1) : A ≃L[𝕜] B := by
  let α : StrongDual 𝕜 A :=
    (ContinuousLinearMap.fst 𝕜 𝕜 B).comp
      (Φ.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝕜 𝕜 A))
  have hα₁ : α a₁ = 1 := ha₁
  let c₀ : 𝕜 := (Φ (1, 0)).1
  let rL : 𝕜 × A →L[𝕜] 𝕜 := ContinuousLinearMap.fst 𝕜 𝕜 A
  let aL : 𝕜 × A →L[𝕜] A := ContinuousLinearMap.snd 𝕜 𝕜 A
  let sL : 𝕜 × A →L[𝕜] 𝕜 := α.comp aL + c₀ • rL
  let E : 𝕜 × A →L[𝕜] 𝕜 × A := sL.prod ((rL - c₀ • sL - α.comp aL).smulRight a₁ + aL)
  have hE_apply (r : 𝕜) (a : A) :
      E (r, a) = (α a + c₀ * r, (r - c₀ * (α a + c₀ * r) - α a) • a₁ + a) := rfl
  have hE_inv (p : 𝕜 × A) : E (E p) = p := by
    rcases p with ⟨r, a⟩
    have hα_new : α ((r - c₀ * (α a + c₀ * r) - α a) • a₁ + a) = r - c₀ * (α a + c₀ * r) := by
      rw [map_add, map_smul, hα₁, smul_eq_mul, mul_one]; ring
    rw [hE_apply, hE_apply, hα_new]
    ext
    · dsimp only; ring
    · dsimp only; rw [← add_assoc, ← add_smul]
      rw [show (α a + c₀ * r - c₀ * (r - c₀ * (α a + c₀ * r) + c₀ * (α a + c₀ * r)) -
        (r - c₀ * (α a + c₀ * r))) + (r - c₀ * (α a + c₀ * r) - α a) = 0 by ring,
        zero_smul, zero_add]
  refine equivOfProdFieldZero ((ContinuousLinearEquiv.equivOfInverse E E hE_inv hE_inv).trans Φ)
    fun a ↦ ?_
  have hE0 : E (0, a) = α a • ((1 : 𝕜), (0 : A)) - (c₀ * α a) • (0, a₁) + (0, a - α a • a₁) := by
    rw [hE_apply]; ext
    · simp
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, mul_zero, add_zero, zero_sub]; module
  have hα_ker : (Φ (0, a - α a • a₁)).1 = 0 := by
    change α (a - α a • a₁) = 0; rw [map_sub, map_smul, hα₁, smul_eq_mul, mul_one, sub_self]
  change (Φ (E (0, a))).1 = 0
  rw [hE0, map_add, map_sub, map_smul, map_smul]
  simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, ha₁, hα_ker]
  change α a * c₀ - c₀ * α a * 1 + 0 = 0; ring

private noncomputable def equivOfProdField
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (Φ : (𝕜 × A) ≃L[𝕜] (𝕜 × B)) : A ≃L[𝕜] B := by
  classical
  let α : StrongDual 𝕜 A :=
    (ContinuousLinearMap.fst 𝕜 𝕜 B).comp
      (Φ.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝕜 𝕜 A))
  by_cases hα : α = 0
  · exact equivOfProdFieldZero Φ fun a ↦ DFunLike.congr_fun hα a
  · have hex : ∃ a₀ : A, α a₀ ≠ 0 := by
      by_contra h; push Not at h; exact hα (ContinuousLinearMap.ext h)
    exact equivOfProdFieldAux Φ ((α hex.choose)⁻¹ • hex.choose) (by
      change α ((α hex.choose)⁻¹ • hex.choose) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hex.choose_spec])

private noncomputable def hyperplaneProdEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : StrongDual 𝕜 E) (hf : f ≠ 0) : (𝕜 × LinearMap.ker f.toLinearMap) ≃L[𝕜] E := by
  have hex : ∃ x₀ : E, f x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf (ContinuousLinearMap.ext h)
  let v : E := (f hex.choose)⁻¹ • hex.choose
  have hfv : f v = 1 := by simp [v, inv_mul_cancel₀ hex.choose_spec]
  let H : Submodule 𝕜 E := LinearMap.ker f.toLinearMap
  let toE : 𝕜 × H →L[𝕜] E := ((ContinuousLinearMap.id 𝕜 𝕜).smulRight v).coprod H.subtypeL
  let projH : E →L[𝕜] H := (ContinuousLinearMap.id 𝕜 E - f.smulRight v).codRestrict H fun x ↦ by
    simp [H, LinearMap.mem_ker, hfv]
  refine ContinuousLinearEquiv.equivOfInverse toE (f.prod projH) (fun ⟨c, y⟩ ↦ ?_) (fun x ↦ ?_)
  · have hy : f (y : E) = 0 := y.2
    ext <;> simp [toE, projH, hfv, hy]
  · simp [toE, projH]

/-- **Every closed hyperplane of `ℓ∞(ℕ, 𝕜)` is topologically isomorphic to `ℓ∞(ℕ, 𝕜)`**: for any
nonzero continuous linear functional `f ∈ ℓ∞(ℕ, 𝕜)*`, `ker f` admits a continuous linear
equivalence with `ℓ∞(ℕ, 𝕜)`. -/
theorem nonempty_continuousLinearEquiv_ker_lp_infty
    (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) (hf : f ≠ 0) :
    Nonempty (LinearMap.ker f.toLinearMap ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  ⟨equivOfProdField
    ((hyperplaneProdEquiv f hf).trans (lpConsEquiv 𝕜).symm.toContinuousLinearEquiv)⟩

end Hyperplanes

end lp

end PaperLib
