module

public import PaperLib.Analysis.BanachLocalTheory.Dvoretzky

import PaperLib.Analysis.BanachLocalTheory.GaussianChaining
import PaperLib.Analysis.BanachLocalTheory.Kahane
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative Dvoretzky Sections: Milman's `O(log N)`, `ℓ_∞^N` Sharpness, and Gordon–Schechtman

This module complements `PaperLib.Analysis.BanachLocalTheory.Dvoretzky` with four components:

1. **Hilbert-space and 1-dimensional isometric base cases (`[RCLike 𝕜]`)**: finite-dimensional inner
   product spaces of positive dimension attain full dimension at Banach–Mazur distance `1`, every
   finite-dimensional normed space of positive dimension contains an isometric line, and zero-
   dimensional spaces contain no positive-dimensional subspace.
2. **Milman's quantitative `O(log N)` Dvoretzky theorem over `ℝ` (under standard Lean axioms)**:
   inverting
   `TauCeti.dvoretzkyDimBound` yields an explicit `TauCeti.dvoretzkyLogConst ε > 0` such that every
   `N`-dimensional real normed space (`N > 0`) contains a subspace `G` with `dim G ≥ c(ε) log N`
   and `d_BM(ℓ_2^{dim G}, G) < 1 + ε`.
3. **Asymptotic `O(log N)` sharpness on `ℓ_∞^N` and `ε = 0` obstruction (in Lean with standard
   axioms)**: via
   `PaperLib.BanachLocalTheory.rademacherMoment_two_mul_le`, every `D`-almost-Euclidean embedding
   `EuclideanSpace 𝕜 (Fin k) →L[𝕜] ℓ_∞^N(𝕜)` (`𝕜 ∈ {ℝ, ℂ}`) satisfies `k ≤ 2 e D² (log N + 1)`,
   refuting any power-law `c N^α` bound; moreover, no linear isometry
   `EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] ℓ_∞^N(ℝ)` exists for any `N`.
4. **Gordon–Schechtman optimal `ε² log N` theorem (`[RCLike 𝕜]`, under standard Lean axioms) and
   corollaries**:
   unified real/complex proof of `TauCeti.dvoretzky_gordon_schechtman` via Schechtman's dyadic
   Gaussian chaining (`PaperLib.Analysis.BanachLocalTheory.GaussianChaining`), together with
   arbitrary-`ε`, two-sided embedding, prescribed-dimension embedding, infinite-dimensional
   real/complex subspace, and unified real/complex finite-representability corollaries.

## Main declarations

- `TauCeti.exists_isometric_euclidean_submodule_of_innerProductSpace`,
  `TauCeti.euclideanSpace_top_banachMazurDist_eq_one`,
  `TauCeti.exists_isometric_line_submodule_of_finrank_pos`,
  `TauCeti.not_exists_finrank_pos_submodule_of_finrank_zero`: base cases in Lean with standard
  axioms.
- `TauCeti.dvoretzkyLogConst`, `TauCeti.dvoretzkyLogConst_def`, `TauCeti.dvoretzkyLogConst_pos`,
  `TauCeti.exists_almost_euclidean_submodule_log_finrank`,
  `TauCeti.exists_milman_dvoretzky_real`: proved under standard Lean axioms, Milman `O(log N)`
  theorem over `ℝ`.
- `TauCeti.finrank_le_of_almost_euclidean_embedding_piLp_top`,
  `TauCeti.finrank_le_of_almost_euclidean_embedding_piLp_top_of_two_le`,
  `TauCeti.finrank_le_of_submodule_piLp_top_banachMazurDist_lt`,
  `TauCeti.not_forall_power_law_almost_euclidean_submodule_piLp_top`,
  `TauCeti.not_exists_linearIsometry_euclideanSpace_fin_two_piLp_top`: proved in Lean with standard
  axioms, `ℓ_∞^N` sharpness
  and `ε = 0` exact-isometry obstruction.
- `TauCeti.dvoretzky_gordon_schechtman`: proved under standard Lean axioms, Gordon–Schechtman `c
  ε² log N` theorem.
- `TauCeti.exists_almost_euclidean_submodule_optimal_eps_pos`,
  `TauCeti.exists_almost_euclidean_embedding_optimal_eps`,
  `TauCeti.exists_almost_euclidean_embedding_of_le_optimal_eps`,
  `TauCeti.exists_almost_euclidean_submodule_rclike_of_not_finiteDimensional`,
  `TauCeti.finitelyRepresentable_of_innerProductSpace_rclike`: consequences in Lean with standard
  axioms over
  `ℝ` and `ℂ`.
-/

public section

noncomputable section

open Finset InnerProductSpace Module Real
open PaperLib.BanachLocalTheory
open scoped BigOperators ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### Section 1: Base cases (under standard Lean axioms), Milman `O(log N)` theorem, and `ℓ_∞^N`
sharpness -/

section BaseCases

/-- Canonical linear isometry equivalence between a normed space and its top submodule `⊤`. -/
private def topLinearIsometryEquiv (𝕜 E : Type*) [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] : E ≃ₗᵢ[𝕜] (⊤ : Submodule 𝕜 E) where
  toLinearEquiv := Submodule.topEquiv.symm
  norm_map' _ := rfl

/-- `EuclideanSpace 𝕜 (Fin n)` has nontrivial topology whenever `0 < n`. -/
private lemma nontrivialTopology_euclideanSpace_fin {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 0 < n) :
    NontrivialTopology (EuclideanSpace 𝕜 (Fin n)) := by
  have : Nontrivial (EuclideanSpace 𝕜 (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : 𝕜), 0, fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace 𝕜 (Fin n) ↦ x.ofLp ⟨0, hn⟩) h⟩⟩
  infer_instance

/-- **Hilbert-space isometric base case.** Every finite-dimensional inner product space `H` of
positive dimension over `𝕜 ∈ {ℝ, ℂ}` attains its full dimension via `⊤ : Submodule 𝕜 H` as an
isometric copy of `EuclideanSpace 𝕜 (Fin (finrank 𝕜 H))` at Banach–Mazur distance `1`. -/
theorem exists_isometric_euclidean_submodule_of_innerProductSpace
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] (hH : 0 < finrank 𝕜 H) :
    finrank 𝕜 (⊤ : Submodule 𝕜 H) = finrank 𝕜 H ∧
      Nonempty (EuclideanSpace 𝕜 (Fin (finrank 𝕜 H)) ≃ₗᵢ[𝕜] (⊤ : Submodule 𝕜 H)) ∧
      banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin (finrank 𝕜 H))) (⊤ : Submodule 𝕜 H) = 1 := by
  let e : EuclideanSpace 𝕜 (Fin (finrank 𝕜 H)) ≃ₗᵢ[𝕜] (⊤ : Submodule 𝕜 H) :=
    (stdOrthonormalBasis 𝕜 H).repr.symm.trans (topLinearIsometryEquiv 𝕜 H)
  have : NontrivialTopology (EuclideanSpace 𝕜 (Fin (finrank 𝕜 H))) :=
    nontrivialTopology_euclideanSpace_fin hH
  exact ⟨finrank_top 𝕜 H, ⟨e⟩, e.banachMazurDist_eq_one⟩

/-- Concrete `[Nontrivial]` witness: for every `1 ≤ N` and `𝕜 ∈ {ℝ, ℂ}`, the top submodule of
`EuclideanSpace 𝕜 (Fin N)` lies at Banach–Mazur distance `1` from `EuclideanSpace 𝕜 (Fin N)`. -/
theorem euclideanSpace_top_banachMazurDist_eq_one {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N) :
    banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin N))
      (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N))) = 1 := by
  have : NontrivialTopology (EuclideanSpace 𝕜 (Fin N)) :=
    nontrivialTopology_euclideanSpace_fin (Nat.succ_le_iff.mp hN)
  exact (topLinearIsometryEquiv 𝕜 (EuclideanSpace 𝕜 (Fin N))).banachMazurDist_eq_one

/-- **One-dimensional isometric base case.** Every finite-dimensional normed space `F` of positive
dimension over `𝕜 ∈ {ℝ, ℂ}` contains a 1-dimensional subspace `G ≤ F` isometric to
`EuclideanSpace 𝕜 (Fin 1)` with `banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin 1)) G = 1`. -/
theorem exists_isometric_line_submodule_of_finrank_pos
    {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] (hF : 0 < finrank 𝕜 F) :
    ∃ G : Submodule 𝕜 F, finrank 𝕜 G = 1 ∧
      Nonempty (EuclideanSpace 𝕜 (Fin 1) ≃ₗᵢ[𝕜] G) ∧
      banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin 1)) G = 1 := by
  have : Nontrivial F := Module.finrank_pos_iff.mp hF
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : F := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  let G : Submodule 𝕜 F := Submodule.span 𝕜 {u}
  let f : EuclideanSpace 𝕜 (Fin 1) →ₗᵢ[𝕜] G :=
    { toFun := fun a ↦ ⟨a.ofLp 0 • u, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul (a.ofLp 0) (b.ofLp 0) u)
      map_smul' := fun c a ↦ Subtype.ext (smul_assoc c (a.ofLp 0) u)
      norm_map' := fun a ↦ by
        change ‖a.ofLp 0 • u‖ = ‖a‖
        rw [norm_smul, hu, mul_one, PiLp.norm_eq_of_L2, Fin.sum_univ_one,
          Real.sqrt_sq (norm_nonneg _)] }
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ c), Subtype.ext rfl⟩
  let e : EuclideanSpace 𝕜 (Fin 1) ≃ₗᵢ[𝕜] G := LinearIsometryEquiv.ofSurjective f hf_surj
  have : NontrivialTopology (EuclideanSpace 𝕜 (Fin 1)) :=
    nontrivialTopology_euclideanSpace_fin one_pos
  exact ⟨G, by rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin],
    ⟨e⟩, e.banachMazurDist_eq_one⟩

/-- **Necessity of `0 < finrank 𝕜 F`.** A zero-dimensional finite-dimensional vector space contains
no subspace of positive dimension. -/
theorem not_exists_finrank_pos_submodule_of_finrank_zero
    {𝕜 F : Type*} [DivisionRing 𝕜] [AddCommGroup F] [Module 𝕜 F] [FiniteDimensional 𝕜 F]
    (hF : finrank 𝕜 F = 0) : ¬ ∃ G : Submodule 𝕜 F, 0 < finrank 𝕜 G := by
  rintro ⟨G, hG⟩; have := Submodule.finrank_le G; omega

end BaseCases

/-! ### Milman's quantitative logarithmic Dvoretzky theorem over `ℝ` (under standard Lean axioms)
-/

section MilmanLogReal

/-- Explicit Milman logarithmic Dvoretzky constant `c(ε)` obtained by inverting
`TauCeti.dvoretzkyDimBound k (ε / (ε + 3))`. -/
def dvoretzkyLogConst (ε : ℝ) : ℝ :=
  let δ := min (ε / (ε + 3)) 1 / 6
  let A₀ := (2048 * Real.pi ^ 2 / δ ^ 2) * (Real.log 2 + 1)
  let B := (2048 * Real.pi ^ 2 / δ ^ 2) * Real.log (1 + 2 / δ)
  (Real.log 8 + A₀ + 2 * B)⁻¹

/-- Defining formula for `TauCeti.dvoretzkyLogConst`. -/
theorem dvoretzkyLogConst_def (ε : ℝ) :
    dvoretzkyLogConst ε =
      (Real.log 8 +
        (2048 * Real.pi ^ 2 / (min (ε / (ε + 3)) 1 / 6) ^ 2) * (Real.log 2 + 1) +
        2 * ((2048 * Real.pi ^ 2 / (min (ε / (ε + 3)) 1 / 6) ^ 2) *
          Real.log (1 + 2 / (min (ε / (ε + 3)) 1 / 6))))⁻¹ :=
  (rfl)

/-- For every `ε > 0`, `TauCeti.dvoretzkyLogConst ε` is strictly positive. -/
theorem dvoretzkyLogConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < dvoretzkyLogConst ε := by
  rw [dvoretzkyLogConst_def]
  set δ := min (ε / (ε + 3)) 1 / 6
  have hδ : 0 < δ := div_pos (lt_min (div_pos hε (by positivity)) one_pos) (by norm_num)
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_net : 0 < Real.log (1 + 2 / δ) := Real.log_pos (by linarith [div_pos two_pos hδ])
  positivity

/-- **Milman's quantitative logarithmic Dvoretzky theorem over `ℝ` (under standard Lean axioms).**
Every
finite-dimensional real normed space `F` of positive dimension `N = finrank ℝ F` and every `ε > 0`
admit a subspace `G ≤ F` of dimension `finrank ℝ G ≥ dvoretzkyLogConst ε * log N` linearly
isomorphic to `EuclideanSpace ℝ (Fin (finrank ℝ G))` with Banach–Mazur distance `< 1 + ε`. -/
theorem exists_almost_euclidean_submodule_log_finrank
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : 0 < finrank ℝ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Submodule ℝ F,
      dvoretzkyLogConst ε * Real.log (finrank ℝ F) ≤ finrank ℝ G ∧
      Nonempty (EuclideanSpace ℝ (Fin (finrank ℝ G)) ≃L[ℝ] G) ∧
      banachMazurDist ℝ (EuclideanSpace ℝ (Fin (finrank ℝ G))) G < 1 + ε := by
  set N := finrank ℝ F; set c := dvoretzkyLogConst ε
  rcases le_or_gt (c * Real.log (N : ℝ)) 1 with hle | hgt
  · obtain ⟨G, hG, ⟨e⟩, hd⟩ := exists_isometric_line_submodule_of_finrank_pos hF
    exact ⟨G, by simpa [hG] using hle, by rw [hG]; exact ⟨e.toContinuousLinearEquiv⟩,
      by rw [hG, hd]; linarith⟩
  · set k := ⌈c * Real.log (N : ℝ)⌉₊
    set δ := min (ε / (ε + 3)) 1 / 6
    set A₀ := (2048 * Real.pi ^ 2 / δ ^ 2) * (Real.log 2 + 1)
    set B := (2048 * Real.pi ^ 2 / δ ^ 2) * Real.log (1 + 2 / δ)
    have hδ : 0 < δ := div_pos (lt_min (div_pos hε (by positivity)) one_pos) (by norm_num)
    have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_net : 0 < Real.log (1 + 2 / δ) := Real.log_pos (by linarith [div_pos two_pos hδ])
    have hA₀ : 0 < A₀ := by positivity
    have hB : 0 < B := by positivity
    have hden : 0 < Real.log 8 + A₀ + 2 * B := by positivity
    have hk_ge : c * Real.log (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_lt : (k : ℝ) < 2 * (c * Real.log (N : ℝ)) := by
      linarith [Nat.ceil_lt_add_one (a := c * Real.log (N : ℝ)) (by linarith)]
    set X := (2048 * Real.pi ^ 2 / δ ^ 2) * (Real.log 2 + (k : ℝ) * Real.log (1 + 2 / δ) + 1)
    have hX_eq : X = A₀ + (k : ℝ) * B := by dsimp [X, A₀, B]; ring
    have hlog8X_lt : Real.log 8 + X < Real.log (N : ℝ) := by
      have hc_mul : (Real.log 8 + A₀ + 2 * B) * (c * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
        rw [show c = (Real.log 8 + A₀ + 2 * B)⁻¹ from dvoretzkyLogConst_def ε,
          ← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]
      rw [hX_eq]; nlinarith
    have hdim : dvoretzkyDimBound k (ε / (ε + 3)) ≤ N := by
      have hceil : (⌈Real.exp X⌉₊ : ℝ) < 2 * Real.exp X := by
        linarith [Nat.ceil_lt_add_one (Real.exp_pos X).le,
          Real.one_le_exp (show 0 ≤ X by rw [hX_eq]; positivity)]
      have hreal : ((dvoretzkyDimBound k (ε / (ε + 3)) : ℕ) : ℝ) < (N : ℝ) := by
        rw [dvoretzkyDimBound_def]; push_cast
        calc (4 : ℝ) * (⌈Real.exp X⌉₊ : ℝ) < 4 * (2 * Real.exp X) := by gcongr
          _ = Real.exp (Real.log 8 + X) := by
              rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8)]; ring
          _ < Real.exp (Real.log (N : ℝ)) := Real.exp_lt_exp.mpr hlog8X_lt
          _ = (N : ℝ) := Real.exp_log (Nat.cast_pos.mpr hF)
      exact (Nat.cast_lt (α := ℝ).mp hreal).le
    obtain ⟨G, hG, hEq, hd⟩ := exists_submodule_banachMazurDist_lt_of_le_finrank (F := F) k hε hdim
    exact ⟨G, by rwa [hG], by rwa [hG], by rwa [hG]⟩

/-- **Quantitative existential form of Milman's logarithmic Dvoretzky theorem over `ℝ` (in Lean with
standard axioms).**
For every `ε > 0`, there exists a constant `c > 0` such that every finite-dimensional real normed
space `F : Type u` of positive dimension `N = finrank ℝ F` contains an almost-Euclidean subspace
`G ≤ F` of dimension `finrank ℝ G ≥ c * log N` at Banach–Mazur distance `< 1 + ε`. -/
theorem exists_milman_dvoretzky_real.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
        0 < finrank ℝ F →
          ∃ G : Submodule ℝ F,
            c * Real.log (finrank ℝ F) ≤ finrank ℝ G ∧
            Nonempty (EuclideanSpace ℝ (Fin (finrank ℝ G)) ≃L[ℝ] G) ∧
            banachMazurDist ℝ (EuclideanSpace ℝ (Fin (finrank ℝ G))) G < 1 + ε :=
  ⟨dvoretzkyLogConst ε, dvoretzkyLogConst_pos hε,
    fun _ _ _ _ hF ↦ exists_almost_euclidean_submodule_log_finrank hF hε⟩

end MilmanLogReal

/-! ### `ℓ_∞^N` `O(log N)` dimension sharpness and `ε = 0` exact-isometry obstruction (in Lean with
standard axioms) -/

section LInftySharpness

/-- Rescaling a subspace equivalence at Banach–Mazur distance `< D` yields a linear embedding
`T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] F` with `‖a‖ ≤ ‖T a‖ ≤ D * ‖a‖`. -/
private lemma exists_scaled_embedding_of_banachMazurDist_lt {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ} {D : ℝ} (G : Submodule 𝕜 F)
    (hne : Nonempty (EuclideanSpace 𝕜 (Fin k) ≃L[𝕜] G))
    (hdist : banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin k)) G < D) :
    ∃ T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] F,
      ∀ a : EuclideanSpace 𝕜 (Fin k), ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * ‖a‖ := by
  obtain ⟨e, he⟩ := banachMazurDist_lt_iff.mp hdist
  set r : ℝ := ‖(e.symm : G →L[𝕜] EuclideanSpace 𝕜 (Fin k))‖
  refine ⟨(r : 𝕜) • G.subtypeL.comp (e : EuclideanSpace 𝕜 (Fin k) →L[𝕜] G), fun a ↦ ?_⟩
  have hTa : ‖((r : 𝕜) • G.subtypeL.comp (e : EuclideanSpace 𝕜 (Fin k) →L[𝕜] G)) a‖ =
      r * ‖e a‖ := by
    change ‖(r : 𝕜) • (e a : F)‖ = r * ‖e a‖
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), Submodule.norm_coe]
  rw [hTa]
  refine ⟨by simpa [r] using (e.symm : G →L[𝕜] EuclideanSpace 𝕜 (Fin k)).le_opNorm (e a), ?_⟩
  calc r * ‖e a‖ ≤ r * (‖(e : EuclideanSpace 𝕜 (Fin k) →L[𝕜] G)‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left
          ((e : EuclideanSpace 𝕜 (Fin k) →L[𝕜] G).le_opNorm a) (norm_nonneg _)
    _ = (‖(e : EuclideanSpace 𝕜 (Fin k) →L[𝕜] G)‖ * r) * ‖a‖ := by ring
    _ ≤ D * ‖a‖ := mul_le_mul_of_nonneg_right he.le (norm_nonneg a)

/-- Coordinate `ℓ_2`-norm bound for columns of a bounded operator from `EuclideanSpace 𝕜 (Fin k)`
into `PiLp ∞ (fun _ : Fin N ↦ 𝕜)`. -/
private lemma norm_toLp_two_coord_le {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜))
    (hT : ∀ a : EuclideanSpace 𝕜 (Fin k), ‖T a‖ ≤ D * ‖a‖) (j : Fin N) :
    ‖WithLp.toLp 2 (fun i : Fin k ↦ (T (EuclideanSpace.single i (1 : 𝕜))).ofLp j)‖ ≤ D := by
  let a : Fin k → 𝕜 := fun i ↦ (T (EuclideanSpace.single i (1 : 𝕜))).ofLp j
  let u : EuclideanSpace 𝕜 (Fin k) := WithLp.toLp 2 (fun i ↦ starRingEnd 𝕜 (a i))
  have hu_eq : u = ∑ i : Fin k, starRingEnd 𝕜 (a i) • EuclideanSpace.single i (1 : 𝕜) := by
    ext r; simp [u, Pi.single_apply]
  have hTu_coord : (T u).ofLp j = ((∑ i : Fin k, ‖a i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hu_eq, map_sum]
    have hsum : (∑ i : Fin k, T (starRingEnd 𝕜 (a i) • EuclideanSpace.single i (1 : 𝕜))).ofLp j =
        ∑ i : Fin k, starRingEnd 𝕜 (a i) * a i := by simp [a, map_smul]
    rw [hsum]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ RCLike.conj_mul (a i)
  have hnorm_u : ‖u‖ = ‖WithLp.toLp 2 a‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u]
  have hTu_norm : ‖(T u).ofLp j‖ = ‖WithLp.toLp 2 a‖ ^ 2 := by
    rw [hTu_coord, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      PiLp.norm_sq_eq_of_L2]
  have hineq : ‖WithLp.toLp 2 a‖ ^ 2 ≤ D * ‖WithLp.toLp 2 a‖ :=
    hTu_norm.symm.trans_le ((PiLp.norm_apply_le (T u) j).trans ((hT u).trans_eq (by rw [hnorm_u])))
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 a)) with h0 | hpos
  · rwa [← h0]
  · nlinarith

/-- In `PiLp ∞ (fun _ : Fin N ↦ 𝕜)` (`1 ≤ N`), `‖x‖ ^ p ≤ ∑ j, ‖x.ofLp j‖ ^ p`. -/
private lemma norm_pow_le_sum_norm_apply_pow {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N)
    (x : PiLp ∞ (fun _ : Fin N ↦ 𝕜)) (p : ℕ) : ‖x‖ ^ p ≤ ∑ j : Fin N, ‖x.ofLp j‖ ^ p := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.succ_le_iff.mp hN)
  obtain ⟨j₀, -, hj₀⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin N ↦ ‖x.ofLp j‖) Finset.univ_nonempty
  have hx_le : ‖x‖ ≤ ‖x.ofLp j₀‖ := by
    rw [PiLp.norm_eq_ciSup]; exact ciSup_le fun j ↦ hj₀ j (Finset.mem_univ j)
  exact (pow_le_pow_left₀ (norm_nonneg x) hx_le p).trans
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg (norm_nonneg _) p) (Finset.mem_univ j₀))

/-- **standard Lean axioms `ℓ_∞^N` logarithmic dimension upper bound (embedding form).** Over
`𝕜 ∈ {ℝ, ℂ}`,
any `D`-almost-Euclidean linear embedding `T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] ℓ_∞^N(𝕜)` (`1 ≤ N`,
`0 < D`) satisfies `k ≤ 2 * exp 1 * D ^ 2 * (log N + 1)`. -/
theorem finrank_le_of_almost_euclidean_embedding_piLp_top
    {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 < D)
    (T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜))
    (hT : ∀ a : EuclideanSpace 𝕜 (Fin k), ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * ‖a‖) :
    (k : ℝ) ≤ 2 * Real.exp 1 * D ^ 2 * (Real.log (N : ℝ) + 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  set m : ℕ := max 1 ⌈Real.log (N : ℝ)⌉₊
  have hm : 1 ≤ m := le_max_left 1 _
  have hlogN_le_m : Real.log (N : ℝ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hm_le : (m : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    dsimp [m]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hlogN_nn).le
  let a : Fin N → Fin k → 𝕜 := fun j i ↦ (T (EuclideanSpace.single i (1 : 𝕜))).ofLp j
  have ha_le : ∀ j : Fin N, ‖WithLp.toLp 2 (a j)‖ ≤ D :=
    fun j ↦ norm_toLp_two_coord_le hD.le T (fun x ↦ (hT x).2) j
  have hpoint : ∀ ε : Fin k → ℤˣ,
      (k : ℝ) ^ m ≤ ∑ j : Fin N, ‖∑ i : Fin k, ε i • a j i‖ ^ (2 * m) := fun ε ↦ by
    let v : EuclideanSpace 𝕜 (Fin k) := ∑ i : Fin k, ε i • EuclideanSpace.single i (1 : 𝕜)
    have hv_sq : ‖v‖ ^ 2 = (k : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hcoord : ∀ r : Fin k, ‖v.ofLp r‖ ^ 2 = 1 := fun r ↦ by
        have hvr : v.ofLp r = (ε r : ℤ) • (1 : 𝕜) := by simp [v, Pi.single_apply, Units.smul_def]
        rw [hvr]; rcases Int.units_eq_one_or (ε r) with h1 | h1 <;> simp [h1]
      simp [hcoord]
    have hTv : ∀ j : Fin N, (T v).ofLp j = ∑ i : Fin k, ε i • a j i := fun j ↦ by
      change (T (∑ i : Fin k, ε i • EuclideanSpace.single i (1 : 𝕜))).ofLp j = _
      rw [map_sum]; simp [a]
    calc (k : ℝ) ^ m = ‖v‖ ^ (2 * m) := by rw [← hv_sq, pow_mul]
      _ ≤ ‖T v‖ ^ (2 * m) := pow_le_pow_left₀ (norm_nonneg v) (hT v).1 (2 * m)
      _ ≤ ∑ j : Fin N, ‖(T v).ofLp j‖ ^ (2 * m) := norm_pow_le_sum_norm_apply_pow hN (T v) (2 * m)
      _ = ∑ j : Fin N, ‖∑ i : Fin k, ε i • a j i‖ ^ (2 * m) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hTv j]
  have hmom : ∀ j : Fin N,
      (𝔼 ε : Fin k → ℤˣ, ‖∑ i : Fin k, ε i • a j i‖ ^ (2 * m)) ≤
        (2 * (m : ℝ)) ^ m * (D ^ 2) ^ m := fun j ↦ by
    have hkah := rademacherMoment_two_mul_le hm (a j)
    rw [rademacherSecondMoment_eq_norm_toLp_two 𝕜 (a j)] at hkah
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
    have hlhs : rademacherMomentKhintchine (2 * (m : ℝ)) (a j) ^ (2 * m) =
        𝔼 ε : Fin k → ℤˣ, ‖∑ i : Fin k, ε i • a j i‖ ^ (2 * m) := by
      rw [← Real.rpow_natCast, hcast, rademacherMoment_rpow_khintchine h2m_pos.ne' (a j)]
      exact Finset.expect_congr rfl fun ε _ ↦ by rw [← hcast, Real.rpow_natCast]
    have h2m1_nn : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith
    calc 𝔼 ε : Fin k → ℤˣ, ‖∑ i : Fin k, ε i • a j i‖ ^ (2 * m)
        = rademacherMomentKhintchine (2 * (m : ℝ)) (a j) ^ (2 * m) := hlhs.symm
      _ ≤ (√(2 * (m : ℝ) - 1) * ‖WithLp.toLp 2 (a j)‖) ^ (2 * m) :=
          pow_le_pow_left₀ (rademacherMoment_nonneg_khintchine _ _) hkah (2 * m)
      _ = (2 * (m : ℝ) - 1) ^ m * (‖WithLp.toLp 2 (a j)‖ ^ 2) ^ m := by
          rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt h2m1_nn]
      _ ≤ (2 * (m : ℝ)) ^ m * (D ^ 2) ^ m := by
          gcongr
          · linarith
          · exact ha_le j
  have hpow_bound : (k : ℝ) ^ m ≤ (2 * Real.exp 1 * D ^ 2 * (m : ℝ)) ^ m := by
    have hN_le_exp : (N : ℝ) ≤ (Real.exp 1) ^ m :=
      (Real.exp_log hN_pos).symm.trans_le
        ((Real.exp_le_exp.mpr (by linarith : Real.log N ≤ (m : ℝ) * 1)).trans_eq
          (Real.exp_nat_mul 1 m))
    calc (k : ℝ) ^ m = 𝔼 _ : Fin k → ℤˣ, (k : ℝ) ^ m :=
          (Finset.expect_const Finset.univ_nonempty _).symm
      _ ≤ 𝔼 ε : Fin k → ℤˣ, ∑ j : Fin N, ‖∑ i : Fin k, ε i • a j i‖ ^ (2 * m) :=
          Finset.expect_le_expect fun ε _ ↦ hpoint ε
      _ = ∑ j : Fin N, 𝔼 ε : Fin k → ℤˣ, ‖∑ i : Fin k, ε i • a j i‖ ^ (2 * m) :=
          Finset.expect_sum_comm _ _ _
      _ ≤ ∑ _ : Fin N, (2 * (m : ℝ)) ^ m * (D ^ 2) ^ m := Finset.sum_le_sum fun j _ ↦ hmom j
      _ = (N : ℝ) * ((2 * (m : ℝ)) ^ m * (D ^ 2) ^ m) := by simp
      _ ≤ (Real.exp 1) ^ m * ((2 * (m : ℝ)) ^ m * (D ^ 2) ^ m) := by gcongr
      _ = (2 * Real.exp 1 * D ^ 2 * (m : ℝ)) ^ m := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
  exact (le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity) hpow_bound).trans (by gcongr)

/-- For `2 ≤ N`, the (under standard Lean axioms) `ℓ_∞^N` embedding bound simplifies to
`k ≤ 6 * exp 1 * D ^ 2 * log N`. -/
theorem finrank_le_of_almost_euclidean_embedding_piLp_top_of_two_le
    {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ} (hN : 2 ≤ N) {D : ℝ} (hD : 0 < D)
    (T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜))
    (hT : ∀ a : EuclideanSpace 𝕜 (Fin k), ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ D * ‖a‖) :
    (k : ℝ) ≤ 6 * Real.exp 1 * D ^ 2 * Real.log (N : ℝ) := by
  have hlogN : (1 : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (show (2 : ℝ) ≤ N by exact_mod_cast hN)]
  have hbase := finrank_le_of_almost_euclidean_embedding_piLp_top (by omega : 1 ≤ N) hD T hT
  have hC : 0 ≤ 2 * Real.exp 1 * D ^ 2 := by positivity
  nlinarith

/-- **standard Lean axioms `ℓ_∞^N` logarithmic dimension upper bound (Banach–Mazur subspace
form).** Over
`𝕜 ∈ {ℝ, ℂ}`, every subspace `G ≤ ℓ_∞^N(𝕜)` (`1 ≤ N`) with
`banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))) G < D` (`1 < D`) satisfies
`finrank 𝕜 G ≤ 2 * exp 1 * D ^ 2 * (log N + 1)`. -/
theorem finrank_le_of_submodule_piLp_top_banachMazurDist_lt
    {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N) {D : ℝ} (hD : 1 < D)
    (G : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)))
    (hdist : banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))) G < D) :
    (finrank 𝕜 G : ℝ) ≤ 2 * Real.exp 1 * D ^ 2 * (Real.log (N : ℝ) + 1) := by
  have hne : Nonempty (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G)) ≃L[𝕜] G) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr
      (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := finrank 𝕜 G))
  obtain ⟨T, hT⟩ := exists_scaled_embedding_of_banachMazurDist_lt G hne hdist
  exact finrank_le_of_almost_euclidean_embedding_piLp_top hN (zero_lt_one.trans hD) T hT

/-- **Refutation of any polynomial dimension bound in Dvoretzky's theorem (in Lean with standard
axioms).** For every
`𝕜 ∈ {ℝ, ℂ}`, distortion bound `D > 1`, constant `c > 0`, and exponent `α > 0`, there exists
`N ≥ 2` such that `ℓ_∞^N(𝕜)` contains no subspace `G` with `c * N ^ α ≤ finrank 𝕜 G` and
`banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))) G < D`. -/
theorem not_forall_power_law_almost_euclidean_submodule_piLp_top
    {𝕜 : Type*} [RCLike 𝕜] {D c α : ℝ} (hD : 1 < D) (hc : 0 < c) (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧
      ¬ ∃ G : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)),
        c * (N : ℝ) ^ α ≤ finrank 𝕜 G ∧
        banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))) G < D := by
  set C := 2 * Real.exp 1 * D ^ 2; set β := α / 2
  have hC : 0 < C := by positivity
  have hβ : 0 < β := half_pos hα
  set K := C * (1 / β + 1) / c + 1
  have hK : 0 < K := by positivity
  set N : ℕ := max 2 (⌈K ^ β⁻¹⌉₊ + 1)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine ⟨N, le_max_left 2 _, ?_⟩
  rintro ⟨G, hG_dim, hG_dist⟩
  have hup := finrank_le_of_submodule_piLp_top_banachMazurDist_lt hN1 hD G hG_dist
  have hN_gt : K ^ β⁻¹ < (N : ℝ) := by
    have h2 : (⌈K ^ β⁻¹⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right 2 (⌈K ^ β⁻¹⌉₊ + 1)
    linarith [Nat.le_ceil (K ^ β⁻¹)]
  have hpow_gt : K < (N : ℝ) ^ β := by
    have := Real.rpow_lt_rpow (Real.rpow_nonneg hK.le _) hN_gt hβ
    rwa [← Real.rpow_mul hK.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one] at this
  have hlog_le : Real.log (N : ℝ) ≤ (1 / β) * (N : ℝ) ^ β := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos β)
    rw [Real.log_rpow hN_pos] at h1
    simpa [one_div, inv_mul_eq_div] using (le_div_iff₀' hβ).mpr (by linarith : β * Real.log N ≤ _)
  have hlog1_le : Real.log (N : ℝ) + 1 ≤ (1 / β + 1) * (N : ℝ) ^ β := by
    linarith [Real.one_le_rpow (Nat.one_le_cast.mpr hN1) hβ.le]
  have hNα : (N : ℝ) ^ α = (N : ℝ) ^ β * (N : ℝ) ^ β := by
    rw [← Real.rpow_add hN_pos]; congr 1; dsimp [β]; ring
  have hK_lt : C * (1 / β + 1) < c * (N : ℝ) ^ β :=
    (div_lt_iff₀' hc).mp (by dsimp [K] at hpow_gt; linarith)
  have hNb_pos : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hN_pos β
  have hstrict : C * (Real.log (N : ℝ) + 1) < c * (N : ℝ) ^ α :=
    calc C * (Real.log (N : ℝ) + 1)
        ≤ (C * (1 / β + 1)) * (N : ℝ) ^ β := by nlinarith
      _ < (c * (N : ℝ) ^ β) * (N : ℝ) ^ β := mul_lt_mul_of_pos_right hK_lt hNb_pos
      _ = c * (N : ℝ) ^ α := by rw [hNα]; ring
  linarith

/-- **Exact isometry (`ε = 0`) sharpness counterexample (under standard Lean axioms).** For every
`N : ℕ`, there is
no linear isometry `EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)`: the Euclidean
unit circle cannot be embedded isometrically into any finite-dimensional `ℓ_∞^N(ℝ)`. -/
theorem not_exists_linearIsometry_euclideanSpace_fin_two_piLp_top (N : ℕ) :
    ¬ Nonempty (EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)) := by
  rintro ⟨T⟩
  let θ : Fin (N + 1) → ℝ := fun r ↦ (r : ℝ) * Real.pi / ((N : ℝ) + 1)
  let u : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ WithLp.toLp 2 ![Real.cos (θ r), Real.sin (θ r)]
  have hu_norm : ∀ r, ‖u r‖ = 1 := fun r ↦ by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [u, Real.cos_sq_add_sin_sq]
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hnorm := T.norm_map (u 0)
    have hzero : T (u 0) = 0 := by ext i; exact Fin.elim0 i
    rw [hu_norm 0, hzero, norm_zero] at hnorm; norm_num at hnorm
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  have hmax : ∀ r, ∃ j : Fin N, |(T (u r)).ofLp j| = 1 := fun r ↦ by
    obtain ⟨j, -, hj⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin N ↦ ‖(T (u r)).ofLp i‖) Finset.univ_nonempty
    refine ⟨j, le_antisymm ?_ ?_⟩
    · simpa [Real.norm_eq_abs, T.norm_map, hu_norm] using PiLp.norm_apply_le (T (u r)) j
    · have hle : ‖T (u r)‖ ≤ ‖(T (u r)).ofLp j‖ := by
        rw [PiLp.norm_eq_ciSup]; exact ciSup_le fun i ↦ hj i (Finset.mem_univ i)
      simpa [Real.norm_eq_abs, T.norm_map, hu_norm] using hle
  choose f hf using hmax
  obtain ⟨r₁, r₂, hr_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  set j : Fin N := f r₁
  have hj₁ : |(T (u r₁)).ofLp j| = 1 := hf r₁
  have hj₂ : |(T (u r₂)).ofLp j| = 1 := by rw [hf_eq]; exact hf r₂
  let v : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(T (EuclideanSpace.single 0 1)).ofLp j,
      (T (EuclideanSpace.single 1 1)).ofLp j]
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 2), (T x).ofLp j = ⟪x, v⟫ := fun x ↦ by
    have hx : x = x.ofLp 0 • EuclideanSpace.single 0 (1 : ℝ) +
        x.ofLp 1 • EuclideanSpace.single 1 (1 : ℝ) := by ext i; fin_cases i <;> simp
    have hTx : (T x).ofLp j = x.ofLp 0 * (T (EuclideanSpace.single 0 1)).ofLp j +
        x.ofLp 1 * (T (EuclideanSpace.single 1 1)).ofLp j := by
      conv_lhs => rw [hx]; simp [map_add, map_smul]
    rw [hTx, PiLp.inner_apply, Fin.sum_univ_two]; simp [v, mul_comm]
  have hv_sq : ‖v‖ ^ 2 ≤ 1 := by
    have h1 : ‖v‖ ^ 2 ≤ ‖v‖ :=
      calc ‖v‖ ^ 2 = (T v).ofLp j := by rw [hcoord v, real_inner_self_eq_norm_sq]
        _ ≤ |(T v).ofLp j| := le_abs_self _
        _ ≤ ‖T v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T v) j
        _ = ‖v‖ := T.norm_map v
    nlinarith [norm_nonneg v]
  have hcol : ∀ r, |(T (u r)).ofLp j| = 1 → u r = ((T (u r)).ofLp j) • v := fun r hr ↦ by
    set s := (T (u r)).ofLp j
    have hs_sq : s ^ 2 = 1 := by rw [← sq_abs, hr, one_pow]
    have hsq : ‖u r - s • v‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      rw [norm_sub_sq_real, hu_norm r, inner_smul_right, ← hcoord (u r), norm_smul,
        Real.norm_eq_abs, hr, one_mul, one_pow]; nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  set s₁ := (T (u r₁)).ofLp j; set s₂ := (T (u r₂)).ofLp j
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := abs_eq zero_le_one |>.mp hj₁
  have hs₂ : s₂ = 1 ∨ s₂ = -1 := abs_eq zero_le_one |>.mp hj₂
  have hθ_range : ∀ r : Fin (N + 1), 0 ≤ θ r ∧ θ r < Real.pi := fun r ↦ by
    refine ⟨by dsimp [θ]; positivity, ?_⟩
    dsimp [θ]; rw [div_lt_iff₀ (by positivity)]
    have : (r : ℝ) < (N : ℝ) + 1 := by exact_mod_cast r.isLt
    nlinarith [Real.pi_pos]
  have hθ_ne : θ r₁ ≠ θ r₂ := fun h ↦ by
    have h1 : (r₁ : ℝ) * Real.pi = (r₂ : ℝ) * Real.pi := by
      simpa [θ, div_mul_cancel₀ _ (by positivity : ((N : ℝ) + 1) ≠ 0)] using
        congrArg (· * ((N : ℝ) + 1)) h
    exact hr_ne (Fin.ext (Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)))
  have hrel : u r₁ = (s₁ * s₂) • u r₂ := by
    rw [hcol r₁ hj₁, hcol r₂ hj₂, smul_smul, mul_assoc,
      show s₂ * s₂ = 1 by rcases hs₂ with h | h <;> simp [h], mul_one]
  have hcos : Real.cos (θ r₁) = (s₁ * s₂) * Real.cos (θ r₂) := by
    simpa [u] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hrel
  have hsin : Real.sin (θ r₁) = (s₁ * s₂) * Real.sin (θ r₂) := by
    simpa [u] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hrel
  rcases (show s₁ * s₂ = 1 ∨ s₁ * s₂ = -1 by
      rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2 <;> simp [h1, h2]) with hp | hn
  · rw [hp, one_mul] at hcos
    exact hθ_ne (Real.injOn_cos
      ⟨(hθ_range r₁).1, (hθ_range r₁).2.le⟩ ⟨(hθ_range r₂).1, (hθ_range r₂).2.le⟩ hcos)
  · rw [hn, neg_one_mul] at hsin
    have hs1 := Real.sin_nonneg_of_nonneg_of_le_pi (hθ_range r₁).1 (hθ_range r₁).2.le
    have hs2 := Real.sin_nonneg_of_nonneg_of_le_pi (hθ_range r₂).1 (hθ_range r₂).2.le
    have hzero : ∀ r, Real.sin (θ r) = 0 → θ r = 0 := fun r hs ↦
      (hθ_range r).1.eq_or_lt.elim Eq.symm fun hp ↦
        absurd hs (Real.sin_pos_of_pos_of_lt_pi hp (hθ_range r).2).ne'
    exact hθ_ne ((hzero r₁ (by linarith)).trans (hzero r₂ (by linarith)).symm)

end LInftySharpness

/-! ### Section 2: Gordon–Schechtman optimal `ε² log N` theorem and corollaries -/

section GordonSchechtman

/-- **Gordon–Schechtman optimal quantitative Dvoretzky theorem.** There
exists a universal constant `c > 0` such that for both `𝕜 ∈ {ℝ, ℂ}`, every finite-dimensional
normed space `F : Type u` over `𝕜` of positive dimension `N = finrank 𝕜 F`, and every
`ε ∈ (0, 1]`, there exists a subspace `G ≤ F` of dimension `finrank 𝕜 G ≥ c * ε ^ 2 * log N`
linearly isomorphic to `EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))` satisfying
`banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))) G < 1 + ε`.

References: Y. Gordon, *Some inequalities for Gaussian processes and applications*, Israel J. Math.
50 (1985), 265–289; G. Schechtman, *A remark concerning the dependence on `ε` in Dvoretzky's
theorem*, Geometric Aspects of Functional Analysis (1987–88), LNM 1376, 274–277. -/
theorem dvoretzky_gordon_schechtman.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (F : Type u) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
        [FiniteDimensional 𝕜 F], 0 < finrank 𝕜 F →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∃ G : Submodule 𝕜 F,
            c * ε ^ 2 * Real.log (finrank 𝕜 F) ≤ finrank 𝕜 G ∧
            Nonempty (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G)) ≃L[𝕜] G) ∧
            banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))) G < 1 + ε := by
  refine ⟨(10 ^ 10 : ℝ)⁻¹, by positivity, fun 𝕜 _ F _ _ _ hF ε hε hε1 ↦ ?_⟩
  set c : ℝ := (10 ^ 10 : ℝ)⁻¹
  set N : ℕ := finrank 𝕜 F
  by_cases hsmall : c * ε ^ 2 * Real.log (N : ℝ) ≤ 1
  · obtain ⟨G, hG1, ⟨e⟩, hdist⟩ := exists_isometric_line_submodule_of_finrank_pos (𝕜 := 𝕜) hF
    refine ⟨G, ?_, ?_, ?_⟩
    · rw [hG1]; simpa using hsmall
    · rw [hG1]; exact ⟨e.toContinuousLinearEquiv⟩
    · rw [hG1, hdist]; linarith
  push Not at hsmall
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    by_contra hle
    have : c * ε ^ 2 * Real.log (N : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hle)
    linarith
  have hlogN_gt : (10 ^ 10 : ℝ) < Real.log (N : ℝ) := by
    have h1 : (1 : ℝ) < c * 1 * Real.log (N : ℝ) := by nlinarith
    dsimp [c] at h1
    linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hF
  have hN_ge : 64 ≤ N := by
    have hexp_lt : (64 : ℝ) < N := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ < Real.exp (Real.log (N : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
        _ = (N : ℝ) := Real.exp_log hN_pos
    exact_mod_cast hexp_lt.le
  set m : ℕ := N / 4
  have hm : 0 < m := by omega
  have h4m : 4 * m ≤ N := by omega
  have hN_le_8m : (N : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast (show N ≤ 8 * m by omega)
  have hlogm_ge : Real.log (N : ℝ) / 2 ≤ Real.log (m : ℝ) := by
    have hlog8 : Real.log 8 ≤ 7 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (8 * (m : ℝ)) :=
      Real.log_le_log hN_pos hN_le_8m
    rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hm).ne'] at hlog_le
    linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  set k : ℕ := ⌈c * ε ^ 2 * Real.log (N : ℝ)⌉₊
  have hk_ge : c * ε ^ 2 * Real.log (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 0 < k := Nat.ceil_pos.mpr (by linarith)
  have hk_lt : (k : ℝ) < 2 * (c * ε ^ 2 * Real.log (N : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ c * ε ^ 2 * Real.log (N : ℝ))
    linarith
  set δ : ℝ := ε / (ε + 3)
  have hδ : 0 < δ := by positivity
  have hδ_ge : ε / 4 ≤ δ := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hdim : 24 * (k : ℝ) * Real.log 2 ≤ δ ^ 2 * Real.log (m : ℝ) / (131072 * Real.pi ^ 2) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
    have hden : 131072 * Real.pi ^ 2 ≤ 2097152 := by linarith
    have hδ2 : ε ^ 2 / 16 ≤ δ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ε / 4) hδ_ge 2
      linarith [show (ε / 4) ^ 2 = ε ^ 2 / 16 by ring]
    have hlhs : 24 * (k : ℝ) * Real.log 2 ≤ 48 * c * ε ^ 2 * Real.log (N : ℝ) := by
      calc 24 * (k : ℝ) * Real.log 2
          ≤ 24 * (k : ℝ) * 1 := by gcongr
        _ = 24 * (k : ℝ) := mul_one _
        _ ≤ 24 * (2 * (c * ε ^ 2 * Real.log (N : ℝ))) := by linarith
        _ = 48 * c * ε ^ 2 * Real.log (N : ℝ) := by ring
    have hrhs : ε ^ 2 * Real.log (N : ℝ) / 67108864 ≤
        δ ^ 2 * Real.log (m : ℝ) / (131072 * Real.pi ^ 2) := by
      calc ε ^ 2 * Real.log (N : ℝ) / 67108864
          = (ε ^ 2 / 16) * (Real.log (N : ℝ) / 2) / 2097152 := by ring
        _ ≤ δ ^ 2 * Real.log (m : ℝ) / 2097152 := by gcongr
        _ ≤ δ ^ 2 * Real.log (m : ℝ) / (131072 * Real.pi ^ 2) := by gcongr
    have hconst : 48 * c ≤ (67108864 : ℝ)⁻¹ := by dsimp [c]; norm_num
    have hprod : 48 * c * ε ^ 2 * Real.log (N : ℝ) ≤ ε ^ 2 * Real.log (N : ℝ) / 67108864 := by
      rw [div_eq_mul_inv]
      have hnn : 0 ≤ ε ^ 2 * Real.log (N : ℝ) := by positivity
      calc 48 * c * ε ^ 2 * Real.log (N : ℝ)
          = (48 * c) * (ε ^ 2 * Real.log (N : ℝ)) := by ring
        _ ≤ (67108864 : ℝ)⁻¹ * (ε ^ 2 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst hnn
        _ = ε ^ 2 * Real.log (N : ℝ) * (67108864 : ℝ)⁻¹ := mul_comm _ _
    exact hlhs.trans (hprod.trans hrhs)
  obtain ⟨J, hJ⟩ := exists_isMaxVolumeEllipsoid (𝕜 := 𝕜)
    (E := EuclideanSpace 𝕜 (Fin N)) (F := F) (by rw [finrank_euclideanSpace_fin])
  obtain ⟨v, hv_orth, hv_norm⟩ := hJ.exists_orthonormal_one_half_le_norm_apply_rclike
    (by rw [finrank_euclideanSpace_fin]; exact h4m)
  let U : EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    { toFun := fun a ↦ ∑ j : Fin m, a.ofLp j • v j
      map_add' := fun a b ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [PiLp.smul_apply, smul_assoc, ← Finset.smul_sum, RingHom.id_apply]
      norm_map' := fun a ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        change ‖∑ j : Fin m, a.ofLp j • v j‖ ^ 2 = ‖a‖ ^ 2
        conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
        apply RCLike.ofReal_injective (K := 𝕜)
        rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), hv_orth.inner_sum]
        simp [RCLike.conj_mul, RCLike.ofReal_pow] }
  let J₀ : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F :=
    (J : EuclideanSpace 𝕜 (Fin N) →L[𝕜] F).comp U.toContinuousLinearMap
  have hJ₀ : ‖J₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    calc ‖J₀ a‖ = ‖J (U a)‖ := rfl
      _ ≤ ‖(J : EuclideanSpace 𝕜 (Fin N) →L[𝕜] F)‖ * ‖U a‖ :=
          (J : EuclideanSpace 𝕜 (Fin N) →L[𝕜] F).le_opNorm (U a)
      _ ≤ 1 * ‖a‖ := by rw [U.norm_map]; gcongr; exact hJ.norm_le_one
  have hJ₀_basis : ∀ j : Fin m, (1 / 2 : ℝ) ≤ ‖J₀ (EuclideanSpace.single j (1 : 𝕜))‖ := fun j ↦ by
    have hU_single : U (EuclideanSpace.single j (1 : 𝕜)) = v j := by
      change ∑ i : Fin m, (EuclideanSpace.single j (1 : 𝕜)).ofLp i • v i = v j
      simp
    change (1 / 2 : ℝ) ≤ ‖J (U (EuclideanSpace.single j (1 : 𝕜)))‖
    rw [hU_single]
    exact hv_norm j
  obtain ⟨T, hT⟩ := exists_almost_euclidean_embedding_schechtman hm hk J₀ hJ₀ hJ₀_basis hδ hdim
  obtain ⟨G, _, hG_dim, hG_ne, hG_dist⟩ :=
    exists_submodule_banachMazurDist_lt_of_embedding_rclike hε T hT
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [hG_dim]; exact hk_ge
  · rw [hG_dim]; exact hG_ne
  · rw [hG_dim]; exact hG_dist

/-- **Gordon–Schechtman Dvoretzky theorem for arbitrary `ε > 0`.** Extends
`TauCeti.dvoretzky_gordon_schechtman` from `ε ∈ (0, 1]` to all `0 < ε` with dimension bound
`c * (min ε 1) ^ 2 * log (finrank 𝕜 F)`. -/
theorem exists_almost_euclidean_submodule_optimal_eps_pos.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (F : Type u) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
        [FiniteDimensional 𝕜 F], 0 < finrank 𝕜 F →
        ∀ ε : ℝ, 0 < ε →
          ∃ G : Submodule 𝕜 F,
            c * (min ε 1) ^ 2 * Real.log (finrank 𝕜 F) ≤ finrank 𝕜 G ∧
            Nonempty (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G)) ≃L[𝕜] G) ∧
            banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))) G < 1 + ε := by
  obtain ⟨c, hc, hdv⟩ := dvoretzky_gordon_schechtman.{u}
  refine ⟨c, hc, fun 𝕜 _ F _ _ _ hF ε hε ↦ ?_⟩
  obtain ⟨G, hdim, hEq, hd⟩ := hdv 𝕜 F hF (min ε 1) (lt_min hε one_pos) (min_le_right ε 1)
  exact ⟨G, hdim, hEq, hd.trans_le (by linarith [min_le_left ε 1])⟩

/-- Canonical coordinate zero-extension linear isometry
`EuclideanSpace 𝕜 (Fin k) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin m)` for `k ≤ m`. -/
private def euclideanSpaceCastLE {𝕜 : Type*} [RCLike 𝕜] {k m : ℕ} (hkm : k ≤ m) :
    EuclideanSpace 𝕜 (Fin k) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin m) where
  toLinearMap :=
    { toFun := fun a ↦ WithLp.toLp 2 (fun i : Fin m ↦ if h : (i : ℕ) < k then a.ofLp ⟨i, h⟩ else 0)
      map_add' := fun a b ↦ by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c a ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  norm_map' := fun a ↦ by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
    change (∑ i : Fin m, ‖(if h : (i : ℕ) < k then a.ofLp ⟨i, h⟩ else (0 : 𝕜))‖ ^ 2) = _
    have hsplit : (∑ i : Fin m, ‖(if h : (i : ℕ) < k then a.ofLp ⟨i, h⟩ else (0 : 𝕜))‖ ^ 2) =
        ∑ i ∈ Finset.univ.map (Fin.castLEEmb hkm),
          ‖(if h : (i : ℕ) < k then a.ofLp ⟨i, h⟩ else (0 : 𝕜))‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have hnot : ¬ (i : ℕ) < k := fun hlt ↦
        hi (Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [hnot]
    rw [hsplit, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.castLEEmb, j.isLt]

/-- **Gordon–Schechtman Dvoretzky theorem (two-sided linear embedding form).** For `𝕜 ∈ {ℝ, ℂ}`,
every finite-dimensional normed space `F : Type u` of positive dimension `N = finrank 𝕜 F`, and
every `0 < ε`, there exist `m ≥ c * (min ε 1) ^ 2 * log N` and a continuous linear embedding
`T : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F` satisfying `(1 - ε) * ‖a‖ ≤ ‖T a‖ ≤ (1 + ε) * ‖a‖` for all
`a : EuclideanSpace 𝕜 (Fin m)`. -/
theorem exists_almost_euclidean_embedding_optimal_eps.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (F : Type u) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
        [FiniteDimensional 𝕜 F], 0 < finrank 𝕜 F →
        ∀ ε : ℝ, 0 < ε →
          ∃ (m : ℕ) (T : EuclideanSpace 𝕜 (Fin m) →L[𝕜] F),
            c * (min ε 1) ^ 2 * Real.log (finrank 𝕜 F) ≤ m ∧
            ∀ a : EuclideanSpace 𝕜 (Fin m),
              (1 - ε) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * ‖a‖ := by
  obtain ⟨c, hc, hdv⟩ := exists_almost_euclidean_submodule_optimal_eps_pos.{u}
  refine ⟨c, hc, fun 𝕜 _ F _ _ _ hF ε hε ↦ ?_⟩
  obtain ⟨G, hdim, hne, hdist⟩ := hdv 𝕜 F hF ε hε
  obtain ⟨T, hT⟩ := exists_scaled_embedding_of_banachMazurDist_lt G hne hdist
  exact ⟨finrank 𝕜 G, T, hdim, fun a ↦ ⟨by nlinarith [(hT a).1, norm_nonneg a], (hT a).2⟩⟩

/-- **Gordon–Schechtman Dvoretzky theorem (prescribed-dimension embedding form).** For `𝕜 ∈ {ℝ, ℂ}`,
every finite-dimensional normed space `F : Type u` of positive dimension `N = finrank 𝕜 F`, every
`0 < ε`, and every `k : ℕ` with `k ≤ c * (min ε 1) ^ 2 * log N`, there exists a continuous linear
embedding `T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] F` satisfying
`(1 - ε) * ‖a‖ ≤ ‖T a‖ ≤ (1 + ε) * ‖a‖` for all `a : EuclideanSpace 𝕜 (Fin k)`. -/
theorem exists_almost_euclidean_embedding_of_le_optimal_eps.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (F : Type u) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
        [FiniteDimensional 𝕜 F], 0 < finrank 𝕜 F →
        ∀ ε : ℝ, 0 < ε →
          ∀ k : ℕ, (k : ℝ) ≤ c * (min ε 1) ^ 2 * Real.log (finrank 𝕜 F) →
            ∃ T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] F,
              ∀ a : EuclideanSpace 𝕜 (Fin k),
                (1 - ε) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * ‖a‖ := by
  obtain ⟨c, hc, hdv⟩ := exists_almost_euclidean_embedding_optimal_eps.{u}
  refine ⟨c, hc, fun 𝕜 _ F _ _ _ hF ε hε k hk ↦ ?_⟩
  obtain ⟨m, T, hm, hT⟩ := hdv 𝕜 F hF ε hε
  have hkm : k ≤ m := by exact_mod_cast hk.trans hm
  let ι := euclideanSpaceCastLE (𝕜 := 𝕜) hkm
  refine ⟨T.comp ι.toContinuousLinearMap, fun a ↦ ?_⟩
  simpa [ι.norm_map a] using hT (ι a)

/-- Every infinite-dimensional vector space over a division ring contains a finite-dimensional
subspace of any prescribed natural dimension `n`. -/
private lemma exists_submodule_finrank_eq_of_not_finiteDimensional_field
    {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (hX : ¬FiniteDimensional 𝕜 X) (n : ℕ) :
    ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ finrank 𝕜 F = n := by
  have hrank : (n : Cardinal) ≤ Module.rank 𝕜 X :=
    Cardinal.natCast_lt_aleph0.le.trans (by
      by_contra! hlt; exact hX (Module.rank_lt_aleph0_iff.mp hlt))
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
  exact ⟨Submodule.span 𝕜 (Set.range f), FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f),
    by rw [finrank_span_eq_card hf, Fintype.card_fin]⟩

/-- **Infinite-dimensional Dvoretzky theorem over `ℝ` and `ℂ`.** Every infinite-dimensional normed
space `X` over `𝕜 ∈ {ℝ, ℂ}` contains, for every `k : ℕ` and `0 < ε`, a `k`-dimensional subspace
`G ≤ X` linearly isomorphic to `EuclideanSpace 𝕜 (Fin k)` satisfying
`banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin k)) G < 1 + ε`. -/
theorem exists_almost_euclidean_submodule_rclike_of_not_finiteDimensional
    {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : ¬FiniteDimensional 𝕜 X) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Submodule 𝕜 X, FiniteDimensional 𝕜 G ∧ finrank 𝕜 G = k ∧
      Nonempty (EuclideanSpace 𝕜 (Fin k) ≃L[𝕜] G) ∧
      banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin k)) G < 1 + ε := by
  obtain ⟨c, hc, hdv⟩ := dvoretzky_gordon_schechtman
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  set N : ℕ := max 1 ⌈Real.exp ((k : ℝ) / (c * δ ^ 2))⌉₊
  obtain ⟨F, hF_fin, hF_dim⟩ := exists_submodule_finrank_eq_of_not_finiteDimensional_field hX N
  obtain ⟨G₀, hG₀_dim, hG₀_ne, hG₀_dist⟩ :=
    hdv 𝕜 F (by rw [hF_dim]; exact lt_of_lt_of_le one_pos (le_max_left 1 _)) δ hδ (min_le_right ε 1)
  set m := finrank 𝕜 G₀
  have hk_le_m : k ≤ m := by
    have hlog_ge : (k : ℝ) / (c * δ ^ 2) ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp ((k : ℝ) / (c * δ ^ 2))]
      exact Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
    have hk_real : (k : ℝ) ≤ (m : ℝ) := by
      rw [hF_dim] at hG₀_dim
      exact ((div_le_iff₀' (by positivity : 0 < c * δ ^ 2)).mp hlog_ge).trans hG₀_dim
    exact_mod_cast hk_real
  obtain ⟨e, he⟩ := banachMazurDist_lt_iff.mp hG₀_dist
  let ι := euclideanSpaceCastLE (𝕜 := 𝕜) hk_le_m
  let S : EuclideanSpace 𝕜 (Fin k) →L[𝕜] X :=
    F.subtypeL.comp (G₀.subtypeL.comp
      ((e : EuclideanSpace 𝕜 (Fin m) →L[𝕜] G₀).comp ι.toContinuousLinearMap))
  have hS_inj : Function.Injective S :=
    Subtype.val_injective.comp (Subtype.val_injective.comp (e.injective.comp ι.injective))
  let G : Submodule 𝕜 X := LinearMap.range (S : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] X)
  let e₀ : EuclideanSpace 𝕜 (Fin k) ≃ₗ[𝕜] G :=
    LinearEquiv.ofInjective (S : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] X) hS_inj
  have he₀_norm : ∀ a, ‖e₀ a‖ = ‖e (ι a)‖ := fun a ↦ by
    change ‖(S a : X)‖ = ‖e (ι a)‖; simp [S, Submodule.norm_coe]
  have hto : ∀ a, ‖e₀ a‖ ≤ ‖(e : EuclideanSpace 𝕜 (Fin m) →L[𝕜] G₀)‖ * ‖a‖ := fun a ↦ by
    rw [he₀_norm, ← ι.norm_map a]; exact (e : EuclideanSpace 𝕜 (Fin m) →L[𝕜] G₀).le_opNorm (ι a)
  have hinv : ∀ y : G, ‖e₀.symm y‖ ≤ ‖(e.symm : G₀ →L[𝕜] EuclideanSpace 𝕜 (Fin m))‖ * ‖y‖ := by
    intro y; obtain ⟨a, rfl⟩ := e₀.surjective y
    rw [LinearEquiv.symm_apply_apply, he₀_norm, ← ι.norm_map a]
    simpa using (e.symm : G₀ →L[𝕜] EuclideanSpace 𝕜 (Fin m)).le_opNorm (e (ι a))
  let eG : EuclideanSpace 𝕜 (Fin k) ≃L[𝕜] G :=
    e₀.toContinuousLinearEquivOfBounds
      ‖(e : EuclideanSpace 𝕜 (Fin m) →L[𝕜] G₀)‖
      ‖(e.symm : G₀ →L[𝕜] EuclideanSpace 𝕜 (Fin m))‖ hto hinv
  have hG_dist : banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin k)) G < 1 + ε := by
    have h1 := ContinuousLinearMap.opNorm_le_bound (eG : EuclideanSpace 𝕜 (Fin k) →L[𝕜] G)
      (norm_nonneg _) hto
    have h2 := ContinuousLinearMap.opNorm_le_bound (eG.symm : G →L[𝕜] EuclideanSpace 𝕜 (Fin k))
      (norm_nonneg _) hinv
    calc banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin k)) G
        ≤ ‖(eG : EuclideanSpace 𝕜 (Fin k) →L[𝕜] G)‖ *
            ‖(eG.symm : G →L[𝕜] EuclideanSpace 𝕜 (Fin k))‖ := banachMazurDist_le eG
      _ ≤ ‖(e : EuclideanSpace 𝕜 (Fin m) →L[𝕜] G₀)‖ *
            ‖(e.symm : G₀ →L[𝕜] EuclideanSpace 𝕜 (Fin m))‖ := by gcongr
      _ < 1 + δ := he
      _ ≤ 1 + ε := by linarith [min_le_left ε 1]
  exact ⟨G, e₀.finiteDimensional, by rw [← e₀.finrank_eq, finrank_euclideanSpace_fin], ⟨eG⟩,
    hG_dist⟩

/-- **Unified real and complex Dvoretzky finite representability theorem.** Over `𝕜 ∈ {ℝ, ℂ}`,
every inner product space `H` is finitely representable in every infinite-dimensional normed space
`X` (extending `TauCeti.finitelyRepresentable_of_innerProductSpace` from `ℝ` to both `ℝ` and `ℂ`).
-/
theorem finitelyRepresentable_of_innerProductSpace_rclike
    {𝕜 : Type} [RCLike 𝕜] {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : ¬FiniteDimensional 𝕜 X) :
    FinitelyRepresentable 𝕜 H X := by
  rw [finitelyRepresentable_iff_banachMazurDist_lt]
  intro S _ ε hε
  let U : S ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 S)) := (stdOrthonormalBasis 𝕜 S).repr
  obtain ⟨G, _, _, ⟨e⟩, hdist⟩ :=
    exists_almost_euclidean_submodule_rclike_of_not_finiteDimensional hX (finrank 𝕜 S) hε
  exact ⟨G, ⟨U.toContinuousLinearEquiv.trans e⟩, by rwa [U.banachMazurDist_congr_left]⟩

end GordonSchechtman

end TauCeti

end
