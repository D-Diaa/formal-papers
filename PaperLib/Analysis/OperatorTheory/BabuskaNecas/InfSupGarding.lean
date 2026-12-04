module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Banach–Nečas–Babuška Isomorphism, Sesquilinear Lax–Milgram, and Gårding–Fredholm Alternative

This module establishes the foundational real and complex Banach-space theory of bounded bilinear
and sesquilinear forms via the trial inf–sup condition, adjoint nondegeneracy, and compact Gårding
shifts:

1. **Inf–sup condition and adjoint nondegeneracy**: `HasInfSupConstant` and
   `HasAdjointNondegeneracy` for bounded bilinear forms `b : U →L[𝕜] StrongDual 𝕜 V` over
   `[RCLike 𝕜]`, together with dual supremum characterizations
   `‖b u‖ = sSup {‖b u v‖ / ‖v‖ | v ≠ 0}` and closed-range / injectivity consequences.
2. **Banach–Nečas–Babuška Isomorphism Theorem**: on Banach spaces `U` and reflexive `V` over
   `[RCLike 𝕜]`, `b` induces a topological linear isomorphism `B : U ≃L[𝕜] StrongDual 𝕜 V` with
   `‖B⁻¹‖ ≤ α⁻¹` if and only if `b` satisfies `HasInfSupConstant b α` and
   `HasAdjointNondegeneracy b` (`babuska_necas_isomorphism`, `babuskaNecasEquiv`,
   `babuska_necas_inverse_norm_le`).
3. **Sesquilinear Lax–Milgram Theorem**: derived as a direct corollary of Banach–Nečas–Babuška
   on any real or complex Hilbert space `H` for bounded sesquilinear forms
   `a : H →L⋆[𝕜] StrongDual 𝕜 H` satisfying `α * ‖u‖ ^ 2 ≤ ‖a u u‖`
   (`sesquilinear_lax_milgram_equiv`, `sesquilinear_lax_milgram_existsUnique`).
4. **Gårding-coercive Fredholm alternative**: on Hilbert spaces `V, H` over `[RCLike 𝕜]` with a
   compact pivot map `ι : V →L[𝕜] H`, any bounded sesquilinear form satisfying Gårding's inequality
   `α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + c₀ * ‖ι u‖ ^ 2` induces a Fredholm operator of index `0`, so
   uniqueness is equivalent to existence and unique solvability for every right-hand side
   (`garding_coercive_fredholm_alternative`).
5. **Non-vacuity and separation witnesses**: complex indefinite non-coercive forms, degenerate
   forms, non-Hermitian coercive sesquilinear forms on `EuclideanSpace ℂ (Fin 2)`, and
   infinite-dimensional Gårding-coercive (both invertible and singular) witnesses on `ℓ²(ℕ, ℂ)`.

## Main declarations

- `Analysis.BabuskaNecas.HasInfSupConstant`, `Analysis.BabuskaNecas.HasAdjointNondegeneracy`,
  `Analysis.BabuskaNecas.norm_apply_eq_sSup_div_norm`,
  `Analysis.BabuskaNecas.hasInfSupConstant_iff_sSup_div_norm`,
  `Analysis.BabuskaNecas.hasAdjointNondegeneracy_iff_ker_flip_eq_bot`.
- `Analysis.BabuskaNecas.babuskaNecasEquiv`,
  `Analysis.BabuskaNecas.babuska_necas_inverse_norm_le`,
  `Analysis.BabuskaNecas.babuska_necas_isomorphism`,
  `Analysis.BabuskaNecas.babuska_necas_isInvertible_iff`.
- `Analysis.BabuskaNecas.hilbert_surjective_inclusionInDoubleDual`,
  `Analysis.BabuskaNecas.sesquilinearOp`,
  `Analysis.BabuskaNecas.sesquilinear_lax_milgram_equiv`,
  `Analysis.BabuskaNecas.sesquilinear_lax_milgram_existsUnique`.
- `Analysis.BabuskaNecas.garding_coercive_fredholm_alternative`,
  `Analysis.BabuskaNecas.garding_coercive_real_isFredholm_index_zero`.
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace NNReal

namespace Analysis.BabuskaNecas

/-! ### 1. Inf–Sup Condition and Adjoint Nondegeneracy -/

section NormedForms

variable {𝕜 U V : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup U] [NormedSpace 𝕜 U]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A bounded bilinear form `b : U →L[𝕜] StrongDual 𝕜 V` satisfies the trial inf–sup condition
with constant `α` if `0 < α` and `α * ‖u‖ ≤ ‖b u‖` for every `u : U`. -/
def HasInfSupConstant (b : U →L[𝕜] StrongDual 𝕜 V) (α : ℝ) : Prop :=
  0 < α ∧ ∀ u : U, α * ‖u‖ ≤ ‖b u‖

/-- Definitional unfolding of `Analysis.BabuskaNecas.HasInfSupConstant`. -/
lemma hasInfSupConstant_def (b : U →L[𝕜] StrongDual 𝕜 V) (α : ℝ) :
    HasInfSupConstant b α = (0 < α ∧ ∀ u : U, α * ‖u‖ ≤ ‖b u‖) := by rfl

/-- Characterization of `Analysis.BabuskaNecas.HasInfSupConstant`. -/
@[simp, grind =]
lemma hasInfSupConstant_iff {b : U →L[𝕜] StrongDual 𝕜 V} {α : ℝ} :
    HasInfSupConstant b α ↔ 0 < α ∧ ∀ u : U, α * ‖u‖ ≤ ‖b u‖ := by rfl

/-- Positivity of the inf–sup constant. -/
lemma HasInfSupConstant.pos {b : U →L[𝕜] StrongDual 𝕜 V} {α : ℝ}
    (h : HasInfSupConstant b α) : 0 < α := h.1

/-- Lower bound `α * ‖u‖ ≤ ‖b u‖` from `HasInfSupConstant`. -/
lemma HasInfSupConstant.mul_norm_le {b : U →L[𝕜] StrongDual 𝕜 V} {α : ℝ}
    (h : HasInfSupConstant b α) (u : U) : α * ‖u‖ ≤ ‖b u‖ := h.2 u

/-- Monotonicity of `HasInfSupConstant` in the positive stability constant. -/
lemma HasInfSupConstant.mono {b : U →L[𝕜] StrongDual 𝕜 V} {α₁ α₂ : ℝ}
    (h : HasInfSupConstant b α₂) (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    HasInfSupConstant b α₁ :=
  ⟨hα₁, fun u ↦ (mul_le_mul_of_nonneg_right hle (norm_nonneg u)).trans (h.mul_norm_le u)⟩

/-- A bounded bilinear form `b : U →L[𝕜] StrongDual 𝕜 V` satisfies adjoint nondegeneracy if
`v = 0` is the only test vector annihilated by all trial functionals `b u`. -/
def HasAdjointNondegeneracy (b : U →L[𝕜] StrongDual 𝕜 V) : Prop :=
  ∀ v : V, (∀ u : U, b u v = 0) → v = 0

/-- Definitional unfolding of `Analysis.BabuskaNecas.HasAdjointNondegeneracy`. -/
lemma hasAdjointNondegeneracy_def (b : U →L[𝕜] StrongDual 𝕜 V) :
    HasAdjointNondegeneracy b = (∀ v : V, (∀ u : U, b u v = 0) → v = 0) := by rfl

/-- Characterization of `Analysis.BabuskaNecas.HasAdjointNondegeneracy`. -/
@[simp, grind =]
lemma hasAdjointNondegeneracy_iff {b : U →L[𝕜] StrongDual 𝕜 V} :
    HasAdjointNondegeneracy b ↔ ∀ v : V, (∀ u : U, b u v = 0) → v = 0 := by rfl

/-- Adjoint nondegeneracy is equivalent to triviality of the kernel of the flipped form
`b.flip : V →L[𝕜] StrongDual 𝕜 U`. -/
theorem hasAdjointNondegeneracy_iff_ker_flip_eq_bot {b : U →L[𝕜] StrongDual 𝕜 V} :
    HasAdjointNondegeneracy b ↔ LinearMap.ker (b.flip : V →ₗ[𝕜] StrongDual 𝕜 U) = ⊥ := by
  rw [hasAdjointNondegeneracy_iff, Submodule.eq_bot_iff]
  constructor
  · intro hnd v hv
    exact hnd v fun u ↦ by
      have h0 : b.flip v = 0 := by simpa using hv
      simpa [ContinuousLinearMap.flip_apply] using DFunLike.congr_fun h0 u
  · intro hker v hv
    apply hker
    change b.flip v = 0
    ext u
    simpa [ContinuousLinearMap.flip_apply] using hv u

end NormedForms

section InfSupSupremum

variable {𝕜 U V : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Dual-norm supremum representation `‖b u‖ = sup_{v ≠ 0} ‖b u v‖ / ‖v‖` for a bounded
bilinear form `b : U →L[𝕜] StrongDual 𝕜 V` on a normed space `V`. -/
theorem norm_apply_eq_sSup_div_norm (b : U →L[𝕜] StrongDual 𝕜 V) (u : U) :
    ‖b u‖ = sSup ((fun v : V ↦ ‖b u v‖ / ‖v‖) '' {v : V | v ≠ 0}) := by
  by_cases hsub : Subsingleton V
  · have hemp : {v : V | v ≠ 0} = ∅ := by
      ext v
      simp [Subsingleton.elim v 0]
    have hzero : b u = 0 := by
      ext v
      simp [Subsingleton.elim v 0]
    simp [hemp, hzero]
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hne : ((fun v : V ↦ ‖b u v‖ / ‖v‖) '' {v : V | v ≠ 0}).Nonempty :=
      ⟨‖b u v₀‖ / ‖v₀‖, v₀, hv₀, rfl⟩
    have hbdd : BddAbove ((fun v : V ↦ ‖b u v‖ / ‖v‖) '' {v : V | v ≠ 0}) := by
      refine ⟨‖b u‖, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mpr ((b u).le_opNorm v)
    refine le_antisymm ?_ ?_
    · refine (b u).opNorm_le_bound ?_ fun v ↦ ?_
      · exact le_trans (div_nonneg (norm_nonneg _) (norm_nonneg _))
          (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)
      · by_cases hv : v = 0
        · simp [hv]
        · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          exact (div_le_iff₀ hvpos).mp (le_csSup hbdd ⟨v, hv, rfl⟩)
    · refine csSup_le hne ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mpr ((b u).le_opNorm v)

/-- Reformulation of `HasInfSupConstant` using the classical supremum
`sup_{v ≠ 0} ‖b u v‖ / ‖v‖`. -/
theorem hasInfSupConstant_iff_sSup_div_norm {b : U →L[𝕜] StrongDual 𝕜 V} {α : ℝ} :
    HasInfSupConstant b α ↔
      0 < α ∧ ∀ u : U, α * ‖u‖ ≤ sSup ((fun v : V ↦ ‖b u v‖ / ‖v‖) '' {v : V | v ≠ 0}) := by
  simp_rw [hasInfSupConstant_iff, ← norm_apply_eq_sSup_div_norm]

end InfSupSupremum

section InjectivityAndClosedRange

variable {𝕜 U V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The trial inf–sup bound yields antilipschitzness with constant `α⁻¹`. -/
theorem HasInfSupConstant.antilipschitzWith {b : U →L[𝕜] StrongDual 𝕜 V} {α : ℝ}
    (h : HasInfSupConstant b α) : AntilipschitzWith α⁻¹.toNNReal b := by
  refine b.antilipschitz_of_bound fun u ↦ ?_
  rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr h.pos.le), le_inv_mul_iff₀ h.pos]
  exact h.mul_norm_le u

/-- The trial inf–sup condition implies `ker b = ⊥`. -/
theorem HasInfSupConstant.ker_eq_bot {b : U →L[𝕜] StrongDual 𝕜 V} {α : ℝ}
    (h : HasInfSupConstant b α) : LinearMap.ker (b : U →ₗ[𝕜] StrongDual 𝕜 V) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hbu : b u = 0 := by simpa using hu
  have hle : α * ‖u‖ ≤ 0 := by simpa [hbu] using h.mul_norm_le u
  have hzero : ‖u‖ ≤ 0 := nonpos_of_mul_nonpos_right hle h.pos
  exact norm_eq_zero.mp (le_antisymm hzero (norm_nonneg u))

/-- The trial inf–sup condition implies injectivity of `b : U →L[𝕜] StrongDual 𝕜 V`. -/
theorem HasInfSupConstant.injective {b : U →L[𝕜] StrongDual 𝕜 V} {α : ℝ}
    (h : HasInfSupConstant b α) : Function.Injective b :=
  LinearMap.ker_eq_bot.mp h.ker_eq_bot

/-- On a Banach trial space `U`, the trial inf–sup condition implies that `range b` is closed in
`StrongDual 𝕜 V`. -/
theorem HasInfSupConstant.isClosed_range [CompleteSpace U] {b : U →L[𝕜] StrongDual 𝕜 V} {α : ℝ}
    (h : HasInfSupConstant b α) :
    IsClosed (LinearMap.range (b : U →ₗ[𝕜] StrongDual 𝕜 V) : Set (StrongDual 𝕜 V)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq ℓ hmem htend
  choose u hu using hmem
  have hbu : Filter.Tendsto (fun n ↦ b (u n)) Filter.atTop (nhds ℓ) := by
    have hseq : (fun n ↦ b (u n)) = seq := funext hu
    rwa [hseq]
  have hcauchy_b : CauchySeq (fun n ↦ b (u n)) := hbu.cauchySeq
  have hcauchy_u : CauchySeq u := by
    rw [Metric.cauchySeq_iff] at hcauchy_b ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_b (α * ε) (mul_pos h.pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : ‖b (u m - u n)‖ < α * ε := by
      simpa [dist_eq_norm, map_sub] using hN m hm n hn
    have hle : α * ‖u m - u n‖ < α * ε := (h.mul_norm_le (u m - u n)).trans_lt hdist
    simpa [dist_eq_norm] using lt_of_mul_lt_mul_left hle h.pos.le
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  have hlim : b u₀ = ℓ :=
    tendsto_nhds_unique (b.continuous.continuousAt.tendsto.comp hu₀) hbu
  exact ⟨u₀, hlim⟩

end InjectivityAndClosedRange

/-! ### 2. Banach–Nečas–Babuška Isomorphism Theorem -/

section BanachNecasBabuska

variable {𝕜 U V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- On Banach spaces `U` and reflexive `V`, the trial inf–sup condition and adjoint nondegeneracy
imply surjectivity of `b : U →L[𝕜] StrongDual 𝕜 V`. -/
theorem HasInfSupConstant.range_eq_top {b : U →L[𝕜] StrongDual 𝕜 V} {α : ℝ}
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V))
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b) :
    LinearMap.range (b : U →ₗ[𝕜] StrongDual 𝕜 V) = ⊤ := by
  let R : Submodule 𝕜 (StrongDual 𝕜 V) := LinearMap.range (b : U →ₗ[𝕜] StrongDual 𝕜 V)
  have _ : IsClosed (R : Set (StrongDual 𝕜 V)) := hα.isClosed_range
  let _ : NormedAddCommGroup (StrongDual 𝕜 V ⧸ R) := Submodule.Quotient.normedAddCommGroup R
  let _ : NormedSpace 𝕜 (StrongDual 𝕜 V ⧸ R) := Submodule.Quotient.normedSpace R 𝕜
  let mkQCLM : StrongDual 𝕜 V →L[𝕜] StrongDual 𝕜 V ⧸ R :=
    R.mkQ.mkContinuous 1 fun x ↦ by
      simpa [one_mul] using Submodule.Quotient.norm_mk_le R x
  rw [Submodule.eq_top_iff']
  intro ℓ
  by_contra hnot
  have hq_ne : (Submodule.Quotient.mk ℓ : StrongDual 𝕜 V ⧸ R) ≠ 0 := by
    intro h0
    exact hnot ((Submodule.Quotient.mk_eq_zero R).mp h0)
  have hq_norm_ne : ‖(Submodule.Quotient.mk ℓ : StrongDual 𝕜 V ⧸ R)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hq_ne
  obtain ⟨ψ, -, hψ_val⟩ := exists_dual_vector (𝕜 := 𝕜)
    (Submodule.Quotient.mk ℓ : StrongDual 𝕜 V ⧸ R) hq_norm_ne
  let Φ : StrongDual 𝕜 (StrongDual 𝕜 V) := ψ.comp mkQCLM
  obtain ⟨v, hv⟩ := hV Φ
  have hv_zero : v = 0 := by
    refine hnd v fun u ↦ ?_
    have hbu : b u ∈ R := ⟨u, rfl⟩
    calc b u v = NormedSpace.inclusionInDoubleDual 𝕜 V v (b u) := rfl
      _ = Φ (b u) := by rw [hv]
      _ = ψ (Submodule.Quotient.mk (b u)) := rfl
      _ = ψ 0 := by rw [(Submodule.Quotient.mk_eq_zero R).mpr hbu]
      _ = 0 := map_zero ψ
  have hΦ_zero : Φ ℓ = 0 := by
    calc Φ ℓ = NormedSpace.inclusionInDoubleDual 𝕜 V v ℓ := by rw [hv]
      _ = ℓ v := rfl
      _ = 0 := by rw [hv_zero, map_zero]
  have hΦ_ne : Φ ℓ ≠ 0 := by
    change ψ (Submodule.Quotient.mk ℓ) ≠ 0
    rw [hψ_val]
    exact_mod_cast hq_norm_ne
  exact hΦ_ne hΦ_zero

/-- **Banach–Nečas–Babuška Continuous Linear Equivalence.** For a bounded bilinear form
`b : U →L[𝕜] StrongDual 𝕜 V` on a Banach space `U` and a reflexive Banach space `V`, trial
inf–sup stability and adjoint nondegeneracy upgrade `b` to a topological linear isomorphism
`U ≃L[𝕜] StrongDual 𝕜 V`. -/
def babuskaNecasEquiv (b : U →L[𝕜] StrongDual 𝕜 V)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ}
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b) :
    U ≃L[𝕜] StrongDual 𝕜 V :=
  ContinuousLinearEquiv.ofBijective b hα.ker_eq_bot (hα.range_eq_top hV hnd)

/-- Definitional unfolding of `Analysis.BabuskaNecas.babuskaNecasEquiv`. -/
lemma babuskaNecasEquiv_def (b : U →L[𝕜] StrongDual 𝕜 V)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ}
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b) :
    babuskaNecasEquiv b hV hα hnd =
      ContinuousLinearEquiv.ofBijective b hα.ker_eq_bot (hα.range_eq_top hV hnd) := by rfl

/-- Forward application of `babuskaNecasEquiv` agrees with `b`. -/
@[simp, grind =]
lemma babuskaNecasEquiv_apply (b : U →L[𝕜] StrongDual 𝕜 V)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ}
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b) (u : U) :
    babuskaNecasEquiv b hV hα hnd u = b u := by rfl

/-- The underlying continuous linear map of `babuskaNecasEquiv` is `b`. -/
@[simp]
lemma coe_babuskaNecasEquiv (b : U →L[𝕜] StrongDual 𝕜 V)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ}
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b) :
    (babuskaNecasEquiv b hV hα hnd : U →L[𝕜] StrongDual 𝕜 V) = b := by
  ext u v
  rfl

/-- Applying `b` to the inverse solution `(babuskaNecasEquiv b hV hα hnd).symm ℓ` recovers `ℓ`. -/
@[simp, grind =]
lemma apply_babuskaNecasEquiv_symm (b : U →L[𝕜] StrongDual 𝕜 V)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ}
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b)
    (ℓ : StrongDual 𝕜 V) (v : V) :
    b ((babuskaNecasEquiv b hV hα hnd).symm ℓ) v = ℓ v := by
  have h := (babuskaNecasEquiv b hV hα hnd).apply_symm_apply ℓ
  exact DFunLike.congr_fun h v

/-- Uniqueness characterization of solutions to `∀ v, b u v = ℓ v`. -/
theorem eq_babuskaNecasEquiv_symm {b : U →L[𝕜] StrongDual 𝕜 V}
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ}
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b)
    {ℓ : StrongDual 𝕜 V} {u : U} (hu : ∀ v : V, b u v = ℓ v) :
    u = (babuskaNecasEquiv b hV hα hnd).symm ℓ := by
  apply (babuskaNecasEquiv b hV hα hnd).injective
  ext v
  simp [hu v]

/-- Existence and uniqueness of weak solutions under the Banach–Nečas–Babuška conditions. -/
theorem existsUnique_of_hasInfSupConstant {b : U →L[𝕜] StrongDual 𝕜 V}
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ}
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b) (ℓ : StrongDual 𝕜 V) :
    ∃! u : U, ∀ v : V, b u v = ℓ v :=
  ⟨(babuskaNecasEquiv b hV hα hnd).symm ℓ,
    apply_babuskaNecasEquiv_symm b hV hα hnd ℓ,
    fun _ hu ↦ eq_babuskaNecasEquiv_symm hV hα hnd hu⟩

/-- Pointwise stability estimate `‖B⁻¹ ℓ‖ ≤ α⁻¹ * ‖ℓ‖` for the Banach–Nečas–Babuška inverse. -/
theorem babuska_necas_inverse_apply_norm_le (b : U →L[𝕜] StrongDual 𝕜 V)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ}
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b) (ℓ : StrongDual 𝕜 V) :
    ‖(babuskaNecasEquiv b hV hα hnd).symm ℓ‖ ≤ α⁻¹ * ‖ℓ‖ := by
  have hle := hα.mul_norm_le ((babuskaNecasEquiv b hV hα hnd).symm ℓ)
  have heq : b ((babuskaNecasEquiv b hV hα hnd).symm ℓ) = ℓ :=
    (babuskaNecasEquiv b hV hα hnd).apply_symm_apply ℓ
  rw [heq] at hle
  calc ‖(babuskaNecasEquiv b hV hα hnd).symm ℓ‖
      = α⁻¹ * (α * ‖(babuskaNecasEquiv b hV hα hnd).symm ℓ‖) := by
        rw [inv_mul_cancel_left₀ hα.pos.ne']
    _ ≤ α⁻¹ * ‖ℓ‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.pos.le)

/-- Operator-norm bound `‖B⁻¹‖ ≤ α⁻¹` for the Banach–Nečas–Babuška inverse isomorphism. -/
theorem babuska_necas_inverse_norm_le (b : U →L[𝕜] StrongDual 𝕜 V)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ}
    (hα : HasInfSupConstant b α) (hnd : HasAdjointNondegeneracy b) :
    ‖(babuskaNecasEquiv b hV hα hnd).symm.toContinuousLinearMap‖ ≤ α⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.pos.le)
    (babuska_necas_inverse_apply_norm_le b hV hα hnd)

/-- **Banach–Nečas–Babuška Isomorphism Theorem.** For a bounded bilinear form
`b : U →L[𝕜] StrongDual 𝕜 V` on a Banach space `U` and a reflexive Banach space `V` over
`[RCLike 𝕜]`, and any `α > 0`, `b` induces a topological linear isomorphism
`B : U ≃L[𝕜] StrongDual 𝕜 V` with `‖B⁻¹‖ ≤ α⁻¹` if and only if `b` satisfies `HasInfSupConstant b α`
and `HasAdjointNondegeneracy b`. -/
theorem babuska_necas_isomorphism (b : U →L[𝕜] StrongDual 𝕜 V)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) {α : ℝ} (hα : 0 < α) :
    (∃ B : U ≃L[𝕜] StrongDual 𝕜 V,
      (B : U →L[𝕜] StrongDual 𝕜 V) = b ∧
      ‖B.symm.toContinuousLinearMap‖ ≤ α⁻¹) ↔
    HasInfSupConstant b α ∧ HasAdjointNondegeneracy b := by
  constructor
  · rintro ⟨B, hB, hnorm⟩
    refine ⟨⟨hα, fun u ↦ ?_⟩, fun v hv ↦ ?_⟩
    · have hBu : B u = b u := DFunLike.congr_fun hB u
      have hu : ‖u‖ ≤ α⁻¹ * ‖b u‖ := by
        calc ‖u‖ = ‖B.symm (B u)‖ := by simp
          _ = ‖B.symm.toContinuousLinearMap (b u)‖ := by rw [hBu]; rfl
          _ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖b u‖ :=
            B.symm.toContinuousLinearMap.le_opNorm (b u)
          _ ≤ α⁻¹ * ‖b u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      calc α * ‖u‖ ≤ α * (α⁻¹ * ‖b u‖) := mul_le_mul_of_nonneg_left hu hα.le
        _ = ‖b u‖ := by rw [mul_inv_cancel_left₀ hα.ne']
    · by_contra hv_ne
      obtain ⟨ℓ, -, hℓv⟩ := exists_dual_vector (𝕜 := 𝕜) v (norm_ne_zero_iff.mpr hv_ne)
      obtain ⟨u, hu⟩ := B.surjective ℓ
      have hbu : b u = ℓ := by
        rw [← hB]
        exact hu
      have h0 : ℓ v = 0 := by
        rw [← hbu]
        exact hv u
      rw [hℓv] at h0
      exact (norm_ne_zero_iff.mpr hv_ne) (by exact_mod_cast h0)
  · rintro ⟨hinf, hnd⟩
    exact ⟨babuskaNecasEquiv b hV hinf hnd,
      coe_babuskaNecasEquiv b hV hinf hnd,
      babuska_necas_inverse_norm_le b hV hinf hnd⟩

/-- Qualitative Banach–Nečas–Babuška invertibility equivalence: `b : U →L[𝕜] StrongDual 𝕜 V` is
invertible if and only if it satisfies the trial inf–sup condition for some `α > 0` and is
adjoint-nondegenerate. -/
theorem babuska_necas_isInvertible_iff (b : U →L[𝕜] StrongDual 𝕜 V)
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 V)) :
    b.IsInvertible ↔ (∃ α : ℝ, HasInfSupConstant b α) ∧ HasAdjointNondegeneracy b := by
  constructor
  · rintro ⟨B, hB⟩
    have hαpos : 0 < (‖B.symm.toContinuousLinearMap‖ + 1)⁻¹ := by positivity
    have hle : ‖B.symm.toContinuousLinearMap‖ ≤ ((‖B.symm.toContinuousLinearMap‖ + 1)⁻¹)⁻¹ := by
      rw [inv_inv]
      linarith
    have hiff := (babuska_necas_isomorphism b hV hαpos).mp ⟨B, hB, hle⟩
    exact ⟨⟨(‖B.symm.toContinuousLinearMap‖ + 1)⁻¹, hiff.1⟩, hiff.2⟩
  · rintro ⟨⟨α, hinf⟩, hnd⟩
    exact ⟨babuskaNecasEquiv b hV hinf hnd, coe_babuskaNecasEquiv b hV hinf hnd⟩

end BanachNecasBabuska

/-! ### 3. Reflexivity of Hilbert Spaces and Sesquilinear Lax–Milgram Theorem -/

section SesquilinearLaxMilgram

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every real or complex Hilbert space is reflexive: the canonical embedding into the bidual
`StrongDual 𝕜 (StrongDual 𝕜 H)` is surjective. -/
theorem hilbert_surjective_inclusionInDoubleDual :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 H) := by
  intro Φ
  let e : H ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 H := InnerProductSpace.toDual 𝕜 H
  let ψ_lin : H →ₗ[𝕜] 𝕜 :=
    { toFun := fun v ↦ star (Φ (e v))
      map_add' := fun v w ↦ by simp [map_add]
      map_smul' := fun c v ↦ by
        simp only [map_smulₛₗ, RingHom.id_apply, smul_eq_mul]
        rw [star_mul', ← RCLike.star_def, star_star, mul_comm] }
  let ψ : StrongDual 𝕜 H := ψ_lin.mkContinuous ‖Φ‖ fun v ↦ by
    calc ‖star (Φ (e v))‖ = ‖Φ (e v)‖ := norm_star _
      _ ≤ ‖Φ‖ * ‖e v‖ := Φ.le_opNorm (e v)
      _ = ‖Φ‖ * ‖v‖ := by rw [e.norm_map]
  refine ⟨e.symm ψ, ?_⟩
  ext ℓ
  obtain ⟨v, rfl⟩ := e.surjective ℓ
  calc NormedSpace.inclusionInDoubleDual 𝕜 H (e.symm ψ) (e v)
      = (e v) (e.symm ψ) := rfl
    _ = ⟪v, e.symm ψ⟫_𝕜 := rfl
    _ = star ⟪e.symm ψ, v⟫_𝕜 := (inner_conj_symm _ _).symm
    _ = star (ψ v) := by rw [InnerProductSpace.toDual_symm_apply]
    _ = star (star (Φ (e v))) := rfl
    _ = Φ (e v) := star_star _

/-- The bounded `𝕜`-linear Riesz operator `A : H →L[𝕜] H` associated with a continuous
sesquilinear form `a : H →L⋆[𝕜] StrongDual 𝕜 H`, uniquely determined by `⟪A u, v⟫_𝕜 = a u v`. -/
def sesquilinearOp (a : H →L⋆[𝕜] StrongDual 𝕜 H) : H →L[𝕜] H :=
  ((InnerProductSpace.toDual 𝕜 H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp a

/-- Definitional unfolding of `Analysis.BabuskaNecas.sesquilinearOp`. -/
lemma sesquilinearOp_def (a : H →L⋆[𝕜] StrongDual 𝕜 H) :
    sesquilinearOp a =
      ((InnerProductSpace.toDual 𝕜 H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp a :=
  by rfl

/-- Inner-product representation `⟪sesquilinearOp a u, v⟫_𝕜 = a u v`. -/
@[simp, grind =]
lemma inner_sesquilinearOp (a : H →L⋆[𝕜] StrongDual 𝕜 H) (u v : H) :
    ⟪sesquilinearOp a u, v⟫_𝕜 = a u v :=
  InnerProductSpace.toDual_symm_apply

/-- Additivity of `sesquilinearOp` in the sesquilinear form. -/
@[simp]
lemma sesquilinearOp_add (a₁ a₂ : H →L⋆[𝕜] StrongDual 𝕜 H) :
    sesquilinearOp (a₁ + a₂) = sesquilinearOp a₁ + sesquilinearOp a₂ := by
  ext u
  apply ext_inner_right 𝕜
  intro v
  simp [inner_add_left]

/-- The Riesz operator of the inner-product sesquilinear form `innerSL 𝕜` is the identity. -/
@[simp]
lemma sesquilinearOp_innerSL :
    sesquilinearOp (innerSL 𝕜 : H →L⋆[𝕜] StrongDual 𝕜 H) = ContinuousLinearMap.id 𝕜 H := by
  ext u
  apply ext_inner_right 𝕜
  intro v
  simp

/-- Auxiliary bilinear form `StrongDual 𝕜 H →L[𝕜] StrongDual 𝕜 H` obtained from a sesquilinear
form via the Riesz isometry, used to deduce sesquilinear Lax–Milgram from Banach–Nečas–Babuška. -/
private def sesquilinearToDualBilin (a : H →L⋆[𝕜] StrongDual 𝕜 H) :
    StrongDual 𝕜 H →L[𝕜] StrongDual 𝕜 H :=
  a.comp (InnerProductSpace.toDual 𝕜 H).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma sesquilinearToDualBilin_hasInfSup (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) :
    HasInfSupConstant (sesquilinearToDualBilin a) α := by
  refine ⟨hα, fun φ ↦ ?_⟩
  let u : H := (InnerProductSpace.toDual 𝕜 H).symm φ
  have hnorm : ‖u‖ = ‖φ‖ := (InnerProductSpace.toDual 𝕜 H).symm.norm_map φ
  by_cases hφ : φ = 0
  · simp [hφ]
  · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    have hstep : α * ‖φ‖ * ‖φ‖ ≤ ‖sesquilinearToDualBilin a φ‖ * ‖φ‖ := by
      calc α * ‖φ‖ * ‖φ‖ = α * ‖u‖ ^ 2 := by rw [hnorm, sq, mul_assoc]
        _ ≤ ‖a u u‖ := hcoerc u
        _ = ‖sesquilinearToDualBilin a φ u‖ := rfl
        _ ≤ ‖sesquilinearToDualBilin a φ‖ * ‖u‖ := (sesquilinearToDualBilin a φ).le_opNorm u
        _ = ‖sesquilinearToDualBilin a φ‖ * ‖φ‖ := by rw [hnorm]
    exact le_of_mul_le_mul_right hstep hφ_pos

private lemma sesquilinearToDualBilin_hasAdjointNondegeneracy (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) :
    HasAdjointNondegeneracy (sesquilinearToDualBilin a) := by
  intro v hv
  have hvv : a v v = 0 := by
    have h0 := hv (InnerProductSpace.toDual 𝕜 H v)
    simpa [sesquilinearToDualBilin] using h0
  have hle : α * ‖v‖ ^ 2 ≤ 0 := by simpa [hvv] using hcoerc v
  have hsq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hα
  have hzero : ‖v‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact norm_eq_zero.mp hzero

/-- **Sesquilinear Lax–Milgram Equivalence.** Derived as a direct corollary of the
Banach–Nečas–Babuška theorem: any bounded sesquilinear form `a : H →L⋆[𝕜] StrongDual 𝕜 H` on a
real or complex Hilbert space `H` satisfying `α * ‖u‖ ^ 2 ≤ ‖a u u‖` (`α > 0`) induces a
topological `𝕜`-linear isomorphism `H ≃L[𝕜] H` representing `a` via the inner product. -/
def sesquilinearLaxMilgramEquiv (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) :
    H ≃L[𝕜] H :=
  let eDual : StrongDual 𝕜 H ≃L[𝕜] StrongDual 𝕜 H :=
    babuskaNecasEquiv (sesquilinearToDualBilin a) hilbert_surjective_inclusionInDoubleDual
      (sesquilinearToDualBilin_hasInfSup a hα hcoerc)
      (sesquilinearToDualBilin_hasAdjointNondegeneracy a hα hcoerc)
  ((InnerProductSpace.toDual 𝕜 H).toContinuousLinearEquiv.trans eDual).trans
    (InnerProductSpace.toDual 𝕜 H).symm.toContinuousLinearEquiv

/-- Forward application of `sesquilinearLaxMilgramEquiv` agrees with `sesquilinearOp a`. -/
@[simp, grind =]
lemma sesquilinearLaxMilgramEquiv_apply (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) (u : H) :
    sesquilinearLaxMilgramEquiv a hα hcoerc u = sesquilinearOp a u := by
  simp [sesquilinearLaxMilgramEquiv, sesquilinearToDualBilin, sesquilinearOp]

/-- The underlying continuous linear map of `sesquilinearLaxMilgramEquiv` is
`sesquilinearOp a`. -/
@[simp]
lemma coe_sesquilinearLaxMilgramEquiv (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) :
    (sesquilinearLaxMilgramEquiv a hα hcoerc : H →L[𝕜] H) = sesquilinearOp a := by
  ext u
  exact sesquilinearLaxMilgramEquiv_apply a hα hcoerc u

/-- Inner-product identity `⟪sesquilinearLaxMilgramEquiv a hα hcoerc u, v⟫_𝕜 = a u v`. -/
lemma inner_sesquilinearLaxMilgramEquiv (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) (u v : H) :
    ⟪sesquilinearLaxMilgramEquiv a hα hcoerc u, v⟫_𝕜 = a u v := by
  rw [sesquilinearLaxMilgramEquiv_apply, inner_sesquilinearOp]

/-- Inverse operator-norm bound `‖A⁻¹‖ ≤ α⁻¹` for the sesquilinear Lax–Milgram isomorphism. -/
theorem sesquilinearLaxMilgramEquiv_symm_norm_le (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) :
    ‖(sesquilinearLaxMilgramEquiv a hα hcoerc).symm.toContinuousLinearMap‖ ≤ α⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun f ↦ ?_
  let u : H := (sesquilinearLaxMilgramEquiv a hα hcoerc).symm f
  by_cases hu : u = 0
  · simp [u, hu, mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg f)]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hinner : ⟪f, u⟫_𝕜 = a u u := by
      have h := inner_sesquilinearLaxMilgramEquiv a hα hcoerc u u
      simpa [u] using h
    have hmul : α * ‖u‖ * ‖u‖ ≤ ‖f‖ * ‖u‖ := by
      calc α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by rw [sq, mul_assoc]
        _ ≤ ‖a u u‖ := hcoerc u
        _ = ‖⟪f, u⟫_𝕜‖ := by rw [hinner]
        _ ≤ ‖f‖ * ‖u‖ := norm_inner_le_norm f u
    have hle : α * ‖u‖ ≤ ‖f‖ := le_of_mul_le_mul_right hmul hu_pos
    calc ‖u‖ = α⁻¹ * (α * ‖u‖) := by rw [inv_mul_cancel_left₀ hα.ne']
      _ ≤ α⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le)

/-- **Sesquilinear Complex Lax–Milgram Theorem.** Any bounded sesquilinear form
`a : H →L⋆[𝕜] StrongDual 𝕜 H` on a real or complex Hilbert space `H` satisfying
`α * ‖u‖ ^ 2 ≤ ‖a u u‖` (`α > 0`) is represented by a topological `𝕜`-linear isomorphism
`A : H ≃L[𝕜] H` with `⟪A u, v⟫_𝕜 = a u v` and `‖A⁻¹‖ ≤ α⁻¹`. -/
theorem sesquilinear_lax_milgram_equiv (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) :
    ∃ A : H ≃L[𝕜] H,
      (∀ u v : H, ⟪A u, v⟫_𝕜 = a u v) ∧
      ‖A.symm.toContinuousLinearMap‖ ≤ α⁻¹ :=
  ⟨sesquilinearLaxMilgramEquiv a hα hcoerc,
    inner_sesquilinearLaxMilgramEquiv a hα hcoerc,
    sesquilinearLaxMilgramEquiv_symm_norm_le a hα hcoerc⟩

/-- Variational existence and uniqueness for bounded coercive sesquilinear forms:
for every `ℓ : StrongDual 𝕜 H`, there is a unique `u : H` satisfying `∀ v, a u v = ℓ v`. -/
theorem sesquilinear_lax_milgram_existsUnique (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) (ℓ : StrongDual 𝕜 H) :
    ∃! u : H, ∀ v : H, a u v = ℓ v := by
  let f : H := (InnerProductSpace.toDual 𝕜 H).symm ℓ
  let u₀ : H := (sesquilinearLaxMilgramEquiv a hα hcoerc).symm f
  refine ⟨u₀, fun v ↦ ?_, fun u hu ↦ ?_⟩
  · calc a u₀ v = ⟪sesquilinearLaxMilgramEquiv a hα hcoerc u₀, v⟫_𝕜 :=
          (inner_sesquilinearLaxMilgramEquiv a hα hcoerc u₀ v).symm
      _ = ⟪f, v⟫_𝕜 := by simp [u₀]
      _ = ℓ v := InnerProductSpace.toDual_symm_apply
  · apply (sesquilinearLaxMilgramEquiv a hα hcoerc).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply ext_inner_right 𝕜
    intro v
    rw [inner_sesquilinearLaxMilgramEquiv, hu v]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (E := H)).symm

omit [CompleteSpace H] in
/-- Stability estimate for the unique variational solution of a coercive sesquilinear equation. -/
theorem sesquilinear_lax_milgram_norm_le (a : H →L⋆[𝕜] StrongDual 𝕜 H) {α : ℝ}
    (hα : 0 < α) (hcoerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖a u u‖) {ℓ : StrongDual 𝕜 H} {u : H}
    (hu : ∀ v : H, a u v = ℓ v) : ‖u‖ ≤ α⁻¹ * ‖ℓ‖ := by
  by_cases h0 : u = 0
  · simp [h0, mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg ℓ)]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr h0
    have hmul : α * ‖u‖ * ‖u‖ ≤ ‖ℓ‖ * ‖u‖ := by
      calc α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by rw [sq, mul_assoc]
        _ ≤ ‖a u u‖ := hcoerc u
        _ = ‖ℓ u‖ := by rw [hu u]
        _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u
    have hle : α * ‖u‖ ≤ ‖ℓ‖ := le_of_mul_le_mul_right hmul hu_pos
    calc ‖u‖ = α⁻¹ * (α * ‖u‖) := by rw [inv_mul_cancel_left₀ hα.ne']
      _ ≤ α⁻¹ * ‖ℓ‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le)

end SesquilinearLaxMilgram

section RealCoerciveBridge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Bridge from Mathlib's real `IsCoercive`: any real coercive bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ`
satisfies `HasInfSupConstant B C` for some `C > 0`. -/
theorem isCoercive_exists_hasInfSupConstant {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) :
    ∃ C : ℝ, HasInfSupConstant B C := by
  obtain ⟨C, hC, hbound⟩ := hB
  refine ⟨C, hC, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmul : C * ‖u‖ * ‖u‖ ≤ ‖B u‖ * ‖u‖ := by
      calc C * ‖u‖ * ‖u‖ ≤ B u u := hbound u
        _ ≤ |B u u| := le_abs_self _
        _ = ‖B u u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖B u‖ * ‖u‖ := (B u).le_opNorm u
    exact le_of_mul_le_mul_right hmul hu_pos

/-- Bridge from Mathlib's real `IsCoercive`: any real coercive bilinear form is
adjoint-nondegenerate. -/
theorem isCoercive_hasAdjointNondegeneracy {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) :
    HasAdjointNondegeneracy B := by
  obtain ⟨C, hC, hbound⟩ := hB
  intro v hv
  have hle : C * ‖v‖ ^ 2 ≤ 0 := by
    have hb := hbound v
    rw [hv v, mul_assoc, ← sq] at hb
    exact hb
  have hsq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hC
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

end RealCoerciveBridge

/-! ### 4. Gårding-Coercive Fredholm Alternative -/

section GardingFredholm

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The sesquilinear form `(u, v) ↦ ⟪A u, v⟫_𝕜` induced by a continuous linear map
`A : V →L[𝕜] V`. -/
private def formOfCLM (A : V →L[𝕜] V) : V →L⋆[𝕜] StrongDual 𝕜 V :=
  (InnerProductSpace.toDual 𝕜 V).toContinuousLinearEquiv.toContinuousLinearMap.comp A

private lemma formOfCLM_apply (A : V →L[𝕜] V) (u v : V) :
    formOfCLM A u v = ⟪A u, v⟫_𝕜 := rfl

private lemma sesquilinearOp_formOfCLM (A : V →L[𝕜] V) :
    sesquilinearOp (formOfCLM A) = A := by
  ext u
  apply ext_inner_right 𝕜
  intro v
  rw [inner_sesquilinearOp, formOfCLM_apply]

/-- **Gårding-Coercive Fredholm Alternative.** Let `V` and `H` be Hilbert spaces over `[RCLike 𝕜]`,
let `ι : V →L[𝕜] H` be a compact pivot operator, and let `a : V →L⋆[𝕜] StrongDual 𝕜 V` satisfy
Gårding's inequality `α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + c₀ * ‖ι u‖ ^ 2` with `α > 0`. Then:
1. The Riesz-associated operator `A = sesquilinearOp a : V →L[𝕜] V` is Fredholm of index `0`.
2. Uniqueness of homogeneous solutions (`(∀ v, a u v = 0) → u = 0`) is equivalent to existence
   for every right-hand side `ℓ : StrongDual 𝕜 V`.
3. Uniqueness is likewise equivalent to unique solvability for every right-hand side `ℓ`. -/
theorem garding_coercive_fredholm_alternative
    (a : V →L⋆[𝕜] StrongDual 𝕜 V) (ι : V →L[𝕜] H)
    (hι : IsCompactOperator ι) {α : ℝ} (c₀ : ℝ) (hα : 0 < α)
    (hGarding : ∀ u : V, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + c₀ * ‖ι u‖ ^ 2) :
    (sesquilinearOp a).IsFredholm ∧
    (sesquilinearOp a).index = 0 ∧
    ((∀ u : V, (∀ v : V, a u v = 0) → u = 0) ↔
      ∀ ℓ : StrongDual 𝕜 V, ∃ u : V, ∀ v : V, a u v = ℓ v) ∧
    ((∀ u : V, (∀ v : V, a u v = 0) → u = 0) ↔
      ∀ ℓ : StrongDual 𝕜 V, ∃! u : V, ∀ v : V, a u v = ℓ v) := by
  let A : V →L[𝕜] V := sesquilinearOp a
  let K : V →L[𝕜] V := (c₀ : 𝕜) • ((ContinuousLinearMap.adjoint ι).comp ι)
  have hK_cpt : IsCompactOperator K := by
    have hcomp : IsCompactOperator ((ContinuousLinearMap.adjoint ι).comp ι) :=
      hι.clm_comp (ContinuousLinearMap.adjoint ι)
    simpa [K] using hcomp.smul (c₀ : 𝕜)
  let aShift : V →L⋆[𝕜] StrongDual 𝕜 V := a + formOfCLM K
  have hShift_op : sesquilinearOp aShift = A + K := by
    rw [sesquilinearOp_add, sesquilinearOp_formOfCLM]
  have hShift_coerc : ∀ u : V, α * ‖u‖ ^ 2 ≤ ‖aShift u u‖ := by
    intro u
    have hKu : ⟪K u, u⟫_𝕜 = ((c₀ * ‖ι u‖ ^ 2 : ℝ) : 𝕜) := by
      calc ⟪K u, u⟫_𝕜 = ⟪(c₀ : 𝕜) • ContinuousLinearMap.adjoint ι (ι u), u⟫_𝕜 := rfl
        _ = starRingEnd 𝕜 (c₀ : 𝕜) * ⟪ContinuousLinearMap.adjoint ι (ι u), u⟫_𝕜 :=
          inner_smul_left _ _ _
        _ = (c₀ : 𝕜) * ⟪ι u, ι u⟫_𝕜 := by
          rw [RCLike.conj_ofReal, ContinuousLinearMap.adjoint_inner_left]
        _ = (c₀ : 𝕜) * ((‖ι u‖ ^ 2 : ℝ) : 𝕜) := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        _ = ((c₀ * ‖ι u‖ ^ 2 : ℝ) : 𝕜) := by push_cast; rfl
    have hre : RCLike.re (aShift u u) = RCLike.re (a u u) + c₀ * ‖ι u‖ ^ 2 := by
      change RCLike.re (a u u + ⟪K u, u⟫_𝕜) = _
      rw [map_add, hKu, RCLike.ofReal_re]
    calc α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + c₀ * ‖ι u‖ ^ 2 := hGarding u
      _ = RCLike.re (aShift u u) := hre.symm
      _ ≤ |RCLike.re (aShift u u)| := le_abs_self _
      _ ≤ ‖aShift u u‖ := RCLike.abs_re_le_norm (aShift u u)
  let eShift : V ≃L[𝕜] V := sesquilinearLaxMilgramEquiv aShift hα hShift_coerc
  have heShift_coe : (eShift : V →L[𝕜] V) = A + K := by
    rw [coe_sesquilinearLaxMilgramEquiv, hShift_op]
  have hAK_fred : (A + K).IsFredholm := by
    rw [← heShift_coe]
    exact eShift.isFredholm
  have hAK_idx : (A + K).index = 0 := by
    rw [← heShift_coe]
    exact eShift.index_eq_zero
  have hnegK_cpt : IsCompactOperator (-K : V →L[𝕜] V) := by
    simpa only [FunLike.coe_neg] using hK_cpt.neg
  have hA_eq : A = (A + K) + (-K) := by abel
  have hA_fred : A.IsFredholm := by
    rw [hA_eq]
    exact hAK_fred.add_of_isCompactOperator hnegK_cpt
  have hA_idx : A.index = 0 := by
    rw [hA_eq, ContinuousLinearMap.index_add_of_isCompactOperator hAK_fred hnegK_cpt, hAK_idx]
  have h_uniq_iff_inj :
      (∀ u : V, (∀ v : V, a u v = 0) → u = 0) ↔ Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h u hu
      refine h u fun v ↦ ?_
      rw [← inner_sesquilinearOp a u v, hu, inner_zero_left]
    · intro h u hu
      refine h u (ext_inner_right 𝕜 fun v ↦ ?_)
      rw [inner_sesquilinearOp a u v, hu v, inner_zero_left]
  have h_ex_iff_surj :
      (∀ ℓ : StrongDual 𝕜 V, ∃ u : V, ∀ v : V, a u v = ℓ v) ↔ Function.Surjective A := by
    constructor
    · intro h y
      obtain ⟨u, hu⟩ := h (InnerProductSpace.toDual 𝕜 V y)
      refine ⟨u, ext_inner_right 𝕜 fun v ↦ ?_⟩
      rw [inner_sesquilinearOp a u v, hu v]
      rfl
    · intro h ℓ
      obtain ⟨u, hu⟩ := h ((InnerProductSpace.toDual 𝕜 V).symm ℓ)
      refine ⟨u, fun v ↦ ?_⟩
      rw [← inner_sesquilinearOp a u v, hu]
      exact InnerProductSpace.toDual_symm_apply
  have h_exu_iff_bij :
      (∀ ℓ : StrongDual 𝕜 V, ∃! u : V, ∀ v : V, a u v = ℓ v) ↔ Function.Bijective A := by
    constructor
    · intro h
      have hsurj : Function.Surjective A :=
        h_ex_iff_surj.mp fun ℓ ↦ let ⟨u, hu, _⟩ := h ℓ; ⟨u, hu⟩
      have hinj : Function.Injective A := by
        refine h_uniq_iff_inj.mp fun u hu ↦ ?_
        obtain ⟨_, _, huniq⟩ := h 0
        have h0 : (0 : V) = u := by
          have h1 := huniq 0 (fun v ↦ by simp)
          have h2 := huniq u (fun v ↦ by simpa using hu v)
          exact h1.trans h2.symm
        exact h0.symm
      exact ⟨hinj, hsurj⟩
    · intro ⟨hinj, hsurj⟩ ℓ
      obtain ⟨u, hu⟩ := h_ex_iff_surj.mpr hsurj ℓ
      refine ⟨u, hu, fun u' hu' ↦ ?_⟩
      have hdiff : ∀ v : V, a (u' - u) v = 0 := fun v ↦ by
        simp [map_sub, hu' v, hu v]
      exact sub_eq_zero.mp (h_uniq_iff_inj.mpr hinj (u' - u) hdiff)
  have hinj_iff_bij : Function.Injective A ↔ Function.Bijective A := by
    constructor
    · intro hinj
      have _ : FiniteDimensional 𝕜 (V ⧸ LinearMap.range (A : V →ₗ[𝕜] V)) := hA_fred.finite_coker
      exact A.bijective_of_injective_of_index_eq_zero hinj hA_idx
    · exact fun h ↦ h.1
  have hsurj_iff_bij : Function.Surjective A ↔ Function.Bijective A := by
    constructor
    · intro hsurj
      exact A.bijective_of_surjective_of_index_eq_zero hA_fred.finite_ker hsurj hA_idx
    · exact fun h ↦ h.2
  refine ⟨hA_fred, hA_idx, ?_, ?_⟩
  · rw [h_uniq_iff_inj, h_ex_iff_surj, hinj_iff_bij, hsurj_iff_bij]
  · rw [h_uniq_iff_inj, h_exu_iff_bij, hinj_iff_bij]

end GardingFredholm

section RealGardingFredholm

/-- For a real Gårding-coercive bilinear form `a : V →L[ℝ] StrongDual ℝ V`, the dual-valued
operator `a` itself is Fredholm of index `0`. -/
theorem garding_coercive_real_isFredholm_index_zero
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (a : V →L[ℝ] StrongDual ℝ V) (ι : V →L[ℝ] H)
    (hι : IsCompactOperator ι) {α : ℝ} (c₀ : ℝ) (hα : 0 < α)
    (hGarding : ∀ u : V, α * ‖u‖ ^ 2 ≤ a u u + c₀ * ‖ι u‖ ^ 2) :
    a.IsFredholm ∧ a.index = 0 := by
  have hmain := garding_coercive_fredholm_alternative a ι hι c₀ hα (by simpa using hGarding)
  let e : V ≃L[ℝ] StrongDual ℝ V := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv
  have ha_eq : a = (e : V →L[ℝ] StrongDual ℝ V).comp (sesquilinearOp a) := by
    ext u v
    change a u v = ⟪sesquilinearOp a u, v⟫_ℝ
    exact (inner_sesquilinearOp a u v).symm
  rw [ha_eq]
  exact ⟨hmain.1.equiv_comp e, by rw [ContinuousLinearMap.index_equiv_comp, hmain.2.1]⟩

end RealGardingFredholm

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Complex indefinite bilinear form `b(x, y) = x₀ y₀ - x₁ y₁` on `EuclideanSpace ℂ (Fin 2)`:
satisfies Banach–Nečas–Babuška with `α = 1`, yet fails coercivity. -/
def complexIndefiniteForm :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] StrongDual ℂ (EuclideanSpace ℂ (Fin 2)) :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)) -
    (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2))

/-- Definitional unfolding of `complexIndefiniteForm`. -/
lemma complexIndefiniteForm_def :
    complexIndefiniteForm =
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)) -
        (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)) := by rfl

/-- Coordinate evaluation of `complexIndefiniteForm`. -/
@[simp, grind =]
lemma complexIndefiniteForm_apply (x y : EuclideanSpace ℂ (Fin 2)) :
    complexIndefiniteForm x y = x 0 * y 0 - x 1 * y 1 := by
  simp [complexIndefiniteForm]

/-- `complexIndefiniteForm` satisfies `HasInfSupConstant · 1`. -/
theorem complexIndefiniteForm_hasInfSupConstant :
    HasInfSupConstant complexIndefiniteForm 1 := by
  refine ⟨zero_lt_one, fun x ↦ ?_⟩
  rw [one_mul]
  let y : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![star (x 0), -(star (x 1))]
  have hnorm_y : ‖y‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [y, Fin.sum_univ_two]
  have heval : complexIndefiniteForm x y = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [complexIndefiniteForm_apply]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, sub_neg_eq_add]
    have h0 : x 0 * star (x 0) = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
    have h1 : x 1 * star (x 1) = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
    rw [h0, h1, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmul : ‖x‖ * ‖x‖ ≤ ‖complexIndefiniteForm x‖ * ‖x‖ := by
      calc ‖x‖ * ‖x‖ = ‖((‖x‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq]
        _ = ‖complexIndefiniteForm x y‖ := by rw [heval]
        _ ≤ ‖complexIndefiniteForm x‖ * ‖y‖ := (complexIndefiniteForm x).le_opNorm y
        _ = ‖complexIndefiniteForm x‖ * ‖x‖ := by rw [hnorm_y]
    exact le_of_mul_le_mul_right hmul hx_pos

/-- `complexIndefiniteForm` is adjoint-nondegenerate. -/
theorem complexIndefiniteForm_hasAdjointNondegeneracy :
    HasAdjointNondegeneracy complexIndefiniteForm := by
  intro y hy
  have h0 : y 0 = 0 := by
    have := hy (WithLp.toLp 2 ![1, 0])
    simpa using this
  have h1 : y 1 = 0 := by
    have := hy (WithLp.toLp 2 ![0, 1])
    simpa using this
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- `complexIndefiniteForm` vanishes on the nonzero diagonal vector `(1, 1)`, showing
Banach–Nečas–Babuška strictly extends coercivity. -/
theorem complexIndefiniteForm_not_coercive (α : ℝ) (hα : 0 < α) :
    ¬ ∀ u : EuclideanSpace ℂ (Fin 2), α * ‖u‖ ^ 2 ≤ ‖complexIndefiniteForm u u‖ := by
  intro h
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    simp [u] at hval
  have hu_eval : complexIndefiniteForm u u = 0 := by
    simp [u]
  have hle := h u
  rw [hu_eval, norm_zero] at hle
  have hpos : 0 < α * ‖u‖ ^ 2 := mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
  linarith

/-- Complex degenerate bilinear form `b(x, y) = x₀ y₀` on `EuclideanSpace ℂ (Fin 2)`, failing
both the inf–sup condition and adjoint nondegeneracy. -/
def complexDegenerateForm :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] StrongDual ℂ (EuclideanSpace ℂ (Fin 2)) :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2))

/-- Coordinate evaluation of `complexDegenerateForm`. -/
@[simp, grind =]
lemma complexDegenerateForm_apply (x y : EuclideanSpace ℂ (Fin 2)) :
    complexDegenerateForm x y = x 0 * y 0 := by
  simp [complexDegenerateForm]

/-- `complexDegenerateForm` fails `HasInfSupConstant` for every `α`. -/
theorem not_hasInfSupConstant_complexDegenerateForm (α : ℝ) :
    ¬ HasInfSupConstant complexDegenerateForm α := by
  rintro ⟨hα, hbound⟩
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
    simp [u] at hval
  have hzero : complexDegenerateForm u = 0 := by
    ext y
    simp [u]
  have hle := hbound u
  rw [hzero, norm_zero] at hle
  have hpos : 0 < α * ‖u‖ := mul_pos hα (norm_pos_iff.mpr hu_ne)
  linarith

/-- `complexDegenerateForm` fails `HasAdjointNondegeneracy`. -/
theorem not_hasAdjointNondegeneracy_complexDegenerateForm :
    ¬ HasAdjointNondegeneracy complexDegenerateForm := by
  intro hnd
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hv0 : v = 0 := hnd v fun x ↦ by simp [v]
  have hval := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hv0
  simp [v] at hval

/-- Complex non-Hermitian coercive sesquilinear form `(1 + i) * ⟪u, v⟫_ℂ` on
`EuclideanSpace ℂ (Fin 2)`, witnessing `sesquilinear_lax_milgram_equiv`. -/
def complexNonHermitianCoerciveForm :
    EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] StrongDual ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ((1 + Complex.I : ℂ) • innerSL ℂ)

/-- Evaluation of `complexNonHermitianCoerciveForm`. -/
@[simp, grind =]
lemma complexNonHermitianCoerciveForm_apply (u v : EuclideanSpace ℂ (Fin 2)) :
    complexNonHermitianCoerciveForm u v = (1 + Complex.I) * ⟪u, v⟫_ℂ := by
  simp [complexNonHermitianCoerciveForm]

/-- `complexNonHermitianCoerciveForm` is sesquilinearly coercive with `α = 1`, yet non-Hermitian. -/
theorem complexNonHermitianCoerciveForm_coercive_and_nonHermitian :
    (∀ u : EuclideanSpace ℂ (Fin 2), 1 * ‖u‖ ^ 2 ≤ ‖complexNonHermitianCoerciveForm u u‖) ∧
      ∃ u : EuclideanSpace ℂ (Fin 2),
        complexNonHermitianCoerciveForm u u ≠ star (complexNonHermitianCoerciveForm u u) := by
  constructor
  · intro u
    rw [one_mul, complexNonHermitianCoerciveForm_apply, inner_self_eq_norm_sq_to_K, norm_mul,
      norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    have hnorm : (1 : ℝ) ≤ ‖(1 + Complex.I : ℂ)‖ := by
      have hre : (1 : ℝ) = |(1 + Complex.I : ℂ).re| := by simp
      rw [hre]
      exact Complex.abs_re_le_norm (1 + Complex.I)
    exact le_mul_of_one_le_left (sq_nonneg _) hnorm
  · refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
    have hnorm : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    rw [complexNonHermitianCoerciveForm_apply, inner_self_eq_norm_sq_to_K, hnorm]
    intro heq
    have him := congrArg Complex.im heq
    norm_num at him

/-- Infinite-dimensional rank-1 coordinate projection on `ℓ²(ℕ, ℂ)` used as a compact pivot map. -/
def l2ZeroCoordProj : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0).comp
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0)

/-- Coordinate evaluation of `l2ZeroCoordProj`. -/
@[simp, grind =]
lemma l2ZeroCoordProj_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2ZeroCoordProj x n = if n = 0 then x 0 else 0 := by
  change (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (x 0)) n = _
  by_cases hn : n = 0
  · subst hn
    simp [lp.single_apply]
  · simp [lp.single_apply, hn]

/-- `l2ZeroCoordProj` is a compact operator (it factors through the 1-dimensional space `ℂ`). -/
theorem isCompactOperator_l2ZeroCoordProj : IsCompactOperator l2ZeroCoordProj := by
  have hfin : Module.Finite ℂ
      (LinearMap.range (l2ZeroCoordProj : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
    have hle : LinearMap.range
        (l2ZeroCoordProj : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≤
        LinearMap.range ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0 :
          ℂ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : ℂ →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨x 0, rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)

/-- Infinite-dimensional Gårding-coercive non-coercive sesquilinear form on `ℓ²(ℕ, ℂ)` with
parameter `c : ℝ`: `a_c(u, v) = ⟪u, v⟫_ℂ - c * ⟪P₀ u, P₀ v⟫_ℂ`. For `c = 2` it is indefinite and
invertible; for `c = 1` it is Gårding-coercive with 1-dimensional kernel and cokernel. -/
def gardingL2Form (c : ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L⋆[ℂ] StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  innerSL ℂ -
    (c : ℂ) • formOfCLM ((ContinuousLinearMap.adjoint l2ZeroCoordProj).comp l2ZeroCoordProj)

/-- Evaluation of `gardingL2Form c`. -/
@[simp, grind =]
lemma gardingL2Form_apply (c : ℝ) (u v : lp (fun _ : ℕ ↦ ℂ) 2) :
    gardingL2Form c u v = ⟪u, v⟫_ℂ - (c : ℂ) * ⟪l2ZeroCoordProj u, l2ZeroCoordProj v⟫_ℂ := by
  change ⟪u, v⟫_ℂ -
    (c : ℂ) * ⟪ContinuousLinearMap.adjoint l2ZeroCoordProj (l2ZeroCoordProj u), v⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- `gardingL2Form c` satisfies Gårding's inequality with `α = 1`, `c₀ = c`, and compact pivot
`l2ZeroCoordProj`, so `sesquilinearOp (gardingL2Form c)` is Fredholm of index `0`. At `c = 1` it
has a nonzero kernel vector `e₀`, witnessing the non-invertible branch of the Fredholm
alternative on an infinite-dimensional Hilbert space; at `c = 2` it is indefinite yet uniquely
solvable for every right-hand side. -/
theorem gardingL2Form_witness :
    (sesquilinearOp (gardingL2Form 1)).IsFredholm ∧
    (sesquilinearOp (gardingL2Form 1)).index = 0 ∧
    (∃ u : lp (fun _ : ℕ ↦ ℂ) 2, u ≠ 0 ∧ ∀ v, gardingL2Form 1 u v = 0) ∧
    (sesquilinearOp (gardingL2Form 2)).IsFredholm ∧
    (sesquilinearOp (gardingL2Form 2)).index = 0 ∧
    (∀ ℓ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2), ∃! u, ∀ v, gardingL2Form 2 u v = ℓ v) := by
  have hg (c : ℝ) : ∀ u : lp (fun _ : ℕ ↦ ℂ) 2,
      1 * ‖u‖ ^ 2 ≤ RCLike.re (gardingL2Form c u u) + c * ‖l2ZeroCoordProj u‖ ^ 2 := by
    intro u
    rw [one_mul, gardingL2Form_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    have hre_sq (r : ℝ) : RCLike.re ((RCLike.ofReal r : ℂ) ^ 2) = r ^ 2 := by
      have : (RCLike.ofReal r : ℂ) ^ 2 = RCLike.ofReal (r ^ 2) := by simp
      rw [this, RCLike.ofReal_re]
    have hre_mul (a b : ℝ) :
        RCLike.re ((a : ℂ) * (RCLike.ofReal b : ℂ) ^ 2) = a * b ^ 2 := by
      have : (a : ℂ) * (RCLike.ofReal b : ℂ) ^ 2 = RCLike.ofReal (a * b ^ 2) := by simp
      rw [this, RCLike.ofReal_re]
    rw [map_sub, hre_sq, hre_mul]
    linarith
  have h1 := garding_coercive_fredholm_alternative (gardingL2Form 1) l2ZeroCoordProj
    isCompactOperator_l2ZeroCoordProj 1 zero_lt_one (hg 1)
  have h2 := garding_coercive_fredholm_alternative (gardingL2Form 2) l2ZeroCoordProj
    isCompactOperator_l2ZeroCoordProj 2 zero_lt_one (hg 2)
  have hker1 : ∃ u : lp (fun _ : ℕ ↦ ℂ) 2, u ≠ 0 ∧ ∀ v, gardingL2Form 1 u v = 0 := by
    let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    have he0_ne : e0 ≠ 0 := by
      intro h0
      have := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h0
      simp [e0, lp.single_apply] at this
    have he0_proj : l2ZeroCoordProj e0 = e0 := by
      ext n
      rw [l2ZeroCoordProj_apply]
      by_cases hn : n = 0
      · subst hn; simp [e0, lp.single_apply]
      · simp [e0, lp.single_apply, hn]
    refine ⟨e0, he0_ne, fun v ↦ ?_⟩
    rw [gardingL2Form_apply, he0_proj]
    have hinner : ⟪e0, l2ZeroCoordProj v⟫_ℂ = ⟪e0, v⟫_ℂ := by
      simp [e0, lp.inner_single_left]
    simp [hinner]
  have huniq2 : ∀ u : lp (fun _ : ℕ ↦ ℂ) 2, (∀ v, gardingL2Form 2 u v = 0) → u = 0 := by
    intro u hu
    have hproj_apply (w : lp (fun _ : ℕ ↦ ℂ) 2) :
        ⟪l2ZeroCoordProj u, l2ZeroCoordProj w⟫_ℂ = star (u 0) * w 0 := by
      rw [lp.inner_eq_tsum, tsum_eq_single 0]
      · simp [l2ZeroCoordProj_apply, mul_comm]
      · intro b hb
        simp [l2ZeroCoordProj_apply, hb]
    have hzero0 : u 0 = 0 := by
      have h0 := hu (lp.single 2 0 (1 : ℂ))
      rw [gardingL2Form_apply, hproj_apply, lp.inner_single_right] at h0
      simp only [lp.single_apply, RCLike.inner_apply, one_mul] at h0
      have hstar : star (u 0) = 0 := by
        have : -(star (u 0)) = 0 := by
          calc -(star (u 0)) = star (u 0) - (2 : ℂ) * star (u 0) := by ring
            _ = 0 := by simpa [RCLike.star_def] using h0
        exact neg_eq_zero.mp this
      exact star_eq_zero.mp hstar
    have huu := hu u
    rw [gardingL2Form_apply, hproj_apply, hzero0, star_zero, zero_mul, mul_zero, sub_zero] at huu
    exact inner_self_eq_zero.mp huu
  exact ⟨h1.1, h1.2.1, hker1, h2.1, h2.2.1, h2.2.2.2.mp huniq2⟩

end Witnesses

end Analysis.BabuskaNecas
