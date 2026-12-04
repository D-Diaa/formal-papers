module

public import PaperLib.NumberTheory.Automorphic.JacquetShalikaBound.Summary
public import PaperLib.NumberTheory.Automorphic.IsobaricDecompositionUniqueness.SatakeAlgebra
public import PaperLib.NumberTheory.Automorphic.IsobaricDecompositionUniqueness.RankinPolePairing
public import PaperLib.NumberTheory.Automorphic.IsobaricDecompositionUniqueness.DirichletIsobaric

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Isobaric Decomposition Uniqueness and Strong Multiplicity One

Following H. Jacquet and J. A. Shalika (1981, *Amer. J. Math.* **103**, 499–558 and 777–815) and
S. Gelbart and F. Shahidi (1988, *Analytic Properties of Automorphic L-Functions*, Chapter I), this
module synthesizes the four pillars of global isobaric automorphic rigidity:

1. **Mirabolic Kirillov realizations and $S$-excision invariance**: mirabolic Kirillov spaces
   ($r \ge 2$) and sub-unitary rank-$1$ components give `IsJacquetShalikaBoundedOutside`
   on `isobaricSumList`, giving open-strip continuation of `transitionRankinProduct` and invariance
   of `HasRankinPoleOrderAtOne`, `HasNonzeroRatioAtOne`, and `HasLogPoleOrderAtOne`.
2. **Headline isobaric decomposition uniqueness (`L₁.Perm L₂`) and strong multiplicity one**: over
   any `CuspidalRankinSpace`, `L₁.Perm L₂` holds iff twisted partial Rankin–Selberg $L$-functions
   share pole orders at $s = 1$ (or non-zero holomorphic ratios, logarithmic pole orders, or
   `AlmostEverywhereSatakeEquiv`), yielding cancellation, cuspidality, and strong multiplicity one.
3. **Canonical `DirichletCharacter ℂ N` realizations**: explicit `GlobalSatakeSpace`s,
   `AnalyticRankinPoleHom`, and both everywhere-formal and prime-factor-ramified
   `CuspidalRankinSpace`s deriving unconditional Dirichlet rigidity.
4. **Concrete witnesses and sharpness**: degree-$7$ mixed-rank packets, mod-$3$ and mod-$4$
   multi-constituent packets, sharpness of finiteness of $S$, and rank-$1$ / rank-$2$ boundary
   sharpness.
-/

namespace AutomorphicForm

@[expose] public section

open Complex Filter Finset
open scoped Topology

/-! ### 1. Mirabolic Kirillov Realizations, Mixed-Rank Bounds, and $S$-Excision Invariance -/

section MirabolicExcisionBridge

/-- Canonical `GlobalSatakeSpace` of Euler degree $n + 1$ and ramified locus $S$ attached to
`F : UnramifiedMirabolicFamily Place S n`. -/
def UnramifiedMirabolicFamily.toGlobalSatake {Place : Type*} {S : Finset Place} {n : ℕ}
    (F : UnramifiedMirabolicFamily Place S n) : GlobalSatakeSpace Place :=
  ⟨n + 1, S, F.satake⟩

/-- Euler degree of `F.toGlobalSatake`. -/
@[simp] theorem UnramifiedMirabolicFamily.deg_toGlobalSatake {Place : Type*} {S : Finset Place}
    {n : ℕ} (F : UnramifiedMirabolicFamily Place S n) : F.toGlobalSatake.deg = n + 1 := rfl

/-- Every higher-rank ($n \ge 1$) global unramified mirabolic family satisfies
`IsJacquetShalikaBoundedOutside F.q S`. -/
theorem UnramifiedMirabolicFamily.isJacquetShalikaBoundedOutside {Place : Type*}
    {S : Finset Place} {n : ℕ} (hn : 1 ≤ n) (F : UnramifiedMirabolicFamily Place S n) :
    IsJacquetShalikaBoundedOutside F.q S F.toGlobalSatake :=
  fun _ hv ↦ ⟨F.one_lt_q hv, fun i ↦ F.jacquet_shalika_bound hn hv i⟩

/-- Exact bridge identifying `systemLocalRankinFactor` with `localRankinEulerS` against
`conjSatake`. -/
theorem systemLocalRankinFactor_eq_localRankinEulerS_conjSatake {Place : Type*} (q : Place → ℝ)
    (π σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q π σ v s =
      localRankinEulerS π.deg σ.deg (q v) (π.satake v) (conjSatake σ.deg (σ.satake v)) s := by
  rw [systemLocalRankinFactor_def, localRankinEulerS_def, localRankinEulerZ_def,
    localRankinDenom_def]
  congr 1

/-- Sub-unitary rank-$1$ (`π.deg = 1`, `‖α_v‖ ≤ 1`) Satake systems satisfy the strict
Jacquet–Shalika bound outside $S$ whenever $1 < q_v$ outside $S$. -/
theorem isJacquetShalikaBoundedOutside_of_norm_le_one_rank_one {Place : Type*} {q : Place → ℝ}
    {S : Finset Place} {π : GlobalSatakeSpace Place} (hdeg : π.deg = 1)
    (hq : ∀ v ∉ S, 1 < q v) (hnorm : ∀ v ∉ S, ∀ i : Fin π.deg, ‖π.satake v i‖ ≤ 1) :
    IsJacquetShalikaBoundedOutside q S π := by
  have _ := hdeg
  exact fun v hv ↦ ⟨hq v hv,
    fun i ↦ (hnorm v hv i).trans_lt (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (hq v hv))⟩

/-- Unitary rank-$1$ (`π.deg = 1`, `‖α_v‖ = 1`) Satake systems satisfy the strict Jacquet–Shalika
bound outside $S$ whenever $1 < q_v$ outside $S$. -/
theorem isJacquetShalikaBoundedOutside_of_unitary_rank_one {Place : Type*} {q : Place → ℝ}
    {S : Finset Place} {π : GlobalSatakeSpace Place} (hdeg : π.deg = 1)
    (hq : ∀ v ∉ S, 1 < q v) (hunit : ∀ v ∉ S, ∀ i : Fin π.deg, ‖π.satake v i‖ = 1) :
    IsJacquetShalikaBoundedOutside q S π :=
  isJacquetShalikaBoundedOutside_of_norm_le_one_rank_one hdeg hq fun v hv i ↦ (hunit v hv i).le

/-- Higher-rank (`2 ≤ π.deg`) Satake spaces admitting placewise `UnramifiedMirabolicKirillovSpace`
realizations outside $S$ satisfy `IsJacquetShalikaBoundedOutside q S π`. -/
theorem isJacquetShalikaBoundedOutside_of_mirabolicKirillov {Place : Type*} {q : Place → ℝ}
    {S : Finset Place} {π : GlobalSatakeSpace Place} (hdeg : 2 ≤ π.deg)
    (hkir : ∀ v ∉ S, Nonempty (UnramifiedMirabolicKirillovSpace (π.deg - 1) (q v)
      (fun j : Fin (π.deg - 1 + 1) ↦ π.satake v (Fin.cast (by omega) j)))) :
    IsJacquetShalikaBoundedOutside q S π := by
  intro v hv
  obtain ⟨M⟩ := hkir v hv
  exact ⟨M.one_lt_q, fun i ↦ jacquet_shalika_bound_glN hdeg M i⟩

/-- Placewise realization predicate unifying sub-unitary rank-$1$ spaces and higher-rank
($\mathrm{deg} \ge 2$) unramified mirabolic Kirillov spaces outside $S$. -/
def HasMirabolicOrUnitaryRealization {Place : Type*} (q : Place → ℝ) (S : Finset Place)
    (π : GlobalSatakeSpace Place) : Prop :=
  π.deg = 0 ∨ (π.deg = 1 ∧ ∀ v ∉ S, ∀ i : Fin π.deg, ‖π.satake v i‖ ≤ 1) ∨
    ∃ hdeg : 2 ≤ π.deg, ∀ v ∉ S, Nonempty (UnramifiedMirabolicKirillovSpace (π.deg - 1) (q v)
      (fun j : Fin (π.deg - 1 + 1) ↦
        π.satake v (Fin.cast (Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hdeg)) j)))

/-- Every higher-rank ($n \ge 1$) global unramified mirabolic family satisfies
`HasMirabolicOrUnitaryRealization F.q S`. -/
theorem UnramifiedMirabolicFamily.hasMirabolicOrUnitaryRealization {Place : Type*}
    {S : Finset Place} {n : ℕ} (hn : 1 ≤ n) (F : UnramifiedMirabolicFamily Place S n) :
    HasMirabolicOrUnitaryRealization F.q S F.toGlobalSatake :=
  Or.inr (Or.inr ⟨Nat.succ_le_succ hn, fun v hv ↦ ⟨F.kirillov v hv⟩⟩)

/-- Any `GlobalSatakeSpace` satisfying `HasMirabolicOrUnitaryRealization q S π` with $1 < q_v$
outside $S$ satisfies `IsJacquetShalikaBoundedOutside q S π`. -/
theorem HasMirabolicOrUnitaryRealization.isJacquetShalikaBoundedOutside {Place : Type*}
    {q : Place → ℝ} {S : Finset Place} {π : GlobalSatakeSpace Place}
    (hq : ∀ v ∉ S, 1 < q v) (h : HasMirabolicOrUnitaryRealization q S π) :
    IsJacquetShalikaBoundedOutside q S π := by
  rcases h with h0 | ⟨h1, hle⟩ | ⟨h2, hkir⟩
  · exact fun v hv ↦ ⟨hq v hv, fun i ↦ Fin.elim0 (Fin.cast h0 i)⟩
  · exact isJacquetShalikaBoundedOutside_of_norm_le_one_rank_one h1 hq hle
  · exact isJacquetShalikaBoundedOutside_of_mirabolicKirillov h2 hkir

/-- Unified mixed-rank Jacquet–Shalika theorem for iterated isobaric sums `isobaricSumList L`. -/
theorem isJacquetShalikaBoundedOutside_isobaricSumList_of_mixed_rank {Place : Type*}
    [DecidableEq Place] {q : Place → ℝ} {S : Finset Place} (hq : ∀ v ∉ S, 1 < q v)
    {L : List (GlobalSatakeSpace Place)} (hL : ∀ π ∈ L, HasMirabolicOrUnitaryRealization q S π) :
    IsJacquetShalikaBoundedOutside q S (isobaricSumList L) :=
  IsJacquetShalikaBoundedOutside.isobaricSumList hq fun π hmem ↦
    (hL π hmem).isJacquetShalikaBoundedOutside hq

/-- Uniform open-strip continuation past $\mathrm{Re}(s) = 1$ for `transitionRankinProduct` over
$S_2 \setminus S_1$. -/
theorem exists_re_margin_transitionRankinProduct {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S₁ : Finset Place} (S₂ : Finset Place) {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S₁ π) (hσ : IsJacquetShalikaBoundedOutside q S₁ σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re →
      DifferentiableAt ℂ (transitionRankinProduct q π σ S₁ S₂) s ∧
        transitionRankinProduct q π σ S₁ S₂ s ≠ 0 := by
  rw [funext (transitionRankinProduct_def q π σ S₁ S₂)]
  let P (f : ℂ → ℂ) (δ : ℝ) : Prop := 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re →
    DifferentiableAt ℂ f s ∧ f s ≠ 0
  have hfin : ∀ T : Finset Place, (∀ v ∈ T, ∃ δ : ℝ, P (systemLocalRankinFactor q π σ v) δ) →
      ∃ δ : ℝ, P (fun w ↦ ∏ v ∈ T, systemLocalRankinFactor q π σ v w) δ := fun T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by
        simpa only [Finset.prod_empty] using ⟨differentiableAt_const (1 : ℂ), one_ne_zero⟩⟩
    | @insert a t ha ih =>
      intro hall
      obtain ⟨δ₁, hδ₁, hhead⟩ := hall a (Finset.mem_insert_self a t)
      obtain ⟨δ₂, hδ₂, htail⟩ := ih fun v hv ↦ hall v (Finset.mem_insert_of_mem hv)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
      have hs₁ : 1 - δ₁ < s.re := lt_of_le_of_lt (sub_le_sub_left (min_le_left δ₁ δ₂) 1) hs
      have hs₂ : 1 - δ₂ < s.re := lt_of_le_of_lt (sub_le_sub_left (min_le_right δ₁ δ₂) 1) hs
      simpa only [Finset.prod_insert ha] using
        ⟨(hhead s hs₁).1.mul (htail s hs₂).1, mul_ne_zero (hhead s hs₁).2 (htail s hs₂).2⟩
  refine hfin (S₂ \ S₁) fun v hv ↦ ?_
  obtain ⟨hqv, hbπ⟩ := hπ v (Finset.mem_sdiff.mp hv).2
  obtain ⟨_, hbσ⟩ := hσ v (Finset.mem_sdiff.mp hv).2
  have hbσ_conj : ∀ j : Fin σ.deg, ‖conjSatake σ.deg (σ.satake v) j‖ < Real.sqrt (q v) :=
    fun j ↦ (norm_conjSatake_apply σ.deg (σ.satake v) j).symm ▸ hbσ j
  obtain ⟨δ, hδ, hreg⟩ := exists_re_margin_differentiableAt_and_ne_zero hqv hbπ hbσ_conj
  exact (funext (systemLocalRankinFactor_eq_localRankinEulerS_conjSatake q π σ v)) ▸ ⟨δ, hδ, hreg⟩

/-- Finite non-zero punctured ratio $F(s) / G(s) \to c \ne 0$ along $\mathcal{N}_{[\ne]}(1)$. -/
def HasNonzeroRatioAtOne (F G : ℂ → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℂ ↦ F s / G s) (𝓝[≠] 1) (𝓝 c)

/-- Every function having an asymptotic pole order at $s = 1$ is eventually non-zero along
`𝓝[≠] 1`. -/
theorem HasRankinPoleOrderAtOne.eventually_ne_zero {F : ℂ → ℂ} {m : ℕ}
    (hF : HasRankinPoleOrderAtOne F m) : ∀ᶠ s : ℂ in 𝓝[≠] 1, F s ≠ 0 := by
  rw [hasRankinPoleOrderAtOne_def] at hF
  rcases hF with ⟨c, hc, ht⟩
  filter_upwards [ht.eventually_ne hc] with s hs hzero
  rw [hzero, mul_zero] at hs
  exact hs rfl

/-- **Ratio Characterization of Equal Pole Orders**: for functions of pole orders $m_1, m_2$ at
$s = 1$, $m_1 = m_2$ holds if and only if `HasNonzeroRatioAtOne F₁ F₂`. -/
theorem hasRankinPoleOrderAtOne_eq_iff_nonzeroRatio {F₁ F₂ : ℂ → ℂ} {m₁ m₂ : ℕ}
    (h₁ : HasRankinPoleOrderAtOne F₁ m₁) (h₂ : HasRankinPoleOrderAtOne F₂ m₂) :
    m₁ = m₂ ↔ HasNonzeroRatioAtOne F₁ F₂ := by
  constructor
  · rintro rfl
    rcases hasRankinPoleOrderAtOne_def F₁ m₁ ▸ h₁ with ⟨c₁, hc₁, ht₁⟩
    rcases hasRankinPoleOrderAtOne_def F₂ m₁ ▸ h₂ with ⟨c₂, hc₂, ht₂⟩
    refine ⟨c₁ / c₂, div_ne_zero hc₁ hc₂, (ht₁.div ht₂ hc₂).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
    exact mul_div_mul_left (F₁ s) (F₂ s) (pow_ne_zero m₁ (sub_ne_zero.mpr hs))
  · rintro ⟨c, hc, hratio⟩
    have hF₂_ne := h₂.eventually_ne_zero
    rcases hasRankinPoleOrderAtOne_def F₂ m₂ ▸ h₂ with ⟨c₂, hc₂, ht₂⟩
    refine h₁.unique ((hasRankinPoleOrderAtOne_def F₁ m₂).symm ▸
      ⟨c * c₂, mul_ne_zero hc hc₂, (hratio.mul ht₂).congr' ?_⟩)
    filter_upwards [hF₂_ne] with s hs₂
    calc
      (F₁ s / F₂ s) * ((s - 1) ^ m₂ * F₂ s) = (s - 1) ^ m₂ * (F₁ s / F₂ s * F₂ s) := by ring
      _ = (s - 1) ^ m₂ * F₁ s := by rw [div_mul_cancel₀ _ hs₂]

private lemma nhdsWithin_compl_one_neBot : (𝓝[≠] (1 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hreal : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℂ) + ((n : ℂ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, inv_eq_zero]
  exact_mod_cast Nat.succ_ne_zero n

/-- **Riemann Removable Singularity Factorization at $s = 1$**: if $F$ is complex-differentiable on
$\mathcal{N}_{[\ne]}(1)$ with pole order $m$, then $(s - 1)^m F(s)$ extends to $H$ holomorphic near
$1$ with $H(1) \ne 0$. -/
theorem exists_holomorphic_extension_of_hasRankinPoleOrderAtOne {F : ℂ → ℂ} {m : ℕ}
    (hF_diff : ∀ᶠ s : ℂ in 𝓝[≠] 1, DifferentiableAt ℂ F s)
    (hpole : HasRankinPoleOrderAtOne F m) :
    ∃ H : ℂ → ℂ, (∀ᶠ z : ℂ in 𝓝 1, DifferentiableAt ℂ H z) ∧ H 1 ≠ 0 ∧
      ∀ᶠ s : ℂ in 𝓝[≠] 1, (s - 1) ^ m * F s = H s := by
  rcases hasRankinPoleOrderAtOne_def F m ▸ hpole with ⟨c, hc, htend⟩
  let g : ℂ → ℂ := fun s ↦ (s - 1) ^ m * F s
  have _ : (𝓝[≠] (1 : ℂ)).NeBot := nhdsWithin_compl_one_neBot
  have hg_diff : ∀ᶠ s : ℂ in 𝓝[≠] 1, DifferentiableAt ℂ g s :=
    hF_diff.mono fun _ hs ↦ ((differentiableAt_id.sub (differentiableAt_const 1)).pow m).mul hs
  have hg_bdd : ∀ᶠ s : ℂ in 𝓝[≠] 1, ‖g s‖ ≤ ‖c‖ + 1 := by
    filter_upwards [htend.norm (Iio_mem_nhds (by linarith : ‖c‖ < ‖c‖ + 1))] with _ hs
    exact le_of_lt hs
  obtain ⟨U, hU_nhds, hU_sub⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hg_diff.and hg_bdd)
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hU_nhds
  have hV_nhds : V ∈ 𝓝 (1 : ℂ) := hV_open.mem_nhds h1V
  have hd_on : DifferentiableOn ℂ g (V \ {1}) := fun z hz ↦
    (hU_sub ⟨hV_sub hz.1, hz.2⟩).1.differentiableWithinAt
  have hbdd_above : BddAbove (norm ∘ g '' (V \ {1})) := by
    refine ⟨‖c‖ + 1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hU_sub ⟨hV_sub hz.1, hz.2⟩).2
  have hupd_on :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hV_nhds hd_on hbdd_above
  rw [htend.limUnder_eq] at hupd_on
  refine ⟨Function.update g 1 c,
    Filter.eventually_of_mem hV_nhds fun z hz ↦ hupd_on.differentiableAt (hV_open.mem_nhds hz),
    by simpa only [Function.update_self] using hc, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
  exact (Function.update_of_ne hs c g).symm

/-- **Holomorphic Ratio Extension Across $s = 1$**: for functions $F_1, F_2$ differentiable on
$\mathcal{N}_{[\ne]}(1)$ with pole orders $m_1, m_2$ at $s = 1$, $m_1 = m_2$ holds iff $F_1 / F_2$
extends to $H$ holomorphic near $1$ with $H(1) \ne 0$. -/
theorem exists_holomorphic_ratio_iff_poleOrder_eq {F₁ F₂ : ℂ → ℂ} {m₁ m₂ : ℕ}
    (hd₁ : ∀ᶠ s : ℂ in 𝓝[≠] 1, DifferentiableAt ℂ F₁ s)
    (hd₂ : ∀ᶠ s : ℂ in 𝓝[≠] 1, DifferentiableAt ℂ F₂ s)
    (hp₁ : HasRankinPoleOrderAtOne F₁ m₁) (hp₂ : HasRankinPoleOrderAtOne F₂ m₂) :
    (∃ H : ℂ → ℂ, (∀ᶠ z : ℂ in 𝓝 1, DifferentiableAt ℂ H z) ∧ H 1 ≠ 0 ∧
      ∀ᶠ s : ℂ in 𝓝[≠] 1, F₁ s / F₂ s = H s) ↔ m₁ = m₂ := by
  constructor
  · rintro ⟨H, hH_diff, hH_ne, hEq⟩
    exact (hasRankinPoleOrderAtOne_eq_iff_nonzeroRatio hp₁ hp₂).mpr
      ⟨H 1, hH_ne, (tendsto_nhdsWithin_of_tendsto_nhds
        hH_diff.self_of_nhds.continuousAt.tendsto).congr' (hEq.mono fun _ hs ↦ hs.symm)⟩
  · rintro rfl
    obtain ⟨H₁, hH₁_diff, hH₁_ne, hEq₁⟩ :=
      exists_holomorphic_extension_of_hasRankinPoleOrderAtOne hd₁ hp₁
    obtain ⟨H₂, hH₂_diff, hH₂_ne, hEq₂⟩ :=
      exists_holomorphic_extension_of_hasRankinPoleOrderAtOne hd₂ hp₂
    refine ⟨fun z ↦ H₁ z / H₂ z, ?_, div_ne_zero hH₁_ne hH₂_ne, ?_⟩
    · filter_upwards [hH₁_diff, hH₂_diff, hH₂_diff.self_of_nhds.continuousAt.eventually_ne hH₂_ne]
        with _ hz₁ hz₂ hnz₂
      exact hz₁.div hz₂ hnz₂
    · filter_upwards [self_mem_nhdsWithin, hEq₁, hEq₂] with s (hs : s ≠ 1) he₁ he₂
      rw [← he₁, ← he₂]
      exact (mul_div_mul_left (F₁ s) (F₂ s) (pow_ne_zero m₁ (sub_ne_zero.mpr hs))).symm

private lemma tendsto_ofReal_nhdsGT_one :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (𝓝[≠] 1) := by
  have hc0 : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  have h1c : (((1 : ℝ) : ℂ)) = 1 := Complex.ofReal_one
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((h1c ▸ hc0.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  exact fun heq ↦ hx.ne' (ofReal_eq_one.mp heq)

/-- Every function $F$ with asymptotic scalar pole order $m \in \mathbb{N}$ at $s = 1$ has
real-analytic logarithmic pole order $(m : \mathbb{R})$ as $x \to 1^+$. -/
theorem HasRankinPoleOrderAtOne.hasLogPoleOrderAtOne {F : ℂ → ℂ} {m : ℕ}
    (hpole : HasRankinPoleOrderAtOne F m) :
    HasLogPoleOrderAtOne F (m : ℝ) := by
  rcases hasRankinPoleOrderAtOne_def F m ▸ hpole with ⟨c, hc, htend⟩
  rw [hasLogPoleOrderAtOne_def]
  have hlog_tend : Tendsto (fun x : ℝ ↦ Real.log ‖((x : ℂ) - 1) ^ m * F (x : ℂ)‖)
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (Real.log ‖c‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hc)).tendsto.comp
      ((htend.comp tendsto_ofReal_nhdsGT_one).norm)
  have hsub_cont : ContinuousAt (fun x : ℝ ↦ x - 1) 1 := continuousAt_id.sub continuousAt_const
  have hsub_gt : Tendsto (fun x : ℝ ↦ x - 1) (nhdsWithin 1 (Set.Ioi 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [sub_self] using hsub_cont.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with _ hx
    exact sub_pos.mpr hx
  have hneg_log_top : Tendsto (fun x : ℝ ↦ -Real.log (x - 1)) (nhdsWithin 1 (Set.Ioi 1)) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub_gt)
  have hlim : Tendsto
      (fun x : ℝ ↦ (m : ℝ) + Real.log ‖((x : ℂ) - 1) ^ m * F (x : ℂ)‖ / (-Real.log (x - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (m : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hlog_tend.div_atTop hneg_log_top)
  have hIoo : Set.Ioo (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 2, isOpen_Iio, by norm_num, fun _ ⟨hx2, hx1⟩ ↦ ⟨hx1, hx2⟩⟩
  refine hlim.congr' ?_
  filter_upwards [hIoo, (htend.comp tendsto_ofReal_nhdsGT_one).eventually_ne hc]
    with x ⟨hx1, hx2⟩ hprod_ne
  dsimp only [Function.comp_apply] at hprod_ne
  have hsub_pos : 0 < x - 1 := sub_pos.mpr hx1
  have hneg_log_ne : -Real.log (x - 1) ≠ 0 :=
    neg_ne_zero.mpr (Real.log_neg hsub_pos (by linarith)).ne
  have hFx_ne : F (x : ℂ) ≠ 0 := fun h0 ↦ hprod_ne (by rw [h0, mul_zero])
  have hnorm_sub : ‖(x : ℂ) - 1‖ = x - 1 := by
    have hcast : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by simp
    rw [hcast, Complex.norm_of_nonneg hsub_pos.le]
  rw [norm_mul, norm_pow, hnorm_sub,
    Real.log_mul (pow_pos hsub_pos m).ne' (norm_ne_zero_iff.mpr hFx_ne), Real.log_pow, add_div]
  have hdiv : (m : ℝ) * Real.log (x - 1) / (-Real.log (x - 1)) = -(m : ℝ) := by
    calc
      (m : ℝ) * Real.log (x - 1) / (-Real.log (x - 1))
          = (-(m : ℝ)) * ((-Real.log (x - 1)) / (-Real.log (x - 1))) := by ring
      _ = -(m : ℝ) := by rw [div_self hneg_log_ne, mul_one]
  rw [hdiv]
  ring

/-- **Scalar Pole-Order Invariance under Finite-$S$ Transition**: if $\pi, \sigma$ satisfy
`IsJacquetShalikaBoundedOutside q S₁` and $L_{S_1} = \mathrm{transitionRankinProduct} \cdot L_{S_2}$
along `𝓝[≠] 1`, then $L_{S_1}$ and $L_{S_2}$ have identical scalar pole orders at $s = 1$. -/
theorem hasRankinPoleOrderAtOne_iff_of_transition {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S₁ S₂ : Finset Place} {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S₁ π) (hσ : IsJacquetShalikaBoundedOutside q S₁ σ)
    {L_S1 L_S2 : ℂ → ℂ}
    (hEq : L_S1 =ᶠ[𝓝[≠] 1] fun s ↦ transitionRankinProduct q π σ S₁ S₂ s * L_S2 s) (m : ℕ) :
    HasRankinPoleOrderAtOne L_S1 m ↔ HasRankinPoleOrderAtOne L_S2 m := by
  obtain ⟨hcont, hne⟩ := transitionRankinProduct_continuousAt_and_ne_zero_one (S₂ := S₂) hπ hσ
  have hmul : L_S1 =ᶠ[𝓝[≠] 1] fun s ↦ L_S2 s * transitionRankinProduct q π σ S₁ S₂ s :=
    hEq.mono fun _ hs ↦ hs.trans (mul_comm _ _)
  exact ⟨fun h₁ ↦ (hasRankinPoleOrderAtOne_mul_iff_of_continuousAt_ne_zero hcont hne m).mp
      (h₁.congr_nhdsWithin hmul),
    fun h₂ ↦ ((hasRankinPoleOrderAtOne_mul_iff_of_continuousAt_ne_zero hcont hne m).mpr h₂
      ).congr_nhdsWithin hmul.symm⟩

/-- Two-sided finite-set scalar pole-order comparison via $S_1 \cup S_2$. -/
theorem hasRankinPoleOrderAtOne_iff_of_union_transition {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S₁ S₂ : Finset Place} {π σ : GlobalSatakeSpace Place}
    (hπ₁ : IsJacquetShalikaBoundedOutside q S₁ π) (hσ₁ : IsJacquetShalikaBoundedOutside q S₁ σ)
    (hπ₂ : IsJacquetShalikaBoundedOutside q S₂ π) (hσ₂ : IsJacquetShalikaBoundedOutside q S₂ σ)
    {L_S1 L_S2 L_U : ℂ → ℂ}
    (hEq₁ : L_S1 =ᶠ[𝓝[≠] 1] fun s ↦ transitionRankinProduct q π σ S₁ (S₁ ∪ S₂) s * L_U s)
    (hEq₂ : L_S2 =ᶠ[𝓝[≠] 1] fun s ↦ transitionRankinProduct q π σ S₂ (S₁ ∪ S₂) s * L_U s)
    (m : ℕ) : HasRankinPoleOrderAtOne L_S1 m ↔ HasRankinPoleOrderAtOne L_S2 m :=
  (hasRankinPoleOrderAtOne_iff_of_transition hπ₁ hσ₁ hEq₁ m).trans
    (hasRankinPoleOrderAtOne_iff_of_transition hπ₂ hσ₂ hEq₂ m).symm

/-- Non-zero punctured ratio between $L_{S_1}$ and $L_{S_2}$ under a finite transition product. -/
theorem hasNonzeroRatioAtOne_of_transition {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S₁ S₂ : Finset Place} {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S₁ π) (hσ : IsJacquetShalikaBoundedOutside q S₁ σ)
    {L_S1 L_S2 : ℂ → ℂ}
    (hEq : L_S1 =ᶠ[𝓝[≠] 1] fun s ↦ transitionRankinProduct q π σ S₁ S₂ s * L_S2 s)
    (hL₂_ne : ∀ᶠ s : ℂ in 𝓝[≠] 1, L_S2 s ≠ 0) :
    HasNonzeroRatioAtOne L_S1 L_S2 := by
  obtain ⟨hcont, hne⟩ := transitionRankinProduct_continuousAt_and_ne_zero_one (S₂ := S₂) hπ hσ
  refine ⟨transitionRankinProduct q π σ S₁ S₂ 1, hne,
    (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto).congr' ?_⟩
  filter_upwards [hEq, hL₂_ne] with s hs hnz
  rw [hs, mul_div_cancel_right₀ _ hnz]

end MirabolicExcisionBridge

/-! ### 2. Headline Isobaric Decomposition Uniqueness and Strong Multiplicity One -/

section HeadlineIsobaricUniqueness

/-- Global unramified cuspidal Rankin–Selberg space over places `Place` and cuspidal classes `C`,
combining local Satake systems subject to Jacquet–Shalika bounds with partial Rankin–Selberg
$L$-functions $L^S(s, \pi \times \widetilde{\tau})$, finite-place transition factorization,
convergent Euler products on $\mathrm{Re}(s) > 1$, and the diagonal cuspidal simple-pole dichotomy
at $s = 1$. -/
structure CuspidalRankinSpace (Place C : Type*) [DecidableEq Place] where
  /-- Local residue cardinalities $q_v$ at places $v \in \mathrm{Place}$. -/
  q : Place → ℝ
  /-- Global unramified Satake system of each cuspidal constituent $\pi \in C$. -/
  satake : C → GlobalSatakeSpace Place
  /-- Partial Rankin–Selberg $L$-function $L^S(s, \pi \times \widetilde{\tau})$ outside $S$. -/
  partialL : C → C → Finset Place → ℂ → ℂ
  /-- Placewise Jacquet–Shalika bound outside `(satake π).ramified`. -/
  jacquet_shalika : ∀ π : C, IsJacquetShalikaBoundedOutside q (satake π).ramified (satake π)
  /-- Punctured holomorphicity of $L^S(s, \pi \times \widetilde{\tau})$ near $s = 1$. -/
  differentiableAt_partialL : ∀ (π τ : C) (S : Finset Place),
    (satake π).ramified ∪ (satake τ).ramified ⊆ S →
      ∀ᶠ s : ℂ in 𝓝[≠] 1, DifferentiableAt ℂ (partialL π τ S) s
  /-- Finite-place Euler transition relation between $L^{S_0}$ and $L^S$ for $S_0 \subseteq S$. -/
  partialL_transition : ∀ (π τ : C) {S₀ S : Finset Place},
    (satake π).ramified ∪ (satake τ).ramified ⊆ S₀ → S₀ ⊆ S →
      partialL π τ S₀ =ᶠ[𝓝[≠] 1]
        fun s ↦ transitionRankinProduct q (satake π) (satake τ) S₀ S s * partialL π τ S s
  /-- Convergent partial Euler product over $v \notin S$ throughout $\mathrm{Re}(s) > 1$. -/
  euler_hasProd : ∀ (π τ : C) (S : Finset Place),
    (satake π).ramified ∪ (satake τ).ramified ⊆ S → ∀ {s : ℂ}, 1 < s.re →
      HasProd (fun v : Place ↦
        if v ∈ S then (1 : ℂ) else systemLocalRankinFactor q (satake π) (satake τ) v s)
        (partialL π τ S s)
  /-- Diagonal simple pole of order $1$ at $s = 1$ when $\pi = \tau$. -/
  cuspidal_pole_self : ∀ π : C, ∃ S₀ : Finset Place,
    (satake π).ramified ⊆ S₀ ∧ HasRankinPoleOrderAtOne (partialL π π S₀) 1
  /-- Off-diagonal holomorphy and non-vanishing (pole order $0$) at $s = 1$ when $\pi \ne \tau$. -/
  cuspidal_pole_of_ne : ∀ {π τ : C}, π ≠ τ → ∃ S₀ : Finset Place,
    (satake π).ramified ∪ (satake τ).ramified ⊆ S₀ ∧ HasRankinPoleOrderAtOne (partialL π τ S₀) 0

/-- Global Satake system `isobaricSumList (L.map R.satake)` of `L : List C`. -/
def CuspidalRankinSpace.isobaricSatake {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (L : List C) : GlobalSatakeSpace Place :=
  isobaricSumList (L.map R.satake)

/-- Combined finite ramified locus of all cuspidal constituents in `L : List C`. -/
def CuspidalRankinSpace.isobaricRamified {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (L : List C) : Finset Place := (R.isobaricSatake L).ramified

/-- Partial Rankin–Selberg $L$-function $L^S(s, (\boxplus L) \times \widetilde{\tau})$. -/
noncomputable def CuspidalRankinSpace.isobaricL {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (L : List C) (τ : C) (S : Finset Place) (s : ℂ) : ℂ :=
  (L.map fun π ↦ R.partialL π τ S s).prod

/-- Total untwisted self-Rankin–Selberg partial $L$-function $\prod_{\tau \in L} L^S(s, L \times
\widetilde{\tau})$. -/
noncomputable def CuspidalRankinSpace.selfIsobaricL {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (L : List C) (S : Finset Place) (s : ℂ) : ℂ :=
  (L.map fun τ ↦ R.isobaricL L τ S s).prod

/-- Definitional unfolding of `CuspidalRankinSpace.selfIsobaricL`. -/
theorem CuspidalRankinSpace.selfIsobaricL_def {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (L : List C) (S : Finset Place) (s : ℂ) :
    R.selfIsobaricL L S s = (L.map fun τ ↦ R.isobaricL L τ S s).prod := rfl

@[simp] theorem CuspidalRankinSpace.isobaricSatake_cons {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (π : C) (L : List C) :
    R.isobaricSatake (π :: L) = isobaricSumPair (R.satake π) (R.isobaricSatake L) := rfl
@[simp] theorem CuspidalRankinSpace.isobaricRamified_nil {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) : R.isobaricRamified [] = ∅ := rfl
@[simp] theorem CuspidalRankinSpace.isobaricRamified_cons {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (π : C) (L : List C) :
    R.isobaricRamified (π :: L) = (R.satake π).ramified ∪ R.isobaricRamified L := rfl
theorem CuspidalRankinSpace.isobaricRamified_singleton {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (π : C) : R.isobaricRamified [π] = (R.satake π).ramified := by
  rw [isobaricRamified_cons, isobaricRamified_nil, Finset.union_empty]
@[simp] theorem CuspidalRankinSpace.isobaricL_nil {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (τ : C) (S : Finset Place) (s : ℂ) : R.isobaricL [] τ S s = 1
  := rfl
@[simp] theorem CuspidalRankinSpace.isobaricL_cons {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (π : C) (L : List C) (τ : C) (S : Finset Place) (s : ℂ) :
    R.isobaricL (π :: L) τ S s = R.partialL π τ S s * R.isobaricL L τ S s := List.prod_cons
@[simp] theorem CuspidalRankinSpace.isobaricL_singleton {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (π τ : C) (S : Finset Place) :
    R.isobaricL [π] τ S = R.partialL π τ S := funext fun s ↦ by simp [CuspidalRankinSpace.isobaricL]

private lemma union_cons_ramified_subset {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) {π τ : C} {tail : List C} {S : Finset Place}
    (hS : R.isobaricRamified (π :: tail) ∪ (R.satake τ).ramified ⊆ S) :
    ((R.satake π).ramified ∪ (R.satake τ).ramified ⊆ S) ∧
      (R.isobaricRamified tail ∪ (R.satake τ).ramified ⊆ S) :=
  ⟨Finset.union_subset (Finset.subset_union_left.trans (Finset.subset_union_left.trans hS))
      (Finset.subset_union_right.trans hS),
    Finset.union_subset (Finset.subset_union_right.trans (Finset.subset_union_left.trans hS))
      (Finset.subset_union_right.trans hS)⟩

private lemma union_pair_ramified_subset {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) {L₁ L₂ : List C} {τ : C} {S : Finset Place}
    (hS : R.isobaricRamified L₁ ∪ R.isobaricRamified L₂ ∪ (R.satake τ).ramified ⊆ S) :
    (R.isobaricRamified L₁ ∪ (R.satake τ).ramified ⊆ S) ∧
      (R.isobaricRamified L₂ ∪ (R.satake τ).ramified ⊆ S) :=
  ⟨Finset.union_subset (Finset.subset_union_left.trans (Finset.subset_union_left.trans hS))
      (Finset.subset_union_right.trans hS),
    Finset.union_subset (Finset.subset_union_right.trans (Finset.subset_union_left.trans hS))
      (Finset.subset_union_right.trans hS)⟩

/-- Uniform finite-$S$ simple pole for diagonal cuspidal pairs at every admissible $S$. -/
theorem CuspidalRankinSpace.hasRankinPoleOrderAtOne_partialL_self {Place C : Type*}
    [DecidableEq Place] (R : CuspidalRankinSpace Place C) (π : C) {S : Finset Place}
    (hS : (R.satake π).ramified ⊆ S) : HasRankinPoleOrderAtOne (R.partialL π π S) 1 := by
  obtain ⟨S₀, hS₀_ram, hpole₀⟩ := R.cuspidal_pole_self π
  have hjs₀ := (R.jacquet_shalika π).mono hS₀_ram
  have hjsS := (R.jacquet_shalika π).mono hS
  exact (hasRankinPoleOrderAtOne_iff_of_union_transition hjs₀ hjs₀ hjsS hjsS
    (R.partialL_transition π π (Finset.union_subset hS₀_ram hS₀_ram) Finset.subset_union_left)
    (R.partialL_transition π π (Finset.union_subset hS hS) Finset.subset_union_right) 1).mp hpole₀

/-- Uniform finite-$S$ holomorphy and non-vanishing (pole order $0$) for off-diagonal pairs
$\pi \ne \tau$. -/
theorem CuspidalRankinSpace.hasRankinPoleOrderAtOne_partialL_of_ne {Place C : Type*}
    [DecidableEq Place] (R : CuspidalRankinSpace Place C) {π τ : C} (hne : π ≠ τ)
    {S : Finset Place} (hS : (R.satake π).ramified ∪ (R.satake τ).ramified ⊆ S) :
    HasRankinPoleOrderAtOne (R.partialL π τ S) 0 := by
  obtain ⟨S₀, hS₀_ram, hpole₀⟩ := R.cuspidal_pole_of_ne hne
  exact (hasRankinPoleOrderAtOne_iff_of_union_transition
    ((R.jacquet_shalika π).mono (Finset.subset_union_left.trans hS₀_ram))
    ((R.jacquet_shalika τ).mono (Finset.subset_union_right.trans hS₀_ram))
    ((R.jacquet_shalika π).mono (Finset.subset_union_left.trans hS))
    ((R.jacquet_shalika τ).mono (Finset.subset_union_right.trans hS))
    (R.partialL_transition π τ hS₀_ram Finset.subset_union_left)
    (R.partialL_transition π τ hS Finset.subset_union_right) 0).mp hpole₀

/-- Punctured holomorphicity of `R.isobaricL L τ S` near $s = 1$. -/
theorem CuspidalRankinSpace.differentiableAt_isobaricL {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (L : List C) (τ : C) {S : Finset Place}
    (hS : R.isobaricRamified L ∪ (R.satake τ).ramified ⊆ S) :
    ∀ᶠ s : ℂ in 𝓝[≠] 1, DifferentiableAt ℂ (R.isobaricL L τ S) s := by
  induction L with
  | nil => exact Filter.Eventually.of_forall fun _ ↦ differentiableAt_const (1 : ℂ)
  | cons π tail ih =>
    obtain ⟨hπτ, htail_S⟩ := union_cons_ramified_subset R hS
    rw [funext (R.isobaricL_cons π tail τ S)]
    filter_upwards [R.differentiableAt_partialL π τ S hπτ, ih htail_S] with _ hd₁ hd₂
    exact hd₁.mul hd₂

/-- Convergent partial Euler product for `R.isobaricL L τ S s` on $\mathrm{Re}(s) > 1$. -/
theorem CuspidalRankinSpace.isobaricL_euler_hasProd {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (L : List C) (τ : C) (S : Finset Place)
    (hS : R.isobaricRamified L ∪ (R.satake τ).ramified ⊆ S) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : Place ↦
      if v ∈ S then (1 : ℂ) else
        systemLocalRankinFactor R.q (R.isobaricSatake L) (R.satake τ) v s)
      (R.isobaricL L τ S s) := by
  induction L with
  | nil => simp [CuspidalRankinSpace.isobaricSatake]
  | cons π tail ih =>
    obtain ⟨hπτ, htail_S⟩ := union_cons_ramified_subset R hS
    have hmul := (R.euler_hasProd π τ S hπτ hs).mul (ih htail_S)
    rw [isobaricL_cons]
    have hfg : (fun v : Place ↦
        (if v ∈ S then (1 : ℂ) else systemLocalRankinFactor R.q (R.satake π) (R.satake τ) v s) *
          if v ∈ S then (1 : ℂ) else
            systemLocalRankinFactor R.q (R.isobaricSatake tail) (R.satake τ) v s) =
        (fun v : Place ↦
          if v ∈ S then (1 : ℂ) else
            systemLocalRankinFactor R.q (R.isobaricSatake (π :: tail)) (R.satake τ) v s) := by
      funext v
      by_cases hv : v ∈ S
      · simp [hv]
      · simp [hv, systemLocalRankinFactor_isobaricSumPair_left]
    rwa [← hfg]

/-- **Exact Isobaric Pole-Order Theorem**: for any admissible finite set $S$, `R.isobaricL L τ S`
has asymptotic pole order `L.count τ` at $s = 1$. -/
theorem CuspidalRankinSpace.hasRankinPoleOrderAtOne_isobaricL {Place C : Type*}
    [DecidableEq Place] [DecidableEq C] (R : CuspidalRankinSpace Place C)
    (L : List C) (τ : C) {S : Finset Place}
    (hS : R.isobaricRamified L ∪ (R.satake τ).ramified ⊆ S) :
    HasRankinPoleOrderAtOne (R.isobaricL L τ S) (L.count τ) := by
  induction L with
  | nil =>
    rw [List.count_nil]
    exact hasRankinPoleOrderAtOne_const one_ne_zero
  | cons π tail ih =>
    obtain ⟨hπτ, htail_S⟩ := union_cons_ramified_subset R hS
    rw [funext (R.isobaricL_cons π tail τ S)]
    by_cases hEq : π = τ
    · subst hEq
      rw [List.count_cons_self, add_comm]
      exact (R.hasRankinPoleOrderAtOne_partialL_self π (Finset.subset_union_left.trans hπτ)).mul
        (ih htail_S)
    · rw [List.count_cons_of_ne hEq]
      simpa only [zero_add] using (R.hasRankinPoleOrderAtOne_partialL_of_ne hEq hπτ).mul
        (ih htail_S)

/-- Exact scalar pole-order characterization `HasRankinPoleOrderAtOne (R.isobaricL L τ S) m ↔
m = L.count τ`. -/
theorem CuspidalRankinSpace.hasRankinPoleOrderAtOne_isobaricL_iff {Place C : Type*}
    [DecidableEq Place] [DecidableEq C] (R : CuspidalRankinSpace Place C)
    (L : List C) (τ : C) {S : Finset Place}
    (hS : R.isobaricRamified L ∪ (R.satake τ).ramified ⊆ S) (m : ℕ) :
    HasRankinPoleOrderAtOne (R.isobaricL L τ S) m ↔ m = L.count τ :=
  ⟨fun hm ↦ hm.unique (R.hasRankinPoleOrderAtOne_isobaricL L τ hS),
    fun hm ↦ hm ▸ R.hasRankinPoleOrderAtOne_isobaricL L τ hS⟩

/-- Exact real-analytic logarithmic pole order `(L.count τ : ℝ)` of `R.isobaricL L τ S` at
$s = 1^+$. -/
theorem CuspidalRankinSpace.hasLogPoleOrderAtOne_isobaricL {Place C : Type*}
    [DecidableEq Place] [DecidableEq C] (R : CuspidalRankinSpace Place C)
    (L : List C) (τ : C) {S : Finset Place}
    (hS : R.isobaricRamified L ∪ (R.satake τ).ramified ⊆ S) :
    HasLogPoleOrderAtOne (R.isobaricL L τ S) (L.count τ : ℝ) :=
  (R.hasRankinPoleOrderAtOne_isobaricL L τ hS).hasLogPoleOrderAtOne

/-- Bridge between analytic pole orders of `R.isobaricL` and any `AnalyticRankinPoleHom C`. -/
theorem CuspidalRankinSpace.hasRankinPoleOrderAtOne_isobaricL_iff_poleOrder {Place C : Type*}
    [DecidableEq Place] [DecidableEq C] (R : CuspidalRankinSpace Place C)
    (D : AnalyticRankinPoleHom C) (L : List C) (τ : C) {S : Finset Place}
    (hS : R.isobaricRamified L ∪ (R.satake τ).ramified ⊆ S) (m : ℕ) :
    HasRankinPoleOrderAtOne (R.isobaricL L τ S) m ↔ (m : ℤ) = D.poleOrder L τ := by
  rw [R.hasRankinPoleOrderAtOne_isobaricL_iff L τ hS, poleOrder_eq_count]
  exact ⟨congrArg Nat.cast, Int.ofNat.inj⟩

/-- **Headline Isobaric Decomposition Uniqueness Theorem** (Jacquet–Shalika 1981, Part II,
Theorem 4.4): over any `CuspidalRankinSpace`, `L₁.Perm L₂` holds iff for every $\tau \in C$ there
exist ($\tau$-dependent) admissible finite place sets $S_1, S_2$ and $m \in \mathbb{N}$ such that
$L^{S_1}(s, L_1 \times \widetilde{\tau})$ and $L^{S_2}(s, L_2 \times \widetilde{\tau})$ both have
pole order $m$ at $s = 1$. -/
theorem isobaricDecomposition_unique_perm {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) {L₁ L₂ : List C} :
    L₁.Perm L₂ ↔ ∀ τ : C, ∃ (S₁ S₂ : Finset Place) (m : ℕ),
      R.isobaricRamified L₁ ∪ (R.satake τ).ramified ⊆ S₁ ∧
      R.isobaricRamified L₂ ∪ (R.satake τ).ramified ⊆ S₂ ∧
      HasRankinPoleOrderAtOne (R.isobaricL L₁ τ S₁) m ∧
      HasRankinPoleOrderAtOne (R.isobaricL L₂ τ S₂) m := by
  classical
  rw [List.perm_iff_count]
  refine ⟨fun hcount τ ↦ ⟨_, _, L₁.count τ, Finset.Subset.refl _, Finset.Subset.refl _,
    R.hasRankinPoleOrderAtOne_isobaricL L₁ τ (Finset.Subset.refl _),
    hcount τ ▸ R.hasRankinPoleOrderAtOne_isobaricL L₂ τ (Finset.Subset.refl _)⟩, fun h τ ↦ ?_⟩
  obtain ⟨S₁, S₂, m, hS₁, hS₂, hp₁, hp₂⟩ := h τ
  exact ((R.hasRankinPoleOrderAtOne_isobaricL_iff L₁ τ hS₁ m).mp hp₁).symm.trans
    ((R.hasRankinPoleOrderAtOne_isobaricL_iff L₂ τ hS₂ m).mp hp₂)

/-- **Punctured Non-Zero Ratio Characterization of Isobaric Uniqueness**: `L₁.Perm L₂` holds iff
for every $\tau \in C$ there exists an admissible finite set $S(\tau)$ such that
`HasNonzeroRatioAtOne (R.isobaricL L₁ τ S) (R.isobaricL L₂ τ S)`. -/
theorem isobaricDecomposition_iff_nonzeroRatio {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) {L₁ L₂ : List C} :
    L₁.Perm L₂ ↔ ∀ τ : C, ∃ S : Finset Place,
      R.isobaricRamified L₁ ∪ R.isobaricRamified L₂ ∪ (R.satake τ).ramified ⊆ S ∧
      HasNonzeroRatioAtOne (R.isobaricL L₁ τ S) (R.isobaricL L₂ τ S) := by
  classical
  rw [List.perm_iff_count]
  constructor
  · intro hcount τ
    obtain ⟨hU₁, hU₂⟩ := union_pair_ramified_subset R (L₁ := L₁) (L₂ := L₂) (τ := τ)
      (Finset.Subset.refl _)
    exact ⟨_, Finset.Subset.refl _, (hasRankinPoleOrderAtOne_eq_iff_nonzeroRatio
      (R.hasRankinPoleOrderAtOne_isobaricL L₁ τ hU₁)
      (R.hasRankinPoleOrderAtOne_isobaricL L₂ τ hU₂)).mp (hcount τ)⟩
  · intro h τ
    obtain ⟨S, hS, hratio⟩ := h τ
    obtain ⟨hS₁, hS₂⟩ := union_pair_ramified_subset R hS
    exact (hasRankinPoleOrderAtOne_eq_iff_nonzeroRatio
      (R.hasRankinPoleOrderAtOne_isobaricL L₁ τ hS₁)
      (R.hasRankinPoleOrderAtOne_isobaricL L₂ τ hS₂)).mpr hratio

/-- **Holomorphic Non-Zero Ratio Characterization of Isobaric Uniqueness**: `L₁.Perm L₂` holds iff
for every $\tau \in C$ there exist an admissible finite set $S(\tau)$ and $H_\tau$ holomorphic near
$1$ with $H_\tau(1) \ne 0$ agreeing with the partial $L$-ratio on `𝓝[≠] 1`. -/
theorem isobaricDecomposition_iff_holomorphicRatio {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) {L₁ L₂ : List C} :
    L₁.Perm L₂ ↔ ∀ τ : C, ∃ (S : Finset Place) (H : ℂ → ℂ),
      R.isobaricRamified L₁ ∪ R.isobaricRamified L₂ ∪ (R.satake τ).ramified ⊆ S ∧
      (∀ᶠ z : ℂ in 𝓝 1, DifferentiableAt ℂ H z) ∧ H 1 ≠ 0 ∧
      ∀ᶠ s : ℂ in 𝓝[≠] 1, R.isobaricL L₁ τ S s / R.isobaricL L₂ τ S s = H s := by
  classical
  rw [List.perm_iff_count]
  constructor
  · intro hcount τ
    obtain ⟨hU₁, hU₂⟩ := union_pair_ramified_subset R (L₁ := L₁) (L₂ := L₂) (τ := τ)
      (Finset.Subset.refl _)
    obtain ⟨H, hHd, hHn, hEq⟩ := (exists_holomorphic_ratio_iff_poleOrder_eq
      (R.differentiableAt_isobaricL L₁ τ hU₁) (R.differentiableAt_isobaricL L₂ τ hU₂)
      (R.hasRankinPoleOrderAtOne_isobaricL L₁ τ hU₁)
      (R.hasRankinPoleOrderAtOne_isobaricL L₂ τ hU₂)).mpr (hcount τ)
    exact ⟨_, H, Finset.Subset.refl _, hHd, hHn, hEq⟩
  · intro h τ
    obtain ⟨S, H, hS, hHd, hHn, hEq⟩ := h τ
    obtain ⟨hS₁, hS₂⟩ := union_pair_ramified_subset R hS
    exact (exists_holomorphic_ratio_iff_poleOrder_eq
      (R.differentiableAt_isobaricL L₁ τ hS₁) (R.differentiableAt_isobaricL L₂ τ hS₂)
      (R.hasRankinPoleOrderAtOne_isobaricL L₁ τ hS₁)
      (R.hasRankinPoleOrderAtOne_isobaricL L₂ τ hS₂)).mp ⟨H, hHd, hHn, hEq⟩

/-- **Logarithmic Residue / Pole-Order Characterization of Isobaric Uniqueness**: `L₁.Perm L₂`
holds iff for every $\tau \in C$ there exist admissible finite sets $S_1, S_2$ and $\mu \in
\mathbb{R}$ such that `R.isobaricL L₁ τ S₁` and `R.isobaricL L₂ τ S₂` share logarithmic pole order
$\mu$ as $x \to 1^+$. -/
theorem isobaricDecomposition_iff_logPoleOrder {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) {L₁ L₂ : List C} :
    L₁.Perm L₂ ↔ ∀ τ : C, ∃ (S₁ S₂ : Finset Place) (μ : ℝ),
      R.isobaricRamified L₁ ∪ (R.satake τ).ramified ⊆ S₁ ∧
      R.isobaricRamified L₂ ∪ (R.satake τ).ramified ⊆ S₂ ∧
      HasLogPoleOrderAtOne (R.isobaricL L₁ τ S₁) μ ∧
      HasLogPoleOrderAtOne (R.isobaricL L₂ τ S₂) μ := by
  classical
  rw [List.perm_iff_count]
  refine ⟨fun hcount τ ↦ ⟨_, _, (L₁.count τ : ℝ), Finset.Subset.refl _, Finset.Subset.refl _,
    R.hasLogPoleOrderAtOne_isobaricL L₁ τ (Finset.Subset.refl _),
    hcount τ ▸ R.hasLogPoleOrderAtOne_isobaricL L₂ τ (Finset.Subset.refl _)⟩, fun h τ ↦ ?_⟩
  obtain ⟨S₁, S₂, μ, hS₁, hS₂, hμ₁, hμ₂⟩ := h τ
  exact Nat.cast_injective (((R.hasLogPoleOrderAtOne_isobaricL L₁ τ hS₁).unique hμ₁).trans
    (hμ₂.unique (R.hasLogPoleOrderAtOne_isobaricL L₂ τ hS₂)))

/-- **Isobaric Summand Cancellation**: `(K ++ L₁)` and `(K ++ L₂)` have matching twisted partial
Rankin–Selberg pole orders at $s = 1$ if and only if `L₁.Perm L₂`. -/
theorem isobaricDecomposition_cancel_left_iff_perm {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) (K : List C) {L₁ L₂ : List C} :
    (∀ τ : C, ∃ (S₁ S₂ : Finset Place) (m : ℕ),
      R.isobaricRamified (K ++ L₁) ∪ (R.satake τ).ramified ⊆ S₁ ∧
      R.isobaricRamified (K ++ L₂) ∪ (R.satake τ).ramified ⊆ S₂ ∧
      HasRankinPoleOrderAtOne (R.isobaricL (K ++ L₁) τ S₁) m ∧
      HasRankinPoleOrderAtOne (R.isobaricL (K ++ L₂) τ S₂) m) ↔ L₁.Perm L₂ := by
  rw [← isobaricDecomposition_unique_perm R, List.perm_append_left_iff]

private lemma list_prod_hasRankinPoleOrderAtOne {α : Type*} (M : List α) (f : α → ℂ → ℂ)
    (ord : α → ℕ) (h : ∀ a ∈ M, HasRankinPoleOrderAtOne (f a) (ord a)) :
    HasRankinPoleOrderAtOne (fun s ↦ (M.map fun a ↦ f a s).prod) (M.map ord).sum := by
  induction M with
  | nil => exact hasRankinPoleOrderAtOne_const one_ne_zero
  | cons a tail ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (h a List.mem_cons_self).mul (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

private lemma sum_map_count_eq_rankinPolePairing {C : Type*} [DecidableEq C] (L : List C) :
    (((L.map fun τ ↦ L.count τ).sum : ℕ) : ℤ) =
      rankinPolePairing (ofIsobaricList L) (ofIsobaricList L) := by
  have hsub : ∀ M : List C, (((M.map fun τ ↦ L.count τ).sum : ℕ) : ℤ) =
      rankinPolePairing (ofIsobaricList L) (ofIsobaricList M) := fun M ↦ by
    induction M with
    | nil => simp [rankinPolePairing_apply]
    | cons a tail ih =>
      rw [List.map_cons, List.sum_cons, Nat.cast_add, ih, ofIsobaricList_cons,
        rankinPolePairing_add_right, rankinPolePairing_ofIsobaricList_single]
  exact hsub L

/-- Total self-Rankin–Selberg pole-order formula: for `R.isobaricRamified L ⊆ S`, `R.selfIsobaricL
L S` has scalar pole order `(L.map (L.count ·)).sum`, matching `rankinPolePairing` of
`ofIsobaricList L`. -/
theorem hasRankinPoleOrderAtOne_selfIsobaricL {Place C : Type*} [DecidableEq Place]
    [DecidableEq C] (R : CuspidalRankinSpace Place C) (L : List C) {S : Finset Place}
    (hS : R.isobaricRamified L ⊆ S) :
    HasRankinPoleOrderAtOne (R.selfIsobaricL L S) ((L.map fun τ ↦ L.count τ).sum) ∧
      (((L.map fun τ ↦ L.count τ).sum : ℕ) : ℤ) =
        rankinPolePairing (ofIsobaricList L) (ofIsobaricList L) := by
  have hmem_ram : ∀ τ ∈ L, (R.satake τ).ramified ⊆ R.isobaricRamified L := fun τ hτ _ hv ↦ by
    rw [CuspidalRankinSpace.isobaricRamified, CuspidalRankinSpace.isobaricSatake,
      mem_ramified_isobaricSumList_iff]
    exact ⟨R.satake τ, List.mem_map_of_mem hτ, hv⟩
  exact ⟨list_prod_hasRankinPoleOrderAtOne L (fun τ ↦ R.isobaricL L τ S) (fun τ ↦ L.count τ)
    fun τ hτ ↦ R.hasRankinPoleOrderAtOne_isobaricL L τ
      (Finset.union_subset hS ((hmem_ram τ hτ).trans hS)),
    sum_map_count_eq_rankinPolePairing L⟩

/-- **Analytic Irreducibility / Cuspidality Criterion**: for `R.isobaricRamified L ⊆ S`, the total
self-Rankin–Selberg $L$-function `R.selfIsobaricL L S` has simple pole order $1$ at $s = 1$ if and
only if $L = [\pi]$ is a singleton cuspidal constituent. -/
theorem hasRankinPoleOrderAtOne_selfIsobaricL_one_iff_singleton {Place C : Type*}
    [DecidableEq Place] (R : CuspidalRankinSpace Place C) {L : List C} {S : Finset Place}
    (hS : R.isobaricRamified L ⊆ S) :
    HasRankinPoleOrderAtOne (R.selfIsobaricL L S) 1 ↔ ∃ π : C, L = [π] := by
  classical
  obtain ⟨hpole, hcast⟩ := hasRankinPoleOrderAtOne_selfIsobaricL R L hS
  rw [← rankinPolePairing_ofIsobaricList_self_eq_one_iff]
  refine ⟨fun h1 ↦ by rw [← hcast, ← h1.unique hpole, Nat.cast_one], fun hpair ↦ ?_⟩
  have heq_int : (((L.map fun τ ↦ L.count τ).sum : ℕ) : ℤ) = (1 : ℕ) := by
    rw [hcast, hpair, Nat.cast_one]
  exact Int.ofNat.inj heq_int ▸ hpole

/-- **Analytic Multiplicity-Free Criterion**: for `R.isobaricRamified L ⊆ S`, `R.selfIsobaricL L S`
has pole order `L.length` at $s = 1$ if and only if `L.Nodup`. -/
theorem hasRankinPoleOrderAtOne_selfIsobaricL_length_iff_nodup {Place C : Type*}
    [DecidableEq Place] (R : CuspidalRankinSpace Place C) {L : List C} {S : Finset Place}
    (hS : R.isobaricRamified L ⊆ S) :
    HasRankinPoleOrderAtOne (R.selfIsobaricL L S) L.length ↔ L.Nodup := by
  classical
  obtain ⟨hpole, hcast⟩ := hasRankinPoleOrderAtOne_selfIsobaricL R L hS
  rw [← rankinPolePairing_ofIsobaricList_self_eq_length_iff_nodup]
  exact ⟨fun hlen ↦ by rw [← hcast, ← hlen.unique hpole],
    fun hpair ↦ (Int.ofNat.inj (hcast.trans hpair)).symm ▸ hpole⟩

/-- **Outside-Finite-$S$ Satake Multiset Rigidity for Isobaric Sums**: if two formal isobaric sums
$L_1, L_2$ satisfy `SatakeEquivOutside S (R.isobaricSatake L₁) (R.isobaricSatake L₂)` for *any*
finite set of places $S$, then `L₁.Perm L₂`. -/
theorem perm_of_satakeEquivOutside_isobaricSatake {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) {S : Finset Place} {L₁ L₂ : List C}
    (hsat : SatakeEquivOutside S (R.isobaricSatake L₁) (R.isobaricSatake L₂)) :
    L₁.Perm L₂ := by
  classical
  rw [List.perm_iff_count]
  intro τ
  let U : Finset Place :=
    (R.isobaricRamified L₁ ∪ R.isobaricRamified L₂ ∪ (R.satake τ).ramified) ∪ S
  obtain ⟨hU₁, hU₂⟩ := union_pair_ramified_subset R (L₁ := L₁) (L₂ := L₂) (τ := τ)
    Finset.subset_union_left
  have heq_real : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1),
      R.isobaricL L₁ τ U (x : ℂ) = R.isobaricL L₂ τ U (x : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hx_re : 1 < ((x : ℂ)).re := by simpa only [ofReal_re] using hx
    have hp₁ := R.isobaricL_euler_hasProd L₁ τ U hU₁ hx_re
    have hp₂ := R.isobaricL_euler_hasProd L₂ τ U hU₂ hx_re
    have hfun_eq :
        (fun v : Place ↦ if v ∈ U then (1 : ℂ) else
          systemLocalRankinFactor R.q (R.isobaricSatake L₁) (R.satake τ) v (x : ℂ)) =
        (fun v : Place ↦ if v ∈ U then (1 : ℂ) else
          systemLocalRankinFactor R.q (R.isobaricSatake L₂) (R.satake τ) v (x : ℂ)) := by
      ext v
      by_cases hv : v ∈ U
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        exact systemLocalRankinFactor_congr_of_satakeEquivOutside R.q
          (hsat.mono Finset.subset_union_right) (SatakeEquivOutside.refl U (R.satake τ)) hv (x : ℂ)
    rw [hfun_eq] at hp₁
    exact hp₁.unique hp₂
  exact Nat.cast_injective
    (((R.hasLogPoleOrderAtOne_isobaricL L₁ τ hU₁).congr_eventually heq_real).unique
      (R.hasLogPoleOrderAtOne_isobaricL L₂ τ hU₂))

/-- **Unramified Satake Multiset Rigidity Equivalence**: `AlmostEverywhereSatakeEquiv` between
`R.isobaricSatake L₁` and `R.isobaricSatake L₂` holds if and only if `L₁.Perm L₂`. -/
theorem isobaricDecomposition_iff_almostEverywhereSatakeEquiv {Place C : Type*}
    [DecidableEq Place] (R : CuspidalRankinSpace Place C) {L₁ L₂ : List C} :
    AlmostEverywhereSatakeEquiv (R.isobaricSatake L₁) (R.isobaricSatake L₂) ↔ L₁.Perm L₂ :=
  ⟨fun ⟨_, hS⟩ ↦ perm_of_satakeEquivOutside_isobaricSatake R hS,
    fun hperm ↦ almostEverywhereSatakeEquiv_of_perm (hperm.map R.satake)⟩

/-- **Strong Multiplicity One (Analytic Pole Form)**: single cuspidal representations $\pi_1, \pi_2$
agree iff their singleton partial Rankin–Selberg $L$-functions share pole orders at $s = 1$. -/
theorem cuspidal_strong_multiplicity_one_pole {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) {π₁ π₂ : C} :
    (∀ τ : C, ∃ (S₁ S₂ : Finset Place) (m : ℕ),
      (R.satake π₁).ramified ∪ (R.satake τ).ramified ⊆ S₁ ∧
      (R.satake π₂).ramified ∪ (R.satake τ).ramified ⊆ S₂ ∧
      HasRankinPoleOrderAtOne (R.partialL π₁ τ S₁) m ∧
      HasRankinPoleOrderAtOne (R.partialL π₂ τ S₂) m) ↔ π₁ = π₂ := by
  have hiff := isobaricDecomposition_unique_perm R (L₁ := [π₁]) (L₂ := [π₂])
  simp only [List.perm_singleton, List.cons.injEq, and_true,
    CuspidalRankinSpace.isobaricRamified_singleton,
    CuspidalRankinSpace.isobaricL_singleton] at hiff
  exact hiff.symm

/-- **Strong Multiplicity One (Unramified Satake Form)** (Jacquet–Shalika 1981, Part II,
Theorem 4.8): `AlmostEverywhereSatakeEquiv (R.satake π₁) (R.satake π₂)` holds iff $\pi_1 = \pi_2$.
-/
theorem cuspidal_strong_multiplicity_one_satake {Place C : Type*} [DecidableEq Place]
    (R : CuspidalRankinSpace Place C) {π₁ π₂ : C} :
    AlmostEverywhereSatakeEquiv (R.satake π₁) (R.satake π₂) ↔ π₁ = π₂ := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun h ↦ h ▸ AlmostEverywhereSatakeEquiv.refl _⟩
  have h₁ : SatakeEquivOutside S (R.isobaricSatake [π₁]) (R.satake π₁) :=
    (satakeEquivOutside_empty_isobaricSumList_singleton (R.satake π₁)).of_empty S
  have h₂ : SatakeEquivOutside S (R.satake π₂) (R.isobaricSatake [π₂]) :=
    ((satakeEquivOutside_empty_isobaricSumList_singleton (R.satake π₂)).of_empty S).symm
  simpa using perm_of_satakeEquivOutside_isobaricSatake R ((h₁.trans hS).trans h₂)

end HeadlineIsobaricUniqueness

/-! ### 3. Canonical Global Realization and Rigidity for `DirichletCharacter ℂ N` -/

section DirichletGlobalRealization

/-- Embedding a finite set of `Nat.Primes` into `Finset ℕ` via natural-number coercion. -/
def primesToNatFinset (S : Finset Nat.Primes) : Finset ℕ :=
  S.image fun p : Nat.Primes ↦ (p : ℕ)

/-- Extracting the `Finset Nat.Primes` of prime elements of `S : Finset ℕ`. -/
def natToPrimesFinset (S : Finset ℕ) : Finset Nat.Primes :=
  (S.subtype Nat.Prime).map
    ⟨fun x ↦ (⟨x.1, x.2⟩ : Nat.Primes), fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)⟩

@[simp] theorem mem_primesToNatFinset {S : Finset Nat.Primes} {p : Nat.Primes} :
    (p : ℕ) ∈ primesToNatFinset S ↔ p ∈ S := by
  simp only [primesToNatFinset, Finset.mem_image]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ Subtype.ext heq ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

@[simp] theorem mem_natToPrimesFinset {S : Finset ℕ} {p : Nat.Primes} :
    p ∈ natToPrimesFinset S ↔ (p : ℕ) ∈ S := by
  simp only [natToPrimesFinset, Finset.mem_map, Finset.mem_subtype]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun hp ↦ ⟨⟨p.1, p.2⟩, hp, Subtype.ext rfl⟩⟩
  have hval : x.1 = (p : ℕ) := congrArg (fun q : Nat.Primes ↦ (q : ℕ)) heq
  exact hval ▸ hx

/-- Rank-$1$ global Satake system over `Nat.Primes` attached to `χ : DirichletCharacter ℂ N`. -/
noncomputable def dirichletPrimeSatakeSpace {N : ℕ} (χ : DirichletCharacter ℂ N) :
    GlobalSatakeSpace Nat.Primes :=
  ⟨1, ∅, fun p _ ↦ χ (p : ℕ)⟩

/-- Rank-$1$ global Satake system over `ℕ` outside `{0, 1}` attached to
`χ : DirichletCharacter ℂ N`. -/
noncomputable def dirichletNatSatakeSpace {N : ℕ} (χ : DirichletCharacter ℂ N) :
    GlobalSatakeSpace ℕ :=
  ⟨1, {0, 1}, fun n _ ↦ χ n⟩

@[simp] theorem deg_dirichletPrimeSatakeSpace {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (dirichletPrimeSatakeSpace χ).deg = 1 := rfl
@[simp] theorem ramified_dirichletPrimeSatakeSpace {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (dirichletPrimeSatakeSpace χ).ramified = ∅ := rfl
@[simp] theorem satake_dirichletPrimeSatakeSpace {N : ℕ} (χ : DirichletCharacter ℂ N)
    (p : Nat.Primes) (i : Fin 1) : (dirichletPrimeSatakeSpace χ).satake p i = χ (p : ℕ) := rfl

/-- At every unramified prime `¬ ((p : ℕ) ∣ N)`, `dirichletPrimeSatakeSpace χ` has unit modulus
`‖χ p‖ = 1`. -/
theorem norm_dirichletPrimeSatakeSpace_of_not_dvd {N : ℕ} (χ : DirichletCharacter ℂ N)
    {p : Nat.Primes} (hndvd : ¬ ((p : ℕ) ∣ N)) (i : Fin 1) :
    ‖(dirichletPrimeSatakeSpace χ).satake p i‖ = 1 := by
  rw [satake_dirichletPrimeSatakeSpace]
  have hu : IsUnit ((p : ℕ) : ZMod N) := (ZMod.isUnit_prime_iff_not_dvd p.2).mpr hndvd
  exact hu.unit_spec ▸ DirichletCharacter.unit_norm_eq_one χ hu.unit

/-- Placewise Jacquet–Shalika bound $\|\chi(p)\| \le 1 < \sqrt{p}$ at every prime `p : Nat.Primes`.
-/
theorem isJacquetShalikaBoundedOutside_dirichletPrimeSatakeSpace {N : ℕ}
    (χ : DirichletCharacter ℂ N) :
    IsJacquetShalikaBoundedOutside primeResidueNorm ∅ (dirichletPrimeSatakeSpace χ) :=
  isJacquetShalikaBoundedOutside_of_norm_le_one_rank_one rfl
    (fun p _ ↦ one_lt_primeResidueNorm p) (fun p _ _ ↦ χ.norm_le_one (p : ℕ))

/-- Placewise Jacquet–Shalika bound for `dirichletNatSatakeSpace χ` over `ℕ` outside `{0, 1}`. -/
theorem isJacquetShalikaBoundedOutside_dirichletNatSatakeSpace {N : ℕ}
    (χ : DirichletCharacter ℂ N) :
    IsJacquetShalikaBoundedOutside (fun n : ℕ ↦ (n : ℝ)) {0, 1} (dirichletNatSatakeSpace χ) := by
  refine isJacquetShalikaBoundedOutside_of_norm_le_one_rank_one rfl (fun n hn ↦ ?_)
    (fun n _ _ ↦ χ.norm_le_one n)
  have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
  have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
  exact_mod_cast (show 1 < n by omega)

/-- Sub-unitary rank-$1$ realization of `dirichletNatSatakeSpace χ` over `ℕ` outside `{0, 1}`. -/
theorem hasMirabolicOrUnitaryRealization_dirichletNatSatakeSpace {N : ℕ}
    (χ : DirichletCharacter ℂ N) :
    HasMirabolicOrUnitaryRealization (fun n : ℕ ↦ (n : ℝ)) {0, 1} (dirichletNatSatakeSpace χ) :=
  Or.inr (Or.inl ⟨rfl, fun n _ _ ↦ χ.norm_le_one n⟩)

/-- Exact identification of `systemLocalRankinFactor` on `dirichletPrimeSatakeSpace` with
`dirichletLocalEuler (χ * ψ⁻¹)` at every prime `p : Nat.Primes`. -/
theorem systemLocalRankinFactor_dirichletPrimeSatakeSpace {N : ℕ}
    (χ ψ : DirichletCharacter ℂ N) (p : Nat.Primes) (s : ℂ) :
    systemLocalRankinFactor primeResidueNorm
        (dirichletPrimeSatakeSpace χ) (dirichletPrimeSatakeSpace ψ) p s =
      dirichletLocalEuler (χ * ψ⁻¹) (p : ℕ) s := by
  rw [systemLocalRankinFactor_def, primeResidueNorm_def]
  change (∏ _ : Fin 1, ∏ _ : Fin 1,
    (1 - χ (p : ℕ) * star (ψ (p : ℕ)) * (((p : ℕ) : ℝ) : ℂ) ^ (-s)))⁻¹ = _
  simp [dirichletLocalEuler_def, dirichletLocalDenom_def, dirichletInv_apply_eq_conj]

/-- Exact identification of `systemLocalRankinFactor` on `isobaricSumList` of Dirichlet characters
with `dirichletIsobaricLocalEuler L ψ` at every prime `p : Nat.Primes`. -/
theorem systemLocalRankinFactor_isobaricSumList_dirichletPrimeSatakeSpace {N : ℕ}
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (p : Nat.Primes) (s : ℂ) :
    systemLocalRankinFactor primeResidueNorm
        (isobaricSumList (L.map dirichletPrimeSatakeSpace))
        (dirichletPrimeSatakeSpace ψ) p s =
      dirichletIsobaricLocalEuler L ψ (p : ℕ) s := by
  rw [systemLocalRankinFactor_isobaricSumList_left, dirichletIsobaricLocalEuler_def, List.map_map]
  exact congrArg List.prod
    (List.map_congr_left fun χ _ ↦ systemLocalRankinFactor_dirichletPrimeSatakeSpace χ ψ p s)

/-- Explicit `AnalyticRankinPoleHom` for `DirichletCharacter ℂ N` built from
`dirichletIsobaricMultiplicity`. -/
noncomputable def dirichletAnalyticRankinPoleHom (N : ℕ)
    [DecidableEq (DirichletCharacter ℂ N)] :
    AnalyticRankinPoleHom (DirichletCharacter ℂ N) where
  poleOrder L ψ := (dirichletIsobaricMultiplicity L ψ : ℤ)
  poleOrder_nil ψ := by simp
  poleOrder_singleton χ ψ := by
    by_cases h : χ = ψ
    · subst h
      simp
    · simp [h, dirichletIsobaricMultiplicity_singleton_of_ne h]
  poleOrder_append L₁ L₂ ψ := by rw [dirichletIsobaricMultiplicity_append, Nat.cast_add]

private lemma dirichletExcisionFactor_primesToNatFinset_sdiff {N : ℕ}
    (η : DirichletCharacter ℂ N) {S₀ S : Finset Nat.Primes} (hsub : S₀ ⊆ S) (s : ℂ) :
    dirichletExcisionFactor η (primesToNatFinset S) s =
      dirichletExcisionFactor η (primesToNatFinset S₀) s *
        ∏ p ∈ S \ S₀, dirichletLocalDenom η (p : ℕ) s := by
  have hdisj : Disjoint (primesToNatFinset S₀) (primesToNatFinset (S \ S₀)) := by
    rw [Finset.disjoint_left]
    intro a ha₀ ha_diff
    obtain ⟨p, hp₀, rfl⟩ := Finset.mem_image.mp ha₀
    exact (Finset.mem_sdiff.mp (mem_primesToNatFinset.mp ha_diff)).2 hp₀
  have hunion : primesToNatFinset S₀ ∪ primesToNatFinset (S \ S₀) = primesToNatFinset S := by
    rw [primesToNatFinset, primesToNatFinset, primesToNatFinset, ← Finset.image_union,
      Finset.union_sdiff_of_subset hsub]
  rw [← hunion, dirichletExcisionFactor_union_of_disjoint η hdisj]
  congr 1
  rw [dirichletExcisionFactor_def, primesToNatFinset]
  have hfilt : (Finset.image (fun p : Nat.Primes ↦ (p : ℕ)) (S \ S₀)).filter Nat.Prime =
      Finset.image (fun p : Nat.Primes ↦ (p : ℕ)) (S \ S₀) := by
    refine Finset.filter_true_of_mem fun a ha ↦ ?_
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    exact p.2
  rw [hfilt]
  exact Finset.prod_image fun _ _ _ _ heq ↦ Subtype.ext heq

/-- Canonical global `CuspidalRankinSpace` for `DirichletCharacter ℂ N` (`N ≥ 1`). -/
noncomputable def dirichletCuspidalRankinSpace (N : ℕ) [NeZero N] :
    CuspidalRankinSpace Nat.Primes (DirichletCharacter ℂ N) where
  q := primeResidueNorm
  satake := dirichletPrimeSatakeSpace
  partialL χ ψ S s := dirichletExcisedLFunction (χ * ψ⁻¹) (primesToNatFinset S) s
  jacquet_shalika := isJacquetShalikaBoundedOutside_dirichletPrimeSatakeSpace
  differentiableAt_partialL χ ψ S _ := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
    exact differentiableAt_dirichletExcisedLFunction (χ * ψ⁻¹) (primesToNatFinset S) s (Or.inl hs)
  partialL_transition χ ψ {S₀ S} _ hsub := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := show (0 : ℝ) < (1 : ℂ).re by simp
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds h1)]
      with s (hs : 0 < s.re)
    rw [dirichletExcisedLFunction_def, dirichletExcisedLFunction_def,
      dirichletExcisionFactor_primesToNatFinset_sdiff (χ * ψ⁻¹) hsub s, transitionRankinProduct_def]
    have hinv : (∏ p ∈ S \ S₀,
        systemLocalRankinFactor primeResidueNorm
          (dirichletPrimeSatakeSpace χ) (dirichletPrimeSatakeSpace ψ) p s) *
        (∏ p ∈ S \ S₀, dirichletLocalDenom (χ * ψ⁻¹) (p : ℕ) s) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p _ ↦ ?_
      rw [systemLocalRankinFactor_dirichletPrimeSatakeSpace, dirichletLocalEuler_def]
      exact inv_mul_cancel₀ (dirichletLocalDenom_ne_zero_of_re_pos (χ * ψ⁻¹) p.2 hs)
    linear_combination -((χ * ψ⁻¹).LFunction s *
      dirichletExcisionFactor (χ * ψ⁻¹) (primesToNatFinset S₀) s) * hinv
  euler_hasProd χ ψ S _ {s} hs := by
    have hp := dirichletExcisedLFunction_eulerProduct_hasProd (χ * ψ⁻¹) (primesToNatFinset S) hs
    have hfg : (fun p : Nat.Primes ↦
        if (p : ℕ) ∈ primesToNatFinset S then (1 : ℂ) else dirichletLocalEuler (χ * ψ⁻¹) (p : ℕ) s)
        = (fun p : Nat.Primes ↦ if p ∈ S then (1 : ℂ) else
            systemLocalRankinFactor primeResidueNorm
              (dirichletPrimeSatakeSpace χ) (dirichletPrimeSatakeSpace ψ) p s) := by
      funext p
      by_cases hpS : p ∈ S
      · simp [hpS]
      · simp [hpS, systemLocalRankinFactor_dirichletPrimeSatakeSpace]
    rwa [← hfg]
  cuspidal_pole_self χ :=
    ⟨∅, Finset.empty_subset _, hasRankinPoleOrderAtOne_dirichletExcisedLFunction_self χ ∅⟩
  cuspidal_pole_of_ne {_ _} hne :=
    ⟨∅, Finset.empty_subset _, hasRankinPoleOrderAtOne_dirichletExcisedLFunction_of_ne hne ∅⟩

@[simp] theorem satake_dirichletCuspidalRankinSpace {N : ℕ} [NeZero N] :
    (dirichletCuspidalRankinSpace N).satake = dirichletPrimeSatakeSpace := rfl

/-- Prime-factor-ramified rank-$1$ global Satake space over `Nat.Primes`. -/
noncomputable def ramifiedDirichletPrimeSatakeSpace (N : ℕ) (χ : DirichletCharacter ℂ N) :
    GlobalSatakeSpace Nat.Primes := ⟨1, natToPrimesFinset N.primeFactors, fun p _ ↦ χ (p : ℕ)⟩

@[simp] theorem mem_ramified_ramifiedDirichletPrimeSatakeSpace {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (p : Nat.Primes) :
    p ∈ (ramifiedDirichletPrimeSatakeSpace N χ).ramified ↔ (p : ℕ) ∣ N := by
  simp [ramifiedDirichletPrimeSatakeSpace, Nat.mem_primeFactors, p.2, NeZero.ne N]

/-- Prime-factor-ramified global `CuspidalRankinSpace` for `DirichletCharacter ℂ N` (`N ≥ 1`). -/
noncomputable def ramifiedDirichletCuspidalRankinSpace (N : ℕ) [NeZero N] :
    CuspidalRankinSpace Nat.Primes (DirichletCharacter ℂ N) where
  q := primeResidueNorm
  satake := ramifiedDirichletPrimeSatakeSpace N
  partialL := (dirichletCuspidalRankinSpace N).partialL
  jacquet_shalika χ :=
    (isJacquetShalikaBoundedOutside_dirichletPrimeSatakeSpace χ).mono (Finset.empty_subset _)
  differentiableAt_partialL χ ψ S _ :=
    (dirichletCuspidalRankinSpace N).differentiableAt_partialL χ ψ S (Finset.empty_subset _)
  partialL_transition χ ψ {_ _} _ hsub :=
    (dirichletCuspidalRankinSpace N).partialL_transition χ ψ (Finset.empty_subset _) hsub
  euler_hasProd χ ψ S _ {_} hs :=
    (dirichletCuspidalRankinSpace N).euler_hasProd χ ψ S (Finset.empty_subset _) hs
  cuspidal_pole_self χ := ⟨_, Finset.Subset.refl _,
    hasRankinPoleOrderAtOne_dirichletExcisedLFunction_self χ _⟩
  cuspidal_pole_of_ne {_ _} hne := ⟨_, Finset.Subset.refl _,
    hasRankinPoleOrderAtOne_dirichletExcisedLFunction_of_ne hne _⟩

/-- Concrete ground `CuspidalRankinSpace` for Dirichlet characters modulo $3$. -/
noncomputable def modThreeCuspidalRankinSpace :
    CuspidalRankinSpace Nat.Primes (DirichletCharacter ℂ 3) := dirichletCuspidalRankinSpace 3

/-- Concrete ground prime-factor-ramified `CuspidalRankinSpace` modulo $4$ (ramified at $p = 2$). -/
noncomputable def ramifiedModFourCuspidalRankinSpace :
    CuspidalRankinSpace Nat.Primes (DirichletCharacter ℂ 4) :=
  ramifiedDirichletCuspidalRankinSpace 4

@[simp] theorem isobaricRamified_dirichletCuspidalRankinSpace {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) :
    (dirichletCuspidalRankinSpace N).isobaricRamified L = ∅ := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Identification of `(dirichletCuspidalRankinSpace N).isobaricL` with
`dirichletIsobaricLFunction`. -/
@[simp] theorem isobaricL_dirichletCuspidalRankinSpace_eq {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (S : Finset Nat.Primes) :
    (dirichletCuspidalRankinSpace N).isobaricL L ψ S =
      dirichletIsobaricLFunction L ψ (primesToNatFinset S) := by
  ext s
  induction L with
  | nil => rfl
  | cons _ _ ih =>
    rw [CuspidalRankinSpace.isobaricL_cons, dirichletIsobaricLFunction_cons, ih]
    rfl

private lemma dirichletIsobaricLFunction_natToPrimesFinset_eq {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) (ψ : DirichletCharacter ℂ N) (S : Finset ℕ) :
    dirichletIsobaricLFunction L ψ (primesToNatFinset (natToPrimesFinset S)) =
      dirichletIsobaricLFunction L ψ S := by
  ext s
  have hfilt : (primesToNatFinset (natToPrimesFinset S)).filter Nat.Prime =
      S.filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, primesToNatFinset, Finset.mem_image]
    exact ⟨fun ⟨⟨p, hp, heq⟩, hpn⟩ ↦ ⟨heq ▸ mem_natToPrimesFinset.mp hp, hpn⟩,
      fun ⟨hn, hpn⟩ ↦ ⟨⟨⟨n, hpn⟩, mem_natToPrimesFinset.mpr hn, rfl⟩, hpn⟩⟩
  rw [dirichletIsobaricLFunction_def, dirichletIsobaricLFunction_def]
  refine congrArg List.prod (List.map_congr_left fun χ _ ↦ ?_)
  rw [dirichletExcisedLFunction_def, dirichletExcisedLFunction_def,
    dirichletExcisionFactor_def, dirichletExcisionFactor_def, hfilt]

private lemma selfIsobaricL_dirichletCuspidalRankinSpace_eq {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) (S : Finset ℕ) :
    (fun s ↦ (L.map fun ψ ↦ dirichletIsobaricLFunction L ψ S s).prod) =
      (dirichletCuspidalRankinSpace N).selfIsobaricL L (natToPrimesFinset S) := by
  ext s
  rw [CuspidalRankinSpace.selfIsobaricL_def]
  refine congrArg List.prod (List.map_congr_left fun ψ _ ↦ ?_)
  rw [isobaricL_dirichletCuspidalRankinSpace_eq, dirichletIsobaricLFunction_natToPrimesFinset_eq]

private lemma multiset_satake_isobaricSatake_dirichlet {N : ℕ} [NeZero N]
    (L : List (DirichletCharacter ℂ N)) (q : Nat.Primes) :
    (List.ofFn (((dirichletCuspidalRankinSpace N).isobaricSatake L).satake q) : Multiset ℂ) =
      ((L.map fun χ ↦ χ (q : ℕ)) : Multiset ℂ) := by
  rw [CuspidalRankinSpace.isobaricSatake, satake_dirichletCuspidalRankinSpace,
    ofFn_isobaricSumList_satake, List.map_map]
  induction L with
  | nil => rfl
  | cons χ tail ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih]
    have hsingle : (List.ofFn ((dirichletPrimeSatakeSpace χ).satake q) : Multiset ℂ) =
      {χ (q : ℕ)} := rfl
    dsimp only [Function.comp_apply]
    rw [hsingle, ← Multiset.cons_coe, Multiset.singleton_add]

/-- **Unconditional Dirichlet Isobaric Uniqueness Deduced Directly from the Headline Theorem**. -/
theorem dirichlet_isobaric_uniqueness_from_headline {N : ℕ} [NeZero N]
    {L₁ L₂ : List (DirichletCharacter ℂ N)} (S₁ S₂ : DirichletCharacter ℂ N → Finset ℕ) :
    L₁.Perm L₂ ↔ ∀ ψ : DirichletCharacter ℂ N, ∃ m : ℕ,
      HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L₁ ψ (S₁ ψ)) m ∧
      HasRankinPoleOrderAtOne (dirichletIsobaricLFunction L₂ ψ (S₂ ψ)) m := by
  rw [isobaricDecomposition_unique_perm (dirichletCuspidalRankinSpace N)]
  refine ⟨fun h ψ ↦ ?_, fun h ψ ↦ ?_⟩
  · obtain ⟨T₁, T₂, m, _, _, hp₁, hp₂⟩ := h ψ
    rw [isobaricL_dirichletCuspidalRankinSpace_eq] at hp₁ hp₂
    exact ⟨m,
      (hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_excision_indep L₁ ψ _ (S₁ ψ) m).mp hp₁,
      (hasRankinPoleOrderAtOne_dirichletIsobaricLFunction_excision_indep L₂ ψ _ (S₂ ψ) m).mp hp₂⟩
  · obtain ⟨m, hp₁, hp₂⟩ := h ψ
    refine ⟨natToPrimesFinset (S₁ ψ), natToPrimesFinset (S₂ ψ), m, by simp, by simp, ?_, ?_⟩
    · rwa [isobaricL_dirichletCuspidalRankinSpace_eq,
        dirichletIsobaricLFunction_natToPrimesFinset_eq]
    · rwa [isobaricL_dirichletCuspidalRankinSpace_eq,
        dirichletIsobaricLFunction_natToPrimesFinset_eq]

/-- **Unconditional Non-Zero Ratio Characterization for `DirichletCharacter ℂ N` Isobaric Sums**. -/
theorem dirichlet_isobaric_nonzeroRatio_iff_perm {N : ℕ} [NeZero N]
    {L₁ L₂ : List (DirichletCharacter ℂ N)} (S : DirichletCharacter ℂ N → Finset ℕ) :
    L₁.Perm L₂ ↔ ∀ ψ : DirichletCharacter ℂ N,
      HasNonzeroRatioAtOne (dirichletIsobaricLFunction L₁ ψ (S ψ))
        (dirichletIsobaricLFunction L₂ ψ (S ψ)) := by
  classical
  refine ⟨fun hperm ψ ↦ (hasRankinPoleOrderAtOne_eq_iff_nonzeroRatio
    (hasRankinPoleOrderAtOne_dirichletIsobaricLFunction L₁ ψ (S ψ))
    (hasRankinPoleOrderAtOne_dirichletIsobaricLFunction L₂ ψ (S ψ))).mp
    (dirichletIsobaricMultiplicity_perm hperm ψ), fun hratio ↦ ?_⟩
  refine (isobaricDecomposition_iff_nonzeroRatio (dirichletCuspidalRankinSpace N)).mpr fun ψ ↦
    ⟨natToPrimesFinset (S ψ), by simp, ?_⟩
  simpa only [isobaricL_dirichletCuspidalRankinSpace_eq,
    dirichletIsobaricLFunction_natToPrimesFinset_eq] using hratio ψ

/-- **Unconditional Dirichlet Satake Multiset Rigidity Outside Any Finite Prime Set**. -/
theorem dirichlet_satakeMultiset_rigidity_perm {N : ℕ} [NeZero N]
    {L₁ L₂ : List (DirichletCharacter ℂ N)} (S : Finset ℕ)
    (hsat : ∀ p : ℕ, p.Prime → p ∉ S →
      ((L₁.map fun χ ↦ χ p) : Multiset ℂ) = ((L₂.map fun χ ↦ χ p) : Multiset ℂ)) :
    L₁.Perm L₂ := by
  refine perm_of_satakeEquivOutside_isobaricSatake (dirichletCuspidalRankinSpace N)
    (S := natToPrimesFinset S) fun q hq ↦ ?_
  rw [multiset_satake_isobaricSatake_dirichlet, multiset_satake_isobaricSatake_dirichlet]
  exact hsat (q : ℕ) q.2 (mem_natToPrimesFinset.not.mp hq)

/-- **Strong Multiplicity One for `DirichletCharacter ℂ N` Outside Any Finite Prime Set**. -/
theorem dirichlet_strong_multiplicity_one_outside_finset {N : ℕ} [NeZero N]
    {χ₁ χ₂ : DirichletCharacter ℂ N} (S : Finset ℕ)
    (heq : ∀ p : ℕ, p.Prime → p ∉ S → χ₁ p = χ₂ p) : χ₁ = χ₂ := by
  have hperm : ([χ₁] : List (DirichletCharacter ℂ N)).Perm [χ₂] :=
    dirichlet_satakeMultiset_rigidity_perm S fun p hp hpS ↦ by simp [heq p hp hpS]
  simpa using hperm

/-- **Total Self-Rankin Cuspidality Criterion for `DirichletCharacter ℂ N`**. -/
theorem dirichlet_selfRankin_cuspidality_iff_singleton {N : ℕ} [NeZero N]
    {L : List (DirichletCharacter ℂ N)} (S : Finset ℕ) :
    HasRankinPoleOrderAtOne
        (fun s ↦ (L.map fun ψ ↦ dirichletIsobaricLFunction L ψ S s).prod) 1 ↔
      ∃ χ : DirichletCharacter ℂ N, L = [χ] := by
  rw [selfIsobaricL_dirichletCuspidalRankinSpace_eq]
  exact hasRankinPoleOrderAtOne_selfIsobaricL_one_iff_singleton
    (dirichletCuspidalRankinSpace N) (by simp)

end DirichletGlobalRealization

/-! ### 4. Concrete Multi-Rank / Multi-Constituent Witnesses and Sharpness of Hypotheses -/

section MultiRankWitnessesAndSharpness

/-- Concrete degree-$7$ mixed-rank global isobaric packet over $\mathbb{N}$ combining two unitary
$\mathrm{GL}_1$ characters (`1` and `dirichletChiFour` mod $4$), `natComplementaryMirabolicFamily`
($\mathrm{GL}_2$), and `natTemperedGL3MirabolicFamily` ($\mathrm{GL}_3$). -/
noncomputable def mixedRankGlobalPacketNat : List (GlobalSatakeSpace ℕ) :=
  [dirichletNatSatakeSpace (1 : DirichletCharacter ℂ 4),
    dirichletNatSatakeSpace dirichletChiFour,
    natComplementaryMirabolicFamily.toGlobalSatake,
    natTemperedGL3MirabolicFamily.toGlobalSatake]

/-- **Multi-Rank Global Isobaric Non-Vacuity Witness**: `isobaricSumList mixedRankGlobalPacketNat`
has Euler degree $7$, strictly includes a non-tempered constituent, has every constituent satisfying
`HasMirabolicOrUnitaryRealization` outside `{0, 1}`, satisfies `IsJacquetShalikaBoundedOutside`
outside `{0, 1}`, and has holomorphic non-vanishing self-Rankin transition products across
$\mathrm{Re}(s) \ge 1$ for every finite place set $S$. -/
theorem mixedRankGlobalPacketNat_witness (S : Finset ℕ) {s : ℂ} (hs : 1 ≤ s.re) :
    (isobaricSumList mixedRankGlobalPacketNat).deg = 7 ∧
      1 < ‖natComplementaryMirabolicFamily.satake 2 0‖ ∧
      (∀ π ∈ mixedRankGlobalPacketNat,
        HasMirabolicOrUnitaryRealization (fun n : ℕ ↦ (n : ℝ)) {0, 1} π) ∧
      IsJacquetShalikaBoundedOutside (fun n : ℕ ↦ (n : ℝ)) {0, 1}
        (isobaricSumList mixedRankGlobalPacketNat) ∧
      DifferentiableAt ℂ
        (transitionRankinProduct (fun n : ℕ ↦ (n : ℝ))
          (isobaricSumList mixedRankGlobalPacketNat)
          (isobaricSumList mixedRankGlobalPacketNat) {0, 1} S) s ∧
      transitionRankinProduct (fun n : ℕ ↦ (n : ℝ))
        (isobaricSumList mixedRankGlobalPacketNat)
        (isobaricSumList mixedRankGlobalPacketNat) {0, 1} S s ≠ 0 := by
  have hdeg : (isobaricSumList mixedRankGlobalPacketNat).deg = 7 := by
    simp [mixedRankGlobalPacketNat, dirichletNatSatakeSpace]
  have h2_not : (2 : ℕ) ∉ ({0, 1} : Finset ℕ) := by decide
  have hq : ∀ n ∉ ({0, 1} : Finset ℕ), 1 < (n : ℝ) := fun n hn ↦ by
    have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
    have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
    exact_mod_cast (show 1 < n by omega)
  have hreal : ∀ π ∈ mixedRankGlobalPacketNat,
      HasMirabolicOrUnitaryRealization (fun n : ℕ ↦ (n : ℝ)) {0, 1} π := fun π hπ ↦ by
    simp only [mixedRankGlobalPacketNat, List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl | rfl | rfl
    · exact hasMirabolicOrUnitaryRealization_dirichletNatSatakeSpace 1
    · exact hasMirabolicOrUnitaryRealization_dirichletNatSatakeSpace dirichletChiFour
    · exact natComplementaryMirabolicFamily.hasMirabolicOrUnitaryRealization le_rfl
    · exact natTemperedGL3MirabolicFamily.hasMirabolicOrUnitaryRealization (by decide)
  have hjs : IsJacquetShalikaBoundedOutside (fun n : ℕ ↦ (n : ℝ)) {0, 1}
      (isobaricSumList mixedRankGlobalPacketNat) :=
    isJacquetShalikaBoundedOutside_isobaricSumList_of_mixed_rank hq hreal
  exact ⟨hdeg, (natComplementaryMirabolicFamily_strip_witness h2_not).1, hreal, hjs,
    differentiableAt_transitionRankinProduct_of_re_ge_one S hjs hjs hs,
    transitionRankinProduct_ne_zero_of_re_ge_one S hjs hjs hs⟩

/-- **Multi-Constituent `DirichletCharacter ℂ 3` Non-Zero Ratio Witness**: `[1, χ_3]` and
`[χ_3, 1]` have non-zero punctured meromorphic ratios at $s = 1$ for every twist modulo $3$. -/
theorem modThreeMultiConstituent_nonzeroRatio (ψ : DirichletCharacter ℂ 3) :
    HasNonzeroRatioAtOne
      (dirichletIsobaricLFunction [1, dirichletQuadCharModThree] ψ ∅)
      (dirichletIsobaricLFunction [dirichletQuadCharModThree, 1] ψ ∅) :=
  (dirichlet_isobaric_nonzeroRatio_iff_perm (fun _ ↦ (∅ : Finset ℕ))).mp
    (List.Perm.swap dirichletQuadCharModThree 1 []) ψ

/-- **Multi-Constituent `DirichletCharacter ℂ 4` Witness**: `[1, dirichletChiFour]` and
`[dirichletChiFour, 1]` are permutations with non-zero meromorphic ratio at $s = 1$, `[1,
dirichletChiFour]` is multiplicity-free (self-Rankin pole order $2$) and not a permutation of
`[1, 1]`, and `[dirichletChiFour]` satisfies the self-Rankin cuspidality criterion (pole order $1$).
-/
theorem modFourMultiConstituent_witness :
    ([1, dirichletChiFour] : List (DirichletCharacter ℂ 4)).Perm [dirichletChiFour, 1] ∧
      (∀ ψ : DirichletCharacter ℂ 4,
        HasNonzeroRatioAtOne
          (dirichletIsobaricLFunction [1, dirichletChiFour] ψ dirichletSampleBadPrimes)
          (dirichletIsobaricLFunction [dirichletChiFour, 1] ψ dirichletSampleBadPrimes)) ∧
      ¬ ([1, dirichletChiFour] : List (DirichletCharacter ℂ 4)).Perm [1, 1] ∧
      HasRankinPoleOrderAtOne
        (fun s ↦ ([1, dirichletChiFour].map fun ψ ↦
          dirichletIsobaricLFunction [1, dirichletChiFour] ψ dirichletSampleBadPrimes s).prod) 2 ∧
      HasRankinPoleOrderAtOne
        (fun s ↦ ([(dirichletChiFour : DirichletCharacter ℂ 4)].map fun ψ ↦
          dirichletIsobaricLFunction [dirichletChiFour] ψ dirichletSampleBadPrimes s).prod) 1 := by
  have hperm : ([1, dirichletChiFour] : List (DirichletCharacter ℂ 4)).Perm
      [dirichletChiFour, 1] := List.Perm.swap dirichletChiFour 1 []
  have hnot_perm : ¬ ([1, dirichletChiFour] : List (DirichletCharacter ℂ 4)).Perm [1, 1] := by
    classical
    intro hp
    have hc := hp.count_eq dirichletChiFour
    simp [dirichletChiFour_ne_one.symm] at hc
  have hself2 : HasRankinPoleOrderAtOne
      (fun s ↦ ([1, dirichletChiFour].map fun ψ ↦
        dirichletIsobaricLFunction [1, dirichletChiFour] ψ dirichletSampleBadPrimes s).prod) 2 := by
    rw [selfIsobaricL_dirichletCuspidalRankinSpace_eq]
    exact (hasRankinPoleOrderAtOne_selfIsobaricL_length_iff_nodup
      (dirichletCuspidalRankinSpace 4) (L := [1, dirichletChiFour]) (by simp)).mpr
      (by simp [dirichletChiFour_ne_one.symm])
  exact ⟨hperm, (dirichlet_isobaric_nonzeroRatio_iff_perm
      (fun _ ↦ dirichletSampleBadPrimes)).mp hperm, hnot_perm, hself2,
    (dirichlet_selfRankin_cuspidality_iff_singleton dirichletSampleBadPrimes).mpr
      ⟨dirichletChiFour, rfl⟩⟩

/-- **Sharpness of Finiteness of the Excised Place Set $S$**: for $L_1 = [1, \chi_4]$ and
$L_2 = [1, 1]$ modulo $4$, there exists an *infinite* set of primes
`dirichletDistinguishingPrimeSet dirichletChiFour` outside which every local Satake multiset and
every twisted local Rankin–Selberg Euler factor of $L_1$ and $L_2$ coincide identically, yet $L_1$
is NOT a permutation of $L_2$. -/
theorem infinite_excision_sharpness_pair_modFour :
    (dirichletDistinguishingPrimeSet dirichletChiFour).Infinite ∧
      ¬ ([1, dirichletChiFour] : List (DirichletCharacter ℂ 4)).Perm [1, 1] ∧
      ∀ (p : Nat.Primes), (p : ℕ) ∉ dirichletDistinguishingPrimeSet dirichletChiFour →
        (List.ofFn (((dirichletCuspidalRankinSpace 4).isobaricSatake
            [1, dirichletChiFour]).satake p) : Multiset ℂ) =
          (List.ofFn (((dirichletCuspidalRankinSpace 4).isobaricSatake
            [1, 1]).satake p) : Multiset ℂ) ∧
        ∀ (ψ : DirichletCharacter ℂ 4) (s : ℂ),
          dirichletIsobaricLocalEuler [1, dirichletChiFour] ψ (p : ℕ) s =
            dirichletIsobaricLocalEuler [1, 1] ψ (p : ℕ) s := by
  refine ⟨infinite_dirichletDistinguishingPrimeSet_dirichletChiFour,
    modFourMultiConstituent_witness.2.2.1, fun p hpS ↦ ⟨?_, fun ψ s ↦ ?_⟩⟩
  · have hχp : dirichletChiFour (p : ℕ) = 1 := by
      by_contra hne
      exact hpS ⟨p.2, hne⟩
    have hu : IsUnit ((p : ℕ) : ZMod 4) :=
      (MulChar.apply_ne_zero_iff (χ := dirichletChiFour)).mp (hχp ▸ one_ne_zero)
    have h1p : (1 : DirichletCharacter ℂ 4) (p : ℕ) = 1 := MulChar.one_apply hu
    rw [multiset_satake_isobaricSatake_dirichlet, multiset_satake_isobaricSatake_dirichlet]
    simp [hχp, h1p]
  · have hsing := dirichletIsobaricLocalEuler_eq_triv_of_not_mem_distinguishing
      dirichletChiFour ψ p.2 hpS s
    rw [dirichletIsobaricLocalEuler_cons, hsing, ← dirichletIsobaricLocalEuler_cons]

/-- Rank-$1$ global boundary Satake system over `Nat.Primes` with $\alpha_p = \sqrt{p}$ at every
prime $p$. -/
noncomputable def primeRankOneBoundarySatake : GlobalSatakeSpace Nat.Primes :=
  ⟨1, ∅, fun p _ ↦ dirichletBoundarySatake (p : ℕ)⟩

/-- **Sharpness of Strict Jacquet–Shalika Inequality at Rank-$1$ Boundary**
($\|\alpha_p\| = \sqrt{p}$): at every prime `p : Nat.Primes`, `primeRankOneBoundarySatake` admits a
rank-$1$ mirabolic Kirillov space (`UnramifiedMirabolicKirillovSpace 0`) yet sits on the boundary
$\|\alpha_p\| = \sqrt{p}$, its single-place self-Rankin transition product over $\{p\} \setminus
\emptyset$ has scalar pole order $1$ at $s = 1$, and multiplying any function $F$ of scalar pole
order $m$ shifts its pole order from $m$ to $m + 1 \ne m$. -/
theorem rank_one_boundary_breaks_excision_invariance (p : Nat.Primes) {F : ℂ → ℂ} {m : ℕ}
    (hF : HasRankinPoleOrderAtOne F m) :
    Nonempty (UnramifiedMirabolicKirillovSpace 0 (primeResidueNorm p)
        ![primeRankOneBoundarySatake.satake p ⟨0, by decide⟩]) ∧
      ‖primeRankOneBoundarySatake.satake p ⟨0, by decide⟩‖ = Real.sqrt (primeResidueNorm p) ∧
      HasRankinPoleOrderAtOne
        (transitionRankinProduct primeResidueNorm
          primeRankOneBoundarySatake primeRankOneBoundarySatake ∅ {p}) 1 ∧
      HasRankinPoleOrderAtOne
        (fun s ↦ transitionRankinProduct primeResidueNorm
          primeRankOneBoundarySatake primeRankOneBoundarySatake ∅ {p} s * F s) (m + 1) ∧
      ¬ HasRankinPoleOrderAtOne
        (fun s ↦ transitionRankinProduct primeResidueNorm
          primeRankOneBoundarySatake primeRankOneBoundarySatake ∅ {p} s * F s) m := by
  have hqp : 1 < primeResidueNorm p := one_lt_primeResidueNorm p
  have hc_ne : primeRankOneBoundarySatake.satake p ⟨0, by decide⟩ ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.2.pos)).ne'
  have htrans_eq : transitionRankinProduct primeResidueNorm
      primeRankOneBoundarySatake primeRankOneBoundarySatake ∅ {p} =
      satakeRankOneLocalEuler (dirichletBoundarySatake (p : ℕ))
        (dirichletBoundarySatake (p : ℕ)) (p : ℕ) := by
    ext s
    rw [transitionRankinProduct_def, Finset.sdiff_empty, Finset.prod_singleton,
      systemLocalRankinFactor_def, primeResidueNorm_def]
    change (∏ _ : Fin 1, ∏ _ : Fin 1,
      (1 - dirichletBoundarySatake (p : ℕ) * star (dirichletBoundarySatake (p : ℕ)) *
        (((p : ℕ) : ℝ) : ℂ) ^ (-s)))⁻¹ = _
    simp [satakeRankOneLocalEuler_def, satakeRankOneLocalDenom_def, dirichletBoundarySatake_def]
  have hpole1 : HasRankinPoleOrderAtOne
      (transitionRankinProduct primeResidueNorm
        primeRankOneBoundarySatake primeRankOneBoundarySatake ∅ {p}) 1 :=
    htrans_eq.symm ▸ hasRankinPoleOrderAtOne_satakeRankOneLocalEuler_boundary p.2
  have hshift := add_comm 1 m ▸ hpole1.mul hF
  refine ⟨⟨mkGL1MirabolicKirillovSpace hqp hc_ne⟩, ?_, hpole1, hshift, fun hm ↦ ?_⟩
  · change ‖dirichletBoundarySatake (p : ℕ)‖ = Real.sqrt ((p : ℕ) : ℝ)
    exact norm_dirichletBoundarySatake (p : ℕ)
  · have heq := hshift.unique hm
    omega

/-- **Rank-$1$ Non-Unitary Kirillov Space Sharpness** ($\alpha_p = p > \sqrt{p}$ vs $\beta_p = 1$):
at every prime `p : Nat.Primes`, $\alpha_p = p$ admits `UnramifiedMirabolicKirillovSpace 0` yet
violates unitarity, and its single-place Rankin–Selberg factor against $\beta_p = 1$ has a simple
pole of scalar order $1$ at $s = 1$. -/
theorem gl1_nonunitary_kirillov_pole_sharpness (p : Nat.Primes) :
    Nonempty (UnramifiedMirabolicKirillovSpace 0 (primeResidueNorm p) ![(p : ℂ)]) ∧
      Real.sqrt (primeResidueNorm p) < ‖(![(p : ℂ)] : Fin 1 → ℂ) 0‖ ∧
      HasRankinPoleOrderAtOne (satakeRankOneLocalEuler (p : ℂ) 1 (p : ℕ)) 1 := by
  have h12 := gl1_kirillovSpace_rankin_pole_at_one (one_lt_primeResidueNorm p)
  rw [primeResidueNorm_def] at h12
  have hfun : satakeRankOneLocalEuler (p : ℂ) 1 (p : ℕ) =
      satakeRankOneLocalEuler (dirichletBoundarySatake (p : ℕ))
        (dirichletBoundarySatake (p : ℕ)) (p : ℕ) := by
    ext s
    rw [satakeRankOneLocalEuler_def, satakeRankOneLocalEuler_def,
      satakeRankOneLocalDenom_def, satakeRankOneLocalDenom_def,
      mul_one, mul_self_dirichletBoundarySatake]
  exact ⟨by simpa [primeResidueNorm_def] using h12.1,
    by simpa [primeResidueNorm_def] using h12.2.1,
    hfun.symm ▸ hasRankinPoleOrderAtOne_satakeRankOneLocalEuler_boundary p.2⟩

/-- **Rank-$2$ Boundary Sharpness at the Non-Generic $\mathrm{GL}_2$ Trivial Representation**: at
every prime `p : Nat.Primes`, the unitary Hermitian self-dual Satake pair
$(\sqrt{p}, (\sqrt{p})^{-1})$ (`gl2BoundarySatakeSpace primeResidueNorm`) admits no
`UnramifiedMirabolicKirillovSpace 1`, violates `IsJacquetShalikaBoundedOutside`, and shifts the
logarithmic pole order of any function $F$ of scalar pole order $m$ from $(m : \mathbb{R})$ to
$(m : \mathbb{R}) + 1 \ne (m : \mathbb{R})$, breaking scalar pole-order invariance at $s = 1$. -/
theorem gl2_boundary_satake_breaks_excision_invariance (p : Nat.Primes) {F : ℂ → ℂ} {m : ℕ}
    (hF : HasRankinPoleOrderAtOne F m) :
    IsEmpty (UnramifiedMirabolicKirillovSpace 1 (primeResidueNorm p)
        (gl2TrivialSatake (primeResidueNorm p))) ∧
      ¬ IsJacquetShalikaBoundedOutside primeResidueNorm ∅
        (gl2BoundarySatakeSpace primeResidueNorm) ∧
      HasLogPoleOrderAtOne
        (transitionRankinProduct primeResidueNorm
          (gl2BoundarySatakeSpace primeResidueNorm)
          (gl2BoundarySatakeSpace primeResidueNorm) ∅ {p}) 1 ∧
      HasLogPoleOrderAtOne
        (fun s ↦ transitionRankinProduct primeResidueNorm
          (gl2BoundarySatakeSpace primeResidueNorm)
          (gl2BoundarySatakeSpace primeResidueNorm) ∅ {p} s * F s) ((m : ℝ) + 1) ∧
      ¬ HasRankinPoleOrderAtOne
        (fun s ↦ transitionRankinProduct primeResidueNorm
          (gl2BoundarySatakeSpace primeResidueNorm)
          (gl2BoundarySatakeSpace primeResidueNorm) ∅ {p} s * F s) m := by
  have hqp : 1 < primeResidueNorm p := one_lt_primeResidueNorm p
  have hF_real_ne : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), F (x : ℂ) ≠ 0 :=
    tendsto_ofReal_nhdsGT_one.eventually hF.eventually_ne_zero
  obtain ⟨hnot_js, _, hlog_shift, hnot_log_m⟩ :=
    transitionRankinProduct_shifts_logPoleOrder_at_boundary hqp hF.hasLogPoleOrderAtOne hF_real_ne
  exact ⟨(gl2_trivial_rep_boundary_sharpness hqp).2.2.1, hnot_js,
    hasLogPoleOrderAtOne_transitionRankinProduct_gl2BoundarySatakeSpace hqp,
    hlog_shift, fun hm ↦ hnot_log_m hm.hasLogPoleOrderAtOne⟩

end MultiRankWitnessesAndSharpness

end

end AutomorphicForm
