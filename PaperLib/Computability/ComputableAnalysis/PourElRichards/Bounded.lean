module

public import PaperLib.Computability.ComputableAnalysis.BanachSpace.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.LinearPMap

import PaperLib.Computability.ComputableAnalysis.BanachSpace.Operations
import Mathlib.Data.List.GetD

/-!
# Closed Linear Operators and the Bounded Case of the Pour-El–Richards First Main Theorem

This module develops foundational tools for closed partially defined linear operators
$T : X \to_{\mathrm{l.}} Y$ (`LinearPMap ℝ X Y`) between computable real Banach spaces and proves
the bounded half of the Pour-El–Richards First Main Theorem:

- Sequential closedness `LinearPMap.isClosed_iff_seq` on first-countable topological vector spaces,
  partial-function lift `LinearPMap.toPFun` to `X →. Y`, domain inclusion `ratSpanMemDomain` and
  rational-combination linearity on `ratLinearSpan e`, and the rational-span boundedness predicate
  `IsBoundedOnRatSpan`.
- **Bounded case (`pour_el_richards_bounded_of_bound`, `pour_el_richards_bounded`)**: if a closed
  linear operator $T$ whose domain contains an effective generating sequence $e$ with computable
  image sequence $(T e_k)_{k \in \mathbb{N}}$ satisfies $\|T u\| \le M \|u\|$ on `ratLinearSpan e`,
  then $T.\mathrm{domain} = \top$, $T$ extends uniquely to a continuous linear operator
  $L : X \to_L[\mathbb{R}] Y$ with $\|L x\| \le M \|x\|$, both `T.toPFun` and `(L : X →. Y)` are
  $(\delta_X, \delta_Y)$-computable, and $T$ maps every computable vector to a computable vector.

## Main declarations

- `LinearPMap.isClosed_iff_seq`, `LinearPMap.toPFun`: sequential closedness characterization and
  partial-function lift of `LinearPMap`.
- `Computability.ratSpanMemDomain`, `Computability.linearPMap_evalRatComb`,
  `Computability.linearPMap_ratCombSeq`, `Computability.IsBoundedOnRatSpan`,
  `Computability.not_isBoundedOnRatSpan_iff`: rational-span domain membership, linearity, and
  operator boundedness on `ratLinearSpan e`.
- `Computability.pour_el_richards_bounded_of_bound`, `Computability.pour_el_richards_bounded`:
  Pour-El–Richards First Main Theorem for bounded operators (preserving exact norm bound $M$).
-/

public section

open scoped Topology

/-! ### Sequential closedness and `PFun` lift of `LinearPMap` -/

namespace LinearPMap

/-- On first-countable topological modules, a partially defined linear operator `T : X →ₗ.[R] Y`
has closed graph (`T.IsClosed`) if and only if for every sequence `x_seq : ℕ → X` in `T.domain`
converging to `x` whose images `T ⟨x_seq n, hx n⟩` converge to `y`, one has `x ∈ T.domain` and
`T ⟨x, hx_dom⟩ = y`. -/
theorem isClosed_iff_seq {R X Y : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [TopologicalSpace X] [FirstCountableTopology X]
    [AddCommGroup Y] [Module R Y] [TopologicalSpace Y] [FirstCountableTopology Y]
    (T : X →ₗ.[R] Y) :
    T.IsClosed ↔
      ∀ (x_seq : ℕ → X) (hx : ∀ n : ℕ, x_seq n ∈ T.domain) (x : X) (y : Y),
        Filter.Tendsto x_seq Filter.atTop (𝓝 x) →
        Filter.Tendsto (fun n : ℕ ↦ T ⟨x_seq n, hx n⟩) Filter.atTop (𝓝 y) →
        ∃ hx_dom : x ∈ T.domain, T ⟨x, hx_dom⟩ = y := by
  refine ⟨fun hT x_seq hx x y htx hty ↦ ?_,
    fun hseq ↦ IsSeqClosed.isClosed fun p xy hp htxy ↦ ?_⟩
  · have hmem : (x, y) ∈ T.graph :=
      hT.isSeqClosed (x := fun n ↦ (x_seq n, T ⟨x_seq n, hx n⟩))
        (fun n ↦ T.mem_graph ⟨x_seq n, hx n⟩) (htx.prodMk_nhds hty)
    obtain ⟨⟨x', hx'⟩, rfl, rfl⟩ := T.mem_graph_iff.mp hmem
    exact ⟨hx', rfl⟩
  · have hx : ∀ n : ℕ, (p n).1 ∈ T.domain := fun n ↦ T.mem_domain_of_mem_graph (hp n)
    have hTp : ∀ n : ℕ, T ⟨(p n).1, hx n⟩ = (p n).2 :=
      fun n ↦ ((T.image_iff (hx n)).mpr (hp n)).symm
    obtain ⟨hx_dom, hxy⟩ := hseq (fun n ↦ (p n).1) hx xy.1 xy.2
      (continuous_fst.continuousAt.tendsto.comp htxy)
      ((continuous_snd.continuousAt.tendsto.comp htxy).congr fun n ↦ (hTp n).symm)
    exact (T.image_iff hx_dom).mp hxy.symm

/-- Underlying partial function `X →. Y` of a partially defined linear map
`T : X →ₛₗ.[σ] Y`, defined on `T.domain` and evaluating `x` to `T ⟨x, hx⟩`. -/
def toPFun {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
    {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]
    (T : X →ₛₗ.[σ] Y) : X →. Y :=
  fun x ↦ Part.assert (x ∈ T.domain) fun hx ↦ Part.some (T ⟨x, hx⟩)

/-- Definitional equality for `LinearPMap.toPFun`. -/
theorem toPFun_def {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
    {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]
    (T : X →ₛₗ.[σ] Y) (x : X) :
    T.toPFun x = Part.assert (x ∈ T.domain) fun hx ↦ Part.some (T ⟨x, hx⟩) := by rfl

/-- `T.toPFun x` is defined iff `x` belongs to `T.domain`. -/
@[simp, grind =]
theorem dom_toPFun_iff {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
    {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]
    {T : X →ₛₗ.[σ] Y} {x : X} :
    (T.toPFun x).Dom ↔ x ∈ T.domain := by
  rw [toPFun_def]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, trivial⟩⟩

/-- `y ∈ T.toPFun x` iff `x ∈ T.domain` and `T ⟨x, hx⟩ = y`. -/
@[simp, grind =]
theorem mem_toPFun_iff {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
    {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]
    {T : X →ₛₗ.[σ] Y} {x : X} {y : Y} :
    y ∈ T.toPFun x ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = y := by
  rw [toPFun_def, Part.mem_assert_iff]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, (Part.mem_some_iff.mp hy).symm⟩,
    fun ⟨hx, hy⟩ ↦ ⟨hx, Part.mem_some_iff.mpr hy.symm⟩⟩

end LinearPMap

namespace Computability

open Weihrauch

/-! ### Domain inclusion, rational-combination linearity, and boundedness on `ratLinearSpan` -/

section RatSpanOperator

section Algebraic

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Every vector in `ratLinearSpan e` belongs to `T.domain` whenever all generating vectors `e k`
belong to `T.domain`. -/
theorem ratSpanMemDomain {e : ℕ → X} {T : X →ₗ.[ℝ] Y}
    (hdom : ∀ k : ℕ, e k ∈ T.domain) {u : X} (hu : u ∈ ratLinearSpan e) :
    u ∈ T.domain :=
  ratLinearSpan_subset_submodule hdom hu

/-- Evaluating `T` on `evalRatComb e c` produces `evalRatComb (fun k ↦ T ⟨e k, hdom k⟩) c`. -/
theorem linearPMap_evalRatComb {e : ℕ → X} {T : X →ₗ.[ℝ] Y}
    (hdom : ∀ k : ℕ, e k ∈ T.domain) (c : List ℚ)
    (hmem : evalRatComb e c ∈ T.domain :=
      ratSpanMemDomain hdom (mem_ratLinearSpan_iff.mpr ⟨c, rfl⟩)) :
    T ⟨evalRatComb e c, hmem⟩ = evalRatComb (fun k ↦ T ⟨e k, hdom k⟩) c := by
  induction c generalizing e with
  | nil =>
    have hz : (⟨evalRatComb e [], hmem⟩ : T.domain) = 0 := Subtype.ext (evalRatComb_nil e)
    rw [hz, T.map_zero, evalRatComb_nil]
  | cons q cs ih =>
    have hcs : evalRatComb (fun k ↦ e (k + 1)) cs ∈ T.domain :=
      ratSpanMemDomain (fun k ↦ hdom (k + 1)) (mem_ratLinearSpan_iff.mpr ⟨cs, rfl⟩)
    have hsplit : (⟨evalRatComb e (q :: cs), hmem⟩ : T.domain) =
        (q : ℝ) • ⟨e 0, hdom 0⟩ + ⟨evalRatComb (fun k ↦ e (k + 1)) cs, hcs⟩ :=
      Subtype.ext (evalRatComb_cons e q cs)
    rw [hsplit, T.map_add, T.map_smul, evalRatComb_cons, ih (fun k ↦ hdom (k + 1)) hcs]

/-- Evaluating `T` on `ratCombSeq e c` produces `ratCombSeq (fun k ↦ T ⟨e k, hdom k⟩) c`. -/
theorem linearPMap_ratCombSeq {e : ℕ → X} {T : X →ₗ.[ℝ] Y}
    (hdom : ∀ k : ℕ, e k ∈ T.domain) (c : ℕ)
    (hmem : ratCombSeq e c ∈ T.domain :=
      ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e c)) :
    T ⟨ratCombSeq e c, hmem⟩ = ratCombSeq (fun k ↦ T ⟨e k, hdom k⟩) c := by
  simp only [ratCombSeq_def] at hmem ⊢
  exact linearPMap_evalRatComb hdom (Denumerable.ofNat (List ℚ) c) hmem

end Algebraic

section Normed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A partially defined linear operator `T : X →ₗ.[ℝ] Y` containing `e` in its domain is
bounded on `ratLinearSpan e` if there exists `M ≥ 0` such that `‖T u‖ ≤ M * ‖u‖` for all
`u ∈ ratLinearSpan e`. -/
def IsBoundedOnRatSpan (e : ℕ → X) (T : X →ₗ.[ℝ] Y)
    (hdom : ∀ k : ℕ, e k ∈ T.domain) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
    ∀ (u : X) (hu : u ∈ ratLinearSpan e),
      ‖T ⟨u, ratSpanMemDomain hdom hu⟩‖ ≤ M * ‖u‖

/-- Definitional equality for `IsBoundedOnRatSpan`. -/
theorem isBoundedOnRatSpan_def (e : ℕ → X) (T : X →ₗ.[ℝ] Y)
    (hdom : ∀ k : ℕ, e k ∈ T.domain) :
    IsBoundedOnRatSpan e T hdom =
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ (u : X) (hu : u ∈ ratLinearSpan e),
          ‖T ⟨u, ratSpanMemDomain hdom hu⟩‖ ≤ M * ‖u‖ := by rfl

/-- Unfolded characterization of `IsBoundedOnRatSpan`. -/
@[simp, grind =]
theorem isBoundedOnRatSpan_iff {e : ℕ → X} {T : X →ₗ.[ℝ] Y}
    {hdom : ∀ k : ℕ, e k ∈ T.domain} :
    IsBoundedOnRatSpan e T hdom ↔
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ (u : X) (hu : u ∈ ratLinearSpan e),
          ‖T ⟨u, ratSpanMemDomain hdom hu⟩‖ ≤ M * ‖u‖ := Iff.rfl

/-- Unboundedness on `ratLinearSpan e`: `¬ IsBoundedOnRatSpan e T hdom` holds iff for every
`M ≥ 0` there exists `u ∈ ratLinearSpan e` with `M * ‖u‖ < ‖T u‖`. -/
theorem not_isBoundedOnRatSpan_iff {e : ℕ → X} {T : X →ₗ.[ℝ] Y}
    {hdom : ∀ k : ℕ, e k ∈ T.domain} :
    ¬ IsBoundedOnRatSpan e T hdom ↔
      ∀ M : ℝ, 0 ≤ M → ∃ (u : X) (hu : u ∈ ratLinearSpan e),
        M * ‖u‖ < ‖T ⟨u, ratSpanMemDomain hdom hu⟩‖ := by
  rw [isBoundedOnRatSpan_iff]; push Not; rfl

end Normed

end RatSpanOperator

/-! ### Pour-El–Richards First Main Theorem: Bounded Operators -/

section BoundedCase

private lemma tendsto_zpow_two_sub (r : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ ((r : ℤ) - (m : ℤ))) Filter.atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦ (2 : ℝ) ^ ((r : ℤ) - (m : ℤ))) =
      fun m : ℕ ↦ (2 : ℝ) ^ r * ((1 / 2 : ℝ) ^ m) := by
    funext m
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
  rw [heq, ← mul_zero ((2 : ℝ) ^ r)]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul _

private lemma exists_nat_two_pow_ge (M : ℝ) : ∃ r : ℕ, M ≤ (2 : ℝ) ^ r := by
  obtain ⟨r, hr⟩ := exists_nat_ge M
  exact ⟨r, hr.trans (by exact_mod_cast Nat.lt_two_pow_self.le)⟩

/-- **Pour-El–Richards First Main Theorem (Bounded Case, Explicit Norm Bound)**:
if a closed linear operator $T : X \to_{\mathrm{l.}} Y$ between computable Banach spaces contains
an effective generating sequence $e$ in its domain, maps $e$ to a computable sequence in $Y$, and
satisfies $\|T u\| \le M \|u\|$ for all $u \in \mathrm{ratLinearSpan}\,e$ (with $M \ge 0$), then:
1. $T.\mathrm{domain} = \top$;
2. there exists a unique continuous linear operator $L : X \to_L[\mathbb{R}] Y$ agreeing with $T$
   on $T.\mathrm{domain}$, and $L$ satisfies $\|L x\| \le M \|x\|$ for all $x \in X$ (hence
   $\|L\| \le M$);
3. both `T.toPFun` and `(L : X →. Y)` are `(banachCauchyRep he.dense, banachCauchyRep hf.dense)`-
   computable;
4. for every computable vector $x \in X$ with $hx : x \in T.\mathrm{domain}$, $T \langle x, hx
   \rangle$ is a computable vector in $Y$. -/
theorem pour_el_richards_bounded_of_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {e : ℕ → X} {f : ℕ → Y}
    (he : IsEffectiveGeneratingSeq e) (hf : IsEffectiveGeneratingSeq f)
    {T : X →ₗ.[ℝ] Y} (hT_closed : T.IsClosed) (hdom : ∀ k : ℕ, e k ∈ T.domain)
    (hTe : IsComputableMap Representation.natRep (banachCauchyRep hf.dense)
      ((fun k : ℕ ↦ T ⟨e k, hdom k⟩) : ℕ →. Y))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (u : X) (hu : u ∈ ratLinearSpan e),
      ‖T ⟨u, ratSpanMemDomain hdom hu⟩‖ ≤ M * ‖u‖) :
    T.domain = ⊤ ∧
      (∃! L : X →L[ℝ] Y, ∀ (x : X) (hx : x ∈ T.domain), L x = T ⟨x, hx⟩) ∧
      (∃ L : X →L[ℝ] Y,
        (∀ (x : X) (hx : x ∈ T.domain), L x = T ⟨x, hx⟩) ∧
        (∀ x : X, ‖L x‖ ≤ M * ‖x‖) ∧
        ‖L‖ ≤ M ∧
        IsComputableMap (banachCauchyRep he.dense) (banachCauchyRep hf.dense) (L : X →. Y)) ∧
      IsComputableMap (banachCauchyRep he.dense) (banachCauchyRep hf.dense) T.toPFun ∧
      (∀ (x : X) (hx : x ∈ T.domain),
        (banachCauchyRep he.dense).IsComputablePoint x →
          (banachCauchyRep hf.dense).IsComputablePoint (T ⟨x, hx⟩)) := by
  obtain ⟨r, hrM⟩ := exists_nat_two_pow_ge M
  have hr_zpow : M ≤ (2 : ℝ) ^ (r : ℤ) := by rwa [zpow_natCast]
  have hseq_closed := (T.isClosed_iff_seq).mp hT_closed
  have hconv : ∀ (x : X) (p : ℕ → ℕ), x ∈ banachCauchyRep he.dense p →
      ∃ hx_dom : x ∈ T.domain,
        ‖T ⟨x, hx_dom⟩‖ ≤ M * ‖x‖ ∧
        ∀ m : ℕ, ‖T ⟨x, hx_dom⟩ - T ⟨ratCombSeq e (p m),
          ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e (p m))⟩‖ ≤
            (2 : ℝ) ^ ((r : ℤ) - (m : ℤ)) := by
    intro x p hxp
    obtain ⟨hcau, htend_x⟩ := mem_banachCauchyRep_iff.mp hxp
    let uSeq : ℕ → X := fun m ↦ ratCombSeq e (p m)
    have hu_span : ∀ m : ℕ, uSeq m ∈ ratLinearSpan e :=
      fun m ↦ ratCombSeq_mem_ratLinearSpan e (p m)
    have hu_dom : ∀ m : ℕ, uSeq m ∈ T.domain := fun m ↦ ratSpanMemDomain hdom (hu_span m)
    let vSeq : ℕ → Y := fun m ↦ T ⟨uSeq m, hu_dom m⟩
    have hv_diff : ∀ ⦃m n : ℕ⦄, m ≤ n →
        ‖vSeq m - vSeq n‖ ≤ (2 : ℝ) ^ ((r : ℤ) - (m : ℤ)) := by
      intro m n hmn
      have hsub_span : uSeq m - uSeq n ∈ ratLinearSpan e :=
        sub_mem_ratLinearSpan (hu_span m) (hu_span n)
      have hsub_eq : vSeq m - vSeq n =
          T ⟨uSeq m - uSeq n, ratSpanMemDomain hdom hsub_span⟩ := by rw [← T.map_sub]; rfl
      rw [hsub_eq]
      have hb1 := hM (uSeq m - uSeq n) hsub_span
      have hb2 := isRapidCauchyBanach_iff.mp hcau hmn
      have hb3 := mul_le_mul hr_zpow hb2 (norm_nonneg _) (hM0.trans hr_zpow)
      refine hb1.trans (hb3.trans_eq ?_)
      rw [← zpow_add₀ (by norm_num)]
      exact congrArg ((2 : ℝ) ^ ·) (by omega)
    have hv_cauchy : CauchySeq vSeq := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := ((tendsto_zpow_two_sub r).eventually (gt_mem_nhds hε)).exists
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      rcases le_total m n with hmn | hnm
      · exact (hv_diff hmn).trans_lt
          ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)
      · rw [norm_sub_rev]
        exact (hv_diff hnm).trans_lt
          ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)
    obtain ⟨y, htend_y⟩ := cauchySeq_tendsto_of_complete hv_cauchy
    obtain ⟨hx_dom, hTx_eq⟩ := hseq_closed uSeq hu_dom x y htend_x htend_y
    subst hTx_eq
    refine ⟨hx_dom, ?_, fun m ↦ ?_⟩
    · exact le_of_tendsto_of_tendsto htend_y.norm (htend_x.norm.const_mul M)
        (Filter.Eventually.of_forall fun m ↦ hM (uSeq m) (hu_span m))
    · have hlim := (tendsto_const_nhds (x := vSeq m).sub htend_y).norm
      rw [norm_sub_rev]
      refine le_of_tendsto hlim ?_
      filter_upwards [Filter.eventually_ge_atTop m] with n hmn using hv_diff hmn
  have hdom_all : ∀ x : X, x ∈ T.domain := fun x ↦ by
    obtain ⟨p, hxp⟩ := (banachCauchyRep he.dense).exists_mem x
    exact (hconv x p hxp).1
  have hdom_top : T.domain = ⊤ := Submodule.eq_top_iff'.mpr hdom_all
  let linMap : X →ₗ[ℝ] Y :=
    { toFun := fun x ↦ T ⟨x, hdom_all x⟩
      map_add' := fun x₁ x₂ ↦ by
        have heq : (⟨x₁ + x₂, hdom_all (x₁ + x₂)⟩ : T.domain) =
            ⟨x₁, hdom_all x₁⟩ + ⟨x₂, hdom_all x₂⟩ := rfl
        rw [heq, T.map_add]
      map_smul' := fun c x ↦ by
        have heq : (⟨c • x, hdom_all (c • x)⟩ : T.domain) = c • ⟨x, hdom_all x⟩ := rfl
        rw [heq, T.map_smul]; rfl }
  have hlin_bound : ∀ x : X, ‖linMap x‖ ≤ M * ‖x‖ := fun x ↦ by
    obtain ⟨p, hxp⟩ := (banachCauchyRep he.dense).exists_mem x
    exact (hconv x p hxp).2.1
  let L : X →L[ℝ] Y := linMap.mkContinuous M hlin_bound
  have hL_agree : ∀ (x : X) (hx : x ∈ T.domain), L x = T ⟨x, hx⟩ := fun _ _ ↦ rfl
  have hL_norm : ∀ x : X, ‖L x‖ ≤ M * ‖x‖ := hlin_bound
  have hL_opNorm : ‖L‖ ≤ M := L.opNorm_le_bound hM0 hL_norm
  have hL_uniq : ∀ L' : X →L[ℝ] Y,
      (∀ (x : X) (hx : x ∈ T.domain), L' x = T ⟨x, hx⟩) → L' = L := by
    intro L' hL'; ext x; rw [hL' x (hdom_all x), hL_agree x (hdom_all x)]
  obtain ⟨d, hd_comp, hd_mem⟩ :=
    isComputableMap_natRep_iff.mp (isComputableMap_ratCombSeq_of_seq hf.dense hTe)
  let step : List ℕ → ℕ → Option ℕ := fun w n ↦
    bif decide (n + r + 3 ≤ w.length) then some (d (w.getD (n + r + 2) 0) (n + 2)) else none
  have hkn : Computable fun p : List ℕ × ℕ ↦ p.2 + r + 2 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const r)) (Computable.const 2)
  have hstep_comp : Computable₂ step := by
    have hcond : Computable fun p : List ℕ × ℕ ↦ decide (p.2 + r + 3 ≤ p.1.length) :=
      Primrec.nat_le.decide.to_comp.comp (Computable.succ.comp hkn)
        (Computable.list_length.comp Computable.fst)
    have hval : Computable fun p : List ℕ × ℕ ↦
        some (d (p.1.getD (p.2 + r + 2) 0) (p.2 + 2)) :=
      Computable.option_some.comp (hd_comp.comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst hkn)
        (Computable.succ.comp (Computable.succ.comp Computable.snd)))
    exact Computable₂.mk (Computable.cond hcond hval (Computable.const none))
  have hstep_cons : IsPrefixConsistent step := by
    refine isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ ?_
    dsimp only [step] at hb ⊢
    cases hdec : decide (n + r + 3 ≤ u.length)
    · simp [hdec] at hb
    · have hle : n + r + 3 ≤ u.length := of_decide_eq_true hdec
      have hle_v : n + r + 3 ≤ v.length := hle.trans huv.length_le
      have hgd : v.getD (n + r + 2) 0 = u.getD (n + r + 2) 0 := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
          huv.getElem (by omega)]
      simp only [hdec, Bool.cond_true, Option.some.injEq] at hb
      rw [decide_eq_true hle_v, Bool.cond_true, hgd, hb]
  let Q : (ℕ → ℕ) → ℕ → ℕ := fun p n ↦ d (p (n + r + 2)) (n + 2)
  have hQ_t2 : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (Q p)) := by
    refine IsType2Computable.of_step hstep_comp hstep_cons fun p q ↦ ?_
    rw [Part.mem_some_iff, funext_iff]
    refine ⟨fun hq n ↦ ⟨n + r + 3, ?_⟩, fun hall n ↦ ?_⟩
    · have hgd := getD_prefixWord p (n := n + r + 3) (i := n + r + 2) (by omega) 0
      have hlen : decide (n + r + 3 ≤ (prefixWord p (n + r + 3)).length) = true := by simp
      dsimp only [step, Q]; rw [hlen, Bool.cond_true, hgd, hq n]
    · obtain ⟨m₁, hm₁⟩ := hall n
      have hgd := getD_prefixWord p (n := n + r + 3) (i := n + r + 2) (by omega) 0
      have hlen : decide (n + r + 3 ≤ (prefixWord p (n + r + 3)).length) = true := by simp
      have hm₂ : step (prefixWord p (n + r + 3)) n = some (Q p n) := by
        dsimp only [step, Q]; rw [hlen, Bool.cond_true, hgd]
      have h₁ := isPrefixConsistent_iff.mp hstep_cons
        (prefixWord_isPrefix_iff.mpr (le_max_left m₁ (n + r + 3))) hm₁
      have h₂ := isPrefixConsistent_iff.mp hstep_cons
        (prefixWord_isPrefix_iff.mpr (le_max_right m₁ (n + r + 3))) hm₂
      exact Option.some.inj (h₁.symm.trans h₂)
  have hL_comp : IsComputableMap (banachCauchyRep he.dense) (banachCauchyRep hf.dense)
      (L : X →. Y) := by
    refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (Q p), hQ_t2,
      isRealizer_lift_iff.mpr fun p x hxp ↦ ⟨Q p, Part.mem_some _, ?_⟩⟩
    refine mem_banachCauchyRep_of_norm_sub_le fun n ↦ ?_
    obtain ⟨hx_dom, -, htail⟩ := hconv x p hxp
    set kn := n + r + 2
    have h1 := htail kn
    have hTe_eq : T ⟨ratCombSeq e (p kn),
        ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e (p kn))⟩ =
        ratCombSeq (fun k ↦ T ⟨e k, hdom k⟩) (p kn) :=
      linearPMap_ratCombSeq hdom (p kn)
    have h2 := norm_sub_ratCombSeq_le_of_mem_banachCauchyRep (hd_mem (p kn)) (n + 2)
    rw [← hTe_eq] at h2
    change ‖L x - ratCombSeq f (Q p n)‖ ≤ _
    rw [hL_agree x hx_dom]
    have htri := norm_sub_le_norm_sub_add_norm_sub (T ⟨x, hx_dom⟩)
      (T ⟨ratCombSeq e (p kn), ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e (p kn))⟩)
      (ratCombSeq f (d (p kn) (n + 2)))
    refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
    have he1 : (r : ℤ) - (kn : ℤ) = -((n : ℤ) + 2) := by dsimp only [kn]; omega
    have he2 : -((n + 2 : ℕ) : ℤ) = -((n : ℤ) + 2) := by omega
    rw [he1, he2, show -((n : ℤ) + 2) = -((n : ℤ) + 1) - 1 by omega,
      zpow_sub₀ (by norm_num), zpow_one]
    ring
  have hT_eq_L : T.toPFun = (L : X →. Y) := by
    ext x y
    rw [LinearPMap.mem_toPFun_iff, PFun.coe_val, Part.mem_some_iff]
    exact ⟨fun ⟨hx, hTx⟩ ↦ hTx.symm.trans (hL_agree x hx).symm,
      fun hy ↦ ⟨hdom_all x, (hL_agree x (hdom_all x)).symm.trans hy.symm⟩⟩
  have hT_comp : IsComputableMap (banachCauchyRep he.dense) (banachCauchyRep hf.dense)
      T.toPFun := hT_eq_L ▸ hL_comp
  refine ⟨hdom_top, ⟨L, hL_agree, hL_uniq⟩, ⟨L, hL_agree, hL_norm, hL_opNorm, hL_comp⟩,
    hT_comp, fun x hx hcx ↦ ?_⟩
  exact hT_comp.isComputablePoint_of_mem hcx (LinearPMap.mem_toPFun_iff.mpr ⟨hx, rfl⟩)

/-- **Pour-El–Richards First Main Theorem (Bounded Case)**:
if a closed linear operator $T : X \to_{\mathrm{l.}} Y$ between computable Banach spaces contains
an effective generating sequence $e$ in its domain, maps $e$ to a computable sequence in $Y$, and
satisfies `IsBoundedOnRatSpan e T hdom`, then $T.\mathrm{domain} = \top$, $T$ extends uniquely to a
continuous linear map $L : X \to_L[\mathbb{R}] Y$, `T.toPFun` is computable, and $T$ preserves
computable vectors. -/
theorem pour_el_richards_bounded
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {e : ℕ → X} {f : ℕ → Y}
    (he : IsEffectiveGeneratingSeq e) (hf : IsEffectiveGeneratingSeq f)
    {T : X →ₗ.[ℝ] Y} (hT_closed : T.IsClosed) (hdom : ∀ k : ℕ, e k ∈ T.domain)
    (hTe : IsComputableMap Representation.natRep (banachCauchyRep hf.dense)
      ((fun k : ℕ ↦ T ⟨e k, hdom k⟩) : ℕ →. Y))
    (hbdd : IsBoundedOnRatSpan e T hdom) :
    T.domain = ⊤ ∧
      (∃! L : X →L[ℝ] Y,
        (∀ (x : X) (hx : x ∈ T.domain), L x = T ⟨x, hx⟩) ∧
        IsComputableMap (banachCauchyRep he.dense) (banachCauchyRep hf.dense) (L : X →. Y)) ∧
      IsComputableMap (banachCauchyRep he.dense) (banachCauchyRep hf.dense) T.toPFun ∧
      (∀ (x : X) (hx : x ∈ T.domain),
        (banachCauchyRep he.dense).IsComputablePoint x →
          (banachCauchyRep hf.dense).IsComputablePoint (T ⟨x, hx⟩)) := by
  obtain ⟨M, hM0, hM⟩ := isBoundedOnRatSpan_iff.mp hbdd
  obtain ⟨hdom_top, ⟨_, _, huniq⟩, ⟨L, hL_agree, -, -, hL_comp⟩, hT_comp, hpts⟩ :=
    pour_el_richards_bounded_of_bound he hf hT_closed hdom hTe hM0 hM
  refine ⟨hdom_top, ⟨L, ⟨hL_agree, hL_comp⟩, fun L' ⟨hL'_agree, _⟩ ↦ ?_⟩,
    hT_comp, hpts⟩
  exact (huniq L' hL'_agree).trans (huniq L hL_agree).symm

end BoundedCase

end Computability
