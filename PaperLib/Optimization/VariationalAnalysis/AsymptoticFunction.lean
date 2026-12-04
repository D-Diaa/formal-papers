/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Algebra.AsymptoticCone
public import TauCeti.Analysis.Convex.Recession.Basic

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Asymptotic Functions, Horizon Kernels, and Robust Quasiconvexity

Extended-real asymptotic analysis for convex, quasiconvex, and general nonsmooth potentials under
standard Lean axioms: effective domains and sublevel sets, the Auslender–Teboulle sequential
asymptotic function and horizon kernel, proper-space linear lower growth and compact minimizer
attainment, the $q$-asymptotic function, $\alpha$-robust quasiconvexity, the Hahn–Banach
horizon-kernel coincidence theorem on inner-product spaces, and separating witnesses via
$x \mapsto \sqrt{|x|}$ on $\mathbb{R}$.

## Main declarations

- `VariationalAnalysis.effectiveDomain`, `VariationalAnalysis.sublevelSet`,
  `VariationalAnalysis.convex_epigraph_iff_effectiveDomain_and_jensen`,
  `VariationalAnalysis.forall_convex_sublevelSet_iff`.
- `VariationalAnalysis.asymptoticFunction`, `VariationalAnalysis.horizonKernel`,
  `VariationalAnalysis.epigraph_asymptoticFunction_eq_asymptoticCone`,
  `VariationalAnalysis.asymptoticFunction_coe_eq_iSup_of_convexOn`,
  `VariationalAnalysis.exists_pos_linear_lower_bound_of_horizonKernel_inter`,
  `VariationalAnalysis.nonempty_and_isCompact_argmin_of_horizonKernel_inter`.
- `VariationalAnalysis.qAsymptoticFunction`, `VariationalAnalysis.qHorizonKernel`,
  `VariationalAnalysis.epigraph_qAsymptoticFunction_eq_recessionCone`,
  `VariationalAnalysis.IsRobustlyQuasiconvex`,
  `VariationalAnalysis.IsRobustlyQuasiconvex.isMinOn_univ_of_isLocalMin`,
  `VariationalAnalysis.qHorizonKernel_coe_eq_horizonKernel_of_isRobustlyQuasiconvex`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace VariationalAnalysis

private lemma ereal_eq_bot_of_forall_le_neg_nat {z : EReal}
    (h : ∀ n : ℕ, z ≤ (-(n : ℝ) : EReal)) : z = ⊥ := by
  induction z with
  | bot => rfl
  | coe r => obtain ⟨n, hn⟩ := exists_nat_gt (-r); linarith [EReal.coe_le_coe_iff.mp (h n)]
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top (-(0 : ℕ) : ℝ)) (h 0))

private lemma ereal_le_of_forall_le_coe {a b : EReal}
    (h : ∀ μ : ℝ, b ≤ (μ : EReal) → a ≤ (μ : EReal)) : a ≤ b := by
  induction b with
  | top => exact le_top
  | coe μ => exact h μ le_rfl
  | bot => exact le_bot_iff.mpr (ereal_eq_bot_of_forall_le_neg_nat fun n ↦ h (-(n : ℝ)) bot_le)

private lemma ereal_eq_of_forall_le_coe_iff {a b : EReal}
    (h : ∀ μ : ℝ, a ≤ (μ : EReal) ↔ b ≤ (μ : EReal)) : a = b :=
  le_antisymm (ereal_le_of_forall_le_coe fun μ hμ ↦ (h μ).mpr hμ)
    (ereal_le_of_forall_le_coe fun μ hμ ↦ (h μ).mp hμ)

private lemma ereal_sub_coe_le_coe_iff (z : EReal) (r μ : ℝ) :
    z - (r : EReal) ≤ (μ : EReal) ↔ z ≤ ((μ + r : ℝ) : EReal) := by
  induction z with
  | bot | top => simp
  | coe x => rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, sub_le_iff_le_add]

private lemma ereal_add_coe_le_coe_iff (z : EReal) (r μ : ℝ) :
    z + (r : EReal) ≤ (μ : EReal) ↔ z ≤ ((μ - r : ℝ) : EReal) := by
  have heq : z + (r : EReal) = z - ((-r : ℝ) : EReal) := by
    induction z with
    | bot => simp
    | coe x => rw [← EReal.coe_add, ← EReal.coe_sub, sub_neg_eq_add]
    | top => rw [EReal.top_add_coe, EReal.top_sub_coe]
  rw [heq, ereal_sub_coe_le_coe_iff, ← sub_eq_add_neg]

private lemma ereal_coe_mul_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : EReal) :
    (a : EReal) * ((b : EReal) * z) = ((a * b : ℝ) : EReal) * z := by
  induction z with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hb, EReal.coe_mul_bot_of_pos ha,
      EReal.coe_mul_bot_of_pos (mul_pos ha hb)]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, mul_assoc]
  | top =>
    rw [EReal.coe_mul_top_of_pos hb, EReal.coe_mul_top_of_pos ha,
      EReal.coe_mul_top_of_pos (mul_pos ha hb)]

private lemma ereal_coe_mul_le_iff {c : ℝ} (hc : 0 < c) {a b : EReal} :
    (c : EReal) * a ≤ (c : EReal) * b ↔ a ≤ b := by
  refine ⟨fun hab ↦ ?_, fun hab ↦ mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hc.le)⟩
  have h1 := mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))
  rwa [ereal_coe_mul_mul (inv_pos.mpr hc) hc, ereal_coe_mul_mul (inv_pos.mpr hc) hc,
    inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul, one_mul] at h1

private lemma ereal_div_pos_eq_mul_inv (z : EReal) {t : ℝ} (ht : 0 < t) :
    z / (t : EReal) = ((t⁻¹ : ℝ) : EReal) * z := by
  induction z with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t),
      EReal.coe_mul_bot_of_pos (inv_pos.mpr ht)]
  | coe r => rw [← EReal.coe_div, ← EReal.coe_mul, div_eq_inv_mul]
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t),
      EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]

private lemma ereal_div_le_coe_iff {z : EReal} {t : ℝ} (ht : 0 < t) {μ : ℝ} :
    z / (t : EReal) ≤ (μ : EReal) ↔ z ≤ ((t * μ : ℝ) : EReal) := by
  rw [ereal_div_pos_eq_mul_inv z ht, ← ereal_coe_mul_le_iff ht,
    ereal_coe_mul_mul ht (inv_pos.mpr ht), mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul,
    ← EReal.coe_mul]

private lemma lowerSemicontinuous_ereal_iff_isClosed_real_epigraph {α : Type*}
    [TopologicalSpace α] {φ : α → EReal} :
    LowerSemicontinuous φ ↔ IsClosed {p : α × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
  refine ⟨fun hφ ↦ hφ.isClosed_epigraph.preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)), fun hcl ↦ ?_⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  induction a with
  | top => exact (show φ ⁻¹' Iic ⊤ = univ by ext; simp) ▸ isClosed_univ
  | coe r => exact hcl.preimage (continuous_id.prodMk continuous_const)
  | bot =>
    have hbot : φ ⁻¹' Iic ⊥ = ⋂ n : ℕ, {x : α | φ x ≤ (-(n : ℝ) : EReal)} := by
      ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨fun hx n ↦ hx ▸ bot_le, ereal_eq_bot_of_forall_le_neg_nat⟩
    exact hbot ▸ isClosed_iInter fun _ ↦ hcl.preimage (continuous_id.prodMk continuous_const)

private lemma frequently_lt_of_liminf_lt_ereal {u : ℕ → EReal} {a : EReal}
    (h : liminf u atTop < a) : ∃ᶠ k in atTop, u k < a := by
  by_contra hnot; rw [Filter.not_frequently] at hnot
  exact not_le_of_gt h (le_liminf_of_le (by isBoundedDefault) (hnot.mono fun _ hk ↦ not_lt.mp hk))

private lemma ereal_coe_finset_sum {κ : Type*} (S : Finset κ) (g : κ → ℝ) :
    ((∑ s ∈ S, g s : ℝ) : EReal) = ∑ s ∈ S, (g s : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, EReal.coe_add, ih, Finset.sum_insert has]

private lemma sum_liminf_le_liminf_sum_ereal {κ : Type*} (S : Finset κ) (u : κ → ℕ → EReal) :
    ∑ s ∈ S, liminf (u s) atTop ≤ liminf (fun k ↦ ∑ s ∈ S, u s k) atTop := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s₀ S hs₀ ih =>
    simp only [Finset.sum_insert hs₀]; exact (add_le_add le_rfl ih).trans EReal.le_liminf_add

private lemma sum_ereal_pos_of_pos {κ : Type*} {S : Finset κ} (hne : S.Nonempty)
    {g : κ → EReal} (hpos : ∀ s ∈ S, 0 < g s) : 0 < ∑ s ∈ S, g s := by
  classical
  induction S using Finset.cons_induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | cons a s has ih =>
    rw [Finset.sum_cons]; have ha := hpos a (Finset.mem_cons_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using ha
    · exact EReal.add_pos ha (ih hs fun x hx ↦ hpos x (Finset.mem_cons_of_mem hx))

private lemma recessionCone_subset_asymptoticCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {P : Set V}
    (hne : P.Nonempty) : (Set.recessionCone ℝ P : Set V) ⊆ asymptoticCone ℝ P := by
  intro v hv; obtain ⟨p, hp⟩ := hne; rw [mem_asymptoticCone_iff]
  refine (tendsto_id.atTop_smul_const_tendsto_asymptoticNhds v
    |>.asymptoticNhds_vadd_const p).frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [vadd_eq_add, add_comm] using (Set.mem_recessionCone.mp hv) p hp t ht

private lemma asymptoticCone_vadd {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (u : V) (S : Set V) :
    asymptoticCone ℝ (u +ᵥ S) = asymptoticCone ℝ S := by
  ext v; simp only [mem_asymptoticCone_iff]
  conv_lhs => rw [← AffineSpace.vadd_asymptoticNhds u v, ← Filter.map_vadd, Filter.frequently_map]
  simp only [vadd_mem_vadd_set_iff]

private lemma mem_asymptoticCone_preimage_cle {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (e : V ≃L[ℝ] W) (S : Set W) (v : V) :
    v ∈ asymptoticCone ℝ (e ⁻¹' S) ↔ e v ∈ asymptoticCone ℝ S := by
  simp only [mem_asymptoticCone_iff, AffineSpace.asymptoticNhds_eq_smul]
  have hnhds : 𝓝 (e v) = Filter.map e (𝓝 v) := (e.toHomeomorph.map_nhds_eq v).symm
  rw [hnhds, ← Filter.map₂_smul, ← Filter.map₂_smul, Filter.map₂_map_right]
  have hsmul : Filter.map₂ (fun (c : ℝ) (x : V) ↦ c • e x) (atTop (α := ℝ)) (𝓝 v) =
      Filter.map e (Filter.map₂ (· • ·) (atTop (α := ℝ)) (𝓝 v)) := by
    rw [Filter.map_map₂]; congr 1 with c x; exact (e.map_smul c x).symm
  rw [hsmul, Filter.frequently_map]; rfl

/-! ### Effective domain, sublevel sets, and extended-real convexity characterizations -/

/-- The *effective domain* $\{x \in E \mid \varphi(x) < +\infty\}$ of $\varphi : E \to
\overline{\mathbb{R}}$. -/
def effectiveDomain {E : Type*} (φ : E → EReal) : Set E := {x : E | φ x < ⊤}

/-- Definitional unfolding of `effectiveDomain`. -/
theorem effectiveDomain_def {E : Type*} (φ : E → EReal) :
    effectiveDomain φ = {x : E | φ x < ⊤} := by rfl

/-- A point belongs to `effectiveDomain φ` iff `φ x < ⊤`. -/
@[simp, grind =] theorem mem_effectiveDomain_iff {E : Type*} {φ : E → EReal} {x : E} :
    x ∈ effectiveDomain φ ↔ φ x < ⊤ := Iff.rfl

/-- The effective domain of `φ` equals the set of points where `φ` is not `⊤`. -/
theorem effectiveDomain_eq_setOf_ne_top {E : Type*} (φ : E → EReal) :
    effectiveDomain φ = {x : E | φ x ≠ ⊤} := by ext x; simp [lt_top_iff_ne_top]

/-- A coerced real-valued function has effective domain `Set.univ`. -/
@[simp] theorem effectiveDomain_coe {E : Type*} (f : E → ℝ) :
    effectiveDomain (fun x ↦ (f x : EReal)) = Set.univ := by ext x; simp

/-- Every proper potential has a nonempty effective domain. -/
theorem IsProperPotential.effectiveDomain_nonempty {E : Type*} {φ : E → EReal}
    (hφ : IsProperPotential φ) : (effectiveDomain φ).Nonempty :=
  let ⟨z₀, hz₀⟩ := hφ.exists_ne_top; ⟨z₀, lt_top_iff_ne_top.mpr hz₀⟩

/-- The real *sublevel set* $\{x \in E \mid \varphi(x) \le \alpha\}$ at height
$\alpha \in \mathbb{R}$. -/
def sublevelSet {E : Type*} (φ : E → EReal) (α : ℝ) : Set E := {x : E | φ x ≤ (α : EReal)}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {E : Type*} (φ : E → EReal) (α : ℝ) :
    sublevelSet φ α = {x : E | φ x ≤ (α : EReal)} := by rfl

/-- A point belongs to `sublevelSet φ α` iff `φ x ≤ (α : EReal)`. -/
@[simp, grind =] theorem mem_sublevelSet_iff {E : Type*} {φ : E → EReal} {α : ℝ} {x : E} :
    x ∈ sublevelSet φ α ↔ φ x ≤ (α : EReal) := Iff.rfl

/-- Sublevel sets of a coerced real-valued function coincide with its real sublevel sets. -/
@[simp] theorem sublevelSet_coe {E : Type*} (f : E → ℝ) (α : ℝ) :
    sublevelSet (fun x ↦ (f x : EReal)) α = {x : E | f x ≤ α} := by ext x; simp

/-- Every finite-height sublevel set is contained in `effectiveDomain φ`. -/
theorem sublevelSet_subset_effectiveDomain {E : Type*} (φ : E → EReal) (α : ℝ) :
    sublevelSet φ α ⊆ effectiveDomain φ :=
  fun _ hx ↦ lt_of_le_of_lt (mem_sublevelSet_iff.mp hx) (EReal.coe_lt_top α)

/-- Lower semicontinuous extended-real functions have closed finite-height sublevel sets. -/
theorem isClosed_sublevelSet {E : Type*} [TopologicalSpace E] {φ : E → EReal}
    (hφ : LowerSemicontinuous φ) (α : ℝ) : IsClosed (sublevelSet φ α) :=
  hφ.isClosed_preimage (α : EReal)

section ConvexSublevels

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- For a proper potential $\varphi$, convexity of its real epigraph is equivalent to convexity of
$\mathrm{dom}\,\varphi$ together with Jensen's inequality on $\mathrm{dom}\,\varphi$. -/
theorem convex_epigraph_iff_effectiveDomain_and_jensen {φ : E → EReal} (hφ : IsProperPotential φ) :
    Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} ↔
      Convex ℝ (effectiveDomain φ) ∧
        ∀ x ∈ effectiveDomain φ, ∀ y ∈ effectiveDomain φ, ∀ a b : ℝ,
          0 ≤ a → 0 ≤ b → a + b = 1 →
            φ (a • x + b • y) ≤ (a : EReal) * φ x + (b : EReal) * φ y := by
  refine ⟨fun hconv ↦ ⟨effectiveDomain_eq_setOf_ne_top φ ▸ TauCeti.convex_setOf_ne_top hconv,
    fun x hx y hy a b ha hb hab ↦ ?_⟩, ?_⟩
  · have hx_t : φ x ≠ ⊤ := (mem_effectiveDomain_iff.mp hx).ne
    have hy_t : φ y ≠ ⊤ := (mem_effectiveDomain_iff.mp hy).ne
    refine (TauCeti.le_coe_of_convex_epigraph hconv hx_t hy_t ha hb hab).trans ?_
    rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_toReal hx_t (hφ.ne_bot x),
      EReal.coe_toReal hy_t (hφ.ne_bot y)]
  · rintro ⟨_, hjensen⟩ ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
    simp only [mem_ofPred_eq] at hxr hys ⊢
    calc φ (a • x + b • y)
        ≤ (a : EReal) * φ x + (b : EReal) * φ y :=
          hjensen x (lt_of_le_of_lt hxr (EReal.coe_lt_top r))
            y (lt_of_le_of_lt hys (EReal.coe_lt_top s)) a b ha hb hab
      _ ≤ (a : EReal) * (r : EReal) + (b : EReal) * (s : EReal) :=
          add_le_add (mul_le_mul_of_nonneg_left hxr (EReal.coe_nonneg.mpr ha))
            (mul_le_mul_of_nonneg_left hys (EReal.coe_nonneg.mpr hb))
      _ = ((a * r + b * s : ℝ) : EReal) := by rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]

/-- All finite-height sublevel sets of $\varphi$ are convex iff $\varphi(a x + b y) \le
\max(\varphi(x), \varphi(y))$ across $\mathrm{dom}\,\varphi$. -/
theorem forall_convex_sublevelSet_iff (φ : E → EReal) :
    (∀ α : ℝ, Convex ℝ (sublevelSet φ α)) ↔
      ∀ x ∈ effectiveDomain φ, ∀ y ∈ effectiveDomain φ, ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 → φ (a • x + b • y) ≤ max (φ x) (φ y) := by
  refine ⟨fun hsub x hx y hy a b ha hb hab ↦ ?_, fun hqc α x hx y hy a b ha hb hab ↦ ?_⟩
  · have hmax_lt := max_lt (mem_effectiveDomain_iff.mp hx) (mem_effectiveDomain_iff.mp hy)
    induction hM : max (φ x) (φ y) with
    | top => exact False.elim (lt_irrefl ⊤ (hM ▸ hmax_lt))
    | coe r =>
      exact mem_sublevelSet_iff.mp (hsub r (mem_sublevelSet_iff.mpr (hM ▸ le_max_left _ _))
        (mem_sublevelSet_iff.mpr (hM ▸ le_max_right _ _)) ha hb hab)
    | bot =>
      exact le_bot_iff.mpr <| ereal_eq_bot_of_forall_le_neg_nat fun n ↦ mem_sublevelSet_iff.mp <|
        hsub (-(n : ℝ)) (mem_sublevelSet_iff.mpr ((le_max_left _ _).trans (hM.le.trans bot_le)))
          (mem_sublevelSet_iff.mpr ((le_max_right _ _).trans (hM.le.trans bot_le))) ha hb hab
  · exact mem_sublevelSet_iff.mpr ((hqc x (sublevelSet_subset_effectiveDomain φ α hx)
      y (sublevelSet_subset_effectiveDomain φ α hy) a b ha hb hab).trans
      (max_le (mem_sublevelSet_iff.mp hx) (mem_sublevelSet_iff.mp hy)))

/-- Convexity of all sublevel sets of $x \mapsto (f(x) : EReal)$ is equivalent to
`QuasiconvexOn ℝ Set.univ f`. -/
theorem forall_convex_sublevelSet_coe_iff_quasiconvexOn (f : E → ℝ) :
    (∀ α : ℝ, Convex ℝ (sublevelSet (fun x ↦ (f x : EReal)) α)) ↔
      QuasiconvexOn ℝ Set.univ f := by
  rw [forall_convex_sublevelSet_iff, quasiconvexOn_iff_le_max]
  simp only [effectiveDomain_coe, mem_univ, forall_const, convex_univ, true_and]
  have hmax (u v : ℝ) : max (u : EReal) (v : EReal) = ((max u v : ℝ) : EReal) := by
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
    · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]
  exact ⟨fun h x y a b ha hb hab ↦ EReal.coe_le_coe_iff.mp (hmax _ _ ▸ h x y a b ha hb hab),
    fun h x y a b ha hb hab ↦ hmax _ _ ▸ EReal.coe_le_coe_iff.mpr (h ha hb hab)⟩

/-- Convexity of the real epigraph of `φ` implies convexity of every `sublevelSet φ α`. -/
theorem convex_sublevelSet_of_convex_epigraph {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (α : ℝ) :
    Convex ℝ (sublevelSet φ α) :=
  TauCeti.convex_sublevel_of_convex_epigraph hconv (α : EReal)

end ConvexSublevels

/-! ### Auslender–Teboulle asymptotic function and horizon kernel -/

section AsymptoticDefs

variable {E : Type*} [TopologicalSpace E] [SMul ℝ E]

/-- The *Auslender–Teboulle asymptotic function* $\varphi_\infty : E \to \overline{\mathbb{R}}$
defined via positive scaling sequences $t_k \to +\infty$ and direction sequences $d_k \to d$. -/
noncomputable def asymptoticFunction (φ : E → EReal) (d : E) : EReal :=
  sInf {v : EReal | ∃ (t : ℕ → ℝ) (dSeq : ℕ → E),
    (∀ k, 0 < t k) ∧ Tendsto t atTop atTop ∧ Tendsto dSeq atTop (𝓝 d) ∧
      liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop = v}

/-- Function-level definitional unfolding of `asymptoticFunction`. -/
theorem asymptoticFunction_def (φ : E → EReal) :
    asymptoticFunction φ = fun d ↦
      sInf {v : EReal | ∃ (t : ℕ → ℝ) (dSeq : ℕ → E),
        (∀ k, 0 < t k) ∧ Tendsto t atTop atTop ∧ Tendsto dSeq atTop (𝓝 d) ∧
          liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop = v} := by rfl

/-- Pointwise definitional unfolding of `asymptoticFunction φ d`. -/
theorem asymptoticFunction_apply (φ : E → EReal) (d : E) :
    asymptoticFunction φ d =
      sInf {v : EReal | ∃ (t : ℕ → ℝ) (dSeq : ℕ → E),
        (∀ k, 0 < t k) ∧ Tendsto t atTop atTop ∧ Tendsto dSeq atTop (𝓝 d) ∧
          liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop = v} := by rfl

/-- Omitting the pointwise positivity guard `0 < t k` on diverging scales `t → +∞` leaves
`asymptoticFunction φ d` unchanged. -/
theorem asymptoticFunction_eq_sInf_unguarded (φ : E → EReal) (d : E) :
    asymptoticFunction φ d =
      sInf {v : EReal | ∃ (t : ℕ → ℝ) (dSeq : ℕ → E),
        Tendsto t atTop atTop ∧ Tendsto dSeq atTop (𝓝 d) ∧
          liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop = v} := by
  rw [asymptoticFunction_apply]; congr 1; ext v
  refine ⟨fun ⟨t, dSeq, _, ht, hd, hv⟩ ↦ ⟨t, dSeq, ht, hd, hv⟩, ?_⟩
  rintro ⟨t, dSeq, ht, hd, rfl⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (0 : ℝ)))
  exact ⟨fun k ↦ t (k + K), fun k ↦ dSeq (k + K), fun k ↦ hK (k + K) (Nat.le_add_left K k),
    (tendsto_add_atTop_iff_nat K).mpr ht, (tendsto_add_atTop_iff_nat K).mpr hd,
    Filter.liminf_nat_add (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) K⟩

/-- Any diverging scale `t → +∞` and direction sequence `dSeq → d` bound `asymptoticFunction φ d`
above by `liminf (k ↦ φ (t k • dSeq k) / t k)`. -/
theorem asymptoticFunction_le_liminf (φ : E → EReal) {d : E} {t : ℕ → ℝ} {dSeq : ℕ → E}
    (ht : Tendsto t atTop atTop) (hd : Tendsto dSeq atTop (𝓝 d)) :
    asymptoticFunction φ d ≤ liminf (fun k ↦ φ (t k • dSeq k) / (t k : EReal)) atTop := by
  rw [asymptoticFunction_eq_sInf_unguarded]; exact sInf_le ⟨t, dSeq, ht, hd, rfl⟩

/-- The *horizon kernel* $\ker \varphi_\infty := \{d \in E \mid \varphi_\infty(d) \le 0\}$. -/
def horizonKernel (φ : E → EReal) : Set E := {d : E | asymptoticFunction φ d ≤ 0}

/-- Definitional unfolding of `horizonKernel`. -/
theorem horizonKernel_def (φ : E → EReal) :
    horizonKernel φ = {d : E | asymptoticFunction φ d ≤ 0} := by rfl

/-- A direction `d` belongs to `horizonKernel φ` iff `asymptoticFunction φ d ≤ 0`. -/
@[simp, grind =] theorem mem_horizonKernel_iff {φ : E → EReal} {d : E} :
    d ∈ horizonKernel φ ↔ asymptoticFunction φ d ≤ 0 := Iff.rfl

end AsymptoticDefs

section AsymptoticCalculus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Epigraph asymptotic-cone identity.** The real epigraph of $\varphi_\infty$ equals the
asymptotic cone of the real epigraph of $\varphi$. -/
theorem epigraph_asymptoticFunction_eq_asymptoticCone (φ : E → EReal) :
    {p : E × ℝ | asymptoticFunction φ p.1 ≤ (p.2 : EReal)} =
      asymptoticCone ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
  ext ⟨d, μ⟩; constructor
  · intro hle
    have h_eps (n : ℕ) :
        (d, μ + ((n : ℝ) + 1)⁻¹) ∈ asymptoticCone ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
      have heps : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hlt : asymptoticFunction φ d < ((μ + ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) :=
        lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right μ heps))
      rw [asymptoticFunction_apply, sInf_lt_iff] at hlt
      obtain ⟨_, ⟨t, dSeq, ht_pos, ht, hd, rfl⟩, hv⟩ := hlt
      refine mem_asymptoticCone_iff.mpr ((ht.atTop_smul_nhds_tendsto_asymptoticNhds
        (hd.prodMk_nhds tendsto_const_nhds)).frequently ?_)
      exact (frequently_lt_of_liminf_lt_ereal hv).mono fun k hk ↦
        (ereal_div_le_coe_iff (ht_pos k)).mp hk.le
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun n : ℕ ↦ (d, μ + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (d, μ)) :=
      tendsto_const_nhds.prodMk_nhds (by simpa using tendsto_const_nhds.add hinv)
    exact isClosed_asymptoticCone.mem_of_tendsto hlim (Filter.Eventually.of_forall h_eps)
  · intro hmem
    rw [mem_asymptoticCone_iff, AffineSpace.asymptoticNhds_eq_smul, ← Filter.map₂_smul,
      ← Filter.map_prod_eq_map₂, Filter.frequently_map] at hmem
    obtain ⟨ns, hns_tend, hns_mem⟩ := Filter.exists_seq_forall_of_frequently hmem
    obtain ⟨ht, hdμ⟩ := Filter.tendsto_prod_iff'.mp hns_tend
    have hd := (continuous_fst.tendsto (d, μ)).comp hdμ
    have hμ := (continuous_snd.tendsto (d, μ)).comp hdμ
    obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (0 : ℝ)))
    refine (asymptoticFunction_le_liminf φ ((tendsto_add_atTop_iff_nat K).mpr ht)
      ((tendsto_add_atTop_iff_nat K).mpr hd)).trans ?_
    have hbd (k : ℕ) :
        φ ((ns (k + K)).1 • (ns (k + K)).2.1) / ((ns (k + K)).1 : EReal) ≤
          ((ns (k + K)).2.2 : EReal) :=
      (ereal_div_le_coe_iff (hK (k + K) (Nat.le_add_left K k))).mpr (hns_mem (k + K))
    exact (liminf_le_liminf (Filter.Eventually.of_forall hbd)).trans
      (EReal.tendsto_coe.mpr ((tendsto_add_atTop_iff_nat K).mpr hμ)).liminf_eq.le

/-- When `effectiveDomain φ` is nonempty, `asymptoticFunction φ 0 ≤ 0`. -/
theorem asymptoticFunction_zero_le_zero {φ : E → EReal} (hne : (effectiveDomain φ).Nonempty) :
    asymptoticFunction φ 0 ≤ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hepi_ne : {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}.Nonempty :=
    ⟨(x₀, (φ x₀).toReal), EReal.le_coe_toReal (mem_effectiveDomain_iff.mp hx₀).ne⟩
  exact (Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (0, 0)).mpr
    (zero_mem_asymptoticCone.mpr hepi_ne)

/-- The origin belongs to `horizonKernel φ` whenever `effectiveDomain φ` is nonempty. -/
theorem zero_mem_horizonKernel {φ : E → EReal} (hne : (effectiveDomain φ).Nonempty) :
    (0 : E) ∈ horizonKernel φ := asymptoticFunction_zero_le_zero hne

/-- Positive homogeneity of `asymptoticFunction φ` for strictly positive scalars `c > 0`. -/
theorem asymptoticFunction_pos_homog (φ : E → EReal) {c : ℝ} (hc : 0 < c) (d : E) :
    asymptoticFunction φ (c • d) = (c : EReal) * asymptoticFunction φ d := by
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  have hepi := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ)
  have h1 : asymptoticFunction φ (c • d) ≤ (μ : EReal) ↔
      c • (d, c⁻¹ * μ) ∈ asymptoticCone ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    have hpair : c • (d, c⁻¹ * μ) = (c • d, μ) := by ext <;> simp [mul_inv_cancel_left₀ hc.ne']
    exact hpair.symm ▸ hepi (c • d, μ)
  rw [h1, smul_mem_asymptoticCone_iff hc, ← hepi (d, c⁻¹ * μ), mem_ofPred_eq,
    ← ereal_coe_mul_le_iff hc, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']

/-- Positive scalar invariance of `horizonKernel φ` for `c > 0`. -/
theorem smul_mem_horizonKernel_iff {φ : E → EReal} {c : ℝ} (hc : 0 < c) {d : E} :
    c • d ∈ horizonKernel φ ↔ d ∈ horizonKernel φ := by
  simp only [mem_horizonKernel_iff, asymptoticFunction_pos_homog φ hc d]
  conv_lhs => rw [show (0 : EReal) = (c : EReal) * 0 by simp]
  exact ereal_coe_mul_le_iff hc

/-- The asymptotic function `asymptoticFunction φ` is globally lower semicontinuous. -/
theorem lowerSemicontinuous_asymptoticFunction (φ : E → EReal) :
    LowerSemicontinuous (asymptoticFunction φ) := by
  rw [lowerSemicontinuous_ereal_iff_isClosed_real_epigraph,
    epigraph_asymptoticFunction_eq_asymptoticCone]
  exact isClosed_asymptoticCone

/-- The horizon kernel `horizonKernel φ` is always closed. -/
theorem isClosed_horizonKernel (φ : E → EReal) : IsClosed (horizonKernel φ) :=
  isClosed_sublevelSet (lowerSemicontinuous_asymptoticFunction φ) 0

/-- Pointwise monotonicity of `asymptoticFunction` with respect to the potential. -/
theorem asymptoticFunction_mono {φ ψ : E → EReal} (hle : ∀ x, φ x ≤ ψ x) (d : E) :
    asymptoticFunction φ d ≤ asymptoticFunction ψ d := by
  refine ereal_le_of_forall_le_coe fun μ hμ ↦ ?_
  have hφ := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ)
  have hψ := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone ψ) (d, μ)
  exact hφ.mpr (asymptoticCone_mono (fun p hp ↦ (hle p.1).trans hp) (hψ.mp hμ))

/-- Subtracting a finite real constant leaves `asymptoticFunction φ` invariant. -/
theorem asymptoticFunction_sub_const (φ : E → EReal) (c : ℝ) (d : E) :
    asymptoticFunction (fun x ↦ φ x - (c : EReal)) d = asymptoticFunction φ d := by
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  have h₁ := Set.ext_iff.mp
    (epigraph_asymptoticFunction_eq_asymptoticCone (fun x ↦ φ x - (c : EReal))) (d, μ)
  have h₂ := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ)
  rw [mem_ofPred_eq] at h₁ h₂
  have hset : {p : E × ℝ | φ p.1 - (c : EReal) ≤ (p.2 : EReal)} =
      ((0 : E), -c) +ᵥ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    ext ⟨x, r⟩; simp [ereal_sub_coe_le_coe_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      add_comm c r]
  rw [h₁, hset, asymptoticCone_vadd, ← h₂]

/-- **Linear perturbation shift for the asymptotic function.** Subtracting $\ell \in E^*$ shifts
$\varphi_\infty(d)$ by $-\ell(d)$. -/
theorem asymptoticFunction_sub_linear (φ : E → EReal) (ℓ : E →L[ℝ] ℝ) (d : E) :
    asymptoticFunction (fun x ↦ φ x - (ℓ x : EReal)) d =
      asymptoticFunction φ d - (ℓ d : EReal) := by
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  let fst := ContinuousLinearMap.fst ℝ E ℝ
  let snd := ContinuousLinearMap.snd ℝ E ℝ
  let e : (E × ℝ) ≃L[ℝ] (E × ℝ) := ContinuousLinearEquiv.equivOfInverse
    (fst.prod (snd + ℓ.comp fst)) (fst.prod (snd - ℓ.comp fst))
    (fun ⟨_, _⟩ ↦ by ext <;> simp [fst, snd]) (fun ⟨_, _⟩ ↦ by ext <;> simp [fst, snd])
  have hpre : {p : E × ℝ | φ p.1 - (ℓ p.1 : EReal) ≤ (p.2 : EReal)} =
      e ⁻¹' {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    ext ⟨_, _⟩; simp [e, fst, snd, ereal_sub_coe_le_coe_iff]
  have h₁ := Set.ext_iff.mp
    (epigraph_asymptoticFunction_eq_asymptoticCone (fun x ↦ φ x - (ℓ x : EReal))) (d, μ)
  have h₂ := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ + ℓ d)
  rw [mem_ofPred_eq] at h₁ h₂
  have hed : e (d, μ) = (d, μ + ℓ d) := by ext <;> simp [e, fst, snd]
  rw [h₁, hpre, mem_asymptoticCone_preimage_cle e, hed, ← h₂, ereal_sub_coe_le_coe_iff]

/-- Inner-product linear shift formula for `asymptoticFunction` on a real inner-product space. -/
theorem asymptoticFunction_sub_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (u d : H) :
    asymptoticFunction (fun x ↦ φ x - ((inner ℝ u x : ℝ) : EReal)) d =
      asymptoticFunction φ d - ((inner ℝ u d : ℝ) : EReal) :=
  asymptoticFunction_sub_linear φ (innerSL ℝ u) d

/-- **Nonnegative weighted-sum superadditivity of the asymptotic function.** -/
theorem sum_mul_asymptoticFunction_le {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : ι → E → ℝ) (d : E) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ w i ≠ 0),
        (w i : EReal) * asymptoticFunction (fun x ↦ (f i x : EReal)) d ≤
      asymptoticFunction (fun x ↦ ((∑ i, w i * f i x : ℝ) : EReal)) d := by
  classical
  let S := Finset.univ.filter (fun i ↦ w i ≠ 0)
  rw [asymptoticFunction_apply (fun x ↦ ((∑ i, w i * f i x : ℝ) : EReal)) d]
  refine le_sInf fun _ ⟨t, dSeq, _, ht, hd, hlim⟩ ↦ hlim ▸ ?_
  have hpt (k : ℕ) : (((∑ i, w i * f i (t k • dSeq k) : ℝ) : EReal) / (t k : EReal)) =
      ∑ i ∈ S, (w i : EReal) * ((f i (t k • dSeq k) : EReal) / (t k : EReal)) := by
    have hsum : ∑ i, w i * f i (t k • dSeq k) = ∑ i ∈ S, w i * f i (t k • dSeq k) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]).symm
    rw [hsum, ← EReal.coe_div, Finset.sum_div, ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_assoc, EReal.coe_mul, EReal.coe_div]
  simp_rw [hpt]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (sum_liminf_le_liminf_sum_ereal S _)
  have hwi : 0 ≤ w i := hw i
  rw [EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hwi)
    (EReal.coe_ne_top (w i))]
  exact mul_le_mul_of_nonneg_left (asymptoticFunction_le_liminf _ ht hd) (EReal.coe_nonneg.mpr hwi)

/-- Strict positivity of the asymptotic function of a nontrivial nonnegative weighted sum whose
active summands have strictly positive asymptotic values at `d`. -/
theorem asymptoticFunction_sum_mul_pos {ι : Type*} [Fintype ι] {w : ι → ℝ} {f : ι → E → ℝ} {d : E}
    (hw : ∀ i, 0 ≤ w i)
    (hpos : ∀ i, w i ≠ 0 → 0 < asymptoticFunction (fun x ↦ (f i x : EReal)) d)
    (hex : ∃ i, 0 < w i) :
    0 < asymptoticFunction (fun x ↦ ((∑ i, w i * f i x : ℝ) : EReal)) d := by
  classical
  obtain ⟨i₀, hi₀⟩ := hex
  refine lt_of_lt_of_le (sum_ereal_pos_of_pos
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.ne'⟩⟩ fun i hi ↦ ?_)
    (sum_mul_asymptoticFunction_le hw f d)
  have hne : w i ≠ 0 := (Finset.mem_filter.mp hi).2
  exact EReal.mul_pos (EReal.coe_pos.mpr (lt_of_le_of_ne (hw i) hne.symm)) (hpos i hne)

/-- **Convex secant-supremum representation.** For lower semicontinuous convex $f : E \to
\mathbb{R}$, $(f)_\infty(d) = \sup_{t > 0} (f(x_0 + t d) - f(x_0)) / t$. -/
theorem asymptoticFunction_coe_eq_iSup_of_convexOn {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (x₀ d : E) :
    asymptoticFunction (fun x ↦ (f x : EReal)) d =
      ⨆ t : {t : ℝ // 0 < t}, (((f (x₀ + t.1 • d) - f x₀) / t.1 : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun t ↦ ereal_le_of_forall_le_coe fun μ hμ ↦ ?_)
  · have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp ht
    have hd : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x₀ + d) atTop (𝓝 d) := by
      simpa using (hinv.smul_const x₀).add tendsto_const_nhds
    refine (asymptoticFunction_le_liminf (fun x ↦ (f x : EReal)) ht hd).trans ?_
    let S : EReal := ⨆ t : {t : ℝ // 0 < t}, (((f (x₀ + t.1 • d) - f x₀) / t.1 : ℝ) : EReal)
    change liminf _ atTop ≤ S
    refine ereal_le_of_forall_le_coe fun μ hSμ ↦ ?_
    have hbd (k : ℕ) :
        ((f (((k : ℝ) + 1) • (((k : ℝ) + 1)⁻¹ • x₀ + d)) : EReal) /
          (((k : ℝ) + 1 : ℝ) : EReal)) ≤ ((μ + f x₀ * ((k : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsmul : ((k : ℝ) + 1) • (((k : ℝ) + 1)⁻¹ • x₀ + d) = x₀ + ((k : ℝ) + 1) • d := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
      rw [hsmul, ← EReal.coe_div, EReal.coe_le_coe_iff]
      have hsec : (f (x₀ + ((k : ℝ) + 1) • d) - f x₀) / ((k : ℝ) + 1) ≤ μ :=
        EReal.coe_le_coe_iff.mp ((le_iSup
          (fun t : {t : ℝ // 0 < t} ↦ (((f (x₀ + t.1 • d) - f x₀) / t.1 : ℝ) : EReal))
          ⟨(k : ℝ) + 1, hk⟩).trans hSμ)
      have hsplit : f (x₀ + ((k : ℝ) + 1) • d) / ((k : ℝ) + 1) =
          (f (x₀ + ((k : ℝ) + 1) • d) - f x₀) / ((k : ℝ) + 1) + f x₀ * ((k : ℝ) + 1)⁻¹ := by
        field_simp [hk.ne']; ring
      linarith
    have hlim : Tendsto (fun k : ℕ ↦ ((μ + f x₀ * ((k : ℝ) + 1)⁻¹ : ℝ) : EReal)) atTop
        (𝓝 (μ : EReal)) :=
      EReal.tendsto_coe.mpr (by simpa using tendsto_const_nhds.add (hinv.const_mul (f x₀)))
    exact (liminf_le_liminf (Filter.Eventually.of_forall hbd)).trans hlim.liminf_eq.le
  · let P : Set (E × ℝ) := {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)}
    have hP_conv : Convex ℝ P :=
      (show P = {p | p.1 ∈ (Set.univ : Set E) ∧ f p.1 ≤ p.2} by ext; simp [P]) ▸
        convexOn_iff_convex_epigraph.mp hf_conv
    have hP_cl : IsClosed P :=
      (show P = {p | f p.1 ≤ p.2} by ext; simp [P]) ▸ hf_lsc.isClosed_epigraph
    have hcone := Convex.recessionCone_eq_asymptoticCone hP_conv hP_cl ⟨(x₀, f x₀), by simp [P]⟩
    have hmem := (Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone _) (d, μ)).mp hμ
    rw [← hcone, SetLike.mem_coe, Set.mem_recessionCone] at hmem
    have hstep := hmem (x₀, f x₀) (by simp [P]) t.1 t.2.le
    simp only [P, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mem_ofPred_eq,
      EReal.coe_le_coe_iff] at hstep
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ t.2).mpr (by linarith))

/-- **Convex secant-limit representation.** For lower semicontinuous convex $f : E \to \mathbb{R}$,
$(f(x_0 + t d) - f(x_0)) / t \to (f)_\infty(d)$ as $t \to +\infty$. -/
theorem tendsto_secant_asymptoticFunction_coe_of_convexOn {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f) (x₀ d : E) :
    Tendsto (fun t : ℝ ↦ (((f (x₀ + t • d) - f x₀) / t : ℝ) : EReal)) atTop
      (𝓝 (asymptoticFunction (fun x ↦ (f x : EReal)) d)) := by
  rw [asymptoticFunction_coe_eq_iSup_of_convexOn hf_conv hf_lsc x₀ d]
  have hg : Monotone (fun t : {t : ℝ // 0 < t} ↦
      (((f (x₀ + t.1 • d) - f x₀) / t.1 : ℝ) : EReal)) :=
    fun s t hst ↦ EReal.coe_le_coe_iff.mpr
      (TauCeti.secant_mono_forward hf_conv (mem_univ x₀) s.2 hst (mem_univ _))
  let liftPos (t : ℝ) : {t : ℝ // 0 < t} := ⟨max t 1, lt_of_lt_of_le zero_lt_one (le_max_right t 1)⟩
  have hlift : Tendsto liftPos atTop atTop := Filter.tendsto_atTop.mpr fun ⟨b, _⟩ ↦ by
    filter_upwards [eventually_ge_atTop b] with t ht
    exact Subtype.mk_le_mk.mpr (ht.trans (le_max_left t 1))
  refine ((tendsto_atTop_iSup hg).comp hlift).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; simp [liftPos, max_eq_left ht]

end AsymptoticCalculus

/-! ### Finite-dimensional coercivity and compact minimizer attainment -/

section HorizonCoercivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For nonempty `X` and `effectiveDomain φ`, `asymptoticCone ℝ X ∩ horizonKernel φ = {0}` is
equivalent to the inclusion `asymptoticCone ℝ X ∩ horizonKernel φ ⊆ {0}`. -/
theorem asymptoticCone_inter_horizonKernel_eq_singleton_zero_iff {X : Set E} (hX : X.Nonempty)
    {φ : E → EReal} (hφ : (effectiveDomain φ).Nonempty) :
    asymptoticCone ℝ X ∩ horizonKernel φ = {0} ↔
      asymptoticCone ℝ X ∩ horizonKernel φ ⊆ {0} :=
  ⟨Eq.subset, fun hsub ↦ Subset.antisymm hsub
    (singleton_subset_iff.mpr ⟨zero_mem_asymptoticCone.mpr hX, zero_mem_horizonKernel hφ⟩)⟩

variable [ProperSpace E]

/-- **Linear lower growth from trivial horizon-kernel intersection.** -/
theorem exists_pos_linear_lower_bound_of_horizonKernel_inter {X : Set E} {f : E → ℝ}
    (hinter : asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (f x : EReal)) ⊆ {0}) :
    ∃ γ > 0, ∃ R > 0, ∀ x ∈ X, R ≤ ‖x‖ → γ * ‖x‖ ≤ f x := by
  by_contra hnot; push Not at hnot
  choose xSeq hx_mem hx_norm hx_lt using fun k : ℕ ↦
    hnot (((k : ℝ) + 1)⁻¹) (by positivity) ((k : ℝ) + 1) (by positivity)
  have hx_pos (k : ℕ) : 0 < ‖xSeq k‖ := lt_of_lt_of_le (by positivity) (hx_norm k)
  let uSeq (k : ℕ) : E := ‖xSeq k‖⁻¹ • xSeq k
  have hu_sph (k : ℕ) : uSeq k ∈ Metric.sphere (0 : E) 1 := by
    simp [uSeq, norm_smul, inv_mul_cancel₀ (hx_pos k).ne']
  obtain ⟨d, hd_sph, sub, hsub_mono, hsub_tend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sph
  let tSeq (k : ℕ) : ℝ := ‖xSeq (sub k)‖
  have ht_tend : Tendsto tSeq atTop atTop := tendsto_atTop_mono (fun k ↦ hx_norm (sub k))
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hsub_mono.tendsto_atTop)
  have hprod (k : ℕ) : tSeq k • uSeq (sub k) = xSeq (sub k) := by
    simp [tSeq, uSeq, smul_smul, mul_inv_cancel₀ (hx_pos (sub k)).ne']
  have hd_cone : d ∈ asymptoticCone ℝ X := mem_asymptoticCone_iff.mpr <|
    (ht_tend.atTop_smul_nhds_tendsto_asymptoticNhds hsub_tend).frequently <|
      Eventually.frequently <| Filter.Eventually.of_forall fun k ↦ by
        rw [Function.comp_apply, hprod k]; exact hx_mem (sub k)
  have hd_kern : d ∈ horizonKernel (fun x ↦ (f x : EReal)) := by
    refine mem_horizonKernel_iff.mpr ((asymptoticFunction_le_liminf _ ht_tend hsub_tend).trans ?_)
    have hq (k : ℕ) : ((f (tSeq k • (uSeq ∘ sub) k) : EReal) / (tSeq k : EReal)) ≤
        ((((sub k : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
      rw [Function.comp_apply, hprod k, ← EReal.coe_div, EReal.coe_le_coe_iff,
        div_le_iff₀ (hx_pos (sub k))]
      exact (hx_lt (sub k)).le
    have hz : Tendsto (fun k : ℕ ↦ ((((sub k : ℝ) + 1)⁻¹ : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) :=
      EReal.tendsto_coe.mpr <| tendsto_inv_atTop_zero.comp <|
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hsub_mono.tendsto_atTop
    exact (liminf_le_liminf (Filter.Eventually.of_forall hq)).trans hz.liminf_eq.le
  rw [mem_singleton_iff.mp (hinter ⟨hd_cone, hd_kern⟩), Metric.mem_sphere, dist_self] at hd_sph
  exact zero_ne_one hd_sph

/-- **Norm coercivity along $X$ from trivial horizon-kernel intersection.** -/
theorem tendsto_atTop_on_of_horizonKernel_inter {X : Set E} {f : E → ℝ}
    (hinter : asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (f x : EReal)) ⊆ {0}) :
    Tendsto f (Filter.comap norm atTop ⊓ 𝓟 X) atTop := by
  obtain ⟨γ, hγ, R, _, hbound⟩ := exists_pos_linear_lower_bound_of_horizonKernel_inter hinter
  refine Filter.tendsto_atTop.mpr fun b ↦ Filter.mem_inf_of_inter
    (Filter.preimage_mem_comap (Ici_mem_atTop (max R (b / γ)))) (mem_principal_self X) ?_
  rintro x ⟨hxM, hxX⟩; simp only [mem_preimage, mem_Ici] at hxM
  have hb : b ≤ γ * ‖x‖ := by
    have := mul_le_mul_of_nonneg_left ((le_max_right R (b / γ)).trans hxM) hγ.le
    rwa [mul_div_cancel₀ b hγ.ne'] at this
  exact hb.trans (hbound x hxX ((le_max_left R (b / γ)).trans hxM))

/-- **Existence and compactness of global minimizers from trivial horizon-kernel intersection.** -/
theorem nonempty_and_isCompact_argmin_of_horizonKernel_inter {X : Set E} (hX_closed : IsClosed X)
    (hX_ne : X.Nonempty) {f : E → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hinter : asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (f x : EReal)) ⊆ {0}) :
    {x ∈ X | IsMinOn f X x}.Nonempty ∧ IsCompact {x ∈ X | IsMinOn f X x} := by
  obtain ⟨γ, hγ, R, _, hbound⟩ := exists_pos_linear_lower_bound_of_horizonKernel_inter hinter
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let S : Set E := X ∩ {x : E | f x ≤ f x₀}
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max R (|f x₀| / γ), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hR : R ≤ ‖x‖
    · exact ((le_div_iff₀' hγ).mpr
        ((hbound x hx.1 hR).trans (hx.2.trans (le_abs_self _)))).trans (le_max_right R _)
    · exact (le_of_not_ge hR).trans (le_max_left R _)
  have hS_cpct : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (hX_closed.inter (hf_lsc.isClosed_preimage (f x₀))) hS_bdd
  obtain ⟨xStar, hxStarS, hminS⟩ :=
    LowerSemicontinuousOn.exists_isMinOn (s := S) ⟨x₀, hx₀, (le_rfl : f x₀ ≤ f x₀)⟩ hS_cpct
      (hf_lsc.lowerSemicontinuousOn S)
  have hminX : IsMinOn f X xStar := fun y hy ↦
    if hyf : f y ≤ f x₀ then hminS ⟨hy, hyf⟩ else hxStarS.2.trans (le_of_not_ge hyf)
  refine ⟨⟨xStar, hxStarS.1, hminX⟩, hS_cpct.of_isClosed_subset ?_ fun x ⟨hxX, h⟩ ↦ ⟨hxX, h hx₀⟩⟩
  have hM : {x ∈ X | IsMinOn f X x} = X ∩ {x : E | f x ≤ f xStar} := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hxX, h⟩ ↦ ⟨hxX, h hxStarS.1⟩,
      fun ⟨hxX, hle⟩ ↦ ⟨hxX, fun _ hy ↦ hle.trans (hminX hy)⟩⟩
  exact hM ▸ hX_closed.inter (hf_lsc.isClosed_preimage (f xStar))

end HorizonCoercivity

/-! ### $q$-Asymptotic function and $\alpha$-robust quasiconvexity -/

section QAsymptoticDefs

variable {E : Type*} [Add E] [SMul ℝ E]

/-- The *$q$-asymptotic function* $\varphi_q^\infty(d) := \sup_{x \in \mathrm{dom}\,\varphi,\,
t > 0} (\varphi(x + t d) - \varphi(x)) / t$. -/
noncomputable def qAsymptoticFunction (φ : E → EReal) (d : E) : EReal :=
  ⨆ x : effectiveDomain φ, ⨆ t : {t : ℝ // 0 < t}, (φ (x.1 + t.1 • d) - φ x.1) / (t.1 : EReal)

/-- Function-level definitional unfolding of `qAsymptoticFunction`. -/
theorem qAsymptoticFunction_def (φ : E → EReal) :
    qAsymptoticFunction φ = fun d ↦
      ⨆ x : effectiveDomain φ, ⨆ t : {t : ℝ // 0 < t},
        (φ (x.1 + t.1 • d) - φ x.1) / (t.1 : EReal) := by rfl

/-- Pointwise definitional unfolding of `qAsymptoticFunction φ d`. -/
theorem qAsymptoticFunction_apply (φ : E → EReal) (d : E) :
    qAsymptoticFunction φ d =
      ⨆ x : effectiveDomain φ, ⨆ t : {t : ℝ // 0 < t},
        (φ (x.1 + t.1 • d) - φ x.1) / (t.1 : EReal) := by rfl

/-- Difference-quotient supremum formula for `qAsymptoticFunction` on a coerced real function. -/
theorem qAsymptoticFunction_coe (f : E → ℝ) (d : E) :
    qAsymptoticFunction (fun x ↦ (f x : EReal)) d =
      ⨆ (x : E) (t : {t : ℝ // 0 < t}), (((f (x + t.1 • d) - f x) / t.1 : ℝ) : EReal) := by
  rw [qAsymptoticFunction_apply]
  refine le_antisymm (iSup_le fun x ↦ iSup_le fun t ↦ ?_) (iSup_le fun x ↦ iSup_le fun t ↦ ?_)
  · rw [← EReal.coe_sub, ← EReal.coe_div]; exact le_iSup₂_of_le x.1 t le_rfl
  · refine le_iSup₂_of_le ⟨x, by simp⟩ t ?_; rw [← EReal.coe_sub, ← EReal.coe_div]

/-- The *$q$-horizon kernel*
$\ker \varphi_q^\infty := \{d \in E \mid \varphi_q^\infty(d) \le 0\}$. -/
def qHorizonKernel (φ : E → EReal) : Set E := {d : E | qAsymptoticFunction φ d ≤ 0}

/-- Definitional unfolding of `qHorizonKernel`. -/
theorem qHorizonKernel_def (φ : E → EReal) :
    qHorizonKernel φ = {d : E | qAsymptoticFunction φ d ≤ 0} := by rfl

/-- A direction `d` belongs to `qHorizonKernel φ` iff `qAsymptoticFunction φ d ≤ 0`. -/
@[simp, grind =] theorem mem_qHorizonKernel_iff {φ : E → EReal} {d : E} :
    d ∈ qHorizonKernel φ ↔ qAsymptoticFunction φ d ≤ 0 := Iff.rfl

/-- For real-valued `f`, `d ∈ qHorizonKernel (x ↦ (f x : EReal))` iff `f` is nonincreasing along
every ray `t ↦ x + t • d` (`t > 0`). -/
theorem mem_qHorizonKernel_coe_iff {f : E → ℝ} {d : E} :
    d ∈ qHorizonKernel (fun x ↦ (f x : EReal)) ↔ ∀ x : E, ∀ t : ℝ, 0 < t → f (x + t • d) ≤ f x := by
  rw [mem_qHorizonKernel_iff, qAsymptoticFunction_coe, iSup₂_le_iff]
  exact ⟨fun h x t ht ↦ by linarith [(div_le_iff₀ ht).mp (EReal.coe_le_coe_iff.mp (h x ⟨t, ht⟩))],
    fun h x t ↦ EReal.coe_le_coe_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h x t.1 t.2)) t.2.le)⟩

end QAsymptoticDefs

section QAsymptoticAlgebraic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma qAsymptoticFunction_pos_homog_le (φ : E → EReal) {c : ℝ} (hc : 0 < c) (d : E) :
    qAsymptoticFunction φ (c • d) ≤ (c : EReal) * qAsymptoticFunction φ d := by
  rw [qAsymptoticFunction_apply]; refine iSup_le fun x ↦ iSup_le fun t ↦ ?_
  have htc : 0 < t.1 * c := mul_pos t.2 hc
  have hscale (z : EReal) : z / (t.1 : EReal) = (c : EReal) * (z / ((t.1 * c : ℝ) : EReal)) := by
    rw [ereal_div_pos_eq_mul_inv z t.2, ereal_div_pos_eq_mul_inv z htc,
      ereal_coe_mul_mul hc (inv_pos.mpr htc), mul_inv_rev, mul_inv_cancel_left₀ hc.ne']
  rw [smul_smul, hscale, qAsymptoticFunction_apply]
  exact mul_le_mul_of_nonneg_left (le_iSup₂_of_le x ⟨t.1 * c, htc⟩ le_rfl)
    (EReal.coe_nonneg.mpr hc.le)

/-- Positive homogeneity of `qAsymptoticFunction φ` for strictly positive scalars `c > 0`. -/
theorem qAsymptoticFunction_pos_homog (φ : E → EReal) {c : ℝ} (hc : 0 < c) (d : E) :
    qAsymptoticFunction φ (c • d) = (c : EReal) * qAsymptoticFunction φ d := by
  refine le_antisymm (qAsymptoticFunction_pos_homog_le φ hc d) ?_
  have hinv := qAsymptoticFunction_pos_homog_le φ (inv_pos.mpr hc) (c • d)
  rw [inv_smul_smul₀ hc.ne'] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc.le)
  rwa [ereal_coe_mul_mul hc (inv_pos.mpr hc), mul_inv_cancel₀ hc.ne', EReal.coe_one,
    one_mul] at hmul

/-- Positive scalar invariance of `qHorizonKernel φ` for `c > 0`. -/
theorem smul_mem_qHorizonKernel_iff {φ : E → EReal} {c : ℝ} (hc : 0 < c) {d : E} :
    c • d ∈ qHorizonKernel φ ↔ d ∈ qHorizonKernel φ := by
  simp only [mem_qHorizonKernel_iff, qAsymptoticFunction_pos_homog φ hc d]
  conv_lhs => rw [show (0 : EReal) = (c : EReal) * 0 by simp]
  exact ereal_coe_mul_le_iff hc

/-- Every proper potential satisfies `qAsymptoticFunction φ 0 = 0`. -/
theorem qAsymptoticFunction_zero {φ : E → EReal} (hφ : IsProperPotential φ) :
    qAsymptoticFunction φ 0 = 0 := by
  rw [qAsymptoticFunction_apply]
  have : Nonempty (effectiveDomain φ) := hφ.effectiveDomain_nonempty.to_subtype
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  have h0 (x : effectiveDomain φ) (t : {t : ℝ // 0 < t}) :
      (φ (x.1 + t.1 • (0 : E)) - φ x.1) / (t.1 : EReal) = 0 := by
    rw [smul_zero, add_zero, EReal.sub_self (mem_effectiveDomain_iff.mp x.2).ne (hφ.ne_bot x.1),
      EReal.zero_div]
  simp_rw [h0, iSup_const]

/-- The origin always belongs to `qHorizonKernel φ`. -/
theorem zero_mem_qHorizonKernel (φ : E → EReal) : (0 : E) ∈ qHorizonKernel φ := by
  rw [mem_qHorizonKernel_iff, qAsymptoticFunction_apply]
  refine iSup_le fun _ ↦ iSup_le fun t ↦ ?_
  rw [smul_zero, add_zero, ereal_div_pos_eq_mul_inv _ t.2]
  exact (mul_le_mul_of_nonneg_left EReal.sub_self_le_zero
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr t.2.le))).trans_eq (mul_zero _)

/-- **Epigraph recession-cone identity.** For a proper potential $\varphi$, the real epigraph of
$\varphi_q^\infty$ equals the recession cone of the real epigraph of $\varphi$. -/
theorem epigraph_qAsymptoticFunction_eq_recessionCone {φ : E → EReal} (hφ : IsProperPotential φ) :
    {p : E × ℝ | qAsymptoticFunction φ p.1 ≤ (p.2 : EReal)} =
      (Set.recessionCone ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} : Set (E × ℝ)) := by
  ext ⟨d, μ⟩
  simp only [mem_ofPred_eq, qAsymptoticFunction_apply, iSup_le_iff, SetLike.mem_coe,
    Set.mem_recessionCone]
  refine ⟨fun h ⟨x, r⟩ hxr t ht ↦ ?_, fun hrec x t ↦ ?_⟩
  · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hxr ⊢
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hxr
    · have hx : x ∈ effectiveDomain φ := lt_of_le_of_lt hxr (EReal.coe_lt_top r)
      have hφx : φ x = ((φ x).toReal : EReal) :=
        (EReal.coe_toReal (mem_effectiveDomain_iff.mp hx).ne (hφ.ne_bot x)).symm
      have hstep := h ⟨x, hx⟩ ⟨t, ht_pos⟩
      rw [hφx, ereal_div_le_coe_iff ht_pos, ereal_sub_coe_le_coe_iff] at hstep
      exact hstep.trans (EReal.coe_le_coe_iff.mpr
        (by linarith [EReal.coe_le_coe_iff.mp (hφx ▸ hxr)]))
  · have hφx : φ x.1 = ((φ x.1).toReal : EReal) :=
      (EReal.coe_toReal (mem_effectiveDomain_iff.mp x.2).ne (hφ.ne_bot x.1)).symm
    have hstep := hrec (x.1, (φ x.1).toReal) (by simp [← hφx]) t.1 t.2.le
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hstep
    rwa [hφx, ereal_div_le_coe_iff t.2, ereal_sub_coe_le_coe_iff, add_comm (t.1 * μ)]

/-- For a proper potential `φ`, the real epigraph of `qAsymptoticFunction φ` is convex. -/
theorem convex_epigraph_qAsymptoticFunction {φ : E → EReal} (hφ : IsProperPotential φ) :
    Convex ℝ {p : E × ℝ | qAsymptoticFunction φ p.1 ≤ (p.2 : EReal)} := by
  rw [epigraph_qAsymptoticFunction_eq_recessionCone hφ]
  let C := Set.recessionCone ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}
  exact fun _ hx _ hy _ _ ha hb _ ↦ C.add_mem (C.smul_mem ha hx) (C.smul_mem hb hy)

/-- For a proper potential `φ`, the $q$-horizon kernel `qHorizonKernel φ` is convex. -/
theorem convex_qHorizonKernel {φ : E → EReal} (hφ : IsProperPotential φ) :
    Convex ℝ (qHorizonKernel φ) :=
  convex_sublevelSet_of_convex_epigraph (convex_epigraph_qAsymptoticFunction hφ) 0

end QAsymptoticAlgebraic

section QAsymptoticTopological

/-- For a proper lower semicontinuous potential `φ` on a topological real module,
`qAsymptoticFunction φ` is lower semicontinuous. -/
theorem lowerSemicontinuous_qAsymptoticFunction {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ) :
    LowerSemicontinuous (qAsymptoticFunction φ) := by
  rw [lowerSemicontinuous_ereal_iff_isClosed_real_epigraph,
    epigraph_qAsymptoticFunction_eq_recessionCone hφ]
  exact Set.isClosed_recessionCone (lowerSemicontinuous_ereal_iff_isClosed_real_epigraph.mp hlsc)

/-- For a proper lower semicontinuous potential `φ`, `qHorizonKernel φ` is closed. -/
theorem isClosed_qHorizonKernel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {φ : E → EReal}
    (hφ : IsProperPotential φ) (hlsc : LowerSemicontinuous φ) :
    IsClosed (qHorizonKernel φ) :=
  isClosed_sublevelSet (lowerSemicontinuous_qAsymptoticFunction hφ hlsc) 0

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Comparison between $\varphi_\infty$ and $\varphi_q^\infty$.** For every proper potential
$\varphi$ on a seminormed space, $\varphi_\infty(d) \le \varphi_q^\infty(d)$. -/
theorem asymptoticFunction_le_qAsymptoticFunction {φ : E → EReal} (hφ : IsProperPotential φ)
    (d : E) : asymptoticFunction φ d ≤ qAsymptoticFunction φ d := by
  refine ereal_le_of_forall_le_coe fun μ hμ ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hφ.effectiveDomain_nonempty
  have hepi_ne : {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}.Nonempty :=
    ⟨(x₀, (φ x₀).toReal), EReal.le_coe_toReal (mem_effectiveDomain_iff.mp hx₀).ne⟩
  have hrec := (Set.ext_iff.mp (epigraph_qAsymptoticFunction_eq_recessionCone hφ) (d, μ)).mp hμ
  exact (Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ)).mpr
    (recessionCone_subset_asymptoticCone hepi_ne hrec)

/-- For any proper potential `φ`, `qHorizonKernel φ` is contained in `horizonKernel φ`. -/
theorem qHorizonKernel_subset_horizonKernel {φ : E → EReal} (hφ : IsProperPotential φ) :
    qHorizonKernel φ ⊆ horizonKernel φ :=
  fun d hd ↦ (asymptoticFunction_le_qAsymptoticFunction hφ d).trans hd

/-- For a proper lower semicontinuous potential `φ` with convex real epigraph,
`asymptoticFunction φ` and `qAsymptoticFunction φ` coincide. -/
theorem asymptoticFunction_eq_qAsymptoticFunction_of_convex_epigraph {φ : E → EReal}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (d : E) :
    asymptoticFunction φ d = qAsymptoticFunction φ d := by
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hφ.effectiveDomain_nonempty
  have hepi_ne : {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}.Nonempty :=
    ⟨(x₀, (φ x₀).toReal), EReal.le_coe_toReal (mem_effectiveDomain_iff.mp hx₀).ne⟩
  have hcones := Convex.recessionCone_eq_asymptoticCone hconv
    (lowerSemicontinuous_ereal_iff_isClosed_real_epigraph.mp hlsc) hepi_ne
  have h1 := Set.ext_iff.mp (epigraph_asymptoticFunction_eq_asymptoticCone φ) (d, μ)
  have h2 := Set.ext_iff.mp (epigraph_qAsymptoticFunction_eq_recessionCone hφ) (d, μ)
  rw [mem_ofPred_eq] at h1 h2; rw [h1, ← hcones, ← h2]

/-- For a lower semicontinuous convex function `f : E → ℝ`, `asymptoticFunction` and
`qAsymptoticFunction` agree on `x ↦ (f x : EReal)`. -/
theorem asymptoticFunction_coe_eq_qAsymptoticFunction_of_convexOn {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lsc : LowerSemicontinuous f) (d : E) :
    asymptoticFunction (fun x ↦ (f x : EReal)) d =
      qAsymptoticFunction (fun x ↦ (f x : EReal)) d := by
  have hprop : IsProperPotential (fun x ↦ (f x : EReal)) :=
    ⟨fun x ↦ EReal.coe_ne_bot (f x), 0, EReal.coe_ne_top (f 0)⟩
  have hepi : {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} =
      {p : E × ℝ | p.1 ∈ (Set.univ : Set E) ∧ f p.1 ≤ p.2} := by ext; simp
  have hlsc : LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hf_lsc fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
  exact asymptoticFunction_eq_qAsymptoticFunction_of_convex_epigraph hprop
    (hepi ▸ convexOn_iff_convex_epigraph.mp hf_conv) hlsc d

/-- **Linear perturbation shift for the $q$-asymptotic function.** -/
theorem qAsymptoticFunction_sub_linear {φ : E → EReal} (hφ : IsProperPotential φ)
    (ℓ : E →L[ℝ] ℝ) (d : E) :
    qAsymptoticFunction (fun x ↦ φ x - (ℓ x : EReal)) d =
      qAsymptoticFunction φ d - (ℓ d : EReal) := by
  have hφ_sub : IsProperPotential (fun x ↦ φ x - (ℓ x : EReal)) := by
    obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
    refine isProperPotential_iff.mpr ⟨fun z ↦ ?_, z₀, ?_⟩
    · rcases eq_top_or_lt_top (φ z) with htop | hlt
      · simp [htop]
      · rw [← EReal.coe_toReal hlt.ne (hφ.ne_bot z), ← EReal.coe_sub]; exact EReal.coe_ne_bot _
    · rw [← EReal.coe_toReal hz₀ (hφ.ne_bot z₀), ← EReal.coe_sub]; exact EReal.coe_ne_top _
  refine ereal_eq_of_forall_le_coe_iff fun μ ↦ ?_
  have h1 := Set.ext_iff.mp (epigraph_qAsymptoticFunction_eq_recessionCone hφ_sub) (d, μ)
  have h2 := Set.ext_iff.mp (epigraph_qAsymptoticFunction_eq_recessionCone hφ) (d, μ + ℓ d)
  rw [mem_ofPred_eq] at h1 h2; rw [h1, ereal_sub_coe_le_coe_iff, h2]
  simp only [SetLike.mem_coe, Set.mem_recessionCone, Prod.forall, mem_ofPred_eq,
    ereal_sub_coe_le_coe_iff, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  refine ⟨fun h x s hxs t ht ↦ ?_, fun h x r hxr t ht ↦ ?_⟩
  · have hstep := h x (s - ℓ x) (by rw [sub_add_cancel]; exact hxs) t ht
    rwa [show s - ℓ x + t * μ + ℓ (x + t • d) = s + t * (μ + ℓ d) by
      rw [map_add, map_smul, smul_eq_mul]; ring] at hstep
  · have hstep := h x (r + ℓ x) hxr t ht
    rwa [show r + ℓ x + t * (μ + ℓ d) = r + t * μ + ℓ (x + t • d) by
      rw [map_add, map_smul, smul_eq_mul]; ring] at hstep

/-- Inner-product linear shift formula for `qAsymptoticFunction` on a proper potential. -/
theorem qAsymptoticFunction_sub_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} (hφ : IsProperPotential φ) (u d : H) :
    qAsymptoticFunction (fun x ↦ φ x - ((inner ℝ u x : ℝ) : EReal)) d =
      qAsymptoticFunction φ d - ((inner ℝ u d : ℝ) : EReal) :=
  qAsymptoticFunction_sub_linear hφ (innerSL ℝ u) d

end QAsymptoticTopological

/-! ### $\alpha$-Robust quasiconvexity and horizon-kernel coincidence -/

section RobustQuasiconvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- $\varphi : E \to \overline{\mathbb{R}}$ is *$\alpha$-robustly quasiconvex* if every linear tilt
$x \mapsto \varphi(x) + \langle u, x \rangle$ with $\|u\| < \alpha$ has convex sublevel sets. -/
def IsRobustlyQuasiconvex (α : ℝ) (φ : E → EReal) : Prop :=
  ∀ u ∈ Metric.ball (0 : E) α, ∀ r : ℝ,
    Convex ℝ (sublevelSet (fun x ↦ φ x + ((inner ℝ u x : ℝ) : EReal)) r)

/-- Definitional unfolding of `IsRobustlyQuasiconvex`. -/
theorem isRobustlyQuasiconvex_def (α : ℝ) (φ : E → EReal) :
    IsRobustlyQuasiconvex α φ =
      (∀ u ∈ Metric.ball (0 : E) α, ∀ r : ℝ,
        Convex ℝ (sublevelSet (fun x ↦ φ x + ((inner ℝ u x : ℝ) : EReal)) r)) := by rfl

/-- Logical equivalence unfolding `IsRobustlyQuasiconvex α φ`. -/
@[simp, grind =] theorem isRobustlyQuasiconvex_iff {α : ℝ} {φ : E → EReal} :
    IsRobustlyQuasiconvex α φ ↔
      ∀ u ∈ Metric.ball (0 : E) α, ∀ r : ℝ,
        Convex ℝ (sublevelSet (fun x ↦ φ x + ((inner ℝ u x : ℝ) : EReal)) r) := Iff.rfl

/-- Every potential with convex real epigraph is $\alpha$-robustly quasiconvex for all $\alpha$. -/
theorem IsRobustlyQuasiconvex.of_convex_epigraph {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (α : ℝ) :
    IsRobustlyQuasiconvex α φ := by
  refine isRobustlyQuasiconvex_iff.mpr fun u _ r ↦ convex_sublevelSet_of_convex_epigraph ?_ r
  rintro ⟨x, s₁⟩ hx ⟨y, s₂⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq, ereal_add_coe_le_coe_iff] at hx hy ⊢
  have hmem := hconv (x := (x, s₁ - inner ℝ u x)) (y := (y, s₂ - inner ℝ u y)) hx hy ha hb hab
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mem_ofPred_eq] at hmem
  rwa [show a * (s₁ - inner ℝ u x) + b * (s₂ - inner ℝ u y) =
      a * s₁ + b * s₂ - inner ℝ u (a • x + b • y) by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring] at hmem

/-- **Every local minimizer of a real-valued $\alpha$-robustly quasiconvex function ($\alpha > 0$)
is a global minimizer.** -/
theorem IsRobustlyQuasiconvex.isMinOn_univ_of_isLocalMin {α : ℝ} {f : E → ℝ}
    (hrob : IsRobustlyQuasiconvex α (fun x ↦ (f x : EReal))) (hα : 0 < α) {x₀ : E}
    (hloc : IsLocalMin f x₀) : IsMinOn f Set.univ x₀ := by
  intro y _; change f x₀ ≤ f y
  by_contra hlt; push Not at hlt
  have hd_pos : 0 < ‖y - x₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (ne_of_lt hlt) (congrArg f h))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  let γ : ℝ := min (α / 2) ((f x₀ - f y) / (2 * ‖y - x₀‖))
  have hγ_pos : 0 < γ :=
    lt_min (half_pos hα) (div_pos (sub_pos.mpr hlt) (mul_pos zero_lt_two hd_pos))
  let u : E := (γ / ‖y - x₀‖) • (y - x₀)
  have hu_ball : u ∈ Metric.ball (0 : E) α := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hγ_pos.le hd_pos.le), div_mul_cancel₀ γ hd_pos.ne']
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hα)
  let r₀ : ℝ := f x₀ + inner ℝ u x₀
  have hconv_sub := (isRobustlyQuasiconvex_iff.mp hrob) u hu_ball r₀
  have hx₀_mem : x₀ ∈ sublevelSet (fun z ↦ (f z : EReal) + ((inner ℝ u z : ℝ) : EReal)) r₀ := by
    simp [r₀, ← EReal.coe_add]
  have hu_self : inner ℝ u (y - x₀) = γ * ‖y - x₀‖ := by
    dsimp only [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hd_pos.ne']
  have hy_mem : y ∈ sublevelSet (fun z ↦ (f z : EReal) + ((inner ℝ u z : ℝ) : EReal)) r₀ := by
    rw [mem_sublevelSet_iff, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hdiff : inner ℝ u y - inner ℝ u x₀ = γ * ‖y - x₀‖ := by rw [← inner_sub_right, hu_self]
    have h1 : γ ≤ (f x₀ - f y) / (2 * ‖y - x₀‖) := min_le_right _ _
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hd_pos)).mp h1]
  let θ : ℝ := min (1 / 2 : ℝ) (δ / (2 * ‖y - x₀‖))
  have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos hδ (mul_pos zero_lt_two hd_pos))
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  have hz_mem := hconv_sub hx₀_mem hy_mem (by linarith) hθ_pos.le (sub_add_cancel 1 θ)
  rw [mem_sublevelSet_iff, ← EReal.coe_add, EReal.coe_le_coe_iff,
    show (1 - θ) • x₀ + θ • y = x₀ + θ • (y - x₀) by rw [sub_smul, one_smul, smul_sub]; abel]
    at hz_mem
  have hstep : inner ℝ u (x₀ + θ • (y - x₀)) = inner ℝ u x₀ + θ * γ * ‖y - x₀‖ := by
    rw [inner_add_right, real_inner_smul_right, hu_self, mul_assoc]
  have hf_strict : f (x₀ + θ • (y - x₀)) < f x₀ :=
    by linarith [hz_mem, hstep, mul_pos (mul_pos hθ_pos hγ_pos) hd_pos]
  have hdist : dist (x₀ + θ • (y - x₀)) x₀ < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ_pos.le]
    have hθ_δ : θ ≤ δ / (2 * ‖y - x₀‖) := min_le_right _ _
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hd_pos)).mp hθ_δ]
  exact not_le_of_gt hf_strict (hball hdist)

/-- **Horizon-kernel coincidence under $\alpha$-robust quasiconvexity.** For lower semicontinuous
$\alpha$-robustly quasiconvex $f : E \to \mathbb{R}$ ($\alpha > 0$) on a real inner-product space,
`qHorizonKernel (fun x ↦ (f x : EReal)) = horizonKernel (fun x ↦ (f x : EReal))`. -/
theorem qHorizonKernel_coe_eq_horizonKernel_of_isRobustlyQuasiconvex {α : ℝ} (hα : 0 < α)
    {f : E → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hrob : IsRobustlyQuasiconvex α (fun x ↦ (f x : EReal))) :
    qHorizonKernel (fun x ↦ (f x : EReal)) = horizonKernel (fun x ↦ (f x : EReal)) := by
  have hprop : IsProperPotential (fun x ↦ (f x : EReal)) :=
    ⟨fun x ↦ EReal.coe_ne_bot (f x), 0, EReal.coe_ne_top (f 0)⟩
  refine Subset.antisymm (qHorizonKernel_subset_horizonKernel hprop) fun d hd_kern ↦ ?_
  by_contra hd_not_q; rw [mem_qHorizonKernel_coe_iff] at hd_not_q; push Not at hd_not_q
  obtain ⟨x₀, t₀, ht₀, hlt⟩ := hd_not_q
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (by rintro rfl; simp at hlt)
  let σ : ℝ := (f (x₀ + t₀ • d) - f x₀) / t₀
  have hσ_pos : 0 < σ := div_pos (sub_pos.mpr hlt) ht₀
  have hσ_eq : f (x₀ + t₀ • d) - f x₀ = σ * t₀ := (div_mul_cancel₀ _ ht₀.ne').symm
  let γ : ℝ := min (σ / (2 * ‖d‖)) (α / 2)
  have hγ_pos : 0 < γ := lt_min (div_pos hσ_pos (mul_pos zero_lt_two hd_pos)) (half_pos hα)
  let v : E := -((γ / ‖d‖) • d)
  have hv_ball : v ∈ Metric.ball (0 : E) α := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hγ_pos.le hd_pos.le), div_mul_cancel₀ γ hd_pos.ne']
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hα)
  let ψ : E → ℝ := fun z ↦ f z + inner ℝ v z
  let β : ℝ := ψ x₀ + σ * t₀ / 4
  let L : Set E := {z : E | ψ z ≤ β}
  have hL_conv : Convex ℝ L :=
    (show L = sublevelSet (fun z ↦ (f z : EReal) + ((inner ℝ v z : ℝ) : EReal)) β by
      ext; simp [L, ψ, ← EReal.coe_add]) ▸ (isRobustlyQuasiconvex_iff.mp hrob) v hv_ball β
  have hL_cl : IsClosed L :=
    (hf_lsc.add (innerSL ℝ v).continuous.lowerSemicontinuous).isClosed_preimage β
  have hx₀_L : x₀ ∈ L := by change ψ x₀ ≤ ψ x₀ + σ * t₀ / 4; linarith [mul_pos hσ_pos ht₀]
  have hγd_le : γ * ‖d‖ ≤ σ / 2 := by
    have h1 : γ ≤ σ / (2 * ‖d‖) := min_le_left _ _
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hd_pos)).mp h1]
  have hz₁_not_L : x₀ + t₀ • d ∉ L := by
    change ¬ (ψ (x₀ + t₀ • d) ≤ β); rw [not_le]
    have hdiff : inner ℝ v (x₀ + t₀ • d) - inner ℝ v x₀ = -t₀ * (γ * ‖d‖) := by
      dsimp only [v]
      rw [inner_add_right, add_sub_cancel_left, real_inner_smul_right, inner_neg_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hd_pos.ne']
    have hmul : t₀ * (γ * ‖d‖) ≤ t₀ * (σ / 2) := mul_le_mul_of_nonneg_left hγd_le ht₀.le
    dsimp only [ψ, β]; linarith [mul_pos hσ_pos ht₀]
  obtain ⟨p, c, hp_lt, hc_lt⟩ := geometric_hahn_banach_closed_point hL_conv hL_cl hz₁_not_L
  have hpd_pos : 0 < p d := by
    have hz₁_c : c < p x₀ + t₀ * p d := by simpa [map_add, map_smul, smul_eq_mul] using hc_lt
    exact (mul_pos_iff_of_pos_left ht₀).mp (by linarith [hp_lt x₀ hx₀_L])
  have hpos_asymp : ((γ * ‖d‖ : ℝ) : EReal) ≤
      asymptoticFunction (fun x ↦ (f x : EReal)) d := by
    rw [asymptoticFunction_apply]
    refine le_sInf fun _ ⟨t, dSeq, ht_pos, ht, hd, hlim⟩ ↦ hlim ▸ ?_
    have hp_half : ∀ᶠ k in atTop, p d / 2 ≤ p (dSeq k) :=
      ((p.continuous.tendsto d).comp hd).eventually (Ici_mem_nhds (half_lt_self hpd_pos))
    have hev : ∀ᶠ k in atTop,
        ((β / t k + (γ / ‖d‖) * inner ℝ d (dSeq k) : ℝ) : EReal) ≤
          ((f (t k • dSeq k) : EReal) / (t k : EReal)) := by
      filter_upwards [hp_half, ht.eventually (eventually_ge_atTop (2 * (|c| + 1) / p d))]
        with k hpk htk
      have htk_pos : 0 < t k := ht_pos k
      have hc_pt : c < p (t k • dSeq k) := by
        rw [map_smul, smul_eq_mul]
        have h1 := mul_le_mul htk hpk (half_pos hpd_pos).le htk_pos.le
        have hsimp : 2 * (|c| + 1) / p d * (p d / 2) = |c| + 1 := by field_simp [hpd_pos.ne']
        linarith [le_abs_self c]
      have hnotL : β < ψ (t k • dSeq k) :=
        not_le.mp fun hmem ↦ not_lt_of_ge (hp_lt _ hmem).le hc_pt
      have hinner_v : inner ℝ v (t k • dSeq k) = -t k * ((γ / ‖d‖) * inner ℝ d (dSeq k)) := by
        dsimp only [v]; rw [real_inner_smul_right, inner_neg_left, real_inner_smul_left]; ring
      have hprod : (β / t k + γ / ‖d‖ * inner ℝ d (dSeq k)) * t k =
          β + t k * (γ / ‖d‖ * inner ℝ d (dSeq k)) := by field_simp [htk_pos.ne']
      dsimp only [ψ] at hnotL
      rw [← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ htk_pos]; linarith
    have hlim_lhs : Tendsto
        (fun k ↦ ((β / t k + (γ / ‖d‖) * inner ℝ d (dSeq k) : ℝ) : EReal)) atTop
        (𝓝 ((γ * ‖d‖ : ℝ) : EReal)) := by
      refine EReal.tendsto_coe.mpr ?_
      have h1 : Tendsto (fun k ↦ β * (t k)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_inv_atTop_zero.comp ht).const_mul β
      have h2 := ((innerSL ℝ d).continuous.tendsto d |>.comp hd).const_mul (γ / ‖d‖)
      have hdd : (γ / ‖d‖) * inner ℝ d d = γ * ‖d‖ := by
        rw [real_inner_self_eq_norm_sq]; field_simp [hd_pos.ne']
      rw [← hdd]; simpa [div_eq_mul_inv] using h1.add h2
    exact hlim_lhs.liminf_eq.symm.le.trans (liminf_le_liminf hev)
  exact not_le_of_gt (lt_of_lt_of_le (EReal.coe_pos.mpr (mul_pos hγ_pos hd_pos)) hpos_asymp)
    (mem_horizonKernel_iff.mp hd_kern)

end RobustQuasiconvexity

/-! ### Separating witnesses on $\mathbb{R}$ via $x \mapsto \sqrt{|x|}$ -/

section SqrtAbsWitness

/-- The function $x \mapsto \sqrt{\lvert x \rvert}$ is quasiconvex on $\mathbb{R}$. -/
theorem quasiconvexOn_sqrt_abs : QuasiconvexOn ℝ Set.univ (fun x : ℝ ↦ Real.sqrt |x|) := by
  rw [quasiconvexOn_iff_le_max]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have habs : |a * x + b * y| ≤ max |x| |y| := calc
    |a * x + b * y| ≤ a * |x| + b * |y| := by
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)
    _ ≤ a * max |x| |y| + b * max |x| |y| := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max |x| |y| := by linear_combination max |x| |y| * hab
  rw [smul_eq_mul, smul_eq_mul]
  refine (Real.sqrt_le_sqrt habs).trans ?_
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h, max_eq_right (Real.sqrt_le_sqrt h)]
  · rw [max_eq_left h, max_eq_left (Real.sqrt_le_sqrt h)]

/-- The function $x \mapsto \sqrt{\lvert x \rvert}$ is not convex on $\mathbb{R}$. -/
theorem not_convexOn_sqrt_abs : ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.sqrt |x|) := by
  intro hconv
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, abs_zero, Real.sqrt_zero, abs_one,
    Real.sqrt_one] at hmid
  have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsq : Real.sqrt |(1 / 2 : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [abs_of_nonneg hpos] at hmid ⊢; nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
  rw [abs_of_nonneg hpos, Real.sq_sqrt hpos] at hsq; norm_num at hsq

/-- The global minimizer set of $x \mapsto \sqrt{\lvert x \rvert}$ on $\mathbb{R}$ is `{0}`. -/
theorem setOf_isMinOn_sqrt_abs :
    {x : ℝ | IsMinOn (fun z : ℝ ↦ Real.sqrt |z|) Set.univ x} = {0} := by
  ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun hmin ↦ by simpa using hmin (mem_univ (0 : ℝ)),
    fun h ↦ h ▸ fun _ _ ↦ by simp [Real.sqrt_nonneg]⟩

/-- The Auslender–Teboulle asymptotic function of $x \mapsto \sqrt{\lvert x \rvert}$ vanishes
identically on $\mathbb{R}$. -/
theorem asymptoticFunction_sqrt_abs (d : ℝ) :
    asymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) d = 0 := by
  refine le_antisymm ?_ ?_
  · have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
      (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine (asymptoticFunction_le_liminf _ ht tendsto_const_nhds).trans ?_
    have hterm (k : ℕ) :
        ((Real.sqrt |(((k : ℝ) + 1) ^ 2) • d| : EReal) / ((((k : ℝ) + 1) ^ 2 : ℝ) : EReal)) =
          ((Real.sqrt |d| * ((k : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [smul_eq_mul, abs_mul, abs_of_pos (sq_pos_of_pos hk),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le, ← EReal.coe_div]
      congr 1; field_simp [hk.ne']
    simp_rw [hterm]
    have hlim : Tendsto (fun k : ℕ ↦ Real.sqrt |d| * ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (Real.sqrt |d|)
    exact (EReal.tendsto_coe.mpr hlim).liminf_eq.le
  · rw [asymptoticFunction_apply]; refine le_sInf fun _ ⟨t, _, ht_pos, _, _, h⟩ ↦ h ▸ ?_
    refine le_liminf_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [← EReal.coe_div, EReal.coe_nonneg]; exact div_nonneg (Real.sqrt_nonneg _) (ht_pos k).le

/-- The horizon kernel of $x \mapsto \sqrt{\lvert x \rvert}$ is all of $\mathbb{R}$. -/
theorem horizonKernel_sqrt_abs :
    horizonKernel (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) = Set.univ := by
  ext d; simp [asymptoticFunction_sqrt_abs]

/-- For every nonzero direction `d ≠ 0`, the $q$-asymptotic function of
$x \mapsto \sqrt{\lvert x \rvert}$ equals `⊤`. -/
theorem qAsymptoticFunction_sqrt_abs_of_ne_zero {d : ℝ} (hd : d ≠ 0) :
    qAsymptoticFunction (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) d = ⊤ := by
  rw [eq_top_iff]; refine le_of_forall_lt fun z hz ↦ ?_
  let sec (x : ℝ) (t : {t : ℝ // 0 < t}) : EReal :=
    (((Real.sqrt |x + t.1 • d| - Real.sqrt |x|) / t.1 : ℝ) : EReal)
  induction z with
  | bot =>
    rw [qAsymptoticFunction_coe]
    exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂ (f := sec) (0 : ℝ) ⟨1, zero_lt_one⟩)
  | coe M =>
    rw [qAsymptoticFunction_coe]
    let B : ℝ := max (M + 1) 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    have hd_pos : 0 < |d| := abs_pos.mpr hd
    let t₀ : ℝ := |d| / B ^ 2
    have ht₀ : 0 < t₀ := div_pos hd_pos (sq_pos_of_pos hB)
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := sec) (0 : ℝ) ⟨t₀, ht₀⟩)
    dsimp only [sec]
    rw [EReal.coe_lt_coe_iff, zero_add, abs_zero, Real.sqrt_zero, sub_zero, smul_eq_mul, abs_mul,
      abs_of_pos ht₀, show t₀ * |d| = (|d| / B) ^ 2 by dsimp only [t₀]; field_simp [hB.ne'],
      Real.sqrt_sq (div_nonneg hd_pos.le hB.le),
      show (|d| / B) / t₀ = B by dsimp only [t₀]; field_simp [hd_pos.ne', hB.ne']]
    exact lt_of_lt_of_le (lt_add_one M) (le_max_left _ 1)
  | top => exact False.elim (lt_irrefl ⊤ hz)

/-- The $q$-horizon kernel of $x \mapsto \sqrt{\lvert x \rvert}$ equals `{0}`. -/
theorem qHorizonKernel_sqrt_abs :
    qHorizonKernel (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) = {0} := by
  ext d; simp only [mem_qHorizonKernel_iff, mem_singleton_iff]
  by_cases hd : d = 0
  · subst hd; exact ⟨fun _ ↦ rfl, fun _ ↦ zero_mem_qHorizonKernel _⟩
  · simp [hd, qAsymptoticFunction_sqrt_abs_of_ne_zero hd]

/-- For every $\alpha > 0$, $x \mapsto \sqrt{\lvert x \rvert}$ is not $\alpha$-robustly
quasiconvex. -/
theorem not_isRobustlyQuasiconvex_sqrt_abs {α : ℝ} (hα : 0 < α) :
    ¬ IsRobustlyQuasiconvex α (fun x : ℝ ↦ (Real.sqrt |x| : EReal)) := by
  intro hrob
  have hlsc : LowerSemicontinuous (fun x : ℝ ↦ Real.sqrt |x|) :=
    (Real.continuous_sqrt.comp continuous_abs).lowerSemicontinuous
  have heq := qHorizonKernel_coe_eq_horizonKernel_of_isRobustlyQuasiconvex hα hlsc hrob
  rw [qHorizonKernel_sqrt_abs, horizonKernel_sqrt_abs] at heq
  exact one_ne_zero (mem_singleton_iff.mp (heq.symm ▸ mem_univ (1 : ℝ)))

end SqrtAbsWitness

end VariationalAnalysis
