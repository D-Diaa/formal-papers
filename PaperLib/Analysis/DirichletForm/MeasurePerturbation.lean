/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.AlgebraProperty
public import PaperLib.Analysis.DirichletForm.Domination
public import PaperLib.Analysis.DirichletForm.QuasiContinuous

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.UrysohnsLemma

/-!
# Measure Perturbations of Regular Dirichlet Forms

Pre-form $Q^c_{O,\mu}$ on $D(Q) \cap C_c(O)$, admissibility (`ChargesNoPolarSets`,
`IsAdmissiblePair`), quadratic-form closability (`IsClosableForm`), and the explicit closed
Markov form `measurePerturbClosedForm` ($Q_{O,\mu}$) on the Hilbert space $L^2(X, m)$
(`[Sto92, Thm 1.2]`, `[SV96, Prop 1.1]`), together with reusable regular-cutoff and
quasi-continuity tools (`exists_cc_cutoff_between`, `IsPolar.union`, `IsQuasiContinuous.comp₂`).

## Main declarations

* `Analysis.DirichletForm.toLpOfCc_injective`,
  `Analysis.DirichletForm.toLpOfCc_compLeft_mem_domain`,
  `Analysis.DirichletForm.exists_cc_cutoff_between`: injectivity of `toLpOfCc m` under
  `[m.IsOpenPosMeasure]`, normal-contraction stability on `C_c(X, ℝ)`, and existence of
  `D(Q) ∩ C_c(X)` cutoffs between compact and open sets.
* `Analysis.DirichletForm.IsPolar.union`, `Analysis.DirichletForm.IsQuasiContinuous.comp`,
  `Analysis.DirichletForm.IsQuasiContinuous.comp₂`, `Analysis.DirichletForm.IsQuasiContinuous.add`,
  `Analysis.DirichletForm.IsQuasiContinuous.smul`: closure properties of polarity and
  quasi-continuity.
* `Analysis.DirichletForm.prePerturbDomain`, `Analysis.DirichletForm.prePerturbForm`: the pre-form
  $Q^c_{O,\mu}$ on $D(Q) \cap C_c(O)$.
* `Analysis.DirichletForm.ChargesNoPolarSets`, `Analysis.DirichletForm.IsAdmissiblePair`,
  `Analysis.DirichletForm.IsClosableForm`: admissibility and quadratic-form closability.
* `Analysis.DirichletForm.measurePerturbDomain`, `Analysis.DirichletForm.measurePerturbClosedForm`,
  `Analysis.DirichletForm.prePerturbForm_eq_measurePerturbClosedForm`,
  `Analysis.DirichletForm.measurePerturbClosedForm_normal_contraction`: the explicit closed Markov
  extension $Q_{O,\mu}$ and its normal-contraction stability.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open TopologicalSpace (Opens)
open scoped CompactlySupported ENNReal InnerProductSpace ZeroAtInfty

namespace Analysis

namespace DirichletForm

/-! ### Section 1: Compactly Supported Cutoffs, Polarity, and Quasi-Continuity -/

section CutoffsAndQuasiContinuity

/-- When `m` assigns positive measure to nonempty open sets, the embedding `toLpOfCc m` of
`C_c(X, ℝ)` into `Lp ℝ 2 m` is injective. -/
theorem toLpOfCc_injective {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] :
    Function.Injective (toLpOfCc m) := fun f g hfg ↦
  CompactlySupportedContinuousMap.ext (congrFun ((f.continuous.ae_eq_iff_eq (μ := m)
    g.continuous).mp ((toLpOfCc_coeFn m f).symm.trans ((Lp.ext_iff.mp hfg).trans
      (toLpOfCc_coeFn m g)))))

private lemma lp_norm_sq_eq_integral' {X : Type*} [MeasurableSpace X] {m : Measure X}
    (w : Lp ℝ 2 m) : ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq])

private lemma isCompact_preimage_opens {X : Type*} [TopologicalSpace X]
    {O : Opens X} {K : Set X} (hK : IsCompact K) (hKO : K ⊆ (O : Set X)) :
    IsCompact (Subtype.val ⁻¹' K : Set O) := by
  have heq : (Subtype.val : O → X) '' (Subtype.val ⁻¹' K) = K :=
    Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hKO hx⟩, rfl⟩
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (heq.symm ▸ hK)

private lemma tsupport_compLeft_subset {X : Type*} [TopologicalSpace X] (φ : C_c(X, ℝ))
    {T : C(ℝ, ℝ)} (hT0 : T 0 = 0) :
    tsupport ((φ.compLeft T : C_c(X, ℝ)) : X → ℝ) ⊆ tsupport (φ : X → ℝ) :=
  closure_minimal (fun _ hx ↦ subset_tsupport _ fun h0 ↦ hx
    (by rw [CompactlySupportedContinuousMap.compLeft_apply hT0, h0, hT0])) isClosed_closure

/-- Normal-contraction stability in `D(Q) ∩ C_c(X, ℝ)` via `compLeft`. -/
theorem toLpOfCc_compLeft_mem_domain {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {m : Measure X} [IsFiniteMeasureOnCompacts m] (Q : DirichletForm m)
    {φ : C_c(X, ℝ)} (hφ : toLpOfCc m φ ∈ Q.domain) {T : C(ℝ, ℝ)} (hT0 : T 0 = 0)
    (hTlip : ∀ x y : ℝ, |T x - T y| ≤ |x - y|) :
    ∃ hmem : toLpOfCc m (φ.compLeft T) ∈ Q.domain,
      Q.form ⟨toLpOfCc m (φ.compLeft T), hmem⟩ ⟨toLpOfCc m (φ.compLeft T), hmem⟩ ≤
        Q.form ⟨toLpOfCc m φ, hφ⟩ ⟨toLpOfCc m φ, hφ⟩ :=
  Q.normal_contraction_mem_domain ⟨toLpOfCc m φ, hφ⟩ hT0 hTlip <| by
    filter_upwards [toLpOfCc_coeFn m (φ.compLeft T), toLpOfCc_coeFn m φ] with x h1 h2
    rw [h1, CompactlySupportedContinuousMap.compLeft_apply hT0, h2]

/-- Urysohn cutoff inside `D(Q) ∩ C_c(X, ℝ)` for a regular Dirichlet form `Q`: given compact
`K ⊆ U` with `U` open, there exists `ψ ∈ D(Q) ∩ C_c(X, ℝ)` taking values in `[0, 1]`, equal to `1`
on `K`, and with topological support contained in `U`. -/
theorem exists_cc_cutoff_between {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {m : Measure X} [m.IsOpenPosMeasure] [m.Regular]
    (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q) {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ψ : C_c(X, ℝ), toLpOfCc m ψ ∈ Q.domain ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn ψ 1 K ∧ tsupport (ψ : X → ℝ) ⊆ U := by
  obtain ⟨L, hL_comp, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨φ₀, hφ₀K, hφ₀_comp, hφ₀L, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_interior hKL
  let φ : C_c(X, ℝ) := ⟨φ₀, hφ₀_comp⟩; let η : ℝ := 1 / 16
  obtain ⟨g, hgD, hg_sup⟩ :=
    (isRegularDirichletForm_iff_forall_lt.mp hreg).1 φ (by norm_num : 0 < η)
  obtain ⟨ψ₀, hψ₀K, hψ₀_comp, -, hψ₀_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen g.hasCompactSupport isOpen_univ
      (subset_univ _)
  let ψ : C_c(X, ℝ) := ⟨ψ₀, hψ₀_comp⟩
  obtain ⟨θ, hθD, hθ_sup⟩ :=
    (isRegularDirichletForm_iff_forall_lt.mp hreg).1 ψ (by norm_num : 0 < η)
  let θ_pos : C_c(X, ℝ) := θ ⊔ 0; let h : C_c(X, ℝ) := (g - (2 * η : ℝ) • θ_pos) ⊔ 0
  have hhD : toLpOfCc m h ∈ Q.domain := Q.isSublattice_ccSubmodule.posPart_mem
    (Q.ccSubmodule.sub_mem hgD
      (Q.ccSubmodule.smul_mem _ (Q.isSublattice_ccSubmodule.posPart_mem hθD)))
  have hθ_lt (x : X) : |θ x - ψ₀ x| < η :=
    (CompactlySupportedContinuousMap.abs_apply_le_supNorm (θ - ψ) x).trans_lt hθ_sup
  have hg_lt (x : X) : |g x - φ₀ x| < η :=
    (CompactlySupportedContinuousMap.abs_apply_le_supNorm (g - φ) x).trans_lt hg_sup
  have hh_zero (x : X) (hxL : x ∉ interior L) : h x = 0 := by
    have hφx : φ₀ x = 0 := Function.notMem_support.mp fun hs ↦ hxL (hφ₀L (subset_tsupport _ hs))
    have hgx_lt : g x < η := (abs_lt.mp (by simpa [hφx] using hg_lt x)).2
    refine max_eq_right ?_; change g x - 2 * η * θ_pos x ≤ 0
    by_cases hxKg : x ∈ tsupport (g : X → ℝ)
    · have hlt := hθ_lt x; rw [hψ₀K hxKg, Pi.one_apply] at hlt
      have hθ1 : 1 - η ≤ θ_pos x := le_trans (by linarith [(abs_lt.mp hlt).1]) (le_max_left _ _)
      dsimp only [η] at hgx_lt hθ1 ⊢; linarith
    · rw [image_eq_zero_of_notMem_tsupport hxKg, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num [η]) (le_max_right _ _))
  let out : C_c(X, ℝ) := ((4 / 3 : ℝ) • h).compLeft ⟨unitCutoff, continuous_unitCutoff⟩
  obtain ⟨hout_dom, _⟩ := toLpOfCc_compLeft_mem_domain Q (T := ⟨unitCutoff, continuous_unitCutoff⟩)
    (Q.ccSubmodule.smul_mem (4 / 3 : ℝ) hhD) unitCutoff_zero abs_unitCutoff_sub_le
  refine ⟨out, hout_dom, fun x ↦ ?_, fun x hxK ↦ ?_, ?_⟩
  · rw [CompactlySupportedContinuousMap.compLeft_apply unitCutoff_zero]; exact unitCutoff_mem_Icc _
  · have hlt := hg_lt x; rw [hφ₀K hxK, Pi.one_apply] at hlt
    have hgx_lb : 1 - η ≤ g x := by linarith [(abs_lt.mp hlt).1]
    have hθ_ub : θ_pos x ≤ 1 + η :=
      max_le (by linarith [(abs_lt.mp (hθ_lt x)).2, (hψ₀_Icc x).2]) (by norm_num [η])
    have hh_ge : (3 / 4 : ℝ) ≤ h x :=
      (by dsimp only [η] at hgx_lb hθ_ub ⊢; linarith : 3 / 4 ≤ g x - 2 * η * θ_pos x).trans
        (le_max_left _ _)
    rw [CompactlySupportedContinuousMap.compLeft_apply unitCutoff_zero, Pi.one_apply]
    exact unitCutoff_of_one_le (by change (1 : ℝ) ≤ 4 / 3 * h x; linarith)
  · refine (closure_minimal (fun x hx ↦ ?_) hL_comp.isClosed).trans hLU
    by_contra hxL; apply hx; rw [CompactlySupportedContinuousMap.compLeft_apply unitCutoff_zero]
    change unitCutoff ((4 / 3 : ℝ) * h x) = 0
    rw [hh_zero x fun hxi ↦ hxL (interior_subset hxi), mul_zero, unitCutoff_zero]

private lemma integrable_mul_of_tsupport_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {O : Opens X} (μ : Measure O)
    [IsFiniteMeasureOnCompacts μ] {φ₁ : C_c(X, ℝ)} (hφ₁ : tsupport (φ₁ : X → ℝ) ⊆ (O : Set X))
    (φ₂ : C_c(X, ℝ)) : Integrable (fun x : O ↦ φ₁ x.1 * φ₂ x.1) μ := by
  have hK_comp := isCompact_preimage_opens φ₁.hasCompactSupport hφ₁
  refine ((φ₁.continuous.comp continuous_subtype_val).mul
    (φ₂.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
    (hK_comp.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_)
      hK_comp.isClosed))
  rw [Function.mem_support, Pi.mul_apply, Function.comp_apply, Function.comp_apply] at hx
  exact subset_tsupport _ (left_ne_zero_of_mul hx)

section PolarAndQuasi

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {m : Measure X}

/-- Finite union of `Q`-polar sets is `Q`-polar. -/
theorem IsPolar.union {Q : DirichletForm m} {A B : Set X}
    (hA : IsPolar Q A) (hB : IsPolar Q B) : IsPolar Q (A ∪ B) := by
  rw [isPolar_iff] at hA hB ⊢; refine le_antisymm ?_ bot_le
  have hsub : A ∪ B ⊆ ⋃ n : ℕ, if n = 0 then A else B := fun x hx ↦
    hx.elim (fun h ↦ mem_iUnion.mpr ⟨0, by simpa using h⟩)
      (fun h ↦ mem_iUnion.mpr ⟨1, by simpa using h⟩)
  refine (cap_mono Q hsub).trans ((cap_iUnion_le Q _).trans ?_)
  have hzero (n : ℕ) : cap Q (if n = 0 then A else B) = 0 := by cases n <;> simp [hA, hB]
  simp [hzero]

/-- Composition of a `Q`-quasi-continuous function with a continuous function is
`Q`-quasi-continuous. -/
theorem IsQuasiContinuous.comp {Q : DirichletForm m} {f : X → ℝ}
    (hf : IsQuasiContinuous Q f) {T : ℝ → ℝ} (hT : Continuous T) :
    IsQuasiContinuous Q (fun x ↦ T (f x)) :=
  ⟨hT.measurable.comp hf.1, fun ε hε ↦ let ⟨O, hO, hcap, hfO⟩ := hf.2 ε hε
    ⟨O, hO, hcap, hT.comp_continuousOn hfO⟩⟩

/-- Composition of a continuous binary operation with two `Q`-quasi-continuous functions is
`Q`-quasi-continuous. -/
theorem IsQuasiContinuous.comp₂ {Q : DirichletForm m} {op : ℝ → ℝ → ℝ}
    (hop : Continuous (fun p : ℝ × ℝ ↦ op p.1 p.2)) {f g : X → ℝ}
    (hf : IsQuasiContinuous Q f) (hg : IsQuasiContinuous Q g) :
    IsQuasiContinuous Q (fun x ↦ op (f x) (g x)) := by
  refine ⟨hop.measurable.comp (hf.1.prodMk hg.1), fun ε hε ↦ ?_⟩
  let δ : ℝ := (min ε 1).toReal
  have hmin : min ε 1 < ⊤ := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ : 0 < δ := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hmin.ne
  obtain ⟨O₁, hO₁, hcap₁, hfO₁⟩ := hf.2 _ (ENNReal.ofReal_pos.mpr (half_pos hδ))
  obtain ⟨O₂, hO₂, hcap₂, hgO₂⟩ := hg.2 _ (ENNReal.ofReal_pos.mpr (half_pos hδ))
  refine ⟨O₁ ∪ O₂, hO₁.union hO₂, ?_, hop.comp_continuousOn
    ((hfO₁.mono (compl_subset_compl.mpr subset_union_left)).prodMk
      (hgO₂.mono (compl_subset_compl.mpr subset_union_right)))⟩
  rw [cap_eq_openCap Q (hO₁.union hO₂)]
  refine (le_self_add.trans (openCap_union_add_inter_le Q O₁ O₂)).trans_lt ?_
  rw [← cap_eq_openCap Q hO₁, ← cap_eq_openCap Q hO₂]
  refine (ENNReal.add_lt_add hcap₁ hcap₂).trans_le ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    ENNReal.ofReal_toReal hmin.ne]
  exact min_le_left _ _

/-- Pointwise sum of two `Q`-quasi-continuous functions is `Q`-quasi-continuous. -/
theorem IsQuasiContinuous.add {Q : DirichletForm m} {f g : X → ℝ}
    (hf : IsQuasiContinuous Q f) (hg : IsQuasiContinuous Q g) :
    IsQuasiContinuous Q (fun x ↦ f x + g x) := IsQuasiContinuous.comp₂ continuous_add hf hg

/-- Pointwise scalar multiple of a `Q`-quasi-continuous function is `Q`-quasi-continuous. -/
theorem IsQuasiContinuous.smul {Q : DirichletForm m} (c : ℝ) {f : X → ℝ}
    (hf : IsQuasiContinuous Q f) : IsQuasiContinuous Q (fun x ↦ c * f x) :=
  hf.comp (continuous_const.mul continuous_id)

end PolarAndQuasi

end CutoffsAndQuasiContinuity

/-! ### Section 2: Pre-Form $Q^c_{O, \mu}$ on $D(Q) \cap C_c(O)$ -/

section PreForm

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {m : Measure X} [IsFiniteMeasureOnCompacts m]

/-- Pre-domain `D(Q) ∩ C_c(O)` embedded into `Lp ℝ 2 m`: functions `u ∈ Q.domain` represented by
some `φ : C_c(X, ℝ)` with `tsupport (φ : X → ℝ) ⊆ (O : Set X)`. -/
@[expose] def prePerturbDomain (Q : DirichletForm m) (O : Opens X) : Submodule ℝ (Lp ℝ 2 m) where
  carrier := {u : Lp ℝ 2 m | ∃ φ : C_c(X, ℝ), toLpOfCc m φ ∈ Q.domain ∧
    tsupport (φ : X → ℝ) ⊆ (O : Set X) ∧ toLpOfCc m φ = u}
  zero_mem' := ⟨0, Q.domain.zero_mem, by
    simpa only [CompactlySupportedContinuousMap.coe_zero, tsupport_zero] using Set.empty_subset _,
    toLpOfCc_zero m⟩
  add_mem' := by
    rintro _ _ ⟨φ, hφD, hφO, rfl⟩ ⟨ψ, hψD, hψO, rfl⟩
    refine ⟨φ + ψ, ?_, ?_, toLpOfCc_add m φ ψ⟩
    · rw [toLpOfCc_add]; exact Q.domain.add_mem hφD hψD
    · refine ((closure_mono (Function.support_add (φ : X → ℝ) (ψ : X → ℝ))).trans_eq
        closure_union).trans (Set.union_subset hφO hψO)
  smul_mem' := by
    rintro c _ ⟨φ, hφD, hφO, rfl⟩
    refine ⟨c • φ, ?_, ?_, toLpOfCc_smul m c φ⟩
    · rw [toLpOfCc_smul]; exact Q.domain.smul_mem c hφD
    · refine (closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦
        (Function.mem_support.mp hx) ?_) isClosed_closure).trans hφO
      change c * φ x = 0; rw [h0, mul_zero]

@[simp, grind =]
lemma mem_prePerturbDomain_iff {Q : DirichletForm m} {O : Opens X} {u : Lp ℝ 2 m} :
    u ∈ prePerturbDomain Q O ↔ ∃ φ : C_c(X, ℝ), toLpOfCc m φ ∈ Q.domain ∧
      tsupport (φ : X → ℝ) ⊆ (O : Set X) ∧ toLpOfCc m φ = u := Iff.rfl

theorem toLpOfCc_mem_prePerturbDomain_iff [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (O : Opens X) {φ : C_c(X, ℝ)} :
    toLpOfCc m φ ∈ prePerturbDomain Q O ↔
      toLpOfCc m φ ∈ Q.domain ∧ tsupport (φ : X → ℝ) ⊆ (O : Set X) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨φ, h1, h2, rfl⟩⟩
  rintro ⟨ψ, hψD, hψO, hEq⟩
  rcases toLpOfCc_injective m hEq with rfl
  exact ⟨hψD, hψO⟩

private noncomputable def prePerturbCc {Q : DirichletForm m} {O : Opens X}
    (u : prePerturbDomain Q O) : C_c(X, ℝ) :=
  Classical.choose u.2

private lemma prePerturbCc_spec {Q : DirichletForm m} {O : Opens X}
    (u : prePerturbDomain Q O) :
    toLpOfCc m (prePerturbCc u) ∈ Q.domain ∧
      tsupport (prePerturbCc u : X → ℝ) ⊆ (O : Set X) ∧ toLpOfCc m (prePerturbCc u) = u.1 :=
  Classical.choose_spec u.2

private lemma prePerturbCc_mem_domain {Q : DirichletForm m} {O : Opens X}
    (u : prePerturbDomain Q O) : (u : Lp ℝ 2 m) ∈ Q.domain := by
  rw [← (prePerturbCc_spec u).2.2]; exact (prePerturbCc_spec u).1

private lemma prePerturbCc_tsupport {Q : DirichletForm m} {O : Opens X}
    (u : prePerturbDomain Q O) : tsupport (prePerturbCc u : X → ℝ) ⊆ (O : Set X) :=
  (prePerturbCc_spec u).2.1

private lemma prePerturbCc_eq_of_toLpOfCc [m.IsOpenPosMeasure] {Q : DirichletForm m}
    {O : Opens X} (u : prePerturbDomain Q O) {φ : C_c(X, ℝ)} (hφ : toLpOfCc m φ = u.1) :
    prePerturbCc u = φ :=
  toLpOfCc_injective m ((prePerturbCc_spec u).2.2.trans hφ.symm)

private lemma prePerturbCc_add [m.IsOpenPosMeasure] {Q : DirichletForm m} {O : Opens X}
    (u v : prePerturbDomain Q O) :
    prePerturbCc (u + v) = prePerturbCc u + prePerturbCc v :=
  toLpOfCc_injective m <| by
    rw [toLpOfCc_add, (prePerturbCc_spec u).2.2, (prePerturbCc_spec v).2.2,
      (prePerturbCc_spec (u + v)).2.2]; rfl

private lemma prePerturbCc_smul [m.IsOpenPosMeasure] {Q : DirichletForm m} {O : Opens X}
    (c : ℝ) (u : prePerturbDomain Q O) : prePerturbCc (c • u) = c • prePerturbCc u :=
  toLpOfCc_injective m <| by
    rw [toLpOfCc_smul, (prePerturbCc_spec u).2.2, (prePerturbCc_spec (c • u)).2.2]; rfl

/-- The pre-form `Q^c_{O, μ}` on `prePerturbDomain Q O = D(Q) ∩ C_c(O)`:
`Q^c_{O, μ}(u, v) = Q(u, v) + ∫_O φ_u φ_v dμ`. -/
def prePerturbForm [T2Space X] [m.IsOpenPosMeasure] (Q : DirichletForm m) (O : Opens X)
    (μ : Measure O) [IsFiniteMeasureOnCompacts μ] :
    prePerturbDomain Q O →ₗ[ℝ] prePerturbDomain Q O →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ Q.form ⟨u.1, prePerturbCc_mem_domain u⟩ ⟨v.1, prePerturbCc_mem_domain v⟩ +
      ∫ x : O, prePerturbCc u x.1 * prePerturbCc v x.1 ∂μ)
    (fun u₁ u₂ v ↦ by
      have hQ : Q.form ⟨(u₁ + u₂).1, prePerturbCc_mem_domain (u₁ + u₂)⟩
          ⟨v.1, prePerturbCc_mem_domain v⟩ =
          Q.form ⟨u₁.1, prePerturbCc_mem_domain u₁⟩ ⟨v.1, prePerturbCc_mem_domain v⟩ +
            Q.form ⟨u₂.1, prePerturbCc_mem_domain u₂⟩ ⟨v.1, prePerturbCc_mem_domain v⟩ := by
        change Q.form (⟨u₁.1, prePerturbCc_mem_domain u₁⟩ + ⟨u₂.1, prePerturbCc_mem_domain u₂⟩)
          ⟨v.1, prePerturbCc_mem_domain v⟩ = _
        rw [map_add, LinearMap.add_apply]
      have h1 := integrable_mul_of_tsupport_subset μ (prePerturbCc_tsupport u₁) (prePerturbCc v)
      have h2 := integrable_mul_of_tsupport_subset μ (prePerturbCc_tsupport u₂) (prePerturbCc v)
      have hi : ∫ x : O, prePerturbCc (u₁ + u₂) x.1 * prePerturbCc v x.1 ∂μ =
          (∫ x : O, prePerturbCc u₁ x.1 * prePerturbCc v x.1 ∂μ) +
            (∫ x : O, prePerturbCc u₂ x.1 * prePerturbCc v x.1 ∂μ) := by
        rw [← integral_add h1 h2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [prePerturbCc_add, CompactlySupportedContinuousMap.coe_add, Pi.add_apply, add_mul]
      rw [hQ, hi]; ring)
    (fun c u v ↦ by
      have hQ : Q.form ⟨(c • u).1, prePerturbCc_mem_domain (c • u)⟩
          ⟨v.1, prePerturbCc_mem_domain v⟩ =
          c * Q.form ⟨u.1, prePerturbCc_mem_domain u⟩ ⟨v.1, prePerturbCc_mem_domain v⟩ := by
        change Q.form (c • ⟨u.1, prePerturbCc_mem_domain u⟩) ⟨v.1, prePerturbCc_mem_domain v⟩ = _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hi : ∫ x : O, prePerturbCc (c • u) x.1 * prePerturbCc v x.1 ∂μ =
          c * ∫ x : O, prePerturbCc u x.1 * prePerturbCc v x.1 ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [prePerturbCc_smul, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, mul_assoc]
      rw [hQ, hi]; ring)
    (fun u v₁ v₂ ↦ by
      have hQ : Q.form ⟨u.1, prePerturbCc_mem_domain u⟩
          ⟨(v₁ + v₂).1, prePerturbCc_mem_domain (v₁ + v₂)⟩ =
          Q.form ⟨u.1, prePerturbCc_mem_domain u⟩ ⟨v₁.1, prePerturbCc_mem_domain v₁⟩ +
            Q.form ⟨u.1, prePerturbCc_mem_domain u⟩ ⟨v₂.1, prePerturbCc_mem_domain v₂⟩ := by
        change Q.form ⟨u.1, prePerturbCc_mem_domain u⟩
          (⟨v₁.1, prePerturbCc_mem_domain v₁⟩ + ⟨v₂.1, prePerturbCc_mem_domain v₂⟩) = _
        rw [map_add]
      have h1 := integrable_mul_of_tsupport_subset μ (prePerturbCc_tsupport u) (prePerturbCc v₁)
      have h2 := integrable_mul_of_tsupport_subset μ (prePerturbCc_tsupport u) (prePerturbCc v₂)
      have hi : ∫ x : O, prePerturbCc u x.1 * prePerturbCc (v₁ + v₂) x.1 ∂μ =
          (∫ x : O, prePerturbCc u x.1 * prePerturbCc v₁ x.1 ∂μ) +
            (∫ x : O, prePerturbCc u x.1 * prePerturbCc v₂ x.1 ∂μ) := by
        rw [← integral_add h1 h2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [prePerturbCc_add, CompactlySupportedContinuousMap.coe_add, Pi.add_apply, mul_add]
      rw [hQ, hi]; ring)
    (fun c u v ↦ by
      have hQ : Q.form ⟨u.1, prePerturbCc_mem_domain u⟩
          ⟨(c • v).1, prePerturbCc_mem_domain (c • v)⟩ =
          c * Q.form ⟨u.1, prePerturbCc_mem_domain u⟩ ⟨v.1, prePerturbCc_mem_domain v⟩ := by
        change Q.form ⟨u.1, prePerturbCc_mem_domain u⟩ (c • ⟨v.1, prePerturbCc_mem_domain v⟩) = _
        rw [map_smul, smul_eq_mul]
      have hi : ∫ x : O, prePerturbCc u x.1 * prePerturbCc (c • v) x.1 ∂μ =
          c * ∫ x : O, prePerturbCc u x.1 * prePerturbCc v x.1 ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [prePerturbCc_smul, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        ring
      rw [hQ, hi]; ring)

lemma prePerturbForm_def [T2Space X] [m.IsOpenPosMeasure] (Q : DirichletForm m) (O : Opens X)
    (μ : Measure O) [IsFiniteMeasureOnCompacts μ] {u v : prePerturbDomain Q O}
    {φ ψ : C_c(X, ℝ)} (hu : toLpOfCc m φ = u.1) (hv : toLpOfCc m ψ = v.1)
    (hφ : toLpOfCc m φ ∈ Q.domain) (hψ : toLpOfCc m ψ ∈ Q.domain) :
    prePerturbForm Q O μ u v =
      Q.form ⟨toLpOfCc m φ, hφ⟩ ⟨toLpOfCc m ψ, hψ⟩ + ∫ x : O, φ x.1 * ψ x.1 ∂μ := by
  have hc1 : prePerturbCc u = φ := prePerturbCc_eq_of_toLpOfCc u hu
  have hc2 : prePerturbCc v = ψ := prePerturbCc_eq_of_toLpOfCc v hv
  have hdom1 : (⟨u.1, prePerturbCc_mem_domain u⟩ : Q.domain) = ⟨toLpOfCc m φ, hφ⟩ :=
    Subtype.ext hu.symm
  have hdom2 : (⟨v.1, prePerturbCc_mem_domain v⟩ : Q.domain) = ⟨toLpOfCc m ψ, hψ⟩ :=
    Subtype.ext hv.symm
  change Q.form ⟨u.1, prePerturbCc_mem_domain u⟩ ⟨v.1, prePerturbCc_mem_domain v⟩ +
      ∫ x : O, prePerturbCc u x.1 * prePerturbCc v x.1 ∂μ = _
  rw [hdom1, hdom2, hc1, hc2]

@[simp]
lemma prePerturbForm_apply [T2Space X] [m.IsOpenPosMeasure] (Q : DirichletForm m) (O : Opens X)
    (μ : Measure O) [IsFiniteMeasureOnCompacts μ] {φ ψ : C_c(X, ℝ)}
    (hφ : toLpOfCc m φ ∈ prePerturbDomain Q O) (hψ : toLpOfCc m ψ ∈ prePerturbDomain Q O) :
    prePerturbForm Q O μ ⟨toLpOfCc m φ, hφ⟩ ⟨toLpOfCc m ψ, hψ⟩ =
      Q.form ⟨toLpOfCc m φ, (toLpOfCc_mem_prePerturbDomain_iff Q O).mp hφ |>.1⟩
          ⟨toLpOfCc m ψ, (toLpOfCc_mem_prePerturbDomain_iff Q O).mp hψ |>.1⟩ +
        ∫ x : O, φ x.1 * ψ x.1 ∂μ :=
  prePerturbForm_def Q O μ rfl rfl _ _

theorem prePerturbForm_symm [T2Space X] [m.IsOpenPosMeasure] (Q : DirichletForm m) (O : Opens X)
    (μ : Measure O) [IsFiniteMeasureOnCompacts μ] (u v : prePerturbDomain Q O) :
    prePerturbForm Q O μ u v = prePerturbForm Q O μ v u := by
  change Q.form ⟨u.1, prePerturbCc_mem_domain u⟩ ⟨v.1, prePerturbCc_mem_domain v⟩ +
      ∫ x : O, prePerturbCc u x.1 * prePerturbCc v x.1 ∂μ =
    Q.form ⟨v.1, prePerturbCc_mem_domain v⟩ ⟨u.1, prePerturbCc_mem_domain u⟩ +
      ∫ x : O, prePerturbCc v x.1 * prePerturbCc u x.1 ∂μ
  rw [Q.symm]; congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

theorem prePerturbForm_nonneg [T2Space X] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (O : Opens X) (μ : Measure O) [IsFiniteMeasureOnCompacts μ] (u : prePerturbDomain Q O) :
    0 ≤ prePerturbForm Q O μ u u := by
  change 0 ≤ Q.form ⟨u.1, prePerturbCc_mem_domain u⟩ ⟨u.1, prePerturbCc_mem_domain u⟩ +
    ∫ x : O, prePerturbCc u x.1 * prePerturbCc u x.1 ∂μ
  exact add_nonneg (Q.nonneg _) (integral_nonneg fun x ↦ mul_self_nonneg _)

end PreForm

/-! ### Section 3: Admissibility and Closability Predicates -/

section CoreDefs

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {m : Measure X}

/-- A measure `μ` on an open set `O` charges no `Q`-polar Borel sets. -/
@[expose] def ChargesNoPolarSets (Q : DirichletForm m) (O : Opens X) (μ : Measure O) : Prop :=
  ∀ A : Set O, MeasurableSet A → IsPolar Q (Subtype.val '' A) → μ A = 0

lemma chargesNoPolarSets_def (Q : DirichletForm m) (O : Opens X) (μ : Measure O) :
    ChargesNoPolarSets Q O μ =
      (∀ A : Set O, MeasurableSet A → IsPolar Q (Subtype.val '' A) → μ A = 0) := rfl

@[simp, grind =]
lemma chargesNoPolarSets_iff {Q : DirichletForm m} {O : Opens X} {μ : Measure O} :
    ChargesNoPolarSets Q O μ ↔
      ∀ A : Set O, MeasurableSet A → IsPolar Q (Subtype.val '' A) → μ A = 0 := Iff.rfl

theorem ChargesNoPolarSets.ae_of_isPolar [BorelSpace X] {Q : DirichletForm m} {O : Opens X}
    {μ : Measure O} (h : ChargesNoPolarSets Q O μ) {S : Set X} (hS : IsPolar Q S) :
    ∀ᵐ x ∂μ, x.1 ∉ S := by
  rw [isPolar_iff] at hS
  have hex : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ cap Q U < 1 / ((n : ℝ≥0∞) + 1) := by
    intro n
    have hlt : cap Q S < 1 / ((n : ℝ≥0∞) + 1) := by
      rw [hS]; exact ENNReal.div_pos one_ne_zero (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,
        ENNReal.one_ne_top⟩)
    rw [cap_def] at hlt
    obtain ⟨U, hU⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hUo, hU2⟩ := iInf_lt_iff.mp hU
    obtain ⟨hSU, hcap⟩ := iInf_lt_iff.mp hU2
    exact ⟨U, hUo, hSU, (cap_eq_openCap Q hUo).symm ▸ hcap⟩
  choose U hUo hSU hUcap using hex
  let B : Set X := ⋂ n : ℕ, U n
  have hBm : MeasurableSet B := MeasurableSet.iInter fun n ↦ (hUo n).measurableSet
  have hBp : IsPolar Q B := by
    rw [isPolar_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (ε : ℝ) by exact hε)
    have hinv : (1 : ℝ≥0∞) / ((N : ℝ≥0∞) + 1) = ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    exact (cap_mono Q (iInter_subset U N)).trans ((hUcap N).le.trans (hinv.symm ▸
      ((ENNReal.ofReal_le_ofReal hN.le).trans ENNReal.ofReal_coe_nnreal.le)))
  have hnull : μ (Subtype.val ⁻¹' B) = 0 :=
    h (Subtype.val ⁻¹' B) (hBm.preimage continuous_subtype_val.measurable)
      (hBp.subset (image_preimage_subset Subtype.val B))
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  simp only [mem_ofPred_eq, not_not] at hx
  exact mem_iInter.mpr fun n ↦ hSU n hx

theorem ChargesNoPolarSets.ae_of_quasiEverywhere [BorelSpace X] {Q : DirichletForm m}
    {O : Opens X} {μ : Measure O} (h : ChargesNoPolarSets Q O μ) {P : X → Prop}
    (hP : QuasiEverywhere Q P) : ∀ᵐ x ∂μ, P x.1 := by
  filter_upwards [h.ae_of_isPolar (quasiEverywhere_iff Q |>.mp hP)] with x hx
  by_contra hnx; exact hx hnx

/-- An admissible pair `(O, μ)` for a regular Dirichlet form `Q` (`Definition 3.2`): an open set
`O ⊆ X` and a Radon measure `μ` on `O` charging no `Q`-polar Borel sets. -/
@[expose] def IsAdmissiblePair (Q : DirichletForm m) (O : Opens X) (μ : Measure O) : Prop :=
  ChargesNoPolarSets Q O μ

lemma isAdmissiblePair_def (Q : DirichletForm m) (O : Opens X) (μ : Measure O) :
    IsAdmissiblePair Q O μ = ChargesNoPolarSets Q O μ := rfl

@[simp, grind =]
lemma isAdmissiblePair_iff {Q : DirichletForm m} {O : Opens X} {μ : Measure O} :
    IsAdmissiblePair Q O μ ↔ ChargesNoPolarSets Q O μ := Iff.rfl

/-- Quadratic-form closability on `Lp ℝ 2 m`: every `E`-Cauchy sequence converging to `0` in
`Lp ℝ 2 m` satisfies `E (s n) (s n) → 0`. -/
@[expose] def IsClosableForm {D : Submodule ℝ (Lp ℝ 2 m)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  ∀ s : ℕ → D,
    (∀ ε > 0, ∃ N : ℕ, ∀ m₁ ≥ N, ∀ n₁ ≥ N, E (s m₁ - s n₁) (s m₁ - s n₁) < ε) →
    Tendsto (fun n ↦ ‖(s n : Lp ℝ 2 m)‖) atTop (𝓝 0) →
    Tendsto (fun n ↦ E (s n) (s n)) atTop (𝓝 0)

omit [TopologicalSpace X] in
lemma isClosableForm_def {D : Submodule ℝ (Lp ℝ 2 m)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsClosableForm E =
      (∀ s : ℕ → D,
        (∀ ε > 0, ∃ N : ℕ, ∀ m₁ ≥ N, ∀ n₁ ≥ N, E (s m₁ - s n₁) (s m₁ - s n₁) < ε) →
        Tendsto (fun n ↦ ‖(s n : Lp ℝ 2 m)‖) atTop (𝓝 0) →
        Tendsto (fun n ↦ E (s n) (s n)) atTop (𝓝 0)) := rfl

omit [TopologicalSpace X] in
@[simp, grind =]
lemma isClosableForm_iff {D : Submodule ℝ (Lp ℝ 2 m)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsClosableForm E ↔
      ∀ s : ℕ → D,
        (∀ ε > 0, ∃ N : ℕ, ∀ m₁ ≥ N, ∀ n₁ ≥ N, E (s m₁ - s n₁) (s m₁ - s n₁) < ε) →
        Tendsto (fun n ↦ ‖(s n : Lp ℝ 2 m)‖) atTop (𝓝 0) →
        Tendsto (fun n ↦ E (s n) (s n)) atTop (𝓝 0) := Iff.rfl

end CoreDefs

/-! ### Section 4: Quasi-Continuous Subsequence Convergence -/

section QuasiContinuousSubseqHelpers

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {m : Measure X} [IsFiniteMeasureOnCompacts m]

omit [TopologicalSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts m] in
private lemma openCap_le_add_of_ae (Q : DirichletForm m) {U₁ U₂ : Set X}
    {v : Q.domain} (hv : ∀ᵐ x ∂m.restrict (U₁ ∪ U₂), 1 ≤ (v : Lp ℝ 2 m) x) :
    openCap Q (U₁ ∪ U₂) ≤ ENNReal.ofReal (Q.formNormSq v) := by
  rw [openCap_def]
  exact iInf_le_of_le v (iInf_le_of_le hv le_rfl)

omit [TopologicalSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts m] in
private lemma formNormSq_sup_le (Q : DirichletForm m) (u v : Q.domain) :
    Q.formNormSq ⟨(u : Lp ℝ 2 m) ⊔ (v : Lp ℝ 2 m), Q.sup_mem_domain u v⟩ ≤
      Q.formNormSq u + Q.formNormSq v := by
  have h := Q.formNormSq_sup_add_inf_le u v
  linarith [Q.formNormSq_nonneg ⟨(u : Lp ℝ 2 m) ⊓ (v : Lp ℝ 2 m), Q.inf_mem_domain u v⟩]

omit [TopologicalSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts m] in
private lemma formNormSq_smul_abs_le (Q : DirichletForm m) (c : ℝ) (w : Q.domain) :
    Q.formNormSq (c • ⟨|(w : Lp ℝ 2 m)|, Q.abs_mem_domain w⟩) ≤ c ^ 2 * Q.formNormSq w := by
  have habs_norm : Q.formNormSq ⟨|(w : Lp ℝ 2 m)|, Q.abs_mem_domain w⟩ ≤ Q.formNormSq w := by
    have h1 := Q.form_abs_le w
    have h2 : ‖|(w : Lp ℝ 2 m)|‖ ^ 2 = ‖(w : Lp ℝ 2 m)‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs (w : Lp ℝ 2 m)] with x hx; rw [hx, sq_abs]
    simp only [ClosedMarkovForm.formNormSq_def]; linarith
  have hsmul : Q.formNormSq (c • ⟨|(w : Lp ℝ 2 m)|, Q.abs_mem_domain w⟩) =
      c ^ 2 * Q.formNormSq ⟨|(w : Lp ℝ 2 m)|, Q.abs_mem_domain w⟩ := by
    simp only [ClosedMarkovForm.formNormSq_def, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Submodule.coe_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hsmul]
  exact mul_le_mul_of_nonneg_left habs_norm (sq_nonneg c)

omit [IsFiniteMeasureOnCompacts m] in
/-- Capacity bound `cap Q {x | r < |g x|} ≤ ENNReal.ofReal (Q.formNormSq w / r ^ 2)` for any
`Q`-quasi-continuous representative `g` of `w ∈ Q.domain`. -/
theorem cap_setOf_gt_abs_le_of_isQuasiContinuous (Q : DirichletForm m) {w : Q.domain}
    {g : X → ℝ} (hg : IsQuasiContinuous Q g) (hwg : (w : Lp ℝ 2 m) =ᵐ[m] g)
    {r : ℝ} (hr : 0 < r) :
    cap Q {x : X | r < |g x|} ≤ ENNReal.ofReal (Q.formNormSq w / r ^ 2) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε
  obtain ⟨U, hUo, hUcap, hgU⟩ := hg.2 (ENNReal.ofReal (ε : ℝ)) (ENNReal.ofReal_pos.mpr hε_pos)
  rw [cap_eq_openCap Q hUo, openCap_def] at hUcap
  obtain ⟨v, hv⟩ := iInf_lt_iff.mp hUcap
  obtain ⟨hv_ae, hv_norm⟩ := iInf_lt_iff.mp hv
  have hv_bd : Q.formNormSq v < (ε : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hv_norm
  have hrel : IsOpen {x : ↥(Uᶜ) | r < |g x|} :=
    isOpen_lt continuous_const (hgU.domRestrict).abs
  obtain ⟨V, hVo, hV_eq⟩ := isOpen_induced_iff.mp hrel
  have hsub : {x : X | r < |g x|} ⊆ U ∪ V := fun x hx ↦ by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr ((Set.ext_iff.mp hV_eq ⟨x, hxU⟩).mpr hx)
  let u₂ : Q.domain := r⁻¹ • ⟨|(w : Lp ℝ 2 m)|, Q.abs_mem_domain w⟩
  let u : Q.domain := ⟨(v : Lp ℝ 2 m) ⊔ (u₂ : Lp ℝ 2 m), Q.sup_mem_domain v u₂⟩
  have hu₂_ae : ∀ᵐ x ∂m.restrict (V \ U), 1 ≤ (u₂ : Lp ℝ 2 m) x := by
    rw [ae_restrict_iff' (hVo.measurableSet.diff hUo.measurableSet)]
    filter_upwards [hwg, Lp.coeFn_abs (w : Lp ℝ 2 m),
      Lp.coeFn_smul r⁻¹ |(w : Lp ℝ 2 m)|] with x hxg hab hsm ⟨hxV, hxU⟩
    change (r⁻¹ • |(w : Lp ℝ 2 m)|) x ≥ 1
    rw [hsm, Pi.smul_apply, smul_eq_mul, hab, hxg]
    have hx_gt : r < |g x| := (Set.ext_iff.mp hV_eq ⟨x, hxU⟩).mp hxV
    have h1 : r⁻¹ * r ≤ r⁻¹ * |g x| :=
      mul_le_mul_of_nonneg_left hx_gt.le (inv_nonneg.mpr hr.le)
    rwa [inv_mul_cancel₀ hr.ne'] at h1
  have hu_ae : ∀ᵐ x ∂m.restrict (U ∪ V), 1 ≤ (u : Lp ℝ 2 m) x := by
    rw [show U ∪ V = U ∪ (V \ U) from (Set.union_sdiff_self).symm, ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hv_ae, ae_restrict_of_ae (Lp.coeFn_sup (v : Lp ℝ 2 m) (u₂ : Lp ℝ 2 m))]
        with x hvx hsup
      change 1 ≤ ((v : Lp ℝ 2 m) ⊔ (u₂ : Lp ℝ 2 m)) x
      rw [hsup, Pi.sup_apply]; exact hvx.trans (le_max_left _ _)
    · filter_upwards [hu₂_ae, ae_restrict_of_ae (Lp.coeFn_sup (v : Lp ℝ 2 m) (u₂ : Lp ℝ 2 m))]
        with x hu₂x hsup
      change 1 ≤ ((v : Lp ℝ 2 m) ⊔ (u₂ : Lp ℝ 2 m)) x
      rw [hsup, Pi.sup_apply]; exact hu₂x.trans (le_max_right _ _)
  have hu_norm : Q.formNormSq u ≤ Q.formNormSq w / r ^ 2 + (ε : ℝ) := by
    have h1 := formNormSq_sup_le Q v u₂
    have h2 : Q.formNormSq u₂ ≤ Q.formNormSq w / r ^ 2 := by
      simpa only [u₂, inv_pow, inv_mul_eq_div] using formNormSq_smul_abs_le Q r⁻¹ w
    linarith
  calc cap Q {x : X | r < |g x|}
      ≤ cap Q (U ∪ V) := cap_mono Q hsub
    _ = openCap Q (U ∪ V) := cap_eq_openCap Q (hUo.union hVo)
    _ ≤ ENNReal.ofReal (Q.formNormSq u) := openCap_le_add_of_ae Q hu_ae
    _ ≤ ENNReal.ofReal (Q.formNormSq w / r ^ 2 + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hu_norm
    _ = ENNReal.ofReal (Q.formNormSq w / r ^ 2) + ENNReal.ofReal (ε : ℝ) :=
        ENNReal.ofReal_add (div_nonneg (Q.formNormSq_nonneg _) (sq_nonneg r)) (by positivity)
    _ ≤ ENNReal.ofReal (Q.formNormSq w / r ^ 2) + (ε : ℝ≥0∞) :=
        add_le_add_right ENNReal.ofReal_coe_nnreal.le _

omit [IsFiniteMeasureOnCompacts m] in
/-- Every form-norm convergent sequence in `Q.domain` admits a subsequence whose
`Q`-quasi-continuous representatives converge `Q`-quasi-everywhere to any `Q`-quasi-continuous
representative of the limit. -/
theorem exists_subseq_quasiEverywhere_tendsto (Q : DirichletForm m)
    {u : ℕ → Q.domain} {u₀ : Q.domain}
    (hu : Tendsto (fun n ↦ (⟨u n⟩ : Q.FormHilbert)) atTop (𝓝 ⟨u₀⟩))
    {f : ℕ → X → ℝ} {f₀ : X → ℝ}
    (hf : ∀ n, IsQuasiContinuous Q (f n)) (hf₀ : IsQuasiContinuous Q f₀)
    (huf : ∀ n, (u n : Lp ℝ 2 m) =ᵐ[m] f n) (hu₀f : (u₀ : Lp ℝ 2 m) =ᵐ[m] f₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      QuasiEverywhere Q (fun x ↦ Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (f₀ x))) := by
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, Q.formNorm (u n - u₀) < 1 / (8 : ℝ) ^ (k + 1) := by
    intro k
    rw [Metric.tendsto_atTop] at hu
    obtain ⟨N, hN⟩ := hu (1 / (8 : ℝ) ^ (k + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [dist_eq_norm] at hd
    change ‖(⟨u n - u₀⟩ : Q.FormHilbert)‖ < _ at hd
    rwa [ClosedMarkovForm.FormHilbert.norm_eq_formNorm] at hd
  let step : ℕ → ℕ := Nat.rec (Classical.choose (hex 0)) fun k prev ↦
    max (prev + 1) (Classical.choose (hex (k + 1)))
  have hstep_strict : StrictMono step := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hstep_bd (k : ℕ) : Q.formNorm (u (step k) - u₀) < 1 / (8 : ℝ) ^ (k + 1) := by
    cases k with
    | zero => exact Classical.choose_spec (hex 0) _ le_rfl
    | succ k => exact Classical.choose_spec (hex (k + 1)) _ (le_max_right _ _)
  let E : ℕ → Set X := fun k ↦ {x : X | 1 / (2 : ℝ) ^ (k + 1) < |f (step k) x - f₀ x|}
  have hE_cap (k : ℕ) : cap Q (E k) ≤ ENNReal.ofReal (1 / (4 : ℝ) ^ (k + 1)) := by
    have hdiff_qc : IsQuasiContinuous Q (fun x ↦ f (step k) x - f₀ x) :=
      IsQuasiContinuous.comp₂ continuous_sub (hf (step k)) hf₀
    have hdiff_ae : ((u (step k) - u₀ : Q.domain) : Lp ℝ 2 m) =ᵐ[m]
        fun x ↦ f (step k) x - f₀ x := by
      filter_upwards [Lp.coeFn_sub (u (step k) : Lp ℝ 2 m) (u₀ : Lp ℝ 2 m), huf (step k), hu₀f]
        with x hsub h1 h2
      rw [show ((u (step k) - u₀ : Q.domain) : Lp ℝ 2 m) = (u (step k) : Lp ℝ 2 m) - u₀.1 from rfl,
        hsub, Pi.sub_apply, h1, h2]
    refine (cap_setOf_gt_abs_le_of_isQuasiContinuous Q hdiff_qc hdiff_ae
      (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Q.formNorm_sq]
    have hsq : Q.formNorm (u (step k) - u₀) ^ 2 ≤ (1 / (8 : ℝ) ^ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (Q.formNorm_nonneg _) (hstep_bd k).le 2
    have hcalc : (1 / (8 : ℝ) ^ (k + 1)) ^ 2 / (1 / (2 : ℝ) ^ (k + 1)) ^ 2 =
        1 / (16 : ℝ) ^ (k + 1) := by
      have h8 : (8 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
        rw [← mul_pow]; norm_num
      have h16 : (16 : ℝ) ^ (k + 1) = ((4 : ℝ) ^ (k + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h8, h16]; field_simp
    exact ((div_le_div_of_nonneg_right hsq (sq_nonneg _)).trans_eq hcalc).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) _))
  let F : ℕ → Set X := fun N ↦ ⋃ k : ℕ, E (N + k)
  have hF_cap (N : ℕ) : cap Q (F N) ≤ ENNReal.ofReal (4 / 3 * (1 / (4 : ℝ) ^ (N + 1))) := by
    have hF_geom : (fun k : ℕ ↦ 1 / (4 : ℝ) ^ (N + k + 1)) =
        fun k : ℕ ↦ (1 / (4 : ℝ) ^ (N + 1)) * (1 / 4 : ℝ) ^ k := by
      ext k
      rw [show N + k + 1 = (N + 1) + k by ring, pow_add]
      simp only [one_div, mul_inv, inv_pow]
    have hsum : Summable (fun k : ℕ ↦ 1 / (4 : ℝ) ^ (N + k + 1)) := by
      rw [hF_geom]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc cap Q (F N)
        ≤ ∑' k : ℕ, cap Q (E (N + k)) := cap_iUnion_le Q _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (1 / (4 : ℝ) ^ (N + k + 1)) :=
          tsum_le_tsum fun k ↦ hE_cap (N + k)
      _ = ENNReal.ofReal (∑' k : ℕ, 1 / (4 : ℝ) ^ (N + k + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
      _ = ENNReal.ofReal (4 / 3 * (1 / (4 : ℝ) ^ (N + 1))) := by
          rw [hF_geom, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          congr 1; ring
  have hpolar : IsPolar Q (⋂ N : ℕ, F N) := by
    rw [isPolar_iff]; refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (ε : ℝ) / 2 by exact half_pos hε)
    have h4 : 4 / 3 * (1 / (4 : ℝ) ^ (N + 1)) ≤ (ε : ℝ) := by
      have hpow : (N : ℝ) + 1 ≤ (4 : ℝ) ^ (N + 1) := by
        exact_mod_cast (Nat.lt_pow_self (n := N + 1) (by norm_num)).le
      have h1 : 1 / (4 : ℝ) ^ (N + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hpow
      have hε_nn : (0 : ℝ) ≤ (ε : ℝ) := NNReal.coe_nonneg ε
      linarith
    exact (cap_mono Q (iInter_subset F N)).trans ((hF_cap N).trans
      ((ENNReal.ofReal_le_ofReal h4).trans ENNReal.ofReal_coe_nnreal.le))
  refine ⟨step, hstep_strict, ?_⟩
  rw [quasiEverywhere_iff]
  refine hpolar.subset fun x hx ↦ mem_iInter.mpr fun N ↦ ?_
  by_contra hxF; apply hx
  rw [mem_ofPred_eq] at hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ⟨max N M, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := (le_max_left N M).trans hk
  have hnk : ¬ (x ∈ E k) := fun hxE ↦ hxF (mem_iUnion.mpr ⟨k - N, by rwa [Nat.add_sub_cancel' hkN]⟩)
  have hbd : |f (step k) x - f₀ x| ≤ 1 / (2 : ℝ) ^ (k + 1) := not_lt.mp hnk
  have hkM : M ≤ k := (le_max_right N M).trans hk
  have h2 : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
    have hnat : M + 1 ≤ 2 ^ (k + 1) :=
      (Nat.add_le_add_right hkM 1).trans ((Nat.lt_two_pow_self (n := k + 1)).le)
    exact_mod_cast hnat
  have hdiv : 1 / (2 : ℝ) ^ (k + 1) < ε :=
    (one_div_le_one_div_of_le (by positivity) h2).trans_lt hM
  rw [Real.dist_eq]; exact hbd.trans_lt hdiv

end QuasiContinuousSubseqHelpers

/-! ### Section 5: The Explicit Closed Markov Form $Q_{O, \mu}$ -/

section MeasurePerturbationDomainAndForm

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {m : Measure X}

private lemma integrable_sq_add_of_integrable_sq {O : Opens X} {μ : Measure O} {f g : X → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_int : Integrable (fun x : O ↦ f x.1 ^ 2) μ)
    (hg_int : Integrable (fun x : O ↦ g x.1 ^ 2) μ) :
    Integrable (fun x : O ↦ (f x.1 + g x.1) ^ 2) μ := by
  refine ((hf_int.add hg_int).const_mul 2).mono'
    (((hf_meas.add hg_meas).comp
      continuous_subtype_val.measurable).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x.1 - g x.1)]

/-- The explicit domain of the closed measure-perturbed form `Q_{O, μ}`:
`{u ∈ Q.domain | ∃ QC rep f of u, f = 0 q.e. on Oᶜ and ∫_O f² dμ < ∞}`. -/
@[expose] def measurePerturbDomain (Q : DirichletForm m) (O : Opens X) (μ : Measure O) :
    Submodule ℝ (Lp ℝ 2 m) where
  carrier := {u : Lp ℝ 2 m | ∃ (hu : u ∈ Q.domain) (f : X → ℝ),
    IsQuasiContinuous Q f ∧ (u : X → ℝ) =ᵐ[m] f ∧
    QuasiEverywhere Q (fun x ↦ x ∉ (O : Set X) → f x = 0) ∧
    Integrable (fun x : O ↦ f x.1 ^ 2) μ}
  zero_mem' := ⟨Q.domain.zero_mem, 0, IsQuasiContinuous.of_continuous Q continuous_zero,
    Lp.coeFn_zero ℝ 2 m, by
      rw [quasiEverywhere_iff]
      exact (IsPolar.empty Q).subset fun x hx ↦ False.elim (hx fun _ ↦ rfl),
    by
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact integrable_zero (O : Type _) ℝ μ⟩
  add_mem' := by
    rintro a b ⟨ha, f, hf_qc, haf, hfO, hf_int⟩ ⟨hb, g, hg_qc, hbg, hgO, hg_int⟩
    refine ⟨Q.domain.add_mem ha hb, fun x ↦ f x + g x, hf_qc.add hg_qc, ?_, ?_,
      integrable_sq_add_of_integrable_sq hf_qc.1 hg_qc.1 hf_int hg_int⟩
    · filter_upwards [Lp.coeFn_add a b, haf, hbg] with x hadd hfx hgx
      rw [hadd, Pi.add_apply, hfx, hgx]
    · rw [quasiEverywhere_iff] at hfO hgO ⊢
      refine (hfO.union hgO).subset fun x hx ↦ ?_
      simp only [mem_ofPred_eq, not_imp] at hx
      by_cases hf0 : f x = 0
      · exact Or.inr (by simp only [mem_ofPred_eq, not_imp]; exact ⟨hx.1, fun hg0 ↦
          hx.2 (by rw [hf0, hg0, add_zero])⟩)
      · exact Or.inl (by simp only [mem_ofPred_eq, not_imp]; exact ⟨hx.1, hf0⟩)
  smul_mem' := by
    rintro c a ⟨ha, f, hf_qc, haf, hfO, hf_int⟩
    refine ⟨Q.domain.smul_mem c ha, fun x ↦ c * f x, hf_qc.smul c, ?_, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c a, haf] with x hsm hfx
      rw [hsm, Pi.smul_apply, smul_eq_mul, hfx]
    · rw [quasiEverywhere_iff] at hfO ⊢
      refine hfO.subset fun x hx ↦ ?_
      simp only [mem_ofPred_eq, not_imp] at hx ⊢
      exact ⟨hx.1, fun hf0 ↦ hx.2 (by rw [hf0, mul_zero])⟩
    · simpa only [mul_pow] using hf_int.const_mul (c ^ 2)

@[simp, grind =]
lemma mem_measurePerturbDomain_iff {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    {u : Lp ℝ 2 m} :
    u ∈ measurePerturbDomain Q O μ ↔
      ∃ (_hu : u ∈ Q.domain) (f : X → ℝ),
        IsQuasiContinuous Q f ∧ (u : X → ℝ) =ᵐ[m] f ∧
        QuasiEverywhere Q (fun x ↦ x ∉ (O : Set X) → f x = 0) ∧
        Integrable (fun x : O ↦ f x.1 ^ 2) μ := Iff.rfl

private noncomputable def measurePerturbRep {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (u : measurePerturbDomain Q O μ) : X → ℝ :=
  Classical.choose ((mem_measurePerturbDomain_iff.mp u.2).2)

private lemma measurePerturbRep_spec {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (u : measurePerturbDomain Q O μ) :
    IsQuasiContinuous Q (measurePerturbRep u) ∧
      (u.1 : X → ℝ) =ᵐ[m] measurePerturbRep u ∧
      QuasiEverywhere Q (fun x ↦ x ∉ (O : Set X) → measurePerturbRep u x = 0) ∧
      Integrable (fun x : O ↦ measurePerturbRep u x.1 ^ 2) μ :=
  Classical.choose_spec ((mem_measurePerturbDomain_iff.mp u.2).2)

private lemma measurePerturbDomain_mem_domain {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (u : measurePerturbDomain Q O μ) : (u : Lp ℝ 2 m) ∈ Q.domain :=
  (mem_measurePerturbDomain_iff.mp u.2).1

private lemma measurePerturbL2_memLp {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (u : measurePerturbDomain Q O μ) : MemLp (fun x : O ↦ measurePerturbRep u x.1) 2 μ := by
  refine (memLp_two_iff_integrable_sq ?_).mpr ?_
  · exact ((measurePerturbRep_spec u).1.1.comp
      continuous_subtype_val.measurable).aestronglyMeasurable
  · simpa only [Real.norm_eq_abs, sq_abs] using (measurePerturbRep_spec u).2.2.2

private noncomputable def measurePerturbL2 {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (u : measurePerturbDomain Q O μ) : Lp ℝ 2 μ :=
  (measurePerturbL2_memLp u).toLp (fun x : O ↦ measurePerturbRep u x.1)

private lemma measurePerturbL2_coeFn {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (u : measurePerturbDomain Q O μ) :
    (measurePerturbL2 u : O → ℝ) =ᵐ[μ] fun x : O ↦ measurePerturbRep u x.1 :=
  (measurePerturbL2_memLp u).coeFn_toLp

private lemma measurePerturbL2_eq_of_rep {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (hadm : IsAdmissiblePair Q O μ) (u : measurePerturbDomain Q O μ) {f : X → ℝ}
    (hf : IsQuasiContinuous Q f) (huf : (u.1 : X → ℝ) =ᵐ[m] f) :
    (measurePerturbL2 u : O → ℝ) =ᵐ[μ] fun x : O ↦ f x.1 := by
  have hqe : QuasiEverywhere Q (fun x ↦ measurePerturbRep u x = f x) :=
    quasiEverywhere_eq_of_isQuasiContinuous Q (measurePerturbRep_spec u).1 hf
      ((measurePerturbRep_spec u).2.1.symm.trans huf)
  filter_upwards [measurePerturbL2_coeFn u, hadm.ae_of_quasiEverywhere hqe] with x hx1 hx2
  exact hx1.trans hx2

private lemma measurePerturbL2_add {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (hadm : IsAdmissiblePair Q O μ) (u v : measurePerturbDomain Q O μ) :
    measurePerturbL2 (u + v) = measurePerturbL2 u + measurePerturbL2 v := Lp.ext <| by
  have hqc : IsQuasiContinuous Q (fun x ↦ measurePerturbRep u x + measurePerturbRep v x) :=
    (measurePerturbRep_spec u).1.add (measurePerturbRep_spec v).1
  have hae : ((u + v : measurePerturbDomain Q O μ).1 : X → ℝ) =ᵐ[m]
      fun x ↦ measurePerturbRep u x + measurePerturbRep v x := by
    filter_upwards [Lp.coeFn_add u.1 v.1, (measurePerturbRep_spec u).2.1,
      (measurePerturbRep_spec v).2.1] with x hadd hu hv
    change (u.1 + v.1 : Lp ℝ 2 m) x = _
    rw [hadd, Pi.add_apply, hu, hv]
  filter_upwards [measurePerturbL2_eq_of_rep hadm (u + v) hqc hae,
    Lp.coeFn_add (measurePerturbL2 u) (measurePerturbL2 v),
    measurePerturbL2_coeFn u, measurePerturbL2_coeFn v] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]

private lemma measurePerturbL2_smul {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (hadm : IsAdmissiblePair Q O μ) (c : ℝ) (u : measurePerturbDomain Q O μ) :
    measurePerturbL2 (c • u) = c • measurePerturbL2 u := Lp.ext <| by
  have hqc : IsQuasiContinuous Q (fun x ↦ c * measurePerturbRep u x) :=
    (measurePerturbRep_spec u).1.smul c
  have hae : ((c • u : measurePerturbDomain Q O μ).1 : X → ℝ) =ᵐ[m]
      fun x ↦ c * measurePerturbRep u x := by
    filter_upwards [Lp.coeFn_smul c u.1, (measurePerturbRep_spec u).2.1] with x hsm hu
    change (c • u.1 : Lp ℝ 2 m) x = _
    rw [hsm, Pi.smul_apply, smul_eq_mul, hu]
  filter_upwards [measurePerturbL2_eq_of_rep hadm (c • u) hqc hae,
    Lp.coeFn_smul c (measurePerturbL2 u), measurePerturbL2_coeFn u] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

private noncomputable def measurePerturbBilin {Q : DirichletForm m} {O : Opens X}
    {μ : Measure O} (hadm : IsAdmissiblePair Q O μ) :
    measurePerturbDomain Q O μ →ₗ[ℝ] measurePerturbDomain Q O μ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ Q.form ⟨u.1, measurePerturbDomain_mem_domain u⟩
      ⟨v.1, measurePerturbDomain_mem_domain v⟩ +
      inner ℝ (measurePerturbL2 u) (measurePerturbL2 v))
    (fun u₁ u₂ v ↦ by
      have hQ : Q.form ⟨(u₁ + u₂).1, measurePerturbDomain_mem_domain (u₁ + u₂)⟩
          ⟨v.1, measurePerturbDomain_mem_domain v⟩ =
          Q.form ⟨u₁.1, measurePerturbDomain_mem_domain u₁⟩
            ⟨v.1, measurePerturbDomain_mem_domain v⟩ +
          Q.form ⟨u₂.1, measurePerturbDomain_mem_domain u₂⟩
            ⟨v.1, measurePerturbDomain_mem_domain v⟩ := by
        change Q.form (⟨u₁.1, measurePerturbDomain_mem_domain u₁⟩ +
          ⟨u₂.1, measurePerturbDomain_mem_domain u₂⟩)
          ⟨v.1, measurePerturbDomain_mem_domain v⟩ = _
        rw [map_add, LinearMap.add_apply]
      rw [hQ, measurePerturbL2_add hadm, inner_add_left]; ring)
    (fun c u v ↦ by
      have hQ : Q.form ⟨(c • u).1, measurePerturbDomain_mem_domain (c • u)⟩
          ⟨v.1, measurePerturbDomain_mem_domain v⟩ =
          c * Q.form ⟨u.1, measurePerturbDomain_mem_domain u⟩
            ⟨v.1, measurePerturbDomain_mem_domain v⟩ := by
        change Q.form (c • ⟨u.1, measurePerturbDomain_mem_domain u⟩)
          ⟨v.1, measurePerturbDomain_mem_domain v⟩ = _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hQ, measurePerturbL2_smul hadm, real_inner_smul_left]; ring)
    (fun u v₁ v₂ ↦ by
      have hQ : Q.form ⟨u.1, measurePerturbDomain_mem_domain u⟩
          ⟨(v₁ + v₂).1, measurePerturbDomain_mem_domain (v₁ + v₂)⟩ =
          Q.form ⟨u.1, measurePerturbDomain_mem_domain u⟩
            ⟨v₁.1, measurePerturbDomain_mem_domain v₁⟩ +
          Q.form ⟨u.1, measurePerturbDomain_mem_domain u⟩
            ⟨v₂.1, measurePerturbDomain_mem_domain v₂⟩ := by
        change Q.form ⟨u.1, measurePerturbDomain_mem_domain u⟩
          (⟨v₁.1, measurePerturbDomain_mem_domain v₁⟩ +
            ⟨v₂.1, measurePerturbDomain_mem_domain v₂⟩) = _
        rw [map_add]
      rw [hQ, measurePerturbL2_add hadm, inner_add_right]; ring)
    (fun c u v ↦ by
      have hQ : Q.form ⟨u.1, measurePerturbDomain_mem_domain u⟩
          ⟨(c • v).1, measurePerturbDomain_mem_domain (c • v)⟩ =
          c * Q.form ⟨u.1, measurePerturbDomain_mem_domain u⟩
            ⟨v.1, measurePerturbDomain_mem_domain v⟩ := by
        change Q.form ⟨u.1, measurePerturbDomain_mem_domain u⟩
          (c • ⟨v.1, measurePerturbDomain_mem_domain v⟩) = _
        rw [map_smul, smul_eq_mul]
      rw [hQ, measurePerturbL2_smul hadm, real_inner_smul_right]; ring)

private lemma measurePerturbBilin_symm {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (hadm : IsAdmissiblePair Q O μ) (u v : measurePerturbDomain Q O μ) :
    measurePerturbBilin hadm u v = measurePerturbBilin hadm v u := by
  dsimp only [measurePerturbBilin, LinearMap.mk₂_apply]
  rw [Q.symm, real_inner_comm]

private lemma measurePerturbBilin_nonneg {Q : DirichletForm m} {O : Opens X} {μ : Measure O}
    (hadm : IsAdmissiblePair Q O μ) (u : measurePerturbDomain Q O μ) :
    0 ≤ measurePerturbBilin hadm u u := by
  dsimp only [measurePerturbBilin, LinearMap.mk₂_apply]
  exact add_nonneg (Q.nonneg _) (real_inner_self_nonneg)

private lemma measurePerturb_normal_contraction_aux {Q : DirichletForm m} {O : Opens X}
    {μ : Measure O} (hadm : IsAdmissiblePair Q O μ) (u : measurePerturbDomain Q O μ)
    {T : ℝ → ℝ} (hT0 : T 0 = 0) (hTlip : ∀ x y : ℝ, |T x - T y| ≤ |x - y|)
    {v : Lp ℝ 2 m} (hv : (v : X → ℝ) =ᵐ[m] fun x ↦ T ((u : Lp ℝ 2 m) x)) :
    ∃ hvD : v ∈ measurePerturbDomain Q O μ,
      measurePerturbBilin hadm ⟨v, hvD⟩ ⟨v, hvD⟩ ≤ measurePerturbBilin hadm u u := by
  obtain ⟨hvQ, hQ_le⟩ := Q.normal_contraction_mem_domain
    ⟨u.1, measurePerturbDomain_mem_domain u⟩ hT0 hTlip hv
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun x ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {y} hy ↦ by
      rw [Real.dist_eq] at hy ⊢; exact (hTlip y x).trans_lt hy⟩
  let f : X → ℝ := measurePerturbRep u
  have hf_spec := measurePerturbRep_spec u
  have hTf_qc : IsQuasiContinuous Q (fun x ↦ T (f x)) := hf_spec.1.comp hTc
  have hTf_ae : (v : X → ℝ) =ᵐ[m] fun x ↦ T (f x) := by
    filter_upwards [hv, hf_spec.2.1] with x h1 h2; rw [h1, h2]
  have hTf_O : QuasiEverywhere Q (fun x ↦ x ∉ (O : Set X) → T (f x) = 0) := by
    rw [quasiEverywhere_iff] at hf_spec ⊢
    refine hf_spec.2.2.1.subset fun x hx ↦ ?_
    simp only [mem_ofPred_eq, not_imp] at hx ⊢
    exact ⟨hx.1, fun hfx ↦ hx.2 (by dsimp only [f]; rw [hfx, hT0])⟩
  have hTf_int : Integrable (fun x : O ↦ T (f x.1) ^ 2) μ := by
    refine hf_spec.2.2.2.mono'
      (((hTc.measurable.comp hf_spec.1.1).comp continuous_subtype_val.measurable).pow_const
        2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (T (f x.1)), ← sq_abs (f x.1)]
    have hbd : |T (f x.1)| ≤ |f x.1| := by simpa [hT0] using hTlip (f x.1) 0
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hvD : v ∈ measurePerturbDomain Q O μ :=
    ⟨hvQ, fun x ↦ T (f x), hTf_qc, hTf_ae, hTf_O, hTf_int⟩
  refine ⟨hvD, ?_⟩
  dsimp only [measurePerturbBilin, LinearMap.mk₂_apply]
  have hL2_le : inner ℝ (measurePerturbL2 ⟨v, hvD⟩) (measurePerturbL2 ⟨v, hvD⟩) ≤
      inner ℝ (measurePerturbL2 u) (measurePerturbL2 u) := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    filter_upwards [measurePerturbL2_eq_of_rep hadm ⟨v, hvD⟩ hTf_qc hTf_ae,
      measurePerturbL2_coeFn u] with x h1 h2
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, h1, h2, ← sq]
    rw [← sq_abs (T (f x.1)), ← sq_abs (f x.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hT0] using hTlip (f x.1) 0) 2
  exact add_le_add hQ_le hL2_le

private lemma measurePerturbBilin_complete [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] {Q : DirichletForm m}
    (hreg : IsRegularDirichletForm Q) {O : Opens X} {μ : Measure O}
    (hadm : IsAdmissiblePair Q O μ) (s : ℕ → measurePerturbDomain Q O μ)
    (hs : ∀ ε > 0, ∃ N : ℕ, ∀ m₁ ≥ N, ∀ n₁ ≥ N,
      ‖(s m₁ : Lp ℝ 2 m) - (s n₁ : Lp ℝ 2 m)‖ ^ 2 +
        measurePerturbBilin hadm (s m₁ - s n₁) (s m₁ - s n₁) < ε) :
    ∃ u : measurePerturbDomain Q O μ, Tendsto
      (fun n ↦ ‖(s n : Lp ℝ 2 m) - (u : Lp ℝ 2 m)‖ ^ 2 +
        measurePerturbBilin hadm (s n - u) (s n - u))
      atTop (𝓝 0) := by
  let sH : ℕ → Q.FormHilbert := fun n ↦ ⟨⟨(s n : Lp ℝ 2 m), measurePerturbDomain_mem_domain (s n)⟩⟩
  have hsH_cauchy : CauchySeq sH := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m₁ hm n₁ hn ↦ ?_⟩
    have hlt := hN m₁ hm n₁ hn
    have hL2_nn : 0 ≤ inner ℝ (measurePerturbL2 (s m₁ - s n₁))
        (measurePerturbL2 (s m₁ - s n₁)) := real_inner_self_nonneg
    have hQ_lt : ‖sH m₁ - sH n₁‖ ^ 2 < ε ^ 2 := by
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq, ClosedMarkovForm.formNormSq_def]
      change Q.form
          (⟨(s m₁).1, measurePerturbDomain_mem_domain (s m₁)⟩ -
            ⟨(s n₁).1, measurePerturbDomain_mem_domain (s n₁)⟩)
          (⟨(s m₁).1, measurePerturbDomain_mem_domain (s m₁)⟩ -
            ⟨(s n₁).1, measurePerturbDomain_mem_domain (s n₁)⟩) +
        ‖(s m₁ : Lp ℝ 2 m) - (s n₁ : Lp ℝ 2 m)‖ ^ 2 < ε ^ 2
      have hbil : measurePerturbBilin hadm (s m₁ - s n₁) (s m₁ - s n₁) =
          Q.form
              (⟨(s m₁).1, measurePerturbDomain_mem_domain (s m₁)⟩ -
                ⟨(s n₁).1, measurePerturbDomain_mem_domain (s n₁)⟩)
              (⟨(s m₁).1, measurePerturbDomain_mem_domain (s m₁)⟩ -
                ⟨(s n₁).1, measurePerturbDomain_mem_domain (s n₁)⟩) +
            inner ℝ (measurePerturbL2 (s m₁ - s n₁)) (measurePerturbL2 (s m₁ - s n₁)) := rfl
      linarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hQ_lt
  obtain ⟨uQ, huQ_lim⟩ := cauchySeq_tendsto_of_complete hsH_cauchy
  let sL : ℕ → Lp ℝ 2 μ := fun n ↦ measurePerturbL2 (s n)
  have hsL_cauchy : CauchySeq sL := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m₁ hm n₁ hn ↦ ?_⟩
    have hlt := hN m₁ hm n₁ hn
    have hQ_nn : 0 ≤ Q.form
        (⟨(s m₁).1, measurePerturbDomain_mem_domain (s m₁)⟩ -
          ⟨(s n₁).1, measurePerturbDomain_mem_domain (s n₁)⟩)
        (⟨(s m₁).1, measurePerturbDomain_mem_domain (s m₁)⟩ -
          ⟨(s n₁).1, measurePerturbDomain_mem_domain (s n₁)⟩) := Q.nonneg _
    have hL_lt : ‖sL m₁ - sL n₁‖ ^ 2 < ε ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, show sL m₁ - sL n₁ = measurePerturbL2 (s m₁ - s n₁) by
        dsimp only [sL]; rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (s n₁),
          ← neg_one_smul ℝ (measurePerturbL2 (s n₁)), ← measurePerturbL2_smul hadm,
          ← measurePerturbL2_add hadm]]
      have hbil : measurePerturbBilin hadm (s m₁ - s n₁) (s m₁ - s n₁) =
          Q.form
              (⟨(s m₁).1, measurePerturbDomain_mem_domain (s m₁)⟩ -
                ⟨(s n₁).1, measurePerturbDomain_mem_domain (s n₁)⟩)
              (⟨(s m₁).1, measurePerturbDomain_mem_domain (s m₁)⟩ -
                ⟨(s n₁).1, measurePerturbDomain_mem_domain (s n₁)⟩) +
            inner ℝ (measurePerturbL2 (s m₁ - s n₁)) (measurePerturbL2 (s m₁ - s n₁)) := rfl
      linarith [sq_nonneg ‖(s m₁ : Lp ℝ 2 m) - (s n₁ : Lp ℝ 2 m)‖]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hL_lt
  obtain ⟨h, hh_lim⟩ := cauchySeq_tendsto_of_complete hsL_cauchy
  obtain ⟨f, hf_qc, huf⟩ := exists_quasiContinuous_rep Q hreg uQ.val
  obtain ⟨φ, hφ_mono, hφ_qe⟩ := exists_subseq_quasiEverywhere_tendsto Q huQ_lim
    (fun n ↦ (measurePerturbRep_spec (s n)).1) hf_qc
    (fun n ↦ (measurePerturbRep_spec (s n)).2.1) huf
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hh_lim.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hO : QuasiEverywhere Q (fun x ↦ x ∉ (O : Set X) → f x = 0) := by
    rw [quasiEverywhere_iff] at hφ_qe ⊢
    have hO_k : ∀ k : ℕ, IsPolar Q {x : X | ¬ (x ∉ (O : Set X) →
        measurePerturbRep (s (φ (ψ k))) x = 0)} := fun k ↦
      (quasiEverywhere_iff Q).mp (measurePerturbRep_spec (s (φ (ψ k)))).2.2.1
    refine (hφ_qe.union (IsPolar.iUnion hO_k)).subset fun x hx ↦ ?_
    simp only [mem_ofPred_eq, not_imp] at hx
    by_cases hlim : Tendsto (fun k ↦ measurePerturbRep (s (φ k)) x) atTop (𝓝 (f x))
    · by_cases hall : ∀ k : ℕ, measurePerturbRep (s (φ (ψ k))) x = 0
      · exfalso; apply hx.2
        exact tendsto_nhds_unique (hlim.comp hψ_mono.tendsto_atTop)
          ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hall k).symm)
      · push Not at hall; obtain ⟨k, hk⟩ := hall
        exact Or.inr (mem_iUnion.mpr ⟨k, by simp only [mem_ofPred_eq, not_imp]; exact ⟨hx.1, hk⟩⟩)
    · exact Or.inl hlim
  have hf_ae_h : (fun x : O ↦ f x.1) =ᵐ[μ] (h : O → ℝ) := by
    filter_upwards [hadm.ae_of_quasiEverywhere hO,
      hadm.ae_of_quasiEverywhere hφ_qe,
      ae_all_iff.mpr fun k ↦ measurePerturbL2_coeFn (s (φ (ψ k))), hψ_ae] with x _ hxφ hrep hψ
    have h1 : Tendsto (fun k ↦ measurePerturbRep (s (φ (ψ k))) x.1) atTop (𝓝 (f x.1)) :=
      hxφ.comp hψ_mono.tendsto_atTop
    have h2 : Tendsto (fun k ↦ measurePerturbRep (s (φ (ψ k))) x.1) atTop (𝓝 (h x)) :=
      hψ.congr fun k ↦ hrep k
    exact tendsto_nhds_unique h1 h2
  have hf_int : Integrable (fun x : O ↦ f x.1 ^ 2) μ := by
    have hh_int : Integrable (fun x : O ↦ h x ^ 2) μ :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
    refine hh_int.congr (hf_ae_h.symm.mono fun x hx ↦ ?_); dsimp only; rw [hx]
  have hu_mem : (uQ.val : Lp ℝ 2 m) ∈ measurePerturbDomain Q O μ :=
    ⟨uQ.val.2, f, hf_qc, huf, hO, hf_int⟩
  let u : measurePerturbDomain Q O μ := ⟨uQ.val.1, hu_mem⟩
  have huL : measurePerturbL2 u = h := Lp.ext <|
    (measurePerturbL2_eq_of_rep hadm u hf_qc huf).trans hf_ae_h
  refine ⟨u, ?_⟩
  have hQ_lim : Tendsto (fun n ↦ ‖sH n - uQ‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ dist (sH n) uQ) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp huQ_lim
    simpa only [dist_eq_norm, zero_pow two_ne_zero] using h0.pow 2
  have hL_lim : Tendsto (fun n ↦ ‖sL n - h‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ dist (sL n) h) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hh_lim
    simpa only [dist_eq_norm, zero_pow two_ne_zero] using h0.pow 2
  have hsum : Tendsto (fun n ↦ ‖sH n - uQ‖ ^ 2 + ‖sL n - h‖ ^ 2) atTop (𝓝 0) := by
    simpa only [add_zero] using hQ_lim.add hL_lim
  refine hsum.congr fun n ↦ ?_
  have hsH_sq : ‖sH n - uQ‖ ^ 2 =
      ‖(s n : Lp ℝ 2 m) - (u : Lp ℝ 2 m)‖ ^ 2 +
        Q.form (⟨(s n).1, measurePerturbDomain_mem_domain (s n)⟩ -
          ⟨u.1, measurePerturbDomain_mem_domain u⟩)
          (⟨(s n).1, measurePerturbDomain_mem_domain (s n)⟩ -
            ⟨u.1, measurePerturbDomain_mem_domain u⟩) := by
    rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq, ClosedMarkovForm.formNormSq_def,
      add_comm]; rfl
  have hsL_sq : ‖sL n - h‖ ^ 2 =
      inner ℝ (measurePerturbL2 (s n - u)) (measurePerturbL2 (s n - u)) := by
    rw [← real_inner_self_eq_norm_sq, show sL n - h = measurePerturbL2 (s n - u) by
      dsimp only [sL]; rw [← huL, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ u,
        ← neg_one_smul ℝ (measurePerturbL2 u), ← measurePerturbL2_smul hadm,
        ← measurePerturbL2_add hadm]]
  have hbil : measurePerturbBilin hadm (s n - u) (s n - u) =
      Q.form (⟨(s n).1, measurePerturbDomain_mem_domain (s n)⟩ -
          ⟨u.1, measurePerturbDomain_mem_domain u⟩)
        (⟨(s n).1, measurePerturbDomain_mem_domain (s n)⟩ -
          ⟨u.1, measurePerturbDomain_mem_domain u⟩) +
      inner ℝ (measurePerturbL2 (s n - u)) (measurePerturbL2 (s n - u)) := rfl
  rw [hsH_sq, hsL_sq, hbil]; ring

/-- The explicit closed Markov form `Q_{O, μ}` associated with an admissible pair `(O, μ)` for a
regular Dirichlet form `Q` (`[Sto92, Thm 1.2]`, `[SV96, Prop 1.1]`). -/
def measurePerturbClosedForm [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
    [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q)
    (O : Opens X) (μ : Measure O) (hadm : IsAdmissiblePair Q O μ) : ClosedMarkovForm m where
  domain := measurePerturbDomain Q O μ
  form := measurePerturbBilin hadm
  symm := measurePerturbBilin_symm hadm
  nonneg := measurePerturbBilin_nonneg hadm
  complete := measurePerturbBilin_complete hreg hadm
  markov u :=
    let uc : Lp ℝ 2 m := unitCutoffLp (u : Lp ℝ 2 m)
    let h := measurePerturb_normal_contraction_aux hadm u unitCutoff_zero abs_unitCutoff_sub_le
      (unitCutoffLp_coeFn (u : Lp ℝ 2 m))
    ⟨⟨uc, h.1⟩, unitCutoffLp_coeFn (u : Lp ℝ 2 m), h.2⟩

@[simp]
theorem measurePerturbClosedForm_domain [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    (hadm : IsAdmissiblePair Q O μ) :
    (measurePerturbClosedForm Q hreg O μ hadm).domain = measurePerturbDomain Q O μ := by
  unfold measurePerturbClosedForm; rfl

theorem measurePerturbClosedForm_form_eq [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    (hadm : IsAdmissiblePair Q O μ)
    (u v : (measurePerturbClosedForm Q hreg O μ hadm).domain)
    {hu : (u : Lp ℝ 2 m) ∈ Q.domain} {hv : (v : Lp ℝ 2 m) ∈ Q.domain}
    {f g : X → ℝ} (hf : IsQuasiContinuous Q f) (hg : IsQuasiContinuous Q g)
    (huf : (u : X → ℝ) =ᵐ[m] f) (hvg : (v : X → ℝ) =ᵐ[m] g) :
    (measurePerturbClosedForm Q hreg O μ hadm).form u v =
      Q.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ + ∫ x : O, f x.1 * g x.1 ∂μ := by
  change Q.form ⟨u.1, measurePerturbDomain_mem_domain ⟨u.1, _⟩⟩
      ⟨v.1, measurePerturbDomain_mem_domain ⟨v.1, _⟩⟩ +
    inner ℝ (measurePerturbL2 ⟨u.1, _⟩) (measurePerturbL2 ⟨v.1, _⟩) = _
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [measurePerturbL2_eq_of_rep hadm ⟨u.1, _⟩ hf huf,
    measurePerturbL2_eq_of_rep hadm ⟨v.1, _⟩ hg hvg] with x h1 h2
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, h1, h2, mul_comm]

theorem measurePerturbClosedForm_form_self [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    (hadm : IsAdmissiblePair Q O μ)
    (u : (measurePerturbClosedForm Q hreg O μ hadm).domain)
    {hu : (u : Lp ℝ 2 m) ∈ Q.domain} {f : X → ℝ} (hf : IsQuasiContinuous Q f)
    (huf : (u : X → ℝ) =ᵐ[m] f) :
    (measurePerturbClosedForm Q hreg O μ hadm).form u u =
      Q.form ⟨u.1, hu⟩ ⟨u.1, hu⟩ + ∫ x : O, f x.1 ^ 2 ∂μ := by
  simpa only [sq] using
    measurePerturbClosedForm_form_eq Q hreg O μ hadm u u hf hf huf huf

theorem prePerturbDomain_le_measurePerturbDomain [T2Space X] [IsFiniteMeasureOnCompacts m]
    (Q : DirichletForm m) (O : Opens X) (μ : Measure O) [IsFiniteMeasureOnCompacts μ] :
    prePerturbDomain Q O ≤ measurePerturbDomain Q O μ := by
  rintro u ⟨φ, hφD, hφO, rfl⟩
  refine ⟨hφD, φ, IsQuasiContinuous.of_continuous Q φ.continuous, toLpOfCc_coeFn m φ, ?_, ?_⟩
  · rw [quasiEverywhere_iff]
    refine (IsPolar.empty Q).subset fun x hx ↦ ?_
    simp only [mem_ofPred_eq, not_imp] at hx
    exact False.elim (hx.2 (image_eq_zero_of_notMem_tsupport fun hmem ↦ hx.1 (hφO hmem)))
  · simpa only [sq] using integrable_mul_of_tsupport_subset μ hφO φ

theorem prePerturbForm_eq_measurePerturbClosedForm [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] [m.Regular] [m.IsOpenPosMeasure]
    (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    [IsFiniteMeasureOnCompacts μ] (hadm : IsAdmissiblePair Q O μ)
    (u v : prePerturbDomain Q O) :
    prePerturbForm Q O μ u v =
      (measurePerturbClosedForm Q hreg O μ hadm).form
        ⟨u.1, (measurePerturbClosedForm_domain Q hreg O μ hadm).symm ▸
          prePerturbDomain_le_measurePerturbDomain Q O μ u.2⟩
        ⟨v.1, (measurePerturbClosedForm_domain Q hreg O μ hadm).symm ▸
          prePerturbDomain_le_measurePerturbDomain Q O μ v.2⟩ := by
  have hu := (prePerturbCc_spec u).2.2
  have hv := (prePerturbCc_spec v).2.2
  have huD : (u : Lp ℝ 2 m) ∈ Q.domain := prePerturbCc_mem_domain u
  have hvD : (v : Lp ℝ 2 m) ∈ Q.domain := prePerturbCc_mem_domain v
  rw [prePerturbForm_def Q O μ hu hv (prePerturbCc_spec u).1 (prePerturbCc_spec v).1]
  have huf : (u.1 : X → ℝ) =ᵐ[m] prePerturbCc u := by
    rw [← hu]; exact toLpOfCc_coeFn m (prePerturbCc u)
  have hvg : (v.1 : X → ℝ) =ᵐ[m] prePerturbCc v := by
    rw [← hv]; exact toLpOfCc_coeFn m (prePerturbCc v)
  rw [measurePerturbClosedForm_form_eq Q hreg O μ hadm _ _ (hu := huD) (hv := hvD)
    (IsQuasiContinuous.of_continuous Q (prePerturbCc u).continuous)
    (IsQuasiContinuous.of_continuous Q (prePerturbCc v).continuous) huf hvg]
  have hQ1 : (⟨toLpOfCc m (prePerturbCc u), (prePerturbCc_spec u).1⟩ : Q.domain) = ⟨u.1, huD⟩ :=
    Subtype.ext hu
  have hQ2 : (⟨toLpOfCc m (prePerturbCc v), (prePerturbCc_spec v).1⟩ : Q.domain) = ⟨v.1, hvD⟩ :=
    Subtype.ext hv
  rw [hQ1, hQ2]; rfl

/-- Normal-contraction stability of `measurePerturbClosedForm`. -/
theorem measurePerturbClosedForm_normal_contraction [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] [m.Regular] [m.IsOpenPosMeasure]
    (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    (hadm : IsAdmissiblePair Q O μ)
    (u : (measurePerturbClosedForm Q hreg O μ hadm).domain)
    {T : ℝ → ℝ} (hT0 : T 0 = 0) (hTlip : ∀ x y : ℝ, |T x - T y| ≤ |x - y|)
    {v : Lp ℝ 2 m} (hv : (v : X → ℝ) =ᵐ[m] fun x ↦ T ((u : Lp ℝ 2 m) x)) :
    ∃ hvD : v ∈ (measurePerturbClosedForm Q hreg O μ hadm).domain,
      (measurePerturbClosedForm Q hreg O μ hadm).form ⟨v, hvD⟩ ⟨v, hvD⟩ ≤
        (measurePerturbClosedForm Q hreg O μ hadm).form u u := by
  have hu' : (u : Lp ℝ 2 m) ∈ measurePerturbDomain Q O μ := by
    rw [← measurePerturbClosedForm_domain Q hreg O μ hadm]; exact u.2
  obtain ⟨hvD, hle⟩ := measurePerturb_normal_contraction_aux hadm ⟨u.1, hu'⟩ hT0 hTlip hv
  have hvD' : v ∈ (measurePerturbClosedForm Q hreg O μ hadm).domain := by
    rw [measurePerturbClosedForm_domain]; exact hvD
  refine ⟨hvD', ?_⟩
  unfold measurePerturbClosedForm
  exact hle

end MeasurePerturbationDomainAndForm

end DirichletForm

end Analysis

