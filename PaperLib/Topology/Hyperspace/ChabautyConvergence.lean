/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Hyperspace.Chabauty

import PaperLib.Topology.Hyperspace.CompactLimits
import Mathlib.Topology.Sequences

/-!
# Sequential Kuratowski–Painlevé Convergence and Chabauty Dynamical Flows

Sequential Kuratowski–Painlevé convergence criteria in `TopologicalSpace.ChabautyCloseds Y` over
first-countable locally compact spaces (in both eventually-in and everywhere-in forms, and for
arbitrary divergent index sequences `Tendsto φ atTop atTop`), continuous right-inverse translation
on closed subsets of locally compact topological groups, and the dynamical Chabauty flow space
`TopologicalSpace.ChabautyFlow G` together with its compact metrizable orbit-closure subflows
`TopologicalSpace.ChabautyFlow.orbitClosure`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `TopologicalSpace.ChabautyCloseds.rightInvTranslate`: right-inverse translation
  `(g, P) ↦ P * g⁻¹ = (· * g) ⁻¹' P` on `ChabautyCloseds G`.
- `TopologicalSpace.ChabautyFlow`: dynamical Chabauty flow space of closed subsets of a
  topological group `G` equipped with the Chabauty–Fell topology and right-inverse translation.
- `TopologicalSpace.ChabautyFlow.homeomorphChabautyCloseds`: canonical homeomorphism
  `ChabautyFlow G ≃ₜ ChabautyCloseds G`.
- `TopologicalSpace.ChabautyFlow.orbitClosureSet`, `TopologicalSpace.ChabautyFlow.orbitClosure`:
  orbit-closure subflow `closure (MulAction.orbit G P₀)` in `ChabautyFlow G`.
- `TopologicalSpace.ChabautyFlow.nonnegRay`: the closed nonnegative ray in
  `ChabautyFlow (Multiplicative ℝ)`.

## Main results

- `TopologicalSpace.ChabautyCloseds.tendsto_atTop_iff_kuratowski_tendsto`,
  `TopologicalSpace.ChabautyCloseds.tendsto_atTop_iff_kuratowski`,
  `TopologicalSpace.ChabautyCloseds.tendsto_atTop_iff_kuratowski_of_nonempty`: sequential
  Kuratowski–Painlevé convergence criteria on `ChabautyCloseds Y`.
- `TopologicalSpace.ChabautyCloseds.continuous_rightInvTranslate_const`,
  `TopologicalSpace.ChabautyCloseds.continuous_rightInvTranslate`: continuity of translation for a
  fixed element and joint continuity on locally compact topological groups.
- `TopologicalSpace.ChabautyFlow.instCompactSpace`, `TopologicalSpace.ChabautyFlow.instT2Space`,
  `TopologicalSpace.ChabautyFlow.instSecondCountableTopology`,
  `TopologicalSpace.ChabautyFlow.instMetrizableSpace`,
  `TopologicalSpace.ChabautyFlow.instMulAction`,
  `TopologicalSpace.ChabautyFlow.instContinuousSMul`: compactness, Hausdorffness, second
  countability, metrizability, and continuous `G`-action on `ChabautyFlow G` (and on
  `ChabautyFlow.orbitClosure P₀`).
- `TopologicalSpace.ChabautyFlow.tendsto_atTop_iff_kuratowski_tendsto`,
  `TopologicalSpace.ChabautyFlow.tendsto_atTop_iff_kuratowski`,
  `TopologicalSpace.ChabautyFlow.tendsto_atTop_iff_kuratowski_of_nonempty`: sequential
  Kuratowski–Painlevé convergence criteria on `ChabautyFlow G`.
- `TopologicalSpace.ChabautyFlow.tendsto_neg_nat_smul_nonnegRay_bot`,
  `TopologicalSpace.ChabautyFlow.tendsto_nat_smul_nonnegRay_top`,
  `TopologicalSpace.ChabautyFlow.nontrivial_orbitClosure_nonnegRay`: Kuratowski–Painlevé
  convergence and nontriviality witnesses on `Multiplicative ℝ`.

## References

- C. Chabauty, *Limite d'ensembles et géométrie des nombres*, Bull. Soc. Math. France **78**
  (1950), 143–151, `doi:10.24033/bsmf.1412`.
- J. M. G. Fell, *A Hausdorff Topology for the Closed Subsets of a Locally Compact Non-Hausdorff
  Space*, Proc. Amer. Math. Soc. **13** (1962), 472–476, `doi:10.1090/s0002-9939-1962-0139135-6`.
- G. Beer, *Topologies on Closed and Closed Convex Sets*, Mathematics and its Applications, Vol.
  268, Kluwer Academic Publishers, 1993, `doi:10.1007/978-94-015-8149-3`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften, Vol. 317, Springer, 1998, `doi:10.1007/978-3-642-02431-3`.
- M. R. Bridson, P. de la Harpe, and V. Kleptsyn, *The Chabauty space of closed subgroups of the
  three-dimensional Heisenberg group*, Pacific J. Math. **240** (2009), 1–48,
  `doi:10.2140/pjm.2009.240.1`.

## Tags

Chabauty–Fell topology, Kuratowski–Painlevé convergence, Chabauty flow, orbit closure
-/

public section

open Filter Function Set Topology

private lemma exists_isOpen_prod_of_mem_open {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {S : Set (A × B)} (hS : IsOpen S) {a : A} {b : B} (hab : (a, b) ∈ S) :
    ∃ (U : Set A) (V : Set B), IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
      ∀ x ∈ U, ∀ y ∈ V, (x, y) ∈ S := by
  obtain ⟨U, V, hU, ha, hV, hb, hUV⟩ := mem_nhds_prod_iff'.mp (hS.mem_nhds hab)
  exact ⟨U, V, hU, ha, hV, hb, fun x hx y hy ↦ hUV (mk_mem_prod hx hy)⟩

namespace TopologicalSpace

namespace ChabautyCloseds

/-! ### Sequential Kuratowski–Painlevé convergence criteria -/

section KuratowskiPainleve

variable {Y : Type*} [TopologicalSpace Y]

private lemma kuratowski_upper_of_tendsto [LocallyCompactSpace Y]
    {P : ℕ → ChabautyCloseds Y} {F : ChabautyCloseds Y}
    (hmiss : ∀ K : Set Y, IsCompact K → Disjoint (F : Set Y) K →
      ∀ᶠ n in atTop, Disjoint (P n : Set Y) K)
    {φ : ℕ → ℕ} {x : ℕ → Y} {y : Y} (hφ : Tendsto φ atTop atTop)
    (hx : Tendsto x atTop (𝓝 y)) (hxP : ∀ k, x k ∈ P (φ k)) :
    y ∈ F := by
  by_contra hyF
  obtain ⟨K, hK, hyInt, hKcompl⟩ := exists_compact_subset F.isClosed.isOpen_compl hyF
  have hFK : Disjoint (F : Set Y) K := disjoint_compl_right.mono_right hKcompl
  have hev_disj : ∀ᶠ k in atTop, Disjoint (P (φ k) : Set Y) K :=
    hφ.eventually (hmiss K hK hFK)
  have hev_mem : ∀ᶠ k in atTop, x k ∈ interior K :=
    hx.eventually (isOpen_interior.mem_nhds hyInt)
  obtain ⟨k, hdisj, hkInt⟩ := (hev_disj.and hev_mem).exists
  exact Disjoint.notMem_of_mem_left hdisj (hxP k) (interior_subset hkInt)

private lemma miss_of_kuratowski_upper [FirstCountableTopology Y]
    {P : ℕ → ChabautyCloseds Y} {F : ChabautyCloseds Y}
    (h1 : ∀ (φ : ℕ → ℕ) (x : ℕ → Y) (y : Y),
      StrictMono φ → Tendsto x atTop (𝓝 y) → (∀ k, x k ∈ P (φ k)) → y ∈ F)
    {K : Set Y} (hK : IsCompact K) (hFK : Disjoint (F : Set Y) K) :
    ∀ᶠ n in atTop, Disjoint (P n : Set Y) K := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ((P n : Set Y) ∩ K).Nonempty := by
    simpa only [not_eventually, Set.not_disjoint_iff_nonempty_inter] using hnot
  have hex : ∀ m : ℕ, ∃ n ≥ m, ((P n : Set Y) ∩ K).Nonempty :=
    Filter.frequently_atTop.mp hfreq
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
  have hφ_step : ∀ k, φ k < φ (k + 1) := fun k ↦ (hex (φ k + 1)).choose_spec.1
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ hφ_step
  have hPK : ∀ k, ((P (φ k) : Set Y) ∩ K).Nonempty := fun k ↦ by
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ k => exact (hex (φ k + 1)).choose_spec.2
  let z : ℕ → Y := fun k ↦ (hPK k).some
  have hzK : ∀ k, z k ∈ K := fun k ↦ (hPK k).some_mem.2
  obtain ⟨y, hyK, ψ, hψ, hy_tendsto⟩ := hK.tendsto_subseq hzK
  have hyF : y ∈ F :=
    h1 (φ ∘ ψ) (z ∘ ψ) y (hφ.comp hψ) hy_tendsto fun k ↦ (hPK (ψ k)).some_mem.1
  exact Disjoint.notMem_of_mem_left hFK hyF hyK

private lemma hit_iff_kuratowski_lower [FirstCountableTopology Y]
    {P : ℕ → ChabautyCloseds Y} {F : ChabautyCloseds Y} :
    (∀ U : Set Y, IsOpen U → ((F : Set Y) ∩ U).Nonempty →
      ∀ᶠ n in atTop, ((P n : Set Y) ∩ U).Nonempty) ↔
    (∀ y ∈ F, ∃ x : ℕ → Y, Tendsto x atTop (𝓝 y) ∧ ∀ᶠ n in atTop, x n ∈ P n) := by
  constructor
  · intro hhit y hyF
    have hy_liminf : y ∈ seqSetLiminf (fun n ↦ (P n : Set Y)) := by
      rw [mem_seqSetLiminf_iff]
      intro U hU
      obtain ⟨V, hVU, hVopen, hyV⟩ := _root_.mem_nhds_iff.mp hU
      exact (hhit V hVopen ⟨y, hyF, hyV⟩).mono fun n ⟨z, hzP, hzV⟩ ↦ ⟨z, hVU hzV, hzP⟩
    exact mem_seqSetLiminf_iff_exists_tendsto.mp hy_liminf
  · intro h2 U hU ⟨y, hyF, hyU⟩
    obtain ⟨x, hx_tendsto, hxP⟩ := h2 y hyF
    exact ((hx_tendsto.eventually (hU.mem_nhds hyU)).and hxP).mono
      fun n ⟨hnU, hnP⟩ ↦ ⟨x n, hnP, hnU⟩

/-- **Sequential Kuratowski–Painlevé convergence in `ChabautyCloseds Y` (arbitrary divergent
subsequences)**: over a locally compact first-countable space `Y`, `P n → F` in `ChabautyCloseds Y`
iff (1) every limit point of a sequence `x k ∈ P (φ k)` with `φ k → ∞` lies in `F`, and
(2) every `y ∈ F` is the limit of a sequence `x n` eventually in `P n`. -/
theorem tendsto_atTop_iff_kuratowski_tendsto [LocallyCompactSpace Y] [FirstCountableTopology Y]
    {P : ℕ → ChabautyCloseds Y} {F : ChabautyCloseds Y} :
    Tendsto P atTop (𝓝 F) ↔
      (∀ (φ : ℕ → ℕ) (x : ℕ → Y) (y : Y),
        Tendsto φ atTop atTop → Tendsto x atTop (𝓝 y) → (∀ k, x k ∈ P (φ k)) → y ∈ F) ∧
      (∀ y ∈ F, ∃ x : ℕ → Y, Tendsto x atTop (𝓝 y) ∧ ∀ᶠ n in atTop, x n ∈ P n) := by
  rw [tendsto_nhds_iff, hit_iff_kuratowski_lower]
  refine and_congr ⟨fun hmiss φ x y hφ hx hxP ↦ kuratowski_upper_of_tendsto hmiss hφ hx hxP,
    fun h1 K hK hFK ↦ miss_of_kuratowski_upper
      (fun φ x y hφ hx hxP ↦ h1 φ x y hφ.tendsto_atTop hx hxP) hK hFK⟩ Iff.rfl

/-- **Sequential Kuratowski–Painlevé convergence in `ChabautyCloseds Y` (strictly monotone
subsequences)**: over a locally compact first-countable space `Y`, `P n → F` in `ChabautyCloseds Y`
iff (1) every limit point of a subsequence `x k ∈ P (φ k)` (`StrictMono φ`) lies in `F`, and
(2) every `y ∈ F` is the limit of a sequence `x n` eventually in `P n`. -/
theorem tendsto_atTop_iff_kuratowski [LocallyCompactSpace Y] [FirstCountableTopology Y]
    {P : ℕ → ChabautyCloseds Y} {F : ChabautyCloseds Y} :
    Tendsto P atTop (𝓝 F) ↔
      (∀ (φ : ℕ → ℕ) (x : ℕ → Y) (y : Y),
        StrictMono φ → Tendsto x atTop (𝓝 y) → (∀ k, x k ∈ P (φ k)) → y ∈ F) ∧
      (∀ y ∈ F, ∃ x : ℕ → Y, Tendsto x atTop (𝓝 y) ∧ ∀ᶠ n in atTop, x n ∈ P n) := by
  rw [tendsto_nhds_iff, hit_iff_kuratowski_lower]
  exact and_congr
    ⟨fun hmiss φ x y hφ hx hxP ↦ kuratowski_upper_of_tendsto hmiss hφ.tendsto_atTop hx hxP,
      fun h1 K hK hFK ↦ miss_of_kuratowski_upper h1 hK hFK⟩ Iff.rfl

/-- **Sequential Kuratowski–Painlevé convergence for sequences of nonempty closed sets**: when
every `P n` is nonempty, condition (2) strengthens to `∀ n, x n ∈ P n`. -/
theorem tendsto_atTop_iff_kuratowski_of_nonempty [LocallyCompactSpace Y]
    [FirstCountableTopology Y] {P : ℕ → ChabautyCloseds Y}
    (hP : ∀ n, (P n : Set Y).Nonempty) {F : ChabautyCloseds Y} :
    Tendsto P atTop (𝓝 F) ↔
      (∀ (φ : ℕ → ℕ) (x : ℕ → Y) (y : Y),
        StrictMono φ → Tendsto x atTop (𝓝 y) → (∀ k, x k ∈ P (φ k)) → y ∈ F) ∧
      (∀ y ∈ F, ∃ x : ℕ → Y, Tendsto x atTop (𝓝 y) ∧ ∀ n, x n ∈ P n) := by
  classical
  rw [tendsto_atTop_iff_kuratowski]
  refine and_congr Iff.rfl (forall₂_congr fun y _ ↦ ?_)
  refine ⟨fun ⟨x, hx, hxP⟩ ↦ ?_, fun ⟨x, hx, hxP⟩ ↦ ⟨x, hx, Eventually.of_forall hxP⟩⟩
  refine ⟨fun n ↦ if x n ∈ P n then x n else (hP n).some, ?_, fun n ↦ ?_⟩
  · exact hx.congr' (hxP.mono fun n hn ↦ by dsimp only; split_ifs; rfl)
  · dsimp only; split_ifs with h
    · exact h
    · exact (hP n).some_mem

end KuratowskiPainleve

/-! ### Right-inverse translation on closed subsets of a topological group -/

section RightInvTranslate

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- Right-inverse translation `g • P = P * g⁻¹ = (· * g) ⁻¹' P` on `ChabautyCloseds G`. -/
@[expose] def rightInvTranslate (g : G) (P : ChabautyCloseds G) : ChabautyCloseds G :=
  ⟨⟨(· * g) ⁻¹' (P : Set G), P.isClosed.preimage (continuous_mul_const g)⟩⟩

/-- Definitional unfolding of `ChabautyCloseds.rightInvTranslate`. -/
theorem rightInvTranslate_def (g : G) (P : ChabautyCloseds G) :
    rightInvTranslate g P =
      ⟨⟨(· * g) ⁻¹' (P : Set G), P.isClosed.preimage (continuous_mul_const g)⟩⟩ := rfl

/-- Underlying carrier set of `rightInvTranslate g P`. -/
@[simp, grind =]
theorem coe_rightInvTranslate (g : G) (P : ChabautyCloseds G) :
    (rightInvTranslate g P : Set G) = (· * g) ⁻¹' (P : Set G) := rfl

/-- Membership characterization for `rightInvTranslate g P`: `x ∈ rightInvTranslate g P ↔
x * g ∈ P`. -/
@[simp, grind =]
theorem mem_rightInvTranslate_iff {g : G} {P : ChabautyCloseds G} {x : G} :
    x ∈ rightInvTranslate g P ↔ x * g ∈ P := Iff.rfl

/-- Image formula `(rightInvTranslate g P : Set G) = (· * g⁻¹) '' (P : Set G)`. -/
theorem coe_rightInvTranslate_eq_image_mul_inv (g : G) (P : ChabautyCloseds G) :
    (rightInvTranslate g P : Set G) = (· * g⁻¹) '' (P : Set G) := by
  ext x
  simp only [coe_rightInvTranslate, mem_preimage, SetLike.mem_coe, mem_image]
  refine ⟨fun hx ↦ ⟨x * g, hx, by simp⟩, ?_⟩
  rintro ⟨y, hyP, rfl⟩
  simpa using hyP

/-- Identity law `rightInvTranslate 1 P = P`. -/
@[simp, grind =]
theorem rightInvTranslate_one (P : ChabautyCloseds G) : rightInvTranslate 1 P = P := by
  ext x; simp

/-- Left-action composition law `rightInvTranslate (g₁ * g₂) P = rightInvTranslate g₁
(rightInvTranslate g₂ P)`. -/
@[simp, grind =]
theorem rightInvTranslate_mul (g₁ g₂ : G) (P : ChabautyCloseds G) :
    rightInvTranslate (g₁ * g₂) P = rightInvTranslate g₁ (rightInvTranslate g₂ P) := by
  ext x; simp [mul_assoc]

end RightInvTranslate

section RightInvTranslateContinuous

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Continuity of `P ↦ rightInvTranslate g P` for a fixed `g : G` in a topological group. -/
theorem continuous_rightInvTranslate_const (g : G) :
    Continuous (rightInvTranslate g : ChabautyCloseds G → ChabautyCloseds G) := by
  rw [continuous_iff_continuousAt]
  intro P₀
  rw [ContinuousAt, tendsto_nhds_iff]
  refine ⟨fun K hK hDisj ↦ ?_, fun U hU ⟨x₀, hx₀P, hx₀U⟩ ↦ ?_⟩
  · have hKg : IsCompact ((· * g) '' K) := hK.image (continuous_mul_const g)
    have hDisj' : Disjoint (P₀ : Set G) ((· * g) '' K) := by
      rw [disjoint_right]
      rintro y ⟨x, hxK, rfl⟩ hyP
      exact Disjoint.notMem_of_mem_left hDisj hyP hxK
    filter_upwards [(isOpen_chabautyMiss hKg).mem_nhds hDisj'] with P hPK
    rw [coe_rightInvTranslate, disjoint_right]
    rintro x hxK hxP
    exact Disjoint.notMem_of_mem_left hPK hxP ⟨x, hxK, rfl⟩
  · have hUg : IsOpen ((· * g⁻¹) ⁻¹' U) := hU.preimage (continuous_mul_const g⁻¹)
    have hmem : ((P₀ : Set G) ∩ (· * g⁻¹) ⁻¹' U).Nonempty :=
      ⟨x₀ * g, hx₀P, by simpa using hx₀U⟩
    filter_upwards [(isOpen_chabautyHit hUg).mem_nhds hmem] with P ⟨y, hyP, hyU⟩
    exact ⟨y * g⁻¹, by simpa using hyP, hyU⟩

/-- **Joint continuity of right-inverse translation on `ChabautyCloseds G`**: when `G` is a locally
compact topological group, `(g, P) ↦ rightInvTranslate g P` is jointly continuous. -/
theorem continuous_rightInvTranslate [LocallyCompactSpace G] :
    Continuous (fun p : G × ChabautyCloseds G ↦ rightInvTranslate p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, P₀⟩
  rw [ContinuousAt, tendsto_nhds_iff]
  constructor
  · -- Step 1: Miss-set continuity at `(g₀, P₀)`.
    intro K hK hDisj
    have hsub : ∀ k ∈ K, k * g₀ ∈ (P₀ : Set G)ᶜ := fun k hk hkP₀ ↦
      Disjoint.notMem_of_mem_left hDisj hkP₀ hk
    have hmul_cont : Continuous (fun p : G × G ↦ p.2 * p.1) :=
      continuous_snd.mul continuous_fst
    have hloc : ∀ k : K, ∃ (V W L : Set G), IsOpen V ∧ g₀ ∈ V ∧ IsOpen W ∧ (k : G) ∈ W ∧
        IsCompact L ∧ L ⊆ (P₀ : Set G)ᶜ ∧ ∀ g ∈ V, ∀ x ∈ W, x * g ∈ L := by
      intro ⟨k, hk⟩
      obtain ⟨L, hLcomp, hkInt, hLcompl⟩ :=
        exists_compact_subset P₀.isClosed.isOpen_compl (hsub k hk)
      obtain ⟨V, W, hVopen, hg₀V, hWopen, hkW, hVWL⟩ :=
        exists_isOpen_prod_of_mem_open (isOpen_interior.preimage hmul_cont) hkInt
      exact ⟨V, W, L, hVopen, hg₀V, hWopen, hkW, hLcomp, hLcompl,
        fun g hg x hx ↦ interior_subset (hVWL g hg x hx)⟩
    choose V W L hVopen hg₀V hWopen hkW hLcomp hLcompl hVWL using hloc
    obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover W hWopen
      (fun z hzK ↦ mem_iUnion.mpr ⟨⟨z, hzK⟩, hkW ⟨z, hzK⟩⟩)
    let V₀ : Set G := ⋂ k ∈ (t : Set K), V k
    have hV₀_open : IsOpen V₀ := t.finite_toSet.isOpen_biInter fun k _ ↦ hVopen k
    have hg₀V₀ : g₀ ∈ V₀ := mem_iInter₂.mpr fun k _ ↦ hg₀V k
    let L₀ : Set G := ⋃ k ∈ (t : Set K), L k
    have hL₀_comp : IsCompact L₀ := t.finite_toSet.isCompact_biUnion fun k _ ↦ hLcomp k
    have hP₀L₀ : P₀ ∈ chabautyMiss L₀ := by
      rw [mem_chabautyMiss, disjoint_right]
      intro z hzL₀ hzP₀
      obtain ⟨k, -, hzL⟩ := mem_iUnion₂.mp hzL₀
      exact hLcompl k hzL hzP₀
    have hΩ_nhds : V₀ ×ˢ chabautyMiss L₀ ∈ 𝓝 (g₀, P₀) :=
      (hV₀_open.prod (isOpen_chabautyMiss hL₀_comp)).mem_nhds ⟨hg₀V₀, hP₀L₀⟩
    filter_upwards [hΩ_nhds] with ⟨g, P⟩ ⟨hgV₀, hPL₀⟩
    rw [coe_rightInvTranslate, disjoint_right]
    intro x hxK hxgP
    obtain ⟨k, hkt, hxW⟩ := mem_iUnion₂.mp (ht_sub hxK)
    have hxLk : x * g ∈ L₀ :=
      mem_iUnion₂.mpr ⟨k, hkt, hVWL k g (mem_iInter₂.mp hgV₀ k hkt) x hxW⟩
    exact Disjoint.notMem_of_mem_left hPL₀ hxgP hxLk
  · -- Step 2: Hit-set continuity at `(g₀, P₀)`.
    intro U hU ⟨x₀, hx₀P, hx₀U⟩
    rw [coe_rightInvTranslate, mem_preimage, SetLike.mem_coe] at hx₀P
    let y₀ : G := x₀ * g₀
    have hy₀U : y₀ * g₀⁻¹ ∈ U := by simpa [y₀] using hx₀U
    obtain ⟨V, W, hVopen, hg₀V, hWopen, hy₀W, hVWU⟩ := exists_isOpen_prod_of_mem_open
      (hU.preimage (continuous_snd.mul continuous_fst.inv)) hy₀U
    have hΩ_nhds : V ×ˢ chabautyHit W ∈ 𝓝 (g₀, P₀) :=
      (hVopen.prod (isOpen_chabautyHit hWopen)).mem_nhds ⟨hg₀V, y₀, hx₀P, hy₀W⟩
    filter_upwards [hΩ_nhds] with ⟨g, P⟩ ⟨hgV, y, hyP, hyW⟩
    refine ⟨y * g⁻¹, ?_, hVWU g hgV y hyW⟩
    rw [coe_rightInvTranslate, mem_preimage, SetLike.mem_coe]
    simpa using hyP

end RightInvTranslateContinuous

end ChabautyCloseds

/-! ### Dynamical Chabauty flow space and orbit-closure subflows -/

/-- The dynamical **Chabauty flow space** `ChabautyFlow G` of closed subsets of a topological
group `G` equipped with the Chabauty–Fell topology and continuous right-inverse translation
action `g • P = P * g⁻¹`. -/
@[ext]
structure ChabautyFlow (G : Type*) [Group G] [TopologicalSpace G] [ContinuousMul G] where
  /-- The underlying closed subset in `ChabautyCloseds G`. -/
  toChabautyCloseds : ChabautyCloseds G

namespace ChabautyFlow

section BasicTopology

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- `SetLike` instance identifying `P : ChabautyFlow G` with its underlying closed subset of `G`. -/
instance instSetLike : SetLike (ChabautyFlow G) G where
  coe P := (P.toChabautyCloseds : Set G)
  coe_injective P₁ P₂ h := by cases P₁; cases P₂; congr; exact SetLike.coe_injective h

/-- Coercion of `P.toChabautyCloseds` to `Set G` coincides with coercion of `P`. -/
@[simp, grind =]
theorem coe_toChabautyCloseds (P : ChabautyFlow G) : (P.toChabautyCloseds : Set G) = P := rfl

/-- Coercion of `⟨C⟩ : ChabautyFlow G` to `Set G`. -/
@[simp, grind =]
theorem coe_mk (C : ChabautyCloseds G) : ((⟨C⟩ : ChabautyFlow G) : Set G) = C := rfl

/-- Membership characterization for `⟨C⟩ : ChabautyFlow G`. -/
@[simp, grind =]
theorem mem_mk {C : ChabautyCloseds G} {g : G} : g ∈ (⟨C⟩ : ChabautyFlow G) ↔ g ∈ C := Iff.rfl

/-- Recovering `toChabautyCloseds` from `ChabautyFlow.mk`. -/
theorem toChabautyCloseds_mk (C : ChabautyCloseds G) :
    (⟨C⟩ : ChabautyFlow G).toChabautyCloseds = C := rfl

/-- Every element of `ChabautyFlow G` is a closed subset of `G`. -/
theorem isClosed (P : ChabautyFlow G) : IsClosed (P : Set G) := P.toChabautyCloseds.isClosed

/-- `ChabautyFlow.toChabautyCloseds` is injective. -/
theorem toChabautyCloseds_injective :
    Injective (toChabautyCloseds : ChabautyFlow G → ChabautyCloseds G) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : ChabautyCloseds G → Set G) h)

/-- Default element of `ChabautyFlow G`, given by `⟨⊥⟩`. -/
instance instInhabited : Inhabited (ChabautyFlow G) := ⟨⟨⊥⟩⟩

/-- `ChabautyFlow G` is nontrivial whenever `G` is a group (witnessed by `⟨⊥⟩ ≠ ⟨⊤⟩`). -/
instance instNontrivial : Nontrivial (ChabautyFlow G) :=
  ⟨⟨⟨⊥⟩, ⟨⊤⟩, fun h ↦
    ChabautyCloseds.notMem_bot (1 : G) (by rw [← mem_mk, h]; exact ChabautyCloseds.mem_top _)⟩⟩

/-- Chabauty–Fell topology on `ChabautyFlow G` induced from `ChabautyCloseds G`. -/
instance instTopologicalSpace : TopologicalSpace (ChabautyFlow G) :=
  TopologicalSpace.induced toChabautyCloseds inferInstance

/-- Explicit induced-topology equality on `ChabautyFlow G`. -/
theorem topologicalSpace_eq_induced :
    (inferInstance : TopologicalSpace (ChabautyFlow G)) =
      TopologicalSpace.induced toChabautyCloseds inferInstance := rfl

/-- Canonical homeomorphism `ChabautyFlow G ≃ₜ ChabautyCloseds G`. -/
@[expose] def homeomorphChabautyCloseds : ChabautyFlow G ≃ₜ ChabautyCloseds G where
  toFun P := P.toChabautyCloseds
  invFun C := ⟨C⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Forward application of `ChabautyFlow.homeomorphChabautyCloseds`. -/
@[simp, grind =]
theorem homeomorphChabautyCloseds_apply (P : ChabautyFlow G) :
    homeomorphChabautyCloseds P = P.toChabautyCloseds := rfl

/-- Inverse application of `ChabautyFlow.homeomorphChabautyCloseds`. -/
@[simp, grind =]
theorem homeomorphChabautyCloseds_symm_apply (C : ChabautyCloseds G) :
    homeomorphChabautyCloseds.symm C = ⟨C⟩ := rfl

/-- `toChabautyCloseds` is topology-inducing. -/
theorem isInducing_toChabautyCloseds :
    IsInducing (toChabautyCloseds : ChabautyFlow G → ChabautyCloseds G) := ⟨rfl⟩

/-- `toChabautyCloseds` is a topological embedding. -/
theorem isEmbedding_toChabautyCloseds :
    IsEmbedding (toChabautyCloseds : ChabautyFlow G → ChabautyCloseds G) :=
  ⟨isInducing_toChabautyCloseds, toChabautyCloseds_injective⟩

/-- `toChabautyCloseds` is continuous. -/
theorem continuous_toChabautyCloseds :
    Continuous (toChabautyCloseds : ChabautyFlow G → ChabautyCloseds G) :=
  isInducing_toChabautyCloseds.continuous

/-- Universal compactness of `ChabautyFlow G`. -/
instance instCompactSpace : CompactSpace (ChabautyFlow G) :=
  homeomorphChabautyCloseds.symm.compactSpace

/-- `ChabautyFlow G` is Hausdorff whenever `G` is locally compact. -/
instance instT2Space [LocallyCompactSpace G] : T2Space (ChabautyFlow G) :=
  isEmbedding_toChabautyCloseds.t2Space

/-- `ChabautyFlow G` is second countable when `G` is locally compact, `R1Space`, and second
countable. -/
instance instSecondCountableTopology [LocallyCompactSpace G] [R1Space G]
    [SecondCountableTopology G] : SecondCountableTopology (ChabautyFlow G) :=
  isInducing_toChabautyCloseds.secondCountableTopology

/-- `ChabautyFlow G` is metrizable when `G` is locally compact, `R1Space`, and second
countable. -/
instance instMetrizableSpace [LocallyCompactSpace G] [R1Space G] [SecondCountableTopology G] :
    MetrizableSpace (ChabautyFlow G) :=
  isEmbedding_toChabautyCloseds.metrizableSpace

/-- Sequential Kuratowski–Painlevé convergence criterion on `ChabautyFlow G`. -/
theorem tendsto_atTop_iff_kuratowski [LocallyCompactSpace G] [FirstCountableTopology G]
    {P : ℕ → ChabautyFlow G} {F : ChabautyFlow G} :
    Tendsto P atTop (𝓝 F) ↔
      (∀ (φ : ℕ → ℕ) (x : ℕ → G) (y : G),
        StrictMono φ → Tendsto x atTop (𝓝 y) → (∀ k, x k ∈ P (φ k)) → y ∈ F) ∧
      (∀ y ∈ F, ∃ x : ℕ → G, Tendsto x atTop (𝓝 y) ∧ ∀ᶠ n in atTop, x n ∈ P n) := by
  rw [isInducing_toChabautyCloseds.tendsto_nhds_iff]
  exact ChabautyCloseds.tendsto_atTop_iff_kuratowski

/-- Sequential Kuratowski–Painlevé convergence criterion on `ChabautyFlow G` for sequences of
nonempty closed sets. -/
theorem tendsto_atTop_iff_kuratowski_of_nonempty [LocallyCompactSpace G]
    [FirstCountableTopology G] {P : ℕ → ChabautyFlow G} (hP : ∀ n, (P n : Set G).Nonempty)
    {F : ChabautyFlow G} :
    Tendsto P atTop (𝓝 F) ↔
      (∀ (φ : ℕ → ℕ) (x : ℕ → G) (y : G),
        StrictMono φ → Tendsto x atTop (𝓝 y) → (∀ k, x k ∈ P (φ k)) → y ∈ F) ∧
      (∀ y ∈ F, ∃ x : ℕ → G, Tendsto x atTop (𝓝 y) ∧ ∀ n, x n ∈ P n) := by
  rw [isInducing_toChabautyCloseds.tendsto_nhds_iff]
  exact ChabautyCloseds.tendsto_atTop_iff_kuratowski_of_nonempty hP

/-- Sequential Kuratowski–Painlevé convergence criterion on `ChabautyFlow G` for arbitrary
divergent index sequences `Tendsto φ atTop atTop`. -/
theorem tendsto_atTop_iff_kuratowski_tendsto [LocallyCompactSpace G] [FirstCountableTopology G]
    {P : ℕ → ChabautyFlow G} {F : ChabautyFlow G} :
    Tendsto P atTop (𝓝 F) ↔
      (∀ (φ : ℕ → ℕ) (x : ℕ → G) (y : G),
        Tendsto φ atTop atTop → Tendsto x atTop (𝓝 y) → (∀ k, x k ∈ P (φ k)) → y ∈ F) ∧
      (∀ y ∈ F, ∃ x : ℕ → G, Tendsto x atTop (𝓝 y) ∧ ∀ᶠ n in atTop, x n ∈ P n) := by
  rw [isInducing_toChabautyCloseds.tendsto_nhds_iff]
  exact ChabautyCloseds.tendsto_atTop_iff_kuratowski_tendsto

end BasicTopology

section ActionAndOrbitClosure

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- Scalar action of `G` on `ChabautyFlow G` via right-inverse translation `g • P = P * g⁻¹`. -/
instance instSMul : SMul G (ChabautyFlow G) where
  smul g P := ⟨P.toChabautyCloseds.rightInvTranslate g⟩

/-- Underlying `ChabautyCloseds G` of `g • P`. -/
@[simp, grind =]
theorem toChabautyCloseds_smul (g : G) (P : ChabautyFlow G) :
    (g • P).toChabautyCloseds = P.toChabautyCloseds.rightInvTranslate g := rfl

/-- Underlying carrier set of `g • P` in `G`. -/
@[simp, grind =]
theorem coe_smul (g : G) (P : ChabautyFlow G) :
    ((g • P : ChabautyFlow G) : Set G) = (· * g) ⁻¹' (P : Set G) := rfl

/-- Membership characterization for `g • P`: `x ∈ g • P ↔ x * g ∈ P`. -/
@[simp, grind =]
theorem mem_smul_iff {g : G} {P : ChabautyFlow G} {x : G} :
    x ∈ g • P ↔ x * g ∈ P := Iff.rfl

/-- Left `G`-action on `ChabautyFlow G` via right-inverse translation `g • P = P * g⁻¹`. -/
instance instMulAction : MulAction G (ChabautyFlow G) where
  one_smul P := by ext x; simp
  mul_smul g₁ g₂ P := by ext x; simp [mul_assoc]

/-- Orbit-closure set `closure (MulAction.orbit G P₀)` inside `ChabautyFlow G`. -/
@[expose] def orbitClosureSet (P₀ : ChabautyFlow G) : Set (ChabautyFlow G) :=
  closure (MulAction.orbit G P₀)

/-- Definitional unfolding of `ChabautyFlow.orbitClosureSet`. -/
theorem orbitClosureSet_def (P₀ : ChabautyFlow G) :
    orbitClosureSet P₀ = closure (MulAction.orbit G P₀) := rfl

/-- Membership characterization in `ChabautyFlow.orbitClosureSet`. -/
@[grind =]
theorem mem_orbitClosureSet_iff (P₀ P : ChabautyFlow G) :
    P ∈ orbitClosureSet P₀ ↔ P ∈ closure (MulAction.orbit G P₀) := Iff.rfl

/-- Every `P₀ : ChabautyFlow G` belongs to `orbitClosureSet P₀`. -/
@[simp, grind .]
theorem self_mem_orbitClosureSet (P₀ : ChabautyFlow G) : P₀ ∈ orbitClosureSet P₀ :=
  subset_closure (MulAction.mem_orbit_self P₀)

/-- The compact metrizable orbit-closure subflow `closure (MulAction.orbit G P₀)` in
`ChabautyFlow G`. -/
abbrev orbitClosure (P₀ : ChabautyFlow G) : Type _ := orbitClosureSet P₀

/-- Default element of `orbitClosure P₀`, given by `P₀` itself. -/
instance instInhabitedOrbitClosure (P₀ : ChabautyFlow G) : Inhabited (orbitClosure P₀) :=
  ⟨⟨P₀, self_mem_orbitClosureSet P₀⟩⟩

/-- Compactness of the orbit-closure subflow `orbitClosure P₀`. -/
instance instCompactSpaceOrbitClosure (P₀ : ChabautyFlow G) : CompactSpace (orbitClosure P₀) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- Hausdorff separation of `orbitClosure P₀` when `G` is locally compact. -/
instance instT2SpaceOrbitClosure [LocallyCompactSpace G] (P₀ : ChabautyFlow G) :
    T2Space (orbitClosure P₀) :=
  IsEmbedding.subtypeVal.t2Space

/-- Second countability of `orbitClosure P₀` when `G` is locally compact, `R1Space`, and second
countable. -/
instance instSecondCountableTopologyOrbitClosure [LocallyCompactSpace G] [R1Space G]
    [SecondCountableTopology G] (P₀ : ChabautyFlow G) :
    SecondCountableTopology (orbitClosure P₀) :=
  IsInducing.subtypeVal.secondCountableTopology

/-- Metrizability of `orbitClosure P₀` when `G` is locally compact, `R1Space`, and second
countable. -/
instance instMetrizableSpaceOrbitClosure [LocallyCompactSpace G] [R1Space G]
    [SecondCountableTopology G] (P₀ : ChabautyFlow G) :
    MetrizableSpace (orbitClosure P₀) :=
  IsEmbedding.subtypeVal.metrizableSpace

end ActionAndOrbitClosure

section TopologicalGroupFlow

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Joint continuity of the `G`-action on `ChabautyFlow G` when `G` is locally compact. -/
instance instContinuousSMul [LocallyCompactSpace G] :
    ContinuousSMul G (ChabautyFlow G) where
  continuous_smul := by
    have h : (toChabautyCloseds ∘ fun p : G × ChabautyFlow G ↦ p.1 • p.2) =
        (fun p : G × ChabautyCloseds G ↦ ChabautyCloseds.rightInvTranslate p.1 p.2) ∘
          Prod.map id toChabautyCloseds := rfl
    rw [isInducing_toChabautyCloseds.continuous_iff, h]
    exact ChabautyCloseds.continuous_rightInvTranslate.comp
      (continuous_id.prodMap continuous_toChabautyCloseds)

/-- Invariance of `orbitClosureSet P₀` under the `G`-action on a topological group. -/
theorem smul_mem_orbitClosureSet (P₀ : ChabautyFlow G) (g : G)
    {P : ChabautyFlow G} (hP : P ∈ orbitClosureSet P₀) :
    g • P ∈ orbitClosureSet P₀ := by
  have hcont : Continuous (fun Q : ChabautyFlow G ↦ g • Q) :=
    isInducing_toChabautyCloseds.continuous_iff.mpr
      ((ChabautyCloseds.continuous_rightInvTranslate_const g).comp continuous_toChabautyCloseds)
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨P, hP, rfl⟩)
  rintro _ ⟨Q, ⟨x, rfl⟩, rfl⟩
  dsimp only
  rw [← mul_smul]
  exact MulAction.mem_orbit _ _

/-- Induced scalar action of `G` on the invariant subflow `orbitClosure P₀`. -/
instance instSMulOrbitClosure (P₀ : ChabautyFlow G) : SMul G (orbitClosure P₀) where
  smul g x := ⟨g • x.1, smul_mem_orbitClosureSet P₀ g x.2⟩

/-- Coercion of `g • x` from `orbitClosure P₀` to `ChabautyFlow G`. -/
@[simp, grind =]
theorem coe_smul_orbitClosure (P₀ : ChabautyFlow G) (g : G) (x : orbitClosure P₀) :
    ((g • x : orbitClosure P₀) : ChabautyFlow G) = g • (x : ChabautyFlow G) := rfl

/-- Left `G`-action on `orbitClosure P₀`. -/
instance instMulActionOrbitClosure (P₀ : ChabautyFlow G) :
    MulAction G (orbitClosure P₀) where
  one_smul x := Subtype.ext (by simp)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1)

/-- Joint continuity of the `G`-action on `orbitClosure P₀` when `G` is locally compact. -/
instance instContinuousSMulOrbitClosure [LocallyCompactSpace G]
    (P₀ : ChabautyFlow G) : ContinuousSMul G (orbitClosure P₀) where
  continuous_smul := by
    have h : (Subtype.val ∘ fun p : G × orbitClosure P₀ ↦ p.1 • p.2) =
        (fun p : G × ChabautyFlow G ↦ p.1 • p.2) ∘ Prod.map id Subtype.val := rfl
    rw [IsInducing.subtypeVal.continuous_iff, h]
    exact continuous_smul.comp (continuous_id.prodMap continuous_subtype_val)

end TopologicalGroupFlow

section Witnesses

/-- The closed nonnegative ray `{ofAdd r | 0 ≤ r}` in `ChabautyFlow (Multiplicative ℝ)`. -/
@[expose] def nonnegRay : ChabautyFlow (Multiplicative ℝ) :=
  ⟨⟨{x : Multiplicative ℝ | 0 ≤ Multiplicative.toAdd x},
    isClosed_Ici.preimage continuous_toAdd⟩⟩

/-- Membership characterization for `ChabautyFlow.nonnegRay`. -/
@[simp, grind =]
theorem mem_nonnegRay_iff {x : Multiplicative ℝ} :
    x ∈ nonnegRay ↔ 0 ≤ Multiplicative.toAdd x := Iff.rfl

/-- As `n → ∞`, translating `nonnegRay` by `ofAdd (-n)` converges to `⟨⊥⟩` (empty set) in
`ChabautyFlow (Multiplicative ℝ)` by Kuratowski–Painlevé convergence. -/
theorem tendsto_neg_nat_smul_nonnegRay_bot :
    Tendsto (fun n : ℕ ↦ Multiplicative.ofAdd (-(n : ℝ)) • nonnegRay) atTop (𝓝 ⟨⊥⟩) := by
  rw [tendsto_atTop_iff_kuratowski]
  refine ⟨fun φ x y hφ hx hxP ↦ False.elim ?_, fun y hy ↦ False.elim (by simp at hy)⟩
  have hx_tendsto : Tendsto (fun k ↦ Multiplicative.toAdd (x k)) atTop
      (𝓝 (Multiplicative.toAdd y)) :=
    continuous_toAdd.continuousAt.tendsto.comp hx
  have hlt : ∀ᶠ k in atTop, Multiplicative.toAdd (x k) < Multiplicative.toAdd y + 1 :=
    hx_tendsto.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (Multiplicative.toAdd y + 1)
  have hφ_ge : ∀ᶠ k in atTop, N ≤ φ k := hφ.tendsto_atTop.eventually (eventually_ge_atTop N)
  obtain ⟨k, hk_lt, hk_ge⟩ := (hlt.and hφ_ge).exists
  have hmem : 0 ≤ Multiplicative.toAdd (x k) + -(φ k : ℝ) := by
    simpa [mem_smul_iff] using hxP k
  have hNk : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk_ge
  linarith

/-- As `n → ∞`, translating `nonnegRay` by `ofAdd n` converges to `⟨⊤⟩` (ambient group) in
`ChabautyFlow (Multiplicative ℝ)` by Kuratowski–Painlevé convergence. -/
theorem tendsto_nat_smul_nonnegRay_top :
    Tendsto (fun n : ℕ ↦ Multiplicative.ofAdd (n : ℝ) • nonnegRay) atTop (𝓝 ⟨⊤⟩) := by
  rw [tendsto_atTop_iff_kuratowski]
  refine ⟨fun _ _ y _ _ _ ↦ by simp, fun y _ ↦ ⟨fun _ ↦ y, tendsto_const_nhds, ?_⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (-Multiplicative.toAdd y)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hn' : -Multiplicative.toAdd y ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  rw [mem_smul_iff, mem_nonnegRay_iff, toAdd_mul, toAdd_ofAdd]
  linarith

/-- Non-vacuity witness: `ChabautyFlow.orbitClosure nonnegRay` is a nontrivial compact
metrizable `Multiplicative ℝ`-flow containing both `⟨⊥⟩` and `⟨⊤⟩`. -/
theorem nontrivial_orbitClosure_nonnegRay :
    Nontrivial (orbitClosure nonnegRay) ∧
      CompactSpace (orbitClosure nonnegRay) ∧
      SecondCountableTopology (orbitClosure nonnegRay) ∧
      MetrizableSpace (orbitClosure nonnegRay) := by
  have hbot : (⟨⊥⟩ : ChabautyFlow (Multiplicative ℝ)) ∈ orbitClosureSet nonnegRay :=
    isClosed_closure.mem_of_tendsto tendsto_neg_nat_smul_nonnegRay_bot
      (Eventually.of_forall fun n ↦
        subset_closure (MulAction.mem_orbit nonnegRay (Multiplicative.ofAdd (-(n : ℝ)))))
  have htop : (⟨⊤⟩ : ChabautyFlow (Multiplicative ℝ)) ∈ orbitClosureSet nonnegRay :=
    isClosed_closure.mem_of_tendsto tendsto_nat_smul_nonnegRay_top
      (Eventually.of_forall fun n ↦
        subset_closure (MulAction.mem_orbit nonnegRay (Multiplicative.ofAdd (n : ℝ))))
  refine ⟨⟨⟨⟨⟨⊥⟩, hbot⟩, ⟨⟨⊤⟩, htop⟩, fun h ↦ ?_⟩⟩,
    inferInstance, inferInstance, inferInstance⟩
  have hmem := congrArg (fun x : orbitClosure nonnegRay ↦ (1 : Multiplicative ℝ) ∈ x.1) h
  simp at hmem

end Witnesses

end ChabautyFlow

end TopologicalSpace
