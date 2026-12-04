module

public import PaperLib.Dynamics.Monotone.Linearization

import PaperLib.Analysis.Normed.KreinRutman.Theorem
import PaperLib.Dynamics.Monotone.HyperplaneContraction
import PaperLib.Dynamics.Monotone.LimitSetDichotomy
import PaperLib.Dynamics.Monotone.SpectralDichotomy
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Smith–Thieme and Hirsch Generic Convergence for Strongly Cone-Monotone $C^1$ Semiflows

Proves the canonical Hirsch (1985, 1988) and Smith–Thieme (1991, Theorem 2.6) generic convergence
theorem (`Dynamics.hirsch_smith_generic_convergence`) from standard Lean axioms for strongly
`(K, V)`-monotone $C^1$ ODE semiflows on compact convex finite-dimensional domains with interior
strongly `(K, V)`-positive linearizations and Hirsch–Smith equilibrium regularity, together with its
ergonomic specializations (nowhere-dense non-convergent complement, extremal-or-isolated boundary
equilibria, isolated equilibria, and finite equilibrium sets).

## Proof architecture

1. **Countable jump decomposition along ordered rays**: any real interval family `[lo s, hi s]`
   satisfying `hi s₁ ≤ lo s₂` for `s₁ < s₂` has `lo s < hi s` for at most countably many `s` by
   rational interpolation (`exists_rat_btwn`), and any countable family of bounded monotone
   functions on a co-countable subset `S_good ⊆ (0, δ)` admits a two-sided continuity point
   `sStar ∈ S_good`.
2. **Separating Krein–Rutman dual-cone coordinate functionals**: combining the coercive Krein–Rutman
   dual eigenvector `φ₀ ∈ dualCone C` (`α ‖w‖ ≤ φ₀ w` on `C`) of `exp (fderiv ℝ f 0)` with shifted
   basis coordinate functionals `ψ_i = c_i • φ₀ + l_i ∈ dualCone C` yields a finite point-separating
   and convergence-detecting family in `dualCone C`.
3. **Full-dimensional generic convergence**: on `(W, ⊤, C, D₀)` with `0 ∈ interior D₀`, along any
   interior cone segment `γ s = u₀ + s • v`, either two parameters converge to the same equilibrium
   (giving an open convergent cone-interval neighborhood by `tendsto_of_cone_squeeze`) or limit sets
   strictly separate along `γ`; in the latter case, co-countably many `γ s` converge to a strictly
   increasing curve of equilibria `e_map s`, and at a two-sided continuity point `sStar` the compact
   forward-invariant order interval `[e_map (a_k), e_map (b_k)]` contracts into the
   neutral-hyperplane convergence ball of `convergentSetOn_of_invariant_subset_near_equilibrium`.
4. **Affine subspace reduction**: choosing `x₀ ∈ relInteriorAffine V D` and a continuous linear
   projection `π : E →L[ℝ] ↥V` extending the identity on `V` conjugates `(E, V, K, D, Ω, F, S)` to
   `(↥V, ⊤, K.comap V.subtype, D₀, Ω₀, f, S₀)`.

## Main declarations

- `Dynamics.hirsch_smith_generic_convergence`:
  open-and-dense convergence (`closure (interior {x : ↥D | ...}) = Set.univ`) for strongly
  `(K, V)`-monotone $C^1$ semiflows.
- `Dynamics.isNowhereDense_nonConvergentSubtype_of_hirsch_smith`:
  nowhere-denseness of the non-convergent initial-condition set in `↥D`.
- `Dynamics.hirsch_smith_generic_convergence_of_boundary_extremal_or_isolated`,
  `Dynamics.hirsch_smith_generic_convergence_of_isolated_stationaryPoints`,
  `Dynamics.hirsch_smith_generic_convergence_of_finite_stationaryPoints`:
  ergonomic boundary-regularity, isolated-equilibria, and finite-equilibria corollaries.
-/

@[expose] public section

open Filter Set Topology Metric
open scoped Pointwise
open Dynamics.Semigroup

namespace Dynamics

section GenericConvergenceHelpers

private lemma countable_strictGap_of_monotone {A : Set ℝ} {lo hi : ℝ → ℝ}
    (hmono : ∀ s₁ ∈ A, ∀ s₂ ∈ A, s₁ < s₂ → hi s₁ ≤ lo s₂) :
    {s ∈ A | lo s < hi s}.Countable := by
  let G : Set ℝ := {s ∈ A | lo s < hi s}
  have hex : ∀ s : ↥G, ∃ q : ℚ, lo s.1 < (q : ℝ) ∧ (q : ℝ) < hi s.1 :=
    fun s ↦ exists_rat_btwn s.2.2
  choose q hq_lo hq_hi using hex
  have hinj : Function.Injective q := fun s₁ s₂ hq_eq ↦ by
    by_contra hne
    have hval_ne : s₁.1 ≠ s₂.1 := fun hv ↦ hne (Subtype.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h := hmono s₁.1 s₁.2.1 s₂.1 s₂.2.1 hlt
      have h1 := hq_hi s₁
      have h2 := hq_lo s₂
      rw [hq_eq] at h1
      linarith only [h, h1, h2]
    · have h := hmono s₂.1 s₂.2.1 s₁.1 s₁.2.1 hgt
      have h1 := hq_hi s₂
      have h2 := hq_lo s₁
      rw [hq_eq] at h2
      linarith only [h, h1, h2]
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

private lemma exists_mem_sdiff_Ioo_of_countable {N : Set ℝ} (hN : N.Countable)
    {a b : ℝ} (hab : a < b) :
    ∃ s ∉ N, s ∈ Ioo a b := by
  have hd : Dense Nᶜ := hN.dense_compl ℝ
  have hcl : (closure Nᶜ ∩ Ioo a b).Nonempty := by
    rw [hd.closure_eq, univ_inter]
    exact nonempty_Ioo.mpr hab
  rcases (closure_inter_open_nonempty_iff isOpen_Ioo).mp hcl with ⟨s, hsN, hsI⟩
  exact ⟨s, hsN, hsI⟩

private lemma tendsto_finset_sum_smul {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (s : Finset ι) {c : ι → ℕ → ℝ} {c₀ : ι → ℝ} (v : ι → W)
    (hc : ∀ i ∈ s, Tendsto (c i) atTop (nhds (c₀ i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, c i k • v i) atTop (nhds (∑ i ∈ s, c₀ i • v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((hc i (Finset.mem_insert_self i s)).smul_const (v i)).add
      (ih fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))

private lemma exists_twoSided_cont_on_cocountable {ι : Type*} [Countable ι]
    {δ : ℝ} (hδ : 0 < δ) {N₀ : Set ℝ} (hN₀ : N₀.Countable)
    {g : ι → ℝ → ℝ}
    (hmono : ∀ i, ∀ s₁ ∈ Ioo (0 : ℝ) δ \ N₀, ∀ s₂ ∈ Ioo (0 : ℝ) δ \ N₀,
      s₁ ≤ s₂ → g i s₁ ≤ g i s₂)
    (hbdd : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioo (0 : ℝ) δ \ N₀, |g i s| ≤ M) :
    ∃ (sStar : ℝ) (aSeq bSeq : ℕ → ℝ),
      sStar ∈ Ioo (0 : ℝ) δ \ N₀ ∧
      (∀ k, aSeq k ∈ Ioo (0 : ℝ) δ \ N₀ ∧ aSeq k < sStar) ∧
      (∀ k, bSeq k ∈ Ioo (0 : ℝ) δ \ N₀ ∧ sStar < bSeq k) ∧
      Tendsto aSeq atTop (nhds sStar) ∧
      Tendsto bSeq atTop (nhds sStar) ∧
      (∀ i, Tendsto (fun k ↦ g i (aSeq k)) atTop (nhds (g i sStar))) ∧
      (∀ i, Tendsto (fun k ↦ g i (bSeq k)) atTop (nhds (g i sStar))) := by
  set S_good : Set ℝ := Ioo (0 : ℝ) δ \ N₀
  have hmeet : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ δ → ∃ s ∈ S_good, s ∈ Ioo a b := by
    intro a b ha hab hb
    obtain ⟨s, hsN, hsI⟩ := exists_mem_sdiff_Ioo_of_countable hN₀ hab
    exact ⟨s, ⟨⟨ha.trans_lt hsI.1, hsI.2.trans_le hb⟩, hsN⟩, hsI⟩
  choose M hM_nn hM_le using hbdd
  let A : Set ℝ := S_good ∩ Ioo (δ / 4) (3 * δ / 4)
  let lo : ι → ℝ → ℝ := fun i s ↦ sSup (g i '' (S_good ∩ Ioo 0 s))
  let hi : ι → ℝ → ℝ := fun i s ↦ sInf (g i '' (S_good ∩ Ioo s δ))
  have hL_ne : ∀ i, ∀ s ∈ A, (g i '' (S_good ∩ Ioo 0 s)).Nonempty := fun i s hs ↦ by
    obtain ⟨u, huS, huI⟩ := hmeet 0 s le_rfl (by linarith only [hδ, hs.2.1]) hs.1.1.2.le
    exact ⟨g i u, u, ⟨huS, huI⟩, rfl⟩
  have hR_ne : ∀ i, ∀ s ∈ A, (g i '' (S_good ∩ Ioo s δ)).Nonempty := fun i s hs ↦ by
    obtain ⟨u, huS, huI⟩ := hmeet s δ hs.1.1.1.le (by linarith only [hδ, hs.2.2]) le_rfl
    exact ⟨g i u, u, ⟨huS, huI⟩, rfl⟩
  have hL_bdd : ∀ i s, BddAbove (g i '' (S_good ∩ Ioo 0 s)) := fun i s ↦ by
    refine ⟨M i, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (le_abs_self _).trans (hM_le i u hu.1)
  have hR_bdd : ∀ i s, BddBelow (g i '' (S_good ∩ Ioo s δ)) := fun i s ↦ by
    refine ⟨-M i, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (abs_le.mp (hM_le i u hu.1)).1
  have hlo_le : ∀ i, ∀ s ∈ A, lo i s ≤ g i s := fun i s hs ↦ by
    refine csSup_le (hL_ne i s hs) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hmono i u hu.1 s hs.1 hu.2.2.le
  have hle_hi : ∀ i, ∀ s ∈ A, g i s ≤ hi i s := fun i s hs ↦ by
    refine le_csInf (hR_ne i s hs) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hmono i s hs.1 u hu.1 hu.2.1.le
  have hgap_cnt : ∀ i, {s ∈ A | lo i s < hi i s}.Countable := fun i ↦ by
    refine countable_strictGap_of_monotone fun s₁ hs₁ s₂ hs₂ hlt ↦ ?_
    obtain ⟨m, hmS, hmI⟩ := hmeet s₁ s₂ hs₁.1.1.1.le hlt hs₂.1.1.2.le
    have h1 : hi i s₁ ≤ g i m :=
      csInf_le (hR_bdd i s₁) ⟨m, ⟨hmS, hmI.1, hmS.1.2⟩, rfl⟩
    have h2 : g i m ≤ lo i s₂ :=
      le_csSup (hL_bdd i s₂) ⟨m, ⟨hmS, hmS.1.1, hmI.2⟩, rfl⟩
    exact h1.trans h2
  let N_bad : Set ℝ := N₀ ∪ ⋃ i, {s ∈ A | lo i s < hi i s}
  have hN_bad : N_bad.Countable := hN₀.union (Set.countable_iUnion hgap_cnt)
  obtain ⟨sStar, hsStar_not, hsStar_mid⟩ :=
    exists_mem_sdiff_Ioo_of_countable hN_bad (show δ / 4 < 3 * δ / 4 by linarith only [hδ])
  have hsStar_N₀ : sStar ∉ N₀ := fun h ↦ hsStar_not (Or.inl h)
  have hsStar_S : sStar ∈ S_good :=
    ⟨⟨by linarith only [hδ, hsStar_mid.1], by linarith only [hδ, hsStar_mid.2]⟩, hsStar_N₀⟩
  have hsStar_A : sStar ∈ A := ⟨hsStar_S, hsStar_mid⟩
  have hlo_eq : ∀ i, lo i sStar = g i sStar ∧ hi i sStar = g i sStar := fun i ↦ by
    have hnot_lt : ¬ lo i sStar < hi i sStar := fun hlt ↦
      hsStar_not (Or.inr (mem_iUnion.mpr ⟨i, hsStar_A, hlt⟩))
    have h1 := hlo_le i sStar hsStar_A
    have h2 := hle_hi i sStar hsStar_A
    exact ⟨by linarith only [h1, h2, hnot_lt], by linarith only [h1, h2, hnot_lt]⟩
  let rad : ℕ → ℝ := fun k ↦ min (δ / 8) (1 / ((k : ℝ) + 1))
  have hrad_pos : ∀ k, 0 < rad k := fun k ↦ lt_min (by positivity) (by positivity)
  have hrad_le : ∀ k, rad k ≤ δ / 8 := fun k ↦ min_le_left _ _
  have hrad_zero : Tendsto rad atTop (nhds 0) :=
    squeeze_zero (fun k ↦ (hrad_pos k).le) (fun k ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hex_a : ∀ k : ℕ, ∃ a ∈ S_good, sStar - rad k < a ∧ a < sStar := fun k ↦ by
    obtain ⟨a, haS, haI⟩ := hmeet (sStar - rad k) sStar
      (by linarith only [hsStar_mid.1, hrad_le k, hδ])
      (by linarith only [hrad_pos k]) hsStar_S.1.2.le
    exact ⟨a, haS, haI.1, haI.2⟩
  have hex_b : ∀ k : ℕ, ∃ b ∈ S_good, sStar < b ∧ b < sStar + rad k := fun k ↦ by
    obtain ⟨b, hbS, hbI⟩ := hmeet sStar (sStar + rad k)
      hsStar_S.1.1.le (by linarith only [hrad_pos k])
      (by linarith only [hsStar_mid.2, hrad_le k, hδ])
    exact ⟨b, hbS, hbI.1, hbI.2⟩
  choose aSeq ha_S ha_gt ha_lt using hex_a
  choose bSeq hb_S hb_gt hb_lt using hex_b
  have ha_tend : Tendsto aSeq atTop (nhds sStar) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine (hrad_zero.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds
      (by simpa using hε))).mono fun k hk ↦ ?_
    change rad k < ε at hk
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [ha_gt k, hk], by linarith only [ha_lt k, hε]⟩
  have hb_tend : Tendsto bSeq atTop (nhds sStar) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine (hrad_zero.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds
      (by simpa using hε))).mono fun k hk ↦ ?_
    change rad k < ε at hk
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hb_gt k, hε], by linarith only [hb_lt k, hk]⟩
  refine ⟨sStar, aSeq, bSeq, hsStar_S,
    fun k ↦ ⟨ha_S k, ha_lt k⟩, fun k ↦ ⟨hb_S k, hb_gt k⟩,
    ha_tend, hb_tend, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt_sup : g i sStar - ε < lo i sStar := by linarith only [(hlo_eq i).1, hε]
    rcases (lt_csSup_iff (hL_bdd i sStar) (hL_ne i sStar hsStar_A)).mp hlt_sup with
      ⟨_, ⟨u, hu, rfl⟩, hu_gt⟩
    have hev : ∀ᶠ k in atTop, u < aSeq k :=
      ha_tend.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hu.2.2)
    refine hev.mono fun k huk ↦ ?_
    have h1 : g i u ≤ g i (aSeq k) := hmono i u hu.1 (aSeq k) (ha_S k) huk.le
    have h2 : g i (aSeq k) ≤ g i sStar := hmono i (aSeq k) (ha_S k) sStar hsStar_S (ha_lt k).le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hu_gt, h1], by linarith only [h2, hε]⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hinf_lt : hi i sStar < g i sStar + ε := by linarith only [(hlo_eq i).2, hε]
    rcases (csInf_lt_iff (hR_bdd i sStar) (hR_ne i sStar hsStar_A)).mp hinf_lt with
      ⟨_, ⟨v, hv, rfl⟩, hv_lt⟩
    have hev : ∀ᶠ k in atTop, bSeq k < v :=
      hb_tend.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds hv.2.1)
    refine hev.mono fun k hvk ↦ ?_
    have h1 : g i sStar ≤ g i (bSeq k) := hmono i sStar hsStar_S (bSeq k) (hb_S k) (hb_gt k).le
    have h2 : g i (bSeq k) ≤ g i v := hmono i (bSeq k) (hb_S k) v hv.1 hvk.le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [h1, hε], by linarith only [h2, hv_lt]⟩

private lemma exists_separating_dualCone_family {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W]
    {C : PointedCone ℝ W} (hC_closed : IsClosed (C : Set W)) (hC_proper : C ⊓ -C = ⊥)
    (hC_int : (interior (C : Set W)).Nonempty)
    {f : W → W} (hpos0 : HasStronglyPositiveLinearizationAt C ⊤ f 0) :
    ∃ (α : ℝ) (Ψ : Option (Fin (Module.finrank ℝ W)) → StrongDual ℝ W),
      0 < α ∧
      (∀ idx, Ψ idx ∈ dualCone (C : Set W)) ∧
      (∀ w ∈ (C : Set W), α * ‖w‖ ≤ Ψ none w) ∧
      (∀ x y : W, (∀ idx, Ψ idx x = Ψ idx y) → x = y) ∧
      (∀ (xSeq : ℕ → W) (x : W),
        (∀ idx, Tendsto (fun k ↦ Ψ idx (xSeq k)) atTop (nhds (Ψ idx x))) →
          Tendsto xSeq atTop (nhds x)) := by
  have hC_solid := isSolidCone_of_pointedCone hC_closed hC_proper hC_int
  obtain ⟨φ₀, hφ₀_cone, hφ₀_pos⟩ :
      ∃ φ₀ : StrongDual ℝ W,
        φ₀ ∈ dualCone (C : Set W) ∧ ∀ w ∈ (C : Set W), w ≠ 0 → 0 < φ₀ w := by
    have hsp : IsStronglyPositiveOp (C : Set W) (NormedSpace.exp ((1 : ℝ) • fderiv ℝ f 0)) :=
      isStronglyPositiveOp_exp_of_hasStronglyPositiveLinearizationAt_top hpos0 zero_lt_one
    obtain ⟨-, -, ⟨φ₀, hφ₀_cone, hφ₀_pos, -⟩, -, -, -⟩ :=
      ContinuousLinearMap.kreinRutman_stronglyPositive hC_solid
        (isCompactOperator_of_locallyCompactSpace_dom _) hsp
    exact ⟨φ₀, hφ₀_cone, hφ₀_pos⟩
  obtain ⟨vStar, hvStar_int⟩ := hC_int
  have hvStar_ne : vStar ≠ 0 := fun h0 ↦ hC_solid.1.zero_notMem_interior (h0 ▸ hvStar_int)
  have hvStar_pos : 0 < ‖vStar‖ := norm_pos_iff.mpr hvStar_ne
  let S₁ : Set W := (C : Set W) ∩ Metric.sphere (0 : W) 1
  have hS₁_comp : IsCompact S₁ := (isCompact_sphere (0 : W) 1).inter_left hC_closed
  have hS₁_ne : S₁.Nonempty := ⟨‖vStar‖⁻¹ • vStar,
    C.smul_mem (inv_nonneg.mpr hvStar_pos.le) (interior_subset hvStar_int), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hvStar_pos), inv_mul_cancel₀ hvStar_pos.ne']⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := hS₁_comp.exists_isMinOn hS₁_ne φ₀.continuous.continuousOn
  let α : ℝ := φ₀ w_min
  have hα_pos : 0 < α := hφ₀_pos w_min hw_min_mem.1 fun h0 ↦ by
    have hn : ‖w_min‖ = 1 := mem_sphere_zero_iff_norm.mp hw_min_mem.2
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hmin_all : ∀ u ∈ S₁, α ≤ φ₀ u := hw_min
  have hφ₀_coer : ∀ w ∈ (C : Set W), α * ‖w‖ ≤ φ₀ w := fun w hwC ↦ by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u₁ : W := ‖w‖⁻¹ • w
      have hu₁ : u₁ ∈ S₁ := ⟨C.smul_mem (inv_nonneg.mpr hwn.le) hwC, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn),
          inv_mul_cancel₀ hwn.ne']⟩
      have hge : α ≤ φ₀ u₁ := hmin_all u₁ hu₁
      have hw_eq : w = ‖w‖ • u₁ := by simp [u₁, smul_inv_smul₀ hwn.ne']
      conv_rhs => rw [hw_eq]
      rw [map_smul, smul_eq_mul, mul_comm α]
      exact mul_le_mul_of_nonneg_left hge hwn.le
  let b := Module.finBasis ℝ W
  let l : Fin (Module.finrank ℝ W) → StrongDual ℝ W :=
    fun i ↦ (b.coord i).toContinuousLinearMap
  let c : Fin (Module.finrank ℝ W) → ℝ := fun i ↦ (‖l i‖ + 1) / α
  let Ψ : Option (Fin (Module.finrank ℝ W)) → StrongDual ℝ W
    | none => φ₀
    | some i => c i • φ₀ + l i
  have hΨ_cone : ∀ idx, Ψ idx ∈ dualCone (C : Set W) := by
    rintro (_ | i)
    · exact hφ₀_cone
    · intro w hwC
      change 0 ≤ c i * φ₀ w + (l i) w
      have h1 : (‖l i‖ + 1) * ‖w‖ ≤ c i * φ₀ w := by
        calc (‖l i‖ + 1) * ‖w‖ = ((‖l i‖ + 1) / α) * (α * ‖w‖) := by
              have hα_ne : α ≠ 0 := hα_pos.ne'
              field_simp
          _ ≤ c i * φ₀ w := mul_le_mul_of_nonneg_left (hφ₀_coer w hwC) (by positivity)
      have h2 : -‖l i‖ * ‖w‖ ≤ (l i) w := by
        have habs : |(l i) w| ≤ ‖l i‖ * ‖w‖ := Real.norm_eq_abs _ ▸ (l i).le_opNorm w
        have hlo := (abs_le.mp habs).1
        linarith only [hlo]
      have hwnn : 0 ≤ ‖w‖ := norm_nonneg w
      nlinarith only [h1, h2, hwnn]
  refine ⟨α, Ψ, hα_pos, hΨ_cone, hφ₀_coer, fun x y hxy ↦ ?_, fun xSeq x hxt ↦ ?_⟩
  · refine b.ext_elem_iff.mpr fun i ↦ ?_
    have h0 : φ₀ x = φ₀ y := hxy none
    have hi : c i * φ₀ x + b.repr x i = c i * φ₀ y + b.repr y i := hxy (some i)
    rw [h0] at hi
    linarith only [hi]
  · have h0 : Tendsto (fun k ↦ φ₀ (xSeq k)) atTop (nhds (φ₀ x)) := hxt none
    have hcoord : ∀ i : Fin (Module.finrank ℝ W),
        Tendsto (fun k ↦ b.repr (xSeq k) i) atTop (nhds (b.repr x i)) := fun i ↦ by
      have hi : Tendsto (fun k ↦ Ψ (some i) (xSeq k) - c i * φ₀ (xSeq k)) atTop
          (nhds (Ψ (some i) x - c i * φ₀ x)) :=
        (hxt (some i)).sub (h0.const_mul (c i))
      have heq_k : ∀ k, Ψ (some i) (xSeq k) - c i * φ₀ (xSeq k) = b.repr (xSeq k) i := fun k ↦ by
        change (c i * φ₀ (xSeq k) + b.repr (xSeq k) i) - c i * φ₀ (xSeq k) = b.repr (xSeq k) i
        ring
      have heq_x : Ψ (some i) x - c i * φ₀ x = b.repr x i := by
        change (c i * φ₀ x + b.repr x i) - c i * φ₀ x = b.repr x i
        ring
      simpa [heq_k, heq_x] using hi
    have hsum := tendsto_finset_sum_smul Finset.univ (fun i ↦ b i) (fun i _ ↦ hcoord i)
    simpa only [b.sum_repr] using hsum

private lemma hirsch_smith_full_dim {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W]
    {C : PointedCone ℝ W} (hC_closed : IsClosed (C : Set W)) (hC_proper : C ⊓ -C = ⊥)
    (hC_int : (interior (C : Set W)).Nonempty)
    {D₀ Ω₀ : Set W} (hD₀_comp : IsCompact D₀) (hD₀_conv : Convex ℝ D₀)
    (h0_int : (0 : W) ∈ interior D₀) (hΩ₀_open : IsOpen Ω₀) (hD₀Ω₀ : D₀ ⊆ Ω₀)
    {f : W → W} (hf_c1 : ContDiffOn ℝ 1 f Ω₀)
    (hpos_int : ∀ x ∈ interior D₀, HasStronglyPositiveLinearizationAt C ⊤ f x)
    {S₀ : ℝ → W → W} (hsem : IsSemiflowOn S₀ D₀) (hinv : IsForwardInvariant S₀ D₀)
    (hjoint : ContinuousOn (fun p : ℝ × W ↦ S₀ p.1 p.2) (Ici 0 ×ˢ D₀))
    (hode : ∀ x ∈ D₀, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S₀ s x) (f (S₀ t x)) (Ici 0) t)
    (hstrong : IsStronglyConeMonotoneOn C ⊤ S₀ D₀)
    (hreg : HirschSmithEquilibriumRegularity C ⊤ S₀ f D₀) :
    closure (interior {u : ↥D₀ | (u : W) ∈ convergentSetOn S₀ D₀}) = Set.univ := by
  have hC_solid := isSolidCone_of_pointedCone hC_closed hC_proper hC_int
  obtain ⟨α, Ψ, hα_pos, hΨ_cone, hΨ_coer, hΨ_sep, hΨ_tend⟩ :=
    exists_separating_dualCone_family hC_closed hC_proper hC_int (hpos_int 0 h0_int)
  have hlocal_open : ∀ u₀ ∈ interior D₀, ∀ ε_b : ℝ, 0 < ε_b →
      ∃ B_open : Set W, IsOpen B_open ∧ B_open.Nonempty ∧
        B_open ⊆ interior D₀ ∩ Metric.ball u₀ ε_b ∧
        B_open ⊆ convergentSetOn S₀ D₀ := by
    intro u₀ hu₀_int ε_b hε_b
    have ⟨v, hv_int⟩ := hC_int
    have hvC : v ∈ (C : Set W) := interior_subset hv_int
    have hv_ne : v ≠ 0 := fun h0 ↦ hC_solid.1.zero_notMem_interior (h0 ▸ hv_int)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    obtain ⟨r_u, hr_u_pos, hball_u⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.inter Metric.isOpen_ball) u₀
        ⟨hu₀_int, Metric.mem_ball_self hε_b⟩
    let δ : ℝ := r_u / (‖v‖ + 1)
    have hδ_pos : 0 < δ := div_pos hr_u_pos (by positivity)
    let γ : ℝ → W := fun s ↦ u₀ + s • v
    have hγ_mem : ∀ s ∈ Ioo (0 : ℝ) δ, γ s ∈ interior D₀ ∩ Metric.ball u₀ ε_b := fun s hs ↦ by
      refine hball_u ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs.1]
      calc s * ‖v‖ < δ * (‖v‖ + 1) := by nlinarith only [hs.1, hs.2, hv_pos, hδ_pos]
        _ = r_u := div_mul_cancel₀ r_u (by positivity)
    have hγ_D₀ : ∀ s ∈ Ioo (0 : ℝ) δ, γ s ∈ D₀ := fun s hs ↦
      interior_subset (hγ_mem s hs).1
    by_cases hcase1 : ∃ s₁ ∈ Ioo (0 : ℝ) δ, ∃ s₂ ∈ Ioo (0 : ℝ) δ, s₁ < s₂ ∧
        ∃ e ∈ D₀, IsStationaryPoint S₀ e ∧
          Tendsto (fun t ↦ S₀ t (γ s₁)) atTop (nhds e) ∧
          Tendsto (fun t ↦ S₀ t (γ s₂)) atTop (nhds e)
    · rcases hcase1 with ⟨s₁, hs₁, s₂, hs₂, hs₁₂, e, heD₀, -, htend₁, htend₂⟩
      let B_open : Set W := (interior D₀ ∩ Metric.ball u₀ ε_b) ∩
        {z : W | z - γ s₁ ∈ interior (C : Set W) ∧ γ s₂ - z ∈ interior (C : Set W)}
      have hB_open : IsOpen B_open :=
        (isOpen_interior.inter Metric.isOpen_ball).inter
          ((isOpen_interior.preimage (continuous_id.sub continuous_const)).inter
            (isOpen_interior.preimage (continuous_const.sub continuous_id)))
      set s_mid : ℝ := (s₁ + s₂) / 2 with hs_mid_def
      have hs_mid : s_mid ∈ Ioo (0 : ℝ) δ :=
        ⟨by linarith only [hs_mid_def, hs₁.1, hs₂.1],
          by linarith only [hs_mid_def, hs₁.2, hs₂.2]⟩
      have hmid_B : γ s_mid ∈ B_open := by
        refine ⟨hγ_mem s_mid hs_mid, ?_, ?_⟩
        · have hrew : γ s_mid - γ s₁ = ((s₂ - s₁) / 2) • v := by
            dsimp [γ, s_mid]
            rw [add_sub_add_left_eq_sub, ← sub_smul]
            congr 1
            ring
          rw [hrew]
          exact hC_solid.smul_mem_interior (by linarith only [hs₁₂]) hv_int
        · have hrew : γ s₂ - γ s_mid = ((s₂ - s₁) / 2) • v := by
            dsimp [γ, s_mid]
            rw [add_sub_add_left_eq_sub, ← sub_smul]
            congr 1
            ring
          rw [hrew]
          exact hC_solid.smul_mem_interior (by linarith only [hs₁₂]) hv_int
      refine ⟨B_open, hB_open, ⟨γ s_mid, hmid_B⟩, inter_subset_left, fun z hzB ↦ ?_⟩
      have hzD₀ : z ∈ D₀ := interior_subset hzB.1.1
      have hz₁ : z - γ s₁ ∈ (C : Set W) := interior_subset hzB.2.1
      have hz₂ : γ s₂ - z ∈ (C : Set W) := interior_subset hzB.2.2
      refine ⟨hzD₀, e, heD₀, tendsto_of_cone_squeeze hC_closed hC_proper hD₀_comp htend₁ htend₂
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hinv ht hzD₀)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          hstrong.1 ht (hγ_D₀ s₁ hs₁) hzD₀ hz₁)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          hstrong.1 ht hzD₀ (hγ_D₀ s₂ hs₂) hz₂)⟩
    · have hsep_all : ∀ s₁ ∈ Ioo (0 : ℝ) δ, ∀ s₂ ∈ Ioo (0 : ℝ) δ, s₁ < s₂ →
          ∀ p ∈ omegaLimit atTop S₀ {γ s₁}, ∀ q ∈ omegaLimit atTop S₀ {γ s₂},
            q - p ∈ interior (C : Set W) := by
        intro s₁ hs₁ s₂ hs₂ hs₁₂
        have hdiff_C : γ s₂ - γ s₁ ∈ C := by
          have hrew : γ s₂ - γ s₁ = (s₂ - s₁) • v := by
            dsimp [γ]
            rw [add_sub_add_left_eq_sub, ← sub_smul]
          rw [hrew]
          exact C.smul_mem (sub_nonneg.mpr hs₁₂.le) hvC
        have hne : γ s₁ ≠ γ s₂ := fun h_eq ↦ by
          have hsmul : (s₂ - s₁) • v = 0 := by
            calc (s₂ - s₁) • v = γ s₂ - γ s₁ := by
                  dsimp [γ]
                  rw [add_sub_add_left_eq_sub, ← sub_smul]
              _ = 0 := sub_eq_zero.mpr h_eq.symm
          exact hv_ne ((smul_eq_zero.mp hsmul).resolve_left (sub_ne_zero.mpr hs₁₂.ne'))
        rcases omegaLimit_improved_dichotomy hC_closed hC_proper hC_int hD₀_comp hD₀_conv
            hΩ₀_open hD₀Ω₀ hf_c1 hsem hinv hjoint hode hstrong hreg (hγ_D₀ s₁ hs₁)
            (hγ_D₀ s₂ hs₂) hdiff_C hne with hsep | hconv
        · exact hsep
        · exact False.elim (hcase1 ⟨s₁, hs₁, s₂, hs₂, hs₁₂, hconv⟩)
      obtain ⟨z_max, -, hz_max⟩ :=
        hD₀_comp.exists_isMaxOn ⟨0, interior_subset h0_int⟩ continuous_norm.continuousOn
      let R_D : ℝ := ‖z_max‖
      have hRD_nn : 0 ≤ R_D := norm_nonneg z_max
      have hRD_le : ∀ z ∈ D₀, ‖z‖ ≤ R_D := hz_max
      let om_lo : Option (Fin (Module.finrank ℝ W)) → ℝ → ℝ :=
        fun idx s ↦ sInf (Ψ idx '' omegaLimit atTop S₀ {γ s})
      let om_hi : Option (Fin (Module.finrank ℝ W)) → ℝ → ℝ :=
        fun idx s ↦ sSup (Ψ idx '' omegaLimit atTop S₀ {γ s})
      have hOm_comp : ∀ s ∈ Ioo (0 : ℝ) δ,
          IsCompact (omegaLimit atTop S₀ {γ s}) ∧ (omegaLimit atTop S₀ {γ s}).Nonempty ∧
            omegaLimit atTop S₀ {γ s} ⊆ D₀ := fun s hs ↦
        ⟨isCompact_omegaLimit_singleton hD₀_comp hinv (hγ_D₀ s hs),
          omegaLimit_singleton_nonempty hD₀_comp hinv (hγ_D₀ s hs),
          omegaLimit_singleton_subset hD₀_comp.isClosed hinv (hγ_D₀ s hs)⟩
      have hom_mono : ∀ idx, ∀ s₁ ∈ Ioo (0 : ℝ) δ, ∀ s₂ ∈ Ioo (0 : ℝ) δ,
          s₁ < s₂ → om_hi idx s₁ ≤ om_lo idx s₂ := fun idx s₁ hs₁ s₂ hs₂ hs₁₂ ↦ by
        obtain ⟨hcp₁, hne₁, -⟩ := hOm_comp s₁ hs₁
        obtain ⟨hcp₂, hne₂, -⟩ := hOm_comp s₂ hs₂
        refine csSup_le (hne₁.image (Ψ idx)) ?_
        rintro _ ⟨p, hp, rfl⟩
        refine le_csInf (hne₂.image (Ψ idx)) ?_
        rintro _ ⟨q, hq, rfl⟩
        have hqp : 0 ≤ Ψ idx (q - p) :=
          hΨ_cone idx _ (interior_subset (hsep_all s₁ hs₁ s₂ hs₂ hs₁₂ p hp q hq))
        rw [map_sub, sub_nonneg] at hqp
        exact hqp
      let N₀ : Set ℝ := ⋃ idx, {s ∈ Ioo (0 : ℝ) δ | om_lo idx s < om_hi idx s}
      have hN₀_cnt : N₀.Countable :=
        Set.countable_iUnion fun idx ↦ countable_strictGap_of_monotone (hom_mono idx)
      set S_good : Set ℝ := Ioo (0 : ℝ) δ \ N₀
      have hex_single : ∀ s : ↥S_good, ∃ e ∈ D₀,
          IsStationaryPoint S₀ e ∧
          e ∈ omegaLimit atTop S₀ {γ s.1} ∧
          Tendsto (fun t ↦ S₀ t (γ s.1)) atTop (nhds e) := fun s ↦ by
        obtain ⟨hcp, ⟨e, he_om⟩, hsubD⟩ := hOm_comp s.1 s.2.1
        have hsingle : ∀ p ∈ omegaLimit atTop S₀ {γ s.1}, p = e := fun p hp_om ↦ by
          refine hΨ_sep p e fun idx ↦ ?_
          have hnot_lt : ¬ om_lo idx s.1 < om_hi idx s.1 := fun hlt ↦
            s.2.2 (mem_iUnion.mpr ⟨idx, s.2.1, hlt⟩)
          have hcp_im := hcp.image (Ψ idx).continuous
          have hp_lo : om_lo idx s.1 ≤ Ψ idx p :=
            csInf_le hcp_im.bddBelow ⟨p, hp_om, rfl⟩
          have hp_hi : Ψ idx p ≤ om_hi idx s.1 :=
            le_csSup hcp_im.bddAbove ⟨p, hp_om, rfl⟩
          have he_lo : om_lo idx s.1 ≤ Ψ idx e :=
            csInf_le hcp_im.bddBelow ⟨e, he_om, rfl⟩
          have he_hi : Ψ idx e ≤ om_hi idx s.1 :=
            le_csSup hcp_im.bddAbove ⟨e, he_om, rfl⟩
          linarith only [hnot_lt, hp_lo, hp_hi, he_lo, he_hi]
        have htend := tendsto_of_omegaLimit_subsingleton hD₀_comp hinv (hγ_D₀ s.1 s.2.1) hsingle
        exact ⟨e, hsubD he_om,
          isStationaryPoint_of_tendsto_orbit hsem hinv (hγ_D₀ s.1 s.2.1) (hsubD he_om) htend,
          he_om, htend⟩
      choose e_sub he_D₀ he_stat he_om he_tend using hex_single
      classical
      let e_map : ℝ → W := fun s ↦ if hs : s ∈ S_good then e_sub ⟨s, hs⟩ else 0
      have he_eq : ∀ s : ↥S_good, e_map s.1 = e_sub s := fun s ↦ by simp [e_map, s.2]
      have he_ord : ∀ s₁ ∈ S_good, ∀ s₂ ∈ S_good, s₁ < s₂ →
          e_map s₂ - e_map s₁ ∈ interior (C : Set W) := fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ by
        rw [he_eq ⟨s₁, hs₁⟩, he_eq ⟨s₂, hs₂⟩]
        exact hsep_all s₁ hs₁.1 s₂ hs₂.1 hs₁₂ _ (he_om ⟨s₁, hs₁⟩) _ (he_om ⟨s₂, hs₂⟩)
      let g : Option (Fin (Module.finrank ℝ W)) → ℝ → ℝ := fun idx s ↦ Ψ idx (e_map s)
      have hg_mono : ∀ idx, ∀ s₁ ∈ S_good, ∀ s₂ ∈ S_good, s₁ ≤ s₂ → g idx s₁ ≤ g idx s₂ := by
        intro idx s₁ hs₁ s₂ hs₂ hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · have hpos := hΨ_cone idx _ (interior_subset (he_ord s₁ hs₁ s₂ hs₂ hlt))
          dsimp [g]
          rw [map_sub, sub_nonneg] at hpos
          exact hpos
      have hg_bdd : ∀ idx, ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ S_good, |g idx s| ≤ M := fun idx ↦ by
        refine ⟨‖Ψ idx‖ * R_D, mul_nonneg (norm_nonneg _) hRD_nn, fun s hs ↦ ?_⟩
        have heD : e_map s ∈ D₀ := he_eq ⟨s, hs⟩ ▸ he_D₀ ⟨s, hs⟩
        calc |Ψ idx (e_map s)| ≤ ‖Ψ idx‖ * ‖e_map s‖ :=
              Real.norm_eq_abs _ ▸ (Ψ idx).le_opNorm (e_map s)
          _ ≤ ‖Ψ idx‖ * R_D := mul_le_mul_of_nonneg_left (hRD_le _ heD) (norm_nonneg _)
      obtain ⟨sStar, aSeq, bSeq, hsStar_S, ha_S, hb_S, -, -, ha_g, hb_g⟩ :=
        exists_twoSided_cont_on_cocountable hδ_pos hN₀_cnt hg_mono hg_bdd
      let eStar : W := e_map sStar
      have heStar_eq : eStar = e_sub ⟨sStar, hsStar_S⟩ := he_eq ⟨sStar, hsStar_S⟩
      have heStar_D₀ : eStar ∈ D₀ := heStar_eq.symm ▸ he_D₀ ⟨sStar, hsStar_S⟩
      have heStar_stat : IsStationaryPoint S₀ eStar :=
        heStar_eq.symm ▸ he_stat ⟨sStar, hsStar_S⟩
      have hsStar_tend : Tendsto (fun t ↦ S₀ t (γ sStar)) atTop (nhds eStar) :=
        heStar_eq.symm ▸ he_tend ⟨sStar, hsStar_S⟩
      have ha_e_tend : Tendsto (fun k ↦ e_map (aSeq k)) atTop (nhds eStar) := hΨ_tend _ _ ha_g
      have hb_e_tend : Tendsto (fun k ↦ e_map (bSeq k)) atTop (nhds eStar) := hΨ_tend _ _ hb_g
      have ha_ord : ∀ k, eStar - e_map (aSeq k) ∈ interior (C : Set W) := fun k ↦
        he_ord (aSeq k) (ha_S k).1 sStar hsStar_S (ha_S k).2
      have hb_ord : ∀ k, e_map (bSeq k) - eStar ∈ interior (C : Set W) := fun k ↦
        he_ord sStar hsStar_S (bSeq k) (hb_S k).1 (hb_S k).2
      have ha_ne : ∀ k, e_map (aSeq k) ≠ eStar := fun k h_eq ↦ by
        have h0 := ha_ord k
        rw [h_eq, sub_self] at h0
        exact hC_solid.1.zero_notMem_interior h0
      have hb_ne : ∀ k, e_map (bSeq k) ≠ eStar := fun k h_eq ↦ by
        have h0 := hb_ord k
        rw [h_eq, sub_self] at h0
        exact hC_solid.1.zero_notMem_interior h0
      have ha_D₀ : ∀ k, e_map (aSeq k) ∈ D₀ := fun k ↦
        he_eq ⟨aSeq k, (ha_S k).1⟩ ▸ he_D₀ ⟨aSeq k, (ha_S k).1⟩
      have hb_D₀ : ∀ k, e_map (bSeq k) ∈ D₀ := fun k ↦
        he_eq ⟨bSeq k, (hb_S k).1⟩ ▸ he_D₀ ⟨bSeq k, (hb_S k).1⟩
      have ha_stat : ∀ k, IsStationaryPoint S₀ (e_map (aSeq k)) := fun k ↦
        he_eq ⟨aSeq k, (ha_S k).1⟩ ▸ he_stat ⟨aSeq k, (ha_S k).1⟩
      have hb_stat : ∀ k, IsStationaryPoint S₀ (e_map (bSeq k)) := fun k ↦
        he_eq ⟨bSeq k, (hb_S k).1⟩ ▸ he_stat ⟨bSeq k, (hb_S k).1⟩
      obtain ⟨heStar_int, hpos_eStar⟩ :
          eStar ∈ interior D₀ ∧ HasStronglyPositiveLinearizationAt C ⊤ f eStar := by
        rcases hirschSmithEquilibriumRegularity_iff.mp hreg eStar heStar_D₀ heStar_stat with
          hiso | hext | ⟨he_ri, hpos_e⟩
        · exfalso
          rcases isIsolatedStationaryPointOn_iff.mp hiso with ⟨U, hU, heU, hU_iso⟩
          obtain ⟨k, hkU⟩ := (ha_e_tend.eventually (hU.mem_nhds heU)).exists
          exact ha_ne k (hU_iso _ ⟨hkU, ha_D₀ k⟩ (ha_stat k))
        · exfalso
          rcases isConeExtremalOn_iff.mp hext with hmin | hmax
          · exact ha_ne 0 (eq_of_sub_mem_of_inf_neg_eq_bot hC_proper
              (interior_subset (ha_ord 0)) (hmin _ (ha_D₀ 0)))
          · exact hb_ne 0 (eq_of_sub_mem_of_inf_neg_eq_bot hC_proper
              (hmax _ (hb_D₀ 0)) (interior_subset (hb_ord 0)))
        · exact ⟨relInteriorAffine_top D₀ ▸ he_ri, hpos_e⟩
      let secSeq : ℕ → W := fun k ↦ ‖eStar - e_map (aSeq k)‖⁻¹ • (eStar - e_map (aSeq k))
      have hsec_mem : ∀ k, secSeq k ∈ (C : Set W) ∩ Metric.sphere (0 : W) 1 := fun k ↦ by
        have hpos_k : 0 < ‖eStar - e_map (aSeq k)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (ha_ne k).symm)
        refine ⟨C.smul_mem (inv_nonneg.mpr hpos_k.le) (interior_subset (ha_ord k)), ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos_k), inv_mul_cancel₀ hpos_k.ne']
      obtain ⟨v₀, hv₀_mem, ν, hν_mono, hv₀_tend⟩ :=
        ((isCompact_sphere (0 : W) 1).inter_left hC_closed).tendsto_subseq hsec_mem
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
        have hn : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem.2
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have hLv₀ : fderiv ℝ f eStar v₀ = 0 := by
        set L_star : W →L[ℝ] W := fderiv ℝ f eStar
        have hd_f : HasFDerivAt f L_star eStar :=
          (hasStronglyPositiveLinearizationAt_iff.mp hpos_eStar).1.hasFDerivAt
        have hzero : Tendsto (fun j ↦ L_star (secSeq (ν j))) atTop (nhds 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have ho := (ha_e_tend.comp hν_mono.tendsto_atTop).eventually
            (Asymptotics.isLittleO_iff.mp hd_f.isLittleO (half_pos hε))
          refine ho.mono fun j hj ↦ ?_
          have hpos_j : 0 < ‖eStar - e_map (aSeq (ν j))‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (ha_ne (ν j)).symm)
          have hfa : f (e_map (aSeq (ν j))) = 0 :=
            stationary_f_eq_zero hsem hode (ha_D₀ (ν j)) (ha_stat (ν j))
          have hfe : f eStar = 0 := stationary_f_eq_zero hsem hode heStar_D₀ heStar_stat
          change ‖f (e_map (aSeq (ν j))) - f eStar -
              L_star (e_map (aSeq (ν j)) - eStar)‖ ≤
            (ε / 2) * ‖e_map (aSeq (ν j)) - eStar‖ at hj
          rw [hfa, hfe, sub_self, zero_sub, norm_neg, norm_sub_rev] at hj
          have hnorm_eq : ‖L_star (e_map (aSeq (ν j)) - eStar)‖ =
              ‖L_star (eStar - e_map (aSeq (ν j)))‖ := by
            rw [← neg_sub eStar, map_neg, norm_neg]
          rw [hnorm_eq] at hj
          rw [dist_zero_right]
          have hrew : ‖L_star (secSeq (ν j))‖ =
              ‖eStar - e_map (aSeq (ν j))‖⁻¹ * ‖L_star (eStar - e_map (aSeq (ν j)))‖ := by
            dsimp [secSeq]
            rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_j)]
          rw [hrew]
          have hle : ‖eStar - e_map (aSeq (ν j))‖⁻¹ *
              ‖L_star (eStar - e_map (aSeq (ν j)))‖ ≤ ε / 2 := by
            rw [inv_mul_le_iff₀ hpos_j]
            linarith only [hj]
          linarith only [hle, hε]
        exact tendsto_nhds_unique ((L_star.continuous.tendsto v₀).comp hv₀_tend) hzero
      obtain ⟨r, hr_pos, -, hr_conv⟩ := convergentSetOn_of_invariant_subset_near_equilibrium
        hC_closed hC_proper hC_int hD₀_comp hD₀_conv hΩ₀_open hD₀Ω₀ hf_c1 hsem hinv hjoint hode
        hstrong heStar_int hpos_eStar hv₀_mem.1 hv₀_ne hLv₀
      have hdiam_tend : Tendsto
          (fun k ↦ α⁻¹ * Ψ none (e_map (bSeq k) - e_map (aSeq k)) +
            ‖e_map (aSeq k) - eStar‖) atTop (nhds 0) := by
        have hba_zero : Tendsto (fun k ↦ Ψ none (e_map (bSeq k) - e_map (aSeq k)))
            atTop (nhds 0) := by
          have hsub_t : Tendsto (fun k ↦ e_map (bSeq k) - e_map (aSeq k)) atTop (nhds 0) := by
            simpa using hb_e_tend.sub ha_e_tend
          have h1 : Tendsto (fun k ↦ Ψ none (e_map (bSeq k) - e_map (aSeq k)))
              atTop (nhds (Ψ none 0)) :=
            ((Ψ none).continuous.tendsto 0).comp hsub_t
          rwa [map_zero] at h1
        have ha_zero : Tendsto (fun k ↦ ‖e_map (aSeq k) - eStar‖) atTop (nhds 0) := by
          simpa using (ha_e_tend.sub_const eStar).norm
        simpa using (hba_zero.const_mul α⁻¹).add ha_zero
      obtain ⟨k₀, hk₀_lt⟩ := (hdiam_tend.eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by simpa using hr_pos))).exists
      change α⁻¹ * Ψ none (e_map (bSeq k₀) - e_map (aSeq k₀)) +
          ‖e_map (aSeq k₀) - eStar‖ < r at hk₀_lt
      let I_k₀ : Set W := coneIcc C D₀ (e_map (aSeq k₀)) (e_map (bSeq k₀))
      have hI_cl : IsClosed I_k₀ := isClosed_coneIcc hC_closed hD₀_comp.isClosed _ _
      have hI_inv : IsForwardInvariant S₀ I_k₀ :=
        isForwardInvariant_coneIcc hinv hstrong.1 (ha_D₀ k₀) (hb_D₀ k₀)
          (ha_stat k₀) (hb_stat k₀)
      have hI_sub : I_k₀ ⊆ Metric.closedBall eStar r ∩ D₀ := fun z hzI ↦ by
        rcases mem_coneIcc_iff.mp hzI with ⟨hzD₀, hza, hbz⟩
        refine ⟨Metric.mem_closedBall.mpr ?_, hzD₀⟩
        have h1 : α * ‖z - e_map (aSeq k₀)‖ ≤ Ψ none (z - e_map (aSeq k₀)) :=
          hΨ_coer _ hza
        have h2 : 0 ≤ Ψ none (e_map (bSeq k₀) - z) := hΨ_cone none _ hbz
        have h3 : Ψ none (z - e_map (aSeq k₀)) + Ψ none (e_map (bSeq k₀) - z) =
            Ψ none (e_map (bSeq k₀) - e_map (aSeq k₀)) := by
          rw [← map_add]
          congr 1
          abel
        have h4 : ‖z - e_map (aSeq k₀)‖ ≤ α⁻¹ * Ψ none (e_map (bSeq k₀) - e_map (aSeq k₀)) := by
          rw [inv_mul_eq_div, le_div_iff₀ hα_pos]
          linarith only [h1, h2, h3]
        have hrew : z - eStar = (z - e_map (aSeq k₀)) + (e_map (aSeq k₀) - eStar) := by abel
        rw [dist_eq_norm, hrew]
        exact (norm_add_le _ _).trans (by linarith only [h4, hk₀_lt])
      have hI_conv : I_k₀ ⊆ convergentSetOn S₀ D₀ := fun z hzI ↦
        hr_conv hI_cl hI_sub hI_inv z hzI
      let O_k₀ : Set W := interior D₀ ∩
        {z : W | z - e_map (aSeq k₀) ∈ interior (C : Set W) ∧
          e_map (bSeq k₀) - z ∈ interior (C : Set W)}
      have hO_open : IsOpen O_k₀ :=
        isOpen_interior.inter
          ((isOpen_interior.preimage (continuous_id.sub continuous_const)).inter
            (isOpen_interior.preimage (continuous_const.sub continuous_id)))
      have heStar_O : eStar ∈ O_k₀ := ⟨heStar_int, ha_ord k₀, hb_ord k₀⟩
      have hO_sub_I : O_k₀ ⊆ I_k₀ := fun z hzO ↦
        ⟨interior_subset hzO.1, interior_subset hzO.2.1, interior_subset hzO.2.2⟩
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hsStar_tend.eventually (hO_open.mem_nhds heStar_O))
      let T₀ : ℝ := max T₁ 0
      have hT₀_nn : 0 ≤ T₀ := le_max_right T₁ 0
      have hST₀_mem : S₀ T₀ (γ sStar) ∈ O_k₀ := hT₁ T₀ (le_max_left T₁ 0)
      let U_ball : Set W := interior D₀ ∩ Metric.ball u₀ ε_b
      have hU_open : IsOpen U_ball := isOpen_interior.inter Metric.isOpen_ball
      let B_open : Set W := U_ball ∩ (S₀ T₀) ⁻¹' O_k₀
      have hB_open : IsOpen B_open :=
        ((hsem.2.2 hT₀_nn).mono (inter_subset_left.trans interior_subset)).isOpen_inter_preimage
          hU_open hO_open
      have hsStar_B : γ sStar ∈ B_open := ⟨hγ_mem sStar hsStar_S.1, hST₀_mem⟩
      refine ⟨B_open, hB_open, ⟨γ sStar, hsStar_B⟩, inter_subset_left, fun z hzB ↦ ?_⟩
      have hzD₀ : z ∈ D₀ := interior_subset hzB.1.1
      obtain ⟨-, e_z, he_z_D₀, he_z_tend⟩ := hI_conv (hO_sub_I hzB.2)
      refine ⟨hzD₀, e_z, he_z_D₀, ?_⟩
      have hshift : Tendsto (fun t ↦ S₀ (t - T₀) (S₀ T₀ z)) atTop (nhds e_z) := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          he_z_tend.comp (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id)
      refine hshift.congr' ((eventually_ge_atTop T₀).mono fun t ht ↦ ?_)
      simpa [sub_add_cancel] using (hsem.2.1 (sub_nonneg.mpr ht) hT₀_nn z hzD₀).symm
  have hcl_int_D₀ : closure (interior D₀) = D₀ := by
    rw [hD₀_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩,
      hD₀_comp.isClosed.closure_eq]
  refine eq_univ_of_forall fun x ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hx_cl : x.1 ∈ closure (interior D₀) := hcl_int_D₀.symm ▸ x.2
  obtain ⟨u₀, hu₀_int, hdist_u₀⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 2) (half_pos hε)
  obtain ⟨B_open, hB_open, ⟨z, hzB⟩, hB_sub, hB_conv⟩ :=
    hlocal_open u₀ hu₀_int (ε / 2) (half_pos hε)
  have hzD₀ : z ∈ D₀ := interior_subset (hB_sub hzB).1
  let zSub : ↥D₀ := ⟨z, hzD₀⟩
  refine ⟨zSub, ?_, ?_⟩
  · exact mem_interior.mpr ⟨Subtype.val ⁻¹' B_open, fun w hw ↦ hB_conv hw,
      hB_open.preimage continuous_subtype_val, hzB⟩
  · rw [Subtype.dist_eq]
    have hdist_zu₀ : dist u₀ z < ε / 2 := by
      rw [dist_comm]
      exact Metric.mem_ball.mp (hB_sub hzB).2
    calc dist x.1 z ≤ dist x.1 u₀ + dist u₀ z := dist_triangle x.1 u₀ z
      _ < ε / 2 + ε / 2 := add_lt_add hdist_u₀ hdist_zu₀
      _ = ε := add_halves ε

end GenericConvergenceHelpers

/-- **Smith–Thieme / Hirsch Generic Convergence Theorem** (Smith & Thieme, *SIAM J. Math. Anal.*
**22** (1991), no. 4, 1081–1101, Theorem 2.6; Hirsch, *SIAM J. Math. Anal.* **16** (1985), no. 3,
423–439; Hirsch, *J. Reine Angew. Math.* **383** (1988), 1–53; Smith, *Monotone Dynamical Systems*,
AMS Math. Surveys Monogr. **41**, 1995, Ch. 2, Theorem 2.6 & Ch. 4, Theorem 1.2):
for a strongly `(K, V)`-monotone $C^1$ ODE semiflow `S` on a compact convex finite-dimensional
domain `D` (`D - D ⊆ V`, `(relInteriorAffine V D).Nonempty`) with closed proper pointed cone
`K ⊆ V` satisfying `(relConeInterior K V).Nonempty`, strongly `(K, V)`-positive tangent
linearization throughout `relInteriorAffine V D`, and `HirschSmithEquilibriumRegularity` on
`(D, V, K)`, the interior in `↥D` of the set of initial states converging to a limit in `D` is
dense in `↥D`. -/
theorem hirsch_smith_generic_convergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Submodule ℝ E} {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    (hKV : (K : Set E) ⊆ V) (hK_int : (relConeInterior K V).Nonempty)
    {D Ω : Set E} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    (hDV : ∀ x ∈ D, ∀ y ∈ D, y - x ∈ V) (hD_int : (relInteriorAffine V D).Nonempty)
    (hΩ_open : IsOpen Ω) (hDΩ : D ⊆ Ω)
    {F : E → E} (hF_c1 : ContDiffOn ℝ 1 F Ω) (hFV : ∀ x ∈ D, F x ∈ V)
    (hpos_int : ∀ x ∈ relInteriorAffine V D, HasStronglyPositiveLinearizationAt K V F x)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ D))
    (hode : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S s x) (F (S t x)) (Ici 0) t)
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    (hreg : HirschSmithEquilibriumRegularity K V S F D) :
    closure (interior {x : ↥D | (x : E) ∈ convergentSetOn S D}) = Set.univ := by
  have _ := And.intro hKV hFV
  obtain ⟨x₀, hx₀_ri⟩ := hD_int
  have hx₀D : x₀ ∈ D := relInteriorAffine_subset V D hx₀_ri
  by_cases hV_nt : Nontrivial ↥V
  · obtain ⟨Q, hCompl⟩ := Submodule.exists_isCompl V
    have hCompl' : IsCompl (LinearMap.range V.subtype) Q :=
      (Submodule.range_subtype V).symm ▸ hCompl
    let π : E →L[ℝ] ↥V :=
      (LinearMap.linearProjOfIsCompl Q V.subtype Subtype.val_injective
        hCompl').toContinuousLinearMap
    have hπ_coe : ∀ u : ↥V, π (u : E) = u := fun u ↦
      LinearMap.linearProjOfIsCompl_apply_left Q V.subtype Subtype.val_injective hCompl' u
    have hπ_mem : ∀ v ∈ V, (π v : E) = v := fun v hv ↦ by
      simpa using congrArg Subtype.val (hπ_coe ⟨v, hv⟩)
    let aff : ↥V → E := fun u ↦ x₀ + (u : E)
    let affInv : E → ↥V := fun x ↦ π (x - x₀)
    have haff_cont : Continuous aff := continuous_const.add continuous_subtype_val
    have haffInv_cont : Continuous affInv :=
      π.continuous.comp (continuous_id.sub continuous_const)
    have h_inv_aff : ∀ u : ↥V, affInv (aff u) = u := fun u ↦ by
      simp [aff, affInv, hπ_coe]
    have h_aff_inv : ∀ x ∈ D, aff (affInv x) = x := fun x hxD ↦ by
      dsimp [aff, affInv]
      rw [hπ_mem (x - x₀) (hDV x₀ hx₀D x hxD), add_sub_cancel]
    let C : PointedCone ℝ ↥V := K.comap V.subtype
    have hC_closed : IsClosed (C : Set ↥V) := hK_closed.preimage continuous_subtype_val
    have hC_proper : C ⊓ -C = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rcases Submodule.mem_inf.mp hu with ⟨huC, hnuC⟩
      have huK : (u : E) ∈ K := huC
      have h1 : (u : E) - 0 ∈ K := by rwa [sub_zero]
      have h2 : 0 - (u : E) ∈ K := by
        have hn : ((-u : ↥V) : E) ∈ K := Submodule.mem_neg.mp hnuC
        simpa using hn
      have h0 : (u : E) = 0 := (eq_of_sub_mem_of_inf_neg_eq_bot hK_proper h1 h2).symm
      exact (Submodule.mem_bot _).mpr (Subtype.ext h0)
    have h_int_C : ∀ u : ↥V, u ∈ interior (C : Set ↥V) ↔ (u : E) ∈ relConeInterior K V := by
      intro u
      rw [mem_interior, mem_relConeInterior_iff]
      constructor
      · rintro ⟨W₀, hW₀C, hW₀_open, huW₀⟩
        refine ⟨u.2, π ⁻¹' W₀, hW₀_open.preimage π.continuous, by simpa [hπ_coe] using huW₀, ?_⟩
        rintro v ⟨hvW₀, hvV⟩
        have hπvC : π v ∈ (C : Set ↥V) := hW₀C hvW₀
        change (π v : E) ∈ (K : Set E) at hπvC
        rwa [hπ_mem v hvV] at hπvC
      · rintro ⟨-, U, hU_open, huU, hUV⟩
        exact ⟨Subtype.val ⁻¹' U, fun w hwU ↦ hUV ⟨hwU, w.2⟩,
          hU_open.preimage continuous_subtype_val, huU⟩
    have hC_int : (interior (C : Set ↥V)).Nonempty := by
      obtain ⟨v₀, hv₀⟩ := hK_int
      exact ⟨⟨v₀, hv₀.1⟩, (h_int_C ⟨v₀, hv₀.1⟩).mpr hv₀⟩
    let D₀ : Set ↥V := aff ⁻¹' D
    let Ω₀ : Set ↥V := aff ⁻¹' Ω
    have hD₀_eq_img : D₀ = affInv '' D := by
      ext u
      constructor
      · intro hu
        exact ⟨aff u, hu, h_inv_aff u⟩
      · rintro ⟨x, hxD, rfl⟩
        change aff (affInv x) ∈ D
        rwa [h_aff_inv x hxD]
    have hD₀_comp : IsCompact D₀ := hD₀_eq_img ▸ hD_comp.image haffInv_cont
    have hD₀_conv : Convex ℝ D₀ := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      change aff (a • u₁ + b • u₂) ∈ D
      have hrew : aff (a • u₁ + b • u₂) = a • aff u₁ + b • aff u₂ := by
        calc x₀ + (a • u₁.1 + b • u₂.1)
            = (a + b) • x₀ + (a • u₁.1 + b • u₂.1) := by rw [hab, one_smul]
          _ = a • (x₀ + u₁.1) + b • (x₀ + u₂.1) := by
              rw [add_smul, smul_add, smul_add]
              abel
      rw [hrew]
      exact hD_conv hu₁ hu₂ ha hb hab
    have h_int_D₀ : ∀ u : ↥V, u ∈ interior D₀ ↔ aff u ∈ relInteriorAffine V D := by
      intro u
      rw [mem_interior, mem_relInteriorAffine_iff]
      constructor
      · rintro ⟨W₀, hW₀D, hW₀_open, huW₀⟩
        refine ⟨hW₀D huW₀, affInv ⁻¹' W₀, hW₀_open.preimage haffInv_cont,
          by simpa [h_inv_aff] using huW₀, fun y hyW₀ hyuV ↦ ?_⟩
        have hyx₀ : y - x₀ ∈ V := by
          have hrew : y - x₀ = (y - aff u) + u.1 := by dsimp [aff]; abel
          rw [hrew]
          exact V.add_mem hyuV u.2
        have haff_y : aff (affInv y) = y := by
          dsimp [aff, affInv]
          rw [hπ_mem (y - x₀) hyx₀, add_sub_cancel]
        rw [← haff_y]
        exact hW₀D hyW₀
      · rintro ⟨-, U, hU_open, huU, hUD⟩
        refine ⟨aff ⁻¹' U, fun w hwU ↦ hUD (aff w) hwU ?_, hU_open.preimage haff_cont, huU⟩
        have hrew : aff w - aff u = (w - u : ↥V).1 := by dsimp [aff]; abel
        rw [hrew]
        exact (w - u).2
    have h0_int : (0 : ↥V) ∈ interior D₀ := (h_int_D₀ 0).mpr (by simpa [aff] using hx₀_ri)
    have hΩ₀_open : IsOpen Ω₀ := hΩ_open.preimage haff_cont
    have hD₀Ω₀ : D₀ ⊆ Ω₀ := preimage_mono hDΩ
    let f : ↥V → ↥V := fun u ↦ π (F (aff u))
    let S₀ : ℝ → ↥V → ↥V := fun t u ↦ affInv (S t (aff u))
    have hf_c1 : ContDiffOn ℝ 1 f Ω₀ := by
      have haff_c1 : ContDiff ℝ 1 aff := contDiff_const.add V.subtypeL.contDiff
      exact π.contDiff.comp_contDiffOn (hF_c1.comp haff_c1.contDiffOn fun _ hu ↦ hu)
    have haff_S₀ : ∀ u ∈ D₀, ∀ t : ℝ, 0 ≤ t → aff (S₀ t u) = S t (aff u) := fun u hu t ht ↦
      h_aff_inv (S t (aff u)) (hinv ht hu)
    have hsem₀ : IsSemiflowOn S₀ D₀ := by
      refine ⟨fun u hu ↦ by simp [S₀, hsem.1 (aff u) hu, h_inv_aff],
        fun t s ht hs u hu ↦ ?_,
        fun t ht ↦ haffInv_cont.comp_continuousOn
          ((hsem.2.2 ht).comp haff_cont.continuousOn fun _ hw ↦ hw)⟩
      dsimp [S₀]
      rw [hsem.2.1 ht hs (aff u) hu, h_aff_inv (S s (aff u)) (hinv hs hu)]
    have hinv₀ : IsForwardInvariant S₀ D₀ := fun t ht u hu ↦ by
      change aff (S₀ t u) ∈ D
      rw [haff_S₀ u hu t ht]
      exact hinv ht hu
    have hjoint₀ : ContinuousOn (fun p : ℝ × ↥V ↦ S₀ p.1 p.2) (Ici 0 ×ˢ D₀) :=
      haffInv_cont.comp_continuousOn
        (hjoint.comp (continuousOn_fst.prodMk (haff_cont.comp_continuousOn continuousOn_snd))
          fun _ hp ↦ ⟨(mem_prod.mp hp).1, (mem_prod.mp hp).2⟩)
    have hode₀ : ∀ u ∈ D₀, ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun s ↦ S₀ s u) (f (S₀ t u)) (Ici 0) t := fun u hu t ht ↦ by
      have haffInv_fd : HasFDerivAt affInv π (S t (aff u)) :=
        π.hasFDerivAt.comp (S t (aff u))
          ((hasFDerivAt_id (𝕜 := ℝ) (S t (aff u))).sub_const x₀)
      have hd := haffInv_fd.comp_hasDerivWithinAt t (hode (aff u) hu t ht)
      refine hd.congr_deriv ?_
      dsimp [f]
      rw [haff_S₀ u hu t ht]
    have hstrong₀ : IsStronglyConeMonotoneOn C ⊤ S₀ D₀ := by
      refine ⟨fun t ht u₁ u₂ hu₁ hu₂ hu₁₂ ↦ ?_, fun t ht u₁ u₂ hu₁ hu₂ hu₁₂ hne ↦ ?_⟩
      · change (S₀ t u₂ - S₀ t u₁ : ↥V).1 ∈ K
        have hrew : (S₀ t u₂ - S₀ t u₁ : ↥V).1 = S t (aff u₂) - S t (aff u₁) := by
          calc (S₀ t u₂ - S₀ t u₁ : ↥V).1 = aff (S₀ t u₂) - aff (S₀ t u₁) := by
                dsimp [aff]; abel
            _ = S t (aff u₂) - S t (aff u₁) := by
                rw [haff_S₀ u₂ hu₂ t ht, haff_S₀ u₁ hu₁ t ht]
        rw [hrew]
        have hu_diff : aff u₂ - aff u₁ ∈ K := by
          have hr : aff u₂ - aff u₁ = (u₂ - u₁ : ↥V).1 := by dsimp [aff]; abel
          rw [hr]
          exact hu₁₂
        exact hstrong.1 ht hu₁ hu₂ hu_diff
      · rw [relConeInterior_top, h_int_C]
        have hrew : (S₀ t u₂ - S₀ t u₁ : ↥V).1 = S t (aff u₂) - S t (aff u₁) := by
          calc (S₀ t u₂ - S₀ t u₁ : ↥V).1 = aff (S₀ t u₂) - aff (S₀ t u₁) := by
                dsimp [aff]; abel
            _ = S t (aff u₂) - S t (aff u₁) := by
                rw [haff_S₀ u₂ hu₂ t ht.le, haff_S₀ u₁ hu₁ t ht.le]
        rw [hrew]
        have hu_diff : aff u₂ - aff u₁ ∈ K := by
          have hr : aff u₂ - aff u₁ = (u₂ - u₁ : ↥V).1 := by dsimp [aff]; abel
          rw [hr]
          exact hu₁₂
        have haff_ne : aff u₁ ≠ aff u₂ := fun h_eq ↦
          hne (by rw [← h_inv_aff u₁, ← h_inv_aff u₂, h_eq])
        exact hstrong.2 ht hu₁ hu₂ hu_diff haff_ne
    have hpos_tr : ∀ u : ↥V, HasStronglyPositiveLinearizationAt K V F (aff u) →
        HasStronglyPositiveLinearizationAt C ⊤ f u := fun u hpos_u ↦ by
      have : CompleteSpace ↥(⊤ : Submodule ℝ ↥V) :=
        (isClosed_univ : IsClosed ((⊤ : Submodule ℝ ↥V) : Set ↥V)).completeSpace_coe
      rcases hasStronglyPositiveLinearizationAt_iff.mp hpos_u with ⟨hdiffF, hFV_der, hexp_pos⟩
      let L_sub : ↥V →L[ℝ] ↥V := tangentLinearization V F (aff u) hFV_der
      have haff_fd : HasFDerivAt aff V.subtypeL u := V.subtypeL.hasFDerivAt.const_add x₀
      have hf_fd0 : HasFDerivAt f (π.comp ((fderiv ℝ F (aff u)).comp V.subtypeL)) u :=
        π.hasFDerivAt.comp u (hdiffF.hasFDerivAt.comp u haff_fd)
      have hL_eq : π.comp ((fderiv ℝ F (aff u)).comp V.subtypeL) = L_sub := by
        ext v : 1
        apply Subtype.ext
        change (π (fderiv ℝ F (aff u) (v : E)) : E) = fderiv ℝ F (aff u) (v : E)
        exact hπ_mem _ (hFV_der v.1 v.2)
      have hf_fd : HasFDerivAt f L_sub u := hL_eq ▸ hf_fd0
      have h_top : ∀ w ∈ (⊤ : Submodule ℝ ↥V), fderiv ℝ f u w ∈ (⊤ : Submodule ℝ ↥V) :=
        fun _ _ ↦ trivial
      refine hasStronglyPositiveLinearizationAt_iff.mpr
        ⟨hf_fd.differentiableAt, h_top, fun t ht w hwC hw_ne ↦ ?_⟩
      rw [relConeInterior_top, h_int_C]
      have hcomm_top : ∀ y : ↥(⊤ : Submodule ℝ ↥V),
          ((t • tangentLinearization ⊤ f u h_top) y : ↥V) = (t • L_sub) (y : ↥V) := fun y ↦ by
        simp [hf_fd.fderiv]
      have hexp_eq := apply_exp_eq_of_comm (⊤ : Submodule ℝ ↥V).subtypeL
        (t • tangentLinearization ⊤ f u h_top) (t • L_sub) hcomm_top w
      have hw_val_ne : (w : ↥V) ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
      have hres := hexp_pos ht (w : ↥V) hwC hw_val_ne
      exact congrArg Subtype.val hexp_eq ▸ hres
    have hpos_int₀ : ∀ u ∈ interior D₀, HasStronglyPositiveLinearizationAt C ⊤ f u :=
      fun u hu_int ↦ hpos_tr u (hpos_int (aff u) ((h_int_D₀ u).mp hu_int))
    have hstat_iff : ∀ u ∈ D₀, IsStationaryPoint S₀ u ↔ IsStationaryPoint S (aff u) := by
      intro u hu
      constructor
      · intro hst t ht
        rw [← haff_S₀ u hu t ht, hst ht]
      · intro hst t ht
        dsimp [S₀]
        rw [hst ht, h_inv_aff]
    have hreg₀ : HirschSmithEquilibriumRegularity C ⊤ S₀ f D₀ := by
      refine hirschSmithEquilibriumRegularity_iff.mpr fun e heD₀ he_stat ↦ ?_
      rcases hirschSmithEquilibriumRegularity_iff.mp hreg (aff e) heD₀
          ((hstat_iff e heD₀).mp he_stat) with hiso | hext | ⟨he_ri, hpos_e⟩
      · rcases isIsolatedStationaryPointOn_iff.mp hiso with ⟨U, hU, heU, hU_iso⟩
        refine Or.inl (isIsolatedStationaryPointOn_iff.mpr
          ⟨aff ⁻¹' U, hU.preimage haff_cont, heU, fun e' ⟨he'U, he'D₀⟩ he'_stat ↦ ?_⟩)
        have haff_eq := hU_iso (aff e') ⟨he'U, he'D₀⟩ ((hstat_iff e' he'D₀).mp he'_stat)
        rw [← h_inv_aff e', ← h_inv_aff e, haff_eq]
      · rcases isConeExtremalOn_iff.mp hext with hmin | hmax
        · refine Or.inr (Or.inl (isConeExtremalOn_iff.mpr (Or.inl fun z hzD₀ ↦ ?_)))
          change (z - e : ↥V).1 ∈ K
          have hr : (z - e : ↥V).1 = aff z - aff e := by dsimp [aff]; abel
          rw [hr]
          exact hmin (aff z) hzD₀
        · refine Or.inr (Or.inl (isConeExtremalOn_iff.mpr (Or.inr fun z hzD₀ ↦ ?_)))
          change (e - z : ↥V).1 ∈ K
          have hr : (e - z : ↥V).1 = aff e - aff z := by dsimp [aff]; abel
          rw [hr]
          exact hmax (aff z) hzD₀
      · exact Or.inr (Or.inr ⟨relInteriorAffine_top D₀ ▸ (h_int_D₀ e).mpr he_ri, hpos_tr e hpos_e⟩)
    have hfull := hirsch_smith_full_dim hC_closed hC_proper hC_int hD₀_comp hD₀_conv h0_int
      hΩ₀_open hD₀Ω₀ hf_c1 hpos_int₀ hsem₀ hinv₀ hjoint₀ hode₀ hstrong₀ hreg₀
    have hinv_mem : ∀ x : ↥D, affInv x.1 ∈ D₀ := fun x ↦ by
      change aff (affInv x.1) ∈ D
      rw [h_aff_inv x.1 x.2]
      exact x.2
    let homeoD : ↥D₀ ≃ₜ ↥D :=
      { toFun := fun u ↦ ⟨aff u.1, u.2⟩
        invFun := fun x ↦ ⟨affInv x.1, hinv_mem x⟩
        left_inv := fun u ↦ Subtype.ext (h_inv_aff u.1)
        right_inv := fun x ↦ Subtype.ext (h_aff_inv x.1 x.2)
        continuous_toFun := (haff_cont.comp continuous_subtype_val).subtype_mk fun u ↦ u.2
        continuous_invFun := (haffInv_cont.comp continuous_subtype_val).subtype_mk hinv_mem }
    have himg_conv : homeoD '' {u : ↥D₀ | (u : ↥V) ∈ convergentSetOn S₀ D₀} =
        {x : ↥D | (x : E) ∈ convergentSetOn S D} := by
      ext x
      constructor
      · rintro ⟨u, ⟨-, e₀, he₀D₀, he₀_tend⟩, rfl⟩
        refine ⟨u.2, aff e₀, he₀D₀, ?_⟩
        have h1 : Tendsto (fun t ↦ aff (S₀ t u.1)) atTop (nhds (aff e₀)) :=
          (haff_cont.tendsto e₀).comp he₀_tend
        exact h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ haff_S₀ u.1 u.2 t ht)
      · rintro ⟨-, e, heD, he_tend⟩
        refine ⟨homeoD.symm x, ⟨(homeoD.symm x).2, affInv e, ?_, ?_⟩, homeoD.apply_symm_apply x⟩
        · change aff (affInv e) ∈ D
          rwa [h_aff_inv e heD]
        · have h1 : Tendsto (fun t ↦ affInv (S t x.1)) atTop (nhds (affInv e)) :=
            (haffInv_cont.tendsto e).comp he_tend
          refine h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
          change affInv (S t x.1) = affInv (S t (aff (affInv x.1)))
          rw [h_aff_inv x.1 x.2]
    calc closure (interior {x : ↥D | (x : E) ∈ convergentSetOn S D})
        = closure (interior (homeoD '' {u : ↥D₀ | (u : ↥V) ∈ convergentSetOn S₀ D₀})) := by
          rw [himg_conv]
      _ = homeoD '' closure (interior {u : ↥D₀ | (u : ↥V) ∈ convergentSetOn S₀ D₀}) := by
          rw [← homeoD.image_interior, ← homeoD.image_closure]
      _ = homeoD '' Set.univ := by rw [hfull]
      _ = Set.univ := image_univ.trans homeoD.surjective.range_eq
  · rw [not_nontrivial_iff_subsingleton] at hV_nt
    have hD_single : ∀ y ∈ D, y = x₀ := fun y hyD ↦ by
      have hsub : (⟨y - x₀, hDV x₀ hx₀D y hyD⟩ : ↥V) = (0 : ↥V) := Subsingleton.elim _ _
      exact sub_eq_zero.mp (congrArg Subtype.val hsub)
    have hconv_univ : {x : ↥D | (x : E) ∈ convergentSetOn S D} = Set.univ := by
      refine eq_univ_of_forall fun x ↦ ⟨x.2, x₀, hx₀D, ?_⟩
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (hD_single (S t x.1) (hinv ht x.2)).symm)
    rw [hconv_univ, interior_univ, closure_univ]

/-- Under the hypotheses of `hirsch_smith_generic_convergence`, the set of non-convergent initial
conditions in `↥D` is nowhere dense in the subspace topology on `↥D`. -/
theorem isNowhereDense_nonConvergentSubtype_of_hirsch_smith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Submodule ℝ E} {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    (hKV : (K : Set E) ⊆ V) (hK_int : (relConeInterior K V).Nonempty)
    {D Ω : Set E} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    (hDV : ∀ x ∈ D, ∀ y ∈ D, y - x ∈ V) (hD_int : (relInteriorAffine V D).Nonempty)
    (hΩ_open : IsOpen Ω) (hDΩ : D ⊆ Ω)
    {F : E → E} (hF_c1 : ContDiffOn ℝ 1 F Ω) (hFV : ∀ x ∈ D, F x ∈ V)
    (hpos_int : ∀ x ∈ relInteriorAffine V D, HasStronglyPositiveLinearizationAt K V F x)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ D))
    (hode : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S s x) (F (S t x)) (Ici 0) t)
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    (hreg : HirschSmithEquilibriumRegularity K V S F D) :
    IsNowhereDense {x : ↥D | (x : E) ∉ convergentSetOn S D} := by
  have hcl := hirsch_smith_generic_convergence hK_closed hK_proper hKV hK_int hD_comp hD_conv hDV
    hD_int hΩ_open hDΩ hF_c1 hFV hpos_int hsem hinv hjoint hode hstrong hreg
  have hcompl : {x : ↥D | (x : E) ∉ convergentSetOn S D} =
      ({x : ↥D | (x : E) ∈ convergentSetOn S D})ᶜ := rfl
  rw [IsNowhereDense, hcompl, closure_compl, interior_compl, hcl, compl_univ]

/-- **Boundary-regularity generic convergence**: when `F` has strongly `(K, V)`-positive
linearization throughout `relInteriorAffine V D`, interior stationary points are automatically
regular, so generic convergence holds whenever every boundary stationary point
`e ∈ D \ relInteriorAffine V D` is isolated in the stationary set of `D` or cone-extremal in `D`.
-/
theorem hirsch_smith_generic_convergence_of_boundary_extremal_or_isolated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Submodule ℝ E} {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    (hKV : (K : Set E) ⊆ V) (hK_int : (relConeInterior K V).Nonempty)
    {D Ω : Set E} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    (hDV : ∀ x ∈ D, ∀ y ∈ D, y - x ∈ V) (hD_int : (relInteriorAffine V D).Nonempty)
    (hΩ_open : IsOpen Ω) (hDΩ : D ⊆ Ω)
    {F : E → E} (hF_c1 : ContDiffOn ℝ 1 F Ω) (hFV : ∀ x ∈ D, F x ∈ V)
    (hpos_int : ∀ x ∈ relInteriorAffine V D, HasStronglyPositiveLinearizationAt K V F x)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ D))
    (hode : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S s x) (F (S t x)) (Ici 0) t)
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    (hbdy : ∀ e ∈ D, e ∉ relInteriorAffine V D → IsStationaryPoint S e →
      IsIsolatedStationaryPointOn S D e ∨ IsConeExtremalOn K D e) :
    closure (interior {x : ↥D | (x : E) ∈ convergentSetOn S D}) = Set.univ ∧
      IsNowhereDense {x : ↥D | (x : E) ∉ convergentSetOn S D} := by
  have hreg : HirschSmithEquilibriumRegularity K V S F D :=
    hirschSmithEquilibriumRegularity_iff.mpr fun e heD he_stat ↦ by
      by_cases he_int : e ∈ relInteriorAffine V D
      · exact Or.inr (Or.inr ⟨he_int, hpos_int e he_int⟩)
      · rcases hbdy e heD he_int he_stat with hiso | hext
        · exact Or.inl hiso
        · exact Or.inr (Or.inl hext)
  exact ⟨hirsch_smith_generic_convergence hK_closed hK_proper hKV hK_int hD_comp hD_conv hDV
      hD_int hΩ_open hDΩ hF_c1 hFV hpos_int hsem hinv hjoint hode hstrong hreg,
    isNowhereDense_nonConvergentSubtype_of_hirsch_smith hK_closed hK_proper hKV hK_int hD_comp
      hD_conv hDV hD_int hΩ_open hDΩ hF_c1 hFV hpos_int hsem hinv hjoint hode hstrong hreg⟩

/-- **Isolated-equilibria generic convergence**: if every stationary point of `S` in `D` is
isolated among stationary points in `D`, then the interior of the convergent set is dense in `↥D`
and the non-convergent complement is nowhere dense in `↥D`. -/
theorem hirsch_smith_generic_convergence_of_isolated_stationaryPoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Submodule ℝ E} {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    (hKV : (K : Set E) ⊆ V) (hK_int : (relConeInterior K V).Nonempty)
    {D Ω : Set E} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    (hDV : ∀ x ∈ D, ∀ y ∈ D, y - x ∈ V) (hD_int : (relInteriorAffine V D).Nonempty)
    (hΩ_open : IsOpen Ω) (hDΩ : D ⊆ Ω)
    {F : E → E} (hF_c1 : ContDiffOn ℝ 1 F Ω) (hFV : ∀ x ∈ D, F x ∈ V)
    (hpos_int : ∀ x ∈ relInteriorAffine V D, HasStronglyPositiveLinearizationAt K V F x)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ D))
    (hode : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S s x) (F (S t x)) (Ici 0) t)
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    (hiso : ∀ e ∈ D, IsStationaryPoint S e → IsIsolatedStationaryPointOn S D e) :
    closure (interior {x : ↥D | (x : E) ∈ convergentSetOn S D}) = Set.univ ∧
      IsNowhereDense {x : ↥D | (x : E) ∉ convergentSetOn S D} :=
  hirsch_smith_generic_convergence_of_boundary_extremal_or_isolated hK_closed hK_proper hKV hK_int
    hD_comp hD_conv hDV hD_int hΩ_open hDΩ hF_c1 hFV hpos_int hsem hinv hjoint hode hstrong
    fun e heD _ he_stat ↦ Or.inl (hiso e heD he_stat)

/-- **Finite-equilibria generic convergence**: if `S` has only finitely many stationary points in
`D`, then every stationary point in `D` is isolated and generic convergence holds. -/
theorem hirsch_smith_generic_convergence_of_finite_stationaryPoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Submodule ℝ E} {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    (hKV : (K : Set E) ⊆ V) (hK_int : (relConeInterior K V).Nonempty)
    {D Ω : Set E} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    (hDV : ∀ x ∈ D, ∀ y ∈ D, y - x ∈ V) (hD_int : (relInteriorAffine V D).Nonempty)
    (hΩ_open : IsOpen Ω) (hDΩ : D ⊆ Ω)
    {F : E → E} (hF_c1 : ContDiffOn ℝ 1 F Ω) (hFV : ∀ x ∈ D, F x ∈ V)
    (hpos_int : ∀ x ∈ relInteriorAffine V D, HasStronglyPositiveLinearizationAt K V F x)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ D))
    (hode : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ S s x) (F (S t x)) (Ici 0) t)
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    (hfin : {e ∈ D | IsStationaryPoint S e}.Finite) :
    closure (interior {x : ↥D | (x : E) ∈ convergentSetOn S D}) = Set.univ ∧
      IsNowhereDense {x : ↥D | (x : E) ∉ convergentSetOn S D} := by
  refine hirsch_smith_generic_convergence_of_isolated_stationaryPoints hK_closed hK_proper hKV
    hK_int hD_comp hD_conv hDV hD_int hΩ_open hDΩ hF_c1 hFV hpos_int hsem hinv hjoint hode hstrong
    fun e _ _ ↦ ?_
  let others : Set E := {e' ∈ D | IsStationaryPoint S e'} \ {e}
  have hcl : IsClosed others := hfin.sdiff.isClosed
  refine isIsolatedStationaryPointOn_iff.mpr
    ⟨othersᶜ, hcl.isOpen_compl, fun hmem ↦ hmem.2 rfl, fun e' ⟨he'U, he'D⟩ he's ↦ ?_⟩
  by_contra hne
  exact he'U ⟨⟨he'D, he's⟩, hne⟩

end Dynamics
