module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HolderAction

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Leaf Intersection from Hausdorff Unstable Leaf Space

This module completes the proof of `global_leaf_intersection_of_t2`: whenever the unstable leaf
space `E / W^u(F)` of the lifted codimension-one Anosov homeomorphism `F : E ≃ₜ E` is Hausdorff
(`ht2`), every global stable leaf intersects every global unstable leaf:
`∀ x y : E, (stableSet F x ∩ unstableSet F y).Nonempty`.
-/

@[expose] public section

namespace Dynamics

open Filter Metric Set Topology

section GlobalLeafIntersectionOfHausdorff

variable {E M : Type*} [MetricSpace E] [CompleteSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  {P : E → M} {r₁ : ℝ} {f : M ≃ₜ M} {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ : ℝ}

/-- If two strictly increasing homeomorphisms `f₁, f₂ : ℝ ≃ₜ ℝ` intertwine a monotone function `ψ`
with positive affine maps and the images of a maximal flat interval `Icc A B` overlap on `Ioo A B`,
then `f₁ A = f₂ A` and `f₁ B = f₂ B`. -/
private lemma maximal_flat_endpoints_eq {ψ : ℝ → ℝ} {A B v : ℝ} (hAB : A < B)
    (hflat : ∀ t : ℝ, ψ t = v ↔ t ∈ Set.Icc A B)
    {f₁ f₂ : ℝ ≃ₜ ℝ} (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    {c₁ d₁ c₂ d₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hψ₁ : ∀ t : ℝ, ψ (f₁ t) = c₁ * ψ t + d₁)
    (hψ₂ : ∀ t : ℝ, ψ (f₂ t) = c₂ * ψ t + d₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo A B) (ht₂ : t₂ ∈ Set.Ioo A B)
    (heq : f₁ t₁ = f₂ t₂) :
    f₁ A = f₂ A ∧ f₁ B = f₂ B := by
  have hv1 : ψ t₁ = v := (hflat t₁).mpr ⟨ht₁.1.le, ht₁.2.le⟩
  have hv2 : ψ t₂ = v := (hflat t₂).mpr ⟨ht₂.1.le, ht₂.2.le⟩
  have hval : c₁ * v + d₁ = c₂ * v + d₂ := by
    have h := congrArg ψ heq; rwa [hψ₁, hψ₂, hv1, hv2] at h
  have hmem₁ : ∀ x : ℝ, ψ x = c₁ * v + d₁ ↔ x ∈ f₁ '' Set.Icc A B := fun x ↦ by
    constructor
    · intro hx
      refine ⟨f₁.symm x, (hflat (f₁.symm x)).mp ?_, f₁.apply_symm_apply x⟩
      have h1 := hψ₁ (f₁.symm x); rw [f₁.apply_symm_apply, hx] at h1
      nlinarith
    · rintro ⟨s, hs, rfl⟩; rw [hψ₁, (hflat s).mpr hs]
  have hmem₂ : ∀ x : ℝ, ψ x = c₂ * v + d₂ ↔ x ∈ f₂ '' Set.Icc A B := fun x ↦ by
    constructor
    · intro hx
      refine ⟨f₂.symm x, (hflat (f₂.symm x)).mp ?_, f₂.apply_symm_apply x⟩
      have h1 := hψ₂ (f₂.symm x); rw [f₂.apply_symm_apply, hx] at h1
      nlinarith
    · rintro ⟨s, hs, rfl⟩; rw [hψ₂, (hflat s).mpr hs]
  have hset_eq : f₁ '' Set.Icc A B = f₂ '' Set.Icc A B := by
    ext x; rw [← hmem₁, ← hmem₂, hval]
  have hA1 : f₁ A ∈ f₂ '' Set.Icc A B := hset_eq ▸ ⟨A, ⟨le_rfl, hAB.le⟩, rfl⟩
  have hA2 : f₂ A ∈ f₁ '' Set.Icc A B := hset_eq.symm ▸ ⟨A, ⟨le_rfl, hAB.le⟩, rfl⟩
  have hB1 : f₁ B ∈ f₂ '' Set.Icc A B := hset_eq ▸ ⟨B, ⟨hAB.le, le_rfl⟩, rfl⟩
  have hB2 : f₂ B ∈ f₁ '' Set.Icc A B := hset_eq.symm ▸ ⟨B, ⟨hAB.le, le_rfl⟩, rfl⟩
  obtain ⟨s₁, hs₁, hfs₁⟩ := hA1
  obtain ⟨s₂, hs₂, hfs₂⟩ := hA2
  obtain ⟨r₁', hr₁', hfr₁⟩ := hB1
  obtain ⟨r₂', hr₂', hfr₂⟩ := hB2
  exact ⟨le_antisymm (hfs₂ ▸ hf₁.monotone hs₂.1) (hfs₁ ▸ hf₂.monotone hs₁.1),
    le_antisymm (hfr₁ ▸ hf₂.monotone hr₁'.2) (hfr₂ ▸ hf₁.monotone hr₂'.2)⟩

/-- **Main Hausdorff-to-Global-Intersection Theorem**: if the unstable leaf space `E / W^u(F)` is
Hausdorff (`ht2`), then every stable leaf intersects every unstable leaf on the universal cover. -/
theorem global_leaf_intersection_of_t2
    (hP : IsCoveringMap P) (hr₁ : 0 < r₁)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hdeck_sep : ∀ g : deck P, g ≠ 1 → ∀ a : E, r₁ ≤ dist a (g • a))
    (hsem : ∀ x : E, P (F x) = f (P x))
    (hexp : IsTwoSidedExpansive f) (hshad : HasTwoSidedShadowing f)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (ht2 : ∀ x₁ x₂ : E, ∀ y z : ℕ → E,
      Tendsto y atTop (nhds x₁) → Tendsto z atTop (nhds x₂) →
      (∀ m : ℕ, z m ∈ unstableSet F (y m)) → x₂ ∈ unstableSet F x₁) :
    ∀ x y : E, (stableSet F x ∩ unstableSet F y).Nonempty := by
  -- Step 1: Lifted orientation-preserving periodic point `x₀` with full unstable saturation.
  obtain ⟨x₀, k, hk_pos, g₀, hfix₀, hpres₀⟩ :=
    exists_lifted_periodic_orientationPreserving hP hdeck_iso hsem hexp hshad
      hlam hε hr₀ hcon_s hcon_u hpos hh hinc
  have hsat₀ : ∀ y : E, (stableSet F x₀ ∩ unstableSet F y).Nonempty :=
    unstableSaturation_eq_univ_of_periodic_of_t2 hdeck_iso hsem hlam hε hr₀ hcon_s hcon_u
      hpos hh hinc ht2 hk_pos hfix₀ hpres₀
  -- Step 2: Parametrize `W^s(F, x₀)` by `ℝ` (`e_s 0 = x₀`) and define leaf projection `π : E → ℝ`.
  obtain ⟨e_s, he_s0, he_s_lt⟩ :=
    exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc x₀
  have hpi_ex : ∀ y : E, ∃! t : ℝ, (e_s t : E) ∈ unstableSet F y := fun y ↦ by
    obtain ⟨z, hzs, hzu⟩ := hsat₀ y
    refine ⟨e_s.symm ⟨z, hzs⟩, by simpa using hzu, fun t ht ↦ ?_⟩
    have hsub := subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u
      hpos hh hinc x₀ y
    have heq := hsub ⟨(e_s t).2, ht⟩ ⟨hzs, hzu⟩
    exact e_s.injective (Subtype.ext (by simpa using heq))
  let π : E → ℝ := fun y ↦ (hpi_ex y).choose
  have hπ_mem : ∀ y : E, (e_s (π y) : E) ∈ unstableSet F y := fun y ↦ (hpi_ex y).choose_spec.1
  have hπ_eq_of_u : ∀ {y : E} {t : ℝ}, (e_s t : E) ∈ unstableSet F y → π y = t :=
    fun ht ↦ ((hpi_ex _).choose_spec.2 _ ht).symm
  have hπ_u_iff : ∀ a b : E, b ∈ unstableSet F a ↔ π a = π b := fun a b ↦ by
    constructor
    · intro hab
      exact hπ_eq_of_u (mem_unstableSet_trans hab (hπ_mem b))
    · intro hpeq
      exact mem_unstableSet_trans (hπ_mem a) (mem_unstableSet_comm.mp (hpeq ▸ hπ_mem b))
  have hπ_lt_iff : ∀ a b : E, LeafLt F hpos a b ↔ π a < π b := fun a b ↦ by
    constructor
    · intro hab
      have hlt' : LeafLt F hpos (e_s (π a) : E) (e_s (π b) : E) :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (hπ_mem a) (hπ_mem b) hab
      rcases lt_trichotomy (π a) (π b) with hlt | heq | hgt
      · exact hlt
      · exfalso; exact notMem_unstableHalfPos_self F hpos _ (heq ▸ hlt'.1)
      · exfalso; exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlt' (he_s_lt hgt)
    · intro hlt
      exact leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_comm.mp (hπ_mem a)) (mem_unstableSet_comm.mp (hπ_mem b)) (he_s_lt hlt)
  have hπ_es : ∀ t : ℝ, π (e_s t : E) = t := fun t ↦ hπ_eq_of_u (mem_unstableSet_self F _)
  have hπ_cont : Continuous π := by
    rw [continuous_iff_continuousAt]; intro y; rw [Metric.continuousAt_iff]; intro δ hδ
    have hVpos : y ∈ unstableHalfPos F hpos (e_s (π y - δ) : E) :=
      ((hπ_lt_iff _ y).mpr (by rw [hπ_es]; linarith)).1
    have hVneg : y ∈ unstableHalfNeg F hpos (e_s (π y + δ) : E) :=
      ((hπ_lt_iff y _).mpr (by rw [hπ_es]; linarith)).2
    have hopen : IsOpen (unstableHalfPos F hpos (e_s (π y - δ) : E) ∩
        unstableHalfNeg F hpos (e_s (π y + δ) : E)) :=
      (unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc _).2.1.inter
        (unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc _).1
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen y ⟨hVpos, hVneg⟩
    refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
    obtain ⟨hz1, hz2⟩ := hr_sub hz
    have hlt1 : π y - δ < π z := by
      have h1 := (leafLt_iff_mem_unstableHalfPos_of_t2 hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        ht2 _ z).mpr hz1
      simpa only [hπ_es] using (hπ_lt_iff _ z).mp h1
    have hlt2 : π z < π y + δ := by
      rcases leafLt_trichotomy_of_t2 hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          ht2 z (e_s (π y + δ) : E) with hu | hlt | hgt
      · exfalso
        exact notMem_unstableHalfNeg_self F hpos _
          ((unstableHalfSpaces_saturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc hu).1 hz2)
      · simpa only [hπ_es] using (hπ_lt_iff z _).mp hlt
      · exfalso
        exact Set.disjoint_left.mp
          (unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc _).2.2.2.2.1
          hz2 hgt.1
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  -- Step 3: Orientation-preserving deck subgroup `Γ ≤ deck P`, cocompact domain `K`, action `φ`.
  obtain ⟨Γ, hΓ_iff, hΓ_idx, hΓ_norm⟩ :=
    exists_orientationPreservingDeck_subgroup hdeck_iso hsem hlam hε hr₀ hcon_s hcon_u
      hpos hh hinc
  obtain ⟨K, hK_comp, hK_cov⟩ :=
    exists_compact_fundamental_domain hP hr₁ hP_lift hP_loc_iso Γ hΓ_idx
  have hΓ_nontriv : Nontrivial Γ := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hK_univ : K = Set.univ := Set.eq_univ_iff_forall.mpr fun a ↦ by
      obtain ⟨g, hg, hga⟩ := hK_cov a
      have hg1 : g = 1 := congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨g, hg⟩ 1)
      simpa only [hg1, one_smul] using hga
    have hcomp_E : CompactSpace E := isCompact_univ_iff.mp (hK_univ ▸ hK_comp)
    have hcomp_Ws : IsCompact (stableSet F x₀) :=
      (isClosed_stableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc x₀).isCompact
    have hcomp_R : IsCompact (Set.univ : Set ℝ) := by
      have : CompactSpace ↥(stableSet F x₀) := isCompact_iff_compactSpace.mp hcomp_Ws
      exact isCompact_univ_iff.mpr e_s.symm.compactSpace
    obtain ⟨R, hR⟩ := hcomp_R.isBounded.subset_closedBall (0 : ℝ)
    have hmem := hR (Set.mem_univ (|R| + 1))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
    linarith [le_abs_self R]
  have hdeck_s : ∀ g : deck P, ∀ a b : E,
      b ∈ stableSet F a ↔ g • b ∈ stableSet F (g • a) := fun g ↦
    (deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g).1
  have hdeck_u : ∀ g : deck P, ∀ a b : E,
      b ∈ unstableSet F a ↔ g • b ∈ unstableSet F (g • a) := fun g ↦
    (deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g).2
  let φ_fun : Γ → ℝ → ℝ := fun g t ↦ π (g.1 • (e_s t : E))
  have hφ_eqv : ∀ g : Γ, ∀ y : E, π (g.1 • y) = φ_fun g (π y) := fun g y ↦ by
    dsimp only [φ_fun]
    exact (hπ_u_iff _ _).mp ((hdeck_u g.1 _ _).mp (hπ_mem y))
  have hφ_cont : ∀ g : Γ, Continuous (φ_fun g) := fun g ↦
    hπ_cont.comp ((g.1.1.continuous).comp (continuous_subtype_val.comp e_s.continuous))
  let φ : Γ →* (ℝ ≃ₜ ℝ) :=
    { toFun := fun g ↦
        { toFun := φ_fun g
          invFun := φ_fun g⁻¹
          left_inv := fun t ↦ by
            rw [← hφ_eqv g⁻¹, ← mul_smul, Subgroup.coe_inv, inv_mul_cancel, one_smul, hπ_es]
          right_inv := fun t ↦ by
            rw [← hφ_eqv g, ← mul_smul, Subgroup.coe_inv, mul_inv_cancel, one_smul, hπ_es]
          continuous_toFun := hφ_cont g
          continuous_invFun := hφ_cont g⁻¹ }
      map_one' := by ext t; simp [φ_fun, hπ_es]
      map_mul' := fun g₁ g₂ ↦ by
        ext t
        change π ((g₁.1 * g₂.1) • (e_s t : E)) = φ_fun g₁ (π (g₂.1 • (e_s t : E)))
        rw [mul_smul, hφ_eqv g₁] }
  have hφ_free : ∀ g : Γ, g ≠ 1 → ∀ t : ℝ, φ g t ≠ t := fun g hg t hfix ↦ by
    have hg1 : g.1 ≠ 1 := fun h1 ↦ hg (Subtype.ext h1)
    have hu : g.1 • (e_s t : E) ∈ unstableSet F (e_s t : E) :=
      (hπ_u_iff _ _).mpr (by rw [hπ_es]; exact hfix.symm)
    exact deck_smul_notMem_unstableSet hr₁ hdeck_sep hsem hg1 (e_s t : E) hu
  -- Define `H := g₀ • F^k`, `H_Q : ℝ ≃ₜ ℝ`, and normalizing automorphism `α : Γ ≃* Γ`.
  let H : E ≃ₜ E := (F ^ (k : ℤ)).trans g₀.1
  have hH_apply : ∀ a : E, H a = g₀ • (F ^ (k : ℤ)) a := fun _ ↦ rfl
  obtain ⟨hFs, hFu⟩ := zpow_preserves_stableSet_and_unstableSet F (k : ℤ)
  obtain ⟨hgs₀, hgu₀⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g₀
  have hHs : ∀ a b : E, b ∈ stableSet F a ↔ H b ∈ stableSet F (H a) :=
    fun a b ↦ (hFs a b).trans (hgs₀ _ _)
  have hHu : ∀ a b : E, b ∈ unstableSet F a ↔ H b ∈ unstableSet F (H a) :=
    fun a b ↦ (hFu a b).trans (hgu₀ _ _)
  let H_Q : ℝ ≃ₜ ℝ :=
    { toFun := fun t ↦ π (H (e_s t : E))
      invFun := fun t ↦ π (H.symm (e_s t : E))
      left_inv := fun t ↦ by
        have h1 : H.symm (e_s (π (H (e_s t : E))) : E) ∈ unstableSet F (e_s t : E) :=
          (hHu _ _).mpr (by rw [H.apply_symm_apply]; exact hπ_mem _)
        exact ((hπ_u_iff _ _).mp h1).symm.trans (hπ_es t)
      right_inv := fun t ↦ by
        have h1 : H (e_s (π (H.symm (e_s t : E))) : E) ∈ unstableSet F (e_s t : E) := by
          have := (hHu _ _).mp (hπ_mem (H.symm (e_s t : E)))
          rwa [H.apply_symm_apply] at this
        exact ((hπ_u_iff _ _).mp h1).symm.trans (hπ_es t)
      continuous_toFun :=
        hπ_cont.comp (H.continuous.comp (continuous_subtype_val.comp e_s.continuous))
      continuous_invFun :=
        hπ_cont.comp (H.symm.continuous.comp (continuous_subtype_val.comp e_s.continuous)) }
  have hHQ_eqv : ∀ y : E, π (H y) = H_Q (π y) := fun y ↦
    (hπ_u_iff _ _).mp ((hHu _ _).mp (hπ_mem y))
  have hHQ_zpow_eqv : ∀ (m : ℤ) (y : E), π ((H ^ m) y) = (H_Q ^ m) (π y) := fun m y ↦ by
    have hnat : ∀ n : ℕ, ∀ z : E, π ((H ^ (n : ℤ)) z) = (H_Q ^ (n : ℤ)) (π z) := fun n ↦ by
      induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one, zpow_add,
          zpow_one, Homeomorph.mul_apply, Homeomorph.mul_apply, hHQ_eqv, ih]
    cases m with
    | ofNat n => exact hnat n y
    | negSucc n =>
      apply (H_Q ^ ((n + 1 : ℕ) : ℤ)).injective
      rw [← Homeomorph.mul_apply, ← zpow_add, show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega,
        zpow_zero, Homeomorph.one_apply, ← hnat (n + 1), ← Homeomorph.mul_apply, ← zpow_add,
        show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Homeomorph.one_apply]
  have hHQ0 : H_Q 0 = 0 := by
    change π (H (e_s 0 : E)) = 0
    rw [he_s0, hH_apply, hfix₀, ← he_s0, hπ_es]
  have hHQ_sm : StrictMono H_Q := fun t₁ t₂ hlt ↦
    (hπ_lt_iff _ _).mp ((hpres₀ _ _).mp (he_s_lt hlt))
  have hΓ_normal : ∀ d : deck P, ∀ g : Γ, d * g.1 * d⁻¹ ∈ Γ := fun d g ↦ by
    by_cases hd : d ∈ Γ
    · exact Γ.mul_mem (Γ.mul_mem hd g.2) (Γ.inv_mem hd)
    · rw [hΓ_iff]
      have hd_rev : ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (d • b) (d • a) := by
        obtain ⟨hds, hdu⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem d
        exact (leafPreserving_leafLt_dichotomy hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          d.1 hds hdu).resolve_left (show ¬ ∀ a b : E, LeafLt F hpos a b ↔
            LeafLt F hpos (d • a) (d • b) from by rwa [← hΓ_iff])
      have hd_inv_rev : ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (d⁻¹ • b) (d⁻¹ • a) :=
        fun a b ↦ by
          have := hd_rev (d⁻¹ • b) (d⁻¹ • a)
          simpa only [smul_inv_smul] using this.symm
      intro a b; simp only [mul_smul]
      exact (hd_inv_rev a b).trans (((hΓ_iff g.1).mp g.2 _ _).trans (hd_rev _ _))
  have hH_conj_ex : ∀ g : Γ, ∃ h : Γ, ∀ y : E, H (g.1 • y) = h.1 • H y := fun g ↦ by
    obtain ⟨h₁, hh₁_mem, hh₁_eq⟩ := hΓ_norm g.1 g.2 (k : ℤ)
    refine ⟨⟨g₀ * h₁ * g₀⁻¹, hΓ_normal g₀ ⟨h₁, hh₁_mem⟩⟩, fun y ↦ ?_⟩
    simp only [hH_apply, hh₁_eq, mul_smul, inv_smul_smul]
  choose α_fun hα_fun using hH_conj_ex
  have hH_inv_conj_ex : ∀ h : Γ, ∃ g : Γ, ∀ y : E, H.symm (h.1 • y) = g.1 • H.symm y := fun h ↦ by
    obtain ⟨g₁, hg₁_mem, hg₁_eq⟩ := hΓ_norm (g₀⁻¹ * h.1 * g₀)
      (by simpa [inv_inv] using hΓ_normal g₀⁻¹ h) (-(k : ℤ))
    refine ⟨⟨g₁, hg₁_mem⟩, fun y ↦ ?_⟩
    have hHsymm : ∀ z : E, H.symm z = (F ^ (-(k : ℤ))) (g₀⁻¹ • z) := fun z ↦ by
      apply H.injective
      rw [H.apply_symm_apply, hH_apply, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel,
        zpow_zero, Homeomorph.one_apply, smul_inv_smul]
    rw [hHsymm, hHsymm, ← mul_smul, show g₀⁻¹ * h.1 = (g₀⁻¹ * h.1 * g₀) * g₀⁻¹ by group,
      mul_smul, hg₁_eq]
  choose α_inv hα_inv using hH_inv_conj_ex
  have hdeck_eq_of_smul : ∀ {d₁ d₂ : deck P}, (∀ y : E, d₁ • y = d₂ • y) → d₁ = d₂ :=
    fun h ↦ Subtype.ext (Homeomorph.ext h)
  let α : Γ ≃* Γ :=
    { toFun := α_fun
      invFun := α_inv
      left_inv := fun g ↦ Subtype.ext (hdeck_eq_of_smul fun y ↦ by
        have h1 : (α_inv (α_fun g)).1 • y = H.symm ((α_fun g).1 • H y) := by
          have := (hα_inv (α_fun g) (H y)).symm; rwa [H.symm_apply_apply] at this
        rw [h1, ← hα_fun g y, H.symm_apply_apply])
      right_inv := fun h ↦ Subtype.ext (hdeck_eq_of_smul fun y ↦ by
        have h1 : (α_fun (α_inv h)).1 • y = H ((α_inv h).1 • H.symm y) := by
          have := (hα_fun (α_inv h) (H.symm y)).symm; rwa [H.apply_symm_apply] at this
        rw [h1, ← hα_inv h y, H.apply_symm_apply])
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (hdeck_eq_of_smul fun y ↦ by
        have h1 : (α_fun (g₁ * g₂)).1 • y = H ((g₁ * g₂).1 • H.symm y) := by
          have := (hα_fun (g₁ * g₂) (H.symm y)).symm; rwa [H.apply_symm_apply] at this
        rw [h1, Subgroup.coe_mul, mul_smul, hα_fun g₁, hα_fun g₂, H.apply_symm_apply, ← mul_smul];
        rfl) }
  have hHQ_conj : ∀ g : Γ, ∀ t : ℝ, H_Q (φ g t) = φ (α g) (H_Q t) := fun g t ↦ by
    change H_Q (π (g.1 • (e_s t : E))) = φ_fun (α g) (π (H (e_s t : E)))
    rw [← hHQ_eqv, ← hφ_eqv (α g), hα_fun g]
  -- Step 4: Uniform small-ball local-bracket radius `δ_br > 0` from compact `K`.
  have hbr_unif : ∃ δ_br : ℝ, 0 < δ_br ∧ ∀ v w : E, dist v w < δ_br →
      ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = v ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1,
        γ s ∈ stableSet F v ∧ dist v (γ s) < r₀ / 4) ∧ γ 1 ∈ unstableSet F w := by
    have hloc_x : ∀ a : E, ∃ ρ : ℝ, 0 < ρ ∧
        Metric.ball a (2 * ρ) ⊆ Set.range (hpos a) ∧
        ∀ v w : E, v ∈ Metric.ball a (2 * ρ) → w ∈ Metric.ball a (2 * ρ) →
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            dist v (hpos a (realEquivEuclideanOne ((1 - s) * chartCoordS (hpos a) (hh a).1.1 v +
              s * chartCoordS (hpos a) (hh a).1.1 w), chartCoordU (hpos a) (hh a).1.1 v)) <
              r₀ / 4 := fun a ↦ by
      let Ua : Set E := Set.range (hpos a)
      have hUa : IsOpen Ua := (hh a).1.1.isOpen_range
      let Φ : (E × E) × ℝ → ℝ := fun p ↦
        dist p.1.1 (hpos a (realEquivEuclideanOne ((1 - p.2) * chartCoordS (hpos a) (hh a).1.1
          p.1.1 + p.2 * chartCoordS (hpos a) (hh a).1.1 p.1.2),
          chartCoordU (hpos a) (hh a).1.1 p.1.1))
      have hΦ_cont : ContinuousOn Φ ((Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hs1 : ContinuousOn (fun p : (E × E) × ℝ ↦ chartCoordS (hpos a) (hh a).1.1 p.1.1)
            ((Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1) :=
          (continuousOn_chartCoordS (hh a).1.1).comp
            (continuous_fst.comp continuous_fst).continuousOn fun p hp ↦ hp.1.1
        have hs2 : ContinuousOn (fun p : (E × E) × ℝ ↦ chartCoordS (hpos a) (hh a).1.1 p.1.2)
            ((Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1) :=
          (continuousOn_chartCoordS (hh a).1.1).comp
            (continuous_snd.comp continuous_fst).continuousOn fun p hp ↦ hp.1.2
        have hu1 : ContinuousOn (fun p : (E × E) × ℝ ↦ chartCoordU (hpos a) (hh a).1.1 p.1.1)
            ((Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1) :=
          (continuousOn_chartCoordU (hh a).1.1).comp
            (continuous_fst.comp continuous_fst).continuousOn fun p hp ↦ hp.1.1
        have hlin : ContinuousOn (fun p : (E × E) × ℝ ↦
            (1 - p.2) * chartCoordS (hpos a) (hh a).1.1 p.1.1 +
              p.2 * chartCoordS (hpos a) (hh a).1.1 p.1.2)
            ((Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1) :=
          ((continuousOn_const.sub continuous_snd.continuousOn).mul hs1).add
            (continuous_snd.continuousOn.mul hs2)
        have hpair : ContinuousOn (fun p : (E × E) × ℝ ↦
            (realEquivEuclideanOne ((1 - p.2) * chartCoordS (hpos a) (hh a).1.1 p.1.1 +
              p.2 * chartCoordS (hpos a) (hh a).1.1 p.1.2),
              chartCoordU (hpos a) (hh a).1.1 p.1.1))
            ((Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1) :=
          (realEquivEuclideanOne.continuous.comp_continuousOn hlin).prodMk hu1
        exact continuous_dist.comp_continuousOn
          ((continuous_fst.comp continuous_fst).continuousOn.prodMk
            ((hh a).1.1.continuous.comp_continuousOn hpair))
      have ha_in : a ∈ Ua := ⟨(0, 0), (hh a).2.1⟩
      have hΦ_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, Φ ((a, a), s) = 0 := fun s _ ↦ by
        dsimp only [Φ]
        have ha_s : chartCoordS (hpos a) (hh a).1.1 a = 0 := by
          calc chartCoordS (hpos a) (hh a).1.1 a
              = chartCoordS (hpos a) (hh a).1.1 (hpos a (0, 0)) := congrArg _ (hh a).2.1.symm
            _ = 0 := by rw [chartCoordS_apply]; rfl
        have ha_u : chartCoordU (hpos a) (hh a).1.1 a = 0 := by
          calc chartCoordU (hpos a) (hh a).1.1 a
              = chartCoordU (hpos a) (hh a).1.1 (hpos a (0, 0)) := congrArg _ (hh a).2.1.symm
            _ = 0 := by rw [chartCoordU_apply]
        have hz : realEquivEuclideanOne 0 = 0 := by ext i; fin_cases i; simp
        rw [ha_s, ha_u, mul_zero, mul_zero, add_zero, hz, (hh a).2.1, dist_self]
      have hopen_sub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ δs > 0,
          Metric.ball a δs ⊆ Ua ∧
          ∀ v ∈ Metric.ball a δs, ∀ w ∈ Metric.ball a δs,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - s| < δs → Φ ((v, w), t) < r₀ / 4 := by
        intro s hs
        have hca : ContinuousWithinAt Φ ((Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1) ((a, a), s) :=
          hΦ_cont ((a, a), s) ⟨⟨ha_in, ha_in⟩, hs⟩
        have hmem : Φ ⁻¹' Metric.ball (0 : ℝ) (r₀ / 4) ∈
            nhdsWithin ((a, a), s) ((Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1) := by
          have h0 : Φ ⁻¹' Metric.ball (Φ ((a, a), s)) (r₀ / 4) ∈
              nhdsWithin ((a, a), s) ((Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1) :=
            hca (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
          rwa [hΦ_zero s hs] at h0
        rw [Metric.mem_nhdsWithin_iff] at hmem
        obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hmem
        obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hUa a ha_in
        let δs : ℝ := min δ₁ δ₂
        refine ⟨δs, lt_min hδ₁_pos hδ₂_pos,
          (Metric.ball_subset_ball (min_le_right _ _)).trans hδ₂_sub, fun v hv w hw t ht hts ↦ ?_⟩
        have hv1 : dist v a < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _)
        have hw1 : dist w a < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)
        have ht1 : dist t s < δ₁ := by rw [Real.dist_eq]; exact lt_of_lt_of_le hts (min_le_left _ _)
        have hball : ((v, w), t) ∈ Metric.ball ((a, a), s) δ₁ := by
          rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
          exact max_lt (max_lt hv1 hw1) ht1
        have hv2 : v ∈ Ua := hδ₂_sub (Metric.mem_ball.mpr
          (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_right _ _)))
        have hw2 : w ∈ Ua := hδ₂_sub (Metric.mem_ball.mpr
          (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)))
        have hU_vw : ((v, w), t) ∈ (Ua ×ˢ Ua) ×ˢ Set.Icc (0 : ℝ) 1 := ⟨⟨hv2, hw2⟩, ht⟩
        have hres := hδ₁_sub ⟨hball, hU_vw⟩
        rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
          abs_of_nonneg dist_nonneg] at hres
        exact hres
      choose δs hδs_pos hδs_U hδs_lt using hopen_sub
      obtain ⟨F_s, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
        (fun s : ↥(Set.Icc (0 : ℝ) 1) ↦ Metric.ball (s : ℝ) (δs s.1 s.2))
        (fun _ ↦ Metric.isOpen_ball)
        (fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδs_pos s hs)⟩)
      have hF_ne : F_s.Nonempty := by
        obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hF_cov ⟨le_rfl, zero_le_one⟩); exact ⟨s, hs⟩
      let δ_min : ℝ := F_s.inf' hF_ne (fun s ↦ δs s.1 s.2)
      have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hδs_pos s.1 s.2
      refine ⟨δ_min / 2, half_pos hδ_min_pos, ?_, fun v w hv hw t ht ↦ ?_⟩
      · obtain ⟨s₀, hs₀⟩ := hF_ne
        have hle : 2 * (δ_min / 2) ≤ δs s₀.1 s₀.2 := by
          have := Finset.inf'_le (f := fun s : ↥(Set.Icc (0 : ℝ) 1) ↦ δs s.1 s.2) hs₀
          linarith
        exact (Metric.ball_subset_ball hle).trans (hδs_U s₀.1 s₀.2)
      · obtain ⟨s, hsF, hts⟩ := Set.mem_iUnion₂.mp (hF_cov ht)
        have hle : 2 * (δ_min / 2) ≤ δs s.1 s.2 := by
          have := Finset.inf'_le (f := fun s' : ↥(Set.Icc (0 : ℝ) 1) ↦ δs s'.1 s'.2) hsF
          linarith
        exact hδs_lt s.1 s.2 v (Metric.ball_subset_ball hle hv) w
          (Metric.ball_subset_ball hle hw) t ht (by rwa [Metric.mem_ball, Real.dist_eq] at hts)
    choose ρ hρ_pos hρ_U hρ_lt using hloc_x
    obtain ⟨FK, hFK_cov⟩ := hK_comp.elim_finite_subcover
      (fun a : E ↦ Metric.ball a (ρ a)) (fun _ ↦ Metric.isOpen_ball)
      (fun a _ ↦ Set.mem_iUnion.mpr ⟨a, Metric.mem_ball_self (hρ_pos a)⟩)
    have hFK_ne : FK.Nonempty := by
      obtain ⟨g, -, hgx⟩ := hK_cov x₀
      obtain ⟨a, haF, _⟩ := Set.mem_iUnion₂.mp (hFK_cov hgx)
      exact ⟨a, haF⟩
    let δ_br : ℝ := FK.inf' hFK_ne ρ
    have hδ_br_pos : 0 < δ_br := (Finset.lt_inf'_iff hFK_ne).mpr fun a _ ↦ hρ_pos a
    refine ⟨δ_br, hδ_br_pos, fun v w hvw ↦ ?_⟩
    obtain ⟨g, -, hgvK⟩ := hK_cov v
    obtain ⟨a, haF, hgv_ball⟩ := Set.mem_iUnion₂.mp (hFK_cov hgvK)
    have hδ_le : δ_br ≤ ρ a := Finset.inf'_le (f := ρ) haF
    have hgv2 : g • v ∈ Metric.ball a (2 * ρ a) := by
      rw [Metric.mem_ball] at hgv_ball ⊢; linarith [hρ_pos a]
    have hgw2 : g • w ∈ Metric.ball a (2 * ρ a) := by
      rw [Metric.mem_ball] at hgv_ball ⊢
      calc dist (g • w) a ≤ dist (g • w) (g • v) + dist (g • v) a := dist_triangle _ _ _
        _ = dist w v + dist (g • v) a := by rw [(hdeck_iso g).dist_eq]
        _ < δ_br + ρ a := add_lt_add (by rwa [dist_comm]) hgv_ball
        _ ≤ 2 * ρ a := by linarith
    let sv : ℝ := chartCoordS (hpos a) (hh a).1.1 (g • v)
    let sw : ℝ := chartCoordS (hpos a) (hh a).1.1 (g • w)
    let uv := chartCoordU (hpos a) (hh a).1.1 (g • v)
    let γ : ℝ → E := fun s ↦ g⁻¹ • hpos a (realEquivEuclideanOne ((1 - s) * sv + s * sw), uv)
    have hgv_eq : hpos a (realEquivEuclideanOne sv, uv) = g • v := by
      obtain ⟨⟨s1, u1⟩, h1⟩ := hρ_U a hgv2
      dsimp only [sv, uv]; rw [← h1, chartCoordS_apply, chartCoordU_apply]
      congr 1; exact Prod.ext (by ext i; fin_cases i; simp [realEquivEuclideanOne_apply]) rfl
    refine ⟨γ, g⁻¹.1.continuous.comp ((hh a).1.1.continuous.comp
      ((realEquivEuclideanOne.continuous.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).prodMk continuous_const)), ?_, ?_, ?_⟩
    · dsimp only [γ]; simp only [sub_zero, one_mul, zero_mul, add_zero, hgv_eq, inv_smul_smul]
    · intro s hs
      have hloc_s : hpos a (realEquivEuclideanOne ((1 - s) * sv + s * sw), uv) ∈
          localStableSet F ε (g • v) :=
        (mem_localStableSet_iff_chartCoordU_eq (hh a).1 (hρ_U a hgv2) ⟨_, rfl⟩).mpr
          (by rw [chartCoordU_apply])
      have hst : γ s ∈ stableSet F v := (hdeck_s g _ _).mpr (by
        dsimp only [γ]; rw [smul_inv_smul]
        exact localStableSet_subset_stableSet_of_exp hlam hcon_s (g • v) hloc_s)
      have hdist : dist v (γ s) < r₀ / 4 := by
        rw [← (hdeck_iso g).dist_eq]
        dsimp only [γ]; rw [smul_inv_smul]
        exact hρ_lt a (g • v) (g • w) hgv2 hgw2 s hs
      exact ⟨hst, hdist⟩
    · have hloc_u : hpos a (realEquivEuclideanOne sw, uv) ∈ localUnstableSet F ε (g • w) :=
        (mem_localUnstableSet_iff_chartCoordS_eq (hh a).1 (hρ_U a hgw2) ⟨_, rfl⟩).mpr
          (by rw [chartCoordS_apply, realEquivEuclideanOne_apply])
      refine (hdeck_u g _ _).mpr ?_
      dsimp only [γ]
      simp only [sub_self, zero_mul, one_mul, zero_add, smul_inv_smul]
      exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u (g • w) hloc_u
  obtain ⟨δ_br, hδ_br_pos, hbr_seg⟩ := hbr_unif
  -- Step 5: Obtain Hölder embedding `τ : Γ → ℝ` and either discreteness or continuous `ψ`.
  obtain ⟨τ, hτ_one, hτ_mul, hτ_lt, hφ_eval_lt, hφ_mono, hcase⟩ :=
    exists_holder_semiconjugacy_or_discrete φ hφ_free
  -- Step 6: Rule out flat intervals of `ψ` in the dense case.
  have hno_flat : ∀ (ψ : ℝ → ℝ) (c : ℝ), 0 < c → Continuous ψ → Monotone ψ →
      (∀ g : Γ, ∀ t : ℝ, ψ (φ g t) = ψ t + τ g) →
      (∀ t : ℝ, ψ (H_Q t) = c * ψ t) →
      ∀ a b : ℝ, a < b → ψ a < ψ b := by
    intro ψ c hc_pos hψ_cont hψ_mono hψ_eqv hψ_HQ a b hab
    by_contra hnot
    have hψ_eq : ψ a = ψ b := le_antisymm (hψ_mono hab.le) (le_of_not_gt hnot)
    obtain ⟨g₁, hg₁⟩ := exists_ne (1 : Γ)
    obtain ⟨g_pos, hτ_pos⟩ : ∃ g : Γ, 0 < τ g := by
      have hne : τ g₁ ≠ 0 := fun h0 ↦ hg₁ (by
        have h1 : ¬ φ g₁ 0 < φ 1 0 := by rw [hτ_lt, h0, hτ_one]; exact lt_irrefl _
        have h2 : ¬ φ 1 0 < φ g₁ 0 := by rw [hτ_lt, h0, hτ_one]; exact lt_irrefl _
        have heq : φ g₁ 0 = 0 := by
          have := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1); simpa using this
        by_contra hgne; exact hφ_free g₁ hgne 0 heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨g₁⁻¹, ?_⟩
        have h1 := hτ_mul g₁ g₁⁻¹; rw [mul_inv_cancel, hτ_one] at h1; linarith
      · exact ⟨g₁, hgt⟩
    have hτ_inv : ∀ g : Γ, τ g⁻¹ = -τ g := fun g ↦ by
      have h1 := hτ_mul g g⁻¹; rw [mul_inv_cancel, hτ_one] at h1; linarith
    let F_set : Set ℝ := {t : ℝ | ψ t = ψ a}
    have hF_bddAbove : BddAbove F_set := ⟨φ g_pos a, fun t ht ↦ by
      by_contra hgt; push Not at hgt
      have h1 : ψ (φ g_pos a) ≤ ψ t := hψ_mono hgt.le
      rw [hψ_eqv, ht] at h1; linarith⟩
    have hF_bddBelow : BddBelow F_set := ⟨φ g_pos⁻¹ a, fun t ht ↦ by
      by_contra hlt; push Not at hlt
      have h1 : ψ t ≤ ψ (φ g_pos⁻¹ a) := hψ_mono hlt.le
      rw [hψ_eqv, hτ_inv, ht] at h1; linarith⟩
    let A : ℝ := sInf F_set
    let B : ℝ := sSup F_set
    have hAB : A < B := lt_of_le_of_lt (csInf_le hF_bddBelow rfl)
      (hab.trans_le (le_csSup hF_bddAbove hψ_eq.symm))
    have hF_closed : IsClosed F_set := isClosed_eq hψ_cont continuous_const
    have hA_mem : ψ A = ψ a := hF_closed.csInf_mem ⟨a, rfl⟩ hF_bddBelow
    have hB_mem : ψ B = ψ a := hF_closed.csSup_mem ⟨a, rfl⟩ hF_bddAbove
    have hflat : ∀ t : ℝ, ψ t = ψ a ↔ t ∈ Set.Icc A B := fun t ↦
      ⟨fun ht ↦ ⟨csInf_le hF_bddBelow ht, le_csSup hF_bddAbove ht⟩,
        fun ht ↦ le_antisymm (hB_mem ▸ hψ_mono ht.2) (hA_mem ▸ hψ_mono ht.1)⟩
    have hψ_HQ_zpow : ∀ (m : ℤ) (t : ℝ), ψ ((H_Q ^ m) t) = c ^ m * ψ t := by
      have hnat : ∀ n : ℕ, ∀ t : ℝ, ψ ((H_Q ^ (n : ℤ)) t) = c ^ n * ψ t := fun n ↦ by
        induction n with
        | zero => intro t; simp
        | succ n ih =>
          intro t
          rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
            Homeomorph.mul_apply, hψ_HQ, ih, pow_succ']; ring
      intro m t
      cases m with
      | ofNat n => simpa using hnat n t
      | negSucc n =>
        have h1 := hnat (n + 1) ((H_Q ^ Int.negSucc n) t)
        rw [← Homeomorph.mul_apply, ← zpow_add,
          show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero,
          Homeomorph.one_apply] at h1
        have hcp : c ^ (n + 1) ≠ 0 := (pow_pos hc_pos (n + 1)).ne'
        rw [h1, show c ^ Int.negSucc n = (c ^ (n + 1))⁻¹ from zpow_negSucc c n,
          inv_mul_cancel_left₀ hcp]
    have hHQ_zpow_sm : ∀ m : ℤ, StrictMono (H_Q ^ m) := fun m ↦ by
      have hnat : ∀ n : ℕ, StrictMono (H_Q ^ (n : ℤ)) := fun n ↦ by
        induction n with
        | zero => intro x₁ y₁ h; simpa using h
        | succ n ih =>
          intro x₁ y₁ h
          rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
            Homeomorph.mul_apply, Homeomorph.mul_apply]
          exact hHQ_sm (ih h)
      cases m with
      | ofNat n => exact hnat n
      | negSucc n =>
        intro x₁ y₁ h; by_contra hge; push Not at hge
        have h1 := (hnat (n + 1)).monotone hge
        rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add,
          show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero,
          Homeomorph.one_apply, Homeomorph.one_apply] at h1
        linarith
    have hH_pos_iter : ∀ m : ℕ, ∃ d : deck P,
        ∀ z : E, (H ^ (m : ℤ)) z = d • (F ^ ((m * k : ℕ) : ℤ)) z := fun m ↦ by
      induction m with
      | zero => exact ⟨1, fun z ↦ by simp⟩
      | succ m ih =>
        obtain ⟨d, hd⟩ := ih
        obtain ⟨d', -, hd'⟩ := exists_deck_conj_zpow hsem (k : ℤ) d
        refine ⟨g₀ * d', fun z ↦ ?_⟩
        rw [show ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) by omega, zpow_add, zpow_one,
          Homeomorph.mul_apply, hH_apply, hd z, hd', ← Homeomorph.mul_apply, ← zpow_add, mul_smul]
        congr 4; push_cast; ring
    have hdisj_Γ : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → ∀ g : Γ,
        Disjoint ((fun t ↦ φ g ((H_Q ^ (-(m₁ : ℤ))) t)) '' Set.Ioo A B)
          ((fun t ↦ (H_Q ^ (-(m₂ : ℤ))) t) '' Set.Ioo A B) := by
      intro m₁ m₂ hm g
      rw [Set.disjoint_left]
      rintro w ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hw⟩
      obtain ⟨hA_eq, hB_eq⟩ := maximal_flat_endpoints_eq hAB hflat
        (f₁ := (H_Q ^ (-(m₁ : ℤ))).trans (φ g)) (f₂ := H_Q ^ (-(m₂ : ℤ)))
        ((hφ_mono g).comp (hHQ_zpow_sm _)) (hHQ_zpow_sm _)
        (zpow_pos hc_pos _) (zpow_pos hc_pos _)
        (fun t ↦ by change ψ (φ g ((H_Q ^ (-(m₁ : ℤ))) t)) = _; rw [hψ_eqv, hψ_HQ_zpow])
        (fun t ↦ by rw [hψ_HQ_zpow, add_zero]) ht₁ ht₂ hw.symm
      let dm : ℕ := m₂ - m₁
      have hdm_pos : 0 < dm := Nat.sub_pos_of_lt hm
      obtain ⟨d_dm, hd_dm⟩ := hH_pos_iter dm
      let d_tot : deck P := g.1 * d_dm
      have hT_eq : ∀ z : E, d_tot • (F ^ ((dm * k : ℕ) : ℤ)) z =
          g.1 • (H ^ (dm : ℤ)) z := fun z ↦ by
        dsimp only [d_tot]; rw [mul_smul, ← hd_dm]
      have hT_pres : ∀ a₁ b₁ : E, LeafLt F hpos a₁ b₁ ↔
          LeafLt F hpos (d_tot • (F ^ ((dm * k : ℕ) : ℤ)) a₁)
            (d_tot • (F ^ ((dm * k : ℕ) : ℤ)) b₁) := fun a₁ b₁ ↦ by
        rw [hT_eq a₁, hT_eq b₁, hπ_lt_iff, hπ_lt_iff, hφ_eqv g, hφ_eqv g,
          hHQ_zpow_eqv, hHQ_zpow_eqv]
        change π a₁ < π b₁ ↔ φ g ((H_Q ^ (dm : ℤ)) (π a₁)) < φ g ((H_Q ^ (dm : ℤ)) (π b₁))
        exact ((hφ_mono g).lt_iff_lt.trans (hHQ_zpow_sm (dm : ℤ)).lt_iff_lt).symm
      have hT_fix_pt : ∀ s : ℝ, φ g ((H_Q ^ (-(m₁ : ℤ))) s) = (H_Q ^ (-(m₂ : ℤ))) s →
          d_tot • (F ^ ((dm * k : ℕ) : ℤ)) (e_s ((H_Q ^ (-(m₂ : ℤ))) s) : E) ∈
            unstableSet F (e_s ((H_Q ^ (-(m₂ : ℤ))) s) : E) := fun s hs ↦ by
        rw [hπ_u_iff, hT_eq, hφ_eqv g, hHQ_zpow_eqv, hπ_es]
        change (H_Q ^ (-(m₂ : ℤ))) s = φ g ((H_Q ^ (dm : ℤ)) ((H_Q ^ (-(m₂ : ℤ))) s))
        have hpow : (H_Q ^ (dm : ℤ)) ((H_Q ^ (-(m₂ : ℤ))) s) = (H_Q ^ (-(m₁ : ℤ))) s := by
          rw [← Homeomorph.mul_apply, ← zpow_add,
            show (dm : ℤ) + -(m₂ : ℤ) = -(m₁ : ℤ) by dsimp only [dm]; omega]
        rw [hpow]; exact hs.symm
      obtain ⟨pA, hpA_u, hpA_fix⟩ := exists_fixedPt_in_unstableSet_of_map_mem hdeck_iso hsem
        hlam hε hr₀ hcon_s hcon_u hpos hh hinc (Nat.mul_pos hdm_pos hk_pos) d_tot
        (hT_fix_pt A hA_eq)
      obtain ⟨pB, hpB_u, hpB_fix⟩ := exists_fixedPt_in_unstableSet_of_map_mem hdeck_iso hsem
        hlam hε hr₀ hcon_s hcon_u hpos hh hinc (Nat.mul_pos hdm_pos hk_pos) d_tot
        (hT_fix_pt B hB_eq)
      obtain ⟨w₀, hw₀_s, hw₀_u⟩ := unstableSaturation_eq_univ_of_periodic_of_t2 hdeck_iso hsem
        hlam hε hr₀ hcon_s hcon_u hpos hh hinc ht2 (Nat.mul_pos hdm_pos hk_pos)
        hpA_fix hT_pres pB
      let T : E ≃ₜ E := (F ^ ((dm * k : ℕ) : ℤ)).trans d_tot.1
      have hT_iter_d : ∀ r : ℕ, ∃ d : deck P,
          ∀ z : E, (T ^ (r : ℤ)) z = d • (F ^ ((r * (dm * k) : ℕ) : ℤ)) z := fun r ↦ by
        induction r with
        | zero => exact ⟨1, fun z ↦ by simp⟩
        | succ r ih =>
          obtain ⟨d, hd⟩ := ih
          obtain ⟨d', -, hd'⟩ := exists_deck_conj_zpow hsem ((dm * k : ℕ) : ℤ) d
          refine ⟨d_tot * d', fun z ↦ ?_⟩
          rw [show ((r + 1 : ℕ) : ℤ) = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
            Homeomorph.mul_apply]
          change d_tot • (F ^ ((dm * k : ℕ) : ℤ)) ((T ^ (r : ℤ)) z) = _
          rw [hd z, hd', ← Homeomorph.mul_apply, ← zpow_add, mul_smul]
          rw [show ((dm * k : ℕ) : ℤ) + ((r * (dm * k) : ℕ) : ℤ) =
            (((r + 1) * (dm * k) : ℕ) : ℤ) by push_cast; ring]
          dsimp only [d_tot]; simp only [mul_smul]
      have hT_fix_iter : ∀ z : E, T z = z → ∀ r : ℕ, (T ^ (r : ℤ)) z = z := fun z hz r ↦ by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [show ((r + 1 : ℕ) : ℤ) = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
            Homeomorph.mul_apply, ih, hz]
      have hT_tend : Tendsto (fun r : ℕ ↦ (T ^ (r : ℤ)) w₀) atTop (nhds pA) := by
        rw [Metric.tendsto_atTop]; intro δ hδ
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw₀_s δ hδ
        refine ⟨N, fun r hr ↦ ?_⟩
        obtain ⟨d, hd⟩ := hT_iter_d r
        have hfixA : (T ^ (r : ℤ)) pA = pA := hT_fix_iter pA hpA_fix r
        rw [← hfixA, hd w₀, hd pA, (hdeck_iso d).dist_eq, dist_comm]
        have hrk : N ≤ r * (dm * k) :=
          hr.trans (Nat.le_mul_of_pos_right r (Nat.mul_pos hdm_pos hk_pos))
        simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN (r * (dm * k)) hrk
      have hT_in_uB : ∀ r : ℕ, (T ^ (r : ℤ)) w₀ ∈ unstableSet F pB := fun r ↦ by
        obtain ⟨-, hTuF⟩ := zpow_preserves_stableSet_and_unstableSet F ((dm * k : ℕ) : ℤ)
        have hTu : ∀ a₁ b₁ : E, b₁ ∈ unstableSet F a₁ ↔ T b₁ ∈ unstableSet F (T a₁) :=
          fun a₁ b₁ ↦ (hTuF a₁ b₁).trans (hdeck_u d_tot _ _)
        induction r with
        | zero => simpa using hw₀_u
        | succ r ih =>
          rw [show ((r + 1 : ℕ) : ℤ) = 1 + (r : ℤ) by omega, zpow_add, zpow_one,
            Homeomorph.mul_apply]
          have h1 := (hTu pB ((T ^ (r : ℤ)) w₀)).mp ih
          rwa [show T pB = pB from hpB_fix] at h1
      have hpA_in_uB : pA ∈ unstableSet F pB :=
        (isClosed_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc pB).mem_of_tendsto
          hT_tend (Eventually.of_forall hT_in_uB)
      have hπ_eqAB : (H_Q ^ (-(m₂ : ℤ))) A = (H_Q ^ (-(m₂ : ℤ))) B := by
        have h1 : π pA = (H_Q ^ (-(m₂ : ℤ))) A := ((hπ_u_iff _ _).mp hpA_u).symm.trans (hπ_es _)
        have h2 : π pB = (H_Q ^ (-(m₂ : ℤ))) B := ((hπ_u_iff _ _).mp hpB_u).symm.trans (hπ_es _)
        rw [← h1, ← h2]
        exact ((hπ_u_iff pB pA).mp hpA_in_uB).symm
      exact (hHQ_zpow_sm _ hAB).ne hπ_eqAB
    -- Uniform ball inside `O m := P '' (π ⁻¹' (H_Q^{-m} '' Ioo A B))` vs at-most-2 overlap.
    let O : ℕ → Set M := fun m ↦ P '' (π ⁻¹' ((H_Q ^ (-(m : ℤ))) '' Set.Ioo A B))
    have hO_overlap : ∀ {m₁ m₂ m₃ : ℕ}, m₁ < m₂ → m₂ < m₃ →
        ∀ w : M, w ∈ O m₁ → w ∈ O m₂ → w ∈ O m₃ → False := by
      intro m₁ m₂ m₃ h12 h23 w ⟨y₁, hy₁, hPy₁⟩ ⟨y₂, hy₂, hPy₂⟩ ⟨y₃, hy₃, hPy₃⟩
      obtain ⟨d₁₂, hd₁₂⟩ := exists_deck_smul_eq hP (hPy₁.trans hPy₂.symm)
      obtain ⟨d₁₃, hd₁₃⟩ := exists_deck_smul_eq hP (hPy₁.trans hPy₃.symm)
      have hhit : ∀ {i j : ℕ}, i < j → ∀ {yi yj : E},
          π yi ∈ (H_Q ^ (-(i : ℤ))) '' Set.Ioo A B →
          π yj ∈ (H_Q ^ (-(j : ℤ))) '' Set.Ioo A B →
          ∀ d : deck P, d ∈ Γ → d • yi = yj → False := by
        intro i j hij yi yj hyi hyj d hd hdy
        obtain ⟨ti, hti, hpi⟩ := hyi
        have hmem1 : π yj ∈ (fun t ↦ φ ⟨d, hd⟩ ((H_Q ^ (-(i : ℤ))) t)) '' Set.Ioo A B := by
          refine ⟨ti, hti, ?_⟩
          change φ_fun ⟨d, hd⟩ ((H_Q ^ (-(i : ℤ))) ti) = π yj
          rw [hpi, ← hφ_eqv ⟨d, hd⟩ yi, hdy]
        exact Set.disjoint_left.mp (hdisj_Γ hij ⟨d, hd⟩) hmem1 hyj
      by_cases h12Γ : d₁₂ ∈ Γ
      · exact hhit h12 hy₁ hy₂ d₁₂ h12Γ hd₁₂
      · by_cases h13Γ : d₁₃ ∈ Γ
        · exact hhit (h12.trans h23) hy₁ hy₃ d₁₃ h13Γ hd₁₃
        · have h23Γ : d₁₃ * d₁₂⁻¹ ∈ Γ := by
            simpa [mul_assoc] using hΓ_normal d₁₃ ⟨d₁₂⁻¹ * d₁₃, hΓ_idx d₁₂ d₁₃ h12Γ h13Γ⟩
          exact hhit h23 hy₂ hy₃ (d₁₃ * d₁₂⁻¹) h23Γ (by
            rw [mul_smul, ← hd₁₂, inv_smul_smul, hd₁₃])
    let t₁ : ℝ := A + (B - A) / 3
    let t₂ : ℝ := A + 2 * (B - A) / 3
    have ht₁_mem : t₁ ∈ Set.Ioo A B := ⟨by dsimp only [t₁]; linarith, by dsimp only [t₁]; linarith⟩
    have ht₂_mem : t₂ ∈ Set.Ioo A B := ⟨by dsimp only [t₂]; linarith, by dsimp only [t₂]; linarith⟩
    have ht₁₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
    let u₁ : E := (e_s t₁ : E)
    let u₂ : E := (e_s t₂ : E)
    have hdu_pos : 0 < dist u₁ u₂ :=
      dist_pos.mpr fun heq ↦ ht₁₂.ne (e_s.injective (Subtype.ext heq))
    have hlam_tend : Tendsto (fun m : ℕ ↦ lam ^ m * r₀) atTop (nhds (0 * r₀)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const r₀
    rw [zero_mul] at hlam_tend
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlam_tend (dist u₁ u₂) hdu_pos
    have hH_neg_ws : ∀ (m : ℕ) (z : E), z ∈ stableSet F x₀ →
        (H ^ (-(m : ℤ))) z ∈ stableSet F x₀ := fun m z hz ↦ by
      have hfix_pos : ∀ n : ℕ, (H ^ (n : ℤ)) x₀ = x₀ := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
            Homeomorph.mul_apply, ih, hH_apply, hfix₀]
      have hfix_neg : (H ^ (-(m : ℤ))) x₀ = x₀ := by
        apply (H ^ (m : ℤ)).injective
        rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply,
          hfix_pos m]
      have hpres_neg : ∀ a₁ b₁ : E, b₁ ∈ stableSet F a₁ ↔
          (H ^ (-(m : ℤ))) b₁ ∈ stableSet F ((H ^ (-(m : ℤ))) a₁) := by
        intro a₁ b₁
        have hpos_m : ∀ n : ℕ, ∀ p₁ p₂ : E, p₂ ∈ stableSet F p₁ ↔
            (H ^ (n : ℤ)) p₂ ∈ stableSet F ((H ^ (n : ℤ)) p₁) := fun n ↦ by
          induction n with
          | zero => intro p₁ p₂; simp
          | succ n ih =>
            intro p₁ p₂
            rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, zpow_add, zpow_one,
              Homeomorph.mul_apply, Homeomorph.mul_apply]
            exact (ih p₁ p₂).trans (hHs _ _)
        have h := hpos_m m ((H ^ (-(m : ℤ))) a₁) ((H ^ (-(m : ℤ))) b₁)
        rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel,
          zpow_zero, Homeomorph.one_apply, Homeomorph.one_apply] at h
        exact h.symm
      rw [← hfix_neg]
      exact (hpres_neg x₀ z).mp hz
    have hdist_ge : ∀ m : ℕ, M₀ ≤ m →
        r₀ ≤ dist ((H ^ (-(m : ℤ))) u₁) ((H ^ (-(m : ℤ))) u₂) := fun m hm ↦ by
      by_contra hlt; push Not at hlt
      let a_m : E := (H ^ (-(m : ℤ))) u₁
      let b_m : E := (H ^ (-(m : ℤ))) u₂
      have ha_s : a_m ∈ stableSet F x₀ := hH_neg_ws m u₁ (e_s t₁).2
      have hb_s : b_m ∈ stableSet F x₀ := hH_neg_ws m u₂ (e_s t₂).2
      have hb_in : b_m ∈ Set.range (hpos a_m) :=
        (hh a_m).2.2.1 (by rwa [Metric.mem_ball, dist_comm])
      have hloc : b_m ∈ localStableSet F ε a_m := by
        have h1 : b_m ∈ stableSet F a_m ∩ Set.range (hpos a_m) :=
          ⟨mem_stableSet_trans (mem_stableSet_comm.mp ha_s) hb_s, hb_in⟩
        rw [stableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_stableSet_self F a_m) ⟨(0, 0), (hh a_m).2.1⟩] at h1
        exact h1.1
      obtain ⟨d, hd⟩ := hH_pos_iter m
      have hHu1 : (H ^ (m : ℤ)) a_m = u₁ := by
        dsimp only [a_m]
        rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
      have hHu2 : (H ^ (m : ℤ)) b_m = u₂ := by
        dsimp only [b_m]
        rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
      have hle : dist u₁ u₂ ≤ lam ^ m * r₀ := by
        rw [← hHu1, ← hHu2, hd a_m, hd b_m, (hdeck_iso d).dist_eq]
        have h1 := hcon_s a_m b_m hloc (m * k)
        have h2 : lam ^ (m * k) ≤ lam ^ m :=
          pow_le_pow_of_le_one hlam.1.le hlam.2.le (Nat.le_mul_of_pos_right m hk_pos)
        calc dist ((F ^ ((m * k : ℕ) : ℤ)) a_m) ((F ^ ((m * k : ℕ) : ℤ)) b_m)
            ≤ lam ^ (m * k) * dist a_m b_m := h1
          _ ≤ lam ^ m * r₀ := mul_le_mul h2 hlt.le dist_nonneg (pow_nonneg hlam.1.le m)
      have hM : lam ^ m * r₀ < dist u₁ u₂ := by
        have := hM₀ m hm
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hlam.1.le m) hr₀.le)]
          at this
      linarith
    -- For every `m ≥ M₀`, pick `v_m ∈ (H^{-m}) '' (e_s '' Icc t₁ t₂)` at distance `r₀ / 2` from
    -- `a_m`, then `Metric.ball (P v_m) (min δ_br r₁) ⊆ O m`.
    let ρ₀ : ℝ := min δ_br r₁
    have hρ₀_pos : 0 < ρ₀ := lt_min hδ_br_pos hr₁
    have hball_in_O : ∀ m : ℕ, ∃ v : E, Metric.ball (P v) ρ₀ ⊆ O (m + M₀) := fun m ↦ by
      let n : ℕ := m + M₀
      have hn : M₀ ≤ n := Nat.le_add_left M₀ m
      let a_n : E := (H ^ (-(n : ℤ))) u₁
      let b_n : E := (H ^ (-(n : ℤ))) u₂
      let d_fn : ℝ → ℝ := fun t ↦ dist a_n ((H ^ (-(n : ℤ))) (e_s t : E))
      have hd_cont : Continuous d_fn :=
        continuous_const.dist ((H ^ (-(n : ℤ))).continuous.comp
          (continuous_subtype_val.comp e_s.continuous))
      have hd_t₁ : d_fn t₁ = 0 := dist_self _
      have hd_t₂ : r₀ ≤ d_fn t₂ := hdist_ge n hn
      obtain ⟨t_mid, ht_mid, hdm⟩ := intermediate_value_Icc ht₁₂.le hd_cont.continuousOn
        (show r₀ / 2 ∈ Set.Icc (d_fn t₁) (d_fn t₂) from
          ⟨by linarith [hr₀, hd_t₁], by linarith [hr₀, hd_t₂]⟩)
      let v : E := (H ^ (-(n : ℤ))) (e_s t_mid : E)
      have hv_s : v ∈ stableSet F x₀ := hH_neg_ws n (e_s t_mid : E) (e_s t_mid).2
      have hdv_a : dist v a_n = r₀ / 2 := by rw [dist_comm]; exact hdm
      have hdv_b : r₀ / 2 ≤ dist v b_n := by
        have htri := dist_triangle a_n v b_n
        have hge : r₀ ≤ dist a_n b_n := hdist_ge n hn
        linarith [dist_comm v a_n]
      refine ⟨v, fun y hy ↦ ?_⟩
      have hy_r₁ : dist (P v) y < r₁ :=
        lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_comm] at hy) (min_le_right _ _)
      obtain ⟨w, ⟨hvw_r₁, hPw⟩, -⟩ := hP_lift v y hy_r₁
      have hvw_δ : dist v w < δ_br := by
        rw [hP_loc_iso v w hvw_r₁, hPw]
        exact lt_of_lt_of_le (by rwa [Metric.mem_ball, dist_comm] at hy) (min_le_left _ _)
      obtain ⟨γ, hγ_cont, hγ0, hγ_seg, hγ1⟩ := hbr_seg v w hvw_δ
      -- `π ∘ γ` stays inside `[H_Q^{-n} t₁, H_Q^{-n} t₂]`, since `γ` never reaches `a_n` or `b_n`.
      have hπ_γ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          π (γ s) ∈ Set.Icc ((H_Q ^ (-(n : ℤ))) t₁) ((H_Q ^ (-(n : ℤ))) t₂) := by
        intro s hs
        by_contra hnot_mem
        have hπ_v : π (γ 0) = (H_Q ^ (-(n : ℤ))) t_mid := by
          rw [hγ0]; dsimp only [v]; rw [hHQ_zpow_eqv, hπ_es]
        have hπ_t₁ : (H_Q ^ (-(n : ℤ))) t₁ ≤ π (γ 0) :=
          hπ_v ▸ (hHQ_zpow_sm _).monotone ht_mid.1
        have hπ_t₂ : π (γ 0) ≤ (H_Q ^ (-(n : ℤ))) t₂ :=
          hπ_v ▸ (hHQ_zpow_sm _).monotone ht_mid.2
        have hπ_cont_γ : Continuous (fun r : ℝ ↦ π (γ r)) := hπ_cont.comp hγ_cont
        rw [Set.mem_Icc, not_and_or] at hnot_mem
        rcases hnot_mem with hlt1 | hgt2
        · push Not at hlt1
          obtain ⟨s_hit, hs_hit, hhit_eq⟩ := intermediate_value_Icc' hs.1
            hπ_cont_γ.continuousOn ⟨hlt1.le, hπ_t₁⟩
          have hγ_s_ws : γ s_hit ∈ stableSet F x₀ :=
            mem_stableSet_trans hv_s (hγ_seg s_hit ⟨hs_hit.1, hs_hit.2.trans hs.2⟩).1
          have hγ_eq_a : γ s_hit = a_n := by
            have hsub := subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u
              hpos hh hinc x₀ a_n
            have ha_π : π a_n = (H_Q ^ (-(n : ℤ))) t₁ := by
              dsimp only [a_n, u₁]; rw [hHQ_zpow_eqv, hπ_es]
            exact hsub ⟨hγ_s_ws, (hπ_u_iff a_n (γ s_hit)).mpr (ha_π.trans hhit_eq.symm)⟩
              ⟨hH_neg_ws n u₁ (e_s t₁).2, mem_unstableSet_self F a_n⟩
          have hdist_hit := (hγ_seg s_hit ⟨hs_hit.1, hs_hit.2.trans hs.2⟩).2
          rw [hγ_eq_a, hdv_a] at hdist_hit; linarith
        · push Not at hgt2
          obtain ⟨s_hit, hs_hit, hhit_eq⟩ := intermediate_value_Icc hs.1
            hπ_cont_γ.continuousOn ⟨hπ_t₂, hgt2.le⟩
          have hγ_s_ws : γ s_hit ∈ stableSet F x₀ :=
            mem_stableSet_trans hv_s (hγ_seg s_hit ⟨hs_hit.1, hs_hit.2.trans hs.2⟩).1
          have hγ_eq_b : γ s_hit = b_n := by
            have hsub := subsingleton_stableSet_inter_unstableSet hlam hε hr₀ hcon_s hcon_u
              hpos hh hinc x₀ b_n
            have hb_π : π b_n = (H_Q ^ (-(n : ℤ))) t₂ := by
              dsimp only [b_n, u₂]; rw [hHQ_zpow_eqv, hπ_es]
            exact hsub ⟨hγ_s_ws, (hπ_u_iff b_n (γ s_hit)).mpr (hb_π.trans hhit_eq.symm)⟩
              ⟨hH_neg_ws n u₂ (e_s t₂).2, mem_unstableSet_self F b_n⟩
          have hdist_hit := (hγ_seg s_hit ⟨hs_hit.1, hs_hit.2.trans hs.2⟩).2
          rw [hγ_eq_b] at hdist_hit; linarith
      have hπw : π w ∈ (H_Q ^ (-(n : ℤ))) '' Set.Ioo A B := by
        have h1 := hπ_γ 1 ⟨zero_le_one, le_rfl⟩
        have hpw_eq : π w = π (γ 1) := (hπ_u_iff w (γ 1)).mp hγ1
        rw [← hpw_eq] at h1
        refine ⟨(H_Q ^ (n : ℤ)) (π w), ⟨?_, ?_⟩, ?_⟩
        · have hle := (hHQ_zpow_sm (n : ℤ)).monotone h1.1
          rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
            Homeomorph.one_apply] at hle
          exact ht₁_mem.1.trans_le hle
        · have hle := (hHQ_zpow_sm (n : ℤ)).monotone h1.2
          rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
            Homeomorph.one_apply] at hle
          exact hle.trans_lt ht₂_mem.2
        · rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
      exact ⟨w, hπw, hPw⟩
    choose vm hvm using hball_in_O
    obtain ⟨w_lim, -, sub, hsub_mono, hsub_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun m ↦ Set.mem_univ (P (vm m)))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsub_tend ρ₀ hρ₀_pos
    have hw0 : w_lim ∈ O (sub N + M₀) := hvm (sub N) (by
      rw [Metric.mem_ball, dist_comm]; exact hN N le_rfl)
    have hw1 : w_lim ∈ O (sub (N + 1) + M₀) := hvm (sub (N + 1)) (by
      rw [Metric.mem_ball, dist_comm]; exact hN (N + 1) (Nat.le_succ N))
    have hw2 : w_lim ∈ O (sub (N + 2) + M₀) := hvm (sub (N + 2)) (by
      rw [Metric.mem_ball, dist_comm]; exact hN (N + 2) (by omega))
    exact hO_overlap (Nat.add_lt_add_right (hsub_mono (Nat.lt_succ_self N)) M₀)
      (Nat.add_lt_add_right (hsub_mono (Nat.lt_succ_self (N + 1))) M₀) w_lim hw0 hw1 hw2
  -- Step 7: Show `π '' stableSet F x` is unbounded above and below for every `x : E`.
  have hpi_unbdd : ∀ x : E,
      (¬ BddAbove (π '' stableSet F x)) ∧ (¬ BddBelow (π '' stableSet F x)) := by
    intro x
    obtain ⟨e_x, he_x0, he_x_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc x
    have hπx_sm : StrictMono (fun t : ℝ ↦ π (e_x t : E)) := fun t₁ t₂ hlt ↦
      (hπ_lt_iff _ _).mp (he_x_lt hlt)
    -- Obtain a strictly positive deck element `g_pos ∈ Γ` (`0 < τ g_pos`).
    obtain ⟨g₁, hg₁⟩ := exists_ne (1 : Γ)
    obtain ⟨g_pos, hτ_pos⟩ : ∃ g : Γ, 0 < τ g := by
      have hne : τ g₁ ≠ 0 := fun h0 ↦ hg₁ (by
        have h1 : ¬ φ g₁ 0 < φ 1 0 := by rw [hτ_lt, h0, hτ_one]; exact lt_irrefl _
        have h2 : ¬ φ 1 0 < φ g₁ 0 := by rw [hτ_lt, h0, hτ_one]; exact lt_irrefl _
        have heq : φ g₁ 0 = 0 := by
          have := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1); simpa using this
        by_contra hgne; exact hφ_free g₁ hgne 0 heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨g₁⁻¹, ?_⟩
        have h1 := hτ_mul g₁ g₁⁻¹; rw [mul_inv_cancel, hτ_one] at h1; linarith
      · exact ⟨g₁, hgt⟩
    have hτ_inv : ∀ g : Γ, τ g⁻¹ = -τ g := fun g ↦ by
      have h1 := hτ_mul g g⁻¹; rw [mul_inv_cancel, hτ_one] at h1; linarith
    have hτ_zpow : ∀ (g : Γ) (m : ℤ), τ (g ^ m) = (m : ℝ) * τ g := fun g m ↦ by
      have hnat : ∀ n : ℕ, τ (g ^ n) = (n : ℝ) * τ g := fun n ↦ by
        induction n with
        | zero => simp [hτ_one]
        | succ n ih => rw [pow_succ, hτ_mul, ih]; push_cast; ring
      cases m with
      | ofNat n => simpa using hnat n
      | negSucc n => rw [zpow_negSucc, hτ_inv, hnat (n + 1)]; push_cast; ring
    have hφ_gpos_unbdd : ∀ a_pt b_pt : ℝ,
        (∃ N : ℕ, b_pt < φ (g_pos ^ N) a_pt) ∧ (∃ N : ℕ, φ (g_pos⁻¹ ^ N) a_pt < b_pt) := by
      intro a_pt b_pt
      have h0_pos : 0 < φ g_pos 0 := by
        have := (hτ_lt 1 g_pos).mpr (by rw [hτ_one]; exact hτ_pos); simpa using this
      have ha_pos : a_pt < φ g_pos a_pt := by
        simpa using hφ_eval_lt 1 g_pos 0 a_pt (by simpa using h0_pos)
      have ha_neg : φ g_pos⁻¹ a_pt < a_pt := by
        have h1 : φ g_pos (φ g_pos⁻¹ a_pt) < φ g_pos a_pt := by
          rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one, Homeomorph.one_apply]
          exact ha_pos
        exact (hφ_mono g_pos).lt_iff_lt.mp h1
      constructor
      · by_contra hnot; push Not at hnot
        have hbdd : BddAbove (Set.range fun n : ℕ ↦ φ (g_pos ^ n) a_pt) :=
          ⟨b_pt, by rintro _ ⟨n, rfl⟩; exact hnot n⟩
        have hsm : StrictMono (fun n : ℕ ↦ φ (g_pos ^ n) a_pt) :=
          strictMono_nat_of_lt_succ fun n ↦ by
            rw [pow_succ, map_mul, Homeomorph.mul_apply]; exact hφ_mono (g_pos ^ n) ha_pos
        let s : ℝ := ⨆ n : ℕ, φ (g_pos ^ n) a_pt
        have htend := tendsto_atTop_ciSup hsm.monotone hbdd
        have htend1 : Tendsto (fun n : ℕ ↦ φ (g_pos ^ (n + 1)) a_pt) atTop (nhds s) :=
          htend.comp (tendsto_add_atTop_nat 1)
        have htend2 : Tendsto (fun n : ℕ ↦ φ (g_pos ^ (n + 1)) a_pt) atTop (nhds (φ g_pos s)) := by
          have heq : (fun n : ℕ ↦ φ (g_pos ^ (n + 1)) a_pt) =
              fun n ↦ φ g_pos (φ (g_pos ^ n) a_pt) := by
            ext n; rw [pow_succ', map_mul, Homeomorph.mul_apply]
          rw [heq]; exact (φ g_pos).continuous.continuousAt.tendsto.comp htend
        have hgne : g_pos ≠ 1 := fun h1 ↦ by rw [h1, hτ_one] at hτ_pos; exact lt_irrefl 0 hτ_pos
        exact hφ_free g_pos hgne s (tendsto_nhds_unique htend2 htend1)
      · by_contra hnot; push Not at hnot
        have hbdd : BddBelow (Set.range fun n : ℕ ↦ φ (g_pos⁻¹ ^ n) a_pt) :=
          ⟨b_pt, by rintro _ ⟨n, rfl⟩; exact hnot n⟩
        have hsm : StrictAnti (fun n : ℕ ↦ φ (g_pos⁻¹ ^ n) a_pt) :=
          strictAnti_nat_of_succ_lt fun n ↦ by
            rw [pow_succ, map_mul, Homeomorph.mul_apply]; exact hφ_mono (g_pos⁻¹ ^ n) ha_neg
        let s : ℝ := ⨅ n : ℕ, φ (g_pos⁻¹ ^ n) a_pt
        have htend := tendsto_atTop_ciInf hsm.antitone hbdd
        have htend1 : Tendsto (fun n : ℕ ↦ φ (g_pos⁻¹ ^ (n + 1)) a_pt) atTop (nhds s) :=
          htend.comp (tendsto_add_atTop_nat 1)
        have htend2 : Tendsto (fun n : ℕ ↦ φ (g_pos⁻¹ ^ (n + 1)) a_pt)
            atTop (nhds (φ g_pos⁻¹ s)) := by
          have heq : (fun n : ℕ ↦ φ (g_pos⁻¹ ^ (n + 1)) a_pt) =
              fun n ↦ φ g_pos⁻¹ (φ (g_pos⁻¹ ^ n) a_pt) := by
            ext n; rw [pow_succ', map_mul, Homeomorph.mul_apply]
          rw [heq]; exact (φ g_pos⁻¹).continuous.continuousAt.tendsto.comp htend
        have hgne : g_pos⁻¹ ≠ 1 := inv_ne_one.mpr fun h1 ↦ by
          rw [h1, hτ_one] at hτ_pos; exact lt_irrefl 0 hτ_pos
        exact hφ_free g_pos⁻¹ hgne s (tendsto_nhds_unique htend2 htend1)
    -- Helper: discrete case contradiction for any sequence `z_m = e_x (t_m)` with `|t_m| → ∞`,
    -- `π (z_m)` bounded, and `g_m • z_m → q`.
    have hcontra_bound : ∀ (tseq : ℕ → ℝ) (s_lim : ℝ) (is_upper : Bool),
        (∀ m : ℕ, (m : ℝ) ≤ |tseq m|) →
        Tendsto (fun m : ℕ ↦ π (e_x (tseq m) : E)) atTop (nhds s_lim) →
        (∀ m : ℕ, if is_upper then π (e_x (tseq m) : E) ≤ s_lim else s_lim ≤ π (e_x (tseq m) : E)) →
        (∀ t : ℝ, if is_upper then π (e_x t : E) < s_lim else s_lim < π (e_x t : E)) →
        False := by
      intro tseq s_lim is_upper ht_div hs_tend hs_side hall_side
      let zseq : ℕ → E := fun m ↦ (e_x (tseq m) : E)
      have hcov_seq : ∀ m : ℕ, ∃ g : Γ, g.1 • zseq m ∈ K := fun m ↦ by
        obtain ⟨g, hg, hgK⟩ := hK_cov (zseq m); exact ⟨⟨g, hg⟩, hgK⟩
      choose gseq hgseq_K using hcov_seq
      obtain ⟨q, -, sub, hsub_mono, hsub_tend⟩ := hK_comp.tendsto_subseq hgseq_K
      have hπg_tend : Tendsto (fun m : ℕ ↦ φ (gseq (sub m)) (π (zseq (sub m))))
          atTop (nhds (π q)) := by
        have h1 : Tendsto (fun m : ℕ ↦ π ((gseq (sub m)).1 • zseq (sub m))) atTop (nhds (π q)) :=
          hπ_cont.continuousAt.tendsto.comp hsub_tend
        have heq : (fun m : ℕ ↦ π ((gseq (sub m)).1 • zseq (sub m))) =
            fun m ↦ φ (gseq (sub m)) (π (zseq (sub m))) := by
          ext m; exact hφ_eqv (gseq (sub m)) (zseq (sub m))
        rwa [heq] at h1
      have hs_sub_tend : Tendsto (fun m : ℕ ↦ π (zseq (sub m))) atTop (nhds s_lim) :=
        hs_tend.comp hsub_mono.tendsto_atTop
      rcases hcase with ⟨δ, hδ_pos, hδ_disc⟩ | ⟨-, ψ, hψ_cont, hψ_mono, hψ_eqv, hψ_scale⟩
      · -- Discrete case: `τ (gseq (sub m))` is bounded, hence takes only finitely many values.
        have hseq_bdd : ∃ a_lo a_hi : ℝ, ∀ m : ℕ,
            a_lo ≤ π (zseq (sub m)) ∧ π (zseq (sub m)) ≤ a_hi := by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_sub_tend 1 zero_lt_one
          let S_fin : Finset ℕ := Finset.range (N + 1)
          let lo_fin : ℝ := (S_fin.image fun m ↦ π (zseq (sub m))).min'
            (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ _)
          let hi_fin : ℝ := (S_fin.image fun m ↦ π (zseq (sub m))).max'
            (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ _)
          refine ⟨min lo_fin (s_lim - 1), max hi_fin (s_lim + 1), fun m ↦ ?_⟩
          by_cases hm : m < N + 1
          · have hmem : π (zseq (sub m)) ∈ S_fin.image fun j ↦ π (zseq (sub j)) :=
              Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)
            exact ⟨(min_le_left _ _).trans (Finset.min'_le _ _ hmem),
              (Finset.le_max' _ _ hmem).trans (le_max_left _ _)⟩
          · have hdist := hN m (by omega)
            rw [Real.dist_eq, abs_lt] at hdist
            exact ⟨(min_le_right _ _).trans (by linarith),
              (show π (zseq (sub m)) ≤ s_lim + 1 by linarith).trans (le_max_right _ _)⟩
        obtain ⟨a_lo, a_hi, ha_bdd⟩ := hseq_bdd
        obtain ⟨N_hi, hN_hi⟩ := (hφ_gpos_unbdd a_lo (π q + 1)).1
        obtain ⟨N_lo, hN_lo⟩ := (hφ_gpos_unbdd a_hi (π q - 1)).2
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hπg_tend 1 zero_lt_one
        have hτ_bdd : ∀ m : ℕ, M ≤ m →
            |τ (gseq (sub m))| ≤ ((max N_hi N_lo : ℕ) : ℝ) * τ g_pos := fun m hm ↦ by
          have hdist := hM m hm; rw [Real.dist_eq, abs_lt] at hdist
          have hlt_hi : τ (gseq (sub m)) < τ (g_pos ^ N_hi) := by
            rw [← hτ_lt]
            by_contra hge; push Not at hge
            have hle_pt : φ (g_pos ^ N_hi) a_lo ≤ φ (gseq (sub m)) a_lo := by
              rcases eq_or_lt_of_le hge with heq | hlt
              · have h1 : g_pos ^ N_hi = gseq (sub m) := by
                  by_contra hne
                  have hτeq : τ (g_pos ^ N_hi) = τ (gseq (sub m)) := by
                    have h1' : ¬ τ (g_pos ^ N_hi) < τ (gseq (sub m)) := by
                      rw [← hτ_lt]; exact heq.not_lt
                    have h2' : ¬ τ (gseq (sub m)) < τ (g_pos ^ N_hi) := by
                      rw [← hτ_lt]; exact heq.symm.not_lt
                    linarith
                  have hne0 : (g_pos ^ N_hi)⁻¹ * gseq (sub m) ≠ 1 :=
                    fun h0 ↦ hne (inv_mul_eq_one.mp h0)
                  have h0 := hδ_disc _ hne0
                  rw [hτ_mul, hτ_inv, hτeq, neg_add_cancel, abs_zero] at h0; linarith
                rw [h1]
              · exact (hφ_eval_lt _ _ 0 a_lo hlt).le
            have h1 : π q + 1 < φ (gseq (sub m)) (π (zseq (sub m))) :=
              lt_of_lt_of_le hN_hi (hle_pt.trans ((hφ_mono _).monotone (ha_bdd m).1))
            linarith
          have hgt_lo : τ (g_pos⁻¹ ^ N_lo) < τ (gseq (sub m)) := by
            rw [← hτ_lt]
            by_contra hge; push Not at hge
            have hle_pt : φ (gseq (sub m)) a_hi ≤ φ (g_pos⁻¹ ^ N_lo) a_hi := by
              rcases eq_or_lt_of_le hge with heq | hlt
              · have h1 : gseq (sub m) = g_pos⁻¹ ^ N_lo := by
                  by_contra hne
                  have hτeq : τ (gseq (sub m)) = τ (g_pos⁻¹ ^ N_lo) := by
                    have h1' : ¬ τ (gseq (sub m)) < τ (g_pos⁻¹ ^ N_lo) := by
                      rw [← hτ_lt]; exact heq.not_lt
                    have h2' : ¬ τ (g_pos⁻¹ ^ N_lo) < τ (gseq (sub m)) := by
                      rw [← hτ_lt]; exact heq.symm.not_lt
                    linarith
                  have hne0 : (gseq (sub m))⁻¹ * g_pos⁻¹ ^ N_lo ≠ 1 :=
                    fun h0 ↦ hne (inv_mul_eq_one.mp h0)
                  have h0 := hδ_disc _ hne0
                  rw [hτ_mul, hτ_inv, hτeq, neg_add_cancel, abs_zero] at h0; linarith
                rw [h1]
              · exact (hφ_eval_lt _ _ 0 a_hi hlt).le
            have h1 : φ (gseq (sub m)) (π (zseq (sub m))) < π q - 1 :=
              lt_of_le_of_lt (((hφ_mono _).monotone (ha_bdd m).2).trans hle_pt) hN_lo
            linarith
          have hhi_val : τ (g_pos ^ N_hi) = (N_hi : ℝ) * τ g_pos := by
            simpa using hτ_zpow g_pos (N_hi : ℤ)
          have hlo_val : τ (g_pos⁻¹ ^ N_lo) = -((N_lo : ℝ) * τ g_pos) := by
            rw [← zpow_natCast, inv_zpow', hτ_zpow, Int.cast_neg, Int.cast_natCast]; ring
          rw [hhi_val] at hlt_hi; rw [hlo_val] at hgt_lo
          have hle1 : (N_hi : ℝ) ≤ (max N_hi N_lo : ℕ) := by exact_mod_cast le_max_left N_hi N_lo
          have hle2 : (N_lo : ℝ) ≤ (max N_hi N_lo : ℕ) := by exact_mod_cast le_max_right N_hi N_lo
          rw [abs_le]; constructor <;> nlinarith
        -- Pigeonhole into `ℤ` buckets of width `δ` yields two distinct indices `m₁ < m₂` — in fact
        -- infinitely many indices — with the SAME deck element `g_const`.
        let B_nat : ℕ := Nat.ceil ((((max N_hi N_lo : ℕ) : ℝ) * τ g_pos) / δ) + 1
        let bucket : ℕ → ℤ := fun j ↦ ⌊τ (gseq (sub (j + M))) / δ⌋
        have hbucket_mem : ∀ j : ℕ, bucket j ∈ Finset.Icc (-(B_nat : ℤ)) (B_nat : ℤ) := fun j ↦ by
          have hb := hτ_bdd (j + M) (Nat.le_add_left M j)
          rw [Finset.mem_Icc]
          have hdiv : |τ (gseq (sub (j + M))) / δ| ≤ (B_nat : ℝ) - 1 := by
            rw [abs_div, abs_of_pos hδ_pos]
            have h1 : |τ (gseq (sub (j + M)))| / δ ≤
                (((max N_hi N_lo : ℕ) : ℝ) * τ g_pos) / δ := div_le_div_of_nonneg_right hb hδ_pos.le
            have h2 := Nat.le_ceil ((((max N_hi N_lo : ℕ) : ℝ) * τ g_pos) / δ)
            have hB : (B_nat : ℝ) - 1 =
                (Nat.ceil ((((max N_hi N_lo : ℕ) : ℝ) * τ g_pos) / δ) : ℝ) := by
              dsimp only [B_nat]; push_cast; ring
            linarith
          rw [abs_le] at hdiv
          constructor
          · have h1 : -(B_nat : ℝ) ≤ (bucket j : ℝ) := by
              have := Int.lt_floor_add_one (τ (gseq (sub (j + M))) / δ); linarith
            exact_mod_cast h1
          · have h1 : (bucket j : ℝ) ≤ (B_nat : ℝ) := by
              have := Int.floor_le (τ (gseq (sub (j + M))) / δ); linarith
            exact_mod_cast h1
        have hinf : ∃ b_star : ℤ, Set.Infinite {j : ℕ | bucket j = b_star} := by
          by_contra hnot; push Not at hnot
          have hfin : (Set.univ : Set ℕ).Finite := by
            have hsub_u : (Set.univ : Set ℕ) ⊆
                ⋃ b ∈ (Finset.Icc (-(B_nat : ℤ)) (B_nat : ℤ) : Set ℤ),
                  {j : ℕ | bucket j = b} := fun j _ ↦
              Set.mem_biUnion (Finset.mem_coe.mpr (hbucket_mem j)) rfl
            exact ((Finset.finite_toSet _).biUnion fun b _ ↦ hnot b).subset hsub_u
          exact Set.infinite_univ hfin
        obtain ⟨b_star, hb_inf⟩ := hinf
        have hsame_g : ∀ j₁ j₂ : ℕ, bucket j₁ = b_star → bucket j₂ = b_star →
            gseq (sub (j₁ + M)) = gseq (sub (j₂ + M)) := by
          intro j₁ j₂ h1 h2
          by_contra hne
          have hne1 : (gseq (sub (j₁ + M)))⁻¹ * gseq (sub (j₂ + M)) ≠ 1 :=
            fun h0 ↦ hne (inv_mul_eq_one.mp h0)
          have hge := hδ_disc _ hne1
          rw [hτ_mul, hτ_inv] at hge
          have hfl1 := Int.floor_le (τ (gseq (sub (j₁ + M))) / δ)
          have hfl1' := Int.lt_floor_add_one (τ (gseq (sub (j₁ + M))) / δ)
          have hfl2 := Int.floor_le (τ (gseq (sub (j₂ + M))) / δ)
          have hfl2' := Int.lt_floor_add_one (τ (gseq (sub (j₂ + M))) / δ)
          change (bucket j₁ : ℝ) ≤ _ at hfl1; change _ < (bucket j₁ : ℝ) + 1 at hfl1'
          change (bucket j₂ : ℝ) ≤ _ at hfl2; change _ < (bucket j₂ : ℝ) + 1 at hfl2'
          rw [h1] at hfl1 hfl1'; rw [h2] at hfl2 hfl2'
          have hdiff : |τ (gseq (sub (j₂ + M))) / δ - τ (gseq (sub (j₁ + M))) / δ| < 1 :=
            abs_lt.mpr ⟨by linarith, by linarith⟩
          have hdiff' : |-τ (gseq (sub (j₁ + M))) + τ (gseq (sub (j₂ + M)))| / δ < 1 := by
            have heq : τ (gseq (sub (j₂ + M))) / δ - τ (gseq (sub (j₁ + M))) / δ =
                (-τ (gseq (sub (j₁ + M))) + τ (gseq (sub (j₂ + M)))) / δ := by ring
            rwa [heq, abs_div, abs_of_pos hδ_pos] at hdiff
          have hlt := (div_lt_one hδ_pos).mp hdiff'
          linarith
        obtain ⟨j₀, hj₀⟩ := hb_inf.nonempty
        let g_const : Γ := gseq (sub (j₀ + M))
        -- Extract an increasing sequence `idx : ℕ → ℕ` in `{j | bucket j = b_star}`.
        have hex_next : ∀ n : ℕ, ∃ j : ℕ, n < j ∧ bucket j = b_star := fun n ↦ by
          obtain ⟨j, hj_mem, hj_gt⟩ := hb_inf.exists_gt n
          exact ⟨j, hj_gt, hj_mem⟩
        let idx : ℕ → ℕ := Nat.rec j₀ (fun _ prev ↦ (hex_next prev).choose)
        have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦
          (hex_next (idx n)).choose_spec.1
        have hidx_mem : ∀ n : ℕ, bucket (idx n) = b_star := fun n ↦ by
          cases n with
          | zero => exact hj₀
          | succ n => exact (hex_next (idx n)).choose_spec.2
        have hgz_tend :
            Tendsto (fun n : ℕ ↦ g_const.1 • zseq (sub (idx n + M))) atTop (nhds q) := by
          have heq : (fun n : ℕ ↦ g_const.1 • zseq (sub (idx n + M))) =
              fun n ↦ (gseq (sub (idx n + M))).1 • zseq (sub (idx n + M)) := by
            ext n; dsimp only [g_const]; rw [hsame_g j₀ (idx n) hj₀ (hidx_mem n)]
          rw [heq]
          exact hsub_tend.comp ((tendsto_add_atTop_nat M).comp hidx_mono.tendsto_atTop)
        have hz_tend : Tendsto (fun n : ℕ ↦ zseq (sub (idx n + M))) atTop
            (nhds (g_const.1⁻¹ • q)) := by
          have h1 : Tendsto (fun n : ℕ ↦ g_const.1⁻¹ • (g_const.1 • zseq (sub (idx n + M))))
              atTop (nhds (g_const.1⁻¹ • q)) :=
            g_const.1⁻¹.1.continuous.continuousAt.tendsto.comp hgz_tend
          simpa only [inv_smul_smul] using h1
        have hq_ws : g_const.1⁻¹ • q ∈ stableSet F x :=
          (isClosed_stableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc x).mem_of_tendsto hz_tend
            (Eventually.of_forall fun n ↦ (e_x (tseq (sub (idx n + M)))).2)
        have ht_tend : Tendsto (fun n : ℕ ↦ tseq (sub (idx n + M))) atTop
            (nhds (e_x.symm ⟨g_const.1⁻¹ • q, hq_ws⟩)) := by
          have hsub_t : Tendsto (fun n : ℕ ↦ e_x (tseq (sub (idx n + M)))) atTop
              (nhds (⟨g_const.1⁻¹ • q, hq_ws⟩ : ↥(stableSet F x))) :=
            tendsto_subtype_rng.mpr hz_tend
          have h1 := e_x.symm.continuous.continuousAt.tendsto.comp hsub_t
          simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using h1
        obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.mp ht_tend 1 zero_lt_one
        let R_lim : ℝ := |e_x.symm ⟨g_const.1⁻¹ • q, hq_ws⟩| + 1
        obtain ⟨N'', hN''⟩ := exists_nat_gt R_lim
        let n_big : ℕ := max N' N''
        have h1 := hN' n_big (le_max_left _ _)
        rw [Real.dist_eq] at h1
        have h2 : (n_big : ℝ) ≤ |tseq (sub (idx n_big + M))| := by
          have hle1 : n_big ≤ sub (idx n_big + M) :=
            le_trans (le_trans (hidx_mono.id_le n_big) (Nat.le_add_right _ M))
              (hsub_mono.id_le _)
          exact (Nat.cast_le.mpr hle1).trans (ht_div _)
        have h3 : |tseq (sub (idx n_big + M))| < R_lim := by
          have htri := abs_sub_abs_le_abs_sub (tseq (sub (idx n_big + M)))
            (e_x.symm ⟨g_const.1⁻¹ • q, hq_ws⟩)
          dsimp only [R_lim]; linarith
        have h4 : R_lim < (n_big : ℝ) :=
          hN''.trans_le (Nat.cast_le.mpr (le_max_right N' N''))
        linarith
      · -- Dense case: `ψ` must be constant on a nondegenerate interval `[π q, π q + δ₀]` (or
        -- `[π q - δ₀, π q]`), contradicting `hno_flat`.
        obtain ⟨c, hc_pos, hψ_HQ⟩ := hψ_scale H_Q α hHQ_sm hHQ0 hHQ_conj
        have hτ_tend : Tendsto (fun m : ℕ ↦ τ (gseq (sub m))) atTop (nhds (ψ (π q) - ψ s_lim)) := by
          have h1 : Tendsto (fun m : ℕ ↦ ψ (φ (gseq (sub m)) (π (zseq (sub m)))))
              atTop (nhds (ψ (π q))) := hψ_cont.continuousAt.tendsto.comp hπg_tend
          have h2 : Tendsto (fun m : ℕ ↦ ψ (π (zseq (sub m)))) atTop (nhds (ψ s_lim)) :=
            hψ_cont.continuousAt.tendsto.comp hs_sub_tend
          have hsub_eq : (fun m : ℕ ↦ τ (gseq (sub m))) =
              fun m ↦ ψ (φ (gseq (sub m)) (π (zseq (sub m)))) - ψ (π (zseq (sub m))) := by
            ext m; rw [hψ_eqv]; ring
          rw [hsub_eq]; exact h1.sub h2
        have hψ_slim_tend : Tendsto (fun m : ℕ ↦ ψ (φ (gseq (sub m)) s_lim))
            atTop (nhds (ψ (π q))) := by
          have heq : (fun m : ℕ ↦ ψ (φ (gseq (sub m)) s_lim)) =
              fun m ↦ ψ s_lim + τ (gseq (sub m)) := by ext m; exact hψ_eqv _ _
          rw [heq]
          simpa only [add_sub_cancel] using (tendsto_const_nhds (x := ψ s_lim)).add hτ_tend
        -- Inside chart `hpos q`, any point `g_m • z_m` close to `q` has a `W^s`-plaque crossing
        -- to `π q + δ₀` (when `is_upper`) or `π q - δ₀` (when `!is_upper`).
        cases is_upper with
        | true =>
          let q_hi : E := hpos q (realEquivEuclideanOne 1, 0)
          have hq_lt : π q < π q_hi := by
            apply (hπ_lt_iff q q_hi).mp
            apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
              ⟨(0, 0), (hh q).2.1⟩ ⟨_, rfl⟩
            have hq0 : chartCoordS (hpos q) (hh q).1.1 q = 0 := by
              calc chartCoordS (hpos q) (hh q).1.1 q
                  = chartCoordS (hpos q) (hh q).1.1 (hpos q (0, 0)) := congrArg _ (hh q).2.1.symm
                _ = 0 := by rw [chartCoordS_apply]; rfl
            rw [hq0, chartCoordS_apply, realEquivEuclideanOne_apply]; exact zero_lt_one
          let mid_hi : ℝ := (π q + π q_hi) / 2
          have hmid_gt : π q < mid_hi := by dsimp only [mid_hi]; linarith
          -- For large `m`, `g_m • z_m ∈ range (hpos q)`, so `hpos q (1, u(g_m • z_m))` lies on
          -- `W^s(g_m • z_m)` AND on `W^u(q_hi)`, giving `π q_hi < φ (g_m) s_lim`!
          have hev_in : ∀ᶠ m in atTop, (gseq (sub m)).1 • zseq (sub m) ∈ Set.range (hpos q) :=
            hsub_tend.eventually ((hh q).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh q).2.1⟩)
          have hge_hi : ∀ᶠ m in atTop, π q_hi ≤ φ (gseq (sub m)) s_lim := by
            refine hev_in.mono fun m hm ↦ ?_
            obtain ⟨⟨sm, um⟩, hqm⟩ := hm
            let w_hi : E := hpos q (realEquivEuclideanOne 1, um)
            have hw_s : w_hi ∈ stableSet F ((gseq (sub m)).1 • zseq (sub m)) :=
              localStableSet_subset_stableSet_of_exp hlam hcon_s _ (by
                refine (mem_localStableSet_iff_chartCoordU_eq (hh q).1 ⟨_, hqm⟩ ⟨_, rfl⟩).mpr ?_
                rw [← hqm, chartCoordU_apply, chartCoordU_apply])
            have hw_u : w_hi ∈ unstableSet F q_hi :=
              localUnstableSet_subset_unstableSet_of_exp hlam hcon_u _ (by
                refine (mem_localUnstableSet_iff_chartCoordS_eq (hh q).1 ⟨_, rfl⟩ ⟨_, rfl⟩).mpr ?_
                rw [chartCoordS_apply, chartCoordS_apply])
            have hinv_s : (gseq (sub m)).1⁻¹ • w_hi ∈ stableSet F x := by
              have h1 : (gseq (sub m)).1⁻¹ • w_hi ∈ stableSet F (zseq (sub m)) :=
                (hdeck_s (gseq (sub m)).1 _ _).mpr (by rwa [smul_inv_smul])
              exact mem_stableSet_trans (e_x (tseq (sub m))).2 h1
            let t_hi : ℝ := e_x.symm ⟨(gseq (sub m)).1⁻¹ • w_hi, hinv_s⟩
            have ht_lt : π ((gseq (sub m)).1⁻¹ • w_hi) < s_lim := by
              have heq_e : (e_x t_hi : E) = (gseq (sub m)).1⁻¹ • w_hi :=
                congrArg Subtype.val (e_x.apply_symm_apply _)
              rw [← heq_e]; exact hall_side t_hi
            have hπ_w : π w_hi = π q_hi := ((hπ_u_iff q_hi w_hi).mp hw_u).symm
            rw [← hπ_w, show w_hi = (gseq (sub m)).1 • ((gseq (sub m)).1⁻¹ • w_hi) by
              rw [smul_inv_smul], hφ_eqv (gseq (sub m))]
            exact (hφ_mono (gseq (sub m)) ht_lt).le
          have hψ_le : ψ (π q_hi) ≤ ψ (π q) := ge_of_tendsto hψ_slim_tend
            (hge_hi.mono fun m hm ↦ hψ_mono hm)
          exact (hno_flat ψ c hc_pos hψ_cont hψ_mono hψ_eqv hψ_HQ (π q) (π q_hi) hq_lt).not_ge hψ_le
        | false =>
          let q_lo : E := hpos q (realEquivEuclideanOne (-1), 0)
          have hq_gt : π q_lo < π q := by
            apply (hπ_lt_iff q_lo q).mp
            apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
              ⟨_, rfl⟩ ⟨(0, 0), (hh q).2.1⟩
            have hq0 : chartCoordS (hpos q) (hh q).1.1 q = 0 := by
              calc chartCoordS (hpos q) (hh q).1.1 q
                  = chartCoordS (hpos q) (hh q).1.1 (hpos q (0, 0)) := congrArg _ (hh q).2.1.symm
                _ = 0 := by rw [chartCoordS_apply]; rfl
            rw [hq0, chartCoordS_apply, realEquivEuclideanOne_apply]; norm_num
          have hev_in : ∀ᶠ m in atTop, (gseq (sub m)).1 • zseq (sub m) ∈ Set.range (hpos q) :=
            hsub_tend.eventually ((hh q).1.1.isOpen_range.mem_nhds ⟨(0, 0), (hh q).2.1⟩)
          have hle_lo : ∀ᶠ m in atTop, φ (gseq (sub m)) s_lim ≤ π q_lo := by
            refine hev_in.mono fun m hm ↦ ?_
            obtain ⟨⟨sm, um⟩, hqm⟩ := hm
            let w_lo : E := hpos q (realEquivEuclideanOne (-1), um)
            have hw_s : w_lo ∈ stableSet F ((gseq (sub m)).1 • zseq (sub m)) :=
              localStableSet_subset_stableSet_of_exp hlam hcon_s _ (by
                refine (mem_localStableSet_iff_chartCoordU_eq (hh q).1 ⟨_, hqm⟩ ⟨_, rfl⟩).mpr ?_
                rw [← hqm, chartCoordU_apply, chartCoordU_apply])
            have hw_u : w_lo ∈ unstableSet F q_lo :=
              localUnstableSet_subset_unstableSet_of_exp hlam hcon_u _ (by
                refine (mem_localUnstableSet_iff_chartCoordS_eq (hh q).1 ⟨_, rfl⟩ ⟨_, rfl⟩).mpr ?_
                rw [chartCoordS_apply, chartCoordS_apply])
            have hinv_s : (gseq (sub m)).1⁻¹ • w_lo ∈ stableSet F x := by
              have h1 : (gseq (sub m)).1⁻¹ • w_lo ∈ stableSet F (zseq (sub m)) :=
                (hdeck_s (gseq (sub m)).1 _ _).mpr (by rwa [smul_inv_smul])
              exact mem_stableSet_trans (e_x (tseq (sub m))).2 h1
            let t_lo : ℝ := e_x.symm ⟨(gseq (sub m)).1⁻¹ • w_lo, hinv_s⟩
            have ht_gt : s_lim < π ((gseq (sub m)).1⁻¹ • w_lo) := by
              have heq_e : (e_x t_lo : E) = (gseq (sub m)).1⁻¹ • w_lo :=
                congrArg Subtype.val (e_x.apply_symm_apply _)
              rw [← heq_e]; exact hall_side t_lo
            have hπ_w : π w_lo = π q_lo := ((hπ_u_iff q_lo w_lo).mp hw_u).symm
            rw [← hπ_w, show w_lo = (gseq (sub m)).1 • ((gseq (sub m)).1⁻¹ • w_lo) by
              rw [smul_inv_smul], hφ_eqv (gseq (sub m))]
            exact (hφ_mono (gseq (sub m)) ht_gt).le
          have hψ_ge : ψ (π q) ≤ ψ (π q_lo) := le_of_tendsto hψ_slim_tend
            (hle_lo.mono fun m hm ↦ hψ_mono hm)
          exact (hno_flat ψ c hc_pos hψ_cont hψ_mono hψ_eqv hψ_HQ (π q_lo) (π q) hq_gt).not_ge hψ_ge
    constructor
    · intro hbdd
      let β : ℝ := sSup (π '' stableSet F x)
      have hne : (π '' stableSet F x).Nonempty := ⟨π x, x, mem_stableSet_self F x, rfl⟩
      have hall_lt : ∀ t : ℝ, π (e_x t : E) < β := fun t ↦
        (hπx_sm (lt_add_one t)).trans_le (le_csSup hbdd ⟨(e_x (t + 1) : E), (e_x (t + 1)).2, rfl⟩)
      have htend_β : Tendsto (fun m : ℕ ↦ π (e_x (m : ℝ) : E)) atTop (nhds β) := by
        have hbdd_n : BddAbove (Set.range fun m : ℕ ↦ π (e_x (m : ℝ) : E)) :=
          ⟨β, by rintro _ ⟨m, rfl⟩; exact (hall_lt m).le⟩
        have hmono_n : Monotone (fun m : ℕ ↦ π (e_x (m : ℝ) : E)) := fun m₁ m₂ h ↦
          hπx_sm.monotone (Nat.cast_le.mpr h)
        have hsup_eq : (⨆ m : ℕ, π (e_x (m : ℝ) : E)) = β := by
          apply le_antisymm
          · exact ciSup_le fun m ↦ (hall_lt m).le
          · refine csSup_le hne ?_
            rintro _ ⟨z, hz, rfl⟩
            let tz : ℝ := e_x.symm ⟨z, hz⟩
            obtain ⟨m, hm⟩ := exists_nat_gt tz
            have h1 : π z ≤ π (e_x (m : ℝ) : E) := by
              have hz_eq : (e_x tz : E) = z := congrArg Subtype.val (e_x.apply_symm_apply _)
              rw [← hz_eq]; exact hπx_sm.monotone hm.le
            exact h1.trans (le_ciSup hbdd_n m)
        rw [← hsup_eq]; exact tendsto_atTop_ciSup hmono_n hbdd_n
      exact hcontra_bound (fun m : ℕ ↦ (m : ℝ)) β true
        (fun m ↦ by rw [abs_of_nonneg (Nat.cast_nonneg m)])
        htend_β (fun m ↦ (hall_lt m).le) hall_lt
    · intro hbdd
      let α_inf : ℝ := sInf (π '' stableSet F x)
      have hne : (π '' stableSet F x).Nonempty := ⟨π x, x, mem_stableSet_self F x, rfl⟩
      have hall_gt : ∀ t : ℝ, α_inf < π (e_x t : E) := fun t ↦
        (csInf_le hbdd ⟨(e_x (t - 1) : E), (e_x (t - 1)).2, rfl⟩).trans_lt (hπx_sm (by linarith))
      have htend_α : Tendsto (fun m : ℕ ↦ π (e_x (-(m : ℝ)) : E)) atTop (nhds α_inf) := by
        have hbdd_n : BddBelow (Set.range fun m : ℕ ↦ π (e_x (-(m : ℝ)) : E)) :=
          ⟨α_inf, by rintro _ ⟨m, rfl⟩; exact (hall_gt _).le⟩
        have hanti_n : Antitone (fun m : ℕ ↦ π (e_x (-(m : ℝ)) : E)) := fun m₁ m₂ h ↦
          hπx_sm.monotone (neg_le_neg (Nat.cast_le.mpr h))
        have hinf_eq : (⨅ m : ℕ, π (e_x (-(m : ℝ)) : E)) = α_inf := by
          apply le_antisymm
          · refine le_csInf hne ?_
            rintro _ ⟨z, hz, rfl⟩
            let tz : ℝ := e_x.symm ⟨z, hz⟩
            obtain ⟨m, hm⟩ := exists_nat_gt (-tz)
            have h1 : π (e_x (-(m : ℝ)) : E) ≤ π z := by
              have hz_eq : (e_x tz : E) = z := congrArg Subtype.val (e_x.apply_symm_apply _)
              rw [← hz_eq]; exact hπx_sm.monotone (by linarith)
            exact (ciInf_le hbdd_n m).trans h1
          · exact le_ciInf fun m ↦ (hall_gt _).le
        rw [← hinf_eq]; exact tendsto_atTop_ciInf hanti_n hbdd_n
      exact hcontra_bound (fun m : ℕ ↦ -(m : ℝ)) α_inf false
        (fun m ↦ by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg m)])
        htend_α (fun m ↦ (hall_gt _).le) hall_gt
  -- Step 8: Conclude `∀ x y, (stableSet F x ∩ unstableSet F y).Nonempty` by IVT along `W^s(F, x)`.
  intro x y
  obtain ⟨e_x, -, -⟩ :=
    exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc x
  obtain ⟨hnb_top, hnb_bot⟩ := hpi_unbdd x
  rw [not_bddAbove_iff] at hnb_top
  rw [not_bddBelow_iff] at hnb_bot
  obtain ⟨_, ⟨z_hi, hz_hi, rfl⟩, hhi⟩ := hnb_top (π y)
  obtain ⟨_, ⟨z_lo, hz_lo, rfl⟩, hlo⟩ := hnb_bot (π y)
  let t_lo : ℝ := e_x.symm ⟨z_lo, hz_lo⟩
  let t_hi : ℝ := e_x.symm ⟨z_hi, hz_hi⟩
  have hcont_πx : Continuous (fun t : ℝ ↦ π (e_x t : E)) :=
    hπ_cont.comp (continuous_subtype_val.comp e_x.continuous)
  have hlo_eq : π (e_x t_lo : E) = π z_lo := by
    have : (e_x t_lo : E) = z_lo := congrArg Subtype.val (e_x.apply_symm_apply _)
    rw [this]
  have hhi_eq : π (e_x t_hi : E) = π z_hi := by
    have : (e_x t_hi : E) = z_hi := congrArg Subtype.val (e_x.apply_symm_apply _)
    rw [this]
  rcases le_total t_lo t_hi with hle | hle
  · obtain ⟨t_hit, -, hhit⟩ := intermediate_value_Icc hle hcont_πx.continuousOn
      ⟨hlo_eq ▸ hlo.le, hhi_eq ▸ hhi.le⟩
    exact ⟨(e_x t_hit : E), (e_x t_hit).2, (hπ_u_iff y _).mpr hhit.symm⟩
  · obtain ⟨t_hit, -, hhit⟩ := intermediate_value_Icc' hle hcont_πx.continuousOn
      ⟨hlo_eq ▸ hlo.le, hhi_eq ▸ hhi.le⟩
    exact ⟨(e_x t_hit : E), (e_x t_hit).2, (hπ_u_iff y _).mpr hhit.symm⟩

end GlobalLeafIntersectionOfHausdorff

end Dynamics
