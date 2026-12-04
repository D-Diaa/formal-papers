module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import Mathlib.Geometry.Manifold.ChartedSpace

import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.OneManifold

/-!
# Hyperbolic Metrics for Topological Anosov Homeomorphisms

Reddy's (1983) and Fathi's (1989) hyperbolic-metric characterization of topological Anosov
homeomorphisms on compact metric spaces: $f : M \simeq_t M$ is topological Anosov iff $M$ admits a
compatible hyperbolic metric (uniform plaque contraction + unique local brackets). The hard
direction is proved under standard Lean axioms via Frink's (1937) metrization lemma and Fathi's
adapted supremum
metric.

## Main declarations

- `Dynamics.IsHyperbolicMetric`, `Dynamics.AdmitsHyperbolicMetric`, `_def`/`_iff`, `symm`,
  `*_symm_iff`, `of_homeomorph`, `*_iff_of_homeomorph`.
- `Dynamics.IsHyperbolicMetric.isTwoSidedExpansive`, `hasCanonicalCoordinates_of_compactSpace`,
  `isTopologicalAnosov_of_compactSpace`, `Dynamics.AdmitsHyperbolicMetric.isTopologicalAnosov`.
- `Dynamics.IsTopologicalAnosov.admitsHyperbolicMetric`,
  `Dynamics.isTopologicalAnosov_iff_admitsHyperbolicMetric`,
  `Dynamics.IsTwoSidedExpansive.admitsHyperbolicMetric_iff_hasTwoSidedShadowing`,
  `Dynamics.isTopologicalAnosov_admitsHyperbolicMetric_tfae`,
  `Dynamics.admitsHyperbolicMetric_pow_iff_of_compactSpace`.
- `Dynamics.admitsHyperbolicMetric_twoSidedShift`, `Dynamics.not_admitsHyperbolicMetric_refl`,
  `Dynamics.not_admitsHyperbolicMetric_of_chartedSpace_one`, and `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Dynamics

/-! ### Homeomorph iterate helpers -/

section HomeomorphHelpers
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma hm_zpow_add (f : X ≃ₜ X) (m n : ℤ) (x : X) :
    (f ^ (m + n)) x = (f ^ m) ((f ^ n) x) := by rw [zpow_add, Homeomorph.mul_apply]

private lemma hm_symm_zpow (f : X ≃ₜ X) (n : ℤ) (x : X) :
    (f.symm ^ n) x = (f ^ (-n)) x := by rw [show f.symm = f⁻¹ from rfl, inv_zpow, ← zpow_neg]

private lemma hm_semiconj_symm_map {e : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y}
    (hconj : Function.Semiconj e f g) : Function.Semiconj e.symm g f := fun y ↦
  e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

private lemma hm_semiconj_inv {e : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y}
    (hconj : Function.Semiconj e f g) : Function.Semiconj e f.symm g.symm := fun x ↦
  g.injective (by rw [g.apply_symm_apply, ← hconj, f.apply_symm_apply])

private lemma hm_semiconj_zpow {e : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y}
    (hconj : Function.Semiconj e f g) (n : ℤ) : Function.Semiconj e ⇑(f ^ n) ⇑(g ^ n) := fun x ↦ by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm (k : ℤ) 1, hm_zpow_add, hm_zpow_add, zpow_one, zpow_one, hconj, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)), hm_zpow_add, hm_zpow_add, zpow_neg_one, zpow_neg_one]
    exact (hm_semiconj_inv hconj _).trans (congrArg g.symm ih)

end HomeomorphHelpers

/-! ### Hyperbolic metric definitions and basic API -/

section HyperbolicMetricDefs

/-- A metric space homeomorphism $f : M \simeq_t M$ has a hyperbolic metric if there exist
$\lambda \in (0, 1)$, $\varepsilon > 0$, and $\delta > 0$ such that $f$ contracts distances on
$\varepsilon$-local stable plaques by $\lambda$, $f^{-1}$ contracts distances on
$\varepsilon$-local unstable plaques by $\lambda$, and every pair with $\mathrm{dist}(x,y) < \delta$
has a unique point in $W^s_\varepsilon(x) \cap W^u_\varepsilon(y)$. -/
def IsHyperbolicMetric {M : Type*} [MetricSpace M] (f : M ≃ₜ M) : Prop :=
  ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > 0, ∃ δ > 0,
    (∀ x y : M, y ∈ localStableSet f ε x → dist (f x) (f y) ≤ lam * dist x y) ∧
    (∀ x y : M, y ∈ localUnstableSet f ε x → dist (f.symm x) (f.symm y) ≤ lam * dist x y) ∧
    (∀ x y : M, dist x y < δ → ∃! z : M, z ∈ localStableSet f ε x ∩ localUnstableSet f ε y)

/-- Definitional unfolding of `Dynamics.IsHyperbolicMetric`. -/
lemma isHyperbolicMetric_def {M : Type*} [MetricSpace M] (f : M ≃ₜ M) :
    IsHyperbolicMetric f =
      (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > 0, ∃ δ > 0,
        (∀ x y : M, y ∈ localStableSet f ε x → dist (f x) (f y) ≤ lam * dist x y) ∧
        (∀ x y : M, y ∈ localUnstableSet f ε x → dist (f.symm x) (f.symm y) ≤ lam * dist x y) ∧
        (∀ x y : M, dist x y < δ →
          ∃! z : M, z ∈ localStableSet f ε x ∩ localUnstableSet f ε y)) := rfl

/-- Characterization of `Dynamics.IsHyperbolicMetric` by exponential contraction on local plaques
and unique local bracket intersections. -/
@[simp, grind =]
lemma isHyperbolicMetric_iff {M : Type*} [MetricSpace M] {f : M ≃ₜ M} :
    IsHyperbolicMetric f ↔
      ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > 0, ∃ δ > 0,
        (∀ x y : M, y ∈ localStableSet f ε x → dist (f x) (f y) ≤ lam * dist x y) ∧
        (∀ x y : M, y ∈ localUnstableSet f ε x → dist (f.symm x) (f.symm y) ≤ lam * dist x y) ∧
        (∀ x y : M, dist x y < δ →
          ∃! z : M, z ∈ localStableSet f ε x ∩ localUnstableSet f ε y) := Iff.rfl

/-- A homeomorphism $f : M \simeq_t M$ admits a hyperbolic metric if there is a compatible metric
`m : MetricSpace M` (inducing the topology on `M`) for which `Dynamics.IsHyperbolicMetric f`
holds. -/
def AdmitsHyperbolicMetric {M : Type*} [tM : TopologicalSpace M] (f : M ≃ₜ M) : Prop :=
  ∃ m : MetricSpace M, ∃ hm : m.toUniformSpace.toTopologicalSpace = tM,
    @IsHyperbolicMetric M (m.replaceTopology hm.symm) f

/-- Definitional unfolding of `Dynamics.AdmitsHyperbolicMetric`. -/
lemma admitsHyperbolicMetric_def {M : Type*} [tM : TopologicalSpace M] (f : M ≃ₜ M) :
    AdmitsHyperbolicMetric f =
      (∃ m : MetricSpace M, ∃ hm : m.toUniformSpace.toTopologicalSpace = tM,
        @IsHyperbolicMetric M (m.replaceTopology hm.symm) f) := rfl

/-- Characterization of `Dynamics.AdmitsHyperbolicMetric` by the existence of a topology-compatible
hyperbolic metric for `f`. -/
@[simp, grind =]
lemma admitsHyperbolicMetric_iff {M : Type*} [tM : TopologicalSpace M] {f : M ≃ₜ M} :
    AdmitsHyperbolicMetric f ↔
      ∃ m : MetricSpace M, ∃ hm : m.toUniformSpace.toTopologicalSpace = tM,
        @IsHyperbolicMetric M (m.replaceTopology hm.symm) f := Iff.rfl

/-- The inverse of a homeomorphism with a hyperbolic metric also has a hyperbolic metric. -/
theorem IsHyperbolicMetric.symm {M : Type*} [MetricSpace M] {f : M ≃ₜ M}
    (hf : IsHyperbolicMetric f) : IsHyperbolicMetric f.symm := by
  obtain ⟨lam, hlam, ε, hε, δ, hδ, hcs, hcu, hbr⟩ := hf
  refine ⟨lam, hlam, ε, hε, δ, hδ,
    fun x y hy ↦ hcu x y (by rwa [localUnstableSet_eq_localStableSet_symm]),
    fun x y hy ↦ by
      rw [localUnstableSet_eq_localStableSet_symm, Homeomorph.symm_symm] at hy
      exact hcs x y hy, fun x y hxy ↦ ?_⟩
  rw [localUnstableSet_eq_localStableSet_symm f.symm ε y, Homeomorph.symm_symm,
    ← localUnstableSet_eq_localStableSet_symm f ε x, Set.inter_comm]
  exact hbr y x (dist_comm x y ▸ hxy)

/-- Inversion symmetry of `Dynamics.IsHyperbolicMetric`. -/
theorem isHyperbolicMetric_symm_iff {M : Type*} [MetricSpace M] {f : M ≃ₜ M} :
    IsHyperbolicMetric f.symm ↔ IsHyperbolicMetric f := ⟨fun h ↦ h.symm, IsHyperbolicMetric.symm⟩

/-- A homeomorphism with a hyperbolic metric admits a hyperbolic metric on the underlying space. -/
theorem IsHyperbolicMetric.admitsHyperbolicMetric {M : Type*} [m : MetricSpace M] {f : M ≃ₜ M}
    (hf : IsHyperbolicMetric f) : AdmitsHyperbolicMetric f := ⟨m, rfl, hf⟩

/-- The inverse of a homeomorphism admitting a hyperbolic metric also admits a hyperbolic metric. -/
theorem AdmitsHyperbolicMetric.symm {M : Type*} [TopologicalSpace M] {f : M ≃ₜ M}
    (hf : AdmitsHyperbolicMetric f) : AdmitsHyperbolicMetric f.symm :=
  let ⟨m, hm, hM⟩ := hf; ⟨m, hm, @IsHyperbolicMetric.symm M (m.replaceTopology hm.symm) f hM⟩

/-- Inversion symmetry of `Dynamics.AdmitsHyperbolicMetric`. -/
theorem admitsHyperbolicMetric_symm_iff {M : Type*} [TopologicalSpace M] {f : M ≃ₜ M} :
    AdmitsHyperbolicMetric f.symm ↔ AdmitsHyperbolicMetric f :=
  ⟨fun h ↦ h.symm, AdmitsHyperbolicMetric.symm⟩

/-- Admitting a hyperbolic metric transports along any topological conjugacy. -/
theorem AdmitsHyperbolicMetric.of_homeomorph {M N : Type*}
    [tM : TopologicalSpace M] [tN : TopologicalSpace N]
    {f : M ≃ₜ M} {g : N ≃ₜ N} (hf : AdmitsHyperbolicMetric f)
    {e : M ≃ₜ N} (hconj : Function.Semiconj e f g) : AdmitsHyperbolicMetric g := by
  obtain ⟨m, hm, lam, hlam, ε, hε, δ, hδ, hcs, hcu, hbr⟩ := hf
  let m₁ : MetricSpace M := m.replaceTopology hm.symm
  let mInd : MetricSpace N := @MetricSpace.induced N M e.symm e.symm.injective m₁
  have hmInd : mInd.toUniformSpace.toTopologicalSpace = tN := e.symm.isInducing.eq_induced.symm
  let m₂ := mInd.replaceTopology hmInd.symm; have hcsym := hm_semiconj_symm_map hconj
  have hdist : ∀ (k : ℤ) (x y : N), @dist N m₂.toPseudoMetricSpace.toDist ((g ^ k) x) ((g ^ k) y) =
      @dist M m₁.toPseudoMetricSpace.toDist ((f ^ k) (e.symm x)) ((f ^ k) (e.symm y)) := fun k x y ↦
    by change @dist M m₁.toPseudoMetricSpace.toDist _ _ = _
       rw [hm_semiconj_zpow hcsym k x, hm_semiconj_zpow hcsym k y]
  have hst : ∀ x y : N, y ∈ @localStableSet N m₂.toPseudoMetricSpace g ε x ↔
      e.symm y ∈ @localStableSet M m₁.toPseudoMetricSpace f ε (e.symm x) := fun _ _ ↦
    forall_congr' fun n ↦ by simp only [hdist (n : ℤ)]
  have hun : ∀ x y : N, y ∈ @localUnstableSet N m₂.toPseudoMetricSpace g ε x ↔
      e.symm y ∈ @localUnstableSet M m₁.toPseudoMetricSpace f ε (e.symm x) := fun _ _ ↦
    forall_congr' fun n ↦ by simp only [hdist (-(n : ℤ))]
  refine ⟨mInd, hmInd, lam, hlam, ε, hε, δ, hδ, fun x y hy ↦ ?_, fun x y hy ↦ ?_, fun x y hxy ↦ ?_⟩
  · change @dist M m₁.toPseudoMetricSpace.toDist (e.symm (g x)) (e.symm (g y)) ≤ _
    rw [hcsym x, hcsym y]; exact hcs _ _ ((hst x y).mp hy)
  · change @dist M m₁.toPseudoMetricSpace.toDist (e.symm (g.symm x)) (e.symm (g.symm y)) ≤ _
    rw [hm_semiconj_inv hcsym x, hm_semiconj_inv hcsym y]; exact hcu _ _ ((hun x y).mp hy)
  · obtain ⟨z, hz, huniq⟩ := hbr (e.symm x) (e.symm y) hxy
    exact ⟨e z, ⟨(hst x (e z)).mpr (by simpa using hz.1), (hun y (e z)).mpr (by simpa using hz.2)⟩,
      fun w hw ↦ e.symm.injective (by
        rw [e.symm_apply_apply]; exact huniq (e.symm w) ⟨(hst x w).mp hw.1, (hun y w).mp hw.2⟩)⟩

/-- Topological conjugacy invariance of `Dynamics.AdmitsHyperbolicMetric`. -/
theorem admitsHyperbolicMetric_iff_of_homeomorph {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    {e : M ≃ₜ N} {f : M ≃ₜ M} {g : N ≃ₜ N} (hconj : Function.Semiconj e f g) :
    AdmitsHyperbolicMetric f ↔ AdmitsHyperbolicMetric g :=
  ⟨fun hf ↦ hf.of_homeomorph hconj, fun hg ↦ hg.of_homeomorph (hm_semiconj_symm_map hconj)⟩

end HyperbolicMetricDefs

/-! ### Unconditional direction: hyperbolic metric implies expansivity and topological Anosov -/

section HyperbolicToAnosov

private lemma dist_zpow_le_pow_mul_of_stable_contraction {M : Type*} [MetricSpace M]
    {f : M ≃ₜ M} {lam ε : ℝ} (hlam0 : 0 ≤ lam)
    (hcs : ∀ x y : M, y ∈ localStableSet f ε x → dist (f x) (f y) ≤ lam * dist x y)
    {x y : M} (hy : y ∈ localStableSet f ε x) (n : ℕ) :
    dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ lam ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ z : M, (f ^ ((n + 1 : ℕ) : ℤ)) z = f ((f ^ (n : ℤ)) z) := fun z ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_comm, hm_zpow_add, zpow_one]
    rw [hstep x, hstep y, pow_succ', mul_assoc]
    refine (hcs _ _ fun j ↦ ?_).trans (mul_le_mul_of_nonneg_left ih hlam0)
    rw [← hm_zpow_add, ← hm_zpow_add, ← Nat.cast_add]; exact hy (j + n)

private lemma isTwoSidedExpansiveWith_of_stable_contraction {M : Type*} [MetricSpace M]
    {f : M ≃ₜ M} {lam ε : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hcs : ∀ x y : M, y ∈ localStableSet f ε x → dist (f x) (f y) ≤ lam * dist x y) :
    IsTwoSidedExpansiveWith ε f := by
  refine ⟨hε, fun x y hall ↦ eq_of_dist_eq_zero (le_antisymm (ge_of_tendsto
    (by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const ε)
    (Filter.Eventually.of_forall fun k ↦ ?_)) dist_nonneg)⟩
  have hc := dist_zpow_le_pow_mul_of_stable_contraction hlam.1.le hcs
    (x := (f ^ (-(k : ℤ))) x) (y := (f ^ (-(k : ℤ))) y) (fun j ↦ by
      rw [← hm_zpow_add, ← hm_zpow_add]; exact hall _) k
  rw [← hm_zpow_add, ← hm_zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply,
    Homeomorph.one_apply] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (hall (-(k : ℤ))) (pow_nonneg hlam.1.le k))

/-- Every homeomorphism with a hyperbolic metric is unconditionally two-sided expansive. -/
theorem IsHyperbolicMetric.isTwoSidedExpansive {M : Type*} [MetricSpace M] {f : M ≃ₜ M}
    (hf : IsHyperbolicMetric f) : IsTwoSidedExpansive f :=
  let ⟨_, hlam, ε, hε, _, _, hcs, _, _⟩ := hf
  ⟨ε, isTwoSidedExpansiveWith_of_stable_contraction hlam hε hcs⟩

/-- On a compact metric space, a homeomorphism with a hyperbolic metric has canonical
coordinates. -/
theorem IsHyperbolicMetric.hasCanonicalCoordinates_of_compactSpace {M : Type*} [MetricSpace M]
    [CompactSpace M] {f : M ≃ₜ M} (hf : IsHyperbolicMetric f) : HasCanonicalCoordinates f := by
  obtain ⟨lam, hlam, ε, hε, δ, hδ, hcs, hcu, hbr⟩ := hf
  have hexp := isTwoSidedExpansiveWith_of_stable_contraction hlam hε hcs
  intro η hη
  have hsmall : ∃ δ' > 0, δ' < δ ∧ ∀ x y z : M, dist x y < δ' →
      z ∈ localStableSet f ε x ∩ localUnstableSet f ε y → dist x z ≤ η ∧ dist y z ≤ η := by
    by_contra! hcontra
    choose xSeq ySeq zSeq hxy hmem hbad using fun k : ℕ ↦
      hcontra (min (δ / 2) (1 / ((k : ℝ) + 1))) (lt_min (half_pos hδ) (by positivity))
        ((min_le_left _ _).trans_lt (half_lt_self hδ))
    obtain ⟨⟨x₀, y₀, z₀⟩, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq
      (x := fun k : ℕ ↦ (xSeq k, ySeq k, zSeq k)) (fun _ ↦ Set.mem_univ _)
    have hx := continuous_fst.continuousAt.tendsto.comp hφ_tend
    have hy := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
    have hz := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
    have hxy0 : x₀ = y₀ := eq_of_dist_eq_zero (le_antisymm (le_of_tendsto_of_tendsto (hx.dist hy)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop :
        Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0))
      (Filter.Eventually.of_forall fun n ↦ ((hxy (φ n)).trans_le (min_le_right _ _)).le))
      dist_nonneg)
    have hxz0 : x₀ = z₀ := hexp.2 fun m ↦ by
      cases m with
      | ofNat k =>
        exact le_of_tendsto (((f ^ (k : ℤ)).continuous.continuousAt.tendsto.comp hx).dist
          ((f ^ (k : ℤ)).continuous.continuousAt.tendsto.comp hz))
          (Filter.Eventually.of_forall fun n ↦ (hmem (φ n)).1 k)
      | negSucc k =>
        rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl, hxy0]
        exact le_of_tendsto
          (((f ^ (-((k + 1 : ℕ) : ℤ))).continuous.continuousAt.tendsto.comp hy).dist
            ((f ^ (-((k + 1 : ℕ) : ℤ))).continuous.continuousAt.tendsto.comp hz))
          (Filter.Eventually.of_forall fun n ↦ (hmem (φ n)).2 (k + 1))
    obtain ⟨n, hnx, hny⟩ := (((hx.dist hz).eventually (by
        simp only [Function.comp_apply, hxz0, dist_self]; exact gt_mem_nhds hη)).and
      ((hy.dist hz).eventually (by
        simp only [Function.comp_apply, ← hxy0, hxz0, dist_self]; exact gt_mem_nhds hη))).exists
    dsimp only [Function.comp_apply] at hnx hny; linarith [hbad (φ n) hnx.le]
  obtain ⟨δ', hδ'_pos, hδ'_lt, hbound⟩ := hsmall
  refine ⟨δ', hδ'_pos, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz, -⟩ := hbr x y (hxy.trans hδ'_lt)
  obtain ⟨hxz, hyz⟩ := hbound x y z hxy hz
  have hpow : ∀ {r : ℝ} (n : ℕ), r ≤ η → lam ^ n * r ≤ η := fun n hr ↦
    (mul_le_mul_of_nonneg_left hr (pow_nonneg hlam.1.le n)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ hlam.1.le hlam.2.le) hη.le).trans_eq (one_mul η))
  refine ⟨z, fun n ↦ (dist_zpow_le_pow_mul_of_stable_contraction hlam.1.le hcs hz.1 n).trans
    (hpow n hxz), fun n ↦ ?_⟩
  have hc := dist_zpow_le_pow_mul_of_stable_contraction hlam.1.le
    (fun u v hv ↦ hcu u v (by rwa [localUnstableSet_eq_localStableSet_symm]))
    (by rw [← localUnstableSet_eq_localStableSet_symm]; exact hz.2) n
  rw [hm_symm_zpow, hm_symm_zpow] at hc; exact hc.trans (hpow n hyz)

/-- On a compact metric space, a homeomorphism with a hyperbolic metric is topological Anosov. -/
theorem IsHyperbolicMetric.isTopologicalAnosov_of_compactSpace {M : Type*} [MetricSpace M]
    [CompactSpace M] {f : M ≃ₜ M} (hf : IsHyperbolicMetric f) : IsTopologicalAnosov f :=
  isTopologicalAnosov_iff_hasCanonicalCoordinates.mpr
    ⟨hf.isTwoSidedExpansive, hf.hasCanonicalCoordinates_of_compactSpace⟩

/-- On a compact metric space, admitting a hyperbolic metric implies topological Anosov. -/
theorem AdmitsHyperbolicMetric.isTopologicalAnosov {M : Type*} [m₀ : MetricSpace M]
    [hcomp : CompactSpace M] {f : M ≃ₜ M} (hf : AdmitsHyperbolicMetric f) :
    IsTopologicalAnosov f :=
  let ⟨m, hm, hM⟩ := hf
  let m' : MetricSpace M := @MetricSpace.replaceTopology M
    m₀.toUniformSpace.toTopologicalSpace m hm.symm
  (@isTopologicalAnosov_iff_of_homeomorph_compactSpace M M m' hcomp m₀ hcomp
    (@Homeomorph.refl M m₀.toUniformSpace.toTopologicalSpace) f f (fun _ ↦ rfl)).mp
    (@IsHyperbolicMetric.isTopologicalAnosov_of_compactSpace M m' hcomp f hM)

end HyperbolicToAnosov

/-! ### Frink metrization lemma (1937) -/

section FrinkMetrization
variable {M : Type*}

private noncomputable def frinkRho (U : ℕ → M → M → Prop) (x y : M) : ℝ := by
  classical exact if h : ∀ n, U n x y then 0 else (2 : ℝ)⁻¹ ^ (Nat.find (not_forall.mp h) - 1)

private lemma frinkRho_nonneg (U : ℕ → M → M → Prop) (x y : M) : 0 ≤ frinkRho U x y := by
  classical dsimp only [frinkRho]; split_ifs <;> positivity

private lemma frinkRho_self {U : ℕ → M → M → Prop} (hrefl : ∀ n x, U n x x) (x : M) :
    frinkRho U x x = 0 := by classical exact dite_eq_left fun n ↦ hrefl n x

private lemma frinkRho_comm {U : ℕ → M → M → Prop} (hsym : ∀ n x y, U n x y → U n y x) (x y : M) :
    frinkRho U x y = frinkRho U y x := by
  classical
  have heq : (∀ n, U n x y) ↔ (∀ n, U n y x) :=
    ⟨fun h n ↦ hsym n _ _ (h n), fun h n ↦ hsym n _ _ (h n)⟩
  dsimp only [frinkRho]; by_cases h : ∀ n, U n x y
  · rw [dite_eq_left h, dite_eq_left (heq.mp h)]
  · rw [dite_eq_right h, dite_eq_right fun hy ↦ h (heq.mpr hy)]
    congr 2; exact Nat.find_congr' (not_congr ⟨hsym _ x y, hsym _ y x⟩)

private lemma frinkRho_le_pow_iff {U : ℕ → M → M → Prop} (h0 : ∀ x y, U 0 x y)
    (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y) {x y : M} {n : ℕ} :
    frinkRho U x y ≤ (2 : ℝ)⁻¹ ^ n ↔ U n x y := by
  classical
  dsimp only [frinkRho]; by_cases h : ∀ m, U m x y
  · rw [dite_eq_left h]; exact ⟨fun _ ↦ h n, fun _ ↦ by positivity⟩
  · rw [dite_eq_right h,
      pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)]
    have hk_not : ¬ U (Nat.find (not_forall.mp h)) x y := Nat.find_spec (not_forall.mp h)
    have hk_pos : 0 < Nat.find (not_forall.mp h) :=
      Nat.pos_of_ne_zero fun hk0 ↦ hk_not (hk0 ▸ h0 x y)
    exact ⟨fun _ ↦ not_not.mp (Nat.find_min (not_forall.mp h) (by omega)), fun hu ↦ by
      by_contra!; exact hk_not (hanti (by omega) x y hu)⟩

private lemma frinkRho_lt_pow_imp {U : ℕ → M → M → Prop} (h0 : ∀ x y, U 0 x y)
    (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y) {x y : M} {n : ℕ}
    (hlt : frinkRho U x y < (2 : ℝ)⁻¹ ^ n) : U (n + 1) x y := by
  classical
  refine (frinkRho_le_pow_iff h0 hanti).mp ?_
  dsimp only [frinkRho] at hlt ⊢; split_ifs with h
  · positivity
  · rw [dite_eq_right h] at hlt
    have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)).mp hlt
    exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)).mpr
      (by omega)

private lemma frinkRho_eq_zero_iff (U : ℕ → M → M → Prop) (x y : M) :
    frinkRho U x y = 0 ↔ ∀ n, U n x y := by
  classical
  dsimp only [frinkRho]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by positivity), fun hall ↦ absurd hall h⟩

private lemma frinkRho_three_step {U : ℕ → M → M → Prop} (h0 : ∀ x y, U 0 x y)
    (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y)
    (hcomp : ∀ n x a b y, U (n + 1) x a → U (n + 1) a b → U (n + 1) b y → U n x y)
    {x a b y : M} {r : ℝ} (h1 : frinkRho U x a ≤ r) (h2 : frinkRho U a b ≤ r)
    (h3 : frinkRho U b y ≤ r) : frinkRho U x y ≤ 2 * r := by
  classical
  by_cases h : ∀ n, U n x y
  · rw [(frinkRho_eq_zero_iff U x y).mpr h]; linarith [frinkRho_nonneg U x a]
  · set k := Nat.find (not_forall.mp h)
    have hk_not : ¬ U k x y := Nat.find_spec (not_forall.mp h)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hk_not (hk0 ▸ h0 x y)
    have hr : (2 : ℝ)⁻¹ ^ k ≤ r := by
      by_contra! hlt
      exact hk_not (hcomp k x a b y (frinkRho_lt_pow_imp h0 hanti (h1.trans_lt hlt))
        (frinkRho_lt_pow_imp h0 hanti (h2.trans_lt hlt))
        (frinkRho_lt_pow_imp h0 hanti (h3.trans_lt hlt)))
    have hpow : (2 : ℝ)⁻¹ ^ (k - 1) = 2 * (2 : ℝ)⁻¹ ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      ring
    rw [show frinkRho U x y = (2 : ℝ)⁻¹ ^ (k - 1) from dite_eq_right h, hpow]; linarith

private lemma frinkRho_chain_le {U : ℕ → M → M → Prop} (h0 : ∀ x y, U 0 x y)
    (hrefl : ∀ n x, U n x x) (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y)
    (hcomp : ∀ n x a b y, U (n + 1) x a → U (n + 1) a b → U (n + 1) b y → U n x y)
    (m : ℕ) (c : ℕ → M) :
    frinkRho U (c 0) (c m) ≤ 2 * ∑ i ∈ Finset.range m, frinkRho U (c i) (c (i + 1)) := by
  induction m using Nat.strong_induction_on generalizing c with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [frinkRho_self hrefl]
    · set P : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range j, frinkRho U (c i) (c (i + 1))
      classical
      let A := (Finset.range m).filter fun j ↦ P j ≤ P m / 2
      have hS_nn : 0 ≤ P m := Finset.sum_nonneg fun i _ ↦ frinkRho_nonneg U _ _
      have h0A : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos,
        by simp only [P, Finset.range_zero, Finset.sum_empty]; linarith⟩
      set k := A.max' ⟨0, h0A⟩
      have hk_lt : k < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem A _)).1
      have hPk_le : P k ≤ P m / 2 := (Finset.mem_filter.mp (Finset.max'_mem A ⟨0, h0A⟩)).2
      have h1 : frinkRho U (c 0) (c k) ≤ P m := by linarith [ih k hk_lt c]
      have h2 : frinkRho U (c k) (c (k + 1)) ≤ P m := Finset.single_le_sum
        (f := fun i ↦ frinkRho U (c i) (c (i + 1))) (fun i _ ↦ frinkRho_nonneg U _ _)
        (Finset.mem_range.mpr hk_lt)
      have h3 : frinkRho U (c (k + 1)) (c m) ≤ P m := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with hk1_eq | hk1_lt
        · rw [show k + 1 = m from hk1_eq, frinkRho_self hrefl]; exact hS_nn
        · have hPk1_gt : P m / 2 < P (k + 1) := by
            by_contra! hle
            exact not_lt_of_ge (Finset.le_max' A (k + 1) (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hk1_lt, hle⟩)) (Nat.lt_succ_self k)
          have hih := ih (m - (k + 1)) (by omega) (fun j ↦ c (k + 1 + j))
          have hsp : P m = P (k + 1) + ∑ j ∈ Finset.range (m - (k + 1)),
              frinkRho U (c (k + 1 + j)) (c (k + 1 + (j + 1))) := by
            simpa only [Nat.add_sub_cancel' hk1_lt.le, Nat.add_assoc] using
              Finset.sum_range_add (fun i ↦ frinkRho U (c i) (c (i + 1))) (k + 1) (m - (k + 1))
          rw [Nat.add_zero, Nat.add_sub_cancel' hk1_lt.le] at hih; linarith
      exact frinkRho_three_step h0 hanti hcomp h1 h2 h3

private noncomputable def frinkDist (U : ℕ → M → M → Prop) (x y : M) : ℝ :=
  sInf {s : ℝ | ∃ (m : ℕ) (c : ℕ → M),
    c 0 = x ∧ c m = y ∧ s = ∑ i ∈ Finset.range m, frinkRho U (c i) (c (i + 1))}

private lemma frinkDist_spec {U : ℕ → M → M → Prop} (h0 : ∀ x y, U 0 x y)
    (hrefl : ∀ n x, U n x x) (hsym : ∀ n x y, U n x y → U n y x)
    (hanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, U n x y → U m x y)
    (hcomp : ∀ n x a b y, U (n + 1) x a → U (n + 1) a b → U (n + 1) b y → U n x y) :
    (∀ x y, (1 / 2 : ℝ) * frinkRho U x y ≤ frinkDist U x y ∧ frinkDist U x y ≤ frinkRho U x y) ∧
    (∀ x y, frinkDist U x y = frinkDist U y x) ∧
    (∀ x y z, frinkDist U x z ≤ frinkDist U x y + frinkDist U y z) := by
  let S (u v : M) : Set ℝ := {s | ∃ (m : ℕ) (c : ℕ → M),
    c 0 = u ∧ c m = v ∧ s = ∑ i ∈ Finset.range m, frinkRho U (c i) (c (i + 1))}
  have hmem : ∀ u v : M, frinkRho U u v ∈ S u v := fun u v ↦
    ⟨1, fun i ↦ if i = 0 then u else v, rfl, rfl, by simp⟩
  have hbdd : ∀ u v : M, BddBelow (S u v) := fun u v ↦ ⟨(1 / 2 : ℝ) * frinkRho U u v,
    by rintro s ⟨m, c, rfl, rfl, rfl⟩; linarith [frinkRho_chain_le h0 hrefl hanti hcomp m c]⟩
  refine ⟨fun x y ↦ ⟨le_csInf ⟨_, hmem x y⟩ fun s ⟨m, c, hcx, hcy, hs⟩ ↦ by
      subst hcx; subst hcy; subst hs; linarith [frinkRho_chain_le h0 hrefl hanti hcomp m c],
    csInf_le (hbdd x y) (hmem x y)⟩, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · have hsub : ∀ u v : M, S u v ⊆ S v u := by
      rintro u v s ⟨m, c, h0c, hm, rfl⟩
      refine ⟨m, fun j ↦ c (m - j), by simpa using hm, by simpa using h0c, ?_⟩
      rw [← Finset.sum_range_reflect (fun i ↦ frinkRho U (c i) (c (i + 1))) m]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi
        rw [frinkRho_comm hsym, show m - 1 - i + 1 = m - i by omega,
          show m - 1 - i = m - (i + 1) by omega]
    exact congrArg sInf (Set.Subset.antisymm (hsub x y) (hsub y x))
  · have hadd : ∀ s₁ ∈ S x y, ∀ s₂ ∈ S y z, frinkDist U x z ≤ s₁ + s₂ := by
      rintro s₁ ⟨m₁, c₁, hc₁0, hc₁m, rfl⟩ s₂ ⟨m₂, c₂, hc₂0, hc₂m, rfl⟩
      refine csInf_le (hbdd x z) ⟨m₁ + m₂, fun j ↦ if j ≤ m₁ then c₁ j else c₂ (j - m₁),
        by simp [hc₁0], by dsimp only; split_ifs with h
                           · obtain rfl : m₂ = 0 := (by omega); simpa [hc₁m, ← hc₂0] using hc₂m
                           · simpa [Nat.add_sub_cancel_left] using hc₂m, ?_⟩
      rw [Finset.sum_range_add]; congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by
          have := Finset.mem_range.mp hi
          dsimp only; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only
        rw [ite_eq_right (by omega : ¬ (m₁ + j + 1 ≤ m₁)), show m₁ + j + 1 - m₁ = j + 1 by omega]
        split_ifs with h1
        · obtain rfl : j = 0 := (by omega); simp [hc₁m, hc₂0]
        · rw [Nat.add_sub_cancel_left]
    have h1 : ∀ s₁ ∈ S x y, frinkDist U x z - s₁ ≤ frinkDist U y z := fun s₁ hs₁ ↦
      le_csInf ⟨_, hmem y z⟩ fun s₂ hs₂ ↦ by linarith [hadd s₁ hs₁ s₂ hs₂]
    have h2 : frinkDist U x z - frinkDist U y z ≤ frinkDist U x y :=
      le_csInf ⟨_, hmem x y⟩ fun s₁ hs₁ ↦ by linarith [h1 s₁ hs₁]
    linarith

end FrinkMetrization

/-! ### Fathi's adapted metric (1989) and Reddy–Fathi theorem -/

section FathiAdaptedMetric

private lemma seq_contract_of_fathi_expansion {lam C : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {d : ℕ → ℝ} (hd_nn : ∀ n, 0 ≤ d n) (hd_le : ∀ n, d n ≤ C)
    (hexp : ∀ n : ℕ, 1 ≤ n → lam⁻¹ * d n ≤ max (d (n + 1)) (d (n - 1))) : d 1 ≤ lam * d 0 := by
  by_contra! hgt
  have hd1_pos : 0 < d 1 := by linarith [mul_nonneg hlam.1.le (hd_nn 0)]
  have hstep : ∀ n : ℕ, d n < lam⁻¹ * d (n + 1) ∧ d 1 ≤ lam ^ n * d (n + 1) := fun n ↦ by
    induction n with
    | zero =>
      exact ⟨by simpa [inv_mul_cancel_left₀ hlam.1.ne'] using
        mul_lt_mul_of_pos_left hgt (inv_pos.mpr hlam.1), by simp⟩
    | succ n ih =>
      have hd_pos : 0 < d (n + 1) := by
        by_contra! hle
        linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hlam.1.le n) hle, ih.2]
      have hge : lam⁻¹ * d (n + 1) ≤ d (n + 2) :=
        (le_max_iff.mp (by simpa using hexp (n + 1) (Nat.succ_pos n))).elim id
          fun h ↦ by linarith [ih.1]
      have hle_mul : d (n + 1) ≤ lam * d (n + 2) := by
        simpa [mul_inv_cancel_left₀ hlam.1.ne'] using mul_le_mul_of_nonneg_left hge hlam.1.le
      exact ⟨hle_mul.trans_lt (mul_lt_mul_of_pos_right (hlam.2.trans ((one_lt_inv₀ hlam.1).mpr
          hlam.2)) (lt_of_lt_of_le (mul_pos (inv_pos.mpr hlam.1) hd_pos) hge)), by
        simpa [← mul_assoc, ← pow_succ] using
          ih.2.trans (mul_le_mul_of_nonneg_left hle_mul (pow_nonneg hlam.1.le n))⟩
  linarith [ge_of_tendsto (by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const C)
    (Filter.Eventually.of_forall fun n ↦
      (hstep n).2.trans (mul_le_mul_of_nonneg_left (hd_le (n + 1)) (pow_nonneg hlam.1.le n)))]

private lemma exists_dist_lt_zpow_Icc {M : Type*} [MetricSpace M] [CompactSpace M]
    (f : M ≃ₜ M) (R : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ u v : M, dist u v < δ →
      ∀ k : ℤ, |k| ≤ (R : ℤ) → dist ((f ^ k) u) ((f ^ k) v) ≤ α := by
  have hV : {q : M × M | dist q.1 q.2 ≤ α} ∈ uniformity M :=
    Metric.mem_uniformity_dist.mpr ⟨α, hα, fun {_ _} h ↦ h.le⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_uniformity_dist.mp ((Filter.biInter_finset_mem
    (Finset.Icc (-(R : ℤ)) (R : ℤ))).mpr fun k _ ↦
      (CompactSpace.uniformContinuous_of_continuous (f ^ k).continuous) hV)
  exact ⟨δ, hδ_pos, fun u v huv k hk ↦ by
    have hmem := hδ_sub huv
    simp only [Set.mem_iInter, Finset.mem_Icc, Set.mem_preimage, Set.mem_ofPred_eq] at hmem
    exact hmem k (abs_le.mp hk)⟩

private def fathiEntourage {M : Type*} [MetricSpace M] (f : M ≃ₜ M) (N : ℕ) (ε₀ : ℝ) :
    ℕ → M → M → Prop
  | 0, _, _ => True
  | n + 1, x, y => ∀ k : ℤ, |k| ≤ (((n + 1) * N : ℕ) : ℤ) → dist ((f ^ k) x) ((f ^ k) y) ≤ ε₀

private lemma fathiEntourage_axioms {M : Type*} [MetricSpace M] {f : M ≃ₜ M} {N : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hN_sep : ∀ x y : M,
      (∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f ^ k) x) ((f ^ k) y) ≤ ε₀) → dist x y < ε₀ / 3) :
    (∀ x y, fathiEntourage f N ε₀ 0 x y) ∧ (∀ n x, fathiEntourage f N ε₀ n x x) ∧
    (∀ n x y, fathiEntourage f N ε₀ n x y → fathiEntourage f N ε₀ n y x) ∧
    (∀ ⦃m n⦄, m ≤ n → ∀ x y, fathiEntourage f N ε₀ n x y → fathiEntourage f N ε₀ m x y) ∧
    (∀ n x a b y, fathiEntourage f N ε₀ (n + 1) x a → fathiEntourage f N ε₀ (n + 1) a b →
      fathiEntourage f N ε₀ (n + 1) b y → fathiEntourage f N ε₀ n x y) := by
  refine ⟨fun _ _ ↦ trivial,
    fun n x ↦ by cases n with | zero => trivial | succ _ => exact fun _ _ ↦ by simpa using hε₀.le,
    fun n x y h ↦ by cases n with
      | zero => trivial | succ _ => exact fun k hk ↦ dist_comm ((f ^ k) x) ((f ^ k) y) ▸ h k hk,
    fun m n hmn x y h ↦ by
      cases m with | zero => trivial | succ m => cases n with | zero => omega | succ n =>
        exact fun k hk ↦ h k (hk.trans (by exact_mod_cast Nat.mul_le_mul_right N hmn)), ?_⟩
  rintro (_ | m) x a b y h1 h2 h3; · trivial
  intro k hk
  have hseg : ∀ u v : M, fathiEntourage f N ε₀ (m + 2) u v →
      dist ((f ^ k) u) ((f ^ k) v) < ε₀ / 3 := fun u v huv ↦ hN_sep _ _ fun j hj ↦ by
    rw [← hm_zpow_add, ← hm_zpow_add]
    have : (((m + 2) * N : ℕ) : ℤ) = (N : ℤ) + (((m + 1) * N : ℕ) : ℤ) := by push_cast; ring
    exact huv (j + k) (by linarith [abs_add_le j k])
  linarith [dist_triangle4 ((f ^ k) x) ((f ^ k) a) ((f ^ k) b) ((f ^ k) y),
    hseg x a h1, hseg a b h2, hseg b y h3]

private lemma fathiRho_expand3 {M : Type*} [MetricSpace M] {f : M ≃ₜ M} {c ε₀ : ℝ} {N : ℕ}
    (hfc : IsTwoSidedExpansiveWith c f) (hε₀_le : ε₀ ≤ c) (hN_pos : 1 ≤ N)
    (hU0 : ∀ x y, fathiEntourage f N ε₀ 0 x y) (hUrefl : ∀ n x, fathiEntourage f N ε₀ n x x)
    (hUanti : ∀ ⦃m n⦄, m ≤ n → ∀ x y, fathiEntourage f N ε₀ n x y → fathiEntourage f N ε₀ m x y)
    {x y : M} (hU3 : fathiEntourage f N ε₀ 3 x y) :
    8 * frinkRho (fathiEntourage f N ε₀) x y ≤
      max (frinkRho (fathiEntourage f N ε₀) ((f ^ ((3 * N : ℕ) : ℤ)) x)
            ((f ^ ((3 * N : ℕ) : ℤ)) y))
          (frinkRho (fathiEntourage f N ε₀) ((f ^ (-((3 * N : ℕ) : ℤ))) x)
            ((f ^ (-((3 * N : ℕ) : ℤ))) y)) := by
  let U := fathiEntourage f N ε₀
  by_cases heq : x = y
  · subst heq; rw [frinkRho_self hUrefl, mul_zero]; exact le_max_of_le_left (frinkRho_nonneg U _ _)
  classical
  have hnotall : ¬ ∀ n, U n x y := fun hall ↦ heq <| hfc.2 fun k ↦ (hall (k.natAbs + 1) k <| by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_trans (Nat.le_succ k.natAbs) (Nat.le_mul_of_pos_right _ hN_pos)).trans hε₀_le
  set k := Nat.find (not_forall.mp hnotall)
  have hk_not : ¬ U k x y := Nat.find_spec (not_forall.mp hnotall)
  have hk_ge4 : 4 ≤ k := by by_contra!; exact hk_not (hUanti (by omega : k ≤ 3) x y hU3)
  set m := k - 1
  have h8_eq : 8 * frinkRho U x y = (2 : ℝ)⁻¹ ^ (m - 3) := by
    rw [show frinkRho U x y = (2 : ℝ)⁻¹ ^ m from dite_eq_right hnotall]
    conv_lhs => rw [show m = (m - 3) + 3 by omega, pow_add]
    ring
  rw [h8_eq]; by_contra! hlt_max
  have hUp := frinkRho_lt_pow_imp hU0 hUanti ((le_max_left _ _).trans_lt hlt_max)
  have hUn := frinkRho_lt_pow_imp hU0 hUanti ((le_max_right _ _).trans_lt hlt_max)
  refine hk_not ?_; rw [show k = m + 1 by omega]; intro j hj
  by_cases hj3 : |j| ≤ ((3 * N : ℕ) : ℤ)
  · exact hU3 j hj3
  push Not at hj3
  have hm_eq : ((((m - 3) + 1) * N : ℕ) : ℤ) = ((m + 1) * N : ℕ) - (3 * N : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ m)]; push_cast; ring
  rcases le_or_gt 0 j with hj_nn | hj_neg
  · have : ((3 * N : ℕ) : ℤ) < j := by rwa [abs_of_nonneg hj_nn] at hj3
    simpa only [← hm_zpow_add, sub_add_cancel] using hUp (j - ((3 * N : ℕ) : ℤ))
      (by rw [abs_of_nonneg (by omega)]; linarith [(abs_le.mp hj).2])
  · have : j < -((3 * N : ℕ) : ℤ) := by have := abs_of_neg hj_neg; omega
    simpa only [← hm_zpow_add, add_neg_cancel_right] using hUn (j + ((3 * N : ℕ) : ℤ))
      (by rw [abs_of_neg (by omega)]; linarith [(abs_le.mp hj).1])

private lemma fathiSup_expansion {M : Type*} [TopologicalSpace M] {f : M ≃ₜ M}
    {D₀ : M → M → ℝ} {lam : ℝ} {K : ℕ} (hK_pos : 0 < K)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hlamK : lam ^ K = (2 : ℝ)⁻¹)
    (hD₀_nn : ∀ x y, 0 ≤ D₀ x y) (hD₀_le1 : ∀ x y, D₀ x y ≤ 1)
    (hD₀_self : ∀ x, D₀ x x = 0) (hD₀_eq0 : ∀ x y, D₀ x y = 0 → x = y)
    (hD₀_exp : ∀ x y, D₀ x y ≤ 1 / 16 →
      4 * D₀ x y ≤ max (D₀ ((f ^ (K : ℤ)) x) ((f ^ (K : ℤ)) y))
        (D₀ ((f ^ (-(K : ℤ))) x) ((f ^ (-(K : ℤ))) y))) :
    let D : M → M → ℝ := fun x y ↦ ⨆ n : ℤ, lam ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y)
    (∀ x y, BddAbove (Set.range fun n : ℤ ↦ lam ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y))) ∧
    (∀ x, D x x = 0) ∧
    (∀ x y, D x y ≤ 1 / 16 → lam⁻¹ * D x y ≤ max (D (f x) (f y)) (D (f.symm x) (f.symm y))) := by
  intro D
  have hD_bdd : ∀ x y : M, BddAbove (Set.range fun n : ℤ ↦
      lam ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y)) := fun x y ↦ ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact (mul_le_mul (pow_le_one₀ hlam.1.le hlam.2.le) (hD₀_le1 _ _)
      (hD₀_nn _ _) zero_le_one).trans_eq (one_mul 1)⟩
  have hD_self : ∀ x, D x x = 0 := fun x ↦ by
    dsimp only [D]; rw [show (fun n : ℤ ↦ lam ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) x)) = fun _ ↦ 0
      from funext fun _ ↦ by rw [hD₀_self, mul_zero], ciSup_const]
  refine ⟨hD_bdd, hD_self, fun x y hxy ↦ ?_⟩
  by_cases heq : x = y; · subst heq; simp [hD_self]
  obtain ⟨M_cut, hM_cut⟩ := exists_pow_lt_of_lt_one
    (lt_of_le_of_ne (hD₀_nn x y) fun h ↦ heq (hD₀_eq0 x y h.symm)) hlam.2
  let I := Finset.Icc (-(M_cut : ℤ)) (M_cut : ℤ)
  have h0I : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨n₀, _, hn₀_max⟩ :=
    I.exists_max_image (fun n : ℤ ↦ lam ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y)) ⟨0, h0I⟩
  have hn₀ : D x y = lam ^ n₀.natAbs * D₀ ((f ^ n₀) x) ((f ^ n₀) y) :=
    le_antisymm (ciSup_le fun n ↦ by
      by_cases hnI : n ∈ I; · exact hn₀_max n hnI
      have hgt : M_cut < n.natAbs := by simp only [I, Finset.mem_Icc] at hnI; omega
      have h1 : lam ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y) ≤ lam ^ M_cut * 1 :=
        mul_le_mul ((pow_le_pow_iff_right_of_lt_one₀ hlam.1 hlam.2).mpr hgt.le) (hD₀_le1 _ _)
          (hD₀_nn _ _) (pow_nonneg hlam.1.le M_cut)
      have h0 := hn₀_max 0 h0I; simp only [Int.natAbs_zero, pow_zero, one_mul, zpow_zero,
        Homeomorph.one_apply] at h0
      linarith) (le_ciSup (hD_bdd x y) n₀)
  have hshift : ∀ (s : ℤ) (g : M ≃ₜ M), (∀ z, g z = (f ^ s) z) → ∀ m : ℤ,
      m.natAbs + 1 = (m + s).natAbs →
      lam⁻¹ * (lam ^ (m + s).natAbs * D₀ ((f ^ (m + s)) x) ((f ^ (m + s)) y)) ≤ D (g x) (g y) :=
    fun s g hg m habs ↦ by
      rw [← habs, pow_succ', ← mul_assoc, inv_mul_cancel_left₀ hlam.1.ne',
        ← show (f ^ m) (g x) = (f ^ (m + s)) x from by rw [hg, ← hm_zpow_add],
        ← show (f ^ m) (g y) = (f ^ (m + s)) y from by rw [hg, ← hm_zpow_add]]
      exact le_ciSup (hD_bdd (g x) (g y)) m
  rcases lt_trichotomy n₀ 0 with hneg | rfl | hpos
  · rw [hn₀, show n₀ = (n₀ + 1) + (-1 : ℤ) by omega]
    exact le_max_of_le_right (hshift (-1) f.symm (fun _ ↦ by rw [zpow_neg_one]; rfl) (n₀ + 1)
      (by omega))
  · simp only [Int.natAbs_zero, pow_zero, one_mul, zpow_zero, Homeomorph.one_apply] at hn₀
    have hK_pow : lam ^ (K - 1) * 4 = 2 * lam⁻¹ := by
      have h1 : lam * lam ^ (K - 1) = (2 : ℝ)⁻¹ := by
        rw [← pow_succ', Nat.sub_add_cancel hK_pos, hlamK]
      rw [show lam ^ (K - 1) = lam⁻¹ * (2 : ℝ)⁻¹ by rw [← h1, inv_mul_cancel_left₀ hlam.1.ne']]
      ring
    have hbranch : ∀ (s : ℤ) (g : M ≃ₜ M) (m : ℤ), (∀ z, g z = (f ^ s) z) → m.natAbs = K - 1 →
        4 * D₀ x y ≤ D₀ ((f ^ (m + s)) x) ((f ^ (m + s)) y) → lam⁻¹ * D x y ≤ D (g x) (g y) :=
      fun s g m hg hm h4 ↦ by
        have hst : ∀ z, (f ^ m) (g z) = (f ^ (m + s)) z := fun z ↦ by rw [hg, ← hm_zpow_add]
        have hle := le_ciSup (hD_bdd (g x) (g y)) m; rw [hm, hst x, hst y] at hle
        have hmul := (mul_le_mul_of_nonneg_left h4 (pow_nonneg hlam.1.le (K - 1))).trans hle
        rw [← mul_assoc, hK_pow] at hmul; rw [hn₀]
        linarith [mul_nonneg (inv_nonneg.mpr hlam.1.le) (hD₀_nn x y)]
    rcases le_max_iff.mp (hD₀_exp x y (hn₀ ▸ hxy)) with hp | hn
    · exact le_max_of_le_left (hbranch 1 f ((K - 1 : ℕ) : ℤ) (fun _ ↦ by rw [zpow_one]) (by simp)
        (by rwa [show ((K - 1 : ℕ) : ℤ) + 1 = (K : ℤ) by omega]))
    · exact le_max_of_le_right (hbranch (-1) f.symm (-((K - 1 : ℕ) : ℤ))
        (fun _ ↦ by rw [zpow_neg_one]; rfl) (by simp)
        (by rwa [show -((K - 1 : ℕ) : ℤ) + (-1 : ℤ) = -(K : ℤ) by omega]))
  · rw [hn₀, show n₀ = (n₀ - 1) + (1 : ℤ) by omega]
    exact le_max_of_le_left (hshift 1 f (fun _ ↦ by rw [zpow_one]) (n₀ - 1) (by omega))

private lemma open_iff_of_compact_continuous_dist {M : Type*} [m₀ : MetricSpace M]
    [hcomp : CompactSpace M] (D : M → M → ℝ) (hself : ∀ x, D x x = 0)
    (hcomm : ∀ x y, D x y = D y x) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (heq0 : ∀ x y, D x y = 0 → x = y)
    (hcont : ∀ x, ∀ η > 0, ∃ δ > 0, ∀ y, dist x y < δ → D y x < η) :
    ∀ s : Set M, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, D x y < ε → y ∈ s := by
  let mRaw : MetricSpace M :=
    { dist := D, dist_self := hself, dist_comm := hcomm,
      dist_triangle := htri, eq_of_dist_eq_zero := fun {x y} ↦ heq0 x y }
  let t₀ := m₀.toUniformSpace.toTopologicalSpace; let tR := mRaw.toUniformSpace.toTopologicalSpace
  have hcont_id : @Continuous M M t₀ tR id :=
    (@Metric.continuous_iff M M m₀.toPseudoMetricSpace mRaw.toPseudoMetricSpace).mpr fun x η hη ↦
      let ⟨δ, hδ, h⟩ := hcont x η hη
      ⟨δ, hδ, fun y hy ↦ h y (@dist_comm M m₀.toPseudoMetricSpace y x ▸ hy)⟩
  have hT2 : @T2Space M tR := inferInstance
  have hci : @Continuous M M tR t₀ id := @Homeomorph.continuous_invFun M M t₀ tR
    (@Continuous.homeoOfEquivCompactToT2 M M t₀ tR hcomp hT2 (Equiv.refl M) hcont_id)
  intro s
  rw [show @IsOpen M t₀ s ↔ @IsOpen M tR s from
    ⟨@Continuous.isOpen_preimage M M tR t₀ id hci s,
      @Continuous.isOpen_preimage M M t₀ tR id hcont_id s⟩,
    @Metric.isOpen_iff M mRaw.toPseudoMetricSpace]
  exact forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
    ⟨fun h y hy ↦ h (by change D y x < ε; rwa [hcomm]),
      fun h y hy ↦ h y (by change D y x < ε at hy; rwa [hcomm] at hy)⟩

private lemma isHyperbolicMetric_of_fathi_expansion {M : Type*} [MetricSpace M] {f : M ≃ₜ M}
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hshad : HasTwoSidedShadowing f)
    (hfathi : ∀ x y : M, dist x y ≤ 1 / 16 →
      lam⁻¹ * dist x y ≤ max (dist (f x) (f y)) (dist (f.symm x) (f.symm y))) :
    IsHyperbolicMetric f := by
  have hcs_gen : ∀ (g : M ≃ₜ M), (∀ x y : M, dist x y ≤ 1 / 16 →
      lam⁻¹ * dist x y ≤ max (dist (g x) (g y)) (dist (g.symm x) (g.symm y))) →
      ∀ x y : M, y ∈ localStableSet g (1 / 16) x → dist (g x) (g y) ≤ lam * dist x y :=
    fun g hg x y hy ↦ by
      simpa only [Nat.cast_one, zpow_one, Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using
        seq_contract_of_fathi_expansion hlam (C := 1 / 16)
          (d := fun n : ℕ ↦ dist ((g ^ (n : ℤ)) x) ((g ^ (n : ℤ)) y)) (fun _ ↦ dist_nonneg) hy
          fun n hn ↦ by
            have h1 : ∀ z, g ((g ^ (n : ℤ)) z) = (g ^ ((n + 1 : ℕ) : ℤ)) z := fun z ↦ by
              rw [Nat.cast_add, Nat.cast_one, add_comm, hm_zpow_add, zpow_one]
            have h2 : ∀ z, g.symm ((g ^ (n : ℤ)) z) = (g ^ ((n - 1 : ℕ) : ℤ)) z := fun z ↦ by
              rw [show g.symm _ = (g ^ (-1 : ℤ)) _ from by rw [zpow_neg_one]; rfl, ← hm_zpow_add]
              exact congrArg (fun q : ℤ ↦ (g ^ q) z) (by omega)
            simpa only [h1, h2] using hg ((g ^ (n : ℤ)) x) ((g ^ (n : ℤ)) y) (hy n)
  have hcs16 := hcs_gen f hfathi
  have hcu16 : ∀ x y, y ∈ localUnstableSet f (1 / 16) x →
      dist (f.symm x) (f.symm y) ≤ lam * dist x y := fun x y hy ↦
    hcs_gen f.symm (fun u v h ↦ by simpa only [Homeomorph.symm_symm, max_comm] using hfathi u v h)
      x y (by rwa [← localUnstableSet_eq_localStableSet_symm])
  have hexp16 := isTwoSidedExpansiveWith_of_stable_contraction hlam (by norm_num : (0 : ℝ) < 1 / 16)
    hcs16
  obtain ⟨δ, hδ_pos, hcc⟩ := hshad.hasCanonicalCoordinates (1 / 32) (by norm_num)
  exact ⟨lam, hlam, 1 / 32, by norm_num, δ, hδ_pos,
    fun x y hy ↦ hcs16 x y (localStableSet_mono (by norm_num) x hy),
    fun x y hy ↦ hcu16 x y (localUnstableSet_mono (by norm_num) x hy), fun x y hxy ↦
      let ⟨z, hz⟩ := hcc x y hxy
      ⟨z, hz, fun w hw ↦
        hexp16.eq_of_mem_localStableSet_inter_localUnstableSet (by norm_num) hw hz⟩⟩

/-- **Fathi's Adapted Metric Theorem (1989)**: every topological Anosov homeomorphism on a compact
metric space admits a compatible hyperbolic metric, proved under standard Lean axioms via Frink's
(1937)
metrization lemma and Fathi's adapted supremum metric. -/
theorem IsTopologicalAnosov.admitsHyperbolicMetric {M : Type*} [m₀ : MetricSpace M]
    [hcomp : CompactSpace M] {f : M ≃ₜ M} (hf : IsTopologicalAnosov f) :
    AdmitsHyperbolicMetric f := by
  obtain ⟨c, hfc⟩ := hf.isTwoSidedExpansive
  set ε₀ : ℝ := c / 2; have hε₀_pos : 0 < ε₀ := half_pos hfc.1
  have hε₀_le : ε₀ ≤ c := half_le_self hfc.1.le
  obtain ⟨N₀, hN₀⟩ := hfc.exists_dist_lt_of_forall_abs_le hε₀_le (by positivity : 0 < ε₀ / 3)
  set N : ℕ := max N₀ 1; have hN_pos : 1 ≤ N := le_max_right N₀ 1
  let U := fathiEntourage f N ε₀; let D₀ := frinkDist U
  obtain ⟨hU0, hUrefl, hUsym, hUanti, hUcomp⟩ := fathiEntourage_axioms (N := N) hε₀_pos
    fun x y h ↦ hN₀ x y fun k hk ↦ h k (hk.trans (by exact_mod_cast le_max_left N₀ 1))
  obtain ⟨hD₀_bd, hD₀_comm, hD₀_tri⟩ := frinkDist_spec hU0 hUrefl hUsym hUanti hUcomp
  have hD₀_nn : ∀ x y, 0 ≤ D₀ x y := fun x y ↦ by linarith [(hD₀_bd x y).1, frinkRho_nonneg U x y]
  have hD₀_le1 : ∀ x y, D₀ x y ≤ 1 := fun x y ↦ (hD₀_bd x y).2.trans
    (by simpa only [pow_zero] using (frinkRho_le_pow_iff hU0 hUanti (n := 0)).mpr (hU0 x y))
  have hD₀_self : ∀ x, D₀ x x = 0 := fun x ↦
    le_antisymm ((hD₀_bd x x).2.trans_eq (frinkRho_self hUrefl x)) (hD₀_nn x x)
  have hD₀_eq0 : ∀ x y, D₀ x y = 0 → x = y := fun x y h0 ↦ hfc.2 fun k ↦
    ((frinkRho_eq_zero_iff U x y).mp (le_antisymm (by linarith [(hD₀_bd x y).1])
      (frinkRho_nonneg U x y)) (k.natAbs + 1) k <| by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast le_trans (Nat.le_succ k.natAbs) (Nat.le_mul_of_pos_right _ hN_pos)).trans
      hε₀_le
  set K : ℕ := 3 * N; set lam : ℝ := (2 : ℝ)⁻¹ ^ ((1 : ℝ) / (K : ℝ))
  have hD₀_exp : ∀ x y, D₀ x y ≤ 1 / 16 →
      4 * D₀ x y ≤ max (D₀ ((f ^ (K : ℤ)) x) ((f ^ (K : ℤ)) y))
        (D₀ ((f ^ (-(K : ℤ))) x) ((f ^ (-(K : ℤ))) y)) := fun x y hxy ↦ by
    have h8ρ := fathiRho_expand3 hfc hε₀_le hN_pos hU0 hUrefl hUanti
      ((frinkRho_le_pow_iff hU0 hUanti).mp (by norm_num; linarith [(hD₀_bd x y).1] :
        frinkRho U x y ≤ (2 : ℝ)⁻¹ ^ 3))
    have hmax := mul_max_of_nonneg (frinkRho U ((f ^ (K : ℤ)) x) ((f ^ (K : ℤ)) y))
      (frinkRho U ((f ^ (-(K : ℤ))) x) ((f ^ (-(K : ℤ))) y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hle := max_le_max (hD₀_bd ((f ^ (K : ℤ)) x) ((f ^ (K : ℤ)) y)).1
      (hD₀_bd ((f ^ (-(K : ℤ))) x) ((f ^ (-(K : ℤ))) y)).1
    linarith [(hD₀_bd x y).2]
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩
  have hlamK : lam ^ K = (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  let D : M → M → ℝ := fun x y ↦ ⨆ n : ℤ, lam ^ n.natAbs * D₀ ((f ^ n) x) ((f ^ n) y)
  obtain ⟨hD_bdd, hD_self, hD_fathi⟩ := fathiSup_expansion (by omega : 0 < K) hlam hlamK hD₀_nn
    hD₀_le1 hD₀_self hD₀_eq0 hD₀_exp
  have hD_comm : ∀ x y, D x y = D y x := fun x y ↦
    congrArg sSup (congrArg Set.range (funext fun _ ↦ congrArg _ (hD₀_comm _ _)))
  have hD_tri : ∀ x y z, D x z ≤ D x y + D y z := fun x y z ↦ ciSup_le fun n ↦
    ((mul_le_mul_of_nonneg_left (hD₀_tri ((f ^ n) x) ((f ^ n) y) ((f ^ n) z))
      (pow_nonneg hlam.1.le n.natAbs)).trans_eq (mul_add _ _ _)).trans
      (add_le_add (le_ciSup (hD_bdd x y) n) (le_ciSup (hD_bdd y z) n))
  have hD_eq0 : ∀ x y, D x y = 0 → x = y := fun x y h0 ↦ hD₀_eq0 x y (le_antisymm ((by
    simpa only [Int.natAbs_zero, pow_zero, one_mul, zpow_zero, Homeomorph.one_apply] using
      le_ciSup (hD_bdd x y) (0 : ℤ) : D₀ x y ≤ D x y).trans_eq h0) (hD₀_nn x y))
  have hD_cont : ∀ x, ∀ η > 0, ∃ δ > 0, ∀ y, dist x y < δ → D y x < η := fun x η hη ↦ by
    obtain ⟨M_cut, hM_cut⟩ := exists_pow_lt_of_lt_one hη hlam.2
    obtain ⟨k, hk_lt⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := exists_dist_lt_zpow_Icc f (M_cut + k * N) hε₀_pos
    refine ⟨δ_c, hδ_c_pos, fun y hy ↦ ?_⟩
    rw [hD_comm y x]; refine (ciSup_le fun n ↦ ?_).trans_lt (max_lt hM_cut hk_lt)
    by_cases hn : M_cut ≤ n.natAbs
    · exact le_max_of_le_left ((mul_le_mul ((pow_le_pow_iff_right_of_lt_one₀ hlam.1 hlam.2).mpr hn)
        (hD₀_le1 _ _) (hD₀_nn _ _) (pow_nonneg hlam.1.le M_cut)).trans_eq (mul_one _))
    · refine le_max_of_le_right ((mul_le_mul (pow_le_one₀ hlam.1.le hlam.2.le) ((hD₀_bd _ _).2.trans
        ((frinkRho_le_pow_iff hU0 hUanti).mpr ?_)) (hD₀_nn _ _) zero_le_one).trans_eq (one_mul _))
      cases k with | zero => trivial | succ k' =>
        intro r hr; rw [← hm_zpow_add, ← hm_zpow_add]
        have : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
        exact hδ_c x y hy (r + n) (by push_cast at hr ⊢; linarith [abs_add_le r n])
  have hOpen := open_iff_of_compact_continuous_dist D hD_self hD_comm hD_tri hD_eq0 hD_cont
  have hshad₀ : HasTwoSidedShadowing f := hf.hasTwoSidedShadowing
  let mD : MetricSpace M := MetricSpace.ofDistTopology D hD_self hD_comm hD_tri hOpen hD_eq0
  exact @IsHyperbolicMetric.admitsHyperbolicMetric M mD f (@isHyperbolicMetric_of_fathi_expansion M
    mD f lam hlam ((@hasTwoSidedShadowing_iff_of_homeomorph_compactSpace M M m₀.toPseudoMetricSpace
      hcomp mD.toPseudoMetricSpace hcomp (@Homeomorph.refl M m₀.toUniformSpace.toTopologicalSpace)
      f f (fun _ ↦ rfl)).mp hshad₀) hD_fathi)

end FathiAdaptedMetric

/-! ### Main equivalences, power invariance, and witnesses under standard Lean axioms -/

section MainEquivalencesAndWitnesses

section CompactMetricEquiv
variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- **Reddy–Fathi Characterization**: on a compact metric space, a homeomorphism is topological
Anosov iff it admits a compatible hyperbolic metric. -/
theorem isTopologicalAnosov_iff_admitsHyperbolicMetric {f : M ≃ₜ M} :
    IsTopologicalAnosov f ↔ AdmitsHyperbolicMetric f :=
  ⟨IsTopologicalAnosov.admitsHyperbolicMetric, AdmitsHyperbolicMetric.isTopologicalAnosov⟩

/-- For a two-sided expansive homeomorphism on a compact metric space, admitting a compatible
hyperbolic metric is equivalent to having the two-sided shadowing property. -/
theorem IsTwoSidedExpansive.admitsHyperbolicMetric_iff_hasTwoSidedShadowing {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansive f) : AdmitsHyperbolicMetric f ↔ HasTwoSidedShadowing f :=
  isTopologicalAnosov_iff_admitsHyperbolicMetric.symm.trans
    ⟨IsTopologicalAnosov.hasTwoSidedShadowing, fun h ↦ ⟨hf, h⟩⟩

/-- Four-way TFAE characterization of topological Anosov homeomorphisms on a compact metric space:
topological Anosov, expansive with shadowing, expansive with canonical coordinates, and admitting a
compatible hyperbolic metric. -/
theorem isTopologicalAnosov_admitsHyperbolicMetric_tfae (f : M ≃ₜ M) :
    [IsTopologicalAnosov f, IsTwoSidedExpansive f ∧ HasTwoSidedShadowing f,
      IsTwoSidedExpansive f ∧ HasCanonicalCoordinates f, AdmitsHyperbolicMetric f].TFAE := by
  tfae_have 1 ↔ 2 := Iff.rfl; tfae_have 1 ↔ 3 := isTopologicalAnosov_iff_hasCanonicalCoordinates
  tfae_have 1 ↔ 4 := isTopologicalAnosov_iff_admitsHyperbolicMetric; tfae_finish

end CompactMetricEquiv

/-- On a compact space, $f^k$ ($k > 0$) admits a compatible hyperbolic metric iff $f$ does. -/
theorem admitsHyperbolicMetric_pow_iff_of_compactSpace {M : Type*} [TopologicalSpace M]
    [CompactSpace M] {f : M ≃ₜ M} {k : ℕ} (hk : 0 < k) :
    AdmitsHyperbolicMetric (f ^ k) ↔ AdmitsHyperbolicMetric f := by
  constructor <;> rintro ⟨m, hm, hM⟩ <;> let _ : MetricSpace M := m.replaceTopology hm.symm
  · exact ((isTopologicalAnosov_pow_iff_of_compactSpace hk).mp
      hM.isTopologicalAnosov_of_compactSpace).admitsHyperbolicMetric
  · exact ((isTopologicalAnosov_pow_iff_of_compactSpace hk).mpr
      hM.isTopologicalAnosov_of_compactSpace).admitsHyperbolicMetric

/-- Over any compact discrete alphabet `A`, `Dynamics.twoSidedShift A` admits a compatible
hyperbolic metric on `ℤ → A`. -/
theorem admitsHyperbolicMetric_twoSidedShift (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] [CompactSpace A] : AdmitsHyperbolicMetric (twoSidedShift A) := by
  let _ : MetricSpace (ℤ → A) := twoSidedShiftMetricSpace A
  exact (isTopologicalAnosov_twoSidedShift A).admitsHyperbolicMetric

/-- On a nontrivial connected space, `Homeomorph.refl M` admits no compatible hyperbolic metric. -/
theorem not_admitsHyperbolicMetric_refl {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [Nontrivial M] : ¬ AdmitsHyperbolicMetric (Homeomorph.refl M) := fun ⟨m, hm, hM⟩ ↦ by
  let _ : MetricSpace M := m.replaceTopology hm.symm
  exact not_isTwoSidedExpansive_refl hM.isTwoSidedExpansive

/-- No homeomorphism of a nonempty compact topological `1`-manifold without boundary admits a
compatible hyperbolic metric. -/
theorem not_admitsHyperbolicMetric_of_chartedSpace_one {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] (f : M ≃ₜ M) :
    ¬ AdmitsHyperbolicMetric f := fun ⟨m, hm, hM⟩ ↦ by
  let _ : MetricSpace M := m.replaceTopology hm.symm
  exact not_isTwoSidedExpansive_of_chartedSpace_one f hM.isTwoSidedExpansive

/-- Non-vacuity witness for `Dynamics.IsHyperbolicMetric` (bilateral full shift over `Bool`). -/
theorem exists_nontrivial_isHyperbolicMetric :
    ∃ (M : Type) (_ : MetricSpace M), CompactSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, IsHyperbolicMetric f := by
  obtain ⟨m, hm, hM⟩ := admitsHyperbolicMetric_twoSidedShift Bool
  exact ⟨ℤ → Bool, m.replaceTopology hm.symm, inferInstance,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    twoSidedShift Bool, hM⟩

/-- Non-tautology witness for `Dynamics.IsHyperbolicMetric` (`Homeomorph.refl ℝ`). -/
theorem exists_nontrivial_not_isHyperbolicMetric :
    ∃ (M : Type) (_ : MetricSpace M), ConnectedSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, ¬ IsHyperbolicMetric f :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Homeomorph.refl ℝ,
    fun h ↦ not_admitsHyperbolicMetric_refl h.admitsHyperbolicMetric⟩

/-- Non-vacuity witness for `Dynamics.AdmitsHyperbolicMetric` (full shift over `Bool`). -/
theorem exists_nontrivial_admitsHyperbolicMetric :
    ∃ (M : Type) (_ : TopologicalSpace M), CompactSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, AdmitsHyperbolicMetric f :=
  ⟨ℤ → Bool, inferInstance, inferInstance,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    twoSidedShift Bool, admitsHyperbolicMetric_twoSidedShift Bool⟩

/-- Non-tautology witness for `Dynamics.AdmitsHyperbolicMetric` (`Homeomorph.refl ℝ`). -/
theorem exists_nontrivial_not_admitsHyperbolicMetric :
    ∃ (M : Type) (_ : TopologicalSpace M), ConnectedSpace M ∧ Nontrivial M ∧
      ∃ f : M ≃ₜ M, ¬ AdmitsHyperbolicMetric f :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Homeomorph.refl ℝ,
    not_admitsHyperbolicMetric_refl⟩

end MainEquivalencesAndWitnesses

end Dynamics
