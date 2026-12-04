module

public import PaperLib.Dynamics.Topological.Embedding
public import PaperLib.Dynamics.Topological.SubsystemSpace

/-!
# Sensitive Dependence on Initial Conditions and Minimal Factor Lifting

This module develops metric sensitivity with explicit threshold constants
(`Dynamics.IsMetricSensitiveWith`) and sensitive dependence on initial conditions
(`Dynamics.IsMetricSensitive`) for discrete-time dynamical systems on pseudometric spaces, proving:

1. **Core sensitivity predicates and topological consequences**:
   `Dynamics.IsMetricSensitiveWith`, `Dynamics.IsMetricSensitive`, threshold positivity and
   monotonicity, absence of isolated points
   (`Dynamics.not_isOpen_singleton_of_isMetricSensitive`), and infiniteness of nonempty sensitive
   metric spaces (`Dynamics.infinite_of_isMetricSensitive`).
2. **Uniform and compact-conjugacy invariance**:
   `Dynamics.isMetricSensitive_iff_of_uniformEquiv` and
   `Dynamics.isMetricSensitive_iff_of_homeomorph_compactSpace`.
3. **Two-sided symbolic shift sensitivity**:
   topological transitivity (`Dynamics.isTopologicallyTransitive_twoSidedShift`), density of
   periodic points (`Dynamics.dense_periodicPts_twoSidedShift`), and `1 / 2`-sensitivity of
   `Dynamics.twoSidedShift A` with respect to `Dynamics.twoSidedShiftMetricSpace A` over any
   nontrivial discrete alphabet `A`.
4. **Theorem of Banks, Brooks, Cairns, Davis, and Stacey**:
   `Dynamics.isMetricSensitive_of_isTopologicallyTransitive_dense_periodicPts` derives sensitivity
   for any continuous, topologically transitive map with dense periodic points on an infinite
   metric space.
5. **Minimal factor lifting of transitivity and sensitivity**:
   `Dynamics.exists_subsystem_isTopologicallyTransitive_isMetricSensitive_of_semiconj` lifts
   topological transitivity and sensitivity along any continuous surjective semiconjugacy between
   compact metric homeomorphisms onto a minimal compact invariant subsystem covering the factor,
   and `Dynamics.exists_compact_invariant_isTopologicallyTransitive_isMetricSensitive_of_semiconj`
   packages the corresponding compact invariant subset lifting helper inside an ambient metric
   space.
6. **Concrete witnesses and sharpness**:
   `Dynamics.isMetricSensitive_twoSidedShift_bool`, `Dynamics.not_isMetricSensitive_id`, and the
   finiteness sharpness counterexample `Bool.not` on `Bool`
   (`Dynamics.isTopologicallyTransitive_bool_not`, `Dynamics.dense_periodicPts_bool_not`,
   `Dynamics.not_isMetricSensitive_bool_not`,
   `Dynamics.exists_metricSpace_bool_not_isMetricSensitive`).

## Main declarations

- `Dynamics.IsMetricSensitiveWith`, `Dynamics.IsMetricSensitive`,
  `Dynamics.not_isOpen_singleton_of_isMetricSensitive`, `Dynamics.infinite_of_isMetricSensitive`.
- `Dynamics.isMetricSensitive_iff_of_uniformEquiv`,
  `Dynamics.isMetricSensitive_iff_of_homeomorph_compactSpace`.
- `Dynamics.isTopologicallyTransitive_twoSidedShift`, `Dynamics.dense_periodicPts_twoSidedShift`,
  `Dynamics.isMetricSensitiveWith_twoSidedShift`, `Dynamics.isMetricSensitive_twoSidedShift`.
- `Dynamics.isMetricSensitive_of_isTopologicallyTransitive_dense_periodicPts`.
- `Dynamics.exists_subsystem_isTopologicallyTransitive_isMetricSensitive_of_semiconj`,
  `Dynamics.exists_compact_invariant_isTopologicallyTransitive_isMetricSensitive_of_semiconj`.
- `Dynamics.isMetricSensitive_twoSidedShift_bool`, `Dynamics.not_isMetricSensitive_id`,
  `Dynamics.isTopologicallyTransitive_bool_not`, `Dynamics.dense_periodicPts_bool_not`,
  `Dynamics.not_isMetricSensitive_bool_not`,
  `Dynamics.exists_metricSpace_bool_not_isMetricSensitive`.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter TopologicalSpace
open scoped Topology

/-! ### 1. Sensitivity definitions and basic properties -/

section SensitivityDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A self-map `f : X → X` on a pseudometric space `X` is `δ`-sensitive if `0 < δ` and every
nonempty ball around every point `x : X` contains a point `y : X` whose forward trajectory separates
from that of `x` by strictly more than `δ` at some iterate `n : ℕ`. -/
def IsMetricSensitiveWith (δ : ℝ) (f : X → X) : Prop :=
  0 < δ ∧ ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ y : X, dist x y < ε ∧ ∃ n : ℕ, δ < dist (f^[n] x) (f^[n] y)

/-- Definitional unfolding of `Dynamics.IsMetricSensitiveWith`. -/
lemma isMetricSensitiveWith_def (δ : ℝ) (f : X → X) :
    IsMetricSensitiveWith δ f =
      (0 < δ ∧
        ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ y : X, dist x y < ε ∧ ∃ n : ℕ, δ < dist (f^[n] x) (f^[n] y)) :=
  rfl

/-- Logical characterization of `Dynamics.IsMetricSensitiveWith`. -/
@[simp, grind =]
lemma isMetricSensitiveWith_iff {δ : ℝ} {f : X → X} :
    IsMetricSensitiveWith δ f ↔
      0 < δ ∧
        ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ y : X, dist x y < ε ∧ ∃ n : ℕ, δ < dist (f^[n] x) (f^[n] y) :=
  Iff.rfl

/-- Positivity of the sensitivity constant `δ` in `Dynamics.IsMetricSensitiveWith`. -/
lemma IsMetricSensitiveWith.pos {δ : ℝ} {f : X → X} (h : IsMetricSensitiveWith δ f) : 0 < δ :=
  h.1

/-- Monotonicity of `Dynamics.IsMetricSensitiveWith` in the sensitivity threshold `δ`. -/
lemma IsMetricSensitiveWith.mono {δ δ' : ℝ} {f : X → X} (h : IsMetricSensitiveWith δ f)
    (hδ' : 0 < δ') (hle : δ' ≤ δ) : IsMetricSensitiveWith δ' f :=
  ⟨hδ', fun x ε hε ↦ let ⟨y, hy, n, hn⟩ := h.2 x ε hε; ⟨y, hy, n, lt_of_le_of_lt hle hn⟩⟩

/-- A self-map `f : X → X` on a pseudometric space `X` has sensitive dependence on initial
conditions (`Dynamics.IsMetricSensitive`) if it is `δ`-sensitive for some `δ > 0`. -/
def IsMetricSensitive (f : X → X) : Prop :=
  ∃ δ : ℝ, IsMetricSensitiveWith δ f

/-- Definitional unfolding of `Dynamics.IsMetricSensitive`. -/
lemma isMetricSensitive_def (f : X → X) :
    IsMetricSensitive f = ∃ δ : ℝ, IsMetricSensitiveWith δ f :=
  rfl

/-- Logical characterization of `Dynamics.IsMetricSensitive`. -/
@[simp, grind =]
lemma isMetricSensitive_iff {f : X → X} :
    IsMetricSensitive f ↔ ∃ δ : ℝ, IsMetricSensitiveWith δ f :=
  Iff.rfl

/-- Any `δ`-sensitive map is sensitive. -/
lemma IsMetricSensitiveWith.isMetricSensitive {δ : ℝ} {f : X → X}
    (h : IsMetricSensitiveWith δ f) : IsMetricSensitive f :=
  ⟨δ, h⟩

/-- A sensitive map on a pseudometric space has no isolated points. -/
theorem not_isOpen_singleton_of_isMetricSensitive {f : X → X} (hf : IsMetricSensitive f) (x : X) :
    ¬ IsOpen ({x} : Set X) := by
  intro hopen
  rcases hf with ⟨δ, hδ, hsens⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x rfl
  obtain ⟨y, hy_dist, n, hn_dist⟩ := hsens x ε hε
  have hy_mem : y ∈ Metric.ball x ε := Metric.mem_ball.mpr (dist_comm x y ▸ hy_dist)
  have hy_eq : y = x := Set.mem_singleton_iff.mp (hball hy_mem)
  subst hy_eq
  rw [dist_self] at hn_dist
  linarith

end SensitivityDefs

section SensitivityInfinite

/-- Every sensitive map on a nonempty metric space forces the ambient space to be infinite. -/
theorem infinite_of_isMetricSensitive {X : Type*} [MetricSpace X] [Nonempty X] {f : X → X}
    (hf : IsMetricSensitive f) : Infinite X := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨x⟩ := ‹Nonempty X›
  have hcl : IsClosed ({x}ᶜ : Set X) := (Set.toFinite ({x}ᶜ : Set X)).isClosed
  have hopen : IsOpen ({x} : Set X) := by
    simpa only [compl_compl] using isOpen_compl_iff.mpr hcl
  exact not_isOpen_singleton_of_isMetricSensitive hf x hopen

end SensitivityInfinite

/-! ### 2. Uniform and compact-conjugacy invariance -/

section SensitivityConjugacy

private lemma isMetricSensitive_of_uniformEquiv_right {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hsemi : Function.Semiconj e f g)
    (hg : IsMetricSensitive g) : IsMetricSensitive f := by
  rcases hg with ⟨δ, hδ, hsens⟩
  obtain ⟨δ', hδ', huc⟩ :=
    Metric.uniformContinuous_iff.mp e.uniformContinuous (δ / 2) (half_pos hδ)
  refine ⟨δ' / 2, half_pos hδ', fun x ε hε ↦ ?_⟩
  obtain ⟨η, hη, huc_inv⟩ := Metric.uniformContinuous_iff.mp e.symm.uniformContinuous ε hε
  obtain ⟨z, hz_dist, n, hn_dist⟩ := hsens (e x) η hη
  refine ⟨e.symm z, ?_, n, ?_⟩
  · simpa only [e.symm_apply_apply] using huc_inv hz_dist
  · by_contra! hle
    have hlt : dist (f^[n] x) (f^[n] (e.symm z)) < δ' := lt_of_le_of_lt hle (half_lt_self hδ')
    have himg : dist (e (f^[n] x)) (e (f^[n] (e.symm z))) < δ / 2 := huc hlt
    rw [(hsemi.iterate_right n).eq x, (hsemi.iterate_right n).eq (e.symm z),
      e.apply_symm_apply] at himg
    linarith

/-- Sensitivity is preserved under conjugacy by a uniform equivalence `e : X ≃ᵤ Y` between
pseudometric spaces. -/
theorem isMetricSensitive_iff_of_uniformEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hsemi : Function.Semiconj e f g) :
    IsMetricSensitive f ↔ IsMetricSensitive g :=
  ⟨isMetricSensitive_of_uniformEquiv_right
      (hsemi.inverse_left e.symm_apply_apply e.apply_symm_apply),
    isMetricSensitive_of_uniformEquiv_right hsemi⟩

/-- On compact pseudometric spaces, sensitivity is invariant under topological conjugacy by a
homeomorphism `h : X ≃ₜ Y`. -/
theorem isMetricSensitive_iff_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    {h : X ≃ₜ Y} {f : X → X} {g : Y → Y} (hconj : h.IsTopologicalConjugacy f g) :
    IsMetricSensitive f ↔ IsMetricSensitive g := by
  have : CompactSpace Y := h.compactSpace
  let e : X ≃ᵤ Y :=
    { toEquiv := h.toEquiv
      uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous h.continuous
      uniformContinuous_invFun := CompactSpace.uniformContinuous_of_continuous h.symm.continuous }
  exact isMetricSensitive_iff_of_uniformEquiv (e := e)
    (Homeomorph.isTopologicalConjugacy_iff.mp hconj)

end SensitivityConjugacy

/-! ### 3. Two-sided full shift transitivity, dense periodic points, and sensitivity -/

section TwoSidedShiftSensitivity

/-- Over any topological alphabet `A`, the two-sided full shift `Dynamics.twoSidedShift A` is
topologically transitive for the product topology on `ℤ → A`. -/
theorem isTopologicallyTransitive_twoSidedShift (A : Type*) [TopologicalSpace A] :
    IsTopologicallyTransitive ⇑(twoSidedShift A) := by
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨sU, tU, htU, hsubU⟩ := isOpen_pi_iff.mp hU u hu
  obtain ⟨sV, tV, htV, hsubV⟩ := isOpen_pi_iff.mp hV v hv
  let KU : ℕ := sU.sup Int.natAbs
  let KV : ℕ := sV.sup Int.natAbs
  let N : ℕ := KU + KV + 1
  let w : ℤ → A := fun k ↦ if k ≤ (KU : ℤ) then u k else v (k - (N : ℤ))
  have hwU : w ∈ U := hsubU fun i hi ↦ by
    have hi_le : i ≤ (KU : ℤ) := by
      have h1 : i ≤ (i.natAbs : ℤ) := Int.le_natAbs
      have h2 : i.natAbs ≤ KU := Finset.le_sup (f := Int.natAbs) hi
      omega
    have hwi : w i = u i := ite_eq_left hi_le
    rw [hwi]
    exact (htU i hi).2
  have hwV : (⇑(twoSidedShift A))^[N] w ∈ V := hsubV fun j hj ↦ by
    have hj_ge : -(KV : ℤ) ≤ j := by
      have h2 : j.natAbs ≤ KV := Finset.le_sup (f := Int.natAbs) hj
      omega
    have hnot : ¬ j + (N : ℤ) ≤ (KU : ℤ) := by omega
    have hwj : (⇑(twoSidedShift A))^[N] w j = v j := by
      rw [twoSidedShift_iterate_apply]
      dsimp only [w]
      rw [ite_eq_right hnot]
      exact congrArg v (by omega)
    rw [hwj]
    exact (htV j hj).2
  exact ⟨N, (⇑(twoSidedShift A))^[N] w, ⟨w, hwU, rfl⟩, hwV⟩

/-- Over any topological alphabet `A`, the periodic points of `Dynamics.twoSidedShift A` are dense
in `ℤ → A`. -/
theorem dense_periodicPts_twoSidedShift (A : Type*) [TopologicalSpace A] :
    Dense (Function.periodicPts ⇑(twoSidedShift A)) := by
  refine dense_iff_inter_open.mpr fun U hU ⟨u, hu⟩ ↦ ?_
  obtain ⟨sU, tU, htU, hsubU⟩ := isOpen_pi_iff.mp hU u hu
  let K : ℕ := sU.sup Int.natAbs
  let p : ℕ := 2 * K + 1
  have hp : 0 < p := by omega
  let z : ℤ → A := fun k ↦ u ((k + (K : ℤ)) % (p : ℤ) - (K : ℤ))
  have hzU : z ∈ U := hsubU fun i hi ↦ by
    have hi_abs : i.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hi
    have hi_lo : 0 ≤ i + (K : ℤ) := by omega
    have hi_hi : i + (K : ℤ) < (p : ℤ) := by omega
    have hmod : (i + (K : ℤ)) % (p : ℤ) = i + (K : ℤ) := Int.emod_eq_of_lt hi_lo hi_hi
    have hzi : z i = u i := by
      dsimp only [z]
      rw [hmod]
      exact congrArg u (by omega)
    rw [hzi]
    exact (htU i hi).2
  have hz_per : z ∈ Function.periodicPts ⇑(twoSidedShift A) := by
    refine ⟨p, hp, ?_⟩
    funext k
    rw [twoSidedShift_iterate_apply]
    dsimp only [z]
    have hmod : (k + (p : ℤ) + (K : ℤ)) % (p : ℤ) = (k + (K : ℤ)) % (p : ℤ) := by
      rw [show k + (p : ℤ) + (K : ℤ) = (k + (K : ℤ)) + (p : ℤ) by omega, Int.add_emod_right]
    rw [hmod]
  exact ⟨z, hzU, hz_per⟩

section TwoSidedShiftMetric

variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] twoSidedShiftMetricSpace

private lemma dist_twoSidedShift_le_pow {x y : ℤ → A} {N : ℕ}
    (heq : ∀ m : ℕ, m < N → x (intNatEquiv.symm m) = y (intNatEquiv.symm m)) :
    dist x y ≤ (1 / 2 : ℝ) ^ N := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  change dist (φ x) (φ y) ≤ (1 / 2 : ℝ) ^ N
  exact PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr heq)

private lemma dist_twoSidedShift_eq_one_of_apply_zero_ne {x y : ℤ → A} (h0 : x 0 ≠ y 0) :
    dist x y = 1 := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  have hφ0 : φ x 0 ≠ φ y 0 := by simpa only [φ, intNatEquiv_symm_zero] using h0
  have hne : φ x ≠ φ y := fun h ↦ hφ0 (congrFun h 0)
  have hfd : PiNat.firstDiff (φ x) (φ y) = 0 := by
    by_contra hpos
    exact hφ0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  change dist (φ x) (φ y) = 1
  rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]

/-- Over any nontrivial discrete alphabet `A`, `Dynamics.twoSidedShift A` equipped with
`Dynamics.twoSidedShiftMetricSpace A` is `(1 / 2)`-sensitive. -/
theorem isMetricSensitiveWith_twoSidedShift [Nontrivial A] :
    IsMetricSensitiveWith (1 / 2) ⇑(twoSidedShift A) := by
  refine ⟨by norm_num, fun x ε hε ↦ ?_⟩
  obtain ⟨N, hN_lt⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let n : ℕ := (Finset.range N).sup (fun m ↦ (intNatEquiv.symm m).natAbs) + 1
  obtain ⟨a, ha⟩ := exists_ne (x (n : ℤ))
  let y : ℤ → A := Function.update x (n : ℤ) a
  have hdist_xy : dist x y < ε := by
    refine lt_of_le_of_lt (dist_twoSidedShift_le_pow A fun m hm ↦ ?_) hN_lt
    have hle : (intNatEquiv.symm m).natAbs < n :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun k ↦ (intNatEquiv.symm k).natAbs)
        (Finset.mem_range.mpr hm))
    have hne : intNatEquiv.symm m ≠ (n : ℤ) := by
      have := Int.le_natAbs (a := intNatEquiv.symm m)
      omega
    exact (Function.update_of_ne hne a x).symm
  have h0 : (⇑(twoSidedShift A))^[n] x 0 ≠ (⇑(twoSidedShift A))^[n] y 0 := by
    rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, zero_add]
    dsimp only [y]
    rw [Function.update_self]
    exact ha.symm
  refine ⟨y, hdist_xy, n, ?_⟩
  rw [dist_twoSidedShift_eq_one_of_apply_zero_ne A h0]
  norm_num

/-- Over any nontrivial discrete alphabet `A`, `Dynamics.twoSidedShift A` equipped with
`Dynamics.twoSidedShiftMetricSpace A` is sensitive. -/
theorem isMetricSensitive_twoSidedShift [Nontrivial A] :
    IsMetricSensitive ⇑(twoSidedShift A) :=
  (isMetricSensitiveWith_twoSidedShift A).isMetricSensitive

end TwoSidedShiftMetric

end TwoSidedShiftSensitivity

/-! ### 4. Banks--Brooks--Cairns--Davis--Stacey sensitivity theorem -/

section BBCDS

/-- **Theorem of Banks, Brooks, Cairns, Davis, and Stacey**: every continuous, topologically
transitive map with dense periodic points on an infinite metric space has sensitive dependence on
initial conditions. -/
theorem isMetricSensitive_of_isTopologicallyTransitive_dense_periodicPts {X : Type*}
    [MetricSpace X] [Infinite X] {f : X → X} (hf_cont : Continuous f)
    (hf_tr : IsTopologicallyTransitive f) (hf_per : Dense (Function.periodicPts f)) :
    IsMetricSensitive f := by
  classical
  have : Nonempty X := inferInstance
  obtain ⟨p₁, -, ⟨m₁, hm₁, hp₁⟩⟩ :=
    hf_per.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  let O₁ : Set X := forwardOrbit f p₁
  have hO₁_eq : O₁ = (fun j : ℕ ↦ f^[j] p₁) '' Finset.range m₁ := by
    ext z
    simp only [O₁, mem_forwardOrbit_iff, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n % m₁, Nat.mod_lt n hm₁, ?_⟩
      conv_rhs => rw [← Nat.mod_add_div n m₁, Function.iterate_add_apply,
        (hp₁.mul_const (n / m₁)).eq]
    · rintro ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
  have hO₁_fin : O₁.Finite := by
    rw [hO₁_eq]
    exact (Finset.finite_toSet (Finset.range m₁)).image _
  have hO₁_ne : O₁.Nonempty := ⟨p₁, mem_forwardOrbit_self f p₁⟩
  have hO₁_inv : Set.MapsTo f O₁ O₁ := mapsTo_forwardOrbit f p₁
  have hO₁_compl_ne : (O₁ᶜ : Set X).Nonempty := by
    rw [Set.compl_eq_univ_sdiff]
    exact (Set.infinite_univ.sdiff hO₁_fin).nonempty
  obtain ⟨p₂, hp₂_compl, hp₂_per⟩ :=
    hf_per.inter_open_nonempty O₁ᶜ hO₁_fin.isClosed.isOpen_compl hO₁_compl_ne
  obtain ⟨m₂, hm₂, hp₂⟩ := hp₂_per
  let O₂ : Set X := forwardOrbit f p₂
  have hO₂_eq : O₂ = (fun j : ℕ ↦ f^[j] p₂) '' Finset.range m₂ := by
    ext z
    simp only [O₂, mem_forwardOrbit_iff, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n % m₂, Nat.mod_lt n hm₂, ?_⟩
      conv_rhs => rw [← Nat.mod_add_div n m₂, Function.iterate_add_apply,
        (hp₂.mul_const (n / m₂)).eq]
    · rintro ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
  have hO₂_fin : O₂.Finite := by
    rw [hO₂_eq]
    exact (Finset.finite_toSet (Finset.range m₂)).image _
  have hO₂_ne : O₂.Nonempty := ⟨p₂, mem_forwardOrbit_self f p₂⟩
  have hO₂_inv : Set.MapsTo f O₂ O₂ := mapsTo_forwardOrbit f p₂
  have hdisj : Disjoint O₁ O₂ := by
    rw [Set.disjoint_left]
    rintro z hz₁ ⟨n₂, rfl⟩
    have hle : n₂ ≤ (n₂ + 1) * m₂ := le_trans (Nat.le_succ n₂) (Nat.le_mul_of_pos_right _ hm₂)
    have hp₂_in : p₂ ∈ O₁ := by
      have hstep := hO₁_inv.iterate ((n₂ + 1) * m₂ - n₂) hz₁
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, mul_comm,
        (hp₂.mul_const (n₂ + 1)).eq] at hstep
      exact hstep
    exact hp₂_compl hp₂_in
  let S₁ : Finset X := hO₁_fin.toFinset
  let S₂ : Finset X := hO₂_fin.toFinset
  have hS_ne : (S₁ ×ˢ S₂).Nonempty := by
    rcases hO₁_ne with ⟨a, ha⟩
    rcases hO₂_ne with ⟨b, hb⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨hO₁_fin.mem_toFinset.mpr ha,
      hO₂_fin.mem_toFinset.mpr hb⟩⟩
  let D : ℝ := (S₁ ×ˢ S₂).inf' hS_ne fun p ↦ dist p.1 p.2
  have hD_pos : 0 < D := by
    rw [Finset.lt_inf'_iff]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product, hO₁_fin.mem_toFinset, hO₂_fin.mem_toFinset] at hab
    exact dist_pos.mpr fun heq ↦ hdisj.le_bot ⟨hab.1, heq ▸ hab.2⟩
  have hD_le : ∀ a ∈ O₁, ∀ b ∈ O₂, D ≤ dist a b := fun a ha b hb ↦
    show D ≤ (fun p : X × X ↦ dist p.1 p.2) (a, b) from
      Finset.inf'_le _
        (Finset.mem_product.mpr ⟨hO₁_fin.mem_toFinset.mpr ha, hO₂_fin.mem_toFinset.mpr hb⟩)
  let δ : ℝ := D / 8
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x ε hε ↦ ?_⟩
  have hfar : (∀ a ∈ O₁, 4 * δ ≤ dist x a) ∨ (∀ b ∈ O₂, 4 * δ ≤ dist x b) := by
    by_contra! hboth
    rcases hboth with ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
    have hDab : D ≤ dist a b := hD_le a ha b hb
    dsimp only [δ] at hxa hxb
    linarith [dist_triangle_left a b x]
  have hq : ∃ q : X, ∀ j : ℕ, 4 * δ ≤ dist x (f^[j] q) := by
    rcases hfar with hfar₁ | hfar₂
    · exact ⟨p₁, fun j ↦ hfar₁ (f^[j] p₁) (iterate_mem_forwardOrbit f p₁ j)⟩
    · exact ⟨p₂, fun j ↦ hfar₂ (f^[j] p₂) (iterate_mem_forwardOrbit f p₂ j)⟩
  rcases hq with ⟨q, hq_far⟩
  let η : ℝ := min ε δ
  have hη : 0 < η := lt_min hε hδ
  obtain ⟨r, hr_ball, hr_pts⟩ :=
    hf_per.inter_open_nonempty (Metric.ball x η) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hη⟩
  obtain ⟨m, hm, hr_per⟩ := hr_pts
  let V : Set X := ⋂ j ∈ Finset.range (m + 1), f^[j] ⁻¹' Metric.ball (f^[j] q) δ
  have hV_open : IsOpen V :=
    isOpen_biInter_finset fun j _ ↦ Metric.isOpen_ball.preimage (hf_cont.iterate j)
  have hqV : q ∈ V := mem_iInter₂.mpr fun j _ ↦ Metric.mem_ball_self hδ
  obtain ⟨k, _, ⟨z, hz_ball, hfz⟩, hV_mem⟩ :=
    hf_tr (Metric.ball x η) V Metric.isOpen_ball ⟨x, Metric.mem_ball_self hη⟩ hV_open ⟨q, hqV⟩
  let c : ℕ := k / m + 1
  have hkm : k < c * m := by
    have hmod : k % m < m := Nat.mod_lt k hm
    have hdiv : m * (k / m) + k % m = k := Nat.div_add_mod k m
    have hc : c * m = m * (k / m) + m := by ring
    omega
  let j : ℕ := c * m - k
  have hj_le : j ≤ m := by
    have hdiv : m * (k / m) ≤ k := Nat.mul_div_le k m
    have hc : c * m = m * (k / m) + m := by ring
    omega
  have hj_add : j + k = c * m := Nat.sub_add_cancel hkm.le
  have hfz_ball : dist (f^[c * m] z) (f^[j] q) < δ := by
    have hj_mem := mem_iInter₂.mp hV_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le))
    rw [mem_preimage, ← hfz, ← Function.iterate_add_apply, hj_add] at hj_mem
    exact Metric.mem_ball.mp hj_mem
  have hfr_eq : f^[c * m] r = r := by
    rw [mul_comm]
    exact (hr_per.mul_const c).eq
  have hrx_lt : dist x (f^[c * m] r) < δ := by
    rw [hfr_eq, dist_comm]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hr_ball) (min_le_right ε δ)
  have h4 : 4 * δ ≤ dist x (f^[j] q) := hq_far j
  have htri : dist x (f^[j] q) ≤ dist x (f^[c * m] r) + dist (f^[c * m] r) (f^[c * m] x) +
      dist (f^[c * m] x) (f^[c * m] z) + dist (f^[c * m] z) (f^[j] q) := by
    linarith [dist_triangle x (f^[c * m] r) (f^[j] q),
      dist_triangle (f^[c * m] r) (f^[c * m] x) (f^[j] q),
      dist_triangle (f^[c * m] x) (f^[c * m] z) (f^[j] q)]
  have hsum : 2 * δ < dist (f^[c * m] r) (f^[c * m] x) + dist (f^[c * m] x) (f^[c * m] z) := by
    linarith
  by_cases hcase : δ < dist (f^[c * m] x) (f^[c * m] r)
  · refine ⟨r, ?_, c * m, hcase⟩
    rw [dist_comm]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hr_ball) (min_le_left ε δ)
  · refine ⟨z, ?_, c * m, ?_⟩
    · rw [dist_comm]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_left ε δ)
    · rw [dist_comm (f^[c * m] r) (f^[c * m] x)] at hsum
      linarith

end BBCDS

/-! ### 5. Minimal factor lifting of transitivity and sensitivity -/

section MinimalFactorLifting

private lemma exists_minimal_surj_subsystem {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y]
    {f : X ≃ₜ X} {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Surjective π) :
    ∃ Λ : SubsystemSpace f, π '' (Λ : Set X) = Set.univ ∧
      ∀ K : SubsystemSpace f, K ≤ Λ → π '' (K : Set X) = Set.univ → K = Λ := by
  let S : Set (Set X) :=
    {C : Set X | C.Nonempty ∧ IsClosed C ∧ f '' C = C ∧ π '' C = Set.univ}
  have htop_mem : (Set.univ : Set X) ∈ S :=
    ⟨Set.univ_nonempty, isClosed_univ, by simp [f.surjective.range_eq],
      Set.image_univ.trans hπ_surj.range_eq⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hchain hcne
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set X)) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact ⟨⟨s₁, hs₁⟩, Subset.rfl, h12⟩
      · exact ⟨⟨s₂, hs₂⟩, h21, Subset.rfl⟩
    let L : Set X := ⋂ s ∈ c, s
    have hL_ne : L.Nonempty := by
      have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set X)) hdir (fun s ↦ (hcS s.2).1)
        (fun s ↦ (hcS s.2).2.1.isCompact) (fun s ↦ (hcS s.2).2.1)
      simpa only [L, Set.biInter_eq_iInter] using hne
    have hL_cl : IsClosed L := isClosed_biInter fun s hs ↦ (hcS hs).2.1
    have hL_img : f '' L = L := by
      ext x
      simp only [Set.mem_image, L, Set.mem_iInter]
      constructor
      · rintro ⟨y, hy, rfl⟩ s hs
        have hsy := (hcS hs).2.2.1 ▸ mem_image_of_mem f (hy s hs)
        exact hsy
      · intro hx
        refine ⟨f.symm x, fun s hs ↦ ?_, f.apply_symm_apply x⟩
        have hx' : x ∈ f '' s := (hcS hs).2.2.1.symm ▸ hx s hs
        rcases hx' with ⟨y, hy, rfl⟩
        simpa only [Homeomorph.symm_apply_apply] using hy
    have hL_surj : π '' L = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      have hdir_y : Directed (· ⊇ ·) (fun s : c ↦ (s : Set X) ∩ π ⁻¹' {y}) := by
        rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        rcases hchain.total hs₁ hs₂ with h12 | h21
        · exact ⟨⟨s₁, hs₁⟩, Subset.rfl, inter_subset_inter_left _ h12⟩
        · exact ⟨⟨s₂, hs₂⟩, inter_subset_inter_left _ h21, Subset.rfl⟩
      have hne_y : ∀ s : c, ((s : Set X) ∩ π ⁻¹' {y}).Nonempty := fun s ↦ by
        have hy_mem : y ∈ π '' (s : Set X) := (hcS s.2).2.2.2.symm ▸ Set.mem_univ y
        rcases hy_mem with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      have hcl_y : ∀ s : c, IsClosed ((s : Set X) ∩ π ⁻¹' {y}) := fun s ↦
        (hcS s.2).2.1.inter (isClosed_singleton.preimage hπ_cont)
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set X) ∩ π ⁻¹' {y}) hdir_y hne_y
        (fun s ↦ (hcl_y s).isCompact) hcl_y
      rw [Set.mem_iInter] at hx
      rcases hcne with ⟨s₀, hs₀⟩
      refine ⟨x, Set.mem_iInter₂.mpr fun s hs ↦ (hx ⟨s, hs⟩).1, (hx ⟨s₀, hs₀⟩).2⟩
    exact ⟨L, ⟨hL_ne, hL_cl, hL_img, hL_surj⟩, fun s hs ↦ Set.biInter_subset_of_mem hs⟩
  obtain ⟨M, _, hM_min⟩ := zorn_superset_nonempty S hzorn Set.univ htop_mem
  rcases hM_min.prop with ⟨hM_ne, hM_cl, hM_img, hM_surj⟩
  refine ⟨⟨⟨⟨M, hM_cl.isCompact⟩, hM_ne⟩, hM_img⟩, hM_surj, fun K hKΛ hKsurj ↦ ?_⟩
  have hKS : (K : Set X) ∈ S := ⟨K.nonempty, K.isClosed, K.image_eq, hKsurj⟩
  exact SubsystemSpace.ext (Subset.antisymm hKΛ (hM_min.le_of_le hKS hKΛ))

private lemma image_discreteOmegaLimit_homeomorph {Z : Type*} [TopologicalSpace Z]
    (h : Z ≃ₜ Z) (z : Z) :
    h '' discreteOmegaLimit (⇑h) z = discreteOmegaLimit (⇑h) z := by
  rw [discreteOmegaLimit_eq_iInter_closure]
  have himg : ∀ N : ℕ, h '' ((fun n : ℕ ↦ (⇑h)^[n] z) '' Set.Ici N) =
      (fun n : ℕ ↦ (⇑h)^[n] z) '' Set.Ici (N + 1) := fun N ↦ by
    ext y
    simp only [Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n + 1, by omega, Function.iterate_succ_apply' (⇑h) n z⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact ⟨(⇑h)^[k + N] z, ⟨k + N, by omega, rfl⟩, (Function.iterate_succ_apply' (⇑h) _ z).symm⟩
  ext w
  simp only [Set.mem_image, Set.mem_iInter]
  constructor
  · rintro ⟨u, hu, rfl⟩ N
    have hmem : h u ∈ h '' closure ((fun n : ℕ ↦ (⇑h)^[n] z) '' Set.Ici N) := ⟨u, hu N, rfl⟩
    rw [h.image_closure, himg N] at hmem
    exact closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ N))) hmem
  · intro hw
    refine ⟨h.symm w, fun N ↦ ?_, h.apply_symm_apply w⟩
    have hmem : w ∈ closure ((fun n : ℕ ↦ (⇑h)^[n] z) '' Set.Ici (N + 1)) := hw (N + 1)
    rw [← himg N, ← h.image_closure] at hmem
    rcases hmem with ⟨u, hu, huw⟩
    have hu_eq : u = h.symm w := h.injective (huw.trans (h.apply_symm_apply w).symm)
    exact hu_eq ▸ hu

private lemma nonempty_discreteOmegaLimit_of_compact {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] (h : Z → Z) (z : Z) : (discreteOmegaLimit h z).Nonempty := by
  rw [discreteOmegaLimit_eq_iInter_closure]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun N : ℕ ↦ closure ((fun n : ℕ ↦ h^[n] z) '' Set.Ici N)) ?_ ?_ ?_ (fun _ ↦ isClosed_closure)
  · intro N₁ N₂
    exact ⟨max N₁ N₂,
      closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_left _ _))),
      closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_right _ _)))⟩
  · intro N
    exact ⟨h^[N] z, subset_closure ⟨N, by simp only [Set.mem_Ici, le_refl], rfl⟩⟩
  · intro _
    exact isClosed_closure.isCompact

private lemma discreteOmegaLimit_eq_univ_of_isTransitivePoint_of_no_isolated
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] {g : Y → Y} {y₀ : Y}
    (hy₀ : IsTransitivePoint g y₀) (hno : ∀ y : Y, ¬ IsOpen ({y} : Set Y)) :
    discreteOmegaLimit g y₀ = Set.univ := by
  rw [discreteOmegaLimit_eq_iInter_closure]
  refine Set.eq_univ_of_forall fun y ↦ Set.mem_iInter.mpr fun N ↦ mem_closure_iff.mpr ?_
  intro U hU hyU
  let F : Set Y := (fun n : ℕ ↦ g^[n] y₀) '' Set.Iio N
  have hF_fin : F.Finite := (Set.finite_lt_nat N).image _
  have hdiff_ne : (U \ F).Nonempty := by
    by_contra hnone
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnone
    have hU_fin : U.Finite := hF_fin.subset hnone
    have hcl : IsClosed (U \ {y}) := (hU_fin.subset Set.sdiff_subset).isClosed
    have heq : ({y} : Set Y) = U \ (U \ {y}) := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
      exact ⟨fun h ↦ h.symm ▸ ⟨hyU, fun _ ↦ rfl⟩, fun h ↦ h.2 h.1⟩
    exact hno y (heq ▸ hU.sdiff hcl)
  obtain ⟨_, ⟨hzU, hzF⟩, ⟨n, rfl⟩⟩ :=
    hy₀.inter_open_nonempty (U \ F) (hU.sdiff hF_fin.isClosed) hdiff_ne
  have hnN : N ≤ n := by
    by_contra! hlt
    exact hzF ⟨n, hlt, rfl⟩
  exact ⟨g^[n] y₀, hzU, n, hnN, rfl⟩

private lemma isTopologicallyTransitive_restrict_of_minimal_surj {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y} (hπ_cont : Continuous π)
    (hsemi : Function.Semiconj π f g) (Λ : SubsystemSpace f)
    (hπ_img : π '' (Λ : Set X) = Set.univ)
    (hmin : ∀ K : SubsystemSpace f, K ≤ Λ → π '' (K : Set X) = Set.univ → K = Λ)
    (hg_tr : IsTopologicallyTransitive ⇑g) (hg_sens : IsMetricSensitive ⇑g) :
    IsTopologicallyTransitive ⇑Λ.restrictHomeomorph := by
  obtain ⟨y₀, hy₀⟩ := isTopologicallyTransitive_iff_isPointTransitive.mp hg_tr
  have hy₀_mem : y₀ ∈ π '' (Λ : Set X) := hπ_img.symm ▸ Set.mem_univ y₀
  rcases hy₀_mem with ⟨x₀_val, hx₀_mem, hx₀_eq⟩
  let x₀ : Λ := ⟨x₀_val, hx₀_mem⟩
  let Ω : Set Λ := discreteOmegaLimit (⇑Λ.restrictHomeomorph) x₀
  have hΩ_ne : Ω.Nonempty := nonempty_discreteOmegaLimit_of_compact _ x₀
  have hΩ_cl : IsClosed Ω := isClosed_discreteOmegaLimit _ x₀
  have hΩ_img : Λ.restrictHomeomorph '' Ω = Ω :=
    image_discreteOmegaLimit_homeomorph Λ.restrictHomeomorph x₀
  let K_set : Set X := Subtype.val '' Ω
  have hK_ne : K_set.Nonempty := hΩ_ne.image Subtype.val
  have hK_comp : IsCompact K_set := hΩ_cl.isCompact.image continuous_subtype_val
  have hK_img : f '' K_set = K_set := by
    ext z
    simp only [K_set, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hmem : Λ.restrictHomeomorph u ∈ Ω := hΩ_img ▸ mem_image_of_mem _ hu
      exact ⟨Λ.restrictHomeomorph u, hmem, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ Λ.restrictHomeomorph '' Ω := hΩ_img.symm ▸ hu
      rcases hu' with ⟨v, hv, rfl⟩
      exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
  let K : SubsystemSpace f := ⟨⟨⟨K_set, hK_comp⟩, hK_ne⟩, hK_img⟩
  have hK_le : K ≤ Λ := Subtype.coe_image_subset (Λ : Set X) Ω
  let πΛ : Λ → Y := π ∘ Subtype.val
  have hπΛ_semi : IsTopologicalSemiconj πΛ ⇑Λ.restrictHomeomorph ⇑g :=
    ⟨hπ_cont.comp continuous_subtype_val,
      fun y ↦ let ⟨x, hx, hxy⟩ := hπ_img ▸ Set.mem_univ y; ⟨⟨x, hx⟩, hxy⟩,
      fun u ↦ hsemi.eq u.1⟩
  have hπK_eq : π '' (K : Set X) = Set.univ := by
    have heq : π '' (K : Set X) = πΛ '' Ω := (Set.image_comp π Subtype.val Ω).symm
    rw [heq, hπΛ_semi.image_discreteOmegaLimit_eq x₀]
    change discreteOmegaLimit ⇑g (π x₀_val) = Set.univ
    rw [hx₀_eq]
    exact discreteOmegaLimit_eq_univ_of_isTransitivePoint_of_no_isolated hy₀
      (not_isOpen_singleton_of_isMetricSensitive hg_sens)
  have hK_eq_Λ : K = Λ := hmin K hK_le hπK_eq
  have hΩ_univ : Ω = Set.univ := by
    refine Set.eq_univ_of_forall fun u ↦ ?_
    have hu_K : u.1 ∈ (K : Set X) := hK_eq_Λ.symm ▸ u.2
    rcases hu_K with ⟨v, hv, huv⟩
    exact Subtype.ext huv ▸ hv
  have hpt : IsPointTransitive ⇑Λ.restrictHomeomorph := by
    refine ⟨x₀, ?_⟩
    rw [isTransitivePoint_iff, dense_iff_closure_eq]
    refine Set.eq_univ_of_forall fun u ↦ ?_
    have hu_Ω : u ∈ Ω := by
      rw [hΩ_univ]
      exact Set.mem_univ u
    dsimp only [Ω] at hu_Ω
    rw [discreteOmegaLimit_eq_iInter_closure] at hu_Ω
    have hu0 := Set.mem_iInter.mp hu_Ω 0
    have hrange : ((fun n : ℕ ↦ (⇑Λ.restrictHomeomorph)^[n] x₀) '' Set.Ici 0) =
        Set.range (fun n : ℕ ↦ (⇑Λ.restrictHomeomorph)^[n] x₀) := by
      ext v
      simp
    rwa [hrange] at hu0
  exact IsPointTransitive.isTopologicallyTransitive_of_homeomorph hpt

private lemma nonempty_interior_image_of_minimal_surj {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y} (hπ_cont : Continuous π)
    (hsemi : Function.Semiconj π f g) (Λ : SubsystemSpace f)
    (hπ_img : π '' (Λ : Set X) = Set.univ)
    (hmin : ∀ K : SubsystemSpace f, K ≤ Λ → π '' (K : Set X) = Set.univ → K = Λ)
    {W : Set Λ} (hW_open : IsOpen W) (hW_ne : W.Nonempty) :
    (interior (π '' (Subtype.val '' W))).Nonempty := by
  classical
  rcases hW_ne with ⟨w₀, hw₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open w₀ hw₀
  let W₀ : Set Λ := Metric.ball w₀ (r / 2)
  have hW₀_cl_sub : closure W₀ ⊆ W :=
    (Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (half_lt_self hr))).trans hball
  let h : Λ ≃ₜ Λ := Λ.restrictHomeomorph
  let U_orb : Set Λ := ⋃ n : ℤ, (⇑(h ^ n)) '' W₀
  have hU_open : IsOpen U_orb := isOpen_iUnion fun n ↦ (h ^ n).isOpenMap W₀ Metric.isOpen_ball
  have hU_img : h '' U_orb = U_orb := by
    ext u
    simp only [U_orb, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨n, v, hv, rfl⟩, rfl⟩
      refine ⟨1 + n, v, hv, ?_⟩
      rw [homeomorph_zpow_add_apply, zpow_one]
    · rintro ⟨n, v, hv, rfl⟩
      refine ⟨(h ^ (n - 1)) v, ⟨n - 1, v, hv, rfl⟩, ?_⟩
      calc h ((h ^ (n - 1)) v) = (h ^ (1 : ℤ)) ((h ^ (n - 1)) v) := by rw [zpow_one]
        _ = (h ^ (1 + (n - 1))) v := (homeomorph_zpow_add_apply h 1 (n - 1) v).symm
        _ = (h ^ n) v := by rw [add_sub_cancel]
  let K₀ : Set Λ := U_orbᶜ
  have hK₀_cl : IsClosed K₀ := hU_open.isClosed_compl
  have hK₀_img : h '' K₀ = K₀ := by
    ext u
    simp only [K₀, Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ hu
      have hv' : v ∈ U_orb := by
        have hmem : h v ∈ h '' U_orb := hU_img.symm ▸ hu
        rcases hmem with ⟨w, hw, hweq⟩
        exact h.injective hweq ▸ hw
      exact hv hv'
    · intro hu
      refine ⟨h.symm u, fun hmem ↦ hu ?_, h.apply_symm_apply u⟩
      have : h (h.symm u) ∈ h '' U_orb := ⟨h.symm u, hmem, rfl⟩
      rw [h.apply_symm_apply, hU_img] at this
      exact this
  let K_set : Set X := Subtype.val '' K₀
  have hK_comp : IsCompact K_set := hK₀_cl.isCompact.image continuous_subtype_val
  have hK_img : f '' K_set = K_set := by
    ext z
    simp only [K_set, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨h u, hK₀_img ▸ mem_image_of_mem h hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ h '' K₀ := hK₀_img.symm ▸ hu
      rcases hu' with ⟨v, hv, rfl⟩
      exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
  have hK_ne_Λ : K_set ≠ (Λ : Set X) := by
    intro heq
    have hw_mem : w₀.1 ∈ K_set := heq.symm ▸ w₀.2
    rcases hw_mem with ⟨v, hv, hvw⟩
    have hv_eq : v = w₀ := Subtype.ext hvw
    rw [hv_eq] at hv
    refine hv (Set.mem_iUnion.mpr ⟨(0 : ℤ), w₀, Metric.mem_ball_self (half_pos hr), ?_⟩)
    rw [zpow_zero, Homeomorph.one_apply]
  have hπK_ne_univ : π '' K_set ≠ Set.univ := by
    by_cases hKne : K_set.Nonempty
    · let K : SubsystemSpace f := ⟨⟨⟨K_set, hK_comp⟩, hKne⟩, hK_img⟩
      intro hsurj
      have hK_eq : K = Λ := hmin K (Subtype.coe_image_subset (Λ : Set X) K₀) hsurj
      exact hK_ne_Λ (congrArg (fun S : SubsystemSpace f ↦ (S : Set X)) hK_eq)
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      rw [hKne, Set.image_empty]
      exact Set.empty_ne_univ
  let O : Set Y := (π '' K_set)ᶜ
  have hO_open : IsOpen O := (hK_comp.image hπ_cont).isClosed.isOpen_compl
  have hO_ne : O.Nonempty := Set.nonempty_compl.mpr hπK_ne_univ
  let C : Set Y := π '' (Subtype.val '' closure W₀)
  have hC_comp : IsCompact C :=
    (isClosed_closure.isCompact.image continuous_subtype_val).image hπ_cont
  have hO_cov : O ⊆ ⋃ n : ℤ, (⇑(g ^ n)) '' C := fun y hyO ↦ by
    have hy_img : y ∈ π '' (Λ : Set X) := hπ_img.symm ▸ Set.mem_univ y
    rcases hy_img with ⟨x, hxΛ, rfl⟩
    have hx_not_K : x ∉ K_set := fun hxK ↦ hyO (mem_image_of_mem π hxK)
    have hx_orb : (⟨x, hxΛ⟩ : Λ) ∈ U_orb := by
      by_contra hnot
      exact hx_not_K ⟨⟨x, hxΛ⟩, hnot, rfl⟩
    rcases Set.mem_iUnion.mp hx_orb with ⟨n, u, huW₀, hun⟩
    have hval : (⇑(g ^ n)) (π u.1) = π x := by
      have h1 : π ((f ^ n) u.1) = (g ^ n) (π u.1) := by
        cases n with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
            homeomorph_zpow_natCast_eq_iterate]
          exact (hsemi.iterate_right m).eq u.1
        | negSucc m =>
          have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
          rw [hneg, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
            homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
          exact ((hsemi.inverses_right f.right_inv g.left_inv).iterate_right (m + 1)).eq u.1
      rw [← h1, ← Λ.coe_restrictHomeomorph_zpow n u]
      exact congrArg π (congrArg Subtype.val hun)
    exact Set.mem_iUnion.mpr ⟨n, π u.1, ⟨u.1, ⟨u, subset_closure huW₀, rfl⟩, rfl⟩, hval⟩
  have hex_int : ∃ n : ℤ, (interior ((⇑(g ^ n)) '' C)).Nonempty := by
    by_contra! hnone
    have hcomp_dense : ∀ n : ℤ, Dense (((⇑(g ^ n)) '' C)ᶜ) := fun n ↦
      dense_iff_inter_open.mpr fun U hU hUne ↦ by
        by_contra hnone_U
        rw [Set.not_nonempty_iff_eq_empty] at hnone_U
        have hsub : U ⊆ (⇑(g ^ n)) '' C := fun y hy ↦ by
          by_contra hnot
          have hmem : y ∈ U ∩ ((⇑(g ^ n)) '' C)ᶜ := ⟨hy, hnot⟩
          rw [hnone_U] at hmem
          exact hmem
        have hsub_int : U ⊆ interior ((⇑(g ^ n)) '' C) := interior_maximal hsub hU
        rw [hnone n] at hsub_int
        rcases hUne with ⟨y, hy⟩
        exact hsub_int hy
    have hcomp_open : ∀ n : ℤ, IsOpen (((⇑(g ^ n)) '' C)ᶜ) := fun n ↦
      (hC_comp.image (g ^ n).continuous).isClosed.isOpen_compl
    have hdense_iInter : Dense (⋂ n : ℤ, ((⇑(g ^ n)) '' C)ᶜ) := by
      have heq : (⋂ n : ℤ, ((⇑(g ^ n)) '' C)ᶜ) = ⋂ n ∈ (Set.univ : Set ℤ), ((⇑(g ^ n)) '' C)ᶜ := by
        ext y; simp
      rw [heq]
      exact dense_biInter_of_isOpen (fun n _ ↦ hcomp_open n) (Set.to_countable _)
        (fun n _ ↦ hcomp_dense n)
    obtain ⟨y, hyO, hy_iInter⟩ := hdense_iInter.inter_open_nonempty O hO_open hO_ne
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hO_cov hyO)
    exact (Set.mem_iInter.mp hy_iInter n) hn
  obtain ⟨n, hn_ne⟩ := hex_int
  have hC_int : (interior C).Nonempty := by
    rw [← (g ^ n).image_interior] at hn_ne
    obtain ⟨_, z, hz, rfl⟩ := hn_ne
    exact ⟨z, hz⟩
  have hC_sub : C ⊆ π '' (Subtype.val '' W) :=
    Set.image_mono (Set.image_mono hW₀_cl_sub)
  exact hC_int.mono (interior_mono hC_sub)

private lemma isMetricSensitive_restrict_of_minimal_surj {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y} (hπ_cont : Continuous π)
    (hsemi : Function.Semiconj π f g) (Λ : SubsystemSpace f)
    (hπ_img : π '' (Λ : Set X) = Set.univ)
    (hmin : ∀ K : SubsystemSpace f, K ≤ Λ → π '' (K : Set X) = Set.univ → K = Λ)
    (hg_sens : IsMetricSensitive ⇑g) :
    IsMetricSensitive ⇑Λ.restrictHomeomorph := by
  rcases hg_sens with ⟨δY, hδY, hsensY⟩
  have huc : UniformContinuous π := CompactSpace.uniformContinuous_of_continuous hπ_cont
  obtain ⟨δX, hδX, huc_bound⟩ := Metric.uniformContinuous_iff.mp huc (δY / 2) (half_pos hδY)
  refine ⟨δX / 2, half_pos hδX, fun x ε hε ↦ ?_⟩
  let W : Set Λ := Metric.ball x ε
  obtain ⟨z₀, hz₀⟩ := nonempty_interior_image_of_minimal_surj hπ_cont hsemi Λ hπ_img hmin
    Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
  obtain ⟨r, hr, hball_Y⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  obtain ⟨z₁, hz₁_dist, n, hn_dist⟩ := hsensY z₀ r hr
  have hz₀_img : z₀ ∈ π '' (Subtype.val '' W) := interior_subset hz₀
  have hz₁_img : z₁ ∈ π '' (Subtype.val '' W) :=
    interior_subset (hball_Y (Metric.mem_ball.mpr (dist_comm z₀ z₁ ▸ hz₁_dist)))
  rcases hz₀_img with ⟨_, ⟨w₀, hw₀W, rfl⟩, hw₀_eq⟩
  rcases hz₁_img with ⟨_, ⟨w₁, hw₁W, rfl⟩, hw₁_eq⟩
  have htri : δY < dist ((⇑g)^[n] (π w₀.1)) ((⇑g)^[n] (π x.1)) +
      dist ((⇑g)^[n] (π x.1)) ((⇑g)^[n] (π w₁.1)) := by
    rw [hw₀_eq, hw₁_eq]
    exact lt_of_lt_of_le hn_dist
      (dist_triangle ((⇑g)^[n] z₀) ((⇑g)^[n] (π x.1)) ((⇑g)^[n] z₁))
  have hsplit : δY / 2 < dist ((⇑g)^[n] (π x.1)) ((⇑g)^[n] (π w₀.1)) ∨
      δY / 2 < dist ((⇑g)^[n] (π x.1)) ((⇑g)^[n] (π w₁.1)) := by
    rw [dist_comm ((⇑g)^[n] (π w₀.1)) ((⇑g)^[n] (π x.1))] at htri
    by_contra! hboth
    linarith
  have hstep : ∀ w ∈ W, δY / 2 < dist ((⇑g)^[n] (π x.1)) ((⇑g)^[n] (π w.1)) →
      dist x w < ε ∧
        δX / 2 < dist ((⇑Λ.restrictHomeomorph)^[n] x) ((⇑Λ.restrictHomeomorph)^[n] w) := by
    intro w hw hgt
    refine ⟨dist_comm x w ▸ Metric.mem_ball.mp hw, ?_⟩
    by_contra! hle
    have hlt_X : dist ((⇑f)^[n] x.1) ((⇑f)^[n] w.1) < δX := by
      have hdist_eq : dist ((⇑Λ.restrictHomeomorph)^[n] x) ((⇑Λ.restrictHomeomorph)^[n] w) =
          dist ((⇑f)^[n] x.1) ((⇑f)^[n] w.1) := by
        change dist (((⇑Λ.restrictHomeomorph)^[n] x : Λ) : X)
          (((⇑Λ.restrictHomeomorph)^[n] w : Λ) : X) = _
        rw [SubsystemSpace.coe_restrictHomeomorph_iterate,
          SubsystemSpace.coe_restrictHomeomorph_iterate]
      rw [hdist_eq] at hle
      exact lt_of_le_of_lt hle (half_lt_self hδX)
    have hlt_Y : dist (π ((⇑f)^[n] x.1)) (π ((⇑f)^[n] w.1)) < δY / 2 := huc_bound hlt_X
    rw [(hsemi.iterate_right n).eq x.1, (hsemi.iterate_right n).eq w.1] at hlt_Y
    linarith
  rcases hsplit with h0 | h1
  · exact ⟨w₀, (hstep w₀ hw₀W h0).1, n, (hstep w₀ hw₀W h0).2⟩
  · exact ⟨w₁, (hstep w₁ hw₁W h1).1, n, (hstep w₁ hw₁W h1).2⟩

/-- **Minimal Factor Lifting Theorem**: given a continuous surjective semiconjugacy `π : X → Y`
between compact metric homeomorphisms `(X, f)` and `(Y, g)` with `Y` nonempty, if `g` is
topologically transitive and sensitive, then there exists a compact `f`-invariant subsystem
`Λ : SubsystemSpace f` projecting onto all of `Y` whose restriction `Λ.restrictHomeomorph` is both
topologically transitive and sensitive. -/
theorem exists_subsystem_isTopologicallyTransitive_isMetricSensitive_of_semiconj
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} {π : X → Y}
    (hπCont : Continuous π) (hπSurj : Function.Surjective π)
    (hsemi : Function.Semiconj π f g)
    (hg_tr : IsTopologicallyTransitive ⇑g) (hg_sens : IsMetricSensitive ⇑g) :
    ∃ Λ : SubsystemSpace f,
      π '' (Λ : Set X) = Set.univ ∧
        IsTopologicallyTransitive ⇑Λ.restrictHomeomorph ∧
        IsMetricSensitive ⇑Λ.restrictHomeomorph := by
  have : Nonempty X := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨x, _⟩ := hπSurj y
    exact ⟨x⟩
  obtain ⟨Λ, hπ_img, hmin⟩ := exists_minimal_surj_subsystem hπCont hπSurj
  exact ⟨Λ, hπ_img,
    isTopologicallyTransitive_restrict_of_minimal_surj hπCont hsemi Λ hπ_img hmin hg_tr hg_sens,
    isMetricSensitive_restrict_of_minimal_surj hπCont hsemi Λ hπ_img hmin hg_sens⟩

/-- **Compact Invariant Subset Lifting Helper**: given a compact subset `X₀ ⊆ E` in a metric space
`E` mapped onto itself continuously and injectively by `Φ : E → E`, together with a continuous
surjection `π : X₀ → Y` onto a nonempty compact metric space `Y` semiconjugating `Φ|_{X₀}` to a
topologically transitive, sensitive homeomorphism `g : Y ≃ₜ Y`, there exists a nonempty compact
`Φ`-invariant subset `Λ ⊆ X₀` projecting onto `Y` on which `Φ|_Λ` is topologically transitive and
sensitive. -/
theorem exists_compact_invariant_isTopologicallyTransitive_isMetricSensitive_of_semiconj
    {E Y : Type*} [MetricSpace E] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {X₀ : Set E} (hX₀Comp : IsCompact X₀) {Φ : E → E}
    (hΦCont : ContinuousOn Φ X₀) (hΦInj : Set.InjOn Φ X₀) (hΦImg : Φ '' X₀ = X₀)
    {g : Y ≃ₜ Y} {π : X₀ → Y}
    (hπCont : Continuous π) (hπSurj : Function.Surjective π)
    (hsemi : ∀ x : X₀, π ⟨Φ x.1, hΦImg.subset (Set.mem_image_of_mem Φ x.2)⟩ = g (π x))
    (hg_tr : IsTopologicallyTransitive ⇑g) (hg_sens : IsMetricSensitive ⇑g) :
    ∃ Λ : Set E,
      Λ.Nonempty ∧ IsCompact Λ ∧ Λ ⊆ X₀ ∧
        ∃ hΛ : Set.MapsTo Φ Λ Λ,
          Φ '' Λ = Λ ∧
            (π '' {x : X₀ | x.1 ∈ Λ} = Set.univ) ∧
            IsTopologicallyTransitive (hΛ.restrict Φ Λ Λ) ∧
            IsMetricSensitive (hΛ.restrict Φ Λ Λ) := by
  have : CompactSpace X₀ := isCompact_iff_compactSpace.mp hX₀Comp
  let f₀ : X₀ → X₀ := fun x ↦
    ⟨Φ x.1, Eq.mp (congrArg (fun s ↦ Φ x.1 ∈ s) hΦImg) (Set.mem_image_of_mem Φ x.2)⟩
  have hf₀_cont : Continuous f₀ :=
    (continuousOn_iff_continuous_domRestrict.mp hΦCont).subtype_mk _
  have hf₀_bij : Function.Bijective f₀ := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hΦInj x.2 y.2 (congrArg Subtype.val hxy)), fun y ↦ ?_⟩
    have hy : y.1 ∈ Φ '' X₀ := Eq.mp (congrArg (fun s ↦ y.1 ∈ s) hΦImg.symm) y.2
    rcases hy with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let f : X₀ ≃ₜ X₀ := hf₀_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f₀ hf₀_bij)
  have hsemi_f : Function.Semiconj π f g := fun x ↦ by
    change π (f₀ x) = g (π x)
    convert hsemi x
  obtain ⟨Λ₀, hπ_img, hΛ₀_tr, hΛ₀_sens⟩ :=
    exists_subsystem_isTopologicallyTransitive_isMetricSensitive_of_semiconj
      hπCont hπSurj hsemi_f hg_tr hg_sens
  let Λ : Set E := Subtype.val '' (Λ₀ : Set X₀)
  have hΛ_ne : Λ.Nonempty := Λ₀.nonempty.image Subtype.val
  have hΛ_comp : IsCompact Λ := Λ₀.isCompact.image continuous_subtype_val
  have hΛ_sub : Λ ⊆ X₀ := Subtype.coe_image_subset X₀ (Λ₀ : Set X₀)
  have hΛ_maps : Set.MapsTo Φ Λ Λ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, Λ₀.mapsTo hx, rfl⟩
  have hΛ_img : Φ '' Λ = Λ := by
    ext e
    simp only [Λ, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, Λ₀.mapsTo hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ f '' (Λ₀ : Set X₀) := Λ₀.image_eq.symm ▸ hx
      rcases hx' with ⟨y, hy, rfl⟩
      exact ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
  have hπ_set_eq : {x : X₀ | x.1 ∈ Λ} = (Λ₀ : Set X₀) := by
    ext x
    simp only [Set.mem_ofPred_eq, Λ, Set.mem_image, Subtype.coe_inj, exists_eq_right]
  let e_equiv : Λ₀ ≃ Λ :=
    { toFun := fun y ↦ ⟨y.1.1, mem_image_of_mem Subtype.val y.2⟩
      invFun := fun z ↦ ⟨⟨z.1, hΛ_sub z.2⟩, by
        rcases z.2 with ⟨x, hx, hxz⟩
        have hxeq : x = ⟨z.1, hΛ_sub z.2⟩ := Subtype.ext hxz
        exact hxeq ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he_isom : Isometry e_equiv := fun y₁ y₂ ↦ rfl
  have he_inv_isom : Isometry e_equiv.symm := fun z₁ z₂ ↦ rfl
  let eᵤ : Λ₀ ≃ᵤ Λ :=
    { toEquiv := e_equiv
      uniformContinuous_toFun := he_isom.uniformContinuous
      uniformContinuous_invFun := he_inv_isom.uniformContinuous }
  let eₜ : Λ₀ ≃ₜ Λ := eᵤ.toHomeomorph
  have hconj : eₜ.IsTopologicalConjugacy ⇑Λ₀.restrictHomeomorph (hΛ_maps.restrict Φ Λ Λ) := by
    rw [Homeomorph.isTopologicalConjugacy_iff]
    intro y
    rfl
  refine ⟨Λ, hΛ_ne, hΛ_comp, hΛ_sub, hΛ_maps, hΛ_img, by rw [hπ_set_eq, hπ_img], ?_, ?_⟩
  · exact hconj.isTopologicallyTransitive_iff.mp hΛ₀_tr
  · exact (isMetricSensitive_iff_of_uniformEquiv (e := eᵤ) hconj).mp hΛ₀_sens

end MinimalFactorLifting

/-! ### 6. Concrete witnesses and finiteness sharpness -/

section Witnesses

/-- Positive witness: the two-sided full shift on `ℤ → Bool` equipped with
`Dynamics.twoSidedShiftMetricSpace Bool` is sensitive. -/
theorem isMetricSensitive_twoSidedShift_bool :
    @IsMetricSensitive (ℤ → Bool) (twoSidedShiftMetricSpace Bool).toPseudoMetricSpace
      ⇑(twoSidedShift Bool) :=
  isMetricSensitive_twoSidedShift Bool

/-- Negative witness: on any nonempty pseudometric space `X`, the identity map `id : X → X` is
not sensitive. -/
theorem not_isMetricSensitive_id {X : Type*} [PseudoMetricSpace X] [Nonempty X] :
    ¬ IsMetricSensitive (id : X → X) := by
  rintro ⟨δ, hδ, hsens⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy_dist, n, hn_dist⟩ := hsens x δ hδ
  rw [Function.iterate_id, id_eq, id_eq] at hn_dist
  linarith

/-- On `Bool`, the flip map `Bool.not` is topologically transitive. -/
theorem isTopologicallyTransitive_bool_not : IsTopologicallyTransitive Bool.not := by
  intro U V _ ⟨u, hu⟩ _ ⟨v, hv⟩
  by_cases huv : u = v
  · exact ⟨0, v, ⟨u, hu, huv⟩, hv⟩
  · refine ⟨1, v, ⟨u, hu, ?_⟩, hv⟩
    cases u <;> cases v <;> simp_all

/-- On `Bool`, every point is periodic under `Bool.not`, so `Function.periodicPts Bool.not` is
dense in `Bool`. -/
theorem dense_periodicPts_bool_not : Dense (Function.periodicPts Bool.not) := by
  have huniv : Function.periodicPts Bool.not = Set.univ := by
    ext b
    simp only [Function.mem_periodicPts, Set.mem_univ, iff_true]
    exact ⟨2, by omega, by cases b <;> rfl⟩
  rw [huniv]
  exact dense_univ

/-- For any pseudometric structure on `Bool`, `Bool.not` is not sensitive. -/
theorem not_isMetricSensitive_bool_not (m : PseudoMetricSpace Bool) :
    ¬ @IsMetricSensitive Bool m Bool.not := by
  let _ : PseudoMetricSpace Bool := m
  rintro ⟨δ, hδ, hsens⟩
  by_cases hdist : dist true false = 0
  · obtain ⟨y, _, n, hn⟩ := hsens true (1 : ℝ) zero_lt_one
    rcases eq_or_ne (Bool.not^[n] true) (Bool.not^[n] y) with heq | hne
    · rw [heq, dist_self] at hn
      linarith
    · cases h1 : Bool.not^[n] true <;> cases h2 : Bool.not^[n] y
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2, dist_comm, hdist] at hn; linarith
      · rw [h1, h2, hdist] at hn; linarith
      · exact absurd (h1.trans h2.symm) hne
  · have hpos : 0 < dist true false :=
      lt_of_le_of_ne (dist_nonneg : (0 : ℝ) ≤ dist true false) (Ne.symm hdist)
    obtain ⟨y, hy_lt, n, hn⟩ := hsens true (dist true false) hpos
    have hy : y = true := by
      cases y
      · exact absurd hy_lt (lt_irrefl _)
      · rfl
    subst hy
    rw [dist_self] at hn
    linarith

/-- Finiteness sharpness counterexample for the Banks--Brooks--Cairns--Davis--Stacey theorem:
equipping `Bool` with the discrete `0-1` metric yields a finite metric space on which `Bool.not` is
continuous, topologically transitive, and has dense periodic points, yet fails to be sensitive. -/
theorem exists_metricSpace_bool_not_isMetricSensitive :
    ∃ m : MetricSpace Bool,
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = instTopologicalSpaceBool ∧
      Continuous Bool.not ∧ IsTopologicallyTransitive Bool.not ∧
      Dense (Function.periodicPts Bool.not) ∧
      ¬ @IsMetricSensitive Bool m.toPseudoMetricSpace Bool.not :=
  let m : MetricSpace Bool := MetricSpace.ofDistTopology
    (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun _ ↦ ite_eq_left rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ by
      refine ⟨fun _ x _ ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hxy : x = y := by by_contra hne; rw [ite_eq_right hne] at hy; linarith
      rwa [← hxy])
    (fun a b h ↦ by by_contra hne; rw [ite_eq_right hne] at h; norm_num at h)
  ⟨m, rfl, continuous_of_discreteTopology, isTopologicallyTransitive_bool_not,
    dense_periodicPts_bool_not, not_isMetricSensitive_bool_not m.toPseudoMetricSpace⟩

end Witnesses

end Dynamics
