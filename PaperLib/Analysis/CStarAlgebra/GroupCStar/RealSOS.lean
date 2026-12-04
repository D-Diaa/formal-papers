/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.GroupCStar.Full
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite

/-!
# Real Group Algebra Sums of Squares, Order-Unit Duality, and Augmentation Cone

This module develops the real group-algebra sum-of-squares framework, abstract order-unit
Hahn–Banach separation, the Cimprič–Schmüdgen–Ozawa Archimedean closure characterization in the
full group C⋆-algebra, the combinatorial Laplacian, and the real augmentation ideal order-unit
property. (The orthogonal 1-cocycle correspondence, Schoenberg's theorem, Ozawa's augmentation
Archimedean closure theorem, and proper cocycles on amenable groups live in
`PaperLib.Analysis.CStarAlgebra.GroupCStar.OneCocycle`.)

## Main declarations

* `GroupAlgebraSOS.IsOrderUnit`, `GroupAlgebraSOS.orderUnit_separation`,
  `GroupAlgebraSOS.orderUnit_archimedean_iff`, `GroupAlgebraSOS.orderUnit_cone_sub_line_tfae`:
  abstract order-unit separation and Archimedean closure characterizations for convex cones in
  real vector spaces.
* `GroupAlgebraSOS.hermitianSubspace`, `GroupAlgebraSOS.sosCone`, `GroupAlgebraSOS.SosLE`,
  `GroupAlgebraSOS.archimedeanSosClosure`, `GroupAlgebraSOS.one_isOrderUnit_hermitian`,
  `GroupAlgebraSOS.mem_archimedeanSosClosure_iff_nonneg_fullGroupCStar`: sums of hermitian
  squares in `MonoidAlgebra ℝ G` and the Cimprič–Schmüdgen–Ozawa equivalence with positivity in
  `CStarAlgebra.FullGroupCStar G`.
* `GroupAlgebraSOS.combinatorialLaplacian`, `GroupAlgebraSOS.combinatorialLaplacian_eq_sub_sum`,
  `GroupAlgebraSOS.combinatorialLaplacian_mem_sosCone`,
  `GroupAlgebraSOS.re_inner_fullGroupCStarRep_combinatorialLaplacian`,
  `GroupAlgebraSOS.realAugIdeal`, `GroupAlgebraSOS.augSosCone`,
  `GroupAlgebraSOS.mem_augSosCone_iff`,
  `GroupAlgebraSOS.combinatorialLaplacian_isOrderUnit_augIdeal`: the combinatorial Laplacian, the
  real augmentation ideal, and its order-unit property.
* `GroupAlgebraSOS.zmodTwo_sos_witnesses`: positive and negative non-vacuity witnesses for
  `sosCone`, `archimedeanSosClosure`, and `IsOrderUnit`.
-/

@[expose] public section

universe u

noncomputable section

namespace GroupAlgebraSOS

open scoped GroupStarAlgebra ComplexOrder InnerProductSpace Pointwise symmDiff

/-! ### Abstract Order-Unit Separation and Archimedean Closure -/

section OrderUnit

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An element `u ∈ K` of a convex cone `K` in a real vector space `E` is an **order unit** for
`K` if every `x : E` is bounded above and below by positive scalar multiples of `u` with respect
to `K`. -/
def IsOrderUnit (K : ConvexCone ℝ E) (u : E) : Prop :=
  u ∈ K ∧ ∀ x : E, ∃ R > (0 : ℝ), R • u - x ∈ K ∧ R • u + x ∈ K

/-- Definitional unfolding of `IsOrderUnit`. -/
theorem isOrderUnit_def (K : ConvexCone ℝ E) (u : E) :
    IsOrderUnit K u ↔ u ∈ K ∧ ∀ x : E, ∃ R > (0 : ℝ), R • u - x ∈ K ∧ R • u + x ∈ K := Iff.rfl

private lemma orderUnit_bddBelow {K : ConvexCone ℝ E} {u x : E} (hu : IsOrderUnit K u)
    (hx₀ : ¬ (∀ ε > (0 : ℝ), x + ε • u ∈ K)) : ∀ y : E, BddBelow {r : ℝ | r • u - y ∈ K} := by
  classical
  obtain ⟨_, _, hx₀not⟩ := by simpa only [not_forall, Classical.not_imp] using hx₀
  have hneg_u_not : -u ∉ K := fun hneg ↦ hx₀not <| by
    obtain ⟨R, hR, _, hplus⟩ := hu.2 _
    have hRu : -(R • u) ∈ K := by simpa [smul_neg] using K.smul_mem hR hneg
    simpa [add_comm, add_left_comm, add_assoc] using K.add_mem hplus hRu
  intro y; obtain ⟨R, _, _, hplus⟩ := hu.2 y
  refine ⟨-R, fun r hr ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hsum : (r + R) • u ∈ K := by
    rw [show (r + R) • u = (r • u - y) + (R • u + y) by rw [add_smul]; abel]
    exact K.add_mem hr hplus
  have hneg : 0 < -(r + R) := by linarith
  have h1 : (-(r + R))⁻¹ * (r + R) = -1 := by field_simp [show r + R ≠ 0 by linarith]
  exact hneg_u_not (by
    rw [show -u = (-(r + R))⁻¹ • ((r + R) • u) by rw [smul_smul, h1, neg_one_smul]]
    exact K.smul_mem (inv_pos.mpr hneg) hsum)

/-- **Order-unit Hahn–Banach separation (Eidelheit–Kakutani)**: if `u` is an order unit for a
convex cone `K` in a real vector space `E`, and `x : E` fails to lie in the Archimedean closure
`{x | ∀ ε > 0, x + ε • u ∈ K}`, then there is a linear functional `φ : E →ₗ[ℝ] ℝ` normalized by
`φ u = 1` that is nonnegative on `K` and strictly negative on `x`. -/
theorem orderUnit_separation {K : ConvexCone ℝ E} {u x : E} (hu : IsOrderUnit K u)
    (hx : ¬ (∀ ε > (0 : ℝ), x + ε • u ∈ K)) :
    ∃ φ : E →ₗ[ℝ] ℝ, φ u = 1 ∧ (∀ y ∈ K, 0 ≤ φ y) ∧ φ x < 0 := by
  classical
  let N : E → ℝ := fun y ↦ sInf {r : ℝ | r • u - y ∈ K}
  have hbdd := orderUnit_bddBelow hu hx
  have hne (y : E) : {r : ℝ | r • u - y ∈ K}.Nonempty :=
    let ⟨R, _, hR, _⟩ := hu.2 y; ⟨R, hR⟩
  have hN_le (y : E) (r : ℝ) (hr : r • u - y ∈ K) : N y ≤ r := csInf_le (hbdd y) hr
  have hN_hom (c : ℝ) (hc : 0 < c) (y : E) : N (c • y) = c * N y := by
    have hset : {r : ℝ | r • u - c • y ∈ K} = (c * ·) '' {s : ℝ | s • u - y ∈ K} := by
      ext r; constructor
      · intro hr; refine ⟨c⁻¹ * r, ?_, mul_inv_cancel_left₀ hc.ne' r⟩
        simpa [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne'] using K.smul_mem (inv_pos.mpr hc) hr
      · rintro ⟨s, hs, rfl⟩; simpa [smul_sub, smul_smul] using K.smul_mem hc hs
    change sInf {r : ℝ | r • u - c • y ∈ K} = c * sInf {s : ℝ | s • u - y ∈ K}
    rw [hset]; exact Real.sInf_smul_of_nonneg hc.le _
  have hN0 : N (0 : E) = 0 := by have h2 := hN_hom 2 (by norm_num) 0; rw [smul_zero] at h2; linarith
  have hN_add (y z : E) : N (y + z) ≤ N y + N z := le_of_forall_pos_le_add fun δ hδ ↦ by
    obtain ⟨r₁, hr₁, _⟩ := exists_lt_of_csInf_lt (hne y) (lt_add_of_pos_right (N y) (half_pos hδ))
    obtain ⟨r₂, hr₂, _⟩ := exists_lt_of_csInf_lt (hne z) (lt_add_of_pos_right (N z) (half_pos hδ))
    have hle := hN_le (y + z) (r₁ + r₂) (by
      rw [show (r₁ + r₂) • u - (y + z) = (r₁ • u - y) + (r₂ • u - z) by rw [add_smul]; abel]
      exact K.add_mem hr₁ hr₂)
    linarith
  have hN_neg (y : E) (hy : y ∈ K) : N (-y) ≤ 0 := le_of_forall_pos_le_add fun δ hδ ↦ by
    simpa using hN_le (-y) δ (by rw [sub_neg_eq_add]; exact K.add_mem (K.smul_mem hδ hu.1) hy)
  obtain ⟨ε₀, hε₀, hx₀not⟩ := by simpa only [not_forall, Classical.not_imp] using hx
  have hN_u : N u = 1 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ hN_le u (1 + δ) ?_)
      (le_csInf (hne u) fun r hr ↦ ?_)
    · rw [show (1 + δ) • u - u = δ • u by rw [add_smul, one_smul]; abel]
      exact K.smul_mem hδ hu.1
    · by_contra hlt; push Not at hlt
      have hpos : 0 < 1 - r := by linarith
      have hcalc : (1 - r)⁻¹ * r - (1 - r)⁻¹ = -1 := by field_simp [hpos.ne']; ring
      have hmem : -u ∈ K := by
        rw [show -u = (1 - r)⁻¹ • (r • u - u) by
          rw [smul_sub, smul_smul, ← sub_smul, hcalc, neg_one_smul]]
        exact K.smul_mem (inv_pos.mpr hpos) hr
      exact hx₀not (by
        obtain ⟨R, hR, _, hplus⟩ := hu.2 (x + ε₀ • u)
        have hRu : -(R • u) ∈ K := by simpa [smul_neg] using K.smul_mem hR hmem
        simpa [add_comm, add_left_comm, add_assoc] using K.add_mem hplus hRu)
  have hN_neg_u : N (-u) = -1 := le_antisymm
    (le_of_forall_pos_le_add fun δ hδ ↦ hN_le (-u) (-1 + δ) (by
      rw [show (-1 + δ) • u - (-u) = δ • u by rw [add_smul, neg_one_smul]; abel]
      exact K.smul_mem hδ hu.1))
    (by have hle := hN_add u (-u); rw [add_neg_cancel, hN0, hN_u] at hle; linarith)
  have hNx_ge : ε₀ ≤ N (-x) := le_csInf (hne (-x)) fun r hr ↦ by
    by_contra hlt; push Not at hlt
    exact hx₀not (by
      rw [show x + ε₀ • u = (r • u - (-x)) + (ε₀ - r) • u by rw [sub_neg_eq_add, sub_smul]; abel]
      exact K.add_mem hr (K.smul_mem (by linarith) hu.1))
  have hne_negx : -x ≠ 0 := fun h0 ↦ by rw [h0, hN0] at hNx_ge; linarith
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (-x) (N (-x)) hne_negx
  have hf_le : ∀ z : f.domain, f z ≤ N z := fun ⟨z, hz⟩ ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [LinearPMap.mkSpanSingleton'_apply, smul_eq_mul, RingHom.id_apply]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hadd := hN_add (c • (-x)) ((-c) • (-x))
      rw [← add_smul, add_neg_cancel, zero_smul, hN0, hN_hom (-c) (neg_pos.mpr hc) (-x)] at hadd
      nlinarith [hε₀.le.trans hNx_ge]
    · simp [hN0]
    · rw [hN_hom c hc (-x)]
  obtain ⟨g, hg_eq, hg_le⟩ := exists_extension_of_le_sublinear f N hN_hom hN_add hf_le
  have hg_negx : g (-x) = N (-x) :=
    (hg_eq ⟨-x, Submodule.mem_span_singleton_self (-x)⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self (-x) (N (-x)) _ _)
  have hg_u : g u = 1 := by
    have h1 := (hg_le u).trans_eq hN_u; have h2 := (hg_le (-u)).trans_eq hN_neg_u
    rw [map_neg] at h2; linarith
  refine ⟨g, hg_u, fun y hy ↦ ?_, ?_⟩
  · have h1 := (hg_le (-y)).trans (hN_neg y hy); rw [map_neg] at h1; linarith
  · rw [map_neg] at hg_negx; linarith

/-- **Archimedean closure via positive linear functionals**: for an order unit `u` of a convex
cone `K` in a real vector space `E`, `x + ε • u ∈ K` for all `ε > 0` if and only if every linear
functional nonnegative on `K` is nonnegative on `x`. -/
theorem orderUnit_archimedean_iff {K : ConvexCone ℝ E} {u : E} (hu : IsOrderUnit K u) (x : E) :
    (∀ ε > (0 : ℝ), x + ε • u ∈ K) ↔ ∀ φ : E →ₗ[ℝ] ℝ, (∀ y ∈ K, 0 ≤ φ y) → 0 ≤ φ x := by
  refine ⟨fun hx φ hφ ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun h ↦ by_contra fun hx ↦ ?_⟩
  · by_cases hφu : φ u = 0
    · have h1 := hφ _ (hx 1 zero_lt_one)
      rw [map_add, map_smul, hφu, smul_zero, add_zero] at h1; linarith
    · have hφu_pos : 0 < φ u := lt_of_le_of_ne (hφ u hu.1) (Ne.symm hφu)
      have h1 := hφ _ (hx (δ / φ u) (div_pos hδ hφu_pos))
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφu_pos.ne'] at h1; linarith
  · obtain ⟨φ, _, hφK, hφx⟩ := orderUnit_separation hu hx; exact not_lt_of_ge (h φ hφK) hφx

/-- **Three-way order-unit separation modulo a line (Eidelheit–Kakutani)**: for an order unit `u`
of a convex cone `K` and arbitrary elements `ξ, η : E`, the following are equivalent:
1. Every linear functional `φ ≥ 0` on `K` with `φ ξ = 0` satisfies `φ η ≤ 0`.
2. `-η` lies in the Archimedean closure of `K - ℝ • ξ`.
3. `∀ ε > 0, ∃ R : ℝ, R • ξ - η + ε • u ∈ K`. -/
theorem orderUnit_cone_sub_line_tfae {K : ConvexCone ℝ E} {u : E} (hu : IsOrderUnit K u) (ξ η : E) :
    List.TFAE [
      ∀ φ : E →ₗ[ℝ] ℝ, (∀ y ∈ K, 0 ≤ φ y) → φ ξ = 0 → φ η ≤ 0,
      ∀ ε > (0 : ℝ), ∃ y ∈ K, ∃ r : ℝ, -η + ε • u = y - r • ξ,
      ∀ ε > (0 : ℝ), ∃ R : ℝ, R • ξ - η + ε • u ∈ K
    ] := by
  let K' : ConvexCone ℝ E :=
    { carrier := {z | ∃ y ∈ K, ∃ r : ℝ, z = y - r • ξ}
      smul_mem' := by
        rintro c hc _ ⟨y, hy, r, rfl⟩
        exact ⟨c • y, K.smul_mem hc hy, c * r, by rw [smul_sub, smul_smul]⟩
      add_mem' := by
        rintro _ ⟨y₁, hy₁, r₁, rfl⟩ _ ⟨y₂, hy₂, r₂, rfl⟩
        exact ⟨y₁ + y₂, K.add_mem hy₁ hy₂, r₁ + r₂, by rw [add_smul]; abel⟩ }
  have hK_sub : ∀ y ∈ K, y ∈ K' := fun y hy ↦ ⟨y, hy, 0, by simp⟩
  have hu' : IsOrderUnit K' u :=
    ⟨hK_sub u hu.1, fun x ↦ let ⟨R, hR, h₁, h₂⟩ := hu.2 x; ⟨R, hR, hK_sub _ h₁, hK_sub _ h₂⟩⟩
  have hfunc (φ : E →ₗ[ℝ] ℝ) : (∀ z ∈ K', 0 ≤ φ z) ↔ (∀ y ∈ K, 0 ≤ φ y) ∧ φ ξ = 0 := by
    refine ⟨fun h ↦ ⟨fun y hy ↦ h y (hK_sub y hy), ?_⟩, fun ⟨hK, hξ⟩ z hz ↦ ?_⟩
    swap
    · rcases hz with ⟨y, hy, r, rfl⟩
      rw [map_sub, map_smul, hξ, smul_zero, sub_zero]; exact hK y hy
    have hpm (sgn : ℝ) : sgn * φ ξ ≤ 0 := le_of_forall_pos_le_add fun δ hδ ↦ by
      by_cases hφu : φ u = 0
      · have h1 := h _ ⟨u, hu.1, sgn, rfl⟩
        rw [map_sub, map_smul, hφu, smul_eq_mul, zero_sub] at h1; linarith
      · have hφu_pos : 0 < φ u := lt_of_le_of_ne (h u (hK_sub u hu.1)) (Ne.symm hφu)
        have h1 := h _ ⟨(δ / φ u) • u, K.smul_mem (div_pos hδ hφu_pos) hu.1, sgn, rfl⟩
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          div_mul_cancel₀ _ hφu_pos.ne'] at h1
        linarith
    linarith [hpm 1, hpm (-1)]
  tfae_have 1 ↔ 2 := by
    have harch := orderUnit_archimedean_iff hu' (-η)
    refine ⟨fun h ↦ harch.mpr fun φ hφ ↦ ?_, fun h φ hφK hφξ ↦ ?_⟩
    · obtain ⟨hφK, hφξ⟩ := (hfunc φ).mp hφ; rw [map_neg, neg_nonneg]; exact h φ hφK hφξ
    · have hneg := harch.mp h φ ((hfunc φ).mpr ⟨hφK, hφξ⟩); rwa [map_neg, neg_nonneg] at hneg
  tfae_have 2 ↔ 3 := by
    constructor
    · intro h ε hε; obtain ⟨y, hy, r, heq⟩ := h ε hε
      have hrew : r • ξ - η + ε • u = y := by
        have h1 : r • ξ - η + ε • u = (-η + ε • u) + r • ξ := by abel
        rw [h1, heq]; abel
      exact ⟨r, hrew.symm ▸ hy⟩
    · intro h ε hε; obtain ⟨R, hR⟩ := h ε hε; exact ⟨R • ξ - η + ε • u, hR, R, by abel⟩
  tfae_finish

end OrderUnit

/-! ### Real Group Algebra $\mathbb{R}[G]$, Sums of Squares, and Archimedean Closure -/

section RealSOS

variable (G : Type u) [Group G]

/-- The real subspace of hermitian (self-adjoint) elements of `MonoidAlgebra ℝ G`. -/
def hermitianSubspace : Submodule ℝ (MonoidAlgebra ℝ G) where
  carrier := {x | star x = x}
  add_mem' {a b} ha hb := by
    change star (a + b) = a + b; rw [star_add]; exact congrArg₂ (· + ·) ha hb
  zero_mem' := by change star (0 : MonoidAlgebra ℝ G) = 0; simp
  smul_mem' r x hx := by
    change star (r • x) = r • x; rw [star_smul, star_trivial r]; exact congrArg (r • ·) hx

/-- Definitional characterization of `hermitianSubspace G`. -/
theorem hermitianSubspace_def :
    (hermitianSubspace G : Set (MonoidAlgebra ℝ G)) = {x | star x = x} := rfl

variable {G} in
/-- An element belongs to `hermitianSubspace G` if and only if it is self-adjoint. -/
@[simp, grind =] theorem mem_hermitianSubspace_iff {x : MonoidAlgebra ℝ G} :
    x ∈ hermitianSubspace G ↔ star x = x := Iff.rfl

/-- The convex cone $\Sigma^2 \mathbb{R}[G]$ of finite sums of hermitian squares
$\sum_i a_i^* a_i$ in `MonoidAlgebra ℝ G`. -/
def sosCone : ConvexCone ℝ (MonoidAlgebra ℝ G) where
  carrier := {x | ∃ (n : ℕ) (f : Fin n → MonoidAlgebra ℝ G), x = ∑ i, star (f i) * f i}
  smul_mem' := by
    rintro c hc _ ⟨n, f, rfl⟩; refine ⟨n, fun i ↦ Real.sqrt c • f i, ?_⟩
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [star_smul, star_trivial (Real.sqrt c), smul_mul_smul_comm, Real.mul_self_sqrt hc.le]
  add_mem' := by
    rintro _ ⟨n, f, rfl⟩ _ ⟨m, g, rfl⟩; refine ⟨n + m, Fin.append f g, ?_⟩
    rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_right]

/-- Definitional carrier of `sosCone G`. -/
theorem sosCone_def : (sosCone G : Set (MonoidAlgebra ℝ G)) =
    {x | ∃ (n : ℕ) (f : Fin n → MonoidAlgebra ℝ G), x = ∑ i, star (f i) * f i} := rfl

variable {G} in
/-- Characterization of `sosCone G` as finite sums of hermitian squares indexed by an arbitrary
`Fintype`. -/
theorem mem_sosCone_iff {x : MonoidAlgebra ℝ G} :
    x ∈ sosCone G ↔
      ∃ (ι : Type) (_ : Fintype ι) (f : ι → MonoidAlgebra ℝ G), x = ∑ i, star (f i) * f i :=
  ⟨fun ⟨n, f, h⟩ ↦ ⟨Fin n, inferInstance, f, h⟩, fun ⟨ι, _, f, h⟩ ↦
    let e := Fintype.equivFin ι
    ⟨Fintype.card ι, f ∘ e.symm, h.trans (Equiv.sum_comp e.symm fun i ↦ star (f i) * f i).symm⟩⟩

variable {G} in
/-- Zero belongs to `sosCone G`. -/
@[simp] theorem zero_mem_sosCone : (0 : MonoidAlgebra ℝ G) ∈ sosCone G := ⟨0, Fin.elim0, by simp⟩

variable {G} in
/-- Every hermitian square `star a * a` belongs to `sosCone G`. -/
theorem star_mul_self_mem_sosCone (a : MonoidAlgebra ℝ G) : star a * a ∈ sosCone G :=
  ⟨1, fun _ ↦ a, by simp⟩

variable {G} in
/-- The identity `1` belongs to `sosCone G`. -/
@[simp] theorem one_mem_sosCone : (1 : MonoidAlgebra ℝ G) ∈ sosCone G := by
  simpa using star_mul_self_mem_sosCone (1 : MonoidAlgebra ℝ G)

variable {G} in
/-- A finite sum of elements in `sosCone G` belongs to `sosCone G`. -/
theorem sum_mem_sosCone {ι : Type*} (s : Finset ι) {f : ι → MonoidAlgebra ℝ G}
    (hf : ∀ i ∈ s, f i ∈ sosCone G) : ∑ i ∈ s, f i ∈ sosCone G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (sosCone G).add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {G} in
/-- Every element of `sosCone G` is self-adjoint. -/
theorem star_eq_self_of_mem_sosCone {x : MonoidAlgebra ℝ G} (hx : x ∈ sosCone G) : star x = x := by
  rcases hx with ⟨n, f, rfl⟩; simp [star_sum, star_mul]

variable {G} in
/-- The sum-of-squares preorder relation `a ⪯ b`, defined as `b - a ∈ sosCone G`. -/
def SosLE (a b : MonoidAlgebra ℝ G) : Prop := b - a ∈ sosCone G

variable {G} in
/-- Definitional characterization of `SosLE`. -/
theorem sosLE_def (a b : MonoidAlgebra ℝ G) : SosLE a b ↔ b - a ∈ sosCone G := Iff.rfl

variable {G} in
/-- `SosLE a b` holds if and only if `b - a ∈ sosCone G`. -/
@[simp, grind =] theorem sosLE_iff {a b : MonoidAlgebra ℝ G} :
    SosLE a b ↔ b - a ∈ sosCone G := Iff.rfl

/-- The Archimedean closure $\overline{\Sigma^2 \mathbb{R}[G]}$ of the sum-of-squares cone. -/
def archimedeanSosClosure : Set (MonoidAlgebra ℝ G) :=
  {x | star x = x ∧ ∀ ε > (0 : ℝ), x + ε • (1 : MonoidAlgebra ℝ G) ∈ sosCone G}

/-- Definitional formula for `archimedeanSosClosure G`. -/
theorem archimedeanSosClosure_def : archimedeanSosClosure G =
    {x | star x = x ∧ ∀ ε > (0 : ℝ), x + ε • (1 : MonoidAlgebra ℝ G) ∈ sosCone G} := rfl

variable {G} in
/-- Membership criterion for `archimedeanSosClosure G`. -/
@[simp, grind =] theorem mem_archimedeanSosClosure_iff {x : MonoidAlgebra ℝ G} :
    x ∈ archimedeanSosClosure G ↔
      star x = x ∧ ∀ ε > (0 : ℝ), x + ε • (1 : MonoidAlgebra ℝ G) ∈ sosCone G := Iff.rfl

/-- The sum-of-squares cone restricted to the hermitian subspace `hermitianSubspace G`. -/
def hermitianSosCone : ConvexCone ℝ (hermitianSubspace G) :=
  (sosCone G).comap (hermitianSubspace G).subtype

variable {G} in
/-- Membership in `hermitianSosCone G` reduces to membership in `sosCone G`. -/
@[simp, grind =] theorem mem_hermitianSosCone_iff {x : hermitianSubspace G} :
    x ∈ hermitianSosCone G ↔ (x : MonoidAlgebra ℝ G) ∈ sosCone G := Iff.rfl

variable {G} in
private lemma star_one_sub_single_mul_self (g : G) :
    star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ)) =
      (2 : ℝ) • (1 : MonoidAlgebra ℝ G) -
        (MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1) := by
  rw [star_sub, star_one, MonoidAlgebra.star_single_of_group, star_one,
    sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, MonoidAlgebra.single_mul_single,
    inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def, two_smul]
  abel

variable {G} in
private lemma single_smul_add_inv_sos_bound (g : G) (r : ℝ) :
    (2 * |r|) • (1 : MonoidAlgebra ℝ G) -
      r • (MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1) ∈ sosCone G ∧
    (2 * |r|) • (1 : MonoidAlgebra ℝ G) +
      r • (MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1) ∈ sosCone G := by
  let u : MonoidAlgebra ℝ G := MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1
  have h1 : (2 : ℝ) • (1 : MonoidAlgebra ℝ G) - u ∈ sosCone G := by
    rw [← star_one_sub_single_mul_self]; exact star_mul_self_mem_sosCone _
  have h2 : (2 : ℝ) • (1 : MonoidAlgebra ℝ G) + u ∈ sosCone G := by
    have heq : star (1 + MonoidAlgebra.single g (1 : ℝ)) * (1 + MonoidAlgebra.single g (1 : ℝ)) =
        (2 : ℝ) • (1 : MonoidAlgebra ℝ G) + u := by
      rw [star_add, star_one, MonoidAlgebra.star_single_of_group, star_one,
        add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, MonoidAlgebra.single_mul_single,
        inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def, two_smul]
      change (1 : MonoidAlgebra ℝ G) + MonoidAlgebra.single g 1 +
          (MonoidAlgebra.single g⁻¹ 1 + 1) =
        1 + 1 + (MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1)
      abel
    rw [← heq]; exact star_mul_self_mem_sosCone _
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [abs_of_neg hr]; refine ⟨?_, ?_⟩
    · convert (sosCone G).smul_mem (neg_pos.mpr hr) h2 using 1
      change (2 * -r) • (1 : MonoidAlgebra ℝ G) - r • u = (-r) • ((2 : ℝ) • 1 + u); module
    · convert (sosCone G).smul_mem (neg_pos.mpr hr) h1 using 1
      change (2 * -r) • (1 : MonoidAlgebra ℝ G) + r • u = (-r) • ((2 : ℝ) • 1 - u); module
  · simp
  · rw [abs_of_pos hr]; refine ⟨?_, ?_⟩
    · convert (sosCone G).smul_mem hr h1 using 1
      change (2 * r) • (1 : MonoidAlgebra ℝ G) - r • u = r • ((2 : ℝ) • 1 - u); module
    · convert (sosCone G).smul_mem hr h2 using 1
      change (2 * r) • (1 : MonoidAlgebra ℝ G) + r • u = r • ((2 : ℝ) • 1 + u); module

/-- The identity `1` is an order unit for the sum-of-squares cone inside `hermitianSubspace G`. -/
theorem one_isOrderUnit_hermitian :
    IsOrderUnit (hermitianSosCone G) ⟨(1 : MonoidAlgebra ℝ G), by simp⟩ := by
  classical
  refine ⟨one_mem_sosCone, fun ⟨x, hx⟩ ↦ ?_⟩
  have hsum : x = ∑ g ∈ x.coeff.support, x.coeff g • MonoidAlgebra.single g (1 : ℝ) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hx_eq : x = ∑ g ∈ x.coeff.support,
      ((1 / 2 : ℝ) * x.coeff g) • (MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1) := by
    have hstar : star x = ∑ g ∈ x.coeff.support, x.coeff g • MonoidAlgebra.single g⁻¹ (1 : ℝ) := by
      conv_lhs => rw [hsum]
      rw [star_sum]; exact Finset.sum_congr rfl fun g _ ↦ by simp
    have h2x : (2 : ℝ) • x = ∑ g ∈ x.coeff.support,
        x.coeff g • (MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1) := by
      rw [two_smul]; conv_lhs => lhs; rw [hsum]
      conv_lhs => rhs; rw [← hx, hstar]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ (smul_add _ _ _).symm
    have hhalf := congrArg ((1 / 2 : ℝ) • ·) h2x
    rw [smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul,
      Finset.smul_sum] at hhalf
    conv_lhs => rw [hhalf]
    exact Finset.sum_congr rfl fun g _ ↦ smul_smul (1 / 2 : ℝ) (x.coeff g) _
  let M : ℝ := ∑ g ∈ x.coeff.support, |x.coeff g|
  have hcoef : ∑ g ∈ x.coeff.support, 2 * |(1 / 2 : ℝ) * x.coeff g| = M :=
    Finset.sum_congr rfl fun g _ ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  refine ⟨M + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos,
    ?_, ?_⟩
  · change (M + 1) • (1 : MonoidAlgebra ℝ G) - x ∈ sosCone G
    rw [show (M + 1) • (1 : MonoidAlgebra ℝ G) - x =
        (1 : MonoidAlgebra ℝ G) + ∑ g ∈ x.coeff.support,
          ((2 * |(1 / 2 : ℝ) * x.coeff g|) • (1 : MonoidAlgebra ℝ G) -
            ((1 / 2 : ℝ) * x.coeff g) • (MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1)) by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hx_eq, hcoef, add_smul, one_smul]; abel]
    exact (sosCone G).add_mem one_mem_sosCone
      (sum_mem_sosCone _ fun g _ ↦ (single_smul_add_inv_sos_bound g _).1)
  · change (M + 1) • (1 : MonoidAlgebra ℝ G) + x ∈ sosCone G
    rw [show (M + 1) • (1 : MonoidAlgebra ℝ G) + x =
        (1 : MonoidAlgebra ℝ G) + ∑ g ∈ x.coeff.support,
          ((2 * |(1 / 2 : ℝ) * x.coeff g|) • (1 : MonoidAlgebra ℝ G) +
            ((1 / 2 : ℝ) * x.coeff g) • (MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1)) by
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← hx_eq, hcoef, add_smul, one_smul]; abel]
    exact (sosCone G).add_mem one_mem_sosCone
      (sum_mem_sosCone _ fun g _ ↦ (single_smul_add_inv_sos_bound g _).2)

variable {G} in
private lemma realToFullGroupCStar_nonneg_of_mem_sosCone {x : MonoidAlgebra ℝ G}
    (hx : x ∈ sosCone G) : 0 ≤ CStarAlgebra.realToFullGroupCStar G x := by
  rcases hx with ⟨n, f, rfl⟩; rw [map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by rw [map_mul, map_star]; exact star_mul_self_nonneg _

private lemma complex_quadForm_of_real_symm {ι : Type*} [Fintype ι]
    (M : ι → ι → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hnonneg : ∀ r : ι → ℝ, 0 ≤ ∑ i, ∑ j, r i * M i j * r j) (c : ι → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * (M i j : ℂ) * c j := by
  have heq : ∑ i, ∑ j, star (c i) * (M i j : ℂ) * c j =
      ((∑ i, ∑ j, (c i).re * M i j * (c j).re +
        ∑ i, ∑ j, (c i).im * M i j * (c j).im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.ofReal_re, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    · simp only [Complex.im_sum, Complex.ofReal_im]
      have hswap : ∑ i, ∑ j, (c i).im * M i j * (c j).re =
          ∑ i, ∑ j, (c i).re * M i j * (c j).im := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym j i]; ring
      have hzero : ∑ i, ∑ j, ((c i).re * (c j).im - (c i).im * (c j).re) * M i j = 0 := by
        have hsplit : ∑ i, ∑ j, ((c i).re * (c j).im - (c i).im * (c j).re) * M i j =
            (∑ i, ∑ j, (c i).re * M i j * (c j).im) - ∑ i, ∑ j, (c i).im * M i j * (c j).re := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit, hswap, sub_self]
      rw [← hzero]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [heq, Complex.nonneg_iff]
  exact ⟨add_nonneg (hnonneg fun i ↦ (c i).re) (hnonneg fun i ↦ (c i).im), rfl⟩

variable {G} in
private lemma sos_functional_quadForm_nonneg (φ : MonoidAlgebra ℝ G →ₗ[ℝ] ℝ)
    (hpos : ∀ a, 0 ≤ φ (star a * a)) {ι : Type*} [Fintype ι] (v : ι → G) (r : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, r i * φ (MonoidAlgebra.single ((v i)⁻¹ * v j) 1) * r j := by
  let a : MonoidAlgebra ℝ G := ∑ i : ι, r i • MonoidAlgebra.single (v i) 1
  have ha : φ (star a * a) =
      ∑ i : ι, ∑ j : ι, r i * φ (MonoidAlgebra.single ((v i)⁻¹ * v j) 1) * r j := by
    simp only [a, star_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_smul, star_trivial (r i), MonoidAlgebra.star_single_of_group, star_one,
      smul_mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one, map_smul, smul_eq_mul]; ring
  rw [← ha]; exact hpos a

variable {G} in
private lemma posSemidef_of_sos_functional (φ : MonoidAlgebra ℝ G →ₗ[ℝ] ℝ)
    (hsa : ∀ a, φ (star a) = φ a) (hpos : ∀ a, 0 ≤ φ (star a * a)) :
    (Matrix.of fun g h : G ↦
      ((fun k ↦ (φ (MonoidAlgebra.single k 1) : ℂ)) (g⁻¹ * h))).PosSemidef := by
  have hsym (g h : G) :
      φ (MonoidAlgebra.single (g⁻¹ * h) 1) = φ (MonoidAlgebra.single (h⁻¹ * g) 1) := by
    rw [← hsa (MonoidAlgebra.single (g⁻¹ * h) 1), MonoidAlgebra.star_single_of_group,
      star_one, mul_inv_rev, inv_inv]
  change Matrix.PosSemidef fun g h : G ↦ (φ (MonoidAlgebra.single (g⁻¹ * h) 1) : ℂ)
  rw [TauCeti.posSemidef_iff_finite_sum.{0, u, 0}]
  refine ⟨fun g h ↦ by simp [hsym g h], ?_⟩
  intro ι _ v c
  exact complex_quadForm_of_real_symm (fun i j ↦ φ (MonoidAlgebra.single ((v i)⁻¹ * v j) 1))
    (fun i j ↦ hsym (v i) (v j)) (fun r ↦ sos_functional_quadForm_nonneg φ hpos v r) c

variable {G} in
private lemma fullGroupCStarRep_inner_realToFullGroupCStar {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (ξ : H)
    (φ : MonoidAlgebra ℝ G →ₗ[ℝ] ℝ)
    (hgen : ∀ g : G, ⟪ξ, π g ξ⟫_ℂ = (φ (MonoidAlgebra.single g 1) : ℂ))
    (a : MonoidAlgebra ℝ G) :
    ⟪ξ, CStarAlgebra.fullGroupCStarRep π hπ (CStarAlgebra.realToFullGroupCStar G a) ξ⟫_ℂ =
      (φ a : ℂ) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    simp only [map_add, add_apply, inner_add_right, ha₁, ha₂, Complex.ofReal_add]
  | single g r =>
    rw [CStarAlgebra.fullGroupCStarRep_realToFullGroupCStar_single, smul_apply, inner_smul_right,
      hgen g, show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℝ) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      map_smul, smul_eq_mul, Complex.ofReal_mul]

variable {G} in
/-- **Cimprič–Schmüdgen–Ozawa Archimedean closure theorem**: a hermitian element `x` of the real
group algebra `MonoidAlgebra ℝ G` belongs to the Archimedean closure `archimedeanSosClosure G` if
and only if its image in `CStarAlgebra.FullGroupCStar G` is positive. -/
theorem mem_archimedeanSosClosure_iff_nonneg_fullGroupCStar {x : MonoidAlgebra ℝ G}
    (hx : star x = x) :
    x ∈ archimedeanSosClosure G ↔ 0 ≤ CStarAlgebra.realToFullGroupCStar G x := by
  constructor
  · intro hmem
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ CStarAlgebra.realToFullGroupCStar G
          (x + (1 / ((n : ℝ) + 1)) • (1 : MonoidAlgebra ℝ G)))
        Filter.atTop (nhds (CStarAlgebra.realToFullGroupCStar G x)) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [map_add, map_smul, map_one, zero_smul, add_zero] using
        (tendsto_const_nhds.add (h0.smul tendsto_const_nhds) :
          Filter.Tendsto (fun n : ℕ ↦ CStarAlgebra.realToFullGroupCStar G x +
            (1 / ((n : ℝ) + 1) : ℝ) • (1 : CStarAlgebra.FullGroupCStar G)) Filter.atTop
            (nhds (CStarAlgebra.realToFullGroupCStar G x + (0 : ℝ) • 1)))
    exact isClosed_Ici.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      realToFullGroupCStar_nonneg_of_mem_sosCone (hmem.2 _ (by positivity)))
  · intro hnonneg; refine ⟨hx, ?_⟩
    have hgoal : ∀ ε > (0 : ℝ),
        (⟨x, hx⟩ : hermitianSubspace G) + ε • ⟨1, by simp⟩ ∈ hermitianSosCone G := by
      refine (orderUnit_archimedean_iff (one_isOrderUnit_hermitian G) ⟨x, hx⟩).mpr fun ψ hψ ↦ ?_
      let symMap : MonoidAlgebra ℝ G →ₗ[ℝ] hermitianSubspace G :=
        { toFun := fun a ↦ ⟨(1 / 2 : ℝ) • (a + star a), by simp [star_add, add_comm]⟩
          map_add' := fun a b ↦ Subtype.ext <| by simp [star_add, smul_add]; abel
          map_smul' := fun r a ↦ Subtype.ext <| by simp [star_smul, smul_add, smul_smul, mul_comm] }
      let φ : MonoidAlgebra ℝ G →ₗ[ℝ] ℝ := ψ.comp symMap
      have hφ_herm : ∀ y : hermitianSubspace G, φ y = ψ y := fun ⟨y, hy⟩ ↦ by
        change ψ ⟨(1 / 2 : ℝ) • (y + star y), _⟩ = ψ ⟨y, hy⟩
        congr 1; apply Subtype.ext; have hy_sa : star y = y := hy
        change (1 / 2 : ℝ) • (y + star y) = y
        rw [hy_sa, ← two_smul ℝ y, smul_smul,
          one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul]
      have hφ_sa : ∀ a, φ (star a) = φ a := fun a ↦ by
        change ψ ⟨(1 / 2 : ℝ) • (star a + star (star a)), _⟩ = ψ ⟨(1 / 2 : ℝ) • (a + star a), _⟩
        congr 1; apply Subtype.ext
        change (1 / 2 : ℝ) • (star a + star (star a)) = (1 / 2 : ℝ) • (a + star a)
        rw [star_star, add_comm]
      have hφ_pos : ∀ a, 0 ≤ φ (star a * a) := fun a ↦ by
        have hsa : star (star a * a) = star a * a := by simp [star_mul]
        rw [hφ_herm ⟨star a * a, hsa⟩]; exact hψ ⟨star a * a, hsa⟩ (star_mul_self_mem_sosCone a)
      let f : G → ℂ := fun g ↦ (φ (MonoidAlgebra.single g 1) : ℂ)
      have hpsd : (Matrix.of fun g h : G ↦ f (g⁻¹ * h)).PosSemidef :=
        posSemidef_of_sos_functional φ hφ_sa hφ_pos
      let π := hpsd.gnsRepresentation; have hπ := hpsd.isUnitary_gnsRepresentation
      let ξ := hpsd.gnsVector 1
      have hinner_nonneg :
          0 ≤ ⟪ξ, CStarAlgebra.fullGroupCStarRep π hπ
            (CStarAlgebra.realToFullGroupCStar G x) ξ⟫_ℂ :=
        (CStarAlgebra.FullGroupCStar.nonneg_iff_forall_unitary_rep_inner _).mp hnonneg
          hpsd.gnsSpace π hπ ξ
      rw [fullGroupCStarRep_inner_realToFullGroupCStar π hπ ξ φ
          (fun g ↦ hpsd.inner_gnsVector_one_gnsRepresentation g) x,
        Complex.nonneg_iff] at hinner_nonneg
      rw [← hφ_herm ⟨x, hx⟩]; exact hinner_nonneg.1
    exact fun ε hε ↦ hgoal ε hε

end RealSOS

/-! ### Combinatorial Laplacian and Real Augmentation Ideal -/

section LaplacianAndAugmentation

variable {G : Type u} [Group G]

/-- The **combinatorial Laplacian** associated to a finite subset `S : Finset G`:
$$\Delta_S = \frac{1}{2} \sum_{s \in S} (1 - s)^*(1 - s) \in \mathbb{R}[G].$$ -/
def combinatorialLaplacian (S : Finset G) : MonoidAlgebra ℝ G :=
  (1 / 2 : ℝ) • ∑ s ∈ S,
    star (1 - MonoidAlgebra.single s (1 : ℝ)) * (1 - MonoidAlgebra.single s (1 : ℝ))

/-- Definitional formula for `combinatorialLaplacian S`. -/
theorem combinatorialLaplacian_def (S : Finset G) :
    combinatorialLaplacian S = (1 / 2 : ℝ) • ∑ s ∈ S,
      star (1 - MonoidAlgebra.single s (1 : ℝ)) * (1 - MonoidAlgebra.single s (1 : ℝ)) := rfl

/-- The combinatorial Laplacian belongs to `sosCone G`. -/
theorem combinatorialLaplacian_mem_sosCone (S : Finset G) : combinatorialLaplacian S ∈ sosCone G :=
  (sosCone G).smul_mem (by norm_num : (0 : ℝ) < 1 / 2)
    (sum_mem_sosCone S fun _ _ ↦ star_mul_self_mem_sosCone _)

/-- The combinatorial Laplacian is self-adjoint. -/
@[simp] theorem star_combinatorialLaplacian (S : Finset G) :
    star (combinatorialLaplacian S) = combinatorialLaplacian S :=
  star_eq_self_of_mem_sosCone (combinatorialLaplacian_mem_sosCone S)

/-- For a symmetric finite set `S` (`∀ s ∈ S, s⁻¹ ∈ S`), the combinatorial Laplacian expands as
$\Delta_S = |S| \cdot 1 - \sum_{s \in S} s$. -/
theorem combinatorialLaplacian_eq_sub_sum {S : Finset G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    combinatorialLaplacian S =
      (S.card : ℝ) • (1 : MonoidAlgebra ℝ G) - ∑ s ∈ S, MonoidAlgebra.single s 1 := by
  have hinv_sum : ∑ s ∈ S, MonoidAlgebra.single s⁻¹ (1 : ℝ) =
      ∑ s ∈ S, MonoidAlgebra.single s (1 : ℝ) :=
    Finset.sum_bij (fun s _ ↦ s⁻¹) (fun s hs ↦ hS s hs) (fun _ _ _ _ h ↦ inv_injective h)
      (fun s hs ↦ ⟨s⁻¹, hS s hs, inv_inv s⟩) (fun _ _ ↦ rfl)
  rw [combinatorialLaplacian_def]
  simp_rw [star_one_sub_single_mul_self, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hinv_sum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    ← two_smul ℝ (∑ s ∈ S, MonoidAlgebra.single s (1 : ℝ)), smul_sub, smul_smul]
  rw [show (1 / 2 : ℝ) * ((S.card : ℝ) * 2) = (S.card : ℝ) by ring,
    show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_smul]

/-- Quadratic form of the combinatorial Laplacian under any unitary representation `π` on a
complex Hilbert space `H`:
$$\mathrm{Re}\langle v, \pi(\Delta_S) v\rangle = \frac{1}{2}\sum_{s \in S} \|v - \pi(s) v\|^2.$$ -/
theorem re_inner_fullGroupCStarRep_combinatorialLaplacian {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (S : Finset G) (v : H) :
    (⟪v, CStarAlgebra.fullGroupCStarRep π hπ
        (CStarAlgebra.realToFullGroupCStar G (combinatorialLaplacian S)) v⟫_ℂ).re =
      (1 / 2 : ℝ) * ∑ s ∈ S, ‖v - π s v‖ ^ 2 := by
  let Φ : MonoidAlgebra ℝ G →⋆ₐ[ℝ] (H →L[ℂ] H) :=
    { toFun := fun a ↦ CStarAlgebra.fullGroupCStarRep π hπ (CStarAlgebra.realToFullGroupCStar G a)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp only [map_mul]
      map_zero' := by simp
      map_add' := fun a b ↦ by simp only [map_add]
      commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
      map_star' := fun a ↦ by simp only [map_star] }
  have hterm (s : G) :
      ⟪v, Φ (star (1 - MonoidAlgebra.single s (1 : ℝ)) *
          (1 - MonoidAlgebra.single s (1 : ℝ))) v⟫_ℂ = ((‖v - π s v‖ ^ 2 : ℝ) : ℂ) := by
    have hmap : Φ (1 - MonoidAlgebra.single s (1 : ℝ)) v = v - π s v := by
      simp [Φ, CStarAlgebra.fullGroupCStarRep_realToFullGroupCStar_single]
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hmap, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsum : ⟪v, Φ (combinatorialLaplacian S) v⟫_ℂ =
      ((1 / 2 : ℝ) : ℂ) * ∑ s ∈ S, ((‖v - π s v‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪v, Φ ((1 / 2 : ℝ) • ∑ s ∈ S,
      star (1 - MonoidAlgebra.single s (1 : ℝ)) * (1 - MonoidAlgebra.single s (1 : ℝ))) v⟫_ℂ = _
    rw [map_smul, map_sum, smul_apply, sum_apply, ← Complex.coe_smul, inner_smul_right, inner_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ hterm s
  change (⟪v, Φ (combinatorialLaplacian S) v⟫_ℂ).re = _
  rw [hsum, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]

variable (G) in
/-- The **real augmentation ideal** $I[G] = \ker(\varepsilon : \mathbb{R}[G] \to \mathbb{R})$. -/
def realAugIdeal : Submodule ℝ (MonoidAlgebra ℝ G) :=
  LinearMap.ker (MonoidAlgebra.augmentationLinearMap ℝ G)

variable (G) in
/-- Definitional formula for `realAugIdeal G`. -/
theorem realAugIdeal_def :
    realAugIdeal G = LinearMap.ker (MonoidAlgebra.augmentationLinearMap ℝ G) := rfl

/-- Membership criterion for `realAugIdeal G`. -/
@[simp, grind =] theorem mem_realAugIdeal_iff {x : MonoidAlgebra ℝ G} :
    x ∈ realAugIdeal G ↔ MonoidAlgebra.augmentation ℝ G x = 0 := by
  change MonoidAlgebra.augmentationLinearMap ℝ G x = 0 ↔ _
  rw [MonoidAlgebra.augmentationLinearMap_apply]

/-- Every element `1 - single g 1` lies in `realAugIdeal G`. -/
theorem one_sub_single_mem_realAugIdeal (g : G) :
    (1 : MonoidAlgebra ℝ G) - MonoidAlgebra.single g 1 ∈ realAugIdeal G := by
  simp [mem_realAugIdeal_iff]

/-- The real augmentation ideal is closed under left multiplication by any element of `ℝ[G]`. -/
theorem mul_mem_realAugIdeal_left (a : MonoidAlgebra ℝ G) {x : MonoidAlgebra ℝ G}
    (hx : x ∈ realAugIdeal G) : a * x ∈ realAugIdeal G := by
  rw [mem_realAugIdeal_iff, map_mul, mem_realAugIdeal_iff.mp hx, mul_zero]

/-- The real augmentation ideal is closed under right multiplication by any element of `ℝ[G]`. -/
theorem mul_mem_realAugIdeal_right {x : MonoidAlgebra ℝ G} (hx : x ∈ realAugIdeal G)
    (a : MonoidAlgebra ℝ G) : x * a ∈ realAugIdeal G := by
  rw [mem_realAugIdeal_iff, map_mul, mem_realAugIdeal_iff.mp hx, zero_mul]

/-- The augmentation homomorphism is `star`-invariant on `MonoidAlgebra ℝ G`. -/
@[simp] theorem augmentation_star (x : MonoidAlgebra ℝ G) :
    MonoidAlgebra.augmentation ℝ G (star x) = MonoidAlgebra.augmentation ℝ G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [star_add, hx, hy]
  | single g r => simp

/-- The real augmentation ideal is closed under `star`. -/
theorem star_mem_realAugIdeal {x : MonoidAlgebra ℝ G} (hx : x ∈ realAugIdeal G) :
    star x ∈ realAugIdeal G := by
  rw [mem_realAugIdeal_iff, augmentation_star]; exact mem_realAugIdeal_iff.mp hx

/-- Every element of `realAugIdeal G` is a finite linear combination of `1 - single g 1`. -/
theorem eq_sum_one_sub_single_of_mem_realAugIdeal {x : MonoidAlgebra ℝ G}
    (hx : x ∈ realAugIdeal G) :
    x = ∑ g ∈ x.coeff.support,
      (-x.coeff g) • ((1 : MonoidAlgebra ℝ G) - MonoidAlgebra.single g 1) := by
  have hcoeff_sum : ∑ g ∈ x.coeff.support, x.coeff g = 0 := by
    have h := mem_realAugIdeal_iff.mp hx
    conv_lhs at h => rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum, map_sum]
    simpa only [MonoidAlgebra.augmentation_single] using h
  have hxsum : x = ∑ g ∈ x.coeff.support, x.coeff g • MonoidAlgebra.single g (1 : ℝ) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.sum_neg_distrib,
    hcoeff_sum, neg_zero, zero_smul, zero_sub, neg_smul, neg_neg]
  exact hxsum

variable (G) in
/-- The cone $\Sigma^2 I[G]$ of finite sums of hermitian squares `star a * a` with
`a ∈ realAugIdeal G`. -/
def augSosCone : ConvexCone ℝ (MonoidAlgebra ℝ G) where
  carrier := {x | ∃ (n : ℕ) (f : Fin n → MonoidAlgebra ℝ G),
    (∀ i, f i ∈ realAugIdeal G) ∧ x = ∑ i, star (f i) * f i}
  smul_mem' := by
    rintro c hc _ ⟨n, f, hf, rfl⟩
    refine ⟨n, fun i ↦ Real.sqrt c • f i, fun i ↦ (realAugIdeal G).smul_mem _ (hf i), ?_⟩
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [star_smul, star_trivial (Real.sqrt c), smul_mul_smul_comm, Real.mul_self_sqrt hc.le]
  add_mem' := by
    rintro _ ⟨n, f, hf, rfl⟩ _ ⟨m, g, hg, rfl⟩
    refine ⟨n + m, Fin.append f g, ?_, ?_⟩
    · intro k; refine Fin.addCases ?_ ?_ k
      · intro i; simpa [Fin.append_left] using hf i
      · intro j; simpa [Fin.append_right] using hg j
    · rw [Fin.sum_univ_add]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_right]

variable (G) in
/-- Definitional carrier of `augSosCone G`. -/
theorem augSosCone_def : (augSosCone G : Set (MonoidAlgebra ℝ G)) =
    {x | ∃ (n : ℕ) (f : Fin n → MonoidAlgebra ℝ G),
      (∀ i, f i ∈ realAugIdeal G) ∧ x = ∑ i, star (f i) * f i} := rfl

/-- Zero belongs to `augSosCone G`. -/
@[simp] theorem zero_mem_augSosCone : (0 : MonoidAlgebra ℝ G) ∈ augSosCone G :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩

/-- Every square `star a * a` with `a ∈ realAugIdeal G` belongs to `augSosCone G`. -/
theorem star_mul_self_mem_augSosCone {a : MonoidAlgebra ℝ G} (ha : a ∈ realAugIdeal G) :
    star a * a ∈ augSosCone G := ⟨1, fun _ ↦ a, fun _ ↦ ha, by simp⟩

/-- A finite sum of elements in `augSosCone G` belongs to `augSosCone G`. -/
theorem sum_mem_augSosCone {ι : Type*} (s : Finset ι) {f : ι → MonoidAlgebra ℝ G}
    (hf : ∀ i ∈ s, f i ∈ augSosCone G) : ∑ i ∈ s, f i ∈ augSosCone G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (augSosCone G).add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Characterization of $\Sigma^2 I[G]$**: an element lies in `augSosCone G` if and only if it
lies in both `realAugIdeal G` and `sosCone G`. -/
theorem mem_augSosCone_iff {x : MonoidAlgebra ℝ G} :
    x ∈ augSosCone G ↔ x ∈ realAugIdeal G ∧ x ∈ sosCone G := by
  refine ⟨fun ⟨n, f, hf, h⟩ ↦
      ⟨h ▸ (realAugIdeal G).sum_mem fun i _ ↦ mul_mem_realAugIdeal_left _ (hf i), ⟨n, f, h⟩⟩,
    fun ⟨hxI, n, f, h⟩ ↦ ⟨n, f, fun i ↦ ?_, h⟩⟩
  have haug : ∑ j : Fin n, (MonoidAlgebra.augmentation ℝ G (f j)) ^ 2 = 0 := by
    have h0 := mem_realAugIdeal_iff.mp hxI; rw [h, map_sum] at h0
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, augmentation_star, sq]).symm.trans h0
  exact mem_realAugIdeal_iff.mpr (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp haug i (Finset.mem_univ i)))

/-- The combinatorial Laplacian belongs to `augSosCone G`. -/
theorem combinatorialLaplacian_mem_augSosCone (S : Finset G) :
    combinatorialLaplacian S ∈ augSosCone G :=
  (augSosCone G).smul_mem (by norm_num : (0 : ℝ) < 1 / 2)
    (sum_mem_augSosCone S fun s _ ↦
      star_mul_self_mem_augSosCone (one_sub_single_mem_realAugIdeal s))

/-- The combinatorial Laplacian belongs to `realAugIdeal G`. -/
theorem combinatorialLaplacian_mem_realAugIdeal (S : Finset G) :
    combinatorialLaplacian S ∈ realAugIdeal G :=
  (mem_augSosCone_iff.mp (combinatorialLaplacian_mem_augSosCone S)).1

variable (G) in
/-- The real subspace $I[G]^{\mathrm{her}}$ of hermitian elements of the augmentation ideal. -/
def hermitianAugIdeal : Submodule ℝ (MonoidAlgebra ℝ G) := realAugIdeal G ⊓ hermitianSubspace G

variable (G) in
/-- The cone $\Sigma^2 I[G]$ inside `hermitianAugIdeal G`. -/
def hermitianAugSosCone : ConvexCone ℝ (hermitianAugIdeal G) :=
  (augSosCone G).comap (hermitianAugIdeal G).subtype

/-- Membership in `hermitianAugIdeal G` reduces to membership in `realAugIdeal G` and
self-adjointness. -/
@[simp, grind =] theorem mem_hermitianAugIdeal_iff {x : MonoidAlgebra ℝ G} :
    x ∈ hermitianAugIdeal G ↔ x ∈ realAugIdeal G ∧ star x = x := Iff.rfl

/-- Membership in `hermitianAugSosCone G` reduces to membership in `augSosCone G`. -/
@[simp, grind =] theorem mem_hermitianAugSosCone_iff {x : hermitianAugIdeal G} :
    x ∈ hermitianAugSosCone G ↔ (x : MonoidAlgebra ℝ G) ∈ augSosCone G := Iff.rfl

private lemma one_sub_single_mul_le_augSos {g h : G} :
    (2 : ℝ) • (star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ)) +
      star (1 - MonoidAlgebra.single h (1 : ℝ)) * (1 - MonoidAlgebra.single h (1 : ℝ))) -
      star (1 - MonoidAlgebra.single (g * h) (1 : ℝ)) *
        (1 - MonoidAlgebra.single (g * h) (1 : ℝ)) ∈ augSosCone G := by
  let a : MonoidAlgebra ℝ G := 1 - MonoidAlgebra.single g 1
  let b : MonoidAlgebra ℝ G := MonoidAlgebra.single g 1 * (1 - MonoidAlgebra.single h 1)
  have hab : a + b = 1 - MonoidAlgebra.single (g * h) 1 := by
    simp only [a, b, mul_sub, mul_one, MonoidAlgebra.single_mul_single]; abel
  have hbb : star b * b =
      star (1 - MonoidAlgebra.single h (1 : ℝ)) * (1 - MonoidAlgebra.single h (1 : ℝ)) := by
    simp only [b, star_mul, MonoidAlgebra.star_single_of_group, star_one, mul_assoc]
    rw [← mul_assoc (MonoidAlgebra.single g⁻¹ (1 : ℝ)) (MonoidAlgebra.single g (1 : ℝ)),
      MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def, one_mul]
  have hpar :
      (2 : ℝ) • (star a * a + star b * b) - star (a + b) * (a + b) = star (a - b) * (a - b) := by
    simp only [star_add, star_sub, mul_add, add_mul, mul_sub, sub_mul, two_smul]; abel
  rw [← hbb, ← hab, hpar]
  exact star_mul_self_mem_augSosCone ((realAugIdeal G).sub_mem (one_sub_single_mem_realAugIdeal g)
    (mul_mem_realAugIdeal_left _ (one_sub_single_mem_realAugIdeal h)))

private lemma one_sub_single_le_laplacian {S : Finset G}
    (hSgen : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ C > (0 : ℝ),
      C • combinatorialLaplacian S -
        star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ)) ∈
        augSosCone G := by
  classical
  refine Subgroup.closure_induction (p := fun g _ ↦ ∃ C > (0 : ℝ),
      C • combinatorialLaplacian S -
        star (1 - MonoidAlgebra.single g (1 : ℝ)) *
          (1 - MonoidAlgebra.single g (1 : ℝ)) ∈ augSosCone G)
    ?_ ?_ ?_ ?_ (hSgen ▸ Subgroup.mem_top g)
  · intro s hs; refine ⟨2, by norm_num, ?_⟩
    rw [show (2 : ℝ) • combinatorialLaplacian S -
        star (1 - MonoidAlgebra.single s (1 : ℝ)) * (1 - MonoidAlgebra.single s (1 : ℝ)) =
        ∑ t ∈ S.erase s, star (1 - MonoidAlgebra.single t (1 : ℝ)) *
          (1 - MonoidAlgebra.single t (1 : ℝ)) by
      rw [combinatorialLaplacian_def, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      rw [← Finset.add_sum_erase S _ hs]; abel]
    exact sum_mem_augSosCone _ fun t _ ↦
      star_mul_self_mem_augSosCone (one_sub_single_mem_realAugIdeal t)
  · refine ⟨1, one_pos, ?_⟩
    rw [show (1 : MonoidAlgebra ℝ G) - MonoidAlgebra.single 1 1 = 0 by
      rw [MonoidAlgebra.one_def, sub_self], mul_zero, sub_zero, one_smul]
    exact combinatorialLaplacian_mem_augSosCone S
  · rintro a b _ _ ⟨Ca, hCa, ha⟩ ⟨Cb, hCb, hb⟩
    refine ⟨2 * (Ca + Cb), by positivity, ?_⟩
    rw [show (2 * (Ca + Cb)) • combinatorialLaplacian S -
        star (1 - MonoidAlgebra.single (a * b) (1 : ℝ)) *
          (1 - MonoidAlgebra.single (a * b) (1 : ℝ)) =
      (2 : ℝ) • (Ca • combinatorialLaplacian S -
          star (1 - MonoidAlgebra.single a (1 : ℝ)) * (1 - MonoidAlgebra.single a (1 : ℝ))) +
      (2 : ℝ) • (Cb • combinatorialLaplacian S -
          star (1 - MonoidAlgebra.single b (1 : ℝ)) * (1 - MonoidAlgebra.single b (1 : ℝ))) +
      ((2 : ℝ) • (star (1 - MonoidAlgebra.single a (1 : ℝ)) * (1 - MonoidAlgebra.single a (1 : ℝ)) +
          star (1 - MonoidAlgebra.single b (1 : ℝ)) * (1 - MonoidAlgebra.single b (1 : ℝ))) -
        star (1 - MonoidAlgebra.single (a * b) (1 : ℝ)) *
          (1 - MonoidAlgebra.single (a * b) (1 : ℝ))) by
      simp only [smul_sub, smul_add, smul_smul, mul_add, add_smul]; abel]
    exact (augSosCone G).add_mem
      ((augSosCone G).add_mem ((augSosCone G).smul_mem (by norm_num) ha)
        ((augSosCone G).smul_mem (by norm_num) hb)) one_sub_single_mul_le_augSos
  · rintro a _ ⟨Ca, hCa, ha⟩; refine ⟨Ca, hCa, ?_⟩
    rwa [show star (1 - MonoidAlgebra.single a⁻¹ (1 : ℝ)) * (1 - MonoidAlgebra.single a⁻¹ (1 : ℝ)) =
      star (1 - MonoidAlgebra.single a (1 : ℝ)) * (1 - MonoidAlgebra.single a (1 : ℝ)) by
      rw [star_one_sub_single_mul_self, star_one_sub_single_mul_self, inv_inv, add_comm]]

/-- **Order-unit property of the combinatorial Laplacian**: if `S : Finset G` is a finite
generating set of `G`, then `combinatorialLaplacian S` is an order unit for the augmentation
sum-of-squares cone `hermitianAugSosCone G` inside `hermitianAugIdeal G`. -/
theorem combinatorialLaplacian_isOrderUnit_augIdeal {S : Finset G}
    (hSgen : Subgroup.closure (S : Set G) = ⊤) :
    IsOrderUnit (hermitianAugSosCone G)
      ⟨combinatorialLaplacian S,
        combinatorialLaplacian_mem_realAugIdeal S, star_combinatorialLaplacian S⟩ := by
  classical
  refine ⟨combinatorialLaplacian_mem_augSosCone S, fun ⟨x, hxI, hxsa⟩ ↦ ?_⟩
  have hx_eq : x = ∑ g ∈ x.coeff.support,
      (-(1 / 2 : ℝ) * x.coeff g) •
        (star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ))) := by
    have h1 := eq_sum_one_sub_single_of_mem_realAugIdeal hxI
    have h2 : star x = ∑ g ∈ x.coeff.support,
        (-x.coeff g) • ((1 : MonoidAlgebra ℝ G) - MonoidAlgebra.single g⁻¹ 1) := by
      conv_lhs => rw [h1]; rw [star_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by simp [star_smul, star_sub]
    have hsum : (2 : ℝ) • x = ∑ g ∈ x.coeff.support, (-x.coeff g) •
        (star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ))) := by
      rw [two_smul]; conv_lhs => lhs; rw [h1]
      conv_lhs => rhs; rw [← hxsa, h2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← smul_add, star_one_sub_single_mul_self, two_smul]; congr 1; abel
    have hhalf := congrArg ((1 / 2 : ℝ) • ·) hsum
    rw [smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_smul,
      Finset.smul_sum] at hhalf
    conv_lhs => rw [hhalf]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [smul_smul]; congr 1; ring
  choose C hCpos hCmem using fun g ↦ one_sub_single_le_laplacian hSgen g
  let R : ℝ := 1 + ∑ g ∈ x.coeff.support, |(1 / 2 : ℝ) * x.coeff g| * C g
  have hRpos : 0 < R := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun g _ ↦ mul_nonneg (abs_nonneg _) (hCpos g).le)
  have hbound (sgn : ℝ) (hsgn : |sgn| = 1) :
      R • combinatorialLaplacian S - sgn • x ∈ augSosCone G := by
    have hxs : sgn • x = ∑ g ∈ x.coeff.support, (sgn * (-(1 / 2 : ℝ) * x.coeff g)) •
        (star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ))) := by
      conv_lhs => rw [hx_eq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ smul_smul _ _ _
    rw [show R • combinatorialLaplacian S - sgn • x =
        combinatorialLaplacian S + ∑ g ∈ x.coeff.support,
          ((|(1 / 2 : ℝ) * x.coeff g| * C g) • combinatorialLaplacian S -
            (sgn * (-(1 / 2 : ℝ) * x.coeff g)) •
              (star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ)))) by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hxs]
      simp only [R, add_smul, one_smul]; abel]
    refine (augSosCone G).add_mem (combinatorialLaplacian_mem_augSosCone S)
      (sum_mem_augSosCone _ fun g _ ↦ ?_)
    let a := sgn * (-(1 / 2 : ℝ) * x.coeff g)
    have hdiff : 0 ≤ |(1 / 2 : ℝ) * x.coeff g| - a := sub_nonneg.mpr <|
      (by simp only [a, abs_mul, hsgn, one_mul, neg_mul, abs_neg] :
        |a| = |(1 / 2 : ℝ) * x.coeff g|) ▸ le_abs_self a
    rw [show (|(1 / 2 : ℝ) * x.coeff g| * C g) • combinatorialLaplacian S -
          a • (star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ))) =
        |(1 / 2 : ℝ) * x.coeff g| • (C g • combinatorialLaplacian S -
          star (1 - MonoidAlgebra.single g (1 : ℝ)) * (1 - MonoidAlgebra.single g (1 : ℝ))) +
        (|(1 / 2 : ℝ) * x.coeff g| - a) • (star (1 - MonoidAlgebra.single g (1 : ℝ)) *
          (1 - MonoidAlgebra.single g (1 : ℝ))) by simp only [smul_sub, smul_smul, sub_smul]; abel]
    refine (augSosCone G).add_mem ?_ ?_
    · rcases eq_or_lt_of_le (abs_nonneg ((1 / 2 : ℝ) * x.coeff g)) with h0 | hpos
      · rw [← h0, zero_smul]; exact zero_mem_augSosCone
      · exact (augSosCone G).smul_mem hpos (hCmem g)
    · rcases eq_or_lt_of_le hdiff with h0 | hpos
      · rw [← h0, zero_smul]; exact zero_mem_augSosCone
      · exact (augSosCone G).smul_mem hpos
          (star_mul_self_mem_augSosCone (one_sub_single_mem_realAugIdeal g))
  exact ⟨R, hRpos, by simpa using hbound 1 (by norm_num),
    by simpa [neg_one_smul, sub_neg_eq_add] using hbound (-1) (by norm_num)⟩

end LaplacianAndAugmentation

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive and negative witnesses for `IsOrderUnit`: in `ℝ`, `1` is an order unit for
`ConvexCone.strictlyPositive ℝ ℝ`, while `0` is not. -/
theorem orderUnit_witness_real :
    IsOrderUnit (ConvexCone.strictlyPositive ℝ ℝ) (1 : ℝ) ∧
    ¬ IsOrderUnit (ConvexCone.strictlyPositive ℝ ℝ) (0 : ℝ) := by
  refine ⟨⟨ConvexCone.mem_strictlyPositive.mpr one_pos, fun x ↦ ⟨|x| + 1, by positivity, ?_, ?_⟩⟩,
    fun h ↦ ?_⟩
  · refine ConvexCone.mem_strictlyPositive.mpr ?_
    rw [smul_eq_mul, mul_one]; linarith [le_abs_self x]
  · refine ConvexCone.mem_strictlyPositive.mpr ?_
    rw [smul_eq_mul, mul_one]; linarith [neg_le_abs x]
  · exact lt_irrefl (0 : ℝ) (ConvexCone.mem_strictlyPositive.mp h.1)

/-- Concrete positive and negative witnesses for `sosCone` and `archimedeanSosClosure` on
`Multiplicative (ZMod 2)`: `1 + u` belongs to `sosCone` (hence `archimedeanSosClosure`), while the
hermitian generator `u` does not belong to `archimedeanSosClosure`. -/
theorem zmodTwo_sos_witnesses :
    let u : MonoidAlgebra ℝ (Multiplicative (ZMod 2)) :=
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1
    ((1 : MonoidAlgebra ℝ (Multiplicative (ZMod 2))) + u ∈ sosCone (Multiplicative (ZMod 2)) ∧
      (1 : MonoidAlgebra ℝ (Multiplicative (ZMod 2))) + u ∈
        archimedeanSosClosure (Multiplicative (ZMod 2))) ∧
    (star u = u ∧ u ∉ archimedeanSosClosure (Multiplicative (ZMod 2))) := by
  intro u
  have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) :=
    Multiplicative.toAdd.injective (by decide)
  have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    Multiplicative.toAdd.injective (by decide)
  have hstar_u : star u = u := by simp only [u, MonoidAlgebra.star_single_of_group, star_one, hinv]
  have hpos_mem : (1 : MonoidAlgebra ℝ (Multiplicative (ZMod 2))) + u ∈
      sosCone (Multiplicative (ZMod 2)) := by
    have heq : (1 / 2 : ℝ) • (star (1 + u) * (1 + u)) = 1 + u := by
      have hu2 : u * u = 1 := by
        simp only [u, MonoidAlgebra.single_mul_single, hsq, mul_one, ← MonoidAlgebra.one_def]
      rw [star_add, star_one, hstar_u, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hu2,
        show (1 : MonoidAlgebra ℝ (Multiplicative (ZMod 2))) + u + (u + 1) = (2 : ℝ) • (1 + u) by
          rw [two_smul]; abel, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    rw [← heq]; exact (sosCone _).smul_mem (by norm_num) (star_mul_self_mem_sosCone (1 + u))
  refine ⟨⟨hpos_mem, ⟨star_eq_self_of_mem_sosCone hpos_mem, fun ε hε ↦
      (sosCone _).add_mem hpos_mem ((sosCone _).smul_mem hε one_mem_sosCone)⟩⟩,
    hstar_u, fun hmem ↦ ?_⟩
  have hnonneg := (mem_archimedeanSosClosure_iff_nonneg_fullGroupCStar hstar_u).mp hmem
  have hu_eq : CStarAlgebra.realToFullGroupCStar (Multiplicative (ZMod 2)) u =
      CStarAlgebra.zmodTwoSelfAdjointGen := by
    rw [CStarAlgebra.zmodTwoSelfAdjointGen_def, CStarAlgebra.realToFullGroupCStar_single,
      Complex.ofReal_one, one_smul]
  rw [hu_eq] at hnonneg
  exact CStarAlgebra.zmodTwoSelfAdjointGen_isSelfAdjoint_and_not_nonneg.2 hnonneg

end Witnesses

end GroupAlgebraSOS

end
