/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Convex.Cone.Basic
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Toric Cartier Support Functions, Convexity, and Support Polyhedra

Torus-invariant Cartier divisors on a finite toric fan `Φ` in an integral lattice `i : N →+ V`
(`TauCeti.Toric.Fan i`): full-dimensional cone covers on complete fans, piecewise-linear support
functions (`PaperLib.Toric.Fan.ToricCartierDivisor.supportFun` and `globalSupportFun`),
support-function quotient groups (`PaperLib.Toric.Fan.ToricSupportGroup`), support polyhedra and
integral support sets (`supportPolyhedron` and `integralSupportSet`), the four-way sublinearity
and convexity equivalence (`isConvexSupport_tfae`), convex-hull/upper-envelope/Minkowski-sum
identities, strict-convexity extreme-point vertex bijection and normal-cone recovery, and
`projectiveLineFan` Fubini–Study potentials. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Toric.Fan.fullDimCones`, `PaperLib.Toric.Fan.ToricCartierDivisor.fullDimConesFinset`:
  full-dimensional cones `σ ∈ Φ.cones` with `Submodule.span ℝ (σ : Set V) = ⊤`.
* `PaperLib.Toric.Fan.ToricCartierDivisor`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.supportFun`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.globalSupportFun`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.SupportEquiv`: torus-invariant Cartier data,
  piecewise-linear support functions, and support equivalence.
* `PaperLib.Toric.Fan.ToricSupportGroup`, `PaperLib.Toric.Fan.toToricSupportGroup`,
  `PaperLib.Toric.Fan.evalSupportGroup`, `PaperLib.Toric.Fan.principalCartier`,
  `PaperLib.Toric.Fan.principalSupportHom`: support-function quotient group and principal
  divisor homomorphism.
* `PaperLib.Toric.Fan.ToricCartierDivisor.supportPolyhedron`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.integralSupportSet`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.IsConvexSupport`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.IsStrictlyConvexSupport`: real and integral support
  polyhedra and convexity / strict-convexity predicates.
* `PaperLib.Toric.Fan.ToricCartierDivisor.IsStrictlyConvexSupport.fullDimConesEquivExtremePoints`:
  vertex bijection `Φ_full ≃ Ext(Δ(D))` under strict convexity.
* `PaperLib.Toric.projectiveLineCartier`: degree-`d` Cartier divisor on `projectiveLineFan`.

## Main results

* `PaperLib.Toric.IsLatticeRational.isClosed`, `PaperLib.Toric.IsToricCone.isClosed`: topological
  closedness of lattice-rational and toric cones in a Hausdorff real TVS.
* `PaperLib.Toric.Fan.iUnion_fullDimCones_eq_univ`, `PaperLib.Toric.Fan.fullDimCones_nonempty`,
  `PaperLib.Toric.Fan.exists_fullDimCone_isFaceOf`: full-dimensional cone cover and face
  containment for complete finite toric fans.
* `PaperLib.Toric.Fan.ToricCartierDivisor.continuous_supportFun`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.supportFun_smul`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.SupportEquiv.charOfCone_eq_of_mem_fullDimCones`,
  `PaperLib.Toric.Fan.principalSupportHom_injective`: continuity, positive homogeneity, class
  uniqueness on full cones, and injectivity of `principalSupportHom`.
* `PaperLib.Toric.Fan.ToricCartierDivisor.isCompact_supportPolyhedron`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.finite_integralSupportSet`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.isConvexSupport_tfae`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.supportPolyhedron_eq_convexHull_fullDimCones`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.supportPolyhedron_eq_convexHull_integralSupportSet`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.supportPolyhedron_add`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.globalSupportFun_eq_sup'_fullDimCones`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.globalSupportFun_eq_sup'_integralSupportSet`,
  `PaperLib.Toric.Fan.ToricCartierDivisor.exists_mem_supportPolyhedron_apply_eq`:
  compactness, finiteness, 4-way convexity TFAE, polytope/upper-envelope reconstruction, and
  Minkowski additivity.
* `Fan.ToricCartierDivisor.IsStrictlyConvexSupport.cone_eq_normalCone_integralSupportSet` and
  `Fan.ToricCartierDivisor.IsStrictlyConvexSupport.cone_eq_normalCone_supportPolyhedron`
  (in `PaperLib.Toric`): outer normal-cone recovery under strict convexity.
* `PaperLib.Toric.globalSupportFun_projectiveLineCartier_of_nonneg`,
  `PaperLib.Toric.isConvexSupport_projectiveLineCartier_iff`,
  `PaperLib.Toric.isStrictlyConvexSupport_projectiveLineCartier_iff`,
  `PaperLib.Toric.nontrivial_toricCartierDivisor_projectiveLineFan`: projective-line Fubini–Study
  potentials, degree convexity thresholds, and nontriviality.

## References

* W. Fulton, *Introduction to Toric Varieties* (1993), Annals of Mathematics Studies 131, §§3.3–3.4,
  ISBN 0-691-00049-2.
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties* (2011), Graduate Studies in
  Mathematics 124, Ch. 4, §§6.1–6.2, ISBN 978-0-8218-4819-7.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry* (2015), Graduate Studies in
  Mathematics 161, Ch. 6, ISBN 978-0-8218-5198-2.

## Tags

toric geometry, tropical geometry, Cartier divisor, support function, support polyhedron
-/

public section

open scoped Pointwise
open TauCeti.Toric

namespace PaperLib.Toric

section ClosedCone

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {i : N →+ V} {σ : PointedCone ℝ V}

/-- Every lattice-rational cone in a Hausdorff real TVS with an integral lattice is closed. -/
theorem IsLatticeRational.isClosed (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ) :
    IsClosed (σ : Set V) := by
  have _ := hi.finiteDimensional
  obtain ⟨s, hs⟩ := hσ.fg.cone_dualFG
  exact hs ▸ PointedCone.isClosed_dual fun f ↦ f.continuous_of_finiteDimensional

/-- Every toric cone in a Hausdorff real TVS with an integral lattice is closed. -/
theorem IsToricCone.isClosed (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    IsClosed (σ : Set V) :=
  IsLatticeRational.isClosed hi hσ.rational

end ClosedCone

namespace Fan

section FullDimCones

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-- The set of full-dimensional cones `σ ∈ Φ.cones` whose real linear span equals `⊤`. -/
def fullDimCones : Set (PointedCone ℝ V) :=
  {σ ∈ Φ.cones | Submodule.span ℝ (σ : Set V) = ⊤}

/-- Definitional unfolding of `PaperLib.Toric.Fan.fullDimCones`. -/
theorem fullDimCones_def :
    fullDimCones Φ = {σ ∈ Φ.cones | Submodule.span ℝ (σ : Set V) = ⊤} := (rfl)

/-- Membership characterization for `PaperLib.Toric.Fan.fullDimCones`. -/
@[simp, grind =] theorem mem_fullDimCones {σ : PointedCone ℝ V} :
    σ ∈ fullDimCones Φ ↔ σ ∈ Φ.cones ∧ Submodule.span ℝ (σ : Set V) = ⊤ := (Iff.rfl)

/-- A finite toric fan has only finitely many full-dimensional cones. -/
theorem finite_fullDimCones : (fullDimCones Φ).Finite :=
  Φ.finite_cones.subset fun _ hσ ↦ hσ.1

/-- Subtype finiteness instance for `fullDimCones Φ`. -/
instance instFiniteFullDimCones : Finite (fullDimCones Φ) :=
  (finite_fullDimCones Φ).to_subtype

/-- In a complete finite toric fan, the full-dimensional cones cover the ambient space `V`. -/
theorem iUnion_fullDimCones_eq_univ (hΦ : Φ.IsComplete) :
    (⋃ σ ∈ fullDimCones Φ, (σ : Set V)) = Set.univ := by
  classical
  ext v
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  -- Step 1: pick a vector `u` outside the linear spans of all non-full-dimensional cones of `Φ`.
  have : Finite {τ : Φ.cones // Submodule.span ℝ (τ.1 : Set V) ≠ ⊤} :=
    Finite.of_injective (fun x ↦ x.1) fun _ _ h ↦ Subtype.ext h
  obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun τ : {τ : Φ.cones // Submodule.span ℝ (τ.1 : Set V) ≠ ⊤} ↦
      Submodule.span ℝ (τ.1.1 : Set V))
    fun τ ↦ τ.2
  -- Step 2: apply completeness along `v + ((k + 1)⁻¹ • u)` and extract a pigeonhole fiber `σ₀`.
  choose σ_of hk_mem using fun k : ℕ ↦
    show ∃ σ : Φ.cones, v + ((k : ℝ) + 1)⁻¹ • u ∈ σ.1 from
      let ⟨σ, hσ, hk⟩ := Φ.isComplete_iff.mp hΦ (v + ((k : ℝ) + 1)⁻¹ • u)
      ⟨⟨σ, hσ⟩, hk⟩
  obtain ⟨σ₀, hinf⟩ := Finite.exists_infinite_fiber σ_of
  have hinf_set : {k : ℕ | σ_of k = σ₀}.Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨k₁, hk₁⟩ := hinf_set.nonempty
  obtain ⟨k₂, hk₂, hk_lt⟩ := hinf_set.exists_gt k₁
  have heq : (v + ((k₁ : ℝ) + 1)⁻¹ • u) - (v + ((k₂ : ℝ) + 1)⁻¹ • u) =
      (((k₁ : ℝ) + 1)⁻¹ - ((k₂ : ℝ) + 1)⁻¹) • u := by
    rw [sub_smul]; abel
  have hdiff : (((k₁ : ℝ) + 1)⁻¹ - ((k₂ : ℝ) + 1)⁻¹) • u ∈ Submodule.span ℝ (σ₀.1 : Set V) :=
    heq ▸ (Submodule.span ℝ (σ₀.1 : Set V)).sub_mem
      (Submodule.subset_span (hk₁ ▸ hk_mem k₁)) (Submodule.subset_span (hk₂ ▸ hk_mem k₂))
  have hc_ne : ((k₁ : ℝ) + 1)⁻¹ - ((k₂ : ℝ) + 1)⁻¹ ≠ 0 := fun hzero ↦ hk_lt.ne
    (Nat.cast_injective (by linarith [inv_injective (sub_eq_zero.mp hzero)] : (k₁ : ℝ) = k₂))
  have hu_mem : u ∈ Submodule.span ℝ (σ₀.1 : Set V) := by
    simpa [inv_smul_smul₀ hc_ne] using
      (Submodule.span ℝ (σ₀.1 : Set V)).smul_mem (((k₁ : ℝ) + 1)⁻¹ - ((k₂ : ℝ) + 1)⁻¹)⁻¹ hdiff
  have hspan_top : Submodule.span ℝ (σ₀.1 : Set V) = ⊤ := by
    by_contra hnot
    exact hu ⟨σ₀, hnot⟩ hu_mem
  -- Step 3: conclude `v ∈ σ₀` via algebraic bipolarity (`cone_dual_dual_flip_id`) and `k → ∞`.
  refine ⟨σ₀.1, ⟨σ₀.2, hspan_top⟩, ?_⟩
  rw [← (Φ.isToricCone σ₀.2).fg.cone_dual_dual_flip_id]
  intro f hf
  change 0 ≤ f v
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|f u| / ε)
  obtain ⟨k, hk_sigma, hk_ge⟩ := hinf_set.exists_gt N₀
  have hfk : 0 ≤ f (v + ((k : ℝ) + 1)⁻¹ • u) := hf (hk_sigma ▸ hk_mem k)
  rw [map_add, map_smul, smul_eq_mul] at hfk
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbound : ((k : ℝ) + 1)⁻¹ * f u ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hk_pos.le)).trans <| by
      rw [inv_mul_eq_div, div_le_iff₀ hk_pos]
      have hdiv := (div_lt_iff₀ hε).mp hN₀
      have hNk : (N₀ : ℝ) < k := Nat.cast_lt.mpr hk_ge
      nlinarith
  linarith

/-- Every point `v : V` lies in at least one full-dimensional cone of a complete fan. -/
theorem exists_mem_fullDimCones (hΦ : Φ.IsComplete) (v : V) : ∃ σ ∈ fullDimCones Φ, v ∈ σ :=
  let ⟨σ, hσ, hvσ⟩ := Set.mem_iUnion₂.mp
    ((iUnion_fullDimCones_eq_univ Φ hΦ).symm ▸ Set.mem_univ v)
  ⟨σ, hσ, hvσ⟩

/-- A complete finite toric fan has at least one full-dimensional cone. -/
theorem fullDimCones_nonempty (hΦ : Φ.IsComplete) : (fullDimCones Φ).Nonempty :=
  let ⟨σ, hσ, _⟩ := exists_mem_fullDimCones Φ hΦ 0
  ⟨σ, hσ⟩

/-- Every cone `τ ∈ Φ.cones` of a complete fan is a face of at least one `σ ∈ fullDimCones Φ`. -/
theorem exists_fullDimCone_isFaceOf (hΦ : Φ.IsComplete) {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones) :
    ∃ σ ∈ fullDimCones Φ, τ.IsFaceOf σ := by
  classical
  obtain ⟨s, hs⟩ := isLatticeRational_iff.mp (Φ.isToricCone hτ).rational
  have huτ : ∑ n ∈ s, i n ∈ τ :=
    hs ▸ Submodule.sum_mem _ fun n hn ↦ PointedCone.subset_hull ⟨n, hn, rfl⟩
  obtain ⟨σ, hσ_full, huσ⟩ := exists_mem_fullDimCones Φ hΦ (∑ n ∈ s, i n)
  have hτ_le : τ ≤ τ ⊓ σ := by
    conv_lhs => rw [hs]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, hn, rfl⟩
    exact (Φ.inf_isFaceOf_left hτ hσ_full.1).mem_of_sum_smul_mem (f := fun a : s ↦ i a.1)
      (c := fun _ ↦ (1 : ℝ)) (fun a ↦ hs ▸ PointedCone.subset_hull ⟨a.1, a.2, rfl⟩)
      (fun _ ↦ zero_le_one) (by simp [Finset.univ_eq_attach, Finset.sum_attach, huτ, huσ])
      ⟨n, hn⟩ zero_lt_one
  exact ⟨σ, hσ_full,
    (le_antisymm inf_le_left hτ_le : τ ⊓ σ = τ) ▸ Φ.inf_isFaceOf_right hτ hσ_full.1⟩

end FullDimCones

section Cartier

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A *torus-invariant Cartier divisor* on a finite toric fan `Φ` assigns an integral character
`charOfCone σ : N →+ ℤ` to each cone `σ : Φ.cones` agreeing along all cone inclusions `τ ≤ σ`. -/
@[ext] structure ToricCartierDivisor (Φ : Fan i) where
  /-- The local character `m_σ ∈ Hom(N, ℤ)` attached to each cone `σ ∈ Φ`. -/
  charOfCone : Φ.cones → (N →+ ℤ)
  /-- Compatibility of local real characters along cone inclusions `τ ≤ σ` in `Φ`. -/
  realCharacter_eq_of_le : ∀ ⦃τ σ : Φ.cones⦄, τ.1 ≤ σ.1 → ∀ v ∈ τ.1,
    Φ.lattice.realCharacter (charOfCone τ) v = Φ.lattice.realCharacter (charOfCone σ) v

end Cartier

namespace ToricCartierDivisor

section Basic

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}

/-- Local real characters of a Cartier divisor agree on intersections of cones. -/
theorem realCharacter_eq_on_inter (D : ToricCartierDivisor Φ) {σ₁ σ₂ : Φ.cones} {v : V}
    (hv₁ : v ∈ σ₁.1) (hv₂ : v ∈ σ₂.1) :
    Φ.lattice.realCharacter (D.charOfCone σ₁) v =
      Φ.lattice.realCharacter (D.charOfCone σ₂) v :=
  (D.realCharacter_eq_of_le (τ := σ₁ ⊓ σ₂) (σ := σ₁) inf_le_left v ⟨hv₁, hv₂⟩).symm.trans
    (D.realCharacter_eq_of_le (τ := σ₁ ⊓ σ₂) (σ := σ₂) inf_le_right v ⟨hv₁, hv₂⟩)

/-- Zero Cartier divisor. -/
instance instZero : Zero (ToricCartierDivisor Φ) :=
  ⟨⟨fun _ ↦ 0, fun _ _ _ _ _ ↦ rfl⟩⟩

/-- Pointwise sum of Cartier divisors. -/
instance instAdd : Add (ToricCartierDivisor Φ) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.charOfCone + D₂.charOfCone,
    fun _ _ h v hv ↦ by
      simp [D₁.realCharacter_eq_of_le h v hv, D₂.realCharacter_eq_of_le h v hv]⟩⟩

/-- Pointwise negation of Cartier divisors. -/
instance instNeg : Neg (ToricCartierDivisor Φ) :=
  ⟨fun D ↦ ⟨-D.charOfCone,
    fun _ _ h v hv ↦ by simp [D.realCharacter_eq_of_le h v hv]⟩⟩

/-- Pointwise difference of Cartier divisors. -/
instance instSub : Sub (ToricCartierDivisor Φ) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.charOfCone - D₂.charOfCone,
    fun _ _ h v hv ↦ by
      simp [D₁.realCharacter_eq_of_le h v hv, D₂.realCharacter_eq_of_le h v hv]⟩⟩

/-- Pointwise `ℕ`-multiple of a Cartier divisor. -/
instance instSMulNat : SMul ℕ (ToricCartierDivisor Φ) :=
  ⟨fun n D ↦ ⟨n • D.charOfCone,
    fun _ _ h v hv ↦ by simp [D.realCharacter_eq_of_le h v hv]⟩⟩

/-- Pointwise `ℤ`-multiple of a Cartier divisor. -/
instance instSMulInt : SMul ℤ (ToricCartierDivisor Φ) :=
  ⟨fun k D ↦ ⟨k • D.charOfCone,
    fun _ _ h v hv ↦ by simp [D.realCharacter_eq_of_le h v hv]⟩⟩

/-- Pointwise abelian group structure on torus-invariant Cartier divisors. -/
instance instAddCommGroup : AddCommGroup (ToricCartierDivisor Φ) :=
  Function.Injective.addCommGroup charOfCone (fun _ _ h ↦ ToricCartierDivisor.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Local character of the zero Cartier divisor vanishes on every cone. -/
@[simp, grind =] theorem zero_charOfCone (σ : Φ.cones) :
    (0 : ToricCartierDivisor Φ).charOfCone σ = 0 := (rfl)

/-- Local character of a sum of Cartier divisors adds pointwise. -/
@[simp, grind =] theorem add_charOfCone (D₁ D₂ : ToricCartierDivisor Φ) (σ : Φ.cones) :
    (D₁ + D₂).charOfCone σ = D₁.charOfCone σ + D₂.charOfCone σ := (rfl)

/-- Local character of a negated Cartier divisor negates pointwise. -/
@[simp, grind =] theorem neg_charOfCone (D : ToricCartierDivisor Φ) (σ : Φ.cones) :
    (-D).charOfCone σ = -D.charOfCone σ := (rfl)

/-- Local character of a difference of Cartier divisors subtracts pointwise. -/
@[simp, grind =] theorem sub_charOfCone (D₁ D₂ : ToricCartierDivisor Φ) (σ : Φ.cones) :
    (D₁ - D₂).charOfCone σ = D₁.charOfCone σ - D₂.charOfCone σ := (rfl)

/-- Local character of an `ℕ`-scaled Cartier divisor scales pointwise. -/
@[simp, grind =] theorem nsmul_charOfCone (n : ℕ) (D : ToricCartierDivisor Φ) (σ : Φ.cones) :
    (n • D).charOfCone σ = n • D.charOfCone σ := (rfl)

/-- Local character of a `ℤ`-scaled Cartier divisor scales pointwise. -/
@[simp, grind =] theorem zsmul_charOfCone (k : ℤ) (D : ToricCartierDivisor Φ) (σ : Φ.cones) :
    (k • D).charOfCone σ = k • D.charOfCone σ := (rfl)

/-- Piecewise-linear support function `ψ_D : |Φ| → ℝ` evaluating at `x ∈ σ` to `m_{σ,ℝ}(x)`
(convex tropical potential sign convention, opposite to Fulton's `-ψ_D`). -/
noncomputable def supportFun (D : ToricCartierDivisor Φ) (x : Φ.support) : ℝ :=
  let h := Φ.mem_support.mp x.2
  Φ.lattice.realCharacter (D.charOfCone ⟨h.choose, h.choose_spec.1⟩) x.1

/-- Definitional unfolding of `PaperLib.Toric.Fan.ToricCartierDivisor.supportFun`. -/
theorem supportFun_def (D : ToricCartierDivisor Φ) (x : Φ.support) : D.supportFun x =
    let h := Φ.mem_support.mp x.2
    Φ.lattice.realCharacter (D.charOfCone ⟨h.choose, h.choose_spec.1⟩) x.1 := (rfl)

/-- On any cone `σ` containing `x.1`, `D.supportFun x` equals `m_{σ,ℝ}(x.1)`. -/
theorem supportFun_eq_of_mem (D : ToricCartierDivisor Φ) {x : Φ.support} {σ : Φ.cones}
    (hx : x.1 ∈ σ.1) : D.supportFun x = Φ.lattice.realCharacter (D.charOfCone σ) x.1 :=
  let h := Φ.mem_support.mp x.2
  D.realCharacter_eq_on_inter h.choose_spec.2 hx

/-- The support function of the zero Cartier divisor vanishes identically on `Φ.support`. -/
@[simp, grind =] theorem supportFun_zero_divisor (x : Φ.support) :
    (0 : ToricCartierDivisor Φ).supportFun x = 0 :=
  let ⟨σ, hσ, hx⟩ := Φ.mem_support.mp x.2
  by simp [supportFun_eq_of_mem _ (σ := ⟨σ, hσ⟩) hx]

/-- Support functions add under addition of Cartier divisors. -/
@[simp, grind =] theorem supportFun_add (D₁ D₂ : ToricCartierDivisor Φ) (x : Φ.support) :
    (D₁ + D₂).supportFun x = D₁.supportFun x + D₂.supportFun x :=
  let ⟨σ, hσ, hx⟩ := Φ.mem_support.mp x.2
  by simp [supportFun_eq_of_mem _ (σ := ⟨σ, hσ⟩) hx]

/-- Support functions negate under negation of Cartier divisors. -/
@[simp, grind =] theorem supportFun_neg (D : ToricCartierDivisor Φ) (x : Φ.support) :
    (-D).supportFun x = -D.supportFun x :=
  let ⟨σ, hσ, hx⟩ := Φ.mem_support.mp x.2
  by simp [supportFun_eq_of_mem _ (σ := ⟨σ, hσ⟩) hx]

/-- Support functions subtract under subtraction of Cartier divisors. -/
@[simp, grind =] theorem supportFun_sub (D₁ D₂ : ToricCartierDivisor Φ) (x : Φ.support) :
    (D₁ - D₂).supportFun x = D₁.supportFun x - D₂.supportFun x :=
  let ⟨σ, hσ, hx⟩ := Φ.mem_support.mp x.2
  by simp [supportFun_eq_of_mem _ (σ := ⟨σ, hσ⟩) hx]

/-- Every Cartier support function vanishes at `0 ∈ Φ.support`. -/
@[simp] theorem supportFun_at_zero (D : ToricCartierDivisor Φ) (h0 : (0 : V) ∈ Φ.support) :
    D.supportFun ⟨0, h0⟩ = 0 := by
  obtain ⟨σ, hσ, hx⟩ := Φ.mem_support.mp h0
  rw [D.supportFun_eq_of_mem (x := ⟨0, h0⟩) (σ := ⟨σ, hσ⟩) hx, map_zero]

/-- Positive homogeneity of `D.supportFun` on `Φ.support` (`0 ≤ c`). -/
theorem supportFun_smul (D : ToricCartierDivisor Φ) {c : ℝ} (hc : 0 ≤ c) (x : Φ.support) :
    D.supportFun ⟨c • x.1, let ⟨σ, hσ, hx⟩ := Φ.mem_support.mp x.2
      Φ.mem_support.mpr ⟨σ, hσ, σ.smul_mem hc hx⟩⟩ = c * D.supportFun x := by
  obtain ⟨σ, hσ, hx⟩ := Φ.mem_support.mp x.2
  rw [D.supportFun_eq_of_mem (σ := ⟨σ, hσ⟩) (σ.smul_mem hc hx),
    D.supportFun_eq_of_mem (σ := ⟨σ, hσ⟩) hx, map_smul, smul_eq_mul]

/-- Continuity of `D.supportFun : Φ.support → ℝ` for any Hausdorff real TVS topology on `V`. -/
@[fun_prop] theorem continuous_supportFun [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (D : ToricCartierDivisor Φ) : Continuous D.supportFun := by
  have _ := Φ.lattice.finiteDimensional
  refine (locallyFinite_of_finite fun σ : Φ.cones ↦
      (Subtype.val : Φ.support → V) ⁻¹' (σ.1 : Set V)).continuous ?_
    (fun σ ↦ (IsToricCone.isClosed Φ.lattice (Φ.isToricCone σ.2)).preimage continuous_subtype_val)
    fun σ ↦ ?_
  · ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    obtain ⟨σ, hσ, hx⟩ := Φ.mem_support.mp x.2
    exact ⟨⟨σ, hσ⟩, hx⟩
  · exact ((Φ.lattice.realCharacter (D.charOfCone σ)).continuous_of_finiteDimensional.comp
      continuous_subtype_val).continuousOn.congr fun x hx ↦ D.supportFun_eq_of_mem hx

private lemma mem_support_of_isComplete {Φ : Fan i} (hΦ : Φ.IsComplete) (v : V) : v ∈ Φ.support :=
  Φ.mem_support.mpr (Φ.isComplete_iff.mp hΦ v)

/-- Global piecewise-linear support function `ψ_D : V → ℝ` when `Φ.IsComplete`. -/
noncomputable def globalSupportFun (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) (v : V) : ℝ :=
  D.supportFun ⟨v, Φ.mem_support.mpr (Φ.isComplete_iff.mp hΦ v)⟩

/-- Definitional unfolding of `PaperLib.Toric.Fan.ToricCartierDivisor.globalSupportFun`. -/
theorem globalSupportFun_def (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) (v : V) :
    D.globalSupportFun hΦ v = D.supportFun ⟨v, Φ.mem_support.mpr (Φ.isComplete_iff.mp hΦ v)⟩ :=
  (rfl)

/-- On any cone `σ` containing `v`, `D.globalSupportFun hΦ v` equals `m_{σ,ℝ}(v)`. -/
theorem globalSupportFun_eq_of_mem (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) {v : V}
    {σ : Φ.cones} (hv : v ∈ σ.1) :
    D.globalSupportFun hΦ v = Φ.lattice.realCharacter (D.charOfCone σ) v :=
  D.supportFun_eq_of_mem (σ := σ) hv

/-- Agreement of `D.supportFun` and `D.globalSupportFun hΦ` on `Φ.support`. -/
@[grind =] theorem supportFun_eq_globalSupportFun (D : ToricCartierDivisor Φ)
    (hΦ : Φ.IsComplete) (x : Φ.support) : D.supportFun x = D.globalSupportFun hΦ x.1 := (rfl)

/-- The global support function of the zero Cartier divisor vanishes identically on `V`. -/
@[simp] theorem globalSupportFun_zero_divisor (hΦ : Φ.IsComplete) (v : V) :
    (0 : ToricCartierDivisor Φ).globalSupportFun hΦ v = 0 :=
  supportFun_zero_divisor _

/-- Global support functions add under addition of Cartier divisors. -/
@[simp] theorem globalSupportFun_add (D₁ D₂ : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) (v : V) :
    (D₁ + D₂).globalSupportFun hΦ v = D₁.globalSupportFun hΦ v + D₂.globalSupportFun hΦ v :=
  supportFun_add D₁ D₂ _

/-- Global support functions negate under negation of Cartier divisors. -/
@[simp] theorem globalSupportFun_neg (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) (v : V) :
    (-D).globalSupportFun hΦ v = -D.globalSupportFun hΦ v :=
  supportFun_neg D _

/-- Global support functions subtract under subtraction of Cartier divisors. -/
@[simp] theorem globalSupportFun_sub (D₁ D₂ : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) (v : V) :
    (D₁ - D₂).globalSupportFun hΦ v = D₁.globalSupportFun hΦ v - D₂.globalSupportFun hΦ v :=
  supportFun_sub D₁ D₂ _

/-- The global support function of any Cartier divisor vanishes at `0 : V`. -/
@[simp] theorem globalSupportFun_zero (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) :
    D.globalSupportFun hΦ 0 = 0 :=
  D.supportFun_at_zero _

/-- Positive homogeneity of `D.globalSupportFun hΦ` (`0 ≤ c`). -/
theorem globalSupportFun_smul (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) {c : ℝ}
    (hc : 0 ≤ c) (v : V) : D.globalSupportFun hΦ (c • v) = c * D.globalSupportFun hΦ v :=
  D.supportFun_smul hc ⟨v, mem_support_of_isComplete hΦ v⟩

/-- Continuity of `D.globalSupportFun hΦ : V → ℝ` for any Hausdorff real TVS topology on `V`. -/
@[fun_prop] theorem continuous_globalSupportFun [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) :
    Continuous (D.globalSupportFun hΦ) :=
  D.continuous_supportFun.comp (continuous_id.subtype_mk (mem_support_of_isComplete hΦ))

/-- Support-equivalence of toric Cartier divisors (`D₁.supportFun = D₂.supportFun`). -/
def SupportEquiv (D₁ D₂ : ToricCartierDivisor Φ) : Prop :=
  D₁.supportFun = D₂.supportFun

/-- Definitional unfolding of `PaperLib.Toric.Fan.ToricCartierDivisor.SupportEquiv`. -/
theorem supportEquiv_def (D₁ D₂ : ToricCartierDivisor Φ) :
    D₁.SupportEquiv D₂ = (D₁.supportFun = D₂.supportFun) := (rfl)

/-- Support equivalence holds iff the support functions agree pointwise on `Φ.support`. -/
@[grind =] theorem supportEquiv_iff {D₁ D₂ : ToricCartierDivisor Φ} :
    D₁.SupportEquiv D₂ ↔ ∀ x : Φ.support, D₁.supportFun x = D₂.supportFun x :=
  funext_iff

/-- Reflexivity of `PaperLib.Toric.Fan.ToricCartierDivisor.SupportEquiv`. -/
theorem SupportEquiv.refl (D : ToricCartierDivisor Φ) : D.SupportEquiv D := (rfl)

/-- Symmetry of `PaperLib.Toric.Fan.ToricCartierDivisor.SupportEquiv`. -/
theorem SupportEquiv.symm {D₁ D₂ : ToricCartierDivisor Φ} (h : D₁.SupportEquiv D₂) :
    D₂.SupportEquiv D₁ :=
  supportEquiv_iff.mpr fun x ↦ (supportEquiv_iff.mp h x).symm

/-- Transitivity of `PaperLib.Toric.Fan.ToricCartierDivisor.SupportEquiv`. -/
theorem SupportEquiv.trans {D₁ D₂ D₃ : ToricCartierDivisor Φ} (h₁₂ : D₁.SupportEquiv D₂)
    (h₂₃ : D₂.SupportEquiv D₃) : D₁.SupportEquiv D₃ :=
  supportEquiv_iff.mpr fun x ↦ (supportEquiv_iff.mp h₁₂ x).trans (supportEquiv_iff.mp h₂₃ x)

/-- On any `σ ∈ fullDimCones Φ`, `D.charOfCone σ` depends only on the support-equivalence class. -/
theorem SupportEquiv.charOfCone_eq_of_mem_fullDimCones {D₁ D₂ : ToricCartierDivisor Φ}
    (h : D₁.SupportEquiv D₂) {σ : Φ.cones} (hσ : σ.1 ∈ fullDimCones Φ) :
    D₁.charOfCone σ = D₂.charOfCone σ := Φ.lattice.realCharacter_injective <| by
  have hker : Submodule.span ℝ (σ.1 : Set V) ≤
      LinearMap.ker (Φ.lattice.realCharacter (D₁.charOfCone σ - D₂.charOfCone σ)) :=
    Submodule.span_le.mpr fun v hv ↦ by
      have heq := supportEquiv_iff.mp h ⟨v, Φ.subset_support σ.2 hv⟩
      rw [D₁.supportFun_eq_of_mem hv, D₂.supportFun_eq_of_mem hv] at heq
      simp [LinearMap.mem_ker, map_sub, heq]
  rwa [hσ.2, top_le_iff, LinearMap.ker_eq_top, map_sub, sub_eq_zero] at hker

/-- Real support polyhedron `Δ(D) = {ℓ ∈ V* | ∀ v ∈ |Φ|, ℓ(v) ≤ ψ_D(v)}` (sublevel convention). -/
def supportPolyhedron (D : ToricCartierDivisor Φ) : Set (Module.Dual ℝ V) :=
  {ℓ | ∀ x : Φ.support, ℓ x.1 ≤ D.supportFun x}

/-- Definitional unfolding of `PaperLib.Toric.Fan.ToricCartierDivisor.supportPolyhedron`. -/
theorem supportPolyhedron_def (D : ToricCartierDivisor Φ) :
    D.supportPolyhedron = {ℓ | ∀ x : Φ.support, ℓ x.1 ≤ D.supportFun x} := (rfl)

/-- Membership characterization for `PaperLib.Toric.Fan.ToricCartierDivisor.supportPolyhedron`. -/
@[grind =] theorem mem_supportPolyhedron {D : ToricCartierDivisor Φ} {ℓ : Module.Dual ℝ V} :
    ℓ ∈ D.supportPolyhedron ↔ ∀ x : Φ.support, ℓ x.1 ≤ D.supportFun x := (Iff.rfl)

/-- Membership in `D.supportPolyhedron` in terms of `D.globalSupportFun hΦ` on a complete fan. -/
theorem mem_supportPolyhedron_iff_of_isComplete {D : ToricCartierDivisor Φ} (hΦ : Φ.IsComplete)
    {ℓ : Module.Dual ℝ V} : ℓ ∈ D.supportPolyhedron ↔ ∀ v : V, ℓ v ≤ D.globalSupportFun hΦ v :=
  ⟨fun h v ↦ h ⟨v, mem_support_of_isComplete hΦ v⟩, fun h x ↦ h x.1⟩

/-- The integral support set `Δ_ℤ(D) = {u ∈ M | ∀ v ∈ |Φ|, u_ℝ(v) ≤ ψ_D(v)}`. -/
def integralSupportSet (D : ToricCartierDivisor Φ) : Set (N →+ ℤ) :=
  {u | ∀ x : Φ.support, Φ.lattice.realCharacter u x.1 ≤ D.supportFun x}

/-- Definitional unfolding of `PaperLib.Toric.Fan.ToricCartierDivisor.integralSupportSet`. -/
theorem integralSupportSet_def (D : ToricCartierDivisor Φ) : D.integralSupportSet =
    {u | ∀ x : Φ.support, Φ.lattice.realCharacter u x.1 ≤ D.supportFun x} := (rfl)

/-- Membership characterization for `PaperLib.Toric.Fan.ToricCartierDivisor.integralSupportSet`. -/
@[grind =] theorem mem_integralSupportSet {D : ToricCartierDivisor Φ} {u : N →+ ℤ} :
    u ∈ D.integralSupportSet ↔
      ∀ x : Φ.support, Φ.lattice.realCharacter u x.1 ≤ D.supportFun x := (Iff.rfl)

/-- An integral character `u` lies in `D.integralSupportSet` iff its real extension lies in
`D.supportPolyhedron`. -/
@[grind =] theorem realCharacter_mem_supportPolyhedron_iff {D : ToricCartierDivisor Φ}
    {u : N →+ ℤ} :
    Φ.lattice.realCharacter u ∈ D.supportPolyhedron ↔ u ∈ D.integralSupportSet := (Iff.rfl)

/-- Membership in `D.integralSupportSet` in terms of `D.globalSupportFun hΦ` on a complete fan. -/
theorem mem_integralSupportSet_iff_of_isComplete {D : ToricCartierDivisor Φ} (hΦ : Φ.IsComplete)
    {u : N →+ ℤ} :
    u ∈ D.integralSupportSet ↔ ∀ v : V, Φ.lattice.realCharacter u v ≤ D.globalSupportFun hΦ v :=
  mem_supportPolyhedron_iff_of_isComplete hΦ

/-- The real support polyhedron `Δ(D)` is convex in `Module.Dual ℝ V`. -/
theorem convex_supportPolyhedron (D : ToricCartierDivisor Φ) : Convex ℝ D.supportPolyhedron := by
  intro ℓ₁ h₁ ℓ₂ h₂ a b ha hb hab x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h₁ x) ha)
    (mul_le_mul_of_nonneg_left (h₂ x) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- Minkowski sum containment `Δ(D₁) + Δ(D₂) ⊆ Δ(D₁ + D₂)` for any toric fan `Φ`. -/
theorem add_supportPolyhedron_subset (D₁ D₂ : ToricCartierDivisor Φ) :
    D₁.supportPolyhedron + D₂.supportPolyhedron ⊆ (D₁ + D₂).supportPolyhedron := by
  rintro _ ⟨ℓ₁, h₁, ℓ₂, h₂, rfl⟩ x
  exact (supportFun_add D₁ D₂ x) ▸ add_le_add (h₁ x) (h₂ x)

/-- On complete `Φ`, `D` has *convex support* when `D.globalSupportFun hΦ` is convex on `V`. -/
def IsConvexSupport (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) : Prop :=
  ConvexOn ℝ Set.univ (D.globalSupportFun hΦ)

/-- Definitional unfolding of `PaperLib.Toric.Fan.ToricCartierDivisor.IsConvexSupport`. -/
theorem isConvexSupport_def (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) :
    D.IsConvexSupport hΦ = ConvexOn ℝ Set.univ (D.globalSupportFun hΦ) := (rfl)

/-- Equivalence characterizing `D.IsConvexSupport hΦ` via `ConvexOn ℝ Set.univ`. -/
@[grind =] theorem isConvexSupport_iff {D : ToricCartierDivisor Φ} {hΦ : Φ.IsComplete} :
    D.IsConvexSupport hΦ ↔ ConvexOn ℝ Set.univ (D.globalSupportFun hΦ) := (Iff.rfl)

/-- On complete `Φ`, `D` has *strictly convex support* across `Φ` when `D` has convex support and
`{v ∈ V | m_{σ,ℝ}(v) = ψ_D(v)} = σ` for every `σ ∈ fullDimCones Φ`. -/
def IsStrictlyConvexSupport (D : ToricCartierDivisor Φ) (hΦ : Φ.IsComplete) : Prop :=
  D.IsConvexSupport hΦ ∧ ∀ σ : Φ.cones, σ.1 ∈ fullDimCones Φ →
    {v : V | Φ.lattice.realCharacter (D.charOfCone σ) v = D.globalSupportFun hΦ v} = (σ.1 : Set V)

/-- Equivalence unfolding `PaperLib.Toric.Fan.ToricCartierDivisor.IsStrictlyConvexSupport`. -/
@[grind =] theorem isStrictlyConvexSupport_iff {D : ToricCartierDivisor Φ}
    {hΦ : Φ.IsComplete} : D.IsStrictlyConvexSupport hΦ ↔ D.IsConvexSupport hΦ ∧
      ∀ σ : Φ.cones, σ.1 ∈ fullDimCones Φ →
        {v : V | Φ.lattice.realCharacter (D.charOfCone σ) v = D.globalSupportFun hΦ v} =
          (σ.1 : Set V) := (Iff.rfl)

/-- Every divisor with strictly convex support has convex support. -/
theorem IsStrictlyConvexSupport.isConvexSupport {D : ToricCartierDivisor Φ} {hΦ : Φ.IsComplete}
    (hD : D.IsStrictlyConvexSupport hΦ) : D.IsConvexSupport hΦ :=
  hD.1

end Basic

end ToricCartierDivisor

section SupportGroup

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-- Support equivalence as an additive congruence on `ToricCartierDivisor Φ`. -/
def supportEquivAddCon : AddCon (ToricCartierDivisor Φ) where
  r := ToricCartierDivisor.SupportEquiv
  iseqv := ⟨ToricCartierDivisor.SupportEquiv.refl, ToricCartierDivisor.SupportEquiv.symm,
    ToricCartierDivisor.SupportEquiv.trans⟩
  add' := fun hD hE ↦ by
    rw [ToricCartierDivisor.supportEquiv_iff] at hD hE ⊢
    intro x
    simp [hD x, hE x]

/-- Equivalence characterizing the additive congruence `supportEquivAddCon Φ` via
`SupportEquiv`. -/
@[simp, grind =] theorem supportEquivAddCon_rel {D₁ D₂ : ToricCartierDivisor Φ} :
    supportEquivAddCon Φ D₁ D₂ ↔ D₁.SupportEquiv D₂ := (Iff.rfl)

/-- Abelian group `SF(Φ) = Cart(Φ) / ~` of piecewise-linear toric support functions on `Φ`. -/
abbrev ToricSupportGroup : Type _ :=
  (supportEquivAddCon Φ).Quotient

/-- Canonical quotient homomorphism `Cart(Φ) →+ SF(Φ)`. -/
def toToricSupportGroup : ToricCartierDivisor Φ →+ ToricSupportGroup Φ :=
  (supportEquivAddCon Φ).mk'

/-- Definitional unfolding of `PaperLib.Toric.Fan.toToricSupportGroup`. -/
theorem toToricSupportGroup_def : toToricSupportGroup Φ = (supportEquivAddCon Φ).mk' := (rfl)

/-- Two Cartier divisors have the same class in `SF(Φ)` iff they are support-equivalent. -/
@[simp, grind =] theorem toToricSupportGroup_eq_iff {D₁ D₂ : ToricCartierDivisor Φ} :
    toToricSupportGroup Φ D₁ = toToricSupportGroup Φ D₂ ↔ D₁.SupportEquiv D₂ :=
  AddCon.eq (c := supportEquivAddCon Φ)

/-- Evaluation homomorphism `[D] ↦ ψ_D(x)` on `ToricSupportGroup Φ`. -/
noncomputable def evalSupportGroup (x : Φ.support) : ToricSupportGroup Φ →+ ℝ :=
  AddCon.lift (supportEquivAddCon Φ) ⟨⟨fun D ↦ D.supportFun x,
    ToricCartierDivisor.supportFun_zero_divisor x⟩,
    fun D₁ D₂ ↦ ToricCartierDivisor.supportFun_add D₁ D₂ x⟩
    fun _ _ h ↦ ToricCartierDivisor.supportEquiv_iff.mp ((supportEquivAddCon_rel Φ).mp h) x

/-- Evaluating `[D] ∈ SF(Φ)` at `x` returns `D.supportFun x`. -/
@[simp, grind =] theorem evalSupportGroup_toToricSupportGroup (D : ToricCartierDivisor Φ)
    (x : Φ.support) : evalSupportGroup Φ x (toToricSupportGroup Φ D) = D.supportFun x := (rfl)

/-- Principal Cartier divisor homomorphism `prin : (N →+ ℤ) →+ Cart(Φ)`. -/
def principalCartier : (N →+ ℤ) →+ ToricCartierDivisor Φ :=
  ⟨⟨fun u ↦ ⟨fun _ ↦ u, fun _ _ _ _ _ ↦ rfl⟩, ToricCartierDivisor.ext rfl⟩,
    fun _ _ ↦ ToricCartierDivisor.ext rfl⟩

/-- Every cone of `principalCartier Φ u` carries the character `u`. -/
@[simp, grind =] theorem principalCartier_charOfCone (u : N →+ ℤ) (σ : Φ.cones) :
    (principalCartier Φ u).charOfCone σ = u := (rfl)

/-- The support function of `principalCartier Φ u` is the linear functional `u_ℝ`. -/
@[simp, grind =] theorem supportFun_principalCartier (u : N →+ ℤ) (x : Φ.support) :
    (principalCartier Φ u).supportFun x = Φ.lattice.realCharacter u x.1 := by
  obtain ⟨σ, hσ, hx⟩ := Φ.mem_support.mp x.2
  rw [ToricCartierDivisor.supportFun_eq_of_mem _ (σ := ⟨σ, hσ⟩) hx, principalCartier_charOfCone]

/-- On complete `Φ`, the global support function of `principalCartier Φ u` equals `u_ℝ`. -/
@[simp, grind =] theorem globalSupportFun_principalCartier (hΦ : Φ.IsComplete) (u : N →+ ℤ)
    (v : V) : (principalCartier Φ u).globalSupportFun hΦ v = Φ.lattice.realCharacter u v :=
  supportFun_principalCartier Φ u ⟨v, ToricCartierDivisor.mem_support_of_isComplete hΦ v⟩

/-- Principal support-function homomorphism `prin : (N →+ ℤ) →+ SF(Φ)`. -/
def principalSupportHom : (N →+ ℤ) →+ ToricSupportGroup Φ :=
  (toToricSupportGroup Φ).comp (principalCartier Φ)

/-- Definitional unfolding of `PaperLib.Toric.Fan.principalSupportHom`. -/
theorem principalSupportHom_def : principalSupportHom Φ =
    (toToricSupportGroup Φ).comp (principalCartier Φ) := (rfl)

/-- Evaluation of `principalSupportHom Φ` at `u` as the class of `principalCartier Φ u`. -/
@[simp, grind =] theorem principalSupportHom_apply (u : N →+ ℤ) :
    principalSupportHom Φ u = toToricSupportGroup Φ (principalCartier Φ u) := (rfl)

/-- Whenever `span_ℝ(|Φ|) = V`, `principalSupportHom Φ : (N →+ ℤ) →+ SF(Φ)` is injective. -/
theorem principalSupportHom_injective (hspan : Submodule.span ℝ Φ.support = ⊤) :
    Function.Injective (principalSupportHom Φ) :=
  (injective_iff_map_eq_zero _).mpr fun u hu ↦ Φ.lattice.realCharacter_injective <| by
    have heq : (principalCartier Φ u).SupportEquiv 0 := by
      rwa [principalSupportHom_apply, ← map_zero (toToricSupportGroup Φ),
        toToricSupportGroup_eq_iff] at hu
    have hker : Submodule.span ℝ Φ.support ≤ LinearMap.ker (Φ.lattice.realCharacter u) :=
      Submodule.span_le.mpr fun v hv ↦ by
        have hv0 := ToricCartierDivisor.supportEquiv_iff.mp heq ⟨v, hv⟩
        rwa [supportFun_principalCartier, ToricCartierDivisor.supportFun_zero_divisor] at hv0
    rw [map_zero]
    rwa [hspan, top_le_iff, LinearMap.ker_eq_top] at hker

/-- On every complete finite toric fan `Φ`, `principalSupportHom Φ` is injective. -/
theorem IsComplete.principalSupportHom_injective {Φ : Fan i} (hΦ : Φ.IsComplete) :
    Function.Injective (principalSupportHom Φ) :=
  Fan.principalSupportHom_injective Φ
    (by simp [Set.eq_univ_of_forall (ToricCartierDivisor.mem_support_of_isComplete hΦ)])

/-- Translating `D` by `principalCartier Φ u` translates `Δ(D)` by `u_ℝ`. -/
@[simp] theorem ToricCartierDivisor.supportPolyhedron_add_principalCartier
    (D : ToricCartierDivisor Φ) (u : N →+ ℤ) : (D + principalCartier Φ u).supportPolyhedron =
      (Φ.lattice.realCharacter u + ·) '' D.supportPolyhedron := by
  ext ℓ
  simp only [ToricCartierDivisor.mem_supportPolyhedron, ToricCartierDivisor.supportFun_add,
    supportFun_principalCartier, Set.mem_image]
  exact ⟨fun h ↦ ⟨ℓ - Φ.lattice.realCharacter u, fun x ↦ by
      have hx := h x; simp only [LinearMap.sub_apply]; linarith, by abel⟩,
    fun ⟨ℓ₀, hℓ₀, hℓ⟩ x ↦ by subst hℓ; have hx := hℓ₀ x; simp only [LinearMap.add_apply]; linarith⟩

/-- Translating `D` by `principalCartier Φ u` translates `Δ_ℤ(D)` by `u`. -/
@[simp] theorem ToricCartierDivisor.integralSupportSet_add_principalCartier
    (D : ToricCartierDivisor Φ) (u : N →+ ℤ) :
    (D + principalCartier Φ u).integralSupportSet = (u + ·) '' D.integralSupportSet := by
  ext w
  simp only [ToricCartierDivisor.mem_integralSupportSet, ToricCartierDivisor.supportFun_add,
    supportFun_principalCartier, Set.mem_image]
  exact ⟨fun h ↦ ⟨w - u, fun x ↦ by
      have hx := h x; simp only [map_sub, LinearMap.sub_apply]; linarith, by abel⟩,
    fun ⟨w₀, hw₀, hw⟩ x ↦ by
      subst hw; have hw₀x := hw₀ x; simp only [map_add, LinearMap.add_apply]; linarith⟩

end SupportGroup

namespace ToricCartierDivisor

section CompleteSupportPolyhedron

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ : Fan i} (D : ToricCartierDivisor Φ)

/-- On complete `Φ`, `D.supportPolyhedron` is compact for any TVS topology on `Module.Dual ℝ V`. -/
theorem isCompact_supportPolyhedron [TopologicalSpace (Module.Dual ℝ V)]
    [IsTopologicalAddGroup (Module.Dual ℝ V)] [ContinuousSMul ℝ (Module.Dual ℝ V)]
    (hΦ : Φ.IsComplete) : IsCompact D.supportPolyhedron := by
  classical
  have _ := Φ.lattice.free
  have _ := Φ.lattice.finite
  let ψ := D.globalSupportFun hΦ
  -- Step 1: identify `Module.Dual ℝ V ≃ₗ[ℝ] (Index → ℝ)` via the dual lattice basis `B`.
  let B := Φ.lattice.isBaseChange.basis (Module.Free.chooseBasis ℤ N)
  let φ : Module.Dual ℝ V ≃ₗ[ℝ] (Module.Free.ChooseBasisIndex ℤ N → ℝ) := B.dualBasis.equivFun
  let P : Set (Module.Free.ChooseBasisIndex ℤ N → ℝ) :=
    (Set.pi Set.univ fun j ↦ Set.Icc (-ψ (-B j)) (ψ (B j))) ∩
      ⋂ v : V, {c | (φ.symm c) v ≤ ψ v}
  -- Step 2: show `P` is a closed subset of a compact coordinate box and `Δ(D) = φ.symm '' P`.
  have hP : IsCompact P := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right <|
    isClosed_iInter fun v ↦ isClosed_le
      (((Module.Dual.eval ℝ V v).comp φ.symm.toLinearMap).continuous_on_pi) continuous_const
  have himg : D.supportPolyhedron = φ.symm '' P := by
    ext ℓ
    rw [mem_supportPolyhedron_iff_of_isComplete hΦ]
    simp only [P, ψ, Set.mem_image, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc,
      Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hℓ ↦ ⟨φ ℓ, ⟨fun j ↦ ?_, fun v ↦ by simpa using hℓ v⟩, φ.symm_apply_apply ℓ⟩, ?_⟩
    · rw [Module.Basis.equivFun_apply, B.dualBasis_repr]
      have hneg := hℓ (-B j)
      rw [map_neg] at hneg
      exact ⟨by linarith, hℓ (B j)⟩
    · rintro ⟨c, ⟨-, hc⟩, rfl⟩ v
      exact hc v
  rw [himg]
  exact hP.image φ.symm.toLinearMap.continuous_on_pi

/-- On complete `Φ`, `D.integralSupportSet` is finite. -/
theorem finite_integralSupportSet (hΦ : Φ.IsComplete) : D.integralSupportSet.Finite := by
  classical
  have _ := Φ.lattice.free
  have _ := Φ.lattice.finite
  let b := Module.Free.chooseBasis ℤ N
  let ψ := D.globalSupportFun hΦ
  let e : (N →+ ℤ) ≃+ (Module.Free.ChooseBasisIndex ℤ N → ℤ) :=
    (addMonoidHomLequivInt ℤ).toAddEquiv.trans b.dualBasis.equivFun.toAddEquiv
  refine Set.Finite.of_finite_image (f := e)
    ((Set.Finite.pi fun j ↦ Set.finite_Icc ⌈-ψ (-i (b j))⌉ ⌊ψ (i (b j))⌋).subset ?_)
    e.injective.injOn
  rintro _ ⟨u, hu, rfl⟩ j -
  rw [mem_integralSupportSet_iff_of_isComplete hΦ] at hu
  have hpos := hu (i (b j))
  have hneg := hu (-i (b j))
  rw [IsIntegralLattice.realCharacter_apply] at hpos
  rw [map_neg, IsIntegralLattice.realCharacter_apply] at hneg
  exact (show e u j = u (b j) by
    simp [e, addMonoidHomLequivInt, Module.Basis.equivFun_apply, b.dualBasis_repr]) ▸
      ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr hpos⟩

/-- Positively homogeneous `D.globalSupportFun hΦ` is convex iff it is subadditive on `V`. -/
theorem isConvexSupport_iff_subadditive {D : ToricCartierDivisor Φ} (hΦ : Φ.IsComplete) :
    D.IsConvexSupport hΦ ↔ ∀ v w : V,
      D.globalSupportFun hΦ (v + w) ≤ D.globalSupportFun hΦ v + D.globalSupportFun hΦ w := by
  refine ⟨fun hconv v w ↦ ?_, fun hsub ↦ ⟨convex_univ, fun v _ w _ a b ha hb _ ↦
    (hsub (a • v) (b • w)).trans_eq <| by
      rw [D.globalSupportFun_smul hΦ ha, D.globalSupportFun_smul hΦ hb, smul_eq_mul, smul_eq_mul]⟩⟩
  have hmid := hconv.2 (Set.mem_univ v) (Set.mem_univ w) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← smul_add, D.globalSupportFun_smul hΦ (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
    smul_eq_mul] at hmid
  linarith

private theorem charOfCone_mem_integralSupportSet_of_subadditive {D : ToricCartierDivisor Φ}
    (hΦ : Φ.IsComplete) (hsub : ∀ v w : V, D.globalSupportFun hΦ (v + w) ≤
      D.globalSupportFun hΦ v + D.globalSupportFun hΦ w)
    {σ : Φ.cones} (hσ : σ.1 ∈ fullDimCones Φ) : D.charOfCone σ ∈ D.integralSupportSet := by
  rw [mem_integralSupportSet_iff_of_isComplete hΦ]
  intro w
  rcases subsingleton_or_nontrivial V with _ | _
  · rw [Subsingleton.elim w 0, map_zero, D.globalSupportFun_zero hΦ]
  · obtain ⟨v₁, hv₁, v₂, hv₂, hw⟩ := Set.mem_sub.mp
      ((ConvexCone.IsReproducing.of_span_eq_top (C := σ.1.toConvexCone) hσ.2).sub_eq_univ ▸
        Set.mem_univ w)
    have hv₁_eq : v₁ = w + v₂ := by rw [← hw, sub_add_cancel]
    have hineq := hsub w v₂
    rw [← hv₁_eq, D.globalSupportFun_eq_of_mem hΦ hv₁, D.globalSupportFun_eq_of_mem hΦ hv₂,
      hv₁_eq, map_add] at hineq
    linarith

/-- The finite set of full-dimensional cones of `Φ` as a `Finset`. -/
noncomputable def fullDimConesFinset (Φ : Fan i) : Finset Φ.cones := by
  classical
  exact (Set.Finite.of_finite_image (s := {σ : Φ.cones | σ.1 ∈ fullDimCones Φ})
    (f := Subtype.val) ((finite_fullDimCones Φ).subset fun _ ⟨_, hσ, heq⟩ ↦ heq ▸ hσ)
    Subtype.val_injective.injOn).toFinset

/-- Membership characterization for `fullDimConesFinset Φ`. -/
@[simp, grind =] theorem mem_fullDimConesFinset {Φ : Fan i} {σ : Φ.cones} :
    σ ∈ fullDimConesFinset Φ ↔ σ.1 ∈ fullDimCones Φ := by
  classical simp [fullDimConesFinset]

/-- On a complete finite toric fan, `fullDimConesFinset Φ` is nonempty. -/
theorem fullDimConesFinset_nonempty {Φ : Fan i} (hΦ : Φ.IsComplete) :
    (fullDimConesFinset Φ).Nonempty :=
  let ⟨σ, hσ⟩ := fullDimCones_nonempty Φ hΦ
  ⟨⟨σ, hσ.1⟩, mem_fullDimConesFinset.mpr hσ⟩

/-- On complete `Φ`, `D` has convex support iff every full-dimensional cone character lies in
`D.integralSupportSet`. -/
theorem isConvexSupport_iff_forall_fullDimCones_mem (hΦ : Φ.IsComplete) : D.IsConvexSupport hΦ ↔
    ∀ σ : Φ.cones, σ.1 ∈ fullDimCones Φ → D.charOfCone σ ∈ D.integralSupportSet := by
  refine ⟨fun hconv σ hσ ↦ charOfCone_mem_integralSupportSet_of_subadditive hΦ
    ((isConvexSupport_iff_subadditive hΦ).mp hconv) hσ, fun hmem ↦
    (isConvexSupport_iff_subadditive hΦ).mpr fun v w ↦ ?_⟩
  obtain ⟨σ, hσ_full, hvw⟩ := exists_mem_fullDimCones Φ hΦ (v + w)
  rw [D.globalSupportFun_eq_of_mem hΦ (σ := ⟨σ, hσ_full.1⟩) hvw, map_add]
  have hle := (mem_integralSupportSet_iff_of_isComplete hΦ).mp (hmem ⟨σ, hσ_full.1⟩ hσ_full)
  exact add_le_add (hle v) (hle w)

/-- Upper-envelope formula `ψ_D(v) = max_{σ ∈ Φ_full} m_{σ,ℝ}(v)` for convex `D`. -/
theorem globalSupportFun_eq_sup'_fullDimCones {D : ToricCartierDivisor Φ} {hΦ : Φ.IsComplete}
    (hD : D.IsConvexSupport hΦ) (v : V) :
    D.globalSupportFun hΦ v = (fullDimConesFinset Φ).sup' (fullDimConesFinset_nonempty hΦ)
      (fun σ ↦ Φ.lattice.realCharacter (D.charOfCone σ) v) := by
  have hmem := (D.isConvexSupport_iff_forall_fullDimCones_mem hΦ).mp hD
  apply le_antisymm
  · obtain ⟨σ, hσ_full, hvσ⟩ := exists_mem_fullDimCones Φ hΦ v
    have hσF : (⟨σ, hσ_full.1⟩ : Φ.cones) ∈ fullDimConesFinset Φ :=
      mem_fullDimConesFinset.mpr hσ_full
    rw [D.globalSupportFun_eq_of_mem hΦ (σ := ⟨σ, hσ_full.1⟩) hvσ]
    exact Finset.le_sup' (f := fun τ : Φ.cones ↦ Φ.lattice.realCharacter (D.charOfCone τ) v) hσF
  · exact Finset.sup'_le _ _ fun σ hσ ↦
      (mem_integralSupportSet_iff_of_isComplete hΦ).mp (hmem σ (mem_fullDimConesFinset.mp hσ)) v

/-- On complete `Φ`, `D` has convex support iff `D.globalSupportFun hΦ` is a finite pointwise
maximum of real characters of integral characters. -/
theorem isConvexSupport_iff_exists_finset_sup' (hΦ : Φ.IsComplete) :
    D.IsConvexSupport hΦ ↔ ∃ (S : Finset (N →+ ℤ)) (hS : S.Nonempty), ∀ v : V,
      D.globalSupportFun hΦ v = S.sup' hS (fun u ↦ Φ.lattice.realCharacter u v) := by
  classical
  refine ⟨fun hconv ↦ ⟨(fullDimConesFinset Φ).image D.charOfCone,
    (fullDimConesFinset_nonempty hΦ).image _, fun v ↦ ?_⟩, fun ⟨S, hS, hsup⟩ ↦ ?_⟩
  · rw [D.globalSupportFun_eq_sup'_fullDimCones hconv v, Finset.sup'_image]; rfl
  · refine (isConvexSupport_iff_subadditive hΦ).mpr fun v w ↦ ?_
    simp only [hsup]
    refine Finset.sup'_le hS _ fun u hu ↦ ?_
    rw [map_add]
    exact add_le_add (Finset.le_sup' (f := fun u' : N →+ ℤ ↦ Φ.lattice.realCharacter u' v) hu)
      (Finset.le_sup' (f := fun u' : N →+ ℤ ↦ Φ.lattice.realCharacter u' w) hu)

/-- **Four-way convexity equivalence on complete fans**: convexity of `ψ_D`, sublinearity of `ψ_D`,
`∀ σ ∈ Φ_full, m_σ ∈ Δ_ℤ(D)`, and finite character-maximum representation are equivalent. -/
theorem isConvexSupport_tfae (hΦ : Φ.IsComplete) : List.TFAE [D.IsConvexSupport hΦ,
    (∀ c : ℝ, 0 ≤ c → ∀ v : V, D.globalSupportFun hΦ (c • v) = c * D.globalSupportFun hΦ v) ∧
      ∀ v w : V, D.globalSupportFun hΦ (v + w) ≤ D.globalSupportFun hΦ v + D.globalSupportFun hΦ w,
    ∀ σ : Φ.cones, σ.1 ∈ fullDimCones Φ → D.charOfCone σ ∈ D.integralSupportSet,
    ∃ (S : Finset (N →+ ℤ)) (hS : S.Nonempty), ∀ v : V,
      D.globalSupportFun hΦ v = S.sup' hS (fun u ↦ Φ.lattice.realCharacter u v)] := by
  tfae_have 1 ↔ 2 := ⟨fun h ↦ ⟨fun _ hc v ↦ D.globalSupportFun_smul hΦ hc v,
      (isConvexSupport_iff_subadditive hΦ).mp h⟩,
    fun h ↦ (isConvexSupport_iff_subadditive hΦ).mpr h.2⟩
  tfae_have 1 ↔ 3 := D.isConvexSupport_iff_forall_fullDimCones_mem hΦ
  tfae_have 1 ↔ 4 := D.isConvexSupport_iff_exists_finset_sup' hΦ
  tfae_finish

/-- For convex `D` on a complete fan `Φ`, `D.integralSupportSet` is nonempty. -/
theorem IsConvexSupport.integralSupportSet_nonempty {D : ToricCartierDivisor Φ}
    {hΦ : Φ.IsComplete} (hD : D.IsConvexSupport hΦ) : D.integralSupportSet.Nonempty :=
  let ⟨σ, hσ⟩ := fullDimConesFinset_nonempty hΦ
  ⟨D.charOfCone σ,
    (D.isConvexSupport_iff_forall_fullDimCones_mem hΦ).mp hD σ (mem_fullDimConesFinset.mp hσ)⟩

/-- Upper-envelope formula `ψ_D(v) = max_{u ∈ Δ_ℤ(D)} u_ℝ(v)` for convex `D`. -/
theorem globalSupportFun_eq_sup'_integralSupportSet {D : ToricCartierDivisor Φ}
    {hΦ : Φ.IsComplete} (hD : D.IsConvexSupport hΦ) (v : V) :
    D.globalSupportFun hΦ v = (D.finite_integralSupportSet hΦ).toFinset.sup'
      ((D.finite_integralSupportSet hΦ).toFinset_nonempty.mpr hD.integralSupportSet_nonempty)
      (fun u ↦ Φ.lattice.realCharacter u v) := by
  have hmem := (D.isConvexSupport_iff_forall_fullDimCones_mem hΦ).mp hD
  apply le_antisymm
  · obtain ⟨σ, hσ_full, hvσ⟩ := exists_mem_fullDimCones Φ hΦ v
    rw [D.globalSupportFun_eq_of_mem hΦ (σ := ⟨σ, hσ_full.1⟩) hvσ]
    exact Finset.le_sup' (f := fun u : N →+ ℤ ↦ Φ.lattice.realCharacter u v)
      ((D.finite_integralSupportSet hΦ).mem_toFinset.mpr (hmem ⟨σ, hσ_full.1⟩ hσ_full))
  · exact Finset.sup'_le _ _ fun u hu ↦ (mem_integralSupportSet_iff_of_isComplete hΦ).mp
      ((D.finite_integralSupportSet hΦ).mem_toFinset.mp hu) v

/-- For convex `D` on complete `Φ`, `Δ(D) = convexHull ℝ {m_{σ,ℝ} | σ ∈ Φ_full}`. -/
theorem supportPolyhedron_eq_convexHull_fullDimCones {D : ToricCartierDivisor Φ}
    {hΦ : Φ.IsComplete} (hD : D.IsConvexSupport hΦ) :
    D.supportPolyhedron = convexHull ℝ {ℓ : Module.Dual ℝ V | ∃ σ : Φ.cones,
      σ.1 ∈ fullDimCones Φ ∧ Φ.lattice.realCharacter (D.charOfCone σ) = ℓ} := by
  classical
  have _ := Φ.lattice.free
  have _ := Φ.lattice.finite
  -- Step 1: set up the dual-basis coordinate equivalence `φ` and prove the `⊇` inclusion.
  let B := Φ.lattice.isBaseChange.basis (Module.Free.chooseBasis ℤ N)
  let φ : Module.Dual ℝ V ≃ₗ[ℝ] (Module.Free.ChooseBasisIndex ℤ N → ℝ) := B.dualBasis.equivFun
  let S : Set (Module.Dual ℝ V) := {ℓ | ∃ σ : Φ.cones,
    σ.1 ∈ fullDimCones Φ ∧ Φ.lattice.realCharacter (D.charOfCone σ) = ℓ}
  have hSfin : S.Finite := (fullDimConesFinset Φ).finite_toSet.image
    (fun σ ↦ Φ.lattice.realCharacter (D.charOfCone σ)) |>.subset fun _ ⟨σ, hσ, hℓ⟩ ↦
      ⟨σ, mem_fullDimConesFinset.mpr hσ, hℓ⟩
  have hmem := (D.isConvexSupport_iff_forall_fullDimCones_mem hΦ).mp hD
  refine Set.Subset.antisymm (fun ℓ₀ hℓ₀ ↦ ?_)
    (convexHull_min (by rintro _ ⟨σ, hσ, rfl⟩; exact hmem σ hσ) D.convex_supportPolyhedron)
  -- Step 2: separate `φ ℓ₀` from the compact convex hull `convexHull ℝ (φ '' S)` via Hahn–Banach.
  by_contra hnot
  have hQeq : φ '' convexHull ℝ S = convexHull ℝ (φ '' S) := φ.toLinearMap.image_convexHull S
  have hnotQ : φ ℓ₀ ∉ convexHull ℝ (φ '' S) := by
    rw [← hQeq]
    rintro ⟨q, hq, heq⟩
    exact hnot (φ.injective heq ▸ hq)
  obtain ⟨f, u, hfu, huℓ⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((hSfin.image φ).isCompact_convexHull ℝ).isClosed hnotQ
  -- Step 3: represent `f ∘ φ` as evaluation at `v₀ ∈ V` and test against a full cone at `v₀`.
  let v₀ : V := ∑ j, f (Pi.single j 1) • B j
  have hfq : ∀ x : Module.Dual ℝ V, f (φ x) = x v₀ := fun x ↦ by
    have hx : φ x = ∑ j, φ x j • Pi.single j 1 := by ext k; simp [Pi.single_apply]
    rw [hx, map_sum]
    simp only [v₀, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Module.Basis.equivFun_apply, B.dualBasis_repr, mul_comm]
  obtain ⟨σ₀, hσ₀_full, hv₀⟩ := exists_mem_fullDimCones Φ hΦ v₀
  let q₀ := Φ.lattice.realCharacter (D.charOfCone ⟨σ₀, hσ₀_full.1⟩)
  have hφq : φ q₀ ∈ convexHull ℝ (φ '' S) := by
    rw [← hQeq]
    exact ⟨q₀, subset_convexHull ℝ S ⟨⟨σ₀, hσ₀_full.1⟩, hσ₀_full, rfl⟩, rfl⟩
  have hlt : q₀ v₀ < ℓ₀ v₀ := by
    rw [← hfq q₀, ← hfq ℓ₀]
    exact (hfu (φ q₀) hφq).trans huℓ
  have hq₀v : q₀ v₀ = D.globalSupportFun hΦ v₀ :=
    (D.globalSupportFun_eq_of_mem hΦ (σ := ⟨σ₀, hσ₀_full.1⟩) hv₀).symm
  linarith [(mem_supportPolyhedron_iff_of_isComplete hΦ).mp hℓ₀ v₀]

/-- For convex `D` on complete `Φ`, `Δ(D) = convexHull ℝ (realCharacter '' Δ_ℤ(D))`. -/
theorem supportPolyhedron_eq_convexHull_integralSupportSet {D : ToricCartierDivisor Φ}
    {hΦ : Φ.IsComplete} (hD : D.IsConvexSupport hΦ) :
    D.supportPolyhedron = convexHull ℝ (Φ.lattice.realCharacter '' D.integralSupportSet) := by
  have hmem := (D.isConvexSupport_iff_forall_fullDimCones_mem hΦ).mp hD
  refine Set.Subset.antisymm ?_ (convexHull_min (by rintro _ ⟨u, hu, rfl⟩; exact hu)
    D.convex_supportPolyhedron)
  rw [D.supportPolyhedron_eq_convexHull_fullDimCones hD]
  refine convexHull_mono ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨D.charOfCone σ, hmem σ hσ, rfl⟩

/-- For convex `D` on complete `Φ`, `D.globalSupportFun hΦ v` is the greatest value of `ℓ v` over
`ℓ ∈ D.supportPolyhedron`. -/
theorem isGreatest_image_supportPolyhedron {D : ToricCartierDivisor Φ} {hΦ : Φ.IsComplete}
    (hD : D.IsConvexSupport hΦ) (v : V) :
    IsGreatest ((fun ℓ : Module.Dual ℝ V ↦ ℓ v) '' D.supportPolyhedron)
      (D.globalSupportFun hΦ v) := by
  have hmem := (D.isConvexSupport_iff_forall_fullDimCones_mem hΦ).mp hD
  obtain ⟨σ, hσ_full, hvσ⟩ := exists_mem_fullDimCones Φ hΦ v
  exact ⟨⟨_, hmem ⟨σ, hσ_full.1⟩ hσ_full,
      (D.globalSupportFun_eq_of_mem hΦ (σ := ⟨σ, hσ_full.1⟩) hvσ).symm⟩,
    by rintro _ ⟨ℓ, hℓ, rfl⟩; exact (mem_supportPolyhedron_iff_of_isComplete hΦ).mp hℓ v⟩

/-- Witness form of upper-envelope attainment over `Δ(D)`. -/
theorem exists_mem_supportPolyhedron_apply_eq {D : ToricCartierDivisor Φ} {hΦ : Φ.IsComplete}
    (hD : D.IsConvexSupport hΦ) (v : V) :
    (∃ ℓ ∈ D.supportPolyhedron, ℓ v = D.globalSupportFun hΦ v) ∧
      ∀ ℓ ∈ D.supportPolyhedron, ℓ v ≤ D.globalSupportFun hΦ v :=
  let ⟨⟨ℓ, hℓ, hℓv⟩, hbound⟩ := D.isGreatest_image_supportPolyhedron hD v
  ⟨⟨ℓ, hℓ, hℓv⟩, fun ℓ' hℓ' ↦ hbound ⟨ℓ', hℓ', rfl⟩⟩

/-- **Minkowski additivity of support polyhedra**: `Δ(D₁ + D₂) = Δ(D₁) + Δ(D₂)` for convex `D₁`,
`D₂` on complete `Φ`. -/
theorem supportPolyhedron_add {D₁ D₂ : ToricCartierDivisor Φ} {hΦ : Φ.IsComplete}
    (hD₁ : D₁.IsConvexSupport hΦ) (hD₂ : D₂.IsConvexSupport hΦ) :
    (D₁ + D₂).supportPolyhedron = D₁.supportPolyhedron + D₂.supportPolyhedron := by
  have hconv : (D₁ + D₂).IsConvexSupport hΦ :=
    (isConvexSupport_iff_subadditive hΦ).mpr fun v w ↦ by
      simp only [globalSupportFun_add]
      linarith [(isConvexSupport_iff_subadditive hΦ).mp hD₁ v w,
        (isConvexSupport_iff_subadditive hΦ).mp hD₂ v w]
  refine Set.Subset.antisymm ?_ (add_supportPolyhedron_subset D₁ D₂)
  rw [(D₁ + D₂).supportPolyhedron_eq_convexHull_fullDimCones hconv,
    D₁.supportPolyhedron_eq_convexHull_fullDimCones hD₁,
    D₂.supportPolyhedron_eq_convexHull_fullDimCones hD₂, ← convexHull_add]
  refine convexHull_mono ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨σ, hσ, rfl⟩, (map_add _ _ _).symm⟩

end CompleteSupportPolyhedron

section StrictConvexity

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ : Fan i} {D : ToricCartierDivisor Φ} {hΦ : Φ.IsComplete}

/-- Under strict convexity, each full-dimensional cone character defines an extreme point of
`D.supportPolyhedron`. -/
theorem IsStrictlyConvexSupport.realCharacter_mem_extremePoints
    (hD : D.IsStrictlyConvexSupport hΦ) {σ : Φ.cones} (hσ : σ.1 ∈ fullDimCones Φ) :
    Φ.lattice.realCharacter (D.charOfCone σ) ∈ D.supportPolyhedron.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr
    ⟨(D.isConvexSupport_iff_forall_fullDimCones_mem hΦ).mp hD.1 σ hσ,
      fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hker : Submodule.span ℝ (σ.1 : Set V) ≤
      LinearMap.ker (ℓ₁ - Φ.lattice.realCharacter (D.charOfCone σ)) :=
    Submodule.span_le.mpr fun v hv ↦ by
      have hv₁ := (mem_supportPolyhedron_iff_of_isComplete hΦ).mp hℓ₁ v
      have hv₂ := (mem_supportPolyhedron_iff_of_isComplete hΦ).mp hℓ₂ v
      have hv_eq := D.globalSupportFun_eq_of_mem hΦ hv
      have hcv := DFunLike.congr_fun hcomb v
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hcv
      have hsum_ab : (a + b) * D.globalSupportFun hΦ v = D.globalSupportFun hΦ v := by
        rw [hab, one_mul]
      have ha_nn := mul_nonneg ha.le (sub_nonneg.mpr hv₁)
      have hb_nn := mul_nonneg hb.le (sub_nonneg.mpr hv₂)
      have hdiff_zero := (mul_eq_zero.mp
        (by linarith : a * (D.globalSupportFun hΦ v - ℓ₁ v) = 0)).resolve_left ha.ne'
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply]
      linarith
  rw [hσ.2, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hker
  exact hker

/-- Under strict convexity, `D.charOfCone` is injective on full-dimensional cones. -/
theorem IsStrictlyConvexSupport.charOfCone_injective_on_fullDimCones
    (hD : D.IsStrictlyConvexSupport hΦ) {σ τ : Φ.cones}
    (hσ : σ.1 ∈ fullDimCones Φ) (hτ : τ.1 ∈ fullDimCones Φ)
    (heq : D.charOfCone σ = D.charOfCone τ) : σ = τ :=
  Subtype.ext (SetLike.coe_injective (by rw [← hD.2 σ hσ, ← hD.2 τ hτ, heq]))

/-- Under strict convexity, the extreme points of `D.supportPolyhedron` are precisely the real
characters attached to full-dimensional cones. -/
theorem IsStrictlyConvexSupport.extremePoints_supportPolyhedron_eq
    (hD : D.IsStrictlyConvexSupport hΦ) :
    D.supportPolyhedron.extremePoints ℝ = {ℓ : Module.Dual ℝ V | ∃ σ : Φ.cones,
      σ.1 ∈ fullDimCones Φ ∧ Φ.lattice.realCharacter (D.charOfCone σ) = ℓ} :=
  Set.Subset.antisymm (fun _ hℓ ↦ extremePoints_convexHull_subset <| by
      rwa [← D.supportPolyhedron_eq_convexHull_fullDimCones hD.1])
    (by rintro _ ⟨σ, hσ, rfl⟩; exact hD.realCharacter_mem_extremePoints hσ)

/-- Explicit bijection `Φ_full ≃ Ext(Δ(D))` sending `σ` to `m_{σ,ℝ}` under strict convexity. -/
noncomputable def IsStrictlyConvexSupport.fullDimConesEquivExtremePoints
    (hD : D.IsStrictlyConvexSupport hΦ) :
    {σ : Φ.cones // σ.1 ∈ fullDimCones Φ} ≃ D.supportPolyhedron.extremePoints ℝ :=
  Equiv.ofBijective
    (fun σ ↦ ⟨Φ.lattice.realCharacter (D.charOfCone σ.1), hD.realCharacter_mem_extremePoints σ.2⟩)
    ⟨fun σ τ h ↦ Subtype.ext <| hD.charOfCone_injective_on_fullDimCones σ.2 τ.2 <|
        Φ.lattice.realCharacter_injective (Subtype.mk.inj h),
      fun ⟨_, hℓ⟩ ↦ let ⟨σ, hσ, hσℓ⟩ := hD.extremePoints_supportPolyhedron_eq ▸ hℓ
        ⟨⟨σ, hσ⟩, Subtype.ext hσℓ⟩⟩

/-- Evaluation of `fullDimConesEquivExtremePoints` at a full-dimensional cone `σ`. -/
@[simp, grind =] theorem IsStrictlyConvexSupport.fullDimConesEquivExtremePoints_apply
    (hD : D.IsStrictlyConvexSupport hΦ) (σ : {σ : Φ.cones // σ.1 ∈ fullDimCones Φ}) :
    (hD.fullDimConesEquivExtremePoints σ : Module.Dual ℝ V) =
      Φ.lattice.realCharacter (D.charOfCone σ.1) := (rfl)

/-- Right-inverse evaluation for `fullDimConesEquivExtremePoints.symm`. -/
@[simp] theorem IsStrictlyConvexSupport.realCharacter_fullDimConesEquivExtremePoints_symm
    (hD : D.IsStrictlyConvexSupport hΦ) (p : D.supportPolyhedron.extremePoints ℝ) :
    Φ.lattice.realCharacter (D.charOfCone (hD.fullDimConesEquivExtremePoints.symm p).1) = p.1 :=
  congrArg Subtype.val (hD.fullDimConesEquivExtremePoints.apply_symm_apply p)

/-- Outer normal-cone recovery from `Δ_ℤ(D)` under strict convexity across `Φ`. -/
theorem IsStrictlyConvexSupport.cone_eq_normalCone_integralSupportSet
    (hD : D.IsStrictlyConvexSupport hΦ) {σ : Φ.cones} (hσ : σ.1 ∈ fullDimCones Φ) :
    (σ.1 : Set V) = {v : V | ∀ u ∈ D.integralSupportSet,
      Φ.lattice.realCharacter u v ≤ Φ.lattice.realCharacter (D.charOfCone σ) v} := by
  have hmem_σ := (D.isConvexSupport_iff_forall_fullDimCones_mem hΦ).mp hD.1 σ hσ
  rw [← hD.2 σ hσ]
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun heq u hu ↦ heq ▸ (mem_integralSupportSet_iff_of_isComplete hΦ).mp hu v, fun hall ↦
    le_antisymm ((mem_integralSupportSet_iff_of_isComplete hΦ).mp hmem_σ v) ?_⟩
  rw [D.globalSupportFun_eq_sup'_integralSupportSet hD.1 v]
  exact Finset.sup'_le _ _ fun u hu ↦ hall u ((D.finite_integralSupportSet hΦ).mem_toFinset.mp hu)

/-- Outer normal-cone recovery from `Δ(D)` under strict convexity across `Φ`. -/
theorem IsStrictlyConvexSupport.cone_eq_normalCone_supportPolyhedron
    (hD : D.IsStrictlyConvexSupport hΦ) {σ : Φ.cones} (hσ : σ.1 ∈ fullDimCones Φ) :
    (σ.1 : Set V) = {v : V | ∀ ℓ ∈ D.supportPolyhedron,
      ℓ v ≤ Φ.lattice.realCharacter (D.charOfCone σ) v} := by
  have hmem_σ : Φ.lattice.realCharacter (D.charOfCone σ) ∈ D.supportPolyhedron :=
    (D.isConvexSupport_iff_forall_fullDimCones_mem hΦ).mp hD.1 σ hσ
  rw [← hD.2 σ hσ]
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun heq ℓ hℓ ↦ heq ▸ (mem_supportPolyhedron_iff_of_isComplete hΦ).mp hℓ v, fun hall ↦ ?_⟩
  obtain ⟨⟨ℓ₀, hℓ₀, hℓ₀v⟩, -⟩ := D.exists_mem_supportPolyhedron_apply_eq hD.1 v
  exact le_antisymm ((mem_supportPolyhedron_iff_of_isComplete hΦ).mp hmem_σ v) (hℓ₀v ▸ hall ℓ₀ hℓ₀)

end StrictConvexity

end ToricCartierDivisor

end Fan

section ProjectiveLine

private def finOneCharOfInt (k : ℤ) : (Fin 1 → ℤ) →+ ℤ :=
  ⟨⟨fun n ↦ k * n 0, by simp⟩, fun a b ↦ by simp [mul_add]⟩

private theorem finOneCharOfInt_apply (k : ℤ) (n : Fin 1 → ℤ) :
    finOneCharOfInt k n = k * n 0 := rfl

private theorem finOne_eq_smul_one {R : Type*} [Ring R] (v : Fin 1 → R) : v = v 0 • 1 := by
  ext j
  simp [Subsingleton.elim j 0]

private theorem realCharacter_projectiveLine_apply (u : (Fin 1 → ℤ) →+ ℤ) (v : Fin 1 → ℝ) :
    projectiveLineFan.lattice.realCharacter u v = (u 1 : ℝ) * v 0 := by
  conv_lhs => rw [finOne_eq_smul_one v]
  rw [map_smul, smul_eq_mul, ← intCast_finOne_one, IsIntegralLattice.realCharacter_apply, mul_comm]

private theorem finOneChar_eq_finOneCharOfInt (u : (Fin 1 → ℤ) →+ ℤ) :
    u = finOneCharOfInt (u 1) := AddMonoidHom.ext fun n ↦ by
  rw [congrArg u (finOne_eq_smul_one n), map_zsmul, zsmul_eq_mul, finOneCharOfInt_apply,
    Int.cast_id, mul_comm]

private theorem affineRayCone_ne_bot : (affineRayCone : PointedCone ℝ (Fin 1 → ℝ)) ≠ ⊥ := fun h ↦ by
  have h1 : (1 : Fin 1 → ℝ) ∈ affineRayCone := by simp [mem_affineRayCone_iff]
  rw [h, Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 0)

private theorem negativeRayCone_ne_bot :
    (negativeRayCone : PointedCone ℝ (Fin 1 → ℝ)) ≠ ⊥ := fun h ↦ by
  have h1 : -(1 : Fin 1 → ℝ) ∈ negativeRayCone := by simp [mem_negativeRayCone_iff]
  rw [h, Submodule.mem_bot] at h1
  have h0 : (-1 : ℝ) = 0 := congrFun h1 0
  norm_num at h0

private theorem affineRayCone_ne_negativeRayCone : affineRayCone ≠ negativeRayCone := fun h ↦ by
  have h1 : (1 : Fin 1 → ℝ) ∈ affineRayCone := by simp [mem_affineRayCone_iff]
  rw [h, mem_negativeRayCone_iff] at h1
  norm_num at h1

private theorem span_finOne_ray {u : Fin 1 → ℝ} (hu : u 0 = 1 ∨ u 0 = -1) :
    Submodule.span ℝ (PointedCone.hull ℝ {u} : Set (Fin 1 → ℝ)) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
  have hv : v = (v 0 * u 0) • u := by
    ext j
    rw [Subsingleton.elim j 0]
    rcases hu with h | h <;> simp [h]
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (PointedCone.subset_hull rfl))

/-- The full-dimensional cones of `projectiveLineFan` are precisely the two rays `affineRayCone`
and `negativeRayCone`. -/
@[grind =] theorem mem_fullDimCones_projectiveLineFan {σ : PointedCone ℝ (Fin 1 → ℝ)} :
    σ ∈ Fan.fullDimCones projectiveLineFan ↔ σ = affineRayCone ∨ σ = negativeRayCone := by
  rw [Fan.mem_fullDimCones, mem_projectiveLineFan_cones]
  refine ⟨fun ⟨h, hspan⟩ ↦ h.elim (fun h0 ↦ ?_) id, fun h ↦ ?_⟩
  · subst h0
    have hbot : ((⊥ : PointedCone ℝ (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) = {0} := by ext x; simp
    rw [hbot, Submodule.span_zero_singleton] at hspan
    have h1 : (1 : Fin 1 → ℝ) ∈ (⊥ : Submodule ℝ (Fin 1 → ℝ)) := hspan.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    exact False.elim (one_ne_zero (congrFun h1 0))
  · exact h.elim (fun hp ↦ ⟨Or.inr (Or.inl hp), hp.symm ▸ affineRayCone_def ▸ span_finOne_ray
      (Or.inl rfl)⟩) fun hn ↦ ⟨Or.inr (Or.inr hn),
      hn.symm ▸ negativeRayCone_def ▸ span_finOne_ray (Or.inr rfl)⟩

/-- Degree-`d` torus-invariant Cartier divisor `m^{(d)}` on `projectiveLineFan` (`σ_+ ↦ d`,
`σ_- ↦ 0`, `⊥ ↦ 0`). -/
noncomputable def projectiveLineCartier (d : ℤ) : Fan.ToricCartierDivisor projectiveLineFan where
  charOfCone σ := by classical exact if σ.1 = affineRayCone then finOneCharOfInt d else 0
  realCharacter_eq_of_le := by
    classical
    intro τ σ hle v hv
    rcases (mem_projectiveLineFan_cones τ.1).mp τ.2 with hτ | hτ | hτ
    · rw [hτ, Submodule.mem_bot] at hv; subst hv; simp
    · rcases (mem_projectiveLineFan_cones σ.1).mp σ.2 with hσ0 | hσp | hσm
      · exact False.elim (affineRayCone_ne_bot (le_bot_iff.mp (hτ ▸ hσ0 ▸ hle)))
      · simp [hτ, hσp]
      · have h1 : (1 : Fin 1 → ℝ) ∈ negativeRayCone :=
          hσm ▸ hle (hτ.symm ▸ (mem_affineRayCone_iff 1).mpr zero_le_one)
        rw [mem_negativeRayCone_iff] at h1
        norm_num at h1
    · rcases (mem_projectiveLineFan_cones σ.1).mp σ.2 with hσ0 | hσp | hσm
      · exact False.elim (negativeRayCone_ne_bot (le_bot_iff.mp (hτ ▸ hσ0 ▸ hle)))
      · have h1 : -(1 : Fin 1 → ℝ) ∈ affineRayCone :=
          hσp ▸ hle (hτ.symm ▸ (mem_negativeRayCone_iff (-1)).mpr (by norm_num))
        rw [mem_affineRayCone_iff] at h1
        norm_num at h1
      · simp [hτ, hσm, affineRayCone_ne_negativeRayCone.symm]

/-- The zero-cone character of `projectiveLineCartier d` is `0`. -/
@[simp, grind =] theorem projectiveLineCartier_charOfCone_bot (d : ℤ) :
    (projectiveLineCartier d).charOfCone
      ⟨⊥, projectiveLineFan.bot_mem affineRayCone_mem_projectiveLineFan⟩ = 0 := by
  simp [projectiveLineCartier, affineRayCone_ne_bot.symm]

/-- Evaluation at `1` of the `affineRayCone` character of `projectiveLineCartier d` equals `d`. -/
@[simp, grind =] theorem projectiveLineCartier_charOfCone_affineRay (d : ℤ) :
    ((projectiveLineCartier d).charOfCone
      ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩) 1 = d := by
  simp [projectiveLineCartier, finOneCharOfInt_apply]

/-- The `negativeRayCone` character of `projectiveLineCartier d` is `0`. -/
@[simp, grind =] theorem projectiveLineCartier_charOfCone_negativeRay (d : ℤ) :
    (projectiveLineCartier d).charOfCone
      ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩ = 0 := by
  simp [projectiveLineCartier, affineRayCone_ne_negativeRayCone.symm]

/-- Explicit piecewise-linear formula for `(projectiveLineCartier d).globalSupportFun`. -/
theorem globalSupportFun_projectiveLineCartier (d : ℤ) (v : Fin 1 → ℝ) :
    (projectiveLineCartier d).globalSupportFun isComplete_projectiveLineFan v =
      if 0 ≤ v 0 then (d : ℝ) * v 0 else 0 := by
  split_ifs with hv
  · rw [(projectiveLineCartier d).globalSupportFun_eq_of_mem isComplete_projectiveLineFan
      (σ := ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩)
      ((mem_affineRayCone_iff v).mpr hv),
      realCharacter_projectiveLine_apply, projectiveLineCartier_charOfCone_affineRay]
  · rw [(projectiveLineCartier d).globalSupportFun_eq_of_mem isComplete_projectiveLineFan
      (σ := ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩)
      ((mem_negativeRayCone_iff v).mpr (le_of_not_ge hv)),
      projectiveLineCartier_charOfCone_negativeRay, map_zero, LinearMap.zero_apply]

/-- For `0 ≤ d`, `ψ_{m^{(d)}}(v) = max 0 (d * v 0)` (scaled Fubini–Study tropical potential). -/
theorem globalSupportFun_projectiveLineCartier_of_nonneg {d : ℤ} (hd : 0 ≤ d) (v : Fin 1 → ℝ) :
    (projectiveLineCartier d).globalSupportFun isComplete_projectiveLineFan v =
      max 0 ((d : ℝ) * v 0) := by
  rw [globalSupportFun_projectiveLineCartier]
  have hd_real : (0 : ℝ) ≤ d := by exact_mod_cast hd
  split_ifs with hv
  · exact (max_eq_right (mul_nonneg hd_real hv)).symm
  · exact (max_eq_left (mul_nonpos_of_nonneg_of_nonpos hd_real (le_of_not_ge hv))).symm

/-- Membership in `(projectiveLineCartier d).supportPolyhedron` means `0 ≤ ℓ 1 ≤ d`. -/
@[grind =] theorem mem_supportPolyhedron_projectiveLineCartier_iff {d : ℤ}
    {ℓ : Module.Dual ℝ (Fin 1 → ℝ)} :
    ℓ ∈ (projectiveLineCartier d).supportPolyhedron ↔ 0 ≤ ℓ 1 ∧ ℓ 1 ≤ d := by
  rw [Fan.ToricCartierDivisor.mem_supportPolyhedron_iff_of_isComplete isComplete_projectiveLineFan]
  refine ⟨fun h ↦ ?_, fun ⟨h0, hd⟩ v ↦ ?_⟩
  · have hpos := h 1
    have hneg := h (-1)
    rw [globalSupportFun_projectiveLineCartier] at hpos hneg
    simp only [Pi.one_apply, zero_le_one, ↓reduceIte, mul_one, Pi.neg_apply, map_neg] at hpos hneg
    rw [ite_eq_right (by norm_num : ¬(0 : ℝ) ≤ -1)] at hneg
    exact ⟨by linarith, hpos⟩
  · conv_lhs => rw [finOne_eq_smul_one v]
    rw [map_smul, smul_eq_mul, mul_comm, globalSupportFun_projectiveLineCartier]
    split_ifs with hv
    · exact mul_le_mul_of_nonneg_right hd hv
    · exact mul_nonpos_of_nonneg_of_nonpos h0 (le_of_not_ge hv)

/-- Membership in `(projectiveLineCartier d).integralSupportSet` means `0 ≤ u 1 ≤ d`. -/
@[grind =] theorem mem_integralSupportSet_projectiveLineCartier_iff {d : ℤ}
    {u : (Fin 1 → ℤ) →+ ℤ} :
    u ∈ (projectiveLineCartier d).integralSupportSet ↔ 0 ≤ u 1 ∧ u 1 ≤ d := by
  rw [← Fan.ToricCartierDivisor.realCharacter_mem_supportPolyhedron_iff,
    mem_supportPolyhedron_projectiveLineCartier_iff, realCharacter_projectiveLine_apply]
  simp only [Pi.one_apply, mul_one]
  exact ⟨fun ⟨h0, hd⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast hd⟩,
    fun ⟨h0, hd⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast hd⟩⟩

/-- For `0 ≤ d`, `(projectiveLineCartier d).supportPolyhedron` is nonempty with image `[0, d]`. -/
theorem supportPolyhedron_projectiveLineCartier_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    ((projectiveLineCartier d).supportPolyhedron).Nonempty ∧
      (fun ℓ : Module.Dual ℝ (Fin 1 → ℝ) ↦ ℓ 1) '' (projectiveLineCartier d).supportPolyhedron =
        Set.Icc (0 : ℝ) d := by
  refine ⟨⟨0, mem_supportPolyhedron_projectiveLineCartier_iff.mpr
    ⟨by simp, by simp only [LinearMap.zero_apply]; exact_mod_cast hd⟩⟩, ?_⟩
  ext r
  simp only [Set.mem_image, mem_supportPolyhedron_projectiveLineCartier_iff, Set.mem_Icc]
  exact ⟨fun ⟨_, hℓ, hr⟩ ↦ hr ▸ hℓ, fun hr ↦ ⟨r • LinearMap.proj 0, by simpa using hr, by simp⟩⟩

/-- For `0 ≤ d`, `(projectiveLineCartier d).integralSupportSet` is nonempty with image `[0, d]`. -/
theorem integralSupportSet_projectiveLineCartier_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    ((projectiveLineCartier d).integralSupportSet).Nonempty ∧
      (fun u : (Fin 1 → ℤ) →+ ℤ ↦ u 1) '' (projectiveLineCartier d).integralSupportSet =
        Set.Icc 0 d := by
  refine ⟨⟨0, mem_integralSupportSet_projectiveLineCartier_iff.mpr ⟨le_rfl, hd⟩⟩, ?_⟩
  ext k
  simp only [Set.mem_image, mem_integralSupportSet_projectiveLineCartier_iff, Set.mem_Icc]
  exact ⟨fun ⟨_, hu, hk⟩ ↦ hk ▸ hu, fun hk ↦
    ⟨finOneCharOfInt k, by simpa [finOneCharOfInt_apply] using hk, by simp [finOneCharOfInt_apply]⟩⟩

/-- For `0 ≤ d`, `(projectiveLineCartier d).integralSupportSet` has cardinality `d.toNat + 1`. -/
theorem ncard_integralSupportSet_projectiveLineCartier_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    (projectiveLineCartier d).integralSupportSet.ncard = d.toNat + 1 := by
  have hinj : Function.Injective (fun u : (Fin 1 → ℤ) →+ ℤ ↦ u 1) := fun u₁ u₂ h ↦ by
    have heq : u₁ 1 = u₂ 1 := h
    rw [finOneChar_eq_finOneCharOfInt u₁, finOneChar_eq_finOneCharOfInt u₂, heq]
  have hfin : Set.Icc (0 : ℤ) d = (Finset.Icc (0 : ℤ) d : Set ℤ) := by ext k; simp
  rw [← Set.ncard_image_of_injective _ hinj,
    (integralSupportSet_projectiveLineCartier_of_nonneg hd).2, hfin, Set.ncard_coe_finset,
    Int.card_Icc]
  omega

/-- For `d < 0`, `(projectiveLineCartier d).supportPolyhedron` is empty. -/
theorem supportPolyhedron_projectiveLineCartier_of_neg {d : ℤ} (hd : d < 0) :
    (projectiveLineCartier d).supportPolyhedron = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ by
  have hle := mem_supportPolyhedron_projectiveLineCartier_iff.mp h
  linarith [(Int.cast_lt_zero (R := ℝ)).mpr hd, hle.1, hle.2]

/-- For `d < 0`, `(projectiveLineCartier d).integralSupportSet` is empty. -/
theorem integralSupportSet_projectiveLineCartier_of_neg {d : ℤ} (hd : d < 0) :
    (projectiveLineCartier d).integralSupportSet = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ by
  have hmem := mem_integralSupportSet_projectiveLineCartier_iff.mp h
  omega

/-- `projectiveLineCartier d` has convex support iff `0 ≤ d`. -/
@[simp, grind =] theorem isConvexSupport_projectiveLineCartier_iff {d : ℤ} :
    (projectiveLineCartier d).IsConvexSupport isComplete_projectiveLineFan ↔ 0 ≤ d := by
  rw [(projectiveLineCartier d).isConvexSupport_iff_forall_fullDimCones_mem
    isComplete_projectiveLineFan]
  refine ⟨fun h ↦ ?_, fun hd σ hσ ↦ ?_⟩
  · have hmem := h ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩
      (mem_fullDimCones_projectiveLineFan.mpr (Or.inl rfl))
    rwa [mem_integralSupportSet_projectiveLineCartier_iff,
      projectiveLineCartier_charOfCone_affineRay, and_iff_left le_rfl] at hmem
  · rw [mem_integralSupportSet_projectiveLineCartier_iff]
    rcases mem_fullDimCones_projectiveLineFan.mp hσ with hpos | hneg
    · have hσ_eq : σ = ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩ := Subtype.ext hpos
      rw [hσ_eq, projectiveLineCartier_charOfCone_affineRay]
      exact ⟨hd, le_rfl⟩
    · have hσ_eq : σ = ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩ := Subtype.ext hneg
      rw [hσ_eq, projectiveLineCartier_charOfCone_negativeRay]
      exact ⟨le_rfl, hd⟩

/-- `projectiveLineCartier d` has strictly convex support across `projectiveLineFan` iff `0 < d`. -/
@[simp, grind =] theorem isStrictlyConvexSupport_projectiveLineCartier_iff {d : ℤ} :
    (projectiveLineCartier d).IsStrictlyConvexSupport isComplete_projectiveLineFan ↔ 0 < d := by
  rw [Fan.ToricCartierDivisor.isStrictlyConvexSupport_iff,
    isConvexSupport_projectiveLineCartier_iff]
  refine ⟨fun ⟨_, hstrict⟩ ↦ ?_, fun hd ↦ ?_⟩
  · by_contra hnot
    obtain rfl : d = 0 := by omega
    have hset := Set.ext_iff.mp (hstrict ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩
      (mem_fullDimCones_projectiveLineFan.mpr (Or.inl rfl))) (-1)
    simp [realCharacter_projectiveLine_apply,
      globalSupportFun_projectiveLineCartier_of_nonneg le_rfl, mem_affineRayCone_iff] at hset
    linarith
  · have hd_nn : 0 ≤ d := hd.le
    have hd_pos : (0 : ℝ) < d := Int.cast_pos.mpr hd
    refine ⟨hd_nn, fun σ hσ ↦ ?_⟩
    rcases mem_fullDimCones_projectiveLineFan.mp hσ with hpos | hneg
    · have hσ_eq : σ = ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩ := Subtype.ext hpos
      rw [hσ_eq]
      ext v
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_affineRayCone_iff,
        realCharacter_projectiveLine_apply, projectiveLineCartier_charOfCone_affineRay,
        globalSupportFun_projectiveLineCartier_of_nonneg hd_nn]
      exact ⟨fun heq ↦ nonneg_of_mul_nonneg_right (heq ▸ le_max_left _ _) hd_pos,
        fun hv ↦ (max_eq_right (mul_nonneg hd_pos.le hv)).symm⟩
    · have hσ_eq : σ = ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩ := Subtype.ext hneg
      rw [hσ_eq]
      ext v
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_negativeRayCone_iff,
        projectiveLineCartier_charOfCone_negativeRay, map_zero, LinearMap.zero_apply,
        globalSupportFun_projectiveLineCartier_of_nonneg hd_nn]
      exact ⟨fun heq ↦ nonpos_of_mul_nonpos_right
          (by have hmax := le_max_right (0 : ℝ) ((d : ℝ) * v 0); linarith) hd_pos,
        fun hv ↦ (max_eq_left (mul_nonpos_of_nonneg_of_nonpos hd_pos.le hv)).symm⟩

/-- Non-vacuity `[Nontrivial]` witness: `Fan.ToricCartierDivisor projectiveLineFan` is nontrivial
(witnessed by `projectiveLineCartier 0 ≠ projectiveLineCartier 1`). -/
theorem nontrivial_toricCartierDivisor_projectiveLineFan :
    Nontrivial (Fan.ToricCartierDivisor projectiveLineFan) :=
  ⟨⟨projectiveLineCartier 0, projectiveLineCartier 1, fun h ↦ by
    have h01 := congrArg (fun D : Fan.ToricCartierDivisor projectiveLineFan ↦
      D.charOfCone ⟨affineRayCone, affineRayCone_mem_projectiveLineFan⟩ 1) h
    rw [projectiveLineCartier_charOfCone_affineRay,
      projectiveLineCartier_charOfCone_affineRay] at h01
    exact zero_ne_one h01⟩⟩

-- Non-vacuity and sharpness checks on `projectiveLineFan`: strictly convex (`d = 1`),
-- convex non-strict (`d = 0`), and non-convex (`d = -1`) Cartier divisors.
example : ∃ D : Fan.ToricCartierDivisor projectiveLineFan,
    D.IsStrictlyConvexSupport isComplete_projectiveLineFan :=
  ⟨projectiveLineCartier 1, isStrictlyConvexSupport_projectiveLineCartier_iff.mpr zero_lt_one⟩

example : ∃ D : Fan.ToricCartierDivisor projectiveLineFan,
    D.IsConvexSupport isComplete_projectiveLineFan ∧
      ¬ D.IsStrictlyConvexSupport isComplete_projectiveLineFan :=
  ⟨projectiveLineCartier 0, isConvexSupport_projectiveLineCartier_iff.mpr le_rfl,
    fun h ↦ lt_irrefl (0 : ℤ) (isStrictlyConvexSupport_projectiveLineCartier_iff.mp h)⟩

example : ∃ D : Fan.ToricCartierDivisor projectiveLineFan,
    ¬ D.IsConvexSupport isComplete_projectiveLineFan :=
  ⟨projectiveLineCartier (-1), fun h ↦ by
    have h0 := isConvexSupport_projectiveLineCartier_iff.mp h
    omega⟩

end ProjectiveLine

end PaperLib.Toric
