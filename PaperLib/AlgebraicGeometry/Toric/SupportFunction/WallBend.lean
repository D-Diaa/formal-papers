/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Projectivity
public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.WallGeometry

import Mathlib.Algebra.Module.Submodule.Union

/-!
# Toric Wall-Bend Functionals, Convexity Criterion, and Subdivision Wall Dichotomy

For a smooth complete toric fan `Φ` in an integral lattice `i : N →+ V`, every wall `τ` carries a
canonical linear wall-bend functional `realWallBend` on `Φ.Ray → ℝ` and its specialization
`wallBend` to `SupportFunction Φ`, defined via the smooth wall relation
`u_{ρ₁} + u_{ρ₂} = ∑_{ρ ⊆ τ} c_ρ u_ρ` across the adjacent maximal cones containing `τ`. We prove,
under standard Lean axioms, the supporting-character difference formula, the wall-bend
characterization of maximal strict upper convexity (Cox–Little–Schenck, Theorem 6.1.14), a linear
wall-bend obstruction to projectivity, the inherited-versus-interior wall dichotomy for
subdivisions `Γ ⪯ A` (including topological interiority of the barycenter for interior walls), and
concrete witnesses on `projectiveLineFan`.

## Main definitions

* `TauCeti.Toric.Fan.realWallBend`: the canonical `ℝ`-linear wall-bend functional on `Φ.Ray → ℝ`
  across a wall `τ` of a smooth complete toric fan `Φ`.
* `TauCeti.Toric.Fan.wallBend`: the wall-bend invariant of an integral support function
  `h : SupportFunction Φ` across a wall `τ`.
* `TauCeti.Toric.Fan.IsInheritedWall`: predicate asserting that a wall `τ` of `Γ` lies in a wall
  of `A` for a subdivision `Γ ⪯ A`.
* `TauCeti.Toric.Fan.IsInteriorWall`: predicate asserting that a wall `τ` of `Γ` has all adjacent
  maximal cones of `Γ` contained in a single maximal cone of `A`.

## Main results

* `TauCeti.Toric.Fan.realWallBend_eq`: invariance of `realWallBend` under any choice of adjacent
  maximal cones, opposite rays, and smooth wall-relation coefficients.
* `TauCeti.Toric.Fan.wallBend_eq_sub_character`,
  `TauCeti.Toric.Fan.wallBend_eq_zero_of_linear_on_union`,
  `TauCeti.Toric.Fan.wallBend_ofCharacter`: supporting-character difference formula and vanishing
  on locally or globally linear support functions.
* `TauCeti.Toric.Fan.wallBend_pos_of_isStrictlyUpperConvexOnMaximal`,
  `TauCeti.Toric.Fan.wallBend_pos_of_isRelativelyStrictlyUpperConvex`,
  `TauCeti.Toric.Fan.isStrictlyUpperConvexOnMaximal_of_forall_wallBend_pos`,
  `TauCeti.Toric.Fan.isStrictlyUpperConvexOnMaximal_iff_forall_wallBend_pos`: wall-bend criterion
  for strict upper convexity on maximal cones (Cox–Little–Schenck, Theorem 6.1.14).
* `TauCeti.Toric.Fan.not_isProjective_of_exists_wallBend_obstruction`: linear wall-bend
  obstruction to projectivity of a smooth complete fan.
* `TauCeti.Toric.Fan.IsInteriorWall.barycenter_mem_interior`,
  `TauCeti.Toric.Fan.not_isInheritedWall_and_isInteriorWall`,
  `TauCeti.Toric.Fan.IsInheritedWall.exists_adjacent_in_distinct_maximal`,
  `TauCeti.Toric.Fan.isInheritedWall_or_isInteriorWall`: partition of subdivision walls into
  inherited and interior walls, with barycenter interiority and adjacent-cone separation.
* `TauCeti.Toric.Fan.wallBend_primeDivisor_projectiveLineFan`,
  `TauCeti.Toric.Fan.wallBend_zero_projectiveLineFan`: concrete wall-bend witnesses on `ℙ¹`.

## References

* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics,
  vol. 124, American Mathematical Society, 2011, Theorem 6.1.14 and §§6.1, 6.4.
  DOI: `10.1090/gsm/124`.
* T. Oda, *Convex Bodies and Algebraic Geometry: An Introduction to the Theory of Toric Varieties*,
  Ergebnisse der Mathematik und ihrer Grenzgebiete (3), vol. 15, Springer, 1987.
  DOI: `10.1007/978-3-642-72547-0`.
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies, vol. 131, Princeton
  University Press, 1993. DOI: `10.1515/9781400882526`.

## Tags

toric variety, fan, support function, wall bend, strict upper convexity, projective fan,
fan subdivision
-/

public section

namespace TauCeti.Toric.Fan

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

section WallBendFunctional

/-- Auxiliary: if `i (Φ.rayGenerator ρ) ∈ σ`, then `ρ.toCone.1 ≤ σ`. -/
private lemma toCone_le_of_rayGenerator_mem {Φ : Fan i} {ρ : Φ.Ray} {σ : PointedCone ℝ V}
    (h : i (Φ.rayGenerator ρ) ∈ σ) : ρ.toCone.1 ≤ σ := by
  rw [Φ.toCone_eq_hull_rayGenerator ρ]; exact Submodule.span_le.2 (Set.singleton_subset_iff.2 h)

/-- Auxiliary: the opposite ray generator of `σ₂` across `τ = σ₁ ⊓ σ₂` does not lie in `σ₁`. -/
private lemma rayGenerator_notMem_other_maximal {Φ : Fan i} {τ σ₁ σ₂ : PointedCone ℝ V}
    (hinf : σ₁ ⊓ σ₂ = τ) {ρ₂ : Φ.Ray} (hρ₂σ : ρ₂.toCone.1 ≤ σ₂) (hρ₂τ : ¬ ρ₂.toCone.1 ≤ τ) :
    i (Φ.rayGenerator ρ₂) ∉ σ₁ := fun hmem ↦
  hρ₂τ (toCone_le_of_rayGenerator_mem (hinf ▸ ⟨hmem, hρ₂σ (Φ.rayGenerator_mem ρ₂)⟩))

/-- Auxiliary: extract the pair of distinct adjacent maximal cones across a wall `τ`. -/
private lemma exists_adjacent_pair_of_isWall {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) :
    ∃ σ₁ σ₂ : PointedCone ℝ V,
      Φ.IsMaximalCone σ₁ ∧ Φ.IsMaximalCone σ₂ ∧ τ ≤ σ₁ ∧ τ ≤ σ₂ ∧ σ₁ ⊓ σ₂ = τ ∧ σ₁ ≠ σ₂ ∧
      (∀ σ ∈ Φ.cones, τ ≤ σ → σ ≠ τ → σ = σ₁ ∨ σ = σ₂) := by
  obtain ⟨m, hm_prim, hm_ker⟩ := exists_isPrimitive_wallNormal hreg hτ
  obtain ⟨⟨σ₁, σ₂⟩, ⟨hσ₁, hσ₂, hτσ₁, hτσ₂, hinf, -, -, -, -, hall⟩, -⟩ :=
    existsUnique_adjacentMaximalCones hreg hcomp hτ hm_prim hm_ker
  refine ⟨σ₁, σ₂, hσ₁, hσ₂, hτσ₁, hτσ₂, hinf, fun heq ↦ ?_, hall⟩
  exact hσ₂.not_isWall ((by simpa [heq] using hinf : σ₂ = τ) ▸ hτ)

/-- Auxiliary: canonical smooth wall-relation data `(σ₁, σ₂, ρ₁, ρ₂, c)` for a wall `τ`. -/
private lemma exists_wallRelationData {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) :
    ∃ (σ₁ σ₂ : PointedCone ℝ V) (ρ₁ ρ₂ : Φ.Ray) (c : {r : Φ.Ray // r.toCone.1 ≤ τ} → ℤ),
      Φ.IsMaximalCone σ₁ ∧ Φ.IsMaximalCone σ₂ ∧ τ ≤ σ₁ ∧ τ ≤ σ₂ ∧ σ₁ ≠ σ₂ ∧
      (∀ σ ∈ Φ.cones, τ ≤ σ → σ ≠ τ → σ = σ₁ ∨ σ = σ₂) ∧
      ρ₁.toCone.1 ≤ σ₁ ∧ ¬ ρ₁.toCone.1 ≤ τ ∧ ρ₂.toCone.1 ≤ σ₂ ∧ ¬ ρ₂.toCone.1 ≤ τ ∧
      Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂ =
        ∑ r ∈ (Set.toFinite (Set.univ : Set {r : Φ.Ray // r.toCone.1 ≤ τ})).toFinset,
          c r • Φ.rayGenerator r.1 := by
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hτσ₁, hτσ₂, -, hne, hall⟩ :=
    exists_adjacent_pair_of_isWall hreg hcomp hτ
  obtain ⟨ρ₁, ⟨hρ₁σ, hρ₁τ⟩, -⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₁ hτσ₁
  obtain ⟨ρ₂, ⟨hρ₂σ, hρ₂τ⟩, -⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₂ hτσ₂
  obtain ⟨c, hc, -⟩ := existsUnique_wallRelation hreg hcomp hτ hσ₁ hσ₂ hτσ₁ hτσ₂ hne
    hρ₁σ hρ₁τ hρ₂σ hρ₂τ
  exact ⟨σ₁, σ₂, ρ₁, ρ₂, c, hσ₁, hσ₂, hτσ₁, hτσ₂, hne, hall, hρ₁σ, hρ₁τ, hρ₂σ, hρ₂τ, hc⟩

/-- The canonical real linear wall-bend functional on `Φ.Ray → ℝ` across a wall `τ` of a smooth
complete fan `Φ`, given by `f ↦ ∑_{ρ ⊆ τ} c_ρ f(ρ) - f(ρ₁) - f(ρ₂)` for the smooth wall relation
`u_{ρ₁} + u_{ρ₂} = ∑_{ρ ⊆ τ} c_ρ u_ρ`. -/
noncomputable def realWallBend (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) : (Φ.Ray → ℝ) →ₗ[ℝ] ℝ :=
  let hs₂ := Classical.choose_spec (Classical.choose_spec (exists_wallRelationData hreg hcomp hτ))
  let ρ₁ := Classical.choose hs₂; let hr₁ := Classical.choose_spec hs₂
  let ρ₂ := Classical.choose hr₁; let c := Classical.choose (Classical.choose_spec hr₁)
  let S := (Set.toFinite (Set.univ : Set {r : Φ.Ray // r.toCone.1 ≤ τ})).toFinset
  { toFun := fun f ↦ ∑ r ∈ S, (c r : ℝ) * f r.1 - f ρ₁ - f ρ₂
    map_add' := fun f g ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    map_smul' := fun a f ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [show ∑ r ∈ S, (c r : ℝ) * (a * f r.1) = a * ∑ r ∈ S, (c r : ℝ) * f r.1 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring }

/-- Invariance formula for `realWallBend`: for any distinct maximal cones `σ₁, σ₂` containing `τ`,
opposite rays `ρ₁, ρ₂`, and integral wall-relation coefficients `c`,
`realWallBend Φ hreg hcomp hτ f = ∑_{ρ ⊆ τ} (c_ρ : ℝ) * f(ρ) - f(ρ₁) - f(ρ₂)`. -/
theorem realWallBend_eq {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ σ₁ σ₂ : PointedCone ℝ V} (hτ : Φ.IsWall τ)
    (hσ₁ : Φ.IsMaximalCone σ₁) (hσ₂ : Φ.IsMaximalCone σ₂)
    (hτσ₁ : τ ≤ σ₁) (hτσ₂ : τ ≤ σ₂) (hne : σ₁ ≠ σ₂)
    {ρ₁ ρ₂ : Φ.Ray} (hρ₁σ : ρ₁.toCone.1 ≤ σ₁) (hρ₁τ : ¬ ρ₁.toCone.1 ≤ τ)
    (hρ₂σ : ρ₂.toCone.1 ≤ σ₂) (hρ₂τ : ¬ ρ₂.toCone.1 ≤ τ)
    {c : {r : Φ.Ray // r.toCone.1 ≤ τ} → ℤ}
    (hc : Φ.rayGenerator ρ₁ + Φ.rayGenerator ρ₂ =
      ∑ r ∈ (Set.toFinite (Set.univ : Set {r : Φ.Ray // r.toCone.1 ≤ τ})).toFinset,
        c r • Φ.rayGenerator r.1)
    (f : Φ.Ray → ℝ) :
    realWallBend Φ hreg hcomp hτ f =
      ∑ r ∈ (Set.toFinite (Set.univ : Set {r : Φ.Ray // r.toCone.1 ≤ τ})).toFinset,
        (c r : ℝ) * f r.1 - f ρ₁ - f ρ₂ := by
  let hs₂ := Classical.choose_spec (Classical.choose_spec (exists_wallRelationData hreg hcomp hτ))
  let r₁ := Classical.choose hs₂; let hr₁ := Classical.choose_spec hs₂
  let r₂ := Classical.choose hr₁; let hr₂ := Classical.choose_spec hr₁
  let c₀ := Classical.choose hr₂
  obtain ⟨hs₁max, hs₂max, hτs₁, hτs₂, hsne, hall, hr₁σ, hr₁τ, hr₂σ, hr₂τ, hc₀⟩ :=
    Classical.choose_spec hr₂
  change (∑ r ∈ (Set.toFinite (Set.univ : Set {r : Φ.Ray // r.toCone.1 ≤ τ})).toFinset,
    (c₀ r : ℝ) * f r.1 - f r₁ - f r₂) = _
  have h1 := hall σ₁ (Φ.isMaximalCone_iff.1 hσ₁).1 hτσ₁ (fun h ↦ hσ₁.not_isWall (h ▸ hτ))
  have h2 := hall σ₂ (Φ.isMaximalCone_iff.1 hσ₂).1 hτσ₂ (fun h ↦ hσ₂.not_isWall (h ▸ hτ))
  have huniq := existsUnique_wallRelation hreg hcomp hτ hs₁max hs₂max hτs₁ hτs₂ hsne
    hr₁σ hr₁τ hr₂σ hr₂τ
  have hu₁ := hreg.existsUnique_oppositeRay_of_isWall hτ hs₁max hτs₁
  have hu₂ := hreg.existsUnique_oppositeRay_of_isWall hτ hs₂max hτs₂
  rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
  · exact (hne heq.symm).elim
  · subst heq
    have h₁ := hu₁.unique ⟨hρ₁σ, hρ₁τ⟩ ⟨hr₁σ, hr₁τ⟩; have h₂ := hu₂.unique ⟨hρ₂σ, hρ₂τ⟩ ⟨hr₂σ, hr₂τ⟩
    subst h₁ h₂; rw [huniq.unique hc hc₀]
  · subst heq
    have h₁ := hu₂.unique ⟨hρ₁σ, hρ₁τ⟩ ⟨hr₂σ, hr₂τ⟩; have h₂ := hu₁.unique ⟨hρ₂σ, hρ₂τ⟩ ⟨hr₁σ, hr₁τ⟩
    subst h₁ h₂; rw [huniq.unique ((add_comm _ _).trans hc) hc₀]; ring
  · exact (hne heq.symm).elim

/-- The wall-bend invariant of an integral support function across a wall `τ`. -/
noncomputable def wallBend (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) (h : SupportFunction Φ) : ℝ :=
  realWallBend Φ hreg hcomp hτ fun ρ ↦ h ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩

/-- Definitional unfolding of `wallBend`. -/
theorem wallBend_def (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) (h : SupportFunction Φ) :
    wallBend Φ hreg hcomp hτ h = realWallBend Φ hreg hcomp hτ
      fun ρ ↦ h ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ := (rfl)

/-- The wall bend of the zero support function is `0`. -/
@[simp, grind =] theorem wallBend_zero (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) : wallBend Φ hreg hcomp hτ 0 = 0 := by
  rw [wallBend_def, show (fun ρ : Φ.Ray ↦ (0 : SupportFunction Φ)
    ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩) = 0 by ext ρ; simp, map_zero]

/-- `wallBend` is additive in the support function. -/
@[simp, grind =] theorem wallBend_add (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) (h₁ h₂ : SupportFunction Φ) :
    wallBend Φ hreg hcomp hτ (h₁ + h₂) =
      wallBend Φ hreg hcomp hτ h₁ + wallBend Φ hreg hcomp hτ h₂ := by
  rw [wallBend_def, wallBend_def, wallBend_def, ← map_add]; congr 1

/-- `wallBend` is homogeneous with respect to natural-number scaling. -/
@[simp, grind =] theorem wallBend_nsmul (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) (k : ℕ) (h : SupportFunction Φ) :
    wallBend Φ hreg hcomp hτ (k • h) = (k : ℝ) * wallBend Φ hreg hcomp hτ h := by
  rw [wallBend_def, wallBend_def, ← smul_eq_mul, ← map_smul]; congr 1; ext ρ; simp [nsmul_eq_mul]

/-- `wallBend` is homogeneous with respect to integer scaling. -/
@[simp, grind =] theorem wallBend_zsmul (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) (k : ℤ) (h : SupportFunction Φ) :
    wallBend Φ hreg hcomp hτ (k • h) = (k : ℝ) * wallBend Φ hreg hcomp hτ h := by
  rw [wallBend_def, wallBend_def, ← smul_eq_mul, ← map_smul]; congr 1; ext ρ; simp [zsmul_eq_mul]

/-- `wallBend` respects negation. -/
@[simp, grind =] theorem wallBend_neg (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) (h : SupportFunction Φ) :
    wallBend Φ hreg hcomp hτ (-h) = -wallBend Φ hreg hcomp hτ h := by
  rw [wallBend_def, wallBend_def, ← map_neg]; congr 1

/-- `wallBend` respects subtraction. -/
@[simp, grind =] theorem wallBend_sub (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) (h₁ h₂ : SupportFunction Φ) :
    wallBend Φ hreg hcomp hτ (h₁ - h₂) =
      wallBend Φ hreg hcomp hτ h₁ - wallBend Φ hreg hcomp hτ h₂ := by
  rw [wallBend_def, wallBend_def, wallBend_def, ← map_sub]; congr 1

/-- Supporting-character difference formula: if `σ₁ ≠ σ₂` are the adjacent maximal cones across a
wall `τ` with supporting characters `m₁, m₂` for `h` and `ρ₂` is the opposite ray of `σ₂`, then
`wallBend Φ hreg hcomp hτ h = (m₁ - m₂)_ℝ(i(u_{ρ₂}))`. -/
theorem wallBend_eq_sub_character {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ σ₁ σ₂ : PointedCone ℝ V} (hτ : Φ.IsWall τ)
    (hσ₁ : Φ.IsMaximalCone σ₁) (hσ₂ : Φ.IsMaximalCone σ₂)
    (hτσ₁ : τ ≤ σ₁) (hτσ₂ : τ ≤ σ₂) (hne : σ₁ ≠ σ₂)
    {ρ₂ : Φ.Ray} (hρ₂σ : ρ₂.toCone.1 ≤ σ₂) (hρ₂τ : ¬ ρ₂.toCone.1 ≤ τ)
    {h : SupportFunction Φ} {m₁ m₂ : N →+ ℤ}
    (hm₁ : ∀ (x : V) (hx : x ∈ σ₁),
      h ⟨x, Φ.subset_support (Φ.isMaximalCone_iff.1 hσ₁).1 hx⟩ = Φ.lattice.realCharacter m₁ x)
    (hm₂ : ∀ (x : V) (hx : x ∈ σ₂),
      h ⟨x, Φ.subset_support (Φ.isMaximalCone_iff.1 hσ₂).1 hx⟩ = Φ.lattice.realCharacter m₂ x) :
    wallBend Φ hreg hcomp hτ h = Φ.lattice.realCharacter (m₁ - m₂) (i (Φ.rayGenerator ρ₂)) := by
  obtain ⟨ρ₁, ⟨hρ₁σ, hρ₁τ⟩, -⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₁ hτσ₁
  obtain ⟨c, hc, -⟩ := existsUnique_wallRelation hreg hcomp hτ hσ₁ hσ₂ hτσ₁ hτσ₂ hne
    hρ₁σ hρ₁τ hρ₂σ hρ₂τ
  rw [wallBend_def, realWallBend_eq hreg hcomp hτ hσ₁ hσ₂ hτσ₁ hτσ₂ hne hρ₁σ hρ₁τ hρ₂σ hρ₂τ hc]
  have hsum : ∑ r ∈ (Set.toFinite (Set.univ : Set {r : Φ.Ray // r.toCone.1 ≤ τ})).toFinset,
      (c r : ℝ) * h ⟨i (Φ.rayGenerator r.1), Φ.rayGenerator_mem_support r.1⟩ =
      Φ.lattice.realCharacter m₁ (i (Φ.rayGenerator ρ₁)) +
        Φ.lattice.realCharacter m₁ (i (Φ.rayGenerator ρ₂)) := by
    rw [Finset.sum_congr rfl fun r _ ↦ by
      rw [hm₁ _ (hτσ₁ (r.2 (Φ.rayGenerator_mem r.1))), ← smul_eq_mul, ← map_smul,
        Int.cast_smul_eq_zsmul ℝ, ← map_zsmul], ← map_sum, ← map_sum, ← hc, map_add, map_add]
  rw [hsum, hm₁ _ (hρ₁σ (Φ.rayGenerator_mem ρ₁)),
    hm₂ _ (hρ₂σ (Φ.rayGenerator_mem ρ₂)), map_sub, LinearMap.sub_apply]; ring

/-- If `h` agrees with a single character on the union of the two adjacent maximal cones across `τ`,
then `wallBend Φ hreg hcomp hτ h = 0`. -/
theorem wallBend_eq_zero_of_linear_on_union {Φ : Fan i} (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {τ σ₁ σ₂ : PointedCone ℝ V} (hτ : Φ.IsWall τ)
    (hσ₁ : Φ.IsMaximalCone σ₁) (hσ₂ : Φ.IsMaximalCone σ₂)
    (hτσ₁ : τ ≤ σ₁) (hτσ₂ : τ ≤ σ₂) (hne : σ₁ ≠ σ₂) {h : SupportFunction Φ}
    (hlin : ∃ m : N →+ ℤ,
      (∀ (x : V) (hx : x ∈ σ₁),
        h ⟨x, Φ.subset_support (Φ.isMaximalCone_iff.1 hσ₁).1 hx⟩ = Φ.lattice.realCharacter m x) ∧
      (∀ (x : V) (hx : x ∈ σ₂),
        h ⟨x, Φ.subset_support (Φ.isMaximalCone_iff.1 hσ₂).1 hx⟩ = Φ.lattice.realCharacter m x)) :
    wallBend Φ hreg hcomp hτ h = 0 := by
  obtain ⟨m, hm₁, hm₂⟩ := hlin
  obtain ⟨ρ₂, ⟨hρ₂σ, hρ₂τ⟩, -⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₂ hτσ₂
  rw [wallBend_eq_sub_character hreg hcomp hτ hσ₁ hσ₂ hτσ₁ hτσ₂ hne hρ₂σ hρ₂τ hm₁ hm₂, sub_self,
    map_zero, LinearMap.zero_apply]

/-- Every globally linear support function `Φ.ofCharacter m` has zero wall bend across every
wall. -/
@[simp, grind =] theorem wallBend_ofCharacter (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) (m : N →+ ℤ) :
    wallBend Φ hreg hcomp hτ (Φ.ofCharacter m) = 0 := by
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hτσ₁, hτσ₂, -, hne, -⟩ := exists_adjacent_pair_of_isWall hreg hcomp hτ
  refine wallBend_eq_zero_of_linear_on_union hreg hcomp hτ hσ₁ hσ₂ hτσ₁ hτσ₂ hne
    ⟨-m, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp

end WallBendFunctional

section WallBendConvexity

/-- Strict upper convexity on maximal cones implies strictly positive wall bend across every
wall. -/
theorem wallBend_pos_of_isStrictlyUpperConvexOnMaximal {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {h : SupportFunction Φ} (hh : h.IsStrictlyUpperConvexOnMaximal)
    {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ) : 0 < wallBend Φ hreg hcomp hτ h := by
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hτσ₁, hτσ₂, hinf, hne, -⟩ :=
    exists_adjacent_pair_of_isWall hreg hcomp hτ
  obtain ⟨ρ₂, ⟨hρ₂σ, hρ₂τ⟩, -⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₂ hτσ₂
  obtain ⟨m₁, hm₁eq, hm₁lt⟩ :=
    (SupportFunction.isStrictlyUpperConvexOnMaximal_iff.1 hh).2 σ₁ hσ₁.maximal
  obtain ⟨m₂, hm₂eq⟩ := h.exists_character σ₂ (Φ.isMaximalCone_iff.1 hσ₂).1
  simp only [SupportFunction.toFun_eq_coe] at hm₂eq
  rw [wallBend_eq_sub_character hreg hcomp hτ hσ₁ hσ₂ hτσ₁ hτσ₂ hne hρ₂σ hρ₂τ hm₁eq hm₂eq,
    map_sub, LinearMap.sub_apply]
  linarith [hm₁lt ⟨i (Φ.rayGenerator ρ₂), Φ.rayGenerator_mem_support ρ₂⟩
    (rayGenerator_notMem_other_maximal hinf hρ₂σ hρ₂τ), hm₂eq _ (hρ₂σ (Φ.rayGenerator_mem ρ₂))]

/-- If `g` is relatively strictly upper convex for `Φ ⪯ Ψ` and a cone `σ ∈ Ψ.cones` contains both
adjacent maximal cones of `Φ` across a wall `τ`, then `0 < wallBend Φ hreg hcomp hτ g`. -/
theorem wallBend_pos_of_isRelativelyStrictlyUpperConvex {Φ Ψ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) (hsub : Φ.IsSubdivision Ψ) {g : SupportFunction Φ}
    (hg : g.IsRelativelyStrictlyUpperConvex hsub) {τ : PointedCone ℝ V} (hτ : Φ.IsWall τ)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Ψ.cones)
    (hcontain : ∀ C : PointedCone ℝ V, Φ.IsMaximalCone C → τ ≤ C → C ≤ σ) :
    0 < wallBend Φ hreg hcomp hτ g := by
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hτσ₁, hτσ₂, hinf, hne, -⟩ :=
    exists_adjacent_pair_of_isWall hreg hcomp hτ
  obtain ⟨ρ₂, ⟨hρ₂σ, hρ₂τ⟩, -⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₂ hτσ₂
  obtain ⟨m₁, hm₁eq, hm₁lt⟩ := (SupportFunction.isRelativelyStrictlyUpperConvex_iff hsub).1 hg σ hσ
    σ₁ ⟨⟨(Φ.isMaximalCone_iff.1 hσ₁).1, hcontain σ₁ hσ₁ hτσ₁⟩,
      fun _ hc hle ↦ hσ₁.maximal.le_of_ge hc.1 hle⟩
  obtain ⟨m₂, hm₂eq⟩ := g.exists_character σ₂ (Φ.isMaximalCone_iff.1 hσ₂).1
  simp only [SupportFunction.toFun_eq_coe] at hm₂eq
  rw [wallBend_eq_sub_character hreg hcomp hτ hσ₁ hσ₂ hτσ₁ hτσ₂ hne hρ₂σ hρ₂τ hm₁eq hm₂eq,
    map_sub, LinearMap.sub_apply]
  linarith [hm₁lt (i (Φ.rayGenerator ρ₂)) (hcontain σ₂ hσ₂ hτσ₂ (hρ₂σ (Φ.rayGenerator_mem ρ₂)))
    (rayGenerator_notMem_other_maximal hinf hρ₂σ hρ₂τ), hm₂eq _ (hρ₂σ (Φ.rayGenerator_mem ρ₂))]

/-- Auxiliary: preimage of a regular maximal cone along a real affine line is closed in `ℝ`. -/
private lemma isClosed_line_mem_maximal {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ) (x y : V) :
    IsClosed {t : ℝ | (1 - t) • x + t • y ∈ σ} := by
  obtain ⟨b, -, hmem, -⟩ := hreg.maximalCone_basis_and_facets hσ
  rw [show {t : ℝ | (1 - t) • x + t • y ∈ σ} = ⋂ r : ToricRay σ, {t : ℝ | 0 ≤
      (1 - t) * Φ.lattice.realCharacter (b.coord r).toAddMonoidHom x +
      t * Φ.lattice.realCharacter (b.coord r).toAddMonoidHom y} by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_iInter, hmem, map_add, map_smul, smul_eq_mul]]
  exact isClosed_iInter fun _ ↦ isClosed_le continuous_const
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

/-- Auxiliary: a proper face of a fan cone has strictly smaller dimension. -/
private lemma coneDim_lt_of_proper_face {Φ : Fan i} {τ σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hface : τ.IsFaceOf σ) (hne : τ ≠ σ) : coneDim τ < coneDim σ := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  rw [coneDim_def, coneDim_def]
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (Submodule.span_mono hface.le) ?_)
  intro hspan
  obtain ⟨f, -, hf_zero⟩ := hface.exists_nonneg_linear_zero_iff (Φ.isToricCone hσ).fg
  have hker : Submodule.span ℝ (τ : Set V) ≤ LinearMap.ker f :=
    Submodule.span_le.2 fun x hx ↦ (hf_zero x (hface.le hx)).2 hx
  rw [hspan] at hker
  exact hne (le_antisymm hface.le fun x hx ↦ (hf_zero x hx).1 (hker (Submodule.subset_span hx)))

/-- Auxiliary: given finitely many strictly positive reals `a r > 0` and real perturbations `d r`,
there is `K ≥ 1` such that `0 < a r + ε * d r` for all `ε ∈ [0, 1 / K)` and all `r`. -/
private lemma exists_pos_bound_add_mul_pos {ι : Type*} [Finite ι] (a d : ι → ℝ)
    (ha : ∀ r, 0 < a r) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ι) (ε : ℝ), 0 ≤ ε → ε < 1 / K → 0 < a r + ε * d r := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let K : ℝ := 1 + ∑ r : ι, |d r| / a r
  have hK_ge : 1 ≤ K :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ div_nonneg (abs_nonneg _) (ha r).le)
  have hK_pos : 0 < K := by linarith
  refine ⟨K, hK_ge, fun r ε hε0 hεlt ↦ ?_⟩
  have hle : |d r| / a r ≤ K - 1 := by
    linarith [Finset.single_le_sum (f := fun s : ι ↦ |d s| / a s)
      (fun s _ ↦ div_nonneg (abs_nonneg _) (ha s).le) (Finset.mem_univ r)]
  have hmul : |d r| < K * a r := by nlinarith [(div_le_iff₀ (ha r)).1 hle, ha r]
  have h1 : ε * |d r| < a r := by
    calc ε * |d r| ≤ ε * (K * a r) := mul_le_mul_of_nonneg_left hmul.le hε0
      _ < (1 / K) * (K * a r) := mul_lt_mul_of_pos_right hεlt (mul_pos hK_pos (ha r))
      _ = a r := by rw [← mul_assoc, one_div_mul_cancel hK_pos.ne', one_mul]
  nlinarith [neg_abs_le (d r)]

/-- Auxiliary: across a wall `τ = σ ⊓ σ'`, positive wall bend implies the supporting slope along
`y - x` strictly decreases when crossing from `σ` into `σ'`. -/
private lemma slope_strictly_decreases_across_wall {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {h : SupportFunction Φ}
    {σ σ' : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ) (hσ' : Φ.IsMaximalCone σ')
    (hne : σ' ≠ σ) (hτ : Φ.IsWall (σ ⊓ σ')) (hbend : 0 < wallBend Φ hreg hcomp hτ h)
    {m m' : N →+ ℤ}
    (hm : ∀ (v : V) (hv : v ∈ σ),
      h ⟨v, Φ.subset_support (Φ.isMaximalCone_iff.1 hσ).1 hv⟩ = Φ.lattice.realCharacter m v)
    (hm' : ∀ (v : V) (hv : v ∈ σ'),
      h ⟨v, Φ.subset_support (Φ.isMaximalCone_iff.1 hσ').1 hv⟩ = Φ.lattice.realCharacter m' v)
    {x y : V} {s' t : ℝ} (hst : s' < t) (hs'_mem : (1 - s') • x + s' • y ∈ σ ⊓ σ')
    (ht_mem : (1 - t) • x + t • y ∈ σ') (ht_not : (1 - t) • x + t • y ∉ σ) :
    Φ.lattice.realCharacter m' (y - x) < Φ.lattice.realCharacter m (y - x) := by
  let τ : PointedCone ℝ V := σ ⊓ σ'
  obtain ⟨ρ', ⟨hρ'σ', hρ'τ⟩, hρ'uniq⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ' inf_le_right
  have hdiff_ρ' : 0 < Φ.lattice.realCharacter (m - m') (i (Φ.rayGenerator ρ')) := by
    rwa [← wallBend_eq_sub_character hreg hcomp hτ hσ hσ' inf_le_left inf_le_right hne.symm
      hρ'σ' hρ'τ hm hm']
  let φ : V →ₗ[ℝ] ℝ := Φ.lattice.realCharacter (m - m')
  have hφ_zero : ∀ v ∈ τ, φ v = 0 := fun v ⟨hvσ, hvσ'⟩ ↦ by
    simp only [φ, map_sub, LinearMap.sub_apply]; linarith [hm v hvσ, hm' v hvσ']
  have hγt_hull : (1 - t) • x + t • y ∈ PointedCone.hull ℝ ((i ∘ Φ.rayGenerator) ''
      {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ', (Φ.isMaximalCone_iff.1 hσ').1⟩}) := by
    rwa [Φ.hull_rayGenerator_eq_cone ⟨σ', (Φ.isMaximalCone_iff.1 hσ').1⟩]
  obtain ⟨c, hc_supp, hc_nonneg, hc_eq⟩ :=
    (PointedCone.mem_hull_image_iff_linearCombination (R := ℝ)).1 hγt_hull
  have hc_le : ∀ ρ ∈ c.support, ρ.toCone.1 ≤ σ' := fun ρ hρ ↦
    (Finsupp.mem_supported ℝ c).1 hc_supp hρ
  have hρ'_mem : ρ' ∈ c.support := by
    by_contra hnot
    exact ht_not (show (1 - t) • x + t • y ∈ τ by
      rw [← hc_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem τ fun ρ hρ ↦ τ.smul_mem (hc_nonneg ρ) ?_
      have hle : ρ.toCone.1 ≤ τ := by
        by_contra hnotτ; exact hnot (hρ'uniq ρ ⟨hc_le ρ hρ, hnotτ⟩ ▸ hρ)
      exact hle (Φ.rayGenerator_mem ρ)).1
  have hφ_γt : φ ((1 - t) • x + t • y) = c ρ' * φ (i (Φ.rayGenerator ρ')) := by
    rw [← hc_eq, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single ρ']
    · simp [smul_eq_mul]
    · intro ρ hρ hneρ
      have hle : ρ.toCone.1 ≤ τ := by
        by_contra hnotτ; exact hneρ (hρ'uniq ρ ⟨hc_le ρ hρ, hnotτ⟩)
      rw [map_smul]; dsimp only [Function.comp_apply]
      rw [hφ_zero _ (hle (Φ.rayGenerator_mem ρ)), smul_zero]
    · intro hnot; exact (hnot hρ'_mem).elim
  have hφ_diff : (t - s') * φ (y - x) = φ ((1 - t) • x + t • y) := by
    have h1 := congrArg φ (show ((1 - t) • x + t • y) - ((1 - s') • x + s' • y) =
      (t - s') • (y - x) by module)
    rw [map_sub, map_smul, smul_eq_mul, hφ_zero _ hs'_mem, sub_zero] at h1; exact h1.symm
  have hφ_yx_pos : 0 < φ (y - x) := pos_of_mul_pos_right (hφ_diff ▸ hφ_γt ▸ mul_pos
    (lt_of_le_of_ne (hc_nonneg ρ') (Finsupp.mem_support_iff.1 hρ'_mem).symm) hdiff_ρ')
    (sub_pos.2 hst).le
  simp only [φ, map_sub, LinearMap.sub_apply] at hφ_yx_pos ⊢; linarith

/-- Auxiliary: given a regular maximal cone `σ₀` and `y ∉ σ₀`, there is a point `x ∈ σ₀` such that
the half-open affine segment `t ↦ (1 - t) • x + t • y` (`t < 1`) avoids every cone of `Φ` of
codimension at least `2`. -/
private lemma exists_generic_segment_avoiding_codim_two {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ₀ : PointedCone ℝ V} (hσ₀ : Φ.IsMaximalCone σ₀) {y : V} (hyσ₀ : y ∉ σ₀) :
    ∃ x ∈ σ₀, ∀ t : ℝ, t < 1 → ∀ η ∈ Φ.cones,
      coneDim η + 2 ≤ Module.finrank ℤ N → (1 - t) • x + t • y ∉ η := by
  classical
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  have hσ₀mem := (Φ.isMaximalCone_iff.1 hσ₀).1
  obtain ⟨b₀, -, hmem₀, -⟩ := hreg.maximalCone_basis_and_facets hσ₀
  have _ : Finite (ToricRay σ₀) := ToricRay.finite_of_fg (Φ.isToricCone hσ₀mem).fg
  let _ : Fintype (ToricRay σ₀) := Fintype.ofFinite (ToricRay σ₀)
  let c₀ : ToricRay σ₀ → (V →ₗ[ℝ] ℝ) := fun r ↦ Φ.lattice.realCharacter (b₀.coord r).toAddMonoidHom
  let x₀ : V := ∑ r : ToricRay σ₀, i (b₀ r)
  have hx₀_coord : ∀ r : ToricRay σ₀, c₀ r x₀ = 1 := fun r ↦ by
    simp only [c₀, x₀, map_sum, IsIntegralLattice.realCharacter_apply]
    rw [Finset.sum_eq_single r]
    · change ((b₀.coord r (b₀ r) : ℤ) : ℝ) = 1; simp
    · intro s _ hsr; change ((b₀.coord r (b₀ s) : ℤ) : ℝ) = 0
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hsr.symm]; simp
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  let S2 : Set (PointedCone ℝ V) := {η ∈ Φ.cones | coneDim η + 2 ≤ Module.finrank ℤ N}
  have _ : Finite S2 := (Φ.finite_cones.subset fun _ (hη : _ ∈ S2) ↦ hη.1).to_subtype
  let W : S2 → Submodule ℝ V := fun η ↦ Submodule.span ℝ (insert y (η.1 : Set V))
  have hW_ne_top : ∀ η : S2, W η ≠ ⊤ := fun η htop ↦ by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ {y}) (Submodule.span ℝ (η.1 : Set V))
    rw [← Submodule.span_insert] at hadd; change Module.finrank ℝ (W η) + _ = _ at hadd
    have hy1 := finrank_span_singleton (K := ℝ) (show y ≠ 0 from fun h0 ↦ hyσ₀ (h0 ▸ σ₀.zero_mem))
    have htop_fr : Module.finrank ℝ (W η) = Module.finrank ℤ N := by
      rw [htop, finrank_top, ← Φ.lattice.finrank_eq]
    have hcodim := η.2.2; rw [coneDim_def] at hcodim; omega
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hW_ne_top
  obtain ⟨M, hM_ge, hM⟩ := exists_pos_bound_add_mul_pos (fun r ↦ c₀ r x₀) (fun r ↦ c₀ r v)
    (fun r ↦ by rw [hx₀_coord r]; norm_num)
  have hB_fin : (⋃ η : S2, {ε : ℝ | x₀ + ε • v ∈ W η}).Finite :=
    Set.finite_iUnion fun η ↦ Set.Subsingleton.finite fun a ha b hb ↦ by
      by_contra hab
      exact hv η (((W η).smul_mem_iff (sub_ne_zero.2 hab)).1
        ((show (x₀ + a • v) - (x₀ + b • v) = (a - b) • v by module) ▸ Submodule.sub_mem _ ha hb))
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_notB⟩ :=
    ((Set.Ioo_infinite (div_pos one_pos (by linarith : 0 < M))).sdiff hB_fin).nonempty
  refine ⟨x₀ + ε • v, (hmem₀ _).2 fun r ↦
    (by simpa only [map_add, map_smul, smul_eq_mul] using hM r ε hε_pos.le hε_lt :
      0 < c₀ r (x₀ + ε • v)).le,
    fun t ht η hη hcodim hmem ↦
      hε_notB (Set.mem_iUnion.2 ⟨⟨η, ⟨hη, hcodim⟩⟩, show x₀ + ε • v ∈ W ⟨η, ⟨hη, hcodim⟩⟩ by
        rw [show x₀ + ε • v = (1 - t)⁻¹ • (((1 - t) • (x₀ + ε • v) + t • y) - t • y) by
          simp only [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 ht.ne'),
            one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem y hmem))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert y _))))⟩)⟩

/-- Auxiliary: if an affine segment avoiding codimension-`≥ 2` cones exits a maximal cone `σ` at
time `s' = sSup (Set.Icc s 1 ∩ {t | (1 - t) • x + t • y ∈ σ}) < 1`, then it crosses a wall
`σ ⊓ σ'` into an adjacent maximal cone `σ' ≠ σ`. -/
private lemma exists_wall_crossing_of_sSup_lt_one {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ) {x y : V}
    (havoid : ∀ t : ℝ, t < 1 → ∀ η ∈ Φ.cones,
      coneDim η + 2 ≤ Module.finrank ℤ N → (1 - t) • x + t • y ∉ η)
    {s : ℝ}
    (hs'_mem : sSup (Set.Icc s 1 ∩ {t : ℝ | (1 - t) • x + t • y ∈ σ}) ∈
      Set.Icc s 1 ∩ {t : ℝ | (1 - t) • x + t • y ∈ σ})
    (hs'_lt : sSup (Set.Icc s 1 ∩ {t : ℝ | (1 - t) • x + t • y ∈ σ}) < 1) :
    ∃ (σ' : PointedCone ℝ V) (_ : Φ.IsMaximalCone σ') (t₀ : ℝ),
      σ' ≠ σ ∧ sSup (Set.Icc s 1 ∩ {t : ℝ | (1 - t) • x + t • y ∈ σ}) < t₀ ∧
      (1 - sSup (Set.Icc s 1 ∩ {t : ℝ | (1 - t) • x + t • y ∈ σ})) • x +
        sSup (Set.Icc s 1 ∩ {t : ℝ | (1 - t) • x + t • y ∈ σ}) • y ∈ σ' ∧
      Φ.IsWall (σ ⊓ σ') ∧
      (1 - t₀) • x + t₀ • y ∈ σ' ∧ (1 - t₀) • x + t₀ • y ∉ σ := by
  let γ : ℝ → V := fun t ↦ (1 - t) • x + t • y
  let I : Set ℝ := Set.Icc s 1 ∩ {t : ℝ | γ t ∈ σ}
  let s' : ℝ := sSup I
  have hI_bdd : BddAbove I := ⟨1, fun _ ht ↦ ht.1.2⟩
  let seq : ℕ → ℝ := fun n ↦ s' + (1 - s') / ((n + 2 : ℕ) : ℝ)
  have hseq_gt : ∀ n, s' < seq n := fun n ↦
    lt_add_of_pos_right _ (div_pos (sub_pos.2 hs'_lt) (by positivity))
  have hseq_lt : ∀ n, seq n < 1 := fun n ↦ by
    have h2 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have := (div_lt_iff₀ (by positivity)).2
      (show 1 - s' < (1 - s') * ((n + 2 : ℕ) : ℝ) by nlinarith)
    dsimp only [seq]; linarith
  have hseq_not_σ : ∀ n, γ (seq n) ∉ σ := fun n hmem ↦ (hseq_gt n).not_ge
    (le_csSup hI_bdd ⟨⟨le_trans hs'_mem.1.1 (hseq_gt n).le, (hseq_lt n).le⟩, hmem⟩)
  have hinf : ∃ σ' : PointedCone ℝ V, Φ.IsMaximalCone σ' ∧ Set.Infinite {n | γ (seq n) ∈ σ'} := by
    by_contra hfin; push Not at hfin
    refine Set.infinite_univ (((Φ.finite_cones.subset (t := {C | Φ.IsMaximalCone C})
      fun _ hC ↦ (Φ.isMaximalCone_iff.1 hC).1).biUnion fun C hC ↦ hfin C hC).subset fun n _ ↦ ?_)
    obtain ⟨σ', hσ', hm'⟩ := hcomp.exists_mem_isMaximalCone (γ (seq n))
    exact Set.mem_biUnion hσ' hm'
  obtain ⟨σ', hσ', hσ'inf⟩ := hinf
  obtain ⟨n₀, hn₀⟩ := hσ'inf.nonempty
  have hσ'ne : σ' ≠ σ := fun heq ↦ hseq_not_σ n₀ (heq ▸ hn₀)
  have hγs'_mem' : γ s' ∈ σ' :=
    (isClosed_line_mem_maximal hreg hσ' x y).mem_of_frequently_of_tendsto
      (Filter.frequently_atTop.2 fun N ↦ let ⟨n, hn, hN⟩ := hσ'inf.exists_gt N; ⟨n, hN.le, hn⟩)
      (by
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2)
        simpa [seq, div_eq_mul_inv] using (hinv.const_mul (1 - s')).const_add s')
  have hσmem := (Φ.isMaximalCone_iff.1 hσ).1
  have hσ'mem := (Φ.isMaximalCone_iff.1 hσ').1
  have hτmem : σ ⊓ σ' ∈ Φ.cones := Φ.inf_mem hσmem hσ'mem
  have hτ_wall : Φ.IsWall (σ ⊓ σ') := Φ.isWall_iff.2 ⟨hτmem, by
    have hne_inf : σ ⊓ σ' ≠ σ := fun heq ↦ hσ'ne
      (le_antisymm (hσ.maximal.le_of_ge hσ'mem (heq ▸ inf_le_right)) (heq ▸ inf_le_right))
    have hlt := coneDim_lt_of_proper_face hσmem (Φ.inf_isFaceOf_left hσmem hσ'mem) hne_inf
    have hnotle : ¬ coneDim (σ ⊓ σ') + 2 ≤ Module.finrank ℤ N := fun hle ↦
      havoid s' hs'_lt _ hτmem hle ⟨hs'_mem.2, hγs'_mem'⟩
    simp only [coneDim_def] at hlt hnotle; have := (Φ.isMaximalCone_iff.1 hσ).2; omega⟩
  exact ⟨σ', hσ', seq n₀, hσ'ne, hseq_gt n₀, hγs'_mem', hτ_wall, hn₀, hseq_not_σ n₀⟩

/-- Cox–Little–Schenck Theorem 6.1.14 (sufficiency): on a smooth complete toric fan `Φ`, if every
wall has strictly positive wall bend for `h : SupportFunction Φ`, then `h` is strictly upper convex
on all maximal cones. -/
theorem isStrictlyUpperConvexOnMaximal_of_forall_wallBend_pos {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {h : SupportFunction Φ}
    (hpos : ∀ (τ : PointedCone ℝ V) (hτ : Φ.IsWall τ), 0 < wallBend Φ hreg hcomp hτ h) :
    h.IsStrictlyUpperConvexOnMaximal := by
  classical
  rw [SupportFunction.isStrictlyUpperConvexOnMaximal_iff_forall_maximal]
  intro σ₀ hσ₀
  have hσ₀max : Φ.IsMaximalCone σ₀ := hcomp.isMaximalCone_of_maximal hσ₀
  obtain ⟨m₀, hm₀⟩ := h.exists_character σ₀ hσ₀.prop
  simp only [SupportFunction.toFun_eq_coe] at hm₀
  refine ⟨m₀, hm₀, fun y hyσ₀ ↦ ?_⟩
  -- Step 1: pick a generic point `x ∈ σ₀` whose segment `γ` to `y` avoids codimension-`≥ 2` cones.
  obtain ⟨x, hx_mem_σ₀, hγ_avoid⟩ := exists_generic_segment_avoiding_codim_two hreg hσ₀max hyσ₀
  let γ : ℝ → V := fun t ↦ (1 - t) • x + t • y.1
  let _ : Fintype Φ.cones := Φ.finite_cones.fintype
  let slope : Φ.cones → ℝ := fun C ↦
    Φ.lattice.realCharacter (Classical.choose (h.exists_character C.1 C.2)) (y.1 - x)
  have hslope_eq : ∀ {C : PointedCone ℝ V} (hC : Φ.IsMaximalCone C) {m : N →+ ℤ},
      (∀ (w : V) (hw : w ∈ C),
        h ⟨w, Φ.subset_support (Φ.isMaximalCone_iff.1 hC).1 hw⟩ = Φ.lattice.realCharacter m w) →
      slope ⟨C, (Φ.isMaximalCone_iff.1 hC).1⟩ = Φ.lattice.realCharacter m (y.1 - x) := by
    intro C hC m hmC
    have hch := Classical.choose_spec (h.exists_character C (Φ.isMaximalCone_iff.1 hC).1)
    simp only [SupportFunction.toFun_eq_coe] at hch
    dsimp only [slope]; rw [hC.character_unique fun w hw ↦ (hch w hw).symm.trans (hmC w hw)]
  -- Step 2: strong induction on the number of fan cones with strictly smaller directional slope.
  have hind : ∀ (k : ℕ) (s : ℝ) (σ : PointedCone ℝ V) (hσ : Φ.IsMaximalCone σ) (m : N →+ ℤ),
      (∀ (w : V) (hw : w ∈ σ),
        h ⟨w, Φ.subset_support (Φ.isMaximalCone_iff.1 hσ).1 hw⟩ = Φ.lattice.realCharacter m w) →
      s < 1 → γ s ∈ σ →
      (Finset.univ.filter fun C : Φ.cones ↦
        slope C < slope ⟨σ, (Φ.isMaximalCone_iff.1 hσ).1⟩).card ≤ k →
      (h y - h ⟨γ s, hcomp.mem_support (γ s)⟩ ≤ (1 - s) * Φ.lattice.realCharacter m (y.1 - x)) ∧
        (y.1 ∉ σ →
          h y - h ⟨γ s, hcomp.mem_support (γ s)⟩ <
            (1 - s) * Φ.lattice.realCharacter m (y.1 - x)) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro s σ hσ m hm hs1 hγs hcard
      let I : Set ℝ := Set.Icc s 1 ∩ {t : ℝ | γ t ∈ σ}
      let s' : ℝ := sSup I
      have hs'_mem : s' ∈ I :=
        (isClosed_Icc.inter (isClosed_line_mem_maximal hreg hσ x y.1)).csSup_mem
          ⟨s, ⟨le_rfl, hs1.le⟩, hγs⟩ ⟨1, fun _ ht ↦ ht.1.2⟩
      have hseg_diff : h ⟨γ s', hcomp.mem_support (γ s')⟩ - h ⟨γ s, hcomp.mem_support (γ s)⟩ =
          (s' - s) * Φ.lattice.realCharacter m (y.1 - x) := by
        rw [hm (γ s') hs'_mem.2, hm (γ s) hγs, ← map_sub,
          show γ s' - γ s = (s' - s) • (y.1 - x) by simp only [γ]; module, map_smul, smul_eq_mul]
      rcases eq_or_lt_of_le hs'_mem.1.2 with hs'_eq | hs'_lt
      · have hγ1 : γ s' = y.1 := by simp [γ, hs'_eq]
        rw [congrArg h (Subtype.ext hγ1), hs'_eq] at hseg_diff
        exact ⟨hseg_diff.le, fun hnot ↦ (hnot (hγ1 ▸ hs'_mem.2)).elim⟩
      · obtain ⟨σ', hσ', t₀, hσ'ne, ht₀_gt, hγs'_mem', hτ_wall, ht₀_mem, ht₀_not⟩ :=
          exists_wall_crossing_of_sSup_lt_one hreg hcomp hσ hγ_avoid hs'_mem hs'_lt
        have hσmem := (Φ.isMaximalCone_iff.1 hσ).1
        have hσ'mem := (Φ.isMaximalCone_iff.1 hσ').1
        obtain ⟨m', hm'⟩ := h.exists_character σ' hσ'mem
        simp only [SupportFunction.toFun_eq_coe] at hm'
        have hslope_lt := slope_strictly_decreases_across_wall hreg hcomp hσ hσ' hσ'ne hτ_wall
          (hpos _ hτ_wall) hm hm' ht₀_gt ⟨hs'_mem.2, hγs'_mem'⟩ ht₀_mem ht₀_not
        have hslope_lt' : slope ⟨σ', hσ'mem⟩ < slope ⟨σ, hσmem⟩ := by
          rw [hslope_eq hσ' hm', hslope_eq hσ hm]; exact hslope_lt
        have hcard_lt : (Finset.univ.filter fun C : Φ.cones ↦ slope C < slope ⟨σ', hσ'mem⟩).card <
            (Finset.univ.filter fun C : Φ.cones ↦ slope C < slope ⟨σ, hσmem⟩).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun _ hC ↦ by
            simp only [Finset.mem_filter] at hC ⊢; exact ⟨hC.1, lt_trans hC.2 hslope_lt'⟩).2
            ⟨⟨σ', hσ'mem⟩, by simp [hslope_lt'], by simp⟩)
        have hrec := (ih _ (lt_of_lt_of_le hcard_lt hcard) s' σ' hσ' m' hm'
          hs'_lt hγs'_mem' le_rfl).1
        have hmul_lt := mul_lt_mul_of_pos_left hslope_lt (sub_pos.2 hs'_lt)
        exact ⟨by linarith, fun _ ↦ by linarith⟩
  -- Step 3: evaluate the induction at `s = 0` on `σ₀`.
  have hmain := (hind (Finset.univ.filter fun C : Φ.cones ↦ slope C < slope ⟨σ₀, hσ₀.prop⟩).card
    0 σ₀ hσ₀max m₀ hm₀ zero_lt_one (by simpa [γ] using hx_mem_σ₀) le_rfl).2 hyσ₀
  rw [show h ⟨γ 0, hcomp.mem_support (γ 0)⟩ = Φ.lattice.realCharacter m₀ x by
    simpa [γ] using hm₀ x hx_mem_σ₀, sub_zero, one_mul, map_sub] at hmain; linarith

/-- Cox–Little–Schenck Theorem 6.1.14: on a smooth complete toric fan `Φ`, an integral support
function `h` is strictly upper convex on maximal cones iff `wallBend ... h > 0` for every wall. -/
theorem isStrictlyUpperConvexOnMaximal_iff_forall_wallBend_pos {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) (h : SupportFunction Φ) :
    h.IsStrictlyUpperConvexOnMaximal ↔
      ∀ (τ : PointedCone ℝ V) (hτ : Φ.IsWall τ), 0 < wallBend Φ hreg hcomp hτ h :=
  ⟨fun hh _ hτ ↦ wallBend_pos_of_isStrictlyUpperConvexOnMaximal hreg hcomp hh hτ,
    isStrictlyUpperConvexOnMaximal_of_forall_wallBend_pos hreg hcomp⟩

/-- Linear wall-bend obstruction to projectivity: if a nontrivial nonnegative linear combination of
wall-bend functionals vanishes on all integral support functions of `Φ`, then `Φ` is not
projective. -/
theorem not_isProjective_of_exists_wallBend_obstruction {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {ι : Type*} [Fintype ι]
    (τ : ι → PointedCone ℝ V) (hτ : ∀ j : ι, Φ.IsWall (τ j))
    (w : ι → ℝ) (hw : ∀ j : ι, 0 ≤ w j) (hpos : ∃ j : ι, 0 < w j)
    (hsum : ∀ h : SupportFunction Φ, ∑ j : ι, w j * wallBend Φ hreg hcomp (hτ j) h = 0) :
    ¬ Φ.IsProjective := by
  intro hproj
  obtain ⟨h, hh⟩ := hproj.exists_supportFunction; obtain ⟨j₀, hj₀⟩ := hpos
  have hgt : 0 < ∑ j : ι, w j * wallBend Φ hreg hcomp (hτ j) h :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j)
      (wallBend_pos_of_isStrictlyUpperConvexOnMaximal hreg hcomp hh (hτ j)).le)
      ⟨j₀, Finset.mem_univ j₀,
        mul_pos hj₀ (wallBend_pos_of_isStrictlyUpperConvexOnMaximal hreg hcomp hh (hτ j₀))⟩
  linarith [hsum h]

end WallBendConvexity

section WallDichotomy

/-- A wall `τ` of `Γ` is an *inherited wall* of `Γ ⪯ A` if it is contained in a wall `W` of `A`. -/
def IsInheritedWall {Γ A : Fan i} (_hsub : Γ.IsSubdivision A) (τ : PointedCone ℝ V) : Prop :=
  Γ.IsWall τ ∧ ∃ W : PointedCone ℝ V, A.IsWall W ∧ τ ≤ W

/-- Definitional characterization of `IsInheritedWall`. -/
theorem isInheritedWall_iff {Γ A : Fan i} {hsub : Γ.IsSubdivision A}
    {τ : PointedCone ℝ V} :
    IsInheritedWall hsub τ ↔ Γ.IsWall τ ∧ ∃ W : PointedCone ℝ V, A.IsWall W ∧ τ ≤ W := Iff.rfl

/-- An inherited wall is in particular a wall of `Γ`. -/
theorem IsInheritedWall.isWall {Γ A : Fan i} {hsub : Γ.IsSubdivision A} {τ : PointedCone ℝ V}
    (h : IsInheritedWall hsub τ) : Γ.IsWall τ := h.1

/-- A wall `τ` of `Γ` is an *interior wall* of `Γ ⪯ A` if some maximal cone `α` of `A` contains
every maximal cone of `Γ` containing `τ`. -/
def IsInteriorWall {Γ A : Fan i} (_hsub : Γ.IsSubdivision A) (τ : PointedCone ℝ V) : Prop :=
  Γ.IsWall τ ∧ ∃ α : PointedCone ℝ V, A.IsMaximalCone α ∧
    ∀ σ : PointedCone ℝ V, Γ.IsMaximalCone σ → τ ≤ σ → σ ≤ α

/-- Definitional characterization of `IsInteriorWall`. -/
theorem isInteriorWall_iff {Γ A : Fan i} {hsub : Γ.IsSubdivision A}
    {τ : PointedCone ℝ V} :
    IsInteriorWall hsub τ ↔ Γ.IsWall τ ∧ ∃ α : PointedCone ℝ V, A.IsMaximalCone α ∧
      ∀ σ : PointedCone ℝ V, Γ.IsMaximalCone σ → τ ≤ σ → σ ≤ α := Iff.rfl

/-- An interior wall is in particular a wall of `Γ`. -/
theorem IsInteriorWall.isWall {Γ A : Fan i} {hsub : Γ.IsSubdivision A} {τ : PointedCone ℝ V}
    (h : IsInteriorWall hsub τ) : Γ.IsWall τ := h.1

/-- Auxiliary: dual coordinates of a regular maximal cone `σ` containing a wall `τ` evaluated on
the barycenter vector of `τ`, plus wall-normal property of the opposite-ray coordinate. -/
private lemma barycenter_dual_coords_in_maximal {Γ : Fan i} (hreg : Γ.IsRegular)
    {τ σ : PointedCone ℝ V} (hτ : Γ.IsWall τ) (hσ : Γ.IsMaximalCone σ) (hτσ : τ ≤ σ)
    (b : Module.Basis (ToricRay σ) ℤ N)
    (hb : ∀ r : ToricRay σ, b r =
      primitiveGenerator Γ.lattice (Γ.isToricCone (Γ.isMaximalCone_iff.1 hσ).1) r)
    (r₀ : ToricRay σ) (hr₀ : ¬ r₀.toPointedCone ≤ τ) :
    IsPrimitive (b.coord r₀).toAddMonoidHom ∧
    LinearMap.ker (Γ.lattice.realCharacter (b.coord r₀).toAddMonoidHom) =
      Submodule.span ℝ (τ : Set V) ∧
    (∀ r : ToricRay σ, r ≠ r₀ →
      Γ.lattice.realCharacter (b.coord r).toAddMonoidHom
        (i (Γ.barycenterVector (Γ.isWall_iff.1 hτ).1)) = 1) := by
  classical
  have _ : FiniteDimensional ℝ V := Γ.lattice.finiteDimensional
  obtain ⟨hτmem, hτdim⟩ := Γ.isWall_iff.1 hτ; obtain ⟨hσmem, -⟩ := Γ.isMaximalCone_iff.1 hσ
  have hface : τ.IsFaceOf σ := Γ.isFaceOf_of_le hσmem hτmem hτσ
  let emb := ToricRay.faceEmbedding hface; let m₀ : N →+ ℤ := (b.coord r₀).toAddMonoidHom
  have hcoord_ne : ∀ r s : ToricRay σ, s ≠ r → b.coord r (b s) = 0 := fun r s hsr ↦ by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hsr.symm]
  have hprim : IsPrimitive m₀ := isPrimitive_def.2
    ⟨LinearMap.mk ⟨fun f ↦ f (b r₀), fun _ _ ↦ rfl⟩ (fun _ _ ↦ by simp), by simp [m₀]⟩
  have hray_le_τ : ∀ r : ToricRay σ, r ≠ r₀ → r.toPointedCone ≤ τ := fun r hr ↦ by
    by_contra hnot
    have heq := (hreg.existsUnique_oppositeRay_of_isWall hτ hσ hτσ).unique
      (y₁ := Ray.ofToricRay Γ ⟨σ, hσmem⟩ r) (y₂ := Ray.ofToricRay Γ ⟨σ, hσmem⟩ r₀)
      ⟨by simp [Ray.toCone_ofToricRay, r.1.isFaceOf.le], by simpa [Ray.toCone_ofToricRay]⟩
      ⟨by simp [Ray.toCone_ofToricRay, r₀.1.isFaceOf.le], by simpa [Ray.toCone_ofToricRay]⟩
    exact hr (ToricRay.toPointedCone_injective (by
      rw [← Ray.toCone_ofToricRay Γ ⟨σ, hσmem⟩ r, ← Ray.toCone_ofToricRay Γ ⟨σ, hσmem⟩ r₀, heq]))
  have hpg : ∀ ρ : ToricRay τ,
      primitiveGenerator Γ.lattice (Γ.isToricCone hτmem) ρ = b (emb ρ) := fun ρ ↦ by
    rw [hb, primitiveGenerator_faceEmbedding Γ.lattice (Γ.isToricCone hσmem) hface ρ]
  have hker : LinearMap.ker (Γ.lattice.realCharacter m₀) = Submodule.span ℝ (τ : Set V) := by
    have hspan_le : Submodule.span ℝ (τ : Set V) ≤ LinearMap.ker (Γ.lattice.realCharacter m₀) := by
      rw [← (Γ.isToricCone hτmem).hull_primitiveGenerator Γ.lattice]
      refine Submodule.span_le.2 fun _ hx ↦
        (Submodule.span_le.2 ?_) (PointedCone.hull_le_span ℝ _ hx)
      rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      have hne_emb : emb ρ ≠ r₀ := fun heq ↦
        hr₀ (heq ▸ (by rw [ToricRay.toPointedCone_faceEmbedding]; exact ρ.1.isFaceOf.le))
      change Γ.lattice.realCharacter m₀ (i (primitiveGenerator Γ.lattice _ ρ)) = 0
      rw [hpg ρ, IsIntegralLattice.realCharacter_apply]
      change ((b.coord r₀ (b (emb ρ)) : ℤ) : ℝ) = 0; rw [hcoord_ne _ _ hne_emb]; simp
    have hsurj : LinearMap.range (Γ.lattice.realCharacter m₀) = ⊤ := Submodule.eq_top_iff'.2 fun t ↦
      ⟨t • i (b r₀), by
        rw [map_smul, IsIntegralLattice.realCharacter_apply]
        change t * ((b.coord r₀ (b r₀) : ℤ) : ℝ) = t; simp⟩
    have hnull := LinearMap.finrank_range_add_finrank_ker (Γ.lattice.realCharacter m₀)
    rw [hsurj, finrank_top, Module.finrank_self, ← Γ.lattice.finrank_eq] at hnull
    exact (Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)).symm
  refine ⟨hprim, hker, fun r hr ↦ ?_⟩
  rw [IsIntegralLattice.realCharacter_apply, Γ.barycenterVector_def hτmem, map_sum, Int.cast_sum]
  obtain ⟨ρ, hρeq⟩ : r ∈ Set.range emb := by
    rw [ToricRay.range_faceEmbedding hface]; exact hray_le_τ r hr
  rw [Finset.sum_eq_single ρ]
  · rw [hpg ρ, hρeq]; change ((b.coord r (b r) : ℤ) : ℝ) = 1; simp
  · intro ρ' _ hne'
    have hne_emb : emb ρ' ≠ r := fun h ↦ hne' (emb.injective (h.trans hρeq.symm))
    rw [hpg ρ']; change ((b.coord r (b (emb ρ')) : ℤ) : ℝ) = 0; rw [hcoord_ne _ _ hne_emb]; simp
  · intro hnot; exact (hnot ((ToricRay.mem_faceFinset _ _).2 ρ.1.isFaceOf.le)).elim

/-- For an interior wall `τ` of `Γ ⪯ A` (`Γ` smooth complete), the barycenter vector
`i (Γ.barycenterVector (Γ.isWall_iff.1 h.isWall).1)` lies in the topological interior of the
containing maximal cone `α` of `A`. -/
theorem IsInteriorWall.barycenter_mem_interior
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {Γ A : Fan i} (hreg : Γ.IsRegular) (hcomp : Γ.IsComplete)
    {hsub : Γ.IsSubdivision A} {τ : PointedCone ℝ V} (h : IsInteriorWall hsub τ) :
    ∃ α : PointedCone ℝ V, A.IsMaximalCone α ∧
      i (Γ.barycenterVector (Γ.isWall_iff.1 h.isWall).1) ∈ interior (α : Set V) ∧
      ∀ σ : PointedCone ℝ V, Γ.IsMaximalCone σ → τ ≤ σ → σ ≤ α := by
  classical
  have _ : FiniteDimensional ℝ V := Γ.lattice.finiteDimensional
  obtain ⟨hτ, α, hα, hα_all⟩ := isInteriorWall_iff.1 h
  refine ⟨α, hα, ?_, hα_all⟩
  obtain ⟨m, hm_prim, hm_ker⟩ := exists_isPrimitive_wallNormal hreg hτ
  obtain ⟨⟨σ₁, σ₂⟩, ⟨hσ₁, hσ₂, hτσ₁, hτσ₂, -, -, hx₁_ex, -, hx₂_ex, -⟩, -⟩ :=
    existsUnique_adjacentMaximalCones hreg hcomp hτ hm_prim hm_ker
  -- Step 1: extract regular bases and dual coordinates for both adjacent maximal cones.
  have hσ₁mem := (Γ.isMaximalCone_iff.1 hσ₁).1
  have hσ₂mem := (Γ.isMaximalCone_iff.1 hσ₂).1
  obtain ⟨b₁, hb₁, hmem₁, -⟩ := hreg.maximalCone_basis_and_facets hσ₁
  obtain ⟨b₂, hb₂, hmem₂, -⟩ := hreg.maximalCone_basis_and_facets hσ₂
  obtain ⟨ρ₁, ⟨hρ₁σ, hρ₁τ⟩, -⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₁ hτσ₁
  obtain ⟨ρ₂, ⟨hρ₂σ, hρ₂τ⟩, -⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₂ hτσ₂
  let r₁ := ρ₁.toToricRay Γ ⟨σ₁, hσ₁mem⟩ hρ₁σ
  let r₂ := ρ₂.toToricRay Γ ⟨σ₂, hσ₂mem⟩ hρ₂σ
  obtain ⟨hp₁, hk₁, hc₁⟩ := barycenter_dual_coords_in_maximal hreg hτ hσ₁ hτσ₁ b₁ hb₁ r₁
    (by rwa [Ray.toPointedCone_toToricRay])
  obtain ⟨hp₂, hk₂, hc₂⟩ := barycenter_dual_coords_in_maximal hreg hτ hσ₂ hτσ₂ b₂ hb₂ r₂
    (by rwa [Ray.toPointedCone_toToricRay])
  -- Step 2: opposite-side orientation forces the two opposite-ray dual coordinates to be negatives.
  have hneg : (b₂.coord r₂).toAddMonoidHom = -(b₁.coord r₁).toAddMonoidHom := by
    rcases wallNormal_unique_sign hreg hτ hp₂ hp₁ hk₂ hk₁ with heq | heq
    · exfalso; rcases wallNormal_unique_sign hreg hτ hp₁ hm_prim hk₁ hm_ker with hm1 | hm1
      · obtain ⟨x₂, hx₂, _⟩ := hx₂_ex
        have := (hmem₂ x₂).1 hx₂ r₂; rw [heq, hm1] at this; linarith
      · obtain ⟨x₁, hx₁, _⟩ := hx₁_ex
        have := (hmem₁ x₁).1 hx₁ r₁; rw [hm1, map_neg, LinearMap.neg_apply] at this; linarith
    · exact heq
  -- Step 3: build an open neighborhood of the barycenter covered by `σ₁ ∪ σ₂ ⊆ α`.
  have _ : Finite (ToricRay σ₁) := ToricRay.finite_of_fg (Γ.isToricCone hσ₁mem).fg
  have _ : Finite (ToricRay σ₂) := ToricRay.finite_of_fg (Γ.isToricCone hσ₂mem).fg
  let c₁ : ToricRay σ₁ → (V →ₗ[ℝ] ℝ) := fun r ↦ Γ.lattice.realCharacter (b₁.coord r).toAddMonoidHom
  let c₂ : ToricRay σ₂ → (V →ₗ[ℝ] ℝ) := fun r ↦ Γ.lattice.realCharacter (b₂.coord r).toAddMonoidHom
  refine mem_interior.2 ⟨(⋂ r : {r : ToricRay σ₁ // r ≠ r₁}, {x | 0 < c₁ r.1 x}) ∩
      (⋂ r : {r : ToricRay σ₂ // r ≠ r₂}, {x | 0 < c₂ r.1 x}), ?_,
    IsOpen.inter (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const
        (LinearMap.continuous_of_finiteDimensional _))
      (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const
        (LinearMap.continuous_of_finiteDimensional _)),
    ⟨Set.mem_iInter.2 fun r ↦ by change 0 < c₁ r.1 _; rw [hc₁ r.1 r.2]; norm_num,
      Set.mem_iInter.2 fun r ↦ by change 0 < c₂ r.1 _; rw [hc₂ r.1 r.2]; norm_num⟩⟩
  intro x ⟨hx₁, hx₂⟩
  by_cases hsign : 0 ≤ c₁ r₁ x
  · exact hα_all σ₁ hσ₁ hτσ₁ ((hmem₁ x).2 fun r ↦
      if hr : r = r₁ then hr ▸ hsign else (Set.mem_iInter.1 hx₁ ⟨r, hr⟩).le)
  · refine hα_all σ₂ hσ₂ hτσ₂ ((hmem₂ x).2 fun r ↦
      if hr : r = r₂ then ?_ else (Set.mem_iInter.1 hx₂ ⟨r, hr⟩).le)
    subst hr; change 0 ≤ c₂ r₂ x; simp only [c₂, hneg, map_neg, LinearMap.neg_apply]; linarith

/-- A wall of a smooth complete subdivision `Γ ⪯ A` cannot simultaneously be inherited and
interior. -/
theorem not_isInheritedWall_and_isInteriorWall {Γ A : Fan i} (hreg : Γ.IsRegular)
    (hcomp : Γ.IsComplete) (hsub : Γ.IsSubdivision A) {τ : PointedCone ℝ V} :
    ¬ (IsInheritedWall hsub τ ∧ IsInteriorWall hsub τ) := by
  classical
  rintro ⟨hinh, hint⟩
  obtain ⟨hτ, W, hW, hτW⟩ := isInheritedWall_iff.1 hinh
  obtain ⟨-, α, hα, hα_all⟩ := isInteriorWall_iff.1 hint
  obtain ⟨hαmem, -⟩ := A.isMaximalCone_iff.1 hα; obtain ⟨hWmem, hWdim⟩ := A.isWall_iff.1 hW
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hτσ₁, hτσ₂, -, hne, -⟩ := exists_adjacent_pair_of_isWall hreg hcomp hτ
  obtain ⟨ρ₁, ⟨hρ₁σ, hρ₁τ⟩, hρ₁uniq⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₁ hτσ₁
  obtain ⟨ρ₂, ⟨hρ₂σ, hρ₂τ⟩, -⟩ := hreg.existsUnique_oppositeRay_of_isWall hτ hσ₂ hτσ₂
  obtain ⟨c, hc, -⟩ := existsUnique_wallRelation hreg hcomp hτ hσ₁ hσ₂ hτσ₁ hτσ₂ hne
    hρ₁σ hρ₁τ hρ₂σ hρ₂τ
  have hσ₁α := hα_all σ₁ hσ₁ hτσ₁; have hσ₂α := hα_all σ₂ hσ₂ hτσ₂
  have hFface : (α ⊓ W).IsFaceOf α := A.inf_isFaceOf_left hαmem hWmem
  obtain ⟨f, hf_nonneg, hf_zero⟩ := hFface.exists_nonneg_linear_zero_iff (A.isToricCone hαmem).fg
  have hτF : τ ≤ α ⊓ W := le_inf (hτσ₁.trans hσ₁α) hτW
  have hf_sum : f (i (Γ.rayGenerator ρ₁)) + f (i (Γ.rayGenerator ρ₂)) = 0 := by
    rw [← map_add, ← map_add, hc, map_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hrmem := hτF (r.2 (Γ.rayGenerator_mem r.1))
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, map_smul,
      (hf_zero _ (hFface.le hrmem)).2 hrmem, smul_zero]
  have hv₁α : i (Γ.rayGenerator ρ₁) ∈ α := hσ₁α (hρ₁σ (Γ.rayGenerator_mem ρ₁))
  have hv₁F : i (Γ.rayGenerator ρ₁) ∈ α ⊓ W := (hf_zero _ hv₁α).1
    (by linarith [hf_nonneg _ hv₁α, hf_nonneg _ (hσ₂α (hρ₂σ (Γ.rayGenerator_mem ρ₂)))])
  have hσ₁F : σ₁ ≤ α ⊓ W :=
    (Γ.hull_rayGenerator_eq_cone ⟨σ₁, (Γ.isMaximalCone_iff.1 hσ₁).1⟩).ge.trans
      (Submodule.span_le.2 fun _ ⟨ρ, hρσ, hρeq⟩ ↦ hρeq ▸
        if hρτ : ρ.toCone.1 ≤ τ then hτF (hρτ (Γ.rayGenerator_mem ρ))
        else hρ₁uniq ρ ⟨hρσ, hρτ⟩ ▸ hv₁F)
  have hdim_le := A.coneDim_mono (hσ₁F.trans inf_le_right)
  simp only [coneDim_def] at hdim_le; rw [(Γ.isMaximalCone_iff.1 hσ₁).2] at hdim_le; omega

/-- Auxiliary: every maximal cone of `Γ` lies in a maximal cone of `A` under `Γ ⪯ A`. -/
private lemma exists_le_maximal_of_isSubdivision {Γ A : Fan i} (hsub : Γ.IsSubdivision A)
    {σ : PointedCone ℝ V} (hσ : Γ.IsMaximalCone σ) :
    ∃ α : PointedCone ℝ V, A.IsMaximalCone α ∧ σ ≤ α := by
  obtain ⟨α, hα, hσα⟩ := hsub.exists_cone_le (Γ.isMaximalCone_iff.1 hσ).1
  refine ⟨α, A.isMaximalCone_iff.2 ⟨hα, ?_⟩, hσα⟩
  have hle := A.coneDim_le_finrank α; have hge := A.coneDim_mono hσα
  simp only [coneDim_def] at hle hge; rw [(Γ.isMaximalCone_iff.1 hσ).2] at hge; omega

/-- Auxiliary: if a wall `τ` of `Γ` lies in distinct maximal cones `α₁ ≠ α₂` of `A`, then
`α₁ ⊓ α₂` is a wall of `A`. -/
private lemma isWall_inf_of_wall_le_distinct_maximal {Γ A : Fan i}
    {τ α₁ α₂ : PointedCone ℝ V} (hτ : Γ.IsWall τ)
    (hα₁ : A.IsMaximalCone α₁) (hα₂ : A.IsMaximalCone α₂) (hαne : α₁ ≠ α₂)
    (hτinf : τ ≤ α₁ ⊓ α₂) : A.IsWall (α₁ ⊓ α₂) := by
  obtain ⟨hα₁mem, hα₁dim⟩ := A.isMaximalCone_iff.1 hα₁
  obtain ⟨hα₂mem, -⟩ := A.isMaximalCone_iff.1 hα₂
  refine A.isWall_iff.2 ⟨A.inf_mem hα₁mem hα₂mem, ?_⟩
  have hge := A.coneDim_mono hτinf
  have hne_inf : α₁ ⊓ α₂ ≠ α₁ := fun heq ↦
    hαne (le_antisymm (heq ▸ inf_le_right) (hα₁.maximal.le_of_ge hα₂mem (heq ▸ inf_le_right)))
  have hlt := coneDim_lt_of_proper_face hα₁mem (A.inf_isFaceOf_left hα₁mem hα₂mem) hne_inf
  simp only [coneDim_def] at hge hlt; rw [hα₁dim] at hlt; have := (Γ.isWall_iff.1 hτ).2; omega

/-- For an inherited wall `τ` of `Γ ⪯ A`, the two adjacent maximal cones `σ₁ ≠ σ₂` of `Γ` across
`τ` lie in distinct maximal cones `α₁ ≠ α₂` of `A` whose intersection `α₁ ⊓ α₂` is a wall of `A`
containing `τ`. -/
theorem IsInheritedWall.exists_adjacent_in_distinct_maximal
    {Γ A : Fan i} (hreg : Γ.IsRegular) (hcomp : Γ.IsComplete)
    {hsub : Γ.IsSubdivision A} {τ : PointedCone ℝ V} (h : IsInheritedWall hsub τ)
    {σ₁ σ₂ : PointedCone ℝ V} (hσ₁ : Γ.IsMaximalCone σ₁) (hσ₂ : Γ.IsMaximalCone σ₂)
    (hτσ₁ : τ ≤ σ₁) (hτσ₂ : τ ≤ σ₂) (hne : σ₁ ≠ σ₂) :
    ∃ α₁ α₂ : PointedCone ℝ V,
      A.IsMaximalCone α₁ ∧ A.IsMaximalCone α₂ ∧ α₁ ≠ α₂ ∧
      σ₁ ≤ α₁ ∧ σ₂ ≤ α₂ ∧ A.IsWall (α₁ ⊓ α₂) ∧ τ ≤ α₁ ⊓ α₂ := by
  obtain ⟨α₁, hα₁, hσ₁α₁⟩ := exists_le_maximal_of_isSubdivision hsub hσ₁
  obtain ⟨α₂, hα₂, hσ₂α₂⟩ := exists_le_maximal_of_isSubdivision hsub hσ₂
  have hαne : α₁ ≠ α₂ := by
    intro heq; subst heq
    obtain ⟨s₁, s₂, -, -, -, -, -, -, hall⟩ := exists_adjacent_pair_of_isWall hreg hcomp h.isWall
    have h1 := hall σ₁ (Γ.isMaximalCone_iff.1 hσ₁).1 hτσ₁ (fun h0 ↦ hσ₁.not_isWall (h0 ▸ h.isWall))
    have h2 := hall σ₂ (Γ.isMaximalCone_iff.1 hσ₂).1 hτσ₂ (fun h0 ↦ hσ₂.not_isWall (h0 ▸ h.isWall))
    refine not_isInheritedWall_and_isInteriorWall hreg hcomp hsub
      ⟨h, isInteriorWall_iff.2 ⟨h.isWall, α₁, hα₁, fun σ hσ hτσ ↦ ?_⟩⟩
    have hσ_or := hall σ (Γ.isMaximalCone_iff.1 hσ).1 hτσ (fun h0 ↦ hσ.not_isWall (h0 ▸ h.isWall))
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | exact (hne rfl).elim | (rcases hσ_or with rfl | rfl <;> assumption)
  have hτinf : τ ≤ α₁ ⊓ α₂ := le_inf (hτσ₁.trans hσ₁α₁) (hτσ₂.trans hσ₂α₂)
  exact ⟨α₁, α₂, hα₁, hα₂, hαne, hσ₁α₁, hσ₂α₂,
    isWall_inf_of_wall_le_distinct_maximal h.isWall hα₁ hα₂ hαne hτinf, hτinf⟩

/-- Wall dichotomy: every wall `τ` of a smooth complete subdivision `Γ ⪯ A` is either an inherited
wall or an interior wall. -/
theorem isInheritedWall_or_isInteriorWall {Γ A : Fan i} (hreg : Γ.IsRegular)
    (hcomp : Γ.IsComplete) (hsub : Γ.IsSubdivision A) {τ : PointedCone ℝ V} (hτ : Γ.IsWall τ) :
    IsInheritedWall hsub τ ∨ IsInteriorWall hsub τ := by
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hτσ₁, hτσ₂, -, -, hall⟩ :=
    exists_adjacent_pair_of_isWall hreg hcomp hτ
  obtain ⟨α₁, hα₁, hσ₁α₁⟩ := exists_le_maximal_of_isSubdivision hsub hσ₁
  obtain ⟨α₂, hα₂, hσ₂α₂⟩ := exists_le_maximal_of_isSubdivision hsub hσ₂
  by_cases heq : α₁ = α₂
  · right; subst heq; refine isInteriorWall_iff.2 ⟨hτ, α₁, hα₁, fun σ hσ hτσ ↦ ?_⟩
    rcases hall σ (Γ.isMaximalCone_iff.1 hσ).1 hτσ (fun h0 ↦ hσ.not_isWall (h0 ▸ hτ)) with
      rfl | rfl <;> assumption
  · left; have hτinf : τ ≤ α₁ ⊓ α₂ := le_inf (hτσ₁.trans hσ₁α₁) (hτσ₂.trans hσ₂α₂)
    exact isInheritedWall_iff.2 ⟨hτ, α₁ ⊓ α₂,
      isWall_inf_of_wall_le_distinct_maximal hτ hα₁ hα₂ heq hτinf, hτinf⟩

end WallDichotomy

section ConcreteWitnesses

/-- Concrete positive wall-bend witness on `projectiveLineFan`: the integral support function of
the prime divisor `D_{ρ_+}` has wall bend `1` across the wall `⊥`. -/
theorem wallBend_primeDivisor_projectiveLineFan :
    wallBend projectiveLineFan isRegular_projectiveLineFan isComplete_projectiveLineFan
      isWall_bot_projectiveLineFan
      ((projectiveLineFan.supportFunctionEquivDivisor isRegular_projectiveLineFan).symm
        (projectiveLineFan.primeDivisor projectiveLinePosRay)) = 1 := by
  obtain ⟨ρ₁, ρ₂, hρ₁le, hρ₁not, hρ₂le, hρ₂not, hrel⟩ := wallRelation_projectiveLineFan
  have hne : affineRayCone ≠ negativeRayCone := fun h ↦ by
    have h0 : (1 : Fin 1 → ℝ) 0 ≤ 0 :=
      (mem_negativeRayCone_iff 1).1 (h ▸ ((mem_affineRayCone_iff 1).2 (by norm_num)))
    norm_num at h0
  have hempty : {r : projectiveLineFan.Ray // r.toCone.1 ≤ ⊥} → False := fun r ↦ by
    have hdim := r.1.2
    rw [show r.1.1.1 = (⊥ : PointedCone ℝ (Fin 1 → ℝ)) from le_bot_iff.1 r.2, ← coneDim_def,
      coneDim_bot] at hdim; omega
  have hc := hrel.trans (Finset.sum_eq_zero (s := (Set.toFinite (Set.univ :
      Set {r : projectiveLineFan.Ray // r.toCone.1 ≤ ⊥})).toFinset)
    (f := fun r ↦ (0 : ℤ) • projectiveLineFan.rayGenerator r.1) fun r _ ↦ (hempty r).elim).symm
  rw [wallBend_def, realWallBend_eq isRegular_projectiveLineFan isComplete_projectiveLineFan
    isWall_bot_projectiveLineFan isMaximalCone_affineRayCone_projectiveLineFan
    isMaximalCone_negativeRayCone_projectiveLineFan bot_le bot_le hne
    hρ₁le hρ₁not hρ₂le hρ₂not hc, Finset.sum_eq_zero (fun r _ ↦ (hempty r).elim),
    supportFunctionEquivDivisor_symm_apply_rayGenerator,
    supportFunctionEquivDivisor_symm_apply_rayGenerator]
  have hρne : ρ₁ ≠ ρ₂ := fun heq ↦ hρ₁not
    (affineRayCone_inf_negativeRayCone ▸ le_inf hρ₁le (heq ▸ hρ₂le))
  rcases eq_projectiveLinePosRay_or_negRay ρ₁ with rfl | rfl <;>
    rcases eq_projectiveLinePosRay_or_negRay ρ₂ with h' | h' <;>
    first | exact (hρne h'.symm).elim | (subst h'; simp [projectiveLineFan.primeDivisor_apply_self,
      projectiveLineFan.primeDivisor_apply_of_ne projectiveLinePosRay_ne_negRay.symm])

/-- Concrete zero wall-bend witness on `projectiveLineFan`: the zero support function has wall bend
`0` across the wall `⊥`. -/
theorem wallBend_zero_projectiveLineFan :
    wallBend projectiveLineFan isRegular_projectiveLineFan isComplete_projectiveLineFan
      isWall_bot_projectiveLineFan 0 = 0 :=
  wallBend_zero _ _ _ _

end ConcreteWitnesses

end TauCeti.Toric.Fan
