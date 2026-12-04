module

public import PaperLib.AlgebraicGeometry.Toric.NormalSeparated
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.Algebra.Module.Primitive
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

import Mathlib.Algebra.MonoidAlgebra.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Ideal Subdivisions, Multi-Center Star Subdivisions, and Canonical Star Ideals

Polyhedral ideal subdivisions of toric cones, compatible ideal families and coherent subdivisions of
finite fans, general single-vector and multi-center star subdivisions, canonical star ideals, and
concrete `[Nontrivial]` witnesses on `ℤ² ↪ ℝ²`.

## Main declarations

- `TauCeti.Toric.idealSupportFun`, `TauCeti.Toric.idealSubdivisionCone`,
  `TauCeti.Toric.isToricCone_idealSubdivisionCone`, `TauCeti.Toric.iSup_idealSubdivisionCone_eq`,
  `TauCeti.Toric.dualSemigroup_idealSubdivisionCone_eq_nsmulSaturation`,
  `TauCeti.Toric.idealSubdivisionFan`, `TauCeti.Toric.idealSubdivisionFan_isSubdivision`
- `TauCeti.Toric.IsDualSemigroupIdeal`, `TauCeti.Toric.dualSemigroupIdealSpan`,
  `TauCeti.Toric.IsFGDualSemigroupIdeal`, `TauCeti.Toric.idealSubdivisionFan_eq_of_span_eq`,
  `TauCeti.Toric.Fan.IsCompatibleIdealFamily`, `TauCeti.Toric.Fan.IsCoherentSubdivision`,
  `TauCeti.Toric.idealSubdivisionFan_isCoherentSubdivision`
- `TauCeti.Toric.Fan.starSubdivisionAt`, `TauCeti.Toric.starSubdivisionAtCone`,
  `TauCeti.Toric.Fan.starSubdivisionAt_isSubdivision`, `TauCeti.Toric.Fan.IsStarCenter`,
  `TauCeti.Toric.Fan.multiStarSubdivision`, `TauCeti.Toric.Fan.multiStarSubdivision_isSubdivision`,
  `TauCeti.Toric.Fan.starSubdivisionAt_comm`, `TauCeti.Toric.Fan.multiStarSubdivision_eq_foldl`,
  `TauCeti.Toric.canonicalStarIdeal`, `TauCeti.Toric.canonicalStarIdeal_add_face`,
  `TauCeti.Toric.canonicalStarIdeal_map_equiv`, `TauCeti.Toric.Fan.canonicalStarIdealFamily`
- `TauCeti.Toric.idealSubdivisionFan_positiveQuadrantCone_eq_starSubdivisionAt`,
  `TauCeti.Toric.isRegular_starSubdivisionAt_singularQuadricCone`,
  `TauCeti.Toric.idealSubdivisionFan_singularQuadricCone_eq_starSubdivisionAt`,
  `TauCeti.Toric.canonicalStarIdeal_singularQuadricCone_one`
-/

public section

namespace TauCeti.Toric

open PaperLib.Toric

section IdealSubdivision

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem IsLatticeRational.inf_halfspace_realCharacter (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (m : N →+ ℤ) :
    IsLatticeRational i (σ ⊓ PointedCone.dual
      (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V) {hi.realCharacter m}) := by
  classical
  obtain ⟨s, rfl⟩ := isLatticeRational_iff.1 hσ
  let s' : Finset N := s.filter (fun u ↦ 0 ≤ m u) ∪ ((s ×ˢ s).filter
    fun p ↦ 0 < m p.1 ∧ m p.2 < 0).image fun p ↦ (-m p.2) • p.1 + (m p.1) • p.2
  refine isLatticeRational_iff.2 ⟨s', ?_⟩
  have hEq : (i '' (s' : Set N)) =
      (Finset.halfspaceGenerators (s.image i) (hi.realCharacter m) : Set V) := by
    ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_halfspaceGenerators_iff,
      Finset.mem_image, s', Finset.mem_union, Finset.mem_filter, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨w, h, hwx⟩ ↦ hwx ▸ h.elim (fun ⟨hs, hm⟩ ↦ Or.inl ⟨⟨w, hs, rfl⟩, by simpa using hm⟩)
        (fun ⟨u, v, ⟨⟨hu, hv⟩, hmu, hmv⟩, hw⟩ ↦ hw ▸ Or.inr ⟨i u, ⟨u, hu, rfl⟩, i v, ⟨v, hv, rfl⟩,
          by simpa using hmu, by simpa using hmv,
          by simp [LinearMap.boundaryCombination_def, ← Int.cast_smul_eq_zsmul ℝ]⟩),
      fun h ↦ h.elim (fun ⟨⟨w, hs, hw⟩, hm⟩ ↦ ⟨w, Or.inl ⟨hs, by simpa [← hw] using hm⟩, hw⟩)
        (fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hmu, hmv, hx⟩ ↦ ⟨(-m v) • u + (m u) • v,
          Or.inr ⟨u, v, ⟨⟨hu, hv⟩, by simpa using hmu, by simpa using hmv⟩, rfl⟩,
          hx ▸ by simp [LinearMap.boundaryCombination_def, ← Int.cast_smul_eq_zsmul ℝ]⟩)⟩
  rw [hEq, Finset.hull_halfspaceGenerators, show ((s.image i : Finset V) : Set V) = i '' s by simp]

/-- Piecewise-linear ideal support function `v ↦ min_k ⟨a k, v⟩` of `a : ι → dualSemigroup hi σ`. -/
noncomputable def idealSupportFun (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) (v : V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ hi.realCharacter (a k : N →+ ℤ) v

/-- Definitional unfolding of `TauCeti.Toric.idealSupportFun`. -/
theorem idealSupportFun_def (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) (v : V) : idealSupportFun hi a v =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ hi.realCharacter (a k : N →+ ℤ) v := (rfl)

/-- Lower-bound characterization of `idealSupportFun hi a v`. -/
@[simp, grind =]
theorem le_idealSupportFun_iff (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) (v : V) (r : ℝ) :
    r ≤ idealSupportFun hi a v ↔ ∀ k, r ≤ hi.realCharacter (a k : N →+ ℤ) v := by
  simp [idealSupportFun_def]

/-- `idealSupportFun hi a v` is bounded above by every character evaluation `⟨a k, v⟩`. -/
theorem idealSupportFun_le (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) (k : ι) (v : V) :
    idealSupportFun hi a v ≤ hi.realCharacter (a k : N →+ ℤ) v :=
  Finset.inf'_le (f := fun j ↦ hi.realCharacter (a j : N →+ ℤ) v) (Finset.mem_univ k)

/-- Positive homogeneity of `idealSupportFun hi a` for `0 ≤ c`. -/
theorem idealSupportFun_smul (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) {c : ℝ} (hc : 0 ≤ c) (v : V) :
    idealSupportFun hi a (c • v) = c * idealSupportFun hi a v := by
  refine le_antisymm ?_ ((le_idealSupportFun_iff hi a (c • v) _).2 fun k ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (idealSupportFun_le hi a k v) hc)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ hi.realCharacter (a j : N →+ ℤ) v)
  have hle := idealSupportFun_le hi a k (c • v); rwa [map_smul, smul_eq_mul, ← hk] at hle

/-- Concavity (superadditivity) of `idealSupportFun hi a`. -/
theorem idealSupportFun_add_ge (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) (u v : V) :
    idealSupportFun hi a u + idealSupportFun hi a v ≤ idealSupportFun hi a (u + v) :=
  (le_idealSupportFun_iff hi a (u + v) _).2 fun k ↦ by
    rw [map_add]; exact add_le_add (idealSupportFun_le hi a k u) (idealSupportFun_le hi a k v)

/-- `idealSupportFun hi a` is nonnegative on `σ`. -/
theorem idealSupportFun_nonneg (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} {ι : Type*}
    [Fintype ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) {v : V} (hv : v ∈ σ) :
    0 ≤ idealSupportFun hi a v :=
  (le_idealSupportFun_iff hi a v 0).2 fun k ↦ (mem_dualSemigroup hi (a k : N →+ ℤ)).1 (a k).2 hv

/-- The `k`-th linearity domain `{v ∈ σ | ∀ j, ⟨a k, v⟩ ≤ ⟨a j, v⟩}` of the ideal subdivision. -/
noncomputable def idealSubdivisionCone (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    {ι : Type*} (a : ι → dualSemigroup hi σ) (k : ι) : PointedCone ℝ V where
  carrier := {v | v ∈ σ ∧
    ∀ j, hi.realCharacter (a k : N →+ ℤ) v ≤ hi.realCharacter (a j : N →+ ℤ) v}
  zero_mem' := ⟨zero_mem σ, fun _ ↦ by simp⟩
  add_mem' {u v} hu hv := ⟨add_mem hu.1 hv.1, fun j ↦ by
    rw [map_add, map_add]; exact add_le_add (hu.2 j) (hv.2 j)⟩
  smul_mem' c {v} hv := ⟨σ.smul_mem c.2 hv.1, fun j ↦ by
    rw [← Nonneg.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hv.2 j) c.2⟩

/-- Membership characterization for `idealSubdivisionCone hi σ a k`. -/
@[simp, grind =]
theorem mem_idealSubdivisionCone_iff (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) {ι : Type*}
    (a : ι → dualSemigroup hi σ) (k : ι) {v : V} : v ∈ idealSubdivisionCone hi σ a k ↔
      v ∈ σ ∧ ∀ j, hi.realCharacter (a k : N →+ ℤ) v ≤ hi.realCharacter (a j : N →+ ℤ) v := Iff.rfl

/-- Every cone of the ideal subdivision of `σ` is contained in `σ`. -/
theorem idealSubdivisionCone_le (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) {ι : Type*}
    (a : ι → dualSemigroup hi σ) (k : ι) : idealSubdivisionCone hi σ a k ≤ σ := fun _ hv ↦ hv.1

/-- `v ∈ idealSubdivisionCone hi σ a k` iff `v ∈ σ` and `⟨a k, v⟩ = idealSupportFun hi a v`. -/
theorem mem_idealSubdivisionCone_iff_eq_idealSupportFun (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → dualSemigroup hi σ)
    (k : ι) {v : V} : v ∈ idealSubdivisionCone hi σ a k ↔
      v ∈ σ ∧ hi.realCharacter (a k : N →+ ℤ) v = idealSupportFun hi a v :=
  and_congr_right fun _ ↦ ⟨fun h ↦ le_antisymm ((le_idealSupportFun_iff hi a v _).2 h)
    (idealSupportFun_le hi a k v), fun h j ↦ h.symm ▸ idealSupportFun_le hi a j v⟩

private lemma exists_mem_idealSubdivisionCone (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) {v : V} (hv : v ∈ σ) :
    ∃ k : ι, v ∈ idealSubdivisionCone hi σ a k := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ
    (fun j ↦ hi.realCharacter (a j : N →+ ℤ) v) Finset.univ_nonempty
  exact ⟨k, hv, fun j ↦ hk j (Finset.mem_univ j)⟩

/-- The join of `idealSubdivisionCone hi σ a k` over all `k` equals `σ`. -/
theorem iSup_idealSubdivisionCone_eq (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) :
    ⨆ k : ι, idealSubdivisionCone hi σ a k = σ :=
  le_antisymm (iSup_le fun k ↦ idealSubdivisionCone_le hi σ a k) fun _ hv ↦
    let ⟨k, hvk⟩ := exists_mem_idealSubdivisionCone hi σ a hv
    le_iSup (idealSubdivisionCone hi σ a) k hvk

/-- Every cone `idealSubdivisionCone hi σ a k` of a toric cone is a toric cone. -/
theorem isToricCone_idealSubdivisionCone (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {ι : Type*} [Finite ι] (a : ι → dualSemigroup hi σ) (k : ι) :
    IsToricCone i (idealSubdivisionCone hi σ a k) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨?_, hσ.salient.anti (idealSubdivisionCone_le hi σ a k)⟩
  have hcut : ∀ s : Finset ι, IsLatticeRational i
      (σ ⊓ s.inf fun j ↦ PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        {hi.realCharacter ((a j : N →+ ℤ) - (a k : N →+ ℤ))}) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hσ.rational
    | insert j t _ ih =>
      rw [Finset.inf_insert, inf_comm (PointedCone.dual _ _), ← inf_assoc]
      exact ih.inf_halfspace_realCharacter hi ((a j : N →+ ℤ) - (a k : N →+ ℤ))
  have heq : idealSubdivisionCone hi σ a k = σ ⊓ Finset.univ.inf fun j ↦
      PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        {hi.realCharacter ((a j : N →+ ℤ) - (a k : N →+ ℤ))} := by
    ext v; simp [mem_idealSubdivisionCone_iff, map_sub, sub_nonneg]
  exact heq ▸ hcut Finset.univ

/-- **Dual semigroup of an ideal-subdivision cone**: positive-multiple saturation of the monoid
generated by `dualSemigroup hi σ` and `{a j - a k | j : ι}`. -/
theorem dualSemigroup_idealSubdivisionCone_eq_nsmulSaturation (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) {ι : Type*} [Finite ι]
    (a : ι → dualSemigroup hi σ) (k : ι) :
    dualSemigroup hi (idealSubdivisionCone hi σ a k) =
      AddSubmonoid.nsmulSaturation (dualSemigroup hi σ ⊔
        AddSubmonoid.closure (Set.range fun j : ι ↦ (a j : N →+ ℤ) - (a k : N →+ ℤ))) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι; let C := idealSubdivisionCone hi σ a k
  refine le_antisymm (fun m hm ↦ ?_) ((AddSubmonoid.nsmulSaturation_le_iff_le
    (nsmulSaturated_dualSemigroup_normal_separated hi C)).2 (sup_le (dualSemigroup_anti hi
      (idealSubdivisionCone_le hi σ a k)) (AddSubmonoid.closure_le.2 (by
        rintro _ ⟨j, rfl⟩; exact (mem_dualSemigroup hi _).2 fun v hv ↦ by
          simpa [map_sub, sub_nonneg] using hv.2 j))))
  obtain ⟨G₁, hG₁⟩ := AddSubmonoid.isAddFG_iff.1
    ((AddMonoid.fg_iff_addSubmonoid_fg (dualSemigroup hi σ)).1 (hσ.fg_dualSemigroup hi))
  let _ := hi.free; let _ := hi.finite; let b := Module.Free.chooseBasis ℤ N
  have _ : Finite (Module.Free.ChooseBasisIndex ℤ N) := Module.Finite.finite_basis b
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ N) := Fintype.ofFinite _
  let bM := b.dualBasis.map (addMonoidHomLequivInt ℤ).symm
  have _ : Module.Free ℤ (N →+ ℤ) := Module.Free.of_basis bM
  have _ : Module.Finite ℤ (N →+ ℤ) := Module.Finite.of_basis bM
  let G : Finset (N →+ ℤ) := G₁ ∪ Finset.univ.image (fun j : ι ↦ (a j : N →+ ℤ) - (a k : N →+ ℤ))
  have hG : AddSubmonoid.closure (G : Set (N →+ ℤ)) = dualSemigroup hi σ ⊔
      AddSubmonoid.closure (Set.range fun j : ι ↦ (a j : N →+ ℤ) - (a k : N →+ ℤ)) := by
    rw [Finset.coe_union, AddSubmonoid.closure_union, hG₁, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
  obtain ⟨x, Φ, hsum, hΦ, hpos⟩ := exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos
    (N := N →+ ℤ) (fun t : Option G ↦ t.elim (-m) Subtype.val)
  let w : N := ∑ r, Φ (bM r) • b r
  have hΦ_eq : ∀ μ : N →+ ℤ, Φ μ = μ w := fun μ ↦ by
    have hμ : μ = ∑ r, bM.repr μ r • bM r := (bM.sum_repr μ).symm
    conv_lhs => rw [hμ, map_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hbMr : bM.repr μ r = μ (b r) := by
      rw [hμ]; simp [bM, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [map_zsmul, hbMr, mul_comm]
  have hw_σ : i w ∈ σ := by
    by_contra hnot
    have hinf : σ ⊓ PointedCone.hull ℝ {i w} = ⊥ := by
      refine le_antisymm (fun z ⟨hzσ, hzw⟩ ↦ ?_) bot_le
      obtain ⟨c, hc, rfl⟩ := PointedCone.mem_hull_singleton.1 hzw
      exact hc.eq_or_lt.elim (fun h0 ↦ by simp [← h0]) fun hcp ↦
        (hnot (by simpa [inv_smul_smul₀ hcp.ne'] using σ.smul_mem (inv_nonneg.2 hc) hzσ)).elim
    obtain ⟨μ, hμσ, hμw, -, hkerw⟩ := exists_mem_dualSemigroup_neg_mem_dualSemigroup_inf_ker_eq hi
      hσ.rational (isToricCone_hull_singleton i w).rational (hinf ▸ hσ.salient.bot_isFaceOf)
      (hinf ▸ (PointedCone.salient_hull_singleton (R := ℝ) (i w)).bot_isFaceOf)
    have hμ_nonneg : 0 ≤ μ w := by
      have hmemP : μ ∈ dualSemigroup hi (PointedCone.hull ℝ {i w}) :=
        (AddSubmonoid.closure_le.2 fun g hg ↦ (mem_dualSemigroup hi g).2 fun z hz ↦ by
          obtain ⟨c, hc, rfl⟩ := PointedCone.mem_hull_singleton.1 hz
          rw [map_smul, hi.realCharacter_apply, smul_eq_mul]
          exact mul_nonneg hc (Int.cast_nonneg (by
            simpa [hΦ_eq] using hΦ (some ⟨g, Finset.mem_union_left _ hg⟩)))) (hG₁ ▸ hμσ)
      have h := (mem_dualSemigroup hi μ).1 hmemP (PointedCone.subset_hull rfl)
      rw [hi.realCharacter_apply] at h; exact_mod_cast h
    have hμ_nonpos : μ w ≤ 0 := by
      have h := (mem_dualSemigroup hi (-μ)).1 hμw (PointedCone.subset_hull rfl)
      rw [map_neg, LinearMap.neg_apply, hi.realCharacter_apply] at h
      linarith [(by exact_mod_cast h : 0 ≤ -μ w)]
    have hmem0 : i w ∈ PointedCone.hull ℝ {i w} ⊓
        PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter μ)) :=
      ⟨PointedCone.subset_hull rfl,
        by simp [hi.realCharacter_apply, le_antisymm hμ_nonpos hμ_nonneg]⟩
    rw [hkerw, hinf, Submodule.mem_bot] at hmem0; exact hnot (hmem0 ▸ zero_mem σ)
  have hw_C : i w ∈ C := ⟨hw_σ, fun j ↦ by
    have h := hΦ (some ⟨(a j : N →+ ℤ) - (a k : N →+ ℤ),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
    simp only [Option.elim_some, hΦ_eq, AddMonoidHom.sub_apply, sub_nonneg] at h
    simpa [hi.realCharacter_apply] using (Int.cast_le (R := ℝ)).2 h⟩
  have hmw : m w = 0 := le_antisymm
    (by have h := hΦ none; simp only [Option.elim_none, hΦ_eq, AddMonoidHom.neg_apply] at h; omega)
    (by have h := (mem_dualSemigroup hi m).1 hm hw_C
        rw [hi.realCharacter_apply] at h; exact_mod_cast h)
  have hx0 : 0 < x none := by
    have hp := hpos none; simp only [Option.elim_none, hΦ_eq, AddMonoidHom.neg_apply] at hp; omega
  rw [← hG]; refine AddSubmonoid.mem_nsmulSaturation.2 ⟨x none, hx0, ?_⟩
  rw [Fintype.sum_option] at hsum
  simp only [Option.elim_none, Option.elim_some, smul_neg, neg_add_eq_zero] at hsum
  exact hsum ▸ sum_mem fun g _ ↦ nsmul_mem (AddSubmonoid.subset_closure g.2) (x (some g))

/-- Two cones of the same ideal subdivision meet in a common face of each. -/
theorem idealSubdivisionCone_inf_isFaceOf (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    {ι : Type*} (a : ι → dualSemigroup hi σ) (k₁ k₂ : ι) :
    (idealSubdivisionCone hi σ a k₁ ⊓ idealSubdivisionCone hi σ a k₂).IsFaceOf
      (idealSubdivisionCone hi σ a k₁) := by
  let φ : Module.Dual ℝ V := hi.realCharacter ((a k₂ : N →+ ℤ) - (a k₁ : N →+ ℤ))
  have hker : idealSubdivisionCone hi σ a k₁ ⊓ idealSubdivisionCone hi σ a k₂ =
      idealSubdivisionCone hi σ a k₁ ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) := by
    ext v; simp only [Submodule.mem_inf, mem_idealSubdivisionCone_iff,
      PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker, φ, map_sub, LinearMap.sub_apply,
      sub_eq_zero]
    exact ⟨fun ⟨⟨hv, h1⟩, _, h2⟩ ↦ ⟨⟨hv, h1⟩, le_antisymm (h2 k₁) (h1 k₂)⟩,
      fun ⟨⟨hv, h1⟩, heq⟩ ↦ ⟨⟨hv, h1⟩, hv, fun j ↦ heq ▸ h1 j⟩⟩
  exact hker ▸ PointedCone.isFaceOf_inf_ker fun v hv ↦
    by simpa [φ, map_sub, sub_nonneg] using hv.2 k₂

/-- The finite fan formed by all faces of `idealSubdivisionCone hi σ a k` for `k : ι`. -/
noncomputable def idealSubdivisionFan (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {ι : Type*} [Finite ι] (a : ι → dualSemigroup hi σ) :
    Fan i :=
  Fan.ofCones hi (Set.range (idealSubdivisionCone hi σ a)) (Set.finite_range _)
    (by rintro _ ⟨k, rfl⟩; exact isToricCone_idealSubdivisionCone hi hσ a k)
    (by rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩; exact idealSubdivisionCone_inf_isFaceOf hi σ a k₁ k₂)

/-- Membership in `(idealSubdivisionFan hi hσ a).cones`. -/
@[simp, grind =]
theorem mem_idealSubdivisionFan_cones (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {ι : Type*} [Finite ι] (a : ι → dualSemigroup hi σ)
    {τ : PointedCone ℝ V} : τ ∈ (idealSubdivisionFan hi hσ a).cones ↔
      ∃ k : ι, τ.IsFaceOf (idealSubdivisionCone hi σ a k) := by simp [idealSubdivisionFan]

/-- The support of `idealSubdivisionFan hi hσ a` equals `σ`. -/
@[simp]
theorem support_idealSubdivisionFan (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) :
    (idealSubdivisionFan hi hσ a).support = (σ : Set V) := by
  rw [idealSubdivisionFan, Fan.support_ofCones, Set.biUnion_range]
  ext v; simp only [Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun ⟨k, hk⟩ ↦ idealSubdivisionCone_le hi σ a k hk, exists_mem_idealSubdivisionCone hi σ a⟩

/-- `idealSubdivisionFan hi hσ a` is a subdivision of `Fan.ofCone hi hσ`. -/
theorem idealSubdivisionFan_isSubdivision (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {ι : Type*} [Finite ι] [Nonempty ι] (a : ι → dualSemigroup hi σ) :
    (idealSubdivisionFan hi hσ a).IsSubdivision (Fan.ofCone hi hσ) where
  exists_cone_le τ hτ :=
    let ⟨k, hk⟩ := (mem_idealSubdivisionFan_cones hi hσ a).1 hτ
    ⟨σ, (Fan.mem_ofCone_cones hi hσ).2 (PointedCone.IsFaceOf.refl σ),
      hk.le.trans (idealSubdivisionCone_le hi σ a k)⟩
  support_eq := by rw [support_idealSubdivisionFan, Fan.support_ofCone]

end IdealSubdivision

section CompatibleCoherent

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- An additive monoid ideal of `dualSemigroup hi σ` inside `N →+ ℤ`. -/
def IsDualSemigroupIdeal (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    (I : Set (N →+ ℤ)) : Prop :=
  I ⊆ (dualSemigroup hi σ : Set (N →+ ℤ)) ∧ ∀ ⦃m⦄, m ∈ I → ∀ ⦃p⦄, p ∈ dualSemigroup hi σ → m + p ∈ I

/-- Characterization of `IsDualSemigroupIdeal`. -/
@[simp, grind =]
theorem isDualSemigroupIdeal_iff (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) {I} :
    IsDualSemigroupIdeal hi σ I ↔ I ⊆ (dualSemigroup hi σ : Set (N →+ ℤ)) ∧
      ∀ ⦃m⦄, m ∈ I → ∀ ⦃p⦄, p ∈ dualSemigroup hi σ → m + p ∈ I := Iff.rfl

/-- The `dualSemigroup hi σ`-ideal generated by `S ⊆ N →+ ℤ`: `{m + p | m ∈ S, p ∈ S_σ}`. -/
def dualSemigroupIdealSpan (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    (S : Set (N →+ ℤ)) : Set (N →+ ℤ) := {x | ∃ m ∈ S, ∃ p ∈ dualSemigroup hi σ, x = m + p}

/-- Membership criterion for `dualSemigroupIdealSpan`. -/
@[simp, grind =]
theorem mem_dualSemigroupIdealSpan_iff (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    {S : Set (N →+ ℤ)} {x : N →+ ℤ} :
    x ∈ dualSemigroupIdealSpan hi σ S ↔ ∃ m ∈ S, ∃ p ∈ dualSemigroup hi σ, x = m + p := Iff.rfl

/-- Every generator belongs to the ideal it spans. -/
theorem subset_dualSemigroupIdealSpan (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    (S : Set (N →+ ℤ)) : S ⊆ dualSemigroupIdealSpan hi σ S :=
  fun m hm ↦ ⟨m, hm, 0, zero_mem _, (add_zero m).symm⟩

/-- `dualSemigroupIdealSpan hi σ S` is a dual-semigroup ideal whenever `S ⊆ dualSemigroup hi σ`. -/
theorem isDualSemigroupIdeal_dualSemigroupIdealSpan (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) {S : Set (N →+ ℤ)} (hS : S ⊆ (dualSemigroup hi σ : Set (N →+ ℤ))) :
    IsDualSemigroupIdeal hi σ (dualSemigroupIdealSpan hi σ S) :=
  ⟨fun _ ⟨m, hm, p, hp, hx⟩ ↦ hx ▸ add_mem (hS hm) hp,
    fun _ ⟨m, hm, p, hp, hx⟩ q hq ↦ ⟨m, hm, p + q, add_mem hp hq, by rw [hx, add_assoc]⟩⟩

/-- A nonempty finitely generated additive monoid ideal of `dualSemigroup hi σ`. -/
def IsFGDualSemigroupIdeal (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    (I : Set (N →+ ℤ)) : Prop :=
  ∃ s : Finset (N →+ ℤ), s.Nonempty ∧ (s : Set (N →+ ℤ)) ⊆ dualSemigroup hi σ ∧
    I = dualSemigroupIdealSpan hi σ (s : Set (N →+ ℤ))

/-- Characterization of `IsFGDualSemigroupIdeal`. -/
@[simp, grind =]
theorem isFGDualSemigroupIdeal_iff (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) {I} :
    IsFGDualSemigroupIdeal hi σ I ↔ ∃ s : Finset (N →+ ℤ), s.Nonempty ∧
      (s : Set (N →+ ℤ)) ⊆ dualSemigroup hi σ ∧
      I = dualSemigroupIdealSpan hi σ (s : Set (N →+ ℤ)) := Iff.rfl

/-- Every nonempty dual-semigroup ideal of a lattice-rational cone is finitely generated, via
Noetherianity of `AddMonoidAlgebra ℚ (dualSemigroup hi σ)`. -/
theorem IsDualSemigroupIdeal.isFGDualSemigroupIdeal (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) {I : Set (N →+ ℤ)}
    (hI : IsDualSemigroupIdeal hi σ I) (hne : I.Nonempty) :
    IsFGDualSemigroupIdeal hi σ I := by
  classical
  let R := AddMonoidAlgebra ℚ (dualSemigroup hi σ)
  have _ : Algebra.FiniteType ℚ R := hσ.finiteType_addMonoidAlgebra_dualSemigroup ℚ hi
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℚ R
  let S : Set (dualSemigroup hi σ) := {m | (m : N →+ ℤ) ∈ I}
  let J : Ideal R := Ideal.span (AddMonoidAlgebra.of' ℚ (dualSemigroup hi σ) '' S)
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian J
  have hF_sub : ∀ g ∈ F, ∃ t : Finset (dualSemigroup hi σ), (t : Set _) ⊆ S ∧
      g ∈ Ideal.span (AddMonoidAlgebra.of' ℚ (dualSemigroup hi σ) '' (t : Set _)) := fun g hg ↦ by
    obtain ⟨U, hUS, hgU⟩ := Submodule.mem_span_finite_of_mem_span (hF ▸ Submodule.subset_span hg)
    choose f hfS hfeq using fun r (hr : r ∈ U) ↦ hUS hr
    refine ⟨U.attach.image fun r ↦ f r.1 r.2,
      by rw [Finset.coe_image]; rintro _ ⟨r, -, rfl⟩; exact hfS r.1 r.2,
      Ideal.span_mono (by intro r hr; exact ⟨f r hr,
        Finset.mem_image.2 ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩, hfeq r hr⟩) hgU⟩
  choose t htS htg using hF_sub; obtain ⟨m₀, hm₀⟩ := hne
  let sS : Finset (dualSemigroup hi σ) :=
    insert ⟨m₀, hI.1 hm₀⟩ (F.attach.biUnion fun g ↦ t g.1 g.2)
  have hsS : (sS : Set (dualSemigroup hi σ)) ⊆ S := fun m hm ↦ by
    rcases Finset.mem_insert.1 hm with rfl | hmem
    · exact hm₀
    · obtain ⟨g, -, hmt⟩ := Finset.mem_biUnion.1 hmem; exact htS g.1 g.2 hmt
  refine ⟨sS.image Subtype.val, (Finset.insert_nonempty _ _).image _,
    fun m hm ↦ by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hm; exact x.2,
    Set.Subset.antisymm (fun x hx ↦ ?_) (by
      rintro _ ⟨m, hm, p, hp, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm; exact hI.2 (hsS hx) hp)⟩
  have hJ : J ≤ Ideal.span (AddMonoidAlgebra.of' ℚ (dualSemigroup hi σ) '' (sS : Set _)) :=
    hF ▸ Ideal.span_le.2 fun g hg ↦ Ideal.span_mono (Set.image_mono fun m hm ↦
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, hm⟩))
      (htg g hg)
  obtain ⟨m', hm', d, hd⟩ := (AddMonoidAlgebra.mem_ideal_span_of'_image.1
    (hJ (Ideal.subset_span ⟨⟨x, hI.1 hx⟩, hx, rfl⟩))) ⟨x, hI.1 hx⟩ (by simp [AddMonoidAlgebra.of'])
  exact ⟨m'.1, Finset.mem_image.2 ⟨m', hm', rfl⟩, d.1, d.2,
    by simpa [add_comm] using congrArg Subtype.val hd⟩

private theorem idealSupportFun_le_of_span_subset (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {a : ι → dualSemigroup hi σ} {b : κ → dualSemigroup hi σ}
    (hsub : dualSemigroupIdealSpan hi σ (Set.range fun k ↦ (a k : N →+ ℤ)) ⊆
      dualSemigroupIdealSpan hi σ (Set.range fun j ↦ (b j : N →+ ℤ)))
    {v : V} (hv : v ∈ σ) : idealSupportFun hi b v ≤ idealSupportFun hi a v := by
  refine (le_idealSupportFun_iff hi a v _).2 fun k ↦ ?_
  obtain ⟨_, ⟨j, rfl⟩, p, hp, heq⟩ := hsub (subset_dualSemigroupIdealSpan hi σ _ ⟨k, rfl⟩)
  dsimp only at heq
  have hadd : hi.realCharacter (a k : N →+ ℤ) v =
      hi.realCharacter (b j : N →+ ℤ) v + hi.realCharacter p v := by rw [heq, map_add]; rfl
  linarith [idealSupportFun_le hi b j v, (mem_dualSemigroup hi p).1 hp hv]

/-- Generator-independence of `idealSupportFun` on `σ`. -/
theorem idealSupportFun_eq_of_span_eq (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {a : ι → dualSemigroup hi σ} {b : κ → dualSemigroup hi σ}
    (hspan : dualSemigroupIdealSpan hi σ (Set.range fun k ↦ (a k : N →+ ℤ)) =
      dualSemigroupIdealSpan hi σ (Set.range fun j ↦ (b j : N →+ ℤ)))
    {v : V} (hv : v ∈ σ) : idealSupportFun hi a v = idealSupportFun hi b v :=
  le_antisymm (idealSupportFun_le_of_span_subset hi hspan.ge hv)
    (idealSupportFun_le_of_span_subset hi hspan.le hv)

private theorem idealSubdivisionFan_cones_subset_of_span_eq (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) {ι κ : Type*} [Finite ι] [Nonempty ι]
    [Finite κ] [Nonempty κ] {a : ι → dualSemigroup hi σ} {b : κ → dualSemigroup hi σ}
    (hspan : dualSemigroupIdealSpan hi σ (Set.range fun k ↦ (a k : N →+ ℤ)) =
      dualSemigroupIdealSpan hi σ (Set.range fun j ↦ (b j : N →+ ℤ))) :
    (idealSubdivisionFan hi hσ a).cones ⊆ (idealSubdivisionFan hi hσ b).cones := by
  let _ : Fintype ι := Fintype.ofFinite ι; let _ : Fintype κ := Fintype.ofFinite κ
  intro τ hτ; obtain ⟨k, hτk⟩ := (mem_idealSubdivisionFan_cones hi hσ a).1 hτ
  obtain ⟨_, ⟨j, rfl⟩, p, hp, heq⟩ :=
    hspan.subset (subset_dualSemigroupIdealSpan hi σ _ ⟨k, rfl⟩)
  dsimp only at heq
  have hker : idealSubdivisionCone hi σ a k = idealSubdivisionCone hi σ b j ⊓
      PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter p)) := by
    ext v; simp only [mem_idealSubdivisionCone_iff_eq_idealSupportFun, Submodule.mem_inf,
      PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker]
    have hadd : hi.realCharacter (a k : N →+ ℤ) v =
        hi.realCharacter (b j : N →+ ℤ) v + hi.realCharacter p v := by rw [heq, map_add]; rfl
    refine ⟨fun ⟨hv, hak⟩ ↦ ?_, fun ⟨⟨hv, hbj⟩, hp0⟩ ↦
      ⟨hv, by linarith [idealSupportFun_eq_of_span_eq hi hspan hv]⟩⟩
    have := idealSupportFun_eq_of_span_eq hi hspan hv
    have := idealSupportFun_le hi b j v; have := (mem_dualSemigroup hi p).1 hp hv
    exact ⟨⟨hv, by linarith⟩, by linarith⟩
  exact (mem_idealSubdivisionFan_cones hi hσ b).2 ⟨j, hτk.trans (hker ▸
    PointedCone.isFaceOf_inf_ker fun v hv ↦ (mem_dualSemigroup hi p).1 hp hv.1)⟩

/-- Generator-independence of `idealSubdivisionFan`. -/
theorem idealSubdivisionFan_eq_of_span_eq (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
    {a : ι → dualSemigroup hi σ} {b : κ → dualSemigroup hi σ}
    (hspan : dualSemigroupIdealSpan hi σ (Set.range fun k ↦ (a k : N →+ ℤ)) =
      dualSemigroupIdealSpan hi σ (Set.range fun j ↦ (b j : N →+ ℤ))) :
    idealSubdivisionFan hi hσ a = idealSubdivisionFan hi hσ b :=
  Fan.ext (Set.Subset.antisymm (idealSubdivisionFan_cones_subset_of_span_eq hi hσ hspan)
    (idealSubdivisionFan_cones_subset_of_span_eq hi hσ hspan.symm))

/-- A *compatible ideal family* on a finite fan `Φ`: each `I σ` (`σ ∈ Φ.cones`) is a nonempty
finitely generated ideal of `dualSemigroup Φ.lattice σ` with `I τ = I σ + S_τ` on faces `τ ≤ σ`. -/
def Fan.IsCompatibleIdealFamily (Φ : Fan i) (I : PointedCone ℝ V → Set (N →+ ℤ)) : Prop :=
  (∀ σ ∈ Φ.cones, IsFGDualSemigroupIdeal Φ.lattice σ (I σ)) ∧
  (∀ ⦃σ τ⦄, σ ∈ Φ.cones → τ.IsFaceOf σ → I τ = dualSemigroupIdealSpan Φ.lattice τ (I σ))

/-- Characterization of `Fan.IsCompatibleIdealFamily`. -/
@[simp, grind =]
theorem Fan.isCompatibleIdealFamily_iff (Φ : Fan i) (I : PointedCone ℝ V → Set (N →+ ℤ)) :
    Φ.IsCompatibleIdealFamily I ↔
      (∀ σ ∈ Φ.cones, IsFGDualSemigroupIdeal Φ.lattice σ (I σ)) ∧
      (∀ ⦃σ τ⦄, σ ∈ Φ.cones → τ.IsFaceOf σ → I τ = dualSemigroupIdealSpan Φ.lattice τ (I σ)) :=
  Iff.rfl

/-- A subdivision `Φ'` of a finite fan `Φ` is *coherent* if it is realized cone-by-cone as the
ideal subdivision of a compatible ideal family on `Φ`. -/
@[expose]
def Fan.IsCoherentSubdivision (Φ' Φ : Fan i) : Prop :=
  Φ'.IsSubdivision Φ ∧
  ∃ I : PointedCone ℝ V → Set (N →+ ℤ), Φ.IsCompatibleIdealFamily I ∧
    ∀ ⦃σ : PointedCone ℝ V⦄ (hσ : σ ∈ Φ.cones),
      ∃ (s : Finset (N →+ ℤ))
        (hs_sub : (s : Set (N →+ ℤ)) ⊆ dualSemigroup Φ.lattice σ),
        s.Nonempty ∧
        I σ = dualSemigroupIdealSpan Φ.lattice σ (s : Set (N →+ ℤ)) ∧
        {τ ∈ Φ'.cones | τ ≤ σ} =
          (@idealSubdivisionFan _ _ _ _ _ _ Φ.lattice σ (Φ.isToricCone hσ) s
            inferInstance (fun k : s ↦ ⟨k.1, hs_sub k.2⟩)).cones

/-- Definitional unfolding of `Fan.IsCoherentSubdivision`. -/
theorem Fan.isCoherentSubdivision_def (Φ' Φ : Fan i) :
    Φ'.IsCoherentSubdivision Φ =
      (Φ'.IsSubdivision Φ ∧
      ∃ I : PointedCone ℝ V → Set (N →+ ℤ), Φ.IsCompatibleIdealFamily I ∧
        ∀ ⦃σ : PointedCone ℝ V⦄ (hσ : σ ∈ Φ.cones),
          ∃ (s : Finset (N →+ ℤ))
            (hs_sub : (s : Set (N →+ ℤ)) ⊆ dualSemigroup Φ.lattice σ),
            s.Nonempty ∧
            I σ = dualSemigroupIdealSpan Φ.lattice σ (s : Set (N →+ ℤ)) ∧
            {τ ∈ Φ'.cones | τ ≤ σ} =
              (@idealSubdivisionFan _ _ _ _ _ _ Φ.lattice σ (Φ.isToricCone hσ) s
                inferInstance (fun k : s ↦ ⟨k.1, hs_sub k.2⟩)).cones) := rfl

/-- Characterization of `Fan.IsCoherentSubdivision`. -/
@[simp, grind =]
theorem Fan.isCoherentSubdivision_iff (Φ' Φ : Fan i) :
    Φ'.IsCoherentSubdivision Φ ↔
      Φ'.IsSubdivision Φ ∧
      ∃ I : PointedCone ℝ V → Set (N →+ ℤ), Φ.IsCompatibleIdealFamily I ∧
        ∀ ⦃σ : PointedCone ℝ V⦄ (hσ : σ ∈ Φ.cones),
          ∃ (s : Finset (N →+ ℤ))
            (hs_sub : (s : Set (N →+ ℤ)) ⊆ dualSemigroup Φ.lattice σ),
            s.Nonempty ∧
            I σ = dualSemigroupIdealSpan Φ.lattice σ (s : Set (N →+ ℤ)) ∧
            {τ ∈ Φ'.cones | τ ≤ σ} =
              (@idealSubdivisionFan _ _ _ _ _ _ Φ.lattice σ (Φ.isToricCone hσ) s
                inferInstance (fun k : s ↦ ⟨k.1, hs_sub k.2⟩)).cones := Iff.rfl

/-- Every ideal subdivision of a single toric cone `σ` is coherent on `Fan.ofCone hi hσ`. -/
theorem idealSubdivisionFan_isCoherentSubdivision (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) {ι : Type*} [Finite ι] [Nonempty ι]
    (a : ι → dualSemigroup hi σ) :
    (idealSubdivisionFan hi hσ a).IsCoherentSubdivision (Fan.ofCone hi hσ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let s₀ : Finset (N →+ ℤ) := Finset.univ.image (fun k : ι ↦ (a k : N →+ ℤ))
  have hs₀_ne : s₀.Nonempty := Finset.univ_nonempty.image _
  have hs₀_sub : ∀ ⦃τ : PointedCone ℝ V⦄, τ ≤ σ → (s₀ : Set (N →+ ℤ)) ⊆ dualSemigroup hi τ := by
    intro τ hτσ m hm; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hm
    exact dualSemigroup_anti hi hτσ (a k).2
  refine ⟨idealSubdivisionFan_isSubdivision hi hσ a,
    fun τ ↦ dualSemigroupIdealSpan hi τ (s₀ : Set (N →+ ℤ)), ⟨fun τ hτ ↦
      ⟨s₀, hs₀_ne, hs₀_sub ((Fan.mem_ofCone_cones hi hσ).1 hτ).le, rfl⟩,
      fun τ υ _ hυτ ↦ Set.Subset.antisymm (fun _ ⟨m, hms, p, hp, hx⟩ ↦
        ⟨m, subset_dualSemigroupIdealSpan hi τ _ hms, p, hp, hx⟩)
        (fun _ ⟨_, ⟨m, hms, q, hq, hmq⟩, p, hp, hx⟩ ↦
          ⟨m, hms, q + p, add_mem (dualSemigroup_anti hi hυτ.le hq) hp,
            by rw [hx, hmq, add_assoc]⟩)⟩, fun τ hτ ↦ ?_⟩
  have hτσ : τ.IsFaceOf σ := (Fan.mem_ofCone_cones hi hσ).1 hτ
  have _ : Nonempty s₀ := hs₀_ne.to_subtype
  refine ⟨s₀, hs₀_sub hτσ.le, hs₀_ne, rfl, ?_⟩
  let aτ : ι → dualSemigroup hi τ :=
    fun k ↦ ⟨(a k : N →+ ℤ), dualSemigroup_anti hi hτσ.le (a k).2⟩
  have hfan_eq : (@idealSubdivisionFan _ _ _ _ _ _ hi τ (hσ.of_isFaceOf hτσ) s₀
        inferInstance (fun k : s₀ ↦ ⟨k.1, hs₀_sub hτσ.le k.2⟩)) =
      idealSubdivisionFan hi (hσ.of_isFaceOf hτσ) aτ :=
    idealSubdivisionFan_eq_of_span_eq hi (hσ.of_isFaceOf hτσ) (by congr 1; ext m; simp [s₀, aτ])
  have hcone_eq : ∀ k : ι,
      idealSubdivisionCone hi τ aτ k = idealSubdivisionCone hi σ a k ⊓ τ := fun k ↦ by
    ext v; simp only [mem_idealSubdivisionCone_iff, Submodule.mem_inf, aτ]
    exact ⟨fun ⟨hvτ, h⟩ ↦ ⟨⟨hτσ.le hvτ, h⟩, hvτ⟩, fun ⟨⟨_, h⟩, hvτ⟩ ↦ ⟨hvτ, h⟩⟩
  rw [hfan_eq]; ext C; simp only [Set.mem_ofPred_eq, mem_idealSubdivisionFan_cones]
  refine ⟨fun ⟨⟨k, hCk⟩, hCτ⟩ ↦ ⟨k, hcone_eq k ▸ (PointedCone.IsFaceOf.isFaceOf_iff_le hCk
    (hτσ.inf_of_le (idealSubdivisionCone_le hi σ a k))).2 (le_inf hCk.le hCτ)⟩, fun ⟨k, hCk⟩ ↦ ?_⟩
  rw [hcone_eq k] at hCk
  exact ⟨⟨k, hCk.trans (hτσ.inf_of_le (idealSubdivisionCone_le hi σ a k))⟩,
    hCk.le.trans inf_le_right⟩

end CompatibleCoherent

section GeneralStarSubdivision

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma star_decomp_coeff_eq {σ τ₁ τ₂ : PointedCone ℝ V} {w : V}
    (hw : w ∈ σ) (hτ₁ : τ₁.IsFaceOf σ) (hτ₂ : τ₂.IsFaceOf σ) (hw₁ : w ∉ τ₁) (hw₂ : w ∉ τ₂)
    {a₁ a₂ : ℝ} {y₁ y₂ : V} (hy₁ : y₁ ∈ τ₁) (hy₂ : y₂ ∈ τ₂)
    (heq : a₁ • w + y₁ = a₂ • w + y₂) : a₁ = a₂ ∧ y₁ = y₂ := by
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact (hw₁ (hτ₁.mem_of_smul_add_mem hw (hτ₂.le hy₂) (sub_pos.2 hlt)
        (by rw [sub_smul, sub_add_eq_add_sub, ← heq]; simpa using hy₁))).elim
    · rfl
    · exact (hw₂ (hτ₂.mem_of_smul_add_mem hw (hτ₁.le hy₁) (sub_pos.2 hgt)
        (by rw [sub_smul, sub_add_eq_add_sub, heq]; simpa using hy₂))).elim
  exact ⟨ha, by subst ha; exact add_left_cancel heq⟩

private lemma hull_sup_le_of_mem {σ τ : PointedCone ℝ V} {w : V} (hw : w ∈ σ) (hτ : τ ≤ σ) :
    PointedCone.hull ℝ {w} ⊔ τ ≤ σ := sup_le ((Submodule.span_singleton_le_iff_mem w σ).2 hw) hτ

private lemma isFaceOf_hull_sup_right {σ τ : PointedCone ℝ V} {w : V} (hw : w ∈ σ)
    (hτ : τ.IsFaceOf σ) : τ.IsFaceOf (PointedCone.hull ℝ {w} ⊔ τ) := by
  have h := hτ.inf_of_le (hull_sup_le_of_mem hw hτ.le); rwa [inf_eq_right.2 le_sup_right] at h

private lemma hull_sup_isFaceOf_hull_sup {σ τ F : PointedCone ℝ V} {w : V}
    (hw : w ∈ σ) (hτ : τ.IsFaceOf σ) (hF : F.IsFaceOf τ) (hwτ : w ∉ τ) :
    (PointedCone.hull ℝ {w} ⊔ F).IsFaceOf (PointedCone.hull ℝ {w} ⊔ τ) := by
  refine ⟨sup_le_sup_left hF.le _, fun {x y c} hx hy hc hxy ↦ ?_⟩
  obtain ⟨u₁, hu₁, x', hx', rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨u₂, hu₂, y', hy', rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨u₃, hu₃, z, hz, h3⟩ := Submodule.mem_sup.1 hxy
  obtain ⟨a, ha, rfl⟩ := PointedCone.mem_hull_singleton.1 hu₁
  obtain ⟨b, -, rfl⟩ := PointedCone.mem_hull_singleton.1 hu₂
  obtain ⟨d, -, rfl⟩ := PointedCone.mem_hull_singleton.1 hu₃
  obtain ⟨-, hzeq⟩ := star_decomp_coeff_eq hw hτ (hF.trans hτ) hwτ (fun h ↦ hwτ (hF.le h))
    (add_mem (τ.smul_mem hc.le hx') hy') hz
    (by rw [h3, smul_add, add_smul, mul_smul]; abel : (c * a + b) • w + (c • x' + y') = d • w + z)
  exact Submodule.mem_sup.2 ⟨a • w, PointedCone.mem_hull_singleton.2 ⟨a, ha, rfl⟩,
    x', hF.mem_of_smul_add_mem hx' hy' hc (hzeq ▸ hz), rfl⟩

private lemma isFaceOf_hull_sup_cases {σ τ F : PointedCone ℝ V} {w : V}
    (hw : w ∈ σ) (hτ : τ.IsFaceOf σ) (hF : F.IsFaceOf (PointedCone.hull ℝ {w} ⊔ τ)) :
    (w ∉ F ∧ F.IsFaceOf τ) ∨
      (w ∈ F ∧ (F ⊓ τ).IsFaceOf τ ∧ F = PointedCone.hull ℝ {w} ⊔ (F ⊓ τ)) := by
  have hτf := isFaceOf_hull_sup_right hw hτ
  by_cases hwF : w ∈ F
  · refine Or.inr ⟨hwF, (PointedCone.IsFaceOf.isFaceOf_iff_le (hF.inf_left hτf) hτf).2
      inf_le_right, le_antisymm (fun x hx ↦ ?_) (hull_sup_le_of_mem hwF inf_le_left)⟩
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 (hF.le hx)
    exact Submodule.mem_sup.2 ⟨u, hu, y, ⟨hF.mem_of_smul_add_mem (Submodule.mem_sup_right hy)
      (Submodule.mem_sup_left hu) one_pos (by rwa [one_smul, add_comm]), hy⟩, rfl⟩
  · refine Or.inl ⟨hwF, (PointedCone.IsFaceOf.isFaceOf_iff_le hF hτf).2 fun x hx ↦ ?_⟩
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 (hF.le hx)
    obtain ⟨a, ha, rfl⟩ := PointedCone.mem_hull_singleton.1 hu
    exact ha.eq_or_lt.elim (fun h0 ↦ by simpa [← h0] using hy) fun hpos ↦
      (hwF (hF.mem_of_smul_add_mem (Submodule.mem_sup_left (PointedCone.subset_hull rfl))
        (Submodule.mem_sup_right hy) hpos hx)).elim

private lemma exists_isFaceOf_notMem_and_mem_hull_sup (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) {w : V} (hw0 : w ≠ 0) (hw : w ∈ σ)
    {x : V} (hx : x ∈ σ) :
    ∃ τ : PointedCone ℝ V, τ.IsFaceOf σ ∧ w ∉ τ ∧ x ∈ PointedCone.hull ℝ {w} ⊔ τ := by
  classical
  have := hi.finiteDimensional; obtain ⟨H, hH⟩ := hσ.fg.cone_dualFG
  have hmem : ∀ y : V, y ∈ σ ↔ ∀ f ∈ H, 0 ≤ f y := fun y ↦ by rw [← hH]; simp
  let Hpos : Finset (Module.Dual ℝ V) := H.filter fun f ↦ 0 < f w
  have hHpos : Hpos.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    refine hσ.salient w hw hw0 ((hmem (-w)).2 fun f hf ↦ ?_)
    have h0 : f w = 0 := le_antisymm (le_of_not_gt fun hlt ↦ by
      have : f ∈ Hpos := Finset.mem_filter.2 ⟨hf, hlt⟩; simp [hempty] at this)
      ((hmem w).1 hw f hf)
    simp [h0]
  let t₀ : ℝ := Hpos.inf' hHpos fun f ↦ f x / f w
  obtain ⟨f₀, hf₀, hf₀_eq⟩ := Finset.exists_mem_eq_inf' hHpos fun f ↦ f x / f w
  obtain ⟨hf₀H, hf₀w⟩ := Finset.mem_filter.1 hf₀
  have ht₀ : 0 ≤ t₀ := Finset.le_inf' hHpos _ fun f hf ↦
    div_nonneg ((hmem x).1 hx f (Finset.mem_filter.1 hf).1) (Finset.mem_filter.1 hf).2.le
  have hyσ : x - t₀ • w ∈ σ := (hmem _).2 fun f hf ↦
    ((hmem w).1 hw f hf).eq_or_lt.elim (fun h0 ↦ by simp [← h0, (hmem x).1 hx f hf]) fun hpos ↦ by
      have hmul := (le_div_iff₀ hpos).1
        (Finset.inf'_le (s := Hpos) (f := fun g ↦ g x / g w) (Finset.mem_filter.2 ⟨hf, hpos⟩))
      simpa [map_sub, map_smul, smul_eq_mul, sub_nonneg] using hmul
  exact ⟨σ ⊓ PointedCone.ofSubmodule (LinearMap.ker f₀),
    PointedCone.isFaceOf_inf_ker fun z hz ↦ (hmem z).1 hz f₀ hf₀H, fun h ↦ hf₀w.ne' h.2,
    Submodule.mem_sup.2 ⟨t₀ • w, PointedCone.mem_hull_singleton.2 ⟨t₀, ht₀, rfl⟩, x - t₀ • w,
      ⟨hyσ, by simp [t₀, hf₀_eq, div_mul_cancel₀ _ hf₀w.ne']⟩, by simp⟩⟩

private noncomputable def Fan.multiStarSubdivisionRaw (Φ : Fan i) (S : Set N) (hfin : S.Finite)
    (huniq : ∀ σ ∈ Φ.cones, ∀ v ∈ S, ∀ w ∈ S, i v ∈ σ → i w ∈ σ → v = w) : Fan i where
  lattice := Φ.lattice
  cones := {τ | τ ∈ Φ.cones ∧ ∀ v ∈ S, i v ∉ τ} ∪
    {C | ∃ v ∈ S, ∃ σ ∈ Φ.cones, i v ∈ σ ∧ ∃ τ : PointedCone ℝ V,
      τ.IsFaceOf σ ∧ i v ∉ τ ∧ C = PointedCone.hull ℝ {i v} ⊔ τ}
  finite_cones := (Φ.finite_cones.subset (by rintro _ ⟨h, -⟩; exact h)).union <|
    (hfin.biUnion fun v _ ↦ Φ.finite_cones.image fun τ ↦ PointedCone.hull ℝ {i v} ⊔ τ).subset
      (by rintro _ ⟨v, hv, σ, hσ, -, τ, hτ, -, hC⟩
          exact Set.mem_biUnion hv ⟨τ, Φ.mem_of_isFaceOf hσ hτ, hC.symm⟩)
  isToricCone := by
    rintro C (⟨hC, -⟩ | ⟨v, -, σ, hσ, hvσ, τ, hτ, -, rfl⟩)
    · exact Φ.isToricCone hC
    · exact ⟨(isToricCone_hull_singleton i v).rational.sup
        ((Φ.isToricCone hσ).rational.of_isFaceOf hτ),
        (Φ.isToricCone hσ).salient.anti (hull_sup_le_of_mem hvσ hτ.le)⟩
  mem_of_isFaceOf := by
    rintro C F (⟨hC, hvC⟩ | ⟨v, hvS, σ, hσ, hvσ, τ, hτ, hvτ, rfl⟩) hF
    · exact Or.inl ⟨Φ.mem_of_isFaceOf hC hF, fun v hv h ↦ hvC v hv (hF.le h)⟩
    · rcases isFaceOf_hull_sup_cases hvσ hτ hF with ⟨hvF, hFτ⟩ | ⟨-, hFτ, hFeq⟩
      · exact Or.inl ⟨Φ.mem_of_isFaceOf hσ (hFτ.trans hτ), fun w hwS hwF ↦
          hvF (huniq σ hσ v hvS w hwS hvσ (hτ.le (hFτ.le hwF)) ▸ hwF)⟩
      · exact Or.inr ⟨v, hvS, σ, hσ, hvσ, F ⊓ τ, hFτ.trans hτ, fun h ↦ hvτ h.2, hFeq⟩
  inf_isFaceOf_left := by
    have h01 : ∀ {v : N} {τ₁ σ₂ τ₂ : PointedCone ℝ V},
        τ₁ ∈ Φ.cones → i v ∉ τ₁ → σ₂ ∈ Φ.cones → i v ∈ σ₂ → τ₂.IsFaceOf σ₂ →
        τ₁ ⊓ (PointedCone.hull ℝ {i v} ⊔ τ₂) = τ₁ ⊓ τ₂ := fun {v τ₁ σ₂ τ₂} hτ₁ hv₁ hσ₂ hv₂ hτ₂ ↦ by
      refine le_antisymm ?_ (le_inf inf_le_left (inf_le_right.trans le_sup_right))
      rintro x ⟨hx₁, hx₂⟩; obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx₂
      obtain ⟨a, ha, rfl⟩ := PointedCone.mem_hull_singleton.1 hu
      exact ha.eq_or_lt.elim (fun h0 ↦ ⟨hx₁, by simpa [← h0] using hy⟩) fun hpos ↦
        (hv₁ ((Φ.inf_isFaceOf_right hτ₁ hσ₂).mem_of_smul_add_mem hv₂ (hτ₂.le hy) hpos
          ⟨hx₁, add_mem (σ₂.smul_mem hpos.le hv₂) (hτ₂.le hy)⟩).1).elim
    rintro C₁ C₂ (⟨hC₁, hnone₁⟩ | ⟨v₁, hv₁S, σ₁, hσ₁, hvσ₁, τ₁, hτ₁, hvτ₁, rfl⟩)
      (⟨hC₂, hnone₂⟩ | ⟨v₂, hv₂S, σ₂, hσ₂, hvσ₂, τ₂, hτ₂, hvτ₂, rfl⟩)
    · exact Φ.inf_isFaceOf_left hC₁ hC₂
    · rw [h01 hC₁ (hnone₁ v₂ hv₂S) hσ₂ hvσ₂ hτ₂]
      exact Φ.inf_isFaceOf_left hC₁ (Φ.mem_of_isFaceOf hσ₂ hτ₂)
    · rw [inf_comm, h01 hC₂ (hnone₂ v₁ hv₁S) hσ₁ hvσ₁ hτ₁, inf_comm]
      exact (Φ.inf_isFaceOf_left (Φ.mem_of_isFaceOf hσ₁ hτ₁) hC₂).trans
        (isFaceOf_hull_sup_right hvσ₁ hτ₁)
    · have hle₁ := hull_sup_le_of_mem hvσ₁ hτ₁.le; have hle₂ := hull_sup_le_of_mem hvσ₂ hτ₂.le
      have hF₁₂ := Φ.inf_isFaceOf_left (Φ.mem_of_isFaceOf hσ₁ hτ₁) (Φ.mem_of_isFaceOf hσ₂ hτ₂)
      by_cases hveq : v₁ = v₂
      · subst hveq
        have hinter : (PointedCone.hull ℝ {i v₁} ⊔ τ₁) ⊓ (PointedCone.hull ℝ {i v₁} ⊔ τ₂) =
            PointedCone.hull ℝ {i v₁} ⊔ (τ₁ ⊓ τ₂) :=
          le_antisymm (fun x ⟨hx₁, hx₂⟩ ↦ by
            obtain ⟨u₁, hu₁, y₁, hy₁, h₁⟩ := Submodule.mem_sup.1 hx₁
            obtain ⟨u₂, hu₂, y₂, hy₂, h₂⟩ := Submodule.mem_sup.1 hx₂
            obtain ⟨a₁, ha₁, rfl⟩ := PointedCone.mem_hull_singleton.1 hu₁
            obtain ⟨a₂, ha₂, rfl⟩ := PointedCone.mem_hull_singleton.1 hu₂
            have hy₁₀ : y₁ ∈ τ₁ ⊓ (σ₁ ⊓ σ₂) := ⟨hy₁,
              (Φ.inf_isFaceOf_left hσ₁ hσ₂).mem_of_smul_add_mem (hτ₁.le hy₁)
                (σ₁.smul_mem ha₁ hvσ₁) one_pos (by rw [one_smul, add_comm, h₁]; exact ⟨hle₁ hx₁,
                  hle₂ hx₂⟩)⟩
            have hy₂₀ : y₂ ∈ τ₂ ⊓ (σ₁ ⊓ σ₂) := ⟨hy₂,
              (Φ.inf_isFaceOf_right hσ₁ hσ₂).mem_of_smul_add_mem (hτ₂.le hy₂)
                (σ₂.smul_mem ha₂ hvσ₂) one_pos (by rw [one_smul, add_comm, h₂]; exact ⟨hle₁ hx₁,
                  hle₂ hx₂⟩)⟩
            obtain ⟨rfl, rfl⟩ := star_decomp_coeff_eq (σ := σ₁ ⊓ σ₂) ⟨hvσ₁, hvσ₂⟩
              (Φ.inf_isFaceOf_right (Φ.mem_of_isFaceOf hσ₁ hτ₁) (Φ.inf_mem hσ₁ hσ₂))
              (Φ.inf_isFaceOf_right (Φ.mem_of_isFaceOf hσ₂ hτ₂) (Φ.inf_mem hσ₁ hσ₂))
              (fun h ↦ hvτ₁ h.1) (fun h ↦ hvτ₂ h.1) hy₁₀ hy₂₀ (h₁.trans h₂.symm)
            exact h₁ ▸ Submodule.mem_sup.2 ⟨a₁ • i v₁,
              PointedCone.mem_hull_singleton.2 ⟨a₁, ha₁, rfl⟩, y₁, ⟨hy₁, hy₂⟩, rfl⟩)
            (le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _))
        exact hinter ▸ hull_sup_isFaceOf_hull_sup hvσ₁ hτ₁ hF₁₂ hvτ₁
      · have hinter : (PointedCone.hull ℝ {i v₁} ⊔ τ₁) ⊓ (PointedCone.hull ℝ {i v₂} ⊔ τ₂) =
            τ₁ ⊓ τ₂ := le_antisymm (fun x ⟨hx₁, hx₂⟩ ↦ by
          obtain ⟨u₁, hu₁, y₁, hy₁, h₁⟩ := Submodule.mem_sup.1 hx₁
          obtain ⟨u₂, hu₂, y₂, hy₂, h₂⟩ := Submodule.mem_sup.1 hx₂
          obtain ⟨a₁, ha₁, rfl⟩ := PointedCone.mem_hull_singleton.1 hu₁
          obtain ⟨a₂, ha₂, rfl⟩ := PointedCone.mem_hull_singleton.1 hu₂
          have ha₁0 : a₁ = 0 := ha₁.eq_or_lt.elim Eq.symm fun hp ↦ (hveq (huniq σ₂ hσ₂ v₁ hv₁S
            v₂ hv₂S ((Φ.inf_isFaceOf_left hσ₁ hσ₂).mem_of_smul_add_mem hvσ₁ (hτ₁.le hy₁) hp
              ⟨h₁.symm ▸ hle₁ hx₁, h₁.symm ▸ hle₂ hx₂⟩).2 hvσ₂)).elim
          have ha₂0 : a₂ = 0 := ha₂.eq_or_lt.elim Eq.symm fun hp ↦ (hveq (huniq σ₁ hσ₁ v₁ hv₁S
            v₂ hv₂S hvσ₁ ((Φ.inf_isFaceOf_right hσ₁ hσ₂).mem_of_smul_add_mem hvσ₂ (hτ₂.le hy₂) hp
              ⟨h₂.symm ▸ hle₁ hx₁, h₂.symm ▸ hle₂ hx₂⟩).1)).elim
          subst ha₁0 ha₂0; simp only [zero_smul, zero_add] at h₁ h₂
          exact ⟨h₁ ▸ hy₁, h₂ ▸ hy₂⟩)
          (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right))
        exact hinter ▸ hF₁₂.trans (isFaceOf_hull_sup_right hvσ₁ hτ₁)

private lemma Fan.mem_multiStarSubdivisionRaw_cones (Φ : Fan i) (S : Set N) (hfin : S.Finite)
    (huniq : ∀ σ ∈ Φ.cones, ∀ v ∈ S, ∀ w ∈ S, i v ∈ σ → i w ∈ σ → v = w) {C : PointedCone ℝ V} :
    C ∈ (Φ.multiStarSubdivisionRaw S hfin huniq).cones ↔ (C ∈ Φ.cones ∧ ∀ v ∈ S, i v ∉ C) ∨
      ∃ v ∈ S, ∃ σ ∈ Φ.cones, i v ∈ σ ∧ ∃ τ : PointedCone ℝ V,
        τ.IsFaceOf σ ∧ i v ∉ τ ∧ C = PointedCone.hull ℝ {i v} ⊔ τ := Iff.rfl

private lemma Fan.multiStarSubdivisionRaw_isSubdivision (Φ : Fan i) (S : Set N) (hfin : S.Finite)
    (huniq : ∀ σ ∈ Φ.cones, ∀ v ∈ S, ∀ w ∈ S, i v ∈ σ → i w ∈ σ → v = w) (hne : ∀ v ∈ S, v ≠ 0) :
    (Φ.multiStarSubdivisionRaw S hfin huniq).IsSubdivision Φ where
  exists_cone_le C hC := by
    rcases hC with ⟨hCΦ, -⟩ | ⟨_, -, σ, hσ, hvσ, τ, hτ, -, rfl⟩
    · exact ⟨C, hCΦ, le_rfl⟩
    · exact ⟨σ, hσ, hull_sup_le_of_mem hvσ hτ.le⟩
  support_eq := Set.Subset.antisymm
    (fun x hx ↦ by
      obtain ⟨C, hC, hxC⟩ := (Φ.multiStarSubdivisionRaw S hfin huniq).mem_support.1 hx
      rcases hC with ⟨hCΦ, -⟩ | ⟨_, -, σ, hσ, hvσ, τ, hτ, -, rfl⟩
      · exact Φ.subset_support hCΦ hxC
      · exact Φ.subset_support hσ (hull_sup_le_of_mem hvσ hτ.le hxC))
    (fun x hx ↦ by
      obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hx
      by_cases hex : ∃ v ∈ S, i v ∈ σ
      · obtain ⟨v, hvS, hvσ⟩ := hex
        obtain ⟨τ, hτ, hvτ, hxτ⟩ := exists_isFaceOf_notMem_and_mem_hull_sup Φ.lattice
          (Φ.isToricCone hσ) (by simpa using Φ.lattice.injective.ne (hne v hvS)) hvσ hxσ
        exact (Φ.multiStarSubdivisionRaw S hfin huniq).subset_support
          (Or.inr ⟨v, hvS, σ, hσ, hvσ, τ, hτ, hvτ, rfl⟩) hxτ
      · push Not at hex
        exact (Φ.multiStarSubdivisionRaw S hfin huniq).subset_support (Or.inl ⟨hσ, hex⟩) hxσ)

/-- **General single-vector star subdivision** of an arbitrary finite fan `Φ` at `v : N`. -/
noncomputable def Fan.starSubdivisionAt (Φ : Fan i) (v : N) : Fan i :=
  Φ.multiStarSubdivisionRaw {v} (Set.finite_singleton v) (by simp)

/-- Cones of `Φ.starSubdivisionAt v`. -/
@[simp, grind =]
theorem Fan.mem_starSubdivisionAt_cones (Φ : Fan i) (v : N) {C : PointedCone ℝ V} :
    C ∈ (Φ.starSubdivisionAt v).cones ↔ (C ∈ Φ.cones ∧ i v ∉ C) ∨
      ∃ σ ∈ Φ.cones, i v ∈ σ ∧ ∃ τ : PointedCone ℝ V,
        τ.IsFaceOf σ ∧ i v ∉ τ ∧ C = PointedCone.hull ℝ {i v} ⊔ τ := by
  rw [Fan.starSubdivisionAt, Fan.mem_multiStarSubdivisionRaw_cones]; simp

/-- Every cone of `Φ` not containing `i v` is fixed by `Φ.starSubdivisionAt v`. -/
theorem Fan.mem_starSubdivisionAt_cones_of_notMem (Φ : Fan i) (v : N) {C : PointedCone ℝ V}
    (hC : C ∈ Φ.cones) (hvC : i v ∉ C) : C ∈ (Φ.starSubdivisionAt v).cones :=
  (Φ.mem_starSubdivisionAt_cones v).2 (Or.inl ⟨hC, hvC⟩)

/-- `Φ.starSubdivisionAt v` is a subdivision of `Φ` whenever `v ≠ 0`. -/
theorem Fan.starSubdivisionAt_isSubdivision (Φ : Fan i) {v : N} (hv : v ≠ 0) :
    (Φ.starSubdivisionAt v).IsSubdivision Φ :=
  Φ.multiStarSubdivisionRaw_isSubdivision {v} _ _ (by simpa using hv)

/-- `Φ.starSubdivisionAt v` has the same support as `Φ` whenever `v ≠ 0`. -/
@[simp]
theorem Fan.support_starSubdivisionAt (Φ : Fan i) {v : N} (hv : v ≠ 0) :
    (Φ.starSubdivisionAt v).support = Φ.support := (Φ.starSubdivisionAt_isSubdivision hv).support_eq

/-- Single-vector star subdivision of the fan of faces of a single toric cone `σ`. -/
noncomputable def starSubdivisionAtCone (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (v : N) : Fan i := (Fan.ofCone hi hσ).starSubdivisionAt v

/-- `starSubdivisionAtCone hi hσ v` subdivides `Fan.ofCone hi hσ` whenever `v ≠ 0`. -/
theorem starSubdivisionAtCone_isSubdivision (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {v : N} (hv : v ≠ 0) :
    (starSubdivisionAtCone hi hσ v).IsSubdivision (Fan.ofCone hi hσ) :=
  (Fan.ofCone hi hσ).starSubdivisionAt_isSubdivision hv

private lemma Fan.multiStarSubdivisionRaw_insert (Φ : Fan i) {v : N} {S : Set N}
    (hfin : (insert v S).Finite)
    (huniq : ∀ σ ∈ Φ.cones, ∀ a ∈ insert v S, ∀ b ∈ insert v S, i a ∈ σ → i b ∈ σ → a = b) :
    Φ.multiStarSubdivisionRaw (insert v S) hfin huniq =
      (Φ.multiStarSubdivisionRaw S (hfin.subset (Set.subset_insert v S))
        (fun σ hσ a ha b hb ↦ huniq σ hσ a (Or.inr ha) b (Or.inr hb))).starSubdivisionAt v := by
  apply Fan.ext; ext C
  rw [Fan.mem_starSubdivisionAt_cones, Fan.mem_multiStarSubdivisionRaw_cones,
    Fan.mem_multiStarSubdivisionRaw_cones]
  refine ⟨?_, ?_⟩
  · rintro (⟨hC, hnone⟩ | ⟨w, rfl | hwS, σ, hσ, hwσ, τ, hτ, hwτ, rfl⟩)
    · exact Or.inl ⟨Or.inl ⟨hC, fun w hw ↦ hnone w (Or.inr hw)⟩, hnone v (Or.inl rfl)⟩
    · by_cases hvS : w ∈ S
      · exact Or.inr ⟨PointedCone.hull ℝ {i w} ⊔ τ, (Fan.mem_multiStarSubdivisionRaw_cones _ _ _
          _).2 (Or.inr ⟨w, hvS, σ, hσ, hwσ, τ, hτ, hwτ, rfl⟩),
          Submodule.mem_sup_left (PointedCone.subset_hull rfl), τ, isFaceOf_hull_sup_right hwσ hτ,
          hwτ, rfl⟩
      · exact Or.inr ⟨σ, (Fan.mem_multiStarSubdivisionRaw_cones _ _ _ _).2 (Or.inl ⟨hσ,
          fun u hu huσ ↦ hvS (huniq σ hσ w (Or.inl rfl) u (Or.inr hu) hwσ huσ ▸ hu)⟩),
          hwσ, τ, hτ, hwτ, rfl⟩
    · by_cases hvw : v = w
      · subst hvw; exact Or.inr ⟨PointedCone.hull ℝ {i v} ⊔ τ,
          (Fan.mem_multiStarSubdivisionRaw_cones _ _ _ _).2
            (Or.inr ⟨v, hwS, σ, hσ, hwσ, τ, hτ, hwτ, rfl⟩),
          Submodule.mem_sup_left (PointedCone.subset_hull rfl), τ, isFaceOf_hull_sup_right hwσ hτ,
          hwτ, rfl⟩
      · exact Or.inl ⟨Or.inr ⟨w, hwS, σ, hσ, hwσ, τ, hτ, hwτ, rfl⟩, fun hvC ↦ hvw <|
          huniq σ hσ v (Or.inl rfl) w (Or.inr hwS) (hull_sup_le_of_mem hwσ hτ.le hvC) hwσ⟩
  · rintro (⟨⟨hC, hnone⟩ | ⟨w, hwS, σ, hσ, hwσ, τ, hτ, hwτ, rfl⟩, hvC⟩ | ⟨D, hDmem, hvD, F, hFD,
        hvF, rfl⟩)
    · exact Or.inl ⟨hC, fun w hw ↦ hw.elim (fun h ↦ h ▸ hvC) (hnone w)⟩
    · exact Or.inr ⟨w, Or.inr hwS, σ, hσ, hwσ, τ, hτ, hwτ, rfl⟩
    · rcases (Fan.mem_multiStarSubdivisionRaw_cones _ _ _ _).1 hDmem with
        ⟨hD, _⟩ | ⟨w, hwS, σ, hσ, hwσ, τ, hτ, hwτ, rfl⟩
      · exact Or.inr ⟨v, Or.inl rfl, D, hD, hvD, F, hFD, hvF, rfl⟩
      · obtain rfl : v = w :=
          huniq σ hσ v (Or.inl rfl) w (Or.inr hwS) (hull_sup_le_of_mem hwσ hτ.le hvD) hwσ
        rcases isFaceOf_hull_sup_cases hwσ hτ hFD with ⟨-, hFτ⟩ | ⟨hvF', -⟩
        · exact Or.inr ⟨v, Or.inl rfl, σ, hσ, hwσ, F, hFτ.trans hτ, hvF, rfl⟩
        · exact (hvF hvF').elim

/-- If no cone of `Φ` contains both `i v` and `i w`, star subdivisions at `v` and `w` commute. -/
theorem Fan.starSubdivisionAt_comm (Φ : Fan i) {v w : N}
    (hdisj : ∀ σ ∈ Φ.cones, i v ∈ σ → i w ∉ σ) :
    (Φ.starSubdivisionAt v).starSubdivisionAt w = (Φ.starSubdivisionAt w).starSubdivisionAt v := by
  have huniq : ∀ σ ∈ Φ.cones, ∀ a ∈ ({v, w} : Set N), ∀ b ∈ ({v, w} : Set N),
      i a ∈ σ → i b ∈ σ → a = b := by
    rintro σ hσ a (rfl | rfl) b (rfl | rfl) ha hb
    · rfl
    · exact (hdisj σ hσ ha hb).elim
    · exact (hdisj σ hσ hb ha).elim
    · rfl
  have huniq' : ∀ σ ∈ Φ.cones, ∀ a ∈ ({w, v} : Set N), ∀ b ∈ ({w, v} : Set N),
      i a ∈ σ → i b ∈ σ → a = b := fun σ hσ a ha b hb ↦
    huniq σ hσ a (Set.pair_comm w v ▸ ha) b (Set.pair_comm w v ▸ hb)
  refine (Φ.multiStarSubdivisionRaw_insert (Set.toFinite {w, v}) huniq').symm.trans
    (Eq.trans ?_ (Φ.multiStarSubdivisionRaw_insert (Set.toFinite {v, w}) huniq))
  apply Fan.ext; ext C
  rw [Fan.mem_multiStarSubdivisionRaw_cones, Fan.mem_multiStarSubdivisionRaw_cones]
  simp only [Set.pair_comm w v]

/-- An admissible *star center* for a finite fan `Φ`: a finite set `S ⊆ N` of primitive vectors
in `Φ.support` such that no cone of `Φ` contains two distinct elements of `S`. -/
def Fan.IsStarCenter (Φ : Fan i) (S : Set N) : Prop :=
  S.Finite ∧ (∀ v ∈ S, IsPrimitive v ∧ i v ∈ Φ.support) ∧
    ∀ σ ∈ Φ.cones, ∀ v ∈ S, ∀ w ∈ S, i v ∈ σ → i w ∈ σ → v = w

/-- Characterization of `Fan.IsStarCenter`. -/
@[simp, grind =]
theorem Fan.isStarCenter_iff (Φ : Fan i) (S : Set N) :
    Φ.IsStarCenter S ↔ S.Finite ∧ (∀ v ∈ S, IsPrimitive v ∧ i v ∈ Φ.support) ∧
      ∀ σ ∈ Φ.cones, ∀ v ∈ S, ∀ w ∈ S, i v ∈ σ → i w ∈ σ → v = w := Iff.rfl

/-- **Multi-center star subdivision** of `Φ` at an admissible star center `S`. -/
noncomputable def Fan.multiStarSubdivision (Φ : Fan i) (S : Set N) (hS : Φ.IsStarCenter S) :
    Fan i := Φ.multiStarSubdivisionRaw S hS.1 hS.2.2

/-- Cones of `Φ.multiStarSubdivision S hS`. -/
@[simp, grind =]
theorem Fan.mem_multiStarSubdivision_cones (Φ : Fan i) (S : Set N) (hS : Φ.IsStarCenter S)
    {C : PointedCone ℝ V} : C ∈ (Φ.multiStarSubdivision S hS).cones ↔
      (C ∈ Φ.cones ∧ ∀ v ∈ S, i v ∉ C) ∨ ∃ v ∈ S, ∃ σ ∈ Φ.cones, i v ∈ σ ∧
        ∃ τ : PointedCone ℝ V, τ.IsFaceOf σ ∧ i v ∉ τ ∧ C = PointedCone.hull ℝ {i v} ⊔ τ := Iff.rfl

/-- Every cone of `Φ` disjoint from `i '' S` is fixed by `Φ.multiStarSubdivision S hS`. -/
theorem Fan.mem_multiStarSubdivision_cones_of_disjoint (Φ : Fan i) (S : Set N)
    (hS : Φ.IsStarCenter S) {C : PointedCone ℝ V} (hC : C ∈ Φ.cones)
    (hdisj : ∀ v ∈ S, i v ∉ C) : C ∈ (Φ.multiStarSubdivision S hS).cones := Or.inl ⟨hC, hdisj⟩

/-- `Φ.multiStarSubdivision S hS` is a subdivision of `Φ`. -/
theorem Fan.multiStarSubdivision_isSubdivision (Φ : Fan i) (S : Set N) (hS : Φ.IsStarCenter S) :
    (Φ.multiStarSubdivision S hS).IsSubdivision Φ :=
  Φ.multiStarSubdivisionRaw_isSubdivision S hS.1 hS.2.2 fun _ hv ↦ (hS.2.1 _ hv).1.ne_zero

/-- `Φ.multiStarSubdivision S hS` has the same support as `Φ`. -/
@[simp]
theorem Fan.support_multiStarSubdivision (Φ : Fan i) (S : Set N) (hS : Φ.IsStarCenter S) :
    (Φ.multiStarSubdivision S hS).support = Φ.support :=
  (Φ.multiStarSubdivision_isSubdivision S hS).support_eq

/-- **Order independence of multi-center star subdivision**: sequentially star-subdividing `Φ`
along any list `l` spanning a star center `S` produces `Φ.multiStarSubdivision S hS`. -/
theorem Fan.multiStarSubdivision_eq_foldl (Φ : Fan i) {l : List N} {S : Set N}
    (hl : {x | x ∈ l} = S) (hS : Φ.IsStarCenter S) :
    l.foldl Fan.starSubdivisionAt Φ = Φ.multiStarSubdivision S hS := by
  induction l using List.reverseRecOn generalizing S with
  | nil =>
    have hSe : S = ∅ := by rw [← hl]; ext x; simp
    subst hSe; apply Fan.ext; ext C; simp [Fan.mem_multiStarSubdivision_cones]
  | append_singleton l v ih =>
    have hS_eq : insert v {x | x ∈ l} = S := by rw [← hl]; ext x; simp [or_comm]
    subst hS_eq
    have hlS : Φ.IsStarCenter {x | x ∈ l} := ⟨hS.1.subset (Set.subset_insert v _),
      fun u hu ↦ hS.2.1 u (Or.inr hu),
      fun σ hσ a ha b hb ↦ hS.2.2 σ hσ a (Or.inr ha) b (Or.inr hb)⟩
    rw [List.foldl_concat, ih rfl hlS]; exact (Φ.multiStarSubdivisionRaw_insert hS.1 hS.2.2).symm

/-- The *canonical star ideal* `I(σ, v, a) = {m ∈ S_σ | a ≤ m(v)}` associated with a pointed cone
`σ`, a lattice vector `v : N`, and a natural threshold `a : ℕ`. -/
def canonicalStarIdeal (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) (v : N) (a : ℕ) :
    Set (N →+ ℤ) := {m : N →+ ℤ | m ∈ dualSemigroup hi σ ∧ (a : ℤ) ≤ m v}

/-- Membership criterion for `canonicalStarIdeal hi σ v a`. -/
@[simp, grind =]
theorem mem_canonicalStarIdeal_iff (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) (v : N)
    (a : ℕ) {m : N →+ ℤ} :
    m ∈ canonicalStarIdeal hi σ v a ↔ m ∈ dualSemigroup hi σ ∧ (a : ℤ) ≤ m v := Iff.rfl

private lemma nonneg_apply_of_mem_dualSemigroup (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    {v : N} (hv : i v ∈ σ) {m : N →+ ℤ} (hm : m ∈ dualSemigroup hi σ) : (0 : ℤ) ≤ m v := by
  have h := (mem_dualSemigroup hi m).1 hm hv; rw [hi.realCharacter_apply] at h; exact_mod_cast h

/-- `canonicalStarIdeal hi σ v a` is an additive monoid ideal of `dualSemigroup hi σ` whenever
`i v ∈ σ`. -/
theorem isDualSemigroupIdeal_canonicalStarIdeal (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    {v : N} (hv : i v ∈ σ) (a : ℕ) :
    IsDualSemigroupIdeal hi σ (canonicalStarIdeal hi σ v a) :=
  ⟨fun _ hm ↦ hm.1, fun _ hm p hp ↦ ⟨add_mem hm.1 hp, by
    rw [AddMonoidHom.add_apply]; linarith [hm.2, nonneg_apply_of_mem_dualSemigroup hi hv hp]⟩⟩

/-- For a toric cone `σ` and nonzero `v : N` with `i v ∈ σ`, `canonicalStarIdeal hi σ v a` is
nonempty for every `a : ℕ`. -/
theorem canonicalStarIdeal_nonempty (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {v : N} (hv0 : v ≠ 0) (hv : i v ∈ σ) (a : ℕ) :
    (canonicalStarIdeal hi σ v a).Nonempty := by
  obtain ⟨m₀, hm₀, hker⟩ :=
    hσ.rational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.salient.bot_isFaceOf
  have hm₀v_ne : m₀ v ≠ 0 := fun h0 ↦ hv0 (hi.injective (by
    have hmem : i v ∈ σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m₀)) :=
      ⟨hv, by simp [hi.realCharacter_apply, h0]⟩
    rw [hker, Submodule.mem_bot] at hmem; simpa using hmem))
  have hm₀v_pos : (1 : ℤ) ≤ m₀ v := by have := nonneg_apply_of_mem_dualSemigroup hi hv hm₀; omega
  exact ⟨a • m₀, nsmul_mem hm₀ a, by rw [AddMonoidHom.nsmul_apply, nsmul_eq_mul]; nlinarith⟩

/-- **Face-localization formula for canonical star ideals**: for any face `τ` of a toric cone `σ`
and `v : N` with `i v ∈ σ`, translating `canonicalStarIdeal hi σ v a` by `dualSemigroup hi τ`
recovers `canonicalStarIdeal hi τ v a` when `i v ∈ τ`, and `dualSemigroup hi τ` when `i v ∉ τ`. -/
theorem canonicalStarIdeal_add_face (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) {v : N} (hv : i v ∈ σ) (a : ℕ) :
    (i v ∈ τ →
      dualSemigroupIdealSpan hi τ (canonicalStarIdeal hi σ v a) = canonicalStarIdeal hi τ v a) ∧
    (i v ∉ τ →
      dualSemigroupIdealSpan hi τ (canonicalStarIdeal hi σ v a) =
        (dualSemigroup hi τ : Set (N →+ ℤ))) := by
  obtain ⟨m₀, hm₀, hker⟩ := hσ.rational.exists_mem_dualSemigroup_inf_ker_eq hi hτ
  have hneg : -m₀ ∈ dualSemigroup hi τ := hker ▸ neg_mem_dualSemigroup_inf_ker hi σ m₀
  refine ⟨fun hvτ ↦ Set.Subset.antisymm ?_ ?_, fun hvτ ↦ Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨m, ⟨hmσ, hmv⟩, p, hpτ, rfl⟩
    exact ⟨add_mem (dualSemigroup_anti hi hτ.le hmσ) hpτ, by
      rw [AddMonoidHom.add_apply]; linarith [nonneg_apply_of_mem_dualSemigroup hi hvτ hpτ]⟩
  · intro u ⟨huτ, huv⟩
    obtain ⟨n, hn⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ.fg hm₀ (hker.symm ▸ huτ)
    have hm₀v : m₀ v = 0 := by
      have h0 : hi.realCharacter m₀ (i v) = 0 := (hker.symm ▸ hvτ).2
      rwa [hi.realCharacter_apply, Int.cast_eq_zero] at h0
    exact ⟨u + n • m₀, ⟨hn, by simp [hm₀v, huv]⟩, n • (-m₀), nsmul_mem hneg n,
      by rw [smul_neg, add_neg_cancel_right]⟩
  · rintro _ ⟨m, ⟨hmσ, -⟩, p, hpτ, rfl⟩; exact add_mem (dualSemigroup_anti hi hτ.le hmσ) hpτ
  · intro u huτ
    obtain ⟨n, hn⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ.fg hm₀ (hker.symm ▸ huτ)
    have hm₀v_ne : m₀ v ≠ 0 := fun h0 ↦ hvτ (hker ▸ ⟨hv, by simp [hi.realCharacter_apply, h0]⟩)
    have hm₀v_pos : (1 : ℤ) ≤ m₀ v := by have := nonneg_apply_of_mem_dualSemigroup hi hv hm₀; omega
    have hun_nonneg := nonneg_apply_of_mem_dualSemigroup hi hv hn
    exact ⟨u + (n + a) • m₀, ⟨by rw [add_nsmul, ← add_assoc]; exact add_mem hn (nsmul_mem hm₀ a),
      by rw [add_nsmul, ← add_assoc, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
        nsmul_eq_mul]; nlinarith⟩, (n + a) • (-m₀), nsmul_mem hneg (n + a),
      by rw [smul_neg, add_neg_cancel_right]⟩

/-- Lattice-equivalence invariance of `canonicalStarIdeal`. -/
theorem canonicalStarIdeal_map_equiv {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V']
    [Module ℝ V'] {i' : N' →+ V'} (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N ≃+ N') (e : V ≃ₗ[ℝ] V') (hfe : ∀ n, e (i n) = i' (f n))
    {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'} (hστ : σ.map (e : V →ₗ[ℝ] V') = τ)
    {v : N} {v' : N'} (hv : f v = v') (a : ℕ) :
    (fun m' : N' →+ ℤ ↦ m'.comp f.toAddMonoidHom) '' canonicalStarIdeal hi' τ v' a =
      canonicalStarIdeal hi σ v a := by
  let eqv := dualSemigroupEquiv hi hi' f e hfe hστ
  ext m; simp only [Set.mem_image, mem_canonicalStarIdeal_iff]
  refine ⟨fun ⟨m', ⟨hm'τ, hm'v⟩, hm⟩ ↦ ?_, fun ⟨hmσ, hmv⟩ ↦
    ⟨(eqv.symm ⟨m, hmσ⟩ : N' →+ ℤ), ⟨(eqv.symm ⟨m, hmσ⟩).2,
      by rw [dualSemigroupEquiv_symm_apply]; simpa [← hv] using hmv⟩, by
        ext n; rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          dualSemigroupEquiv_symm_apply, AddEquiv.symm_apply_apply]⟩⟩
  subst hm
  have hmem : (eqv ⟨m', hm'τ⟩ : N →+ ℤ) = m'.comp f.toAddMonoidHom := by
    ext n; exact dualSemigroupEquiv_apply hi hi' f e hfe hστ ⟨m', hm'τ⟩ n
  exact ⟨hmem ▸ (eqv ⟨m', hm'τ⟩).2, by simpa [hv] using hm'v⟩

/-- Fan-level canonical star ideal family assigning `canonicalStarIdeal Φ.lattice σ v a` when
`i v ∈ σ` and `dualSemigroup Φ.lattice σ` otherwise. -/
noncomputable def Fan.canonicalStarIdealFamily (Φ : Fan i) (v : N) (a : ℕ)
    (σ : PointedCone ℝ V) : Set (N →+ ℤ) := by
  classical
  exact if i v ∈ σ then canonicalStarIdeal Φ.lattice σ v a
    else (dualSemigroup Φ.lattice σ : Set (N →+ ℤ))

/-- Value of `Φ.canonicalStarIdealFamily v a` on a cone containing `i v`. -/
@[simp]
theorem Fan.canonicalStarIdealFamily_of_mem (Φ : Fan i) {v : N} (a : ℕ) {σ : PointedCone ℝ V}
    (hv : i v ∈ σ) :
    Φ.canonicalStarIdealFamily v a σ = canonicalStarIdeal Φ.lattice σ v a := by
  classical simp [Fan.canonicalStarIdealFamily, hv]

/-- Value of `Φ.canonicalStarIdealFamily v a` on a cone not containing `i v`. -/
@[simp]
theorem Fan.canonicalStarIdealFamily_of_notMem (Φ : Fan i) {v : N} (a : ℕ) {σ : PointedCone ℝ V}
    (hv : i v ∉ σ) :
    Φ.canonicalStarIdealFamily v a σ = (dualSemigroup Φ.lattice σ : Set (N →+ ℤ)) := by
  classical simp [Fan.canonicalStarIdealFamily, hv]

/-- For any nonzero lattice vector `v` and threshold `a : ℕ`, `Φ.canonicalStarIdealFamily v a` is
a compatible ideal family on `Φ`. -/
theorem Fan.isCompatibleIdealFamily_canonicalStarIdealFamily (Φ : Fan i) {v : N} (hv0 : v ≠ 0)
    (a : ℕ) : Φ.IsCompatibleIdealFamily (Φ.canonicalStarIdealFamily v a) := by
  refine ⟨fun σ hσ ↦ ?_, fun σ τ hσ hτ ↦ ?_⟩
  · by_cases hvσ : i v ∈ σ
    · rw [Φ.canonicalStarIdealFamily_of_mem a hvσ]
      exact (isDualSemigroupIdeal_canonicalStarIdeal Φ.lattice hvσ a).isFGDualSemigroupIdeal
        Φ.lattice (Φ.isToricCone hσ).rational
        (canonicalStarIdeal_nonempty Φ.lattice (Φ.isToricCone hσ) hv0 hvσ a)
    · rw [Φ.canonicalStarIdealFamily_of_notMem a hvσ]
      exact ⟨{0}, Finset.singleton_nonempty 0, by simp, by ext m; simp⟩
  · by_cases hvσ : i v ∈ σ
    · rw [Φ.canonicalStarIdealFamily_of_mem a hvσ]
      by_cases hvτ : i v ∈ τ
      · rw [Φ.canonicalStarIdealFamily_of_mem a hvτ]
        exact ((canonicalStarIdeal_add_face Φ.lattice (Φ.isToricCone hσ) hτ hvσ a).1 hvτ).symm
      · rw [Φ.canonicalStarIdealFamily_of_notMem a hvτ]
        exact ((canonicalStarIdeal_add_face Φ.lattice (Φ.isToricCone hσ) hτ hvσ a).2 hvτ).symm
    · have hvτ : i v ∉ τ := fun h ↦ hvσ (hτ.le h)
      rw [Φ.canonicalStarIdealFamily_of_notMem a hvσ, Φ.canonicalStarIdealFamily_of_notMem a hvτ]
      ext m; simp only [SetLike.mem_coe, mem_dualSemigroupIdealSpan_iff]
      exact ⟨fun hm ↦ ⟨0, zero_mem _, m, hm, (zero_add m).symm⟩,
        fun ⟨x, hx, p, hp, hm⟩ ↦ hm ▸ add_mem (dualSemigroup_anti Φ.lattice hτ.le hx) hp⟩

end GeneralStarSubdivision

section ConcreteWitnesses

private lemma realCharacter_fin2Char (a b : ℤ) (x : Fin 2 → ℝ) :
    (isIntegralLattice_intCast 2).realCharacter (fin2Char a b) x = a * x 0 + b * x 1 := by
  let φ : Module.Dual ℝ (Fin 2 → ℝ) :=
    (a : ℝ) • LinearMap.proj (R := ℝ) (0 : Fin 2) + (b : ℝ) • LinearMap.proj (R := ℝ) (1 : Fin 2)
  rw [← (isIntegralLattice_intCast 2).eq_realCharacter (φ := φ) fun n ↦ by simp [φ]]; simp [φ]

private lemma ofCone_starSubdivisionAt_cones_two {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {v : N} (f₁ f₂ : Module.Dual ℝ V)
    (hmem : ∀ x : V, x ∈ σ ↔ 0 ≤ f₁ x ∧ 0 ≤ f₂ x) (hw₁ : 0 < f₁ (i v)) (hw₂ : 0 < f₂ (i v)) :
    ((Fan.ofCone hi hσ).starSubdivisionAt v).cones =
      {F | F.IsFaceOf (PointedCone.hull ℝ {i v} ⊔
            (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker f₁))) ∨
        F.IsFaceOf (PointedCone.hull ℝ {i v} ⊔
            (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker f₂)))} := by
  let τ₁ := σ ⊓ PointedCone.ofSubmodule (LinearMap.ker f₁)
  let τ₂ := σ ⊓ PointedCone.ofSubmodule (LinearMap.ker f₂)
  have hv : i v ∈ σ := (hmem _).2 ⟨hw₁.le, hw₂.le⟩
  have hτ₁ : τ₁.IsFaceOf σ := PointedCone.isFaceOf_inf_ker fun x hx ↦ ((hmem x).1 hx).1
  have hτ₂ : τ₂.IsFaceOf σ := PointedCone.isFaceOf_inf_ker fun x hx ↦ ((hmem x).1 hx).2
  have hv₁ : i v ∉ τ₁ := fun h ↦ hw₁.ne' h.2; have hv₂ : i v ∉ τ₂ := fun h ↦ hw₂.ne' h.2
  have hdom : ∀ τ : PointedCone ℝ V, τ.IsFaceOf σ → i v ∉ τ → τ ≤ τ₁ ∨ τ ≤ τ₂ := fun τ hτ hwτ ↦ by
    by_contra hnot; push Not at hnot; obtain ⟨h1, h2⟩ := hnot
    obtain ⟨x, hxτ, hx1⟩ : ∃ x ∈ τ, 0 < f₁ x := by
      by_contra hall; push Not at hall
      exact h1 fun x hx ↦ ⟨hτ.le hx, le_antisymm (hall x hx) ((hmem x).1 (hτ.le hx)).1⟩
    obtain ⟨y, hyτ, hy2⟩ : ∃ y ∈ τ, 0 < f₂ y := by
      by_contra hall; push Not at hall
      exact h2 fun y hy ↦ ⟨hτ.le hy, le_antisymm (hall y hy) ((hmem y).1 (hτ.le hy)).2⟩
    have hxy1 : 0 < f₁ (x + y) := by rw [map_add]; linarith [((hmem y).1 (hτ.le hyτ)).1]
    have hxy2 : 0 < f₂ (x + y) := by rw [map_add]; linarith [((hmem x).1 (hτ.le hxτ)).2]
    let c := min (f₁ (x + y) / f₁ (i v)) (f₂ (x + y) / f₂ (i v))
    have hrem : (x + y) - c • i v ∈ σ := (hmem _).2 ⟨by
      rw [map_sub, map_smul, smul_eq_mul, sub_nonneg, ← le_div_iff₀ hw₁]; exact min_le_left _ _, by
      rw [map_sub, map_smul, smul_eq_mul, sub_nonneg, ← le_div_iff₀ hw₂]; exact min_le_right _ _⟩
    exact hwτ (hτ.mem_of_smul_add_mem hv hrem (lt_min (div_pos hxy1 hw₁) (div_pos hxy2 hw₂))
      (by rw [add_sub_cancel]; exact add_mem hxτ hyτ))
  ext F; simp only [Fan.mem_starSubdivisionAt_cones, Fan.mem_ofCone_cones, Set.mem_ofPred_eq]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (⟨hF, hvF⟩ | ⟨σ', hσ', -, τ, hτ, hvτ, rfl⟩)
    · exact (hdom F hF hvF).imp
        (fun hle ↦ ((PointedCone.IsFaceOf.isFaceOf_iff_le hF hτ₁).2 hle).trans
          (isFaceOf_hull_sup_right hv hτ₁))
        (fun hle ↦ ((PointedCone.IsFaceOf.isFaceOf_iff_le hF hτ₂).2 hle).trans
          (isFaceOf_hull_sup_right hv hτ₂))
    · exact (hdom τ (hτ.trans hσ') hvτ).imp
        (fun hle ↦ hull_sup_isFaceOf_hull_sup hv hτ₁
          ((PointedCone.IsFaceOf.isFaceOf_iff_le (hτ.trans hσ') hτ₁).2 hle) hv₁)
        (fun hle ↦ hull_sup_isFaceOf_hull_sup hv hτ₂
          ((PointedCone.IsFaceOf.isFaceOf_iff_le (hτ.trans hσ') hτ₂).2 hle) hv₂)
  · rcases h with hF | hF
    · rcases isFaceOf_hull_sup_cases hv hτ₁ hF with ⟨hvF, hFτ⟩ | ⟨-, hFτ, hFeq⟩
      · exact Or.inl ⟨hFτ.trans hτ₁, hvF⟩
      · exact Or.inr ⟨σ, PointedCone.IsFaceOf.refl _, hv, F ⊓ τ₁, hFτ.trans hτ₁,
          fun h ↦ hv₁ h.2, hFeq⟩
    · rcases isFaceOf_hull_sup_cases hv hτ₂ hF with ⟨hvF, hFτ⟩ | ⟨-, hFτ, hFeq⟩
      · exact Or.inl ⟨hFτ.trans hτ₂, hvF⟩
      · exact Or.inr ⟨σ, PointedCone.IsFaceOf.refl _, hv, F ⊓ τ₂, hFτ.trans hτ₂,
          fun h ↦ hv₂ h.2, hFeq⟩

private lemma cone_eq_hull_sup_of_coords {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C τ : PointedCone ℝ V} {w u : V} (f g : Module.Dual ℝ V)
    (hC : ∀ x, x ∈ C ↔ 0 ≤ f x ∧ 0 ≤ g x) (hfw : f w = 1) (hgw : g w = 0)
    (hu : u ∈ τ) (hτ : ∀ y ∈ τ, f y = 0 ∧ 0 ≤ g y) (hdec : ∀ x, f x • w + g x • u = x) :
    C = PointedCone.hull ℝ {w} ⊔ τ := by
  ext x; rw [hC, Submodule.mem_sup]
  refine ⟨fun ⟨hf, hg⟩ ↦ ⟨f x • w, PointedCone.mem_hull_singleton.2 ⟨f x, hf, rfl⟩,
      g x • u, τ.smul_mem hg hu, hdec x⟩, fun ⟨_, hwu, y, hy, hEq⟩ ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := PointedCone.mem_hull_singleton.1 hwu
  obtain ⟨hfy, hgy⟩ := hτ y hy; subst hEq
  simp only [map_add, map_smul, smul_eq_mul, hfw, hgw, hfy, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨ha, hgy⟩

/-- Maximal-ideal generators `e₀^* = (1, 0)` and `e₁^* = (0, 1)` of `positiveQuadrantCone`. -/
noncomputable def positiveQuadrantMaxIdealGen :
    Fin 2 → dualSemigroup (isIntegralLattice_intCast 2) positiveQuadrantCone
  | 0 => ⟨fin2Char 1 0, (mem_dualSemigroup _ _).2 fun x hx ↦ by
      rw [realCharacter_fin2Char]; simpa using (mem_positiveQuadrantCone_iff x).1 hx |>.1⟩
  | 1 => ⟨fin2Char 0 1, (mem_dualSemigroup _ _).2 fun x hx ↦ by
      rw [realCharacter_fin2Char]; simpa using (mem_positiveQuadrantCone_iff x).1 hx |>.2⟩

/-- On `positiveQuadrantCone`, the ideal subdivision defined by `(e₀^*, e₁^*)` coincides with the
star subdivision at `(1, 1)` (the blow-up of `𝔸²` at the origin). -/
theorem idealSubdivisionFan_positiveQuadrantCone_eq_starSubdivisionAt :
    idealSubdivisionFan (isIntegralLattice_intCast 2)
        isRegularCone_positiveQuadrantCone.toIsToricCone positiveQuadrantMaxIdealGen =
      (Fan.ofCone (isIntegralLattice_intCast 2)
        isRegularCone_positiveQuadrantCone.toIsToricCone).starSubdivisionAt (fun _ ↦ (1 : ℤ)) := by
  let i₂ := (Int.castAddHom ℝ).compLeft (Fin 2); let hi₂ := isIntegralLattice_intCast 2
  let v : Fin 2 → ℤ := fun _ ↦ 1
  let f₀ : Module.Dual ℝ (Fin 2 → ℝ) := LinearMap.proj (R := ℝ) (0 : Fin 2)
  let f₁ : Module.Dual ℝ (Fin 2 → ℝ) := LinearMap.proj (R := ℝ) (1 : Fin 2)
  have hC₀ : idealSubdivisionCone hi₂ positiveQuadrantCone positiveQuadrantMaxIdealGen 0 =
      PointedCone.hull ℝ {i₂ v} ⊔
        (positiveQuadrantCone ⊓ PointedCone.ofSubmodule (LinearMap.ker f₀)) :=
    cone_eq_hull_sup_of_coords (u := Pi.single 1 1) f₀ (f₁ - f₀)
      (fun x ↦ by
        simp only [mem_idealSubdivisionCone_iff, mem_positiveQuadrantCone_iff, Fin.forall_fin_two,
          positiveQuadrantMaxIdealGen, realCharacter_fin2Char, Int.cast_one, Int.cast_zero, one_mul,
          zero_mul, add_zero, zero_add, LinearMap.sub_apply, f₀, f₁, LinearMap.proj_apply]
        exact ⟨fun ⟨⟨h0, _⟩, _, h⟩ ↦ ⟨h0, by linarith⟩,
          fun ⟨h0, h⟩ ↦ ⟨⟨h0, by linarith⟩, le_rfl, by linarith⟩⟩)
      (by simp [f₀, i₂, v]) (by simp [f₀, f₁, i₂, v])
      ⟨(mem_positiveQuadrantCone_iff _).2 (by simp), by simp [f₀]⟩
      (fun y ⟨hyQ, hy0⟩ ↦ ⟨hy0, by
        have h0 : y 0 = 0 := hy0; simp [f₀, f₁, h0, ((mem_positiveQuadrantCone_iff y).1 hyQ).2]⟩)
      (fun x ↦ by ext j; fin_cases j <;> simp [f₀, f₁, i₂, v])
  have hC₁ : idealSubdivisionCone hi₂ positiveQuadrantCone positiveQuadrantMaxIdealGen 1 =
      PointedCone.hull ℝ {i₂ v} ⊔
        (positiveQuadrantCone ⊓ PointedCone.ofSubmodule (LinearMap.ker f₁)) :=
    cone_eq_hull_sup_of_coords (u := Pi.single 0 1) f₁ (f₀ - f₁)
      (fun x ↦ by
        simp only [mem_idealSubdivisionCone_iff, mem_positiveQuadrantCone_iff, Fin.forall_fin_two,
          positiveQuadrantMaxIdealGen, realCharacter_fin2Char, Int.cast_one, Int.cast_zero, one_mul,
          zero_mul, add_zero, zero_add, LinearMap.sub_apply, f₀, f₁, LinearMap.proj_apply]
        exact ⟨fun ⟨⟨_, h1⟩, h, _⟩ ↦ ⟨h1, by linarith⟩,
          fun ⟨h1, h⟩ ↦ ⟨⟨by linarith, h1⟩, by linarith, le_rfl⟩⟩)
      (by simp [f₁, i₂, v]) (by simp [f₀, f₁, i₂, v])
      ⟨(mem_positiveQuadrantCone_iff _).2 (by simp), by simp [f₁]⟩
      (fun y ⟨hyQ, hy1⟩ ↦ ⟨hy1, by
        have h1 : y 1 = 0 := hy1; simp [f₀, f₁, h1, ((mem_positiveQuadrantCone_iff y).1 hyQ).1]⟩)
      (fun x ↦ by ext j; fin_cases j <;> simp [f₀, f₁, i₂, v])
  apply Fan.ext
  rw [ofCone_starSubdivisionAt_cones_two hi₂ isRegularCone_positiveQuadrantCone.toIsToricCone f₀ f₁
    mem_positiveQuadrantCone_iff (by simp [f₀]) (by simp [f₁])]
  ext F
  simp only [mem_idealSubdivisionFan_cones, Fin.exists_fin_two, Set.mem_ofPred_eq, hC₀, hC₁]; rfl

/-- Quadratic monomial generators `(1, 2)`, `(1, 1)`, `(1, 0)` of `singularQuadricCone`. -/
noncomputable def singularQuadricStarGen (k : Fin 3) :
    dualSemigroup (isIntegralLattice_intCast 2) singularQuadricCone :=
  ⟨fin2Char 1 (2 - k.1), (fin2Char_mem_dualSemigroup_singularQuadricCone_iff 1 (2 - k.1)).2
    (by omega)⟩

/-- The canonical star ideal at level `a = 1` along `v₀ = (1, 0)` on `singularQuadricCone` is
generated by `singularQuadricStarGen`. -/
theorem canonicalStarIdeal_singularQuadricCone_one :
    canonicalStarIdeal (isIntegralLattice_intCast 2) singularQuadricCone
        (Pi.single 0 1 : Fin 2 → ℤ) 1 =
      dualSemigroupIdealSpan (isIntegralLattice_intCast 2) singularQuadricCone
        (Set.range fun k : Fin 3 ↦ (singularQuadricStarGen k : (Fin 2 → ℤ) →+ ℤ)) := by
  ext m
  simp only [mem_canonicalStarIdeal_iff, mem_dualSemigroupIdealSpan_iff, Set.mem_range,
    exists_exists_eq_and]
  refine ⟨fun ⟨hm, hm0⟩ ↦ ?_, fun ⟨k, p, hp, hm⟩ ↦ ?_⟩
  · set a := m (Pi.single 0 1); set b := m (Pi.single 1 1)
    have hm_eq : m = fin2Char a b := eq_fin2Char m
    obtain ⟨hb0, hba⟩ := (fin2Char_mem_dualSemigroup_singularQuadricCone_iff a b).1 (hm_eq ▸ hm)
    by_cases hb_zero : b = 0
    · exact ⟨2, fin2Char (a - 1) 0, (fin2Char_mem_dualSemigroup_singularQuadricCone_iff _ _).2
        (by omega), by ext n; rw [hm_eq]; simp [singularQuadricStarGen, hb_zero]; ring⟩
    · by_cases hb_max : b = 2 * a
      · exact ⟨0, fin2Char (a - 1) (2 * a - 2),
          (fin2Char_mem_dualSemigroup_singularQuadricCone_iff _ _).2 (by omega),
          by ext n; rw [hm_eq]; simp [singularQuadricStarGen, hb_max]; ring⟩
      · exact ⟨1, fin2Char (a - 1) (b - 1),
          (fin2Char_mem_dualSemigroup_singularQuadricCone_iff _ _).2 (by omega),
          by ext n; rw [hm_eq]; simp [singularQuadricStarGen]; ring⟩
  · subst hm
    have hv_mem : ((Int.castAddHom ℝ).compLeft (Fin 2)) (Pi.single 0 1 : Fin 2 → ℤ) ∈
        singularQuadricCone := (mem_singularQuadricCone_iff _).2 (by simp)
    have hp0 := nonneg_apply_of_mem_dualSemigroup (isIntegralLattice_intCast 2) hv_mem hp
    exact ⟨add_mem (singularQuadricStarGen k).2 hp, by simp [singularQuadricStarGen]; omega⟩

private lemma mem_idealSubdivisionCone_singularQuadric_zero (x : Fin 2 → ℝ) :
    x ∈ idealSubdivisionCone (isIntegralLattice_intCast 2) singularQuadricCone
        singularQuadricStarGen 0 ↔ 0 ≤ x 0 + 2 * x 1 ∧ x 1 ≤ 0 := by
  rw [mem_idealSubdivisionCone_iff, mem_singularQuadricCone_iff, Fin.forall_fin_succ,
    Fin.forall_fin_two]
  simp only [singularQuadricStarGen, realCharacter_fin2Char]
  exact ⟨fun h ↦ by norm_num at h; exact ⟨h.1.2, by linarith⟩,
    fun ⟨h2, h1⟩ ↦ ⟨⟨by linarith, h2⟩, le_rfl, by norm_num; linarith, by norm_num; linarith⟩⟩

private lemma mem_idealSubdivisionCone_singularQuadric_two (x : Fin 2 → ℝ) :
    x ∈ idealSubdivisionCone (isIntegralLattice_intCast 2) singularQuadricCone
        singularQuadricStarGen 2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [mem_idealSubdivisionCone_iff, mem_singularQuadricCone_iff, Fin.forall_fin_succ,
    Fin.forall_fin_two]
  simp only [singularQuadricStarGen, realCharacter_fin2Char]
  exact ⟨fun h ↦ by norm_num at h; exact ⟨h.1.1, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith⟩, by norm_num; linarith, by norm_num; linarith, le_rfl⟩⟩

private lemma idealSubdivisionCone_singularQuadric_one_eq_inf :
    idealSubdivisionCone (isIntegralLattice_intCast 2) singularQuadricCone
        singularQuadricStarGen 1 =
      idealSubdivisionCone (isIntegralLattice_intCast 2) singularQuadricCone
        singularQuadricStarGen 0 ⊓
      idealSubdivisionCone (isIntegralLattice_intCast 2) singularQuadricCone
        singularQuadricStarGen 2 := by
  ext x
  rw [mem_idealSubdivisionCone_iff, mem_singularQuadricCone_iff, Fin.forall_fin_succ,
    Fin.forall_fin_two, Submodule.mem_inf, mem_idealSubdivisionCone_singularQuadric_zero,
    mem_idealSubdivisionCone_singularQuadric_two]
  simp only [singularQuadricStarGen, realCharacter_fin2Char]
  exact ⟨fun h ↦ by norm_num at h; exact ⟨⟨h.1.2, by linarith⟩, h.1.1, by linarith⟩,
    fun ⟨⟨h2, h1le⟩, h0, h1ge⟩ ↦ ⟨⟨h0, h2⟩, by norm_num; linarith, le_rfl, by norm_num; linarith⟩⟩

/-- On `singularQuadricCone`, the ideal subdivision defined by `singularQuadricStarGen` coincides
with the star subdivision at `(1, 0)`. -/
theorem idealSubdivisionFan_singularQuadricCone_eq_starSubdivisionAt :
    idealSubdivisionFan (isIntegralLattice_intCast 2)
        isToricCone_singularQuadricCone singularQuadricStarGen =
      (Fan.ofCone (isIntegralLattice_intCast 2)
        isToricCone_singularQuadricCone).starSubdivisionAt (Pi.single 0 1 : Fin 2 → ℤ) := by
  let i₂ := (Int.castAddHom ℝ).compLeft (Fin 2); let hi₂ := isIntegralLattice_intCast 2
  let v₀ : Fin 2 → ℤ := Pi.single 0 1
  let f₀ := hi₂.realCharacter (fin2Char 1 2); let f₂ := hi₂.realCharacter (fin2Char 1 0)
  let g₁ : Module.Dual ℝ (Fin 2 → ℝ) := LinearMap.proj (R := ℝ) (1 : Fin 2)
  have hC₀ : idealSubdivisionCone hi₂ singularQuadricCone singularQuadricStarGen 0 =
      PointedCone.hull ℝ {i₂ v₀} ⊔
        (singularQuadricCone ⊓ PointedCone.ofSubmodule (LinearMap.ker f₀)) :=
    cone_eq_hull_sup_of_coords (u := i₂ singularQuadricVec₁) f₀ (-g₁)
      (fun x ↦ by
        rw [mem_idealSubdivisionCone_singularQuadric_zero]; simp [f₀, g₁, realCharacter_fin2Char])
      (by simp [f₀, i₂, v₀]) (by simp [g₁, i₂, v₀])
      ⟨(mem_singularQuadricCone_iff _).2 (by simp [i₂]), by change f₀ _ = 0; simp [f₀, i₂]⟩
      (fun y ⟨hyQ, hy0⟩ ↦ ⟨hy0, by
        have h0 : y 0 + 2 * y 1 = 0 := by simpa [f₀, realCharacter_fin2Char] using hy0
        have hy := ((mem_singularQuadricCone_iff y).1 hyQ).1
        simp only [LinearMap.neg_apply, g₁, LinearMap.proj_apply]; linarith⟩)
      (fun x ↦ by ext j; fin_cases j <;> simp [f₀, g₁, realCharacter_fin2Char, i₂, v₀]; ring)
  have hC₂ : idealSubdivisionCone hi₂ singularQuadricCone singularQuadricStarGen 2 =
      PointedCone.hull ℝ {i₂ v₀} ⊔
        (singularQuadricCone ⊓ PointedCone.ofSubmodule (LinearMap.ker f₂)) :=
    cone_eq_hull_sup_of_coords (u := i₂ singularQuadricVec₂) f₂ g₁
      (fun x ↦ by
        rw [mem_idealSubdivisionCone_singularQuadric_two]; simp [f₂, g₁, realCharacter_fin2Char])
      (by simp [f₂, i₂, v₀]) (by simp [g₁, i₂, v₀])
      ⟨(mem_singularQuadricCone_iff _).2 (by simp [i₂]), by change f₂ _ = 0; simp [f₂, i₂]⟩
      (fun y ⟨hyQ, hy0⟩ ↦ ⟨hy0, by
        have h0 : y 0 = 0 := by simpa [f₂, realCharacter_fin2Char] using hy0
        have hy := ((mem_singularQuadricCone_iff y).1 hyQ).2
        simp only [g₁, LinearMap.proj_apply]; linarith⟩)
      (fun x ↦ by ext j; fin_cases j <;> simp [f₂, g₁, realCharacter_fin2Char, i₂, v₀])
  apply Fan.ext
  rw [ofCone_starSubdivisionAt_cones_two hi₂ isToricCone_singularQuadricCone f₀ f₂
    (fun x ↦ by rw [mem_singularQuadricCone_iff]; simp [f₀, f₂, realCharacter_fin2Char, and_comm])
    (by simp [f₀]) (by simp [f₂])]
  ext F; simp only [mem_idealSubdivisionFan_cones, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hFk⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, hC₀.symm ▸ h0⟩)
    (fun h2 ↦ ⟨2, hC₂.symm ▸ h2⟩)⟩
  fin_cases k
  · exact Or.inl (hC₀ ▸ hFk)
  · dsimp only at hFk
    rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
      idealSubdivisionCone_singularQuadric_one_eq_inf] at hFk
    exact Or.inl (hC₀ ▸ hFk.trans (idealSubdivisionCone_inf_isFaceOf hi₂ singularQuadricCone
      singularQuadricStarGen 0 2))
  · exact Or.inr (hC₂ ▸ hFk)

/-- **Resolution of the $A_1$ toric singularity**: star subdivision of `singularQuadricCone` at
`(1, 0)` produces a regular fan. -/
theorem isRegular_starSubdivisionAt_singularQuadricCone :
    ((Fan.ofCone (isIntegralLattice_intCast 2)
      isToricCone_singularQuadricCone).starSubdivisionAt
        (Pi.single 0 1 : Fin 2 → ℤ)).IsRegular := by
  rw [← idealSubdivisionFan_singularQuadricCone_eq_starSubdivisionAt, Fan.isRegular_iff]
  let i₂ := (Int.castAddHom ℝ).compLeft (Fin 2); let hi₂ := isIntegralLattice_intCast 2
  have hC₂_reg : IsRegularCone i₂
      (idealSubdivisionCone hi₂ singularQuadricCone singularQuadricStarGen 2) :=
    (by ext x; rw [mem_idealSubdivisionCone_singularQuadric_two, mem_positiveQuadrantCone_iff] :
      idealSubdivisionCone hi₂ singularQuadricCone singularQuadricStarGen 2 = positiveQuadrantCone)
      ▸ isRegularCone_positiveQuadrantCone
  have hC₀_reg : IsRegularCone i₂
      (idealSubdivisionCone hi₂ singularQuadricCone singularQuadricStarGen 0) := by
    let eZ : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := LinearEquiv.ofInvolutive
      ({ toFun := fun n j ↦ if j = 0 then n 0 + 2 * n 1 else -n 1
         map_add' := fun n m ↦ funext fun j ↦ by fin_cases j <;> simp <;> ring
         map_smul' := fun r n ↦ funext fun j ↦ by fin_cases j <;> simp; ring } :
        (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) fun n ↦ funext fun j ↦ by fin_cases j <;> simp
    have heq : idealSubdivisionCone hi₂ singularQuadricCone singularQuadricStarGen 0 =
        PointedCone.hull ℝ (i₂ '' ((Pi.basisFun ℤ (Fin 2)).map eZ '' Set.univ)) :=
      le_antisymm (fun x hx ↦ by
        obtain ⟨h2, h1⟩ := (mem_idealSubdivisionCone_singularQuadric_zero x).1 hx
        have hx_eq : x = (x 0 + 2 * x 1) • i₂ (eZ (Pi.single 0 1)) +
            (-x 1) • i₂ (eZ (Pi.single 1 1)) := by
          ext j; fin_cases j <;> simp [eZ, i₂, LinearEquiv.ofInvolutive]; ring
        rw [hx_eq]; exact add_mem (PointedCone.smul_mem _ h2 (PointedCone.subset_hull
          ⟨_, ⟨0, trivial, by simp⟩, rfl⟩)) (PointedCone.smul_mem _ (by linarith)
            (PointedCone.subset_hull ⟨_, ⟨1, trivial, by simp⟩, rfl⟩)))
      (Submodule.span_le.2 (by
        rintro _ ⟨_, ⟨k, -, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, mem_idealSubdivisionCone_singularQuadric_zero]
        fin_cases k <;> simp [eZ, i₂, LinearEquiv.ofInvolutive]))
    exact heq ▸ isRegularCone_hull_image_basis hi₂ ((Pi.basisFun ℤ (Fin 2)).map eZ) Set.univ
  intro τ hτ
  rcases (mem_idealSubdivisionFan_cones hi₂ isToricCone_singularQuadricCone
    singularQuadricStarGen).1 hτ with ⟨k, hτk⟩
  fin_cases k
  · exact hC₀_reg.of_isFaceOf hτk
  · dsimp only at hτk
    rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
      idealSubdivisionCone_singularQuadric_one_eq_inf] at hτk
    exact hC₀_reg.of_isFaceOf (hτk.trans (idealSubdivisionCone_inf_isFaceOf hi₂
      singularQuadricCone singularQuadricStarGen 0 2))
  · exact hC₂_reg.of_isFaceOf hτk

/-- Negative witness for `Fan.IsStarCenter`: `(1, 0)` and `(0, 1)` lie in `positiveQuadrantCone`. -/
theorem not_isStarCenter_positiveQuadrant_pair :
    ¬ (Fan.ofCone (isIntegralLattice_intCast 2)
        isRegularCone_positiveQuadrantCone.toIsToricCone).IsStarCenter
        ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ℤ)) := fun h ↦ by
  have h0 := congrFun (h.2.2 positiveQuadrantCone
    ((Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl _))
    (Pi.single 0 1) (Set.mem_insert _ _) (Pi.single 1 1) (Set.mem_insert_of_mem _ rfl)
    ((mem_positiveQuadrantCone_iff _).2 (by simp))
    ((mem_positiveQuadrantCone_iff _).2 (by simp))) 0
  simp at h0

/-- Negative witness for `Fan.IsCompatibleIdealFamily`: the constant-empty family fails. -/
theorem not_isCompatibleIdealFamily_empty :
    ¬ (Fan.ofCone (isIntegralLattice_intCast 2)
        isRegularCone_positiveQuadrantCone.toIsToricCone).IsCompatibleIdealFamily
        (fun _ ↦ ∅) := by
  rintro ⟨hfg, -⟩
  obtain ⟨s, ⟨m, hm⟩, -, hempty⟩ :=
    hfg positiveQuadrantCone ((Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl _))
  have hm' := subset_dualSemigroupIdealSpan (isIntegralLattice_intCast 2)
    positiveQuadrantCone (s : Set ((Fin 2 → ℤ) →+ ℤ)) hm
  rw [← hempty] at hm'; exact hm'

end ConcreteWitnesses

end TauCeti.Toric
