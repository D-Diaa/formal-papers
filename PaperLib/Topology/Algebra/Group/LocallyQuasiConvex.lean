module

public import PaperLib.Topology.Algebra.Group.BohrTopology
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Order.Antichain
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Topology.Algebra.Group.GroupTopology

import PaperLib.Topology.Instances.AddCircle
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.Filter.Finite
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Ultrafilter

/-!
# Locally Quasi-Convex Abelian Groups and Compatible Group Topologies

Quasi-convex sets (Vilenkin, 1951), locally quasi-convex abelian groups
(`TopologicalAddGroup.IsLocallyQuasiConvex`), the Bohr group topology (`bohrAddGroupTopology`),
the poset `CompatibleQuasiConvexTopology` of compatible locally quasi-convex Hausdorff group
topologies, order invariants (`Order.cardinalWidth`, `Order.IsOrderCompactTop`), circle rigidity,
and the `ℓ^{1/2}` counterexample (Chasco–Martín-Peinador–Tarieladze; Außenhofer–Dikranjan).
-/

@[expose] public section
noncomputable section

open Filter Function Set Topology
open scoped Cardinal

universe u v w

/-! ### Unit Additive Circle Polar Ball and Small-Arc Identity -/

namespace UnitAddCircle

/-- The standard closed polar semicircle `{t : UnitAddCircle | ‖t‖ ≤ 1 / 4}` in `ℝ / ℤ`. -/
def polarBall : Set UnitAddCircle := {t : UnitAddCircle | ‖t‖ ≤ 1 / 4}
/-- Definitional unfolding of `UnitAddCircle.polarBall`. -/
theorem polarBall_def : polarBall = {t : UnitAddCircle | ‖t‖ ≤ 1 / 4} := rfl
/-- Membership characterization for `UnitAddCircle.polarBall`. -/
@[simp, grind =] theorem mem_polarBall_iff (t : UnitAddCircle) : t ∈ polarBall ↔ ‖t‖ ≤ 1 / 4 :=
  Iff.rfl
/-- `0` belongs to `UnitAddCircle.polarBall`. -/
theorem zero_mem_polarBall : (0 : UnitAddCircle) ∈ polarBall := by simp
/-- `UnitAddCircle.polarBall` is symmetric under negation. -/
theorem neg_mem_polarBall {t : UnitAddCircle} (ht : t ∈ polarBall) : -t ∈ polarBall := by
  simpa [norm_neg] using ht
private lemma polarBall_eq_closedBall : polarBall = Metric.closedBall 0 (1 / 4) := by
  ext t; simp [Metric.mem_closedBall, dist_zero_right]
/-- `UnitAddCircle.polarBall` is closed in `UnitAddCircle`. -/
theorem isClosed_polarBall : IsClosed polarBall :=
  polarBall_eq_closedBall ▸ Metric.isClosed_closedBall
/-- `UnitAddCircle.polarBall` is a neighborhood of `0` in `UnitAddCircle`. -/
theorem nhds_zero_polarBall : polarBall ∈ 𝓝 (0 : UnitAddCircle) :=
  polarBall_eq_closedBall ▸ Metric.closedBall_mem_nhds (0 : UnitAddCircle) (by norm_num)
/-- Submultiplicativity of the circle norm under `ℕ`-scalar multiplication. -/
theorem norm_nsmul_le (n : ℕ) (t : UnitAddCircle) : ‖n • t‖ ≤ (n : ℝ) * ‖t‖ :=
  _root_.norm_nsmul_le
/-- Submultiplicativity of the circle norm under `ℤ`-scalar multiplication. -/
theorem norm_zsmul_le (k : ℤ) (t : UnitAddCircle) : ‖k • t‖ ≤ |(k : ℝ)| * ‖t‖ := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rcases Int.natAbs_eq k with h | h <;> conv_lhs => rw [h]
  · simpa [natCast_zsmul] using norm_nsmul_le k.natAbs t
  · simpa [neg_zsmul, natCast_zsmul, norm_neg] using norm_nsmul_le k.natAbs t
private lemma exists_abs_le_half_coe_eq (t : UnitAddCircle) :
    ∃ x : ℝ, |x| ≤ 1 / 2 ∧ (x : UnitAddCircle) = t ∧ ‖t‖ = |x| := by
  let y := AddCircle.equivIco (1 : ℝ) (-1 / 2) t
  have hy : |y.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [y.2.1], by linarith only [y.2.2]⟩
  have hcoe : (y.1 : UnitAddCircle) = t := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := -1 / 2)
  exact ⟨y.1, hy, hcoe, hcoe ▸
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hy)⟩
/-- **Small-arc identity**: for `1 ≤ m`, `‖j • t‖ ≤ 1 / 4` (`1 ≤ j ≤ m`) iff
`‖t‖ ≤ 1 / (4 * m)`. -/
theorem iInter_nsmul_preimage_polarBall {m : ℕ} (hm : 1 ≤ m) :
    (⋂ j ∈ Finset.Icc 1 m, (fun t : UnitAddCircle ↦ j • t) ⁻¹' polarBall) =
      {t : UnitAddCircle | ‖t‖ ≤ 1 / (4 * (m : ℝ))} := by
  ext t; simp only [Set.mem_iInter, Set.mem_preimage, mem_polarBall_iff, Finset.mem_Icc,
    Set.mem_ofPred_eq]; refine ⟨fun ht ↦ ?_, fun ht j hj ↦ ?_⟩
  · obtain ⟨x, -, hx_coe, hx_norm⟩ := exists_abs_le_half_coe_eq t
    have hx1 : |x| ≤ 1 / 4 := by simpa [hx_norm] using ht 1 ⟨le_rfl, hm⟩
    have hind : ∀ j : ℕ, 1 ≤ j → j ≤ m → (j : ℝ) * |x| ≤ 1 / 4 :=
      Nat.le_induction (fun _ ↦ by simpa using hx1) fun j hj ih hjm ↦ by
        have hstep : |((j + 1 : ℕ) : ℝ) * x| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_succ, add_mul, one_mul]
          linarith only [ih (by omega), hx1]
        have hnorm : ‖(j + 1) • t‖ = ((j + 1 : ℕ) : ℝ) * |x| := by
          rw [show (j + 1) • t = (((((j + 1 : ℕ) : ℝ) * x : ℝ) : UnitAddCircle)) by
              rw [← hx_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul],
            (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hstep),
            abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact hnorm ▸ ht (j + 1) ⟨by omega, hjm⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hx_norm, le_div_iff₀ (by positivity)]; linarith only [hind m hm le_rfl]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (norm_nsmul_le j t).trans <|
      (mul_le_mul (Nat.cast_le.mpr hj.2) ht (norm_nonneg _) (by positivity)).trans_eq
        (by field_simp)
/-- Quantified small-arc identity on `UnitAddCircle`. -/
theorem forall_nsmul_mem_polarBall_iff {m : ℕ} (hm : 1 ≤ m) {t : UnitAddCircle} :
    (∀ j ∈ Finset.Icc 1 m, j • t ∈ polarBall) ↔ ‖t‖ ≤ 1 / (4 * (m : ℝ)) := by
  simpa only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq] using
    Set.ext_iff.mp (iInter_nsmul_preimage_polarBall hm) t
private lemma one_third_le_norm_coe_of_mem {y : ℝ} (hlo : 1 / 3 ≤ |y|) (hhi : |y| ≤ 2 / 3) :
    1 / 3 ≤ ‖(y : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]; rcases lt_trichotomy (round y) 0 with hk | hk | hk
  · have h1 : (round y : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    exact le_trans (by linarith only [h1, (abs_le.mp hhi).1]) (le_abs_self _)
  · rw [hk, Int.cast_zero, sub_zero]; exact hlo
  · have h1 : (1 : ℝ) ≤ (round y : ℝ) := by exact_mod_cast hk
    rw [abs_sub_comm]; exact le_trans (by linarith only [h1, (abs_le.mp hhi).2]) (le_abs_self _)
/-- Every nonzero element `t : UnitAddCircle` has `1 ≤ n` with `1 / 3 ≤ ‖n • t‖`. -/
theorem exists_nsmul_norm_ge_one_third {t : UnitAddCircle} (ht : t ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 / 3 ≤ ‖n • t‖ := by
  by_contra hno; push Not at hno
  obtain ⟨x, -, hx_coe, hx_norm⟩ := exists_abs_le_half_coe_eq t
  have hx_pos : 0 < |x| := hx_norm ▸ norm_pos_iff.mpr ht
  have hx_lt : |x| < 1 / 3 := by simpa [hx_norm] using hno 1 le_rfl
  have hbound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * |x| < 1 / 3 :=
    Nat.le_induction (by simpa using hx_lt) fun n hn hprev ↦ by
      have hlt23 : |(((n + 1 : ℕ) : ℝ) * x)| ≤ 2 / 3 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_succ, add_mul, one_mul]
        linarith only [hprev, hx_lt]
      by_contra hge; push Not at hge
      have hcoe : (((((n + 1 : ℕ) : ℝ) * x : ℝ) : UnitAddCircle)) = (n + 1) • t := by
        rw [← hx_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      exact not_lt_of_ge (hcoe ▸ one_third_le_norm_coe_of_mem
        (by rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]) hlt23) (hno (n + 1) (by omega))
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / 3 : ℝ) / |x|)
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; linarith only [hN, div_pos (by norm_num : (0 : ℝ) < 1 / 3) hx_pos]
  linarith only [hbound N hN_pos, (div_lt_iff₀ hx_pos).mp hN]
/-- Closed norm balls `{t : UnitAddCircle | ‖t‖ ≤ ε}` (`ε > 0`) form a `𝓝 0` basis. -/
theorem nhds_zero_hasBasis_norm_le :
    (𝓝 (0 : UnitAddCircle)).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {t | ‖t‖ ≤ ε}) :=
  (funext fun ε ↦ by ext t; simp [Metric.mem_closedBall, dist_zero_right] :
    (fun ε : ℝ ↦ {t : UnitAddCircle | ‖t‖ ≤ ε}) = Metric.closedBall 0) ▸
    Metric.nhds_basis_closedBall

end UnitAddCircle

/-! ### Polars, Prepolars, Quasi-Convexity, and Local Quasi-Convexity -/

namespace TopologicalAddGroup

section AlgebraicPrepolar
variable {G : Type u} [AddCommGroup G]
/-- The topology-independent algebraic prepolar of `S : Set (G →+ UnitAddCircle)`. -/
def algPrepolar (S : Set (G →+ UnitAddCircle)) : Set G :=
  {x : G | ∀ χ ∈ S, χ x ∈ UnitAddCircle.polarBall}
/-- Definitional unfolding of `TopologicalAddGroup.algPrepolar`. -/
theorem algPrepolar_def (S : Set (G →+ UnitAddCircle)) :
    algPrepolar S = {x : G | ∀ χ ∈ S, χ x ∈ UnitAddCircle.polarBall} := rfl
/-- Membership characterization for `TopologicalAddGroup.algPrepolar`. -/
@[simp, grind =] theorem mem_algPrepolar_iff (S : Set (G →+ UnitAddCircle)) (x : G) :
    x ∈ algPrepolar S ↔ ∀ χ ∈ S, χ x ∈ UnitAddCircle.polarBall := Iff.rfl
/-- `0` belongs to every algebraic prepolar. -/
theorem zero_mem_algPrepolar (S : Set (G →+ UnitAddCircle)) : (0 : G) ∈ algPrepolar S :=
  fun χ _ ↦ by rw [map_zero]; exact UnitAddCircle.zero_mem_polarBall
/-- Every algebraic prepolar is symmetric under negation. -/
theorem neg_mem_algPrepolar {S : Set (G →+ UnitAddCircle)} {x : G} (hx : x ∈ algPrepolar S) :
    -x ∈ algPrepolar S :=
  fun χ hχ ↦ by rw [map_neg]; exact UnitAddCircle.neg_mem_polarBall (hx χ hχ)
/-- `TopologicalAddGroup.algPrepolar` is antitone. -/
theorem algPrepolar_antitone : Antitone (algPrepolar (G := G)) :=
  fun _ _ hSub _ hx χ hχ ↦ hx χ (hSub hχ)
end AlgebraicPrepolar

section Polars
variable {G : Type u} [AddCommGroup G] [TopologicalSpace G]
/-- The polar of `U : Set G` in `G →ₜ+ UnitAddCircle`. -/
def polar (U : Set G) : Set (G →ₜ+ UnitAddCircle) :=
  {χ : G →ₜ+ UnitAddCircle | ∀ x ∈ U, χ x ∈ UnitAddCircle.polarBall}
/-- Definitional unfolding of `TopologicalAddGroup.polar`. -/
theorem polar_def (U : Set G) :
    polar U = {χ : G →ₜ+ UnitAddCircle | ∀ x ∈ U, χ x ∈ UnitAddCircle.polarBall} := rfl
/-- The prepolar of `E : Set (G →ₜ+ UnitAddCircle)` in `G`. -/
def prepolar (E : Set (G →ₜ+ UnitAddCircle)) : Set G :=
  {x : G | ∀ χ ∈ E, χ x ∈ UnitAddCircle.polarBall}
/-- Definitional unfolding of `TopologicalAddGroup.prepolar`. -/
theorem prepolar_def (E : Set (G →ₜ+ UnitAddCircle)) :
    prepolar E = {x : G | ∀ χ ∈ E, χ x ∈ UnitAddCircle.polarBall} := rfl
/-- Membership characterization for `TopologicalAddGroup.polar`. -/
@[simp, grind =] theorem mem_polar_iff (U : Set G) (χ : G →ₜ+ UnitAddCircle) :
    χ ∈ polar U ↔ ∀ x ∈ U, χ x ∈ UnitAddCircle.polarBall := Iff.rfl
/-- Membership characterization for `TopologicalAddGroup.prepolar`. -/
@[simp, grind =] theorem mem_prepolar_iff (E : Set (G →ₜ+ UnitAddCircle)) (x : G) :
    x ∈ prepolar E ↔ ∀ χ ∈ E, χ x ∈ UnitAddCircle.polarBall := Iff.rfl
/-- Every set is contained in its bipolar `prepolar (polar U)`. -/
theorem subset_prepolar_polar (U : Set G) : U ⊆ prepolar (polar U) := fun _ hx _ hχ ↦ hχ _ hx
/-- Every set of characters is contained in `polar (prepolar E)`. -/
theorem subset_polar_prepolar (E : Set (G →ₜ+ UnitAddCircle)) : E ⊆ polar (prepolar E) :=
  fun _ hχ _ hx ↦ hx _ hχ
/-- `TopologicalAddGroup.polar` is antitone. -/
theorem polar_antitone : Antitone (polar (G := G)) := fun _ _ hSub _ hχ x hx ↦ hχ x (hSub hx)
/-- `TopologicalAddGroup.prepolar` is antitone. -/
theorem prepolar_antitone : Antitone (prepolar (G := G)) :=
  fun _ _ hSub _ hx χ hχ ↦ hx χ (hSub hχ)
/-- Every prepolar is closed in `G`. -/
theorem isClosed_prepolar (E : Set (G →ₜ+ UnitAddCircle)) : IsClosed (prepolar E) :=
  (by ext x; simp : prepolar E = ⋂ χ ∈ E, (fun x : G ↦ χ x) ⁻¹' UnitAddCircle.polarBall) ▸
    isClosed_biInter fun χ _ ↦ UnitAddCircle.isClosed_polarBall.preimage χ.continuous
/-- `0` belongs to every prepolar. -/
theorem zero_mem_prepolar (E : Set (G →ₜ+ UnitAddCircle)) : (0 : G) ∈ prepolar E :=
  fun χ _ ↦ by rw [map_zero]; exact UnitAddCircle.zero_mem_polarBall
/-- Every prepolar is symmetric under negation. -/
theorem neg_mem_prepolar {E : Set (G →ₜ+ UnitAddCircle)} {x : G} (hx : x ∈ prepolar E) :
    -x ∈ prepolar E :=
  fun χ hχ ↦ by rw [map_neg]; exact UnitAddCircle.neg_mem_polarBall (hx χ hχ)
/-- Prepolar turns unions into intersections. -/
theorem prepolar_union (E₁ E₂ : Set (G →ₜ+ UnitAddCircle)) :
    prepolar (E₁ ∪ E₂) = prepolar E₁ ∩ prepolar E₂ := by ext x; simp [or_imp, forall_and]
/-- A subset `U : Set G` is **quasi-convex** if `prepolar (polar U) = U`. -/
def IsQuasiConvex (U : Set G) : Prop := prepolar (polar U) = U
/-- Definitional unfolding of `TopologicalAddGroup.IsQuasiConvex`. -/
theorem isQuasiConvex_def (U : Set G) : IsQuasiConvex U ↔ prepolar (polar U) = U := Iff.rfl
/-- Inclusion characterization of `TopologicalAddGroup.IsQuasiConvex`. -/
theorem isQuasiConvex_iff_subset (U : Set G) : IsQuasiConvex U ↔ prepolar (polar U) ⊆ U :=
  ⟨fun h ↦ h.subset, fun h ↦ Subset.antisymm h (subset_prepolar_polar U)⟩
/-- Every quasi-convex set contains `0`. -/
theorem IsQuasiConvex.zero_mem {U : Set G} (hU : IsQuasiConvex U) : (0 : G) ∈ U :=
  hU ▸ zero_mem_prepolar (polar U)
/-- Every quasi-convex set is symmetric under negation. -/
theorem IsQuasiConvex.symm {U : Set G} (hU : IsQuasiConvex U) {x : G} (hx : x ∈ U) : -x ∈ U :=
  hU ▸ neg_mem_prepolar ((subset_prepolar_polar U) hx)
/-- Every quasi-convex set is closed. -/
theorem IsQuasiConvex.isClosed {U : Set G} (hU : IsQuasiConvex U) : IsClosed U :=
  hU ▸ isClosed_prepolar (polar U)
/-- Every prepolar is quasi-convex. -/
theorem isQuasiConvex_prepolar (E : Set (G →ₜ+ UnitAddCircle)) : IsQuasiConvex (prepolar E) :=
  (isQuasiConvex_iff_subset _).mpr (prepolar_antitone (subset_polar_prepolar E))
/-- `Set.univ` is quasi-convex. -/
theorem isQuasiConvex_univ : IsQuasiConvex (Set.univ : Set G) :=
  (isQuasiConvex_iff_subset _).mpr (Set.subset_univ _)
/-- Binary intersection of quasi-convex sets is quasi-convex. -/
theorem isQuasiConvex_inter {U V : Set G} (hU : IsQuasiConvex U) (hV : IsQuasiConvex V) :
    IsQuasiConvex (U ∩ V) := (isQuasiConvex_iff_subset _).mpr fun _ hx ↦
  ⟨hU.subset (prepolar_antitone (polar_antitone Set.inter_subset_left) hx),
   hV.subset (prepolar_antitone (polar_antitone Set.inter_subset_right) hx)⟩
/-- Arbitrary intersection of quasi-convex sets is quasi-convex. -/
theorem isQuasiConvex_iInter {ι : Sort*} {U : ι → Set G} (hU : ∀ i, IsQuasiConvex (U i)) :
    IsQuasiConvex (⋂ i, U i) := (isQuasiConvex_iff_subset _).mpr fun _ hx ↦ Set.mem_iInter.mpr
  fun i ↦ (hU i).subset (prepolar_antitone (polar_antitone (Set.iInter_subset U i)) hx)
/-- Preimages of quasi-convex sets under continuous additive homomorphisms are quasi-convex. -/
theorem isQuasiConvex_preimage_continuousAddMonoidHom {H : Type v} [AddCommGroup H]
    [TopologicalSpace H] (f : G →ₜ+ H) {U : Set H} (hU : IsQuasiConvex U) :
    IsQuasiConvex (f ⁻¹' U) := by
  rw [isQuasiConvex_iff_subset]; intro x hx; rw [Set.mem_preimage, ← hU, mem_prepolar_iff]
  exact fun ψ hψ ↦ hx (ψ.comp f) fun y hy ↦ hψ (f y) hy
end Polars

section QuasiConvexComparison
private def charHom {G : Type u} [AddCommGroup G] {t : TopologicalSpace G}
    (χ : @ContinuousAddMonoidHom G UnitAddCircle _ _ t _) : G →+ UnitAddCircle :=
  @ContinuousAddMonoidHom.toAddMonoidHom G UnitAddCircle _ _ t _ χ
private lemma charCont {G : Type u} [AddCommGroup G] {t : TopologicalSpace G}
    (χ : @ContinuousAddMonoidHom G UnitAddCircle _ _ t _) :
    @Continuous G UnitAddCircle t _ (charHom χ) := χ.continuous_toFun
private def mkChar {G : Type u} [AddCommGroup G] (t : TopologicalSpace G)
    (χ : G →+ UnitAddCircle) (hχ : @Continuous G UnitAddCircle t _ χ) :
    @ContinuousAddMonoidHom G UnitAddCircle _ _ t _ :=
  @ContinuousAddMonoidHom.mk G UnitAddCircle _ _ t _ χ hχ
/-- Quasi-convexity is preserved when refining a topology (`t₁ ≤ t₂`). -/
theorem isQuasiConvex_of_le {G : Type u} [AddCommGroup G] {t₁ t₂ : TopologicalSpace G}
    (h : t₁ ≤ t₂) {U : Set G} (hU : @IsQuasiConvex G _ t₂ U) : @IsQuasiConvex G _ t₁ U := by
  rw [@isQuasiConvex_iff_subset G _ t₁]; intro x hx
  rw [@isQuasiConvex_iff_subset G _ t₂] at hU; refine hU fun χ hχ ↦ hx (mkChar t₁ (charHom χ)
    (@Continuous.comp _ _ _ t₁ t₂ _ id (charHom χ) (@charCont G _ t₂ χ)
      ((@continuous_id_iff_le G t₁ t₂).mpr h))) hχ
/-- Two topologies on `G` with the same continuous characters have the same quasi-convex sets. -/
theorem isQuasiConvex_congr_chars {G : Type u} [AddCommGroup G] {t₁ t₂ : TopologicalSpace G}
    (h : ∀ χ : G →+ UnitAddCircle,
      @Continuous G UnitAddCircle t₁ _ χ ↔ @Continuous G UnitAddCircle t₂ _ χ) {U : Set G} :
    @IsQuasiConvex G _ t₁ U ↔ @IsQuasiConvex G _ t₂ U := by
  have himp : ∀ {s₁ s₂ : TopologicalSpace G}, (∀ χ : G →+ UnitAddCircle,
      @Continuous G UnitAddCircle s₁ _ χ ↔ @Continuous G UnitAddCircle s₂ _ χ) →
      @IsQuasiConvex G _ s₁ U → @IsQuasiConvex G _ s₂ U := fun {s₁ s₂} hs hU ↦ by
    rw [@isQuasiConvex_iff_subset G _ s₂]; intro x hx
    rw [@isQuasiConvex_iff_subset G _ s₁] at hU
    exact hU fun χ hχ ↦ hx (mkChar s₂ (charHom χ) ((hs _).mp (@charCont G _ s₁ χ))) hχ
  exact ⟨himp h, himp fun χ ↦ (h χ).symm⟩
end QuasiConvexComparison

/-! ### Locally Quasi-Convex Groups and Permanence -/

/-- A topological abelian group `G` is **locally quasi-convex** if every neighborhood of `0`
contains a quasi-convex neighborhood of `0`. -/
@[mk_iff]
class IsLocallyQuasiConvex (G : Type u) [AddCommGroup G] [TopologicalSpace G] : Prop where
  /-- Every zero neighborhood contains a quasi-convex zero neighborhood. -/
  nhds_zero_basis_isQuasiConvex : ∀ U ∈ 𝓝 (0 : G), ∃ V ∈ 𝓝 (0 : G), V ⊆ U ∧ IsQuasiConvex V

section LocallyQuasiConvex
private lemma exists_nat_one_div_four_mul_le {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 / (4 * (m : ℝ)) ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (4 * ε)); refine ⟨max m₀ 1, le_max_right m₀ 1, ?_⟩
  have hm_pos : (0 : ℝ) < ((max m₀ 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := lt_of_lt_of_le hm₀ (Nat.cast_le.mpr (le_max_left m₀ 1))
  rw [div_lt_iff₀ (by positivity)] at h1; rw [div_le_iff₀ (by positivity)]; linarith only [h1]
/-- Basis characterization of `IsLocallyQuasiConvex`. -/
theorem isLocallyQuasiConvex_iff_hasBasis (G : Type u) [AddCommGroup G] [TopologicalSpace G] :
    IsLocallyQuasiConvex G ↔
      (𝓝 (0 : G)).HasBasis (fun V : Set G ↦ V ∈ 𝓝 (0 : G) ∧ IsQuasiConvex V) id := by
  rw [isLocallyQuasiConvex_iff, Filter.hasBasis_self]
  exact ⟨fun h U hU ↦ let ⟨V, a, b, c⟩ := h U hU; ⟨V, a, c, b⟩,
    fun h U hU ↦ let ⟨V, a, b, c⟩ := h U hU; ⟨V, a, c, b⟩⟩
/-- Character continuity criterion: `χ : G →+ UnitAddCircle` is continuous if
`χ ⁻¹' UnitAddCircle.polarBall ∈ 𝓝 0`. -/
theorem continuous_char_of_polarBall_mem_nhds {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (χ : G →+ UnitAddCircle)
    (h : χ ⁻¹' UnitAddCircle.polarBall ∈ 𝓝 (0 : G)) : Continuous χ := by
  refine continuous_of_continuousAt_zero χ ?_
  rw [ContinuousAt, map_zero, UnitAddCircle.nhds_zero_hasBasis_norm_le.tendsto_right_iff]
  intro ε hε; obtain ⟨m, hm1, hm_le⟩ := exists_nat_one_div_four_mul_le hε
  refine Filter.mem_of_superset ((Filter.biInter_finset_mem (Finset.Icc 1 m)).mpr fun j _ ↦
    (continuous_nsmul j).continuousAt.preimage_mem_nhds (by simpa [nsmul_zero] using h))
    fun x hx ↦ ((UnitAddCircle.forall_nsmul_mem_polarBall_iff hm1).mp fun j hj ↦ by
      rw [← map_nsmul]; exact Set.mem_iInter₂.mp hx j hj).trans hm_le
/-- A `T1Space` locally quasi-convex abelian group separates nonzero points from `0`. -/
theorem IsLocallyQuasiConvex.exists_continuousChar_ne_zero {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] [T1Space G] [IsLocallyQuasiConvex G] {x : G} (hx : x ≠ 0) :
    ∃ χ : G →ₜ+ UnitAddCircle, χ x ≠ 0 := by
  obtain ⟨V, _, hVsub, hVqc⟩ := IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex _
    (isClosed_singleton.isOpen_compl.mem_nhds (Set.mem_compl_singleton_iff.mpr hx.symm))
  have hxV : x ∉ V := fun h ↦ hVsub h rfl
  rw [← hVqc, mem_prepolar_iff] at hxV; push Not at hxV; rcases hxV with ⟨χ, _, hχx⟩
  exact ⟨χ, fun h0 ↦ hχx (h0 ▸ UnitAddCircle.zero_mem_polarBall)⟩
/-- A `T1Space` locally quasi-convex abelian group has point-separating continuous characters. -/
theorem IsLocallyQuasiConvex.exists_continuousChar_ne_of_ne {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] [T1Space G] [IsLocallyQuasiConvex G] {x y : G} (hxy : x ≠ y) :
    ∃ χ : G →ₜ+ UnitAddCircle, χ x ≠ χ y := by
  obtain ⟨χ, hχ⟩ := IsLocallyQuasiConvex.exists_continuousChar_ne_zero (sub_ne_zero.mpr hxy)
  exact ⟨χ, fun h ↦ hχ (by rw [map_sub, h, sub_self])⟩
/-- Every discrete abelian group is locally quasi-convex. -/
theorem IsLocallyQuasiConvex.of_discreteTopology (G : Type u) [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] : IsLocallyQuasiConvex G := by
  refine ⟨fun U hU ↦ ⟨{0}, (isOpen_discrete _).mem_nhds rfl,
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU), ?_⟩⟩
  rw [isQuasiConvex_iff_subset]; intro x hx; rw [Set.mem_singleton_iff]; by_contra hx0
  obtain ⟨χ₀, hχ₀⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero hx0
  obtain ⟨n, _, hn⟩ := UnitAddCircle.exists_nsmul_norm_ge_one_third hχ₀
  have hball := hx ⟨n • χ₀, continuous_of_discreteTopology⟩ fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy, map_zero]; exact UnitAddCircle.zero_mem_polarBall
  change ‖n • χ₀ x‖ ≤ 1 / 4 at hball; linarith only [hn, hball]
/-- Local quasi-convexity pulls back along a continuous inducing additive homomorphism. -/
theorem IsLocallyQuasiConvex.of_isInducing {G : Type u} {H : Type v} [AddCommGroup G]
    [TopologicalSpace G] [AddCommGroup H] [TopologicalSpace H] (f : G →+ H) (hf : Continuous f)
    (hind : IsInducing f) [IsLocallyQuasiConvex H] : IsLocallyQuasiConvex G := by
  refine ⟨fun U hU ↦ ?_⟩; rw [hind.nhds_eq_comap, map_zero] at hU
  rcases mem_comap.mp hU with ⟨W, hW, hWU⟩
  obtain ⟨W', hW', hW'W, hW'qc⟩ := IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex W hW
  exact ⟨f ⁻¹' W', hf.continuousAt.preimage_mem_nhds (by simpa [map_zero] using hW'),
    (Set.preimage_mono hW'W).trans hWU,
    isQuasiConvex_preimage_continuousAddMonoidHom ⟨f, hf⟩ hW'qc⟩
/-- Local quasi-convexity pulls back across a topological additive group isomorphism. -/
theorem IsLocallyQuasiConvex.of_continuousAddEquiv {G : Type u} {H : Type v} [AddCommGroup G]
    [TopologicalSpace G] [AddCommGroup H] [TopologicalSpace H] (e : G ≃ₜ+ H)
    [IsLocallyQuasiConvex H] : IsLocallyQuasiConvex G :=
  IsLocallyQuasiConvex.of_isInducing e.toAddMonoidHom e.continuous_toFun
    e.toHomeomorph.isEmbedding.isInducing
/-- Every subgroup of a locally quasi-convex group is locally quasi-convex. -/
theorem IsLocallyQuasiConvex.addSubgroup {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [IsLocallyQuasiConvex G] (S : AddSubgroup G) : IsLocallyQuasiConvex S :=
  IsLocallyQuasiConvex.of_isInducing S.subtype continuous_subtype_val IsInducing.subtypeVal
/-- Instance version of `IsLocallyQuasiConvex.addSubgroup`. -/
instance instIsLocallyQuasiConvexAddSubgroup {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [IsLocallyQuasiConvex G] (S : AddSubgroup G) : IsLocallyQuasiConvex S :=
  IsLocallyQuasiConvex.addSubgroup S
/-- Binary product of locally quasi-convex groups is locally quasi-convex. -/
theorem IsLocallyQuasiConvex.prod {G : Type u} {H : Type v} [AddCommGroup G] [TopologicalSpace G]
    [IsLocallyQuasiConvex G] [AddCommGroup H] [TopologicalSpace H] [IsLocallyQuasiConvex H] :
    IsLocallyQuasiConvex (G × H) := by
  refine ⟨fun U hU ↦ ?_⟩; rw [nhds_prod_eq] at hU
  rcases Filter.mem_prod_iff.mp hU with ⟨U₁, hU₁, U₂, hU₂, hUsub⟩
  obtain ⟨V₁, hV₁, hV₁U₁, hV₁qc⟩ := IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex U₁ hU₁
  obtain ⟨V₂, hV₂, hV₂U₂, hV₂qc⟩ := IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex U₂ hU₂
  refine ⟨V₁ ×ˢ V₂, (nhds_prod_eq (x := (0 : G)) (y := (0 : H))).symm ▸
      Filter.prod_mem_prod hV₁ hV₂, (Set.prod_mono hV₁U₁ hV₂U₂).trans hUsub, ?_⟩
  rw [show V₁ ×ˢ V₂ = (ContinuousAddMonoidHom.fst G H) ⁻¹' V₁ ∩
    (ContinuousAddMonoidHom.snd G H) ⁻¹' V₂ by ext p; simp]
  exact isQuasiConvex_inter (isQuasiConvex_preimage_continuousAddMonoidHom _ hV₁qc)
    (isQuasiConvex_preimage_continuousAddMonoidHom _ hV₂qc)
/-- Instance version of `IsLocallyQuasiConvex.prod`. -/
instance instIsLocallyQuasiConvexProd {G : Type u} {H : Type v} [AddCommGroup G]
    [TopologicalSpace G] [IsLocallyQuasiConvex G] [AddCommGroup H] [TopologicalSpace H]
    [IsLocallyQuasiConvex H] : IsLocallyQuasiConvex (G × H) := IsLocallyQuasiConvex.prod
/-- Arbitrary product of locally quasi-convex groups is locally quasi-convex. -/
theorem IsLocallyQuasiConvex.pi {ι : Type u} {G : ι → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsLocallyQuasiConvex (G i)] :
    IsLocallyQuasiConvex (∀ i, G i) := by
  classical
  refine ⟨fun U hU ↦ ?_⟩; rw [nhds_pi, Filter.mem_pi] at hU
  rcases hU with ⟨I, hI, t, ht, htU⟩
  choose V hV_nhds hVt hV_qc using fun i : ι ↦
    IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex (t i) (ht i)
  refine ⟨⋂ i : hI.toFinset, (⟨Pi.evalAddMonoidHom G i.1, continuous_apply i.1⟩ :
      (∀ j, G j) →ₜ+ G i.1) ⁻¹' V i.1, Filter.iInter_mem.mpr fun i ↦
      (continuous_apply i.1).continuousAt.preimage_mem_nhds (hV_nhds i.1),
    fun f hf ↦ htU fun i hi ↦ hVt i (Set.mem_iInter.mp hf ⟨i, hI.mem_toFinset.mpr hi⟩),
    isQuasiConvex_iInter fun i ↦ isQuasiConvex_preimage_continuousAddMonoidHom _ (hV_qc i.1)⟩
/-- Instance version of `IsLocallyQuasiConvex.pi`. -/
instance instIsLocallyQuasiConvexPi {ι : Type u} {G : ι → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsLocallyQuasiConvex (G i)] :
    IsLocallyQuasiConvex (∀ i, G i) := IsLocallyQuasiConvex.pi
/-- `UnitAddCircle.polarBall` is quasi-convex in `UnitAddCircle`. -/
theorem isQuasiConvex_polarBall : IsQuasiConvex UnitAddCircle.polarBall :=
  (isQuasiConvex_iff_subset _).mpr fun _ ht ↦
    ht (ContinuousAddMonoidHom.id UnitAddCircle) fun _ hx ↦ hx
/-- `UnitAddCircle` is locally quasi-convex. -/
theorem IsLocallyQuasiConvex.unitAddCircle : IsLocallyQuasiConvex UnitAddCircle := by
  refine ⟨fun U hU ↦ ?_⟩
  rcases UnitAddCircle.nhds_zero_hasBasis_norm_le.mem_iff.mp hU with ⟨ε, hε, hεU⟩
  obtain ⟨m, hm1, hm_le⟩ := exists_nat_one_div_four_mul_le hε
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  refine ⟨{t : UnitAddCircle | ‖t‖ ≤ 1 / (4 * (m : ℝ))},
    UnitAddCircle.nhds_zero_hasBasis_norm_le.mem_of_mem (by positivity),
    fun _ ht ↦ hεU (ht.trans hm_le), ?_⟩
  have heq : {t : UnitAddCircle | ‖t‖ ≤ 1 / (4 * (m : ℝ))} = ⋂ j : Finset.Icc 1 m,
      (AddCircle.zsmulContinuousAddMonoidHom 1 (j.1 : ℤ)) ⁻¹' UnitAddCircle.polarBall := by
    rw [← UnitAddCircle.iInter_nsmul_preimage_polarBall hm1]; ext t; simp [natCast_zsmul]
  exact heq ▸ isQuasiConvex_iInter fun j ↦
    isQuasiConvex_preimage_continuousAddMonoidHom _ isQuasiConvex_polarBall
/-- Instance version of `IsLocallyQuasiConvex.unitAddCircle`. -/
instance instIsLocallyQuasiConvexUnitAddCircle : IsLocallyQuasiConvex UnitAddCircle :=
  IsLocallyQuasiConvex.unitAddCircle
/-- Closed symmetric intervals `[-r, r]` (`r ≥ 0`) are quasi-convex in `ℝ`. -/
theorem isQuasiConvex_Icc_neg_self {r : ℝ} (hr : 0 ≤ r) : IsQuasiConvex (Set.Icc (-r) r) := by
  rw [isQuasiConvex_iff_subset]; intro x hx; by_contra hx_not
  have hrx : r < |x| := by
    rw [Set.mem_Icc] at hx_not; rcases lt_or_ge x (-r) with hlt | hge
    exacts [lt_of_lt_of_le (by linarith) (neg_le_abs x),
      (lt_of_not_ge fun h ↦ hx_not ⟨hge, h⟩).trans_le (le_abs_self x)]
  have hpos : 0 < r + |x| := by linarith
  let c : ℝ := 1 / (2 * (r + |x|)); have hc_pos : 0 < c := by positivity
  have hcr : c * r ≤ 1 / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hcx_le : c * |x| ≤ 1 / 2 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hcx_lt : 1 / 4 < c * |x| := by
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  let χ : ℝ →ₜ+ UnitAddCircle := ⟨AddMonoidHom.mk' (fun t ↦ ((c * t : ℝ) : UnitAddCircle))
    fun a b ↦ by rw [mul_add, AddCircle.coe_add],
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_id)⟩
  have hball : ‖((c * x : ℝ) : UnitAddCircle)‖ ≤ 1 / 4 := hx χ fun t ht ↦ by
    have hct : |c * t| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos hc_pos]; exact
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hc_pos.le).trans hcr
    change ‖((c * t : ℝ) : UnitAddCircle)‖ ≤ 1 / 4
    rwa [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by simpa using hct.trans (by norm_num))]
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
    (by simpa [abs_mul, abs_of_pos hc_pos] using hcx_le), abs_mul, abs_of_pos hc_pos] at hball
  linarith only [hcx_lt, hball]
/-- `ℝ` is locally quasi-convex. -/
theorem IsLocallyQuasiConvex.real : IsLocallyQuasiConvex ℝ := by
  refine ⟨fun U hU ↦ ?_⟩; rcases Metric.nhds_basis_closedBall.mem_iff.mp hU with ⟨r, hr, hrU⟩
  have heq : Metric.closedBall (0 : ℝ) r = Set.Icc (-r) r := by rw [Real.closedBall_eq_Icc]; simp
  exact ⟨Set.Icc (-r) r, heq ▸ Metric.closedBall_mem_nhds 0 hr, heq ▸ hrU,
    isQuasiConvex_Icc_neg_self hr.le⟩
/-- Instance version of `IsLocallyQuasiConvex.real`. -/
instance instIsLocallyQuasiConvexReal : IsLocallyQuasiConvex ℝ := IsLocallyQuasiConvex.real
/-- Every precompact Hausdorff abelian group is locally quasi-convex. -/
theorem IsLocallyQuasiConvex.of_isPrecompact {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [IsPrecompact G] : IsLocallyQuasiConvex G :=
  IsLocallyQuasiConvex.of_isInducing ⟨⟨fun g (χ : PointwiseAddCharacterGroup G) ↦ χ.1 g,
      funext fun χ ↦ χ.2.1⟩, fun _ _ ↦ funext fun χ ↦ χ.2.2 _ _⟩
    (continuous_pi fun χ ↦ χ.1.continuous)
    ((PointwiseContinuousMap.isInducing_coeFn.comp IsInducing.subtypeVal).comp
      (isEmbedding_evalAddCharacterHom_of_isPrecompact G).isInducing)
/-- Zero-neighborhood basis of an infimum of `AddGroupTopology` structures. -/
theorem mem_nhds_zero_sInf_iff {G : Type u} [AddCommGroup G] (S : Set (AddGroupTopology G))
    (U : Set G) :
    U ∈ @nhds G (sInf S).toTopologicalSpace 0 ↔
      ∃ F : Finset (AddGroupTopology G), (F : Set (AddGroupTopology G)) ⊆ S ∧
        ∃ V : AddGroupTopology G → Set G,
          (∀ t ∈ F, V t ∈ @nhds G t.toTopologicalSpace 0) ∧ (⋂ t ∈ F, V t) ⊆ U := by
  classical
  have hnhds : @nhds G (sInf S).toTopologicalSpace 0 =
      ⨅ t : S, @nhds G t.1.toTopologicalSpace 0 := by
    rw [AddGroupTopology.toTopologicalSpace_sInf, nhds_sInf, iInf_image]
    exact le_antisymm (le_iInf fun t ↦ iInf₂_le t.1 t.2)
      (le_iInf₂ fun b hb ↦ iInf_le (fun t : S ↦ @nhds G t.1.toTopologicalSpace 0) ⟨b, hb⟩)
  rw [hnhds]; refine ⟨fun hmem ↦ ?_, fun ⟨F, hFS, V, hV, hVU⟩ ↦ Filter.mem_of_superset
    (Filter.mem_iInf_of_iInter (F.finite_toSet.preimage Subtype.coe_injective.injOn)
      (fun i ↦ hV i.1.1 i.2) Subset.rfl) fun x hx ↦
    hVU (Set.mem_iInter₂.mpr fun t ht ↦ Set.mem_iInter.mp hx ⟨⟨t, hFS ht⟩, ht⟩)⟩
  rcases Filter.mem_iInf.mp hmem with ⟨I, hI, V, hV, rfl⟩
  refine ⟨hI.toFinset.image Subtype.val, fun t ht ↦ ?_, fun t ↦ if ht : t ∈ S then
      if hti : ⟨t, ht⟩ ∈ I then V ⟨⟨t, ht⟩, hti⟩ else Set.univ else Set.univ,
    fun t _ ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp ht) with ⟨⟨_, ht'⟩, _, rfl⟩; exact ht'
  · dsimp only; split_ifs with ht hti; exacts [hV ⟨⟨t, ht⟩, hti⟩, univ_mem, univ_mem]
  · rw [Set.mem_iInter]; intro i; simpa [i.1.2, i.2] using Set.mem_iInter₂.mp hx i.1.1
      (Finset.mem_image.mpr ⟨i.1, hI.mem_toFinset.mpr i.2, rfl⟩)
/-- An infimum of locally quasi-convex `AddGroupTopology` structures is locally quasi-convex. -/
theorem isLocallyQuasiConvex_sInf {G : Type u} [AddCommGroup G] {S : Set (AddGroupTopology G)}
    (hS : ∀ t ∈ S, @IsLocallyQuasiConvex G _ t.toTopologicalSpace) :
    @IsLocallyQuasiConvex G _ (sInf S).toTopologicalSpace := by
  classical
  refine @IsLocallyQuasiConvex.mk G _ (sInf S).toTopologicalSpace fun U hU ↦ ?_
  rcases (mem_nhds_zero_sInf_iff S U).mp hU with ⟨F, hFS, V, hV, hVU⟩
  choose W hW_nhds hWV hW_qc using fun t : F ↦
    @IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex G _ t.1.toTopologicalSpace
      (hS t.1 (hFS t.2)) (V t.1) (hV t.1 t.2)
  refine ⟨⋂ t : F, W t, Filter.iInter_mem.mpr fun t ↦ @nhds_mono G _ _ 0
      (AddGroupTopology.toTopologicalSpace_le.mpr (sInf_le (hFS t.2))) (W t) (hW_nhds t),
    fun x hx ↦ hVU (Set.mem_iInter₂.mpr fun t ht ↦ hWV ⟨t, ht⟩ (Set.mem_iInter.mp hx ⟨t, ht⟩)),
    @isQuasiConvex_iInter G _ (sInf S).toTopologicalSpace F W fun t ↦ isQuasiConvex_of_le
      (AddGroupTopology.toTopologicalSpace_le.mpr (sInf_le (hFS t.2))) (hW_qc t)⟩
/-- Indexed infima of locally quasi-convex `AddGroupTopology` structures are locally
quasi-convex. -/
theorem isLocallyQuasiConvex_iInf {G : Type u} [AddCommGroup G] {ι : Sort*}
    {s : ι → AddGroupTopology G} (hs : ∀ i, @IsLocallyQuasiConvex G _ (s i).toTopologicalSpace) :
    @IsLocallyQuasiConvex G _ (⨅ i, s i).toTopologicalSpace :=
  (@sInf_range (AddGroupTopology G) ι _ s) ▸
    isLocallyQuasiConvex_sInf (Set.forall_mem_range.mpr hs)
/-- The meet of two locally quasi-convex `AddGroupTopology` structures is locally quasi-convex. -/
theorem isLocallyQuasiConvex_inf {G : Type u} [AddCommGroup G] {s₁ s₂ : AddGroupTopology G}
    (h₁ : @IsLocallyQuasiConvex G _ s₁.toTopologicalSpace)
    (h₂ : @IsLocallyQuasiConvex G _ s₂.toTopologicalSpace) :
    @IsLocallyQuasiConvex G _ (s₁ ⊓ s₂).toTopologicalSpace :=
  (@sInf_pair (AddGroupTopology G) _ _ s₁ s₂).symm ▸
    isLocallyQuasiConvex_sInf fun _ ht ↦ by rcases ht with rfl | rfl <;> assumption
end LocallyQuasiConvex

/-! ### Bohr Topology and Compatible Locally Quasi-Convex Topologies -/

section InducedHelpers
private lemma isPrecompact_induced_pi {G : Type u} {ι : Type w} [AddCommGroup G]
    (f : G →+ (ι → UnitAddCircle)) :
    @IsPrecompact G _ (TopologicalSpace.induced f inferInstance)
      (isTopologicalAddGroup_induced f) := by
  let _ := TopologicalSpace.induced f inferInstance; have _ := isTopologicalAddGroup_induced f
  exact IsPrecompact.of_isInducing f ⟨rfl⟩ (IsPrecompact.of_compactSpace _)
private lemma continuous_id_of_nhds_zero_le {G : Type u} [AddCommGroup G]
    (ν₁ ν₂ : AddGroupTopology G)
    (h : @nhds G ν₂.toTopologicalSpace 0 ≤ @nhds G ν₁.toTopologicalSpace 0) :
    @Continuous G G ν₂.toTopologicalSpace ν₁.toTopologicalSpace id :=
  (@continuous_iff_continuousAt G G ν₂.toTopologicalSpace ν₁.toTopologicalSpace).mpr fun x ↦ by
    change @nhds G ν₂.toTopologicalSpace x ≤ @nhds G ν₁.toTopologicalSpace x
    rw [← @map_add_left_nhds_zero G ν₂.toTopologicalSpace _ ν₂.toIsTopologicalAddGroup x,
      ← @map_add_left_nhds_zero G ν₁.toTopologicalSpace _ ν₁.toIsTopologicalAddGroup x]
    exact Filter.map_mono h
end InducedHelpers

section BohrTopology
variable (G : Type u) [AddCommGroup G] [t : TopologicalSpace G]
/-- Package `[TopologicalSpace G]` `[IsTopologicalAddGroup G]` as an `AddGroupTopology G`. -/
def origAddGroupTopology [h : IsTopologicalAddGroup G] : AddGroupTopology G := ⟨t, h⟩
/-- The underlying `TopologicalSpace` of `origAddGroupTopology G` equals `t`. -/
@[simp] theorem origAddGroupTopology_toTopologicalSpace [h : IsTopologicalAddGroup G] :
    (origAddGroupTopology G).toTopologicalSpace = t := rfl
/-- Evaluation map from `G` into `(G →ₜ+ UnitAddCircle) → UnitAddCircle`. -/
def evalContinuousChar : G →+ ((G →ₜ+ UnitAddCircle) → UnitAddCircle) where
  toFun g χ := χ g
  map_zero' := funext fun χ ↦ map_zero χ
  map_add' _ _ := funext fun χ ↦ map_add χ _ _
/-- Evaluation of `evalContinuousChar G` at `g` and `χ`. -/
@[simp, grind =] theorem evalContinuousChar_apply (g : G) (χ : G →ₜ+ UnitAddCircle) :
    evalContinuousChar G g χ = χ g := rfl
/-- The **Bohr group topology** on `(G, t)`, induced by all `t`-continuous characters. -/
def bohrAddGroupTopology : AddGroupTopology G :=
  ⟨TopologicalSpace.induced (evalContinuousChar G) inferInstance,
    isTopologicalAddGroup_induced (evalContinuousChar G)⟩
/-- Definitional unfolding of `TopologicalAddGroup.bohrAddGroupTopology`. -/
theorem bohrAddGroupTopology_def :
    bohrAddGroupTopology G = ⟨TopologicalSpace.induced (evalContinuousChar G) inferInstance,
      isTopologicalAddGroup_induced (evalContinuousChar G)⟩ := rfl
/-- The underlying `TopologicalSpace` of `bohrAddGroupTopology G`. -/
@[simp] theorem bohrAddGroupTopology_toTopologicalSpace :
    (bohrAddGroupTopology G).toTopologicalSpace =
      TopologicalSpace.induced (evalContinuousChar G) inferInstance := rfl
/-- The original topology `t` is finer than `bohrAddGroupTopology G`. -/
theorem toTopologicalSpace_le_bohrAddGroupTopology :
    t ≤ (bohrAddGroupTopology G).toTopologicalSpace :=
  continuous_id_iff_le.mp <| continuous_induced_rng.mpr (continuous_pi fun χ ↦ χ.continuous)
/-- `origAddGroupTopology G ≤ bohrAddGroupTopology G` in Mathlib's `AddGroupTopology` order. -/
theorem origAddGroupTopology_le_bohrAddGroupTopology [IsTopologicalAddGroup G] :
    origAddGroupTopology G ≤ bohrAddGroupTopology G :=
  toTopologicalSpace_le_bohrAddGroupTopology G
/-- Continuity into `bohrAddGroupTopology G` iff continuous after composing with characters. -/
theorem continuous_of_bohrAddGroupTopology_iff {X : Type v} [tX : TopologicalSpace X]
    {f : X → G} :
    @Continuous X G tX (bohrAddGroupTopology G).toTopologicalSpace f ↔
      ∀ χ : G →ₜ+ UnitAddCircle, Continuous (fun x ↦ χ (f x)) := by
  rw [bohrAddGroupTopology_toTopologicalSpace,
    @continuous_induced_rng G ((G →ₜ+ UnitAddCircle) → UnitAddCircle) X
      (evalContinuousChar G) f inferInstance tX, continuous_pi_iff]; rfl
/-- A homomorphism `χ : G →+ UnitAddCircle` is `bohrAddGroupTopology G`-continuous iff it is
`t`-continuous. -/
theorem continuous_char_bohrAddGroupTopology_iff [IsTopologicalAddGroup G]
    (χ : G →+ UnitAddCircle) :
    @Continuous G UnitAddCircle (bohrAddGroupTopology G).toTopologicalSpace _ χ ↔
      @Continuous G UnitAddCircle t _ χ := ⟨fun hχ ↦ by
    have hmem : χ ⁻¹' UnitAddCircle.polarBall ∈
        @nhds G (bohrAddGroupTopology G).toTopologicalSpace 0 :=
      @ContinuousAt.preimage_mem_nhds _ _ (bohrAddGroupTopology G).toTopologicalSpace _ χ 0
        UnitAddCircle.polarBall (@Continuous.continuousAt _ _
          (bohrAddGroupTopology G).toTopologicalSpace _ χ 0 hχ)
        (by rw [map_zero]; exact UnitAddCircle.nhds_zero_polarBall)
    rw [bohrAddGroupTopology_toTopologicalSpace, @nhds_induced] at hmem
    rcases Filter.mem_comap.mp hmem with ⟨W, hW, hWsub⟩
    rw [map_zero, nhds_pi, Filter.mem_pi] at hW; rcases hW with ⟨I, hI, u, hu, huW⟩
    exact continuous_char_of_polarBall_mem_nhds χ (Filter.mem_of_superset
      ((Filter.biInter_mem hI).mpr fun ψ _ ↦
        (@charCont G _ t ψ).continuousAt.preimage_mem_nhds (by simpa [map_zero] using hu ψ))
      fun g hg ↦ hWsub <| huW fun ψ hψ ↦ Set.mem_iInter₂.mp hg ψ hψ),
  fun hχ ↦ @Continuous.comp _ _ _ (bohrAddGroupTopology G).toTopologicalSpace _ _
    (evalContinuousChar G) (fun p ↦ p (mkChar t χ hχ)) (continuous_apply (mkChar t χ hχ))
    (@continuous_induced_dom _ _ (evalContinuousChar G) inferInstance)⟩
/-- `bohrAddGroupTopology G` is always precompact. -/
theorem isPrecompact_bohrAddGroupTopology :
    @IsPrecompact G _ (bohrAddGroupTopology G).toTopologicalSpace
      (bohrAddGroupTopology G).toIsTopologicalAddGroup :=
  isPrecompact_induced_pi (evalContinuousChar G)
/-- `bohrAddGroupTopology G` is always locally quasi-convex. -/
theorem isLocallyQuasiConvex_bohrAddGroupTopology :
    @IsLocallyQuasiConvex G _ (bohrAddGroupTopology G).toTopologicalSpace := by
  refine @IsLocallyQuasiConvex.mk G _ (bohrAddGroupTopology G).toTopologicalSpace fun U hU ↦ ?_
  rw [bohrAddGroupTopology_toTopologicalSpace, @nhds_induced] at hU
  rcases Filter.mem_comap.mp hU with ⟨W, hW, hWU⟩
  rw [map_zero, nhds_pi, Filter.mem_pi] at hW; rcases hW with ⟨I, hI, u, hu, huW⟩
  choose v hv_nhds hvu hv_qc using fun ψ : G →ₜ+ UnitAddCircle ↦
    IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex (u ψ) (hu ψ)
  let ψbohr : ∀ ψ : hI.toFinset, @ContinuousAddMonoidHom G UnitAddCircle _ _
      (bohrAddGroupTopology G).toTopologicalSpace _ := fun ψ ↦
    mkChar (bohrAddGroupTopology G).toTopologicalSpace (charHom ψ.1) <|
      @Continuous.comp _ _ _ (bohrAddGroupTopology G).toTopologicalSpace _ _
        (evalContinuousChar G) (fun p ↦ p ψ.1) (continuous_apply ψ.1)
        (@continuous_induced_dom _ _ (evalContinuousChar G) inferInstance)
  refine ⟨⋂ ψ : hI.toFinset, (ψbohr ψ) ⁻¹' v ψ.1, Filter.iInter_mem.mpr fun ψ ↦
      @ContinuousAt.preimage_mem_nhds _ _ (bohrAddGroupTopology G).toTopologicalSpace _
        (ψbohr ψ) 0 (v ψ.1) (@Continuous.continuousAt _ _
          (bohrAddGroupTopology G).toTopologicalSpace _ (ψbohr ψ) 0 (@charCont G _ _ (ψbohr ψ)))
        (by simpa [map_zero] using hv_nhds ψ.1),
    fun g hg ↦ hWU <| huW fun ψ hψ ↦ hvu ψ (Set.mem_iInter.mp hg ⟨ψ, hI.mem_toFinset.mpr hψ⟩),
    @isQuasiConvex_iInter G _ (bohrAddGroupTopology G).toTopologicalSpace hI.toFinset _ fun ψ ↦
      @isQuasiConvex_preimage_continuousAddMonoidHom _ _
        (bohrAddGroupTopology G).toTopologicalSpace _ _ _ (ψbohr ψ) _ (hv_qc ψ.1)⟩
/-- If `(G, t)` is `T1Space` and locally quasi-convex, `bohrAddGroupTopology G` is Hausdorff. -/
theorem t2Space_bohrAddGroupTopology [T1Space G] [IsLocallyQuasiConvex G] :
    @T2Space G (bohrAddGroupTopology G).toTopologicalSpace :=
  @Topology.IsEmbedding.t2Space G ((G →ₜ+ UnitAddCircle) → UnitAddCircle)
    (bohrAddGroupTopology G).toTopologicalSpace inferInstance inferInstance (evalContinuousChar G)
    (@Topology.IsEmbedding.mk G ((G →ₜ+ UnitAddCircle) → UnitAddCircle)
      (bohrAddGroupTopology G).toTopologicalSpace inferInstance (evalContinuousChar G)
      (@Topology.IsInducing.mk G ((G →ₜ+ UnitAddCircle) → UnitAddCircle)
        (bohrAddGroupTopology G).toTopologicalSpace inferInstance (evalContinuousChar G) rfl)
      fun _ _ hxy ↦ by_contra fun hne ↦
        let ⟨χ, hχ⟩ := IsLocallyQuasiConvex.exists_continuousChar_ne_of_ne hne
        hχ (congrFun hxy χ))
end BohrTopology

section BohrComparison
private lemma isInducing_evalChar_of_isPrecompact (G : Type u) [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [IsPrecompact G] :
    IsInducing (evalContinuousChar G) := by
  let e : (G →ₜ+ UnitAddCircle) ≃ PointwiseAddCharacterGroup G :=
    ⟨PointwiseAddCharacterGroup.ofContinuousAddMonoidHom,
     PointwiseAddCharacterGroup.toContinuousAddMonoidHom,
     PointwiseAddCharacterGroup.toContinuousAddMonoidHom_ofContinuousAddMonoidHom,
     PointwiseAddCharacterGroup.ofContinuousAddMonoidHom_toContinuousAddMonoidHom⟩
  exact (Homeomorph.piCongrLeft (Y := fun _ ↦ UnitAddCircle) e).symm.isInducing.comp
    ((PointwiseContinuousMap.isInducing_coeFn.comp IsInducing.subtypeVal).comp
      (isEmbedding_evalAddCharacterHom_of_isPrecompact G).isInducing)
/-- Sandwich lemma: if `s₁ ≤ ν ≤ s₂` and `s₁, s₂` are compatible with `t`, so is `ν`. -/
theorem compatible_char_of_between {G : Type u} [AddCommGroup G] [t : TopologicalSpace G]
    {s₁ s₂ ν : AddGroupTopology G} (h₁ : s₁ ≤ ν) (h₂ : ν ≤ s₂)
    (hs₁ : ∀ χ : G →+ UnitAddCircle,
      @Continuous G UnitAddCircle s₁.toTopologicalSpace _ χ ↔ @Continuous G UnitAddCircle t _ χ)
    (hs₂ : ∀ χ : G →+ UnitAddCircle,
      @Continuous G UnitAddCircle s₂.toTopologicalSpace _ χ ↔ @Continuous G UnitAddCircle t _ χ) :
    ∀ χ : G →+ UnitAddCircle,
      @Continuous G UnitAddCircle ν.toTopologicalSpace _ χ ↔
        @Continuous G UnitAddCircle t _ χ := fun χ ↦
  ⟨fun hν ↦ (hs₁ χ).mp (@Continuous.comp _ _ _ s₁.toTopologicalSpace ν.toTopologicalSpace _ id χ
      hν ((@continuous_id_iff_le G _ _).mpr h₁)),
   fun ht ↦ @Continuous.comp _ _ _ ν.toTopologicalSpace s₂.toTopologicalSpace _ id χ
      ((hs₂ χ).mpr ht) ((@continuous_id_iff_le G _ _).mpr h₂)⟩
/-- **Uniqueness of precompact compatible Hausdorff topologies**. -/
theorem isPrecompact_eq_bohrAddGroupTopology {G : Type u} [AddCommGroup G]
    [t : TopologicalSpace G] {ν : AddGroupTopology G} (ht2 : @T2Space G ν.toTopologicalSpace)
    (hpre : @IsPrecompact G _ ν.toTopologicalSpace ν.toIsTopologicalAddGroup)
    (hchar : ∀ χ : G →+ UnitAddCircle,
      @Continuous G UnitAddCircle ν.toTopologicalSpace _ χ ↔ @Continuous G UnitAddCircle t _ χ) :
    ν = bohrAddGroupTopology G := by
  have hindν := @isInducing_evalChar_of_isPrecompact G _ ν.toTopologicalSpace
    ν.toIsTopologicalAddGroup ht2 hpre
  let e : (G →ₜ+ UnitAddCircle) ≃
      (@ContinuousAddMonoidHom G UnitAddCircle _ _ ν.toTopologicalSpace _) :=
    ⟨fun χ ↦ mkChar ν.toTopologicalSpace (charHom χ) ((hchar _).mpr (@charCont G _ t χ)),
     fun χ ↦ ⟨charHom χ, (hchar _).mp (@charCont G _ ν.toTopologicalSpace χ)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let h := (Homeomorph.piCongrLeft (Y := fun _ ↦ UnitAddCircle) e).symm
  exact AddGroupTopology.toTopologicalSpace_injective
    (@Topology.IsInducing.eq_induced _ _ ν.toTopologicalSpace _ (evalContinuousChar G)
      (@Topology.IsInducing.comp _ _ _ (@evalContinuousChar G _ ν.toTopologicalSpace) h _
        ν.toTopologicalSpace _ h.isInducing hindν))
end BohrComparison

section CompatibleLattice
/-- Compatible locally quasi-convex Hausdorff group topologies on `(G, t)` having the same
continuous characters as `t`, under the paper inclusion order `ν₁ ≤ ν₂`. -/
structure CompatibleQuasiConvexTopology (G : Type u) [AddCommGroup G]
    [t : TopologicalSpace G] where
  /-- The underlying `AddGroupTopology`. -/
  toAddGroupTopology : AddGroupTopology G
  /-- Hausdorff separation of the compatible topology. -/
  t2Space : @T2Space G toAddGroupTopology.toTopologicalSpace
  /-- Local quasi-convexity of the compatible topology. -/
  isLocallyQuasiConvex : @IsLocallyQuasiConvex G _ toAddGroupTopology.toTopologicalSpace
  /-- Character compatibility with the original topology `t`. -/
  compatible_char : ∀ χ : G →+ UnitAddCircle,
    @Continuous G UnitAddCircle toAddGroupTopology.toTopologicalSpace _ χ ↔
      @Continuous G UnitAddCircle t _ χ

namespace CompatibleQuasiConvexTopology

section BasicOrder
variable {G : Type u} [AddCommGroup G] [t : TopologicalSpace G]
/-- Coercion to `AddGroupTopology G` is injective. -/
theorem toAddGroupTopology_injective :
    Injective (toAddGroupTopology : CompatibleQuasiConvexTopology G → AddGroupTopology G) :=
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by cases h; rfl
/-- Extensionality via `toAddGroupTopology`. -/
theorem ext_toAddGroupTopology {ν₁ ν₂ : CompatibleQuasiConvexTopology G}
    (h : ν₁.toAddGroupTopology = ν₂.toAddGroupTopology) : ν₁ = ν₂ :=
  toAddGroupTopology_injective h
/-- Extensionality via open sets. -/
@[ext] theorem ext' {ν₁ ν₂ : CompatibleQuasiConvexTopology G}
    (h : ν₁.toAddGroupTopology.IsOpen = ν₂.toAddGroupTopology.IsOpen) : ν₁ = ν₂ :=
  ext_toAddGroupTopology (AddGroupTopology.ext' h)
/-- Paper inclusion order: `ν₁ ≤ ν₂` iff every `ν₁`-open set is `ν₂`-open. -/
instance instPartialOrder : PartialOrder (CompatibleQuasiConvexTopology G) where
  le ν₁ ν₂ := ν₂.toAddGroupTopology ≤ ν₁.toAddGroupTopology
  le_refl _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂
  le_antisymm _ _ h₁₂ h₂₁ := ext_toAddGroupTopology (le_antisymm h₂₁ h₁₂)
/-- Characterization of `ν₁ ≤ ν₂` in terms of `AddGroupTopology`. -/
theorem le_iff_addGroupTopology_ge {ν₁ ν₂ : CompatibleQuasiConvexTopology G} :
    ν₁ ≤ ν₂ ↔ ν₂.toAddGroupTopology ≤ ν₁.toAddGroupTopology := Iff.rfl
/-- Characterization of `ν₁ ≤ ν₂` in terms of open sets. -/
theorem le_iff_isOpen {ν₁ ν₂ : CompatibleQuasiConvexTopology G} :
    ν₁ ≤ ν₂ ↔ ∀ U, ν₁.toAddGroupTopology.IsOpen U → ν₂.toAddGroupTopology.IsOpen U := Iff.rfl
/-- Characterization of `ν₁ ≤ ν₂` via continuity of `id`. -/
theorem le_iff_continuous_id {ν₁ ν₂ : CompatibleQuasiConvexTopology G} :
    ν₁ ≤ ν₂ ↔ @Continuous G G ν₂.toAddGroupTopology.toTopologicalSpace
      ν₁.toAddGroupTopology.toTopologicalSpace id :=
  (@continuous_id_iff_le G ν₂.toAddGroupTopology.toTopologicalSpace
    ν₁.toAddGroupTopology.toTopologicalSpace).symm
/-- Characterization of `ν₁ ≤ ν₂` via neighborhoods of `0`. -/
theorem le_iff_nhds_zero {ν₁ ν₂ : CompatibleQuasiConvexTopology G} :
    ν₁ ≤ ν₂ ↔ @nhds G ν₂.toAddGroupTopology.toTopologicalSpace 0 ≤
      @nhds G ν₁.toAddGroupTopology.toTopologicalSpace 0 :=
  le_iff_continuous_id.trans
    ⟨fun hid ↦ @nhds_mono G _ _ 0 ((@continuous_id_iff_le G _ _).mp hid),
     fun h ↦ continuous_id_of_nhds_zero_le ν₁.toAddGroupTopology ν₂.toAddGroupTopology h⟩
/-- Sandwich construction of a `CompatibleQuasiConvexTopology`. -/
def ofBetween (ν₁ ν₂ : CompatibleQuasiConvexTopology G) (μ : AddGroupTopology G)
    (h₁ : μ ≤ ν₁.toAddGroupTopology) (h₂ : ν₂.toAddGroupTopology ≤ μ)
    (hLqc : @IsLocallyQuasiConvex G _ μ.toTopologicalSpace) :
    CompatibleQuasiConvexTopology G where
  toAddGroupTopology := μ
  t2Space := t2Space_antitone h₁ ν₁.t2Space
  isLocallyQuasiConvex := hLqc
  compatible_char := compatible_char_of_between h₂ h₁ ν₂.compatible_char ν₁.compatible_char
/-- Underlying `AddGroupTopology` of `ofBetween`. -/
@[simp] theorem ofBetween_toAddGroupTopology (ν₁ ν₂ : CompatibleQuasiConvexTopology G)
    (μ : AddGroupTopology G) (h₁ : μ ≤ ν₁.toAddGroupTopology) (h₂ : ν₂.toAddGroupTopology ≤ μ)
    (hLqc : @IsLocallyQuasiConvex G _ μ.toTopologicalSpace) :
    (ofBetween ν₁ ν₂ μ h₁ h₂ hLqc).toAddGroupTopology = μ := rfl
/-- Join of a nonempty bounded subset of `CompatibleQuasiConvexTopology G`. -/
def joinBounded (S : Set (CompatibleQuasiConvexTopology G)) (hSne : S.Nonempty)
    {μ : CompatibleQuasiConvexTopology G} (hSbd : ∀ ν ∈ S, ν ≤ μ) :
    CompatibleQuasiConvexTopology G where
  toAddGroupTopology := sInf (toAddGroupTopology '' S)
  t2Space := let ⟨ν₀, hν₀⟩ := hSne; t2Space_antitone
    (AddGroupTopology.toTopologicalSpace_le.mpr (sInf_le ⟨ν₀, hν₀, rfl⟩)) ν₀.t2Space
  isLocallyQuasiConvex :=
    isLocallyQuasiConvex_sInf fun _ ⟨ν, _, hEq⟩ ↦ hEq ▸ ν.isLocallyQuasiConvex
  compatible_char := let ⟨ν₀, hν₀⟩ := hSne; compatible_char_of_between
    (le_sInf fun _ ⟨ν, hν, hEq⟩ ↦ hEq ▸ hSbd ν hν) (sInf_le ⟨ν₀, hν₀, rfl⟩)
    μ.compatible_char ν₀.compatible_char
/-- Underlying `AddGroupTopology` of `joinBounded`. -/
@[simp] theorem joinBounded_toAddGroupTopology (S : Set (CompatibleQuasiConvexTopology G))
    (hSne : S.Nonempty) {μ : CompatibleQuasiConvexTopology G} (hSbd : ∀ ν ∈ S, ν ≤ μ) :
    (joinBounded S hSne hSbd).toAddGroupTopology = sInf (toAddGroupTopology '' S) := rfl
/-- Any element with `toAddGroupTopology = sInf (toAddGroupTopology '' S)` is `IsLUB S`. -/
theorem isLUB_sInf {S : Set (CompatibleQuasiConvexTopology G)}
    {μ : CompatibleQuasiConvexTopology G}
    (hμ : μ.toAddGroupTopology = sInf (toAddGroupTopology '' S)) : IsLUB S μ :=
  ⟨fun _ hν ↦ (le_iff_addGroupTopology_ge.mpr <| hμ ▸ sInf_le ⟨_, hν, rfl⟩),
   fun _ hτ ↦ le_iff_addGroupTopology_ge.mpr <| hμ ▸ le_sInf fun _ ⟨_, hν, h⟩ ↦ h ▸ hτ hν⟩
/-- `joinBounded S hSne hSbd` is the least upper bound of `S`. -/
theorem isLUB_joinBounded (S : Set (CompatibleQuasiConvexTopology G)) (hSne : S.Nonempty)
    {μ : CompatibleQuasiConvexTopology G} (hSbd : ∀ ν ∈ S, ν ≤ μ) :
    IsLUB S (joinBounded S hSne hSbd) := isLUB_sInf rfl
/-- Cardinality upper bound: `#CompatibleQuasiConvexTopology G ≤ 2 ^ (2 ^ #G)`. -/
theorem card_le_two_pow_two_pow :
    #(CompatibleQuasiConvexTopology G) ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #G) := by
  simpa [Cardinal.mk_set] using Cardinal.mk_le_of_injective
    (f := fun ν : CompatibleQuasiConvexTopology G ↦ {U | ν.toAddGroupTopology.IsOpen U})
    fun _ _ h ↦ ext' (funext fun U ↦ propext (Set.ext_iff.mp h U))
end BasicOrder

section BohrAndOrig
variable (G : Type u) [AddCommGroup G] [t : TopologicalSpace G] [IsTopologicalAddGroup G]
/-- The Bohr topology as the least element of `CompatibleQuasiConvexTopology G`. -/
def bohr [T1Space G] [IsLocallyQuasiConvex G] : CompatibleQuasiConvexTopology G where
  toAddGroupTopology := bohrAddGroupTopology G
  t2Space := t2Space_bohrAddGroupTopology G
  isLocallyQuasiConvex := isLocallyQuasiConvex_bohrAddGroupTopology G
  compatible_char := continuous_char_bohrAddGroupTopology_iff G
/-- Underlying `AddGroupTopology` of `bohr G`. -/
@[simp] theorem bohr_toAddGroupTopology [T1Space G] [IsLocallyQuasiConvex G] :
    (bohr G).toAddGroupTopology = bohrAddGroupTopology G := rfl
/-- `bohr G` is the bottom element of `CompatibleQuasiConvexTopology G`. -/
instance instOrderBot [T1Space G] [IsLocallyQuasiConvex G] :
    OrderBot (CompatibleQuasiConvexTopology G) where
  bot := bohr G
  bot_le ν := (@continuous_id_iff_le G ν.toAddGroupTopology.toTopologicalSpace _).mp <|
    (@continuous_induced_rng _ _ _ (evalContinuousChar G) id _
      ν.toAddGroupTopology.toTopologicalSpace).mpr <| @continuous_pi _ _ _
        ν.toAddGroupTopology.toTopologicalSpace _ _ fun χ ↦
          (ν.compatible_char χ.toAddMonoidHom).mpr χ.continuous_toFun
/-- Definitional equality `⊥ = bohr G`. -/
theorem bot_eq_bohr [T1Space G] [IsLocallyQuasiConvex G] :
    (⊥ : CompatibleQuasiConvexTopology G) = bohr G := rfl
/-- Any precompact member of `CompatibleQuasiConvexTopology G` equals `bohr G`. -/
theorem eq_bohr_of_isPrecompact [T1Space G] [IsLocallyQuasiConvex G]
    {ν : CompatibleQuasiConvexTopology G}
    (hpre : @IsPrecompact G _ ν.toAddGroupTopology.toTopologicalSpace
      ν.toAddGroupTopology.toIsTopologicalAddGroup) : ν = bohr G :=
  ext_toAddGroupTopology (isPrecompact_eq_bohrAddGroupTopology ν.t2Space hpre ν.compatible_char)
/-- The original topology `t` packaged as a member of `CompatibleQuasiConvexTopology G`. -/
def orig [ht2 : T2Space G] [hlqc : IsLocallyQuasiConvex G] : CompatibleQuasiConvexTopology G where
  toAddGroupTopology := origAddGroupTopology G
  t2Space := ht2
  isLocallyQuasiConvex := hlqc
  compatible_char _ := Iff.rfl
/-- Underlying `AddGroupTopology` of `orig G`. -/
@[simp] theorem orig_toAddGroupTopology [T2Space G] [IsLocallyQuasiConvex G] :
    (orig G).toAddGroupTopology = origAddGroupTopology G := rfl
end BohrAndOrig

section Transport
/-- Push an `AddGroupTopology G` forward along an additive group equivalence `e : G ≃+ H`. -/
def pushAddGroupTopology {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (ν : AddGroupTopology G) : AddGroupTopology H :=
  let _ := ν.toTopologicalSpace; have _ := ν.toIsTopologicalAddGroup
  ⟨TopologicalSpace.induced e.symm ν.toTopologicalSpace,
    isTopologicalAddGroup_induced e.symm.toAddMonoidHom⟩
/-- Underlying `TopologicalSpace` of `pushAddGroupTopology`. -/
@[simp] theorem pushAddGroupTopology_toTopologicalSpace {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (ν : AddGroupTopology G) :
    (pushAddGroupTopology e ν).toTopologicalSpace =
      TopologicalSpace.induced e.symm ν.toTopologicalSpace := rfl
/-- Pushing forward along `e` and then `e.symm` recovers the original `AddGroupTopology`. -/
theorem pushAddGroupTopology_symm_self {G : Type u} {H : Type v} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (ν : AddGroupTopology G) :
    pushAddGroupTopology e.symm (pushAddGroupTopology e ν) = ν := by
  let _ := ν.toTopologicalSpace; apply AddGroupTopology.toTopologicalSpace_injective
  rw [pushAddGroupTopology_toTopologicalSpace, pushAddGroupTopology_toTopologicalSpace,
    induced_compose, show (e.symm ∘ e.symm.symm) = id from funext e.symm_apply_apply, induced_id]
/-- Pushing forward along `e : G ≃+ H` is an order embedding on `AddGroupTopology`. -/
theorem pushAddGroupTopology_le_iff {G : Type u} {H : Type v} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) {ν₁ ν₂ : AddGroupTopology G} :
    pushAddGroupTopology e ν₁ ≤ pushAddGroupTopology e ν₂ ↔ ν₁ ≤ ν₂ := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ induced_mono h⟩
  rcases h _ ⟨U, hU, rfl⟩ with ⟨V, hV, hEq⟩
  exact (Set.ext fun x ↦ by simpa using (Set.ext_iff.mp hEq (e x)).symm : U = V) ▸ hV
private lemma continuous_pushAddGroupTopology_iff {G : Type u} {H : Type v} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) (ν : AddGroupTopology G) (χ : H →+ UnitAddCircle) :
    @Continuous H UnitAddCircle (pushAddGroupTopology e ν).toTopologicalSpace _ χ ↔
      @Continuous G UnitAddCircle ν.toTopologicalSpace _ (χ.comp e.toAddMonoidHom) :=
  ⟨fun hχ ↦ @Continuous.comp G H UnitAddCircle ν.toTopologicalSpace
      (pushAddGroupTopology e ν).toTopologicalSpace _ e χ hχ
      ((@continuous_induced_rng H G G e.symm e ν.toTopologicalSpace ν.toTopologicalSpace).mpr <|
        (funext e.symm_apply_apply : e.symm ∘ e = id) ▸ @continuous_id G ν.toTopologicalSpace),
    fun hχ ↦ (by ext y; simp : (χ : H → UnitAddCircle) = (χ.comp e.toAddMonoidHom) ∘ e.symm) ▸
      @Continuous.comp H G UnitAddCircle (pushAddGroupTopology e ν).toTopologicalSpace
        ν.toTopologicalSpace _ e.symm (χ.comp e.toAddMonoidHom) hχ
        (@continuous_induced_dom H G e.symm ν.toTopologicalSpace)⟩
/-- Character compatibility under `pushAddGroupTopology`. -/
theorem pushAddGroupTopology_compatible_char {G : Type u} {H : Type v} [AddCommGroup G]
    [tG : TopologicalSpace G] [AddCommGroup H] [tH : TopologicalSpace H] (e : G ≃+ H)
    (he : ∀ χ : H →+ UnitAddCircle, @Continuous H UnitAddCircle tH _ χ ↔
      @Continuous G UnitAddCircle tG _ (χ.comp e.toAddMonoidHom))
    (ν : CompatibleQuasiConvexTopology G) (χ : H →+ UnitAddCircle) :
    @Continuous H UnitAddCircle (pushAddGroupTopology e ν.toAddGroupTopology).toTopologicalSpace _
        χ ↔ @Continuous H UnitAddCircle tH _ χ :=
  (continuous_pushAddGroupTopology_iff e ν.toAddGroupTopology χ).trans
    ((ν.compatible_char (χ.comp e.toAddMonoidHom)).trans (he χ).symm)
/-- Push a `CompatibleQuasiConvexTopology G` along a character-preserving group equivalence. -/
def pushCompatible {G : Type u} {H : Type v} [AddCommGroup G] [tG : TopologicalSpace G]
    [AddCommGroup H] [tH : TopologicalSpace H] (e : G ≃+ H)
    (he : ∀ χ : H →+ UnitAddCircle, @Continuous H UnitAddCircle tH _ χ ↔
      @Continuous G UnitAddCircle tG _ (χ.comp e.toAddMonoidHom))
    (ν : CompatibleQuasiConvexTopology G) : CompatibleQuasiConvexTopology H where
  toAddGroupTopology := pushAddGroupTopology e ν.toAddGroupTopology
  t2Space := @Topology.IsEmbedding.t2Space H G
    (pushAddGroupTopology e ν.toAddGroupTopology).toTopologicalSpace
    ν.toAddGroupTopology.toTopologicalSpace ν.t2Space e.symm
    (@Topology.IsEmbedding.mk H G (pushAddGroupTopology e ν.toAddGroupTopology).toTopologicalSpace
      ν.toAddGroupTopology.toTopologicalSpace e.symm (@Topology.IsInducing.mk H G
        (pushAddGroupTopology e ν.toAddGroupTopology).toTopologicalSpace
        ν.toAddGroupTopology.toTopologicalSpace e.symm rfl) e.symm.injective)
  isLocallyQuasiConvex := @IsLocallyQuasiConvex.of_isInducing H G _
    (pushAddGroupTopology e ν.toAddGroupTopology).toTopologicalSpace _
    ν.toAddGroupTopology.toTopologicalSpace e.symm.toAddMonoidHom
    (@continuous_induced_dom H G e.symm ν.toAddGroupTopology.toTopologicalSpace)
    (@Topology.IsInducing.mk H G (pushAddGroupTopology e ν.toAddGroupTopology).toTopologicalSpace
      ν.toAddGroupTopology.toTopologicalSpace e.symm rfl) ν.isLocallyQuasiConvex
  compatible_char := pushAddGroupTopology_compatible_char e he ν
/-- Transport `CompatibleQuasiConvexTopology` across a character-preserving group equivalence. -/
def congrOfCompatible {G : Type u} {H : Type v} [AddCommGroup G] [tG : TopologicalSpace G]
    [AddCommGroup H] [tH : TopologicalSpace H] (e : G ≃+ H)
    (he : ∀ χ : H →+ UnitAddCircle, @Continuous H UnitAddCircle tH _ χ ↔
      @Continuous G UnitAddCircle tG _ (χ.comp e.toAddMonoidHom)) :
    CompatibleQuasiConvexTopology G ≃o CompatibleQuasiConvexTopology H where
  toFun := pushCompatible e he
  invFun := pushCompatible e.symm fun χ ↦ by
    have hcomp : (χ : G → UnitAddCircle) =
        (χ.comp e.symm.toAddMonoidHom).comp e.toAddMonoidHom := by ext x; simp
    rw [hcomp, ← he (χ.comp e.symm.toAddMonoidHom)]
  left_inv ν := ext_toAddGroupTopology (pushAddGroupTopology_symm_self e ν.toAddGroupTopology)
  right_inv μ :=
    ext_toAddGroupTopology (pushAddGroupTopology_symm_self e.symm μ.toAddGroupTopology)
  map_rel_iff' := pushAddGroupTopology_le_iff e
/-- Underlying `AddGroupTopology` of `congrOfCompatible`. -/
@[simp] theorem congrOfCompatible_apply_toAddGroupTopology {G : Type u} {H : Type v}
    [AddCommGroup G] [tG : TopologicalSpace G] [AddCommGroup H] [tH : TopologicalSpace H]
    (e : G ≃+ H) (he : ∀ χ : H →+ UnitAddCircle, @Continuous H UnitAddCircle tH _ χ ↔
      @Continuous G UnitAddCircle tG _ (χ.comp e.toAddMonoidHom))
    (ν : CompatibleQuasiConvexTopology G) :
    (congrOfCompatible e he ν).toAddGroupTopology =
      pushAddGroupTopology e ν.toAddGroupTopology := rfl
/-- Transport `CompatibleQuasiConvexTopology` across a topological additive group isomorphism. -/
def congrOfContinuousAddEquiv {G : Type u} {H : Type v} [AddCommGroup G] [tG : TopologicalSpace G]
    [AddCommGroup H] [tH : TopologicalSpace H] (e : G ≃ₜ+ H) :
    CompatibleQuasiConvexTopology G ≃o CompatibleQuasiConvexTopology H :=
  congrOfCompatible e.toAddEquiv fun χ ↦ ⟨fun hχ ↦ hχ.comp e.continuous_toFun, fun hχ ↦
    (by ext y; exact (congr_arg χ (e.apply_symm_apply y)).symm :
      (χ : H → UnitAddCircle) = (χ.comp e.toAddMonoidHom) ∘ e.symm) ▸ hχ.comp e.continuous_invFun⟩
end Transport
end CompatibleQuasiConvexTopology
end CompatibleLattice
end TopologicalAddGroup

/-! ### Order Invariants: Cardinal Width and Order-Compact Top -/

namespace Order

/-- The **cardinal width** of a preorder `P`: the supremum of cardinalities of antichains. -/
def cardinalWidth (P : Type u) [Preorder P] : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | ∃ A : Set P, IsAntichain (· ≤ ·) A ∧ #A = κ}
/-- Definitional unfolding of `Order.cardinalWidth`. -/
theorem cardinalWidth_def (P : Type u) [Preorder P] :
    cardinalWidth P = sSup {κ : Cardinal.{u} | ∃ A : Set P, IsAntichain (· ≤ ·) A ∧ #A = κ} := rfl
private lemma cardinalWidth_set_nonempty (P : Type u) [Preorder P] :
    ({κ : Cardinal.{u} | ∃ A : Set P, IsAntichain (· ≤ ·) A ∧ #A = κ}).Nonempty :=
  ⟨0, ∅, IsAntichain.empty, by simp⟩
/-- `cardinalWidth P` is bounded above by `#P`. -/
theorem cardinalWidth_le_card {P : Type u} [Preorder P] : cardinalWidth P ≤ #P :=
  csSup_le (cardinalWidth_set_nonempty P) fun _ ⟨A, _, hA⟩ ↦ hA ▸ Cardinal.mk_set_le A
/-- Every antichain `A : Set P` has cardinality at most `cardinalWidth P`. -/
theorem le_cardinalWidth_of_isAntichain {P : Type u} [Preorder P] {A : Set P}
    (hA : IsAntichain (· ≤ ·) A) : #A ≤ cardinalWidth P :=
  le_csSup ⟨#P, fun _ ⟨B, _, hB⟩ ↦ hB ▸ Cardinal.mk_set_le B⟩ ⟨A, hA, rfl⟩
/-- An order embedding `P ↪o Q` yields `lift (cardinalWidth P) ≤ lift (cardinalWidth Q)`. -/
theorem cardinalWidth_le_of_orderEmbedding {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ↪o Q) : Cardinal.lift.{v} (cardinalWidth P) ≤ Cardinal.lift.{u} (cardinalWidth Q) := by
  by_contra hlt; rw [not_le] at hlt; obtain ⟨κ₀, hκ₀, hlift⟩ := Cardinal.lt_lift_iff.mp hlt
  obtain ⟨A, hA, hκA⟩ : ∃ A : Set P, IsAntichain (· ≤ ·) A ∧ κ₀ < #A := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (csSup_le (cardinalWidth_set_nonempty P)
      fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ hno A hA) hκ₀
  have h1 : Cardinal.lift.{v} #A ≤ Cardinal.lift.{u} #(e '' A) := Cardinal.lift_mk_le'.mpr
    ⟨⟨fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩,
      fun _ _ h ↦ Subtype.ext (e.injective (Subtype.ext_iff.mp h))⟩⟩
  have h2 := Cardinal.lift_le.mpr (le_cardinalWidth_of_isAntichain (hA.image_embedding e))
  exact not_lt_of_ge (Cardinal.lift_le.mp (h1.trans (h2.trans_eq hlift.symm))) hκA
/-- Order-isomorphic preorders have lifted equal cardinal width. -/
theorem cardinalWidth_eq_of_orderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : Cardinal.lift.{v} (cardinalWidth P) = Cardinal.lift.{u} (cardinalWidth Q) :=
  le_antisymm (cardinalWidth_le_of_orderEmbedding e.toOrderEmbedding)
    (cardinalWidth_le_of_orderEmbedding e.symm.toOrderEmbedding)
/-- Same-universe order-isomorphic preorders have equal cardinal width. -/
theorem cardinalWidth_eq_of_orderIso' {P Q : Type u} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    cardinalWidth P = cardinalWidth Q := Cardinal.lift_inj.mp (cardinalWidth_eq_of_orderIso e)
/-- A preorder has `cardinalWidth P ≤ 1` if and only if it is total. -/
theorem cardinalWidth_le_one_iff_total {P : Type u} [Preorder P] :
    cardinalWidth P ≤ 1 ↔ ∀ a b : P, a ≤ b ∨ b ≤ a := by
  classical
  refine ⟨fun hw a b ↦ ?_, fun htot ↦ csSup_le (cardinalWidth_set_nonempty P)
    fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ Cardinal.mk_le_one_iff_set_subsingleton.mpr fun x hx y hy ↦ by
      by_contra hne; exact (htot x y).elim (hA hx hy hne) (hA hy hx (Ne.symm hne))⟩
  by_contra hnot; push Not at hnot; have hne : a ≠ b := fun h ↦ hnot.1 (h ▸ le_rfl)
  have hanti : IsAntichain (· ≤ ·) ({a, b} : Set P) := fun x hx y hy hxy ↦ by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [(hxy rfl).elim, hnot.1, hnot.2, (hxy rfl).elim]
  have hle := (le_cardinalWidth_of_isAntichain hanti).trans hw
  rw [Cardinal.mk_insert (by simp [hne]), Cardinal.mk_singleton] at hle; norm_num at hle
/-- Every infinite type `α` admits an inclusion-antichain in `Set α` of size `2 ^ #α`. -/
theorem exists_antichain_two_pow_of_infinite {α : Type u} [Infinite α] :
    ∃ A : Set (Set α), IsAntichain (· ⊆ ·) A ∧ #A = (2 : Cardinal.{u}) ^ #α := by
  have hcard_prod : #(α × ULift.{u} Bool) = #α := by
    rw [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.lift_two]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk α)
      ((Cardinal.lt_aleph0.mpr ⟨2, rfl⟩).le.trans (Cardinal.aleph0_le_mk α)) (by norm_num)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard_prod
  let t : ULift.{u} Bool := ULift.up true; let f₀ : ULift.{u} Bool := ULift.up false
  let f : Set α → Set α := fun S ↦ e '' ((S ×ˢ {t}) ∪ (Sᶜ ×ˢ {f₀}))
  have hmem : ∀ {S₁ S₂ : Set α}, (S₁ ×ˢ {t}) ∪ (S₁ᶜ ×ˢ {f₀}) ⊆ (S₂ ×ˢ {t}) ∪ (S₂ᶜ ×ˢ {f₀}) →
      S₁ = S₂ := fun hsub ↦ Set.ext fun x ↦ ⟨fun hx ↦ by
    rcases hsub (Or.inl (Set.mk_mem_prod hx rfl)) with ⟨h, _⟩ | ⟨_, hf⟩
    exacts [h, absurd hf (by simp [t, f₀])], fun hx ↦ by
    by_contra hx₁; rcases hsub (Or.inr (Set.mk_mem_prod hx₁ rfl)) with ⟨_, hf⟩ | ⟨h, _⟩
    exacts [absurd hf (by simp [t, f₀]), h hx]⟩
  have hf_inj : Injective f := fun _ _ h ↦ hmem (e.injective.image_injective h).subset
  refine ⟨Set.range f, fun _ ⟨S₁, h₁⟩ _ ⟨S₂, h₂⟩ hne hsub ↦ hne ?_, ?_⟩
  · subst h₁; subst h₂
    exact congrArg f (hmem fun p hp ↦ e.injective.mem_set_image.mp (hsub ⟨p, hp, rfl⟩))
  · rw [← Cardinal.lift_id #(Set.range f), Cardinal.mk_range_eq_of_injective hf_inj,
      Cardinal.lift_id, Cardinal.mk_set]
/-- The cardinal width of `Set α` for an infinite type `α` is `2 ^ #α`. -/
theorem cardinalWidth_set_of_infinite (α : Type u) [Infinite α] :
    cardinalWidth (Set α) = (2 : Cardinal.{u}) ^ #α := by
  obtain ⟨A, hA, hcard⟩ := exists_antichain_two_pow_of_infinite (α := α)
  exact le_antisymm (cardinalWidth_le_card.trans_eq Cardinal.mk_set)
    (hcard ▸ le_cardinalWidth_of_isAntichain hA)
/-- An element `t` of `P` is **order-compact** if every nonempty directed subset with LUB `t`
contains `t`. -/
def IsOrderCompactElement {P : Type u} [Preorder P] (t : P) : Prop :=
  ∀ S : Set P, S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S t → t ∈ S
/-- Definitional unfolding of `Order.IsOrderCompactElement`. -/
theorem isOrderCompactElement_def {P : Type u} [Preorder P] (t : P) :
    IsOrderCompactElement t ↔
      ∀ S : Set P, S.Nonempty → DirectedOn (· ≤ ·) S → IsLUB S t → t ∈ S := Iff.rfl
/-- A preorder `P` has an **order-compact top** if it has a greatest order-compact element. -/
def IsOrderCompactTop (P : Type u) [Preorder P] : Prop :=
  ∃ t : P, IsGreatest Set.univ t ∧ IsOrderCompactElement t
/-- Definitional unfolding of `Order.IsOrderCompactTop`. -/
theorem isOrderCompactTop_def (P : Type u) [Preorder P] :
    IsOrderCompactTop P ↔ ∃ t : P, IsGreatest Set.univ t ∧ IsOrderCompactElement t := Iff.rfl
private lemma isOrderCompactElement_mp_orderIso {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] (e : P ≃o Q) {t : P} (ht : IsOrderCompactElement t) :
    IsOrderCompactElement (e t) := fun S hSne hSdir hSlub ↦ by
  rcases ht (e.symm '' S) (hSne.image e.symm)
    (fun _ ⟨x, hx, ha⟩ _ ⟨y, hy, hb⟩ ↦ let ⟨z, hz, hxz, hyz⟩ := hSdir x hx y hy
      ⟨e.symm z, ⟨z, hz, rfl⟩, ha ▸ e.symm.monotone hxz, hb ▸ e.symm.monotone hyz⟩)
    ((OrderIso.isLUB_image' e).mp (by simpa [Set.image_image] using hSlub)) with ⟨y, hy, hey⟩
  rwa [← hey, e.apply_symm_apply]
/-- Order-compactness of an element is preserved by order isomorphisms. -/
theorem isOrderCompactElement_iff_of_orderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (t : P) : IsOrderCompactElement t ↔ IsOrderCompactElement (e t) :=
  ⟨isOrderCompactElement_mp_orderIso e,
   fun h ↦ by simpa using isOrderCompactElement_mp_orderIso e.symm h⟩
/-- `IsOrderCompactTop` is invariant under order isomorphisms. -/
theorem isOrderCompactTop_iff_of_orderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : IsOrderCompactTop P ↔ IsOrderCompactTop Q :=
  ⟨fun ⟨t, ht, hct⟩ ↦ ⟨e t, ⟨trivial, fun q _ ↦ e.symm_apply_le.mp (ht.2 trivial)⟩,
      (isOrderCompactElement_iff_of_orderIso e t).mp hct⟩,
   fun ⟨q, hq, hcq⟩ ↦ ⟨e.symm q, ⟨trivial, fun p _ ↦ e.le_symm_apply.mpr (hq.2 trivial)⟩,
      (isOrderCompactElement_iff_of_orderIso e (e.symm q)).mpr
        (by simpa [e.apply_symm_apply] using hcq)⟩⟩
/-- In a partial order with `OrderTop`, `IsOrderCompactTop P` iff `⊤` is order-compact. -/
theorem isOrderCompactTop_iff_of_orderTop {P : Type u} [PartialOrder P] [OrderTop P] :
    IsOrderCompactTop P ↔ IsOrderCompactElement (⊤ : P) :=
  ⟨fun ⟨t, ht, hct⟩ ↦ (le_antisymm le_top (ht.2 trivial) : t = ⊤) ▸ hct,
   fun h ↦ ⟨⊤, isGreatest_univ, h⟩⟩

end Order
end
end

/-! ### Positive and Negative Witnesses -/

public section
noncomputable section

open Filter Function Set Topology
open scoped Cardinal

section UnitAddCircleRigidity
private lemma exists_mem_closed_lacunary {k : ℕ → ℕ} (hk_pos : ∀ n, 1 ≤ k n)
    (hk_lac : ∀ n, 4 * k n ≤ k (n + 1)) {L₀ : ℝ} (hfirst : 4 / 3 ≤ (k 0 : ℝ) * L₀) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ L₀ ∧ ∀ n : ℕ, 1 / 3 ≤ ‖k n • (x : UnitAddCircle)‖ := by
  let I : ℕ → ℝ × ℝ := Nat.rec (0, L₀) fun n p ↦
    let j : ℤ := ⌈(k n : ℝ) * p.1 - 1 / 3⌉
    (((j : ℝ) + 1 / 3) / (k n : ℝ), ((j : ℝ) + 2 / 3) / (k n : ℝ))
  have hk_rpos : ∀ n, (0 : ℝ) < (k n : ℝ) := fun n ↦ Nat.cast_pos.mpr (hk_pos n)
  have hwidth : ∀ n : ℕ, 4 / 3 ≤ (k n : ℝ) * ((I n).2 - (I n).1) :=
    Nat.rec (by simpa [I] using hfirst) fun m _ ↦ by
      have hmpos := hk_rpos m; let j : ℤ := ⌈(k m : ℝ) * (I m).1 - 1 / 3⌉
      have hdiff : (I (m + 1)).2 - (I (m + 1)).1 = 1 / (3 * (k m : ℝ)) := by
        change ((j : ℝ) + 2 / 3) / (k m : ℝ) - ((j : ℝ) + 1 / 3) / (k m : ℝ) = _; field_simp; ring
      have hlac : 4 * (k m : ℝ) ≤ (k (m + 1) : ℝ) := by exact_mod_cast hk_lac m
      rw [hdiff]
      exact le_trans (by field_simp; rfl) (mul_le_mul_of_nonneg_right hlac (by positivity))
  have hnest : ∀ n : ℕ, (I n).1 ≤ (I (n + 1)).1 ∧ (I (n + 1)).1 < (I (n + 1)).2 ∧
      (I (n + 1)).2 ≤ (I n).2 := fun n ↦ by
    have hnpos := hk_rpos n; refine ⟨?_, div_lt_div_of_pos_right (by norm_num) hnpos, ?_⟩
    · change (I n).1 ≤ ((⌈(k n : ℝ) * (I n).1 - 1 / 3⌉ : ℝ) + 1 / 3) / (k n : ℝ)
      rw [le_div_iff₀ hnpos]; linarith only [Int.le_ceil ((k n : ℝ) * (I n).1 - 1 / 3)]
    · change ((⌈(k n : ℝ) * (I n).1 - 1 / 3⌉ : ℝ) + 2 / 3) / (k n : ℝ) ≤ (I n).2
      rw [div_le_iff₀ hnpos]
      linarith only [Int.ceil_lt_add_one ((k n : ℝ) * (I n).1 - 1 / 3), hwidth n]
  have ha : Monotone (fun n ↦ (I n).1) := monotone_nat_of_le_succ fun i ↦ (hnest i).1
  have hb : Antitone (fun n ↦ (I n).2) := antitone_nat_of_succ_le fun i ↦ (hnest i).2.2
  have hab (n m : ℕ) : (I n).1 ≤ (I m).2 := (ha (le_max_left n m)).trans <|
    (hnest (max n m)).1.trans <| (hnest (max n m)).2.1.le.trans <|
      (hnest (max n m)).2.2.trans (hb (le_max_right n m))
  let x : ℝ := ⨆ n, (I n).1
  have hx_mem (n : ℕ) : (I n).1 ≤ x ∧ x ≤ (I n).2 :=
    ⟨le_ciSup ⟨(I 0).2, by rintro _ ⟨k, rfl⟩; exact hab k 0⟩ n, ciSup_le fun m ↦ hab m n⟩
  refine ⟨x, (hx_mem 0).1, (hx_mem 0).2, fun n ↦ ?_⟩
  have hnpos := hk_rpos n; let j : ℤ := ⌈(k n : ℝ) * (I n).1 - 1 / 3⌉; have hm := hx_mem (n + 1)
  have hlo : 1 / 3 ≤ (k n : ℝ) * x - (j : ℝ) := by linarith [(div_le_iff₀ hnpos).mp hm.1]
  have hhi : (k n : ℝ) * x - (j : ℝ) ≤ 2 / 3 := by linarith [(le_div_iff₀ hnpos).mp hm.2]
  have hcoe : (((k n : ℝ) * x - (j : ℝ) : ℝ) : UnitAddCircle) = k n • (x : UnitAddCircle) := by
    rw [AddCircle.coe_sub, show (((j : ℝ) : UnitAddCircle)) = 0 by
      rw [show (j : ℝ) = j • (1 : ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period,
        smul_zero], sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  exact hcoe ▸ UnitAddCircle.one_third_le_norm_coe_of_mem
    (le_trans hlo (le_abs_self _)) (abs_le.mpr ⟨by linarith only [hlo], hhi⟩)

namespace TopologicalAddGroup.CompatibleQuasiConvexTopology
/-- `UnitAddCircle` admits a unique compatible locally quasi-convex topology. -/
instance instUniqueUnitAddCircle : Unique (CompatibleQuasiConvexTopology UnitAddCircle) where
  default := orig UnitAddCircle
  uniq ν := by
    classical
    refine le_antisymm ?_ (le_iff_continuous_id.mpr
      ((ν.compatible_char (AddMonoidHom.id UnitAddCircle)).mpr continuous_id))
    rw [le_iff_nhds_zero]; intro U hU
    obtain ⟨V, hV_nhds, hVU, hVqc⟩ := @IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex
      UnitAddCircle _ ν.toAddGroupTopology.toTopologicalSpace ν.isLocallyQuasiConvex U hU
    refine Filter.mem_of_superset ?_ hVU; by_contra hV_not
    have hnat_polar {k : ℤ} {y : UnitAddCircle} :
        k • y ∈ UnitAddCircle.polarBall ↔ k.natAbs • y ∈ UnitAddCircle.polarBall := by
      rcases Int.natAbs_eq k with h | h <;> conv_lhs => rw [h]
      · rw [natCast_zsmul]
      · simp only [UnitAddCircle.mem_polarBall_iff, neg_zsmul, natCast_zsmul, norm_neg]
    let E : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ x ∈ V,
      AddCircle.zsmulContinuousAddMonoidHom 1 (n : ℤ) x ∈ UnitAddCircle.polarBall}
    have hE_unbdd (M : ℕ) : ∃ n ∈ E, M < n := by
      by_contra hbd; push Not at hbd; let m : ℕ := max M 1; have hm1 : 1 ≤ m := le_max_right M 1
      refine hV_not (Filter.mem_of_superset (UnitAddCircle.nhds_zero_hasBasis_norm_le.mem_of_mem
          (i := 1 / (4 * (m : ℝ))) (by positivity)) fun t ht ↦ ?_)
      rw [← hVqc, @mem_prepolar_iff UnitAddCircle _ ν.toAddGroupTopology.toTopologicalSpace]
      intro χ hχ
      let χhom : UnitAddCircle →+ UnitAddCircle := @ContinuousAddMonoidHom.toAddMonoidHom
        UnitAddCircle UnitAddCircle _ _ ν.toAddGroupTopology.toTopologicalSpace _ χ
      obtain ⟨k, hk⟩ := AddCircle.zsmulContinuousAddMonoidHom_surjective (p := (1 : ℝ))
        ⟨χhom, (ν.compatible_char χhom).mp (@ContinuousAddMonoidHom.continuous_toFun
          UnitAddCircle UnitAddCircle _ _ ν.toAddGroupTopology.toTopologicalSpace _ χ)⟩
      have hk_eq (y : UnitAddCircle) : χ y = k • y := by
        have h1 := (DFunLike.congr_fun hk y).symm
        rwa [AddCircle.zsmulContinuousAddMonoidHom_apply] at h1
      by_cases hk0 : k = 0
      · rw [hk_eq t, hk0, zero_zsmul]; exact UnitAddCircle.zero_mem_polarBall
      · have hkabs_pos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
        have hkabs_mem : k.natAbs ∈ E := ⟨hkabs_pos, fun y hy ↦ by
          have hmem := hχ y hy; rw [hk_eq y] at hmem
          simpa [AddCircle.zsmulContinuousAddMonoidHom_apply, natCast_zsmul] using
            hnat_polar.mp hmem⟩
        rw [hk_eq t]; exact hnat_polar.mpr <|
          (UnitAddCircle.forall_nsmul_mem_polarBall_iff hm1).mpr ht k.natAbs
            (Finset.mem_Icc.mpr ⟨hkabs_pos, (hbd k.natAbs hkabs_mem).trans (le_max_left M 1)⟩)
    let k : ℕ → ℕ := Nat.rec (Classical.choose (hE_unbdd 0))
      (fun _ prev ↦ Classical.choose (hE_unbdd (4 * prev)))
    have hk_mem : ∀ n : ℕ, k n ∈ E := Nat.rec (Classical.choose_spec (hE_unbdd 0)).1
      fun n _ ↦ (Classical.choose_spec (hE_unbdd (4 * k n))).1
    have hk_pos (n : ℕ) : 1 ≤ k n := (hk_mem n).1
    have hk_lac (n : ℕ) : 4 * k n ≤ k (n + 1) := (Classical.choose_spec (hE_unbdd (4 * k n))).2.le
    let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
    have hlim (x : UnitAddCircle) : ∃ y : UnitAddCircle, Tendsto (fun n ↦ k n • x) 𝒰 (𝓝 y) := by
      obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace
        ((𝒰.map fun n ↦ k n • x : Ultrafilter UnitAddCircle) : Filter UnitAddCircle)
      exact ⟨y, Ultrafilter.clusterPt_iff.mp hy⟩
    choose χfun hχlim using hlim
    let χ : UnitAddCircle →+ UnitAddCircle := AddMonoidHom.mk' χfun fun x y ↦
      tendsto_nhds_unique (hχlim (x + y)) (by simpa [smul_add] using (hχlim x).add (hχlim y))
    have hχ_std : Continuous χ := (ν.compatible_char χ).mp <|
      @continuous_char_of_polarBall_mem_nhds UnitAddCircle _
        ν.toAddGroupTopology.toTopologicalSpace ν.toAddGroupTopology.toIsTopologicalAddGroup χ
        (@Filter.mem_of_superset _ (@nhds UnitAddCircle ν.toAddGroupTopology.toTopologicalSpace 0)
          _ _ hV_nhds fun x hx ↦ UnitAddCircle.isClosed_polarBall.mem_of_tendsto (hχlim x)
          (Filter.Eventually.of_forall fun n ↦ by
            simpa [AddCircle.zsmulContinuousAddMonoidHom_apply, natCast_zsmul] using
              (hk_mem n).2 x hx))
    obtain ⟨m, hm⟩ := AddCircle.zsmulContinuousAddMonoidHom_surjective (p := (1 : ℝ)) ⟨χ, hχ_std⟩
    have hm_eq (x : UnitAddCircle) : χ x = m • x := by
      have h1 := (DFunLike.congr_fun hm x).symm
      rwa [AddCircle.zsmulContinuousAddMonoidHom_apply] at h1
    let N : ℕ := 12 * (m.natAbs + 1)
    have hk_ge_idx (j : ℕ) : j + 1 ≤ k j := by
      induction j with | zero => exact hk_pos 0 | succ j ih => have := hk_lac j; omega
    let L₀ : ℝ := 1 / (8 * ((m.natAbs : ℝ) + 1)); have hL₀ : 0 < L₀ := by positivity
    have hfirst : 4 / 3 ≤ (Nat.cast (k N) : ℝ) * L₀ := by
      have hkN : 12 * ((m.natAbs : ℝ) + 1) ≤ (Nat.cast (k N) : ℝ) := by
        exact_mod_cast (Nat.le_succ N).trans (hk_ge_idx N)
      exact (show (4 / 3 : ℝ) ≤ (12 * ((m.natAbs : ℝ) + 1)) * L₀ by
        dsimp [L₀]; rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith).trans (mul_le_mul_of_nonneg_right hkN hL₀.le)
    obtain ⟨x₀, hx₀_nonneg, hx₀_le, hx₀_lac⟩ := exists_mem_closed_lacunary
      (k := fun j ↦ k (N + j)) (fun j ↦ hk_pos (N + j)) (fun j ↦ hk_lac (N + j)) hfirst
    have hx₀_small : ‖m • (x₀ : UnitAddCircle)‖ < 1 / 4 := by
      have h1 : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      have hL₀_le : L₀ ≤ 1 / 8 := by
        dsimp [L₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hx₀_norm : ‖(x₀ : UnitAddCircle)‖ ≤ L₀ := by
        rwa [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by
          rw [abs_of_nonneg hx₀_nonneg, abs_one]; linarith only [hx₀_le, hL₀_le]),
          abs_of_nonneg hx₀_nonneg]
      calc ‖m • (x₀ : UnitAddCircle)‖ ≤ |(m : ℝ)| * ‖(x₀ : UnitAddCircle)‖ :=
            UnitAddCircle.norm_zsmul_le m (x₀ : UnitAddCircle)
        _ ≤ (m.natAbs : ℝ) * L₀ := h1 ▸ mul_le_mul_of_nonneg_left hx₀_norm (by positivity)
        _ < 1 / 4 := by simp only [L₀]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    have hev₁ : ∀ᶠ n in 𝒰, ‖k n • (x₀ : UnitAddCircle)‖ < 1 / 4 :=
      hχlim (x₀ : UnitAddCircle) ((isOpen_lt continuous_norm continuous_const).mem_nhds
        (by simpa [show χfun _ = χ _ from rfl, hm_eq] using hx₀_small))
    obtain ⟨n, hn1, hn2⟩ := (hev₁.and (Ultrafilter.of_le atTop (eventually_ge_atTop N))).exists
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn2; linarith only [hn1, hx₀_lac j]
/-- `CompatibleQuasiConvexTopology UnitAddCircle` has cardinality `1`. -/
theorem card_unitAddCircle : #(CompatibleQuasiConvexTopology UnitAddCircle) = 1 :=
  Cardinal.mk_eq_one _
/-- `CompatibleQuasiConvexTopology UnitAddCircle` has cardinal width `1`. -/
theorem cardinalWidth_unitAddCircle :
    Order.cardinalWidth (CompatibleQuasiConvexTopology UnitAddCircle) = 1 :=
  le_antisymm (Order.cardinalWidth_le_card.trans_eq card_unitAddCircle) <| by
    let a : CompatibleQuasiConvexTopology UnitAddCircle := default
    simpa using Order.le_cardinalWidth_of_isAntichain
      ((Set.subsingleton_singleton (a := a)).isAntichain (· ≤ ·))
end TopologicalAddGroup.CompatibleQuasiConvexTopology
end UnitAddCircleRigidity

section OtherWitnesses
/-- The closed unit interval `Set.Icc (0 : ℝ) 1` does not have an order-compact top. -/
theorem Order.not_isOrderCompactTop_Icc_zero_one_real :
    ¬ Order.IsOrderCompactTop (Set.Icc (0 : ℝ) 1) := by
  rintro ⟨t, ht, hct⟩
  obtain rfl : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext <| le_antisymm t.2.2 (ht.2 trivial)
  let S : Set (Set.Icc (0 : ℝ) 1) := {x | x.1 < 1}
  exact lt_irrefl (1 : ℝ) (hct S ⟨⟨0, le_rfl, zero_le_one⟩, show (0 : ℝ) < 1 by norm_num⟩
    (fun x hx y hy ↦ (le_total x y).elim (⟨y, hy, ·, le_rfl⟩) (⟨x, hx, le_rfl, ·⟩))
    ⟨fun _ hx ↦ hx.le, fun u hu ↦ by
      change (1 : ℝ) ≤ u.1; by_contra hlt; push Not at hlt
      exact absurd (hu (a := ⟨(u.1 + 1) / 2, by linarith [u.2.1], by linarith⟩)
        (show (u.1 + 1) / 2 < 1 by linarith)) (by change ¬ (u.1 + 1) / 2 ≤ u.1; linarith)⟩)

namespace TopologicalAddGroup
/-- `(-1, 1) \ {0}` is not quasi-convex in `ℝ`. -/
theorem not_isQuasiConvex_Ioo_sdiff_zero_real :
    ¬ IsQuasiConvex (Set.Ioo (-1 : ℝ) 1 \ {0}) := fun h ↦ by have := h.zero_mem; simp at this
/-- `[1, 2]` is not quasi-convex in `ℝ`. -/
theorem not_isQuasiConvex_Icc_one_two_real :
    ¬ IsQuasiConvex (Set.Icc (1 : ℝ) 2) := fun h ↦ by have := h.zero_mem; norm_num at this
/-- `(-1, 1)` is not quasi-convex in `ℝ`. -/
theorem not_isQuasiConvex_Ioo_real : ¬ IsQuasiConvex (Set.Ioo (-1 : ℝ) 1) := fun h ↦ by
  have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1))).congr fun n ↦ by dsimp only [comp_apply]; push_cast; ring
  have h1 := h.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ⟨by
    linarith [div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity)], sub_lt_self _ (by positivity)⟩)
  simp at h1
/-- The `ℓ^{1/2}`-norm `∑ |x n|^{1/2}` on finitely supported real sequences `ℕ →₀ ℝ`. -/
@[expose] def ellHalfNorm (x : ℕ →₀ ℝ) : ℝ := x.sum fun _ r ↦ Real.sqrt |r|
private lemma ellHalfNorm_neg (x : ℕ →₀ ℝ) : ellHalfNorm (-x) = ellHalfNorm x := by
  simp [ellHalfNorm, Finsupp.sum]
private lemma ellHalfNorm_add_le (x y : ℕ →₀ ℝ) :
    ellHalfNorm (x + y) ≤ ellHalfNorm x + ellHalfNorm y := by
  classical
  simp only [ellHalfNorm]
  rw [Finsupp.sum_of_support_subset (x + y) Finsupp.support_add _ (fun _ _ ↦ by simp),
    Finsupp.sum_of_support_subset x Finset.subset_union_left _ (fun _ _ ↦ by simp),
    Finsupp.sum_of_support_subset y Finset.subset_union_right _ (fun _ _ ↦ by simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ (Real.sqrt_le_sqrt (abs_add_le _ _)).trans ?_
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (abs_nonneg _),
    Real.sq_sqrt (abs_nonneg _)]
  linarith [show 0 ≤ 2 * Real.sqrt |x n| * Real.sqrt |y n| by positivity]
@[instance_reducible] private def ellHalfFilterBasis : AddGroupFilterBasis (ℕ →₀ ℝ) :=
  addGroupFilterBasisOfComm
    {S : Set (ℕ →₀ ℝ) | ∃ ε : ℝ, 0 < ε ∧ S = {x | ellHalfNorm x < ε}} ⟨_, 1, zero_lt_one, rfl⟩
    (by rintro _ _ ⟨ε₁, h₁, rfl⟩ ⟨ε₂, h₂, rfl⟩; exact ⟨_, ⟨min ε₁ ε₂, lt_min h₁ h₂, rfl⟩,
          fun _ (hx : ellHalfNorm _ < min ε₁ ε₂) ↦ ⟨hx.trans_le (min_le_left _ _),
            hx.trans_le (min_le_right _ _)⟩⟩)
    (by rintro _ ⟨ε, hε, rfl⟩; simpa [ellHalfNorm] using hε)
    (by rintro _ ⟨ε, hε, rfl⟩; refine ⟨{x | ellHalfNorm x < ε / 2}, ⟨ε / 2, half_pos hε, rfl⟩, ?_⟩
        rintro z ⟨x, (hx : ellHalfNorm x < ε / 2), y, (hy : ellHalfNorm y < ε / 2), rfl⟩
        exact (ellHalfNorm_add_le x y).trans_lt ((add_lt_add hx hy).trans_eq (add_halves ε)))
    (by rintro _ ⟨ε, hε, rfl⟩; exact ⟨{x | ellHalfNorm x < ε}, ⟨ε, hε, rfl⟩,
          fun x (hx : ellHalfNorm x < ε) ↦ by change ellHalfNorm (-x) < ε; rwa [ellHalfNorm_neg]⟩)
/-- The `ℓ^{1/2}` additive group topology on `ℕ →₀ ℝ`. -/
def ellHalfAddGroupTopology : AddGroupTopology (ℕ →₀ ℝ) :=
  ⟨ellHalfFilterBasis.topology, ellHalfFilterBasis.isTopologicalAddGroup⟩
/-- Zero-neighborhood characterization of `TopologicalAddGroup.ellHalfAddGroupTopology`. -/
theorem mem_nhds_ellHalfAddGroupTopology_iff (U : Set (ℕ →₀ ℝ)) :
    U ∈ @nhds (ℕ →₀ ℝ) ellHalfAddGroupTopology.toTopologicalSpace 0 ↔
      ∃ ε : ℝ, 0 < ε ∧ {x : ℕ →₀ ℝ | ellHalfNorm x < ε} ⊆ U := by
  rw [show ellHalfAddGroupTopology.toTopologicalSpace = ellHalfFilterBasis.topology from rfl,
    ellHalfFilterBasis.nhds_zero_hasBasis.mem_iff]
  exact ⟨fun ⟨_, ⟨ε, hε, rfl⟩, h⟩ ↦ ⟨ε, hε, h⟩, fun ⟨ε, hε, h⟩ ↦ ⟨_, ⟨ε, hε, rfl⟩, h⟩⟩
/-- `TopologicalAddGroup.ellHalfAddGroupTopology` is Hausdorff. -/
theorem t2Space_ellHalfAddGroupTopology :
    @T2Space (ℕ →₀ ℝ) ellHalfAddGroupTopology.toTopologicalSpace := by
  let t : TopologicalSpace (ℕ →₀ ℝ) := ellHalfFilterBasis.topology; change @T2Space (ℕ →₀ ℝ) t
  rw [@AddGroupFilterBasis.t2Space_iff_sInter_subset (ℕ →₀ ℝ) _ t ellHalfFilterBasis rfl]
  intro x hx; rw [Set.mem_singleton_iff]; ext n; by_contra hne
  have hpos : 0 < ellHalfNorm x := lt_of_lt_of_le (Real.sqrt_pos.mpr (abs_pos.mpr hne))
    (Finset.single_le_sum (fun i _ ↦ Real.sqrt_nonneg |x i|) (Finsupp.mem_support_iff.mpr hne))
  exact lt_irrefl _ (show ellHalfNorm x < ellHalfNorm x from
    Set.mem_sInter.mp hx {y | ellHalfNorm y < ellHalfNorm x} ⟨_, hpos, rfl⟩)
/-- `TopologicalAddGroup.ellHalfAddGroupTopology` is not locally quasi-convex. -/
theorem not_isLocallyQuasiConvex_ellHalfAddGroupTopology :
    ¬ @IsLocallyQuasiConvex (ℕ →₀ ℝ) _ ellHalfAddGroupTopology.toTopologicalSpace := by
  intro hlqc; let t := ellHalfAddGroupTopology.toTopologicalSpace
  obtain ⟨V, hV_nhds, hVU, hVqc⟩ := @IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex
    (ℕ →₀ ℝ) _ t hlqc {x | ellHalfNorm x < 1}
    ((mem_nhds_ellHalfAddGroupTopology_iff _).mpr ⟨1, zero_lt_one, Subset.rfl⟩)
  obtain ⟨ε, hε, hεV⟩ := (mem_nhds_ellHalfAddGroupTopology_iff V).mp hV_nhds
  let r : ℝ := (ε / 2) ^ 2; have hr_pos : 0 < r := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / ε ^ 2)
  let N : ℕ := max N₀ 1; have hN_pos : 1 ≤ N := le_max_right N₀ 1
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let w : ℕ →₀ ℝ := Finsupp.indicator (Finset.range N) fun _ _ ↦ r / (N : ℝ)
  have hw_norm : 1 ≤ ellHalfNorm w := by
    have hsum : ellHalfNorm w = (N : ℝ) * Real.sqrt (r / (N : ℝ)) := by
      dsimp [w, ellHalfNorm]; rw [Finsupp.sum_indicator_index _ (fun _ _ ↦ by simp)]
      simp [abs_of_pos (div_pos hr_pos hN_rpos)]
    have hgt : 4 / ε ^ 2 < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left N₀ 1))
    rw [div_lt_iff₀ (by positivity)] at hgt
    exact hsum ▸ (Real.le_sqrt_of_sq_le <| by
      rw [one_pow, mul_pow, Real.sq_sqrt (div_nonneg hr_pos.le hN_rpos.le),
        show (N : ℝ) ^ 2 * (r / (N : ℝ)) = (N : ℝ) * r by field_simp]
      dsimp [r]; linarith).trans_eq (Real.sqrt_sq (by positivity))
  apply (fun h ↦ by linarith only [hw_norm, show ellHalfNorm w < 1 from hVU h] : w ∉ V)
  rw [← hVqc, @mem_prepolar_iff (ℕ →₀ ℝ) _ t]; intro χ hχ
  have hsingle_le (k : ℕ) (_ : k ∈ Finset.range N) :
      ‖χ (Finsupp.single k (r / (N : ℝ)))‖ ≤ 1 / (4 * (N : ℝ)) := by
    refine (UnitAddCircle.forall_nsmul_mem_polarBall_iff hN_pos).mp fun j hj ↦ ?_
    rw [← map_nsmul]; refine hχ _ (hεV ?_)
    have hsmul : j • Finsupp.single k (r / (N : ℝ)) =
        Finsupp.single k ((j : ℝ) * (r / (N : ℝ))) := by
      ext i; by_cases hik : i = k <;> simp [hik, nsmul_eq_mul]
    rw [Set.mem_ofPred_eq, hsmul, ellHalfNorm, Finsupp.sum_single_index (by simp)]
    have hle : |(j : ℝ) * (r / (N : ℝ))| ≤ r := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2)
        (by positivity)).trans_eq (by field_simp)
    refine (Real.sqrt_le_sqrt hle).trans_lt ?_
    dsimp [r]; rw [Real.sqrt_sq (by positivity)]; exact half_lt_self hε
  rw [UnitAddCircle.mem_polarBall_iff, show χ w = ∑ k ∈ Finset.range N,
      χ (Finsupp.single k (r / (N : ℝ))) from by
    rw [show w = ∑ k ∈ Finset.range N, Finsupp.single k (r / (N : ℝ)) from
      Finsupp.indicator_eq_sum_single (Finset.range N) _, map_sum]]
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum hsingle_le).trans_eq (by simp; field_simp)
/-- There exists a Hausdorff topological abelian group in every universe `u` that is not
locally quasi-convex. -/
theorem exists_t2_not_isLocallyQuasiConvex.{u} :
    ∃ (G : Type u) (_ : AddCommGroup G) (t : TopologicalSpace G),
      @IsTopologicalAddGroup G t _ ∧ @T2Space G t ∧ ¬ @IsLocallyQuasiConvex G _ t := by
  let _ : TopologicalSpace (ℕ →₀ ℝ) := ellHalfAddGroupTopology.toTopologicalSpace
  have _ : IsTopologicalAddGroup (ℕ →₀ ℝ) := ellHalfAddGroupTopology.toIsTopologicalAddGroup
  have _ : T2Space (ℕ →₀ ℝ) := t2Space_ellHalfAddGroupTopology
  let e : ULift.{u} (ℕ →₀ ℝ) ≃+ (ℕ →₀ ℝ) :=
    ⟨⟨ULift.down, ULift.up, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let t : TopologicalSpace (ULift.{u} (ℕ →₀ ℝ)) := TopologicalSpace.induced e inferInstance
  let _ : TopologicalSpace (ULift.{u} (ℕ →₀ ℝ)) := t
  have hgrp : IsTopologicalAddGroup (ULift.{u} (ℕ →₀ ℝ)) :=
    isTopologicalAddGroup_induced e.toAddMonoidHom
  have hemb : Topology.IsEmbedding e := ⟨⟨rfl⟩, e.injective⟩
  have ht2 : T2Space (ULift.{u} (ℕ →₀ ℝ)) := hemb.t2Space
  refine ⟨ULift.{u} (ℕ →₀ ℝ), inferInstance, t, hgrp, ht2, fun hlqc ↦ ?_⟩
  have hind : Topology.IsInducing e.symm := ⟨by
    change ellHalfAddGroupTopology.toTopologicalSpace =
      (TopologicalSpace.induced e ellHalfAddGroupTopology.toTopologicalSpace).induced e.symm
    rw [induced_compose]
    have hcomp : (e : ULift.{u} (ℕ →₀ ℝ) → (ℕ →₀ ℝ)) ∘ e.symm = id :=
      funext fun x ↦ e.apply_symm_apply x
    rw [hcomp, induced_id]⟩
  exact not_isLocallyQuasiConvex_ellHalfAddGroupTopology
    (IsLocallyQuasiConvex.of_isInducing e.symm.toAddMonoidHom hind.continuous hind)

end TopologicalAddGroup
end OtherWitnesses
end
end
