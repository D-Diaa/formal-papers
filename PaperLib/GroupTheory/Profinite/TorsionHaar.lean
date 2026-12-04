module

public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

import Mathlib.Topology.Separation.Connected
import TauCeti.RepresentationTheory.Compact.Finite
import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# Normalized Haar Measure, Open Subgroups, and Profinite Coset Concentration

This module develops normalized Haar probability measure infrastructure on compact and profinite
topological groups over `TauCeti.haarProb`:

1. **Compact-group translation invariance and translate intersections**: left and right
   image/preimage and inversion invariance for `TauCeti.haarProb` and its real-valued coercion,
   positivity-to-nonemptiness, inclusion-exclusion lower bounds, and inductive `n`-fold translate
   intersection bounds `1 - n * ε`.
2. **Open normal subgroups and finite quotients**: measure preservation of `QuotientGroup.mk'`,
   exact subgroup and coset masses `|G ⧸ N|⁻¹`, and quotient covering upper bounds for arbitrary
   subsets.
3. **Open subgroup Haar restriction**: identification of `TauCeti.haarProb ↥M.toSubgroup` with the
   normalized comap of `TauCeti.haarProb G` and the corresponding conditional probability identities
   for both `OpenSubgroup` and `OpenNormalSubgroup`.
4. **Profinite closed-set outer approximation and coset supremum**: outer approximation of closed
   sets by finite quotient coverings below any open normal subgroup `M` without second countability,
   together with `sSup {m(N * g ∩ A) / m(N)} = 1`.

## Main declarations

* `MeasureTheory.haarProb_image_mul_left`, `MeasureTheory.haarProb_image_mul_right`,
  `MeasureTheory.haarProb_real_inv`, `MeasureTheory.haarProb_real_mul_left`,
  `MeasureTheory.haarProb_real_preimage_mul_left`, `MeasureTheory.haarProb_real_mul_right`,
  `MeasureTheory.haarProb_real_preimage_mul_right`, `MeasureTheory.nonempty_of_haarProb_pos`,
  `MeasureTheory.nonempty_of_haarProb_real_pos`, `MeasureTheory.haarProb_real_inter_ge`,
  `MeasureTheory.haarProb_real_inter_gt`, `MeasureTheory.haarProb_real_iInter_preimage_mul_ge`,
  `MeasureTheory.haarProb_real_iInter_smul_ge`,
  `MeasureTheory.haarProb_real_iInter_preimage_mul_gt`,
  `MeasureTheory.haarProb_real_iInter_smul_gt`
* `OpenNormalSubgroup.measurePreserving_mk_haarProb`, `OpenNormalSubgroup.haarProb_toSubgroup`,
  `OpenNormalSubgroup.haarProb_real_toSubgroup`, `OpenNormalSubgroup.haarProb_pos`,
  `OpenNormalSubgroup.haarProb_real_pos`, `OpenNormalSubgroup.haarProb_coset_right`,
  `OpenNormalSubgroup.haarProb_coset_left`, `OpenNormalSubgroup.haarProb_real_coset_right`,
  `OpenNormalSubgroup.haarProb_real_coset_left`,
  `OpenNormalSubgroup.haarProb_le_ncard_image_mk_div`,
  `OpenNormalSubgroup.haarProb_real_le_ncard_image_mk_div`,
  `OpenNormalSubgroup.haarProb_real_inter_div_eq`
* `OpenSubgroup.haarProb_pos`, `OpenSubgroup.haarProb_real_pos`,
  `OpenSubgroup.haarProb_toSubgroup_eq_comap`, `OpenSubgroup.haarProb_mul_toSubgroup`,
  `OpenSubgroup.haarProb_real_inter_div_eq`
* `ProfiniteGrp.haarProb_eq_iInf_ncard_image_mk_div_le`,
  `ProfiniteGrp.exists_openNormalSubgroup_le_haarProb_coset_gt`,
  `ProfiniteGrp.sSup_haarProb_coset_inter_div_eq_one`
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

/-! ### 1. Intersection and translation-largeness lemmas on compact groups -/

namespace MeasureTheory

section TranslateSet

variable {G : Type*} [Group G]

private lemma image_mul_left_eq_preimage (g : G) (A : Set G) :
    (fun x ↦ g * x) '' A = (fun x ↦ g⁻¹ * x) ⁻¹' A := by
  ext x
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨g⁻¹ * x, hx, by simp⟩

private lemma image_mul_right_eq_preimage (g : G) (A : Set G) :
    (fun x ↦ x * g) '' A = (fun x ↦ x * g⁻¹) ⁻¹' A := by
  ext x
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x * g⁻¹, hx, by simp⟩

end TranslateSet

section CompactGroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Left multiplication preserves `TauCeti.haarProb` of any set (in image form). -/
theorem haarProb_image_mul_left (g : G) (A : Set G) :
    haarProb G ((fun x ↦ g * x) '' A) = haarProb G A := by
  rw [image_mul_left_eq_preimage, measure_preimage_mul]

/-- Right multiplication preserves `TauCeti.haarProb` of any set (in image form). -/
theorem haarProb_image_mul_right (g : G) (A : Set G) :
    haarProb G ((fun x ↦ x * g) '' A) = haarProb G A := by
  rw [image_mul_right_eq_preimage, measure_preimage_mul_right]

/-- Inversion preserves the real-valued normalized Haar measure of any set. -/
theorem haarProb_real_inv (A : Set G) :
    (haarProb G).real A⁻¹ = (haarProb G).real A := by
  simp only [measureReal_def, Measure.measure_inv]

/-- Left multiplication preserves the real-valued normalized Haar measure (in image form). -/
theorem haarProb_real_mul_left (g : G) (A : Set G) :
    (haarProb G).real ((fun x ↦ g * x) '' A) = (haarProb G).real A := by
  simp only [measureReal_def, haarProb_image_mul_left]

/-- Left multiplication preserves the real-valued normalized Haar measure (in preimage form). -/
theorem haarProb_real_preimage_mul_left (g : G) (A : Set G) :
    (haarProb G).real ((fun x ↦ g * x) ⁻¹' A) = (haarProb G).real A := by
  simp only [measureReal_def, measure_preimage_mul]

/-- Right multiplication preserves the real-valued normalized Haar measure (in image form). -/
theorem haarProb_real_mul_right (g : G) (A : Set G) :
    (haarProb G).real ((fun x ↦ x * g) '' A) = (haarProb G).real A := by
  simp only [measureReal_def, haarProb_image_mul_right]

/-- Right multiplication preserves the real-valued normalized Haar measure (in preimage form). -/
theorem haarProb_real_preimage_mul_right (g : G) (A : Set G) :
    (haarProb G).real ((fun x ↦ x * g) ⁻¹' A) = (haarProb G).real A := by
  simp only [measureReal_def, measure_preimage_mul_right]

/-- A set of positive normalized Haar measure is nonempty. -/
theorem nonempty_of_haarProb_pos {A : Set G} (hA : 0 < haarProb G A) : A.Nonempty :=
  MeasureTheory.nonempty_of_measure_ne_zero hA.ne'

/-- A set of positive real-valued normalized Haar measure is nonempty. -/
theorem nonempty_of_haarProb_real_pos {A : Set G} (hA : 0 < (haarProb G).real A) : A.Nonempty :=
  MeasureTheory.nonempty_of_measureReal_ne_zero hA.ne'

private lemma haarProb_real_add_le_inter {A B : Set G} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    (haarProb G).real A + (haarProb G).real B - 1 ≤ (haarProb G).real (A ∩ B) := by
  have huniv : (haarProb G).real Set.univ = 1 := by simp
  have hcomplAB : (haarProb G).real (A ∩ B) = 1 - (haarProb G).real (A ∩ B)ᶜ := by
    rw [measureReal_compl (hA.inter hB), huniv, sub_sub_cancel]
  have hcomplA : (haarProb G).real Aᶜ = 1 - (haarProb G).real A := by
    rw [measureReal_compl hA, huniv]
  have hcomplB : (haarProb G).real Bᶜ = 1 - (haarProb G).real B := by
    rw [measureReal_compl hB, huniv]
  have hunion : (haarProb G).real (A ∩ B)ᶜ ≤ (haarProb G).real Aᶜ + (haarProb G).real Bᶜ := by
    rw [compl_inter]
    exact measureReal_union_le Aᶜ Bᶜ
  linarith

/-- Inclusion-exclusion lower bound for the normalized Haar measure of the intersection of two
measurable sets. -/
theorem haarProb_real_inter_ge {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {a b : ℝ} (ha : a ≤ (haarProb G).real A) (hb : b ≤ (haarProb G).real B) :
    a + b - 1 ≤ (haarProb G).real (A ∩ B) := by
  linarith [haarProb_real_add_le_inter hA hB]

/-- Strict inclusion-exclusion lower bound for the normalized Haar measure of the intersection of
two measurable sets. -/
theorem haarProb_real_inter_gt {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {a b : ℝ} (ha : a < (haarProb G).real A) (hb : b ≤ (haarProb G).real B) :
    a + b - 1 < (haarProb G).real (A ∩ B) := by
  linarith [haarProb_real_add_le_inter hA hB]

/-- For `n` left-translate preimages `(fun x ↦ g k * x) ⁻¹' A` of a measurable set `A` with
`(haarProb G).real A ≥ 1 - ε`, their intersection has normalized Haar measure at least
`1 - n * ε`. -/
theorem haarProb_real_iInter_preimage_mul_ge {n : ℕ} (g : Fin n → G) {A : Set G}
    (hA : MeasurableSet A) {ε : ℝ} (hε : 1 - ε ≤ (haarProb G).real A) :
    1 - (n : ℝ) * ε ≤ (haarProb G).real (⋂ k : Fin n, (fun x ↦ g k * x) ⁻¹' A) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, iInter_of_empty]
    simp
  | succ n ih =>
    have hsplit : (⋂ k : Fin (n + 1), (fun x ↦ g k * x) ⁻¹' A) =
        (⋂ k : Fin n, (fun x ↦ g (Fin.castSucc k) * x) ⁻¹' A) ∩
          ((fun x ↦ g (Fin.last n) * x) ⁻¹' A) := by
      ext x
      simp only [mem_iInter, mem_inter_iff, Fin.forall_fin_succ']
    have hm1 : MeasurableSet (⋂ k : Fin n, (fun x ↦ g (Fin.castSucc k) * x) ⁻¹' A) :=
      MeasurableSet.iInter fun k ↦
        hA.preimage (continuous_const_mul (g (Fin.castSucc k))).measurable
    have hm2 : MeasurableSet ((fun x ↦ g (Fin.last n) * x) ⁻¹' A) :=
      hA.preimage (continuous_const_mul (g (Fin.last n))).measurable
    have ih' := ih (fun k ↦ g (Fin.castSucc k))
    have hlast : 1 - ε ≤ (haarProb G).real ((fun x ↦ g (Fin.last n) * x) ⁻¹' A) := by
      rwa [haarProb_real_preimage_mul_left]
    rw [hsplit]
    have hbound := haarProb_real_inter_ge hm1 hm2 ih' hlast
    push_cast
    linarith

/-- For `n` left translates `(fun x ↦ g k * x) '' A` of a measurable set `A` with
`(haarProb G).real A ≥ 1 - ε`, their intersection has normalized Haar measure at least
`1 - n * ε`. -/
theorem haarProb_real_iInter_smul_ge {n : ℕ} (g : Fin n → G) {A : Set G}
    (hA : MeasurableSet A) {ε : ℝ} (hε : 1 - ε ≤ (haarProb G).real A) :
    1 - (n : ℝ) * ε ≤ (haarProb G).real (⋂ k : Fin n, (fun x ↦ g k * x) '' A) := by
  have heq : (⋂ k : Fin n, (fun x ↦ g k * x) '' A) =
      ⋂ k : Fin n, (fun x ↦ (g k)⁻¹ * x) ⁻¹' A :=
    Set.iInter_congr fun k ↦ image_mul_left_eq_preimage (g k) A
  rw [heq]
  exact haarProb_real_iInter_preimage_mul_ge (fun k ↦ (g k)⁻¹) hA hε

/-- Strict version of `MeasureTheory.haarProb_real_iInter_preimage_mul_ge`, guarded by `0 < n`:
for `n ≥ 1` and `(haarProb G).real A > 1 - ε`, the intersection of `n` left-translate preimages
has normalized Haar measure strictly greater than `1 - n * ε`. -/
theorem haarProb_real_iInter_preimage_mul_gt {n : ℕ} (hn : 0 < n) (g : Fin n → G) {A : Set G}
    (hA : MeasurableSet A) {ε : ℝ} (hε : 1 - ε < (haarProb G).real A) :
    1 - (n : ℝ) * ε < (haarProb G).real (⋂ k : Fin n, (fun x ↦ g k * x) ⁻¹' A) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero =>
    have hsplit : (⋂ k : Fin 1, (fun x ↦ g k * x) ⁻¹' A) = (fun x ↦ g 0 * x) ⁻¹' A := by
      ext x
      simp [Fin.forall_fin_one]
    rw [hsplit, haarProb_real_preimage_mul_left]
    simpa using hε
  | succ m ih =>
    have hsplit : (⋂ k : Fin (m + 2), (fun x ↦ g k * x) ⁻¹' A) =
        (⋂ k : Fin (m + 1), (fun x ↦ g (Fin.castSucc k) * x) ⁻¹' A) ∩
          ((fun x ↦ g (Fin.last (m + 1)) * x) ⁻¹' A) := by
      ext x
      simp only [mem_iInter, mem_inter_iff, Fin.forall_fin_succ']
    have hm1 : MeasurableSet (⋂ k : Fin (m + 1), (fun x ↦ g (Fin.castSucc k) * x) ⁻¹' A) :=
      MeasurableSet.iInter fun k ↦
        hA.preimage (continuous_const_mul (g (Fin.castSucc k))).measurable
    have hm2 : MeasurableSet ((fun x ↦ g (Fin.last (m + 1)) * x) ⁻¹' A) :=
      hA.preimage (continuous_const_mul (g (Fin.last (m + 1)))).measurable
    have ih' := ih (Nat.succ_pos m) (fun k ↦ g (Fin.castSucc k))
    have hlast : 1 - ε ≤ (haarProb G).real ((fun x ↦ g (Fin.last (m + 1)) * x) ⁻¹' A) := by
      rw [haarProb_real_preimage_mul_left]
      exact hε.le
    rw [hsplit]
    have hbound := haarProb_real_inter_gt hm1 hm2 ih' hlast
    rw [Nat.cast_succ] at hbound
    push_cast
    linarith

/-- Strict version of `MeasureTheory.haarProb_real_iInter_smul_ge`, guarded by `0 < n`:
for `n ≥ 1` and `(haarProb G).real A > 1 - ε`, the intersection of `n` left translates has
normalized Haar measure strictly greater than `1 - n * ε`. -/
theorem haarProb_real_iInter_smul_gt {n : ℕ} (hn : 0 < n) (g : Fin n → G) {A : Set G}
    (hA : MeasurableSet A) {ε : ℝ} (hε : 1 - ε < (haarProb G).real A) :
    1 - (n : ℝ) * ε < (haarProb G).real (⋂ k : Fin n, (fun x ↦ g k * x) '' A) := by
  have heq : (⋂ k : Fin n, (fun x ↦ g k * x) '' A) =
      ⋂ k : Fin n, (fun x ↦ (g k)⁻¹ * x) ⁻¹' A :=
    Set.iInter_congr fun k ↦ image_mul_left_eq_preimage (g k) A
  rw [heq]
  exact haarProb_real_iInter_preimage_mul_gt hn (fun k ↦ (g k)⁻¹) hA hε

end CompactGroup

end MeasureTheory

/-! ### 2. Open normal subgroups and finite quotient Haar preservation -/

namespace OpenNormalSubgroup

section FiniteQuotient

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The quotient map modulo an open normal subgroup `N` is measure-preserving between
`TauCeti.haarProb G` and `TauCeti.haarProb (G ⧸ N.toSubgroup)`. -/
theorem measurePreserving_mk_haarProb (N : OpenNormalSubgroup G)
    [MeasurableSpace (G ⧸ N.toSubgroup)] [BorelSpace (G ⧸ N.toSubgroup)] :
    MeasurePreserving (QuotientGroup.mk' N.toSubgroup)
      (haarProb G) (haarProb (G ⧸ N.toSubgroup)) := by
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have hmeas : Measurable (QuotientGroup.mk' N.toSubgroup) := QuotientGroup.continuous_mk.measurable
  have : ((haarProb G).map (QuotientGroup.mk' N.toSubgroup)).IsMulLeftInvariant :=
    MeasureTheory.isMulLeftInvariant_map (QuotientGroup.mk' N.toSubgroup).toMulHom hmeas
      (QuotientGroup.mk'_surjective N.toSubgroup)
  refine ⟨hmeas, ?_⟩
  rw [eq_smul_count_of_isMulLeftInvariant
      ((haarProb G).map (QuotientGroup.mk' N.toSubgroup)),
    haarProb_eq_smul_count (G ⧸ N.toSubgroup)]

/-- The normalized Haar measure of an open normal subgroup `N` equals `|G ⧸ N|⁻¹`. -/
theorem haarProb_toSubgroup (N : OpenNormalSubgroup G) :
    haarProb G (N : Set G) = (Nat.card (G ⧸ N.toSubgroup) : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace (G ⧸ N.toSubgroup) := borel (G ⧸ N.toSubgroup)
  have : BorelSpace (G ⧸ N.toSubgroup) := ⟨rfl⟩
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have hpre : (N : Set G) = (QuotientGroup.mk' N.toSubgroup) ⁻¹' {(1 : G ⧸ N.toSubgroup)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    rfl
  rw [hpre, (measurePreserving_mk_haarProb N).measure_preimage
      (MeasurableSet.of_discrete).nullMeasurableSet,
    haarProb_singleton]

/-- The real-valued normalized Haar measure of an open normal subgroup `N` equals `|G ⧸ N|⁻¹`. -/
theorem haarProb_real_toSubgroup (N : OpenNormalSubgroup G) :
    (haarProb G).real (N : Set G) = (Nat.card (G ⧸ N.toSubgroup) : ℝ)⁻¹ := by
  simp [measureReal_def, haarProb_toSubgroup]

/-- Every open normal subgroup of a compact topological group has positive Haar probability. -/
theorem haarProb_pos (N : OpenNormalSubgroup G) : 0 < haarProb G (N : Set G) := by
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  rw [haarProb_toSubgroup, ENNReal.inv_pos]
  exact ENNReal.natCast_ne_top _

/-- Every open normal subgroup of a compact topological group has positive real-valued Haar
probability. -/
theorem haarProb_real_pos (N : OpenNormalSubgroup G) :
    0 < (haarProb G).real (N : Set G) :=
  ENNReal.toReal_pos (haarProb_pos N).ne' (measure_ne_top _ _)

/-- Right cosets of an open normal subgroup `N` have normalized Haar measure `|G ⧸ N|⁻¹`. -/
theorem haarProb_coset_right (N : OpenNormalSubgroup G) (g : G) :
    haarProb G ((fun x ↦ x * g) '' (N : Set G)) =
      (Nat.card (G ⧸ N.toSubgroup) : ℝ≥0∞)⁻¹ := by
  rw [MeasureTheory.haarProb_image_mul_right, haarProb_toSubgroup]

/-- Left cosets of an open normal subgroup `N` have normalized Haar measure `|G ⧸ N|⁻¹`. -/
theorem haarProb_coset_left (N : OpenNormalSubgroup G) (g : G) :
    haarProb G ((fun x ↦ g * x) '' (N : Set G)) =
      (Nat.card (G ⧸ N.toSubgroup) : ℝ≥0∞)⁻¹ := by
  rw [MeasureTheory.haarProb_image_mul_left, haarProb_toSubgroup]

/-- Right cosets of an open normal subgroup `N` have real-valued Haar probability `|G ⧸ N|⁻¹`. -/
theorem haarProb_real_coset_right (N : OpenNormalSubgroup G) (g : G) :
    (haarProb G).real ((fun x ↦ x * g) '' (N : Set G)) =
      (Nat.card (G ⧸ N.toSubgroup) : ℝ)⁻¹ := by
  rw [MeasureTheory.haarProb_real_mul_right, haarProb_real_toSubgroup]

/-- Left cosets of an open normal subgroup `N` have real-valued Haar probability `|G ⧸ N|⁻¹`. -/
theorem haarProb_real_coset_left (N : OpenNormalSubgroup G) (g : G) :
    (haarProb G).real ((fun x ↦ g * x) '' (N : Set G)) =
      (Nat.card (G ⧸ N.toSubgroup) : ℝ)⁻¹ := by
  rw [MeasureTheory.haarProb_real_mul_left, haarProb_real_toSubgroup]

/-- For any subset `A : Set G`, the normalized Haar measure of `A` is bounded above by the fraction
of cosets of `N` that intersect `A`. -/
theorem haarProb_le_ncard_image_mk_div (N : OpenNormalSubgroup G) (A : Set G) :
    haarProb G A ≤
      ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ≥0∞) / Nat.card (G ⧸ N.toSubgroup) := by
  let _ : MeasurableSpace (G ⧸ N.toSubgroup) := borel (G ⧸ N.toSubgroup)
  have : BorelSpace (G ⧸ N.toSubgroup) := ⟨rfl⟩
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  calc
    haarProb G A
        ≤ haarProb G
            ((QuotientGroup.mk' N.toSubgroup) ⁻¹' (QuotientGroup.mk' N.toSubgroup '' A)) :=
          measure_mono (subset_preimage_image _ _)
    _ = haarProb (G ⧸ N.toSubgroup) (QuotientGroup.mk' N.toSubgroup '' A) :=
          (measurePreserving_mk_haarProb N).measure_preimage
            (MeasurableSet.of_discrete).nullMeasurableSet
    _ = ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ≥0∞) / Nat.card (G ⧸ N.toSubgroup) :=
          haarProb_apply _ _

/-- Real-valued form of `OpenNormalSubgroup.haarProb_le_ncard_image_mk_div`. -/
theorem haarProb_real_le_ncard_image_mk_div (N : OpenNormalSubgroup G) (A : Set G) :
    (haarProb G).real A ≤
      ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ) / Nat.card (G ⧸ N.toSubgroup) := by
  have h := ENNReal.toReal_mono ?_ (haarProb_le_ncard_image_mk_div N A)
  · simpa [measureReal_def, ENNReal.toReal_div] using h
  · have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end FiniteQuotient

end OpenNormalSubgroup

/-! ### 3. Open subgroup Haar restriction -/

namespace OpenSubgroup

section Restriction

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Every open subgroup of a compact topological group has positive Haar probability. -/
theorem haarProb_pos (M : OpenSubgroup G) : 0 < haarProb G (M : Set G) :=
  M.isOpen.measure_pos (haarProb G) ⟨1, M.one_mem⟩

/-- Every open subgroup of a compact topological group has positive real-valued Haar probability. -/
theorem haarProb_real_pos (M : OpenSubgroup G) : 0 < (haarProb G).real (M : Set G) :=
  ENNReal.toReal_pos (haarProb_pos M).ne' (measure_ne_top _ _)

/-- The normalized Haar probability measure on an open subgroup `M` of a compact topological group
`G` coincides with the normalized comap of `TauCeti.haarProb G` along the subtype inclusion. -/
theorem haarProb_toSubgroup_eq_comap (M : OpenSubgroup G) :
    haarProb ↥M.toSubgroup =
      (haarProb G (M : Set G))⁻¹ • (haarProb G).comap M.toSubgroup.subtype := by
  have hEmb : MeasurableEmbedding (M.toSubgroup.subtype : ↥M.toSubgroup → G) :=
    M.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hLeft : ((haarProb G).comap M.toSubgroup.subtype).IsMulLeftInvariant :=
    Measure.IsMulLeftInvariant.comap (haarProb G) hEmb
  have hPos : haarProb G (M : Set G) ≠ 0 := (haarProb_pos M).ne'
  have hTop : haarProb G (M : Set G) ≠ ⊤ := measure_ne_top _ _
  have huniv :
      ((haarProb G (M : Set G))⁻¹ • (haarProb G).comap M.toSubgroup.subtype)
          Set.univ =
        haarProb ↥M.toSubgroup Set.univ := by
    rw [smul_apply, hEmb.comap_apply, Set.image_univ, Subgroup.coe_subtype, Subtype.range_coe,
      smul_eq_mul, show ((M.toSubgroup : Subgroup G) : Set G) = (M : Set G) from rfl,
      ENNReal.inv_mul_cancel hPos hTop, measure_univ]
  exact (Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ huniv).symm

/-- Product identity for normalized Haar probability restricted to an open subgroup `M`. -/
theorem haarProb_mul_toSubgroup (M : OpenSubgroup G) (S : Set G) :
    haarProb G (M : Set G) *
        haarProb ↥M.toSubgroup (M.toSubgroup.subtype ⁻¹' S) =
      haarProb G ((M : Set G) ∩ S) := by
  have hEmb : MeasurableEmbedding (M.toSubgroup.subtype : ↥M.toSubgroup → G) :=
    M.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have himg : M.toSubgroup.subtype '' (M.toSubgroup.subtype ⁻¹' S) = (M : Set G) ∩ S := by
    ext x
    simp only [mem_image, mem_preimage, Subgroup.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right, mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [haarProb_toSubgroup_eq_comap M, smul_apply, smul_eq_mul, hEmb.comap_apply, himg, ← mul_assoc,
    ENNReal.mul_inv_cancel (haarProb_pos M).ne' (measure_ne_top _ _), one_mul]

/-- Conditional probability quotient identity for normalized Haar measure restricted to an open
subgroup `M`. -/
theorem haarProb_real_inter_div_eq (M : OpenSubgroup G) (S : Set G) :
    (haarProb G).real ((M : Set G) ∩ S) / (haarProb G).real (M : Set G) =
      (haarProb ↥M.toSubgroup).real (M.toSubgroup.subtype ⁻¹' S) := by
  have hmul := congrArg ENNReal.toReal (haarProb_mul_toSubgroup M S)
  simp only [measureReal_def, ENNReal.toReal_mul] at hmul ⊢
  have hpos : 0 < (haarProb G (M : Set G)).toReal := haarProb_real_pos M
  rw [← hmul, mul_div_cancel_left₀ _ hpos.ne']

end Restriction

end OpenSubgroup

namespace OpenNormalSubgroup

section Restriction

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Conditional probability quotient identity for normalized Haar measure restricted to an open
normal subgroup `M`. -/
theorem haarProb_real_inter_div_eq (M : OpenNormalSubgroup G) (S : Set G) :
    (haarProb G).real ((M : Set G) ∩ S) / (haarProb G).real (M : Set G) =
      (haarProb ↥M.toSubgroup).real (M.toSubgroup.subtype ⁻¹' S) :=
  OpenSubgroup.haarProb_real_inter_div_eq M.toOpenSubgroup S

end Restriction

end OpenNormalSubgroup

/-! ### 4. Profinite closed-set coset outer approximation and coset supremum -/

namespace ProfiniteGrp

section ProfiniteHaar

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma preimage_mk'_singleton {N : OpenNormalSubgroup G} (g : G) :
    (QuotientGroup.mk' N.toSubgroup) ⁻¹' {QuotientGroup.mk' N.toSubgroup g} =
      (fun x ↦ x * g) '' (N : Set G) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_image, QuotientGroup.mk'_apply]
  constructor
  · intro hx
    have hmul : x * g⁻¹ ∈ N := by
      have h1 : (QuotientGroup.mk (x * g⁻¹) : G ⧸ N.toSubgroup) = 1 := by
        rw [QuotientGroup.mk_mul, hx, QuotientGroup.mk_inv, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff _).mp h1
    exact ⟨x * g⁻¹, hmul, inv_mul_cancel_right x g⟩
  · rintro ⟨n, hn, rfl⟩
    have hn1 : (QuotientGroup.mk n : G ⧸ N.toSubgroup) = 1 :=
      (QuotientGroup.eq_one_iff n).mpr hn
    rw [QuotientGroup.mk_mul, hn1, one_mul]

/-- In a profinite group, the normalized Haar measure of any closed set `A` equals the infimum of
the quotient covering fractions `|mk' N '' A| / |G ⧸ N|` over open normal subgroups `N ≤ M`. -/
theorem haarProb_eq_iInf_ncard_image_mk_div_le {A : Set G} (hA : IsClosed A)
    (M : OpenNormalSubgroup G) :
    haarProb G A = sInf {r : ℝ≥0∞ | ∃ N : OpenNormalSubgroup G, N ≤ M ∧
      r = ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ≥0∞) /
        Nat.card (G ⧸ N.toSubgroup)} := by
  let S : Set ℝ≥0∞ := {r : ℝ≥0∞ | ∃ N : OpenNormalSubgroup G, N ≤ M ∧
    r = ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ≥0∞) /
      Nat.card (G ⧸ N.toSubgroup)}
  apply le_antisymm
  · refine le_sInf ?_
    rintro r ⟨N, -, rfl⟩
    exact OpenNormalSubgroup.haarProb_le_ncard_image_mk_div N A
  · refine le_of_forall_gt fun t ht ↦ ?_
    obtain ⟨U, hAU, hUo, hUt⟩ := Set.exists_isOpen_lt_of_lt A t ht
    let ι := {N : OpenNormalSubgroup G // N ≤ M}
    let F : ι → Set G := fun N ↦
      (QuotientGroup.mk' N.1.toSubgroup) ⁻¹' (QuotientGroup.mk' N.1.toSubgroup '' A)
    have hF_closed : ∀ N : ι, IsClosed (F N) := fun N ↦ by
      have : DiscreteTopology (G ⧸ N.1.toSubgroup) := QuotientGroup.discreteTopology N.1.isOpen
      exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk
    have hdir : Directed (· ⊇ ·) F := fun N₁ N₂ ↦ by
      refine ⟨⟨N₁.1 ⊓ N₂.1, le_trans inf_le_left N₁.2⟩, ?_, ?_⟩
      · intro x ⟨a, ha, hax⟩
        refine ⟨a, ha, ?_⟩
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hax ⊢
        exact (inf_le_left : N₁.1.toSubgroup ⊓ N₂.1.toSubgroup ≤ N₁.1.toSubgroup) hax
      · intro x ⟨a, ha, hax⟩
        refine ⟨a, ha, ?_⟩
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hax ⊢
        exact (inf_le_right : N₁.1.toSubgroup ⊓ N₂.1.toSubgroup ≤ N₂.1.toSubgroup) hax
    have hinter : (⋂ N : ι, F N) ⊆ A := by
      intro x hx
      by_contra hxA
      let W : Set G := (fun y ↦ x * y) ⁻¹' Aᶜ
      have hWo : IsOpen W := hA.isOpen_compl.preimage (continuous_const_mul x)
      have h1W : (1 : G) ∈ W := by simpa [W] using hxA
      obtain ⟨K, hK⟩ := exist_openNormalSubgroup_sub_open_nhds_of_one hWo h1W
      let N₀ : ι := ⟨K ⊓ M, inf_le_right⟩
      obtain ⟨a, ha, hax⟩ := mem_iInter.mp hx N₀
      have hmem : a⁻¹ * x ∈ N₀.1.toSubgroup := by
        simpa [QuotientGroup.mk'_apply, QuotientGroup.eq] using hax
      have hmemK : x⁻¹ * a ∈ K := by
        have hinv : x⁻¹ * a ∈ N₀.1.toSubgroup := by
          simpa [mul_inv_rev] using N₀.1.toSubgroup.inv_mem hmem
        exact hinv.1
      have ha_compl : x * (x⁻¹ * a) ∈ Aᶜ := hK hmemK
      simp only [mul_inv_cancel_left, mem_compl_iff] at ha_compl
      exact ha_compl ha
    have hdisj : Disjoint Uᶜ (⋂ N : ι, F N) :=
      Set.disjoint_compl_left_iff_subset.mpr (hinter.trans hAU)
    have : Nonempty ι := ⟨⟨M, le_rfl⟩⟩
    obtain ⟨⟨N, hNM⟩, hNU⟩ :=
      hUo.isClosed_compl.isCompact.elim_directed_family_closed F hF_closed hdisj hdir
    have hsub : F ⟨N, hNM⟩ ⊆ U := Set.disjoint_compl_left_iff_subset.mp hNU
    let _ : MeasurableSpace (G ⧸ N.toSubgroup) := borel (G ⧸ N.toSubgroup)
    have : BorelSpace (G ⧸ N.toSubgroup) := ⟨rfl⟩
    have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
    have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    have hr_mem : ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ≥0∞) /
        Nat.card (G ⧸ N.toSubgroup) ∈ S := ⟨N, hNM, rfl⟩
    have hr_le : ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ≥0∞) /
        Nat.card (G ⧸ N.toSubgroup) ≤ haarProb G U := by
      rw [← haarProb_apply (G ⧸ N.toSubgroup) (QuotientGroup.mk' N.toSubgroup '' A),
        ← (OpenNormalSubgroup.measurePreserving_mk_haarProb N).measure_preimage
          (MeasurableSet.of_discrete).nullMeasurableSet]
      exact measure_mono hsub
    exact (sInf_le hr_mem).trans_lt (hr_le.trans_lt hUt)

omit [TotallyDisconnectedSpace G] in
private lemma exists_coset_ge_of_openNormalSubgroup {A : Set G} (hA : IsClosed A)
    (hA_pos : 0 < haarProb G A) (N : OpenNormalSubgroup G) :
    ∃ g ∈ A,
      (haarProb G).real A /
          (((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ) /
            Nat.card (G ⧸ N.toSubgroup)) ≤
        (haarProb G).real ((fun x ↦ x * g) '' (N : Set G) ∩ A) /
          (haarProb G).real (N : Set G) := by
  classical
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  let Q : Set (G ⧸ N.toSubgroup) := QuotientGroup.mk' N.toSubgroup '' A
  let Qfin : Finset (G ⧸ N.toSubgroup) := Q.toFinite.toFinset
  have hQne : Qfin.Nonempty := by
    obtain ⟨a, ha⟩ := MeasureTheory.nonempty_of_haarProb_pos hA_pos
    exact ⟨QuotientGroup.mk' N.toSubgroup a, Q.toFinite.mem_toFinset.mpr ⟨a, ha, rfl⟩⟩
  have hQcard : Qfin.card = Q.ncard := by
    rw [← Set.ncard_coe_finset Qfin, Q.toFinite.coe_toFinset]
  let f : G ⧸ N.toSubgroup → Set G :=
    fun q ↦ (QuotientGroup.mk' N.toSubgroup) ⁻¹' {q} ∩ A
  have hUnion : A = ⋃ q ∈ Qfin, f q := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, f]
    constructor
    · intro hx
      exact ⟨QuotientGroup.mk' N.toSubgroup x,
        Q.toFinite.mem_toFinset.mpr ⟨x, hx, rfl⟩, rfl, hx⟩
    · rintro ⟨_, -, -, hx⟩
      exact hx
  have hdisj : Set.PairwiseDisjoint (Qfin : Set (G ⧸ N.toSubgroup)) f := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.1.symm.trans hx₂.1)
  have hmeas : ∀ q ∈ Qfin, MeasurableSet (f q) := fun q _ ↦
    ((isClosed_discrete {q}).preimage QuotientGroup.continuous_mk).measurableSet.inter
      hA.measurableSet
  have hsum : (haarProb G).real A = ∑ q ∈ Qfin, (haarProb G).real (f q) := by
    rw [hUnion, measureReal_biUnion_finset hdisj hmeas (fun _ _ ↦ measure_ne_top _ _)]
  have hex :
      ∃ q ∈ Qfin, (haarProb G).real A / (Qfin.card : ℝ) ≤ (haarProb G).real (f q) := by
    by_contra hnot
    push Not at hnot
    have hlt : ∑ q ∈ Qfin, (haarProb G).real (f q) <
        ∑ _q ∈ Qfin, (haarProb G).real A / (Qfin.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hQne fun q hq ↦ hnot q hq
    have hcard_pos : (0 : ℝ) < (Qfin.card : ℝ) := Nat.cast_pos.mpr hQne.card_pos
    have hrhs :
        ∑ _q ∈ Qfin, (haarProb G).real A / (Qfin.card : ℝ) = (haarProb G).real A := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    linarith
  obtain ⟨q₀, hq₀, hq₀_le⟩ := hex
  have hq₀_mem : q₀ ∈ Q := Q.toFinite.mem_toFinset.mp hq₀
  obtain ⟨g, hgA, rfl⟩ := hq₀_mem
  refine ⟨g, hgA, ?_⟩
  have hf_eq :
      f (QuotientGroup.mk' N.toSubgroup g) = (fun x ↦ x * g) '' (N : Set G) ∩ A := by
    simp only [f, preimage_mk'_singleton]
  rw [← hf_eq, OpenNormalSubgroup.haarProb_real_toSubgroup]
  have hQ_pos : (0 : ℝ) < (Q.ncard : ℝ) := by
    rw [← hQcard]
    exact Nat.cast_pos.mpr hQne.card_pos
  have hr_pos : (0 : ℝ) < (Nat.card (G ⧸ N.toSubgroup) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hdiv_eq : (haarProb G).real A / ((Q.ncard : ℝ) / Nat.card (G ⧸ N.toSubgroup)) =
      ((haarProb G).real A / (Qfin.card : ℝ)) / (Nat.card (G ⧸ N.toSubgroup) : ℝ)⁻¹ := by
    rw [hQcard]
    field_simp
  rw [hdiv_eq]
  exact div_le_div_of_nonneg_right hq₀_le (inv_nonneg.mpr hr_pos.le)

omit [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma coset_cover_ratio_pos {A : Set G} (hA_ne : A.Nonempty) (N : OpenNormalSubgroup G) :
    0 < ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ) /
      Nat.card (G ⧸ N.toSubgroup) := by
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨a, ha⟩ := hA_ne
  have hQpos : (0 : ℝ) < ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ) :=
    Nat.cast_pos.mpr
      ((Set.ncard_pos (Set.toFinite _)).mpr ⟨QuotientGroup.mk' N.toSubgroup a, ⟨a, ha, rfl⟩⟩)
  exact div_pos hQpos (Nat.cast_pos.mpr Nat.card_pos)

/-- For any closed set `A` of positive Haar probability, any open normal subgroup `M`, and any
`c < 1`, there exist `g ∈ A` and an open normal subgroup `N ≤ M` such that the relative density
`(TauCeti.haarProb G).real ((fun x ↦ x * g) '' (N : Set G) ∩ A) / (TauCeti.haarProb G).real N`
exceeds `c`. -/
theorem exists_openNormalSubgroup_le_haarProb_coset_gt {A : Set G} (hA : IsClosed A)
    (hA_pos : 0 < haarProb G A) (M : OpenNormalSubgroup G) {c : ℝ} (hc : c < 1) :
    ∃ g ∈ A, ∃ N : OpenNormalSubgroup G, N ≤ M ∧
      c < (haarProb G).real ((fun x ↦ x * g) '' (N : Set G) ∩ A) /
        (haarProb G).real (N : Set G) := by
  let m : ℝ := (haarProb G).real A
  have hm_pos : 0 < m := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top _ _)
  have hA_ne : A.Nonempty := MeasureTheory.nonempty_of_haarProb_pos hA_pos
  by_cases hc0 : c ≤ 0
  · obtain ⟨g, hgA, hg_le⟩ := exists_coset_ge_of_openNormalSubgroup hA hA_pos M
    refine ⟨g, hgA, M, le_rfl,
      lt_of_le_of_lt hc0 (lt_of_lt_of_le (div_pos hm_pos (coset_cover_ratio_pos hA_ne M)) hg_le)⟩
  · push Not at hc0
    have hm_lt : m < m / c := (lt_div_iff₀ hc0).mpr (mul_lt_of_lt_one_right hm_pos hc)
    have hA_lt : haarProb G A < ENNReal.ofReal (m / c) := by
      have hm_eq : ENNReal.ofReal m = haarProb G A := ENNReal.ofReal_toReal (measure_ne_top _ _)
      rw [← hm_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hm_pos hc0)).mpr hm_lt
    rw [haarProb_eq_iInf_ncard_image_mk_div_le hA M] at hA_lt
    obtain ⟨r, ⟨N, hNM, rfl⟩, hr_lt⟩ := sInf_lt_iff.mp hA_lt
    have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    have hr_real : ((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ) /
        Nat.card (G ⧸ N.toSubgroup) < m / c := by
      have htoReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr_lt
      simpa [ENNReal.toReal_div, ENNReal.toReal_ofReal (div_pos hm_pos hc0).le] using htoReal
    have hc_lt : c < m / (((QuotientGroup.mk' N.toSubgroup '' A).ncard : ℝ) /
        Nat.card (G ⧸ N.toSubgroup)) := by
      rw [lt_div_iff₀ (coset_cover_ratio_pos hA_ne N), mul_comm]
      exact (lt_div_iff₀ hc0).mp hr_real
    obtain ⟨g, hgA, hg_le⟩ := exists_coset_ge_of_openNormalSubgroup hA hA_pos N
    exact ⟨g, hgA, N, hNM, hc_lt.trans_le hg_le⟩

/-- **Coset density supremum lemma**: for a closed subset `A` of positive Haar probability in a
profinite group `G` and any open normal subgroup `M`, the supremum of
`m(N * g ∩ A) / m(N)` over `g : G` and open normal subgroups `N ≤ M` equals `1`. -/
theorem sSup_haarProb_coset_inter_div_eq_one {A : Set G} (hA : IsClosed A)
    (hA_pos : 0 < haarProb G A) (M : OpenNormalSubgroup G) :
    sSup {r : ℝ | ∃ g : G, ∃ N : OpenNormalSubgroup G, N ≤ M ∧
      r = (haarProb G).real ((fun x ↦ x * g) '' (N : Set G) ∩ A) /
        (haarProb G).real (N : Set G)} = 1 := by
  let S : Set ℝ := {r : ℝ | ∃ g : G, ∃ N : OpenNormalSubgroup G, N ≤ M ∧
    r = (haarProb G).real ((fun x ↦ x * g) '' (N : Set G) ∩ A) /
      (haarProb G).real (N : Set G)}
  have hS_ne : S.Nonempty := by
    obtain ⟨g, -⟩ := MeasureTheory.nonempty_of_haarProb_pos hA_pos
    exact ⟨_, g, M, le_rfl, rfl⟩
  have hS_bdd : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨g, N, -, rfl⟩
    have hpos : 0 < (haarProb G).real (N : Set G) := OpenNormalSubgroup.haarProb_real_pos N
    refine (div_le_one hpos).mpr ?_
    calc
      (haarProb G).real ((fun x ↦ x * g) '' (N : Set G) ∩ A)
          ≤ (haarProb G).real ((fun x ↦ x * g) '' (N : Set G)) :=
            measureReal_mono inter_subset_left (measure_ne_top _ _)
      _ = (haarProb G).real (N : Set G) := MeasureTheory.haarProb_real_mul_right g (N : Set G)
  apply le_antisymm
  · exact csSup_le hS_ne hS_bdd
  · refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨g, -, N, hNM, hgt⟩ :=
      exists_openNormalSubgroup_le_haarProb_coset_gt hA hA_pos M hc
    have hr_mem : (haarProb G).real ((fun x ↦ x * g) '' (N : Set G) ∩ A) /
        (haarProb G).real (N : Set G) ∈ S := ⟨g, N, hNM, rfl⟩
    exact hgt.trans_le (le_csSup ⟨1, hS_bdd⟩ hr_mem)

end ProfiniteHaar

end ProfiniteGrp
