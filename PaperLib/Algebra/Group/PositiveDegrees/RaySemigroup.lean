module

public import TauCeti.Algebra.PositiveDegrees.Ray.Map

/-!
# Multiplier Numerical Monoids and Minimal Degrees on Supported Primitive Rays

This module develops the numerical submonoid of allowed natural multipliers along a supported
primitive ray of a positive degree structure on an abelian group, its minimal positive multiplier
and minimal ray degree, four-way saturation characterizations, cutoff-order threshold and
ray-slice cardinality bounds, and multiplier transport along morphisms of positive degree
structures.

## Main declarations

- `SupportedRay.multiplierMonoid`, `SupportedRay.rayDegreesEquiv`: the additive submonoid
  `{m : ℕ | m • w.generator ∈ d.monoid}` of allowed natural multipliers on a supported primitive
  ray `w`, and the addition-preserving bijection between positive elements of
  `SupportedRay.multiplierMonoid w` and `w.rayDegrees`.
- `SupportedRay.minMultiplier`, `SupportedRay.minElem`, `SupportedRay.minDegree`: the least
  positive natural multiplier in `SupportedRay.multiplierMonoid w`, the unique minimal-degree ray
  element `SupportedRay.minMultiplier w • w.generator ∈ w.rayDegrees`, and its positive natural
  degree `SupportedRay.minDegree w`.
- `SupportedRay.minDegree_le_degree`, `SupportedRay.degree_eq_minDegree_iff`: sharp lower bound
  and uniqueness of `SupportedRay.minElem w` among elements of `w.rayDegrees`.
- `SupportedRay.generator_mem_monoid_tfae`, `SupportedRay.minMultiplier_eq_one_iff`,
  `SupportedRay.multiplierMonoid_eq_top_iff`, `SupportedRay.minElem_eq_generator_iff`: four-way
  equivalence characterizing when the primitive generator `w.generator` itself belongs to
  `d.monoid`, together with saturation corollaries under `d.monoid.NSMulSaturated`.
- `PositiveDegrees.mem_raysAtOrder_iff_minDegree_le`, `PositiveDegrees.iUnion_raysAtOrder`,
  `SupportedRay.finite_rayDegrees_inter_cutoff`, `SupportedRay.card_rayDegrees_inter_cutoff_le`:
  characterization of `d.raysAtOrder k` by `SupportedRay.minDegree w ≤ k`, exhaustion of all
  supported rays, and torsion-free-independent finiteness and `⌊k / δ(g_w)⌋` cardinality bound on
  `w.rayDegrees ∩ d.cutoff k`.
- `SupportedRay.mul_mapMultiplier_mem_multiplierMonoid`, `SupportedRay.minMultiplier_map_le`,
  `SupportedRay.mem_raysAtOrder_modulus_of_image_inter_cutoff_nonempty`: transport of multiplier
  monoids and minimal multipliers along `PositiveDegreeMap`, plus explicit separating examples
  `PositiveDegrees.cuspPositiveDegrees`, `PositiveDegrees.cuspRay`, and
  `PositiveDegrees.doubleNonnegIntegersMap`.
-/

public section

namespace SupportedRay

open TauCeti (PositiveDegrees SupportedRay PositiveDegreeMap)
open TauCeti.SupportedRay (mem_rayDegrees ne_zero_of_mem_rayDegrees)

section MultiplierMonoid

variable {N : Type*} [AddCommGroup N] {d : PositiveDegrees N}

/-- The numerical additive submonoid `{m : ℕ | m • w.generator ∈ d.monoid}` of allowed natural
multipliers along a supported primitive ray `w`. -/
def multiplierMonoid (w : SupportedRay d) : AddSubmonoid ℕ where
  carrier := {m : ℕ | m • w.generator ∈ d.monoid}
  zero_mem' := by simp [d.monoid.zero_mem]
  add_mem' {a b} ha hb := by
    change (a + b) • w.generator ∈ d.monoid
    rw [add_nsmul]
    exact d.monoid.add_mem ha hb

/-- Carrier equation for `SupportedRay.multiplierMonoid`. -/
theorem multiplierMonoid_def (w : SupportedRay d) :
    (multiplierMonoid w : Set ℕ) = {m : ℕ | m • w.generator ∈ d.monoid} := (rfl)

/-- Membership criterion for `SupportedRay.multiplierMonoid`. -/
@[simp, grind =]
theorem mem_multiplierMonoid {w : SupportedRay d} {m : ℕ} :
    m ∈ multiplierMonoid w ↔ m • w.generator ∈ d.monoid := Iff.rfl

/-- Natural multiples of `w.generator` are distinct because `w.generator` is primitive. -/
theorem nsmul_generator_injective (w : SupportedRay d) :
    Function.Injective (fun m : ℕ ↦ m • w.generator) := by
  intro m₁ m₂ h
  have hz : (m₁ : ℤ) • w.generator = (m₂ : ℤ) • w.generator := by
    simpa only [natCast_zsmul] using h
  exact Int.ofNat.inj (w.isPrimitive.zsmul_left_injective hz)

/-- A natural multiple `m • w.generator` lies in `w.rayDegrees` if and only if `0 < m` and
`m ∈ multiplierMonoid w`. -/
@[simp, grind =]
theorem nsmul_mem_rayDegrees_iff (w : SupportedRay d) (m : ℕ) :
    m • w.generator ∈ w.rayDegrees ↔ 0 < m ∧ m ∈ multiplierMonoid w := by
  have hz := w.zsmul_mem_rayDegrees_iff (m : ℤ)
  rw [natCast_zsmul] at hz
  rw [hz, mem_multiplierMonoid]
  exact ⟨fun ⟨hpos, hm⟩ ↦ ⟨by omega, hm⟩, fun ⟨hpos, hm⟩ ↦ ⟨by omega, hm⟩⟩

/-- Every supported primitive ray admits at least one strictly positive multiplier in
`multiplierMonoid w`. -/
theorem exists_pos_mem_multiplierMonoid (w : SupportedRay d) :
    ∃ m : ℕ, 0 < m ∧ m ∈ multiplierMonoid w := by
  obtain ⟨a, ha, haw⟩ := w.supported
  refine ⟨a.toNat, by omega, ?_⟩
  rw [mem_multiplierMonoid, ← natCast_zsmul, Int.toNat_of_nonneg ha.le]
  exact haw

private theorem exists_pos_nsmul_of_mem_rayDegrees {w : SupportedRay d} {n : N}
    (hn : n ∈ w.rayDegrees) :
    ∃ m : ℕ, (0 < m ∧ m ∈ multiplierMonoid w) ∧ n = m • w.generator := by
  obtain ⟨hnP, a, ha, rfl⟩ := mem_rayDegrees.mp hn
  refine ⟨a.toNat, ⟨by omega, ?_⟩, ?_⟩
  · rw [mem_multiplierMonoid, ← natCast_zsmul, Int.toNat_of_nonneg ha.le]
    exact hnP
  · rw [← natCast_zsmul, Int.toNat_of_nonneg ha.le]

/-- Scalar multiplication `m ↦ m • w.generator` restricts to an explicit bijection between
positive elements of `multiplierMonoid w` and actual ray degrees `w.rayDegrees`. -/
noncomputable def rayDegreesEquiv (w : SupportedRay d) :
    {m : ℕ // 0 < m ∧ m ∈ multiplierMonoid w} ≃ w.rayDegrees where
  toFun m := ⟨m.1 • w.generator, (nsmul_mem_rayDegrees_iff w m.1).mpr m.2⟩
  invFun n :=
    ⟨(exists_pos_nsmul_of_mem_rayDegrees n.2).choose,
      (exists_pos_nsmul_of_mem_rayDegrees n.2).choose_spec.1⟩
  left_inv m := by
    ext
    exact nsmul_generator_injective w
      (exists_pos_nsmul_of_mem_rayDegrees
        ((nsmul_mem_rayDegrees_iff w m.1).mpr m.2)).choose_spec.2.symm
  right_inv n := by
    ext
    exact (exists_pos_nsmul_of_mem_rayDegrees n.2).choose_spec.2.symm

/-- Coercion of `rayDegreesEquiv w m` to the ambient group `N` is `m.1 • w.generator`. -/
@[simp]
theorem coe_rayDegreesEquiv (w : SupportedRay d)
    (m : {m : ℕ // 0 < m ∧ m ∈ multiplierMonoid w}) :
    (rayDegreesEquiv w m : N) = m.1 • w.generator := (rfl)

/-- Applying `(rayDegreesEquiv w).symm` to `m • w.generator` recovers the multiplier `m`. -/
@[simp]
theorem coe_rayDegreesEquiv_symm_nsmul (w : SupportedRay d) (m : ℕ)
    (hm : 0 < m) (hmem : m ∈ multiplierMonoid w) :
    ((rayDegreesEquiv w).symm ⟨m • w.generator,
      (nsmul_mem_rayDegrees_iff w m).mpr ⟨hm, hmem⟩⟩ : ℕ) = m := by
  have heq := (rayDegreesEquiv w).symm_apply_apply ⟨m, hm, hmem⟩
  exact congrArg Subtype.val heq

/-- `rayDegreesEquiv` preserves addition of positive allowed multipliers. -/
theorem coe_rayDegreesEquiv_add (w : SupportedRay d) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hmem₁ : m₁ ∈ multiplierMonoid w)
    (hm₂ : 0 < m₂) (hmem₂ : m₂ ∈ multiplierMonoid w) :
    (rayDegreesEquiv w ⟨m₁ + m₂, add_pos hm₁ hm₂,
      (multiplierMonoid w).add_mem hmem₁ hmem₂⟩ : N) =
      (rayDegreesEquiv w ⟨m₁, hm₁, hmem₁⟩ : N) +
        (rayDegreesEquiv w ⟨m₂, hm₂, hmem₂⟩ : N) := by
  simp [add_nsmul]

/-- The minimal multiplier of a supported primitive ray `w`, defined as the greatest lower bound
of `{m : ℕ | 0 < m ∧ m ∈ multiplierMonoid w}`. -/
noncomputable def minMultiplier (w : SupportedRay d) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∈ multiplierMonoid w}

/-- Unfolding equation for `SupportedRay.minMultiplier`. -/
theorem minMultiplier_def (w : SupportedRay d) :
    minMultiplier w = sInf {m : ℕ | 0 < m ∧ m ∈ multiplierMonoid w} := (rfl)

private theorem minMultiplier_mem_set (w : SupportedRay d) :
    minMultiplier w ∈ {m : ℕ | 0 < m ∧ m ∈ multiplierMonoid w} :=
  Nat.sInf_mem (exists_pos_mem_multiplierMonoid w)

/-- The minimal multiplier of a supported primitive ray is strictly positive. -/
theorem minMultiplier_pos (w : SupportedRay d) : 0 < minMultiplier w :=
  (minMultiplier_mem_set w).1

/-- The minimal multiplier belongs to `multiplierMonoid w`. -/
theorem minMultiplier_mem_multiplierMonoid (w : SupportedRay d) :
    minMultiplier w ∈ multiplierMonoid w :=
  (minMultiplier_mem_set w).2

/-- Every positive allowed multiplier on `w` is at least `minMultiplier w`. -/
theorem minMultiplier_le (w : SupportedRay d) {m : ℕ} (hm : 0 < m)
    (hmem : m ∈ multiplierMonoid w) : minMultiplier w ≤ m :=
  Nat.sInf_le ⟨hm, hmem⟩

/-- Characterization of `minMultiplier w` as the unique least positive member of
`multiplierMonoid w`. -/
theorem minMultiplier_eq_iff (w : SupportedRay d) {m : ℕ} :
    minMultiplier w = m ↔
      0 < m ∧ m ∈ multiplierMonoid w ∧
        ∀ k : ℕ, 0 < k → k ∈ multiplierMonoid w → m ≤ k := by
  constructor
  · rintro rfl
    exact ⟨minMultiplier_pos w, minMultiplier_mem_multiplierMonoid w,
      fun _ hk hmem ↦ minMultiplier_le w hk hmem⟩
  · rintro ⟨hm, hmem, hmin⟩
    exact le_antisymm (minMultiplier_le w hm hmem)
      (hmin (minMultiplier w) (minMultiplier_pos w) (minMultiplier_mem_multiplierMonoid w))

/-- The minimal ray element `minMultiplier w • w.generator` on `w`. -/
noncomputable def minElem (w : SupportedRay d) : N :=
  minMultiplier w • w.generator

/-- Unfolding equation for `SupportedRay.minElem`. -/
theorem minElem_def (w : SupportedRay d) :
    minElem w = minMultiplier w • w.generator := (rfl)

/-- The minimal ray element `minElem w` belongs to the allowed monoid `d.monoid`. -/
theorem minElem_mem_monoid (w : SupportedRay d) : minElem w ∈ d.monoid :=
  minMultiplier_mem_multiplierMonoid w

/-- The minimal ray element `minElem w` belongs to `w.rayDegrees`. -/
theorem minElem_mem_rayDegrees (w : SupportedRay d) : minElem w ∈ w.rayDegrees :=
  (nsmul_mem_rayDegrees_iff w (minMultiplier w)).mpr
    ⟨minMultiplier_pos w, minMultiplier_mem_multiplierMonoid w⟩

/-- The minimal ray element `minElem w` of a supported primitive ray is nonzero. -/
theorem minElem_ne_zero (w : SupportedRay d) : minElem w ≠ 0 :=
  ne_zero_of_mem_rayDegrees (minElem_mem_rayDegrees w)

/-- The minimal ray degree `minDegree w : ℕ` on `w`, equal to `(d.degree (minElem w)).toNat` where
`0 < d.degree (minElem w)`. -/
noncomputable def minDegree (w : SupportedRay d) : ℕ :=
  (d.degree (minElem w)).toNat

/-- Unfolding equation for `SupportedRay.minDegree`. -/
theorem minDegree_def (w : SupportedRay d) :
    minDegree w = (d.degree (minElem w)).toNat := (rfl)

/-- Casting `minDegree w : ℕ` to `ℤ` recovers `d.degree (minElem w)`. -/
@[simp]
theorem natCast_minDegree (w : SupportedRay d) :
    (minDegree w : ℤ) = d.degree (minElem w) :=
  Int.toNat_of_nonneg (d.degree_nonneg (minElem_mem_monoid w))

/-- The minimal ray degree of any supported primitive ray is strictly positive. -/
theorem minDegree_pos (w : SupportedRay d) : 0 < minDegree w := by
  have hpos : 0 < d.degree (minElem w) :=
    d.degree_pos (minElem_mem_monoid w) (minElem_ne_zero w)
  rw [← natCast_minDegree w] at hpos
  exact_mod_cast hpos

/-- As an integer, `minDegree w` factors as `minMultiplier w * d.degree w.generator`. -/
theorem natCast_minDegree_eq_mul (w : SupportedRay d) :
    (minDegree w : ℤ) = minMultiplier w * d.degree w.generator := by
  rw [natCast_minDegree, minElem_def, map_nsmul, nsmul_eq_mul]

/-- The natural version `(d.degree w.generator).toNat` is strictly positive for every supported
primitive ray `w`, guarding natural division by `(d.degree w.generator).toNat`. -/
theorem degree_generator_toNat_pos (w : SupportedRay d) :
    0 < (d.degree w.generator).toNat := by
  have hpos := w.degree_generator_pos
  omega

/-- Every actual ray degree `n ∈ w.rayDegrees` has degree at least `minDegree w`. -/
theorem minDegree_le_degree (w : SupportedRay d) {n : N} (hn : n ∈ w.rayDegrees) :
    (minDegree w : ℤ) ≤ d.degree n := by
  obtain ⟨m, ⟨hm, hmem⟩, rfl⟩ := exists_pos_nsmul_of_mem_rayDegrees hn
  rw [natCast_minDegree_eq_mul, map_nsmul, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (minMultiplier_le w hm hmem)) w.degree_generator_pos.le

/-- Among actual ray degrees `n ∈ w.rayDegrees`, `minElem w` is the unique element attaining the
minimal degree `minDegree w`. -/
theorem degree_eq_minDegree_iff (w : SupportedRay d) {n : N} (hn : n ∈ w.rayDegrees) :
    d.degree n = minDegree w ↔ n = minElem w := by
  obtain ⟨m, ⟨hm, hmem⟩, rfl⟩ := exists_pos_nsmul_of_mem_rayDegrees hn
  rw [natCast_minDegree_eq_mul, minElem_def, map_nsmul, nsmul_eq_mul]
  have hdg : d.degree w.generator ≠ 0 := w.degree_generator_pos.ne'
  constructor
  · intro heq
    have hm_eq : (m : ℤ) = minMultiplier w := mul_right_cancel₀ hdg heq
    rw [Int.ofNat.inj hm_eq]
  · intro heq
    rw [nsmul_generator_injective w heq]

/-- Four-way equivalence characterizing when the primitive generator `w.generator` of a supported
ray `w` belongs to `d.monoid`. -/
theorem generator_mem_monoid_tfae (w : SupportedRay d) :
    [w.generator ∈ d.monoid,
      minMultiplier w = 1,
      multiplierMonoid w = ⊤,
      minElem w = w.generator].TFAE := by
  tfae_have 1 → 2 := fun hgen ↦ by
    have h1 : 1 ∈ multiplierMonoid w := by simpa [mem_multiplierMonoid] using hgen
    exact le_antisymm (minMultiplier_le w Nat.one_pos h1) (minMultiplier_pos w)
  tfae_have 2 → 3 := fun hmin ↦ by
    ext m
    simp only [AddSubmonoid.mem_top, iff_true]
    have h1 : 1 ∈ multiplierMonoid w := hmin ▸ minMultiplier_mem_multiplierMonoid w
    simpa using (multiplierMonoid w).nsmul_mem h1 m
  tfae_have 3 → 4 := fun htop ↦ by
    have h1 : 1 ∈ multiplierMonoid w := by simp [htop]
    have hmin : minMultiplier w = 1 :=
      le_antisymm (minMultiplier_le w Nat.one_pos h1) (minMultiplier_pos w)
    simp [minElem_def, hmin]
  tfae_have 4 → 1 := fun helem ↦ helem ▸ minElem_mem_monoid w
  tfae_finish

/-- `minMultiplier w = 1` if and only if `w.generator ∈ d.monoid`. -/
@[simp, grind =]
theorem minMultiplier_eq_one_iff (w : SupportedRay d) :
    minMultiplier w = 1 ↔ w.generator ∈ d.monoid :=
  (generator_mem_monoid_tfae w).out 2 1

/-- `multiplierMonoid w = ⊤` if and only if `w.generator ∈ d.monoid`. -/
@[simp, grind =]
theorem multiplierMonoid_eq_top_iff (w : SupportedRay d) :
    multiplierMonoid w = ⊤ ↔ w.generator ∈ d.monoid :=
  (generator_mem_monoid_tfae w).out 3 1

/-- `minElem w = w.generator` if and only if `w.generator ∈ d.monoid`. -/
@[simp, grind =]
theorem minElem_eq_generator_iff (w : SupportedRay d) :
    minElem w = w.generator ↔ w.generator ∈ d.monoid :=
  (generator_mem_monoid_tfae w).out 4 1

/-- When `d.monoid` is saturated under positive natural multiples, every supported ray has minimal
multiplier `1`. -/
theorem minMultiplier_eq_one_of_nsmulSaturated (w : SupportedRay d)
    (hsat : d.monoid.NSMulSaturated) : minMultiplier w = 1 :=
  (minMultiplier_eq_one_iff w).mpr (w.generator_mem_of_nsmulSaturated hsat)

/-- When `d.monoid` is saturated under positive natural multiples, every supported ray has full
multiplier monoid `⊤ : AddSubmonoid ℕ`. -/
theorem multiplierMonoid_eq_top_of_nsmulSaturated (w : SupportedRay d)
    (hsat : d.monoid.NSMulSaturated) : multiplierMonoid w = ⊤ :=
  (multiplierMonoid_eq_top_iff w).mpr (w.generator_mem_of_nsmulSaturated hsat)

/-- When `d.monoid` is saturated under positive natural multiples, `minElem w = w.generator`. -/
theorem minElem_eq_generator_of_nsmulSaturated (w : SupportedRay d)
    (hsat : d.monoid.NSMulSaturated) : minElem w = w.generator :=
  (minElem_eq_generator_iff w).mpr (w.generator_mem_of_nsmulSaturated hsat)

/-- Without requiring `N` to be torsion-free, the bounded-degree slice `w.rayDegrees ∩ d.cutoff k`
along any supported ray is finite. -/
theorem finite_rayDegrees_inter_cutoff (w : SupportedRay d) (k : ℕ) :
    (w.rayDegrees ∩ d.cutoff k).Finite :=
  (d.finite_cutoff k).subset Set.inter_subset_right

/-- Without requiring `N` to be torsion-free, `Nat.card ↥(w.rayDegrees ∩ d.cutoff k)` is at most
`k / (d.degree w.generator).toNat` (with `0 < (d.degree w.generator).toNat` by
`degree_generator_toNat_pos`). -/
theorem card_rayDegrees_inter_cutoff_le (w : SupportedRay d) (k : ℕ) :
    Nat.card ↥(w.rayDegrees ∩ d.cutoff k) ≤ k / (d.degree w.generator).toNat := by
  let gdeg : ℕ := (d.degree w.generator).toNat
  have hgdeg_cast : (gdeg : ℤ) = d.degree w.generator :=
    Int.toNat_of_nonneg w.degree_generator_pos.le
  have hsub : ∀ x : ↥(w.rayDegrees ∩ d.cutoff k),
      (exists_pos_nsmul_of_mem_rayDegrees x.2.1).choose ∈
        Finset.Icc 1 (k / gdeg) := by
    intro x
    let m := (exists_pos_nsmul_of_mem_rayDegrees x.2.1).choose
    have hm_pos : 0 < m := (exists_pos_nsmul_of_mem_rayDegrees x.2.1).choose_spec.1.1
    have hx_eq : (x : N) = m • w.generator :=
      (exists_pos_nsmul_of_mem_rayDegrees x.2.1).choose_spec.2
    have hdeg_le : d.degree (x : N) ≤ k := (d.mem_cutoff.mp x.2.2).2
    rw [hx_eq, map_nsmul, nsmul_eq_mul, ← hgdeg_cast] at hdeg_le
    have hmul_le : m * gdeg ≤ k := by exact_mod_cast hdeg_le
    exact Finset.mem_Icc.mpr ⟨hm_pos,
      (Nat.le_div_iff_mul_le (degree_generator_toNat_pos w)).mpr hmul_le⟩
  let φ : ↥(w.rayDegrees ∩ d.cutoff k) → ↥(Finset.Icc 1 (k / gdeg)) :=
    fun x ↦ ⟨(exists_pos_nsmul_of_mem_rayDegrees x.2.1).choose, hsub x⟩
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hm : (exists_pos_nsmul_of_mem_rayDegrees x.2.1).choose =
        (exists_pos_nsmul_of_mem_rayDegrees y.2.1).choose :=
      congrArg Subtype.val hxy
    apply Subtype.ext
    rw [(exists_pos_nsmul_of_mem_rayDegrees x.2.1).choose_spec.2,
      (exists_pos_nsmul_of_mem_rayDegrees y.2.1).choose_spec.2, hm]
  have hle := Nat.card_le_card_of_injective φ hφ_inj
  have hcard_icc : Nat.card ↥(Finset.Icc 1 (k / gdeg)) = k / gdeg := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
    exact Nat.add_sub_cancel _ 1
  exact hcard_icc ▸ hle

/-- Set-cardinality form of `card_rayDegrees_inter_cutoff_le`:
`(w.rayDegrees ∩ d.cutoff k).ncard ≤ k / (d.degree w.generator).toNat`. -/
theorem ncard_rayDegrees_inter_cutoff_le (w : SupportedRay d) (k : ℕ) :
    (w.rayDegrees ∩ d.cutoff k).ncard ≤ k / (d.degree w.generator).toNat := by
  rw [Set.ncard_def]
  exact card_rayDegrees_inter_cutoff_le w k

end MultiplierMonoid

end SupportedRay

namespace PositiveDegrees

open TauCeti (PositiveDegrees SupportedRay)
open TauCeti.PositiveDegrees (mem_raysAtOrder)

variable {N : Type*} [AddCommGroup N] (d : PositiveDegrees N)

/-- A supported ray `w` occurs at cutoff order `k` if and only if its minimal ray degree satisfies
`SupportedRay.minDegree w ≤ k`. -/
theorem mem_raysAtOrder_iff_minDegree_le {k : ℕ} {w : SupportedRay d} :
    w ∈ d.raysAtOrder k ↔ SupportedRay.minDegree w ≤ k := by
  rw [mem_raysAtOrder]
  constructor
  · rintro ⟨n, hn, hle⟩
    have hmin := (SupportedRay.minDegree_le_degree w hn).trans hle
    exact_mod_cast hmin
  · intro hle
    exact ⟨SupportedRay.minElem w, SupportedRay.minElem_mem_rayDegrees w, by
      rw [← SupportedRay.natCast_minDegree w]
      exact Int.ofNat_le.mpr hle⟩

/-- Every supported primitive ray occurs at some finite cutoff order, so the union of
`d.raysAtOrder k` over `k : ℕ` is `Set.univ`. -/
theorem iUnion_raysAtOrder : (⋃ k : ℕ, d.raysAtOrder k) = Set.univ := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨SupportedRay.minDegree w, (mem_raysAtOrder_iff_minDegree_le d).mpr le_rfl⟩

end PositiveDegrees

namespace SupportedRay

open TauCeti (PositiveDegrees SupportedRay PositiveDegreeMap)
open TauCeti.SupportedRay (mem_rayDegrees)

section Transport

variable {N M : Type*} [AddCommGroup N] [AddCommGroup M]
variable {d : PositiveDegrees N} {e : PositiveDegrees M}

/-- When the target group `M` is free over `ℤ`, transporting a multiplier `m ∈ multiplierMonoid w`
along `T : PositiveDegreeMap d e` places `m * (w.mapMultiplier T).toNat` in
`multiplierMonoid (w.map T)`. -/
theorem mul_mapMultiplier_mem_multiplierMonoid [Module.Free ℤ M]
    (w : SupportedRay d) (T : PositiveDegreeMap d e) {m : ℕ}
    (hm : m ∈ multiplierMonoid w) :
    m * (w.mapMultiplier T).toNat ∈ multiplierMonoid (w.map T) := by
  rw [mem_multiplierMonoid]
  have hb : ((w.mapMultiplier T).toNat : ℤ) = w.mapMultiplier T :=
    Int.toNat_of_nonneg (w.mapMultiplier_pos T).le
  have hcalc : (m * (w.mapMultiplier T).toNat) • (w.map T).generator =
      T (m • w.generator) := by
    rw [← natCast_zsmul, Nat.cast_mul, hb, ← w.map_zsmul_generator T (m : ℤ), natCast_zsmul]
  rw [hcalc]
  exact T.map_mem hm

/-- When `M` is free over `ℤ`, the minimal multiplier of the transported ray `w.map T` is bounded
above by `minMultiplier w * (w.mapMultiplier T).toNat`. -/
theorem minMultiplier_map_le [Module.Free ℤ M]
    (w : SupportedRay d) (T : PositiveDegreeMap d e) :
    minMultiplier (w.map T) ≤ minMultiplier w * (w.mapMultiplier T).toNat := by
  have hb_pos : 0 < (w.mapMultiplier T).toNat := by
    have := w.mapMultiplier_pos T
    omega
  exact minMultiplier_le (w.map T) (Nat.mul_pos (minMultiplier_pos w) hb_pos)
    (mul_mapMultiplier_mem_multiplierMonoid w T (minMultiplier_mem_multiplierMonoid w))

/-- Without requiring `M` to be free over `ℤ`, if an actual ray degree on `w` maps into the target
cutoff `e.cutoff k` under `T : PositiveDegreeMap d e`, then `w` lies in
`d.raysAtOrder (T.modulus k)`. -/
theorem mem_raysAtOrder_modulus_of_image_inter_cutoff_nonempty
    (w : SupportedRay d) (T : PositiveDegreeMap d e) {k : ℕ}
    (h : ((T '' w.rayDegrees) ∩ e.cutoff k).Nonempty) :
    w ∈ d.raysAtOrder (T.modulus k) := by
  obtain ⟨_, ⟨n, hn, rfl⟩, hk⟩ := h
  exact d.mem_raysAtOrder.mpr ⟨n, hn,
    T.degree_le k (mem_rayDegrees.mp hn).1 (e.mem_cutoff.mp hk).2⟩

end Transport

end SupportedRay

namespace PositiveDegrees

open TauCeti (PositiveDegrees SupportedRay PositiveDegreeMap isPrimitive_def)
open TauCeti.PositiveDegrees (nonnegIntegers mem_nonnegIntegers_monoid nonnegIntegers_degree
  raysAtOrder_zero)
open TauCeti.SupportedRay (mem_rayDegrees)

section SeparatingExamples

/-- The numerical cusp submonoid `AddSubmonoid.closure {2, 3} ≤ ℤ` equipped with the identity
degree homomorphism `AddMonoidHom.id ℤ`. -/
def cuspPositiveDegrees : PositiveDegrees ℤ where
  monoid := AddSubmonoid.closure ({2, 3} : Set ℤ)
  degree := AddMonoidHom.id ℤ
  degree_pos {n} hn hne := by
    have hnonneg : 0 ≤ n := by
      refine AddSubmonoid.closure_induction (fun x hx ↦ ?_) le_rfl
        (fun _ _ _ _ ha hb ↦ add_nonneg ha hb) hn
      rcases hx with rfl | rfl <;> omega
    exact lt_of_le_of_ne hnonneg hne.symm
  finite_le k := by
    refine (Set.finite_Icc (0 : ℤ) k).subset fun n ⟨hn, hk⟩ ↦ ⟨?_, hk⟩
    refine AddSubmonoid.closure_induction (fun x hx ↦ ?_) le_rfl
      (fun _ _ _ _ ha hb ↦ add_nonneg ha hb) hn
    rcases hx with rfl | rfl <;> omega

/-- Defining monoid and degree projections of `cuspPositiveDegrees`. -/
theorem cuspPositiveDegrees_def :
    cuspPositiveDegrees.monoid = AddSubmonoid.closure ({2, 3} : Set ℤ) ∧
      cuspPositiveDegrees.degree = AddMonoidHom.id ℤ :=
  ⟨rfl, rfl⟩

/-- The allowed monoid of `cuspPositiveDegrees` is `AddSubmonoid.closure {2, 3}`. -/
@[simp, grind =]
theorem cuspPositiveDegrees_monoid :
    cuspPositiveDegrees.monoid = AddSubmonoid.closure ({2, 3} : Set ℤ) := (rfl)

/-- The degree homomorphism of `cuspPositiveDegrees` is the identity on `ℤ`. -/
@[simp, grind =]
theorem cuspPositiveDegrees_degree (n : ℤ) :
    cuspPositiveDegrees.degree n = n := (rfl)

private theorem one_notMem_cusp_closure :
    (1 : ℤ) ∉ AddSubmonoid.closure ({2, 3} : Set ℤ) := by
  intro h1
  have hsub : ∀ z ∈ AddSubmonoid.closure ({2, 3} : Set ℤ), z = 0 ∨ 2 ≤ z := by
    intro z hz
    refine AddSubmonoid.closure_induction
      (fun x hx ↦ ?_) (Or.inl rfl) (fun x y _ _ hx hy ↦ ?_) hz
    · rcases hx with rfl | rfl <;> exact Or.inr (by omega)
    · rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  rcases hsub 1 h1 with h | h <;> omega

/-- The supported primitive ray generated by `1 : ℤ` on `cuspPositiveDegrees`. -/
def cuspRay : SupportedRay cuspPositiveDegrees where
  generator := 1
  isPrimitive := isPrimitive_def.mpr ⟨LinearMap.id, rfl⟩
  supported := ⟨2, by omega, by
    simpa using AddSubmonoid.subset_closure (Set.mem_insert (2 : ℤ) {3})⟩

/-- Defining generator of `cuspRay`. -/
@[simp, grind =]
theorem cuspRay_generator : cuspRay.generator = 1 := (rfl)

/-- On `cuspPositiveDegrees`, `cuspRay` has primitive generator `1 ∉ cuspPositiveDegrees.monoid`,
minimal multiplier `2`, minimal degree `2`, and `3 ∈ SupportedRay.multiplierMonoid cuspRay` with
`¬ (SupportedRay.minMultiplier cuspRay ∣ 3)`, showing that `SupportedRay.multiplierMonoid cuspRay`
is not cyclic. -/
theorem cuspRay_spec :
    cuspRay.generator ∉ cuspPositiveDegrees.monoid ∧
      SupportedRay.minMultiplier cuspRay = 2 ∧
      SupportedRay.minDegree cuspRay = 2 ∧
      3 ∈ SupportedRay.multiplierMonoid cuspRay ∧
      ¬ (SupportedRay.minMultiplier cuspRay ∣ 3) := by
  have hnot1 : cuspRay.generator ∉ cuspPositiveDegrees.monoid := by
    rw [cuspRay_generator, cuspPositiveDegrees_monoid]
    exact one_notMem_cusp_closure
  have h2 : 2 ∈ SupportedRay.multiplierMonoid cuspRay := by
    rw [SupportedRay.mem_multiplierMonoid, cuspRay_generator, cuspPositiveDegrees_monoid]
    simpa using AddSubmonoid.subset_closure (Set.mem_insert (2 : ℤ) {3})
  have h3 : 3 ∈ SupportedRay.multiplierMonoid cuspRay := by
    rw [SupportedRay.mem_multiplierMonoid, cuspRay_generator, cuspPositiveDegrees_monoid]
    simpa using AddSubmonoid.subset_closure (Set.mem_insert_of_mem (2 : ℤ) rfl)
  have hmin : SupportedRay.minMultiplier cuspRay = 2 := by
    refine (SupportedRay.minMultiplier_eq_iff cuspRay).mpr ⟨by omega, h2, fun k hk hkm ↦ ?_⟩
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    apply hnot1
    simpa [SupportedRay.mem_multiplierMonoid] using hkm
  have hdeg : SupportedRay.minDegree cuspRay = 2 := by
    have hcast := SupportedRay.natCast_minDegree_eq_mul cuspRay
    rw [hmin, cuspRay_generator, cuspPositiveDegrees_degree] at hcast
    omega
  refine ⟨hnot1, hmin, hdeg, h3, ?_⟩
  rw [hmin]
  omega

/-- The standard supported primitive ray generated by `1 : ℤ` on `nonnegIntegers`. -/
def nonnegIntegersRay : SupportedRay nonnegIntegers where
  generator := 1
  isPrimitive := isPrimitive_def.mpr ⟨LinearMap.id, rfl⟩
  supported := ⟨1, one_pos, by simp⟩

/-- Defining generator of `nonnegIntegersRay`. -/
@[simp, grind =]
theorem nonnegIntegersRay_generator : nonnegIntegersRay.generator = 1 := (rfl)

/-- The doubling morphism `n ↦ 2 * n` on `nonnegIntegers` equipped with its tightened cutoff
modulus `k ↦ k / 2`. -/
def doubleNonnegIntegersMap : PositiveDegreeMap nonnegIntegers nonnegIntegers where
  toAddMonoidHom := AddMonoidHom.mulLeft (2 : ℤ)
  map_mem {n} hn := by
    rw [mem_nonnegIntegers_monoid] at hn ⊢
    change 0 ≤ 2 * n
    omega
  map_ne_zero {n} _ hne h := by
    change 2 * n = 0 at h
    omega
  modulus k := k / 2
  monotone_modulus _ _ h := Nat.div_le_div_right h
  degree_gt {n} k _ hgt := by
    rw [nonnegIntegers_degree] at hgt ⊢
    change (k : ℤ) < 2 * n
    omega

/-- Defining action and cutoff modulus of `doubleNonnegIntegersMap`. -/
theorem doubleNonnegIntegersMap_def (n : ℤ) (k : ℕ) :
    doubleNonnegIntegersMap n = 2 * n ∧ doubleNonnegIntegersMap.modulus k = k / 2 :=
  ⟨rfl, rfl⟩

/-- `doubleNonnegIntegersMap` acts on `ℤ` by multiplication by `2`. -/
@[simp, grind =]
theorem doubleNonnegIntegersMap_apply (n : ℤ) :
    doubleNonnegIntegersMap n = 2 * n := (rfl)

/-- The cutoff modulus of `doubleNonnegIntegersMap` at `k : ℕ` is `k / 2`. -/
@[simp, grind =]
theorem doubleNonnegIntegersMap_modulus (k : ℕ) :
    doubleNonnegIntegersMap.modulus k = k / 2 := (rfl)

/-- The cutoff modulus `k ↦ k / 2` of `doubleNonnegIntegersMap` is already pointwise minimal among
all valid cutoff moduli for `n ↦ 2 * n` on `nonnegIntegers`. -/
theorem doubleNonnegIntegersMap_modulus_le_of_eqOn
    (U : PositiveDegreeMap nonnegIntegers nonnegIntegers)
    (hU : ∀ n ∈ nonnegIntegers.monoid, U n = doubleNonnegIntegersMap n) (k : ℕ) :
    doubleNonnegIntegersMap.modulus k ≤ U.modulus k := by
  have hk := U.degree_le k (n := ((k / 2 : ℕ) : ℤ))
    (mem_nonnegIntegers_monoid.mpr (Int.natCast_nonneg _))
    (by
      rw [hU _ (mem_nonnegIntegers_monoid.mpr (Int.natCast_nonneg _)),
        doubleNonnegIntegersMap_apply, nonnegIntegers_degree]
      omega)
  rw [nonnegIntegers_degree] at hk
  rw [doubleNonnegIntegersMap_modulus]
  exact_mod_cast hk

/-- Under `doubleNonnegIntegersMap` (whose modulus `k ↦ k / 2` is already tightened), the ray
`nonnegIntegersRay` satisfies `nonnegIntegersRay.map doubleNonnegIntegersMap = nonnegIntegersRay`
and belongs to `nonnegIntegers.raysAtOrder 1`, whereas `doubleNonnegIntegersMap.modulus 1 = 0` and
`nonnegIntegersRay ∉ nonnegIntegers.raysAtOrder (doubleNonnegIntegersMap.modulus 1)` because no
actual ray degree maps into `nonnegIntegers.cutoff 1`. -/
theorem doubleNonnegIntegersMap_ray_gap :
    nonnegIntegersRay.map doubleNonnegIntegersMap = nonnegIntegersRay ∧
      nonnegIntegersRay.map doubleNonnegIntegersMap ∈ nonnegIntegers.raysAtOrder 1 ∧
      doubleNonnegIntegersMap.modulus 1 = 0 ∧
      nonnegIntegersRay ∉ nonnegIntegers.raysAtOrder (doubleNonnegIntegersMap.modulus 1) ∧
      ((doubleNonnegIntegersMap '' nonnegIntegersRay.rayDegrees) ∩
        nonnegIntegers.cutoff 1) = ∅ := by
  have hmap : nonnegIntegersRay.map doubleNonnegIntegersMap = nonnegIntegersRay := by
    refine (nonnegIntegersRay.map_eq_iff doubleNonnegIntegersMap nonnegIntegersRay).mpr
      ⟨2, by omega, ?_⟩
    simp
  have hmem1 : nonnegIntegersRay ∈ nonnegIntegers.raysAtOrder 1 :=
    nonnegIntegers.mem_raysAtOrder.mpr ⟨1,
      mem_rayDegrees.mpr ⟨by simp, 1, one_pos, by simp⟩, by simp⟩
  have hmod1 : doubleNonnegIntegersMap.modulus 1 = 0 := by
    rw [doubleNonnegIntegersMap_modulus]
  have hnot0 : nonnegIntegersRay ∉
      nonnegIntegers.raysAtOrder (doubleNonnegIntegersMap.modulus 1) := by
    rw [hmod1, raysAtOrder_zero]
    exact Set.notMem_empty _
  have hempty : ((doubleNonnegIntegersMap '' nonnegIntegersRay.rayDegrees) ∩
      nonnegIntegers.cutoff 1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro m hm
    exact hnot0
      (SupportedRay.mem_raysAtOrder_modulus_of_image_inter_cutoff_nonempty
        nonnegIntegersRay doubleNonnegIntegersMap ⟨m, hm⟩)
  exact ⟨hmap, hmap.symm ▸ hmem1, hmod1, hnot0, hempty⟩

end SeparatingExamples

end PositiveDegrees
