module

public import PaperLib.Algebra.Quaternion.Basic
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
public import TauCeti.RingTheory.IntegralOrder.Ideles.ChangeOrder
public import TauCeti.RingTheory.IntegralOrder.Ideles.FractionalIdeal
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
public import TauCeti.RingTheory.IntegralOrder.Maximal

import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.Semisimple.Trace.Form

/-!
# Quaternion Congruence Subgroups, Torsion-Freeness, Order Generation, and Local-Global Lattices

Arithmetic theory of orders and principal congruence subgroups in quaternion algebras, local-global
lattice and order patching over Dedekind domains, and odd-order / unit-sign criteria for narrow
class groups relative to a set of real places.

## Main declarations

* `QuaternionAlgebra.normForm_add`, `QuaternionAlgebra.normForm_one_add`,
  `QuaternionAlgebra.normForm_sum`: binary, `1 + x`, and finite-sum expansions of `normForm`.
* `QuaternionAlgebra.normOneSubgroup`, `QuaternionAlgebra.orderNormOneSubgroup`,
  `QuaternionAlgebra.principalCongruenceSubgroup`, `QuaternionAlgebra.orderIdealQuotient`,
  `QuaternionAlgebra.orderNormOneReduction`, `QuaternionAlgebra.ker_orderNormOneReduction`,
  `QuaternionAlgebra.reducedTrace_sub_two_mem_sq_of_mem_principalCongruenceSubgroup`:
  principal congruence subgroups and the trace-minus-two congruence in `𝔞 ^ 2`.
* `QuaternionAlgebra.torsionFreeRamificationBound`,
  `QuaternionAlgebra.eq_one_or_neg_one_of_pow_eq_one_or_neg_one`,
  `QuaternionAlgebra.mem_scalars_of_pow_mem_scalars`: torsion-freeness of congruence subgroups.
* `QuaternionAlgebra.isOrder_adjoin_of_reducedTrace_mem`,
  `QuaternionAlgebra.exists_isMaximalOrder_of_reducedTrace_mem`: order generation from `B¹` traces.
* `TauCeti.IntegralOrder.baseChange_ideal_smul`,
  `TauCeti.IntegralOrder.map_ideal_adicCompletionIntegers_eq_maximalIdeal_pow`,
  `TauCeti.IntegralOrder.mem_ideal_smul_iff_mem_and_forall_le`,
  `TauCeti.IntegralOrder.existsUnique_isLattice_modify_finset`,
  `TauCeti.IntegralOrder.conjOrderByIdele`, `TauCeti.IntegralOrder.isOrder_conjOrderByIdele`,
  `TauCeti.IntegralOrder.isMaximalOrder_conjOrderByIdele`: local-global lattices and order patching.
* `CommGroup.exists_sq_eq_of_odd_card`, `CommGroup.closure_squares_eq_top_of_odd_card`,
  `NumberField.positiveAtUnits`, `NumberField.narrowPrincipalSubgroupAt`,
  `NumberField.NarrowClassGroupAt`, `NumberField.NarrowClassGroup.toNarrowClassGroupAt`,
  `NumberField.odd_card_narrowClassGroupAt_of_odd_card_narrowClassGroup`,
  `NumberField.subsingleton_narrowClassGroupAt_of_unit_signs`: odd-order squares and `Cl_S(K)`.
-/

public section

open scoped Quaternion TensorProduct Pointwise nonZeroDivisors

/-! ### 1. Quaternion norm of a sum -/

namespace QuaternionAlgebra

section NormOfSum

variable {R : Type*} [CommRing R] {c₁ c₂ c₃ : R}

/-- Binary sum expansion of the reduced norm:
`normForm (x + y) = normForm x + reducedTrace (x * star y) + normForm y`. -/
theorem normForm_add (x y : ℍ[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ (x + y) =
      normForm c₁ c₂ c₃ x + reducedTrace c₁ c₂ c₃ (x * star y) + normForm c₁ c₂ c₃ y := by
  have hpol := polar_normForm_eq_reducedTrace_mul_star (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) x y
  rw [QuadraticMap.polar] at hpol
  linear_combination hpol

/-- Expansion of the reduced norm of `1 + x`:
`normForm (1 + x) = 1 + reducedTrace x + normForm x`. -/
theorem normForm_one_add (x : ℍ[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ (1 + x) = 1 + reducedTrace c₁ c₂ c₃ x + normForm c₁ c₂ c₃ x := by
  rw [normForm_add, show (1 : ℍ[R,c₁,c₂,c₃]) = ((1 : R) : ℍ[R,c₁,c₂,c₃]) from coe_one.symm,
    normForm_coe, one_pow, coe_one, one_mul, reducedTrace_star]

/-- Finite-sum expansion of the reduced norm over a linearly ordered index type:
`normForm (∑ i ∈ s, f i) = ∑ i ∈ s, normForm (f i) +
  ∑ i ∈ s, ∑ j ∈ s with i < j, trd(f i * star (f j))`. -/
theorem normForm_sum {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → ℍ[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ (∑ i ∈ s, f i) =
      ∑ i ∈ s, normForm c₁ c₂ c₃ (f i) +
        ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), reducedTrace c₁ c₂ c₃ (f i * star (f j)) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hnotmem : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    rw [Finset.sum_insert hnotmem, normForm_add, ih, Finset.sum_insert hnotmem,
      Finset.sum_insert hnotmem]
    have hfilt_a : (insert a s).filter (a < ·) = s := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hj, hlt⟩ ↦ hj.resolve_left hlt.ne', fun hj ↦ ⟨Or.inr hj, ha j hj⟩⟩
    have hfilt_s : ∀ i ∈ s, (insert a s).filter (i < ·) = s.filter (i < ·) := fun i hi ↦ by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj.resolve_left (by rintro rfl; exact (ha i hi).asymm hlt), hlt⟩,
        fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩
    have hsum_s :
        ∑ i ∈ s, ∑ j ∈ (insert a s).filter (i < ·), reducedTrace c₁ c₂ c₃ (f i * star (f j)) =
        ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), reducedTrace c₁ c₂ c₃ (f i * star (f j)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hfilt_s i hi]
    rw [hfilt_a, hsum_s, star_sum, Finset.mul_sum, map_sum]
    ring

end NormOfSum

/-! ### 2. Reduced-norm-one and principal congruence subgroups of an order -/

section CongruenceSubgroup

variable {R k : Type*} [CommRing R] [CommRing k] [Algebra R k] {c₁ c₂ c₃ : k}

/-- Elements of `ℍ[k,c₁,c₂,c₃]` of reduced norm `1`, as a subgroup of `ℍ[k,c₁,c₂,c₃]ˣ`. -/
def normOneSubgroup (c₁ c₂ c₃ : k) : Subgroup ℍ[k,c₁,c₂,c₃]ˣ where
  carrier := {u | normForm c₁ c₂ c₃ (u : ℍ[k,c₁,c₂,c₃]) = 1}
  mul_mem' {u v} hu hv := by
    change normForm c₁ c₂ c₃ ((u * v : ℍ[k,c₁,c₂,c₃]ˣ) : ℍ[k,c₁,c₂,c₃]) = 1
    rw [Units.val_mul, normForm_mul, hu, hv, mul_one]
  one_mem' := by
    change normForm c₁ c₂ c₃ ((1 : ℍ[k,c₁,c₂,c₃]ˣ) : ℍ[k,c₁,c₂,c₃]) = 1
    simpa only [Units.val_one, coe_one, one_pow] using
      normForm_coe (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (1 : k)
  inv_mem' {u} hu := by
    change normForm c₁ c₂ c₃ (↑u⁻¹ : ℍ[k,c₁,c₂,c₃]) = 1
    have hmul : normForm c₁ c₂ c₃ (u : ℍ[k,c₁,c₂,c₃]) *
        normForm c₁ c₂ c₃ (↑u⁻¹ : ℍ[k,c₁,c₂,c₃]) = 1 := by
      rw [← normForm_mul, Units.mul_inv]
      simpa only [coe_one, one_pow] using normForm_coe (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (1 : k)
    rw [hu, one_mul] at hmul; exact hmul

@[simp, grind =]
theorem mem_normOneSubgroup_iff {u : ℍ[k,c₁,c₂,c₃]ˣ} :
    u ∈ normOneSubgroup c₁ c₂ c₃ ↔ normForm c₁ c₂ c₃ (u : ℍ[k,c₁,c₂,c₃]) = 1 :=
  Iff.rfl

/-- An element `u` of `normOneSubgroup` has inverse `star u`. -/
theorem val_inv_eq_star_of_mem_normOneSubgroup {u : ℍ[k,c₁,c₂,c₃]ˣ}
    (hu : u ∈ normOneSubgroup c₁ c₂ c₃) :
    (↑u⁻¹ : ℍ[k,c₁,c₂,c₃]) = star (u : ℍ[k,c₁,c₂,c₃]) := by
  have h1 : (u : ℍ[k,c₁,c₂,c₃]) * star (u : ℍ[k,c₁,c₂,c₃]) = 1 := by
    rw [self_mul_star, mem_normOneSubgroup_iff.mp hu, coe_one]
  simpa [mul_assoc] using (congrArg ((↑u⁻¹ : ℍ[k,c₁,c₂,c₃]) * ·) h1).symm

/-- Given a star-closed `R`-subalgebra `𝒪` of `ℍ[k,c₁,c₂,c₃]`, the reduced-norm-one subgroup
`𝒪¹ = 𝒪 ∩ B¹`, viewed as a subgroup of `ℍ[k,c₁,c₂,c₃]ˣ`. -/
def orderNormOneSubgroup (𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃])
    (hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪) : Subgroup ℍ[k,c₁,c₂,c₃]ˣ where
  carrier := {u | (u : ℍ[k,c₁,c₂,c₃]) ∈ 𝒪 ∧ normForm c₁ c₂ c₃ (u : ℍ[k,c₁,c₂,c₃]) = 1}
  mul_mem' {u v} hu hv := ⟨𝒪.mul_mem hu.1 hv.1, by simp [hu.2, hv.2]⟩
  one_mem' := ⟨𝒪.one_mem, (normOneSubgroup c₁ c₂ c₃).one_mem⟩
  inv_mem' {u} hu :=
    ⟨by rw [val_inv_eq_star_of_mem_normOneSubgroup hu.2]; exact hstar _ hu.1,
      (normOneSubgroup c₁ c₂ c₃).inv_mem hu.2⟩

@[simp, grind =]
theorem mem_orderNormOneSubgroup_iff {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]}
    {hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪} {u : ℍ[k,c₁,c₂,c₃]ˣ} :
    u ∈ orderNormOneSubgroup 𝒪 hstar ↔
      (u : ℍ[k,c₁,c₂,c₃]) ∈ 𝒪 ∧ normForm c₁ c₂ c₃ (u : ℍ[k,c₁,c₂,c₃]) = 1 :=
  Iff.rfl

/-- The ideal-scaled `R`-submodule `𝔞 • 𝒪` inside `ℍ[k,c₁,c₂,c₃]` is closed under left
multiplication by elements of `𝒪`. -/
theorem mul_mem_ideal_smul_left (𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]) (𝔞 : Ideal R)
    {x y : ℍ[k,c₁,c₂,c₃]} (hx : x ∈ 𝒪) (hy : y ∈ 𝔞 • Subalgebra.toSubmodule 𝒪) :
    x * y ∈ 𝔞 • Subalgebra.toSubmodule 𝒪 :=
  Submodule.smul_induction_on hy
    (fun _ hr _ hm ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr (𝒪.mul_mem hx hm))
    (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)

/-- The ideal-scaled `R`-submodule `𝔞 • 𝒪` inside `ℍ[k,c₁,c₂,c₃]` is closed under right
multiplication by elements of `𝒪`. -/
theorem mul_mem_ideal_smul_right (𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]) (𝔞 : Ideal R)
    {x y : ℍ[k,c₁,c₂,c₃]} (hx : x ∈ 𝔞 • Subalgebra.toSubmodule 𝒪) (hy : y ∈ 𝒪) :
    x * y ∈ 𝔞 • Subalgebra.toSubmodule 𝒪 :=
  Submodule.smul_induction_on hx
    (fun _ hr _ hm ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr (𝒪.mul_mem hm hy))
    (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)

/-- The ideal-scaled `R`-submodule `𝔞 • 𝒪` is closed under conjugation whenever `𝒪` is. -/
theorem star_mem_ideal_smul {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]} (hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪)
    (𝔞 : Ideal R) {x : ℍ[k,c₁,c₂,c₃]} (hx : x ∈ 𝔞 • Subalgebra.toSubmodule 𝒪) :
    star x ∈ 𝔞 • Subalgebra.toSubmodule 𝒪 :=
  Submodule.smul_induction_on hx
    (fun r hr m hm ↦ by
      rw [← algebraMap_smul k r m, QuaternionAlgebra.star_smul, algebraMap_smul]
      exact Submodule.smul_mem_smul hr (hstar m hm))
    (fun _ _ h₁ h₂ ↦ by rw [star_add]; exact add_mem h₁ h₂)

/-- The principal congruence subgroup `𝒪¹(𝔞) = {u ∈ 𝒪¹ | u - 1 ∈ 𝔞 • 𝒪}` of level `𝔞` of a
star-closed `R`-subalgebra `𝒪` of `ℍ[k,c₁,c₂,c₃]`. -/
def principalCongruenceSubgroup (𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃])
    (hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪) (𝔞 : Ideal R) : Subgroup ℍ[k,c₁,c₂,c₃]ˣ where
  carrier := {u | u ∈ orderNormOneSubgroup 𝒪 hstar ∧
    (u : ℍ[k,c₁,c₂,c₃]) - 1 ∈ 𝔞 • Subalgebra.toSubmodule 𝒪}
  mul_mem' {u v} hu hv := by
    refine ⟨(orderNormOneSubgroup 𝒪 hstar).mul_mem hu.1 hv.1, ?_⟩
    rw [Units.val_mul, show (u : ℍ[k,c₁,c₂,c₃]) * (v : ℍ[k,c₁,c₂,c₃]) - 1 =
      (u : ℍ[k,c₁,c₂,c₃]) * ((v : ℍ[k,c₁,c₂,c₃]) - 1) + ((u : ℍ[k,c₁,c₂,c₃]) - 1) by
      rw [mul_sub, mul_one, sub_add_sub_cancel]]
    exact add_mem (mul_mem_ideal_smul_left 𝒪 𝔞 hu.1.1 hv.2) hu.2
  one_mem' := ⟨(orderNormOneSubgroup 𝒪 hstar).one_mem, by simp⟩
  inv_mem' {u} hu := by
    refine ⟨(orderNormOneSubgroup 𝒪 hstar).inv_mem hu.1, ?_⟩
    rw [val_inv_eq_star_of_mem_normOneSubgroup hu.1.2, ← star_one, ← star_sub]
    exact star_mem_ideal_smul hstar 𝔞 hu.2

@[simp, grind =]
theorem mem_principalCongruenceSubgroup_iff {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]}
    {hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪} {𝔞 : Ideal R} {u : ℍ[k,c₁,c₂,c₃]ˣ} :
    u ∈ principalCongruenceSubgroup 𝒪 hstar 𝔞 ↔
      u ∈ orderNormOneSubgroup 𝒪 hstar ∧
        (u : ℍ[k,c₁,c₂,c₃]) - 1 ∈ 𝔞 • Subalgebra.toSubmodule 𝒪 :=
  Iff.rfl

/-- `principalCongruenceSubgroup 𝒪 hstar 𝔞` is contained in `orderNormOneSubgroup 𝒪 hstar`. -/
theorem principalCongruenceSubgroup_le_orderNormOneSubgroup (𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃])
    (hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪) (𝔞 : Ideal R) :
    principalCongruenceSubgroup 𝒪 hstar 𝔞 ≤ orderNormOneSubgroup 𝒪 hstar :=
  fun _ hu ↦ hu.1

/-- Conjugating `𝔞 • 𝒪` by a unit `β ∈ ℍ[k,c₁,c₂,c₃]ˣ` that normalizes `𝒪` preserves `𝔞 • 𝒪`. -/
theorem conj_mem_ideal_smul {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]} (𝔞 : Ideal R)
    {β : ℍ[k,c₁,c₂,c₃]ˣ} (hβ : ∀ x ∈ 𝒪, (β : ℍ[k,c₁,c₂,c₃]) * x * (↑β⁻¹ : ℍ[k,c₁,c₂,c₃]) ∈ 𝒪)
    {x : ℍ[k,c₁,c₂,c₃]} (hx : x ∈ 𝔞 • Subalgebra.toSubmodule 𝒪) :
    (β : ℍ[k,c₁,c₂,c₃]) * x * (↑β⁻¹ : ℍ[k,c₁,c₂,c₃]) ∈ 𝔞 • Subalgebra.toSubmodule 𝒪 :=
  Submodule.smul_induction_on hx
    (fun _ hr m hm ↦ by
      rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem_smul hr (hβ m hm))
    (fun _ _ h₁ h₂ ↦ by rw [mul_add, add_mul]; exact add_mem h₁ h₂)

/-- Any ambient unit `β ∈ ℍ[k,c₁,c₂,c₃]ˣ` normalizing `𝒪` normalizes `𝒪¹(𝔞)`. -/
theorem conj_mem_principalCongruenceSubgroup {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]}
    {hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪} {𝔞 : Ideal R} {β : ℍ[k,c₁,c₂,c₃]ˣ}
    (hβ : ∀ x ∈ 𝒪, (β : ℍ[k,c₁,c₂,c₃]) * x * (↑β⁻¹ : ℍ[k,c₁,c₂,c₃]) ∈ 𝒪)
    {γ : ℍ[k,c₁,c₂,c₃]ˣ} (hγ : γ ∈ principalCongruenceSubgroup 𝒪 hstar 𝔞) :
    β * γ * β⁻¹ ∈ principalCongruenceSubgroup 𝒪 hstar 𝔞 := by
  rw [mem_principalCongruenceSubgroup_iff, mem_orderNormOneSubgroup_iff]
  refine ⟨⟨by simpa [Units.val_mul] using hβ (γ : ℍ[k,c₁,c₂,c₃]) hγ.1.1, ?_⟩, ?_⟩
  · rw [Units.val_mul, Units.val_mul, normForm_mul, normForm_mul, hγ.1.2, mul_one, ← normForm_mul,
      Units.mul_inv]
    simpa only [coe_one, one_pow] using normForm_coe (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (1 : k)
  · have hsub : (β : ℍ[k,c₁,c₂,c₃]) * (γ : ℍ[k,c₁,c₂,c₃]) * (↑β⁻¹ : ℍ[k,c₁,c₂,c₃]) - 1 =
        (β : ℍ[k,c₁,c₂,c₃]) * ((γ : ℍ[k,c₁,c₂,c₃]) - 1) * (↑β⁻¹ : ℍ[k,c₁,c₂,c₃]) := by
      rw [mul_sub, mul_one, sub_mul, Units.mul_inv]
    simpa only [Units.val_mul, hsub] using conj_mem_ideal_smul 𝔞 hβ hγ.2

/-- The principal congruence subgroup `𝒪¹(𝔞)` is normal in `𝒪¹`. -/
theorem normal_principalCongruenceSubgroup_comap (𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃])
    (hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪) (𝔞 : Ideal R) :
    ((principalCongruenceSubgroup 𝒪 hstar 𝔞).comap
      (orderNormOneSubgroup 𝒪 hstar).subtype).Normal where
  conj_mem _ hg h := conj_mem_principalCongruenceSubgroup
    (fun x hx ↦ 𝒪.mul_mem (𝒪.mul_mem h.2.1 hx)
      (by rw [val_inv_eq_star_of_mem_normOneSubgroup h.2.2]; exact hstar _ h.2.1))
    hg

/-- The two-sided ideal `𝔞 • 𝒪` viewed inside the ring `𝒪`. -/
def orderIdealQuotient (𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]) (𝔞 : Ideal R) : TwoSidedIdeal 𝒪 :=
  TwoSidedIdeal.mk' {x : 𝒪 | (x : ℍ[k,c₁,c₂,c₃]) ∈ 𝔞 • Subalgebra.toSubmodule 𝒪}
    (by simp) (fun hx hy ↦ (𝔞 • Subalgebra.toSubmodule 𝒪).add_mem hx hy)
    (fun hx ↦ (𝔞 • Subalgebra.toSubmodule 𝒪).neg_mem hx)
    (fun {x _} hy ↦ mul_mem_ideal_smul_left 𝒪 𝔞 x.2 hy)
    (fun {_ y} hx ↦ mul_mem_ideal_smul_right 𝒪 𝔞 hx y.2)

@[simp, grind =]
theorem mem_orderIdealQuotient_iff {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]} {𝔞 : Ideal R} {x : 𝒪} :
    x ∈ orderIdealQuotient 𝒪 𝔞 ↔ (x : ℍ[k,c₁,c₂,c₃]) ∈ 𝔞 • Subalgebra.toSubmodule 𝒪 := by
  simp [orderIdealQuotient]

/-- Reduction homomorphism from `𝒪¹` to the unit group `(𝒪 ⧸ 𝔞 𝒪)ˣ`. -/
def orderNormOneReduction (𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]) (hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪)
    (𝔞 : Ideal R) :
    orderNormOneSubgroup 𝒪 hstar →* (orderIdealQuotient 𝒪 𝔞).ringCon.Quotientˣ where
  toFun u :=
    { val := (orderIdealQuotient 𝒪 𝔞).ringCon.mk' ⟨u.1, u.2.1⟩
      inv := (orderIdealQuotient 𝒪 𝔞).ringCon.mk'
        ⟨↑u.1⁻¹, ((orderNormOneSubgroup 𝒪 hstar).inv_mem u.2).1⟩
      val_inv := by
        rw [← map_mul, show (⟨u.1, u.2.1⟩ : 𝒪) * ⟨↑u.1⁻¹, _⟩ = 1 from Subtype.ext u.1.mul_inv,
          map_one]
      inv_val := by
        rw [← map_mul, show (⟨↑u.1⁻¹, _⟩ : 𝒪) * ⟨u.1, u.2.1⟩ = 1 from Subtype.ext u.1.inv_mul,
          map_one] }
  map_one' := Units.ext (map_one _)
  map_mul' u v :=
    Units.ext (map_mul (orderIdealQuotient 𝒪 𝔞).ringCon.mk' ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩)

/-- The kernel of the reduction homomorphism `𝒪¹ → (𝒪 ⧸ 𝔞 𝒪)ˣ` is exactly `𝒪¹(𝔞)`. -/
theorem ker_orderNormOneReduction (𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃])
    (hstar : ∀ x ∈ 𝒪, star x ∈ 𝒪) (𝔞 : Ideal R) :
    (orderNormOneReduction 𝒪 hstar 𝔞).ker =
      (principalCongruenceSubgroup 𝒪 hstar 𝔞).comap (orderNormOneSubgroup 𝒪 hstar).subtype := by
  ext u
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one, Subgroup.mem_comap, Subgroup.coe_subtype,
    mem_principalCongruenceSubgroup_iff]
  have hu1 : (u.1 : ℍ[k,c₁,c₂,c₃]) ∈ 𝒪 := (mem_orderNormOneSubgroup_iff.mp u.2).1
  change (orderIdealQuotient 𝒪 𝔞).ringCon.mk' ⟨u.1, hu1⟩ = 1 ↔ _
  have heq : (orderIdealQuotient 𝒪 𝔞).ringCon.mk' ⟨u.1, hu1⟩ =
      (orderIdealQuotient 𝒪 𝔞).ringCon.mk' 1 ↔ (orderIdealQuotient 𝒪 𝔞).ringCon ⟨u.1, hu1⟩ 1 :=
    RingCon.eq _
  rw [← map_one (orderIdealQuotient 𝒪 𝔞).ringCon.mk', heq, TwoSidedIdeal.rel_iff,
    mem_orderIdealQuotient_iff]
  simp [u.2]

end CongruenceSubgroup

/-! ### 3. Integrality of reduced trace and norm on orders, and quadratic trace congruence -/

section CongruenceTraces

/-- Factoring `reducedCharpoly x` over any splitting field `L / k` gives two roots `α, β ∈ L`
whose sum is `reducedTrace x` and whose product is `normForm x`. -/
private lemma exists_roots_reducedCharpoly {k L : Type*} [Field k] [Field L] [Algebra k L]
    {c₁ c₂ c₃ : k} (x : ℍ[k,c₁,c₂,c₃])
    (hsplits : ((reducedCharpoly c₁ c₂ c₃ x).map (algebraMap k L)).Splits) :
    ∃ α β : L, (reducedCharpoly c₁ c₂ c₃ x).map (algebraMap k L) =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) ∧
      algebraMap k L (reducedTrace c₁ c₂ c₃ x) = α + β ∧
      algebraMap k L (normForm c₁ c₂ c₃ x) = α * β := by
  have hcard : ((reducedCharpoly c₁ c₂ c₃ x).map (algebraMap k L)).roots.card = 2 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap k L).injective,
      natDegree_reducedCharpoly]
  obtain ⟨α, β, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hfac : (reducedCharpoly c₁ c₂ c₃ x).map (algebraMap k L) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
    simpa [hroots] using hsplits.eq_prod_roots_of_monic ((monic_reducedCharpoly c₁ c₂ c₃ x).map _)
  refine ⟨α, β, hfac, ?_, ?_⟩
  · have h1 := congrArg (fun q ↦ q.coeff 1) hfac
    have hexp : (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) =
        Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β) := by
      simp only [map_add, map_mul]; ring
    rw [hexp] at h1
    simp only [Polynomial.coeff_map, coeff_reducedCharpoly_one, map_neg, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_sub, add_zero] at h1
    exact neg_inj.mp h1
  · have h0 := congrArg (fun q ↦ q.coeff 0) hfac
    simp only [Polynomial.coeff_map, coeff_reducedCharpoly_zero] at h0
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h0

variable {R k : Type*} [CommRing R] [Field k] [Algebra R k] [IsFractionRing R k]
  {c₁ c₂ c₃ : k}

/-- Every element of `ℍ[k,c₁,c₂,c₃]` integral over an integrally closed domain `R` has reduced
trace and reduced norm in `R`. -/
theorem reducedTrace_and_normForm_mem_range_of_isIntegral [IsIntegrallyClosed R]
    {x : ℍ[k,c₁,c₂,c₃]} (hx : IsIntegral R x) :
    reducedTrace c₁ c₂ c₃ x ∈ (algebraMap R k).range ∧
      normForm c₁ c₂ c₃ x ∈ (algebraMap R k).range := by
  obtain ⟨p, hp_mon, hp_eval⟩ := hx
  by_cases hscal : x ∈ Set.range (algebraMap k ℍ[k,c₁,c₂,c₃])
  · obtain ⟨r, rfl⟩ := hscal
    have hr_int : IsIntegral R r := ⟨p, hp_mon, by
      apply algebraMap_injective (R := k) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
      rw [map_zero]
      exact (Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom R k ℍ[k,c₁,c₂,c₃]) r p).symm.trans hp_eval⟩
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
    exact ⟨⟨2 * a, by rw [map_mul, map_ofNat, ha, reducedTrace_algebraMap]⟩,
      ⟨a ^ 2, by rw [map_pow, ha, coe_algebraMap, normForm_coe]⟩⟩
  · have hdvd : reducedCharpoly c₁ c₂ c₃ x ∣ p.map (algebraMap R k) := by
      rw [← minpoly_eq_reducedCharpoly_of_not_mem_range hscal]
      exact minpoly.dvd k x (by rwa [Polynomial.aeval_map_algebraMap])
    let L := AlgebraicClosure k
    obtain ⟨α, β, hfac, htr_eq, hnm_eq⟩ :=
      exists_roots_reducedCharpoly (L := L) x (IsAlgClosed.splits _)
    have hroot_int : ∀ γ : L, ((reducedCharpoly c₁ c₂ c₃ x).map (algebraMap k L)).eval γ = 0 →
        IsIntegral R γ := fun γ hγ ↦ ⟨p, hp_mon, by
      obtain ⟨q, hq⟩ := hdvd
      have hmap : p.map (algebraMap R L) =
          (reducedCharpoly c₁ c₂ c₃ x).map (algebraMap k L) * q.map (algebraMap k L) := by
        rw [← Polynomial.map_mul, ← hq, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      rw [Polynomial.eval₂_eq_eval_map, hmap, Polynomial.eval_mul, hγ, zero_mul]⟩
    have hα_int : IsIntegral R α := hroot_int α (by rw [hfac]; simp)
    have hβ_int : IsIntegral R β := hroot_int β (by rw [hfac]; simp)
    exact ⟨IsIntegrallyClosed.isIntegral_iff.mp
        ((isIntegral_algebraMap_iff (R := R) (A := k) (B := L)).mp (htr_eq ▸ hα_int.add hβ_int)),
      IsIntegrallyClosed.isIntegral_iff.mp
        ((isIntegral_algebraMap_iff (R := R) (A := k) (B := L)).mp (hnm_eq ▸ hα_int.mul hβ_int))⟩

/-- Every `R`-order `𝒪` in `ℍ[k,c₁,c₂,c₃]` over an integrally closed domain `R` has reduced traces
in `R`. -/
theorem reducedTrace_mem_range_of_isOrder [IsIntegrallyClosed R]
    {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]} (h𝒪 : TauCeti.IntegralOrder.IsOrder k 𝒪)
    {x : ℍ[k,c₁,c₂,c₃]} (hx : x ∈ 𝒪) :
    reducedTrace c₁ c₂ c₃ x ∈ (algebraMap R k).range :=
  (reducedTrace_and_normForm_mem_range_of_isIntegral (h𝒪.isIntegral hx)).1

/-- Every `R`-order `𝒪` in `ℍ[k,c₁,c₂,c₃]` over an integrally closed domain `R` has reduced norms
in `R`. -/
theorem normForm_mem_range_of_isOrder [IsIntegrallyClosed R]
    {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]} (h𝒪 : TauCeti.IntegralOrder.IsOrder k 𝒪)
    {x : ℍ[k,c₁,c₂,c₃]} (hx : x ∈ 𝒪) :
    normForm c₁ c₂ c₃ x ∈ (algebraMap R k).range :=
  (reducedTrace_and_normForm_mem_range_of_isIntegral (h𝒪.isIntegral hx)).2

/-- Every `R`-order `𝒪` in `ℍ[k,c₁,c₂,c₃]` over an integrally closed domain `R` is closed under
quaternion conjugation (`star x = reducedTrace x - x ∈ 𝒪`). -/
theorem star_mem_of_isOrder [IsIntegrallyClosed R]
    {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]} (h𝒪 : TauCeti.IntegralOrder.IsOrder k 𝒪)
    {x : ℍ[k,c₁,c₂,c₃]} (hx : x ∈ 𝒪) : star x ∈ 𝒪 := by
  obtain ⟨r, hr⟩ := reducedTrace_mem_range_of_isOrder h𝒪 hx
  rw [star_eq_reducedTrace_sub, ← hr, ← coe_algebraMap, ← IsScalarTower.algebraMap_apply R k]
  exact 𝒪.sub_mem (𝒪.algebraMap_mem r) hx

/-- **Quadratic trace congruence.** If `𝒪` is an `R`-order in `ℍ[k,c₁,c₂,c₃]` over an integrally
closed domain `R` with fraction field `k`, `𝔞` is an ideal of `R`, and `γ ∈ 𝒪¹(𝔞)`, then there
exists `r ∈ 𝔞 ^ 2` with `algebraMap R k r = reducedTrace γ - 2`. -/
theorem reducedTrace_sub_two_mem_sq_of_mem_principalCongruenceSubgroup [IsIntegrallyClosed R]
    {𝒪 : Subalgebra R ℍ[k,c₁,c₂,c₃]} (h𝒪 : TauCeti.IntegralOrder.IsOrder k 𝒪) (𝔞 : Ideal R)
    {γ : ℍ[k,c₁,c₂,c₃]ˣ}
    (hγ : γ ∈ principalCongruenceSubgroup 𝒪 (fun _ hx ↦ star_mem_of_isOrder h𝒪 hx) 𝔞) :
    ∃ r ∈ 𝔞 ^ 2, algebraMap R k r = reducedTrace c₁ c₂ c₃ (γ : ℍ[k,c₁,c₂,c₃]) - 2 := by
  set x : ℍ[k,c₁,c₂,c₃] := (γ : ℍ[k,c₁,c₂,c₃]) - 1
  have hx : x ∈ 𝔞 • Subalgebra.toSubmodule 𝒪 := hγ.2
  have hγ1 : (γ : ℍ[k,c₁,c₂,c₃]) = 1 + x := by simp [x]
  have htr : reducedTrace c₁ c₂ c₃ (γ : ℍ[k,c₁,c₂,c₃]) - 2 = -normForm c₁ c₂ c₃ x := by
    have hn := hγ.1.2; rw [hγ1, normForm_one_add] at hn
    have ht : reducedTrace c₁ c₂ c₃ (γ : ℍ[k,c₁,c₂,c₃]) = 2 + reducedTrace c₁ c₂ c₃ x := by
      rw [hγ1, map_add, reducedTrace_one]
    linear_combination ht + hn
  suffices hnorm : ∃ s ∈ 𝔞 ^ 2, algebraMap R k s = normForm c₁ c₂ c₃ x by
    obtain ⟨s, hs, hseq⟩ := hnorm; exact ⟨-s, neg_mem hs, by rw [map_neg, hseq, htr]⟩
  have hspan : Subalgebra.toSubmodule 𝒪 = Submodule.span R (Set.range (Subtype.val : 𝒪 → _)) := by
    rw [Subtype.range_coe_subtype]; exact (Submodule.span_eq (Subalgebra.toSubmodule 𝒪)).symm
  rw [hspan, Submodule.mem_ideal_smul_span_iff_exists_sum] at hx
  obtain ⟨a, ha, hax⟩ := hx
  classical
  let e : Fin a.support.card ≃ a.support := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have hsum_eq : x = ∑ i : Fin a.support.card, a (e i).1 • ((e i).1 : ℍ[k,c₁,c₂,c₃]) := by
    rw [← hax, Finsupp.sum]
    exact ((Finset.sum_coe_sort a.support (fun y ↦ a y • (y : ℍ[k,c₁,c₂,c₃]))).symm.trans
      (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm)
  rw [hsum_eq, normForm_sum]
  choose nval hnval using fun i : Fin a.support.card ↦
    normForm_mem_range_of_isOrder h𝒪 (e i).1.2
  choose tval htval using fun (i j : Fin a.support.card) ↦
    reducedTrace_mem_range_of_isOrder h𝒪
      (𝒪.mul_mem (e i).1.2 (star_mem_of_isOrder h𝒪 (e j).1.2))
  refine ⟨∑ i : Fin a.support.card, a (e i).1 ^ 2 * nval i +
      ∑ i : Fin a.support.card, ∑ j ∈ Finset.univ.filter (i < ·),
        a (e i).1 * a (e j).1 * tval i j, ?_, ?_⟩
  · refine add_mem (sum_mem fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (ha (e i).1) 2))
      (sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_)
    rw [sq]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (ha (e i).1) (ha (e j).1))
  · simp only [map_add, map_sum, map_mul, map_pow]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← algebraMap_smul k (a (e i).1), QuadraticMap.map_smul, smul_eq_mul, hnval i, sq]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← algebraMap_smul k (a (e i).1), ← algebraMap_smul k (a (e j).1),
        QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, htval i j, mul_assoc]

end CongruenceTraces

/-! ### 4. Torsion-freeness of principal congruence subgroups -/

section TorsionFree

/-- The ramification-index threshold `c(ℓ)` for torsion-freeness of principal congruence subgroups:
`c(2) = 2` and `c(ℓ) = ℓ - 1` for `ℓ ≠ 2`. -/
@[expose] def torsionFreeRamificationBound (ℓ : ℕ) : ℕ :=
  if ℓ = 2 then 2 else ℓ - 1

theorem torsionFreeRamificationBound_def (ℓ : ℕ) :
    torsionFreeRamificationBound ℓ = if ℓ = 2 then 2 else ℓ - 1 := rfl

@[simp, grind =]
theorem torsionFreeRamificationBound_two : torsionFreeRamificationBound 2 = 2 := rfl

theorem torsionFreeRamificationBound_of_ne_two {ℓ : ℕ} (hℓ : ℓ ≠ 2) :
    torsionFreeRamificationBound ℓ = ℓ - 1 := by
  simp [torsionFreeRamificationBound, hℓ]

/-- For a prime `ℓ` and `r = ℓ ^ s ≥ 3`, Euler's totient satisfies
`torsionFreeRamificationBound ℓ ≤ φ(ℓ ^ s)`. -/
theorem torsionFreeRamificationBound_le_totient_prime_pow {ℓ s : ℕ} (hℓ : ℓ.Prime)
    (hr : 3 ≤ ℓ ^ s) : torsionFreeRamificationBound ℓ ≤ Nat.totient (ℓ ^ s) := by
  have hs : 1 ≤ s := by by_contra h; rw [show s = 0 by omega, pow_zero] at hr; omega
  rw [Nat.totient_prime_pow hℓ (by omega)]
  by_cases h2 : ℓ = 2
  · subst h2
    have hs2 : 2 ≤ s := by by_contra h; rw [show s = 1 by omega, pow_one] at hr; omega
    have hpow : 2 ≤ 2 ^ (s - 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ s - 1)
    rw [torsionFreeRamificationBound_two]; omega
  · rw [torsionFreeRamificationBound_of_ne_two h2]
    have hpow : 1 ≤ ℓ ^ (s - 1) := Nat.one_le_pow _ _ hℓ.pos
    nlinarith

/-- In an algebra over a characteristic-zero field, if `N ^ 2 = 0` and `(1 + N) ^ m = 1` for
`m ≥ 1`, then `N = 0`. -/
private lemma eq_zero_of_sq_eq_zero_of_one_add_pow_eq_one {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {N : A} (hN2 : N ^ 2 = 0) {m : ℕ} (hm : 1 ≤ m)
    (hpow : (1 + N) ^ m = 1) : N = 0 := by
  have hbin : ∀ n : ℕ, (1 + N) ^ n = 1 + (n : k) • N := fun n ↦ by
    induction n with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, ← sq, hN2, smul_zero,
        add_zero, Nat.cast_succ, add_smul, one_smul, add_assoc]
  rw [hbin m] at hpow
  have hmN : (m : k) • N = 0 := by have := congrArg (· - 1) hpow; simpa using this
  exact (smul_eq_zero.mp hmN).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- For any primitive `r`-th root of unity `ζ` in an integral domain `A` (`r ≠ 0`), `(1 - ζ) ^ φ(r)`
is associated to `Φ_r(1)` in `A`. -/
private lemma associated_one_sub_pow_totient_eval_one_cyclotomic {A : Type*} [CommRing A]
    [IsDomain A] {r : ℕ} [NeZero r] {ζ : A} (hζ : IsPrimitiveRoot ζ r) :
    Associated ((1 - ζ) ^ r.totient) (Polynomial.eval 1 (Polynomial.cyclotomic r A)) := by
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← hζ.card_primitiveRoots, ← Finset.prod_const]
  refine Associated.prod _ _ _ fun η hη ↦ ?_
  obtain ⟨j, -, hj, rfl⟩ := hζ.isPrimitiveRoot_iff.mp (isPrimitiveRoot_of_mem_primitiveRoots hη)
  simpa using (hζ.associated_sub_one_pow_sub_one_of_coprime hj).neg_left.neg_right

/-- Valuation lower bound at a prime above `𝔭` for a primitive `r`-th root of unity `ζ` in `𝓞 L`
satisfying `(1 - ζ) ^ 2 = t * ζ` with `t ∈ 𝔭 ^ 2`. -/
private lemma not_ramificationIdx_lt_of_primitiveRoot_sq_mem
    {k L : Type*} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ𝔭 : (ℓ : NumberField.RingOfIntegers k) ∈ 𝔭.asIdeal)
    {t : NumberField.RingOfIntegers k} (ht : t ∈ 𝔭.asIdeal ^ 2)
    {r : ℕ} [NeZero r] (hr_ge3 : 3 ≤ r)
    {ζO : NumberField.RingOfIntegers L} (hζO_prim : IsPrimitiveRoot ζO r)
    (hident : algebraMap (NumberField.RingOfIntegers k) (NumberField.RingOfIntegers L) t * ζO =
      (1 - ζO) ^ 2) :
    ¬ 𝔭.asIdeal.ramificationIdx ℤ < torsionFreeRamificationBound ℓ := by
  intro hram
  have hr_pos : 0 < r := by omega
  obtain ⟨𝔓I, h𝔓I_max, h𝔓I_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (R := NumberField.RingOfIntegers k) (S := NumberField.RingOfIntegers L) 𝔭.asIdeal
  have h𝔓I_ne_bot : 𝔓I ≠ ⊥ := fun hbot ↦ 𝔭.ne_bot <| by
    have h := h𝔓I_over.over; rw [hbot] at h; rw [h]; ext x; simp
  let 𝔓 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L) :=
    ⟨𝔓I, h𝔓I_max.isPrime, h𝔓I_ne_bot⟩
  let _ : 𝔓.asIdeal.LiesOver 𝔭.asIdeal := h𝔓I_over
  have hval_unit : ∀ u : NumberField.RingOfIntegers L, IsUnit u → 𝔓.intValuation u = 1 :=
    fun u hu ↦ 𝔓.intValuation_eq_one_iff.mpr fun h ↦
      h𝔓I_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  have hζO_unit : IsUnit ζO := ⟨⟨ζO, ζO ^ (r - 1),
    by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r), hζO_prim.pow_eq_one],
    by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), hζO_prim.pow_eq_one]⟩, rfl⟩
  set eL : ℕ := 𝔓.asIdeal.ramificationIdx (NumberField.RingOfIntegers k)
  have hval_sq : 𝔓.intValuation (1 - ζO) ^ 2 ≤ WithZero.exp (-(2 * (eL : ℤ))) := by
    rw [← map_pow, ← hident, map_mul, hval_unit _ hζO_unit, mul_one,
      ← IsDedekindDomain.HeightOneSpectrum.intValuation_liesOver 𝔭 𝔓 t]
    calc 𝔭.intValuation t ^ eL
        ≤ WithZero.exp (-(2 : ℤ)) ^ eL :=
          pow_le_pow_left' ((𝔭.intValuation_le_pow_iff_mem t 2).mpr ht) _
      _ = WithZero.exp (-(2 * (eL : ℤ))) := by
          rw [← WithZero.exp_nsmul, Int.nsmul_eq_mul, mul_neg, mul_comm]
  have hval_sub_le : 𝔓.intValuation (1 - ζO) ≤ WithZero.exp (-(eL : ℤ)) := by
    by_contra hgt; push Not at hgt
    have h1 : WithZero.exp (-(eL : ℤ)) ^ 2 = WithZero.exp (-(2 * (eL : ℤ))) := by
      rw [← WithZero.exp_nsmul, Int.nsmul_eq_mul, mul_neg]; rfl
    exact not_lt_of_ge hval_sq (h1 ▸ pow_lt_pow_left₀ hgt zero_le (by norm_num))
  have he_pos : 0 < eL := Ideal.ramificationIdx_pos_of_isDedekindDomain' 𝔓.asIdeal 𝔭.ne_bot
  have h1_sub_mem : 1 - ζO ∈ 𝔓.asIdeal := by
    simpa using (𝔓.intValuation_le_pow_iff_mem (1 - ζO) 1).mp
      (hval_sub_le.trans (WithZero.exp_le_exp.mpr (by omega)))
  have hassoc := associated_one_sub_pow_totient_eval_one_cyclotomic hζO_prim
  by_cases hpp : IsPrimePow r
  · obtain ⟨q, s, hq_prime, hs_pos, hqs⟩ := (isPrimePow_nat_iff r).mp hpp
    let _ : Fact q.Prime := ⟨hq_prime⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hassoc_qs : Associated ((1 - ζO) ^ (q ^ (s' + 1)).totient)
        (q : NumberField.RingOfIntegers L) := by
      have h := hqs ▸ hassoc; rwa [Polynomial.eval_one_cyclotomic_prime_pow s'] at h
    have hq_mem : (q : NumberField.RingOfIntegers L) ∈ 𝔓.asIdeal := by
      obtain ⟨u, hu⟩ := hassoc_qs; rw [← hu]
      exact 𝔓.asIdeal.mul_mem_right _
        (𝔓.asIdeal.pow_mem_of_mem h1_sub_mem _ (Nat.totient_pos.mpr (hqs ▸ hr_pos)))
    have hℓ_mem : (ℓ : NumberField.RingOfIntegers L) ∈ 𝔓.asIdeal := by
      have hle : 𝔭.asIdeal.map (algebraMap (NumberField.RingOfIntegers k)
          (NumberField.RingOfIntegers L)) ≤ 𝔓.asIdeal :=
        Ideal.map_le_iff_le_comap.mpr h𝔓I_over.over.le
      simpa using hle (Ideal.mem_map_of_mem _ hℓ𝔭)
    have hq_eq_ℓ : q = ℓ := by
      by_contra hne
      have hbez := Nat.gcd_eq_gcd_ab q ℓ
      rw [((Nat.coprime_primes hq_prime hℓ).mpr hne).gcd_eq_one] at hbez
      have hcast : ((1 : ℤ) : NumberField.RingOfIntegers L) =
          (q : NumberField.RingOfIntegers L) * (Nat.gcdA q ℓ : NumberField.RingOfIntegers L) +
          (ℓ : NumberField.RingOfIntegers L) * (Nat.gcdB q ℓ : NumberField.RingOfIntegers L) := by
        exact_mod_cast hbez
      exact h𝔓I_max.ne_top (Ideal.eq_top_of_isUnit_mem _ (by
        rw [← Int.cast_one, hcast]
        exact 𝔓.asIdeal.add_mem (𝔓.asIdeal.mul_mem_right _ hq_mem)
          (𝔓.asIdeal.mul_mem_right _ hℓ_mem)) isUnit_one)
    subst q
    have hval_eq : 𝔓.intValuation (1 - ζO) ^ (ℓ ^ (s' + 1)).totient =
        𝔓.intValuation (ℓ : NumberField.RingOfIntegers L) := by
      obtain ⟨u, hu⟩ := hassoc_qs; rw [← hu, map_mul, map_pow, hval_unit _ u.isUnit, mul_one]
    have hℓZ_prime : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ)
    let vℓ : IsDedekindDomain.HeightOneSpectrum ℤ :=
      ⟨Ideal.span {(ℓ : ℤ)}, (Ideal.span_singleton_prime hℓZ_prime.ne_zero).mpr hℓZ_prime,
        by simp [hℓ.ne_zero]⟩
    let _ : 𝔭.asIdeal.LiesOver vℓ.asIdeal := ⟨(vℓ.isPrime.isMaximal vℓ.ne_bot).eq_of_le
      (Ideal.comap_ne_top _ 𝔭.isPrime.ne_top) (Ideal.span_le.mpr fun _ hx ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl; simpa using hℓ𝔭)⟩
    have hℓ_val_Z : vℓ.intValuation (ℓ : ℤ) = WithZero.exp (-(1 : ℤ)) := by
      rw [vℓ.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hℓ.ne_zero)]
      congr 1; rw [neg_inj]; norm_cast; exact vℓ.irreducible.multiplicity_self
    have h1 := IsDedekindDomain.HeightOneSpectrum.intValuation_liesOver vℓ 𝔭 (ℓ : ℤ)
    have h2 := IsDedekindDomain.HeightOneSpectrum.intValuation_liesOver 𝔭 𝔓
      (ℓ : NumberField.RingOfIntegers k)
    have hval_ℓ : 𝔓.intValuation (ℓ : NumberField.RingOfIntegers L) =
        WithZero.exp (-((𝔭.asIdeal.ramificationIdx ℤ * eL : ℕ) : ℤ)) := by
      simp only [map_natCast] at h1 h2
      rw [← h2, ← h1, hℓ_val_Z, ← pow_mul, ← WithZero.exp_nsmul, Int.nsmul_eq_mul, mul_neg,
        mul_one]
    have hineq : WithZero.exp (-((𝔭.asIdeal.ramificationIdx ℤ * eL : ℕ) : ℤ)) ≤
        WithZero.exp (-(((ℓ ^ (s' + 1)).totient * eL : ℕ) : ℤ)) := by
      rw [← hval_ℓ, ← hval_eq, Nat.cast_mul, ← mul_neg, ← Int.nsmul_eq_mul, WithZero.exp_nsmul]
      exact pow_le_pow_left' hval_sub_le _
    have hle_tot : (ℓ ^ (s' + 1)).totient ≤ 𝔭.asIdeal.ramificationIdx ℤ :=
      Nat.le_of_mul_le_mul_right (by have := WithZero.exp_le_exp.mp hineq; omega) he_pos
    have hc_le := torsionFreeRamificationBound_le_totient_prime_pow hℓ (hqs ▸ hr_ge3)
    omega
  · have hnotpp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ r := fun hp d hd ↦ by
      by_cases hd0 : d = 0
      · subst hd0; simp at hd; omega
      · exact hpp ((isPrimePow_nat_iff r).mpr ⟨_, d, hp, Nat.pos_of_ne_zero hd0, hd⟩)
    rw [Polynomial.eval_one_cyclotomic_not_prime_pow hnotpp] at hassoc
    exact h𝔓I_max.ne_top (Ideal.eq_top_of_isUnit_mem _
      (𝔓.asIdeal.pow_mem_of_mem h1_sub_mem _ (Nat.totient_pos.mpr hr_pos))
      (hassoc.isUnit_iff.mpr isUnit_one))

/-- **Torsion-freeness of principal congruence subgroups (elementwise form).** Let `k` be a number
field with ring of integers `R = 𝓞 k`, `𝒪` an `R`-order in `ℍ[k, a, b]`, and `𝔞` an ideal of `R`
divisible by a height-one prime `𝔭` lying over a rational prime `ℓ` with ramification index
`e(𝔭 | ℓ) < c(ℓ)`. If `γ ∈ 𝒪¹(𝔞)` satisfies `γ ^ m = ±1` for some `m ≥ 1`, then `γ = ±1`. -/
theorem eq_one_or_neg_one_of_pow_eq_one_or_neg_one
    {k : Type*} [Field k] [NumberField k] {a b : k}
    {𝒪 : Subalgebra (NumberField.RingOfIntegers k) ℍ[k,a,b]}
    (h𝒪 : TauCeti.IntegralOrder.IsOrder k 𝒪)
    {𝔞 : Ideal (NumberField.RingOfIntegers k)}
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k))
    (h𝔭𝔞 : 𝔞 ≤ 𝔭.asIdeal) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ𝔭 : (ℓ : NumberField.RingOfIntegers k) ∈ 𝔭.asIdeal)
    (hram : 𝔭.asIdeal.ramificationIdx ℤ < torsionFreeRamificationBound ℓ)
    {γ : ℍ[k,a,b]ˣ}
    (hγ : γ ∈ principalCongruenceSubgroup 𝒪 (fun _ hx ↦ star_mem_of_isOrder h𝒪 hx) 𝔞)
    {m : ℕ} (hm : 1 ≤ m) (hpow : γ ^ m = 1 ∨ γ ^ m = -1) :
    γ = 1 ∨ γ = -1 := by
  classical
  have hγ2m : (γ : ℍ[k,a,b]) ^ (2 * m) = 1 := by
    have h1 : γ ^ (2 * m) = 1 := by rw [mul_comm, pow_mul]; rcases hpow with h | h <;> simp [h]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h1
  have hnorm : normForm a 0 b (γ : ℍ[k,a,b]) = 1 := hγ.1.2
  by_cases htr2 : reducedTrace a 0 b (γ : ℍ[k,a,b]) = 2 ∨
      reducedTrace a 0 b (γ : ℍ[k,a,b]) = -2
  · rcases htr2 with htr | htr
    · left
      have hsq : ((γ : ℍ[k,a,b]) - 1) ^ 2 = 0 := by
        have hch := sq_sub_reducedTrace_smul_add_normForm (γ : ℍ[k,a,b])
        rw [htr, hnorm] at hch
        exact (by simp only [coe_one, two_smul, sq]; noncomm_ring :
          ((γ : ℍ[k,a,b]) - 1) ^ 2 = _).trans hch
      exact Units.ext (sub_eq_zero.mp (eq_zero_of_sq_eq_zero_of_one_add_pow_eq_one (k := k) hsq
        (by omega : 1 ≤ 2 * m) (by simpa using hγ2m)))
    · right
      have hsq : (-(γ : ℍ[k,a,b]) - 1) ^ 2 = 0 := by
        have hch := sq_sub_reducedTrace_smul_add_normForm (γ : ℍ[k,a,b])
        rw [htr, hnorm] at hch
        exact (by simp only [coe_one, neg_smul, two_smul, sq]; noncomm_ring :
          (-(γ : ℍ[k,a,b]) - 1) ^ 2 = _).trans hch
      have hneg2m : (1 + (-(γ : ℍ[k,a,b]) - 1)) ^ (2 * m) = 1 := by
        simpa [neg_pow, (even_two_mul m).neg_one_pow] using hγ2m
      exact Units.ext (neg_eq_iff_eq_neg.mp (sub_eq_zero.mp
        (eq_zero_of_sq_eq_zero_of_one_add_pow_eq_one (k := k) hsq (by omega : 1 ≤ 2 * m) hneg2m)))
  · exfalso; push Not at htr2; obtain ⟨htr_ne2, htr_ne_neg2⟩ := htr2
    let f : Polynomial k := reducedCharpoly a 0 b (γ : ℍ[k,a,b])
    let L := f.SplittingField
    let _ : NumberField L :=
      { to_charZero := charZero_of_injective_algebraMap (algebraMap k L).injective
        to_finiteDimensional := Module.Finite.trans k L }
    obtain ⟨ζ, ζ', hfac, hsum, hprod⟩ :=
      exists_roots_reducedCharpoly (L := L) (γ : ℍ[k,a,b]) (Polynomial.SplittingField.splits f)
    rw [hnorm, map_one] at hprod
    have hζ_ne0 : ζ ≠ 0 := fun h ↦ by simp [h] at hprod
    have hζ'_eq : ζ' = ζ⁻¹ := eq_inv_of_mul_eq_one_right hprod.symm
    have hnot_range : (γ : ℍ[k,a,b]) ∉ Set.range (algebraMap k ℍ[k,a,b]) := by
      rintro ⟨c, hc⟩
      have htrc : reducedTrace a 0 b (γ : ℍ[k,a,b]) = 2 * c := by
        rw [← hc, coe_algebraMap, reducedTrace_coe, two_mul]
      have hnmc : c * c = 1 := by
        have hnc := normForm_coe (c₁ := a) (c₂ := 0) (c₃ := b) c
        rw [← coe_algebraMap, hc, hnorm, sq] at hnc; exact hnc.symm
      rcases mul_self_eq_one_iff.mp hnmc with rfl | rfl
      · exact htr_ne2 (by simp [htrc])
      · exact htr_ne_neg2 (by simp [htrc])
    have hf_dvd : f ∣ Polynomial.X ^ (2 * m) - 1 := by
      change reducedCharpoly a 0 b (γ : ℍ[k,a,b]) ∣ Polynomial.X ^ (2 * m) - 1
      rw [← minpoly_eq_reducedCharpoly_of_not_mem_range hnot_range]
      exact minpoly.dvd k (γ : ℍ[k,a,b]) (by simp [hγ2m])
    have hζ_pow : ζ ^ (2 * m) = 1 := by
      have hζ_root : (f.map (algebraMap k L)).eval ζ = 0 := by rw [hfac]; simp
      obtain ⟨q, hq⟩ := hf_dvd
      have hq' := congrArg (Polynomial.eval ζ ∘ Polynomial.map (algebraMap k L)) hq
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, hζ_root, zero_mul] at hq'
      exact sub_eq_zero.mp hq'
    have hζ_ne1 : ζ ≠ 1 := fun h ↦ by
      subst h; rw [inv_one] at hζ'_eq; subst hζ'_eq
      exact htr_ne2 ((algebraMap k L).injective (by rw [hsum, map_ofNat]; norm_num))
    have hζ_ne_neg1 : ζ ≠ -1 := fun h ↦ by
      subst h; rw [inv_neg, inv_one] at hζ'_eq; subst hζ'_eq
      exact htr_ne_neg2 ((algebraMap k L).injective (by rw [hsum, map_neg, map_ofNat]; norm_num))
    let ζO : NumberField.RingOfIntegers L :=
      ⟨ζ, Polynomial.X ^ (2 * m) - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hζ_pow]⟩
    have hζO_pow : ζO ^ (2 * m) = 1 :=
      FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers L) L
        (by rw [map_pow, map_one]; exact hζ_pow)
    set r : ℕ := orderOf ζO
    have hr_pos : 0 < r :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * m, by omega, hζO_pow⟩)
    let _ : NeZero r := ⟨hr_pos.ne'⟩
    have hr_ge3 : 3 ≤ r := by
      by_contra hlt
      have hp : ζO ^ r = 1 := pow_orderOf_eq_one ζO
      rcases (by omega : r = 1 ∨ r = 2) with hr1 | hr2
      · rw [hr1, pow_one] at hp; exact hζ_ne1 (congrArg Subtype.val hp)
      · rw [hr2] at hp
        have h2' : ζ * ζ = 1 := by
          have h := congrArg (algebraMap (NumberField.RingOfIntegers L) L) hp
          rw [map_pow, map_one, sq] at h; exact h
        rcases mul_self_eq_one_iff.mp h2' with h | h <;> [exact hζ_ne1 h; exact hζ_ne_neg1 h]
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      reducedTrace_sub_two_mem_sq_of_mem_principalCongruenceSubgroup h𝒪 𝔞 hγ
    have hident : algebraMap (NumberField.RingOfIntegers k) (NumberField.RingOfIntegers L) t *
        ζO = (1 - ζO) ^ 2 := by
      apply Subtype.ext
      have h1 : algebraMap (NumberField.RingOfIntegers L) L
          (algebraMap (NumberField.RingOfIntegers k) (NumberField.RingOfIntegers L) t) =
          algebraMap k L (reducedTrace a 0 b (γ : ℍ[k,a,b]) - 2) := by
        rw [← IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers k)
            (NumberField.RingOfIntegers L) L,
          IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers k) k L, ht_eq]
      change algebraMap (NumberField.RingOfIntegers L) L
          (algebraMap (NumberField.RingOfIntegers k) (NumberField.RingOfIntegers L) t) * ζ =
          (1 - ζ) ^ 2
      rw [h1, map_sub, map_ofNat, hsum, hζ'_eq]; field_simp [hζ_ne0]; ring
    exact not_ramificationIdx_lt_of_primitiveRoot_sq_mem 𝔭 hℓ hℓ𝔭
      (Ideal.pow_right_mono h𝔭𝔞 2 ht_mem) hr_ge3 (IsPrimitiveRoot.orderOf ζO) hident hram

/-- **Projective torsion-freeness of principal congruence subgroups.** Under the ramification
bound `e(𝔭 | ℓ) < c(ℓ)` for a prime `𝔭 ∣ 𝔞` above `ℓ`, the image of `𝒪¹(𝔞)` in the projective
unit group `Bˣ ⧸ kˣ` is torsion-free: any `γ ∈ 𝒪¹(𝔞)` whose `m`-th power (`m ≥ 1`) is scalar
is already scalar (in fact `γ = ±1`). -/
theorem mem_scalars_of_pow_mem_scalars
    {k : Type*} [Field k] [NumberField k] {a b : k}
    {𝒪 : Subalgebra (NumberField.RingOfIntegers k) ℍ[k,a,b]}
    (h𝒪 : TauCeti.IntegralOrder.IsOrder k 𝒪)
    {𝔞 : Ideal (NumberField.RingOfIntegers k)}
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k))
    (h𝔭𝔞 : 𝔞 ≤ 𝔭.asIdeal) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ𝔭 : (ℓ : NumberField.RingOfIntegers k) ∈ 𝔭.asIdeal)
    (hram : 𝔭.asIdeal.ramificationIdx ℤ < torsionFreeRamificationBound ℓ)
    {γ : ℍ[k,a,b]ˣ}
    (hγ : γ ∈ principalCongruenceSubgroup 𝒪 (fun _ hx ↦ star_mem_of_isOrder h𝒪 hx) 𝔞)
    {m : ℕ} (hm : 1 ≤ m)
    (hpow : γ ^ m ∈ (Units.map (algebraMap k ℍ[k,a,b]).toMonoidHom).range) :
    γ ∈ (Units.map (algebraMap k ℍ[k,a,b]).toMonoidHom).range := by
  obtain ⟨c, hc⟩ := hpow
  have hnorm_m : normForm a 0 b ((γ ^ m : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) = 1 :=
    (pow_mem (S := normOneSubgroup a 0 b) hγ.1.2 m : γ ^ m ∈ normOneSubgroup a 0 b)
  have hc_sq : (c : k) * (c : k) = 1 := by
    rw [show ((γ ^ m : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) = algebraMap k ℍ[k,a,b] (c : k) from
      by rw [← hc]; rfl, coe_algebraMap, normForm_coe, sq] at hnorm_m
    exact hnorm_m
  have hγ_pow : γ ^ m = 1 ∨ γ ^ m = -1 := by
    rcases mul_self_eq_one_iff.mp hc_sq with h1 | h1
    · left; rw [← hc]
      exact Units.ext (by change algebraMap k ℍ[k,a,b] (c : k) = 1; rw [h1, map_one])
    · right; rw [← hc]
      exact Units.ext (by change algebraMap k ℍ[k,a,b] (c : k) = -1; rw [h1, map_neg, map_one])
  rcases eq_one_or_neg_one_of_pow_eq_one_or_neg_one h𝒪 𝔭 h𝔭𝔞 hℓ hℓ𝔭 hram hγ hm hγ_pow
    with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨-1, Units.ext (by change algebraMap k ℍ[k,a,b] (-1 : k) = -1; simp)⟩

end TorsionFree

/-! ### 5. Orders generated by subgroups with integral reduced traces -/

section OrderGeneration

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] [Algebra R k] [IsFractionRing R k]

/-- Over a field `k` of characteristic `≠ 2`, the regular trace form on `ℍ[k, a, b]` (`a ≠ 0`,
`b ≠ 0`) is nondegenerate. -/
theorem nondegenerate_regularTraceForm_quaternionAlgebra {a b : k} (h2 : (2 : k) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Algebra.regularTraceForm k ℍ[k,a,b]).Nondegenerate := by
  have hzero (x : ℍ[k,a,b]) (htr : ∀ y : ℍ[k,a,b], reducedTrace a 0 b (x * y) = 0) : x = 0 := by
    have hre : x.re = 0 := by
      have := htr 1; simp only [mul_one, reducedTrace_apply, zero_mul, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left h2
    have himI : x.imI = 0 := by
      have := htr ⟨0, 1, 0, 0⟩
      simp only [reducedTrace_apply, QuaternionAlgebra.re_mul, mul_zero, mul_one, zero_mul,
        add_zero, zero_add] at this
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination this :
        2 * (a * x.imI) = 0)).resolve_left h2)).resolve_left ha
    have himJ : x.imJ = 0 := by
      have := htr ⟨0, 0, 1, 0⟩
      simp only [reducedTrace_apply, QuaternionAlgebra.re_mul, mul_zero, mul_one, zero_mul,
        add_zero, zero_add] at this
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination this :
        2 * (b * x.imJ) = 0)).resolve_left h2)).resolve_left hb
    have himK : x.imK = 0 := by
      have := htr ⟨0, 0, 0, 1⟩
      simp only [reducedTrace_apply, QuaternionAlgebra.re_mul, mul_zero, mul_one, zero_mul,
        add_zero] at this
      exact (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -this :
        2 * (a * b * x.imK) = 0)).resolve_left h2)).resolve_left (mul_ne_zero ha hb)
    ext <;> assumption
  refine ⟨fun x hx ↦ hzero x fun y ↦ ?_, fun y hy ↦ hzero y fun x ↦ ?_⟩
  · have hxy := hx y; rw [Algebra.regularTraceForm_apply, trace_lmul] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left h2
  · have hxy := hy x; rw [Algebra.regularTraceForm_apply, trace_lmul, reducedTrace_mul_comm] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left h2

/-- **Orders generated by norm-one subgroups with integral traces.** Let `R` be an integrally
closed Noetherian domain with fraction field `k` of characteristic `≠ 2`, and `B = ℍ[k, a, b]`
(`a ≠ 0`, `b ≠ 0`). If `Δ ≤ B¹` spans `B` over `k` and every element of `Δ` has reduced trace in
`R`, then `R[Δ] = Algebra.adjoin R (Δ : Set B)` is an `R`-order in `B`. -/
theorem isOrder_adjoin_of_reducedTrace_mem [IsIntegrallyClosed R] [IsNoetherianRing R]
    {a b : k} (h2 : (2 : k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (Δ : Subgroup ℍ[k,a,b]ˣ) (hΔ_norm : Δ ≤ normOneSubgroup a 0 b)
    (hΔ_span : Submodule.span k (Units.val '' (Δ : Set ℍ[k,a,b]ˣ)) = ⊤)
    (hΔ_tr : ∀ g ∈ Δ, reducedTrace a 0 b (g : ℍ[k,a,b]) ∈ (algebraMap R k).range) :
    TauCeti.IntegralOrder.IsOrder k
      (Algebra.adjoin R (Units.val '' (Δ : Set ℍ[k,a,b]ˣ))) := by
  classical
  let S : Set ℍ[k,a,b] := Units.val '' (Δ : Set ℍ[k,a,b]ˣ)
  let M : Submonoid ℍ[k,a,b] :=
    { carrier := S
      one_mem' := ⟨1, Δ.one_mem, rfl⟩
      mul_mem' := by rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩; exact ⟨g * h, Δ.mul_mem hg hh, rfl⟩ }
  have hadj_span : (Algebra.adjoin R S).toSubmodule = Submodule.span R S := by
    change (Algebra.adjoin R (M : Set ℍ[k,a,b])).toSubmodule = Submodule.span R (M : Set ℍ[k,a,b])
    rw [Algebra.adjoin_eq_span_of_subset R
      (fun _ hx ↦ Submodule.subset_span (by simpa [Submonoid.closure_eq] using hx))]
  have hspan_top :
      Submodule.span k ((Algebra.adjoin R S : Subalgebra R ℍ[k,a,b]) : Set ℍ[k,a,b]) = ⊤ :=
    eq_top_iff.mpr (hΔ_span.ge.trans (Submodule.span_mono Algebra.subset_adjoin))
  refine TauCeti.IntegralOrder.isOrder_of_isIntegral
    (nondegenerate_regularTraceForm_quaternionAlgebra h2 ha hb) (fun x hx ↦ ?_) hspan_top
  have hx_span : x ∈ Submodule.span R S := by rw [← hadj_span]; exact hx
  rw [Finsupp.mem_span_iff_linearCombination] at hx_span
  obtain ⟨c, hc⟩ := hx_span
  let e : Fin c.support.card ≃ c.support := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have hsum : x = ∑ i : Fin c.support.card, c (e i).1 • ((e i).1 : ℍ[k,a,b]) := by
    rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum]
    exact ((Finset.sum_coe_sort c.support (fun y ↦ c y • (y : ℍ[k,a,b]))).symm.trans
      (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm)
  choose g hg_mem hg_eq using fun i : Fin c.support.card ↦ (e i).1.2
  have htr_mem : reducedTrace a 0 b x ∈ (algebraMap R k).range := by
    rw [hsum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [← algebraMap_smul k (c (e i).1), map_smul, smul_eq_mul, ← hg_eq i]
    exact mul_mem ⟨c (e i).1, rfl⟩ (hΔ_tr (g i) (hg_mem i))
  have hnm_mem : normForm a 0 b x ∈ (algebraMap R k).range := by
    rw [hsum, normForm_sum]
    refine add_mem (sum_mem fun i _ ↦ ?_) (sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_)
    · rw [← algebraMap_smul k (c (e i).1), QuadraticMap.map_smul, smul_eq_mul, ← hg_eq i,
        hΔ_norm (hg_mem i), mul_one]
      exact ⟨c (e i).1 * c (e i).1, map_mul _ _ _⟩
    · rw [← algebraMap_smul k (c (e i).1), ← algebraMap_smul k (c (e j).1),
        QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, ← hg_eq i, ← hg_eq j,
        (val_inv_eq_star_of_mem_normOneSubgroup (hΔ_norm (hg_mem j))).symm, ← Units.val_mul]
      exact mul_mem ⟨c (e i).1, rfl⟩ (mul_mem ⟨c (e j).1, rfl⟩
        (hΔ_tr (g i * (g j)⁻¹) (Δ.mul_mem (hg_mem i) (Δ.inv_mem (hg_mem j)))))
  obtain ⟨t, ht⟩ := htr_mem
  obtain ⟨n, hn⟩ := hnm_mem
  refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n, ?_, ?_⟩
  · have hdeg1 : (Polynomial.C t * Polynomial.X).degree <
        (Polynomial.X ^ 2 : Polynomial R).degree := by
      have h1 : (Polynomial.C t * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans (by
          simpa using add_le_add Polynomial.degree_C_le
            (show (Polynomial.X : Polynomial R).degree ≤ 1 by simp))
      rw [show (Polynomial.X ^ 2 : Polynomial R).degree = 2 by simp]
      exact lt_of_le_of_lt h1 (by norm_num)
    have hdeg0 : (Polynomial.C n : Polynomial R).degree <
        (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X).degree := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1,
        show (Polynomial.X ^ 2 : Polynomial R).degree = 2 by simp]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    exact ((Polynomial.monic_X_pow 2).sub_of_left hdeg1).add_of_left hdeg0
  · have hmul : Polynomial.eval₂ (algebraMap R ℍ[k,a,b]) x (Polynomial.C t * Polynomial.X) =
        reducedTrace a 0 b x • x := by
      rw [Polynomial.eval₂_mul_X, Polynomial.eval₂_C,
        IsScalarTower.algebraMap_apply R k ℍ[k,a,b], ht, Algebra.smul_def]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hmul,
      Polynomial.eval₂_C, IsScalarTower.algebraMap_apply R k ℍ[k,a,b], hn]
    exact sq_sub_reducedTrace_smul_add_normForm x

/-- Any norm-one subgroup `Δ ≤ B¹` spanning `B = ℍ[k, a, b]` over `k` with reduced traces in an
integrally closed Noetherian domain `R` is contained in a maximal `R`-order `𝒪'` of `B`. -/
theorem exists_isMaximalOrder_of_reducedTrace_mem [IsIntegrallyClosed R] [IsNoetherianRing R]
    {a b : k} (h2 : (2 : k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (Δ : Subgroup ℍ[k,a,b]ˣ) (hΔ_norm : Δ ≤ normOneSubgroup a 0 b)
    (hΔ_span : Submodule.span k (Units.val '' (Δ : Set ℍ[k,a,b]ˣ)) = ⊤)
    (hΔ_tr : ∀ g ∈ Δ, reducedTrace a 0 b (g : ℍ[k,a,b]) ∈ (algebraMap R k).range) :
    ∃ 𝒪' : Subalgebra R ℍ[k,a,b], TauCeti.IntegralOrder.IsMaximalOrder k 𝒪' ∧
      ∀ g ∈ Δ, (g : ℍ[k,a,b]) ∈ 𝒪' := by
  have hord := isOrder_adjoin_of_reducedTrace_mem (R := R) h2 ha hb Δ hΔ_norm hΔ_span hΔ_tr
  obtain ⟨𝒪', hle, hmax⟩ := hord.exists_le_isMaximalOrder
    (nondegenerate_regularTraceForm_quaternionAlgebra h2 ha hb)
  exact ⟨𝒪', hmax, fun g hg ↦ hle (Algebra.subset_adjoin ⟨g, hg, rfl⟩)⟩

end OrderGeneration

end QuaternionAlgebra

/-! ### 6. Local-global ideal-scaled lattices and patching of (maximal) orders -/

namespace TauCeti.IntegralOrder

open IsDedekindDomain

section LocalGlobalLattices

/-- Base change of an ideal-scaled submodule `𝔞 • L` is the mapped ideal times the base change of
`L`: `(𝔞 • L).baseChange S = 𝔞.map (algebraMap R S) • L.baseChange S`. -/
theorem baseChange_ideal_smul {R S V : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] (𝔞 : Ideal R) (L : Submodule R V) :
    (𝔞 • L).baseChange S = 𝔞.map (algebraMap R S) • L.baseChange S := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.baseChange_le_iff_le_comap]
    refine Submodule.smul_le.mpr fun r hr x hx ↦ ?_
    change (1 : S) ⊗ₜ[R] (r • x) ∈ 𝔞.map (algebraMap R S) • L.baseChange S
    rw [TensorProduct.tmul_smul, ← algebraMap_smul S r ((1 : S) ⊗ₜ[R] x)]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr)
      (Submodule.tmul_mem_baseChange_of_mem (1 : S) hx)
  · refine Submodule.smul_le.mpr fun s hs y hy ↦ ?_
    refine Submodule.span_induction (p := fun s _ ↦ s • y ∈ (𝔞 • L).baseChange S)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂)
      (fun a _ _ h ↦ by rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ a h) hs
    rintro _ ⟨r, hr, rfl⟩
    have hle : L.baseChange S ≤ ((𝔞 • L).baseChange S).comap
        (LinearMap.lsmul S (S ⊗[R] V) (algebraMap R S r)) := by
      rw [Submodule.baseChange_le_iff_le_comap]
      intro x hx
      change algebraMap R S r • ((1 : S) ⊗ₜ[R] x) ∈ (𝔞 • L).baseChange S
      rw [algebraMap_smul, ← TensorProduct.tmul_smul]
      exact Submodule.tmul_mem_baseChange_of_mem (1 : S) (Submodule.smul_mem_smul hr hx)
    exact hle hy

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An ideal `𝔞` not contained in a height-one prime `v` extends to the unit ideal in `𝒪_v`. -/
theorem map_ideal_adicCompletionIntegers_eq_top_of_not_le (v : HeightOneSpectrum R) {𝔞 : Ideal R}
    (h : ¬ 𝔞 ≤ v.asIdeal) :
    𝔞.map (algebraMap R (v.adicCompletionIntegers K)) = ⊤ := by
  have ⟨r, hr, hrv⟩ : ∃ r ∈ 𝔞, r ∉ v.asIdeal := by simpa [IsConcreteLE.le_iff] using h
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr)
    ((v.isUnit_algebraMap_adicCompletionIntegers_iff (K := K) r).mpr hrv)

/-- For a nonzero ideal `𝔞` of a Dedekind domain `R`, its extension to `𝒪_v` is the `n_v`-th power
of the maximal ideal of `𝒪_v`, where `n_v` is the multiplicity of `v` in `𝔞`. -/
theorem map_ideal_adicCompletionIntegers_eq_maximalIdeal_pow (v : HeightOneSpectrum R)
    {𝔞 : Ideal R} (h𝔞 : 𝔞 ≠ ⊥) :
    𝔞.map (algebraMap R (v.adicCompletionIntegers K)) =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^
        Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors 𝔞) := by
  classical
  have hprod : (UniqueFactorizationMonoid.normalizedFactors 𝔞).prod = 𝔞 :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors h𝔞)
  have haux : ∀ s : Multiset (Ideal R), (∀ p ∈ s, Prime p) →
      s.prod.map (algebraMap R (v.adicCompletionIntegers K)) =
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ Multiset.count v.asIdeal s := by
    intro s
    refine Multiset.induction_on s (fun _ ↦ by simp [Ideal.one_eq_top, Ideal.map_top])
      fun p s ih hs ↦ ?_
    have hp : Prime p := hs p (Multiset.mem_cons_self p s)
    rw [Multiset.prod_cons, Ideal.map_mul,
      ih (fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)), Multiset.count_cons]
    by_cases hpv : v.asIdeal = p
    · subst hpv
      simp [pow_succ', v.map_asIdeal_adicCompletionIntegers]
    · have hnotle : ¬ p ≤ v.asIdeal := fun hle ↦ hpv
        (((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le v.isPrime.ne_top hle).symm
      simp [hpv, map_ideal_adicCompletionIntegers_eq_top_of_not_le (K := K) v hnotle,
        ← Ideal.one_eq_top]
  conv_lhs => rw [← hprod]
  exact haux _ fun p hp ↦ UniqueFactorizationMonoid.prime_of_normalized_factor p hp

/-- **Local-global membership in `𝔞 • L`.** Over a Dedekind domain `R` that is not a field, an
element `x` lies in `𝔞 • L` if and only if `1 ⊗ₜ x ∈ 𝔞_v • L_v` at every height-one prime `v`. -/
theorem mem_ideal_smul_iff_forall_baseChange {V : Type*} [AddCommGroup V] [Module R V]
    (hR : ¬ IsField R) (𝔞 : Ideal R) (L : Submodule R V) {x : V} :
    x ∈ 𝔞 • L ↔ ∀ v : HeightOneSpectrum R,
      (1 : v.adicCompletionIntegers K) ⊗ₜ[R] x ∈
        𝔞.map (algebraMap R (v.adicCompletionIntegers K)) •
          L.baseChange (v.adicCompletionIntegers K) := by
  rw [← TauCeti.glueCompletions_baseChange (K := K) hR (𝔞 • L), TauCeti.mem_glueCompletions]
  exact forall_congr' fun v ↦ by rw [baseChange_ideal_smul]

/-- **Local characterization of `𝔞 • L` at primes dividing `𝔞`.** An element `x` lies in `𝔞 • L`
if and only if `x ∈ L` and `1 ⊗ₜ x ∈ 𝔞_v • L_v` at every height-one prime `v` containing `𝔞`. -/
theorem mem_ideal_smul_iff_mem_and_forall_le {V : Type*} [AddCommGroup V] [Module R V]
    (hR : ¬ IsField R) (𝔞 : Ideal R) (L : Submodule R V) {x : V} :
    x ∈ 𝔞 • L ↔ x ∈ L ∧ ∀ v : HeightOneSpectrum R, 𝔞 ≤ v.asIdeal →
      (1 : v.adicCompletionIntegers K) ⊗ₜ[R] x ∈
        𝔞.map (algebraMap R (v.adicCompletionIntegers K)) •
          L.baseChange (v.adicCompletionIntegers K) := by
  rw [mem_ideal_smul_iff_forall_baseChange (K := K) hR]
  refine ⟨fun h ↦ ⟨?_, fun v _ ↦ h v⟩, fun ⟨hxL, h⟩ v ↦ ?_⟩
  · rw [← TauCeti.glueCompletions_baseChange (K := K) hR L, TauCeti.mem_glueCompletions]
    exact fun v ↦ Submodule.smul_le_right (h v)
  · by_cases hv : 𝔞 ≤ v.asIdeal
    · exact h v hv
    · rw [map_ideal_adicCompletionIntegers_eq_top_of_not_le (K := K) v hv, ← Ideal.one_eq_top,
        one_smul]
      exact Submodule.tmul_mem_baseChange_of_mem (1 : v.adicCompletionIntegers K) hxL

/-- **Local-global modification of lattices at finitely many primes.** Given an `R`-lattice `L` in
`V` over a Dedekind domain `R` (not a field), a finite set `S` of height-one primes, and at each
`v ∈ S` an `𝒪_v`-submodule `M v` commensurable with `L_v`, there is a unique `R`-lattice `L'` in
`V` whose completion is `M v` for `v ∈ S` and `L_v` for `v ∉ S`. -/
theorem existsUnique_isLattice_modify_finset {V : Type*} [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] (hR : ¬ IsField R) {L : Submodule R V} (hL : L.IsFullLattice K)
    (S : Finset (HeightOneSpectrum R))
    (M : ∀ v : HeightOneSpectrum R,
      Submodule (v.adicCompletionIntegers K) (v.adicCompletionIntegers K ⊗[R] V))
    (hcomm : ∀ v ∈ S, ∃ c₁ c₂ : R, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      c₁ • L.baseChange (v.adicCompletionIntegers K) ≤ M v ∧
      c₂ • M v ≤ L.baseChange (v.adicCompletionIntegers K)) :
    ∃! L' : Submodule R V, L'.IsFullLattice K ∧
      (∀ v ∈ S, L'.baseChange (v.adicCompletionIntegers K) = M v) ∧
      (∀ v ∉ S, L'.baseChange (v.adicCompletionIntegers K) =
        L.baseChange (v.adicCompletionIntegers K)) := by
  classical
  have := hL
  let loc : ∀ v : HeightOneSpectrum R,
      Submodule (v.adicCompletionIntegers K) (v.adicCompletionIntegers K ⊗[R] V) :=
    fun v ↦ if v ∈ S then M v else L.baseChange (v.adicCompletionIntegers K)
  let L' : Submodule R V := TauCeti.glueCompletions K loc
  choose c₁ c₂ hc₁ hc₂ hle₁ hle₂ using fun v : S ↦ hcomm v.1 v.2
  let a₁ : R := ∏ v ∈ S.attach, c₁ v
  let a₂ : R := ∏ v ∈ S.attach, c₂ v
  have ha₁ : a₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ hc₁ v
  have ha₂ : a₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ hc₂ v
  have ha₁L : a₁ • L ≤ L' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [TauCeti.mem_glueCompletions]; intro v
    change (1 : v.adicCompletionIntegers K) ⊗ₜ[R] (a₁ • x) ∈ loc v
    simp only [loc]; split_ifs with hv
    · rw [show a₁ = c₁ ⟨v, hv⟩ * ∏ w ∈ S.attach.erase ⟨v, hv⟩, c₁ w from
          (Finset.mul_prod_erase S.attach c₁ (Finset.mem_attach S ⟨v, hv⟩)).symm,
        mul_comm (c₁ ⟨v, hv⟩), mul_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      exact (M v).smul_of_tower_mem _
        (hle₁ ⟨v, hv⟩ ⟨(1 : v.adicCompletionIntegers K) ⊗ₜ[R] x,
          Submodule.tmul_mem_baseChange_of_mem 1 hx, rfl⟩)
    · exact Submodule.tmul_mem_baseChange_of_mem 1 (L.smul_mem a₁ hx)
  have hspan : Submodule.span K (L' : Set V) = ⊤ := by
    have ha₁K : algebraMap R K a₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha₁
    refine eq_top_iff.mpr ((Submodule.IsFullLattice.span_eq_top (A := K) (M := L)).ge.trans
      (Submodule.span_le.mpr fun x hx ↦ ?_))
    have hmem : a₁ • x ∈ L' := ha₁L ⟨x, hx, rfl⟩
    rw [← algebraMap_smul K a₁ x] at hmem
    exact (Submodule.smul_mem_iff _ ha₁K).mp (Submodule.subset_span (R := K) hmem)
  have ha₂L' : a₂ • L' ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← TauCeti.glueCompletions_baseChange (K := K) hR L, TauCeti.mem_glueCompletions]; intro v
    change (1 : v.adicCompletionIntegers K) ⊗ₜ[R] (a₂ • x) ∈ L.baseChange _
    have hxv := TauCeti.mem_glueCompletions.mp hx v
    simp only [loc] at hxv; split_ifs at hxv with hv
    · rw [show a₂ = c₂ ⟨v, hv⟩ * ∏ w ∈ S.attach.erase ⟨v, hv⟩, c₂ w from
          (Finset.mul_prod_erase S.attach c₂ (Finset.mem_attach S ⟨v, hv⟩)).symm,
        mul_comm (c₂ ⟨v, hv⟩), mul_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      exact (L.baseChange _).smul_of_tower_mem _ (hle₂ ⟨v, hv⟩ ⟨_, hxv, rfl⟩)
    · rw [TensorProduct.tmul_smul]; exact (L.baseChange _).smul_of_tower_mem a₂ hxv
  have hfg : L'.FG := by
    have ha₂K : algebraMap R K a₂ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha₂
    refine Submodule.fg_of_fg_map_injective (LinearMap.lsmul R V a₂) (fun x y hxy ↦ ?_)
      ((Submodule.IsLattice.fg (A := K) (M := L)).of_le fun _ ⟨x, hx, hy⟩ ↦ hy ▸ ha₂L' ⟨x, hx, rfl⟩)
    simp only [LinearMap.lsmul_apply, ← algebraMap_smul K a₂] at hxy
    exact smul_right_injective V ha₂K hxy
  refine ⟨L', ⟨{ toIsLattice := Submodule.IsLattice.of_fg K hfg, span_eq_top := hspan },
    fun v hv ↦ by rw [TauCeti.baseChange_glueCompletions hspan v]; simp [loc, hv],
    fun v hv ↦ by rw [TauCeti.baseChange_glueCompletions hspan v]; simp [loc, hv]⟩, ?_⟩
  rintro L'' ⟨-, hS, hSc⟩
  exact (TauCeti.eq_glueCompletions_iff hR hspan).mpr fun v ↦ by
    by_cases hv : v ∈ S <;> simp [loc, hv, hS, hSc]

variable {B : Type*} [Ring B] [Algebra R B]

/-- Local conjugation of a `Subalgebra` by a unit `u` of `A`: `{y | u⁻¹ * y * u ∈ S}`. -/
def conjSubalgebra {A₀ A : Type*} [CommSemiring A₀] [Ring A] [Algebra A₀ A]
    (u : Aˣ) (S : Subalgebra A₀ A) : Subalgebra A₀ A where
  carrier := {y | (↑u⁻¹ : A) * y * (u : A) ∈ S}
  mul_mem' {x y} hx hy := by
    change (↑u⁻¹ : A) * (x * y) * (u : A) ∈ S
    simpa [mul_assoc] using S.mul_mem hx hy
  add_mem' {x y} hx hy := by
    change (↑u⁻¹ : A) * (x + y) * (u : A) ∈ S
    rw [mul_add, add_mul]; exact S.add_mem hx hy
  algebraMap_mem' r := by
    change (↑u⁻¹ : A) * algebraMap A₀ A r * (u : A) ∈ S
    rw [← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]; exact S.algebraMap_mem r

@[simp, grind =]
theorem mem_conjSubalgebra_iff {A₀ A : Type*} [CommSemiring A₀] [Ring A] [Algebra A₀ A]
    {u : Aˣ} {S : Subalgebra A₀ A} {y : A} :
    y ∈ conjSubalgebra u S ↔ (↑u⁻¹ : A) * y * (u : A) ∈ S :=
  Iff.rfl

variable (K) in
/-- **Local conjugation of an order by a finite idele.** Given an `R`-subalgebra `Λ` of `B` and a
finite idele `α ∈ J_f(Λ)`, the global `R`-subalgebra `{x ∈ B | ∀ v, α_v⁻¹ (1 ⊗ x) α_v ∈ Λ_v}`. -/
noncomputable def conjOrderByIdele (Λ : Subalgebra R B) (α : OrderIdeles.FiniteIdeles K Λ) :
    Subalgebra R B where
  carrier := {x | ∀ v : HeightOneSpectrum R,
    (↑(α v)⁻¹ : v.adicCompletionIntegers K ⊗[R] B) * ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] x) *
      (α v : v.adicCompletionIntegers K ⊗[R] B) ∈ Λ.baseChange (v.adicCompletionIntegers K)}
  mul_mem' {x y} hx hy v := by
    have h := (conjSubalgebra (α v) (Λ.baseChange (v.adicCompletionIntegers K))).mul_mem (hx v)
      (hy v)
    simpa [mem_conjSubalgebra_iff, Algebra.TensorProduct.tmul_mul_tmul] using h
  add_mem' {x y} hx hy v := by
    have h := (conjSubalgebra (α v) (Λ.baseChange (v.adicCompletionIntegers K))).add_mem (hx v)
      (hy v)
    simpa [mem_conjSubalgebra_iff, TensorProduct.tmul_add] using h
  algebraMap_mem' r v := by
    change (↑(α v)⁻¹ : _) * ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] algebraMap R B r) *
        (α v : _) ∈ Λ.baseChange (v.adicCompletionIntegers K)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      ← algebraMap_smul (v.adicCompletionIntegers K) r, Algebra.smul_def,
      show (1 : v.adicCompletionIntegers K) ⊗ₜ[R] (1 : B) = 1 from rfl, mul_one,
      ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]
    exact (Λ.baseChange _).algebraMap_mem _

@[simp, grind =]
theorem mem_conjOrderByIdele_iff {Λ : Subalgebra R B} {α : OrderIdeles.FiniteIdeles K Λ} {x : B} :
    x ∈ conjOrderByIdele K Λ α ↔
      ∀ v : HeightOneSpectrum R,
        (↑(α v)⁻¹ : v.adicCompletionIntegers K ⊗[R] B) *
          ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] x) *
          (α v : v.adicCompletionIntegers K ⊗[R] B) ∈ Λ.baseChange (v.adicCompletionIntegers K) :=
  Iff.rfl

variable [Algebra K B] [IsScalarTower R K B]

/-- `conjOrderByIdele K Λ α` is the left order of the idelic lattice `I(α)`. -/
theorem conjOrderByIdele_eq_leftOrder {Λ : Subalgebra R B} (hΛ : Submodule.span K (Λ : Set B) = ⊤)
    (α : OrderIdeles.FiniteIdeles K Λ) :
    conjOrderByIdele K Λ α = (OrderIdeles.lattice K Λ α).leftOrder := by
  ext x
  rw [mem_conjOrderByIdele_iff, Submodule.mem_leftOrder_iff]
  refine ⟨fun hx y hy ↦ OrderIdeles.mem_lattice_iff.mpr fun v ↦ ?_, fun hx v ↦ ?_⟩
  · have h := (Λ.baseChange (v.adicCompletionIntegers K)).mul_mem (hx v)
      (OrderIdeles.mem_lattice_iff.mp hy v)
    simpa [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul] using h
  · have hmul : (OrderIdeles.lattice K Λ α).baseChange (v.adicCompletionIntegers K) ≤
        ((OrderIdeles.lattice K Λ α).baseChange (v.adicCompletionIntegers K)).comap
          (LinearMap.mulLeft (v.adicCompletionIntegers K)
            ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] x)) := by
      rw [Submodule.baseChange_le_iff_le_comap]; intro m hm
      change ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] x) *
        ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] m) ∈
        (OrderIdeles.lattice K Λ α).baseChange (v.adicCompletionIntegers K)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact Submodule.tmul_mem_baseChange_of_mem 1 (hx m hm)
    have hα : (α v : v.adicCompletionIntegers K ⊗[R] B) ∈
        (OrderIdeles.lattice K Λ α).baseChange (v.adicCompletionIntegers K) := by
      rw [OrderIdeles.baseChange_lattice hΛ α v]; exact ⟨1, (Λ.baseChange _).one_mem, by simp⟩
    have hres : ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] x) * (α v : _) ∈
        (OrderIdeles.lattice K Λ α).baseChange (v.adicCompletionIntegers K) := hmul hα
    rw [OrderIdeles.baseChange_lattice hΛ α v] at hres
    simpa [Units.smul_def, mul_assoc] using
      (Submodule.mem_pointwise_smul_iff_inv_smul_mem (g := α v)).mp hres

/-- Local conjugation by a finite idele preserves `IsOrder`. -/
theorem isOrder_conjOrderByIdele (hR : ¬ IsField R) {Λ : Subalgebra R B} (hΛ : IsOrder K Λ)
    (α : OrderIdeles.FiniteIdeles K Λ) : IsOrder K (conjOrderByIdele K Λ α) := by
  rw [conjOrderByIdele_eq_leftOrder hΛ.span_eq_top α]
  have _ : (OrderIdeles.lattice K Λ α).IsFullLattice K := OrderIdeles.isFullLattice_lattice hR hΛ α
  exact (OrderIdeles.lattice K Λ α).leftOrder_isOrder

/-- The completion of `conjOrderByIdele K Λ α` at every `v` is the local conjugate
`α_v Λ_v α_v⁻¹`. -/
theorem baseChange_conjOrderByIdele (hR : ¬ IsField R) {Λ : Subalgebra R B} (hΛ : IsOrder K Λ)
    (α : OrderIdeles.FiniteIdeles K Λ) (v : HeightOneSpectrum R) :
    (conjOrderByIdele K Λ α).baseChange (v.adicCompletionIntegers K) =
      conjSubalgebra (α v) (Λ.baseChange (v.adicCompletionIntegers K)) := by
  apply Subalgebra.toSubmodule_injective
  rw [Subalgebra.toSubmodule_baseChange]
  have hmod : Subalgebra.toSubmodule (conjOrderByIdele K Λ α) =
      TauCeti.glueCompletions K (fun w ↦ Subalgebra.toSubmodule
        (conjSubalgebra (α w) (Λ.baseChange (w.adicCompletionIntegers K)))) := by
    ext x; simp [TauCeti.mem_glueCompletions]
  rw [hmod]
  exact TauCeti.baseChange_glueCompletions (hmod ▸ (isOrder_conjOrderByIdele hR hΛ α).span_eq_top) v

/-- Local conjugation by a finite idele preserves `IsMaximalOrder`. -/
theorem isMaximalOrder_conjOrderByIdele (hR : ¬ IsField R) {Λ : Subalgebra R B}
    (hΛ : IsMaximalOrder K Λ) (α : OrderIdeles.FiniteIdeles K Λ) :
    IsMaximalOrder K (conjOrderByIdele K Λ α) := by
  refine ⟨isOrder_conjOrderByIdele hR hΛ.isOrder α, fun Γ hΓ hle ↦ ?_⟩
  have hα_Γ : ∀ᶠ v in Filter.cofinite,
      (α v)⁻¹ ∈ (Γ.baseChange (v.adicCompletionIntegers K)).toSubmonoid.units :=
    α.eventually.mono fun v hv ↦ by
      have hconj_eq : conjSubalgebra (α v) (Λ.baseChange (v.adicCompletionIntegers K)) =
          Λ.baseChange (v.adicCompletionIntegers K) := by
        ext y; rw [mem_conjSubalgebra_iff]
        refine ⟨fun hy ↦ ?_, fun hy ↦
          (Λ.baseChange _).mul_mem ((Λ.baseChange _).mul_mem hv.2 hy) hv.1⟩
        simpa [mul_assoc] using (Λ.baseChange _).mul_mem ((Λ.baseChange _).mul_mem hv.1 hy) hv.2
      have hle_v : Λ.baseChange (v.adicCompletionIntegers K) ≤
          Γ.baseChange (v.adicCompletionIntegers K) := by
        rw [← hconj_eq, ← baseChange_conjOrderByIdele hR hΛ.isOrder α v]
        exact Submodule.baseChange_mono _ (Subalgebra.toSubmodule.monotone hle)
      exact ⟨hle_v hv.2, hle_v hv.1⟩
  let αinv : OrderIdeles.FiniteIdeles K Γ := RestrictedProduct.mk (fun v ↦ (α v)⁻¹) hα_Γ
  have hΛ_le : Λ ≤ conjOrderByIdele K Γ αinv := fun x hx v ↦ by
    have hv_le : (conjOrderByIdele K Λ α).baseChange (v.adicCompletionIntegers K) ≤
        Γ.baseChange (v.adicCompletionIntegers K) :=
      Submodule.baseChange_mono _ (Subalgebra.toSubmodule.monotone hle)
    rw [baseChange_conjOrderByIdele hR hΛ.isOrder α v] at hv_le
    have hmem : (α v : _) * ((1 : v.adicCompletionIntegers K) ⊗ₜ[R] x) * (↑(α v)⁻¹ : _) ∈
        conjSubalgebra (α v) (Λ.baseChange (v.adicCompletionIntegers K)) := by
      rw [mem_conjSubalgebra_iff]
      simpa [mul_assoc] using Subalgebra.tmul_mem_baseChange hx (1 : v.adicCompletionIntegers K)
    simpa [αinv] using hv_le hmem
  have hΛ_eq : Λ = conjOrderByIdele K Γ αinv :=
    hΛ.eq_of_le (isOrder_conjOrderByIdele hR hΓ αinv) hΛ_le
  have hsub_eq : Subalgebra.toSubmodule (conjOrderByIdele K Λ α) = Subalgebra.toSubmodule Γ := by
    rw [TauCeti.eq_iff_forall_baseChange_adicCompletionIntegers_eq K hR]; intro v
    rw [← Subalgebra.toSubmodule_baseChange, baseChange_conjOrderByIdele hR hΛ.isOrder α v,
      ← Subalgebra.toSubmodule_baseChange]
    congr 1
    have hv : Λ.baseChange (v.adicCompletionIntegers K) =
        conjSubalgebra (α v)⁻¹ (Γ.baseChange (v.adicCompletionIntegers K)) := by
      rw [show Λ.baseChange (v.adicCompletionIntegers K) =
          (conjOrderByIdele K Γ αinv).baseChange (v.adicCompletionIntegers K) from
          congrArg (Subalgebra.baseChange _) hΛ_eq,
        baseChange_conjOrderByIdele hR hΓ αinv v]
      rfl
    ext y; rw [mem_conjSubalgebra_iff, hv, mem_conjSubalgebra_iff]; simp [mul_assoc]
  exact (Subalgebra.toSubmodule_injective hsub_eq).ge

end LocalGlobalLattices

end TauCeti.IntegralOrder

/-! ### 7. Odd-order abelian groups and narrow class groups relative to real places -/

namespace CommGroup

/-- Every element of a finite abelian group of odd order is a square. -/
theorem exists_sq_eq_of_odd_card {G : Type*} [CommGroup G] [Finite G] (hodd : Odd (Nat.card G))
    (g : G) : ∃ h : G, h ^ 2 = g := by
  have _ := Fintype.ofFinite G; obtain ⟨m, hm⟩ := hodd; rw [Nat.card_eq_fintype_card] at hm
  exact ⟨g ^ (m + 1), by
    rw [← pow_mul, show (m + 1) * 2 = (2 * m + 1) + 1 by omega, pow_succ, ← hm,
      pow_card_eq_one, one_mul]⟩

/-- A finite abelian group of odd order is generated by its squares. -/
theorem closure_squares_eq_top_of_odd_card {G : Type*} [CommGroup G] [Finite G]
    (hodd : Odd (Nat.card G)) : Subgroup.closure {x : G | ∃ y : G, y ^ 2 = x} = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ Subgroup.subset_closure (exists_sq_eq_of_odd_card hodd g)

end CommGroup

namespace NumberField

open FractionalIdeal InfinitePlace

section NarrowClassGroupAt

variable {K : Type*} [Field K] {S : Set (InfinitePlace K)}

variable (K S) in
/-- Units of `Kˣ` strictly positive at every real infinite place in `S`. -/
def positiveAtUnits : Subgroup Kˣ where
  carrier := {x | ∀ v ∈ S, ∀ hv : v.IsReal, 0 < v.embedding_of_isReal hv (x : K)}
  mul_mem' {x y} hx hy v hv hreal := by
    change 0 < v.embedding_of_isReal hreal ((x : K) * (y : K))
    rw [map_mul]; exact mul_pos (hx v hv hreal) (hy v hv hreal)
  one_mem' v _ hreal := by
    change 0 < v.embedding_of_isReal hreal 1; rw [map_one]; exact one_pos
  inv_mem' {x} hx v hv hreal := by
    change 0 < v.embedding_of_isReal hreal (↑x⁻¹ : K)
    rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_pos.mpr (hx v hv hreal)

@[simp, grind =]
theorem mem_positiveAtUnits_iff {x : Kˣ} :
    x ∈ positiveAtUnits K S ↔ ∀ v ∈ S, ∀ hv : v.IsReal, 0 < v.embedding_of_isReal hv (x : K) :=
  Iff.rfl

variable [NumberField K]

variable (K S) in
/-- Principal fractional ideals of `K` admitting a generator positive at every real place in `S`. -/
noncomputable def narrowPrincipalSubgroupAt : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Subgroup.map (toPrincipalIdeal (𝓞 K) K) (positiveAtUnits K S)

@[simp, grind =]
theorem mem_narrowPrincipalSubgroupAt_iff {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    I ∈ narrowPrincipalSubgroupAt K S ↔
      ∃ x : Kˣ, (∀ v ∈ S, ∀ hv : v.IsReal, 0 < v.embedding_of_isReal hv (x : K)) ∧
        toPrincipalIdeal (𝓞 K) K x = I := by
  simp only [narrowPrincipalSubgroupAt, Subgroup.mem_map, mem_positiveAtUnits_iff]

variable (K S) in
/-- The narrow class group `Cl_S(K) = I_K / P_S` relative to a set `S` of infinite places
(such as `Ram_∞(B)` for a quaternion algebra `B` over `K`). -/
def NarrowClassGroupAt : Type _ :=
  (FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ narrowPrincipalSubgroupAt K S

noncomputable instance instCommGroupNarrowClassGroupAt : CommGroup (NarrowClassGroupAt K S) :=
  inferInstanceAs (CommGroup ((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ narrowPrincipalSubgroupAt K S))

variable (K S) in
/-- The quotient homomorphism `I_K →* Cl_S(K)`. -/
noncomputable def NarrowClassGroupAt.mk :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* NarrowClassGroupAt K S :=
  QuotientGroup.mk' (narrowPrincipalSubgroupAt K S)

variable (K S) in
theorem NarrowClassGroupAt.mk_surjective : Function.Surjective (NarrowClassGroupAt.mk K S) :=
  QuotientGroup.mk'_surjective (narrowPrincipalSubgroupAt K S)

@[simp, grind =]
theorem NarrowClassGroupAt.mk_eq_one_iff {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    NarrowClassGroupAt.mk K S I = 1 ↔ I ∈ narrowPrincipalSubgroupAt K S :=
  QuotientGroup.eq_one_iff I

variable (K S) in
/-- The canonical surjection `Cl⁺(K) → Cl_S(K)` from the full narrow class group. -/
noncomputable def NarrowClassGroup.toNarrowClassGroupAt :
    NarrowClassGroup K →* NarrowClassGroupAt K S :=
  NarrowClassGroup.lift (NarrowClassGroupAt.mk K S) fun I hI ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_narrowPrincipalSubgroup.mp hI
    rw [MonoidHom.mem_ker, NarrowClassGroupAt.mk_eq_one_iff]
    exact mem_narrowPrincipalSubgroupAt_iff.mpr
      ⟨x, fun v _ hv ↦ isTotallyPositive_iff.mp hx v hv, rfl⟩

variable (K S) in
@[simp, grind =]
theorem NarrowClassGroup.toNarrowClassGroupAt_mk (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    NarrowClassGroup.toNarrowClassGroupAt K S (NarrowClassGroup.mk I) =
      NarrowClassGroupAt.mk K S I :=
  NarrowClassGroup.lift_mk _ _ I

variable (K S) in
theorem NarrowClassGroup.toNarrowClassGroupAt_surjective :
    Function.Surjective (NarrowClassGroup.toNarrowClassGroupAt K S) := fun c ↦ by
  obtain ⟨I, rfl⟩ := NarrowClassGroupAt.mk_surjective K S c
  exact ⟨NarrowClassGroup.mk I, NarrowClassGroup.toNarrowClassGroupAt_mk K S I⟩

noncomputable instance instFiniteNarrowClassGroupAt : Finite (NarrowClassGroupAt K S) :=
  Finite.of_surjective _ (NarrowClassGroup.toNarrowClassGroupAt_surjective K S)

variable (K S) in
/-- If the narrow class number of `K` is odd, then `Cl_S(K)` has odd order. -/
theorem odd_card_narrowClassGroupAt_of_odd_card_narrowClassGroup
    (hodd : Odd (Nat.card (NarrowClassGroup K))) : Odd (Nat.card (NarrowClassGroupAt K S)) :=
  hodd.of_dvd_nat <| by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      (NarrowClassGroup.toNarrowClassGroupAt_surjective K S)).toEquiv]
    exact Subgroup.card_quotient_dvd_card (NarrowClassGroup.toNarrowClassGroupAt K S).ker

variable (K S) in
/-- If `K` has class number one (`Subsingleton (ClassGroup (𝓞 K))`) and its units `(𝓞 K)ˣ`
realize every sign pattern at the real places in `S`, then `Cl_S(K)` is trivial. -/
theorem subsingleton_narrowClassGroupAt_of_unit_signs
    (hclass : Subsingleton (ClassGroup (𝓞 K)))
    (hsigns : ∀ σ : InfinitePlace K → Bool, ∃ u : (𝓞 K)ˣ,
      ∀ v ∈ S, ∀ hv : v.IsReal, (0 < v.embedding_of_isReal hv (algebraMap (𝓞 K) K u)) ↔
        σ v = true) :
    Subsingleton (NarrowClassGroupAt K S) := by
  classical
  suffices htriv : ∀ c : NarrowClassGroupAt K S, c = 1 from ⟨fun a b ↦ by rw [htriv a, htriv b]⟩
  intro c
  obtain ⟨I, rfl⟩ := NarrowClassGroupAt.mk_surjective K S c
  obtain ⟨x, hx⟩ := ClassGroup.mk_eq_one_iff_exists.mp (Subsingleton.elim (ClassGroup.mk K I) 1)
  let σ : InfinitePlace K → Bool := fun v ↦
    if hv : v.IsReal then decide (0 < v.embedding_of_isReal hv (x : K)) else true
  obtain ⟨u, hu⟩ := hsigns σ
  let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  refine NarrowClassGroupAt.mk_eq_one_iff.mpr
    (mem_narrowPrincipalSubgroupAt_iff.mpr ⟨uK * x, ?_, ?_⟩)
  · intro v hv hreal
    have hsign := hu v hv hreal
    simp only [σ, hreal, ↓reduceDIte, decide_eq_true_eq] at hsign
    change 0 < v.embedding_of_isReal hreal ((algebraMap (𝓞 K) K u) * (x : K)); rw [map_mul]
    by_cases hxpos : 0 < v.embedding_of_isReal hreal (x : K)
    · exact mul_pos (hsign.mpr hxpos) hxpos
    · exact mul_pos_of_neg_of_neg
        (lt_of_le_of_ne (not_lt.mp fun h ↦ hxpos (hsign.mp h))
          ((_root_.map_ne_zero _).mpr uK.ne_zero))
        (lt_of_le_of_ne (not_lt.mp hxpos) ((_root_.map_ne_zero _).mpr x.ne_zero))
  · rw [map_mul, hx, show toPrincipalIdeal (𝓞 K) K uK = 1 from Units.ext <| by
      ext y; simp only [Units.val_one, coe_toPrincipalIdeal, FractionalIdeal.mem_spanSingleton,
        FractionalIdeal.mem_one_iff]
      refine ⟨fun ⟨r, hr⟩ ↦ ⟨r * u, hr ▸ by rw [map_mul, Algebra.smul_def]; rfl⟩,
        fun ⟨r, hr⟩ ↦ ⟨r * ↑u⁻¹, hr ▸ ?_⟩⟩
      change algebraMap (𝓞 K) K (r * ↑u⁻¹) * algebraMap (𝓞 K) K u = algebraMap (𝓞 K) K r
      rw [map_mul, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one], one_mul]

end NarrowClassGroupAt
end NumberField

/-! ### 8. Domain-authentic `[Nontrivial]` witnesses -/

namespace QuaternionAlgebra

/-- Positive and negative witnesses for `normOneSubgroup` on `ℍ[ℚ, -1, -1]`: the unit `i` has
reduced norm `1`, while `2` has reduced norm `4 ≠ 1`. -/
theorem exists_mem_and_not_mem_normOneSubgroup_rat :
    (∃ u : ℍ[ℚ,(-1 : ℚ),(-1 : ℚ)]ˣ, u ≠ 1 ∧ u ∈ normOneSubgroup (-1 : ℚ) 0 (-1)) ∧
    (∃ v : ℍ[ℚ,(-1 : ℚ),(-1 : ℚ)]ˣ, v ∉ normOneSubgroup (-1 : ℚ) 0 (-1)) := by
  let iU : ℍ[ℚ,(-1 : ℚ),(-1 : ℚ)]ˣ :=
    ⟨⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, by ext <;> norm_num, by ext <;> norm_num⟩
  let twoU : ℍ[ℚ,(-1 : ℚ),(-1 : ℚ)]ˣ :=
    ⟨⟨2, 0, 0, 0⟩, ⟨1 / 2, 0, 0, 0⟩, by ext <;> norm_num, by ext <;> norm_num⟩
  refine ⟨⟨iU, fun h ↦ by simpa [iU] using congrArg (fun u : _ˣ ↦ (u : ℍ[ℚ,-1,-1]).re) h,
    by simp [mem_normOneSubgroup_iff, normForm_apply, iU]⟩,
    ⟨twoU, by simp [mem_normOneSubgroup_iff, normForm_apply, twoU]; norm_num⟩⟩

/-- Positive and negative witnesses for `CommGroup.closure_squares_eq_top_of_odd_card`: squares
generate `Multiplicative (ZMod 3)` (order `3`, odd), whereas they fail to generate
`Multiplicative (ZMod 2)` (order `2`, even). -/
theorem witness_closure_squares_odd_vs_even :
    Subgroup.closure {x : Multiplicative (ZMod 3) | ∃ y, y ^ 2 = x} = ⊤ ∧
    Subgroup.closure {x : Multiplicative (ZMod 2) | ∃ y, y ^ 2 = x} ≠ ⊤ := by
  refine ⟨CommGroup.closure_squares_eq_top_of_odd_card (by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd]; decide), fun h ↦ ?_⟩
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) ∈
      Subgroup.closure {x : Multiplicative (ZMod 2) | ∃ y, y ^ 2 = x} := by rw [h]; trivial
  have hle : Subgroup.closure {x : Multiplicative (ZMod 2) | ∃ y, y ^ 2 = x} ≤ ⊥ := by
    rw [Subgroup.closure_le]; rintro x ⟨y, rfl⟩
    exact Multiplicative.toAdd.injective (by
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [sq, ← two_mul, h2])
  exact one_ne_zero (α := ZMod 2)
    (by simpa using congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp (hle h1)))

end QuaternionAlgebra
