module

public import PaperLib.Combinatorics.Additive.BehrendSphere.AbelianTorsion
public import PaperLib.Combinatorics.Additive.BehrendSphere.CosetPigeonhole
public import PaperLib.Combinatorics.Additive.BehrendSphere.ResidueRoth
public import PaperLib.Combinatorics.Additive.BehrendSphere.MultiModulus
public import PaperLib.Combinatorics.Additive.BehrendSphereSet

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative 3-AP Bounds in Finite Abelian Groups via Multi-Modulus Sphere Lifting

This second headline textbook synthesis module unifies the group-theoretic progression-free theory
of Behrend spheres, Freiman half-modulus cyclic transfer, Varnavides coset/progression averaging,
and `2`-torsion invariant-factor structure across finite abelian groups (F. A. Behrend 1946,
*Proc. Nat. Acad. Sci. U.S.A.* **32**, 331–332, P. Varnavides 1959, *J. London Math. Soc.* **34**,
358–360, R. Meshulam 1995, *J. Combin. Theory Ser. A* **71**, 168–170, T. Tao & V. H. Vu 2006,
*Additive Combinatorics*, Cambridge University Press, §10.2):

1. `Additive.ResidueRoth`: universal `(M + 1) / 2` half-modulus Freiman `2`-isomorphism into
   `ZMod M`, non-split cyclic extension supermultiplicativity on `ZMod (m₁ * m₂)`, and exact small
   moduli `M = 1..9`,
2. `Additive.MultiModulus`: multi-modulus product supermultiplicativity, joint Euclidean torus
   spheres `torusSphereZMod`, Cauchy–Schwarz `√r` aggregation, and `𝔽₃³` cap-set strict
   supermultiplicativity (`9 > 2³ = 8`),
3. `Additive.CosetPigeonhole`: subgroup Lagrange index bounds, double-counting `cosetSlice`, and
   Varnavides progression-averaging upper bounds via `apSlice`,
4. `Additive.AbelianTorsion`: exact `2`-torsion obstruction `r₃(G) ≤ |2G| = |G| / |G[2]|`, odd-order
   automorphism equivalence, and divisibility-ordered cyclic invariant-factor Behrend bounds,
5. `Additive.BehrendSphereSet`: Behrend's sharp exponent `behrendExponent = 2 * √(2 * log 2)` and
   interval density `rothDensity`.

## Main declarations

* `Additive.GroupProgressionBound.groupEffectiveDensity`: `2`-torsion-normalized Roth density
  `groupRothNumber G / |2G| ∈ (0, 1]`, reconciling elementary `2`-group collapse (`|2G| = 1`,
  `groupEffectiveDensity = 1`) with odd-order identity
  (`groupEffectiveDensity = groupRothDensity`).
* `Additive.GroupProgressionBound.equivSphereLift`: explicit constructive finite-subset lift of
  `MultiModulus.torusSphereZMod` along an invariant-factor isomorphism
  `G ≃+ ∀ i : Fin r, ZMod (d i)`, yielding `exists_joint_sphere_in_finite_abelian_group` without
  factorwise product loss.
* `Additive.GroupProgressionBound.cyclicGroupDensity`,
  `Additive.GroupProgressionBound.eventually_sharp_cyclicRothNumber_lower_bound`,
  `Additive.GroupProgressionBound.eventually_sharp_cyclicGroupDensity_lower_bound`: sharp-constant
  `2 * √(2 * log 2) + ε` asymptotic Behrend theorem on cyclic groups `ZMod M` (even and odd `M`).
* `Additive.GroupProgressionBound.finite_abelian_group_roth_sandwich` and
  `Additive.GroupProgressionBound.odd_order_abelian_group_master`: two-sided quantitative Roth
  sandwich and odd-order equivalence theorems for arbitrary finite abelian groups.
* `Additive.GroupProgressionBound.extension_and_product_supermultiplicativity`,
  `Additive.GroupProgressionBound.cyclicRothNumber_benchmarks_one_to_nine`, and
  `Additive.GroupProgressionBound.group_progression_sharpness`: non-split/direct-product
  supermultiplicativity, concrete cyclic/abelian evaluations, and four-way group sharpness.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive.GroupProgressionBound

/-! ### 1. `2`-Torsion-Normalized Effective Density in Finite Abelian Groups -/

/-- The `2`-torsion-normalized Roth density `groupRothNumber G / |2G|` of a finite additive
commutative group `G`, measuring the fraction of the doubling image `doublingImageSubgroup G`
realizable by a 3-AP-free subset. -/
noncomputable def groupEffectiveDensity (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] : ℝ :=
  (CosetPigeonhole.groupRothNumber G : ℝ) /
    (Nat.card (AbelianTorsion.doublingImageSubgroup G) : ℝ)

/-- Definitional unfolding of `groupEffectiveDensity`. -/
theorem groupEffectiveDensity_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    groupEffectiveDensity G =
      (CosetPigeonhole.groupRothNumber G : ℝ) /
        (Nat.card (AbelianTorsion.doublingImageSubgroup G) : ℝ) := rfl

/-- On any subsingleton finite abelian group, `groupEffectiveDensity G = 1`. -/
@[simp]
theorem groupEffectiveDensity_subsingleton (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Subsingleton G] : groupEffectiveDensity G = 1 := by
  have hcard : Fintype.card G = 1 := Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ Subsingleton.elim x 0⟩
  have hodd : Odd (Fintype.card G) := by
    rw [hcard]
    exact odd_one
  rw [groupEffectiveDensity_def, CosetPigeonhole.groupRothNumber_subsingleton G,
    AbelianTorsion.natCard_doublingImageSubgroup_eq_card_of_odd_card hodd, hcard]
  norm_num

/-- Isomorphism invariance of `groupEffectiveDensity` along `G ≃+ H`. -/
theorem groupEffectiveDensity_congr {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) :
    groupEffectiveDensity G = groupEffectiveDensity H := by
  rw [groupEffectiveDensity_def, groupEffectiveDensity_def,
    CosetPigeonhole.groupRothNumber_congr e,
    AbelianTorsion.natCard_doublingImageSubgroup_congr e]

/-- `groupEffectiveDensity G` is strictly positive and bounded above by `1` on every finite
abelian group `G`. -/
theorem groupEffectiveDensity_bounds (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    0 < groupEffectiveDensity G ∧ groupEffectiveDensity G ≤ 1 := by
  have hpos_num : 0 < CosetPigeonhole.groupRothNumber G := CosetPigeonhole.groupRothNumber_pos G
  have hpos_den : 0 < Nat.card (AbelianTorsion.doublingImageSubgroup G) :=
    AbelianTorsion.natCard_doublingImageSubgroup_pos G
  refine ⟨?_, ?_⟩
  · rw [groupEffectiveDensity_def]
    positivity
  · rw [groupEffectiveDensity_def, div_le_one (by positivity)]
    have hle : CosetPigeonhole.groupRothNumber G ≤
        Nat.card (AbelianTorsion.doublingImageSubgroup G) := by
      rw [CosetPigeonhole.groupRothNumber_def]
      exact AbelianTorsion.addRothNumber_univ_le_natCard_doublingImage G
    exact_mod_cast hle

/-- Exact relation `groupEffectiveDensity G = groupRothDensity G * |G[2]|` connecting ambient
density `groupRothDensity G` to `2`-torsion cardinality `|G[2]|`. -/
theorem groupEffectiveDensity_eq_mul_twoTorsion (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    groupEffectiveDensity G =
      CosetPigeonhole.groupRothDensity G *
        (Nat.card (AbelianTorsion.twoTorsionSubgroup G) : ℝ) := by
  have hcard := AbelianTorsion.card_eq_natCard_twoTorsion_mul_doublingImage G
  have hpos_tor : (0 : ℝ) < (Nat.card (AbelianTorsion.twoTorsionSubgroup G) : ℝ) := by
    exact_mod_cast AbelianTorsion.natCard_twoTorsionSubgroup_pos G
  have hpos_img : (0 : ℝ) < (Nat.card (AbelianTorsion.doublingImageSubgroup G) : ℝ) := by
    exact_mod_cast AbelianTorsion.natCard_doublingImageSubgroup_pos G
  rw [groupEffectiveDensity_def, CosetPigeonhole.groupRothDensity_def, hcard]
  push_cast
  field_simp [hpos_tor.ne', hpos_img.ne']

/-- On any odd-order finite abelian group, `groupEffectiveDensity G = groupRothDensity G`. -/
theorem groupEffectiveDensity_eq_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hodd : Odd (Fintype.card G)) :
    groupEffectiveDensity G = CosetPigeonhole.groupRothDensity G := by
  rw [groupEffectiveDensity_eq_mul_twoTorsion G,
    AbelianTorsion.natCard_twoTorsionSubgroup_eq_one_of_odd_card hodd]
  simp

/-- On every elementary `2`-group `Fin r → ZMod 2`, `groupEffectiveDensity = 1` (saturating the
universal `|2G| = 1` ceiling), whereas `groupRothDensity = 1 / 2 ^ r`. -/
theorem groupEffectiveDensity_pi_zmod_two (r : ℕ) :
    groupEffectiveDensity (Fin r → ZMod 2) = 1 ∧
      CosetPigeonhole.groupRothDensity (Fin r → ZMod 2) = 1 / (2 : ℝ) ^ r := by
  refine ⟨?_, ?_⟩
  · rw [groupEffectiveDensity_def, CosetPigeonhole.groupRothNumber_def,
      AbelianTorsion.addRothNumber_univ_pi_zmod_two r,
      AbelianTorsion.natCard_doublingImage_pi_zmod_two r]
    norm_num
  · rw [CosetPigeonhole.groupRothDensity_def, CosetPigeonhole.groupRothNumber_def,
      AbelianTorsion.addRothNumber_univ_pi_zmod_two r]
    have hcard : Fintype.card (Fin r → ZMod 2) = 2 ^ r := by simp
    rw [hcard]
    push_cast
    rfl

/-- Concrete `groupEffectiveDensity` evaluations on `ZMod 2`, `ZMod 3`, `ZMod 4`, and `ZMod 9`
(`ZMod 4` achieves `groupEffectiveDensity = 1` with nontrivial `2`-torsion!). -/
theorem groupEffectiveDensity_small_zmod :
    groupEffectiveDensity (ZMod 2) = 1 ∧
    groupEffectiveDensity (ZMod 3) = 2 / 3 ∧
    groupEffectiveDensity (ZMod 4) = 1 ∧
    groupEffectiveDensity (ZMod 9) = 4 / 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [groupEffectiveDensity_def, CosetPigeonhole.groupRothNumber_def,
      AbelianTorsion.addRothNumber_univ_zmod_two,
      AbelianTorsion.natCard_doublingImageSubgroup_zmod (by decide)]
    norm_num
  · rw [groupEffectiveDensity_def, CosetPigeonhole.groupRothNumber_zmod_three,
      AbelianTorsion.natCard_doublingImage_zmod_three]
    norm_num
  · rw [groupEffectiveDensity_def, CosetPigeonhole.groupRothNumber_def,
      AbelianTorsion.addRothNumber_univ_zmod_four,
      AbelianTorsion.natCard_doublingImage_zmod_four]
    norm_num
  · have hodd9 : Odd (Fintype.card (ZMod 9)) := by
      rw [ZMod.card 9]
      decide
    rw [groupEffectiveDensity_eq_of_odd_card hodd9, CosetPigeonhole.groupRothDensity_zmod_nine]

/-! ### 2. Constructive Joint Euclidean Sphere Lifting into Arbitrary Finite Abelian Groups -/

/-- Constructive finite subset of `G` obtained by pulling back the joint Euclidean torus sphere
`MultiModulus.torusSphereZMod m R` along an additive isomorphism `e : G ≃+ ∀ i : Fin r, ZMod (m i)`.
Unlike factorwise Cartesian products of cyclic spheres, this places a single `r`-dimensional
Euclidean sphere directly inside the half-modulus box of `G`. -/
def equivSphereLift {G : Type*} [AddCommGroup G] {r : ℕ} {m : Fin r → ℕ}
    (e : G ≃+ ∀ i : Fin r, ZMod (m i)) (R : ℕ) : Finset G :=
  (MultiModulus.torusSphereZMod m R).map e.symm.toEmbedding

/-- Definitional unfolding of `equivSphereLift`. -/
theorem equivSphereLift_def {G : Type*} [AddCommGroup G] {r : ℕ} {m : Fin r → ℕ}
    (e : G ≃+ ∀ i : Fin r, ZMod (m i)) (R : ℕ) :
    equivSphereLift e R = (MultiModulus.torusSphereZMod m R).map e.symm.toEmbedding := rfl

/-- Membership characterization for `equivSphereLift`: `g ∈ equivSphereLift e R` iff
`e g ∈ MultiModulus.torusSphereZMod m R`. -/
theorem mem_equivSphereLift {G : Type*} [AddCommGroup G] {r : ℕ} {m : Fin r → ℕ}
    (e : G ≃+ ∀ i : Fin r, ZMod (m i)) {R : ℕ} {g : G} :
    g ∈ equivSphereLift e R ↔ e g ∈ MultiModulus.torusSphereZMod m R := by
  rw [equivSphereLift_def, mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e (e.symm y) ∈ MultiModulus.torusSphereZMod m R
    rwa [e.apply_symm_apply]
  · intro hg
    exact ⟨e g, hg, e.symm_apply_apply g⟩

/-- `#(equivSphereLift e R)` equals `#(MultiModulus.torusSphere m R)`. -/
@[simp]
theorem card_equivSphereLift {G : Type*} [AddCommGroup G] {r : ℕ} {m : Fin r → ℕ}
    (e : G ≃+ ∀ i : Fin r, ZMod (m i)) (R : ℕ) :
    #(equivSphereLift e R) = #(MultiModulus.torusSphere m R) := by
  rw [equivSphereLift_def, card_map, MultiModulus.card_torusSphereZMod]

/-- Every `equivSphereLift e R` is three-AP-free in `G`. -/
theorem threeAPFree_equivSphereLift {G : Type*} [AddCommGroup G] {r : ℕ}
    {m : Fin r → ℕ} (e : G ≃+ ∀ i : Fin r, ZMod (m i)) (R : ℕ) :
    ThreeAPFree (equivSphereLift e R : Set G) := by
  have htor := MultiModulus.threeAPFree_torusSphereZMod m R
  intro x hx y hy z hz hxyz
  rw [mem_coe, mem_equivSphereLift] at hx hy hz
  have heq : e x + e z = e y + e y := by
    rw [← map_add, hxyz, map_add]
  exact e.injective (htor (mem_coe.mpr hx) (mem_coe.mpr hy) (mem_coe.mpr hz) heq)

/-- Every `equivSphereLift e R` on a finite abelian group `G` bounds `groupRothNumber G` from
below. -/
theorem card_equivSphereLift_le_groupRothNumber {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {r : ℕ} {m : Fin r → ℕ} (e : G ≃+ ∀ i : Fin r, ZMod (m i)) (R : ℕ) :
    #(equivSphereLift e R) ≤ CosetPigeonhole.groupRothNumber G :=
  CosetPigeonhole.card_le_groupRothNumber_of_threeAPFree (threeAPFree_equivSphereLift e R)

/-- **Joint Euclidean Sphere Theorem for Arbitrary Finite Abelian Groups**: every finite abelian
group `G` admits canonical divisibility-ordered invariant factors `1 < d_0 ∣ ⋯ ∣ d_{r-1}`, an
isomorphism `e : G ≃+ ∀ i : Fin r, ZMod (d i)`, and a single radius `R` whose lifted Euclidean
sphere `equivSphereLift e R ⊆ G` is 3-AP-free of cardinality at least
`(∏ i, ⌊(d_i + 1) / 2⌋) / (1 + ∑ i, (⌊(d_i + 1) / 2⌋ - 1)^2)` (avoiding factorwise base-packing
loss). -/
theorem exists_joint_sphere_in_finite_abelian_group (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    ∃ (r : ℕ) (d : Fin r → ℕ),
      (∀ i, 1 < d i) ∧
      (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      ∃ (e : G ≃+ ∀ i : Fin r, ZMod (d i)) (R : ℕ),
        R ≤ ∑ i : Fin r, ((d i + 1) / 2 - 1) ^ 2 ∧
        ThreeAPFree (equivSphereLift e R : Set G) ∧
        (∏ i : Fin r, (((d i + 1) / 2 : ℕ) : ℝ)) /
            ((∑ i : Fin r, ((((d i + 1) / 2 : ℕ) : ℝ) - 1) ^ 2) + 1) ≤
          (#(equivSphereLift e R) : ℝ) ∧
        #(equivSphereLift e R) ≤ CosetPigeonhole.groupRothNumber G := by
  obtain ⟨r, d, hd, hdvd, ⟨e⟩⟩ := AbelianTorsion.exists_invariantFactor_piZMod G
  have hne : ∀ i : Fin r, NeZero (d i) :=
    fun i ↦ ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hd i))⟩
  obtain ⟨R, hR_le, hR_card, _⟩ := @MultiModulus.exists_torusSphereZMod_card_ge r d hne
  refine ⟨r, d, hd, hdvd, e, R, hR_le, threeAPFree_equivSphereLift e R, ?_,
    card_equivSphereLift_le_groupRothNumber e R⟩
  rwa [card_equivSphereLift, ← MultiModulus.card_torusSphereZMod]

/-! ### 3. Cyclic Density Bridge and Sharp-Constant Cyclic Behrend Asymptotics -/

/-- The maximal 3-AP-free density `cyclicRothNumber M / M` on `ZMod M`. -/
noncomputable def cyclicGroupDensity (M : ℕ) [NeZero M] : ℝ :=
  (ResidueRoth.cyclicRothNumber M : ℝ) / (M : ℝ)

/-- Definitional unfolding of `cyclicGroupDensity`. -/
theorem cyclicGroupDensity_def (M : ℕ) [NeZero M] :
    cyclicGroupDensity M = (ResidueRoth.cyclicRothNumber M : ℝ) / (M : ℝ) := rfl

/-- `ResidueRoth.cyclicRothNumber M` equals `CosetPigeonhole.groupRothNumber (ZMod M)`. -/
theorem cyclicRothNumber_eq_groupRothNumber (M : ℕ) [NeZero M] :
    ResidueRoth.cyclicRothNumber M = CosetPigeonhole.groupRothNumber (ZMod M) := rfl

/-- `cyclicGroupDensity M` coincides with `CosetPigeonhole.groupRothDensity (ZMod M)`. -/
theorem cyclicGroupDensity_eq_groupRothDensity (M : ℕ) [NeZero M] :
    cyclicGroupDensity M = CosetPigeonhole.groupRothDensity (ZMod M) := by
  rw [cyclicGroupDensity_def, CosetPigeonhole.groupRothDensity_def,
    cyclicRothNumber_eq_groupRothNumber, ZMod.card]

/-- Window-averaging monotonicity: `cyclicGroupDensity M ≤ BehrendSphereSet.rothDensity L` for
every `1 ≤ L ≤ M`. -/
theorem cyclicGroupDensity_le_rothDensity (M : ℕ) [NeZero M] {L : ℕ} (hL1 : 1 ≤ L)
    (hLM : L ≤ M) :
    cyclicGroupDensity M ≤ BehrendSphereSet.rothDensity L := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hmul := ResidueRoth.mul_cyclicRothNumber_le_mul_rothNumberNat M hLM
  have hmul_real :
      (L : ℝ) * (ResidueRoth.cyclicRothNumber M : ℝ) ≤
        (M : ℝ) * (rothNumberNat L : ℝ) := by exact_mod_cast hmul
  rw [cyclicGroupDensity_def, BehrendSphereSet.rothDensity_def, div_le_div_iff₀ hM_pos hL_pos]
  linarith

/-- For every element `d : G` and length `1 ≤ L ≤ addOrderOf d`, Varnavides progression-averaging
gives `groupRothDensity G ≤ BehrendSphereSet.rothDensity L`. -/
theorem groupRothDensity_le_rothDensity_of_le_addOrderOf {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {d : G} {L : ℕ} (h1 : 1 ≤ L) (hL : L ≤ addOrderOf d) :
    CosetPigeonhole.groupRothDensity G ≤ BehrendSphereSet.rothDensity L := by
  rw [BehrendSphereSet.rothDensity_def]
  exact CosetPigeonhole.groupRothDensity_le_of_le_addOrderOf h1 hL

/-- **Sharp-Constant Cyclic Behrend Theorem**: combining Tao–Vu Theorem 10.6
(`SharpExponent.eventually_behrend_sharp_lower_bound`) with the universal half-modulus Freiman
`2`-isomorphism (`ResidueRoth.rothNumberNat_half_le_cyclicRothNumber`) upgrades the cyclic
Behrend exponent from `4` to the sharp constant `behrendExponent = 2 * √(2 * log 2)` across *all*
large moduli `M` (both even and odd). -/
theorem eventually_sharp_cyclicRothNumber_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ [NeZero M],
      (M : ℝ) * Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log M)) ≤
        (ResidueRoth.cyclicRothNumber M : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := SharpExponent.eventually_behrend_sharp_lower_bound (half_pos hε)
  let K : ℕ := ⌈Real.exp ((2 * Real.log 2 / ε) ^ 2)⌉₊
  let M₀ : ℕ := max (max (2 * N₁ + 2) 4) K
  refine ⟨M₀, le_trans (by norm_num) (le_trans (le_max_right _ 4) (le_max_left _ K)), ?_⟩
  intro M hM _
  have hM_4 : 4 ≤ M := le_trans (le_max_right _ 4) (le_trans (le_max_left _ K) hM)
  have hM_N₁ : 2 * N₁ + 2 ≤ M := le_trans (le_max_left _ 4) (le_trans (le_max_left _ K) hM)
  have hM_K : K ≤ M := le_trans (le_max_right _ K) hM
  let H : ℕ := (M + 1) / 2
  have hH_ge_N₁ : N₁ ≤ H := by omega
  have hH_pos : 2 ≤ H := by omega
  have hroth_H := (hN₁ H hH_ge_N₁).1
  have hhalf_le : (rothNumberNat H : ℝ) ≤ (ResidueRoth.cyclicRothNumber M : ℝ) := by
    exact_mod_cast ResidueRoth.rothNumberNat_half_le_cyclicRothNumber M
  have hM_le_2H : (M : ℝ) ≤ 2 * (H : ℝ) := by
    have hnat : M ≤ 2 * H := by omega
    exact_mod_cast hnat
  have hH_le_M : (H : ℝ) ≤ (M : ℝ) := by
    have hnat : H ≤ M := by omega
    exact_mod_cast hnat
  have hsqrt_le : Real.sqrt (Real.log (H : ℝ)) ≤ Real.sqrt (Real.log (M : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) hH_le_M)
  have hexp_H_ge :
      Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ))) ≤
        Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (H : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hpos_c : 0 ≤ SharpExponent.behrendExponent + ε / 2 :=
      le_of_lt (add_pos SharpExponent.behrendExponent_pos (half_pos hε))
    nlinarith
  have hlogM_ge : (2 * Real.log 2 / ε) ^ 2 ≤ Real.log (M : ℝ) := by
    have hK_real : Real.exp ((2 * Real.log 2 / ε) ^ 2) ≤ (M : ℝ) := by
      calc Real.exp ((2 * Real.log 2 / ε) ^ 2) ≤ (K : ℝ) := Nat.le_ceil _
        _ ≤ (M : ℝ) := by exact_mod_cast hM_K
    have hlog_exp := Real.log_le_log (Real.exp_pos _) hK_real
    rwa [Real.log_exp] at hlog_exp
  have hsqrt_ge : 2 * Real.log 2 / ε ≤ Real.sqrt (Real.log (M : ℝ)) := by
    have hnonneg : 0 ≤ 2 * Real.log 2 / ε := by
      have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      positivity
    calc 2 * Real.log 2 / ε = Real.sqrt ((2 * Real.log 2 / ε) ^ 2) :=
          (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_le_sqrt hlogM_ge
  have heps_sqrt : Real.log 2 ≤ (ε / 2) * Real.sqrt (Real.log (M : ℝ)) := by
    have hmul := (div_le_iff₀ hε).mp hsqrt_ge
    linarith
  have h2_le : (2 : ℝ) ≤ Real.exp ((ε / 2) * Real.sqrt (Real.log (M : ℝ))) := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((ε / 2) * Real.sqrt (Real.log (M : ℝ))) := Real.exp_le_exp.mpr heps_sqrt
  have hexp_absorb :
      Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log (M : ℝ))) ≤
        (1 / 2 : ℝ) *
          Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ))) := by
    have hsplit :
        -(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ)) =
          -(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log (M : ℝ)) +
            (ε / 2) * Real.sqrt (Real.log (M : ℝ)) := by ring
    rw [hsplit, Real.exp_add]
    have hexp_pos :
        0 < Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log (M : ℝ))) :=
      Real.exp_pos _
    nlinarith
  calc (M : ℝ) * Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log (M : ℝ)))
      ≤ (M : ℝ) * ((1 / 2 : ℝ) *
          Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp_absorb (by positivity)
    _ = ((M : ℝ) / 2) *
          Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (M : ℝ))) := by
        ring
    _ ≤ (H : ℝ) *
          Real.exp (-(SharpExponent.behrendExponent + ε / 2) * Real.sqrt (Real.log (H : ℝ))) :=
        mul_le_mul (by linarith) hexp_H_ge (le_of_lt (Real.exp_pos _)) (by positivity)
    _ ≤ (rothNumberNat H : ℝ) := hroth_H
    _ ≤ (ResidueRoth.cyclicRothNumber M : ℝ) := hhalf_le

/-- **Sharp-Constant Cyclic Density Theorem**: for every `ε > 0`, eventually for all `M`,
`exp (-(behrendExponent + ε) * √(log M)) ≤ cyclicGroupDensity M = groupRothDensity (ZMod M)`. -/
theorem eventually_sharp_cyclicGroupDensity_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ [NeZero M],
      Real.exp (-(SharpExponent.behrendExponent + ε) * Real.sqrt (Real.log M)) ≤
        cyclicGroupDensity M := by
  obtain ⟨M₀, hM₀, hbound⟩ := eventually_sharp_cyclicRothNumber_lower_bound hε
  refine ⟨M₀, hM₀, fun M hM _ ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have h2 : 2 ≤ M := hM₀.trans hM
    positivity
  rw [cyclicGroupDensity_def, le_div_iff₀ hM_pos, mul_comm]
  exact hbound M hM

/-! ### 4. Two-Sided Quantitative Roth Sandwich for Finite Abelian Groups -/

/-- **Two-Sided Quantitative Roth Sandwich for Arbitrary Finite Abelian Groups**:
for every finite additive commutative group `G`:
1. (*Exact `2`-torsion ceiling*): `groupRothNumber G ≤ |2G|` and
   `groupRothNumber G * |G[2]| ≤ |G|`,
2. (*Subgroup & Varnavides element-order upper bounds*): `groupRothDensity G ≤ groupRothDensity H`
   for every subgroup `H ≤ G`, and `groupRothDensity G ≤ rothDensity L` for every `d ∈ G` and
   `1 ≤ L ≤ addOrderOf d`,
3. (*Invariant-factor Cauchy–Schwarz Behrend lower bound*): `G` decomposes into divisibility-ordered
   cyclic invariant factors `1 < d_0 ∣ ⋯ ∣ d_{r-1}` with
   `(2 / 3)^r * |2G| * exp (-4 * √r * √(log |2G|)) ≤ groupRothNumber G`. -/
theorem finite_abelian_group_roth_sandwich (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    CosetPigeonhole.groupRothNumber G ≤ Nat.card (AbelianTorsion.doublingImageSubgroup G) ∧
    CosetPigeonhole.groupRothNumber G * Nat.card (AbelianTorsion.twoTorsionSubgroup G) ≤
      Fintype.card G ∧
    (∀ (H : AddSubgroup G) [DecidablePred (· ∈ H)],
      CosetPigeonhole.groupRothDensity G ≤ CosetPigeonhole.groupRothDensity H) ∧
    (∀ (d : G) (L : ℕ), 1 ≤ L → L ≤ addOrderOf d →
      CosetPigeonhole.groupRothDensity G ≤ BehrendSphereSet.rothDensity L) ∧
    ∃ (r : ℕ) (d : Fin r → ℕ),
      (∀ i, 1 < d i) ∧
      (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      Nonempty (G ≃+ ∀ i : Fin r, ZMod (d i)) ∧
      ((2 / 3 : ℝ) ^ r) * (Nat.card (AbelianTorsion.doublingImageSubgroup G) : ℝ) *
          Real.exp (-4 * Real.sqrt (r : ℝ) *
            Real.sqrt (Real.log (Nat.card (AbelianTorsion.doublingImageSubgroup G) : ℝ))) ≤
        (CosetPigeonhole.groupRothNumber G : ℝ) := by
  refine ⟨?_, ?_, fun H _ ↦ CosetPigeonhole.groupRothDensity_le_of_addSubgroup H,
    fun d L h1 hL ↦ groupRothDensity_le_rothDensity_of_le_addOrderOf h1 hL, ?_⟩
  · rw [CosetPigeonhole.groupRothNumber_def]
    exact AbelianTorsion.addRothNumber_univ_le_natCard_doublingImage G
  · obtain ⟨A, hA_card, hA_free⟩ := CosetPigeonhole.exists_threeAPFree_card_eq_groupRothNumber G
    rw [← hA_card]
    exact AbelianTorsion.card_mul_natCard_twoTorsion_le_card_of_threeAPFree hA_free
  · rw [CosetPigeonhole.groupRothNumber_def]
    exact AbelianTorsion.exists_invariantFactor_general_behrend_lower_bound G

/-- **Master Theorem for Odd-Order Finite Abelian Groups**: when `Odd (Fintype.card G)`, the
doubling map `x ↦ 2x` is an automorphism (`|G[2]| = 1`, `|2G| = |G|`), `groupEffectiveDensity G`
coincides with `groupRothDensity G`, `ThreeAPFree` is equivalent to avoiding pairwise-distinct
3-APs, and the full-cardinality Behrend bound
`(2 / 3)^r * |G| * exp (-4 * √r * √(log |G|)) ≤ groupRothNumber G` holds. -/
theorem odd_order_abelian_group_master {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) :
    Nat.card (AbelianTorsion.twoTorsionSubgroup G) = 1 ∧
    Nat.card (AbelianTorsion.doublingImageSubgroup G) = Fintype.card G ∧
    groupEffectiveDensity G = CosetPigeonhole.groupRothDensity G ∧
    (∀ A : Set G,
      ThreeAPFree A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → ¬ (x ≠ y ∧ y ≠ z ∧ x ≠ z)) ∧
    ∃ (r : ℕ) (d : Fin r → ℕ),
      (∀ i, 1 < d i) ∧
      (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      Nonempty (G ≃+ ∀ i : Fin r, ZMod (d i)) ∧
      ((2 / 3 : ℝ) ^ r) * (Fintype.card G : ℝ) *
          Real.exp (-4 * Real.sqrt (r : ℝ) * Real.sqrt (Real.log (Fintype.card G : ℝ))) ≤
        (CosetPigeonhole.groupRothNumber G : ℝ) := by
  refine ⟨AbelianTorsion.natCard_twoTorsionSubgroup_eq_one_of_odd_card hodd,
    AbelianTorsion.natCard_doublingImageSubgroup_eq_card_of_odd_card hodd,
    groupEffectiveDensity_eq_of_odd_card hodd,
    fun A ↦ AbelianTorsion.threeAPFree_iff_no_distinct_of_odd_card hodd, ?_⟩
  rw [CosetPigeonhole.groupRothNumber_def]
  exact AbelianTorsion.exists_invariantFactor_odd_behrend_lower_bound G hodd

/-! ### 5. Extension & Product Supermultiplicativity, Benchmarks, and Sharpness Synthesis -/

/-- **Unified Extension & Direct-Product Supermultiplicativity**:
1. (*Non-split cyclic extension*): `rothNumberNat ((m₁ + 1) / 2) * cyclicRothNumber m₂ ≤
   cyclicRothNumber (m₁ * m₂)` without coprimality (yielding `2^k ≤ cyclicRothNumber (3^k)`),
2. (*Binary & indexed direct products*): `groupRothNumber G₁ * groupRothNumber G₂ ≤
   groupRothNumber (G₁ × G₂)` and
   `∏ i, groupRothNumber (ZMod (m i)) ≤ groupRothNumber (MultiTorus m)`,
3. (*Strict cap-set supermultiplicativity on `𝔽₃³`*):
   `2^3 = 8 < 9 ≤ groupRothNumber (Fin 3 → ZMod 3)`. -/
theorem extension_and_product_supermultiplicativity
    {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    rothNumberNat ((m₁ + 1) / 2) * ResidueRoth.cyclicRothNumber m₂ ≤
      ResidueRoth.cyclicRothNumber (m₁ * m₂) ∧
    (∀ k : ℕ, 2 ^ k ≤ ResidueRoth.cyclicRothNumber (3 ^ k)) ∧
    CosetPigeonhole.groupRothNumber G₁ * CosetPigeonhole.groupRothNumber G₂ ≤
      CosetPigeonhole.groupRothNumber (G₁ × G₂) ∧
    8 < CosetPigeonhole.groupRothNumber (Fin 3 → ZMod 3) ∧
    9 ≤ CosetPigeonhole.groupRothNumber (Fin 3 → ZMod 3) := by
  have hcap : 9 ≤ CosetPigeonhole.groupRothNumber (Fin 3 → ZMod 3) := by
    rw [CosetPigeonhole.groupRothNumber_def]
    exact MultiModulus.nine_le_addRothNumber_dim3
  exact ⟨ResidueRoth.rothNumberNat_mul_cyclicRothNumber_le m₁ m₂,
    ResidueRoth.two_pow_le_cyclicRothNumber_three_pow,
    CosetPigeonhole.groupRothNumber_mul_le_prod G₁ G₂,
    lt_of_lt_of_le (by norm_num) hcap,
    hcap⟩

/-- Exact cyclic and planar Roth-number benchmarks: `cyclicRothNumber M` for `M = 1..5` together
with `M = 6..9` and `groupRothNumber (ZMod 3 × ZMod 3) = 4`. -/
theorem cyclicRothNumber_benchmarks_one_to_five :
    ResidueRoth.cyclicRothNumber 1 = 1 ∧
    ResidueRoth.cyclicRothNumber 2 = 1 ∧
    ResidueRoth.cyclicRothNumber 3 = 2 ∧
    ResidueRoth.cyclicRothNumber 4 = 2 ∧
    ResidueRoth.cyclicRothNumber 5 = 2 :=
  ⟨ResidueRoth.cyclicRothNumber_one, ResidueRoth.cyclicRothNumber_two,
    ResidueRoth.cyclicRothNumber_three, ResidueRoth.cyclicRothNumber_four,
    ResidueRoth.cyclicRothNumber_five⟩

/-- Exact cyclic and planar Roth-number benchmarks for `M = 6..9` and `ZMod 3 × ZMod 3`: notably
`groupRothNumber (ZMod 9) = groupRothNumber (ZMod 3 × ZMod 3) = 4 < 5 = rothNumberNat 9`. -/
theorem cyclic_and_planar_benchmarks_six_to_nine :
    ResidueRoth.cyclicRothNumber 6 = 2 ∧
    ResidueRoth.cyclicRothNumber 7 = 3 ∧
    ResidueRoth.cyclicRothNumber 8 = 3 ∧
    ResidueRoth.cyclicRothNumber 9 = 4 ∧
    CosetPigeonhole.groupRothNumber (ZMod 3 × ZMod 3) = 4 ∧
    CosetPigeonhole.groupRothNumber (ZMod 9) < rothNumberNat 9 := by
  refine ⟨ResidueRoth.cyclicRothNumber_six, ResidueRoth.cyclicRothNumber_seven,
    ResidueRoth.cyclicRothNumber_eight, ResidueRoth.cyclicRothNumber_nine,
    CosetPigeonhole.groupRothNumber_zmod_three_prod, ?_⟩
  rw [CosetPigeonhole.groupRothNumber_zmod_nine, SharpExponent.rothNumberNat_nine]
  norm_num

/-- **Unified Four-Way Group-Theoretic Sharpness Theorem**:
1. (*`2`-torsion collapse vs pairwise-distinct 3-APs*): `ZMod 2` avoids all pairwise-distinct 3-APs
   yet fails `ThreeAPFree univ`, and `groupRothNumber (Fin r → ZMod 2) = 1` for all `r`,
2. (*Half-modulus `(M + 1) / 2` Freiman threshold*): `{0, 1, 3}` is 3-AP-free in `ℕ` (`⊂ range 4`)
   yet fails `ThreeAPFree` in `ZMod 5` (`0 + 3 = 4 + 4` mod `5`), forcing
   `cyclicRothNumber 5 < rothNumberNat 5`,
3. (*Quotient full-preimage failure*): pulling back the 3-AP-free pair `{0, 1} ⊆ ZMod 3` along
   `π₁ : ZMod 3 × ZMod 3 →+ ZMod 3` gives a `6`-element set containing vertical fiber 3-APs,
4. (*Element-order Varnavides wrap-around*): `apSlice (0 : ZMod 3) 1 7 {0} = {0, 3, 6}` fails
   `ThreeAPFree` once `L = 7 > 3 = addOrderOf 1`. -/
theorem group_progression_sharpness (r : ℕ) :
    (¬ ThreeAPFree (Set.univ : Set (ZMod 2)) ∧
      CosetPigeonhole.groupRothNumber (Fin r → ZMod 2) = 1) ∧
    (¬ ThreeAPFree (ResidueRoth.natToZModSet 5 {0, 1, 3} : Set (ZMod 5)) ∧
      ResidueRoth.cyclicRothNumber 5 < rothNumberNat 5) ∧
    ¬ ThreeAPFree
        ((AddMonoidHom.fst (ZMod 3) (ZMod 3) : (ZMod 3 × ZMod 3) → ZMod 3) ⁻¹'
          (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3))) ∧
    ¬ ThreeAPFree
        (CosetPigeonhole.apSlice (0 : ZMod 3) 1 7 ({0} : Finset (ZMod 3)) : Set ℕ) := by
  refine ⟨⟨AbelianTorsion.not_threeAPFree_univ_zmod_two, ?_⟩,
    ⟨ResidueRoth.not_threeAPFree_natToZModSet_zero_one_three_five,
      ResidueRoth.cyclicRothNumber_five_lt_rothNumberNat_five⟩,
    CosetPigeonhole.not_threeAPFree_preimage_fst_pair_zmod_three,
    CosetPigeonhole.not_threeAPFree_apSlice_wraparound⟩
  rw [CosetPigeonhole.groupRothNumber_def]
  exact AbelianTorsion.addRothNumber_univ_pi_zmod_two r

end Additive.GroupProgressionBound
