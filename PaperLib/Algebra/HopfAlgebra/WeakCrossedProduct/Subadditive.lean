module

public import PaperLib.Algebra.HopfAlgebra.WeakCrossedProduct.Basic

/-!
# Subadditive Group Functions and Associated Idempotent Weak Two-Cocycles

For a multiplicative type `G` with identity `1`, a normalized **subadditive function**
(`PaperLib.Group.SubadditiveMap G`, denoted `Sl(G)` in the weak crossed-product literature) is a
map `r : G → ℕ` satisfying `r(1) = 0` and `r(σ * τ) ≤ r(σ) + r(τ)` for all `σ, τ : G`. Pointwise
addition equips `SubadditiveMap G` with a commutative monoid structure (`AddCommMonoid`).

When `G` is a monoid, the **zero locus** `{σ ∈ G | r(σ) = 0}` is a submonoid
`r.zeroLocus : Submonoid G`. Over a group `G`, any finite-order element of `r.zeroLocus` has its
inverse in `r.zeroLocus` (`inv_mem_zeroLocus_of_isOfFinOrder`), promoting `r.zeroLocus` to a
subgroup `r.inertialSubgroupOfFinOrder` when all elements of `r.zeroLocus` have finite order and to
`r.inertialSubgroup : Subgroup G` whenever `G` is finite.

Each `r : SubadditiveMap G` carries two fundamental invariants on pairs `(σ, τ) : G × G`:
* its **subadditivity defect** `r.defect σ τ = r(σ) + r(τ) - r(σ * τ) : ℕ`, which uniquely
  determines `r` whenever `G` is a finite group (`eq_of_defect_eq`, `eq_iff_defect_eq`); and
* for any commutative `G`-ring `L`, its **induced idempotent weak `2`-cocycle**
  `r.idempotentCocycle L : PaperLib.Algebra.WeakTwoCocycle G L` sending `(σ, τ)` to `1` when
  `r(σ * τ) = r(σ) + r(τ)` and to `0` otherwise, whose inertial subgroup over an integral domain
  `L` and finite group `G` coincides with `r.inertialSubgroup`
  (`inertialSubgroup_idempotentCocycle`).

We also develop the ceiling-half map `r.ceilHalf`, even-rounding map `r.evenRound = 2 • r.ceilHalf`,
monoid-homomorphism pullback `r.comap φ`, and quotient inflation `r.liftQuotient N` along a normal
subgroup `N`, together with concrete sharpness counterexamples on `Multiplicative ℤ` and finite
elementary abelian `2`-groups.

## Main definitions

* `PaperLib.Group.SubadditiveMap`: normalized subadditive maps `G → ℕ`, with pointwise
  `AddCommMonoid`.
* `PaperLib.Group.SubadditiveMap.zeroLocus`,
  `PaperLib.Group.SubadditiveMap.inertialSubgroupOfFinOrder`,
  `PaperLib.Group.SubadditiveMap.inertialSubgroup`: the zero-locus submonoid and finite-order /
  finite-group inertial subgroups.
* `PaperLib.Group.SubadditiveMap.defect`: the subadditivity defect `r(σ) + r(τ) - r(σ * τ)`.
* `PaperLib.Group.SubadditiveMap.idempotentCocycle`: the `{0, 1}`-valued weak `2`-cocycle induced
  by `r`.
* `PaperLib.Group.SubadditiveMap.ceilHalf`, `PaperLib.Group.SubadditiveMap.evenRound`,
  `PaperLib.Group.SubadditiveMap.comap`, `PaperLib.Group.SubadditiveMap.liftQuotient`:
  ceiling-half, even-rounding, pullback, and normal-quotient inflation transformations.
* `PaperLib.Group.SubadditiveMap.intNonnegSubadditive`,
  `PaperLib.Group.SubadditiveMap.intAbsSubadditive`,
  `PaperLib.Group.SubadditiveMap.intAbsAddSubadditive`,
  `PaperLib.Group.SubadditiveMap.zmodTwoSubadditive`: concrete subadditive maps on
  `Multiplicative ℤ` and `Multiplicative (ZMod 2)` used for sharpness witnesses.

## Main results

* `PaperLib.Group.SubadditiveMap.inv_mem_zeroLocus_of_isOfFinOrder`: finite-order elements in
  `r.zeroLocus` have their inverses in `r.zeroLocus`.
* `PaperLib.Group.SubadditiveMap.isIdempotent_idempotentCocycle`,
  `PaperLib.Group.SubadditiveMap.inertialSubgroup_idempotentCocycle`: `r.idempotentCocycle L` is
  idempotent and its inertial subgroup over a finite group and an integral domain equals
  `r.inertialSubgroup`.
* `PaperLib.Group.SubadditiveMap.eq_of_defect_eq`,
  `PaperLib.Group.SubadditiveMap.eq_iff_defect_eq`, `PaperLib.Group.SubadditiveMap.eq_of_sub_eq`:
  defect rigidity on finite groups.
* `PaperLib.Group.SubadditiveMap.inertialSubgroup_liftQuotient_eq_iff`: exact characterization of
  when quotient inflation preserves the kernel `N`.
* `PaperLib.Group.SubadditiveMap.not_inv_mem_zeroLocus_intNonnegSubadditive`,
  `PaperLib.Group.SubadditiveMap.intAbsAdd_ne_intAbs`,
  `PaperLib.Group.SubadditiveMap.exists_finite_liftQuotient_inertialSubgroup_ne`: sharpness
  witnesses for subgroup closure, infinite-group defect non-rigidity, and quotient inflation with
  nontrivial quotient inertial subgroup.

## References

* Darrell E. Haile, *On crossed product algebras arising from weak cocycles*, Journal of Algebra
  (1982), `doi:10.1016/0021-8693(82)90020-5`.
* Donald S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience (1977).
* Irving Reiner, *Maximal Orders*, Oxford University Press (2003),
  `doi:10.1093/oso/9780198526735.001.0001`.
* Theodora Theohari-Apostolidi and Afroditi Tompoulidou, *On local weak crossed product orders*,
  Colloquium Mathematicum (2014), `doi:10.4064/cm135-1-4`.
* Christopher Wilson, *Constructing the hereditary crossed product order containing a given weak
  crossed product order*, Journal of Algebra and Its Applications (2016),
  `doi:10.1142/s0219498816501139`.
-/

public section

universe v w

open PaperLib.Algebra

namespace PaperLib.Group

/-! ### 1. Normalized subadditive maps and pointwise `AddCommMonoid` -/

/-- A normalized **subadditive function** (`Sl(G)`) on a multiplicative type `G` with identity `1`
is a map `r : G → ℕ` satisfying `r(1) = 0` and `r(σ * τ) ≤ r(σ) + r(τ)` for all `σ, τ : G`. -/
@[ext]
structure SubadditiveMap (G : Type w) [MulOneClass G] where
  /-- The underlying function `G → ℕ`. -/
  toFun : G → ℕ
  /-- Identity normalization: `r(1) = 0`. -/
  map_one' : toFun 1 = 0
  /-- Multiplicative subadditivity: `r(σ * τ) ≤ r(σ) + r(τ)` for all `σ, τ : G`. -/
  map_mul_le' : ∀ σ τ : G, toFun (σ * τ) ≤ toFun σ + toFun τ

namespace SubadditiveMap

section MulOneClass

variable {G : Type w} [MulOneClass G]

@[simp, grind =]
theorem toFun_one (r : SubadditiveMap G) : r.toFun 1 = 0 := r.map_one'

/-- Subadditivity inequality `r(σ * τ) ≤ r(σ) + r(τ)` of `r : SubadditiveMap G`. -/
theorem toFun_mul_le (r : SubadditiveMap G) (σ τ : G) :
    r.toFun (σ * τ) ≤ r.toFun σ + r.toFun τ :=
  r.map_mul_le' σ τ

/-- The identically zero subadditive map `σ ↦ 0`. -/
instance : Zero (SubadditiveMap G) :=
  ⟨⟨fun _ ↦ 0, rfl, fun _ _ ↦ Nat.zero_le _⟩⟩

/-- Pointwise addition `(r₁ + r₂)(σ) = r₁(σ) + r₂(σ)` of subadditive maps. -/
instance : Add (SubadditiveMap G) where
  add r₁ r₂ := ⟨fun σ ↦ r₁.toFun σ + r₂.toFun σ, by simp, fun σ τ ↦ by
    have h₁ := r₁.toFun_mul_le σ τ
    have h₂ := r₂.toFun_mul_le σ τ
    omega⟩

/-- Natural scalar multiplication `(n • r)(σ) = n * r(σ)` on `SubadditiveMap G`. -/
instance : SMul ℕ (SubadditiveMap G) where
  smul n r := ⟨fun σ ↦ n * r.toFun σ, by simp, fun σ τ ↦ by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left n (r.toFun_mul_le σ τ)⟩

/-- Pointwise addition equips `SubadditiveMap G` with a commutative additive monoid structure. -/
instance : AddCommMonoid (SubadditiveMap G) :=
  Function.Injective.addCommMonoid SubadditiveMap.toFun (fun _ _ h ↦ SubadditiveMap.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Definitional formula for the underlying function of `0 : SubadditiveMap G`. -/
theorem zero_def : (0 : SubadditiveMap G).toFun = fun _ ↦ 0 := (rfl)

/-- Definitional formula for the underlying function of `r₁ + r₂`. -/
theorem add_def (r₁ r₂ : SubadditiveMap G) :
    (r₁ + r₂).toFun = fun σ ↦ r₁.toFun σ + r₂.toFun σ := (rfl)

/-- Definitional formula for the underlying function of `n • r`. -/
theorem nsmul_def (n : ℕ) (r : SubadditiveMap G) :
    (n • r).toFun = fun σ ↦ n * r.toFun σ := (rfl)

@[simp, grind =]
theorem toFun_zero (σ : G) : (0 : SubadditiveMap G).toFun σ = 0 := (rfl)

@[simp, grind =]
theorem toFun_add (r₁ r₂ : SubadditiveMap G) (σ : G) :
    (r₁ + r₂).toFun σ = r₁.toFun σ + r₂.toFun σ := (rfl)

@[simp, grind =]
theorem toFun_nsmul (n : ℕ) (r : SubadditiveMap G) (σ : G) :
    (n • r).toFun σ = n * r.toFun σ := (rfl)

end MulOneClass

/-! ### 2. Zero-locus submonoid and inertial subgroups -/

section ZeroLocus

variable {G : Type w} [Monoid G]

/-- Power bound `r(σ ^ n) ≤ n * r(σ)` for `r : SubadditiveMap G` on a monoid `G`. -/
theorem toFun_pow_le (r : SubadditiveMap G) (σ : G) : ∀ n : ℕ, r.toFun (σ ^ n) ≤ n * r.toFun σ
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', Nat.succ_mul, Nat.add_comm]
    exact (r.toFun_mul_le σ (σ ^ n)).trans (Nat.add_le_add_left (r.toFun_pow_le σ n) _)

/-- The **zero-locus submonoid** `M_r = {σ ∈ G | r(σ) = 0}` of `r : SubadditiveMap G`. -/
def zeroLocus (r : SubadditiveMap G) : Submonoid G where
  carrier := {σ : G | r.toFun σ = 0}
  one_mem' := r.toFun_one
  mul_mem' {σ τ} hσ hτ := Nat.eq_zero_of_le_zero ((r.toFun_mul_le σ τ).trans (by rw [hσ, hτ]))

/-- Definitional characterization of the carrier of `SubadditiveMap.zeroLocus`. -/
theorem zeroLocus_def (r : SubadditiveMap G) :
    (r.zeroLocus : Set G) = {σ : G | r.toFun σ = 0} := (rfl)

@[simp, grind =]
theorem mem_zeroLocus_iff (r : SubadditiveMap G) {σ : G} :
    σ ∈ r.zeroLocus ↔ r.toFun σ = 0 := Iff.rfl

@[simp]
theorem zeroLocus_zero : (0 : SubadditiveMap G).zeroLocus = ⊤ := by ext; simp

@[simp]
theorem zeroLocus_add (r₁ r₂ : SubadditiveMap G) :
    (r₁ + r₂).zeroLocus = r₁.zeroLocus ⊓ r₂.zeroLocus := by ext; simp

/-- Scaling `r` by a nonzero natural number `n` preserves `r.zeroLocus`. -/
theorem zeroLocus_nsmul {n : ℕ} (hn : n ≠ 0) (r : SubadditiveMap G) :
    (n • r).zeroLocus = r.zeroLocus := by ext; simp [hn]

end ZeroLocus

section GroupZeroLocus

variable {G : Type w} [Group G]

/-- Over a group `G`, if `σ ∈ r.zeroLocus` has finite order, then `σ⁻¹ ∈ r.zeroLocus`. -/
theorem inv_mem_zeroLocus_of_isOfFinOrder (r : SubadditiveMap G) {σ : G}
    (hσ : σ ∈ r.zeroLocus) (hfin : IsOfFinOrder σ) : σ⁻¹ ∈ r.zeroLocus := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hinv : σ⁻¹ = σ ^ m := inv_eq_of_mul_eq_one_left (by rwa [← pow_succ])
  exact hinv ▸ r.zeroLocus.pow_mem hσ m

/-- When every element of `r.zeroLocus` has finite order in `G`, `r.zeroLocus` forms a subgroup of
`G`. -/
def inertialSubgroupOfFinOrder (r : SubadditiveMap G)
    (h : ∀ σ ∈ r.zeroLocus, IsOfFinOrder σ) : Subgroup G where
  __ := r.zeroLocus
  inv_mem' hσ := r.inv_mem_zeroLocus_of_isOfFinOrder hσ (h _ hσ)

/-- Definitional characterization of the carrier of `SubadditiveMap.inertialSubgroupOfFinOrder`. -/
theorem inertialSubgroupOfFinOrder_def (r : SubadditiveMap G)
    (h : ∀ σ ∈ r.zeroLocus, IsOfFinOrder σ) :
    (r.inertialSubgroupOfFinOrder h : Set G) = {σ : G | r.toFun σ = 0} := (rfl)

@[simp, grind =]
theorem mem_inertialSubgroupOfFinOrder_iff (r : SubadditiveMap G)
    (h : ∀ σ ∈ r.zeroLocus, IsOfFinOrder σ) {σ : G} :
    σ ∈ r.inertialSubgroupOfFinOrder h ↔ r.toFun σ = 0 := Iff.rfl

@[simp]
theorem inertialSubgroupOfFinOrder_toSubmonoid (r : SubadditiveMap G)
    (h : ∀ σ ∈ r.zeroLocus, IsOfFinOrder σ) :
    (r.inertialSubgroupOfFinOrder h).toSubmonoid = r.zeroLocus := (rfl)

end GroupZeroLocus

section FiniteGroupInertial

variable {G : Type w} [Group G] [Finite G]

/-- Over a finite group `G`, the zero locus `{σ ∈ G | r(σ) = 0}` of `r : SubadditiveMap G` is a
subgroup of `G`. -/
def inertialSubgroup (r : SubadditiveMap G) : Subgroup G :=
  r.inertialSubgroupOfFinOrder fun σ _ ↦ isOfFinOrder_of_finite σ

/-- Definitional characterization of the carrier of `SubadditiveMap.inertialSubgroup`. -/
theorem inertialSubgroup_def (r : SubadditiveMap G) :
    (r.inertialSubgroup : Set G) = {σ : G | r.toFun σ = 0} := (rfl)

@[simp, grind =]
theorem mem_inertialSubgroup_iff (r : SubadditiveMap G) {σ : G} :
    σ ∈ r.inertialSubgroup ↔ r.toFun σ = 0 := Iff.rfl

/-- Over a finite group `G`, the carrier of `r.inertialSubgroup` equals the carrier of
`r.zeroLocus`. -/
theorem coe_inertialSubgroup_eq_zeroLocus (r : SubadditiveMap G) :
    (r.inertialSubgroup : Set G) = (r.zeroLocus : Set G) := (rfl)

@[simp]
theorem inertialSubgroup_toSubmonoid (r : SubadditiveMap G) :
    r.inertialSubgroup.toSubmonoid = r.zeroLocus := (rfl)

@[simp]
theorem inertialSubgroup_zero : (0 : SubadditiveMap G).inertialSubgroup = ⊤ := by ext; simp

@[simp]
theorem inertialSubgroup_add (r₁ r₂ : SubadditiveMap G) :
    (r₁ + r₂).inertialSubgroup = r₁.inertialSubgroup ⊓ r₂.inertialSubgroup := by ext; simp

/-- Scaling `r` by a nonzero natural number `n` preserves `r.inertialSubgroup`. -/
theorem inertialSubgroup_nsmul {n : ℕ} (hn : n ≠ 0) (r : SubadditiveMap G) :
    (n • r).inertialSubgroup = r.inertialSubgroup := by ext; simp [hn]

end FiniteGroupInertial

/-! ### 3. Subadditivity defect -/

section Defect

variable {G : Type w} [MulOneClass G]

/-- The **subadditivity defect** `δ_r(σ, τ) = r(σ) + r(τ) - r(σ * τ) : ℕ` of
`r : SubadditiveMap G`. -/
def defect (r : SubadditiveMap G) (σ τ : G) : ℕ :=
  r.toFun σ + r.toFun τ - r.toFun (σ * τ)

/-- Definitional unfolding of `SubadditiveMap.defect`. -/
theorem defect_def (r : SubadditiveMap G) (σ τ : G) :
    r.defect σ τ = r.toFun σ + r.toFun τ - r.toFun (σ * τ) := (rfl)

@[simp, grind =]
theorem defect_zero (σ τ : G) : (0 : SubadditiveMap G).defect σ τ = 0 := (rfl)

@[simp, grind =]
theorem defect_one_left (r : SubadditiveMap G) (τ : G) : r.defect 1 τ = 0 := by simp [defect_def]

@[simp, grind =]
theorem defect_one_right (r : SubadditiveMap G) (σ : G) : r.defect σ 1 = 0 := by simp [defect_def]

@[simp, grind =]
theorem defect_add (r₁ r₂ : SubadditiveMap G) (σ τ : G) :
    (r₁ + r₂).defect σ τ = r₁.defect σ τ + r₂.defect σ τ := by
  have h₁ := r₁.toFun_mul_le σ τ
  have h₂ := r₂.toFun_mul_le σ τ
  simp only [defect_def, toFun_add]
  omega

@[simp, grind =]
theorem defect_nsmul (n : ℕ) (r : SubadditiveMap G) (σ τ : G) :
    (n • r).defect σ τ = n * r.defect σ τ := by
  simp only [defect_def, toFun_nsmul, ← Nat.mul_add, ← Nat.mul_sub]

/-- The defect `r.defect σ τ` vanishes if and only if subadditivity is exact at `(σ, τ)`. -/
theorem defect_eq_zero_iff (r : SubadditiveMap G) (σ τ : G) :
    r.defect σ τ = 0 ↔ r.toFun (σ * τ) = r.toFun σ + r.toFun τ := by
  have h := r.toFun_mul_le σ τ
  rw [defect_def]
  omega

/-- Upper bound `r.defect σ τ ≤ r(σ) + r(τ)` on the subadditivity defect. -/
theorem le_add_toFun (r : SubadditiveMap G) (σ τ : G) :
    r.defect σ τ ≤ r.toFun σ + r.toFun τ :=
  Nat.sub_le _ _

@[simp, grind =]
theorem toFun_mul_add_defect (r : SubadditiveMap G) (σ τ : G) :
    r.toFun (σ * τ) + r.defect σ τ = r.toFun σ + r.toFun τ :=
  Nat.add_sub_of_le (r.toFun_mul_le σ τ)

@[simp, grind =]
theorem defect_add_toFun_mul (r : SubadditiveMap G) (σ τ : G) :
    r.defect σ τ + r.toFun (σ * τ) = r.toFun σ + r.toFun τ :=
  Nat.sub_add_cancel (r.toFun_mul_le σ τ)

/-- In `ℤ`, the subadditivity defect equals `(r(σ) : ℤ) + r(τ) - r(σ * τ)` without truncation. -/
theorem cast_defect_eq (r : SubadditiveMap G) (σ τ : G) :
    (r.defect σ τ : ℤ) = r.toFun σ + r.toFun τ - r.toFun (σ * τ) := by
  rw [defect_def, Nat.cast_sub (r.toFun_mul_le σ τ), Nat.cast_add]

end Defect

/-! ### 4. Induced idempotent weak `2`-cocycle -/

section IdempotentCocycle

variable {G : Type w} [Monoid G]

/-- The **idempotent weak `2`-cocycle** `e_r : WeakTwoCocycle G L` associated to
`r : SubadditiveMap G`, sending `(σ, τ)` to `1` when `r(σ * τ) = r(σ) + r(τ)` and to `0` when
`r(σ * τ) < r(σ) + r(τ)`. -/
noncomputable def idempotentCocycle (r : SubadditiveMap G) (L : Type v)
    [CommRing L] [MulSemiringAction G L] : WeakTwoCocycle G L where
  toFun σ τ := if r.toFun (σ * τ) = r.toFun σ + r.toFun τ then (1 : L) else 0
  map_one_left' _ := by simp
  map_one_right' _ := by simp
  cocycle' σ τ ρ := by
    rw [apply_ite (σ • ·), smul_one, smul_zero]
    have h₁ := r.toFun_mul_le σ τ
    have h₂ := r.toFun_mul_le (σ * τ) ρ
    have h₃ := r.toFun_mul_le τ ρ
    have h₄ : r.toFun (σ * τ * ρ) ≤ r.toFun σ + r.toFun (τ * ρ) :=
      mul_assoc σ τ ρ ▸ r.toFun_mul_le σ (τ * ρ)
    rw [← mul_assoc σ τ ρ]
    split_ifs <;> simp_all <;> omega

/-- Definitional formula for the underlying function of `SubadditiveMap.idempotentCocycle`. -/
theorem idempotentCocycle_def (r : SubadditiveMap G) (L : Type v)
    [CommRing L] [MulSemiringAction G L] :
    (r.idempotentCocycle L).toFun =
      fun σ τ ↦ if r.toFun (σ * τ) = r.toFun σ + r.toFun τ then (1 : L) else 0 := (rfl)

variable {L : Type v} [CommRing L] [MulSemiringAction G L]

@[simp, grind =]
theorem idempotentCocycle_toFun (r : SubadditiveMap G) (σ τ : G) :
    (r.idempotentCocycle L).toFun σ τ =
      if r.toFun (σ * τ) = r.toFun σ + r.toFun τ then (1 : L) else 0 := (rfl)

/-- When `r(σ * τ) = r(σ) + r(τ)`, `(r.idempotentCocycle L).toFun σ τ = 1`. -/
theorem idempotentCocycle_toFun_of_eq (r : SubadditiveMap G) {σ τ : G}
    (h : r.toFun (σ * τ) = r.toFun σ + r.toFun τ) :
    (r.idempotentCocycle L).toFun σ τ = 1 := by simp [h]

/-- When `r(σ * τ) < r(σ) + r(τ)`, `(r.idempotentCocycle L).toFun σ τ = 0`. -/
theorem idempotentCocycle_toFun_of_lt (r : SubadditiveMap G) {σ τ : G}
    (h : r.toFun (σ * τ) < r.toFun σ + r.toFun τ) :
    (r.idempotentCocycle L).toFun σ τ = 0 := by simp [h.ne]

/-- Every weak `2`-cocycle induced by a subadditive map is idempotent (`{0, 1}`-valued). -/
@[simp]
theorem isIdempotent_idempotentCocycle (r : SubadditiveMap G) :
    (r.idempotentCocycle L).IsIdempotent :=
  (WeakTwoCocycle.isIdempotent_iff _).mpr fun σ τ ↦ by
    rw [idempotentCocycle_toFun]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

@[simp]
theorem idempotentCocycle_zero : (0 : SubadditiveMap G).idempotentCocycle L = 1 := by ext; simp

/-- Pointwise sums of subadditive maps correspond to pointwise products of their induced idempotent
weak `2`-cocycles: `e_{r₁ + r₂} = e_{r₁} * e_{r₂}`. -/
@[simp]
theorem idempotentCocycle_add (r₁ r₂ : SubadditiveMap G) :
    (r₁ + r₂).idempotentCocycle L = r₁.idempotentCocycle L * r₂.idempotentCocycle L := by
  ext σ τ
  have h₁ := r₁.toFun_mul_le σ τ
  have h₂ := r₂.toFun_mul_le σ τ
  simp only [idempotentCocycle_toFun, toFun_add, WeakTwoCocycle.toFun_mul]
  split_ifs <;> simp_all <;> omega

/-- Scaling `r` by a nonzero natural number `n` leaves `r.idempotentCocycle L` unchanged. -/
theorem idempotentCocycle_nsmul {n : ℕ} (hn : n ≠ 0) (r : SubadditiveMap G) :
    (n • r).idempotentCocycle L = r.idempotentCocycle L := by
  ext σ τ
  simp only [idempotentCocycle_toFun, toFun_nsmul, ← Nat.mul_add, Nat.mul_right_inj hn]

end IdempotentCocycle

section IdempotentCocycleNontrivial

variable {G : Type w} {L : Type v}
  [Monoid G] [CommRing L] [Nontrivial L] [MulSemiringAction G L]

/-- Over a nontrivial ring `L`, `e_r(σ, τ) = 1` if and only if `r(σ * τ) = r(σ) + r(τ)`. -/
theorem idempotentCocycle_toFun_eq_one_iff (r : SubadditiveMap G) (σ τ : G) :
    (r.idempotentCocycle L).toFun σ τ = 1 ↔ r.toFun (σ * τ) = r.toFun σ + r.toFun τ := by
  rw [idempotentCocycle_toFun]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ absurd h01.symm one_ne_zero, fun heq ↦ absurd heq h⟩

/-- Over a nontrivial ring `L`, `e_r(σ, τ) = 0` if and only if `r(σ * τ) < r(σ) + r(τ)`. -/
theorem idempotentCocycle_toFun_eq_zero_iff (r : SubadditiveMap G) (σ τ : G) :
    (r.idempotentCocycle L).toFun σ τ = 0 ↔ r.toFun (σ * τ) < r.toFun σ + r.toFun τ := by
  have hle := r.toFun_mul_le σ τ
  rw [idempotentCocycle_toFun]
  split_ifs with h
  · exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun hlt ↦ absurd h hlt.ne⟩
  · exact ⟨fun _ ↦ Nat.lt_of_le_of_ne hle h, fun _ ↦ rfl⟩

end IdempotentCocycleNontrivial

section IdempotentCocycleDomain

variable {G : Type w} {L : Type v} [Group G] [CommRing L] [IsDomain L] [MulSemiringAction G L]

/-- Over a group `G` and an integral domain `L`, `σ` belongs to the inertial subgroup of
`r.idempotentCocycle L` if and only if `r(σ) = 0` and `r(σ⁻¹) = 0`. -/
@[grind =]
theorem mem_inertialSubgroup_idempotentCocycle_iff (r : SubadditiveMap G) {σ : G} :
    σ ∈ (r.idempotentCocycle L).inertialSubgroup ↔ r.toFun σ = 0 ∧ r.toFun σ⁻¹ = 0 := by
  rw [WeakTwoCocycle.mem_inertialSubgroup_iff, idempotentCocycle_toFun, mul_inv_cancel, toFun_one]
  split_ifs with h
  · exact ⟨fun _ ↦ Nat.add_eq_zero_iff.mp h.symm, fun _ ↦ one_ne_zero⟩
  · exact ⟨fun h0 ↦ absurd rfl h0, fun ⟨h₁, h₂⟩ ↦ absurd (by rw [h₁, h₂]) h⟩

/-- Over a finite group `G` and an integral domain `L`, the inertial subgroup of
`r.idempotentCocycle L` equals `r.inertialSubgroup`. -/
@[simp]
theorem inertialSubgroup_idempotentCocycle [Finite G] (r : SubadditiveMap G) :
    (r.idempotentCocycle L).inertialSubgroup = r.inertialSubgroup := by
  ext σ
  rw [mem_inertialSubgroup_idempotentCocycle_iff, mem_inertialSubgroup_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  exact r.mem_inertialSubgroup_iff.mp
    (r.inertialSubgroup.inv_mem (r.mem_inertialSubgroup_iff.mpr h))

end IdempotentCocycleDomain

/-! ### 5. Defect rigidity on finite groups -/

section DefectRigidity

variable {G : Type w} [Group G] [Finite G]

/-- **Defect rigidity** on finite groups (`ℤ`-form): if two normalized subadditive maps `r₁, r₂` on
a finite group `G` have equal `ℤ`-valued coboundary differences
`(r₁(σ) : ℤ) + r₁(τ) - r₁(σ * τ) = (r₂(σ) : ℤ) + r₂(τ) - r₂(σ * τ)` for all `σ, τ : G`, then
`r₁ = r₂`. -/
theorem eq_of_sub_eq {r₁ r₂ : SubadditiveMap G}
    (h : ∀ σ τ : G,
      (r₁.toFun σ : ℤ) + r₁.toFun τ - r₁.toFun (σ * τ) =
        (r₂.toFun σ : ℤ) + r₂.toFun τ - r₂.toFun (σ * τ)) :
    r₁ = r₂ := by
  ext σ
  let d : G → ℤ := fun g ↦ (r₁.toFun g : ℤ) - r₂.toFun g
  have hd_one : d 1 = 0 := by simp [d]
  have hd_mul (g₁ g₂ : G) : d (g₁ * g₂) = d g₁ + d g₂ := by
    have h₁₂ := h g₁ g₂
    simp only [d]
    omega
  have hd_pow (g : G) (n : ℕ) : d (g ^ n) = n * d g := by
    induction n with
    | zero => simp [hd_one]
    | succ n ih =>
      rw [pow_succ, hd_mul, ih]
      push_cast
      ring
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
  have hzero : (n : ℤ) * d σ = 0 := by rw [← hd_pow σ n, hpow, hd_one]
  simp only [d] at hzero
  rcases mul_eq_zero.mp hzero with hn0 | hd0 <;> omega

/-- **Defect rigidity** on finite groups: two normalized subadditive maps `r₁, r₂` on a finite
group `G` with identical subadditivity defects `r₁.defect = r₂.defect` are equal. -/
theorem eq_of_defect_eq {r₁ r₂ : SubadditiveMap G}
    (h : ∀ σ τ : G, r₁.defect σ τ = r₂.defect σ τ) : r₁ = r₂ :=
  eq_of_sub_eq fun σ τ ↦ by rw [← cast_defect_eq, ← cast_defect_eq, h]

/-- Over a finite group `G`, two normalized subadditive maps are equal if and only if they have the
same subadditivity defect at every pair of group elements. -/
theorem eq_iff_defect_eq {r₁ r₂ : SubadditiveMap G} :
    r₁ = r₂ ↔ ∀ σ τ : G, r₁.defect σ τ = r₂.defect σ τ :=
  ⟨fun h _ _ ↦ h ▸ rfl, eq_of_defect_eq⟩

end DefectRigidity

/-! ### 6. Ceiling-half, even-rounding, pullback, and quotient-inflation transformations -/

section CeilHalfAndEvenRound

variable {G : Type w} [MulOneClass G]

/-- The **ceiling-half subadditive map** `r_/(σ) = ⌈r(σ) / 2⌉ = (r(σ) + 1) / 2`. -/
def ceilHalf (r : SubadditiveMap G) : SubadditiveMap G where
  toFun σ := (r.toFun σ + 1) / 2
  map_one' := by simp
  map_mul_le' σ τ := by
    have h := r.toFun_mul_le σ τ
    omega

/-- Definitional formula for the underlying function of `SubadditiveMap.ceilHalf`. -/
theorem ceilHalf_def (r : SubadditiveMap G) :
    r.ceilHalf.toFun = fun σ ↦ (r.toFun σ + 1) / 2 := (rfl)

@[simp, grind =]
theorem ceilHalf_toFun (r : SubadditiveMap G) (σ : G) :
    r.ceilHalf.toFun σ = (r.toFun σ + 1) / 2 := (rfl)

/-- If `r(σ) = 2 * k`, then `r.ceilHalf(σ) = k`. -/
theorem ceilHalf_toFun_two_mul (r : SubadditiveMap G) {σ : G} {k : ℕ}
    (h : r.toFun σ = 2 * k) : r.ceilHalf.toFun σ = k := by
  rw [ceilHalf_toFun, h]; omega

/-- If `r(σ) = 2 * k + 1`, then `r.ceilHalf(σ) = k + 1`. -/
theorem ceilHalf_toFun_two_mul_add_one (r : SubadditiveMap G) {σ : G} {k : ℕ}
    (h : r.toFun σ = 2 * k + 1) : r.ceilHalf.toFun σ = k + 1 := by
  rw [ceilHalf_toFun, h]; omega

/-- Upper bound `r(σ) ≤ 2 * r.ceilHalf(σ)` ensuring `2 * r.ceilHalf(σ) - r(σ)` is non-truncated. -/
theorem le_two_mul_ceilHalf (r : SubadditiveMap G) (σ : G) :
    r.toFun σ ≤ 2 * r.ceilHalf.toFun σ := by
  rw [ceilHalf_toFun]; omega

/-- Parity remainder identity `2 * r.ceilHalf(σ) - r(σ) = r(σ) % 2`. -/
theorem two_mul_ceilHalf_sub_eq (r : SubadditiveMap G) (σ : G) :
    2 * r.ceilHalf.toFun σ - r.toFun σ = r.toFun σ % 2 := by
  rw [ceilHalf_toFun]; omega

/-- The difference `2 * r.ceilHalf(σ) - r(σ)` is at most `1` for every `σ : G`. -/
theorem two_mul_ceilHalf_sub_le_one (r : SubadditiveMap G) (σ : G) :
    2 * r.ceilHalf.toFun σ - r.toFun σ ≤ 1 := by
  rw [two_mul_ceilHalf_sub_eq]; omega

/-- The **even-rounding subadditive map** `r_ev = 2 • r.ceilHalf`, rounding odd values of `r` up by
`1` and fixing even values. -/
def evenRound (r : SubadditiveMap G) : SubadditiveMap G :=
  2 • r.ceilHalf

/-- Definitional unfolding of `SubadditiveMap.evenRound` as `2 • r.ceilHalf`. -/
theorem evenRound_def (r : SubadditiveMap G) : r.evenRound = 2 • r.ceilHalf := (rfl)

@[simp, grind =]
theorem evenRound_toFun (r : SubadditiveMap G) (σ : G) :
    r.evenRound.toFun σ = 2 * ((r.toFun σ + 1) / 2) := (rfl)

/-- If `r(σ)` is even, then `r.evenRound(σ) = r(σ)`. -/
theorem evenRound_toFun_of_even (r : SubadditiveMap G) {σ : G} (h : Even (r.toFun σ)) :
    r.evenRound.toFun σ = r.toFun σ := by
  obtain ⟨k, hk⟩ := h
  rw [evenRound_toFun, hk]
  omega

/-- If `r(σ)` is odd, then `r.evenRound(σ) = r(σ) + 1`. -/
theorem evenRound_toFun_of_odd (r : SubadditiveMap G) {σ : G} (h : Odd (r.toFun σ)) :
    r.evenRound.toFun σ = r.toFun σ + 1 := by
  obtain ⟨k, hk⟩ := h
  rw [evenRound_toFun, hk]
  omega

end CeilHalfAndEvenRound

section CeilHalfMonoid

variable {G : Type w} [Monoid G]

@[simp]
theorem zeroLocus_ceilHalf (r : SubadditiveMap G) : r.ceilHalf.zeroLocus = r.zeroLocus := by
  ext σ; simp

@[simp]
theorem zeroLocus_evenRound (r : SubadditiveMap G) : r.evenRound.zeroLocus = r.zeroLocus := by
  rw [evenRound_def, zeroLocus_nsmul (by decide), zeroLocus_ceilHalf]

/-- Even-rounding induces the same idempotent weak `2`-cocycle as ceiling-halving:
`e_{r_ev} = e_{r_/}`. -/
@[simp]
theorem idempotentCocycle_evenRound {L : Type v} [CommRing L] [MulSemiringAction G L]
    (r : SubadditiveMap G) :
    r.evenRound.idempotentCocycle L = r.ceilHalf.idempotentCocycle L :=
  idempotentCocycle_nsmul (by decide) r.ceilHalf

end CeilHalfMonoid

section CeilHalfFiniteGroup

variable {G : Type w} [Group G] [Finite G]

@[simp]
theorem inertialSubgroup_ceilHalf (r : SubadditiveMap G) :
    r.ceilHalf.inertialSubgroup = r.inertialSubgroup := by
  ext σ; simp

@[simp]
theorem inertialSubgroup_evenRound (r : SubadditiveMap G) :
    r.evenRound.inertialSubgroup = r.inertialSubgroup := by
  rw [evenRound_def, inertialSubgroup_nsmul (by decide), inertialSubgroup_ceilHalf]

end CeilHalfFiniteGroup

section Comap

variable {G : Type w} {G' : Type*} [MulOneClass G] [MulOneClass G']

/-- Pull back a subadditive map `r : SubadditiveMap G` along a multiplicative homomorphism
`φ : G' →* G` via `(r.comap φ)(σ) = r(φ σ)`. -/
def comap (φ : G' →* G) (r : SubadditiveMap G) : SubadditiveMap G' where
  toFun σ := r.toFun (φ σ)
  map_one' := by rw [map_one, r.toFun_one]
  map_mul_le' σ τ := by rw [map_mul]; exact r.toFun_mul_le (φ σ) (φ τ)

/-- Definitional formula for the underlying function of `SubadditiveMap.comap`. -/
theorem comap_def (φ : G' →* G) (r : SubadditiveMap G) :
    (r.comap φ).toFun = fun σ ↦ r.toFun (φ σ) := (rfl)

@[simp, grind =]
theorem comap_toFun (φ : G' →* G) (r : SubadditiveMap G) (σ : G') :
    (r.comap φ).toFun σ = r.toFun (φ σ) := (rfl)

@[simp]
theorem comap_zero (φ : G' →* G) : (0 : SubadditiveMap G).comap φ = 0 := by ext; simp

@[simp]
theorem comap_add (φ : G' →* G) (r₁ r₂ : SubadditiveMap G) :
    (r₁ + r₂).comap φ = r₁.comap φ + r₂.comap φ := by ext; simp

@[simp]
theorem comap_nsmul (φ : G' →* G) (n : ℕ) (r : SubadditiveMap G) :
    (n • r).comap φ = n • r.comap φ := by ext; simp

end Comap

section ComapMonoid

variable {G : Type w} {L : Type v} [Monoid G] [CommRing L] [MulSemiringAction G L]
  {G' : Type*} {M : Type*} [Monoid G'] [CommRing M] [MulSemiringAction G' M]
  {H : Type*} [FunLike H L M] [RingHomClass H L M]

@[simp]
theorem zeroLocus_comap (φ : G' →* G) (r : SubadditiveMap G) :
    (r.comap φ).zeroLocus = r.zeroLocus.comap φ := (rfl)

/-- Pulling back `r : SubadditiveMap G` along `φ : G' →* G` commutes with `idempotentCocycle`
along any equivariant ring homomorphism `ι : L →+* M`. -/
theorem idempotentCocycle_comap (φ : G' →* G) (ι : H)
    (hφ : ∀ g' x, ι (φ g' • x) = g' • ι x) (r : SubadditiveMap G) :
    (r.comap φ).idempotentCocycle M = (r.idempotentCocycle L).comap φ ι hφ := by
  ext σ' τ'
  simp only [idempotentCocycle_toFun, comap_toFun, WeakTwoCocycle.comap_toFun, ← map_mul φ]
  split_ifs <;> simp

end ComapMonoid

section ComapFiniteGroup

variable {G : Type w} {G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']

@[simp]
theorem inertialSubgroup_comap (φ : G' →* G) (r : SubadditiveMap G) :
    (r.comap φ).inertialSubgroup = r.inertialSubgroup.comap φ := (rfl)

end ComapFiniteGroup

section LiftQuotient

variable {G : Type w} [Group G] (N : Subgroup G) [N.Normal]

/-- **Quotient inflation** `r̂ = r ∘ π_N : SubadditiveMap G` of a subadditive map
`r : SubadditiveMap (G ⧸ N)` along a normal subgroup `N` of `G`. -/
def liftQuotient (r : SubadditiveMap (G ⧸ N)) : SubadditiveMap G :=
  r.comap (QuotientGroup.mk' N)

/-- Definitional unfolding of `SubadditiveMap.liftQuotient` via `SubadditiveMap.comap`. -/
theorem liftQuotient_def (r : SubadditiveMap (G ⧸ N)) :
    r.liftQuotient N = r.comap (QuotientGroup.mk' N) := (rfl)

@[simp, grind =]
theorem liftQuotient_toFun (r : SubadditiveMap (G ⧸ N)) (σ : G) :
    (r.liftQuotient N).toFun σ = r.toFun (QuotientGroup.mk' N σ) := (rfl)

@[simp]
theorem zeroLocus_liftQuotient (r : SubadditiveMap (G ⧸ N)) :
    (r.liftQuotient N).zeroLocus = r.zeroLocus.comap (QuotientGroup.mk' N) := (rfl)

/-- Quotient inflation of `r : SubadditiveMap (G ⧸ N)` commutes with `idempotentCocycle` along any
equivariant ring homomorphism `ι : M →+* L` out of a `(G ⧸ N)`-ring `M`. -/
theorem idempotentCocycle_liftQuotient {L : Type v} {M : Type*} {H : Type*}
    [CommRing L] [MulSemiringAction G L] [CommRing M] [MulSemiringAction (G ⧸ N) M]
    [FunLike H M L] [RingHomClass H M L] (ι : H)
    (hι : ∀ (g : G) (x : M), ι (QuotientGroup.mk' N g • x) = g • ι x)
    (r : SubadditiveMap (G ⧸ N)) :
    (r.liftQuotient N).idempotentCocycle L =
      (r.idempotentCocycle M).comap (QuotientGroup.mk' N) ι hι :=
  idempotentCocycle_comap (QuotientGroup.mk' N) ι hι r

end LiftQuotient

section LiftQuotientFinite

variable {G : Type w} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

@[simp]
theorem inertialSubgroup_liftQuotient (r : SubadditiveMap (G ⧸ N)) :
    (r.liftQuotient N).inertialSubgroup = r.inertialSubgroup.comap (QuotientGroup.mk' N) := (rfl)

/-- The normal subgroup `N` is always contained in `(r.liftQuotient N).inertialSubgroup`. -/
theorem le_inertialSubgroup_liftQuotient (r : SubadditiveMap (G ⧸ N)) :
    N ≤ (r.liftQuotient N).inertialSubgroup := by
  intro g hg
  rw [mem_inertialSubgroup_iff, liftQuotient_toFun]
  rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker] at hg
  rw [hg, r.toFun_one]

/-- When `r.inertialSubgroup = ⊥` in `G ⧸ N`, the inertial subgroup of `r.liftQuotient N` equals
`N`. -/
theorem inertialSubgroup_liftQuotient_eq_of_eq_bot (r : SubadditiveMap (G ⧸ N))
    (hr : r.inertialSubgroup = ⊥) :
    (r.liftQuotient N).inertialSubgroup = N := by
  ext g
  simp [hr, QuotientGroup.ker_mk']

/-- Over a finite group `G`, `(r.liftQuotient N).inertialSubgroup = N` if and only if
`r.inertialSubgroup = ⊥` in `G ⧸ N`. -/
theorem inertialSubgroup_liftQuotient_eq_iff (r : SubadditiveMap (G ⧸ N)) :
    (r.liftQuotient N).inertialSubgroup = N ↔ r.inertialSubgroup = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun q hq ↦ ?_, inertialSubgroup_liftQuotient_eq_of_eq_bot N r⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  have hg : g ∈ N := h ▸ (Subgroup.mem_comap.mpr hq)
  rwa [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker] at hg

/-- Sharpness of `r.inertialSubgroup = ⊥` in `inertialSubgroup_liftQuotient_eq_of_eq_bot`: whenever
`r.inertialSubgroup ≠ ⊥`, `(r.liftQuotient N).inertialSubgroup ≠ N`. -/
theorem inertialSubgroup_liftQuotient_ne_of_ne_bot (r : SubadditiveMap (G ⧸ N))
    (hr : r.inertialSubgroup ≠ ⊥) :
    (r.liftQuotient N).inertialSubgroup ≠ N :=
  mt (inertialSubgroup_liftQuotient_eq_iff N r).mp hr

end LiftQuotientFinite

/-! ### 7. Sharpness and concrete finite/infinite group witnesses -/

section InfiniteSharpness

/-- The nonnegativity truncation map `x ↦ max(x, 0)` on `Multiplicative ℤ`, witnessing that on an
infinite group `zeroLocus` need not be closed under inversion and need not equal the inertial
subgroup of `idempotentCocycle`. -/
def intNonnegSubadditive : SubadditiveMap (Multiplicative ℤ) where
  toFun x := x.toAdd.toNat
  map_one' := rfl
  map_mul_le' x y := by
    change (x.toAdd + y.toAdd).toNat ≤ x.toAdd.toNat + y.toAdd.toNat
    omega

/-- Definitional formula for `SubadditiveMap.intNonnegSubadditive`. -/
theorem intNonnegSubadditive_def :
    intNonnegSubadditive.toFun = fun x : Multiplicative ℤ ↦ x.toAdd.toNat := (rfl)

@[simp, grind =]
theorem intNonnegSubadditive_toFun (x : Multiplicative ℤ) :
    intNonnegSubadditive.toFun x = x.toAdd.toNat := (rfl)

/-- `Multiplicative.ofAdd (-1)` lies in `intNonnegSubadditive.zeroLocus`. -/
theorem mem_zeroLocus_intNonnegSubadditive_neg_one :
    Multiplicative.ofAdd (-1 : ℤ) ∈ intNonnegSubadditive.zeroLocus := by
  simp

/-- Sharpness of `IsOfFinOrder` in `inv_mem_zeroLocus_of_isOfFinOrder`: the element
`Multiplicative.ofAdd (-1)` lies in `intNonnegSubadditive.zeroLocus`, whereas its inverse
`Multiplicative.ofAdd 1` does not. -/
theorem not_inv_mem_zeroLocus_intNonnegSubadditive :
    (Multiplicative.ofAdd (-1 : ℤ))⁻¹ ∉ intNonnegSubadditive.zeroLocus := by
  simp

/-- Over any integral domain `L`, the inertial subgroup of
`intNonnegSubadditive.idempotentCocycle L` on `Multiplicative ℤ` is trivial (`⊥`), strictly
smaller than `intNonnegSubadditive.zeroLocus`. -/
@[simp]
theorem inertialSubgroup_idempotentCocycle_intNonneg_eq_bot (L : Type v)
    [CommRing L] [IsDomain L] [MulSemiringAction (Multiplicative ℤ) L] :
    (intNonnegSubadditive.idempotentCocycle L).inertialSubgroup = ⊥ := by
  ext x
  rw [mem_inertialSubgroup_idempotentCocycle_iff, Subgroup.mem_bot, intNonnegSubadditive_toFun,
    intNonnegSubadditive_toFun, toAdd_inv, ← toAdd_eq_zero]
  omega

/-- Concrete separation on `Multiplicative ℤ` showing that without `[Finite G]`, the carrier of
`(r.idempotentCocycle L).inertialSubgroup` need not equal `(r.zeroLocus : Set G)`. -/
theorem coe_inertialSubgroup_idempotentCocycle_intNonneg_ne_zeroLocus (L : Type v)
    [CommRing L] [IsDomain L] [MulSemiringAction (Multiplicative ℤ) L] :
    ((intNonnegSubadditive.idempotentCocycle L).inertialSubgroup : Set (Multiplicative ℤ)) ≠
      (intNonnegSubadditive.zeroLocus : Set (Multiplicative ℤ)) := by
  rw [inertialSubgroup_idempotentCocycle_intNonneg_eq_bot]
  intro h
  have hmem : Multiplicative.ofAdd (-1 : ℤ) ∈
      ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ)) :=
    h ▸ (mem_zeroLocus_intNonnegSubadditive_neg_one :
      Multiplicative.ofAdd (-1 : ℤ) ∈ (intNonnegSubadditive.zeroLocus : Set (Multiplicative ℤ)))
  simp at hmem

/-- The absolute-value subadditive map `x ↦ |x|` on `Multiplicative ℤ`. -/
def intAbsSubadditive : SubadditiveMap (Multiplicative ℤ) where
  toFun x := x.toAdd.natAbs
  map_one' := rfl
  map_mul_le' x y := by
    change (x.toAdd + y.toAdd).natAbs ≤ x.toAdd.natAbs + y.toAdd.natAbs
    omega

/-- Definitional formula for `SubadditiveMap.intAbsSubadditive`. -/
theorem intAbsSubadditive_def :
    intAbsSubadditive.toFun = fun x : Multiplicative ℤ ↦ x.toAdd.natAbs := (rfl)

@[simp, grind =]
theorem intAbsSubadditive_toFun (x : Multiplicative ℤ) :
    intAbsSubadditive.toFun x = x.toAdd.natAbs := (rfl)

/-- The asymmetric subadditive map `x ↦ |x| + x` on `Multiplicative ℤ`. -/
def intAbsAddSubadditive : SubadditiveMap (Multiplicative ℤ) where
  toFun x := ((x.toAdd.natAbs : ℤ) + x.toAdd).toNat
  map_one' := rfl
  map_mul_le' x y := by
    change (((x.toAdd + y.toAdd).natAbs : ℤ) + (x.toAdd + y.toAdd)).toNat ≤ _
    omega

/-- Definitional formula for `SubadditiveMap.intAbsAddSubadditive`. -/
theorem intAbsAddSubadditive_def :
    intAbsAddSubadditive.toFun =
      fun x : Multiplicative ℤ ↦ ((x.toAdd.natAbs : ℤ) + x.toAdd).toNat := (rfl)

@[simp, grind =]
theorem intAbsAddSubadditive_toFun (x : Multiplicative ℤ) :
    intAbsAddSubadditive.toFun x = ((x.toAdd.natAbs : ℤ) + x.toAdd).toNat := (rfl)

/-- Sharpness of `[Finite G]` in `eq_of_defect_eq`: `intAbsAddSubadditive` and `intAbsSubadditive`
have identical subadditivity defects at every pair of elements of `Multiplicative ℤ`. -/
theorem defect_intAbsAdd_eq_intAbs (x y : Multiplicative ℤ) :
    intAbsAddSubadditive.defect x y = intAbsSubadditive.defect x y := by
  simp only [defect_def, intAbsAddSubadditive_toFun, intAbsSubadditive_toFun, toAdd_mul]
  omega

/-- `intAbsAddSubadditive` and `intAbsSubadditive` are distinct elements of
`SubadditiveMap (Multiplicative ℤ)` despite having identical defects. -/
theorem intAbsAdd_ne_intAbs : intAbsAddSubadditive ≠ intAbsSubadditive := by
  intro h
  have h1 := congrArg (fun r ↦ r.toFun (Multiplicative.ofAdd 1)) h
  simp at h1

end InfiniteSharpness

section FiniteSharpness

/-- The canonical `{0, 1}`-valued subadditive map `x ↦ x.toAdd.val` on `Multiplicative (ZMod 2)`. -/
def zmodTwoSubadditive : SubadditiveMap (Multiplicative (ZMod 2)) where
  toFun x := x.toAdd.val
  map_one' := rfl
  map_mul_le' x y := by
    change (x.toAdd + y.toAdd).val ≤ x.toAdd.val + y.toAdd.val
    exact ZMod.val_add_le x.toAdd y.toAdd

@[simp, grind =]
theorem zmodTwoSubadditive_toFun (x : Multiplicative (ZMod 2)) :
    zmodTwoSubadditive.toFun x = x.toAdd.val := (rfl)

private def zmod2CubeProj12 :
    Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun x := Multiplicative.ofAdd (x.toAdd.1, x.toAdd.2.1)
  map_one' := rfl
  map_mul' _ _ := rfl

private def zmod2CubeProj1 :
    Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd x.toAdd.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Concrete finite-group witness on `G = Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)` demonstrating
that when `r : SubadditiveMap (G ⧸ N)` is nonzero with `⊥ < r.inertialSubgroup < ⊤`, the inflated
inertial subgroup `(r.liftQuotient N).inertialSubgroup` sits strictly between `N` and `⊤` (with
`N ≠ ⊥`). -/
theorem exists_finite_liftQuotient_inertialSubgroup_ne :
    ∃ (N : Subgroup (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))) (hN : N.Normal)
      (r : SubadditiveMap (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) ⧸ N)),
      N ≠ ⊥ ∧ r ≠ 0 ∧ r.inertialSubgroup ≠ ⊥ ∧ r.inertialSubgroup ≠ ⊤ ∧
        (@liftQuotient _ _ N hN r).inertialSubgroup ≠ N ∧
        (@liftQuotient _ _ N hN r).inertialSubgroup ≠ ⊤ := by
  let N := zmod2CubeProj12.ker
  have hN : N.Normal := zmod2CubeProj12.normal_ker
  have hle : N ≤ zmod2CubeProj1.ker := fun x hx ↦ by
    rw [MonoidHom.mem_ker] at hx ⊢
    have hpair := congrArg Multiplicative.toAdd hx
    exact Multiplicative.toAdd.injective (congrArg Prod.fst hpair)
  let r : SubadditiveMap (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) ⧸ N) :=
    zmodTwoSubadditive.comap (QuotientGroup.lift N zmod2CubeProj1 hle)
  refine ⟨N, hN, r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbot
    have hz : Multiplicative.ofAdd ((0, 0, 1) : ZMod 2 × ZMod 2 × ZMod 2) ∈ N := rfl
    rw [hbot, Subgroup.mem_bot] at hz
    have h10 : (1 : ZMod 2) = 0 := congrArg (fun x ↦ x.toAdd.2.2) hz
    exact one_ne_zero h10
  · intro hr0
    have hval := congrArg
      (fun s ↦ s.toFun (QuotientGroup.mk' N (Multiplicative.ofAdd (1, 0, 0)))) hr0
    simp [r, zmod2CubeProj1] at hval
  · intro hbot
    have hy : QuotientGroup.mk' N (Multiplicative.ofAdd (0, 1, 0)) ∈ r.inertialSubgroup := by
      simp [r, zmod2CubeProj1]
    rw [hbot, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hy
    have h10 : (1 : ZMod 2) = 0 :=
      congrArg (fun x : Multiplicative (ZMod 2 × ZMod 2) ↦ x.toAdd.2) hy
    exact one_ne_zero h10
  · intro htop
    have hx : QuotientGroup.mk' N (Multiplicative.ofAdd (1, 0, 0)) ∈ r.inertialSubgroup :=
      htop ▸ Subgroup.mem_top _
    simp [r, zmod2CubeProj1] at hx
  · exact inertialSubgroup_liftQuotient_ne_of_ne_bot N r (by
      intro hbot
      have hy : QuotientGroup.mk' N (Multiplicative.ofAdd (0, 1, 0)) ∈ r.inertialSubgroup := by
        simp [r, zmod2CubeProj1]
      rw [hbot, Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hy
      exact one_ne_zero (congrArg (fun x : Multiplicative (ZMod 2 × ZMod 2) ↦ x.toAdd.2) hy))
  · intro htop
    have hx : Multiplicative.ofAdd ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2) ∈
        (r.liftQuotient N).inertialSubgroup := htop ▸ Subgroup.mem_top _
    simp [r, zmod2CubeProj1] at hx

end FiniteSharpness

end SubadditiveMap

end PaperLib.Group
