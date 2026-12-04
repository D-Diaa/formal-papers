module

public import PaperLib.Algebra.AffineMonoid.Seminormal.Basic

import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Complete Integral Closure of Additive Commutative Monoids

This module develops the complete integral closure of an additive commutative monoid `M` inside its
Grothendieck group `Algebra.GrothendieckAddGroup M`:

1. `AddCommMonoid.completeIntegralClosure M`: the additive submonoid of elements
   `x : GrothendieckAddGroup M` admitting a conductor `c : M` with
   `GrothendieckAddGroup.of c + n • x ∈ mrange GrothendieckAddGroup.of` for all `n > 0`.
2. `IsCompletelyIntegrallyClosedAddMonoid M`: typeclass asserting that
   `AddCommMonoid.completeIntegralClosure M ≤ mrange GrothendieckAddGroup.of`, together with the
   bridge instance `IsCompletelyIntegrallyClosedAddMonoid.toIsNormalAddMonoid`, intrinsic
   divisibility and `AddSubmonoid` characterizations, `AddEquiv` invariance, and canonical
   instances for `AddCommGroup` and `ℕ`.
3. `AddSubmonoid.mem_completeIntegralClosure_iff_nonneg` and
   `AddSubmonoid.isCompletelyIntegrallyClosedAddMonoid_iff_nonneg`: explicit characterization of
   the complete integral closure of any additive submonoid of `ℚ≥0` via the Frobenius coin
   bound.

## Main declarations

- `AddCommMonoid.completeIntegralClosure`, `AddCommMonoid.completeIntegralClosure_def`,
  `AddCommMonoid.mem_completeIntegralClosure_iff`,
  `AddCommMonoid.mrange_of_le_completeIntegralClosure`,
  `AddCommMonoid.of_mem_completeIntegralClosure`,
  `AddCommMonoid.normalization_le_completeIntegralClosure`.
- `IsCompletelyIntegrallyClosedAddMonoid`, `isCompletelyIntegrallyClosedAddMonoid_iff`,
  `isCompletelyIntegrallyClosedAddMonoid_iff_eq`,
  `IsCompletelyIntegrallyClosedAddMonoid.toIsNormalAddMonoid`,
  `isCompletelyIntegrallyClosedAddMonoid_iff_of_isCancelAdd`,
  `AddSubmonoid.isCompletelyIntegrallyClosedAddMonoid_iff`,
  `AddEquiv.isCompletelyIntegrallyClosedAddMonoid_iff`,
  `AddCommGroup.instIsCompletelyIntegrallyClosedAddMonoid`,
  `Nat.instIsCompletelyIntegrallyClosedAddMonoid`.
- `AddSubmonoid.mem_completeIntegralClosure_iff_nonneg`,
  `AddSubmonoid.isCompletelyIntegrallyClosedAddMonoid_iff_nonneg`.
-/

@[expose] public section

open Algebra

namespace AddCommMonoid

variable (M : Type*) [AddCommMonoid M]

/-- The complete integral closure of an additive commutative monoid `M` inside
`Algebra.GrothendieckAddGroup M`, consisting of all `x : GrothendieckAddGroup M` admitting a
conductor `c : M` with `of c + n • x ∈ mrange of` for every `n : ℕ`. -/
def completeIntegralClosure : AddSubmonoid (GrothendieckAddGroup M) where
  carrier := {x : GrothendieckAddGroup M |
    ∃ c : M, ∀ n : ℕ, 0 < n →
      GrothendieckAddGroup.of c + n • x ∈ AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M))}
  zero_mem' := ⟨0, fun _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, fun n hn ↦ ?_⟩
    obtain ⟨a₁, ha₁⟩ := hc₁ n hn
    obtain ⟨a₂, ha₂⟩ := hc₂ n hn
    refine ⟨a₁ + a₂, ?_⟩
    rw [map_add, ha₁, ha₂, map_add, nsmul_add]
    abel

/-- Definitional unfolding of `AddCommMonoid.completeIntegralClosure`. -/
lemma completeIntegralClosure_def :
    completeIntegralClosure M =
      { carrier := {x : GrothendieckAddGroup M |
          ∃ c : M, ∀ n : ℕ, 0 < n →
            GrothendieckAddGroup.of c + n • x ∈
              AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M))}
        zero_mem' := ⟨0, fun _ _ ↦ ⟨0, by simp⟩⟩
        add_mem' := by
          rintro x y ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
          refine ⟨c₁ + c₂, fun n hn ↦ ?_⟩
          obtain ⟨a₁, ha₁⟩ := hc₁ n hn
          obtain ⟨a₂, ha₂⟩ := hc₂ n hn
          refine ⟨a₁ + a₂, ?_⟩
          rw [map_add, ha₁, ha₂, map_add, nsmul_add]
          abel } :=
  rfl

variable {M}

/-- Membership criterion for `AddCommMonoid.completeIntegralClosure M`. -/
@[simp, grind =]
lemma mem_completeIntegralClosure_iff {x : GrothendieckAddGroup M} :
    x ∈ completeIntegralClosure M ↔
      ∃ c : M, ∀ n : ℕ, 0 < n →
        GrothendieckAddGroup.of c + n • x ∈
          AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) :=
  Iff.rfl

variable (M)

/-- The Grothendieck image of `M` is contained in `AddCommMonoid.completeIntegralClosure M`. -/
@[simp]
theorem mrange_of_le_completeIntegralClosure :
    AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) ≤ completeIntegralClosure M := by
  rintro _ ⟨m, rfl⟩
  refine ⟨0, fun n _ ↦ ⟨n • m, ?_⟩⟩
  rw [map_zero, zero_add, map_nsmul]

variable {M}

/-- Every element `m : M` maps into `AddCommMonoid.completeIntegralClosure M` under
`GrothendieckAddGroup.of`. -/
theorem of_mem_completeIntegralClosure (m : M) :
    GrothendieckAddGroup.of m ∈ completeIntegralClosure M :=
  mrange_of_le_completeIntegralClosure M ⟨m, rfl⟩

/-- The normalization `AddCommMonoid.normalization M` is contained in
`AddCommMonoid.completeIntegralClosure M`. -/
theorem normalization_le_completeIntegralClosure :
    normalization M ≤ completeIntegralClosure M := by
  intro x hx
  obtain ⟨n, m, hn, hm⟩ := mem_normalization_iff_exists.mp hx
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
  refine ⟨n • b, fun k _ ↦ ?_⟩
  let q := k / n
  let r := k % n
  have hkr : k = q * n + r := by
    rw [mul_comm]
    exact (Nat.div_add_mod k n).symm
  have hr : r ≤ n := (Nat.mod_lt k hn).le
  have hrem : ∃ s : M, GrothendieckAddGroup.of (n • b) + r • (GrothendieckAddGroup.of a -
      GrothendieckAddGroup.of b) = GrothendieckAddGroup.of s := by
    refine ⟨r • a + (n - r) • b, ?_⟩
    have hnb : n • b = r • b + (n - r) • b := by
      rw [← add_nsmul, Nat.add_sub_cancel' hr]
    rw [hnb, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, smul_sub]
    abel
  obtain ⟨s, hs⟩ := hrem
  refine ⟨q • m + s, ?_⟩
  rw [map_add, map_nsmul, hm, hkr, add_nsmul, mul_nsmul', ← hs]
  abel

end AddCommMonoid

/-- An additive commutative monoid `M` is *completely integrally closed* if every element of
`GrothendieckAddGroup M` with a conductor into `M` already lies in the Grothendieck image of `M`.
-/
class IsCompletelyIntegrallyClosedAddMonoid (M : Type*) [AddCommMonoid M] : Prop where
  /-- Every element of `completeIntegralClosure M` lies in `mrange GrothendieckAddGroup.of`. -/
  completeIntegralClosure_le :
    AddCommMonoid.completeIntegralClosure M ≤
      AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M))

/-- Explicit characterization of `IsCompletelyIntegrallyClosedAddMonoid M`. -/
theorem isCompletelyIntegrallyClosedAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsCompletelyIntegrallyClosedAddMonoid M ↔
      ∀ x : GrothendieckAddGroup M,
        (∃ c : M, ∀ n : ℕ, 0 < n →
          GrothendieckAddGroup.of c + n • x ∈
            AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M))) →
          x ∈ AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) :=
  ⟨fun h _ hx ↦ h.completeIntegralClosure_le hx, fun h ↦ ⟨fun _ hx ↦ h _ hx⟩⟩

/-- `M` is completely integrally closed if and only if
`AddCommMonoid.completeIntegralClosure M = AddMonoidHom.mrange GrothendieckAddGroup.of`. -/
theorem isCompletelyIntegrallyClosedAddMonoid_iff_eq (M : Type*) [AddCommMonoid M] :
    IsCompletelyIntegrallyClosedAddMonoid M ↔
      AddCommMonoid.completeIntegralClosure M =
        AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) :=
  ⟨fun h ↦ le_antisymm h.completeIntegralClosure_le
      (AddCommMonoid.mrange_of_le_completeIntegralClosure M),
    fun h ↦ ⟨h.le⟩⟩

/-- Every completely integrally closed additive commutative monoid is normal. -/
instance (priority := 100) IsCompletelyIntegrallyClosedAddMonoid.toIsNormalAddMonoid
    (M : Type*) [AddCommMonoid M] [IsCompletelyIntegrallyClosedAddMonoid M] :
    IsNormalAddMonoid M where
  mem_mrange_of_nsmul_mem {_ n} hn hx :=
    IsCompletelyIntegrallyClosedAddMonoid.completeIntegralClosure_le
      (AddCommMonoid.normalization_le_completeIntegralClosure
        (AddCommMonoid.mem_normalization_iff.mpr ⟨n, hn, hx⟩))

/-- Intrinsic divisibility characterization of complete integral closedness on cancellative
additive commutative monoids. -/
theorem isCompletelyIntegrallyClosedAddMonoid_iff_of_isCancelAdd (M : Type*) [AddCommMonoid M]
    [IsCancelAdd M] :
    IsCompletelyIntegrallyClosedAddMonoid M ↔
      ∀ a b : M, (∃ c : M, ∀ n : ℕ, 0 < n → ∃ d : M, c + n • a = n • b + d) →
        ∃ d : M, a = b + d := by
  rw [isCompletelyIntegrallyClosedAddMonoid_iff]
  constructor
  · intro h a b ⟨c, hc⟩
    obtain ⟨d, hd⟩ := h (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ⟨c, fun n hn ↦ by
      obtain ⟨d, hd⟩ := hc n hn
      refine ⟨d, ?_⟩
      have hof : GrothendieckAddGroup.of (c + n • a) = GrothendieckAddGroup.of (n • b + d) :=
        congrArg GrothendieckAddGroup.of hd
      rw [map_add, map_add, map_nsmul, map_nsmul] at hof
      rw [smul_sub, ← add_sub_assoc, hof]
      abel⟩
    refine ⟨d, GrothendieckAddGroup.of_injective ?_⟩
    rw [map_add, hd]
    abel
  · intro h x ⟨c, hc⟩
    obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
    have hdiv : ∀ n : ℕ, 0 < n → ∃ d : M, c + n • a = n • b + d := fun n hn ↦ by
      obtain ⟨d, hd⟩ := hc n hn
      refine ⟨d, GrothendieckAddGroup.of_injective ?_⟩
      rw [map_add, map_add, map_nsmul, map_nsmul, hd, smul_sub]
      abel
    obtain ⟨d, hd⟩ := h a b ⟨c, hdiv⟩
    refine ⟨d, ?_⟩
    rw [GrothendieckAddGroup.of_injective.eq_iff.mpr hd, map_add]
    abel

/-- An additive submonoid `S` of an abelian group `G` is completely integrally closed if and only
if every element of `AddSubgroup.closure S` admitting a conductor in `S` belongs to `S`. -/
theorem AddSubmonoid.isCompletelyIntegrallyClosedAddMonoid_iff {G : Type*} [AddCommGroup G]
    (S : AddSubmonoid G) :
    IsCompletelyIntegrallyClosedAddMonoid S ↔
      ∀ x ∈ AddSubgroup.closure (S : Set G),
        (∃ c ∈ S, ∀ n : ℕ, 0 < n → c + n • x ∈ S) → x ∈ S := by
  rw [_root_.isCompletelyIntegrallyClosedAddMonoid_iff]
  constructor
  · intro h x hx_cl ⟨c, hcS, hc⟩
    let y := S.grothendieckAddGroupEquiv.symm ⟨x, hx_cl⟩
    have hy : y ∈ AddMonoidHom.mrange (GrothendieckAddGroup.of (M := S)) :=
      h y ⟨⟨c, hcS⟩, fun n hn ↦ by
        rw [S.grothendieckAddGroupEquiv_mem_mrange_iff, map_add, map_nsmul,
          S.grothendieckAddGroupEquiv_of]
        simpa [y] using hc n hn⟩
    simpa [y] using S.grothendieckAddGroupEquiv_mem_mrange_iff.mp hy
  · intro h y ⟨c, hc⟩
    rw [S.grothendieckAddGroupEquiv_mem_mrange_iff]
    refine h _ (S.grothendieckAddGroupEquiv y).2 ⟨c.1, c.2, fun n hn ↦ ?_⟩
    have hmem := S.grothendieckAddGroupEquiv_mem_mrange_iff.mp (hc n hn)
    rw [map_add, map_nsmul, S.grothendieckAddGroupEquiv_of] at hmem
    simpa using hmem

private lemma grothendieck_addLift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (m : M) : GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m :=
  DFunLike.congr_fun ((GrothendieckAddGroup.lift_symm_apply _).symm.trans
    (GrothendieckAddGroup.lift.symm_apply_apply f)) m

private lemma grothendieck_addHom_ext {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {f g : GrothendieckAddGroup M →+ G}
    (h : ∀ m : M, f (GrothendieckAddGroup.of m) = g (GrothendieckAddGroup.of m)) : f = g :=
  GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext h)

private noncomputable def grothendieckAddCongr {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) : GrothendieckAddGroup M ≃+ GrothendieckAddGroup N :=
  AddMonoidHom.toAddEquiv
    (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp e.toAddMonoidHom))
    (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp e.symm.toAddMonoidHom))
    (grothendieck_addHom_ext fun m ↦ by
      rw [AddMonoidHom.comp_apply, grothendieck_addLift_of, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, grothendieck_addLift_of, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, e.symm_apply_apply, AddMonoidHom.id_apply])
    (grothendieck_addHom_ext fun n ↦ by
      rw [AddMonoidHom.comp_apply, grothendieck_addLift_of, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, grothendieck_addLift_of, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, e.apply_symm_apply, AddMonoidHom.id_apply])

private lemma grothendieckAddCongr_mem_mrange_iff {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] (e : M ≃+ N) {x : GrothendieckAddGroup M} :
    grothendieckAddCongr e x ∈ AddMonoidHom.mrange (GrothendieckAddGroup.of (M := N)) ↔
      x ∈ AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨e.symm n, (grothendieckAddCongr e).injective ?_⟩
    rw [← hn]
    change GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp e.toAddMonoidHom)
      (GrothendieckAddGroup.of (e.symm n)) = GrothendieckAddGroup.of n
    rw [grothendieck_addLift_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      e.apply_symm_apply]
  · rintro ⟨m, rfl⟩
    refine ⟨e m, ?_⟩
    change GrothendieckAddGroup.of (e m) =
      GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp e.toAddMonoidHom)
        (GrothendieckAddGroup.of m)
    rw [grothendieck_addLift_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

/-- Additive monoid equivalences preserve complete integral closedness. -/
theorem AddEquiv.isCompletelyIntegrallyClosedAddMonoid_iff {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] (e : M ≃+ N) :
    IsCompletelyIntegrallyClosedAddMonoid M ↔ IsCompletelyIntegrallyClosedAddMonoid N := by
  rw [_root_.isCompletelyIntegrallyClosedAddMonoid_iff M,
    _root_.isCompletelyIntegrallyClosedAddMonoid_iff N]
  refine ⟨fun h y ⟨c, hc⟩ ↦ ?_, fun h x ⟨c, hc⟩ ↦ ?_⟩
  · rw [← grothendieckAddCongr_mem_mrange_iff e.symm]
    refine h (grothendieckAddCongr e.symm y) ⟨e.symm c, fun n hn ↦ ?_⟩
    have hmem : grothendieckAddCongr e.symm (GrothendieckAddGroup.of c + n • y) ∈
        AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) :=
      (grothendieckAddCongr_mem_mrange_iff e.symm).mpr (hc n hn)
    have hof : grothendieckAddCongr e.symm (GrothendieckAddGroup.of c) =
        GrothendieckAddGroup.of (e.symm c) := by
      change GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp e.symm.toAddMonoidHom)
        (GrothendieckAddGroup.of c) = _
      rw [grothendieck_addLift_of]; rfl
    rwa [map_add, map_nsmul, hof] at hmem
  · rw [← grothendieckAddCongr_mem_mrange_iff e]
    refine h (grothendieckAddCongr e x) ⟨e c, fun n hn ↦ ?_⟩
    have hmem : grothendieckAddCongr e (GrothendieckAddGroup.of c + n • x) ∈
        AddMonoidHom.mrange (GrothendieckAddGroup.of (M := N)) :=
      (grothendieckAddCongr_mem_mrange_iff e).mpr (hc n hn)
    have hof : grothendieckAddCongr e (GrothendieckAddGroup.of c) =
        GrothendieckAddGroup.of (e c) := by
      change GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp e.toAddMonoidHom)
        (GrothendieckAddGroup.of c) = _
      rw [grothendieck_addLift_of]; rfl
    rwa [map_add, map_nsmul, hof] at hmem

/-- Every additive commutative group is completely integrally closed. -/
instance AddCommGroup.instIsCompletelyIntegrallyClosedAddMonoid (G : Type*) [AddCommGroup G] :
    IsCompletelyIntegrallyClosedAddMonoid G where
  completeIntegralClosure_le x _ := by
    obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
    exact ⟨a - b, by rw [map_sub]⟩

/-- The natural numbers `ℕ` form a completely integrally closed additive monoid. -/
instance Nat.instIsCompletelyIntegrallyClosedAddMonoid :
    IsCompletelyIntegrallyClosedAddMonoid ℕ := by
  rw [isCompletelyIntegrallyClosedAddMonoid_iff_of_isCancelAdd]
  intro a b ⟨c, hc⟩
  have hle : b ≤ a := by
    by_contra hlt
    have hab : a + 1 ≤ b := by omega
    obtain ⟨d, hd⟩ := hc (c + 1) (Nat.succ_pos c)
    have h1 : (c + 1) • a + (c + 1) ≤ (c + 1) • b := by
      rw [smul_eq_mul, smul_eq_mul]
      nlinarith
    omega
  exact ⟨a - b, (add_sub_of_le hle).symm⟩

private lemma frobenius_coin_nonneg {a b : ℕ} (hcop : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    {m : ℕ} (hm : a * b ≤ m) : ∃ u v : ℕ, u * a + v * b = m := by
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop, Nat.cast_one] at h
    exact h.symm
  let x₀ : ℤ := (m : ℤ) * Nat.gcdA a b
  let y₀ : ℤ := (m : ℤ) * Nat.gcdB a b
  have hxy : x₀ * a + y₀ * b = m := by
    calc
      x₀ * a + y₀ * b = (m : ℤ) * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by ring
      _ = m := by rw [hbez, mul_one]
  let q₀ : ℤ := y₀ / a
  let v₀ : ℤ := y₀ % a
  let u₀ : ℤ := x₀ + q₀ * b
  have haZ : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hv_nonneg : 0 ≤ v₀ := Int.emod_nonneg y₀ haZ.ne'
  have hv_lt : v₀ < a := Int.emod_lt_of_pos y₀ haZ
  have hdiv : y₀ = q₀ * a + v₀ := by
    change y₀ = (y₀ / a) * a + y₀ % a
    rw [mul_comm]
    exact (Int.mul_ediv_add_emod y₀ a).symm
  have huv : u₀ * a + v₀ * b = m := by
    calc
      u₀ * a + v₀ * b = x₀ * a + (q₀ * a + v₀) * b := by ring
      _ = x₀ * a + y₀ * b := by rw [← hdiv]
      _ = m := hxy
  have hu_nonneg : 0 ≤ u₀ := by
    have hvb : v₀ * b < a * b := mul_lt_mul_of_pos_right hv_lt (Int.natCast_pos.mpr hb)
    have hmZ : (a : ℤ) * b ≤ m := by exact_mod_cast hm
    have hpos : 0 < u₀ * a := by linarith
    exact le_of_lt (pos_of_mul_pos_left hpos haZ.le)
  refine ⟨u₀.toNat, v₀.toNat, ?_⟩
  zify
  rw [Int.toNat_of_nonneg hu_nonneg, Int.toNat_of_nonneg hv_nonneg]
  exact huv

/-- For any additive submonoid `M` of `ℚ≥0` (viewed as `M : AddSubmonoid ℚ` with `∀ x ∈ M, 0 ≤ x`),
the complete integral closure of `M` inside `GrothendieckAddGroup M` corresponds under
`M.grothendieckAddGroupEquiv` precisely to the nonnegative elements of `AddSubgroup.closure M`. -/
theorem AddSubmonoid.mem_completeIntegralClosure_iff_nonneg (M : AddSubmonoid ℚ)
    (hM : ∀ x ∈ M, (0 : ℚ) ≤ x) (x : GrothendieckAddGroup M) :
    x ∈ AddCommMonoid.completeIntegralClosure M ↔
      (0 : ℚ) ≤ ((M.grothendieckAddGroupEquiv x : AddSubgroup.closure (M : Set ℚ)) : ℚ) := by
  let q : ℚ := ((M.grothendieckAddGroupEquiv x : AddSubgroup.closure (M : Set ℚ)) : ℚ)
  change x ∈ AddCommMonoid.completeIntegralClosure M ↔ 0 ≤ q
  constructor
  · rintro ⟨c, hc⟩
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ := exists_nat_gt ((c : ℚ) / (-q))
    have hn_pos : 0 < n := by
      have hnonneg : 0 ≤ (c : ℚ) / (-q) := div_nonneg (hM c.1 c.2) (neg_pos.mpr hneg).le
      exact_mod_cast lt_of_le_of_lt hnonneg hn
    have hmem : ((M.grothendieckAddGroupEquiv (GrothendieckAddGroup.of c + n • x) :
        AddSubgroup.closure (M : Set ℚ)) : ℚ) ∈ M :=
      M.grothendieckAddGroupEquiv_mem_mrange_iff.mp (hc n hn_pos)
    rw [map_add, map_nsmul, M.grothendieckAddGroupEquiv_of, AddSubgroup.coe_add,
      AddSubmonoidClass.coe_nsmul, M.coe_toGroupClosure, nsmul_eq_mul] at hmem
    have hnonneg := hM _ hmem
    have hlt : (c : ℚ) < (n : ℚ) * (-q) := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
    change 0 ≤ (c : ℚ) + (n : ℚ) * q at hnonneg
    linarith
  · intro hq
    rcases eq_or_lt_of_le hq with h0 | hpos
    · have hq0 : M.grothendieckAddGroupEquiv x = 0 := Subtype.ext h0.symm
      have hx0 : x = 0 := M.grothendieckAddGroupEquiv.injective (hq0.trans (map_zero _).symm)
      rw [hx0]
      exact (AddCommMonoid.completeIntegralClosure M).zero_mem
    · obtain ⟨a, b, hab⟩ := M.mem_groupClosure_iff.mp (M.grothendieckAddGroupEquiv x).2
      have hab' : q = (a : ℚ) - (b : ℚ) := hab
      have ha_nn : 0 ≤ (a : ℚ) := hM a.1 a.2
      have hb_nn : 0 ≤ (b : ℚ) := hM b.1 b.2
      by_cases hb0 : (b : ℚ) = 0
      · have hq_mem : q ∈ M := by rw [hab', hb0, sub_zero]; exact a.2
        have hx_mem : x ∈ AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) :=
          M.grothendieckAddGroupEquiv_mem_mrange_iff.mpr hq_mem
        exact AddCommMonoid.mrange_of_le_completeIntegralClosure M hx_mem
      · have hb_pos : 0 < (b : ℚ) := lt_of_le_of_ne hb_nn (Ne.symm hb0)
        let D : ℕ := a.1.den * b.1.den
        have hD_pos : 0 < D := Nat.mul_pos a.1.pos b.1.pos
        have ha_num_nn : 0 ≤ a.1.num := Rat.num_nonneg.mpr ha_nn
        have hb_num_pos : 0 < b.1.num := Rat.num_pos.mpr hb_pos
        let A : ℕ := a.1.num.toNat * b.1.den
        let B : ℕ := b.1.num.toNat * a.1.den
        have hA_eq : (a : ℚ) = (A : ℚ) / D := by
          have ha_num : (a.1.num.toNat : ℚ) = (a.1.num : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg ha_num_nn
          simp only [A, D, Nat.cast_mul, ha_num]
          rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr b.1.den_nz), Rat.num_div_den]
        have hB_eq : (b : ℚ) = (B : ℚ) / D := by
          have hb_num : (b.1.num.toNat : ℚ) = (b.1.num : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg hb_num_pos.le
          simp only [B, D, Nat.cast_mul, hb_num]
          rw [mul_comm (b.1.num : ℚ), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr a.1.den_nz),
            Rat.num_div_den]
        have hB_pos : 0 < B := Nat.mul_pos (Int.lt_toNat.mpr hb_num_pos) a.1.pos
        have hBA : B < A := by
          have hlt : (B : ℚ) / D < (A : ℚ) / D := by rw [← hB_eq, ← hA_eq]; linarith
          exact_mod_cast (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hD_pos)).mp hlt
        let g := Nat.gcd A B
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right A hB_pos
        let A' := A / g
        let B' := B / g
        have hAg : A = A' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left A B)).symm
        have hBg : B = B' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right A B)).symm
        have hcop : Nat.Coprime A' B' := Nat.coprime_div_gcd_div_gcd hg_pos
        have hB'_pos : 0 < B' := by
          by_contra h0
          have hB'0 : B' = 0 := Nat.eq_zero_of_not_pos h0
          rw [hB'0, zero_mul] at hBg
          omega
        have hB'A' : B' < A' := by
          by_contra hle
          have h1 : A' ≤ B' := Nat.le_of_not_lt hle
          have h2 : A ≤ B := by rw [hAg, hBg]; exact Nat.mul_le_mul_right g h1
          omega
        have hA'_pos : 0 < A' := lt_trans hB'_pos hB'A'
        let δ : ℚ := (g : ℚ) / D
        have ha_δ : (a : ℚ) = (A' : ℚ) * δ := by
          rw [hA_eq, hAg, Nat.cast_mul, mul_div_assoc]
        have hb_δ : (b : ℚ) = (B' : ℚ) * δ := by
          rw [hB_eq, hBg, Nat.cast_mul, mul_div_assoc]
        have hq_δ : q = ((A' - B' : ℕ) : ℚ) * δ := by
          rw [hab', ha_δ, hb_δ, Nat.cast_sub hB'A'.le, sub_mul]
        refine ⟨(A' * B') • b, fun n _ ↦ ?_⟩
        rw [M.grothendieckAddGroupEquiv_mem_mrange_iff, map_add M.grothendieckAddGroupEquiv,
          map_nsmul M.grothendieckAddGroupEquiv, M.grothendieckAddGroupEquiv_of,
          AddSubgroup.coe_add, AddSubmonoidClass.coe_nsmul, M.coe_toGroupClosure, nsmul_eq_mul]
        let m : ℕ := A' * B' * B' + n * (A' - B')
        have hm_ge : A' * B' ≤ m := by
          have hmul : A' * B' * 1 ≤ A' * B' * B' := Nat.mul_le_mul_left (A' * B') hB'_pos
          omega
        obtain ⟨u, v, huv⟩ := frobenius_coin_nonneg hcop hA'_pos hB'_pos hm_ge
        have hval : ((((A' * B') • b : M) : ℚ)) + (n : ℚ) * q =
            (((u • a + v • b : M) : ℚ)) := by
          have hsum_nat : (m : ℚ) = (u : ℚ) * A' + (v : ℚ) * B' := by
            exact_mod_cast huv.symm
          calc
            ((((A' * B') • b : M) : ℚ)) + (n : ℚ) * q
                = (A' * B' : ℚ) * (b : ℚ) + (n : ℚ) * q := by
                    rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, Nat.cast_mul]
            _ = (m : ℚ) * δ := by
                  rw [hb_δ, hq_δ]
                  simp only [m, Nat.cast_add, Nat.cast_mul]
                  ring
            _ = ((u : ℚ) * A' + (v : ℚ) * B') * δ := by rw [hsum_nat]
            _ = (u : ℚ) * (A' * δ) + (v : ℚ) * (B' * δ) := by ring
            _ = (u : ℚ) * (a : ℚ) + (v : ℚ) * (b : ℚ) := by rw [← ha_δ, ← hb_δ]
            _ = (((u • a + v • b : M) : ℚ)) := by
                  rw [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul,
                    AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul]
        change ((((A' * B') • b : M) : ℚ)) + (n : ℚ) * q ∈ M
        rw [hval]
        exact (u • a + v • b).2

/-- An additive submonoid `M` of `ℚ≥0` (viewed as `M : AddSubmonoid ℚ` with `∀ x ∈ M, 0 ≤ x`) is
completely integrally closed if and only if `M = AddSubgroup.closure M ∩ ℚ≥0`. -/
theorem AddSubmonoid.isCompletelyIntegrallyClosedAddMonoid_iff_nonneg (M : AddSubmonoid ℚ)
    (hM : ∀ x ∈ M, (0 : ℚ) ≤ x) :
    IsCompletelyIntegrallyClosedAddMonoid M ↔
      ∀ q ∈ AddSubgroup.closure (M : Set ℚ), (0 : ℚ) ≤ q → q ∈ M := by
  rw [_root_.isCompletelyIntegrallyClosedAddMonoid_iff]
  constructor
  · intro h q hq_cl hq_nn
    let x := M.grothendieckAddGroupEquiv.symm ⟨q, hq_cl⟩
    have hx_cic : x ∈ AddCommMonoid.completeIntegralClosure M :=
      (M.mem_completeIntegralClosure_iff_nonneg hM x).mpr (by simpa [x] using hq_nn)
    simpa [x] using M.grothendieckAddGroupEquiv_mem_mrange_iff.mp (h x hx_cic)
  · intro h x hx_cic
    rw [M.grothendieckAddGroupEquiv_mem_mrange_iff]
    exact h _ (M.grothendieckAddGroupEquiv x).2
      ((M.mem_completeIntegralClosure_iff_nonneg hM x).mp hx_cic)
