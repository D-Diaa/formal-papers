module

public import PaperLib.Algebra.Loop.Extension
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Central Extensions, Torsion Centers, and Central Nilpotency of Loops

Reusable theory extending `PaperLib.Algebra.Loop.Extension` with:
- the canonical commutative group structure on the center `Loop.centerGroup` and its torsion
  subgroups `Loop.centerTorsion` / `Loop.centerTorsionSet` (`Z_p(L)`), including elementary abelian
  structure and rank for primes `p`;
- order and cardinality factorization `Nat.card L = Nat.card (Loop.Quotient N hN) * Nat.card N` for
  normal subloops of a loop;
- the upper central series `Loop.upperCentralSeries` (`Z_{(i)}(L)`), monotonicity, normality, the
  quotient identity `Z_{(i+1)}(L) / Z_{(i)}(L) ≃ Z(L / Z_{(i)}(L))`, central nilpotency
  `Loop.IsCentrallyNilpotent`, `Loop.nilpotencyClass`, isomorphism transfer, group compatibility,
  quotient/central-extension permanence, non-triviality of the center of nontrivial nilpotent loops,
  and associativity/commutativity when `|L / Z(L)| ≤ 2`;
- left-associated loop powers `Loop.powLeft` and center/power characterizations for central
  Cartesian extensions `Loop.CartesianExt (Loop.trivialRightAction Q Z) θ`;
- positive and negative `[Nontrivial]` non-associative witnesses (`Loop.LeftBolLoop8` is centrally
  nilpotent of class 2; `Loop.CommLoop6` has trivial center and is not centrally nilpotent).

## Main declarations

- `Loop.subloopLoop`, `Loop.subloopNucleusGroup`, `Loop.centerGroup`, `Loop.centerTorsion`,
  `Loop.centerTorsionSet`, `Loop.centerTorsion_isElemAbelian`, `Loop.centerTorsion_orderOf_dvd`,
  `Loop.natCard_centerTorsion_eq_prime_pow`: subloops, commutative group structure on `center L`,
  `p`-torsion subgroup `Z_p(L)`, and elementary abelian rank characterization.
- `Loop.IsNormalSubloop.quotientProdEquiv`, `Loop.IsNormalSubloop.natCard_eq_quotient_mul`:
  coset bijection and order factorization for normal subloops.
- `Loop.isNormalSubloop_preimage`, `Loop.upperCentralSeries`,
  `Loop.isNormalSubloop_upperCentralSeries`, `Loop.upperCentralSeries_mono`,
  `Loop.upperCentralSeriesSuccQuotientEquivCenter`: preimages of normal subloops and the upper
  central series.
- `Loop.IsCentrallyNilpotent`, `Loop.nilpotencyClass`, `Loop.IsCentrallyNilpotent.of_equiv`,
  `Loop.isCentrallyNilpotent_group_iff`, `Loop.IsCentrallyNilpotent.quotient`,
  `Loop.IsCentrallyNilpotent.of_centralExtension`, `Loop.IsCentrallyNilpotent.nontrivial_center`,
  `Loop.card_quotient_center_le_two_imp_mul_assoc`: central nilpotency, class, permanence, and
  index-2 center-quotient associativity.
- `Loop.powLeft`, `Loop.CartesianExt.mem_center_trivialAction_iff`,
  `Loop.CartesianExt.sec_powLeft_trivialAction`,
  `Loop.CartesianExt.mem_centerTorsionSet_trivialAction_iff`: loop powers and center/torsion
  characterizations in central Cartesian extensions.
- `Loop.LeftBolLoop8.isCentrallyNilpotent`, `Loop.LeftBolLoop8.nilpotencyClass_eq_two`,
  `Loop.CommLoop6.center_eq_singleton`, `Loop.CommLoop6.not_isCentrallyNilpotent`: finite
  `[Nontrivial]` non-associative witnesses.
-/

@[expose] public section

namespace Loop

/-! ### Subloop Loop Instance, Center Group, and Torsion Centers -/

section CenterGroup

variable (L : Type*) [Loop L]

/-- Any subloop `N : Set L` inherits a canonical `Loop` structure from `L`. -/
@[instance_reducible]
def subloopLoop {N : Set L} (hsub : IsSubloop N) : Loop N where
  one := ⟨1, hsub.one_mem⟩
  mul a b := ⟨a.1 * b.1, hsub.mul_mem a.2 b.2⟩
  ldiv a b := ⟨Quasigroup.ldiv a.1 b.1, hsub.ldiv_mem a.2 b.2⟩
  rdiv a b := ⟨Quasigroup.rdiv a.1 b.1, hsub.rdiv_mem a.2 b.2⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_ldiv_cancel a b := Subtype.ext (Quasigroup.mul_ldiv_cancel a.1 b.1)
  ldiv_mul_cancel a b := Subtype.ext (Quasigroup.ldiv_mul_cancel a.1 b.1)
  rdiv_mul_cancel a b := Subtype.ext (Quasigroup.rdiv_mul_cancel a.1 b.1)
  mul_rdiv_cancel a b := Subtype.ext (Quasigroup.mul_rdiv_cancel a.1 b.1)

/-- A subloop `N ⊆ nucleus L` carries a canonical `Group` structure induced by the loop operations
on `L`. -/
@[instance_reducible]
def subloopNucleusGroup {N : Set L} (hsub : IsSubloop N) (hN : N ⊆ nucleus L) : Group N where
  one := ⟨1, hsub.one_mem⟩
  mul a b := ⟨a.1 * b.1, hsub.mul_mem a.2 b.2⟩
  inv a := ⟨leftInv a.1, hsub.rdiv_mem hsub.one_mem a.2⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_assoc a b c := Subtype.ext ((mem_nucleus_iff.mp (hN a.2)).1 b.1 c.1)
  inv_mul_cancel a := Subtype.ext (leftInv_mul a.1)

/-- The center `Loop.center L` carries a canonical `CommGroup` structure with multiplication
inherited from `L`. -/
@[instance_reducible]
def centerGroup : CommGroup (center L) where
  __ := subloopNucleusGroup L isSubloop_center (fun _ hx ↦ hx.1)
  mul_comm a b := Subtype.ext (a.2.2 b.1)

@[simp] theorem coe_one_centerGroup :
    ((@OfNat.ofNat (center L) 1 (@One.toOfNat1 _ (centerGroup L).toOne) : center L) : L) = 1 :=
  rfl

@[simp] theorem coe_mul_centerGroup (a b : center L) :
    ((@HMul.hMul _ _ _ (@instHMul _ (centerGroup L).toMul) a b : center L) : L) = a.1 * b.1 := rfl

@[simp] theorem coe_inv_centerGroup (a : center L) :
    ((@Inv.inv _ (centerGroup L).toInv a : center L) : L) = leftInv a.1 := rfl

/-- Left-associated `n`-th power of an element `x` in an arbitrary loop `L`. -/
def powLeft (x : L) : ℕ → L
  | 0 => 1
  | n + 1 => powLeft x n * x

@[simp, grind =] theorem powLeft_zero (x : L) : powLeft L x 0 = 1 := rfl

@[simp, grind =] theorem powLeft_succ (x : L) (n : ℕ) :
    powLeft L x (n + 1) = powLeft L x n * x := rfl

@[grind =] theorem powLeft_one (x : L) : powLeft L x 1 = x := one_mul x

/-- For any `z ∈ center L`, left-associated loop powers `powLeft L z k` agree with group powers in
`Loop.centerGroup L`. -/
@[simp] theorem coe_pow_centerGroup (z : center L) (k : ℕ) :
    let _ := centerGroup L
    ((z ^ k : center L) : L) = powLeft L z.1 k := by
  intro _
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, coe_mul_centerGroup, ih]; rfl

/-- The `p`-torsion subgroup `Z_p(L) = {z ∈ center L | z ^ p = 1}` inside `Loop.centerGroup L`. -/
def centerTorsion (p : ℕ) : @Subgroup (center L) (centerGroup L).toGroup :=
  let _ := centerGroup L
  { carrier := {z : center L | z ^ p = 1}
    one_mem' := one_pow p
    mul_mem' := fun {a b} ha hb ↦ by
      change (a * b) ^ p = 1
      rw [mul_pow, ha, hb, one_mul]
    inv_mem' := fun {a} ha ↦ by
      change a⁻¹ ^ p = 1
      rw [inv_pow, ha, inv_one] }

@[simp] theorem mem_centerTorsion_iff {p : ℕ} {z : center L} :
    z ∈ centerTorsion L p ↔ powLeft L z.1 p = 1 := by
  let _ := centerGroup L
  change z ^ p = (1 : center L) ↔ powLeft L z.1 p = 1
  rw [Subtype.ext_iff, coe_pow_centerGroup]
  rfl

/-- The `p`-torsion center `Z_p(L)` viewed as a subset `{z : L | z ∈ center L ∧ powLeft z p = 1}`
of `L`. -/
def centerTorsionSet (p : ℕ) : Set L :=
  {z : L | z ∈ center L ∧ powLeft L z p = 1}

@[simp, grind =] theorem mem_centerTorsionSet_iff {p : ℕ} {z : L} :
    z ∈ centerTorsionSet L p ↔ z ∈ center L ∧ powLeft L z p = 1 := Iff.rfl

theorem mem_centerTorsionSet_iff_mem_centerTorsion {p : ℕ} {z : L} (hz : z ∈ center L) :
    z ∈ centerTorsionSet L p ↔ (⟨z, hz⟩ : center L) ∈ centerTorsion L p := by
  rw [mem_centerTorsionSet_iff, mem_centerTorsion_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩

theorem centerTorsionSet_subset_center (p : ℕ) : centerTorsionSet L p ⊆ center L :=
  fun _ hz ↦ hz.1

/-- Equivalence between `centerTorsionSet L p` and `centerTorsion L p`. -/
def centerTorsionSetEquiv (p : ℕ) : centerTorsionSet L p ≃ centerTorsion L p where
  toFun z := ⟨⟨z.1, z.2.1⟩, (mem_centerTorsionSet_iff_mem_centerTorsion L z.2.1).mp z.2⟩
  invFun z := ⟨z.1.1, (mem_centerTorsionSet_iff_mem_centerTorsion L z.1.2).mpr z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem natCard_centerTorsionSet_eq (p : ℕ) :
    Nat.card (centerTorsionSet L p) = Nat.card (centerTorsion L p) :=
  Nat.card_congr (centerTorsionSetEquiv L p)

/-- `Loop.centerTorsion L p` is an elementary abelian `p`-subgroup of `Loop.centerGroup L`. -/
theorem centerTorsion_isElemAbelian (p : ℕ) :
    @Subgroup.IsElemAbelian p _ (centerGroup L).toGroup (centerTorsion L p) := by
  let _ := centerGroup L
  refine ⟨inferInstance, fun z hz ↦ Subtype.ext ?_⟩
  rw [coe_pow_centerGroup]
  exact (mem_centerTorsion_iff L).mp hz

/-- `Loop.centerTorsionSet L p` is a subloop of `L`. -/
theorem isSubloop_centerTorsionSet (p : ℕ) : IsSubloop (centerTorsionSet L p) := by
  let _ := centerGroup L
  refine ⟨⟨one_mem_center, ?_⟩, ?_, ?_, ?_⟩
  · have h1 : powLeft L (1 : center L).1 p = 1 :=
      (mem_centerTorsion_iff L).mp (centerTorsion L p).one_mem
    exact h1
  · intro x y hx hy
    have hxy := (centerTorsion L p).mul_mem
      ((mem_centerTorsionSet_iff_mem_centerTorsion L hx.1).mp hx)
      ((mem_centerTorsionSet_iff_mem_centerTorsion L hy.1).mp hy)
    exact (mem_centerTorsionSet_iff_mem_centerTorsion L (mul_mem_center hx.1 hy.1)).mpr hxy
  · intro x y hx hy
    have hmem : Quasigroup.ldiv x y ∈ center L := isSubloop_center.ldiv_mem hx.1 hy.1
    have hinv : (⟨x, hx.1⟩ : center L)⁻¹ * ⟨y, hy.1⟩ = ⟨Quasigroup.ldiv x y, hmem⟩ := by
      apply Subtype.ext
      apply Quasigroup.mul_left_cancel (x := x)
      have hli_mem : leftInv x ∈ center L := by
        simpa only [leftInv_def] using isSubloop_center.rdiv_mem one_mem_center hx.1
      calc x * (leftInv x * y) = (x * leftInv x) * y :=
            ((mem_nucleus_iff.mp hli_mem.1).2.1 x y).symm
        _ = (leftInv x * x) * y := by rw [hx.1.2 (leftInv x)]
        _ = y := by rw [leftInv_mul, one_mul]
        _ = x * Quasigroup.ldiv x y := (Quasigroup.mul_ldiv_cancel x y).symm
    have hsub := (centerTorsion L p).mul_mem
      ((centerTorsion L p).inv_mem ((mem_centerTorsionSet_iff_mem_centerTorsion L hx.1).mp hx))
      ((mem_centerTorsionSet_iff_mem_centerTorsion L hy.1).mp hy)
    rw [hinv] at hsub
    exact (mem_centerTorsionSet_iff_mem_centerTorsion L hmem).mpr hsub
  · intro x y hx hy
    have hmem : Quasigroup.rdiv x y ∈ center L := isSubloop_center.rdiv_mem hx.1 hy.1
    have hinv : (⟨x, hx.1⟩ : center L) * (⟨y, hy.1⟩ : center L)⁻¹ =
        ⟨Quasigroup.rdiv x y, hmem⟩ := by
      apply Subtype.ext
      apply Quasigroup.mul_right_cancel (x := y)
      calc (x * leftInv y) * y = x * (leftInv y * y) :=
            (mem_nucleus_iff.mp hy.1.1).2.2 x (leftInv y)
        _ = x := by rw [leftInv_mul, mul_one]
        _ = Quasigroup.rdiv x y * y := (Quasigroup.rdiv_mul_cancel x y).symm
    have hsub := (centerTorsion L p).mul_mem
      ((mem_centerTorsionSet_iff_mem_centerTorsion L hx.1).mp hx)
      ((centerTorsion L p).inv_mem ((mem_centerTorsionSet_iff_mem_centerTorsion L hy.1).mp hy))
    rw [hinv] at hsub
    exact (mem_centerTorsionSet_iff_mem_centerTorsion L hmem).mpr hsub

/-- `Loop.centerTorsionSet L p` is a normal subloop of `L`. -/
theorem isNormalSubloop_centerTorsionSet (p : ℕ) : IsNormalSubloop (centerTorsionSet L p) :=
  isNormalSubloop_of_subset_center (isSubloop_centerTorsionSet L p)
    (centerTorsionSet_subset_center L p)

/-- Every element of `Loop.centerTorsion L p` has finite order dividing `p`. -/
theorem centerTorsion_orderOf_dvd (p : ℕ) :
    ∀ z : centerTorsion L p, @orderOf _ (centerGroup L).toGroup.toMonoid (z : center L) ∣ p := by
  let _ := centerGroup L
  intro z
  exact orderOf_dvd_of_pow_eq_one ((centerTorsion_isElemAbelian L p).pow_eq_one z.2)

/-- For a prime `p` and finite center torsion `centerTorsion L p`, its cardinality is
`p ^ rank`. -/
theorem natCard_centerTorsion_eq_prime_pow {p : ℕ} [Fact p.Prime]
    [Finite (centerTorsion L p)] :
    ∃ d : ℕ, Nat.card (centerTorsion L p) = p ^ d := by
  let _ := centerGroup L
  exact ⟨(centerTorsion L p).elemAbelianRank p (centerTorsion_isElemAbelian L p),
    (centerTorsion_isElemAbelian L p).natCard_eq_pow_elemAbelianRank⟩

end CenterGroup

section CenterMap

private theorem map_mem_center {A B : Type*} [Loop A] [Loop B] (f : A ≃* B) {x : A}
    (hx : x ∈ center A) : f x ∈ center B := by
  have hxn := mem_nucleus_iff.mp hx.1
  refine ⟨mem_nucleus_iff.mpr ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩, fun u ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := f.surjective u; obtain ⟨z, rfl⟩ := f.surjective v
    simp only [← map_mul]; rw [hxn.1]
  · obtain ⟨y, rfl⟩ := f.surjective u; obtain ⟨z, rfl⟩ := f.surjective v
    simp only [← map_mul]; rw [hxn.2.1]
  · obtain ⟨y, rfl⟩ := f.surjective u; obtain ⟨z, rfl⟩ := f.surjective v
    simp only [← map_mul]; rw [hxn.2.2]
  · obtain ⟨y, rfl⟩ := f.surjective u; simp only [← map_mul]; rw [hx.2]

/-- Any loop isomorphism `e : L₁ ≃* L₂` sends `center L₁` onto `center L₂`. -/
theorem map_mem_center_iff {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] (e : L₁ ≃* L₂) (a : L₁) :
    e a ∈ center L₂ ↔ a ∈ center L₁ :=
  ⟨fun h ↦ by simpa only [MulEquiv.symm_apply_apply] using map_mem_center e.symm h,
    map_mem_center e⟩

/-- Any loop homomorphism preserves `Loop.powLeft`. -/
@[simp, grind =] theorem map_powLeft {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] (f : L₁ →* L₂)
    (x : L₁) (k : ℕ) : f (powLeft L₁ x k) = powLeft L₂ (f x) k := by
  induction k with
  | zero => exact map_one f
  | succ k ih => rw [powLeft_succ, map_mul, ih, powLeft_succ]

/-- Any loop isomorphism `e : L₁ ≃* L₂` preserves membership in `centerTorsionSet`. -/
theorem map_mem_centerTorsionSet_iff {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] (e : L₁ ≃* L₂)
    (p : ℕ) (a : L₁) : e a ∈ centerTorsionSet L₂ p ↔ a ∈ centerTorsionSet L₁ p := by
  rw [mem_centerTorsionSet_iff, mem_centerTorsionSet_iff, map_mem_center_iff]
  refine and_congr_right fun _ ↦ ?_
  have h1 : powLeft L₂ (e a) p = e (powLeft L₁ a p) := (map_powLeft e.toMonoidHom a p).symm
  rw [h1, ← map_one e]
  exact e.apply_eq_iff_eq

/-- A loop isomorphism `e : L₁ ≃* L₂` restricts to a group isomorphism
`center L₁ ≃* center L₂`. -/
def centerGroupEquiv {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] (e : L₁ ≃* L₂) :
    @MulEquiv (center L₁) (center L₂) (centerGroup L₁).toMul (centerGroup L₂).toMul :=
  let _ := centerGroup L₁
  let _ := centerGroup L₂
  { toFun := fun a ↦ ⟨e a.1, (map_mem_center_iff e a.1).mpr a.2⟩
    invFun := fun b ↦ ⟨e.symm b.1, (map_mem_center_iff e.symm b.1).mpr b.2⟩
    left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
    right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1)
    map_mul' := fun a b ↦ Subtype.ext (map_mul e a.1 b.1) }

@[simp, grind =] theorem centerGroupEquiv_apply {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
    (e : L₁ ≃* L₂) (a : center L₁) :
    ((centerGroupEquiv e a : center L₂) : L₂) = e a.1 := rfl

/-- A loop isomorphism `e : L₁ ≃* L₂` induces a group isomorphism on `p`-torsion centers
`centerTorsion L₁ p ≃* centerTorsion L₂ p`. -/
def centerTorsionEquiv {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] (e : L₁ ≃* L₂) (p : ℕ) :
    let _ := centerGroup L₁
    let _ := centerGroup L₂
    centerTorsion L₁ p ≃* centerTorsion L₂ p :=
  let _ := centerGroup L₁
  let _ := centerGroup L₂
  { toFun := fun a ↦ ⟨centerGroupEquiv e a.1, by
      rw [mem_centerTorsion_iff, centerGroupEquiv_apply]
      have hpow : powLeft L₂ (e a.1.1) p = e (powLeft L₁ a.1.1 p) :=
        (map_powLeft e.toMonoidHom a.1.1 p).symm
      rw [hpow, (mem_centerTorsion_iff L₁).mp a.2, map_one]⟩
    invFun := fun b ↦ ⟨(centerGroupEquiv e).symm b.1, by
      rw [mem_centerTorsion_iff]
      change powLeft L₁ (e.symm b.1.1) p = 1
      have hpow : powLeft L₁ (e.symm b.1.1) p = e.symm (powLeft L₂ b.1.1 p) :=
        (map_powLeft e.symm.toMonoidHom b.1.1 p).symm
      rw [hpow, (mem_centerTorsion_iff L₂).mp b.2, map_one]⟩
    left_inv := fun a ↦ Subtype.ext ((centerGroupEquiv e).symm_apply_apply a.1)
    right_inv := fun b ↦ Subtype.ext ((centerGroupEquiv e).apply_symm_apply b.1)
    map_mul' := fun a b ↦ Subtype.ext (map_mul (centerGroupEquiv e) a.1 b.1) }

@[simp, grind =] theorem centerTorsionEquiv_apply {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
    (e : L₁ ≃* L₂) (p : ℕ) (a : centerTorsion L₁ p) :
    (((centerTorsionEquiv e p a : centerTorsion L₂ p) : center L₂) : L₂) = e a.1.1 := by
  change ((centerGroupEquiv e a.1 : center L₂) : L₂) = e a.1.1
  exact centerGroupEquiv_apply e a.1

end CenterMap

/-! ### Normal Subloop Order Factorization -/

section LagrangeNormal

variable {L : Type*} [Loop L]

/-- Coset decomposition equivalence `L ≃ Loop.Quotient N hN × N` for any normal subloop `N` of a
loop `L`, obtained by fixing a section of the quotient projection. -/
noncomputable def IsNormalSubloop.quotientProdEquiv {N : Set L} (hN : IsNormalSubloop N) :
    L ≃ Quotient N hN × N := by
  classical
  let s : Quotient N hN → L := _root_.Quotient.out
  have hs : ∀ q : Quotient N hN, Quotient.mk' hN (s q) = q := _root_.Quotient.out_eq
  refine
    { toFun := fun x ↦
        (Quotient.mk' hN x,
          ⟨Quasigroup.ldiv (s (Quotient.mk' hN x)) x, by
            rw [← Quotient.mk'_eq_mk'_iff hN, hs]⟩)
      invFun := fun qn ↦ s qn.1 * qn.2.1
      left_inv := fun x ↦ Quasigroup.mul_ldiv_cancel _ x
      right_inv := fun ⟨q, n, hn⟩ ↦ ?_ }
  have hmk : Quotient.mk' hN (s q * n) = q := by
    rw [map_mul, hs, (Quotient.mk'_eq_one_iff hN).mpr hn, mul_one]
  refine Prod.ext hmk (Subtype.ext ?_)
  dsimp only
  rw [hmk]
  exact Quasigroup.ldiv_mul_cancel (s q) n

/-- For any normal subloop `N` of a loop `L`, `Nat.card L = Nat.card (Loop.Quotient N hN) *
Nat.card N`. -/
theorem IsNormalSubloop.natCard_eq_quotient_mul {N : Set L} (hN : IsNormalSubloop N) :
    Nat.card L = Nat.card (Quotient N hN) * Nat.card N := by
  rw [Nat.card_congr hN.quotientProdEquiv, Nat.card_prod]

/-- For a normal subloop `N` of a finite loop `L`, `Nat.card N ∣ Nat.card L`. -/
theorem IsNormalSubloop.natCard_dvd {N : Set L} (hN : IsNormalSubloop N) :
    Nat.card N ∣ Nat.card L :=
  ⟨Nat.card (Quotient N hN), by rw [hN.natCard_eq_quotient_mul, mul_comm]⟩

/-- For a normal subloop `N` of a finite loop `L`, `Nat.card (Loop.Quotient N hN) ∣ Nat.card L`. -/
theorem IsNormalSubloop.natCard_quotient_dvd {N : Set L} (hN : IsNormalSubloop N) :
    Nat.card (Quotient N hN) ∣ Nat.card L :=
  ⟨Nat.card N, hN.natCard_eq_quotient_mul⟩

/-- Quotient of a loop `L` by a normal subloop `N` transfers across a multiplicative equivalence
carrying `N` onto `M`. -/
def Quotient.congr {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] {N₁ : Set L₁} (hN₁ : IsNormalSubloop N₁)
    {N₂ : Set L₂} (hN₂ : IsNormalSubloop N₂) (e : L₁ ≃* L₂) (he : e '' N₁ = N₂) :
    Quotient N₁ hN₁ ≃* Quotient N₂ hN₂ :=
  let φ : Quotient N₁ hN₁ →* Quotient N₂ hN₂ :=
    Quotient.lift hN₁ ((Quotient.mk' hN₂).comp e.toMonoidHom) fun n hn ↦ by
      change Quotient.mk' hN₂ (e n) = 1
      rw [Quotient.mk'_eq_one_iff, ← he]
      exact ⟨n, hn, rfl⟩
  let ψ : Quotient N₂ hN₂ →* Quotient N₁ hN₁ :=
    Quotient.lift hN₂ ((Quotient.mk' hN₁).comp e.symm.toMonoidHom) fun n hn ↦ by
      change Quotient.mk' hN₁ (e.symm n) = 1
      rw [Quotient.mk'_eq_one_iff]
      rw [← he] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      simpa only [MulEquiv.symm_apply_apply] using hm
  { toFun := φ
    invFun := ψ
    left_inv := Quotient.ind hN₁ fun x ↦ by
      simp only [φ, ψ, Quotient.lift_mk', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
    right_inv := Quotient.ind hN₂ fun y ↦ by
      simp only [φ, ψ, Quotient.lift_mk', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply]
    map_mul' := map_mul φ }

@[simp] theorem Quotient.congr_mk' {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] {N₁ : Set L₁}
    (hN₁ : IsNormalSubloop N₁) {N₂ : Set L₂} (hN₂ : IsNormalSubloop N₂) (e : L₁ ≃* L₂)
    (he : e '' N₁ = N₂) (x : L₁) :
    Quotient.congr hN₁ hN₂ e he (Quotient.mk' hN₁ x) = Quotient.mk' hN₂ (e x) := rfl

end LagrangeNormal

/-! ### Preimage of Normal Subloops and the Upper Central Series -/

section UpperCentralSeries

variable {L Q : Type*} [Loop L] [Loop Q]

/-- The preimage of a subloop under a loop homomorphism is a subloop. -/
theorem isSubloop_preimage (f : L →* Q) {K : Set Q} (hK : IsSubloop K) :
    IsSubloop (f ⁻¹' K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change f 1 ∈ K; rw [map_one]; exact hK.one_mem
  · intro x y hx hy; change f (x * y) ∈ K; rw [map_mul]; exact hK.mul_mem hx hy
  · intro x y hx hy; change f (Quasigroup.ldiv x y) ∈ K; rw [map_ldiv]; exact hK.ldiv_mem hx hy
  · intro x y hx hy; change f (Quasigroup.rdiv x y) ∈ K; rw [map_rdiv]; exact hK.rdiv_mem hx hy

/-- The preimage of a normal subloop under any loop homomorphism is a normal subloop. -/
theorem isNormalSubloop_preimage (f : L →* Q) {K : Set Q} (hK : IsNormalSubloop K) :
    IsNormalSubloop (f ⁻¹' K) := by
  refine isNormalSubloop_iff_generators.mpr ⟨isSubloop_preimage f hK.1, ?_, ?_, ?_⟩
  · intro x y n
    change f (leftInnerPerm x y n) ∈ K ↔ f n ∈ K
    rw [map_leftInnerPerm]
    exact hK.apply_mem_iff (leftInnerPerm_mem_innerMappingGroup (f x) (f y)) (f n)
  · intro x y n
    change f (rightInnerPerm x y n) ∈ K ↔ f n ∈ K
    rw [map_rightInnerPerm]
    exact hK.apply_mem_iff (rightInnerPerm_mem_innerMappingGroup (f x) (f y)) (f n)
  · intro x n
    change f (conjInnerPerm x n) ∈ K ↔ f n ∈ K
    rw [map_conjInnerPerm]
    exact hK.apply_mem_iff (conjInnerPerm_mem_innerMappingGroup (f x)) (f n)

/-- If a normal subloop `K` of `L` is contained in a subloop `N`, then `{x : N | x.1 ∈ K}` is a
normal subloop of `N` equipped with `Loop.subloopLoop`. -/
theorem isNormalSubloop_subtype_preimage {K N : Set L} (hK : IsNormalSubloop K)
    (hN : IsSubloop N) :
    @IsNormalSubloop N (subloopLoop L hN) {x : N | x.1 ∈ K} := by
  let _ := subloopLoop L hN
  let inc : N →* L :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact isNormalSubloop_preimage inc hK

variable (L)

/-- Bundled upper central series `Z_{(i)}(L)` together with normality proofs:
`Z_{(0)}(L) = {1}` and `Z_{(i+1)}(L) = π_i⁻¹(Z(L / Z_{(i)}(L)))`. -/
def upperCentralSeriesAux : ℕ → Σ' N : Set L, IsNormalSubloop N
  | 0 => ⟨{1}, isNormalSubloop_bot⟩
  | n + 1 =>
    let un := upperCentralSeriesAux n
    ⟨Quotient.mk' un.2 ⁻¹' center (Quotient un.1 un.2),
      isNormalSubloop_preimage (Quotient.mk' un.2) isNormalSubloop_center⟩

/-- The `n`-th term `Z_{(n)}(L)` of the upper central series of a loop `L`. -/
def upperCentralSeries (n : ℕ) : Set L :=
  (upperCentralSeriesAux L n).1

/-- Every term `upperCentralSeries L n` is a normal subloop of `L`. -/
theorem isNormalSubloop_upperCentralSeries (n : ℕ) :
    IsNormalSubloop (upperCentralSeries L n) :=
  (upperCentralSeriesAux L n).2

/-- Every term `upperCentralSeries L n` is a subloop of `L`. -/
theorem isSubloop_upperCentralSeries (n : ℕ) : IsSubloop (upperCentralSeries L n) :=
  (isNormalSubloop_upperCentralSeries L n).1

@[simp, grind =] theorem upperCentralSeries_zero :
    upperCentralSeries L 0 = ({1} : Set L) := rfl

/-- Membership in `upperCentralSeries L (n + 1)` via the quotient by `upperCentralSeries L n`. -/
theorem mem_upperCentralSeries_succ_iff {n : ℕ} {x : L} :
    x ∈ upperCentralSeries L (n + 1) ↔
      Quotient.mk' (isNormalSubloop_upperCentralSeries L n) x ∈
        center (Quotient (upperCentralSeries L n) (isNormalSubloop_upperCentralSeries L n)) :=
  Iff.rfl

/-- `upperCentralSeries L 1 = center L`. -/
@[simp, grind =] theorem upperCentralSeries_one :
    upperCentralSeries L 1 = center L := by
  ext x
  rw [mem_upperCentralSeries_succ_iff]
  let hbot := isNormalSubloop_upperCentralSeries L 0
  let π : L →* Quotient (upperCentralSeries L 0) hbot := Quotient.mk' hbot
  have hinj : Function.Injective π := by
    intro a b hab
    have hd : Quasigroup.ldiv a b ∈ ({1} : Set L) := (Quotient.mk'_eq_mk'_iff hbot).mp hab
    rw [Set.mem_singleton_iff, Quasigroup.ldiv_eq_iff, mul_one] at hd
    exact hd
  exact map_mem_center_iff (MulEquiv.ofBijective π ⟨hinj, Quotient.mk'_surjective hbot⟩) x

/-- `upperCentralSeries L n` is monotone in `n`. -/
theorem upperCentralSeries_mono : Monotone (upperCentralSeries L) := by
  refine monotone_nat_of_le_succ fun n x hx ↦ ?_
  rw [mem_upperCentralSeries_succ_iff]
  have h1 : Quotient.mk' (isNormalSubloop_upperCentralSeries L n) x = 1 :=
    (Quotient.mk'_eq_one_iff (isNormalSubloop_upperCentralSeries L n)).mpr hx
  rw [h1]
  exact one_mem_center

/-- The second isomorphism quotient `(Z_{(n+1)}(L) / Z_{(n)}(L))` realized as the range of
`mk'` restricted to `Z_{(n+1)}(L)` coincides with `center (L / Z_{(n)}(L))`. -/
theorem upperCentralSeries_succ_quotient_eq_center (n : ℕ) :
    {q : Quotient (upperCentralSeries L n) (isNormalSubloop_upperCentralSeries L n) |
      ∃ x ∈ upperCentralSeries L (n + 1),
        Quotient.mk' (isNormalSubloop_upperCentralSeries L n) x = q} =
      center (Quotient (upperCentralSeries L n) (isNormalSubloop_upperCentralSeries L n)) := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_upperCentralSeries_succ_iff L).mp hx
  · intro hq
    obtain ⟨x, rfl⟩ := Quotient.mk'_surjective (isNormalSubloop_upperCentralSeries L n) q
    exact ⟨x, (mem_upperCentralSeries_succ_iff L).mpr hq, rfl⟩

/-- The quotient loop `Z_{(n+1)}(L) / Z_{(n)}(L)` is multiplicatively isomorphic to
`center (L / Z_{(n)}(L))` (equipped with its canonical commutative group multiplication). -/
noncomputable def upperCentralSeriesSuccQuotientEquivCenter (n : ℕ) :
    let hN := isNormalSubloop_upperCentralSeries L n
    let hS1 := isSubloop_upperCentralSeries L (n + 1)
    let _ := subloopLoop L hS1
    let hK := isNormalSubloop_subtype_preimage hN hS1
    let _ := centerGroup (Quotient (upperCentralSeries L n) hN)
    Quotient {x : upperCentralSeries L (n + 1) | x.1 ∈ upperCentralSeries L n} hK ≃*
      center (Quotient (upperCentralSeries L n) hN) := by
  intro hN hS1 _ hK _
  let π : upperCentralSeries L (n + 1) →* center (Quotient (upperCentralSeries L n) hN) :=
    { toFun := fun x ↦ ⟨Quotient.mk' hN x.1, (mem_upperCentralSeries_succ_iff L).mp x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
  have hvan : ∀ x ∈ {x : upperCentralSeries L (n + 1) | x.1 ∈ upperCentralSeries L n},
      π x = 1 := fun x hx ↦
    Subtype.ext ((Quotient.mk'_eq_one_iff hN).mpr hx)
  let π_bar := Quotient.lift hK π hvan
  refine MulEquiv.ofBijective π_bar ⟨?_, ?_⟩
  · rw [Quotient.lift_injective_iff]
    intro x hx
    exact (Quotient.mk'_eq_one_iff hN).mp (congrArg Subtype.val hx)
  · rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Quotient.mk'_surjective hN q
    exact ⟨Quotient.mk' hK ⟨x, (mem_upperCentralSeries_succ_iff L).mpr hq⟩, rfl⟩

/-- Under a loop isomorphism `e : L₁ ≃* L₂`, `upperCentralSeries` transports term-by-term:
`e '' upperCentralSeries L₁ n = upperCentralSeries L₂ n`. -/
theorem map_upperCentralSeries {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] (e : L₁ ≃* L₂) (n : ℕ) :
    e '' upperCentralSeries L₁ n = upperCentralSeries L₂ n := by
  induction n with
  | zero =>
    ext y; simp only [upperCentralSeries_zero, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl, rfl⟩; exact map_one e
    · rintro rfl; exact ⟨1, rfl, map_one e⟩
  | succ n ih =>
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_upperCentralSeries_succ_iff] at hx ⊢
      rw [← Quotient.congr_mk' (isNormalSubloop_upperCentralSeries L₁ n)
        (isNormalSubloop_upperCentralSeries L₂ n) e ih x, map_mem_center_iff]
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := e.surjective y
      refine ⟨x, ?_, rfl⟩
      rw [mem_upperCentralSeries_succ_iff] at hy ⊢
      rw [← Quotient.congr_mk' (isNormalSubloop_upperCentralSeries L₁ n)
        (isNormalSubloop_upperCentralSeries L₂ n) e ih x, map_mem_center_iff] at hy
      exact hy

end UpperCentralSeries

/-! ### Central Nilpotency of Loops -/

section CentralNilpotency

/-- A loop `L` is centrally nilpotent if its upper central series reaches `Set.univ` in finitely
many steps. -/
def IsCentrallyNilpotent (L : Type*) [Loop L] : Prop :=
  ∃ n : ℕ, upperCentralSeries L n = Set.univ

@[simp, grind =] theorem isCentrallyNilpotent_iff (L : Type*) [Loop L] :
    IsCentrallyNilpotent L ↔ ∃ n : ℕ, upperCentralSeries L n = Set.univ := Iff.rfl

/-- The central nilpotency class of a loop `L` (the least `n` with `upperCentralSeries L n = univ`,
or `0` when `L` is not centrally nilpotent). -/
noncomputable def nilpotencyClass (L : Type*) [Loop L] : ℕ :=
  sInf {n : ℕ | upperCentralSeries L n = Set.univ}

theorem upperCentralSeries_nilpotencyClass {L : Type*} [Loop L]
    (h : IsCentrallyNilpotent L) :
    upperCentralSeries L (nilpotencyClass L) = Set.univ :=
  Nat.sInf_mem (s := {n : ℕ | upperCentralSeries L n = Set.univ}) h

theorem nilpotencyClass_le_iff {L : Type*} [Loop L] (h : IsCentrallyNilpotent L) {n : ℕ} :
    nilpotencyClass L ≤ n ↔ upperCentralSeries L n = Set.univ := by
  refine ⟨fun hle ↦ Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun hn ↦ Nat.sInf_le hn⟩
  exact upperCentralSeries_mono L hle (upperCentralSeries_nilpotencyClass h ▸ Set.mem_univ x)

theorem nilpotencyClass_eq_zero_iff_subsingleton {L : Type*} [Loop L]
    (h : IsCentrallyNilpotent L) :
    nilpotencyClass L = 0 ↔ Subsingleton L := by
  rw [← Nat.le_zero, nilpotencyClass_le_iff h, upperCentralSeries_zero]
  constructor
  · intro heq; refine ⟨fun a b ↦ ?_⟩
    have ha : a ∈ ({1} : Set L) := heq.symm ▸ Set.mem_univ a
    have hb : b ∈ ({1} : Set L) := heq.symm ▸ Set.mem_univ b
    rw [Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm
  · intro _; ext x; simp [Subsingleton.elim x 1]

/-- Every subsingleton loop is centrally nilpotent of class `0`. -/
theorem isCentrallyNilpotent_of_subsingleton {L : Type*} [Loop L] [Subsingleton L] :
    IsCentrallyNilpotent L :=
  ⟨0, by ext x; simp [Subsingleton.elim x 1]⟩

/-- Central nilpotency transfers across loop isomorphisms. -/
theorem IsCentrallyNilpotent.of_equiv {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
    (h : IsCentrallyNilpotent L₁) (e : L₁ ≃* L₂) : IsCentrallyNilpotent L₂ := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [← map_upperCentralSeries e n, hn, Set.image_univ, e.surjective.range_eq]

/-- Any normal subgroup `N` of a group `G` determines a normal subloop `(N : Set G)` of `G`. -/
theorem isNormalSubloop_of_normalSubgroup {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] : IsNormalSubloop (N : Set G) := by
  have heq : (N : Set G) = {x : G | QuotientGroup.mk' N x = 1} := by
    ext x; simp [QuotientGroup.eq_one_iff]
  rw [heq]; exact isNormalSubloop_ker (QuotientGroup.mk' N)

/-- Quotient of a group `G` by a normal subgroup `N` as a loop is multiplicatively isomorphic to
Mathlib's quotient group `G ⧸ N`. -/
noncomputable def quotientGroupEquiv {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    Quotient (N : Set G) (isNormalSubloop_of_normalSubgroup N) ≃* (G ⧸ N) :=
  let hN := isNormalSubloop_of_normalSubgroup N
  let φ : Quotient (N : Set G) hN →* (G ⧸ N) :=
    Quotient.lift hN (QuotientGroup.mk' N) fun _ hn ↦ (QuotientGroup.eq_one_iff _).mpr hn
  MulEquiv.ofBijective φ ⟨(Quotient.lift_injective_iff hN _ _).mpr fun _ hx ↦
    (QuotientGroup.eq_one_iff _).mp hx,
    fun q ↦ let ⟨x, hx⟩ := QuotientGroup.mk'_surjective N q; ⟨Quotient.mk' hN x, hx⟩⟩

/-- For a group `G`, the loop center `Loop.center G` coincides with `Subgroup.center G`. -/
theorem center_group_eq {G : Type*} [Group G] :
    center G = (Subgroup.center G : Set G) := by
  ext x
  rw [mem_center_iff, mem_nucleus_iff, SetLike.mem_coe, Subgroup.mem_center_iff]
  constructor
  · exact fun h g ↦ (h.2 g).symm
  · intro h
    refine ⟨⟨fun a b ↦ mul_assoc x a b, fun a b ↦ mul_assoc a x b, fun a b ↦ mul_assoc a b x⟩,
      fun g ↦ (h g).symm⟩

/-- For any group `G`, `Loop.upperCentralSeries G n` agrees with
`Subgroup.upperCentralSeries G n`. -/
theorem upperCentralSeries_group_eq {G : Type*} [Group G] (n : ℕ) :
    upperCentralSeries G n = (Subgroup.upperCentralSeries G n : Set G) := by
  induction n with
  | zero =>
    rw [upperCentralSeries_zero, Subgroup.upperCentralSeries_zero]
    rfl
  | succ n ih =>
    have hnorm : (Subgroup.upperCentralSeries G n).Normal := inferInstance
    have hstep : Subgroup.upperCentralSeries G (n + 1) =
        Subgroup.upperCentralSeriesStep (Subgroup.upperCentralSeries G n) := rfl
    rw [hstep, Subgroup.upperCentralSeriesStep_eq_comap_center]
    ext x
    rw [mem_upperCentralSeries_succ_iff, SetLike.mem_coe, Subgroup.mem_comap]
    let e := Quotient.congr (isNormalSubloop_upperCentralSeries G n)
      (isNormalSubloop_of_normalSubgroup (Subgroup.upperCentralSeries G n)) (MulEquiv.refl G)
      (by simpa only [MulEquiv.coe_refl, Set.image_id] using ih)
    let e' := e.trans (quotientGroupEquiv (Subgroup.upperCentralSeries G n))
    have he' : e' (Quotient.mk' (isNormalSubloop_upperCentralSeries G n) x) =
        QuotientGroup.mk' (Subgroup.upperCentralSeries G n) x := rfl
    rw [← he', ← SetLike.mem_coe, ← center_group_eq, map_mem_center_iff]

/-- A group `G` is centrally nilpotent as a loop if and only if it is nilpotent as a group
(`Group.IsNilpotent G`). -/
theorem isCentrallyNilpotent_group_iff {G : Type*} [Group G] :
    IsCentrallyNilpotent G ↔ Group.IsNilpotent G := by
  rw [isCentrallyNilpotent_iff, Group.isNilpotent_iff]
  refine exists_congr fun n ↦ ?_
  rw [upperCentralSeries_group_eq n]
  exact ⟨fun h ↦ Subgroup.ext fun x ↦ by
      have hx : x ∈ (Subgroup.upperCentralSeries G n : Set G) := h ▸ Set.mem_univ x
      exact ⟨fun _ ↦ Subgroup.mem_top x, fun _ ↦ hx⟩,
    fun h ↦ by rw [h, Subgroup.coe_top]⟩

/-- Every quotient of a centrally nilpotent loop by a normal subloop is centrally nilpotent. -/
theorem IsCentrallyNilpotent.quotient {L : Type*} [Loop L] {N : Set L} (hN : IsNormalSubloop N)
    (hL : IsCentrallyNilpotent L) : IsCentrallyNilpotent (Quotient N hN) := by
  have himg : ∀ n : ℕ, Quotient.mk' hN '' upperCentralSeries L n ⊆
      upperCentralSeries (Quotient N hN) n := by
    intro n
    induction n with
    | zero =>
      rintro q ⟨x, hx, rfl⟩
      rw [upperCentralSeries_zero, Set.mem_singleton_iff] at hx
      rw [hx, map_one]
      exact (isSubloop_upperCentralSeries _ 0).one_mem
    | succ n ih =>
      rintro q ⟨x, hx, rfl⟩
      rw [mem_upperCentralSeries_succ_iff] at hx ⊢
      let π : L →* Quotient N hN := Quotient.mk' hN
      let qN := Quotient.mk' (isNormalSubloop_upperCentralSeries (Quotient N hN) n)
      let comp := qN.comp π
      have hvan : ∀ a ∈ upperCentralSeries L n, comp a = 1 := fun a ha ↦ by
        change qN (Quotient.mk' hN a) = 1
        rw [Quotient.mk'_eq_one_iff]
        exact ih ⟨a, ha, rfl⟩
      let φ : Quotient (upperCentralSeries L n) (isNormalSubloop_upperCentralSeries L n) →*
          Quotient (upperCentralSeries (Quotient N hN) n)
            (isNormalSubloop_upperCentralSeries (Quotient N hN) n) :=
        Quotient.lift (isNormalSubloop_upperCentralSeries L n) comp hvan
      have hφ_surj : Function.Surjective φ := fun r ↦ by
        obtain ⟨q', rfl⟩ := Quotient.mk'_surjective _ r
        obtain ⟨y, rfl⟩ := Quotient.mk'_surjective hN q'
        exact ⟨Quotient.mk' (isNormalSubloop_upperCentralSeries L n) y, rfl⟩
      have hmap_center : ∀ z ∈ center (Quotient (upperCentralSeries L n)
          (isNormalSubloop_upperCentralSeries L n)), φ z ∈ center _ := fun z hz ↦ by
        have hzn := mem_nucleus_iff.mp hz.1
        refine ⟨mem_nucleus_iff.mpr ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩, fun u ↦ ?_⟩
        · obtain ⟨a, rfl⟩ := hφ_surj u; obtain ⟨b, rfl⟩ := hφ_surj v
          simp only [← map_mul]; rw [hzn.1]
        · obtain ⟨a, rfl⟩ := hφ_surj u; obtain ⟨b, rfl⟩ := hφ_surj v
          simp only [← map_mul]; rw [hzn.2.1]
        · obtain ⟨a, rfl⟩ := hφ_surj u; obtain ⟨b, rfl⟩ := hφ_surj v
          simp only [← map_mul]; rw [hzn.2.2]
        · obtain ⟨a, rfl⟩ := hφ_surj u; simp only [← map_mul]; rw [hz.2]
      exact hmap_center _ hx
  obtain ⟨n, hn⟩ := hL
  refine ⟨n, Set.eq_univ_iff_forall.mpr fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk'_surjective hN q
  exact himg n ⟨x, hn ▸ Set.mem_univ x, rfl⟩

/-- Any central extension `1 → K → L → Q → 1` of a centrally nilpotent loop `Q` is centrally
nilpotent. -/
theorem IsCentrallyNilpotent.of_centralExtension {K L Q : Type*} [Loop K] [Loop L] [Loop Q]
    {i : K →* L} {p : L →* Q} (hext : IsExtension i p) (hcent : Set.range i ⊆ center L)
    (hQ : IsCentrallyNilpotent Q) : IsCentrallyNilpotent L := by
  have hpre : ∀ n : ℕ, p ⁻¹' upperCentralSeries Q n ⊆ upperCentralSeries L (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [upperCentralSeries_zero, Set.mem_preimage, Set.mem_singleton_iff] at hx
      rw [upperCentralSeries_one]
      exact hcent (hext.mem_range_iff.mpr hx)
    | succ n ih =>
      intro x hx
      rw [Set.mem_preimage, mem_upperCentralSeries_succ_iff] at hx
      rw [mem_upperCentralSeries_succ_iff]
      let πQ := Quotient.mk' (isNormalSubloop_upperCentralSeries Q n)
      have hp_ldiv_mem : ∀ a b : L, (πQ (p a) = πQ (p b)) →
          Quasigroup.ldiv a b ∈ upperCentralSeries L (n + 1) := fun a b hab ↦ by
        apply ih
        change p (Quasigroup.ldiv a b) ∈ upperCentralSeries Q n
        rw [map_ldiv, ← Quotient.mk'_eq_mk'_iff]
        exact hab
      have hxn := mem_nucleus_iff.mp hx.1
      rw [mem_center_iff, mem_nucleus_iff]
      refine ⟨⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩, fun u ↦ ?_⟩
      · obtain ⟨y, rfl⟩ := Quotient.mk'_surjective (isNormalSubloop_upperCentralSeries L (n + 1)) u
        obtain ⟨z, rfl⟩ := Quotient.mk'_surjective (isNormalSubloop_upperCentralSeries L (n + 1)) v
        simp only [← map_mul]
        rw [Quotient.mk'_eq_mk'_iff]
        apply hp_ldiv_mem
        simp only [map_mul]
        exact hxn.1 (πQ (p y)) (πQ (p z))
      · obtain ⟨y, rfl⟩ := Quotient.mk'_surjective (isNormalSubloop_upperCentralSeries L (n + 1)) u
        obtain ⟨z, rfl⟩ := Quotient.mk'_surjective (isNormalSubloop_upperCentralSeries L (n + 1)) v
        simp only [← map_mul]
        rw [Quotient.mk'_eq_mk'_iff]
        apply hp_ldiv_mem
        simp only [map_mul]
        exact hxn.2.1 (πQ (p y)) (πQ (p z))
      · obtain ⟨y, rfl⟩ := Quotient.mk'_surjective (isNormalSubloop_upperCentralSeries L (n + 1)) u
        obtain ⟨z, rfl⟩ := Quotient.mk'_surjective (isNormalSubloop_upperCentralSeries L (n + 1)) v
        simp only [← map_mul]
        rw [Quotient.mk'_eq_mk'_iff]
        apply hp_ldiv_mem
        simp only [map_mul]
        exact hxn.2.2 (πQ (p y)) (πQ (p z))
      · obtain ⟨y, rfl⟩ := Quotient.mk'_surjective (isNormalSubloop_upperCentralSeries L (n + 1)) u
        simp only [← map_mul]
        rw [Quotient.mk'_eq_mk'_iff]
        apply hp_ldiv_mem
        simp only [map_mul]
        exact hx.2 (πQ (p y))
  obtain ⟨n, hn⟩ := hQ
  refine ⟨n + 1, Set.eq_univ_iff_forall.mpr fun x ↦ hpre n ?_⟩
  rw [Set.mem_preimage, hn]
  trivial

/-- Every nontrivial centrally nilpotent loop has a nontrivial center. -/
theorem IsCentrallyNilpotent.nontrivial_center {L : Type*} [Loop L] [Nontrivial L]
    (hL : IsCentrallyNilpotent L) : ∃ z ∈ center L, z ≠ 1 := by
  by_contra hnone
  push Not at hnone
  have hbot : center L = {1} := Set.eq_singleton_iff_unique_mem.mpr ⟨one_mem_center, hnone⟩
  have htriv : ∀ n : ℕ, upperCentralSeries L n = {1} := by
    intro n
    induction n with
    | zero => exact upperCentralSeries_zero L
    | succ n ih =>
      let hN := isNormalSubloop_upperCentralSeries L n
      let π := Quotient.mk' hN
      have hinj : Function.Injective π := by
        intro a b hab
        have hd : Quasigroup.ldiv a b ∈ upperCentralSeries L n :=
          (Quotient.mk'_eq_mk'_iff hN).mp hab
        rw [ih, Set.mem_singleton_iff, Quasigroup.ldiv_eq_iff, mul_one] at hd
        exact hd
      let e := MulEquiv.ofBijective π ⟨hinj, Quotient.mk'_surjective hN⟩
      ext x
      rw [mem_upperCentralSeries_succ_iff, show π x = e x from rfl, map_mem_center_iff e x, hbot]
  obtain ⟨n, hn⟩ := hL
  rw [htriv n] at hn
  obtain ⟨a, ha⟩ := exists_ne (1 : L)
  have hamem : a ∈ ({1} : Set L) := hn ▸ Set.mem_univ a
  exact ha hamem

/-- Any loop `L` whose quotient `L / center L` is finite of cardinality at most `2` is both
associative and commutative (hence an abelian group). -/
theorem card_quotient_center_le_two_imp_mul_assoc {L : Type*} [Loop L]
    (hfin : Finite (Quotient (center L) isNormalSubloop_center))
    (hcard : Nat.card (Quotient (center L) isNormalSubloop_center) ≤ 2) :
    (∀ x y z : L, (x * y) * z = x * (y * z)) ∧ (∀ x y : L, x * y = y * x) := by
  let Q := Quotient (center L) isNormalSubloop_center
  let _ := hfin
  let π : L →* Q := Quotient.mk' isNormalSubloop_center
  have hq2 : ∀ a b : Q, a = 1 ∨ b = 1 ∨ a = b := by
    intro a b
    by_contra h
    push Not at h
    rcases h with ⟨ha, hb, hab⟩
    have hinj : Function.Injective (fun i : Fin 3 ↦ ![1, a, b] i) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have h3 : 3 ≤ Nat.card Q := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj
    change Nat.card Q ≤ 2 at hcard
    omega
  have hsq : ∀ q : Q, q * q = 1 := by
    intro q
    rcases hq2 q (q * q) with h1 | hqq | hqeq
    · rw [h1, one_mul]
    · exact hqq
    · have h' := Quasigroup.mul_left_cancel (x := q) (hqeq.symm.trans (mul_one q).symm)
      rw [h', one_mul]
  have hmul_sq : ∀ x : L, x * x ∈ center L := fun x ↦ by
    rw [← Quotient.mk'_eq_one_iff isNormalSubloop_center, map_mul]
    exact hsq (π x)
  have hcomm : ∀ x y : L, x * y = y * x := by
    intro x y
    rcases hq2 (π x) (π y) with hx | hy | hxy
    · rw [Quotient.mk'_eq_one_iff] at hx; exact hx.2 y
    · rw [Quotient.mk'_eq_one_iff] at hy; exact (hy.2 x).symm
    · have hdiv : Quasigroup.ldiv x y ∈ center L := (Quotient.mk'_eq_mk'_iff _).mp hxy
      let u := Quasigroup.ldiv x y
      have hy : y = x * u := (Quasigroup.mul_ldiv_cancel x y).symm
      rw [hy]
      have hun := mem_nucleus_iff.mp hdiv.1
      calc x * (x * u) = (x * x) * u := (hun.2.2 x x).symm
        _ = u * (x * x) := (hdiv.2 (x * x)).symm
        _ = (u * x) * x := (hun.1 x x).symm
        _ = (x * u) * x := by rw [hdiv.2 x]
  refine ⟨fun x y z ↦ ?_, hcomm⟩
  rcases hq2 (π x) (π y) with hx | hy | hxy
  · rw [Quotient.mk'_eq_one_iff] at hx; exact (mem_nucleus_iff.mp hx.1).1 y z
  · rw [Quotient.mk'_eq_one_iff] at hy; exact (mem_nucleus_iff.mp hy.1).2.1 x z
  · rcases hq2 (π x) (π z) with hx | hz | hxz
    · rw [Quotient.mk'_eq_one_iff] at hx; exact (mem_nucleus_iff.mp hx.1).1 y z
    · rw [Quotient.mk'_eq_one_iff] at hz; exact (mem_nucleus_iff.mp hz.1).2.2 x y
    · have hu : Quasigroup.ldiv x y ∈ center L := (Quotient.mk'_eq_mk'_iff _).mp hxy
      have hv : Quasigroup.ldiv x z ∈ center L := (Quotient.mk'_eq_mk'_iff _).mp hxz
      let u := Quasigroup.ldiv x y
      let v := Quasigroup.ldiv x z
      have hy : y = x * u := (Quasigroup.mul_ldiv_cancel x y).symm
      have hz' : z = x * v := (Quasigroup.mul_ldiv_cancel x z).symm
      have hun := mem_nucleus_iff.mp hu.1
      have hvn := mem_nucleus_iff.mp hv.1
      have hxxx : (x * x) * x = x * (x * x) := (hmul_sq x).2 x
      rw [hy, hz']
      calc (x * (x * u)) * (x * v)
          = ((x * x) * u) * (x * v) := by rw [hun.2.2 x x]
        _ = (x * x) * (u * (x * v)) := hun.2.1 (x * x) (x * v)
        _ = (x * x) * ((x * v) * u) := by rw [hu.2]
        _ = ((x * x) * (x * v)) * u := (hun.2.2 (x * x) (x * v)).symm
        _ = (((x * x) * x) * v) * u := by rw [hvn.2.2 (x * x) x]
        _ = ((x * (x * x)) * v) * u := by rw [hxxx]
        _ = (x * ((x * x) * v)) * u := by rw [hvn.2.2 x (x * x)]
        _ = (x * (x * (x * v))) * u := by rw [← hvn.2.2 x x]
        _ = x * ((x * (x * v)) * u) := hun.2.2 x (x * (x * v))
        _ = x * (x * ((x * v) * u)) := by rw [hun.2.2 x (x * v)]
        _ = x * (x * (u * (x * v))) := by rw [hu.2]
        _ = x * ((x * u) * (x * v)) := by rw [hun.2.1 x (x * v)]

end CentralNilpotency

/-! ### Central Cartesian Extensions: Center and Torsion Powers -/

namespace CartesianExt

section CentralExt
variable {Q Z : Type*} [Loop Q] [AddCommGroup Z] {f : Q × Q → Z} (hf : IsNormalizedFactorSet f)

/-- Every element `(1, a)` lies in the center of a central Cartesian extension
`CartesianExt (trivialRightAction Q Z) f`. -/
theorem inl_mem_center_trivialAction (a : Z) :
    let _ := loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf
    (⟨1, a⟩ : CartesianExt (trivialRightAction Q Z) f) ∈
      center (CartesianExt (trivialRightAction Q Z) f) := by
  let _ := loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf
  have hnuc : (⟨1, a⟩ : CartesianExt (trivialRightAction Q Z) f) ∈
      nucleus (CartesianExt (trivialRightAction Q Z) f) :=
    (isNuclearExtension (isRightLoopAction_trivialRightAction Q Z) hf).2
      ⟨Multiplicative.ofAdd a, rfl⟩
  refine ⟨hnuc, fun e ↦ ?_⟩
  exact (inl_mul_eq_mul_inl (isRightLoopAction_trivialRightAction Q Z) hf e a)

/-- Characterization of the center of a central Cartesian extension `Q ×_{1, f} Z`: an element
`(z, a)` belongs to `center` if and only if `z ∈ center Q` and the four normalized factor-set
centrality equations hold for `z` and all `x, y : Q`. -/
theorem mem_center_trivialAction_iff (z : Q) (a : Z) :
    let _ := loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf
    (⟨z, a⟩ : CartesianExt (trivialRightAction Q Z) f) ∈
        center (CartesianExt (trivialRightAction Q Z) f) ↔
      z ∈ center Q ∧
      (∀ x : Q, f (z, x) = f (x, z)) ∧
      (∀ x y : Q, f (x, y) + f (x * y, z) = f (y, z) + f (x, y * z)) ∧
      (∀ x y : Q, f (x, z) + f (x * z, y) = f (z, y) + f (x, z * y)) ∧
      (∀ x y : Q, f (z, x) + f (z * x, y) = f (x, y) + f (z, x * y)) := by
  let _ := loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf
  constructor
  · intro hmem
    have ⟨hnuc, hc⟩ := (mem_center_iff).mp hmem
    have ⟨hl, hm, hr⟩ := (mem_nucleus_iff).mp hnuc
    have hz_nuc : z ∈ nucleus Q := by
      refine mem_nucleus_iff.mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
      · exact congrArg CartesianExt.fst (hl ⟨x, 0⟩ ⟨y, 0⟩)
      · exact congrArg CartesianExt.fst (hm ⟨x, 0⟩ ⟨y, 0⟩)
      · exact congrArg CartesianExt.fst (hr ⟨x, 0⟩ ⟨y, 0⟩)
    refine ⟨⟨hz_nuc, fun x ↦ congrArg CartesianExt.fst (hc ⟨x, 0⟩)⟩, fun x ↦ ?_,
      fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h := congrArg CartesianExt.snd (hc ⟨x, 0⟩)
      simp only [mul_snd, trivialRightAction_apply, add_zero] at h
      exact add_right_cancel h
    · have h := congrArg CartesianExt.snd (hr ⟨x, 0⟩ ⟨y, 0⟩)
      simp only [mul_fst, mul_snd, trivialRightAction_apply, add_zero] at h
      calc f (x, y) + f (x * y, z)
          = (f (x * y, z) + f (x, y) + a) - a := by abel
        _ = (f (x, y * z) + (f (y, z) + a)) - a := by rw [h]
        _ = f (y, z) + f (x, y * z) := by abel
    · have h := congrArg CartesianExt.snd (hm ⟨x, 0⟩ ⟨y, 0⟩)
      simp only [mul_fst, mul_snd, trivialRightAction_apply, add_zero] at h
      calc f (x, z) + f (x * z, y)
          = (f (x * z, y) + (f (x, z) + a)) - a := by abel
        _ = (f (x, z * y) + (f (z, y) + a)) - a := by rw [h]
        _ = f (z, y) + f (x, z * y) := by abel
    · have h := congrArg CartesianExt.snd (hl ⟨x, 0⟩ ⟨y, 0⟩)
      simp only [mul_fst, mul_snd, trivialRightAction_apply, add_zero] at h
      calc f (z, x) + f (z * x, y)
          = (f (z * x, y) + (f (z, x) + a)) - a := by abel
        _ = (f (z, x * y) + a + f (x, y)) - a := by rw [h]
        _ = f (x, y) + f (z, x * y) := by abel
  · rintro ⟨hz, hc, hr, hm, hl⟩
    have hzn := mem_nucleus_iff.mp hz.1
    rw [mem_center_iff, mem_nucleus_iff]
    refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
    · apply CartesianExt.ext (hzn.1 x.fst y.fst)
      simp only [mul_fst, mul_snd, trivialRightAction_apply]
      have h1 := hl x.fst y.fst
      calc f (z * x.fst, y.fst) + (f (z, x.fst) + a + x.snd) + y.snd
          = (f (z, x.fst) + f (z * x.fst, y.fst)) + a + x.snd + y.snd := by abel
        _ = (f (x.fst, y.fst) + f (z, x.fst * y.fst)) + a + x.snd + y.snd := by rw [h1]
        _ = f (z, x.fst * y.fst) + a + (f (x.fst, y.fst) + x.snd + y.snd) := by abel
    · apply CartesianExt.ext (hzn.2.1 x.fst y.fst)
      simp only [mul_fst, mul_snd, trivialRightAction_apply]
      have h1 := hm x.fst y.fst
      calc f (x.fst * z, y.fst) + (f (x.fst, z) + x.snd + a) + y.snd
          = (f (x.fst, z) + f (x.fst * z, y.fst)) + x.snd + a + y.snd := by abel
        _ = (f (z, y.fst) + f (x.fst, z * y.fst)) + x.snd + a + y.snd := by rw [h1]
        _ = f (x.fst, z * y.fst) + x.snd + (f (z, y.fst) + a + y.snd) := by abel
    · apply CartesianExt.ext (hzn.2.2 x.fst y.fst)
      simp only [mul_fst, mul_snd, trivialRightAction_apply]
      have h1 := hr x.fst y.fst
      calc f (x.fst * y.fst, z) + (f (x.fst, y.fst) + x.snd + y.snd) + a
          = (f (x.fst, y.fst) + f (x.fst * y.fst, z)) + x.snd + y.snd + a := by abel
        _ = (f (y.fst, z) + f (x.fst, y.fst * z)) + x.snd + y.snd + a := by rw [h1]
        _ = f (x.fst, y.fst * z) + x.snd + (f (y.fst, z) + y.snd + a) := by abel
    · apply CartesianExt.ext (hz.2 x.fst)
      simp only [mul_snd, trivialRightAction_apply]
      rw [hc x.fst]; abel

/-- Formula for left-associated powers of the canonical section `(z, 0)` in a central Cartesian
extension `CartesianExt (trivialRightAction Q Z) f`:
`powLeft (sec z) k = (powLeft z k, ∑ i ∈ Finset.range k, f (powLeft z i, z))`. -/
theorem sec_powLeft_trivialAction (z : Q) (k : ℕ) :
    @powLeft (CartesianExt (trivialRightAction Q Z) f)
      (loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf) (sec z) k =
      ⟨powLeft Q z k, ∑ i ∈ Finset.range k, f (powLeft Q z i, z)⟩ := by
  let _ := loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf
  induction k with
  | zero => simp [powLeft_zero]; rfl
  | succ k ih =>
    rw [powLeft_succ, ih, powLeft_succ, Finset.sum_range_succ]
    refine CartesianExt.ext rfl ?_
    change f (powLeft Q z k, z) + (∑ i ∈ Finset.range k, f (powLeft Q z i, z)) + 0 =
      (∑ i ∈ Finset.range k, f (powLeft Q z i, z)) + f (powLeft Q z k, z)
    rw [add_zero, add_comm]

/-- Left-associated power formula for general elements `(z, a)` in the center of a central
Cartesian extension. -/
theorem powLeft_of_mem_center_trivialAction (z : Q) (a : Z)
    (hz : let _ := loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf
      (⟨z, a⟩ : CartesianExt (trivialRightAction Q Z) f) ∈
        center (CartesianExt (trivialRightAction Q Z) f)) (k : ℕ) :
    @powLeft (CartesianExt (trivialRightAction Q Z) f)
      (loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf) ⟨z, a⟩ k =
      ⟨powLeft Q z k, k • a + ∑ i ∈ Finset.range k, f (powLeft Q z i, z)⟩ := by
  let _ := loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf
  have _ := hz
  induction k with
  | zero => simp [powLeft_zero]; rfl
  | succ k ih =>
    rw [powLeft_succ, ih, powLeft_succ, Finset.sum_range_succ, succ_nsmul]
    refine CartesianExt.ext rfl ?_
    change f (powLeft Q z k, z) +
        (k • a + ∑ i ∈ Finset.range k, f (powLeft Q z i, z)) + a =
      (k • a + a) + (∑ i ∈ Finset.range k, f (powLeft Q z i, z) + f (powLeft Q z k, z))
    abel

/-- Characterization of `p`-torsion central elements in a central Cartesian extension
`CartesianExt (trivialRightAction Q Z) f` when `Z` is annihilated by `p`. -/
theorem mem_centerTorsionSet_trivialAction_iff {p : ℕ} (hpZ : ∀ a : Z, p • a = 0)
    (z : Q) (a : Z) :
    let _ := loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf
    (⟨z, a⟩ : CartesianExt (trivialRightAction Q Z) f) ∈
        centerTorsionSet (CartesianExt (trivialRightAction Q Z) f) p ↔
      z ∈ centerTorsionSet Q p ∧
      (∀ x : Q, f (z, x) = f (x, z)) ∧
      (∀ x y : Q, f (x, y) + f (x * y, z) = f (y, z) + f (x, y * z)) ∧
      (∀ x y : Q, f (x, z) + f (x * z, y) = f (z, y) + f (x, z * y)) ∧
      (∀ x y : Q, f (z, x) + f (z * x, y) = f (x, y) + f (z, x * y)) ∧
      ∑ i ∈ Finset.range p, f (powLeft Q z i, z) = 0 := by
  let _ := loopOfAction (isRightLoopAction_trivialRightAction Q Z) hf
  rw [mem_centerTorsionSet_iff]
  constructor
  · rintro ⟨hzmem, hpow⟩
    have hzcent := (mem_center_trivialAction_iff hf z a).mp hzmem
    have hpow' := hpow
    rw [powLeft_of_mem_center_trivialAction hf z a hzmem p] at hpow'
    have h1 : powLeft Q z p = 1 := congrArg CartesianExt.fst hpow'
    have h2 : p • a + ∑ i ∈ Finset.range p, f (powLeft Q z i, z) = 0 :=
      congrArg CartesianExt.snd hpow'
    rw [hpZ a, zero_add] at h2
    exact ⟨⟨hzcent.1, h1⟩, hzcent.2.1, hzcent.2.2.1, hzcent.2.2.2.1, hzcent.2.2.2.2, h2⟩
  · rintro ⟨hztor, hc, hr, hm, hl, hsum⟩
    have hzmem : (⟨z, a⟩ : CartesianExt (trivialRightAction Q Z) f) ∈
        center (CartesianExt (trivialRightAction Q Z) f) :=
      (mem_center_trivialAction_iff hf z a).mpr ⟨hztor.1, hc, hr, hm, hl⟩
    refine ⟨hzmem, ?_⟩
    rw [powLeft_of_mem_center_trivialAction hf z a hzmem p]
    refine CartesianExt.ext hztor.2 ?_
    change p • a + ∑ i ∈ Finset.range p, f (powLeft Q z i, z) = 0
    rw [hpZ a, zero_add, hsum]

end CentralExt

end CartesianExt

/-! ### Positive and Negative `[Nontrivial]` Nilpotency Witnesses -/

section NilpotencyWitnesses

/-- The center of `Loop.CommLoop6` is trivial (`{1}`). -/
theorem CommLoop6.center_eq_singleton : center CommLoop6 = {1} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨one_mem_center, ?_⟩
  rintro ⟨v⟩ hx
  have h1 := congrArg CommLoop6.val ((mem_nucleus_iff.mp hx.1).1 ⟨1⟩ ⟨2⟩)
  have h2 := congrArg CommLoop6.val ((mem_nucleus_iff.mp hx.1).1 ⟨2⟩ ⟨3⟩)
  fin_cases v
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- `Loop.CommLoop6` is a `[Nontrivial]` finite loop that is not centrally nilpotent. -/
theorem CommLoop6.not_isCentrallyNilpotent : ¬ IsCentrallyNilpotent CommLoop6 := by
  intro hnil
  obtain ⟨z, hz, hne⟩ := hnil.nontrivial_center
  rw [CommLoop6.center_eq_singleton, Set.mem_singleton_iff] at hz
  exact hne hz

/-- Explicit characterization of `center LeftBolLoop8`: elements `(false, false, c)`. -/
theorem LeftBolLoop8.mem_center_iff {x : LeftBolLoop8} :
    x ∈ center LeftBolLoop8 ↔ x.a = false ∧ x.b = false := by
  rcases x with ⟨a, b, c⟩
  constructor
  · intro hx
    have hc1 := congrArg LeftBolLoop8.c (hx.2 ⟨true, true, false⟩)
    have hc2 := congrArg LeftBolLoop8.c
      ((mem_nucleus_iff.mp hx.1).2.1 ⟨true, false, false⟩ ⟨true, false, false⟩)
    cases a <;> cases b <;> cases c <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hc1 (by decide) | exact absurd hc2 (by decide)
  · rintro ⟨rfl, rfl⟩
    refine ⟨mem_nucleus_iff.mpr ⟨fun ⟨d, e, f⟩ ⟨g, h, i⟩ ↦ ?_, fun ⟨d, e, f⟩ ⟨g, h, i⟩ ↦ ?_,
      fun ⟨d, e, f⟩ ⟨g, h, i⟩ ↦ ?_⟩, fun ⟨d, e, f⟩ ↦ ?_⟩
    · apply LeftBolLoop8.ext <;> simp
    · apply LeftBolLoop8.ext <;> simp
    · apply LeftBolLoop8.ext
      · simp only [LeftBolLoop8.mul_a, Bool.xor_assoc]
      · simp only [LeftBolLoop8.mul_b, Bool.xor_assoc]
      · simp only [LeftBolLoop8.mul_c, LeftBolLoop8.mul_a, LeftBolLoop8.mul_b, Bool.xor_false,
          Bool.and_false]
        cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> cases i <;> cases c <;> rfl
    · apply LeftBolLoop8.ext <;> simp [Bool.xor_comm]

private theorem leftBol8_quotient_mem_center (q : Quotient (center LeftBolLoop8)
    isNormalSubloop_center) :
    q ∈ center (Quotient (center LeftBolLoop8) isNormalSubloop_center) := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := Quotient.mk'_surjective isNormalSubloop_center q
  rw [mem_center_iff, mem_nucleus_iff]
  have hmk : ∀ u v : LeftBolLoop8, Quasigroup.ldiv u v ∈ center LeftBolLoop8 ↔
      u.a = v.a ∧ u.b = v.b := fun u v ↦ by
    rw [LeftBolLoop8.mem_center_iff]
    change xor u.a v.a = false ∧ xor u.b v.b = false ↔ u.a = v.a ∧ u.b = v.b
    cases u.a <;> cases v.a <;> cases u.b <;> cases v.b <;> simp
  refine ⟨⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩, fun u ↦ ?_⟩
  · obtain ⟨⟨d, e, f⟩, rfl⟩ := Quotient.mk'_surjective isNormalSubloop_center u
    obtain ⟨⟨g, h, i⟩, rfl⟩ := Quotient.mk'_surjective isNormalSubloop_center v
    simp only [← map_mul, Quotient.mk'_eq_mk'_iff, hmk, LeftBolLoop8.mul_a, LeftBolLoop8.mul_b,
      Bool.xor_assoc, and_self]
  · obtain ⟨⟨d, e, f⟩, rfl⟩ := Quotient.mk'_surjective isNormalSubloop_center u
    obtain ⟨⟨g, h, i⟩, rfl⟩ := Quotient.mk'_surjective isNormalSubloop_center v
    simp only [← map_mul, Quotient.mk'_eq_mk'_iff, hmk, LeftBolLoop8.mul_a, LeftBolLoop8.mul_b,
      Bool.xor_assoc, and_self]
  · obtain ⟨⟨d, e, f⟩, rfl⟩ := Quotient.mk'_surjective isNormalSubloop_center u
    obtain ⟨⟨g, h, i⟩, rfl⟩ := Quotient.mk'_surjective isNormalSubloop_center v
    simp only [← map_mul, Quotient.mk'_eq_mk'_iff, hmk, LeftBolLoop8.mul_a, LeftBolLoop8.mul_b,
      Bool.xor_assoc, and_self]
  · obtain ⟨⟨d, e, f⟩, rfl⟩ := Quotient.mk'_surjective isNormalSubloop_center u
    simp only [← map_mul, Quotient.mk'_eq_mk'_iff, hmk, LeftBolLoop8.mul_a, LeftBolLoop8.mul_b]
    exact ⟨Bool.xor_comm a d, Bool.xor_comm b e⟩

/-- `Loop.LeftBolLoop8` is a `[Nontrivial]` non-associative centrally nilpotent loop of
nilpotency class `2`. -/
theorem LeftBolLoop8.isCentrallyNilpotent : IsCentrallyNilpotent LeftBolLoop8 := by
  refine ⟨2, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  rw [mem_upperCentralSeries_succ_iff]
  let h1 := isNormalSubloop_upperCentralSeries LeftBolLoop8 1
  have heq : upperCentralSeries LeftBolLoop8 1 = center LeftBolLoop8 :=
    upperCentralSeries_one LeftBolLoop8
  let π₁ := Quotient.mk' h1
  let e : Quotient (upperCentralSeries LeftBolLoop8 1) h1 ≃*
      Quotient (center LeftBolLoop8) isNormalSubloop_center :=
    Quotient.congr h1 isNormalSubloop_center (MulEquiv.refl LeftBolLoop8)
      (by simpa only [MulEquiv.coe_refl, Set.image_id] using heq)
  rw [show π₁ x = e.symm (Quotient.mk' isNormalSubloop_center x) from rfl, map_mem_center_iff]
  exact leftBol8_quotient_mem_center _

/-- The nilpotency class of `Loop.LeftBolLoop8` equals `2`. -/
theorem LeftBolLoop8.nilpotencyClass_eq_two : nilpotencyClass LeftBolLoop8 = 2 := by
  apply le_antisymm
  · rw [nilpotencyClass_le_iff LeftBolLoop8.isCentrallyNilpotent]
    rw [Set.eq_univ_iff_forall]; intro x
    rw [mem_upperCentralSeries_succ_iff]
    let h1 := isNormalSubloop_upperCentralSeries LeftBolLoop8 1
    let e : Quotient (upperCentralSeries LeftBolLoop8 1) h1 ≃*
        Quotient (center LeftBolLoop8) isNormalSubloop_center :=
      Quotient.congr h1 isNormalSubloop_center (MulEquiv.refl LeftBolLoop8)
        (by simpa only [MulEquiv.coe_refl, Set.image_id] using upperCentralSeries_one LeftBolLoop8)
    rw [show Quotient.mk' h1 x = e.symm (Quotient.mk' isNormalSubloop_center x) from rfl,
      map_mem_center_iff]
    exact leftBol8_quotient_mem_center _
  · by_contra hlt
    have hle : nilpotencyClass LeftBolLoop8 ≤ 1 := by omega
    rw [nilpotencyClass_le_iff LeftBolLoop8.isCentrallyNilpotent, upperCentralSeries_one] at hle
    have hmem : (⟨true, false, false⟩ : LeftBolLoop8) ∈ center LeftBolLoop8 :=
      hle ▸ Set.mem_univ _
    have hc := (LeftBolLoop8.mem_center_iff.mp hmem).1
    exact Bool.noConfusion hc

end NilpotencyWitnesses

end Loop

