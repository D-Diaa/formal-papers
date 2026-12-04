module

public import PaperLib.AlgebraicGeometry.ProfiniteRigidityLattices.ProfiniteGenus.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

import Mathlib.Data.ZMod.QuotientRing
import TauCeti.GroupTheory.Finiteness

/-!
# Baumslag's Virtually Infinite-Cyclic Profinite-Genus Counterexample

This module constructs Baumslag's 1974 pair of non-isomorphic finitely generated, residually
finite, virtually infinite-cyclic groups `Group.BaumslagGroupOne`
($\mathbb{Z}/11\mathbb{Z} \rtimes_3 \mathbb{Z}$) and `Group.BaumslagGroupTwo`
($\mathbb{Z}/11\mathbb{Z} \rtimes_9 \mathbb{Z}$) lying in the same profinite genus, together
with non-tautology separation witnesses on `Multiplicative ℤ` and `Multiplicative (ZMod 2)`.

## Main declarations

- `Group.baumslagAction`, `Group.baumslagUnitOne`, `Group.baumslagUnitTwo`,
  `Group.BaumslagGroupOne`, `Group.BaumslagGroupTwo`: Baumslag's semidirect products.
- `Group.sameFiniteQuotients_baumslagGroupOne_baumslagGroupTwo`,
  `Group.profinitelyIsomorphic_baumslagGroupOne_baumslagGroupTwo`,
  `Group.inProfiniteGenus_baumslagGroupOne_baumslagGroupTwo`,
  `Group.not_nonempty_mulEquiv_baumslagGroupOne_baumslagGroupTwo`,
  `Group.exists_inProfiniteGenus_and_not_nonempty_mulEquiv`: Baumslag's 1974 virtually cyclic
  genus counterexample.
- `Group.not_sameFiniteQuotients_multiplicative_int_zmod_two`,
  `Group.not_profinitelyIsomorphic_multiplicative_int_zmod_two`,
  `Group.not_inProfiniteGenus_multiplicative_int_zmod_two`: non-tautology witnesses on
  `Multiplicative ℤ` and `Multiplicative (ZMod 2)`.
-/

public section

namespace Group

section BaumslagCounterexample

private def zmodElevenMulAutOfUnit : (ZMod 11)ˣ →* MulAut (Multiplicative (ZMod 11)) where
  toFun u :=
    AddEquiv.toMultiplicative
      { toFun := fun x ↦ (u : ZMod 11) * x
        invFun := fun x ↦ ((u⁻¹ : (ZMod 11)ˣ) : ZMod 11) * x
        left_inv := fun x ↦ by simp [← mul_assoc]
        right_inv := fun x ↦ by simp [← mul_assoc]
        map_add' := fun x y ↦ mul_add (u : ZMod 11) x y }
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

/-- **Baumslag's semidirect-product action.** Given a unit `u : (ZMod 11)ˣ`, `Group.baumslagAction`
is the action `Multiplicative ℤ →* MulAut (Multiplicative (ZMod 11))` sending the generator
`Multiplicative.ofAdd 1` to multiplication by `(u : ZMod 11)` on `ZMod 11`. -/
def baumslagAction (u : (ZMod 11)ˣ) : Multiplicative ℤ →* MulAut (Multiplicative (ZMod 11)) :=
  zmodElevenMulAutOfUnit.comp (zpowersHom (ZMod 11)ˣ u)

/-- Definitional unfolding of `Group.baumslagAction`. -/
lemma baumslagAction_def (u : (ZMod 11)ˣ) (z : Multiplicative ℤ) (x : Multiplicative (ZMod 11)) :
    baumslagAction u z x =
      Multiplicative.ofAdd
        (((u ^ Multiplicative.toAdd z : (ZMod 11)ˣ) : ZMod 11) * Multiplicative.toAdd x) := by rfl

/-- Evaluation of `Group.baumslagAction` on additive representatives. -/
@[simp, grind =]
theorem baumslagAction_apply_ofAdd (u : (ZMod 11)ˣ) (n : ℤ) (x : ZMod 11) :
    baumslagAction u (Multiplicative.ofAdd n) (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (((u ^ n : (ZMod 11)ˣ) : ZMod 11) * x) := by rfl

/-- Evaluation of `Group.baumslagAction` at the canonical generator `Multiplicative.ofAdd 1`. -/
theorem baumslagAction_one_ofAdd (u : (ZMod 11)ˣ) (x : ZMod 11) :
    baumslagAction u (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd ((u : ZMod 11) * x) := by simp

/-- The order-5 unit `3 ∈ (ZMod 11)ˣ` used in `Group.BaumslagGroupOne`. -/
def baumslagUnitOne : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩

/-- Definitional unfolding of `Group.baumslagUnitOne`. -/
lemma baumslagUnitOne_def : baumslagUnitOne = (⟨3, 4, by decide, by decide⟩ : (ZMod 11)ˣ) := by
  rfl

/-- Underlying residue value of `Group.baumslagUnitOne`. -/
@[simp, grind =]
theorem val_baumslagUnitOne : ((baumslagUnitOne : (ZMod 11)ˣ) : ZMod 11) = 3 := by rfl

/-- Underlying residue value of `Group.baumslagUnitOne⁻¹`. -/
@[simp, grind =]
theorem val_inv_baumslagUnitOne : (((baumslagUnitOne⁻¹ : (ZMod 11)ˣ)) : ZMod 11) = 4 := by rfl

/-- `Group.baumslagUnitOne` has order dividing `5` in `(ZMod 11)ˣ`. -/
theorem baumslagUnitOne_pow_five : baumslagUnitOne ^ 5 = 1 := by decide

/-- The order-5 unit `9 = 3 ^ 2 ∈ (ZMod 11)ˣ` used in `Group.BaumslagGroupTwo`. -/
def baumslagUnitTwo : (ZMod 11)ˣ := ⟨9, 5, by decide, by decide⟩

/-- Definitional unfolding of `Group.baumslagUnitTwo`. -/
lemma baumslagUnitTwo_def : baumslagUnitTwo = (⟨9, 5, by decide, by decide⟩ : (ZMod 11)ˣ) := by
  rfl

/-- Underlying residue value of `Group.baumslagUnitTwo`. -/
@[simp, grind =]
theorem val_baumslagUnitTwo : ((baumslagUnitTwo : (ZMod 11)ˣ) : ZMod 11) = 9 := by rfl

/-- Underlying residue value of `Group.baumslagUnitTwo⁻¹`. -/
@[simp, grind =]
theorem val_inv_baumslagUnitTwo : (((baumslagUnitTwo⁻¹ : (ZMod 11)ˣ)) : ZMod 11) = 5 := by rfl

/-- `Group.baumslagUnitTwo` is the square of `Group.baumslagUnitOne`. -/
theorem baumslagUnitTwo_eq_sq : baumslagUnitTwo = baumslagUnitOne ^ 2 := by decide

/-- `Group.baumslagUnitTwo` has order dividing `5` in `(ZMod 11)ˣ`. -/
theorem baumslagUnitTwo_pow_five : baumslagUnitTwo ^ 5 = 1 := by decide

/-- **Baumslag's first virtually infinite-cyclic group** $\mathbb{Z}/11\mathbb{Z} \rtimes_3
\mathbb{Z}$ (1974), where the generator of $\mathbb{Z}$ acts on $\mathbb{Z}/11\mathbb{Z}$ by
multiplication by $3$. -/
abbrev BaumslagGroupOne : Type :=
  Multiplicative (ZMod 11) ⋊[baumslagAction baumslagUnitOne] Multiplicative ℤ

/-- **Baumslag's second virtually infinite-cyclic group** $\mathbb{Z}/11\mathbb{Z} \rtimes_9
\mathbb{Z}$ (1974), where the generator of $\mathbb{Z}$ acts on $\mathbb{Z}/11\mathbb{Z}$ by
multiplication by $9 = 3^2$. -/
abbrev BaumslagGroupTwo : Type :=
  Multiplicative (ZMod 11) ⋊[baumslagAction baumslagUnitTwo] Multiplicative ℤ

private lemma zmodElevenUnit_pow_ten (u : (ZMod 11)ˣ) : u ^ 10 = 1 := by
  have hcard : Fintype.card (ZMod 11)ˣ = 10 := by decide
  exact hcard ▸ pow_card_eq_one

private lemma ofAdd_one_zpow (s : ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ s = Multiplicative.ofAdd s := by
  apply Multiplicative.toAdd.injective
  simp [toAdd_zpow]

private def intToZModMulHom (m : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod m) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))

@[simp]
private lemma intToZModMulHom_ofAdd (m : ℕ) (z : ℤ) :
    intToZModMulHom m (Multiplicative.ofAdd z) = Multiplicative.ofAdd (z : ZMod m) := rfl

private def zmodTenBaumslagAction (u : (ZMod 11)ˣ) :
    Multiplicative (ZMod 10) →* MulAut (Multiplicative (ZMod 11)) where
  toFun x := zmodElevenMulAutOfUnit (u ^ (Multiplicative.toAdd x).val)
  map_one' := by simp
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    rw [← pow_add]
    have hmod := ZMod.val_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 10
    have hcalc : u ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) =
        u ^ (Multiplicative.toAdd (x * y)).val := by
      calc u ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val)
          = (u ^ 10) ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / 10) *
              u ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % 10) := by
            rw [← pow_mul, ← pow_add, hdiv]
        _ = u ^ (Multiplicative.toAdd (x * y)).val := by
            rw [zmodElevenUnit_pow_ten, one_pow, one_mul, toAdd_mul, hmod]
    exact hcalc.symm

private def baumslagModTenQuotientHom (u : (ZMod 11)ˣ) :
    Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ →*
      Multiplicative (ZMod 11) ⋊[zmodTenBaumslagAction u] Multiplicative (ZMod 10) :=
  SemidirectProduct.map (MonoidHom.id _) (intToZModMulHom 10) fun g ↦ by
    have hfactor : (zmodTenBaumslagAction u).comp (intToZModMulHom 10) = baumslagAction u := by
      apply (zpowersHom _).symm.injective
      change zmodTenBaumslagAction u (intToZModMulHom 10 (Multiplicative.ofAdd (1 : ℤ))) =
        baumslagAction u (Multiplicative.ofAdd (1 : ℤ))
      have hv1 : ((1 : ZMod 10).val : ℕ) = 1 := by decide
      ext x; simp [zmodTenBaumslagAction, baumslagAction, hv1]
    ext a
    exact (DFunLike.congr_fun (DFunLike.congr_fun hfactor g) a).symm

/-- Every semidirect product `Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ` is
nontrivial. -/
instance instNontrivialBaumslagSemidirect (u : (ZMod 11)ˣ) :
    Nontrivial (Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ) :=
  ⟨⟨SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)), 1, fun h ↦ by
    have hr : Multiplicative.ofAdd (1 : ℤ) = 1 := by simpa using congrArg SemidirectProduct.right h
    exact one_ne_zero (Multiplicative.ofAdd.injective hr)⟩⟩

/-- Every semidirect product `Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ` is
infinite because `SemidirectProduct.rightHom` surjects onto `Multiplicative ℤ`. -/
instance instInfiniteBaumslagSemidirect (u : (ZMod 11)ˣ) :
    Infinite (Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ) :=
  Infinite.of_surjective SemidirectProduct.rightHom SemidirectProduct.rightHom_surjective

/-- Every semidirect product `Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ` is
finitely generated. -/
instance instFGBaumslagSemidirect (u : (ZMod 11)ˣ) :
    Group.FG (Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ) := by
  let π : Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ →* Multiplicative ℤ :=
    SemidirectProduct.rightHom
  have : Finite π.ker := by
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Finite.of_surjective _ SemidirectProduct.inl.rangeRestrict_surjective
  have hZ : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp inferInstance
  have hsurj : Function.Surjective π := SemidirectProduct.rightHom_surjective
  have : Group.FG π.ker := inferInstance
  have : Group.FG π.range :=
    (Group.fg_iff_subgroup_fg π.range).mpr ((MonoidHom.range_eq_top.mpr hsurj) ▸ Group.fg_def.mp hZ)
  exact Group.fg_of_fg_ker_of_fg_range π

/-- Every semidirect product `Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ` is
virtually cyclic: the infinite cyclic subgroup generated by `inr (ofAdd 10)` is the kernel of the
homomorphism to the finite group `(ZMod 11) ⋊ (ZMod 10)`. -/
instance instIsVirtuallyCyclicBaumslagSemidirect (u : (ZMod 11)ˣ) :
    Group.IsVirtuallyCyclic
      (Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ) := by
  let π := baumslagModTenQuotientHom u
  have : Finite
      (Multiplicative (ZMod 11) ⋊[zmodTenBaumslagAction u] Multiplicative (ZMod 10)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let g₀ : Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ :=
    SemidirectProduct.inr (Multiplicative.ofAdd (10 : ℤ))
  have hker_eq : π.ker = Subgroup.zpowers g₀ := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
    constructor
    · intro hx
      have hxl : x.left = 1 := by
        simpa [π, baumslagModTenQuotientHom] using congrArg SemidirectProduct.left hx
      have hr : intToZModMulHom 10 x.right = 1 := by
        simpa [π, baumslagModTenQuotientHom] using congrArg SemidirectProduct.right hx
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mp
        (Multiplicative.ofAdd.injective hr)
      refine ⟨m, ?_⟩
      have hpow : g₀ ^ m = SemidirectProduct.inr x.right := by
        rw [← map_zpow SemidirectProduct.inr]
        congr 1
        apply Multiplicative.toAdd.injective
        simp only [toAdd_zpow]
        change m * 10 = Multiplicative.toAdd x.right
        omega
      rw [hpow, ← one_mul (SemidirectProduct.inr x.right), ← map_one SemidirectProduct.inl,
        ← hxl, SemidirectProduct.inl_left_mul_inr_right]
    · rintro ⟨m, rfl⟩
      have hpow : g₀ ^ m = SemidirectProduct.inr (Multiplicative.ofAdd (10 * m)) := by
        rw [← map_zpow SemidirectProduct.inr]
        congr 1
        apply Multiplicative.toAdd.injective
        simp only [toAdd_zpow]
        change m * 10 = 10 * m
        ring
      rw [hpow]
      ext
      · simp [π, baumslagModTenQuotientHom]
      · simp only [π, baumslagModTenQuotientHom, SemidirectProduct.map_inr,
          SemidirectProduct.right_inr, SemidirectProduct.one_right]
        exact Multiplicative.toAdd.injective
          ((ZMod.intCast_zmod_eq_zero_iff_dvd (10 * m) 10).mpr ⟨m, rfl⟩)
  have hcyc : IsCyclic π.ker := by rw [hker_eq]; infer_instance
  exact ⟨π.ker, hcyc, Subgroup.finiteIndex_ker π⟩

/-- Every semidirect product `Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ` is
residually finite. -/
instance instResiduallyFiniteBaumslagSemidirect (u : (ZMod 11)ˣ) :
    Group.ResiduallyFinite
      (Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom
    (G := Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ) fun x hx ↦ ?_
  by_cases hxr : x.right = 1
  · have hxl : x.left ≠ 1 := fun hxl ↦ hx (SemidirectProduct.ext hxl hxr)
    let π := baumslagModTenQuotientHom u
    have : Finite
        (Multiplicative (ZMod 11) ⋊[zmodTenBaumslagAction u] Multiplicative (ZMod 10)) :=
      Finite.of_equiv _ SemidirectProduct.equivProd.symm
    refine ⟨Multiplicative (ZMod 11) ⋊[zmodTenBaumslagAction u] Multiplicative (ZMod 10),
      inferInstance, inferInstance, π, fun h1 ↦ hxl ?_⟩
    simpa [π, baumslagModTenQuotientHom] using congrArg SemidirectProduct.left h1
  · have hn : Multiplicative.toAdd x.right ≠ 0 := fun h0 ↦
      hxr (Multiplicative.toAdd.injective h0)
    let M : ℕ := (Multiplicative.toAdd x.right).natAbs + 2
    let : NeZero M := ⟨by omega⟩
    let φ : Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ →*
        Multiplicative (ZMod M) := (intToZModMulHom M).comp SemidirectProduct.rightHom
    refine ⟨Multiplicative (ZMod M), inferInstance, inferInstance, φ, fun h1 ↦ ?_⟩
    have hdvd : (M : ℤ) ∣ Multiplicative.toAdd x.right :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (Multiplicative.ofAdd.injective h1)
    have hle := Int.natAbs_le_of_dvd_ne_zero hdvd hn
    omega

/-- `Group.BaumslagGroupOne` is infinite. -/
theorem baumslagGroupOne_infinite : Infinite BaumslagGroupOne := inferInstance

/-- `Group.BaumslagGroupTwo` is infinite. -/
theorem baumslagGroupTwo_infinite : Infinite BaumslagGroupTwo := inferInstance

/-- `Group.BaumslagGroupOne` is finitely generated. -/
theorem baumslagGroupOne_fg : Group.FG BaumslagGroupOne := inferInstance

/-- `Group.BaumslagGroupTwo` is finitely generated. -/
theorem baumslagGroupTwo_fg : Group.FG BaumslagGroupTwo := inferInstance

/-- `Group.BaumslagGroupOne` is residually finite. -/
theorem baumslagGroupOne_residuallyFinite : Group.ResiduallyFinite BaumslagGroupOne := inferInstance

/-- `Group.BaumslagGroupTwo` is residually finite. -/
theorem baumslagGroupTwo_residuallyFinite : Group.ResiduallyFinite BaumslagGroupTwo := inferInstance

/-- `Group.BaumslagGroupOne` is virtually cyclic. -/
theorem baumslagGroupOne_isVirtuallyCyclic : Group.IsVirtuallyCyclic BaumslagGroupOne :=
  inferInstance

/-- `Group.BaumslagGroupTwo` is virtually cyclic. -/
theorem baumslagGroupTwo_isVirtuallyCyclic : Group.IsVirtuallyCyclic BaumslagGroupTwo :=
  inferInstance

private lemma exists_eq_five_pow_mul_coprime :
    ∀ m : ℕ, 0 < m → ∃ a m' : ℕ, m = 5 ^ a * m' ∧ Nat.Coprime 5 m' := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h5 : 5 ∣ m
    · obtain ⟨k, rfl⟩ := h5
      obtain ⟨a, m', rfl, hcop⟩ := ih k (by omega) (by omega)
      exact ⟨a + 1, m', by ring, hcop⟩
    · exact ⟨0, m, by simp, (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5⟩

private lemma baumslag_exists_surjective_of_coprime_pow {u v : (ZMod 11)ˣ} {r : ℕ}
    (hu5 : u ^ 5 = 1) (hvu : v = u ^ r) (hcopr : Nat.Coprime r 5)
    {Q : Type*} [Group Q] [Finite Q]
    (hsurj : ∃ f : Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ →* Q,
      Function.Surjective f) :
    ∃ g : Multiplicative (ZMod 11) ⋊[baumslagAction v] Multiplicative ℤ →* Q,
      Function.Surjective g := by
  obtain ⟨f, hf⟩ := hsurj
  let m : ℕ := Nat.card Q
  obtain ⟨a, m', hm_eq, hcop5m'⟩ := exists_eq_five_pow_mul_coprime m Nat.card_pos
  let crt := Nat.chineseRemainder hcop5m' r 1
  let k : ℕ := crt.1
  have hk5 : k ≡ r [MOD 5] := crt.2.1
  have hkm' : k ≡ 1 [MOD m'] := crt.2.2
  have hcop_k5 : Nat.Coprime k 5 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
    exact fun hdvd ↦ absurd ((Nat.ModEq.dvd_iff hk5 dvd_rfl).mp hdvd)
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mp hcopr.symm)
  have hcop_km' : Nat.Coprime k m' := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.dvd_one.mp <|
    (Nat.ModEq.dvd_iff hkm' (Nat.gcd_dvd_right k m')).mp (Nat.gcd_dvd_left k m')
  have hcop_km : Nat.Coprime k m := hm_eq ▸ (hcop_k5.pow_right a).mul_right hcop_km'
  have huk : u ^ k = v := by
    have hk_div := (Nat.div_add_mod k 5).symm
    have hr_div := (Nat.div_add_mod r 5).symm
    have hmod_eq : k % 5 = r % 5 := hk5
    calc u ^ k
        = (u ^ 5) ^ (k / 5) * u ^ (k % 5) := by rw [← pow_mul, ← pow_add, ← hk_div]
      _ = (u ^ 5) ^ (r / 5) * u ^ (r % 5) := by simp [hu5, hmod_eq]
      _ = v := by rw [← pow_mul, ← pow_add, ← hr_div, hvu]
  let fn : Multiplicative (ZMod 11) →* Q := f.comp SemidirectProduct.inl
  let z : Q := f (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
  let fg : Multiplicative ℤ →* Q := zpowersHom Q (z ^ k)
  have hfg_eq : ∀ s : ℤ, fg (Multiplicative.ofAdd s) =
      f (SemidirectProduct.inr (Multiplicative.ofAdd ((k : ℤ) * s))) := fun s ↦ by
    rw [← ofAdd_one_zpow ((k : ℤ) * s), map_zpow, map_zpow]
    change (z ^ k) ^ s = z ^ ((k : ℤ) * s)
    rw [← zpow_natCast z k, ← zpow_mul]
  have hcompat : ∀ t : Multiplicative ℤ,
      fn.comp (baumslagAction v t).toMonoidHom = (MulAut.conj (fg t)).toMonoidHom.comp fn := by
    intro t
    ext x
    let s : ℤ := Multiplicative.toAdd t
    let xAdd : ZMod 11 := Multiplicative.toAdd x
    let w : Multiplicative ℤ := Multiplicative.ofAdd ((k : ℤ) * s)
    have hact : baumslagAction v t x = baumslagAction u w x := by
      change baumslagAction v (Multiplicative.ofAdd s) (Multiplicative.ofAdd xAdd) =
        baumslagAction u (Multiplicative.ofAdd ((k : ℤ) * s)) (Multiplicative.ofAdd xAdd)
      rw [baumslagAction_apply_ofAdd, baumslagAction_apply_ofAdd,
        ← huk, ← zpow_natCast u k, ← zpow_mul]
    have hinl_aut := congrArg f (SemidirectProduct.inl_aut (φ := baumslagAction u) w x)
    change fn (baumslagAction v t x) = fg t * fn x * (fg t)⁻¹
    rw [hact]
    change f (SemidirectProduct.inl (baumslagAction u w x)) =
      fg (Multiplicative.ofAdd s) * fn x * (fg (Multiplicative.ofAdd s))⁻¹
    rw [hinl_aut, map_mul, map_mul, map_inv, map_inv, hfg_eq s]
    rfl
  refine ⟨SemidirectProduct.lift fn fg hcompat, fun q ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hf q
  have hzm : z ^ m = 1 := pow_card_eq_one'
  have hbez : (k : ℤ) * Nat.gcdA k m + (m : ℤ) * Nat.gcdB k m = 1 := by
    have hb := Nat.gcd_eq_gcd_ab k m; rw [hcop_km.gcd_eq_one] at hb; simpa using hb.symm
  have hz_in : z = fg (Multiplicative.ofAdd (Nat.gcdA k m)) := by
    change z = (z ^ k) ^ Nat.gcdA k m
    calc z = z ^ ((k : ℤ) * Nat.gcdA k m + (m : ℤ) * Nat.gcdB k m) := by rw [hbez, zpow_one]
      _ = (z ^ k) ^ Nat.gcdA k m * (z ^ m) ^ Nat.gcdB k m := by
          rw [zpow_add, zpow_mul, zpow_natCast, zpow_mul, zpow_natCast]
      _ = (z ^ k) ^ Nat.gcdA k m := by rw [hzm, one_zpow, mul_one]
  have hy_eq : f y = fn y.left * z ^ Multiplicative.toAdd y.right := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right y]
    rw [map_mul]
    congr 1
    have hr : y.right = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd y.right :=
      (ofAdd_one_zpow (Multiplicative.toAdd y.right)).symm
    conv_lhs => rw [hr]
    rw [map_zpow, map_zpow]
  refine ⟨SemidirectProduct.inl y.left *
      SemidirectProduct.inr (Multiplicative.ofAdd (Nat.gcdA k m * Multiplicative.toAdd y.right)),
    ?_⟩
  rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, hy_eq]
  congr 1
  change (z ^ k) ^ (Nat.gcdA k m * Multiplicative.toAdd y.right) = z ^ Multiplicative.toAdd y.right
  rw [zpow_mul]
  exact congrArg (· ^ Multiplicative.toAdd y.right) hz_in.symm

/-- **Baumslag's groups have the same finite quotients** (1974). -/
theorem sameFiniteQuotients_baumslagGroupOne_baumslagGroupTwo :
    SameFiniteQuotients BaumslagGroupOne BaumslagGroupTwo := by
  refine sameFiniteQuotients_iff.mpr fun Q _ _ ↦ ⟨?_, ?_⟩
  · exact baumslag_exists_surjective_of_coprime_pow baumslagUnitOne_pow_five
      baumslagUnitTwo_eq_sq (by decide : Nat.Coprime 2 5)
  · exact baumslag_exists_surjective_of_coprime_pow baumslagUnitTwo_pow_five
      (by decide : baumslagUnitOne = baumslagUnitTwo ^ 3) (by decide : Nat.Coprime 3 5)

/-- Baumslag's groups `Group.BaumslagGroupOne` and `Group.BaumslagGroupTwo` are profinitely
isomorphic. -/
theorem profinitelyIsomorphic_baumslagGroupOne_baumslagGroupTwo :
    ProfinitelyIsomorphic BaumslagGroupOne BaumslagGroupTwo :=
  profinitelyIsomorphic_iff_sameFiniteQuotients.mpr
    sameFiniteQuotients_baumslagGroupOne_baumslagGroupTwo

/-- `Group.BaumslagGroupTwo` lies in the profinite genus of `Group.BaumslagGroupOne`. -/
theorem inProfiniteGenus_baumslagGroupOne_baumslagGroupTwo :
    InProfiniteGenus BaumslagGroupOne BaumslagGroupTwo :=
  inProfiniteGenus_iff.mpr
    ⟨inferInstance, inferInstance, profinitelyIsomorphic_baumslagGroupOne_baumslagGroupTwo⟩

/-- `Group.BaumslagGroupOne` lies in the profinite genus of `Group.BaumslagGroupTwo`. -/
theorem inProfiniteGenus_baumslagGroupTwo_baumslagGroupOne :
    InProfiniteGenus BaumslagGroupTwo BaumslagGroupOne :=
  inProfiniteGenus_baumslagGroupOne_baumslagGroupTwo.symm

private lemma right_eq_one_of_pow_eleven_eq_one {u : (ZMod 11)ˣ}
    {x : Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ}
    (hx : x ^ 11 = 1) : x.right = 1 := by
  have hr : x.right ^ 11 = 1 :=
    (map_pow SemidirectProduct.rightHom x 11).symm.trans (by rw [hx, map_one])
  have hz : (11 : ℕ) • Multiplicative.toAdd x.right = 0 := by
    change Multiplicative.toAdd (x.right ^ 11) = 0
    rw [hr, toAdd_one]
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd x.right = 0
  rw [nsmul_eq_mul] at hz
  omega

/-- **Baumslag's groups are not isomorphic** (1974): there is no group isomorphism between
`Group.BaumslagGroupOne` and `Group.BaumslagGroupTwo`. -/
theorem not_nonempty_mulEquiv_baumslagGroupOne_baumslagGroupTwo :
    ¬ Nonempty (BaumslagGroupOne ≃* BaumslagGroupTwo) := by
  rintro ⟨Φ⟩
  have h11 : ∀ {u : (ZMod 11)ˣ} (a : Multiplicative (ZMod 11)),
      (SemidirectProduct.inl a :
        Multiplicative (ZMod 11) ⋊[baumslagAction u] Multiplicative ℤ) ^ 11 = 1 := fun a ↦ by
    rw [← map_pow]
    have ha : a ^ 11 = 1 := Multiplicative.toAdd.injective (by
      change (11 : ℕ) • (Multiplicative.toAdd a : ZMod 11) = 0
      rw [nsmul_eq_mul, (by decide : ((11 : ℕ) : ZMod 11) = 0), zero_mul])
    rw [ha, map_one]
  let a₁ : BaumslagGroupOne := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 11))
  have hΦa_right : (Φ a₁).right = 1 :=
    right_eq_one_of_pow_eleven_eq_one (by rw [← map_pow, h11, map_one])
  let c : ZMod 11 := Multiplicative.toAdd (Φ a₁).left
  have hΦa_eq : Φ a₁ = SemidirectProduct.inl (Multiplicative.ofAdd c) := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right (Φ a₁)]
    rw [hΦa_right, map_one, mul_one]; rfl
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hΦ1 : Φ a₁ = 1 := by rw [hΦa_eq, hc0]; rfl
    have ha1 : a₁ = 1 := Φ.injective (hΦ1.trans (map_one Φ).symm)
    exact absurd (Multiplicative.ofAdd.injective
      (by simpa [a₁] using congrArg SemidirectProduct.left ha1) : (1 : ZMod 11) = 0) (by decide)
  let α : Multiplicative ℤ →* Multiplicative ℤ :=
    SemidirectProduct.rightHom.comp (Φ.toMonoidHom.comp SemidirectProduct.inr)
  let β : Multiplicative ℤ →* Multiplicative ℤ :=
    SemidirectProduct.rightHom.comp (Φ.symm.toMonoidHom.comp SemidirectProduct.inr)
  have hβα : β (α (Multiplicative.ofAdd (1 : ℤ))) = Multiplicative.ofAdd (1 : ℤ) := by
    let w : BaumslagGroupTwo := Φ (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
    have hw_decomp := (SemidirectProduct.inl_left_mul_inr_right w).symm
    have hw_symm_inl : (Φ.symm (SemidirectProduct.inl w.left)).right = 1 :=
      right_eq_one_of_pow_eleven_eq_one (by rw [← map_pow, h11, map_one])
    have hlhs : SemidirectProduct.rightHom (Φ.symm w) = Multiplicative.ofAdd (1 : ℤ) := by simp [w]
    rw [hw_decomp, map_mul, map_mul] at hlhs
    change (Φ.symm (SemidirectProduct.inl w.left)).right *
        β (α (Multiplicative.ofAdd (1 : ℤ))) = Multiplicative.ofAdd (1 : ℤ) at hlhs
    rwa [hw_symm_inl, one_mul] at hlhs
  let n : ℤ := Multiplicative.toAdd (α (Multiplicative.ofAdd (1 : ℤ)))
  let n' : ℤ := Multiplicative.toAdd (β (Multiplicative.ofAdd (1 : ℤ)))
  have hnn' : n * n' = 1 := by
    have hβn : β (Multiplicative.ofAdd n) = Multiplicative.ofAdd (n * n') := by
      rw [← ofAdd_one_zpow n, map_zpow]
      exact Multiplicative.toAdd.injective (by rw [toAdd_zpow]; exact smul_eq_mul n n')
    exact Multiplicative.ofAdd.injective (hβn.symm.trans hβα)
  let t₁ : BaumslagGroupOne := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  have hconj₁ : t₁ * a₁ * t₁⁻¹ = a₁ * a₁ * a₁ := by
    have haut : t₁ * a₁ * t₁⁻¹ =
        SemidirectProduct.inl
          (baumslagAction baumslagUnitOne (Multiplicative.ofAdd (1 : ℤ))
            (Multiplicative.ofAdd (1 : ZMod 11))) := by
      change SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) * a₁ *
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ = _
      rw [← map_inv SemidirectProduct.inr]
      exact (SemidirectProduct.inl_aut _ _).symm
    rw [haut, baumslagAction_apply_ofAdd, zpow_one, val_baumslagUnitOne]
    change SemidirectProduct.inl (Multiplicative.ofAdd ((3 : ZMod 11) * 1)) =
      SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 11)) *
        SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 11)) *
        SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 11))
    rw [← map_mul, ← map_mul]
    congr 1
  have hlhs_Phi : Φ (t₁ * a₁ * t₁⁻¹) = SemidirectProduct.inl (Multiplicative.ofAdd (3 * c)) := by
    rw [hconj₁, map_mul, map_mul, hΦa_eq, ← map_mul, ← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    ring
  have hrhs_left : (Φ t₁ * Φ a₁ * (Φ t₁)⁻¹).left =
      Multiplicative.ofAdd (((baumslagUnitTwo ^ n : (ZMod 11)ˣ) : ZMod 11) * c) := by
    rw [hΦa_eq]
    have htr : (Φ t₁).right = Multiplicative.ofAdd n := rfl
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.inv_left,
      mul_one, map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply,
      mul_inv_cancel_comm, htr, baumslagAction_apply_ofAdd]
  have hPhi_conj : Φ (t₁ * a₁ * t₁⁻¹) = Φ t₁ * Φ a₁ * (Φ t₁)⁻¹ := by simp
  have heq_left := congrArg SemidirectProduct.left hPhi_conj
  rw [hlhs_Phi, SemidirectProduct.left_inl, hrhs_left] at heq_left
  have hmul_eq : (3 : ZMod 11) * c = ((baumslagUnitTwo ^ n : (ZMod 11)ˣ) : ZMod 11) * c :=
    Multiplicative.ofAdd.injective heq_left
  have cancel11 : ∀ (x y inv : ZMod 11), inv * (x - y) = 1 → x * c = y * c → False :=
    fun x y inv hinv hxy ↦ hc_ne <| by
      calc c = (inv * (x - y)) * c := by rw [hinv, one_mul]
        _ = inv * (x * c - y * c) := by ring
        _ = 0 := by rw [hxy, sub_self, mul_zero]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnn' with hn1 | hnm1
  · rw [hn1, zpow_one, val_baumslagUnitTwo] at hmul_eq
    exact cancel11 3 9 (-2) (by decide) hmul_eq
  · rw [hnm1, zpow_neg_one, val_inv_baumslagUnitTwo] at hmul_eq
    exact cancel11 3 5 (-6) (by decide) hmul_eq

/-- **Baumslag's virtually cyclic genus theorem (1974).** There exist infinite, finitely generated,
residually finite, virtually cyclic, nontrivial groups `G₁` and `G₂` such that `G₂` lies in the
profinite genus of `G₁` while `G₁` and `G₂` are not isomorphic. -/
theorem exists_inProfiniteGenus_and_not_nonempty_mulEquiv :
    ∃ (G₁ G₂ : Type) (inst₁ : Group G₁) (inst₂ : Group G₂),
      Nontrivial G₁ ∧ Nontrivial G₂ ∧ Infinite G₁ ∧ Infinite G₂ ∧
      @Group.FG G₁ inst₁ ∧ @Group.FG G₂ inst₂ ∧
      @Group.ResiduallyFinite G₁ inst₁ ∧ @Group.ResiduallyFinite G₂ inst₂ ∧
      @Group.IsVirtuallyCyclic G₁ inst₁ ∧ @Group.IsVirtuallyCyclic G₂ inst₂ ∧
      @InProfiniteGenus G₁ G₂ inst₁ inst₂ ∧ ¬ Nonempty (@MulEquiv G₁ G₂ inst₁.toMul inst₂.toMul) :=
  ⟨BaumslagGroupOne, BaumslagGroupTwo, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inProfiniteGenus_baumslagGroupOne_baumslagGroupTwo,
    not_nonempty_mulEquiv_baumslagGroupOne_baumslagGroupTwo⟩

/-- `Multiplicative ℤ` and `Multiplicative (ZMod 2)` do not have the same finite quotients
(non-tautology witness on `[Nontrivial]` groups). -/
theorem not_sameFiniteQuotients_multiplicative_int_zmod_two :
    ¬ SameFiniteQuotients (Multiplicative ℤ) (Multiplicative (ZMod 2)) := by
  intro h
  have hsurjZ : ∃ f : Multiplicative ℤ →* Multiplicative (ZMod 3), Function.Surjective f :=
    ⟨intToZModMulHom 3, fun y ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd y).val, by simp⟩⟩
  obtain ⟨g, hg⟩ := ((sameFiniteQuotients_iff.mp h) (Multiplicative (ZMod 3))).mp hsurjZ
  have hle := Nat.card_le_card_of_surjective g hg
  have hc2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by simp
  have hc3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
  omega

/-- `Multiplicative ℤ` and `Multiplicative (ZMod 2)` are not profinitely isomorphic
(non-tautology witness on `[Nontrivial]` groups). -/
theorem not_profinitelyIsomorphic_multiplicative_int_zmod_two :
    ¬ ProfinitelyIsomorphic (Multiplicative ℤ) (Multiplicative (ZMod 2)) :=
  fun h ↦ not_sameFiniteQuotients_multiplicative_int_zmod_two h.sameFiniteQuotients

/-- `Multiplicative (ZMod 2)` does not lie in the profinite genus of `Multiplicative ℤ`
(non-tautology witness on `[Nontrivial]` groups). -/
theorem not_inProfiniteGenus_multiplicative_int_zmod_two :
    ¬ InProfiniteGenus (Multiplicative ℤ) (Multiplicative (ZMod 2)) :=
  fun h ↦ not_profinitelyIsomorphic_multiplicative_int_zmod_two h.profinitelyIsomorphic

end BaumslagCounterexample

end Group

end
