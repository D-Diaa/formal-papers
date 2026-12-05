module

public import PaperLib.GroupTheory.Geometric.WreathProduct.Amenability
public import PaperLib.GroupTheory.Geometric.WreathProduct.Base
public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
public import PaperLib.GroupTheory.MarkedGroup.Basic
public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import PaperLib.GroupTheory.MarkedGroup.ProfiniteInt
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Modular Wreath Quotients, Residual Finiteness of `A ≀ ℤ`, and Dyson's Lamplighter Doubles

For a commutative group `A`, this module constructs the modular fiber-product projections
`RestrictedBase.modIntHom` and `StandardRestrictedWreathProduct.modIntQuotientHom` from
`StandardRestrictedWreathProduct A (Multiplicative ℤ)` onto the modular wreath products
`StandardRestrictedWreathProduct A (Multiplicative (ZMod k))`, proves quantitative separation above
`StandardRestrictedWreathProduct.sepBound`, deduces `Group.ResiduallyFinite` and `Group.IsLEF` when
`A` is finite (including the classical lamplighter group `(ℤ/2ℤ) ≀ ℤ`), and develops V. H. Dyson's
continuum family of `4`-generated lamplighter doubles `DysonGroup A` (`A ⊆ ℤ`).

Modular permutation representations `DysonGroup.sepHomZMod` into
`Equiv.Perm ((ZMod n × Bool) × Bool)` establish `u A j = uHat A j ↔ j ∈ A` (making
`dysonNormalSubgroup` and `dysonMarkedGroup` injective on `Set ℤ`) and identify
`u A j * (uHat A j)⁻¹ ∈ Group.finiteResidual (DysonGroup A)` with `j ∈ Int.profiniteClosure A`.
Consequently, every homomorphism from `DysonGroup A` into a finite group factors uniquely through
`DysonGroup (Int.profiniteClosure A)`, and `DysonGroup A` fails residual finiteness whenever `A` is
not profinite-closed in `ℤ` (in particular for `Set.univ \ {j₀}`).

## Main declarations

- `RestrictedBase.modIntHom`, `RestrictedBase.modIntHom_single`,
  `RestrictedBase.modIntHom_apply_coe`, `RestrictedBase.modIntHom_shiftHom`,
  `RestrictedBase.modIntHom_surjective`: modular fiber-product homomorphisms on restricted bases.
- `StandardRestrictedWreathProduct.modIntQuotientHom`,
  `StandardRestrictedWreathProduct.modIntQuotientHom_surjective`,
  `StandardRestrictedWreathProduct.sepBound`,
  `StandardRestrictedWreathProduct.modIntQuotientHom_ne_one_of_sepBound_le`,
  `StandardRestrictedWreathProduct.instResiduallyFiniteInt`,
  `StandardRestrictedWreathProduct.isLEF_int`: modular wreath quotients, quantitative separation,
  residual finiteness, and LEF for `A ≀ ℤ`.
- `StandardRestrictedWreathProduct.lampGen`, `StandardRestrictedWreathProduct.shiftGen`,
  `StandardRestrictedWreathProduct.lampAt`,
  `StandardRestrictedWreathProduct.shiftGen_zpow_conj_lampGen`,
  `StandardRestrictedWreathProduct.lampGen_sq`, `StandardRestrictedWreathProduct.lampAt_sq`,
  `StandardRestrictedWreathProduct.commute_lampAt`,
  `StandardRestrictedWreathProduct.residuallyFinite_lamplighter`,
  `StandardRestrictedWreathProduct.isLEF_lamplighter`: classical lamplighter group `(ℤ/2ℤ) ≀ ℤ`.
- `DysonGen`, `DysonGen.equivFinFour`, `dysonRels`, `dysonNormalSubgroup`, `DysonGroup`,
  `DysonGroup.lift`, `DysonGroup.hom_ext`, `DysonGroup.mapOfSubset`,
  `DysonGroup.mapOfSubset_surjective`, `DysonGroup.genFamily`, `dysonMarkedGroup`: Dyson's
  lamplighter doubles and `4`-marked groups.
- `DysonGroup.sepHomZMod`, `DysonGroup.u_eq_uHat_iff`, `dysonNormalSubgroup_le_iff_subset`,
  `dysonNormalSubgroup_injective`, `dysonMarkedGroup_ker_le_iff_subset`,
  `dysonMarkedGroup_injective`, `dysonMarkedGroup_le_iff_subset`,
  `dysonMarkedGroupOrderEmbedding`, `DysonGroup.u_mul_uHat_inv_mem_finiteResidual_iff`,
  `DysonGroup.liftProfiniteClosure`, `DysonGroup.liftProfiniteClosure_comp_mapOfSubset`,
  `DysonGroup.existsUnique_factor_profiniteClosure`,
  `DysonGroup.not_residuallyFinite_of_not_isProfiniteClosed`,
  `DysonGroup.not_residuallyFinite_univ_diff_singleton`, `DysonGroup.instNontrivial`: lamp
  separation, marked-group embedding, profinite factorization, and non-residual-finiteness.
-/

public section

open scoped Function

/-! ### 1. Modular Wreath Quotients and Residual Finiteness of `A ≀ ℤ` -/

namespace RestrictedBase

section ModIntHom

variable {A : Type*} [CommGroup A]

/-- Modular fiber-product homomorphism pushing finitely supported configurations on
`Multiplicative ℤ` forward to `Multiplicative (ZMod k)` along modular reduction. -/
noncomputable def modIntHom (k : ℕ) :
    RestrictedBase A (Multiplicative ℤ) →* RestrictedBase A (Multiplicative (ZMod k)) :=
  lift (fun i : Multiplicative ℤ ↦ single (Multiplicative.ofAdd (i.toAdd : ZMod k)))
    fun _ _ _ _ _ ↦ Commute.all _ _

/-- Definitional unfolding of `RestrictedBase.modIntHom`. -/
theorem modIntHom_def (k : ℕ) :
    modIntHom (A := A) k =
      lift (fun i : Multiplicative ℤ ↦ single (Multiplicative.ofAdd (i.toAdd : ZMod k)))
        fun _ _ _ _ _ ↦ Commute.all _ _ := by rfl

/-- On a single-site element `single i a`, `modIntHom k` reduces the site index modulo `k`. -/
@[simp, grind =]
theorem modIntHom_single (k : ℕ) (i : Multiplicative ℤ) (a : A) :
    modIntHom k (single i a) = single (Multiplicative.ofAdd (i.toAdd : ZMod k)) a :=
  lift_single _ _ i a

/-- Explicit fiber-product evaluation formula for `RestrictedBase.modIntHom`. -/
@[simp, grind =]
theorem modIntHom_apply_coe (k : ℕ) (f : RestrictedBase A (Multiplicative ℤ))
    (x : Multiplicative (ZMod k)) :
    (modIntHom k f : Multiplicative (ZMod k) → A) x =
      ∏ i ∈ f.support with Multiplicative.ofAdd (i.toAdd : ZMod k) = x,
        (f : Multiplicative ℤ → A) i := by
  classical
  change ((Subgroup.restrictedPi (Multiplicative (ZMod k)) A).subtype (modIntHom k f)) x = _
  rw [modIntHom_def, lift_apply, Finset.noncommProd_eq_prod, map_prod, Finset.prod_apply,
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hix : Multiplicative.ofAdd (i.toAdd : ZMod k) = x
  · simp only [Subgroup.coe_subtype, hix, ↓reduceIte, single_apply_self]
  · simp only [Subgroup.coe_subtype, hix, ↓reduceIte, single_apply_of_ne (Ne.symm hix)]

/-- Equivariance of `RestrictedBase.modIntHom` with `RestrictedBase.shiftHom` along `ℤ → ZMod k`. -/
@[simp, grind =]
theorem modIntHom_shiftHom (k : ℕ) (γ : Multiplicative ℤ)
    (f : RestrictedBase A (Multiplicative ℤ)) :
    modIntHom k (shiftHom A (Multiplicative ℤ) (Multiplicative ℤ) γ f) =
      shiftHom A (Multiplicative (ZMod k)) (Multiplicative (ZMod k))
        (Multiplicative.ofAdd (γ.toAdd : ZMod k)) (modIntHom k f) := by
  let lhs : RestrictedBase A (Multiplicative ℤ) →* RestrictedBase A (Multiplicative (ZMod k)) :=
    (modIntHom k).comp (shiftHom A (Multiplicative ℤ) (Multiplicative ℤ) γ).toMonoidHom
  let rhs : RestrictedBase A (Multiplicative ℤ) →* RestrictedBase A (Multiplicative (ZMod k)) :=
    (shiftHom A (Multiplicative (ZMod k)) (Multiplicative (ZMod k))
      (Multiplicative.ofAdd (γ.toAdd : ZMod k))).toMonoidHom.comp (modIntHom k)
  suffices h : lhs = rhs from DFunLike.congr_fun h f
  refine hom_ext fun i ↦ MonoidHom.ext fun a ↦ ?_
  simp only [lhs, rhs, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, shiftHom_single,
    modIntHom_single, smul_eq_mul, toAdd_mul, Int.cast_add, ofAdd_add]

/-- For every `k : ℕ`, the modular base projection `RestrictedBase.modIntHom k` is surjective. -/
theorem modIntHom_surjective (k : ℕ) : Function.Surjective (modIntHom (A := A) k) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← iSup_range_single, iSup_le_iff]
  rintro x _ ⟨a, rfl⟩
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective x.toAdd
  exact ⟨single (Multiplicative.ofAdd m) a, by rw [modIntHom_single, toAdd_ofAdd, hm, ofAdd_toAdd]⟩

end ModIntHom

end RestrictedBase

namespace StandardRestrictedWreathProduct

section ModularQuotient

variable {A : Type*} [CommGroup A]

/-- Modular wreath quotient homomorphism `A ≀ ℤ →* A ≀ (ℤ/kℤ)` induced by
`RestrictedBase.modIntHom k` on the base and modular reduction on the top group. -/
noncomputable def modIntQuotientHom (k : ℕ) :
    StandardRestrictedWreathProduct A (Multiplicative ℤ) →*
      StandardRestrictedWreathProduct A (Multiplicative (ZMod k)) :=
  SemidirectProduct.map (RestrictedBase.modIntHom k)
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod k)))
    fun γ ↦ MonoidHom.ext fun f ↦ RestrictedBase.modIntHom_shiftHom k γ f

/-- Definitional unfolding of `StandardRestrictedWreathProduct.modIntQuotientHom`. -/
theorem modIntQuotientHom_def (k : ℕ) :
    modIntQuotientHom (A := A) k =
      SemidirectProduct.map (RestrictedBase.modIntHom k)
        (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod k)))
        (fun γ ↦ MonoidHom.ext fun f ↦ RestrictedBase.modIntHom_shiftHom k γ f) := by rfl

/-- The base component of `modIntQuotientHom k x` is `RestrictedBase.modIntHom k x.left`. -/
@[simp, grind =]
theorem left_modIntQuotientHom (k : ℕ)
    (x : StandardRestrictedWreathProduct A (Multiplicative ℤ)) :
    (modIntQuotientHom k x).left = RestrictedBase.modIntHom k x.left := by rfl

/-- The top component of `modIntQuotientHom k x` reduces `x.right` modulo `k`. -/
@[simp, grind =]
theorem right_modIntQuotientHom (k : ℕ)
    (x : StandardRestrictedWreathProduct A (Multiplicative ℤ)) :
    (modIntQuotientHom k x).right = Multiplicative.ofAdd (x.right.toAdd : ZMod k) := by rfl

/-- For every `k : ℕ`, `StandardRestrictedWreathProduct.modIntQuotientHom k` is surjective. -/
theorem modIntQuotientHom_surjective (k : ℕ) :
    Function.Surjective (modIntQuotientHom (A := A) k) := fun y ↦ by
  obtain ⟨f, hf⟩ := RestrictedBase.modIntHom_surjective k y.left
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective y.right.toAdd
  refine ⟨⟨f, Multiplicative.ofAdd m⟩, SemidirectProduct.ext hf ?_⟩
  rw [right_modIntQuotientHom, toAdd_ofAdd, hm, ofAdd_toAdd]

/-- Quantitative separation bound `2 * (sup_{i ∈ supp(x.left)} |i| + |x.right| + 1)` above which
`modIntQuotientHom k` separates a nontrivial `x : A ≀ ℤ` from `1`. -/
noncomputable def sepBound (x : StandardRestrictedWreathProduct A (Multiplicative ℤ)) : ℕ :=
  2 * (x.left.support.sup (fun i ↦ i.toAdd.natAbs) + x.right.toAdd.natAbs + 1)

/-- Definitional unfolding of `StandardRestrictedWreathProduct.sepBound`. -/
theorem sepBound_def (x : StandardRestrictedWreathProduct A (Multiplicative ℤ)) :
    sepBound x =
      2 * (x.left.support.sup (fun i ↦ i.toAdd.natAbs) + x.right.toAdd.natAbs + 1) := by rfl

/-- `StandardRestrictedWreathProduct.sepBound x` is strictly positive for every `x`. -/
theorem sepBound_pos (x : StandardRestrictedWreathProduct A (Multiplicative ℤ)) :
    0 < sepBound x := by rw [sepBound_def]; omega

/-- Every nontrivial element `x ≠ 1` in `StandardRestrictedWreathProduct A (Multiplicative ℤ)` has
nontrivial image under `modIntQuotientHom k` for all `k ≥ sepBound x`. -/
theorem modIntQuotientHom_ne_one_of_sepBound_le
    {x : StandardRestrictedWreathProduct A (Multiplicative ℤ)} (hx : x ≠ 1)
    {k : ℕ} (hk : sepBound x ≤ k) : modIntQuotientHom k x ≠ 1 := by
  classical
  intro h1
  have hright : (x.right.toAdd : ZMod k) = 0 :=
    congrArg Multiplicative.toAdd (congrArg SemidirectProduct.right h1)
  have hdvd_right : k ∣ x.right.toAdd.natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hright)
  by_cases hxr : x.right = 1
  · have hxl : x.left ≠ 1 := fun hxl ↦ hx (SemidirectProduct.ext hxl hxr)
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr
      (RestrictedBase.support_eq_empty_iff.not.mpr hxl)
    let r₀ : Multiplicative (ZMod k) := Multiplicative.ofAdd (i₀.toAdd : ZMod k)
    have heval : (RestrictedBase.modIntHom k x.left : Multiplicative (ZMod k) → A) r₀ = 1 := by
      have hl : RestrictedBase.modIntHom k x.left = 1 := congrArg SemidirectProduct.left h1
      rw [hl]; rfl
    rw [RestrictedBase.modIntHom_apply_coe] at heval
    have hfilt : {i ∈ x.left.support | Multiplicative.ofAdd (i.toAdd : ZMod k) = r₀} = {i₀} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hi, hir⟩ ↦ ?_, fun h ↦ ⟨h ▸ hi₀, h ▸ rfl⟩⟩
      have hcast : (i.toAdd : ZMod k) = (i₀.toAdd : ZMod k) := Multiplicative.ofAdd.injective hir
      have hdvd : k ∣ (i₀.toAdd - i.toAdd).natAbs :=
        Int.natCast_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).mp hcast)
      have hsup₀ := Finset.le_sup (f := fun j : Multiplicative ℤ ↦ j.toAdd.natAbs) hi₀
      have hsupi := Finset.le_sup (f := fun j : Multiplicative ℤ ↦ j.toAdd.natAbs) hi
      have hsub_lt : (i₀.toAdd - i.toAdd).natAbs < k := by
        have htri := Int.natAbs_sub_le i₀.toAdd i.toAdd
        rw [sepBound_def] at hk; omega
      have hzero : (i₀.toAdd - i.toAdd).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
      exact Multiplicative.toAdd.injective (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)).symm
    rw [hfilt, Finset.prod_singleton] at heval
    exact (RestrictedBase.mem_support_iff.mp hi₀) heval
  · have hxr0 : x.right.toAdd ≠ 0 := fun h0 ↦ hxr (Multiplicative.toAdd.injective h0)
    have hle : k ≤ x.right.toAdd.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hxr0) hdvd_right
    rw [sepBound_def] at hk; omega

/-- For any finite commutative group `A`, `StandardRestrictedWreathProduct A (Multiplicative ℤ)` is
residually finite. -/
instance instResiduallyFiniteInt [Finite A] :
    Group.ResiduallyFinite (StandardRestrictedWreathProduct A (Multiplicative ℤ)) := by
  rw [← Group.finiteResidual_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx; by_contra hx1
  let k : ℕ := sepBound x
  have : NeZero k := ⟨(sepBound_pos x).ne'⟩
  have hfin : Finite (StandardRestrictedWreathProduct A (Multiplicative (ZMod k))) :=
    RestrictedWreathProduct.finite_iff.mpr ⟨inferInstance, .inr (.inr ⟨‹Finite A›, inferInstance⟩)⟩
  exact modIntQuotientHom_ne_one_of_sepBound_le hx1 le_rfl
    (Group.mem_finiteResidual_iff.mp hx
      (StandardRestrictedWreathProduct A (Multiplicative (ZMod k))) (modIntQuotientHom k))

/-- For any finite commutative group `A`, `StandardRestrictedWreathProduct A (Multiplicative ℤ)` is
locally embeddable into finite groups (`Group.IsLEF`). -/
theorem isLEF_int [Finite A] :
    Group.IsLEF (StandardRestrictedWreathProduct A (Multiplicative ℤ)) :=
  Group.ResiduallyFinite.isLEF

end ModularQuotient

section Lamplighter

/-- Lamp generator `a = (δ₀, 0)` of `(ℤ/2ℤ) ≀ ℤ`. -/
noncomputable def lampGen :
    StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ) :=
  RestrictedWreathProduct.single 1 (Multiplicative.ofAdd 1)

/-- Shift generator `t = (0, 1)` of `(ℤ/2ℤ) ≀ ℤ`. -/
def shiftGen : StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ) :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- Lamp toggle element `u_i = (δ_i, 0)` at site `i : ℤ` in `(ℤ/2ℤ) ≀ ℤ`. -/
noncomputable def lampAt (i : ℤ) :
    StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ) :=
  RestrictedWreathProduct.single (Multiplicative.ofAdd i) (Multiplicative.ofAdd 1)

/-- Definitional unfolding of `StandardRestrictedWreathProduct.lampGen`. -/
theorem lampGen_def :
    lampGen = RestrictedWreathProduct.single 1 (Multiplicative.ofAdd (1 : ZMod 2)) := by rfl

/-- Definitional unfolding of `StandardRestrictedWreathProduct.shiftGen`. -/
theorem shiftGen_def :
    shiftGen =
      (SemidirectProduct.inr (Multiplicative.ofAdd 1) :
        StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) := by rfl

/-- Definitional unfolding of `StandardRestrictedWreathProduct.lampAt`. -/
theorem lampAt_def (i : ℤ) :
    lampAt i =
      RestrictedWreathProduct.single (Multiplicative.ofAdd i)
        (Multiplicative.ofAdd (1 : ZMod 2)) := by rfl

/-- At site `0`, `lampAt 0` agrees with `lampGen`. -/
@[simp] theorem lampAt_zero : lampAt 0 = lampGen := by rfl

/-- Conjugating `lampGen` by `shiftGen ^ i` produces `lampAt i`. -/
@[grind =]
theorem shiftGen_zpow_conj_lampGen (i : ℤ) :
    shiftGen ^ i * lampGen * shiftGen ^ (-i) = lampAt i := by
  rw [shiftGen_def, lampGen_def, lampAt_def, zpow_neg, ← map_zpow,
    RestrictedWreathProduct.inr_conj_single]
  have hpow : Multiplicative.ofAdd (1 : ℤ) ^ i • (1 : Multiplicative ℤ) =
      Multiplicative.ofAdd i := by rw [smul_eq_mul, mul_one, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
  rw [hpow]

/-- The lamp generator `lampGen` has order dividing `2`. -/
@[simp, grind =]
theorem lampGen_sq : lampGen ^ 2 = 1 := by
  rw [lampGen_def, ← map_pow]
  exact (congrArg _ (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1)).trans (map_one _)

/-- Every site lamp toggle `lampAt i` has order dividing `2`. -/
@[simp, grind =]
theorem lampAt_sq (i : ℤ) : lampAt i ^ 2 = 1 := by
  rw [lampAt_def, ← map_pow]
  exact (congrArg _ (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1)).trans (map_one _)

/-- All lamp toggles `lampAt i` and `lampAt j` commute pairwise. -/
theorem commute_lampAt (i j : ℤ) : Commute (lampAt i) (lampAt j) :=
  if hij : i = j then hij ▸ Commute.refl _
  else RestrictedWreathProduct.commute_single_of_ne (Multiplicative.ofAdd.injective.ne hij) _ _

/-- The classical lamplighter group `(ℤ/2ℤ) ≀ ℤ` is residually finite. -/
theorem residuallyFinite_lamplighter :
    Group.ResiduallyFinite
      (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :=
  inferInstance

/-- The classical lamplighter group `(ℤ/2ℤ) ≀ ℤ` is locally embeddable into finite groups. -/
theorem isLEF_lamplighter :
    Group.IsLEF
      (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) := isLEF_int

end Lamplighter

end StandardRestrictedWreathProduct

/-! ### 2. Dyson's Lamplighter Doubles `L(A)` -/

section DysonPresentation

attribute [local instance] commutatorElement

/-- The `4`-element generator alphabet `{a, aHat, t, tHat}` for Dyson's lamplighter doubles. -/
inductive DysonGen : Type
  /-- First lamp generator symbol `a`. -/
  | a
  /-- Second lamp generator symbol `aHat`. -/
  | aHat
  /-- First shift generator symbol `t`. -/
  | t
  /-- Second shift generator symbol `tHat`. -/
  | tHat
  deriving DecidableEq, Repr

namespace DysonGen

/-- Canonical bijection `DysonGen ≃ Fin 4` (`0 ↔ a`, `1 ↔ aHat`, `2 ↔ t`, `3 ↔ tHat`). -/
def equivFinFour : DysonGen ≃ Fin 4 where
  toFun | .a => 0 | .aHat => 1 | .t => 2 | .tHat => 3
  invFun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .aHat | ⟨2, _⟩ => .t | ⟨3, _⟩ => .tHat
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `DysonGen.equivFinFour` maps `.a` to `0`. -/
@[simp, grind =] theorem equivFinFour_a : equivFinFour .a = 0 := by rfl

/-- `DysonGen.equivFinFour` maps `.aHat` to `1`. -/
@[simp, grind =] theorem equivFinFour_aHat : equivFinFour .aHat = 1 := by rfl

/-- `DysonGen.equivFinFour` maps `.t` to `2`. -/
@[simp, grind =] theorem equivFinFour_t : equivFinFour .t = 2 := by rfl

/-- `DysonGen.equivFinFour` maps `.tHat` to `3`. -/
@[simp, grind =] theorem equivFinFour_tHat : equivFinFour .tHat = 3 := by rfl

/-- `DysonGen.equivFinFour.symm` maps `0` to `.a`. -/
@[simp, grind =] theorem equivFinFour_symm_zero : equivFinFour.symm 0 = .a := by rfl

/-- `DysonGen.equivFinFour.symm` maps `1` to `.aHat`. -/
@[simp, grind =] theorem equivFinFour_symm_one : equivFinFour.symm 1 = .aHat := by rfl

/-- `DysonGen.equivFinFour.symm` maps `2` to `.t`. -/
@[simp, grind =] theorem equivFinFour_symm_two : equivFinFour.symm 2 = .t := by rfl

/-- `DysonGen.equivFinFour.symm` maps `3` to `.tHat`. -/
@[simp, grind =] theorem equivFinFour_symm_three : equivFinFour.symm 3 = .tHat := by rfl

/-- Finite enumeration instance on `DysonGen` via `DysonGen.equivFinFour`. -/
instance instFintype : Fintype DysonGen := Fintype.ofEquiv (Fin 4) equivFinFour.symm

/-- Free generator `a` in `FreeGroup DysonGen`. -/
def freeA : FreeGroup DysonGen := FreeGroup.of .a

/-- Free generator `aHat` in `FreeGroup DysonGen`. -/
def freeAHat : FreeGroup DysonGen := FreeGroup.of .aHat

/-- Free generator `t` in `FreeGroup DysonGen`. -/
def freeT : FreeGroup DysonGen := FreeGroup.of .t

/-- Free generator `tHat` in `FreeGroup DysonGen`. -/
def freeTHat : FreeGroup DysonGen := FreeGroup.of .tHat

/-- Free lamp word `u_i = t^i a t^{-i}` in `FreeGroup DysonGen`. -/
def freeU (i : ℤ) : FreeGroup DysonGen := freeT ^ i * freeA * freeT ^ (-i)

/-- Dual free lamp word `uHat_i = tHat^i aHat tHat^{-i}` in `FreeGroup DysonGen`. -/
def freeUHat (i : ℤ) : FreeGroup DysonGen := freeTHat ^ i * freeAHat * freeTHat ^ (-i)

end DysonGen

/-- Defining relator set `R(A)` in `FreeGroup DysonGen` for Dyson's lamplighter double `L(A)`:
`a^2`, `aHat^2`, `[a, u_i]`, `[aHat, uHat_i]` (`i : ℤ`), and `u_j * uHat_j⁻¹` (`j ∈ A`). -/
def dysonRels (A : Set ℤ) : Set (FreeGroup DysonGen) :=
  {DysonGen.freeA ^ 2, DysonGen.freeAHat ^ 2} ∪
    (Set.range fun i : ℤ ↦ ⁅DysonGen.freeA, DysonGen.freeU i⁆) ∪
    (Set.range fun i : ℤ ↦ ⁅DysonGen.freeAHat, DysonGen.freeUHat i⁆) ∪
    {w : FreeGroup DysonGen | ∃ j ∈ A, w = DysonGen.freeU j * (DysonGen.freeUHat j)⁻¹}

/-- Definitional unfolding of `dysonRels`. -/
theorem dysonRels_def (A : Set ℤ) :
    dysonRels A =
      {DysonGen.freeA ^ 2, DysonGen.freeAHat ^ 2} ∪
        (Set.range fun i : ℤ ↦ ⁅DysonGen.freeA, DysonGen.freeU i⁆) ∪
        (Set.range fun i : ℤ ↦ ⁅DysonGen.freeAHat, DysonGen.freeUHat i⁆) ∪
        {w : FreeGroup DysonGen | ∃ j ∈ A, w = DysonGen.freeU j * (DysonGen.freeUHat j)⁻¹} := by rfl

/-- Normal closure `N(A) = ⟨⟨dysonRels A⟩⟩` in `FreeGroup DysonGen`. -/
def dysonNormalSubgroup (A : Set ℤ) : Subgroup (FreeGroup DysonGen) :=
  Subgroup.normalClosure (dysonRels A)

/-- Definitional unfolding of `dysonNormalSubgroup`. -/
theorem dysonNormalSubgroup_def (A : Set ℤ) :
    dysonNormalSubgroup A = Subgroup.normalClosure (dysonRels A) := by rfl

/-- `dysonNormalSubgroup A` is normal in `FreeGroup DysonGen`. -/
instance instNormalDysonNormalSubgroup (A : Set ℤ) : (dysonNormalSubgroup A).Normal :=
  Subgroup.normalClosure_normal

/-- Dyson's lamplighter double `L(A) = PresentedGroup (dysonRels A)` associated to `A ⊆ ℤ`. -/
@[expose]
def DysonGroup (A : Set ℤ) : Type := PresentedGroup (dysonRels A)

namespace DysonGroup

/-- Canonical group structure on `DysonGroup A`. -/
instance instGroup (A : Set ℤ) : Group (DysonGroup A) :=
  inferInstanceAs (Group (PresentedGroup (dysonRels A)))

/-- Canonical quotient homomorphism `FreeGroup DysonGen →* DysonGroup A`. -/
def mk (A : Set ℤ) : FreeGroup DysonGen →* DysonGroup A := PresentedGroup.mk (dysonRels A)

/-- The kernel of `DysonGroup.mk A` is `dysonNormalSubgroup A`. -/
@[simp]
theorem ker_mk (A : Set ℤ) : (mk A).ker = dysonNormalSubgroup A := by
  ext w; exact PresentedGroup.mk_eq_one_iff

/-- First lamp generator `a` of `DysonGroup A`. -/
def a (A : Set ℤ) : DysonGroup A := PresentedGroup.of .a

/-- Second lamp generator `aHat` of `DysonGroup A`. -/
def aHat (A : Set ℤ) : DysonGroup A := PresentedGroup.of .aHat

/-- First shift generator `t` of `DysonGroup A`. -/
def t (A : Set ℤ) : DysonGroup A := PresentedGroup.of .t

/-- Second shift generator `tHat` of `DysonGroup A`. -/
def tHat (A : Set ℤ) : DysonGroup A := PresentedGroup.of .tHat

/-- The `i`-th lamp element `u_i = t^i a t^{-i}` in `DysonGroup A`. -/
def u (A : Set ℤ) (i : ℤ) : DysonGroup A := t A ^ i * a A * t A ^ (-i)

/-- The `i`-th dual lamp element `uHat_i = tHat^i aHat tHat^{-i}` in `DysonGroup A`. -/
def uHat (A : Set ℤ) (i : ℤ) : DysonGroup A := tHat A ^ i * aHat A * tHat A ^ (-i)

/-- Definitional unfolding of `DysonGroup.u`. -/
theorem u_def (A : Set ℤ) (i : ℤ) : u A i = t A ^ i * a A * t A ^ (-i) := by rfl

/-- Definitional unfolding of `DysonGroup.uHat`. -/
theorem uHat_def (A : Set ℤ) (i : ℤ) : uHat A i = tHat A ^ i * aHat A * tHat A ^ (-i) := by rfl

/-- The quotient map `DysonGroup.mk A` sends `DysonGen.freeA` to `a A`. -/
@[simp] theorem mk_freeA (A : Set ℤ) : mk A DysonGen.freeA = a A := by rfl

/-- The quotient map `DysonGroup.mk A` sends `DysonGen.freeAHat` to `aHat A`. -/
@[simp] theorem mk_freeAHat (A : Set ℤ) : mk A DysonGen.freeAHat = aHat A := by rfl

/-- The quotient map `DysonGroup.mk A` sends `DysonGen.freeT` to `t A`. -/
@[simp] theorem mk_freeT (A : Set ℤ) : mk A DysonGen.freeT = t A := by rfl

/-- The quotient map `DysonGroup.mk A` sends `DysonGen.freeTHat` to `tHat A`. -/
@[simp] theorem mk_freeTHat (A : Set ℤ) : mk A DysonGen.freeTHat = tHat A := by rfl

/-- The quotient map `DysonGroup.mk A` sends `DysonGen.freeU i` to `u A i`. -/
@[simp] theorem mk_freeU (A : Set ℤ) (i : ℤ) : mk A (DysonGen.freeU i) = u A i := by
  simp [DysonGen.freeU, u]

/-- The quotient map `DysonGroup.mk A` sends `DysonGen.freeUHat i` to `uHat A i`. -/
@[simp] theorem mk_freeUHat (A : Set ℤ) (i : ℤ) : mk A (DysonGen.freeUHat i) = uHat A i := by
  simp [DysonGen.freeUHat, uHat]

private lemma eq_one_of_mem_dysonRels {A : Set ℤ} {w : FreeGroup DysonGen} (hw : w ∈ dysonRels A) :
    mk A w = 1 := PresentedGroup.one_of_mem hw

/-- Involution relation `a^2 = 1` in `DysonGroup A`. -/
@[simp, grind =]
theorem a_sq (A : Set ℤ) : a A ^ 2 = 1 := by
  rw [← mk_freeA, ← map_pow]; exact eq_one_of_mem_dysonRels (Or.inl (Or.inl (Or.inl (Or.inl rfl))))

/-- Involution relation `aHat^2 = 1` in `DysonGroup A`. -/
@[simp, grind =]
theorem aHat_sq (A : Set ℤ) : aHat A ^ 2 = 1 := by
  rw [← mk_freeAHat, ← map_pow]
  exact eq_one_of_mem_dysonRels (Or.inl (Or.inl (Or.inl (Or.inr rfl))))

/-- Lamp commutation relation `⁅a, u_i⁆ = 1` in `DysonGroup A`. -/
@[simp, grind =]
theorem commutatorElement_a_u (A : Set ℤ) (i : ℤ) : ⁅a A, u A i⁆ = 1 := by
  rw [← mk_freeA, ← mk_freeU, ← map_commutatorElement]
  exact eq_one_of_mem_dysonRels (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

/-- Dual lamp commutation relation `⁅aHat, uHat_i⁆ = 1` in `DysonGroup A`. -/
@[simp, grind =]
theorem commutatorElement_aHat_uHat (A : Set ℤ) (i : ℤ) : ⁅aHat A, uHat A i⁆ = 1 := by
  rw [← mk_freeAHat, ← mk_freeUHat, ← map_commutatorElement]
  exact eq_one_of_mem_dysonRels (Or.inl (Or.inr ⟨i, rfl⟩))

/-- Amalgamation relation `u_j = uHat_j` in `DysonGroup A` for `j ∈ A`. -/
theorem u_eq_uHat_of_mem {A : Set ℤ} {j : ℤ} (hj : j ∈ A) : u A j = uHat A j := by
  rw [← mul_inv_eq_one, ← mk_freeU, ← mk_freeUHat, ← map_inv, ← map_mul]
  exact eq_one_of_mem_dysonRels (Or.inr ⟨j, hj, rfl⟩)

section Lift

variable {A : Set ℤ} {G : Type*} [Group G] (ga gaHat gt gtHat : G)
  (ha : ga ^ 2 = 1) (haHat : gaHat ^ 2 = 1)
  (hcomm : ∀ i : ℤ, ⁅ga, gt ^ i * ga * gt ^ (-i)⁆ = 1)
  (hcommHat : ∀ i : ℤ, ⁅gaHat, gtHat ^ i * gaHat * gtHat ^ (-i)⁆ = 1)
  (hamalg : ∀ j ∈ A, gt ^ j * ga * gt ^ (-j) = gtHat ^ j * gaHat * gtHat ^ (-j))

/-- Universal homomorphism lift `DysonGroup A →* G` from four elements of `G` satisfying the
defining relations of `DysonGroup A`. -/
def lift : DysonGroup A →* G :=
  PresentedGroup.toGroup
    (f := fun | .a => ga | .aHat => gaHat | .t => gt | .tHat => gtHat)
    fun w hw ↦ by
      rcases hw with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, hj, rfl⟩
      · simpa [DysonGen.freeA] using ha
      · simpa [DysonGen.freeAHat] using haHat
      · simpa [DysonGen.freeA, DysonGen.freeU, DysonGen.freeT] using hcomm i
      · simpa [DysonGen.freeAHat, DysonGen.freeUHat, DysonGen.freeTHat] using hcommHat i
      · simp only [DysonGen.freeU, DysonGen.freeUHat, DysonGen.freeT, DysonGen.freeA,
          DysonGen.freeTHat, DysonGen.freeAHat, map_mul, map_inv, map_zpow,
          FreeGroup.lift_apply_of]
        exact mul_inv_eq_one.mpr (hamalg j hj)

/-- `DysonGroup.lift` sends the first lamp generator `a A` to `ga`. -/
@[simp] theorem lift_a : lift ga gaHat gt gtHat ha haHat hcomm hcommHat hamalg (a A) = ga :=
  PresentedGroup.toGroup.of _

/-- `DysonGroup.lift` sends the second lamp generator `aHat A` to `gaHat`. -/
@[simp] theorem lift_aHat :
    lift ga gaHat gt gtHat ha haHat hcomm hcommHat hamalg (aHat A) = gaHat :=
  PresentedGroup.toGroup.of _

/-- `DysonGroup.lift` sends the first shift generator `t A` to `gt`. -/
@[simp] theorem lift_t : lift ga gaHat gt gtHat ha haHat hcomm hcommHat hamalg (t A) = gt :=
  PresentedGroup.toGroup.of _

/-- `DysonGroup.lift` sends the second shift generator `tHat A` to `gtHat`. -/
@[simp] theorem lift_tHat :
    lift ga gaHat gt gtHat ha haHat hcomm hcommHat hamalg (tHat A) = gtHat :=
  PresentedGroup.toGroup.of _

/-- `DysonGroup.lift` sends the `i`-th lamp element `u A i` to `gt ^ i * ga * gt ^ (-i)`. -/
@[simp] theorem lift_u (i : ℤ) :
    lift ga gaHat gt gtHat ha haHat hcomm hcommHat hamalg (u A i) = gt ^ i * ga * gt ^ (-i) := by
  simp [u, lift_a, lift_t]

/-- `DysonGroup.lift` sends `uHat A i` to `gtHat ^ i * gaHat * gtHat ^ (-i)`. -/
@[simp] theorem lift_uHat (i : ℤ) :
    lift ga gaHat gt gtHat ha haHat hcomm hcommHat hamalg (uHat A i) =
      gtHat ^ i * gaHat * gtHat ^ (-i) := by simp [uHat, lift_aHat, lift_tHat]

end Lift

/-- Homomorphisms out of `DysonGroup A` are determined by their values on `a`, `aHat`, `t`, and
`tHat`. -/
@[ext]
theorem hom_ext {A : Set ℤ} {G : Type*} [Group G] {φ ψ : DysonGroup A →* G}
    (ha : φ (a A) = ψ (a A)) (haHat : φ (aHat A) = ψ (aHat A))
    (ht : φ (t A) = ψ (t A)) (htHat : φ (tHat A) = ψ (tHat A)) : φ = ψ :=
  PresentedGroup.ext fun gen ↦ by cases gen <;> assumption

/-- Two homomorphisms out of `DysonGroup A` are equal iff they agree on `a`, `aHat`, `t`, `tHat`. -/
add_decl_doc DysonGroup.hom_ext_iff

/-- Canonical quotient homomorphism `DysonGroup A →* DysonGroup B` induced by an inclusion
`A ⊆ B`. -/
def mapOfSubset {A B : Set ℤ} (h : A ⊆ B) : DysonGroup A →* DysonGroup B :=
  lift (a B) (aHat B) (t B) (tHat B) (a_sq B) (aHat_sq B) (commutatorElement_a_u B)
    (commutatorElement_aHat_uHat B) fun _ hj ↦ u_eq_uHat_of_mem (h hj)

/-- `DysonGroup.mapOfSubset h` sends `a A` to `a B`. -/
@[simp] theorem mapOfSubset_a {A B : Set ℤ} (h : A ⊆ B) : mapOfSubset h (a A) = a B :=
  lift_a _ _ _ _ _ _ _ _ _

/-- `DysonGroup.mapOfSubset h` sends `aHat A` to `aHat B`. -/
@[simp] theorem mapOfSubset_aHat {A B : Set ℤ} (h : A ⊆ B) : mapOfSubset h (aHat A) = aHat B :=
  lift_aHat _ _ _ _ _ _ _ _ _

/-- `DysonGroup.mapOfSubset h` sends `t A` to `t B`. -/
@[simp] theorem mapOfSubset_t {A B : Set ℤ} (h : A ⊆ B) : mapOfSubset h (t A) = t B :=
  lift_t _ _ _ _ _ _ _ _ _

/-- `DysonGroup.mapOfSubset h` sends `tHat A` to `tHat B`. -/
@[simp] theorem mapOfSubset_tHat {A B : Set ℤ} (h : A ⊆ B) : mapOfSubset h (tHat A) = tHat B :=
  lift_tHat _ _ _ _ _ _ _ _ _

/-- `DysonGroup.mapOfSubset h` sends `u A i` to `u B i`. -/
@[simp] theorem mapOfSubset_u {A B : Set ℤ} (h : A ⊆ B) (i : ℤ) :
    mapOfSubset h (u A i) = u B i := by simp [u]

/-- `DysonGroup.mapOfSubset h` sends `uHat A i` to `uHat B i`. -/
@[simp] theorem mapOfSubset_uHat {A B : Set ℤ} (h : A ⊆ B) (i : ℤ) :
    mapOfSubset h (uHat A i) = uHat B i := by simp [uHat]

/-- For `A ⊆ B`, the canonical homomorphism `DysonGroup.mapOfSubset h` is surjective. -/
theorem mapOfSubset_surjective {A B : Set ℤ} (h : A ⊆ B) :
    Function.Surjective (mapOfSubset h) := by
  have hcomp : (mapOfSubset h).comp (mk A) = mk B :=
    FreeGroup.ext_hom _ _ fun
      | .a => mapOfSubset_a h
      | .aHat => mapOfSubset_aHat h
      | .t => mapOfSubset_t h
      | .tHat => mapOfSubset_tHat h
  have hsurjB : Function.Surjective (mk B) := QuotientGroup.mk'_surjective _
  rw [← hcomp, MonoidHom.coe_comp] at hsurjB
  exact hsurjB.of_comp

/-- Canonical `4`-generator marking `(a, aHat, t, tHat) : Fin 4 → DysonGroup A`. -/
def genFamily (A : Set ℤ) : Fin 4 → DysonGroup A :=
  fun i ↦ PresentedGroup.of (DysonGen.equivFinFour.symm i)

/-- Definitional unfolding of `DysonGroup.genFamily`. -/
theorem genFamily_def (A : Set ℤ) :
    genFamily A = fun i ↦ PresentedGroup.of (DysonGen.equivFinFour.symm i) := by rfl

/-- The `0`-th generator in `DysonGroup.genFamily A` is `a A`. -/
@[simp] theorem genFamily_zero (A : Set ℤ) : genFamily A 0 = a A := by rfl

/-- The `1`-st generator in `DysonGroup.genFamily A` is `aHat A`. -/
@[simp] theorem genFamily_one (A : Set ℤ) : genFamily A 1 = aHat A := by rfl

/-- The `2`-nd generator in `DysonGroup.genFamily A` is `t A`. -/
@[simp] theorem genFamily_two (A : Set ℤ) : genFamily A 2 = t A := by rfl

/-- The `3`-rd generator in `DysonGroup.genFamily A` is `tHat A`. -/
@[simp] theorem genFamily_three (A : Set ℤ) : genFamily A 3 = tHat A := by rfl

end DysonGroup

/-- Dyson's `4`-marked group `(L(A), genFamily A)` in `TauCeti.LimitGroup.MarkedGroup 4`. -/
def dysonMarkedGroup (A : Set ℤ) : TauCeti.LimitGroup.MarkedGroup 4 :=
  TauCeti.LimitGroup.MarkedGroup.ofMarking (DysonGroup.genFamily A)

/-- Definitional unfolding of `dysonMarkedGroup`. -/
theorem dysonMarkedGroup_def (A : Set ℤ) :
    dysonMarkedGroup A = TauCeti.LimitGroup.MarkedGroup.ofMarking (DysonGroup.genFamily A) := by rfl

end DysonPresentation

/-! ### 3. Modular Permutation Separation and Profinite Quotient Factorization -/

section DysonSeparation

attribute [local instance] commutatorElement

namespace DysonGroup

private def flipAtPerm {X : Type*} [DecidableEq X] (x : X) : Equiv.Perm (X × Bool) where
  toFun p := if p.1 = x then (p.1, !p.2) else p
  invFun p := if p.1 = x then (p.1, !p.2) else p
  left_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> simp
  right_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> simp

@[simp] private lemma flipAtPerm_apply {X : Type*} [DecidableEq X] (x : X) (p : X × Bool) :
    flipAtPerm x p = if p.1 = x then (p.1, !p.2) else p := by rfl

@[simp] private lemma flipAtPerm_sq {X : Type*} [DecidableEq X] (x : X) : flipAtPerm x ^ 2 = 1 := by
  ext ⟨y, b⟩ : 1
  simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, flipAtPerm_apply, Equiv.Perm.coe_one,
    id_eq]; split_ifs <;> simp

@[simp] private lemma commutatorElement_flipAtPerm {X : Type*} [DecidableEq X] (x y : X) :
    ⁅flipAtPerm x, flipAtPerm y⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_commute, Commute, SemiconjBy]; ext ⟨z, b⟩ : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, flipAtPerm_apply]
  by_cases hxy : x = y <;> by_cases hzx : z = x <;> by_cases hzy : z = y <;>
    simp [hxy, hzx, hzy, eq_comm]

private def liftFirstPerm {X : Type*} : Equiv.Perm X →* Equiv.Perm (X × Bool) where
  toFun τ := Equiv.prodCongr τ (Equiv.refl Bool)
  map_one' := by ext p : 1; rfl
  map_mul' _ _ := by ext p : 1; rfl

private lemma liftFirstPerm_zpow_conj_flipAtPerm {X : Type*} [DecidableEq X] (τ : Equiv.Perm X)
    (i : ℤ) (x : X) :
    liftFirstPerm τ ^ i * flipAtPerm x * liftFirstPerm τ ^ (-i) = flipAtPerm ((τ ^ i) x) := by
  rw [zpow_neg, ← map_zpow, ← map_inv]; ext ⟨y, b⟩ : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, flipAtPerm_apply, liftFirstPerm,
    MonoidHom.coe_mk, OneHom.coe_mk, Equiv.prodCongr_apply, Equiv.coe_refl]
  have h_iff : (τ ^ i)⁻¹ y = x ↔ y = (τ ^ i) x := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  split_ifs with h1 h2 h2
  · simp [h2]
  · exact False.elim (h2 (h_iff.mp h1))
  · exact False.elim (h1 (h_iff.mpr h2))
  · simp

@[simp] private lemma flipAtPerm_eq_iff {X : Type*} [DecidableEq X] (x y : X) :
    flipAtPerm x = flipAtPerm y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := congrArg (fun σ : Equiv.Perm (X × Bool) ↦ (σ (x, false)).2) h
  simp only [flipAtPerm_apply, ↓reduceIte, Bool.not_false] at h1
  split_ifs at h1 with hxy; exact hxy

private noncomputable def switchOutsidePerm {X : Type*} (S : Set X) : Equiv.Perm (X × Bool) where
  toFun p := by classical exact if p.1 ∈ S then p else (p.1, !p.2)
  invFun p := by classical exact if p.1 ∈ S then p else (p.1, !p.2)
  left_inv p := by classical dsimp only; split_ifs <;> simp
  right_inv p := by classical dsimp only; split_ifs <;> simp

@[simp] private lemma switchOutsidePerm_apply {X : Type*} (S : Set X) [DecidablePred (· ∈ S)]
    (p : X × Bool) : switchOutsidePerm S p = if p.1 ∈ S then p else (p.1, !p.2) := by
  simp only [switchOutsidePerm, Equiv.coe_fn_mk]; congr

private lemma conj_zpow_apply {X : Type*} (π τ : Equiv.Perm X) (j : ℤ) (x : X) :
    ((π * τ * π⁻¹) ^ j) (π x) = π ((τ ^ j) x) := by
  have h : (π * τ * π⁻¹) ^ j = π * τ ^ j * π⁻¹ := (map_zpow (MulAut.conj π) τ j).symm
  rw [h, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

private def shiftZModBoolPerm (n : ℕ) : Equiv.Perm (ZMod n × Bool) :=
  Equiv.prodCongr (Equiv.addRight (1 : ZMod n)) (Equiv.refl Bool)

@[simp] private lemma shiftZModBoolPerm_zpow_apply (n : ℕ) (m : ℤ) (x : ZMod n) (b : Bool) :
    (shiftZModBoolPerm n ^ m) (x, b) = (x + (m : ZMod n), b) := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    have hstep : shiftZModBoolPerm n (x, b) = (x + 1, b) := rfl
    rw [hstep, ih]; ext
    · dsimp only; push_cast; ring
    · rfl
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    have hstep : (shiftZModBoolPerm n)⁻¹ (x, b) = (x - 1, b) := by
      ext; · exact (sub_eq_add_neg x 1).symm
      · rfl
    rw [hstep, ih]; ext
    · dsimp only; push_cast; ring
    · rfl

/-- Modular permutation representation `DysonGroup A →* Equiv.Perm ((ZMod n × Bool) × Bool)`
separating `u A j` from `uHat A j` whenever `(j : ZMod n) ∉ (Int.cast : ℤ → ZMod n) '' A`. -/
noncomputable def sepHomZMod (A : Set ℤ) (n : ℕ) :
    DysonGroup A →* Equiv.Perm ((ZMod n × Bool) × Bool) :=
  let An : Set (ZMod n) := (Int.cast : ℤ → ZMod n) '' A
  let τ : Equiv.Perm (ZMod n × Bool) := shiftZModBoolPerm n
  let π : Equiv.Perm (ZMod n × Bool) := switchOutsidePerm An
  let τHat : Equiv.Perm (ZMod n × Bool) := π * τ * π⁻¹
  let x₀ : ZMod n × Bool := (0, false)
  let x₀Hat : ZMod n × Bool := π x₀
  lift (flipAtPerm x₀) (flipAtPerm x₀Hat) (liftFirstPerm τ) (liftFirstPerm τHat)
    (flipAtPerm_sq x₀) (flipAtPerm_sq x₀Hat)
    (fun i ↦ by rw [liftFirstPerm_zpow_conj_flipAtPerm]; exact commutatorElement_flipAtPerm _ _)
    (fun i ↦ by rw [liftFirstPerm_zpow_conj_flipAtPerm]; exact commutatorElement_flipAtPerm _ _)
    fun j hj ↦ by
      classical
      rw [liftFirstPerm_zpow_conj_flipAtPerm, liftFirstPerm_zpow_conj_flipAtPerm, flipAtPerm_eq_iff]
      dsimp only [τHat, x₀Hat, τ, x₀, π]
      have hjAn : (j : ZMod n) ∈ An := ⟨j, hj, rfl⟩
      rw [conj_zpow_apply, shiftZModBoolPerm_zpow_apply, zero_add, switchOutsidePerm_apply]
      simp only [hjAn, ↓reduceIte]

/-- Under `DysonGroup.sepHomZMod A n`, `u A j` and `uHat A j` have equal image if and only if
`(j : ZMod n)` lies in `(Int.cast : ℤ → ZMod n) '' A`. -/
theorem sepHomZMod_u_eq_uHat_iff (A : Set ℤ) (n : ℕ) (j : ℤ) :
    sepHomZMod A n (u A j) = sepHomZMod A n (uHat A j) ↔
      (j : ZMod n) ∈ (Int.cast : ℤ → ZMod n) '' A := by
  classical
  dsimp only [sepHomZMod]
  rw [lift_u, lift_uHat, liftFirstPerm_zpow_conj_flipAtPerm, liftFirstPerm_zpow_conj_flipAtPerm,
    flipAtPerm_eq_iff, conj_zpow_apply, shiftZModBoolPerm_zpow_apply, zero_add,
    switchOutsidePerm_apply]
  split_ifs with hj <;> simp [hj]

/-- Every Dyson group `DysonGroup A` is nontrivial (`a A ≠ 1`). -/
instance instNontrivial (A : Set ℤ) : Nontrivial (DysonGroup A) := by
  refine ⟨⟨a A, 1, fun h ↦ ?_⟩⟩
  have heval := congrArg
    (fun g : DysonGroup A ↦ (sepHomZMod A 0 g (((0 : ZMod 0), false), false)).2) h
  dsimp only [sepHomZMod] at heval
  rw [lift_a, map_one, flipAtPerm_apply] at heval
  nomatch heval

/-- In `DysonGroup A`, the lamp elements `u A j` and `uHat A j` agree if and only if `j ∈ A`. -/
@[simp, grind =]
theorem u_eq_uHat_iff (A : Set ℤ) (j : ℤ) : u A j = uHat A j ↔ j ∈ A := by
  refine ⟨fun h ↦ ?_, u_eq_uHat_of_mem⟩
  obtain ⟨i, hiA, hij⟩ := (sepHomZMod_u_eq_uHat_iff A 0 j).mp (congrArg (sepHomZMod A 0) h)
  have hij' : i = j := by simpa using hij
  exact hij' ▸ hiA

end DysonGroup

/-- Inclusion of normal closures `dysonNormalSubgroup A ≤ dysonNormalSubgroup B` holds if and only
if `A ⊆ B`. -/
@[simp, grind =]
theorem dysonNormalSubgroup_le_iff_subset (A B : Set ℤ) :
    dysonNormalSubgroup A ≤ dysonNormalSubgroup B ↔ A ⊆ B := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ Subgroup.normalClosure_mono fun w hw ↦ ?_⟩
  · rw [← DysonGroup.u_eq_uHat_iff B j]
    have h_eq : DysonGroup.u A j = DysonGroup.uHat A j := DysonGroup.u_eq_uHat_of_mem hj
    rw [← mul_inv_eq_one, ← DysonGroup.mk_freeU, ← DysonGroup.mk_freeUHat, ← map_inv,
      ← map_mul, ← MonoidHom.mem_ker, DysonGroup.ker_mk] at h_eq ⊢
    exact h h_eq
  · rcases hw with (((hw | hw) | hw) | ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hw))
    · exact Or.inl (Or.inl (Or.inr hw))
    · exact Or.inl (Or.inr hw)
    · exact Or.inr ⟨j, h hj, rfl⟩

/-- The normal-subgroup family `A ↦ dysonNormalSubgroup A` on `Set ℤ` is injective. -/
theorem dysonNormalSubgroup_injective : Function.Injective dysonNormalSubgroup :=
  fun A B h ↦ Set.Subset.antisymm
    ((dysonNormalSubgroup_le_iff_subset A B).mp h.le)
    ((dysonNormalSubgroup_le_iff_subset B A).mp h.ge)

private lemma freeGroupCongr_mem_dysonMarkedGroup_ker_iff (A : Set ℤ) (w : FreeGroup DysonGen) :
    FreeGroup.freeGroupCongr DysonGen.equivFinFour w ∈ (dysonMarkedGroup A).ker ↔
      w ∈ dysonNormalSubgroup A := by
  rw [dysonMarkedGroup_def, TauCeti.LimitGroup.MarkedGroup.mem_ofMarking_ker,
    ← DysonGroup.ker_mk, MonoidHom.mem_ker]
  have hcomp :
      (FreeGroup.lift (DysonGroup.genFamily A)).comp
          (FreeGroup.freeGroupCongr DysonGen.equivFinFour).toMonoidHom =
        DysonGroup.mk A := FreeGroup.ext_hom _ _ fun gen ↦ by cases gen <;> rfl
  exact Iff.of_eq (congrArg (· = 1) (DFunLike.congr_fun hcomp w))

/-- Kernel inclusion `(dysonMarkedGroup A).ker ≤ (dysonMarkedGroup B).ker` in
`TauCeti.LimitGroup.MarkedGroup 4` holds if and only if `A ⊆ B`. -/
@[simp, grind =]
theorem dysonMarkedGroup_ker_le_iff_subset (A B : Set ℤ) :
    (dysonMarkedGroup A).ker ≤ (dysonMarkedGroup B).ker ↔ A ⊆ B := by
  rw [← dysonNormalSubgroup_le_iff_subset]
  let e := FreeGroup.freeGroupCongr DysonGen.equivFinFour
  refine ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · exact (freeGroupCongr_mem_dysonMarkedGroup_ker_iff B w).mp
      (h ((freeGroupCongr_mem_dysonMarkedGroup_ker_iff A w).mpr hw))
  · obtain ⟨w, rfl⟩ := e.surjective u
    exact (freeGroupCongr_mem_dysonMarkedGroup_ker_iff B w).mpr
      (h ((freeGroupCongr_mem_dysonMarkedGroup_ker_iff A w).mp hu))

/-- The continuum family `A ↦ dysonMarkedGroup A` from `Set ℤ` into
`TauCeti.LimitGroup.MarkedGroup 4` is injective. -/
theorem dysonMarkedGroup_injective : Function.Injective dysonMarkedGroup :=
  fun A B h ↦ Set.Subset.antisymm
    ((dysonMarkedGroup_ker_le_iff_subset A B).mp (congrArg TauCeti.LimitGroup.MarkedGroup.ker h).le)
    ((dysonMarkedGroup_ker_le_iff_subset B A).mp (congrArg TauCeti.LimitGroup.MarkedGroup.ker h).ge)

/-- Quotient dominance `dysonMarkedGroup B ≤ dysonMarkedGroup A` in
`TauCeti.LimitGroup.MarkedGroup 4` holds if and only if `A ⊆ B`. -/
@[simp, grind =]
theorem dysonMarkedGroup_le_iff_subset (A B : Set ℤ) :
    dysonMarkedGroup B ≤ dysonMarkedGroup A ↔ A ⊆ B := by
  rw [TauCeti.LimitGroup.MarkedGroup.le_def, dysonMarkedGroup_ker_le_iff_subset]

/-- Bundled order-reversing embedding `A ↦ OrderDual.toDual (dysonMarkedGroup A)` from `Set ℤ`
into `(TauCeti.LimitGroup.MarkedGroup 4)ᵒᵈ`. -/
def dysonMarkedGroupOrderEmbedding : Set ℤ ↪o (TauCeti.LimitGroup.MarkedGroup 4)ᵒᵈ :=
  OrderEmbedding.ofMapLEIff (fun A ↦ OrderDual.toDual (dysonMarkedGroup A))
    dysonMarkedGroup_le_iff_subset

/-- Definitional unfolding of `dysonMarkedGroupOrderEmbedding`. -/
theorem dysonMarkedGroupOrderEmbedding_def :
    dysonMarkedGroupOrderEmbedding =
      OrderEmbedding.ofMapLEIff (fun A ↦ OrderDual.toDual (dysonMarkedGroup A))
        dysonMarkedGroup_le_iff_subset := by rfl

/-- Applying `dysonMarkedGroupOrderEmbedding` sends `A` to
`OrderDual.toDual (dysonMarkedGroup A)`. -/
@[simp, grind =]
theorem dysonMarkedGroupOrderEmbedding_apply (A : Set ℤ) :
    dysonMarkedGroupOrderEmbedding A = OrderDual.toDual (dysonMarkedGroup A) := by rfl

/-- Unwrapping `OrderDual.ofDual` after `dysonMarkedGroupOrderEmbedding` recovers
`dysonMarkedGroup A`. -/
@[grind =]
theorem ofDual_dysonMarkedGroupOrderEmbedding_apply (A : Set ℤ) :
    OrderDual.ofDual (dysonMarkedGroupOrderEmbedding A) = dysonMarkedGroup A := by rfl

namespace DysonGroup

/-- Any homomorphism `φ : DysonGroup A →* H` into a finite group `H` identifies `φ (u A j)` and
`φ (uHat A j)` for every `j ∈ Int.profiniteClosure A`. -/
theorem map_u_eq_map_uHat_of_mem_profiniteClosure {A : Set ℤ} {H : Type*} [Group H] [Finite H]
    (φ : DysonGroup A →* H) {j : ℤ} (hj : j ∈ Int.profiniteClosure A) :
    φ (u A j) = φ (uHat A j) := by
  have : Fintype H := Fintype.ofFinite H
  obtain ⟨i, hiA, q, hq⟩ := Int.mem_profiniteClosure_iff.mp hj (Fintype.card H) Fintype.card_pos
  have hjeq : j = i + (Fintype.card H : ℤ) * q := by linear_combination hq
  have zpow_card_mul (x : H) (m : ℤ) : x ^ (i + (Fintype.card H : ℤ) * m) = x ^ i := by
    rw [zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, mul_one]
  have zpow_card_mul_neg (x : H) (m : ℤ) : x ^ (-(i + (Fintype.card H : ℤ) * m)) = x ^ (-i) := by
    have hneg : -(i + (Fintype.card H : ℤ) * m) = -i + (Fintype.card H : ℤ) * (-m) := by ring
    rw [hneg, zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, mul_one]
  have hu_eq : φ (u A j) = φ (u A i) := by
    simp only [u, map_mul, map_zpow, hjeq, zpow_card_mul, zpow_card_mul_neg]
  have huHat_eq : φ (uHat A j) = φ (uHat A i) := by
    simp only [uHat, map_mul, map_zpow, hjeq, zpow_card_mul, zpow_card_mul_neg]
  rw [hu_eq, huHat_eq, u_eq_uHat_of_mem hiA]

/-- In `DysonGroup A`, `u A j * (uHat A j)⁻¹` lies in `Group.finiteResidual (DysonGroup A)` if and
only if `j ∈ Int.profiniteClosure A`. -/
theorem u_mul_uHat_inv_mem_finiteResidual_iff (A : Set ℤ) (j : ℤ) :
    u A j * (uHat A j)⁻¹ ∈ Group.finiteResidual (DysonGroup A) ↔ j ∈ Int.profiniteClosure A := by
  rw [Group.mem_finiteResidual_iff]
  refine ⟨fun hres ↦ Int.mem_profiniteClosure_iff.mpr fun k hk ↦ ?_, fun hj H _ _ φ ↦ by
    simpa only [map_mul, map_inv, mul_inv_eq_one] using
      map_u_eq_map_uHat_of_mem_profiniteClosure φ hj⟩
  have : NeZero k := ⟨hk.ne'⟩
  have h_eq : sepHomZMod A k (u A j) = sepHomZMod A k (uHat A j) := by
    refine mul_inv_eq_one.mp ?_; rw [← map_inv, ← map_mul]
    exact hres (Equiv.Perm ((ZMod k × Bool) × Bool)) (sepHomZMod A k)
  obtain ⟨i, hiA, hij⟩ := (sepHomZMod_u_eq_uHat_iff A k j).mp h_eq
  exact ⟨i, hiA, (ZMod.intCast_eq_intCast_iff_dvd_sub i j k).mp hij⟩

/-- Universal profinite-closure factorization lift: every homomorphism `φ : DysonGroup A →* H` into
a finite group `H` descends to `DysonGroup (Int.profiniteClosure A) →* H`. -/
def liftProfiniteClosure {A : Set ℤ} {H : Type*} [Group H] [Finite H]
    (φ : DysonGroup A →* H) : DysonGroup (Int.profiniteClosure A) →* H :=
  lift (φ (a A)) (φ (aHat A)) (φ (t A)) (φ (tHat A))
    (by rw [← map_pow, a_sq, map_one]) (by rw [← map_pow, aHat_sq, map_one])
    (fun i ↦ by simpa [u] using congrArg φ (commutatorElement_a_u A i))
    (fun i ↦ by simpa [uHat] using congrArg φ (commutatorElement_aHat_uHat A i))
    fun j hj ↦ by simpa [u, uHat] using map_u_eq_map_uHat_of_mem_profiniteClosure φ hj

/-- Precomposing `DysonGroup.liftProfiniteClosure φ` with
`mapOfSubset (Int.subset_profiniteClosure A)` recovers `φ`. -/
@[simp]
theorem liftProfiniteClosure_comp_mapOfSubset {A : Set ℤ} {H : Type*} [Group H] [Finite H]
    (φ : DysonGroup A →* H) :
    (liftProfiniteClosure φ).comp (mapOfSubset (Int.subset_profiniteClosure A)) = φ :=
  hom_ext (by simp [liftProfiniteClosure]) (by simp [liftProfiniteClosure])
    (by simp [liftProfiniteClosure]) (by simp [liftProfiniteClosure])

/-- Every homomorphism `φ : DysonGroup A →* H` into a finite group `H` factors uniquely through
`mapOfSubset (Int.subset_profiniteClosure A)`. -/
theorem existsUnique_factor_profiniteClosure {A : Set ℤ} {H : Type*} [Group H] [Finite H]
    (φ : DysonGroup A →* H) :
    ∃! ψ : DysonGroup (Int.profiniteClosure A) →* H,
      ψ.comp (mapOfSubset (Int.subset_profiniteClosure A)) = φ :=
  ⟨liftProfiniteClosure φ, liftProfiniteClosure_comp_mapOfSubset φ, fun _ hψ ↦
    hom_ext (by simpa [liftProfiniteClosure] using DFunLike.congr_fun hψ (a A))
      (by simpa [liftProfiniteClosure] using DFunLike.congr_fun hψ (aHat A))
      (by simpa [liftProfiniteClosure] using DFunLike.congr_fun hψ (t A))
      (by simpa [liftProfiniteClosure] using DFunLike.congr_fun hψ (tHat A))⟩

/-- Whenever `A ⊆ ℤ` is not closed in the profinite topology on `ℤ`, `DysonGroup A` is not
residually finite. -/
theorem not_residuallyFinite_of_not_isProfiniteClosed {A : Set ℤ}
    (hA : ¬ Int.IsProfiniteClosed A) : ¬ Group.ResiduallyFinite (DysonGroup A) := by
  rw [← Int.profiniteClosure_eq_self_iff_isProfiniteClosed] at hA
  have hnot : ¬ Int.profiniteClosure A ⊆ A :=
    fun h ↦ hA (Set.Subset.antisymm h (Int.subset_profiniteClosure A))
  rw [Set.not_subset] at hnot
  obtain ⟨j, hj_cl, hj_not⟩ := hnot
  intro hRF
  have hmem : u A j * (uHat A j)⁻¹ ∈ Group.finiteResidual (DysonGroup A) :=
    (u_mul_uHat_inv_mem_finiteResidual_iff A j).mpr hj_cl
  rw [Group.finiteResidual_eq_bot_iff.mpr hRF, Subgroup.mem_bot, mul_inv_eq_one,
    u_eq_uHat_iff] at hmem
  exact hj_not hmem

/-- For every `j₀ : ℤ`, Dyson's punctured-integer double `DysonGroup (Set.univ \ {j₀})` is not
residually finite. -/
theorem not_residuallyFinite_univ_diff_singleton (j₀ : ℤ) :
    ¬ Group.ResiduallyFinite (DysonGroup (Set.univ \ {j₀})) :=
  not_residuallyFinite_of_not_isProfiniteClosed (Int.not_isProfiniteClosed_univ_diff_singleton j₀)

end DysonGroup

end DysonSeparation
