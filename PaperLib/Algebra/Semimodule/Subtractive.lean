module

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Semiring.BourneQuotient
public import Mathlib.Algebra.Module.Congruence.Defs

/-!
# Subtractive (`k`-)Subsemimodules, Bourne Congruence, and Strong Subsemimodules

Reusable infrastructure for subtractive (`k`-)subsemimodules, the subtractive closure operator,
Bourne module congruences and quotient semimodules, and strong subsemimodules over general
unital semirings.

## Main declarations

* `Submodule.IsSubtractive`: typeclass predicate for subtractive (`k`-)subsemimodules
  (`x + y ∈ N → y ∈ N → x ∈ N`), with closure under `⊥`, `⊤`, intersections, linear preimages,
  kernels, and all submodules over rings.
* `Submodule.subtractiveClosure`: the smallest subtractive subsemimodule containing `N`, with
  minimality, monotonicity, idempotence, and fixed-point characterizations.
* `Submodule.bourneCon`, `Submodule.mkBourne`, `Submodule.liftBourne`: the Bourne module
  congruence on `M` induced by `N`, canonical projection `M →ₗ[R] N.bourneCon.Quotient` with
  kernel `N.subtractiveClosure`, and universal property for maps vanishing on `N`.
* `Submodule.IsStrong`: typeclass predicate for strong subsemimodules
  (`x + y ∈ N → x ∈ N ∧ y ∈ N`), implication to `Submodule.IsSubtractive`, equivalence
  `(⊥ : Submodule R M).IsStrong ↔ IsZeroSumFree M`, and collapse to `⊤` over additive groups.
* Concrete separating witnesses over `ℕ` and `ℤ`: `Submodule.isStrong_bot_nat`,
  `Submodule.isSubtractive_span_two_nat`, `Submodule.not_isStrong_span_two_nat`,
  `Submodule.not_isSubtractive_span_two_three_nat`, and `Submodule.not_isStrong_bot_int`.
-/

public section

namespace Submodule

/-! ### Subtractive (`k`-)subsemimodules -/

section SubtractiveSemiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A subsemimodule `N ≤ M` is *subtractive* (or a `k`-subsemimodule) if `x + y ∈ N` and
`y ∈ N` imply `x ∈ N` for all `x, y : M`. -/
protected class IsSubtractive (N : Submodule R M) : Prop where
  /-- Right cancellation of membership under addition. -/
  mem_of_add_mem {x y : M} : x + y ∈ N → y ∈ N → x ∈ N

/-- Characterization of subtractive subsemimodules by right additive membership cancellation. -/
@[simp, grind =]
theorem isSubtractive_iff {N : Submodule R M} :
    N.IsSubtractive ↔ ∀ ⦃x y : M⦄, x + y ∈ N → y ∈ N → x ∈ N :=
  ⟨fun h _ _ hxy hy ↦ h.mem_of_add_mem hxy hy, fun h ↦ ⟨fun hxy hy ↦ h hxy hy⟩⟩

/-- In a subtractive subsemimodule `N`, `x + y ∈ N` and `x ∈ N` imply `y ∈ N`. -/
theorem IsSubtractive.mem_of_add_mem_left {N : Submodule R M} (hN : N.IsSubtractive)
    {x y : M} (hxy : x + y ∈ N) (hx : x ∈ N) : y ∈ N :=
  hN.mem_of_add_mem (add_comm x y ▸ hxy) hx

/-- For `y ∈ N` in a subtractive subsemimodule `N`, `x + y ∈ N` holds iff `x ∈ N`. -/
theorem IsSubtractive.add_mem_iff_left {N : Submodule R M} [N.IsSubtractive] {x y : M}
    (hy : y ∈ N) : x + y ∈ N ↔ x ∈ N :=
  ⟨fun h ↦ IsSubtractive.mem_of_add_mem h hy, fun h ↦ N.add_mem h hy⟩

/-- For `x ∈ N` in a subtractive subsemimodule `N`, `x + y ∈ N` holds iff `y ∈ N`. -/
theorem IsSubtractive.add_mem_iff_right {N : Submodule R M} [N.IsSubtractive] {x y : M}
    (hx : x ∈ N) : x + y ∈ N ↔ y ∈ N :=
  ⟨fun h ↦ IsSubtractive.mem_of_add_mem (add_comm x y ▸ h) hx, fun h ↦ N.add_mem hx h⟩

/-- Viewing a left ideal `I : Ideal R` as an `R`-submodule of `R`, `Submodule.IsSubtractive`
coincides with `Ideal.IsSubtractive`. -/
theorem isSubtractive_ideal_iff {I : Ideal R} :
    Submodule.IsSubtractive (I : Submodule R R) ↔ Ideal.IsSubtractive I :=
  ⟨fun h ↦ Ideal.isSubtractive_iff.mpr fun _ _ hxy hy ↦ h.mem_of_add_mem hxy hy,
    fun h ↦ ⟨fun hxy hy ↦ h.mem_of_add_mem hxy hy⟩⟩

/-- The zero subsemimodule `⊥` of any semimodule is subtractive. -/
instance instIsSubtractiveBot : (⊥ : Submodule R M).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [mem_bot] at hxy hy ⊢; rw [hy, add_zero] at hxy; exact hxy

/-- The improper subsemimodule `⊤` is subtractive. -/
instance instIsSubtractiveTop : (⊤ : Submodule R M).IsSubtractive where
  mem_of_add_mem _ _ := trivial

/-- The intersection of two subtractive subsemimodules is subtractive. -/
instance instIsSubtractiveInf (N₁ N₂ : Submodule R M) [N₁.IsSubtractive] [N₂.IsSubtractive] :
    (N₁ ⊓ N₂).IsSubtractive where
  mem_of_add_mem hxy hy :=
    ⟨IsSubtractive.mem_of_add_mem hxy.1 hy.1, IsSubtractive.mem_of_add_mem hxy.2 hy.2⟩

/-- An indexed intersection of subtractive subsemimodules is subtractive. -/
instance instIsSubtractiveIInf {ι : Sort*} (N : ι → Submodule R M)
    [∀ i, (N i).IsSubtractive] : (⨅ i, N i).IsSubtractive where
  mem_of_add_mem hxy hy :=
    (mem_iInf N).mpr fun i ↦
      IsSubtractive.mem_of_add_mem ((mem_iInf N).mp hxy i) ((mem_iInf N).mp hy i)

/-- Arbitrary intersections of subtractive subsemimodules are subtractive. -/
theorem isSubtractive_sInf {S : Set (Submodule R M)} (hS : ∀ N ∈ S, N.IsSubtractive) :
    (sInf S).IsSubtractive where
  mem_of_add_mem hxy hy :=
    mem_sInf.mpr fun N hN ↦
      have := hS N hN
      IsSubtractive.mem_of_add_mem (mem_sInf.mp hxy N hN) (mem_sInf.mp hy N hN)

/-- Preimages of subtractive subsemimodules under `R`-linear maps are subtractive. -/
instance instIsSubtractiveComap {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : M →ₗ[R] M') (N : Submodule R M') [N.IsSubtractive] : (N.comap f).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [mem_comap] at hxy hy ⊢; rw [map_add] at hxy; exact IsSubtractive.mem_of_add_mem hxy hy

/-- The kernel `LinearMap.ker f` of any `R`-linear map is a subtractive subsemimodule. -/
instance instIsSubtractiveKer {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : M →ₗ[R] M') : (LinearMap.ker f).IsSubtractive :=
  instIsSubtractiveComap f ⊥

end SubtractiveSemiring

section SubtractiveRing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every submodule of a module over a ring is subtractive. -/
instance instIsSubtractiveOfRing (N : Submodule R M) : N.IsSubtractive where
  mem_of_add_mem hxy hy := (N.add_mem_iff_left hy).mp hxy

end SubtractiveRing

/-! ### The `k`-closure (`subtractiveClosure`) operator -/

section SubtractiveClosure

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The subtractive closure (`k`-closure) of a subsemimodule `N ≤ M`, consisting of all `x : M`
such that `x + y ∈ N` for some `y ∈ N`. -/
def subtractiveClosure (N : Submodule R M) : Submodule R M where
  carrier := {x : M | ∃ y ∈ N, x + y ∈ N}
  zero_mem' := ⟨0, N.zero_mem, by rw [zero_add]; exact N.zero_mem⟩
  add_mem' := fun {_ _} ⟨y₁, hy₁, hx₁⟩ ⟨y₂, hy₂, hx₂⟩ ↦
    ⟨y₁ + y₂, N.add_mem hy₁ hy₂, by rw [add_add_add_comm]; exact N.add_mem hx₁ hx₂⟩
  smul_mem' := fun r {_} ⟨y, hy, hxy⟩ ↦
    ⟨r • y, N.smul_mem r hy, by rw [← smul_add]; exact N.smul_mem r hxy⟩

/-- Carrier characterization of `Submodule.subtractiveClosure`. -/
theorem subtractiveClosure_def (N : Submodule R M) :
    (N.subtractiveClosure : Set M) = {x : M | ∃ y ∈ N, x + y ∈ N} := (rfl)

/-- An element `x : M` belongs to `N.subtractiveClosure` iff `x + y ∈ N` for some `y ∈ N`. -/
@[simp, grind =]
theorem mem_subtractiveClosure_iff {N : Submodule R M} {x : M} :
    x ∈ N.subtractiveClosure ↔ ∃ y ∈ N, x + y ∈ N := Iff.rfl

/-- Every subsemimodule is contained in its subtractive closure. -/
theorem le_subtractiveClosure {N : Submodule R M} : N ≤ N.subtractiveClosure :=
  fun x hx ↦ ⟨0, N.zero_mem, by rwa [add_zero]⟩

/-- The subtractive closure `N.subtractiveClosure` is subtractive. -/
instance instIsSubtractiveSubtractiveClosure (N : Submodule R M) :
    N.subtractiveClosure.IsSubtractive where
  mem_of_add_mem {x z} := fun ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦ by
    refine ⟨(z + y₂) + y₁, N.add_mem h₂ hy₁, ?_⟩
    have heq : x + ((z + y₂) + y₁) = ((x + z) + y₁) + y₂ := by ac_rfl
    rw [heq]; exact N.add_mem h₁ hy₂

/-- `N.subtractiveClosure` is the smallest subtractive subsemimodule containing `N`. -/
theorem subtractiveClosure_minimal {N K : Submodule R M} (hNK : N ≤ K) (hK : K.IsSubtractive) :
    N.subtractiveClosure ≤ K :=
  fun _ ⟨_, hy, hxy⟩ ↦ hK.mem_of_add_mem (hNK hxy) (hNK hy)

/-- For a subtractive subsemimodule `K`, `N.subtractiveClosure ≤ K` holds iff `N ≤ K`. -/
@[simp]
theorem subtractiveClosure_le_iff {N K : Submodule R M} [K.IsSubtractive] :
    N.subtractiveClosure ≤ K ↔ N ≤ K :=
  ⟨le_subtractiveClosure.trans, fun hNK ↦ subtractiveClosure_minimal hNK inferInstance⟩

/-- Monotonicity of `Submodule.subtractiveClosure`. -/
@[gcongr, mono]
theorem subtractiveClosure_mono : Monotone (subtractiveClosure (R := R) (M := M)) :=
  fun _ _ hNK ↦ subtractiveClosure_minimal (hNK.trans le_subtractiveClosure) inferInstance

/-- Taking the subtractive closure of a subtractive subsemimodule returns itself. -/
@[simp]
theorem subtractiveClosure_eq_self {N : Submodule R M} [N.IsSubtractive] :
    N.subtractiveClosure = N :=
  le_antisymm (subtractiveClosure_minimal le_rfl inferInstance) le_subtractiveClosure

/-- Idempotence of `Submodule.subtractiveClosure`. -/
@[grind =]
theorem subtractiveClosure_idem {N : Submodule R M} :
    N.subtractiveClosure.subtractiveClosure = N.subtractiveClosure :=
  subtractiveClosure_eq_self

/-- A subsemimodule equals its subtractive closure iff it is subtractive. -/
theorem subtractiveClosure_eq_self_iff {N : Submodule R M} :
    N.subtractiveClosure = N ↔ N.IsSubtractive :=
  ⟨fun h ↦ h ▸ inferInstanceAs N.subtractiveClosure.IsSubtractive,
    fun h ↦ @subtractiveClosure_eq_self R M _ _ _ N h⟩

end SubtractiveClosure

/-! ### Bourne module congruence and universal lift -/

section BourneCon

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The Bourne module congruence on `M` induced by a subsemimodule `N ≤ M`, relating `x` and `y`
when `x + u = y + v` for some `u, v ∈ N`. -/
def bourneCon (N : Submodule R M) : ModuleCon R M where
  r x y := ∃ u ∈ N, ∃ v ∈ N, x + u = y + v
  iseqv :=
    { refl x := ⟨0, N.zero_mem, 0, N.zero_mem, rfl⟩
      symm := fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.symm⟩
      trans := by
        rintro x y z ⟨u₁, hu₁, v₁, hv₁, h₁⟩ ⟨u₂, hu₂, v₂, hv₂, h₂⟩
        refine ⟨u₁ + u₂, N.add_mem hu₁ hu₂, v₂ + v₁, N.add_mem hv₂ hv₁, ?_⟩
        calc x + (u₁ + u₂) = (x + u₁) + u₂ := (add_assoc x u₁ u₂).symm
          _ = (y + v₁) + u₂ := by rw [h₁]
          _ = (y + u₂) + v₁ := by ac_rfl
          _ = (z + v₂) + v₁ := by rw [h₂]
          _ = z + (v₂ + v₁) := add_assoc z v₂ v₁ }
  add' := by
    rintro x₁ y₁ x₂ y₂ ⟨u₁, hu₁, v₁, hv₁, h₁⟩ ⟨u₂, hu₂, v₂, hv₂, h₂⟩
    refine ⟨u₁ + u₂, N.add_mem hu₁ hu₂, v₁ + v₂, N.add_mem hv₁ hv₂, ?_⟩
    calc (x₁ + x₂) + (u₁ + u₂) = (x₁ + u₁) + (x₂ + u₂) := add_add_add_comm x₁ x₂ u₁ u₂
      _ = (y₁ + v₁) + (y₂ + v₂) := by rw [h₁, h₂]
      _ = (y₁ + y₂) + (v₁ + v₂) := (add_add_add_comm y₁ y₂ v₁ v₂).symm
  smul s {_ _} := fun ⟨u, hu, v, hv, h⟩ ↦
    ⟨s • u, N.smul_mem s hu, s • v, N.smul_mem s hv, by rw [← smul_add, ← smul_add, h]⟩

/-- Underlying relation of `Submodule.bourneCon`. -/
theorem bourneCon_def (N : Submodule R M) :
    N.bourneCon.r = fun x y ↦ ∃ u ∈ N, ∃ v ∈ N, x + u = y + v := (rfl)

/-- Characterization of the Bourne congruence relation `N.bourneCon.r x y`. -/
@[simp]
theorem bourneCon_rel_iff {N : Submodule R M} {x y : M} :
    N.bourneCon.r x y ↔ ∃ u ∈ N, ∃ v ∈ N, x + u = y + v := Iff.rfl

/-- The canonical surjective `R`-linear projection `M →ₗ[R] N.bourneCon.Quotient`. -/
def mkBourne (N : Submodule R M) : M →ₗ[R] N.bourneCon.Quotient where
  toAddHom := N.bourneCon.toAddCon.mk'.toAddHom
  map_smul' _ _ := rfl

/-- Definitional unfolding of `Submodule.mkBourne`. -/
theorem mkBourne_def (N : Submodule R M) :
    mkBourne N = { toAddHom := N.bourneCon.toAddCon.mk'.toAddHom, map_smul' := fun _ _ ↦ rfl } :=
  (rfl)

/-- Two elements have equal images under `mkBourne N` iff they are related by `N.bourneCon`. -/
@[simp, grind =]
theorem mkBourne_eq_iff (N : Submodule R M) {x y : M} :
    mkBourne N x = mkBourne N y ↔ N.bourneCon.r x y := Quotient.eq''

/-- `Submodule.mkBourne N` is surjective. -/
theorem mkBourne_surjective (N : Submodule R M) : Function.Surjective (mkBourne N) :=
  Quotient.mk''_surjective

/-- The kernel of `Submodule.mkBourne N` equals `N.subtractiveClosure`. -/
@[simp]
theorem ker_mkBourne (N : Submodule R M) :
    LinearMap.ker (mkBourne N) = N.subtractiveClosure := by
  ext x
  rw [LinearMap.mem_ker, ← map_zero (mkBourne N), mkBourne_eq_iff, bourneCon_rel_iff,
    mem_subtractiveClosure_iff]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, hu, by rwa [h, zero_add]⟩,
    fun ⟨u, hu, hxu⟩ ↦ ⟨u, hu, x + u, hxu, (zero_add (x + u)).symm⟩⟩

/-- An element maps to `0` under `mkBourne N` iff it lies in `N.subtractiveClosure`. -/
theorem mkBourne_eq_zero_iff (N : Submodule R M) {x : M} :
    mkBourne N x = 0 ↔ x ∈ N.subtractiveClosure := by rw [← LinearMap.mem_ker, ker_mkBourne]

/-- The kernel of `mkBourne N` equals `N` if and only if `N` is subtractive. -/
theorem ker_mkBourne_eq_self_iff (N : Submodule R M) :
    LinearMap.ker (mkBourne N) = N ↔ N.IsSubtractive := by
  rw [ker_mkBourne, subtractiveClosure_eq_self_iff]

/-- Universal lift: an `R`-linear map `g : M →ₗ[R] P` vanishing on `N` descends to
`N.bourneCon.Quotient →ₗ[R] P`. -/
def liftBourne {P : Type*} [AddCommMonoid P] [Module R P] (N : Submodule R M) (g : M →ₗ[R] P)
    (hg : N ≤ LinearMap.ker g) : N.bourneCon.Quotient →ₗ[R] P where
  toAddHom := (N.bourneCon.toAddCon.lift g.toAddMonoidHom fun x y ⟨u, hu, v, hv, huv⟩ ↦ by
    have hgu : g u = 0 := LinearMap.mem_ker.mp (hg hu)
    have hgv : g v = 0 := LinearMap.mem_ker.mp (hg hv)
    calc g x = g x + g u := by rw [hgu, add_zero]
      _ = g (x + u) := (map_add g x u).symm
      _ = g (y + v) := by rw [huv]
      _ = g y + g v := map_add g y v
      _ = g y := by rw [hgv, add_zero]).toAddHom
  map_smul' r := by rintro ⟨x⟩; exact g.map_smul r x

/-- Evaluating `Submodule.liftBourne` at `mkBourne N x` yields `g x`. -/
@[simp, grind =]
theorem liftBourne_mkBourne {P : Type*} [AddCommMonoid P] [Module R P] (N : Submodule R M)
    (g : M →ₗ[R] P) (hg : N ≤ LinearMap.ker g) (x : M) :
    liftBourne N g hg (mkBourne N x) = g x := (rfl)

end BourneCon

/-! ### Strong subsemimodules -/

section StrongSemiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A subsemimodule `N ≤ M` is *strong* if `x + y ∈ N` implies `x ∈ N ∧ y ∈ N`. -/
protected class IsStrong (N : Submodule R M) : Prop where
  /-- Both summands belong to `N` whenever their sum does. -/
  mem_and_mem_of_add_mem {x y : M} : x + y ∈ N → x ∈ N ∧ y ∈ N

/-- Characterization of strong subsemimodules. -/
@[simp, grind =]
theorem isStrong_iff {N : Submodule R M} :
    N.IsStrong ↔ ∀ ⦃x y : M⦄, x + y ∈ N → x ∈ N ∧ y ∈ N :=
  ⟨fun h _ _ hxy ↦ h.mem_and_mem_of_add_mem hxy, fun h ↦ ⟨fun hxy ↦ h hxy⟩⟩

/-- Every strong subsemimodule is subtractive. -/
theorem IsStrong.isSubtractive {N : Submodule R M} (hN : N.IsStrong) : N.IsSubtractive :=
  ⟨fun hxy _ ↦ (hN.mem_and_mem_of_add_mem hxy).1⟩

/-- Every strong subsemimodule is subtractive (typeclass instance). -/
instance (priority := 100) IsStrong.instIsSubtractive {N : Submodule R M} [N.IsStrong] :
    N.IsSubtractive := IsStrong.isSubtractive inferInstance

/-- The zero subsemimodule `⊥ ≤ M` is strong if and only if `M` is zero-sum-free. -/
theorem isStrong_bot_iff_isZeroSumFree : (⊥ : Submodule R M).IsStrong ↔ IsZeroSumFree M := by
  simp only [isStrong_iff, isZeroSumFree_iff, mem_bot]

/-- The improper subsemimodule `⊤` is strong. -/
instance instIsStrongTop : (⊤ : Submodule R M).IsStrong where
  mem_and_mem_of_add_mem _ := ⟨trivial, trivial⟩

/-- The intersection of two strong subsemimodules is strong. -/
instance instIsStrongInf (N₁ N₂ : Submodule R M) [N₁.IsStrong] [N₂.IsStrong] :
    (N₁ ⊓ N₂).IsStrong where
  mem_and_mem_of_add_mem hxy :=
    let h₁ := IsStrong.mem_and_mem_of_add_mem hxy.1
    let h₂ := IsStrong.mem_and_mem_of_add_mem hxy.2
    ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

/-- Arbitrary intersections of strong subsemimodules are strong. -/
theorem isStrong_sInf {S : Set (Submodule R M)} (hS : ∀ N ∈ S, N.IsStrong) :
    (sInf S).IsStrong where
  mem_and_mem_of_add_mem hxy :=
    ⟨mem_sInf.mpr fun N hN ↦ ((hS N hN).mem_and_mem_of_add_mem (mem_sInf.mp hxy N hN)).1,
     mem_sInf.mpr fun N hN ↦ ((hS N hN).mem_and_mem_of_add_mem (mem_sInf.mp hxy N hN)).2⟩

/-- Preimages of strong subsemimodules under `R`-linear maps are strong. -/
instance instIsStrongComap {M' : Type*} [AddCommMonoid M'] [Module R M']
    (f : M →ₗ[R] M') (N : Submodule R M') [N.IsStrong] : (N.comap f).IsStrong where
  mem_and_mem_of_add_mem {x y} hxy := by
    rw [mem_comap, map_add] at hxy
    simpa only [mem_comap] using IsStrong.mem_and_mem_of_add_mem hxy

/-- If `M` is an additive commutative group, the only strong `R`-submodule of `M` is `⊤`. -/
theorem eq_top_of_isStrong_of_addCommGroup {M' : Type*} [AddCommGroup M'] [Module R M']
    {N : Submodule R M'} (hN : N.IsStrong) : N = ⊤ :=
  eq_top_iff'.mpr fun x ↦ (hN.mem_and_mem_of_add_mem (add_neg_cancel x ▸ N.zero_mem)).1

end StrongSemiring

/-! ### Separating witnesses over `ℕ` and `ℤ` -/

section SubtractiveWitnesses

/-- Over `ℕ`, the zero subsemimodule `⊥ ≤ ℕ` is strong (hence subtractive). -/
theorem isStrong_bot_nat : (⊥ : Submodule ℕ ℕ).IsStrong :=
  isStrong_bot_iff_isZeroSumFree.mpr inferInstance

/-- Over `ℕ`, `2ℕ ≤ ℕ` is subtractive. -/
theorem isSubtractive_span_two_nat : (span ℕ {(2 : ℕ)}).IsSubtractive :=
  isSubtractive_ideal_iff.mpr Ideal.isSubtractive_span_singleton_two

/-- Over `ℕ`, `2ℕ ≤ ℕ` is not strong (`1 + 1 = 2 ∈ 2ℕ`, yet `1 ∉ 2ℕ`). -/
theorem not_isStrong_span_two_nat : ¬ (span ℕ {(2 : ℕ)}).IsStrong := fun h ↦
  absurd (Ideal.mem_span_singleton.mp
    (h.mem_and_mem_of_add_mem (show (1 : ℕ) + 1 ∈ span ℕ {(2 : ℕ)} from
      mem_span_singleton_self 2)).1) (by decide)

/-- Over `ℕ`, the subsemimodule generated by `{2, 3}` is not subtractive. -/
theorem not_isSubtractive_span_two_three_nat : ¬ (span ℕ {(2 : ℕ), 3}).IsSubtractive :=
  isSubtractive_ideal_iff.not.mpr Ideal.not_isSubtractive_span_two_three

/-- Over `ℤ`, the zero submodule `⊥ ≤ ℤ` is subtractive but not strong. -/
theorem not_isStrong_bot_int : ¬ (⊥ : Submodule ℤ ℤ).IsStrong :=
  fun h ↦ bot_ne_top (eq_top_of_isStrong_of_addCommGroup h)

end SubtractiveWitnesses

end Submodule
