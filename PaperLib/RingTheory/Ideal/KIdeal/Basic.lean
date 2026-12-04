module

public import Mathlib.Order.Closure
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Maps

/-!
# $k$-Ideals (Subtractive Ideals), $k$-Closure, Lattice Operations, and Extension/Contraction

This module develops the foundational theory of $k$-ideals (subtractive ideals) over semirings
and commutative semirings:

1. **Subtractive ideals (`PaperLib.Ideal.IsKIdeal`)**: left ideals `I` satisfying
   `x ∈ I → x + y ∈ I → y ∈ I`, their basic closure properties (`⊥`, `⊤`, binary/indexed/setwise
   infima, ring ideals, preimages and kernels `PaperLib.RingHom.isKIdeal_ker` of semiring
   homomorphisms, colon ideals `IsKIdeal.colon_set`, `IsKIdeal.colon`, and annihilators
   `isKIdeal_annihilator`).
2. **$k$-closure (`PaperLib.Ideal.kClosure`)**: the smallest $k$-ideal containing a given left ideal
   `I`, with carrier `{r : R | ∃ x ∈ I, r + x ∈ I}`, packaged as
   `PaperLib.Ideal.kClosureOperator`, together with lattice inequalities and product stabilization
   `kClosure (kClosure I * kClosure J) = kClosure (I * J)` over commutative semirings.
3. **Bundled $k$-ideals (`PaperLib.Ideal.KIdeal`)**: the complete lattice of $k$-ideals with
   `SetLike`, term-mode `CompleteLattice`, commutative monoid with zero multiplication `I * J =
   ⟨kClosure (I.toIdeal * J.toIdeal), ...⟩` over `[CommSemiring R]`, and residuated colon
   `KIdeal.colon`.
4. **Extension and contraction (`KIdeal.map`, `KIdeal.comap`)**: the Galois connection between
   extension `⟨kClosure (I.toIdeal.map f), ...⟩` and contraction `⟨J.toIdeal.comap f, ...⟩`,
   induced closed-element bijection `KIdeal.closedEquiv`, and compatibility with intersections,
   products, and colon ideals.
5. **Witnesses on `ℕ`**: concrete separation between `2ℕ` (a proper nonzero $k$-ideal) and
   `(2, 3)` (not a $k$-ideal, with $k$-closure `⊤`), strictness in `kClosure_sup_ge`, and
   extension-contraction closure along `ℕ →+* ℤ`.

## Main declarations

* `PaperLib.Ideal.IsKIdeal`, `PaperLib.Ideal.isKIdeal_def`, `PaperLib.Ideal.isKIdeal_iff`,
  `PaperLib.Ideal.IsKIdeal.mem_of_add_mem_left`, `PaperLib.Ideal.IsKIdeal.mem_of_add_mem_right`,
  `PaperLib.Ideal.IsKIdeal.add_mem_iff_left`, `PaperLib.Ideal.IsKIdeal.add_mem_iff_right`,
  `PaperLib.Ideal.IsKIdeal.of_ring`, `PaperLib.Ideal.isKIdeal_bot`, `PaperLib.Ideal.isKIdeal_top`,
  `PaperLib.Ideal.IsKIdeal.inf`, `PaperLib.Ideal.IsKIdeal.sInf`, `PaperLib.Ideal.IsKIdeal.iInf`,
  `PaperLib.Ideal.IsKIdeal.comap`, `PaperLib.RingHom.isKIdeal_ker`,
  `PaperLib.Ideal.IsKIdeal.colon_set`, `PaperLib.Ideal.IsKIdeal.colon`,
  `PaperLib.Ideal.isKIdeal_annihilator`.
* `PaperLib.Ideal.kClosure`, `PaperLib.Ideal.kClosure_def`, `PaperLib.Ideal.mem_kClosure_iff`,
  `PaperLib.Ideal.mem_kClosure_iff_exists_add_eq`, `PaperLib.Ideal.kClosure_isKIdeal`,
  `PaperLib.Ideal.le_kClosure`, `PaperLib.Ideal.kClosure_mono`, `PaperLib.Ideal.kClosure_le_iff`,
  `PaperLib.Ideal.IsKIdeal.kClosure_eq`, `PaperLib.Ideal.kClosure_idem`,
  `PaperLib.Ideal.kClosure_eq_self_iff`, `PaperLib.Ideal.kClosure_bot`,
  `PaperLib.Ideal.kClosure_top`, `PaperLib.Ideal.kClosure_eq_top_iff`,
  `PaperLib.Ideal.kClosureOperator`, `PaperLib.Ideal.kClosureOperator_apply`,
  `PaperLib.Ideal.kClosure_sup_ge`, `PaperLib.Ideal.kClosure_sup_kClosure`,
  `PaperLib.Ideal.kClosure_iSup_kClosure`, `PaperLib.Ideal.kClosure_iInf_le`,
  `PaperLib.Ideal.kClosure_inf_le`, `PaperLib.Ideal.kClosure_sInf_le`,
  `PaperLib.Ideal.kClosure_map_kClosure`, `PaperLib.Ideal.kClosure_comap_le`,
  `PaperLib.Ideal.kClosure_mul_kClosure_le`, `PaperLib.Ideal.kClosure_kClosure_mul_kClosure`,
  `PaperLib.Ideal.kClosure_mul_left`, `PaperLib.Ideal.kClosure_mul_right`,
  `PaperLib.Ideal.IsKIdeal.colon_kClosure`.
* `PaperLib.Ideal.KIdeal`, `PaperLib.Ideal.KIdeal.instSetLike`,
  `PaperLib.Ideal.KIdeal.instPartialOrder`, `PaperLib.Ideal.KIdeal.ext`,
  `PaperLib.Ideal.KIdeal.toIdeal_injective`, `PaperLib.Ideal.KIdeal.toIdeal_inj`,
  `PaperLib.Ideal.KIdeal.mem_toIdeal`, `PaperLib.Ideal.KIdeal.coe_toIdeal`,
  `PaperLib.Ideal.KIdeal.mem_mk`, `PaperLib.Ideal.KIdeal.toIdeal_mk`,
  `PaperLib.Ideal.KIdeal.isKIdeal`, `PaperLib.Ideal.KIdeal.le_iff_toIdeal_le`,
  `PaperLib.Ideal.KIdeal.toIdeal_mono`, `PaperLib.Ideal.KIdeal.toIdeal_strictMono`,
  `PaperLib.Ideal.KIdeal.zero_mem`, `PaperLib.Ideal.KIdeal.add_mem`,
  `PaperLib.Ideal.KIdeal.mul_mem_left`, `PaperLib.Ideal.KIdeal.mem_of_add_mem_left`,
  `PaperLib.Ideal.KIdeal.mem_of_add_mem_right`, `PaperLib.Ideal.KIdeal.instCompleteLattice`,
  `PaperLib.Ideal.KIdeal.instInhabited`, `PaperLib.Ideal.KIdeal.mem_bot`,
  `PaperLib.Ideal.KIdeal.toIdeal_bot`, `PaperLib.Ideal.KIdeal.mem_top`,
  `PaperLib.Ideal.KIdeal.toIdeal_top`, `PaperLib.Ideal.KIdeal.mem_inf`,
  `PaperLib.Ideal.KIdeal.toIdeal_inf`, `PaperLib.Ideal.KIdeal.toIdeal_sup`,
  `PaperLib.Ideal.KIdeal.mem_sInf`, `PaperLib.Ideal.KIdeal.toIdeal_sInf`,
  `PaperLib.Ideal.KIdeal.toIdeal_sInf'`, `PaperLib.Ideal.KIdeal.mem_iInf`,
  `PaperLib.Ideal.KIdeal.toIdeal_iInf`, `PaperLib.Ideal.KIdeal.toIdeal_sSup`,
  `PaperLib.Ideal.KIdeal.toIdeal_iSup`, `PaperLib.Ideal.KIdeal.instMul`,
  `PaperLib.Ideal.KIdeal.kMul_def`, `PaperLib.Ideal.KIdeal.toIdeal_mul`,
  `PaperLib.Ideal.KIdeal.instOne`, `PaperLib.Ideal.KIdeal.instZero`,
  `PaperLib.Ideal.KIdeal.one_eq_top`, `PaperLib.Ideal.KIdeal.zero_eq_bot`,
  `PaperLib.Ideal.KIdeal.toIdeal_one`, `PaperLib.Ideal.KIdeal.toIdeal_zero`,
  `PaperLib.Ideal.KIdeal.instCommMonoidWithZero`, `PaperLib.Ideal.KIdeal.toIdeal_pow`,
  `PaperLib.Ideal.KIdeal.mul_le_inf`, `PaperLib.Ideal.KIdeal.mul_mono`,
  `PaperLib.Ideal.KIdeal.mul_mono_left`, `PaperLib.Ideal.KIdeal.mul_mono_right`,
  `PaperLib.Ideal.KIdeal.mul_sup`, `PaperLib.Ideal.KIdeal.sup_mul`,
  `PaperLib.Ideal.KIdeal.mul_iSup`, `PaperLib.Ideal.KIdeal.iSup_mul`,
  `PaperLib.Ideal.KIdeal.colon`, `PaperLib.Ideal.KIdeal.toIdeal_colon`,
  `PaperLib.Ideal.KIdeal.mem_colon_iff`, `PaperLib.Ideal.KIdeal.colon_mul_le`,
  `PaperLib.Ideal.KIdeal.le_colon_iff`.
* `PaperLib.Ideal.KIdeal.comap`, `PaperLib.Ideal.KIdeal.mem_comap`,
  `PaperLib.Ideal.KIdeal.toIdeal_comap`, `PaperLib.Ideal.KIdeal.comap_mono`,
  `PaperLib.Ideal.KIdeal.comap_top`, `PaperLib.Ideal.KIdeal.comap_id`,
  `PaperLib.Ideal.KIdeal.comap_comap`, `PaperLib.Ideal.KIdeal.comap_inf`,
  `PaperLib.Ideal.KIdeal.comap_iInf`, `PaperLib.Ideal.KIdeal.map`,
  `PaperLib.Ideal.KIdeal.toIdeal_map`, `PaperLib.Ideal.KIdeal.map_mono`,
  `PaperLib.Ideal.KIdeal.mem_map_of_mem`, `PaperLib.Ideal.KIdeal.map_bot`,
  `PaperLib.Ideal.KIdeal.map_top`, `PaperLib.Ideal.KIdeal.map_id`,
  `PaperLib.Ideal.KIdeal.map_map`, `PaperLib.Ideal.KIdeal.map_sup`,
  `PaperLib.Ideal.KIdeal.map_inf_le`, `PaperLib.Ideal.KIdeal.map_le_iff_le_comap`,
  `PaperLib.Ideal.KIdeal.gc_map_comap`, `PaperLib.Ideal.KIdeal.le_comap_map`,
  `PaperLib.Ideal.KIdeal.map_comap_le`, `PaperLib.Ideal.KIdeal.comap_map_comap`,
  `PaperLib.Ideal.KIdeal.map_comap_map`, `PaperLib.Ideal.KIdeal.closedEquiv`,
  `PaperLib.Ideal.KIdeal.closedEquiv_apply`, `PaperLib.Ideal.KIdeal.closedEquiv_symm_apply`,
  `PaperLib.Ideal.KIdeal.comap_colon_le`, `PaperLib.Ideal.KIdeal.map_mul`,
  `PaperLib.Ideal.KIdeal.comap_mul_ge`, `PaperLib.Ideal.KIdeal.map_colon_le`,
  `PaperLib.Ideal.KIdeal.comap_kColon_le`.
* `PaperLib.Ideal.nat_isKIdeal_span_two`, `PaperLib.Ideal.nat_not_isKIdeal_span_two_three`,
  `PaperLib.Ideal.nat_kClosure_span_two_three`, `PaperLib.Ideal.natEvenKIdeal`,
  `PaperLib.Ideal.natThreeKIdeal`, `PaperLib.Ideal.nat_bot_lt_evenKIdeal`,
  `PaperLib.Ideal.natEvenKIdeal_lt_top`, `PaperLib.Ideal.natEvenKIdeal_sup_threeKIdeal`,
  `PaperLib.Ideal.natCast_int_comap_map_evenKIdeal`.
-/

public section

universe u v

namespace PaperLib

namespace Ideal

/-! ### 1. Subtractive Ideals (`IsKIdeal`) -/

section IsKIdeal

variable {R : Type*} [Semiring R]

/-- A left ideal `I : Ideal R` of a semiring `R` is a *$k$-ideal* (or *subtractive ideal*) if
whenever `x ∈ I` and `x + y ∈ I`, one has `y ∈ I`. -/
@[expose]
def IsKIdeal (I : Ideal R) : Prop :=
  ∀ ⦃x y : R⦄, x ∈ I → x + y ∈ I → y ∈ I

/-- Definitional unfolding of `PaperLib.Ideal.IsKIdeal`. -/
lemma isKIdeal_def (I : Ideal R) :
    IsKIdeal I ↔ ∀ ⦃x y : R⦄, x ∈ I → x + y ∈ I → y ∈ I :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsKIdeal`. -/
@[grind =]
theorem isKIdeal_iff {I : Ideal R} :
    IsKIdeal I ↔ ∀ ⦃x y : R⦄, x ∈ I → x + y ∈ I → y ∈ I :=
  Iff.rfl

/-- Left subtraction in a $k$-ideal: `x ∈ I` and `x + y ∈ I` imply `y ∈ I`. -/
theorem IsKIdeal.mem_of_add_mem_left {I : Ideal R} (hI : IsKIdeal I) {x y : R}
    (hx : x ∈ I) (hxy : x + y ∈ I) : y ∈ I :=
  hI hx hxy

/-- Right subtraction in a $k$-ideal: `y ∈ I` and `x + y ∈ I` imply `x ∈ I`. -/
theorem IsKIdeal.mem_of_add_mem_right {I : Ideal R} (hI : IsKIdeal I) {x y : R}
    (hy : y ∈ I) (hxy : x + y ∈ I) : x ∈ I :=
  hI hy (add_comm x y ▸ hxy)

/-- For `x ∈ I` in a $k$-ideal `I`, `x + y ∈ I` holds if and only if `y ∈ I`. -/
theorem IsKIdeal.add_mem_iff_left {I : Ideal R} (hI : IsKIdeal I) {x y : R} (hx : x ∈ I) :
    x + y ∈ I ↔ y ∈ I :=
  ⟨hI.mem_of_add_mem_left hx, I.add_mem hx⟩

/-- For `y ∈ I` in a $k$-ideal `I`, `x + y ∈ I` holds if and only if `x ∈ I`. -/
theorem IsKIdeal.add_mem_iff_right {I : Ideal R} (hI : IsKIdeal I) {x y : R} (hy : y ∈ I) :
    x + y ∈ I ↔ x ∈ I :=
  ⟨hI.mem_of_add_mem_right hy, fun hx ↦ I.add_mem hx hy⟩

/-- Over a ring, every left ideal is a $k$-ideal. -/
theorem IsKIdeal.of_ring {A : Type*} [Ring A] (I : Ideal A) : IsKIdeal I :=
  fun _ _ hx hxy ↦ (I.add_mem_iff_right hx).mp hxy

/-- The zero ideal `⊥` of any semiring is a $k$-ideal. -/
theorem isKIdeal_bot : IsKIdeal (⊥ : Ideal R) := by
  intro x y hx hxy
  rw [Submodule.mem_bot] at hx hxy ⊢
  rwa [hx, zero_add] at hxy

/-- The improper ideal `⊤` of any semiring is a $k$-ideal. -/
theorem isKIdeal_top : IsKIdeal (⊤ : Ideal R) :=
  fun _ _ _ _ ↦ trivial

/-- The binary intersection of two $k$-ideals is a $k$-ideal. -/
theorem IsKIdeal.inf {I J : Ideal R} (hI : IsKIdeal I) (hJ : IsKIdeal J) : IsKIdeal (I ⊓ J) :=
  fun _ _ hx hxy ↦ ⟨hI hx.1 hxy.1, hJ hx.2 hxy.2⟩

/-- An arbitrary intersection of $k$-ideals is a $k$-ideal. -/
theorem IsKIdeal.sInf {S : Set (Ideal R)} (hS : ∀ I ∈ S, IsKIdeal I) : IsKIdeal (sInf S) :=
  fun _ _ hx hxy ↦ Submodule.mem_sInf.mpr fun I hI ↦
    hS I hI (Submodule.mem_sInf.mp hx I hI) (Submodule.mem_sInf.mp hxy I hI)

/-- An indexed intersection of $k$-ideals is a $k$-ideal. -/
theorem IsKIdeal.iInf {ι : Sort*} {I : ι → Ideal R} (hI : ∀ i, IsKIdeal (I i)) :
    IsKIdeal (⨅ i, I i) :=
  IsKIdeal.sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hI i

/-- Preimages of $k$-ideals under semiring homomorphisms are $k$-ideals. -/
theorem IsKIdeal.comap {S : Type*} [Semiring S] {J : Ideal S} (hJ : IsKIdeal J) (f : R →+* S) :
    IsKIdeal (J.comap f) := by
  intro x y hx hxy
  rw [_root_.Ideal.mem_comap] at hx hxy ⊢
  rw [map_add] at hxy
  exact hJ hx hxy

/-- Colon stability of $k$-ideals: for any $k$-ideal `I` and subset `S : Set R`, `I.colon S` is
a $k$-ideal. -/
theorem IsKIdeal.colon_set {I : Ideal R} (hI : IsKIdeal I) (S : Set R) :
    IsKIdeal (I.colon S) := by
  intro x y hx hxy
  rw [Submodule.mem_colon] at hx hxy ⊢
  intro s hs
  have hxs : x * s ∈ I := hx s hs
  have hxys : x * s + y * s ∈ I := by
    rw [← right_distrib]
    exact hxy s hs
  exact hI hxs hxys

/-- The colon ideal `I.colon (J : Set R)` of a $k$-ideal `I` by any ideal `J` is a $k$-ideal. -/
theorem IsKIdeal.colon {I : Ideal R} (hI : IsKIdeal I) (J : Ideal R) :
    IsKIdeal (I.colon (J : Set R)) :=
  hI.colon_set (J : Set R)

/-- For any subset `S : Set R`, the annihilator ideal `(⊥ : Ideal R).colon S` is a $k$-ideal. -/
theorem isKIdeal_annihilator (S : Set R) : IsKIdeal ((⊥ : Ideal R).colon S) :=
  isKIdeal_bot.colon_set S

end IsKIdeal

end Ideal

namespace RingHom

/-- The kernel `RingHom.ker f` of any semiring homomorphism is a $k$-ideal. -/
theorem isKIdeal_ker {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    Ideal.IsKIdeal (RingHom.ker f) := by
  rw [RingHom.ker_eq_comap_bot]
  exact Ideal.isKIdeal_bot.comap f

end RingHom

namespace Ideal

/-! ### 2. The $k$-Closure Operator -/

section KClosureSemiring

variable {R : Type*} [Semiring R]

/-- The *$k$-closure* (or *subtractive closure*) of a left ideal `I : Ideal R`, consisting of all
elements `r : R` such that `r + x ∈ I` for some `x ∈ I`. -/
@[expose]
def kClosure (I : Ideal R) : Ideal R where
  carrier := {r : R | ∃ x ∈ I, r + x ∈ I}
  zero_mem' := ⟨0, I.zero_mem, by rw [zero_add]; exact I.zero_mem⟩
  add_mem' := by
    rintro r₁ r₂ ⟨x₁, hx₁, hr₁⟩ ⟨x₂, hx₂, hr₂⟩
    refine ⟨x₁ + x₂, I.add_mem hx₁ hx₂, ?_⟩
    rw [add_add_add_comm r₁ r₂ x₁ x₂]
    exact I.add_mem hr₁ hr₂
  smul_mem' := by
    rintro c r ⟨x, hx, hrx⟩
    refine ⟨c * x, I.mul_mem_left c hx, ?_⟩
    change c * r + c * x ∈ I
    rw [← mul_add]
    exact I.mul_mem_left c hrx

/-- Definitional carrier formula for `PaperLib.Ideal.kClosure`. -/
lemma kClosure_def (I : Ideal R) :
    (kClosure I : Set R) = {r : R | ∃ x ∈ I, r + x ∈ I} :=
  rfl

/-- Membership characterization for `PaperLib.Ideal.kClosure`. -/
@[grind =]
theorem mem_kClosure_iff {I : Ideal R} {r : R} :
    r ∈ kClosure I ↔ ∃ x ∈ I, r + x ∈ I :=
  Iff.rfl

/-- Membership characterization for `PaperLib.Ideal.kClosure` as `r + a = b` for `a, b ∈ I`. -/
theorem mem_kClosure_iff_exists_add_eq {I : Ideal R} {r : R} :
    r ∈ kClosure I ↔ ∃ a ∈ I, ∃ b ∈ I, r + a = b :=
  ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, r + a, h, rfl⟩, fun ⟨a, ha, _, hb, hab⟩ ↦ ⟨a, ha, hab ▸ hb⟩⟩

/-- For every left ideal `I : Ideal R`, `kClosure I` is a $k$-ideal. -/
theorem kClosure_isKIdeal (I : Ideal R) : IsKIdeal (kClosure I) := by
  intro a b ha hab
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, haby⟩ := hab
  refine ⟨(a + x) + y, I.add_mem hax hy, ?_⟩
  have heq : b + ((a + x) + y) = ((a + b) + y) + x := by ac_rfl
  rw [heq]
  exact I.add_mem haby hx

/-- Every left ideal is contained in its $k$-closure. -/
theorem le_kClosure (I : Ideal R) : I ≤ kClosure I :=
  fun r hr ↦ ⟨0, I.zero_mem, by rwa [add_zero]⟩

/-- $k$-closure is monotone with respect to ideal inclusion. -/
@[gcongr, mono]
theorem kClosure_mono {I J : Ideal R} (h : I ≤ J) : kClosure I ≤ kClosure J :=
  fun _ ⟨x, hx, hrx⟩ ↦ ⟨x, h hx, h hrx⟩

/-- Universal property of $k$-closure: `kClosure I ≤ K ↔ I ≤ K` whenever `IsKIdeal K`. -/
theorem kClosure_le_iff {I K : Ideal R} (hK : IsKIdeal K) : kClosure I ≤ K ↔ I ≤ K :=
  ⟨(le_kClosure I).trans, fun h _ ⟨_, hx, hrx⟩ ↦ hK.mem_of_add_mem_right (h hx) (h hrx)⟩

/-- Every $k$-ideal coincides with its own $k$-closure. -/
theorem IsKIdeal.kClosure_eq {I : Ideal R} (hI : IsKIdeal I) : kClosure I = I :=
  le_antisymm ((kClosure_le_iff hI).mpr le_rfl) (le_kClosure I)

/-- $k$-closure is idempotent: `kClosure (kClosure I) = kClosure I`. -/
@[simp]
theorem kClosure_idem (I : Ideal R) : kClosure (kClosure I) = kClosure I :=
  (kClosure_isKIdeal I).kClosure_eq

/-- A left ideal coincides with its $k$-closure if and only if it is a $k$-ideal. -/
theorem kClosure_eq_self_iff {I : Ideal R} : kClosure I = I ↔ IsKIdeal I :=
  ⟨fun h ↦ h ▸ kClosure_isKIdeal I, fun h ↦ h.kClosure_eq⟩

/-- The $k$-closure of the zero ideal `⊥` is `⊥`. -/
@[simp]
theorem kClosure_bot : kClosure (⊥ : Ideal R) = ⊥ :=
  isKIdeal_bot.kClosure_eq

/-- The $k$-closure of the improper ideal `⊤` is `⊤`. -/
@[simp]
theorem kClosure_top : kClosure (⊤ : Ideal R) = ⊤ :=
  isKIdeal_top.kClosure_eq

/-- A left ideal has `kClosure` equal to `⊤` if and only if `1 + a ∈ I` for some `a ∈ I`. -/
theorem kClosure_eq_top_iff {I : Ideal R} : kClosure I = ⊤ ↔ ∃ a ∈ I, 1 + a ∈ I := by
  rw [_root_.Ideal.eq_top_iff_one, mem_kClosure_iff]

variable (R) in
/-- `PaperLib.Ideal.kClosure` packaged as a `ClosureOperator` on `Ideal R`, whose closed elements
are precisely the $k$-ideals. -/
@[expose]
def kClosureOperator : ClosureOperator (Ideal R) :=
  ClosureOperator.ofPred kClosure IsKIdeal le_kClosure kClosure_isKIdeal
    fun _ _ hIK hK ↦ (kClosure_le_iff hK).mpr hIK

/-- Evaluating `PaperLib.Ideal.kClosureOperator R` at `I` yields `kClosure I`. -/
@[simp, grind =]
theorem kClosureOperator_apply (I : Ideal R) : kClosureOperator R I = kClosure I :=
  rfl

/-- Join super-additivity of $k$-closure: `kClosure I ⊔ kClosure J ≤ kClosure (I ⊔ J)`. -/
theorem kClosure_sup_ge (I J : Ideal R) : kClosure I ⊔ kClosure J ≤ kClosure (I ⊔ J) :=
  sup_le (kClosure_mono le_sup_left) (kClosure_mono le_sup_right)

/-- Join stabilization for $k$-closure:
`kClosure (kClosure I ⊔ kClosure J) = kClosure (I ⊔ J)`. -/
@[simp]
theorem kClosure_sup_kClosure (I J : Ideal R) :
    kClosure (kClosure I ⊔ kClosure J) = kClosure (I ⊔ J) :=
  le_antisymm ((kClosure_le_iff (kClosure_isKIdeal _)).mpr (kClosure_sup_ge I J))
    (kClosure_mono (sup_le_sup (le_kClosure I) (le_kClosure J)))

/-- Indexed join stabilization for $k$-closure:
`kClosure (⨆ i, kClosure (I i)) = kClosure (⨆ i, I i)`. -/
@[simp]
theorem kClosure_iSup_kClosure {ι : Sort*} (I : ι → Ideal R) :
    kClosure (⨆ i, kClosure (I i)) = kClosure (⨆ i, I i) :=
  le_antisymm
    ((kClosure_le_iff (kClosure_isKIdeal _)).mpr (iSup_le fun i ↦ kClosure_mono (le_iSup I i)))
    (kClosure_mono (iSup_mono fun i ↦ le_kClosure (I i)))

/-- $k$-closure of an indexed infimum is contained in the indexed infimum of $k$-closures. -/
theorem kClosure_iInf_le {ι : Sort*} (I : ι → Ideal R) :
    kClosure (⨅ i, I i) ≤ ⨅ i, kClosure (I i) :=
  le_iInf fun i ↦ kClosure_mono (iInf_le I i)

/-- $k$-closure of a binary intersection is contained in the intersection of $k$-closures. -/
theorem kClosure_inf_le (I J : Ideal R) : kClosure (I ⊓ J) ≤ kClosure I ⊓ kClosure J :=
  le_inf (kClosure_mono inf_le_left) (kClosure_mono inf_le_right)

/-- $k$-closure of a set infimum is contained in the bounded infimum of $k$-closures. -/
theorem kClosure_sInf_le (S : Set (Ideal R)) : kClosure (sInf S) ≤ ⨅ I ∈ S, kClosure I :=
  le_iInf₂ fun _ hI ↦ kClosure_mono (sInf_le hI)

/-- Pushing forward a $k$-closure and re-closing agrees with closing the pushforward:
`kClosure ((kClosure I).map f) = kClosure (I.map f)`. -/
@[simp]
theorem kClosure_map_kClosure {S : Type*} [Semiring S] (f : R →+* S) (I : Ideal R) :
    kClosure ((kClosure I).map f) = kClosure (I.map f) := by
  refine le_antisymm ?_ (kClosure_mono (_root_.Ideal.map_mono (le_kClosure I)))
  rw [kClosure_le_iff (kClosure_isKIdeal _), _root_.Ideal.map_le_iff_le_comap,
    kClosure_le_iff ((kClosure_isKIdeal _).comap f), ← _root_.Ideal.map_le_iff_le_comap]
  exact le_kClosure (I.map f)

/-- Taking $k$-closure before contracting lies inside contracting after taking $k$-closure:
`kClosure (J.comap f) ≤ (kClosure J).comap f`. -/
theorem kClosure_comap_le {S : Type*} [Semiring S] (f : R →+* S) (J : Ideal S) :
    kClosure (J.comap f) ≤ (kClosure J).comap f :=
  (kClosure_le_iff ((kClosure_isKIdeal J).comap f)).mpr (_root_.Ideal.comap_mono (le_kClosure J))

end KClosureSemiring

section KClosureCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Multiplication of $k$-closures lies inside the $k$-closure of the product:
`kClosure I * kClosure J ≤ kClosure (I * J)`. -/
theorem kClosure_mul_kClosure_le (I J : Ideal R) :
    kClosure I * kClosure J ≤ kClosure (I * J) := by
  set W : Ideal R := kClosure (I * J)
  have hW : IsKIdeal W := kClosure_isKIdeal (I * J)
  have hIJ : I * J ≤ W := le_kClosure (I * J)
  have hleft : ∀ b ∈ J, kClosure I ≤ W.colon {b} := fun b hb ↦
    (kClosure_le_iff (hW.colon_set {b})).mpr fun a ha ↦ by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      exact hIJ (_root_.Ideal.mul_mem_mul ha hb)
  have hright : ∀ u ∈ kClosure I, kClosure J ≤ W.colon {u} := fun u hu ↦
    (kClosure_le_iff (hW.colon_set {u})).mpr fun b hb ↦ by
      have hub : u ∈ W.colon {b} := hleft b hb hu
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hub ⊢
      rwa [mul_comm]
  exact _root_.Ideal.mul_le.mpr fun u hu v hv ↦ by
    have hvW : v ∈ W.colon {u} := hright u hu hv
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hvW

/-- Product stabilization for $k$-closure:
`kClosure (kClosure I * kClosure J) = kClosure (I * J)`. -/
@[simp]
theorem kClosure_kClosure_mul_kClosure (I J : Ideal R) :
    kClosure (kClosure I * kClosure J) = kClosure (I * J) :=
  le_antisymm ((kClosure_le_iff (kClosure_isKIdeal (I * J))).mpr (kClosure_mul_kClosure_le I J))
    (kClosure_mono (_root_.Ideal.mul_mono (le_kClosure I) (le_kClosure J)))

/-- Left product stabilization for $k$-closure:
`kClosure (kClosure I * J) = kClosure (I * J)`. -/
theorem kClosure_mul_left (I J : Ideal R) : kClosure (kClosure I * J) = kClosure (I * J) := by
  rw [← kClosure_kClosure_mul_kClosure (kClosure I) J, kClosure_idem,
    kClosure_kClosure_mul_kClosure]

/-- Right product stabilization for $k$-closure:
`kClosure (I * kClosure J) = kClosure (I * J)`. -/
theorem kClosure_mul_right (I J : Ideal R) : kClosure (I * kClosure J) = kClosure (I * J) := by
  rw [_root_.Ideal.mul_comm, kClosure_mul_left, _root_.Ideal.mul_comm]

/-- Colon division into a $k$-ideal `I` is invariant under replacing the divisor ideal `J` by its
$k$-closure: `I.colon (kClosure J : Set R) = I.colon (J : Set R)`. -/
theorem IsKIdeal.colon_kClosure {I : Ideal R} (hI : IsKIdeal I) (J : Ideal R) :
    I.colon (kClosure J : Set R) = I.colon (J : Set R) := by
  refine le_antisymm (Submodule.colon_mono le_rfl (le_kClosure J)) fun r hr ↦ ?_
  rw [Submodule.mem_colon] at hr ⊢
  have hle : J ≤ I.colon {r} := fun x hx ↦ by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact hr x hx
  have hcl : kClosure J ≤ I.colon {r} := (kClosure_le_iff (hI.colon_set {r})).mpr hle
  intro s hs
  have hs' := hcl hs
  rwa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hs'

end KClosureCommSemiring

/-! ### 3. Bundled $k$-Ideals, Complete Lattice, Multiplication, and Colon Ideals -/

/-- The type of bundled left $k$-ideals of a semiring `R`. -/
structure KIdeal (R : Type u) [Semiring R] where
  /-- Underlying left ideal of `R`. -/
  toIdeal : Ideal R
  /-- Proof that `toIdeal` is subtractive ($k$-ideal). -/
  isKIdeal' : IsKIdeal toIdeal

namespace KIdeal

section Semiring

variable {R : Type u} [Semiring R]

/-- `SetLike` instance viewing a bundled $k$-ideal `I : KIdeal R` as a subset of `R`. -/
instance instSetLike : SetLike (KIdeal R) R where
  coe I := (I.toIdeal : Set R)
  coe_injective I J h := by
    cases I
    cases J
    congr 1
    exact SetLike.coe_injective h

/-- `PartialOrder` instance on `KIdeal R` induced by inclusion of carrier sets. -/
instance instPartialOrder : PartialOrder (KIdeal R) :=
  .ofSetLike (KIdeal R)

/-- Two $k$-ideals are equal if and only if they have the same elements. -/
@[ext]
theorem ext {I J : KIdeal R} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

/-- The forgetful map `KIdeal.toIdeal : KIdeal R → Ideal R` is injective. -/
theorem toIdeal_injective : Function.Injective (toIdeal : KIdeal R → Ideal R) := by
  intro I J h
  cases I
  cases J
  cases h
  rfl

/-- Two $k$-ideals are equal if and only if their underlying ideals are equal. -/
theorem toIdeal_inj {I J : KIdeal R} : I.toIdeal = J.toIdeal ↔ I = J :=
  toIdeal_injective.eq_iff

/-- Membership in `I.toIdeal` agrees with membership in `I`. -/
@[simp, grind =]
theorem mem_toIdeal {I : KIdeal R} {x : R} : x ∈ I.toIdeal ↔ x ∈ I :=
  Iff.rfl

/-- The underlying set of `I.toIdeal` equals the carrier set of `I`. -/
@[simp]
theorem coe_toIdeal (I : KIdeal R) : (I.toIdeal : Set R) = I :=
  rfl

/-- Membership in a `KIdeal` constructed via `⟨I, hI⟩` agrees with membership in `I`. -/
@[simp, grind =]
theorem mem_mk {I : Ideal R} {hI : IsKIdeal I} {x : R} :
    x ∈ (⟨I, hI⟩ : KIdeal R) ↔ x ∈ I :=
  Iff.rfl

/-- The underlying ideal of `⟨I, hI⟩` is `I`. -/
@[simp]
theorem toIdeal_mk {I : Ideal R} {hI : IsKIdeal I} :
    (⟨I, hI⟩ : KIdeal R).toIdeal = I :=
  rfl

/-- Every `I : KIdeal R` has a subtractive underlying ideal `I.toIdeal`. -/
theorem isKIdeal (I : KIdeal R) : IsKIdeal I.toIdeal :=
  I.isKIdeal'

/-- Order on `KIdeal R` agrees with ideal inclusion on `toIdeal`. -/
theorem le_iff_toIdeal_le {I J : KIdeal R} : I ≤ J ↔ I.toIdeal ≤ J.toIdeal :=
  Iff.rfl

/-- `KIdeal.toIdeal` is monotone. -/
@[gcongr, mono]
theorem toIdeal_mono : Monotone (toIdeal : KIdeal R → Ideal R) :=
  fun _ _ h ↦ h

/-- `KIdeal.toIdeal` is strictly monotone. -/
theorem toIdeal_strictMono : StrictMono (toIdeal : KIdeal R → Ideal R) :=
  fun _ _ h ↦ h

/-- Every $k$-ideal contains `0`. -/
theorem zero_mem (I : KIdeal R) : (0 : R) ∈ I :=
  I.toIdeal.zero_mem

/-- Every $k$-ideal is closed under addition. -/
theorem add_mem (I : KIdeal R) {x y : R} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I :=
  I.toIdeal.add_mem hx hy

/-- Every $k$-ideal is closed under left multiplication by elements of `R`. -/
theorem mul_mem_left (I : KIdeal R) (c : R) {x : R} (hx : x ∈ I) : c * x ∈ I :=
  I.toIdeal.mul_mem_left c hx

/-- Left subtraction in a bundled $k$-ideal `I`: `x ∈ I` and `x + y ∈ I` imply `y ∈ I`. -/
theorem mem_of_add_mem_left (I : KIdeal R) {x y : R} (hx : x ∈ I) (hxy : x + y ∈ I) : y ∈ I :=
  I.isKIdeal' hx hxy

/-- Right subtraction in a bundled $k$-ideal `I`: `y ∈ I` and `x + y ∈ I` imply `x ∈ I`. -/
theorem mem_of_add_mem_right (I : KIdeal R) {x y : R} (hy : y ∈ I) (hxy : x + y ∈ I) : x ∈ I :=
  I.isKIdeal'.mem_of_add_mem_right hy hxy

/-- `CompleteLattice` structure on `KIdeal R`. -/
instance instCompleteLattice : CompleteLattice (KIdeal R) where
  __ := instPartialOrder
  sup I J := ⟨kClosure (I.toIdeal ⊔ J.toIdeal), kClosure_isKIdeal _⟩
  le_sup_left _ _ _ hx := le_kClosure _ (Submodule.mem_sup_left hx)
  le_sup_right _ _ _ hx := le_kClosure _ (Submodule.mem_sup_right hx)
  sup_le _ _ K hIK hJK := (kClosure_le_iff K.isKIdeal').mpr (sup_le hIK hJK)
  inf I J := ⟨I.toIdeal ⊓ J.toIdeal, I.isKIdeal'.inf J.isKIdeal'⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sSup S := ⟨kClosure (⨆ I ∈ S, I.toIdeal), kClosure_isKIdeal _⟩
  isLUB_sSup S :=
    ⟨fun I hI ↦ (le_iSup₂ (f := fun J (_ : J ∈ S) ↦ J.toIdeal) I hI).trans (le_kClosure _),
      fun K hK ↦ (kClosure_le_iff K.isKIdeal').mpr (iSup₂_le fun _ hI ↦ hK hI)⟩
  sInf S := ⟨⨅ I ∈ S, I.toIdeal, IsKIdeal.iInf fun I ↦ IsKIdeal.iInf fun _ ↦ I.isKIdeal'⟩
  isGLB_sInf S :=
    ⟨fun I hI ↦ iInf₂_le (f := fun J (_ : J ∈ S) ↦ J.toIdeal) I hI,
      fun K hK ↦ (le_iInf₂ (a := K.toIdeal) fun _ hI ↦ hK hI : K.toIdeal ≤ ⨅ I ∈ S, I.toIdeal)⟩
  top := ⟨⊤, isKIdeal_top⟩
  le_top _ _ _ := trivial
  bot := ⟨⊥, isKIdeal_bot⟩
  bot_le I _ hx := (Submodule.mem_bot R).mp hx ▸ I.zero_mem

/-- Default inhabitant `⊥` for `KIdeal R`. -/
instance instInhabited : Inhabited (KIdeal R) :=
  ⟨⊥⟩

/-- An element belongs to `⊥ : KIdeal R` if and only if it equals `0`. -/
@[simp, grind =]
theorem mem_bot {x : R} : x ∈ (⊥ : KIdeal R) ↔ x = 0 :=
  Submodule.mem_bot R

/-- The underlying ideal of `⊥ : KIdeal R` is `⊥ : Ideal R`. -/
@[simp]
theorem toIdeal_bot : (⊥ : KIdeal R).toIdeal = ⊥ :=
  rfl

/-- Every element of `R` belongs to `⊤ : KIdeal R`. -/
@[simp]
theorem mem_top (x : R) : x ∈ (⊤ : KIdeal R) :=
  trivial

/-- The underlying ideal of `⊤ : KIdeal R` is `⊤ : Ideal R`. -/
@[simp]
theorem toIdeal_top : (⊤ : KIdeal R).toIdeal = ⊤ :=
  rfl

/-- Membership in `I ⊓ J` is conjunction of memberships. -/
@[simp, grind =]
theorem mem_inf {I J : KIdeal R} {x : R} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J :=
  Iff.rfl

/-- The underlying ideal of `I ⊓ J` is `I.toIdeal ⊓ J.toIdeal`. -/
@[simp]
theorem toIdeal_inf (I J : KIdeal R) : (I ⊓ J).toIdeal = I.toIdeal ⊓ J.toIdeal :=
  rfl

/-- The underlying ideal of `I ⊔ J` in `KIdeal R` is `kClosure (I.toIdeal ⊔ J.toIdeal)`. -/
@[simp]
theorem toIdeal_sup (I J : KIdeal R) : (I ⊔ J).toIdeal = kClosure (I.toIdeal ⊔ J.toIdeal) :=
  rfl

/-- The underlying ideal of `sInf S` in `KIdeal R` is `⨅ I ∈ S, I.toIdeal`. -/
@[simp]
theorem toIdeal_sInf (S : Set (KIdeal R)) : (sInf S).toIdeal = ⨅ I ∈ S, I.toIdeal :=
  rfl

/-- The underlying ideal of `sInf S` equals `sInf (toIdeal '' S)`. -/
theorem toIdeal_sInf' (S : Set (KIdeal R)) : (sInf S).toIdeal = sInf (toIdeal '' S) :=
  sInf_image.symm

/-- Membership in `sInf S` holds if and only if it holds in every `I ∈ S`. -/
@[simp, grind =]
theorem mem_sInf {S : Set (KIdeal R)} {x : R} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  simp only [← mem_toIdeal, toIdeal_sInf, Submodule.mem_iInf]

/-- The underlying ideal of `sSup S` in `KIdeal R` is `kClosure (⨆ I ∈ S, I.toIdeal)`. -/
@[simp]
theorem toIdeal_sSup (S : Set (KIdeal R)) :
    (sSup S).toIdeal = kClosure (⨆ I ∈ S, I.toIdeal) :=
  rfl

/-- Membership in `⨅ i, I i` holds if and only if it holds in every `I i`. -/
@[simp, grind =]
theorem mem_iInf {ι : Sort*} {I : ι → KIdeal R} {x : R} : x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by
  simp only [iInf, mem_sInf, Set.forall_mem_range]

/-- The underlying ideal of `⨅ i, I i` in `KIdeal R` is `⨅ i, (I i).toIdeal`. -/
@[simp]
theorem toIdeal_iInf {ι : Sort*} (I : ι → KIdeal R) : (⨅ i, I i).toIdeal = ⨅ i, (I i).toIdeal := by
  ext x
  simp

/-- The underlying ideal of `⨆ i, I i` in `KIdeal R` is `kClosure (⨆ i, (I i).toIdeal)`. -/
@[simp]
theorem toIdeal_iSup {ι : Sort*} (I : ι → KIdeal R) :
    (⨆ i, I i).toIdeal = kClosure (⨆ i, (I i).toIdeal) := by
  rw [iSup, toIdeal_sSup, iSup_range]

end Semiring

section CommSemiring

variable {R : Type u} [CommSemiring R]

/-- Multiplication on `KIdeal R`: `kClosure (I.toIdeal * J.toIdeal)`. -/
instance instMul : Mul (KIdeal R) where
  mul I J := ⟨kClosure (I.toIdeal * J.toIdeal), kClosure_isKIdeal _⟩

/-- Definitional formula for multiplication of bundled $k$-ideals. -/
theorem kMul_def (I J : KIdeal R) :
    I * J = ⟨kClosure (I.toIdeal * J.toIdeal), kClosure_isKIdeal _⟩ :=
  rfl

/-- The underlying ideal of `I * J` in `KIdeal R` is `kClosure (I.toIdeal * J.toIdeal)`. -/
@[simp]
theorem toIdeal_mul (I J : KIdeal R) : (I * J).toIdeal = kClosure (I.toIdeal * J.toIdeal) :=
  rfl

/-- Multiplicative unit `1 = ⊤` on `KIdeal R`. -/
instance instOne : One (KIdeal R) where
  one := ⊤

/-- Zero element `0 = ⊥` on `KIdeal R`. -/
instance instZero : Zero (KIdeal R) where
  zero := ⊥

/-- The unit element `1 : KIdeal R` equals `⊤`. -/
theorem one_eq_top : (1 : KIdeal R) = ⊤ :=
  rfl

/-- The zero element `0 : KIdeal R` equals `⊥`. -/
theorem zero_eq_bot : (0 : KIdeal R) = ⊥ :=
  rfl

/-- The underlying ideal of `1 : KIdeal R` is `⊤`. -/
@[simp]
theorem toIdeal_one : (1 : KIdeal R).toIdeal = ⊤ :=
  rfl

/-- The underlying ideal of `0 : KIdeal R` is `⊥`. -/
@[simp]
theorem toIdeal_zero : (0 : KIdeal R).toIdeal = ⊥ :=
  rfl

/-- `CommMonoidWithZero` structure on `KIdeal R` over a commutative semiring. -/
instance instCommMonoidWithZero : CommMonoidWithZero (KIdeal R) where
  mul_assoc I J K := toIdeal_injective <| by
    simp only [toIdeal_mul, kClosure_mul_left, kClosure_mul_right, _root_.Ideal.mul_assoc]
  one_mul I := toIdeal_injective <| by
    simp only [toIdeal_mul, toIdeal_one, _root_.Ideal.top_mul, I.isKIdeal'.kClosure_eq]
  mul_one I := toIdeal_injective <| by
    simp only [toIdeal_mul, toIdeal_one, _root_.Ideal.mul_top, I.isKIdeal'.kClosure_eq]
  mul_comm I J := toIdeal_injective <| by
    simp only [toIdeal_mul, _root_.Ideal.mul_comm]
  zero_mul I := toIdeal_injective <| by
    simp only [toIdeal_mul, toIdeal_zero, _root_.Ideal.bot_mul, kClosure_bot]
  mul_zero I := toIdeal_injective <| by
    simp only [toIdeal_mul, toIdeal_zero, _root_.Ideal.mul_bot, kClosure_bot]

/-- The $k$-ideal product `I * J` is contained in the intersection `I ⊓ J`. -/
theorem mul_le_inf (I J : KIdeal R) : I * J ≤ I ⊓ J :=
  (kClosure_le_iff (I ⊓ J).isKIdeal').mpr _root_.Ideal.mul_le_inf

/-- Multiplication of $k$-ideals is monotone in both factors. -/
@[gcongr, mono]
theorem mul_mono {I₁ I₂ J₁ J₂ : KIdeal R} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) : I₁ * J₁ ≤ I₂ * J₂ :=
  kClosure_mono (_root_.Ideal.mul_mono hI hJ)

/-- Multiplication of $k$-ideals is monotone in the left factor. -/
theorem mul_mono_left {I₁ I₂ : KIdeal R} (hI : I₁ ≤ I₂) (J : KIdeal R) : I₁ * J ≤ I₂ * J :=
  mul_mono hI le_rfl

/-- Multiplication of $k$-ideals is monotone in the right factor. -/
theorem mul_mono_right (I : KIdeal R) {J₁ J₂ : KIdeal R} (hJ : J₁ ≤ J₂) : I * J₁ ≤ I * J₂ :=
  mul_mono le_rfl hJ

/-- Multiplication of $k$-ideals distributes over binary joins on the left. -/
theorem mul_sup (I J K : KIdeal R) : I * (J ⊔ K) = I * J ⊔ I * K := toIdeal_injective <| by
  simp only [toIdeal_mul, toIdeal_sup, kClosure_mul_right, kClosure_sup_kClosure,
    _root_.Ideal.mul_sup]

/-- Multiplication of $k$-ideals distributes over binary joins on the right. -/
theorem sup_mul (I J K : KIdeal R) : (I ⊔ J) * K = I * K ⊔ J * K := by
  rw [mul_comm, mul_sup, mul_comm K I, mul_comm K J]

/-- The underlying ideal of `I ^ n` in `KIdeal R` is `kClosure (I.toIdeal ^ n)`. -/
@[simp]
theorem toIdeal_pow (I : KIdeal R) (n : ℕ) : (I ^ n).toIdeal = kClosure (I.toIdeal ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, toIdeal_one, _root_.Ideal.one_eq_top, kClosure_top]
  | succ n ih => rw [pow_succ, pow_succ, toIdeal_mul, ih, kClosure_mul_left]

/-- Multiplication of $k$-ideals distributes over arbitrary indexed joins on the left. -/
theorem mul_iSup {ι : Sort*} (I : KIdeal R) (J : ι → KIdeal R) :
    I * ⨆ i, J i = ⨆ i, I * J i := toIdeal_injective <| by
  simp only [toIdeal_mul, toIdeal_iSup, kClosure_mul_right, kClosure_iSup_kClosure,
    _root_.Ideal.mul_iSup]

/-- Multiplication of $k$-ideals distributes over arbitrary indexed joins on the right. -/
theorem iSup_mul {ι : Sort*} (I : ι → KIdeal R) (J : KIdeal R) :
    (⨆ i, I i) * J = ⨆ i, I i * J := by
  simp only [mul_comm _ J, mul_iSup]

/-- The colon ideal `I₁.colon I₂` of two $k$-ideals `I₁, I₂ : KIdeal R`. -/
@[expose]
def colon (I₁ I₂ : KIdeal R) : KIdeal R :=
  ⟨I₁.toIdeal.colon (I₂.toIdeal : Set R), I₁.isKIdeal'.colon I₂.toIdeal⟩

/-- The underlying ideal of `I₁.colon I₂` is `I₁.toIdeal.colon (I₂.toIdeal : Set R)`. -/
@[simp]
theorem toIdeal_colon (I₁ I₂ : KIdeal R) :
    (I₁.colon I₂).toIdeal = I₁.toIdeal.colon (I₂.toIdeal : Set R) :=
  rfl

/-- Membership in `I₁.colon I₂`: `r ∈ I₁.colon I₂` iff `r * s ∈ I₁` for every `s ∈ I₂`. -/
@[grind =]
theorem mem_colon_iff {I₁ I₂ : KIdeal R} {r : R} :
    r ∈ I₁.colon I₂ ↔ ∀ s ∈ I₂, r * s ∈ I₁ := by
  simp only [← mem_toIdeal, toIdeal_colon, Submodule.mem_colon, SetLike.mem_coe, smul_eq_mul]

/-- Counit of colon residuation on `KIdeal R`: `I₁.colon I₂ * I₂ ≤ I₁`. -/
theorem colon_mul_le (I₁ I₂ : KIdeal R) : I₁.colon I₂ * I₂ ≤ I₁ :=
  (kClosure_le_iff I₁.isKIdeal').mpr <| _root_.Ideal.mul_le.mpr fun _ hr _ hs ↦
    mem_colon_iff.mp hr _ hs

/-- **Residuation adjunction on `KIdeal R`**: `K ≤ I₁.colon I₂ ↔ K * I₂ ≤ I₁`. -/
theorem le_colon_iff {K I₁ I₂ : KIdeal R} : K ≤ I₁.colon I₂ ↔ K * I₂ ≤ I₁ :=
  ⟨fun h ↦ (mul_mono_left h I₂).trans (colon_mul_le I₁ I₂), fun h _ hr ↦
    mem_colon_iff.mpr fun _ hs ↦ h (le_kClosure _ (_root_.Ideal.mul_mem_mul hr hs))⟩

end CommSemiring

/-! ### 4. Extension and Contraction of $k$-Ideals -/

section MapComapSemiring

variable {R : Type u} {S : Type v} [Semiring R] [Semiring S]

/-- Contraction (pullback) of a $k$-ideal along a semiring homomorphism `f : R →+* S`. -/
@[expose]
def comap (f : R →+* S) (J : KIdeal S) : KIdeal R :=
  ⟨J.toIdeal.comap f, J.isKIdeal'.comap f⟩

/-- An element `x : R` belongs to `J.comap f` if and only if `f x ∈ J`. -/
@[simp, grind =]
theorem mem_comap {f : R →+* S} {J : KIdeal S} {x : R} : x ∈ J.comap f ↔ f x ∈ J :=
  Iff.rfl

/-- The underlying ideal of `J.comap f` is `J.toIdeal.comap f`. -/
@[simp]
theorem toIdeal_comap (f : R →+* S) (J : KIdeal S) : (J.comap f).toIdeal = J.toIdeal.comap f :=
  rfl

/-- Contraction of $k$-ideals is monotone. -/
@[gcongr, mono]
theorem comap_mono {f : R →+* S} {J₁ J₂ : KIdeal S} (h : J₁ ≤ J₂) :
    J₁.comap f ≤ J₂.comap f :=
  _root_.Ideal.comap_mono h

/-- Contracting `⊤` gives `⊤`. -/
@[simp]
theorem comap_top (f : R →+* S) : (⊤ : KIdeal S).comap f = ⊤ :=
  toIdeal_injective (_root_.Ideal.comap_top (f := f))

/-- Contracting along the identity homomorphism is the identity. -/
@[simp]
theorem comap_id (I : KIdeal R) : I.comap (RingHom.id R) = I :=
  toIdeal_injective (_root_.Ideal.comap_id I.toIdeal)

/-- Contraction is contravariantly functorial under composition of semiring homomorphisms. -/
theorem comap_comap {T : Type*} [Semiring T] (f : R →+* S) (g : S →+* T) (K : KIdeal T) :
    (K.comap g).comap f = K.comap (g.comp f) :=
  rfl

/-- Contraction commutes with binary intersections of $k$-ideals. -/
theorem comap_inf (f : R →+* S) (J₁ J₂ : KIdeal S) :
    (J₁ ⊓ J₂).comap f = J₁.comap f ⊓ J₂.comap f :=
  rfl

/-- Contraction commutes with indexed intersections of $k$-ideals. -/
theorem comap_iInf {ι : Sort*} (f : R →+* S) (J : ι → KIdeal S) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by
  ext x
  simp

/-- Extension (pushforward followed by $k$-closure) of a $k$-ideal along `f : R →+* S`. -/
@[expose]
def map (f : R →+* S) (I : KIdeal R) : KIdeal S :=
  ⟨kClosure (I.toIdeal.map f), kClosure_isKIdeal _⟩

/-- The underlying ideal of `I.map f` is `kClosure (I.toIdeal.map f)`. -/
@[simp]
theorem toIdeal_map (f : R →+* S) (I : KIdeal R) :
    (I.map f).toIdeal = kClosure (I.toIdeal.map f) :=
  rfl

/-- Extension of $k$-ideals is monotone. -/
@[gcongr, mono]
theorem map_mono {f : R →+* S} {I₁ I₂ : KIdeal R} (h : I₁ ≤ I₂) : I₁.map f ≤ I₂.map f :=
  kClosure_mono (_root_.Ideal.map_mono h)

/-- If `x ∈ I`, then `f x ∈ I.map f`. -/
theorem mem_map_of_mem (f : R →+* S) {I : KIdeal R} {x : R} (hx : x ∈ I) : f x ∈ I.map f :=
  le_kClosure _ (_root_.Ideal.mem_map_of_mem f hx)

/-- **Extension-contraction adjunction**: `I.map f ≤ J ↔ I ≤ J.comap f`. -/
theorem map_le_iff_le_comap {f : R →+* S} {I : KIdeal R} {J : KIdeal S} :
    I.map f ≤ J ↔ I ≤ J.comap f := by
  rw [le_iff_toIdeal_le, toIdeal_map, kClosure_le_iff J.isKIdeal',
    _root_.Ideal.map_le_iff_le_comap]
  rfl

/-- `KIdeal.map f` and `KIdeal.comap f` form a Galois connection. -/
theorem gc_map_comap (f : R →+* S) : GaloisConnection (KIdeal.map f) (KIdeal.comap f) :=
  fun _ _ ↦ map_le_iff_le_comap

/-- Unit of the extension-contraction adjunction: `I ≤ (I.map f).comap f`. -/
theorem le_comap_map {f : R →+* S} {I : KIdeal R} : I ≤ (I.map f).comap f :=
  (gc_map_comap f).le_u_l I

/-- Counit of the extension-contraction adjunction: `(J.comap f).map f ≤ J`. -/
theorem map_comap_le {f : R →+* S} {J : KIdeal S} : (J.comap f).map f ≤ J :=
  (gc_map_comap f).l_u_le J

/-- Contraction-extension-contraction identity for $k$-ideals. -/
@[simp]
theorem comap_map_comap (f : R →+* S) (J : KIdeal S) :
    ((J.comap f).map f).comap f = J.comap f :=
  (gc_map_comap f).u_l_u_eq_u J

/-- Extension-contraction-extension identity for $k$-ideals. -/
@[simp]
theorem map_comap_map (f : R →+* S) (I : KIdeal R) :
    ((I.map f).comap f).map f = I.map f :=
  (gc_map_comap f).l_u_l_eq_l I

/-- Extending `⊥` gives `⊥`. -/
@[simp]
theorem map_bot (f : R →+* S) : (⊥ : KIdeal R).map f = ⊥ :=
  (gc_map_comap f).l_bot

/-- Extending `⊤` gives `⊤`. -/
@[simp]
theorem map_top (f : R →+* S) : (⊤ : KIdeal R).map f = ⊤ :=
  toIdeal_injective <| by simp only [toIdeal_map, toIdeal_top, _root_.Ideal.map_top, kClosure_top]

/-- Extending along the identity homomorphism is the identity. -/
@[simp]
theorem map_id (I : KIdeal R) : I.map (RingHom.id R) = I :=
  toIdeal_injective <| by rw [toIdeal_map, _root_.Ideal.map_id, I.isKIdeal'.kClosure_eq]

/-- Extension is functorial under composition of semiring homomorphisms. -/
theorem map_map {T : Type*} [Semiring T] (f : R →+* S) (g : S →+* T) (I : KIdeal R) :
    (I.map f).map g = I.map (g.comp f) :=
  ((gc_map_comap f).compose (gc_map_comap g)).l_unique (gc_map_comap (g.comp f)) fun _ ↦
    comap_comap f g _

/-- Extension commutes with binary joins of $k$-ideals. -/
theorem map_sup (f : R →+* S) (I₁ I₂ : KIdeal R) : (I₁ ⊔ I₂).map f = I₁.map f ⊔ I₂.map f :=
  (gc_map_comap f).l_sup

/-- Extension is sub-multiplicative with respect to binary intersections:
`(I₁ ⊓ I₂).map f ≤ I₁.map f ⊓ I₂.map f`. -/
theorem map_inf_le (f : R →+* S) (I₁ I₂ : KIdeal R) : (I₁ ⊓ I₂).map f ≤ I₁.map f ⊓ I₂.map f :=
  (gc_map_comap f).monotone_l.map_inf_le I₁ I₂

/-- The canonical bijection induced by `KIdeal.map f` and `KIdeal.comap f` between contracted
$k$-ideals in `R` and extended $k$-ideals in `S`. -/
@[expose]
def closedEquiv (f : R →+* S) :
    {I : KIdeal R // (I.map f).comap f = I} ≃ {J : KIdeal S // (J.comap f).map f = J} where
  toFun I := ⟨I.1.map f, map_comap_map f I.1⟩
  invFun J := ⟨J.1.comap f, comap_map_comap f J.1⟩
  left_inv I := Subtype.ext I.2
  right_inv J := Subtype.ext J.2

/-- Forward evaluation of `KIdeal.closedEquiv`. -/
@[simp]
theorem closedEquiv_apply (f : R →+* S) (I : {I : KIdeal R // (I.map f).comap f = I}) :
    (closedEquiv f I : KIdeal S) = I.1.map f :=
  rfl

/-- Inverse evaluation of `KIdeal.closedEquiv`. -/
@[simp]
theorem closedEquiv_symm_apply (f : R →+* S) (J : {J : KIdeal S // (J.comap f).map f = J}) :
    ((closedEquiv f).symm J : KIdeal R) = J.1.comap f :=
  rfl

/-- Contraction of a colon ideal is contained in the colon of the contracted $k$-ideals. -/
theorem comap_colon_le (f : R →+* S) (J₁ J₂ : KIdeal S) :
    (J₁.toIdeal.colon (J₂.toIdeal : Set S)).comap f ≤
      (J₁.comap f).toIdeal.colon ((J₂.comap f).toIdeal : Set R) := by
  intro r hr
  rw [_root_.Ideal.mem_comap, Submodule.mem_colon] at hr
  rw [Submodule.mem_colon]
  intro x hx
  change f (r * x) ∈ J₁.toIdeal
  rw [map_mul]
  exact hr (f x) hx

end MapComapSemiring

section MapComapCommSemiring

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]

/-- Extension of $k$-ideals preserves multiplication: `(I₁ * I₂).map f = I₁.map f * I₂.map f`. -/
theorem map_mul (f : R →+* S) (I₁ I₂ : KIdeal R) :
    (I₁ * I₂).map f = I₁.map f * I₂.map f :=
  toIdeal_injective <| by
    simp only [toIdeal_map, toIdeal_mul, kClosure_map_kClosure, kClosure_kClosure_mul_kClosure,
      _root_.Ideal.map_mul]

/-- Contraction of a product contains the product of contractions:
`J₁.comap f * J₂.comap f ≤ (J₁ * J₂).comap f`. -/
theorem comap_mul_ge (f : R →+* S) (J₁ J₂ : KIdeal S) :
    J₁.comap f * J₂.comap f ≤ (J₁ * J₂).comap f := by
  rw [← map_le_iff_le_comap, map_mul]
  exact mul_mono map_comap_le map_comap_le

/-- Extension of a colon $k$-ideal is contained in the colon of the extended $k$-ideals. -/
theorem map_colon_le (f : R →+* S) (I₁ I₂ : KIdeal R) :
    (I₁.colon I₂).map f ≤ (I₁.map f).colon (I₂.map f) := by
  rw [le_colon_iff, ← map_mul]
  exact map_mono (colon_mul_le I₁ I₂)

/-- Contraction of a bundled colon $k$-ideal is contained in the colon of the contracted
$k$-ideals. -/
theorem comap_kColon_le (f : R →+* S) (J₁ J₂ : KIdeal S) :
    (J₁.colon J₂).comap f ≤ (J₁.comap f).colon (J₂.comap f) :=
  comap_colon_le f J₁ J₂

end MapComapCommSemiring

end KIdeal

/-! ### 5. Non-Vacuity and Separation Witnesses on `ℕ` -/

section Witnesses

private def natZeroOrGeTwoIdeal : Ideal ℕ where
  carrier := {n : ℕ | n = 0 ∨ 2 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  smul_mem' := by
    rintro c x (rfl | hx)
    · exact Or.inl (mul_zero c)
    · rcases c with _ | c
      · exact Or.inl (zero_mul x)
      · exact Or.inr (le_trans hx (Nat.le_mul_of_pos_left x (Nat.succ_pos c)))

/-- In `ℕ`, the principal ideal `Ideal.span {2}` is a $k$-ideal. -/
theorem nat_isKIdeal_span_two : IsKIdeal (_root_.Ideal.span {(2 : ℕ)}) := by
  intro x y hx hxy
  rw [_root_.Ideal.mem_span_singleton] at hx hxy ⊢
  exact (Nat.dvd_add_right hx).mp hxy

/-- In `ℕ`, the ideal `Ideal.span {2, 3}` is not a $k$-ideal. -/
theorem nat_not_isKIdeal_span_two_three : ¬ IsKIdeal (_root_.Ideal.span {(2 : ℕ), 3}) := by
  intro h
  have h2 : (2 : ℕ) ∈ _root_.Ideal.span {(2 : ℕ), 3} := _root_.Ideal.subset_span (by simp)
  have h3 : (2 : ℕ) + 1 ∈ _root_.Ideal.span {(2 : ℕ), 3} := _root_.Ideal.subset_span (by simp)
  have h1 : (1 : ℕ) ∈ _root_.Ideal.span {(2 : ℕ), 3} := h h2 h3
  have hle : _root_.Ideal.span {(2 : ℕ), 3} ≤ natZeroOrGeTwoIdeal := by
    rw [_root_.Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Or.inr le_rfl
    · exact Or.inr (by decide)
  rcases hle h1 with h10 | h12 <;> omega

/-- The $k$-closure of `Ideal.span {(2 : ℕ), 3}` in `ℕ` equals `⊤`. -/
theorem nat_kClosure_span_two_three : kClosure (_root_.Ideal.span {(2 : ℕ), 3}) = ⊤ := by
  refine top_unique fun n _ ↦ ?_
  have h1 : (1 : ℕ) ∈ kClosure (_root_.Ideal.span {(2 : ℕ), 3}) :=
    ⟨2, _root_.Ideal.subset_span (by simp), _root_.Ideal.subset_span (by simp)⟩
  simpa using (kClosure (_root_.Ideal.span {(2 : ℕ), 3})).mul_mem_left n h1

/-- The bundled $k$-ideal `2ℕ` in `KIdeal ℕ`. -/
@[expose]
def natEvenKIdeal : KIdeal ℕ :=
  ⟨_root_.Ideal.span {2}, nat_isKIdeal_span_two⟩

/-- The bundled $k$-ideal `3ℕ` in `KIdeal ℕ`. -/
@[expose]
def natThreeKIdeal : KIdeal ℕ :=
  ⟨_root_.Ideal.span {3}, fun x y hx hxy ↦ by
    rw [_root_.Ideal.mem_span_singleton] at hx hxy ⊢
    exact (Nat.dvd_add_right hx).mp hxy⟩

/-- `⊥ < natEvenKIdeal` in `KIdeal ℕ`. -/
theorem nat_bot_lt_evenKIdeal : (⊥ : KIdeal ℕ) < natEvenKIdeal := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have h2 : (2 : ℕ) ∈ (⊥ : KIdeal ℕ) := h ▸ _root_.Ideal.subset_span (Set.mem_singleton 2)
  rw [KIdeal.mem_bot] at h2
  omega

/-- `natEvenKIdeal < ⊤` in `KIdeal ℕ`. -/
theorem natEvenKIdeal_lt_top : natEvenKIdeal < (⊤ : KIdeal ℕ) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have h1 : (1 : ℕ) ∈ natEvenKIdeal := h.symm ▸ KIdeal.mem_top 1
  change (1 : ℕ) ∈ _root_.Ideal.span {(2 : ℕ)} at h1
  rw [_root_.Ideal.mem_span_singleton] at h1
  omega

/-- In `KIdeal ℕ`, `natEvenKIdeal ⊔ natThreeKIdeal = ⊤` (witnessing strictness of
`PaperLib.Ideal.kClosure_sup_ge`). -/
theorem natEvenKIdeal_sup_threeKIdeal : natEvenKIdeal ⊔ natThreeKIdeal = ⊤ := by
  rw [eq_top_iff]
  intro n _
  have h2 : (2 : ℕ) ∈ natEvenKIdeal.toIdeal ⊔ natThreeKIdeal.toIdeal :=
    Submodule.mem_sup_left (_root_.Ideal.subset_span (Set.mem_singleton 2))
  have h3 : (1 : ℕ) + 2 ∈ natEvenKIdeal.toIdeal ⊔ natThreeKIdeal.toIdeal :=
    Submodule.mem_sup_right (_root_.Ideal.subset_span (Set.mem_singleton 3))
  have h1 : (1 : ℕ) ∈ natEvenKIdeal ⊔ natThreeKIdeal := ⟨2, h2, h3⟩
  simpa using (natEvenKIdeal ⊔ natThreeKIdeal).mul_mem_left n h1

/-- Along `Nat.castRingHom ℤ : ℕ →+* ℤ`, the $k$-ideal `2ℕ` is fixed by extension-contraction. -/
theorem natCast_int_comap_map_evenKIdeal :
    (natEvenKIdeal.map (Nat.castRingHom ℤ)).comap (Nat.castRingHom ℤ) = natEvenKIdeal := by
  refine le_antisymm (fun n hn ↦ ?_) KIdeal.le_comap_map
  have hle : natEvenKIdeal.map (Nat.castRingHom ℤ) ≤
      ⟨_root_.Ideal.span {(2 : ℤ)}, IsKIdeal.of_ring _⟩ := by
    rw [KIdeal.le_iff_toIdeal_le, KIdeal.toIdeal_map, kClosure_le_iff (IsKIdeal.of_ring _),
      _root_.Ideal.map_le_iff_le_comap, KIdeal.toIdeal_mk]
    intro m hm
    obtain ⟨k, rfl⟩ := _root_.Ideal.mem_span_singleton.mp hm
    rw [_root_.Ideal.mem_comap, Nat.coe_castRingHom, _root_.Ideal.mem_span_singleton]
    exact ⟨k, by push_cast; ring⟩
  have hn' : ((n : ℕ) : ℤ) ∈ _root_.Ideal.span {(2 : ℤ)} := hle hn
  obtain ⟨k, hk⟩ := _root_.Ideal.mem_span_singleton.mp hn'
  have hdvd : (2 : ℕ) ∣ n := by
    rw [← Int.natCast_dvd_natCast]
    exact ⟨k, hk⟩
  exact _root_.Ideal.mem_span_singleton.mpr hdvd

end Witnesses

end Ideal

end PaperLib
