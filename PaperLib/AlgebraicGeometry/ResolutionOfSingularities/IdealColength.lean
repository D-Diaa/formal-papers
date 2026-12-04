module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePointBlowup
public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.Ideal.Order
public import TauCeti.RingTheory.Length

import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.Flat
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Height-Two Ideal Cofactors and Zariski's Generator Bound on Regular Local Surfaces

This module establishes the local commutative algebra behind Zariski's 1938 principalization of
ideals on regular surfaces:

1. **Height-two cofactor (`ht2Part`)**: in a regular local ring `A` of Krull dimension `≤ 2`,
   every nonzero ideal `I` factors uniquely as `I = (g) * I'` with `g ≠ 0` and `I'` contained
   in no proper principal ideal. Its quotient `A ⧸ I'` has finite length (`idealColength`),
   vanishing exactly when `I` is principal.
2. **Graded lengths and order shifts**: in a 2-dimensional regular local ring `(A, 𝔪)`,
   `ℓ_A(𝔪^r / 𝔪^(r+1)) = r + 1` and `ord_𝔪(I * 𝔪^k) = ord_𝔪(I) + k`.
3. **Zariski's generator bound**: for every `𝔪`-primary ideal `K`, `ℓ_A(K / 𝔪 K) ≤ ord_𝔪(K) + 1`,
   deduced by flat base change to `A[X]_{𝔪 A[X]}` and a general regular parameter `x = v - r u`,
   yielding the telescoping inequality `ℓ_A(𝔪^(m+k) / I' 𝔪^k) ≤ ℓ_A(𝔪^m / I') < ℓ_A(A / I')`.
-/

public section

universe u

open IsLocalRing Polynomial

namespace AlgebraicGeometry

noncomputable section

/-! ### 1. Height-Two Cofactor and Local Colength in Dimension `≤ 2` -/

section HeightTwoCofactor

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- Existence of a GCD for any finite list of elements in a `GCDMonoid`. -/
private lemma exists_list_gcd {R : Type*} [CommRing R] [GCDMonoid R] (l : List R) :
    ∃ g : R, (∀ a ∈ l, g ∣ a) ∧ (∀ d : R, (∀ a ∈ l, d ∣ a) → d ∣ g) := by
  induction l with
  | nil => exact ⟨0, by simp, fun d _ ↦ dvd_zero d⟩
  | cons x xs ih =>
    obtain ⟨g, hdiv, huniv⟩ := ih
    refine ⟨gcd x g, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact gcd_dvd_left a g
      · exact (gcd_dvd_right x g).trans (hdiv a ha)
    · intro d hd
      exact dvd_gcd (hd x List.mem_cons_self) (huniv d fun a ha ↦ hd a (List.mem_cons_of_mem x ha))

/-- In a regular local ring of dimension at most `2`, every nonzero ideal `I` factors uniquely as
`I = (g) * I'` with `g ≠ 0` and `I'` contained in no proper principal ideal. -/
theorem exists_unique_ht2_factorization (hdim : ringKrullDim A ≤ 2) {I : Ideal A}
    (hI : I ≠ ⊥) :
    ∃! I' : Ideal A,
      (∃ g : A, g ≠ 0 ∧ I = Ideal.span {g} * I') ∧
      (∀ c : A, I' ≤ Ideal.span {c} → IsUnit c) := by
  classical
  have _ : UniqueFactorizationMonoid A :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid hdim
  let _ : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  obtain ⟨g, hg_list, hg_univ⟩ := exists_list_gcd s.toList
  have hg_dvd : ∀ a ∈ I, g ∣ a := by
    intro a ha
    rw [← hs] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro x hx; exact hg_list x (Finset.mem_toList.mpr hx)
    · exact dvd_zero g
    · intro x y _ _ hx hy; exact dvd_add hx hy
    · intro r x _ hx; exact dvd_mul_of_dvd_right hx r
  have hg0 : g ≠ 0 := by
    intro h0
    apply hI
    rw [eq_bot_iff]
    intro a ha
    have hd := hg_dvd a ha
    rw [h0, zero_dvd_iff] at hd
    exact hd
  let I' : Ideal A :=
    { carrier := {a : A | g * a ∈ I}
      add_mem' := fun {a b} ha hb ↦ by
        change g * (a + b) ∈ I
        rw [mul_add]
        exact I.add_mem ha hb
      zero_mem' := by change g * 0 ∈ I; rw [mul_zero]; exact I.zero_mem
      smul_mem' := fun r {a} ha ↦ by
        change g * (r * a) ∈ I
        rw [mul_left_comm]
        exact I.mul_mem_left r ha }
  have hfac : I = Ideal.span {g} * I' := by
    refine le_antisymm ?_ ?_
    · intro a ha
      obtain ⟨b, rfl⟩ := hg_dvd a ha
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) ha
    · rw [Ideal.mul_le]
      intro r hr b hb
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      rw [mul_assoc]
      exact I.mul_mem_left q hb
  have hprim : ∀ c : A, I' ≤ Ideal.span {c} → IsUnit c := by
    intro c hc
    have hgc : g * c ∣ g := by
      refine hg_univ (g * c) fun x hx ↦ ?_
      have hxI : x ∈ I := hs ▸ Ideal.subset_span (Finset.mem_toList.mp hx)
      obtain ⟨b, hb⟩ := hg_dvd x hxI
      have hb' : b ∈ I' := by change g * b ∈ I; rwa [← hb]
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hc hb')
      exact ⟨d, by rw [hb, hd, mul_assoc]⟩
    obtain ⟨d, hd⟩ := hgc
    have hcd : c * d = 1 := mul_left_cancel₀ hg0 (by linear_combination -hd)
    exact isUnit_iff_exists_inv.mpr ⟨d, hcd⟩
  refine ⟨I', ⟨⟨g, hg0, hfac⟩, hprim⟩, ?_⟩
  rintro J ⟨⟨g₁, hg₁0, hfac₁⟩, hprim₁⟩
  have hg₁_dvd : g₁ ∣ g := by
    refine hg_univ g₁ fun x hx ↦ ?_
    have hxI : x ∈ Ideal.span {g₁} * J :=
      hfac₁ ▸ (hs ▸ Ideal.subset_span (Finset.mem_toList.mp hx))
    exact Ideal.mem_span_singleton.mp (Ideal.mul_le_left hxI)
  obtain ⟨d, hd⟩ := hg₁_dvd
  have hJ_le : J ≤ Ideal.span {d} := by
    intro b hb
    have hgb : g₁ * b ∈ I := hfac₁ ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g₁) hb
    obtain ⟨q, hq⟩ := hg_dvd (g₁ * b) hgb
    rw [hd, mul_assoc] at hq
    exact Ideal.mem_span_singleton.mpr ⟨q, mul_left_cancel₀ hg₁0 hq⟩
  have hd_unit : IsUnit d := hprim₁ d hJ_le
  ext a
  constructor
  · intro ha
    have hga : g₁ * a ∈ I := hfac₁ ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g₁) ha
    change g * a ∈ I
    rw [hd, mul_assoc, mul_comm d a, ← mul_assoc]
    exact I.mul_mem_right d hga
  · intro ha
    have hga : g * a ∈ Ideal.span {g₁} * J := hfac₁ ▸ ha
    rw [hd, mul_assoc] at hga
    obtain ⟨w, hwJ, hgw⟩ := Ideal.mem_span_singleton_mul.mp hga
    have hda : d * a ∈ J := (mul_left_cancel₀ hg₁0 hgw.symm) ▸ hwJ
    obtain ⟨u, hu⟩ := hd_unit
    have h1 : (u⁻¹ : Aˣ) * (d * a) = a := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [← h1]
    exact J.mul_mem_left _ hda

/-- The canonical height-two cofactor of an ideal `I` in a regular local ring of dimension `≤ 2`
(taking value `⊤` when `I = ⊥`). -/
def ht2Part (hdim : ringKrullDim A ≤ 2) (I : Ideal A) : Ideal A := by
  classical
  exact if hI : I = ⊥ then ⊤ else (exists_unique_ht2_factorization hdim hI).choose

/-- Defining properties of `ht2Part hdim I` for any nonzero ideal `I`. -/
theorem ht2Part_spec (hdim : ringKrullDim A ≤ 2) {I : Ideal A} (hI : I ≠ ⊥) :
    (∃ g : A, g ≠ 0 ∧ I = Ideal.span {g} * ht2Part hdim I) ∧
      (∀ c : A, ht2Part hdim I ≤ Ideal.span {c} → IsUnit c) := by
  classical
  have heq : ht2Part hdim I = (exists_unique_ht2_factorization hdim hI).choose := by
    simp [ht2Part, hI]
  rw [heq]
  exact (exists_unique_ht2_factorization hdim hI).choose_spec.1

/-- Uniqueness characterization of `ht2Part hdim I`. -/
theorem eq_ht2Part (hdim : ringKrullDim A ≤ 2) {I J : Ideal A} (hI : I ≠ ⊥)
    (hfac : ∃ g : A, g ≠ 0 ∧ I = Ideal.span {g} * J)
    (hprim : ∀ c : A, J ≤ Ideal.span {c} → IsUnit c) :
    J = ht2Part hdim I := by
  classical
  have heq : ht2Part hdim I = (exists_unique_ht2_factorization hdim hI).choose := by
    simp [ht2Part, hI]
  rw [heq]
  exact (exists_unique_ht2_factorization hdim hI).choose_spec.2 J ⟨hfac, hprim⟩

/-- The height-two cofactor of the zero ideal is `⊤`. -/
@[simp]
theorem ht2Part_bot (hdim : ringKrullDim A ≤ 2) : ht2Part hdim (⊥ : Ideal A) = ⊤ := by
  simp [ht2Part]

/-- Every ideal is contained in its height-two cofactor. -/
theorem le_ht2Part (hdim : ringKrullDim A ≤ 2) (I : Ideal A) : I ≤ ht2Part hdim I := by
  by_cases hI : I = ⊥
  · subst hI; exact bot_le
  · obtain ⟨⟨g, -, hfac⟩, -⟩ := ht2Part_spec hdim hI
    conv_lhs => rw [hfac]
    exact Ideal.mul_le.mpr fun r _ b hb ↦ (ht2Part hdim I).mul_mem_left r hb

/-- A nonzero ideal has trivial height-two cofactor iff it is principal. -/
theorem ht2Part_eq_top_iff_isPrincipal (hdim : ringKrullDim A ≤ 2) {I : Ideal A} (hI : I ≠ ⊥) :
    ht2Part hdim I = ⊤ ↔ I.IsPrincipal := by
  constructor
  · intro htop
    obtain ⟨⟨g, -, hfac⟩, -⟩ := ht2Part_spec hdim hI
    rw [htop, Ideal.mul_top] at hfac
    exact ⟨⟨g, hfac⟩⟩
  · rintro ⟨⟨g, rfl⟩⟩
    have hg0 : g ≠ 0 := by rintro rfl; exact hI (by simp)
    refine (eq_ht2Part hdim hI ⟨g, hg0, by rw [Ideal.mul_top]⟩ ?_).symm
    intro c hc
    have h1 : (1 : A) ∈ Ideal.span {c} := hc trivial
    exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1)

/-- Multiplying a nonzero ideal by a nonzero principal ideal preserves its height-two cofactor. -/
theorem ht2Part_mul_span_singleton (hdim : ringKrullDim A ≤ 2) {I : Ideal A} (hI : I ≠ ⊥)
    {a : A} (ha : a ≠ 0) :
    ht2Part hdim (Ideal.span {a} * I) = ht2Part hdim I := by
  obtain ⟨⟨g, hg0, hfac⟩, hprim⟩ := ht2Part_spec hdim hI
  have hprod0 : Ideal.span {a} * I ≠ ⊥ := by
    intro h0
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hax : a * x ∈ Ideal.span {a} * I :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hxI
    rw [h0, Ideal.mem_bot] at hax
    exact (mul_ne_zero ha hx0) hax
  refine (eq_ht2Part hdim hprod0 ⟨a * g, mul_ne_zero ha hg0, ?_⟩ hprim).symm
  conv_lhs => rw [hfac]
  rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton]

/-- Whenever `ht2Part hdim I ≠ ⊤` for nonzero `I`, its radical is the maximal ideal. -/
theorem ht2Part_radical_eq_maximalIdeal (hdim : ringKrullDim A ≤ 2) {I : Ideal A} (hI : I ≠ ⊥)
    (hne : ht2Part hdim I ≠ ⊤) :
    (ht2Part hdim I).radical = maximalIdeal A := by
  obtain ⟨⟨g, -, hfac⟩, hprim⟩ := ht2Part_spec hdim hI
  refine le_antisymm ?_ ?_
  · exact (maximalIdeal.isMaximal A).isPrime.radical_le_iff.mpr (le_maximalIdeal hne)
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP_le, hP_prime⟩ ↦ ?_
    by_contra hnot
    have hneM : P ≠ maximalIdeal A := fun h ↦ hnot (h ▸ le_rfl)
    obtain ⟨p, hp⟩ :=
      (TauCeti.IsRegularLocalRing.isPrincipal_of_ne_maximalIdeal hdim hneM).principal
    have hle_p : ht2Part hdim I ≤ Ideal.span {p} := by
      have hp' : P = Ideal.span {p} := hp
      exact hp' ▸ hP_le
    have hp_unit : IsUnit p := hprim p hle_p
    have hP_top : P = ⊤ := by
      rw [hp]; exact Ideal.span_singleton_eq_top.mpr hp_unit
    exact hP_prime.ne_top hP_top

/-- For every nonzero ideal `I` of a regular local ring of dimension `≤ 2`, the quotient by its
height-two cofactor has finite length. -/
theorem isFiniteLength_quotient_ht2Part (hdim : ringKrullDim A ≤ 2) {I : Ideal A} (hI : I ≠ ⊥) :
    IsFiniteLength A (A ⧸ ht2Part hdim I) := by
  by_cases htop : ht2Part hdim I = ⊤
  · rw [htop]
    exact .of_subsingleton
  · refine (ht2Part hdim I).isFiniteLength_quotient_of_isMaximal_radical ?_
    rw [ht2Part_radical_eq_maximalIdeal hdim hI htop]
    exact maximalIdeal.isMaximal A

/-- Transport of `ht2Part` across a ring isomorphism `e : A ≃+* B`. -/
theorem ht2Part_map_ringEquiv {B : Type u} [CommRing B] [IsRegularLocalRing B]
    (hdimA : ringKrullDim A ≤ 2) (hdimB : ringKrullDim B ≤ 2) (e : A ≃+* B)
    {I : Ideal A} (hI : I ≠ ⊥) :
    (ht2Part hdimA I).map e.toRingHom = ht2Part hdimB (I.map e.toRingHom) := by
  obtain ⟨⟨g, hg0, hfac⟩, hprim⟩ := ht2Part_spec hdimA hI
  have hIB : I.map e.toRingHom ≠ ⊥ := by
    intro h0
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hex : e x ∈ I.map e.toRingHom := Ideal.mem_map_of_mem e.toRingHom hxI
    rw [h0, Ideal.mem_bot] at hex
    exact hx0 (e.injective (hex.trans (map_zero e).symm))
  refine eq_ht2Part hdimB hIB ⟨e g, fun h ↦ hg0 (e.injective (h.trans (map_zero e).symm)), ?_⟩ ?_
  · conv_lhs => rw [hfac]
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    rfl
  · intro c hc
    have hle : ht2Part hdimA I ≤ Ideal.span {e.symm c} := by
      intro a ha
      have hmem : e a ∈ Ideal.span {c} := hc (Ideal.mem_map_of_mem e.toRingHom ha)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
      refine Ideal.mem_span_singleton'.mpr ⟨e.symm r, ?_⟩
      apply e.injective
      simpa [map_mul] using hr
    have hu : IsUnit (e.symm c) := hprim (e.symm c) hle
    simpa using hu.map e.toRingHom

/-- The natural-number local colength `ℓ_A(A ⧸ ht2Part I)` of an ideal `I` in a regular local ring
of dimension at most `2`. -/
def idealColength (hdim : ringKrullDim A ≤ 2) (I : Ideal A) : ℕ :=
  (Module.length A (A ⧸ ht2Part hdim I)).toNat

/-- The local colength of the zero ideal is `0`. -/
@[simp]
theorem idealColength_bot (hdim : ringKrullDim A ≤ 2) : idealColength hdim (⊥ : Ideal A) = 0 := by
  simp [idealColength]

/-- For a nonzero ideal `I`, `idealColength hdim I = 0` iff `I` is principal. -/
theorem idealColength_eq_zero_iff_isPrincipal (hdim : ringKrullDim A ≤ 2) {I : Ideal A}
    (hI : I ≠ ⊥) :
    idealColength hdim I = 0 ↔ I.IsPrincipal := by
  have hfin : Module.length A (A ⧸ ht2Part hdim I) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (isFiniteLength_quotient_ht2Part hdim hI)
  rw [idealColength, ENat.toNat_eq_zero, or_iff_left hfin, Module.length_eq_zero_iff,
    Submodule.Quotient.subsingleton_iff, ht2Part_eq_top_iff_isPrincipal hdim hI]

/-- Cast of `idealColength` to `ℕ∞` equals `Module.length A (A ⧸ ht2Part hdim I)`. -/
theorem idealColength_cast_eq (hdim : ringKrullDim A ≤ 2) {I : Ideal A} (hI : I ≠ ⊥) :
    (idealColength hdim I : ℕ∞) = Module.length A (A ⧸ ht2Part hdim I) := by
  have hfin : Module.length A (A ⧸ ht2Part hdim I) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (isFiniteLength_quotient_ht2Part hdim hI)
  rw [idealColength, ENat.natCast_toNat hfin]

/-- `idealColength` is bounded above by the full quotient length `ℓ_A(A ⧸ I)`. -/
theorem idealColength_le_length_quotient (hdim : ringKrullDim A ≤ 2) {I : Ideal A} (hI : I ≠ ⊥) :
    (idealColength hdim I : ℕ∞) ≤ Module.length A (A ⧸ I) := by
  rw [idealColength_cast_eq hdim hI]
  exact TauCeti.length_quotient_anti (le_ht2Part hdim I)

/-- `idealColength` is invariant under multiplication by a nonzero principal ideal. -/
theorem idealColength_mul_span_singleton (hdim : ringKrullDim A ≤ 2) {I : Ideal A} (hI : I ≠ ⊥)
    {a : A} (ha : a ≠ 0) :
    idealColength hdim (Ideal.span {a} * I) = idealColength hdim I := by
  dsimp only [idealColength]
  rw [ht2Part_mul_span_singleton hdim hI ha]

/-- `idealColength` is invariant under ring isomorphisms. -/
theorem idealColength_map_ringEquiv {B : Type u} [CommRing B] [IsRegularLocalRing B]
    (hdimA : ringKrullDim A ≤ 2) (hdimB : ringKrullDim B ≤ 2) (e : A ≃+* B)
    {I : Ideal A} (hI : I ≠ ⊥) :
    idealColength hdimB (I.map e.toRingHom) = idealColength hdimA I := by
  dsimp only [idealColength]
  rw [← ht2Part_map_ringEquiv hdimA hdimB e hI]
  let qEquiv : (A ⧸ ht2Part hdimA I) ≃+* (B ⧸ (ht2Part hdimA I).map e.toRingHom) :=
    Ideal.quotientEquiv (ht2Part hdimA I) ((ht2Part hdimA I).map e.toRingHom) e rfl
  let f : (A ⧸ ht2Part hdimA I) →ₛₗ[e.toRingHom] (B ⧸ (ht2Part hdimA I).map e.toRingHom) :=
    { toFun := qEquiv
      map_add' := qEquiv.map_add
      map_smul' := fun r x ↦ by
        induction x using Submodule.Quotient.induction_on with | _ a =>
          change qEquiv (Ideal.Quotient.mk _ (r * a)) =
            e r • qEquiv (Ideal.Quotient.mk _ a)
          rw [Algebra.smul_def]
          exact qEquiv.map_mul (Ideal.Quotient.mk _ r) (Ideal.Quotient.mk _ a) }
  have _ : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have hlen := LinearMap.length_eq_of_bijective f qEquiv.bijective
  exact congrArg ENat.toNat hlen.symm

end HeightTwoCofactor

/-! ### 2. Homogeneous Expansion, Length of `𝔪^r / 𝔪^(r+1)`, and Order Shifts -/

section HomogeneousLength

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- Module structure over `R ⧸ I` on an `R`-module annihilated by `I`. -/
@[instance_reducible]
def moduleQuotientOfSmulEqZero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} (hI : ∀ r ∈ I, ∀ m : M, r • m = 0) : Module (R ⧸ I) M where
  smul q m := Quotient.liftOn' q (fun r ↦ r • m) fun a b hab ↦ by
    have hsub : b - a ∈ I := by
      have h1 : -a + b ∈ I := QuotientAddGroup.leftRel_apply.mp hab
      simpa [sub_eq_add_neg, add_comm] using h1
    have h0 : (b - a) • m = 0 := hI (b - a) hsub m
    rw [sub_smul, sub_eq_zero] at h0
    exact h0.symm
  one_smul m := one_smul R m
  mul_smul x y m := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
      exact mul_smul a b m
  smul_zero x := by
    induction x using Submodule.Quotient.induction_on with | _ a => exact smul_zero a
  smul_add x m n := by
    induction x using Submodule.Quotient.induction_on with | _ a => exact smul_add a m n
  add_smul x y m := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
      exact add_smul a b m
  zero_smul m := zero_smul R m

/-- Length over a ring equals length over `R ⧸ I` when `I` annihilates the module. -/
theorem length_eq_length_quotient_of_smul_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {I : Ideal R} (hI : ∀ r ∈ I, ∀ m : M, r • m = 0) :
    let _ := moduleQuotientOfSmulEqZero hI
    Module.length R M = Module.length (R ⧸ I) M := by
  intro _
  let f : M →ₛₗ[Ideal.Quotient.mk I] M :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  exact LinearMap.length_eq_of_bijective f Function.bijective_id

/-- Every element of `(x, y)^r` in a commutative ring can be expanded as a homogeneous sum
`∑ i : Fin (r + 1), c i * x^(r - i) * y^i`. -/
theorem exists_homog_sum_eq_of_mem_span_pair_pow {R : Type*} [CommRing R] {x y : R} :
    ∀ (r : ℕ) {f : R}, f ∈ Ideal.span {x, y} ^ r →
      ∃ c : Fin (r + 1) → R, f = ∑ i : Fin (r + 1), c i * x ^ (r - i.1) * y ^ i.1 := by
  intro r
  induction r with
  | zero =>
    intro f _
    exact ⟨fun _ ↦ f, by simp⟩
  | succ r ih =>
    intro f hf
    have hsplit : Ideal.span {x, y} ^ (r + 1) =
        Ideal.span {x} * Ideal.span {x, y} ^ r ⊔ Ideal.span {y} * Ideal.span {x, y} ^ r := by
      have hpair : Ideal.span {x, y} = Ideal.span {x} ⊔ Ideal.span {y} := by
        rw [Ideal.span_insert]
      rw [pow_succ', hpair, Submodule.sup_mul]
    rw [hsplit, Submodule.mem_sup] at hf
    obtain ⟨u, hu, v, hv, rfl⟩ := hf
    obtain ⟨a, ha, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
    obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
    obtain ⟨ca, rfl⟩ := ih ha
    obtain ⟨cb, rfl⟩ := ih hb
    let c : Fin (r + 2) → R := fun i ↦
      if h0 : i.1 = 0 then ca ⟨0, Nat.zero_lt_succ r⟩
      else if hl : i.1 = r + 1 then cb ⟨r, Nat.lt_succ_self r⟩
      else ca ⟨i.1, by omega⟩ + cb ⟨i.1 - 1, by omega⟩
    refine ⟨c, ?_⟩
    have hsum1 : x * ∑ i : Fin (r + 1), ca i * x ^ (r - i.1) * y ^ i.1 =
        ∑ i : Fin (r + 1), ca i * x ^ (r + 1 - i.1) * y ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : r + 1 - i.1 = (r - i.1) + 1 := by omega
      rw [hi, pow_succ]
      ring
    have hsum2 : y * ∑ i : Fin (r + 1), cb i * x ^ (r - i.1) * y ^ i.1 =
        ∑ i : Fin (r + 1), cb i * x ^ (r - i.1) * y ^ (i.1 + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hsum1, hsum2]
    have hRHS : ∑ i : Fin (r + 2), c i * x ^ (r + 1 - i.1) * y ^ i.1 =
        (∑ i : Fin (r + 1), ca i * x ^ (r + 1 - i.1) * y ^ i.1) +
        (∑ i : Fin (r + 1), cb i * x ^ (r - i.1) * y ^ (i.1 + 1)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i : Fin (r + 1) ↦
        ca i * x ^ (r + 1 - i.1) * y ^ i.1), Fin.sum_univ_castSucc (f := fun i : Fin (r + 1) ↦
        cb i * x ^ (r - i.1) * y ^ (i.1 + 1))]
      rw [Fin.sum_univ_succ (f := fun j : Fin (r + 1) ↦
        c j.castSucc * x ^ (r + 1 - j.castSucc.1) * y ^ j.castSucc.1)]
      have hc0 : c (Fin.castSucc 0) = ca 0 := by simp [c]
      have hcl : c (Fin.last (r + 1)) = cb (Fin.last r) := by simp [c, Fin.last]
      have hmid : ∑ j : Fin r, c j.succ.castSucc * x ^ (r + 1 - j.succ.castSucc.1) *
            y ^ j.succ.castSucc.1 =
          (∑ j : Fin r, ca j.succ * x ^ (r + 1 - j.succ.1) * y ^ j.succ.1) +
          (∑ j : Fin r, cb j.castSucc * x ^ (r - j.castSucc.1) * y ^ (j.castSucc.1 + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcj : c j.succ.castSucc = ca j.succ + cb j.castSucc := by
          have hjne : j.1 ≠ r := ne_of_lt j.2
          simp [c, hjne, Fin.succ, Fin.castSucc, Fin.castAdd]
          congr 1
        rw [hcj, add_mul, add_mul]
        have hexp : r + 1 - (j.1 + 1) = r - j.1 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hexp]
      rw [hc0, hcl, hmid]
      simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last, Nat.sub_zero, Nat.sub_self, pow_zero]
      ring
    exact hRHS.symm

/-- In a 2-dimensional regular local ring `(A, 𝔪)`, the graded piece `𝔪^r / 𝔪^(r+1)` has length
exactly `r + 1`. -/
theorem length_maximalIdeal_pow_quotient_succ (hdim : ringKrullDim A = 2) (r : ℕ) :
    Module.length A
      (↥(maximalIdeal A ^ r) ⧸
        Submodule.comap (maximalIdeal A ^ r).subtype (maximalIdeal A ^ (r + 1))) =
      (r + 1 : ℕ) := by
  obtain ⟨x, y, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let Qsub : Submodule A ↥(maximalIdeal A ^ r) :=
    Submodule.comap (maximalIdeal A ^ r).subtype (maximalIdeal A ^ (r + 1))
  let V := ↥(maximalIdeal A ^ r) ⧸ Qsub
  have hkill : ∀ a ∈ maximalIdeal A, ∀ v : V, a • v = 0 := by
    intro a ha v
    induction v using Submodule.Quotient.induction_on with | _ m =>
      change Submodule.Quotient.mk (a • m) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.coe_smul, smul_eq_mul, pow_succ']
      exact Ideal.mul_mem_mul ha m.2
  let _ : Module (ResidueField A) V := moduleQuotientOfSmulEqZero hkill
  have hlen_eq : Module.length A V = Module.length (ResidueField A) V :=
    length_eq_length_quotient_of_smul_eq_zero hkill
  have hmem_mon (i : Fin (r + 1)) : x ^ (r - i.1) * y ^ i.1 ∈ maximalIdeal A ^ r := by
    have hpow : r - i.1 + i.1 = r := Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)
    have h1 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hxm (r - i.1)) (Ideal.pow_mem_pow hym i.1)
    rwa [← pow_add, hpow] at h1
  let b : Fin (r + 1) → V := fun i ↦ Submodule.Quotient.mk ⟨x ^ (r - i.1) * y ^ i.1, hmem_mon i⟩
  have hli : LinearIndependent (ResidueField A) b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose c hc using fun j ↦ residue_surjective (g j)
    have hsum_zero :
        Submodule.Quotient.mk (p := Qsub)
          ⟨∑ j : Fin (r + 1), c j * x ^ (r - j.1) * y ^ j.1,
            Ideal.sum_mem _ fun j _ ↦ by
              rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hmem_mon j)⟩ = 0 := by
      have hvec : (⟨∑ j : Fin (r + 1), c j * x ^ (r - j.1) * y ^ j.1,
            Ideal.sum_mem _ fun j _ ↦ by
              rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hmem_mon j)⟩ :
            ↥(maximalIdeal A ^ r)) =
          ∑ j : Fin (r + 1), c j • ⟨x ^ (r - j.1) * y ^ j.1, hmem_mon j⟩ := by
        ext; simp [smul_eq_mul, mul_assoc]
      change Qsub.mkQ _ = 0
      rw [hvec, map_sum]
      convert hg using 2 with j
      rw [← hc j]; rfl
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hsum_zero
    have hcm : c i ∈ maximalIdeal A :=
      coeff_mem_maximalIdeal_of_homog_sum_mem hdim hxy r c hsum_zero i
    rw [← hc i]
    exact (residue_eq_zero_iff (c i)).mpr hcm
  have hsp : Submodule.span (ResidueField A) (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    induction v using Submodule.Quotient.induction_on with | _ m =>
      have hm : m.1 ∈ Ideal.span {x, y} ^ r := hxy.symm ▸ m.2
      obtain ⟨c, hceq⟩ := exists_homog_sum_eq_of_mem_span_pair_pow r hm
      have hveq : (Submodule.Quotient.mk m : V) = ∑ j : Fin (r + 1), residue A (c j) • b j := by
        have h1 : m = ∑ j : Fin (r + 1), c j • ⟨x ^ (r - j.1) * y ^ j.1, hmem_mon j⟩ := by
          ext; simp [hceq, smul_eq_mul, mul_assoc]
        change Qsub.mkQ m = _
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ rfl
      rw [hveq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bas : Module.Basis (Fin (r + 1)) (ResidueField A) V := Module.Basis.mk hli hsp.ge
  have _ : Module.Finite (ResidueField A) V := Module.Finite.of_basis bas
  rw [hlen_eq, Module.length_eq_finrank, Module.finrank_eq_card_basis bas, Fintype.card_fin]

/-- In a local ring `(A, 𝔪)`, `A ⧸ 𝔪^m` has positive length for `1 ≤ m`. -/
theorem length_quotient_maximalIdeal_pow_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < Module.length A (A ⧸ maximalIdeal A ^ m) := by
  have hle : maximalIdeal A ^ m ≤ maximalIdeal A := by
    simpa using Ideal.pow_le_pow_right hm (I := maximalIdeal A)
  have h1 : (1 : ℕ∞) ≤ Module.length A (A ⧸ maximalIdeal A ^ m) := by
    rw [← Ideal.length_quotient_eq_one (maximalIdeal A)]
    exact TauCeti.length_quotient_anti hle
  exact lt_of_lt_of_le (by decide) h1

/-- In a 2-dimensional regular local ring `(A, 𝔪)`, multiplying a nonzero ideal `I` by `𝔪^k`
increases its `localOrder` by `k`. -/
theorem localOrder_mul_maximalIdeal_pow (hdim : ringKrullDim A = 2) {I : Ideal A} (hI : I ≠ ⊥)
    (k : ℕ) :
    (I * maximalIdeal A ^ k).localOrder = I.localOrder + k := by
  obtain ⟨x, y, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hfin : I.localOrder ≠ ⊤ := mt (Ideal.localOrder_eq_top_iff_eq_bot I).mp hI
  set d := I.localOrder.toNat
  have hd : (d : ℕ∞) = I.localOrder := ENat.natCast_toNat hfin
  have hIle : I ≤ maximalIdeal A ^ d := (Ideal.natCast_le_localOrder_iff I d).mp hd.le
  have hInot : ¬ I ≤ maximalIdeal A ^ (d + 1) := by
    intro h
    have hle := (Ideal.natCast_le_localOrder_iff I (d + 1)).mpr h
    rw [← hd] at hle
    exact Nat.not_succ_le_self d (Nat.cast_le.mp hle)
  rw [← hd]
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    have hsucc : ((d + k + 1 : ℕ) : ℕ∞) ≤ (I * maximalIdeal A ^ k).localOrder := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt (by simpa [Nat.cast_add] using hgt)
    have hmul_le : I * maximalIdeal A ^ k ≤ maximalIdeal A ^ (d + k + 1) :=
      (Ideal.natCast_le_localOrder_iff _ _).mp hsucc
    apply hInot
    intro f hf
    have hxf : x ^ k * f ∈ maximalIdeal A ^ ((d + 1) + k) := by
      have heq : (d + 1) + k = d + k + 1 := by omega
      rw [heq, mul_comm]
      exact hmul_le (Ideal.mul_mem_mul hf (Ideal.pow_mem_pow hxm k))
    exact mem_maximalIdeal_pow_of_pow_mul_mem hdim hxy hxf
  · have hle : I * maximalIdeal A ^ k ≤ maximalIdeal A ^ (d + k) := by
      rw [pow_add]
      exact Ideal.mul_mono_left hIle
    simpa [Nat.cast_add] using (Ideal.natCast_le_localOrder_iff _ (d + k)).mpr hle

end HomogeneousLength

/-! ### 3. Zariski's Generator Bound `μ(K) ≤ ord_𝔪(K) + 1` -/

section ZariskiGeneratorBound

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- In a 2-dimensional regular local ring, an `𝔪`-primary ideal is nonzero. -/
theorem ne_bot_of_radical_eq_maximalIdeal (hdim : ringKrullDim A = 2) {K : Ideal A}
    (hK : K.radical = maximalIdeal A) : K ≠ ⊥ := by
  intro h0
  rw [h0, Ideal.radical_bot_of_isReduced] at hK
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
  exact hprin ⟨⟨0, by rw [← hK]; exact (Submodule.span_zero_singleton A).symm⟩⟩

/-- Step 3a: Zariski's bound `ℓ(K / 𝔪 K) ≤ ord_𝔪(K) + 1` when the residue field is infinite. -/
private theorem length_quotient_maximalIdeal_mul_le_of_infinite_residueField
    (hdim : ringKrullDim A = 2) [Infinite (ResidueField A)]
    {K : Ideal A} (hK : K.radical = maximalIdeal A) :
    Module.length A (↥K ⧸ Submodule.comap K.subtype (maximalIdeal A * K)) ≤ K.localOrder + 1 := by
  classical
  have hK0 : K ≠ ⊥ := ne_bot_of_radical_eq_maximalIdeal hdim hK
  have hfin_ord : K.localOrder ≠ ⊤ := mt (Ideal.localOrder_eq_top_iff_eq_bot K).mp hK0
  set d := K.localOrder.toNat
  have hd : (d : ℕ∞) = K.localOrder := ENat.natCast_toNat hfin_ord
  have hKle : K ≤ maximalIdeal A ^ d := (Ideal.natCast_le_localOrder_iff K d).mp hd.le
  have hKnot : ¬ K ≤ maximalIdeal A ^ (d + 1) := by
    intro h
    have hle := (Ideal.natCast_le_localOrder_iff K (d + 1)).mpr h
    rw [← hd] at hle
    exact Nat.not_succ_le_self d (Nat.cast_le.mp hle)
  obtain ⟨f, hfK, hfnot⟩ : ∃ f ∈ K, f ∉ maximalIdeal A ^ (d + 1) := Set.not_subset.mp hKnot
  obtain ⟨u, v, huv⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim
  have hfd : f ∈ Ideal.span {u, v} ^ d := huv.symm ▸ hKle hfK
  obtain ⟨a, hfeq⟩ := exists_homog_sum_eq_of_mem_span_pair_pow d hfd
  have hex_coeff : ∃ i : Fin (d + 1), a i ∉ maximalIdeal A := by
    by_contra hall
    push Not at hall
    apply hfnot
    rw [hfeq]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    have hum : u ∈ maximalIdeal A := huv ▸ Ideal.subset_span (by simp)
    have hvm : v ∈ maximalIdeal A := huv ▸ Ideal.subset_span (by simp)
    have hpow : d - i.1 + i.1 = d := Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)
    have hmon : u ^ (d - i.1) * v ^ i.1 ∈ maximalIdeal A ^ d := by
      have h1 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hum (d - i.1)) (Ideal.pow_mem_pow hvm i.1)
      rwa [← pow_add, hpow] at h1
    rw [mul_assoc, pow_succ']
    exact Ideal.mul_mem_mul (hall i) hmon
  let P : Polynomial (ResidueField A) :=
    ∑ i : Fin (d + 1), Polynomial.C (residue A (a i)) * Polynomial.X ^ i.1
  have hP0 : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hex_coeff
    intro h0
    have hcoeff : P.coeff i₀.1 = 0 := by rw [h0, coeff_zero]
    have hsum_coeff : P.coeff i₀.1 =
        ∑ j : Fin (d + 1), (Polynomial.C (residue A (a j)) * Polynomial.X ^ j.1).coeff i₀.1 :=
      map_sum (Polynomial.lcoeff (ResidueField A) i₀.1) _ _
    rw [hsum_coeff] at hcoeff
    have hterm : ∀ j : Fin (d + 1),
        (Polynomial.C (residue A (a j)) * Polynomial.X ^ j.1).coeff i₀.1 =
          if j = i₀ then residue A (a i₀) else 0 := fun j ↦ by
      rw [coeff_C_mul, coeff_X_pow]
      by_cases hj : j = i₀
      · subst hj; simp
      · have hj' : i₀.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [hj, hj']
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
    exact hi₀ ((residue_eq_zero_iff (a i₀)).mp hcoeff)
  have hnot_univ : (P.roots.toFinset : Set (ResidueField A)) ≠ Set.univ := fun h ↦
    Set.infinite_univ (h ▸ Finset.finite_toSet P.roots.toFinset)
  obtain ⟨c, hc_not⟩ : ∃ c : ResidueField A, c ∉ (P.roots.toFinset : Set (ResidueField A)) := by
    by_contra h
    push Not at h
    exact hnot_univ (Set.eq_univ_of_forall h)
  have hPc : P.eval c ≠ 0 := by
    intro h0
    apply hc_not
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    exact h0
  obtain ⟨r, hr⟩ := residue_surjective c
  let x : A := v - r * u
  have hxu : Ideal.span {x, u} = maximalIdeal A := by
    rw [← huv]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro z (hz | hz)
      · rw [hz]
        exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ r (Ideal.subset_span (by simp)))
      · rw [hz]; exact Ideal.subset_span (by simp)
    · rw [Ideal.span_le]
      rintro z (hz | hz)
      · rw [hz]; exact Ideal.subset_span (by simp)
      · rw [hz]
        have hv_eq : v = x + r * u := by dsimp [x]; ring
        rw [hv_eq]
        exact Ideal.add_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ r (Ideal.subset_span (by simp)))
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
  have hxm : x ∈ maximalIdeal A :=
    TauCeti.IsLocalRing.mem_maximalIdeal_of_span_pair_eq_maximalIdeal hxu
  have hx2 : x ∉ maximalIdeal A ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_span_pair_eq_maximalIdeal hprin hxu
  have hx0 : x ≠ 0 :=
    TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hxu
  have hx_prime : (Ideal.span {x}).IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hxm hx2
  let Q := A ⧸ Ideal.span {x}
  have _ : IsRegularLocalRing Q := TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
  have _ : IsDiscreteValuationRing Q :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
      (TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdim hxm
        (mem_nonZeroDivisors_of_ne_zero hx0))
  let q : A →+* Q := Ideal.Quotient.mk (Ideal.span {x})
  have hmaxQ : Ideal.span {q u} = maximalIdeal Q := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, ← hxu,
      Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x),
      Ideal.span_insert_zero]
  have hqv : q v = q r * q u := by
    have h0 : q (v - r * u) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    rw [map_sub, map_mul, sub_eq_zero] at h0
    exact h0
  let w : A := ∑ i : Fin (d + 1), a i * r ^ i.1
  have hqf : q f = q w * q u ^ d := by
    rw [hfeq, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, hqv, mul_pow, map_mul, map_pow]
    have hpow : d - i.1 + i.1 = d := Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)
    calc q (a i) * q u ^ (d - i.1) * (q r ^ i.1 * q u ^ i.1)
        = q (a i) * q r ^ i.1 * (q u ^ (d - i.1) * q u ^ i.1) := by ring
      _ = q (a i) * q r ^ i.1 * q u ^ d := by rw [← pow_add, hpow]
  have hw_unit : IsUnit w := by
    rw [← notMem_maximalIdeal]
    intro hwm
    apply hPc
    have h0 : residue A w = 0 := (residue_eq_zero_iff w).mpr hwm
    have heval : P.eval c = residue A w := by
      have hev : P.eval c =
          ∑ i : Fin (d + 1), (Polynomial.C (residue A (a i)) * Polynomial.X ^ i.1).eval c :=
        map_sum (Polynomial.evalRingHom c) _ _
      rw [hev]
      dsimp only [w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, ← hr, map_mul, map_pow]
    exact heval.trans h0
  have hqw_unit : IsUnit (q w) := hw_unit.map q
  have hf_not_x : f ∉ Ideal.span {x} := by
    intro hfx
    have h0 : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfx
    rw [hqf] at h0
    have hqu0 : q u ^ d = 0 := hqw_unit.mul_right_eq_zero.mp h0
    have hqu : q u = 0 := eq_zero_of_pow_eq_zero hqu0
    have hu_mem : u ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp hqu
    have hx_top : Ideal.span {x} = maximalIdeal A := by
      rw [← hxu]
      refine le_antisymm (Ideal.span_mono (by simp)) ?_
      rw [Ideal.span_le]
      rintro z (hz | hz)
      · rw [hz]; exact Ideal.mem_span_singleton_self x
      · rw [hz]; exact hu_mem
    exact hprin ⟨⟨x, hx_top.symm⟩⟩
  let Abar := A ⧸ Ideal.span {f}
  have hx_reg : IsSMulRegular Abar x := by
    intro y₁ y₂ hy
    induction y₁ using Submodule.Quotient.induction_on with | _ b₁ =>
    induction y₂ using Submodule.Quotient.induction_on with | _ b₂ =>
      change Ideal.Quotient.mk (Ideal.span {f}) (x * b₁) =
        Ideal.Quotient.mk (Ideal.span {f}) (x * b₂) at hy
      rw [Ideal.Quotient.eq] at hy
      rw [Submodule.Quotient.eq]
      have hxb : x * (b₁ - b₂) ∈ Ideal.span {f} := by
        simpa [mul_sub] using hy
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hxb
      have htf : t * f ∈ Ideal.span {x} := Ideal.mem_span_singleton.mpr ⟨b₁ - b₂, ht⟩
      have ht_x : t ∈ Ideal.span {x} := (hx_prime.mem_or_mem htf).resolve_right hf_not_x
      obtain ⟨t', rfl⟩ := Ideal.mem_span_singleton'.mp ht_x
      have hsub : b₁ - b₂ = t' * f := mul_left_cancel₀ hx0 (by linear_combination -ht)
      exact Ideal.mem_span_singleton'.mpr ⟨t', hsub.symm⟩
  have hlen_fx : Module.length A (A ⧸ Ideal.span {f, x}) = (d : ℕ∞) := by
    have hspan_eq : Ideal.span {f, x} = Ideal.span {x} ⊔ Ideal.span {f} := by
      rw [Set.pair_comm, Ideal.span_insert]
    have hq_span : (Ideal.span {f}).map q = maximalIdeal Q ^ d := by
      rw [Ideal.map_span, Set.image_singleton, hqf, Ideal.span_singleton_mul_left_unit hqw_unit,
        ← hmaxQ, Ideal.span_singleton_pow]
    have hmap_eq : Submodule.map (Ideal.span {x}).mkQ (Ideal.span {f}) =
        (maximalIdeal Q ^ d).restrictScalars A := by
      rw [← hq_span]
      ext z
      simp only [Submodule.mem_map, Submodule.mkQ_apply, Submodule.restrictScalars_mem,
        Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective]
      rfl
    let e₁ : (A ⧸ Ideal.span {f, x}) ≃ₗ[A] (Q ⧸ (maximalIdeal Q ^ d).restrictScalars A) :=
      ((Submodule.quotEquivOfEq _ _ hspan_eq).trans
        (Submodule.quotientQuotientEquivQuotientSup (Ideal.span {x}) (Ideal.span {f})).symm).trans
        (Submodule.quotEquivOfEq _ _ hmap_eq)
    have hlen1 : Module.length A (A ⧸ Ideal.span {f, x}) =
        Module.length A (Q ⧸ maximalIdeal Q ^ d) := by
      rw [e₁.length_eq]
      rfl
    have hlen2 : Module.length A (Q ⧸ maximalIdeal Q ^ d) =
        Module.length Q (Q ⧸ maximalIdeal Q ^ d) := by
      let g : (Q ⧸ maximalIdeal Q ^ d) →ₛₗ[q] (Q ⧸ maximalIdeal Q ^ d) :=
        { toFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have _ : RingHomSurjective q := ⟨Ideal.Quotient.mk_surjective⟩
      exact LinearMap.length_eq_of_bijective g Function.bijective_id
    rw [hlen1, hlen2, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal Q d]
  let L : Submodule A Abar := Submodule.map (Ideal.span {f}).mkQ K
  let φ : Abar →ₗ[A] Abar := LinearMap.lsmul A Abar x
  have hφ_inj : Function.Injective φ := hx_reg
  let xL : Submodule A Abar := Submodule.map φ L
  let xAbar : Submodule A Abar := LinearMap.range φ
  have hxL_le_L : xL ≤ L := by
    rintro _ ⟨y, hy, rfl⟩
    exact L.smul_mem x hy
  have hxL_le_xAbar : xL ≤ xAbar := by
    rintro _ ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  have hfil1 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hxL_le_L
  have hfil2 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hxL_le_xAbar
  have hshift : Module.length A (↥xAbar ⧸ Submodule.comap xAbar.subtype xL) =
      Module.length A (Abar ⧸ L) :=
    TauCeti.length_quotient_comap_subtype_range_map hφ_inj L
  have hAbarL_eq : Module.length A (Abar ⧸ L) = Module.length A (A ⧸ K) := by
    have hle : Ideal.span {f} ≤ K := (Ideal.span_singleton_le_iff_mem K).mpr hfK
    exact (Submodule.quotientQuotientEquivQuotient (Ideal.span {f}) K hle).length_eq
  have hfin_AK : Module.length A (Abar ⧸ L) ≠ ⊤ := by
    rw [hAbarL_eq, Module.length_ne_top_iff]
    exact K.isFiniteLength_quotient_of_isMaximal_radical (hK ▸ maximalIdeal.isMaximal A)
  have hAbar_xAbar : Module.length A (Abar ⧸ xAbar) = (d : ℕ∞) := by
    have hxAbar_eq : xAbar = Submodule.map (Ideal.span {f}).mkQ (Ideal.span {x}) := by
      ext y
      induction y using Submodule.Quotient.induction_on with | _ a =>
        simp only [xAbar, φ, LinearMap.mem_range, LinearMap.lsmul_apply, Submodule.mem_map]
        constructor
        · rintro ⟨z, hz⟩
          induction z using Submodule.Quotient.induction_on with | _ b =>
            refine ⟨x * b, Ideal.mem_span_singleton'.mpr ⟨b, mul_comm b x⟩, hz⟩
        · rintro ⟨b, hb, hba⟩
          obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hb
          refine ⟨Submodule.Quotient.mk t, ?_⟩
          change Submodule.Quotient.mk (x * t) = Submodule.Quotient.mk a
          rw [mul_comm]
          exact hba
    have hspan_eq : Ideal.span {f} ⊔ Ideal.span {x} = Ideal.span {f, x} := by
      rw [Ideal.span_insert]
    rw [hxAbar_eq,
      (Submodule.quotientQuotientEquivQuotientSup (Ideal.span {f}) (Ideal.span {x})).length_eq,
      hspan_eq, hlen_fx]
  have hL_xL : Module.length A (↥L ⧸ Submodule.comap L.subtype xL) = (d : ℕ∞) := by
    have heq := hfil1.symm.trans hfil2
    rw [hshift, hAbar_xAbar] at heq
    have heq' : Module.length A (↥L ⧸ Submodule.comap L.subtype xL) + Module.length A (Abar ⧸ L) =
        (d : ℕ∞) + Module.length A (Abar ⧸ L) := by
      rw [heq, add_comm]
    exact WithTop.add_right_cancel hfin_AK heq'
  let P₁ : Submodule A ↥K := Submodule.comap K.subtype (maximalIdeal A * K)
  let P₂ : Submodule A ↥K := Submodule.comap K.subtype (Ideal.span {f} ⊔ maximalIdeal A * K)
  let P₃ : Submodule A ↥K := Submodule.comap K.subtype (Ideal.span {f} ⊔ Ideal.span {x} * K)
  have hP12 : P₁ ≤ P₂ := Submodule.comap_mono le_sup_right
  have hP32 : P₃ ≤ P₂ :=
    Submodule.comap_mono (sup_le_sup_left
      (Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hxm)) _)
  rw [TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hP12, ← hd]
  have hterm1 : Module.length A (↥P₂ ⧸ Submodule.comap P₂.subtype P₁) ≤ 1 := by
    let ψ : A →ₗ[A] (↥P₂ ⧸ Submodule.comap P₂.subtype P₁) :=
      { toFun := fun a ↦ Submodule.Quotient.mk
          ⟨⟨a * f, K.mul_mem_left a hfK⟩,
            Ideal.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩)⟩
        map_add' := fun a b ↦ by
          rw [← Submodule.Quotient.mk_add]
          congr 1; apply Subtype.ext; apply Subtype.ext; exact add_mul a b f
        map_smul' := fun r a ↦ by
          change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext; apply Subtype.ext; exact mul_assoc r a f }
    have hψ_surj : Function.Surjective ψ := by
      intro z
      induction z using Submodule.Quotient.induction_on with | _ y =>
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp y.2
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hu
        refine ⟨a, ?_⟩
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
        rw [Submodule.Quotient.eq]
        change a * f - y.1.1 ∈ maximalIdeal A * K
        change a * f + v = y.1.1 at huv
        have hsub : a * f - y.1.1 = -v := by linear_combination huv
        rw [hsub]
        exact (maximalIdeal A * K).neg_mem hv
    have hker : maximalIdeal A ≤ LinearMap.ker ψ := by
      intro a ha
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change a * f ∈ maximalIdeal A * K
      exact Ideal.mul_mem_mul ha hfK
    rw [← (LinearMap.quotKerEquivOfSurjective ψ hψ_surj).length_eq,
      ← Ideal.length_quotient_eq_one (maximalIdeal A)]
    exact TauCeti.length_quotient_anti hker
  have hterm2 : Module.length A (↥K ⧸ P₂) ≤ (d : ℕ∞) := by
    have hanti : Module.length A (↥K ⧸ P₂) ≤ Module.length A (↥K ⧸ P₃) :=
      TauCeti.length_quotient_anti hP32
    refine hanti.trans ?_
    let θ : ↥K →ₗ[A] (↥L ⧸ Submodule.comap L.subtype xL) :=
      (Submodule.comap L.subtype xL).mkQ.comp
        (LinearMap.codRestrict L ((Ideal.span {f}).mkQ.comp K.subtype) fun y ↦
          Submodule.mem_map_of_mem y.2)
    have hθ_surj : Function.Surjective θ :=
      (Submodule.mkQ_surjective _).comp (LinearMap.submoduleMap_surjective _ K)
    have hθ_ker : LinearMap.ker θ = P₃ := by
      ext ⟨y, hyK⟩
      simp only [θ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.codRestrict_apply, P₃]
      constructor
      · rintro ⟨z, hzL, hzy⟩
        obtain ⟨k, hkK, rfl⟩ := hzL
        have hdiff : y - x * k ∈ Ideal.span {f} := by
          have heq : (Ideal.span {f}).mkQ (y - x * k) = 0 := by
            rw [map_sub, sub_eq_zero]
            exact hzy.symm
          exact (Submodule.Quotient.mk_eq_zero _).mp heq
        have hy_eq : y = (y - x * k) + x * k := by ring
        rw [hy_eq]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hdiff)
          (Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hkK))
      · intro hy
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨k, hkK, rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
        refine ⟨(Ideal.span {f}).mkQ k, Submodule.mem_map_of_mem hkK, ?_⟩
        change φ ((Ideal.span {f}).mkQ k) = (Ideal.span {f}).mkQ (u + x * k)
        have hu0 : (Ideal.span {f}).mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
        rw [map_add, hu0, zero_add]
        exact (map_smul (Ideal.span {f}).mkQ x k).symm
    rw [← hθ_ker, (LinearMap.quotKerEquivOfSurjective θ hθ_surj).length_eq, hL_xL]
  calc Module.length A (↥P₂ ⧸ Submodule.comap P₂.subtype P₁) + Module.length A (↥K ⧸ P₂)
      ≤ 1 + (d : ℕ∞) := add_le_add hterm1 hterm2
    _ = (d : ℕ∞) + 1 := add_comm _ _

/-- Helper: `K / 𝔪 K` is finite-dimensional over `ResidueField R` for a Noetherian local ring. -/
private lemma moduleFinite_residueField_quotient_maximalIdeal_mul
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (K : Ideal R)
    (hkill : ∀ a ∈ maximalIdeal R, ∀ v : ↥K ⧸ Submodule.comap K.subtype (maximalIdeal R * K),
      a • v = 0) :
    let _ : Module (ResidueField R) (↥K ⧸ Submodule.comap K.subtype (maximalIdeal R * K)) :=
      moduleQuotientOfSmulEqZero hkill
    Module.Finite (ResidueField R) (↥K ⧸ Submodule.comap K.subtype (maximalIdeal R * K)) := by
  intro _
  have _ : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
  have _ : Module.Finite R (↥K ⧸ Submodule.comap K.subtype (maximalIdeal R * K)) :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  obtain ⟨s, hs⟩ :=
    Module.Finite.fg_top (R := R) (M := ↥K ⧸ Submodule.comap K.subtype (maximalIdeal R * K))
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  intro v _
  have hv : v ∈ Submodule.span R (s : Set _) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · intro x hx; exact Submodule.subset_span hx
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; exact Submodule.smul_mem _ (residue R a) hx

/-- **Zariski's generator bound in a 2-dimensional regular local ring**: for every `𝔪`-primary
ideal `K`, `ℓ_A(K / 𝔪 K) ≤ ord_𝔪(K) + 1`. -/
theorem length_quotient_maximalIdeal_mul_le_localOrder_add_one
    (hdim : ringKrullDim A = 2) {K : Ideal A} (hK : K.radical = maximalIdeal A) :
    Module.length A (↥K ⧸ Submodule.comap K.subtype (maximalIdeal A * K)) ≤ K.localOrder + 1 := by
  classical
  let P : Ideal A[X] := (maximalIdeal A).map Polynomial.C
  let A' := Localization.AtPrime P
  have hmemP (p : A[X]) :
      algebraMap A[X] A' p ∈ maximalIdeal A' ↔ ∀ n, p.coeff n ∈ maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A' P p).trans Ideal.mem_map_C_iff
  have _ : Module.Flat A A' := .trans A A[X] A'
  have hmap_max : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A' := by
    rw [IsScalarTower.algebraMap_eq A A[X] A', ← Ideal.map_map]
    exact Localization.AtPrime.map_eq_maximalIdeal
  have _ : IsLocalHom (algebraMap A A') :=
    ((IsLocalRing.local_hom_tfae (algebraMap A A')).out 1 3).mpr hmap_max.le
  have _ : IsRegularLocalRing A' :=
    TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq hmap_max
  have hdim' : ringKrullDim A' = 2 := by
    rw [TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq hmap_max, hdim]
  have _ : Infinite (ResidueField A') := by
    refine .of_injective (fun n : ℕ ↦ residue A' (algebraMap A[X] A' (Polynomial.X ^ n)))
      fun m n hmn ↦ ?_
    by_contra hne
    have hsub := sub_eq_zero.mpr hmn
    rw [← map_sub, residue_eq_zero_iff, ← map_sub, hmemP] at hsub
    simpa [coeff_X_pow, hne] using hsub m
  have hcomap_map : ∀ (J : Ideal A) (a : A),
      algebraMap A A' a ∈ J.map (algebraMap A A') → a ∈ J := by
    intro J a ha
    rw [IsScalarTower.algebraMap_eq A A[X] A', ← Ideal.map_map] at ha
    obtain ⟨⟨⟨p, hpJ⟩, s⟩, hps⟩ :=
      (IsLocalization.mem_map_algebraMap_iff P.primeCompl A').mp ha
    have hps' : algebraMap A[X] A' (Polynomial.C a * s.1) = algebraMap A[X] A' p := by
      simpa only [map_mul, RingHom.comp_apply, Polynomial.algebraMap_eq] using hps
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl A').mp hps'
    have hst_not : t.1 * s.1 ∉ P := P.primeCompl.mul_mem t.2 s.2
    have hcoeff_not : ∃ n : ℕ, (t.1 * s.1).coeff n ∉ maximalIdeal A := by
      by_contra hall
      push Not at hall
      exact hst_not (Ideal.mem_map_C_iff.mpr hall)
    obtain ⟨n, hn⟩ := hcoeff_not
    have hunit : IsUnit ((t.1 * s.1).coeff n) := notMem_maximalIdeal.mp hn
    have hmul_mem : t.1 * s.1 * Polynomial.C a ∈ J.map Polynomial.C := by
      have heq : t.1 * s.1 * Polynomial.C a = t.1 * p := by
        linear_combination -ht.symm
      rw [heq]
      exact Ideal.mul_mem_left _ t.1 hpJ
    have hcn : (t.1 * s.1).coeff n * a ∈ J := by
      have h1 := Ideal.mem_map_C_iff.mp hmul_mem n
      simpa [coeff_mul_C] using h1
    obtain ⟨u, hu⟩ := hunit
    have ha_eq : (u⁻¹ : Aˣ) * ((t.1 * s.1).coeff n * a) = a := by
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [← ha_eq]
    exact J.mul_mem_left _ hcn
  let K' : Ideal A' := K.map (algebraMap A A')
  have hK'_rad : K'.radical = maximalIdeal A' := by
    have hKm : K ≤ maximalIdeal A := hK ▸ Ideal.le_radical
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hK.symm.le
      (IsNoetherian.noetherian (maximalIdeal A))
    refine le_antisymm ?_ ?_
    · exact (maximalIdeal.isMaximal A').isPrime.radical_le_iff.mpr
        (hmap_max ▸ Ideal.map_mono hKm)
    · rw [← hmap_max]
      intro z hz
      refine ⟨N, ?_⟩
      have hpow : maximalIdeal A' ^ N ≤ K' := by
        rw [← hmap_max, ← Ideal.map_pow]
        exact Ideal.map_mono hN
      exact hpow (Ideal.pow_mem_pow (hmap_max ▸ hz) N)
  have hord_eq : K'.localOrder = K.localOrder := by
    apply ENat.eq_of_forall_natCast_le_iff
    intro n
    rw [Ideal.natCast_le_localOrder_iff, Ideal.natCast_le_localOrder_iff]
    constructor
    · intro h a ha
      have ha' : algebraMap A A' a ∈ (maximalIdeal A ^ n).map (algebraMap A A') := by
        rw [Ideal.map_pow, hmap_max]
        exact h (Ideal.mem_map_of_mem _ ha)
      exact hcomap_map (maximalIdeal A ^ n) a ha'
    · intro h
      rw [← hmap_max, ← Ideal.map_pow]
      exact Ideal.map_mono h
  let V := ↥K ⧸ Submodule.comap K.subtype (maximalIdeal A * K)
  let V' := ↥K' ⧸ Submodule.comap K'.subtype (maximalIdeal A' * K')
  have hkill : ∀ a ∈ maximalIdeal A, ∀ v : V, a • v = 0 := by
    intro a ha v
    induction v using Submodule.Quotient.induction_on with | _ m =>
      change Submodule.Quotient.mk (a • m) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.coe_smul, smul_eq_mul]
      exact Ideal.mul_mem_mul ha m.2
  have hkill' : ∀ a ∈ maximalIdeal A', ∀ v : V', a • v = 0 := by
    intro a ha v
    induction v using Submodule.Quotient.induction_on with | _ m =>
      change Submodule.Quotient.mk (a • m) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.coe_smul, smul_eq_mul]
      exact Ideal.mul_mem_mul ha m.2
  let _ : Module (ResidueField A) V := moduleQuotientOfSmulEqZero hkill
  let _ : Module (ResidueField A') V' := moduleQuotientOfSmulEqZero hkill'
  have hlenV : Module.length A V = Module.length (ResidueField A) V :=
    length_eq_length_quotient_of_smul_eq_zero hkill
  have hlenV' : Module.length A' V' = Module.length (ResidueField A') V' :=
    length_eq_length_quotient_of_smul_eq_zero hkill'
  have _ : Module.Finite (ResidueField A) V :=
    moduleFinite_residueField_quotient_maximalIdeal_mul K hkill
  have _ : Module.Finite (ResidueField A') V' :=
    moduleFinite_residueField_quotient_maximalIdeal_mul K' hkill'
  let bas := Module.finBasis (ResidueField A) V
  choose k hk using fun i ↦ Submodule.Quotient.mk_surjective _ (bas i)
  let b' : Fin (Module.finrank (ResidueField A) V) → V' := fun i ↦
    Submodule.Quotient.mk ⟨algebraMap A A' (k i).1, Ideal.mem_map_of_mem _ (k i).2⟩
  have hli' : LinearIndependent (ResidueField A') b' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose s hs using fun j ↦ residue_surjective (g j)
    have hsum : ∑ j, s j * algebraMap A A' (k j).1 ∈ maximalIdeal A' * K' := by
      have h0 : Submodule.Quotient.mk (p := Submodule.comap K'.subtype (maximalIdeal A' * K'))
          ⟨∑ j, s j * algebraMap A A' (k j).1,
            Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (k j).2)⟩ =
            0 := by
        have hvec : (⟨∑ j, s j * algebraMap A A' (k j).1,
              Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (k j).2)⟩ :
              K') =
            ∑ j, s j • ⟨algebraMap A A' (k j).1, Ideal.mem_map_of_mem _ (k j).2⟩ := by
          ext; simp [smul_eq_mul]
        change (Submodule.comap K'.subtype (maximalIdeal A' * K')).mkQ _ = 0
        rw [hvec, map_sum]
        convert hg using 2 with j
        rw [← hs j]; rfl
      have h1 := (Submodule.Quotient.mk_eq_zero
        (Submodule.comap K'.subtype (maximalIdeal A' * K'))).mp h0
      exact h1
    choose pd hsd using fun j ↦ IsLocalization.surj P.primeCompl (s j)
    let p : Fin (Module.finrank (ResidueField A) V) → A[X] := fun j ↦ (pd j).1
    let d : Fin (Module.finrank (ResidueField A) V) → P.primeCompl := fun j ↦ (pd j).2
    let D : P.primeCompl := ∏ j, d j
    let q : Fin (Module.finrank (ResidueField A) V) → A[X] := fun j ↦
      p j * (∏ l ∈ Finset.univ.erase j, (d l).1)
    have hq_eq : ∀ j, algebraMap A[X] A' (q j) = algebraMap A[X] A' D.1 * s j := fun j ↦ by
      have hD : D.1 = (d j).1 * ∏ l ∈ Finset.univ.erase j, (d l).1 := by
        dsimp only [D]
        rw [show (∏ l, d l : P.primeCompl).1 = ∏ l, (d l).1 from
          map_prod P.primeCompl.subtype _ _,
          ← Finset.mul_prod_erase Finset.univ (fun l ↦ (d l).1) (Finset.mem_univ j)]
      rw [hD, map_mul, map_mul, ← hsd j]
      ring
    have hsumD : algebraMap A[X] A' (∑ j, q j * Polynomial.C (k j).1) ∈
        ((maximalIdeal A * K).map Polynomial.C).map (algebraMap A[X] A') := by
      rw [Ideal.map_map]
      have hcomp_eq : (algebraMap A[X] A').comp Polynomial.C = algebraMap A A' :=
        (IsScalarTower.algebraMap_eq A A[X] A').symm
      rw [hcomp_eq, Ideal.map_mul, hmap_max]
      have heq : algebraMap A[X] A' (∑ j, q j * Polynomial.C (k j).1) =
          algebraMap A[X] A' D.1 * ∑ j, s j * algebraMap A A' (k j).1 := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, hq_eq j, mul_assoc]
        rfl
      rw [heq]
      exact Ideal.mul_mem_left _ _ hsum
    obtain ⟨⟨⟨w, hw⟩, t⟩, hwt⟩ :=
      (IsLocalization.mem_map_algebraMap_iff P.primeCompl A').mp hsumD
    have hwt' : algebraMap A[X] A' ((∑ j, q j * Polynomial.C (k j).1) * t.1) =
        algebraMap A[X] A' w := by
      simpa only [map_mul] using hwt
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists P.primeCompl A').mp hwt'
    have hut_sum : ∀ n : ℕ,
        ∑ j, (u.1 * t.1 * q j).coeff n * (k j).1 ∈ maximalIdeal A * K := fun n ↦ by
      have hmem : u.1 * t.1 * (∑ j, q j * Polynomial.C (k j).1) ∈
          (maximalIdeal A * K).map Polynomial.C := by
        have heq : u.1 * t.1 * (∑ j, q j * Polynomial.C (k j).1) = u.1 * w := by
          linear_combination -hu.symm
        rw [heq]
        exact Ideal.mul_mem_left _ _ hw
      have hcn := Ideal.mem_map_C_iff.mp hmem n
      have hsc : (u.1 * t.1 * ∑ j, q j * Polynomial.C (k j).1).coeff n =
          ∑ j, (u.1 * t.1 * (q j * Polynomial.C (k j).1)).coeff n := by
        rw [Finset.mul_sum]
        exact map_sum (Polynomial.lcoeff A n) _ _
      rw [hsc] at hcn
      convert hcn using 2 with j
      rw [show u.1 * t.1 * (q j * Polynomial.C (k j).1) =
        (u.1 * t.1 * q j) * Polynomial.C (k j).1 by ring, coeff_mul_C]
    have hq_mem : ∀ j, u.1 * t.1 * q j ∈ P := fun j ↦ by
      rw [Ideal.mem_map_C_iff]
      intro n
      have hlin : ∑ l, residue A ((u.1 * t.1 * q l).coeff n) • bas l = 0 := by
        have h0 : (Submodule.comap K.subtype (maximalIdeal A * K)).mkQ
            ⟨∑ l, (u.1 * t.1 * q l).coeff n * (k l).1,
              Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (k l).2⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero
            (Submodule.comap K.subtype (maximalIdeal A * K))).mpr (hut_sum n)
        have hvec : (⟨∑ l, (u.1 * t.1 * q l).coeff n * (k l).1,
              Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (k l).2⟩ : K) =
            ∑ l, (u.1 * t.1 * q l).coeff n • k l := by
          ext; simp [smul_eq_mul]
        rw [hvec, map_sum] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← hk l]; rfl
      have hcoeff0 := (Fintype.linearIndependent_iff.mp bas.linearIndependent) _ hlin j
      exact (residue_eq_zero_iff _).mp hcoeff0
    have hP_prime : P.IsPrime := inferInstance
    have hqi : q i ∈ P := (hP_prime.mem_or_mem (hq_mem i)).resolve_left
      (P.primeCompl.mul_mem u.2 t.2)
    have hsi : s i ∈ maximalIdeal A' := by
      have hD_unit : IsUnit (algebraMap A[X] A' D.1) := IsLocalization.map_units A' D
      have hDs : algebraMap A[X] A' D.1 * s i ∈ maximalIdeal A' := by
        rw [← hq_eq i]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A' P (q i)).mpr hqi
      exact ((maximalIdeal.isMaximal A').isPrime.mem_or_mem hDs).resolve_left
        (notMem_maximalIdeal.mpr hD_unit)
    rw [← hs i]
    exact (residue_eq_zero_iff (s i)).mpr hsi
  have hcard : Module.finrank (ResidueField A) V ≤ Module.finrank (ResidueField A') V' := by
    simpa using hli'.fintype_card_le_finrank
  have hle_len : Module.length A V ≤ Module.length A' V' := by
    rw [hlenV, hlenV', Module.length_eq_finrank, Module.length_eq_finrank]
    exact_mod_cast hcard
  calc Module.length A V
      ≤ Module.length A' V' := hle_len
    _ ≤ K'.localOrder + 1 :=
        length_quotient_maximalIdeal_mul_le_of_infinite_residueField hdim' hK'_rad
    _ = K.localOrder + 1 := by rw [hord_eq]

/-- Helper: for nested ideals `K₁ ≤ N ≤ M`, `ℓ(M / K₁) = ℓ(N / K₁) + ℓ(M / N)`. -/
private lemma length_subquotient_add {R : Type*} [CommRing R] {K₁ N M : Ideal R}
    (hKN : K₁ ≤ N) (hNM : N ≤ M) :
    Module.length R (↥M ⧸ Submodule.comap M.subtype K₁) =
      Module.length R (↥N ⧸ Submodule.comap N.subtype K₁) +
      Module.length R (↥M ⧸ Submodule.comap M.subtype N) := by
  have h1 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
    (Submodule.comap_mono (f := M.subtype) hKN)
  let e : ↥N ≃ₗ[R] ↥(Submodule.comap M.subtype N) :=
    { toFun := fun z ↦ ⟨⟨z.1, hNM z.2⟩, z.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heq : Module.length R
        (↥(Submodule.comap M.subtype N) ⧸
          Submodule.comap (Submodule.comap M.subtype N).subtype (Submodule.comap M.subtype K₁)) =
      Module.length R (↥N ⧸ Submodule.comap N.subtype K₁) :=
    (Submodule.Quotient.equiv _ _ e (by
      ext ⟨x, hx⟩
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by cases hyx; exact hy,
        fun h ↦ ⟨⟨x.1, hx⟩, h, rfl⟩⟩)).length_eq.symm
  rw [h1, heq]

/-- **Telescoping Zariski bound**: for an `𝔪`-primary ideal `I'` of order `m ≥ 1` in a 2D regular
local ring `(A, 𝔪)`, `ℓ_A(𝔪^(m+k) / I' 𝔪^k) ≤ ℓ_A(𝔪^m / I') < ℓ_A(A / I')` for every `k : ℕ`. -/
theorem length_maximalIdeal_pow_quotient_mul_le (hdim : ringKrullDim A = 2)
    {I' : Ideal A} (hI' : I'.radical = maximalIdeal A) :
    let m := I'.localOrder.toNat
    (∀ k : ℕ,
      Module.length A
        (↥(maximalIdeal A ^ (m + k)) ⧸
          Submodule.comap (maximalIdeal A ^ (m + k)).subtype (I' * maximalIdeal A ^ k)) ≤
      Module.length A
        (↥(maximalIdeal A ^ m) ⧸ Submodule.comap (maximalIdeal A ^ m).subtype I')) ∧
    Module.length A (↥(maximalIdeal A ^ m) ⧸ Submodule.comap (maximalIdeal A ^ m).subtype I') <
      Module.length A (A ⧸ I') := by
  intro m
  have hI'0 : I' ≠ ⊥ := ne_bot_of_radical_eq_maximalIdeal hdim hI'
  have hfin_ord : I'.localOrder ≠ ⊤ := mt (Ideal.localOrder_eq_top_iff_eq_bot I').mp hI'0
  have hm_eq : (m : ℕ∞) = I'.localOrder := ENat.natCast_toNat hfin_ord
  have hI'le : I' ≤ maximalIdeal A ^ m := (Ideal.natCast_le_localOrder_iff I' m).mp hm_eq.le
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero] at hm_eq
    have htop : I' = ⊤ := (Ideal.localOrder_eq_zero_iff I').mp hm_eq.symm
    rw [htop, Ideal.radical_top] at hI'
    exact (maximalIdeal.isMaximal A).ne_top hI'.symm
  have hstep : ∀ k : ℕ,
      Module.length A
        (↥(maximalIdeal A ^ (m + (k + 1))) ⧸
          Submodule.comap (maximalIdeal A ^ (m + (k + 1))).subtype
            (I' * maximalIdeal A ^ (k + 1))) ≤
      Module.length A
        (↥(maximalIdeal A ^ (m + k)) ⧸
          Submodule.comap (maximalIdeal A ^ (m + k)).subtype (I' * maximalIdeal A ^ k)) := by
    intro k
    let M₀ := maximalIdeal A ^ (m + k)
    let M₁ := maximalIdeal A ^ (m + (k + 1))
    let K₀ := I' * maximalIdeal A ^ k
    let K₁ := I' * maximalIdeal A ^ (k + 1)
    have hK₀_rad : K₀.radical = maximalIdeal A := by
      dsimp only [K₀]
      rw [Ideal.radical_mul, hI']
      rcases eq_or_ne k 0 with rfl | hk
      · rw [pow_zero, Ideal.one_eq_top, Ideal.radical_top, inf_top_eq]
      · rw [Ideal.radical_pow _ hk, (maximalIdeal.isMaximal A).isPrime.radical, inf_idem]
    have hK₀_ord : K₀.localOrder = (m + k : ℕ) := by
      dsimp only [K₀]
      rw [localOrder_mul_maximalIdeal_pow hdim hI'0 k, ← hm_eq, Nat.cast_add]
    have hK₁_eq : K₁ = maximalIdeal A * K₀ := by
      dsimp only [K₁, K₀]; rw [pow_succ', mul_left_comm]
    have hK₁_le_K₀ : K₁ ≤ K₀ := by rw [hK₁_eq]; exact Ideal.mul_le_right
    have hK₀_le_M₀ : K₀ ≤ M₀ := by
      dsimp only [K₀, M₀]; rw [pow_add]; exact Ideal.mul_mono_left hI'le
    have hK₁_le_M₁ : K₁ ≤ M₁ := by
      have hM₁_eq : M₁ = maximalIdeal A ^ m * maximalIdeal A ^ (k + 1) :=
        pow_add (maximalIdeal A) m (k + 1)
      rw [hM₁_eq]
      exact Ideal.mul_mono_left hI'le
    have hM₁_le_M₀ : M₁ ≤ M₀ := Ideal.pow_le_pow_right (by omega)
    have hfilA := length_subquotient_add hK₁_le_K₀ hK₀_le_M₀
    have hfilB := length_subquotient_add hK₁_le_M₁ hM₁_le_M₀
    have hM : Module.length A (↥M₀ ⧸ Submodule.comap M₀.subtype M₁) = ((m + k + 1 : ℕ) : ℕ∞) := by
      have hidx : m + (k + 1) = (m + k) + 1 := by omega
      have hM₁_eq : M₁ = maximalIdeal A ^ ((m + k) + 1) := by dsimp only [M₁]; rw [hidx]
      rw [hM₁_eq]
      exact length_maximalIdeal_pow_quotient_succ hdim (m + k)
    have hbound : Module.length A (↥K₀ ⧸ Submodule.comap K₀.subtype K₁) ≤
        Module.length A (↥M₀ ⧸ Submodule.comap M₀.subtype M₁) := by
      have hzar := length_quotient_maximalIdeal_mul_le_localOrder_add_one hdim hK₀_rad
      rw [← hK₁_eq, hK₀_ord] at hzar
      rw [hM]
      simpa [Nat.cast_add, Nat.cast_one] using hzar
    have hfin_M : Module.length A (↥M₀ ⧸ Submodule.comap M₀.subtype M₁) ≠ ⊤ := by
      rw [hM]; exact ENat.natCast_ne_top _
    have hineq :
        Module.length A (↥M₁ ⧸ Submodule.comap M₁.subtype K₁) +
          Module.length A (↥M₀ ⧸ Submodule.comap M₀.subtype M₁) ≤
        Module.length A (↥M₀ ⧸ Submodule.comap M₀.subtype K₀) +
          Module.length A (↥M₀ ⧸ Submodule.comap M₀.subtype M₁) := by
      rw [← hfilB, hfilA, add_comm]
      exact add_le_add_right hbound _
    exact (ENat.add_le_add_iff_right hfin_M).mp hineq
  refine ⟨fun k ↦ ?_, ?_⟩
  · induction k with
    | zero =>
      rw [show I' * maximalIdeal A ^ 0 = I' by rw [pow_zero, mul_one]]
      exact le_rfl
    | succ k ih => exact (hstep k).trans ih
  · have hadd := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hI'le
    have hfin_I' : Module.length A (A ⧸ I') ≠ ⊤ :=
      Module.length_ne_top_iff.mpr
        (I'.isFiniteLength_quotient_of_isMaximal_radical (hI' ▸ maximalIdeal.isMaximal A))
    have hfin_sub : Module.length A
        (↥(maximalIdeal A ^ m) ⧸ Submodule.comap (maximalIdeal A ^ m).subtype I') ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at hadd
      exact hfin_I' hadd
    have hfin_quot : Module.length A (A ⧸ maximalIdeal A ^ m) ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at hadd
      exact hfin_I' hadd
    have hpos : 0 < Module.length A (A ⧸ maximalIdeal A ^ m) :=
      length_quotient_maximalIdeal_pow_pos hm_pos
    rw [hadd]
    lift Module.length A
        (↥(maximalIdeal A ^ m) ⧸ Submodule.comap (maximalIdeal A ^ m).subtype I') to ℕ
      using hfin_sub with a
    lift Module.length A (A ⧸ maximalIdeal A ^ m) to ℕ using hfin_quot with b
    exact_mod_cast Nat.lt_add_of_pos_right (Nat.cast_pos.mp hpos)

end ZariskiGeneratorBound

end

end AlgebraicGeometry
