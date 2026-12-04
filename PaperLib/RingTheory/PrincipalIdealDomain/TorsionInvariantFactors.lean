module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.Module.PID
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Invariant-Factor Decomposition and Divisibility over Principal Ideal Domains

This module develops invariant-factor chains for finitely generated torsion modules over an
arbitrary principal ideal domain `R`, establishes existence and uniqueness (up to associates and
exact equality of generated ideals) of invariant-factor decompositions, and proves Jacobson's
invariant-factor divisibility theorem for homomorphic images of torsion modules over a PID
(Jacobson, *Basic Algebra I*, Exercise 3.9.4), together with concrete `ℤ`-module examples and
non-surjectivity obstructions.

## Main declarations

- `PaperLib.Module.IsPIDInvariantFactorChain` and API (`isPIDInvariantFactorChain_def`,
  `isPIDInvariantFactorChain_iff`, `isPIDInvariantFactorChain_nil`,
  `isPIDInvariantFactorChain_singleton_iff`, `isPIDInvariantFactorChain_cons_cons_iff`,
  `ne_zero`, `not_isUnit`, `dvd_of_le`, `head_dvd`, `dvd_getLast`, `span_antitone`):
  divisibility chains of nonzero non-unit elements over a commutative ring.
- `PaperLib.Module.isTorsion_of_surjective`, `PaperLib.Module.isTorsion_of_equiv_pi_quotient`:
  closure of torsion modules under surjections and torsion property of finite products of cyclic
  quotients.
- `PaperLib.Module.invariantFactors_length_le_of_surjective_pid`,
  `PaperLib.Module.invariantFactors_dvd_of_surjective_pid`,
  `PaperLib.Module.invariantFactors_ideal_le_of_surjective_pid`: length monotonicity and
  tail-aligned invariant-factor divisibility (and ideal containment) under surjective `R`-linear
  maps.
- `PaperLib.Module.invariantFactors_associated_of_linearEquiv_pid`,
  `PaperLib.Module.invariantFactors_span_eq_of_linearEquiv_pid`: uniqueness of PID invariant
  factors up to associates and exact equality of invariant-factor ideal lists under `R`-linear
  isomorphism.
- `PaperLib.Module.exists_invariantFactors_of_isTorsion_pid`,
  `PaperLib.Module.exists_invariantFactors_dvd_of_surjective_pid`: existence of invariant-factor
  decompositions for finitely generated torsion modules over a PID and combined existence-plus-
  divisibility for arbitrary homomorphic images.
- `PaperLib.Module.isPIDInvariantFactorChain_int_two_six`,
  `PaperLib.Module.not_isPIDInvariantFactorChain_int_four_six`,
  `PaperLib.Module.not_isPIDInvariantFactorChain_int_one_two`,
  `PaperLib.Module.not_isPIDInvariantFactorChain_int_zero`,
  `PaperLib.Module.exists_surjective_int_two_six_to_three`,
  `PaperLib.Module.not_exists_surjective_int_six_to_two_two`,
  `PaperLib.Module.not_exists_surjective_int_two_six_to_four`: concrete `ℤ`-module examples and
  non-surjectivity obstructions.
-/

public section

namespace PaperLib

namespace Module

/-! ### Invariant-factor chains over a commutative ring -/

section InvariantFactorChain

variable {R : Type*} [CommRing R]

/-- A list `d = [d₀, ..., d_{s-1}]` in a commutative ring `R` is a PID invariant-factor chain if
every entry is nonzero and non-unit, and consecutive entries satisfy `dᵢ ∣ dᵢ₊₁` (equivalently
`(d₀) ⊇ (d₁) ⊇ ⋯ ⊇ (d_{s-1})`). -/
def IsPIDInvariantFactorChain (d : List R) : Prop :=
  (∀ x ∈ d, x ≠ 0 ∧ ¬ IsUnit x) ∧ d.IsChain (· ∣ ·)

/-- Definitional expansion of `PaperLib.Module.IsPIDInvariantFactorChain`. -/
theorem isPIDInvariantFactorChain_def (d : List R) :
    IsPIDInvariantFactorChain d =
      ((∀ x ∈ d, x ≠ 0 ∧ ¬ IsUnit x) ∧ d.IsChain (· ∣ ·)) := by
  rfl

/-- Characterization of `PaperLib.Module.IsPIDInvariantFactorChain` by nonzero non-unit entries and
divisibility chaining. -/
theorem isPIDInvariantFactorChain_iff {d : List R} :
    IsPIDInvariantFactorChain d ↔
      (∀ x ∈ d, x ≠ 0 ∧ ¬ IsUnit x) ∧ d.IsChain (· ∣ ·) := Iff.rfl

/-- The empty list is vacuously a PID invariant-factor chain. -/
@[simp]
theorem isPIDInvariantFactorChain_nil : IsPIDInvariantFactorChain ([] : List R) :=
  ⟨by simp, .nil⟩

/-- A singleton list `[a]` is a PID invariant-factor chain iff `a ≠ 0` and `¬ IsUnit a`. -/
@[simp]
theorem isPIDInvariantFactorChain_singleton_iff {a : R} :
    IsPIDInvariantFactorChain [a] ↔ a ≠ 0 ∧ ¬ IsUnit a := by
  simp [isPIDInvariantFactorChain_iff]

/-- Recursive characterization of a PID invariant-factor chain of length at least `2`. -/
theorem isPIDInvariantFactorChain_cons_cons_iff {a b : R} {l : List R} :
    IsPIDInvariantFactorChain (a :: b :: l) ↔
      a ≠ 0 ∧ ¬ IsUnit a ∧ a ∣ b ∧ IsPIDInvariantFactorChain (b :: l) := by
  simp only [isPIDInvariantFactorChain_iff, List.mem_cons, forall_eq_or_imp,
    List.isChain_cons_cons]
  tauto

/-- Every entry of a PID invariant-factor chain is nonzero. -/
theorem IsPIDInvariantFactorChain.ne_zero {d : List R} (hd : IsPIDInvariantFactorChain d)
    {x : R} (hx : x ∈ d) : x ≠ 0 := (hd.1 x hx).1

/-- Every entry of a PID invariant-factor chain is a non-unit. -/
theorem IsPIDInvariantFactorChain.not_isUnit {d : List R} (hd : IsPIDInvariantFactorChain d)
    {x : R} (hx : x ∈ d) : ¬ IsUnit x := (hd.1 x hx).2

/-- In a PID invariant-factor chain `d`, `i ≤ j` implies `d[i] ∣ d[j]`. -/
theorem IsPIDInvariantFactorChain.dvd_of_le {d : List R} (hd : IsPIDInvariantFactorChain d)
    {i j : Fin d.length} (hij : i ≤ j) : d[i] ∣ d[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact dvd_rfl
  · have : IsTrans R (· ∣ ·) := ⟨fun _ _ _ ↦ dvd_trans⟩
    exact List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hd.2) i.1 j.1 i.2 j.2 hlt

/-- The first entry of a nonempty PID invariant-factor chain divides every entry. -/
theorem IsPIDInvariantFactorChain.head_dvd {d : List R} (hd : IsPIDInvariantFactorChain d)
    (hne : d ≠ []) {x : R} (hx : x ∈ d) : d.head hne ∣ x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.head_eq_getElem hne]
  exact hd.dvd_of_le (i := ⟨0, List.length_pos_iff.mpr hne⟩) (j := ⟨i, hi⟩)
    (Fin.mk_le_mk.mpr (Nat.zero_le i))

/-- Every entry of a nonempty PID invariant-factor chain divides its last entry. -/
theorem IsPIDInvariantFactorChain.dvd_getLast {d : List R} (hd : IsPIDInvariantFactorChain d)
    (hne : d ≠ []) {x : R} (hx : x ∈ d) : x ∣ d.getLast hne := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getLast_eq_getElem hne]
  exact hd.dvd_of_le (i := ⟨i, hi⟩)
    (j := ⟨d.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one⟩)
    (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))

/-- In a PID invariant-factor chain `d`, the principal ideals `(d[i])` form a descending chain:
`i ≤ j` implies `Ideal.span {d[j]} ≤ Ideal.span {d[i]}`. -/
theorem IsPIDInvariantFactorChain.span_antitone {d : List R} (hd : IsPIDInvariantFactorChain d)
    {i j : Fin d.length} (hij : i ≤ j) :
    Ideal.span ({d[j]} : Set R) ≤ Ideal.span ({d[i]} : Set R) :=
  Ideal.span_singleton_le_span_singleton.mpr (hd.dvd_of_le hij)

end InvariantFactorChain

/-! ### Torsion preservation under surjections -/

section Torsion

/-- Any homomorphic image of a torsion module over a semiring `R` is a torsion `R`-module. -/
theorem isTorsion_of_surjective {R M M' : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    (f : M →ₗ[R] M') (hf : Function.Surjective f) (hM : _root_.Module.IsTorsion R M) :
    _root_.Module.IsTorsion R M' := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨a, ha⟩ := @hM x
  exact ⟨a, by rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, ha, map_zero]⟩

/-- A module over an integral domain `R` isomorphic to a finite product of cyclic quotients
`R ⧸ (d[i])` with nonzero entries `d[i]` is a torsion `R`-module. -/
theorem isTorsion_of_equiv_pi_quotient {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] {d : List R} (hd : ∀ x ∈ d, x ≠ 0)
    (e : M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R)) :
    _root_.Module.IsTorsion R M := by
  have hprod_ne : d.prod ≠ 0 := List.prod_ne_zero (fun h0 ↦ hd 0 h0 rfl)
  intro x
  refine ⟨⟨d.prod, mem_nonZeroDivisors_of_ne_zero hprod_ne⟩, e.injective ?_⟩
  rw [Submonoid.smul_def, map_smul, map_zero]
  ext i
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e x i)
  rw [Pi.smul_apply, Pi.zero_apply, ← hr]
  change Ideal.Quotient.mk (Ideal.span ({d[i]} : Set R)) (d.prod * r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (List.dvd_prod (List.getElem_mem i.2)) r

end Torsion

/-! ### Prime-power layers and invariant-factor divisibility over a PID -/

section Divisibility

private def powMul {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] (p : R) (n : ℕ) :
    Submodule R X :=
  LinearMap.range (LinearMap.lsmul R X (p ^ n))

private lemma mem_powMul {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    {p : R} {n : ℕ} {x : X} : x ∈ powMul (R := R) p n ↔ ∃ y : X, p ^ n • y = x := Iff.rfl

private abbrev powLayer (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X]
    (p : R) (n : ℕ) : Type _ :=
  powMul (R := R) (X := X) p n ⧸
    (powMul (R := R) (X := X) p (n + 1)).submoduleOf (powMul (R := R) (X := X) p n)

private lemma isTorsionBy_powLayer (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X]
    (p : R) (n : ℕ) : _root_.Module.IsTorsionBy R (powLayer R X p n) p := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y, hy⟩ := mem_powMul.mp hx
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨y, by change p ^ (n + 1) • y = p • x; rw [← hy, smul_smul, ← pow_succ']⟩

private def powLayerMap {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (p : R) (n : ℕ) (f : M →ₗ[R] M') :
    powLayer R M p n →ₗ[R] powLayer R M' p n :=
  Submodule.mapQ _ _
    (f.restrict fun x hx ↦ by
      obtain ⟨y, rfl⟩ := mem_powMul.mp hx
      exact mem_powMul.mpr ⟨f y, (map_smul f (p ^ n) y).symm⟩)
    (by
      rintro ⟨x, hx⟩ hx'
      obtain ⟨y, hy⟩ := mem_powMul.mp (Submodule.mem_comap.mp hx')
      exact Submodule.mem_comap.mpr (Submodule.mem_comap.mpr
        (mem_powMul.mpr ⟨f y, by simp [← map_smul, hy]⟩)))

private lemma powLayerMap_surjective {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (p : R) (n : ℕ) {f : M →ₗ[R] M'}
    (hf : Function.Surjective f) : Function.Surjective (powLayerMap (R := R) p n f) := by
  intro q
  obtain ⟨⟨x', hx'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y', rfl⟩ := mem_powMul.mp hx'
  obtain ⟨y, rfl⟩ := hf y'
  refine ⟨Submodule.Quotient.mk ⟨p ^ n • y, mem_powMul.mpr ⟨y, rfl⟩⟩, ?_⟩
  simp only [powLayerMap, Submodule.mapQ_apply]
  congr 1; ext; exact map_smul f (p ^ n) y

private def powLayerEquiv {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (p : R) (n : ℕ) (e : M ≃ₗ[R] M') :
    powLayer R M p n ≃ₗ[R] powLayer R M' p n :=
  LinearEquiv.ofLinearMap (powLayerMap p n e.toLinearMap) (powLayerMap p n e.symm.toLinearMap)
    (LinearMap.ext fun x ↦ by
      obtain ⟨⟨m, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, powLayerMap, Submodule.mapQ_apply]
      congr 1; ext; exact e.apply_symm_apply m)
    (LinearMap.ext fun x ↦ by
      obtain ⟨⟨m, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, powLayerMap, Submodule.mapQ_apply]
      congr 1; ext; exact e.symm_apply_apply m)

private noncomputable def powLayerPiEquiv {R ι : Type*} [CommRing R] (X : ι → Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)] (p : R) (n : ℕ) :
    powLayer R (∀ i, X i) p n ≃ₗ[R] ∀ i, powLayer R (X i) p n := by
  let φ : powMul (R := R) (X := ∀ i, X i) p n →ₗ[R] ∀ i, powLayer R (X i) p n :=
    { toFun := fun x i ↦ Submodule.Quotient.mk ⟨x.1 i, by
        obtain ⟨y, hy⟩ := mem_powMul.mp x.2; exact mem_powMul.mpr ⟨y i, congr_fun hy i⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective φ := fun g ↦ by
    have hlift : ∀ i, ∃ y : X i, Submodule.Quotient.mk
        (p := (powMul (R := R) (X := X i) p (n + 1)).submoduleOf _)
        ⟨p ^ n • y, mem_powMul.mpr ⟨y, rfl⟩⟩ = g i := fun i ↦ by
      obtain ⟨⟨xi, hxi⟩, hg⟩ := Submodule.Quotient.mk_surjective _ (g i)
      obtain ⟨yi, rfl⟩ := mem_powMul.mp hxi
      exact ⟨yi, hg⟩
    choose y hy using hlift
    exact ⟨⟨p ^ n • y, mem_powMul.mpr ⟨y, rfl⟩⟩, funext hy⟩
  have hker : (powMul (R := R) (X := ∀ i, X i) p (n + 1)).submoduleOf
      (powMul (R := R) (X := ∀ i, X i) p n) = LinearMap.ker φ := by
    ext ⟨x, hx⟩
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_ker, funext_iff, Pi.zero_apply]
    constructor
    · intro h1 i
      obtain ⟨z, hz⟩ := mem_powMul.mp h1
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.mem_comap.mpr (mem_powMul.mpr ⟨z i, congr_fun hz i⟩))
    · intro h2
      have hc : ∀ i, ∃ z : X i, p ^ (n + 1) • z = x i := fun i ↦
        mem_powMul.mp (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp (h2 i)))
      choose z hz using hc
      exact mem_powMul.mpr ⟨z, funext hz⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

private def liftQuotientLinearMap {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {p : R}
    (hA : _root_.Module.IsTorsionBy R A p) (hB : _root_.Module.IsTorsionBy R B p) (g : A →ₗ[R] B) :
    let _ := hA.module; let _ := hB.module
    A →ₗ[R ⧸ Ideal.span ({p} : Set R)] B :=
  let _ := hA.module; let _ := hB.module
  { toFun := g, map_add' := g.map_add
    map_smul' := fun r x ↦ Quotient.inductionOn' r fun a ↦ by
      change g (Ideal.Quotient.mk (Ideal.span ({p} : Set R)) a • x) =
        Ideal.Quotient.mk (Ideal.span ({p} : Set R)) a • g x
      rw [hA.mk_smul, hB.mk_smul, map_smul] }

private def liftQuotientPiLinearEquiv {R A ι : Type*} [CommRing R] {B : ι → Type*}
    [AddCommGroup A] [Module R A] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] {p : R}
    (hA : _root_.Module.IsTorsionBy R A p) (hB : ∀ i, _root_.Module.IsTorsionBy R (B i) p)
    (e : A ≃ₗ[R] ∀ i, B i) :
    let _ := hA.module
    let _ : ∀ i, Module (R ⧸ Ideal.span ({p} : Set R)) (B i) := fun i ↦ (hB i).module
    A ≃ₗ[R ⧸ Ideal.span ({p} : Set R)] ∀ i, B i :=
  let _ := hA.module
  let _ : ∀ i, Module (R ⧸ Ideal.span ({p} : Set R)) (B i) := fun i ↦ (hB i).module
  { e.toAddEquiv with
    map_smul' := fun r x ↦ Quotient.inductionOn' r fun a ↦ by
      ext i
      change e (Ideal.Quotient.mk (Ideal.span ({p} : Set R)) a • x) i =
        Ideal.Quotient.mk (Ideal.span ({p} : Set R)) a • (e x i)
      rw [hA.mk_smul, (hB i).mk_smul, map_smul, Pi.smul_apply] }

private def liftQuotientSelfLinearEquiv {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    {p : R} (hB : _root_.Module.IsTorsionBy R B p) (e : (R ⧸ Ideal.span ({p} : Set R)) ≃ₗ[R] B) :
    let _ := hB.module
    (R ⧸ Ideal.span ({p} : Set R)) ≃ₗ[R ⧸ Ideal.span ({p} : Set R)] B :=
  let _ := hB.module
  { e.toAddEquiv with
    map_smul' := fun r x ↦ Quotient.inductionOn' r fun a ↦ Quotient.inductionOn' x fun b ↦ by
      change e (Ideal.Quotient.mk (Ideal.span ({p} : Set R)) (a * b)) =
        Ideal.Quotient.mk (Ideal.span ({p} : Set R)) a •
          e (Ideal.Quotient.mk (Ideal.span ({p} : Set R)) b)
      rw [hB.mk_smul, ← map_smul]; rfl }

section PIDDivisibility

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

private noncomputable def powLayerQuotientEquivOfDvd {p c : R} (hp : Irreducible p) (n : ℕ)
    (hdvd : p ^ (n + 1) ∣ c) :
    (R ⧸ Ideal.span ({p} : Set R)) ≃ₗ[R] powLayer R (R ⧸ Ideal.span ({c} : Set R)) p n := by
  let C := R ⧸ Ideal.span ({c} : Set R)
  let ψ : R →ₗ[R] powLayer R C p n :=
    { toFun := fun r ↦ Submodule.Quotient.mk
        ⟨p ^ n • Ideal.Quotient.mk (Ideal.span ({c} : Set R)) r,
          mem_powMul.mpr ⟨Ideal.Quotient.mk _ r, rfl⟩⟩
      map_add' := fun r s ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1; ext
        change p ^ n • (Ideal.Quotient.mk (Ideal.span ({c} : Set R)) (r + s)) =
          p ^ n • Ideal.Quotient.mk _ r + p ^ n • Ideal.Quotient.mk _ s
        rw [map_add, smul_add]
      map_smul' := fun a r ↦ by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; ext
        change p ^ n • (a • Ideal.Quotient.mk (Ideal.span ({c} : Set R)) r) =
          a • (p ^ n • Ideal.Quotient.mk (Ideal.span ({c} : Set R)) r)
        exact smul_comm _ _ _ }
  have hsurj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, rfl⟩ := mem_powMul.mp hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨r, rfl⟩
  have hker : Ideal.span ({p} : Set R) = LinearMap.ker ψ := by
    ext r
    simp only [Ideal.mem_span_singleton, LinearMap.mem_ker]
    change p ∣ r ↔ Submodule.Quotient.mk _ = (0 : powLayer R C p n)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.coe_subtype, mem_powMul]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨Ideal.Quotient.mk _ s, ?_⟩
      change Ideal.Quotient.mk _ (p ^ (n + 1) * s) = Ideal.Quotient.mk _ (p ^ n * (p * s))
      rw [pow_succ, mul_assoc]
    · rintro ⟨y, hy⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hsub : Ideal.Quotient.mk (Ideal.span ({c} : Set R)) (p ^ n * (r - p * s)) = 0 := by
        rw [mul_sub, map_sub, sub_eq_zero]
        have hy' : Ideal.Quotient.mk (Ideal.span ({c} : Set R)) (p ^ (n + 1) * s) =
            Ideal.Quotient.mk (Ideal.span ({c} : Set R)) (p ^ n * r) := hy
        rw [pow_succ, mul_assoc] at hy'; exact hy'.symm
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub
      have hp1 : p ^ (n + 1) ∣ p ^ n * (r - p * s) := hdvd.trans hsub
      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n hp.ne_zero)] at hp1
      exact (dvd_sub_left (dvd_mul_right p s)).mp hp1
  exact (Submodule.quotEquivOfEq _ _ hker).trans (ψ.quotKerEquivOfSurjective hsurj)

private lemma subsingleton_powLayer_quotient_of_not_dvd {p c : R} (hp : Irreducible p) (n : ℕ)
    (hndvd : ¬ p ^ (n + 1) ∣ c) :
    Subsingleton (powLayer R (R ⧸ Ideal.span ({c} : Set R)) p n) := by
  let I : Ideal R := Ideal.span ({p ^ (n + 1), c} : Set R)
  let g : R := Submodule.IsPrincipal.generator I
  have hg : I = Ideal.span ({g} : Set R) := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hgp : g ∣ p ^ (n + 1) := by
    rw [← Ideal.mem_span_singleton, ← hg]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hgc : g ∣ c := by
    rw [← Ideal.mem_span_singleton, ← hg]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨r, hr_le, hassoc⟩ :=
    (dvd_prime_pow (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) (n + 1)).mp hgp
  have hr_ne : r ≠ n + 1 := by rintro rfl; exact hndvd (hassoc.symm.dvd.trans hgc)
  have hmem : p ^ n ∈ I := by
    rw [hg, Ideal.mem_span_singleton]
    exact hassoc.dvd.trans (pow_dvd_pow p (Nat.le_of_lt_succ (lt_of_le_of_ne hr_le hr_ne)))
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
  have hzero : ∀ q : powLayer R (R ⧸ Ideal.span ({c} : Set R)) p n, q = 0 := fun q ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, rfl⟩ := mem_powMul.mp hx
    rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.coe_subtype, mem_powMul]
    have hcy : c • y = 0 := by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span ({c} : Set R)) (c * s) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right c s
    refine ⟨a • y, ?_⟩
    calc
      p ^ (n + 1) • (a • y) = (a * p ^ (n + 1)) • y := by rw [smul_smul, mul_comm]
      _ = (a * p ^ (n + 1) + b * c) • y := by
            rw [add_smul, mul_smul b c y, hcy, smul_zero, add_zero]
      _ = p ^ n • y := by rw [hab]
  exact ⟨fun q₁ q₂ ↦ by rw [hzero q₁, hzero q₂]⟩

private lemma finite_and_finrank_powLayer_quotient {p : R} (hp : Irreducible p) (c : R) (n : ℕ)
    [Decidable (p ^ (n + 1) ∣ c)] :
    let _ := PrincipalIdealRing.isMaximal_of_irreducible hp
    let _ := Ideal.Quotient.field (Ideal.span ({p} : Set R))
    let _ := (isTorsionBy_powLayer R (R ⧸ Ideal.span ({c} : Set R)) p n).module
    _root_.Module.Finite (R ⧸ Ideal.span ({p} : Set R))
      (powLayer R (R ⧸ Ideal.span ({c} : Set R)) p n) ∧
    _root_.Module.finrank (R ⧸ Ideal.span ({p} : Set R))
      (powLayer R (R ⧸ Ideal.span ({c} : Set R)) p n) =
        if p ^ (n + 1) ∣ c then 1 else 0 := by
  have _ := PrincipalIdealRing.isMaximal_of_irreducible hp
  let _ := Ideal.Quotient.field (Ideal.span ({p} : Set R))
  let hT := isTorsionBy_powLayer R (R ⧸ Ideal.span ({c} : Set R)) p n
  let _ := hT.module
  by_cases hdvd : p ^ (n + 1) ∣ c
  · let eF := liftQuotientSelfLinearEquiv hT (powLayerQuotientEquivOfDvd hp n hdvd)
    refine ⟨_root_.Module.Finite.equiv eF, ?_⟩
    split_ifs
    rw [← eF.finrank_eq, _root_.Module.finrank_self]
  · have _ := subsingleton_powLayer_quotient_of_not_dvd hp n hdvd
    refine ⟨inferInstance, ?_⟩
    split_ifs
    exact _root_.Module.finrank_zero_of_subsingleton

private lemma finite_and_finrank_powLayer_of_equiv {M : Type*} [AddCommGroup M] [Module R M]
    {d : List R} (eM : M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R))
    {p : R} (hp : Irreducible p) (n : ℕ) :
    let _ := PrincipalIdealRing.isMaximal_of_irreducible hp
    let _ := Ideal.Quotient.field (Ideal.span ({p} : Set R))
    let _ := (isTorsionBy_powLayer R M p n).module
    _root_.Module.Finite (R ⧸ Ideal.span ({p} : Set R)) (powLayer R M p n) ∧
    _root_.Module.finrank (R ⧸ Ideal.span ({p} : Set R)) (powLayer R M p n) =
      Nat.card {i : Fin d.length // p ^ (n + 1) ∣ d[i]} := by
  classical
  have _ := PrincipalIdealRing.isMaximal_of_irreducible hp
  let _ := Ideal.Quotient.field (Ideal.span ({p} : Set R))
  let hM := isTorsionBy_powLayer R M p n
  let _ := hM.module
  let hC : ∀ i : Fin d.length,
      _root_.Module.IsTorsionBy R (powLayer R (R ⧸ Ideal.span ({d[i]} : Set R)) p n) p :=
    fun i ↦ isTorsionBy_powLayer R (R ⧸ Ideal.span ({d[i]} : Set R)) p n
  let _ : ∀ i : Fin d.length, Module (R ⧸ Ideal.span ({p} : Set R))
      (powLayer R (R ⧸ Ideal.span ({d[i]} : Set R)) p n) := fun i ↦ (hC i).module
  have _ : ∀ i : Fin d.length, _root_.Module.Finite (R ⧸ Ideal.span ({p} : Set R))
      (powLayer R (R ⧸ Ideal.span ({d[i]} : Set R)) p n) :=
    fun i ↦ (finite_and_finrank_powLayer_quotient hp d[i] n).1
  let eF := liftQuotientPiLinearEquiv hM hC ((powLayerEquiv p n eM).trans (powLayerPiEquiv _ p n))
  refine ⟨_root_.Module.Finite.equiv eF.symm, ?_⟩
  rw [eF.finrank_eq, _root_.Module.finrank_pi_fintype (R ⧸ Ideal.span ({p} : Set R))]
  have hsum : (∑ i : Fin d.length, _root_.Module.finrank (R ⧸ Ideal.span ({p} : Set R))
      (powLayer R (R ⧸ Ideal.span ({d[i]} : Set R)) p n)) =
      ∑ i : Fin d.length, if p ^ (n + 1) ∣ d[i] then 1 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ (finite_and_finrank_powLayer_quotient hp d[i] n).2
  rw [hsum, Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_pow_dvd_le_of_surjective {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {d d' : List R}
    (eM : M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R))
    (eM' : M' ≃ₗ[R] ∀ j : Fin d'.length, R ⧸ Ideal.span ({d'[j]} : Set R))
    (f : M →ₗ[R] M') (hf : Function.Surjective f) {p : R} (hp : Irreducible p) (n : ℕ) :
    Nat.card {j : Fin d'.length // p ^ (n + 1) ∣ d'[j]} ≤
      Nat.card {i : Fin d.length // p ^ (n + 1) ∣ d[i]} := by
  have _ := PrincipalIdealRing.isMaximal_of_irreducible hp
  let _ := Ideal.Quotient.field (Ideal.span ({p} : Set R))
  let hM := isTorsionBy_powLayer R M p n
  let hM' := isTorsionBy_powLayer R M' p n
  let _ := hM.module
  let _ := hM'.module
  obtain ⟨_, hrankM⟩ := finite_and_finrank_powLayer_of_equiv eM hp n
  obtain ⟨_, hrankM'⟩ := finite_and_finrank_powLayer_of_equiv eM' hp n
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (f := liftQuotientLinearMap hM hM' (powLayerMap p n f)) (powLayerMap_surjective p n hf)
  rwa [hrankM, hrankM'] at hle

private lemma dvd_of_forall_irreducible_pow_dvd {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : R, Irreducible p → ∀ n : ℕ, p ^ (n + 1) ∣ x → p ^ (n + 1) ∣ y) : x ∣ y := by
  classical
  let _ : NormalizationMonoid R :=
    UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hx hy,
    Multiset.le_iff_count]
  intro p
  cases hk : (UniqueFactorizationMonoid.normalizedFactors x).count p with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors x :=
      Multiset.count_pos.mp (hk ▸ Nat.succ_pos m)
    have hp : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hmem
    have hnorm : normalize p = p := UniqueFactorizationMonoid.normalize_normalized_factor p hmem
    have hrep : Multiset.replicate (m + 1) p ≤ UniqueFactorizationMonoid.normalizedFactors x := by
      rw [Multiset.le_iff_count]; intro q; rw [Multiset.count_replicate]
      split_ifs with hqp
      · subst hqp; exact hk.ge
      · exact Nat.zero_le _
    have hpx : p ^ (m + 1) ∣ x := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero _ hp.ne_zero) hx,
        UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hp (m + 1), hnorm]
      exact hrep
    have hpy : p ^ (m + 1) ∣ y := h p hp m hpx
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp.ne_zero) hy,
      UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow hp (m + 1), hnorm,
      Multiset.le_iff_count] at hpy
    simpa [Multiset.count_replicate] using hpy p

/-- Under a surjective `R`-linear map from a module `M` isomorphic to a finite product of cyclic
quotients `R ⧸ (d[i])` onto a module `M'` equipped with an invariant-factor decomposition with
chain `d'` over a PID, the length of `d'` does not exceed the length of `d`. -/
theorem invariantFactors_length_le_of_surjective_pid {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {d d' : List R} (hd' : IsPIDInvariantFactorChain d')
    (eM : M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R))
    (eM' : M' ≃ₗ[R] ∀ j : Fin d'.length, R ⧸ Ideal.span ({d'[j]} : Set R))
    (f : M →ₗ[R] M') (hf : Function.Surjective f) : d'.length ≤ d.length := by
  classical
  cases hlen' : d'.length with
  | zero => exact Nat.zero_le _
  | succ m =>
    have h0 : 0 < d'.length := by omega
    obtain ⟨p, hp, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor
      (hd'.not_isUnit (List.getElem_mem h0)) (hd'.ne_zero (List.getElem_mem h0))
    have hcard := card_pow_dvd_le_of_surjective eM eM' f hf hp 0
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    have hall : (Finset.univ.filter fun j : Fin d'.length ↦ p ^ 1 ∣ d'[j]) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_one, iff_true]
      exact hpdvd.trans (hd'.dvd_of_le (i := ⟨0, h0⟩) (j := j) (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    rw [hall, Finset.card_univ, Fintype.card_fin] at hcard
    have hle : (Finset.univ.filter fun i : Fin d.length ↦ p ^ 1 ∣ d[i]).card ≤ d.length :=
      (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    exact hlen' ▸ hcard.trans hle

/-- **Invariant-Factor Divisibility for Homomorphic Images over a PID** (Jacobson,
*Basic Algebra I*, Exercise 3.9.4): if `f : M →ₗ[R] M'` is surjective and `M, M'` admit
invariant-factor decompositions with chains `d` and `d'` over a PID `R`, then `M'` is torsion,
`d'.length ≤ d.length`, and the tail-aligned invariant factors satisfy
`d'[d'.length - 1 - k] ∣ d[d.length - 1 - k]` for every `k < d'.length`. -/
theorem invariantFactors_dvd_of_surjective_pid {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {d d' : List R} (hd : IsPIDInvariantFactorChain d) (hd' : IsPIDInvariantFactorChain d')
    (eM : M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R))
    (eM' : M' ≃ₗ[R] ∀ j : Fin d'.length, R ⧸ Ideal.span ({d'[j]} : Set R))
    (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    _root_.Module.IsTorsion R M' ∧
      ∃ hlen : d'.length ≤ d.length,
        ∀ (k : ℕ) (hk : k < d'.length),
          d'[d'.length - 1 - k] ∣ d[d.length - 1 - k]'(by omega) := by
  classical
  have hTorsM' : _root_.Module.IsTorsion R M' :=
    isTorsion_of_surjective f hf (isTorsion_of_equiv_pi_quotient (fun x hx ↦ hd.ne_zero hx) eM)
  have hlen : d'.length ≤ d.length :=
    invariantFactors_length_le_of_surjective_pid hd' eM eM' f hf
  refine ⟨hTorsM', hlen, fun k hk ↦ ?_⟩
  refine dvd_of_forall_irreducible_pow_dvd
    (hd'.ne_zero (List.getElem_mem (by omega)))
    (hd.ne_zero (List.getElem_mem (by omega))) fun p hp n hpdvd ↦ ?_
  have hcard := card_pow_dvd_le_of_surjective eM eM' f hf hp n
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  have htail : Finset.univ.filter (fun j : Fin d'.length ↦ d'.length - 1 - k ≤ j.1) ⊆
      Finset.univ.filter (fun j : Fin d'.length ↦ p ^ (n + 1) ∣ d'[j]) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hpdvd.trans (hd'.dvd_of_le (i := ⟨d'.length - 1 - k, by omega⟩) (j := j)
      (Fin.mk_le_mk.mpr hj))
  have htail_card : k + 1 ≤
      (Finset.univ.filter fun j : Fin d'.length ↦ d'.length - 1 - k ≤ j.1).card := by
    let emb : Fin (k + 1) → Fin d'.length := fun t ↦ ⟨d'.length - 1 - k + t.1, by omega⟩
    have hinj : Function.Injective emb := fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; dsimp only [emb] at this; omega)
    have himg : Finset.univ.image emb ⊆
        Finset.univ.filter (fun j : Fin d'.length ↦ d'.length - 1 - k ≤ j.1) := by
      intro j hj
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb]; omega
    calc
      k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := (Fintype.card_fin _).symm
      _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card himg
  have hM_ge : k + 1 ≤ (Finset.univ.filter fun i : Fin d.length ↦ p ^ (n + 1) ∣ d[i]).card :=
    htail_card.trans ((Finset.card_le_card htail).trans hcard)
  by_contra hnot
  have hsub : (Finset.univ.filter fun i : Fin d.length ↦ p ^ (n + 1) ∣ d[i]) ⊆
      Finset.univ.image (fun t : Fin k ↦ (⟨d.length - k + t.1, by omega⟩ : Fin d.length)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hgt : d.length - 1 - k < i.1 := by
      by_contra hle
      exact hnot (hi.trans (hd.dvd_of_le (i := i) (j := ⟨d.length - 1 - k, by omega⟩)
        (Fin.mk_le_mk.mpr (by omega))))
    refine Finset.mem_image.mpr ⟨⟨i.1 - (d.length - k), by omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp only; omega
  have hle_k : (Finset.univ.filter fun i : Fin d.length ↦ p ^ (n + 1) ∣ d[i]).card ≤ k :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Fintype.card_fin k))
  omega

/-- Ideal-containment form of invariant-factor divisibility for homomorphic images over a PID:
under a surjective `R`-linear map `f : M →ₗ[R] M'`, the tail-aligned invariant-factor ideals
satisfy `(d[d.length - 1 - k]) ⊆ (d'[d'.length - 1 - k])` for all `k < d'.length`. -/
theorem invariantFactors_ideal_le_of_surjective_pid {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {d d' : List R} (hd : IsPIDInvariantFactorChain d) (hd' : IsPIDInvariantFactorChain d')
    (eM : M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R))
    (eM' : M' ≃ₗ[R] ∀ j : Fin d'.length, R ⧸ Ideal.span ({d'[j]} : Set R))
    (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    _root_.Module.IsTorsion R M' ∧
      ∃ hlen : d'.length ≤ d.length,
        ∀ (k : ℕ) (hk : k < d'.length),
          Ideal.span ({d[d.length - 1 - k]'(by omega)} : Set R) ≤
            Ideal.span ({d'[d'.length - 1 - k]} : Set R) := by
  obtain ⟨hTors, hlen, hdvd⟩ := invariantFactors_dvd_of_surjective_pid hd hd' eM eM' f hf
  exact ⟨hTors, hlen, fun k hk ↦ Ideal.span_singleton_le_span_singleton.mpr (hdvd k hk)⟩

/-- **Uniqueness of PID Invariant Factors up to Associates**: isomorphic torsion modules over a PID
with invariant-factor chains `d` and `d'` have the same chain length and entrywise associated
invariant factors. -/
theorem invariantFactors_associated_of_linearEquiv_pid {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {d d' : List R} (hd : IsPIDInvariantFactorChain d) (hd' : IsPIDInvariantFactorChain d')
    (eM : M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R))
    (eM' : M' ≃ₗ[R] ∀ j : Fin d'.length, R ⧸ Ideal.span ({d'[j]} : Set R))
    (e : M ≃ₗ[R] M') :
    ∃ hlen : d.length = d'.length,
      ∀ (i : ℕ) (hi : i < d.length), Associated d[i] (d'[i]'(hlen ▸ hi)) := by
  obtain ⟨-, hle₁, hdvd₁⟩ :=
    invariantFactors_dvd_of_surjective_pid hd hd' eM eM' e.toLinearMap e.surjective
  obtain ⟨-, hle₂, hdvd₂⟩ :=
    invariantFactors_dvd_of_surjective_pid hd' hd eM' eM e.symm.toLinearMap e.symm.surjective
  have hlen : d.length = d'.length := le_antisymm hle₂ hle₁
  refine ⟨hlen, fun i hi ↦ ?_⟩
  have h1 := hdvd₁ (d.length - 1 - i) (by omega)
  have h2 := hdvd₂ (d.length - 1 - i) (by omega)
  have idx1 : d'.length - 1 - (d.length - 1 - i) = i := by omega
  have idx2 : d.length - 1 - (d.length - 1 - i) = i := by omega
  simp only [idx1, idx2] at h1 h2
  exact associated_of_dvd_dvd h2 h1

/-- **Exact Uniqueness of PID Invariant-Factor Ideal Chains**: isomorphic torsion modules over a PID
determine the exact same list of principal invariant-factor ideals. -/
theorem invariantFactors_span_eq_of_linearEquiv_pid {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {d d' : List R} (hd : IsPIDInvariantFactorChain d) (hd' : IsPIDInvariantFactorChain d')
    (eM : M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R))
    (eM' : M' ≃ₗ[R] ∀ j : Fin d'.length, R ⧸ Ideal.span ({d'[j]} : Set R))
    (e : M ≃ₗ[R] M') :
    d.map (fun r ↦ Ideal.span ({r} : Set R)) = d'.map (fun r ↦ Ideal.span ({r} : Set R)) := by
  obtain ⟨hlen, hassoc⟩ := invariantFactors_associated_of_linearEquiv_pid hd hd' eM eM' e
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map]
  exact Ideal.span_singleton_eq_span_singleton.mpr (hassoc i (by simpa using hi₁))

end PIDDivisibility

end Divisibility

/-! ### Existence of invariant-factor decompositions over a PID -/

section Existence

variable {R : Type*} [CommRing R]

private lemma isCoprime_span_singleton {a b : R} (h : IsCoprime a b) :
    IsCoprime (Ideal.span ({a} : Set R)) (Ideal.span ({b} : Set R)) := by
  obtain ⟨u, v, huv⟩ := h
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨u * a, Ideal.mem_span_singleton.mpr ⟨u, mul_comm u a⟩,
     v * b, Ideal.mem_span_singleton.mpr ⟨v, mul_comm v b⟩, huv⟩

private lemma prod_dvd_iff_forall_dvd {ι : Type*} (s : Finset ι) (P : ι → R)
    (h : Set.Pairwise (s : Set ι) (Function.onFun IsCoprime P)) (x : R) :
    (∏ i ∈ s, P i) ∣ x ↔ ∀ i ∈ s, P i ∣ x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hcop : IsCoprime (P a) (∏ i ∈ t, P i) :=
      IsCoprime.prod_right fun i hi ↦ h (Finset.mem_cons_self a t)
        (Finset.mem_cons_of_mem hi) (fun hai ↦ hat (hai ▸ hi))
    rw [Finset.prod_cons]
    simp only [Finset.mem_cons, forall_eq_or_imp, ← ih (h.mono (Finset.subset_cons hat))]
    exact ⟨fun hab ↦ ⟨(dvd_mul_right _ _).trans hab, (dvd_mul_left _ _).trans hab⟩,
      fun ⟨ha, ht⟩ ↦ hcop.mul_dvd ha ht⟩

private noncomputable def quotientSpanProdEquivPi {ι : Type*} [Fintype ι] {P : ι → R}
    (h : Pairwise (Function.onFun IsCoprime P)) :
    (R ⧸ Ideal.span ({∏ i, P i} : Set R)) ≃ₗ[R] ∀ i : ι, R ⧸ Ideal.span ({P i} : Set R) :=
  have hEq : Ideal.span ({∏ i, P i} : Set R) = ⨅ i, Ideal.span ({P i} : Set R) := by
    ext x; simp only [Ideal.mem_iInf, Ideal.mem_span_singleton]
    simpa using prod_dvd_iff_forall_dvd Finset.univ P (fun _ _ _ _ hij ↦ h hij) x
  have hId : Pairwise (Function.onFun IsCoprime fun i ↦ Ideal.span ({P i} : Set R)) :=
    fun _ _ hij ↦ isCoprime_span_singleton (h hij)
  let eRing := (Ideal.quotEquivOfEq hEq).trans (Ideal.quotientInfRingEquivPiQuotient _ hId)
  { eRing with map_smul' := fun _ x ↦ Quotient.inductionOn' x fun _ ↦ rfl }

private def piProdCurryEquiv {α β : Type*} (M : α × β → Type*)
    [∀ p, AddCommMonoid (M p)] [∀ p, Module R (M p)] :
    (∀ a : α, ∀ b : β, M (a, b)) ≃ₗ[R] ∀ p : α × β, M p where
  toFun f p := f p.1 p.2
  invFun g a b := g (a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def quotSpanPiCongr {α β : Type*} (e : α ≃ β)
    {f : α → R} {g : β → R}
    (hfg : ∀ a, Ideal.span ({f a} : Set R) = Ideal.span ({g (e a)} : Set R)) :
    (∀ a : α, R ⧸ Ideal.span ({f a} : Set R)) ≃ₗ[R]
      ∀ b : β, R ⧸ Ideal.span ({g b} : Set R) :=
  (LinearEquiv.piCongrRight fun a ↦ Submodule.quotEquivOfEq _ _ (hfg a)).trans
    (LinearEquiv.piCongrLeft R (fun b ↦ R ⧸ Ideal.span ({g b} : Set R)) e)

private noncomputable def piDropSubsingletonEquiv {α : Type*} (p : α → Prop)
    [DecidablePred p] {M : α → Type*} [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
    (h0 : ∀ a, ¬ p a → Subsingleton (M a)) :
    (∀ a : α, M a) ≃ₗ[R] ∀ a : {a // p a}, M a.1 where
  toFun f a := f a.1
  invFun g a := if ha : p a then g ⟨a, ha⟩ else 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun a ↦ if ha : p a then dite_eq_left ha else
    (dite_eq_right ha).trans ((h0 a ha).elim 0 (f a))
  right_inv _ := funext fun ⟨_, ha⟩ ↦ dite_eq_left ha

private lemma subsingleton_quotient_span_one :
    Subsingleton (R ⧸ Ideal.span ({(1 : R)} : Set R)) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have htop : Ideal.span ({(1 : R)} : Set R) = ⊤ := Ideal.span_singleton_one
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm

section PIDExistence

variable [IsDomain R] [IsPrincipalIdealRing R]

private lemma isCoprime_of_irreducible_not_associated {p q : R}
    (hp : Irreducible p) (hq : Irreducible q) (hne : ¬ Associated p q) : IsCoprime p q := by
  have hne_id : Ideal.span ({p} : Set R) ≠ Ideal.span ({q} : Set R) := fun heq ↦
    hne (Ideal.span_singleton_eq_span_singleton.mp heq)
  have hsup := Ideal.IsMaximal.coprime_of_ne
    (PrincipalIdealRing.isMaximal_of_irreducible hp)
    (PrincipalIdealRing.isMaximal_of_irreducible hq) hne_id
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_iff_sup_eq.mpr hsup)
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨u, v, by rw [mul_comm u p, mul_comm v q]; exact hab⟩

/-- **Existence of Invariant-Factor Decompositions over a PID**: every finitely generated torsion
module `M` over a principal ideal domain `R` admits an invariant-factor chain `d` and an
`R`-linear isomorphism `M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ (d[i])`. -/
theorem exists_invariantFactors_of_isTorsion_pid {M : Type*} [AddCommGroup M] [Module R M]
    [_root_.Module.Finite R M] (hM : _root_.Module.IsTorsion R M) :
    ∃ d : List R, IsPIDInvariantFactorChain d ∧
      Nonempty (M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R)) := by
  classical
  obtain ⟨ι, hfin, p, hp, e, ⟨eDS⟩⟩ := _root_.Module.equiv_directSum_of_isTorsion hM
  let ePi0 : M ≃ₗ[R] ∀ i : ι, R ⧸ Ideal.span ({p i ^ e i} : Set R) :=
    eDS.trans (DirectSum.linearEquivFunOnFintype R ι fun i ↦ R ⧸ Ideal.span ({p i ^ e i} : Set R))
  let ι' := {i : ι // 0 < e i}
  have hsub_zero : ∀ i : ι, ¬ (0 < e i) → Subsingleton (R ⧸ Ideal.span ({p i ^ e i} : Set R)) :=
    fun i hi ↦ by
      rw [Nat.eq_zero_of_not_pos hi, pow_zero]; exact subsingleton_quotient_span_one
  let ePi := ePi0.trans (piDropSubsingletonEquiv (fun i : ι ↦ 0 < e i) hsub_zero)
  let q : ι' → Associates R := fun i ↦ Associates.mk (p i.1)
  let S : Finset (Associates R) := Finset.univ.image q
  have hrep_ex : ∀ Q : S, ∃ i : ι', q i = Q.1 := fun Q ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp Q.2; exact ⟨i, hi⟩
  let rep : S → R := fun Q ↦ p (hrep_ex Q).choose.1
  have hrep_irr : ∀ Q : S, Irreducible (rep Q) := fun Q ↦ hp (hrep_ex Q).choose.1
  have hrep_mk : ∀ Q : S, Associates.mk (rep Q) = Q.1 := fun Q ↦ (hrep_ex Q).choose_spec
  let fib (Q : S) : Type _ := {i : ι' // q i = Q.1}
  let k (Q : S) : ℕ := Fintype.card (fib Q)
  let e0 (Q : S) : Fin (k Q) ≃ fib Q := (Fintype.equivFin (fib Q)).symm
  let σ (Q : S) : Fin (k Q) ≃ fib Q :=
    (Tuple.sort fun a : Fin (k Q) ↦ e (e0 Q a).1.1).trans (e0 Q)
  have hmono : ∀ (Q : S) ⦃a b : Fin (k Q)⦄, a ≤ b → e (σ Q a).1.1 ≤ e (σ Q b).1.1 :=
    fun Q ↦ Tuple.monotone_sort (fun a : Fin (k Q) ↦ e (e0 Q a).1.1)
  let r : ℕ := Finset.univ.sup k
  have hk_le : ∀ Q : S, k Q ≤ r := fun Q ↦ Finset.le_sup (Finset.mem_univ Q)
  let E (i : Fin r) (Q : S) : ℕ :=
    if hi : r - k Q ≤ i.1 then e (σ Q ⟨i.1 - (r - k Q), by have := i.2; omega⟩).1.1 else 0
  let F (i : Fin r) : R := ∏ Q : S, rep Q ^ E i Q
  have hF_ne : ∀ i : Fin r, F i ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mpr fun Q _ ↦ pow_ne_zero _ (hrep_irr Q).ne_zero
  have hF_nu : ∀ i : Fin r, ¬ IsUnit (F i) := fun i ↦ by
    have hr_pos : 0 < r := Nat.zero_lt_of_lt i.2
    have hne : (Finset.univ : Finset S).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : r = 0 := by simp [r, hempty]
      omega
    obtain ⟨Q₀, -, hQ₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne k
    have hE₀ : 0 < E i Q₀ := by
      dsimp only [E]; rw [dite_eq_left (by omega : r - k Q₀ ≤ i.1)]
      exact (σ Q₀ ⟨i.1 - (r - k Q₀), by have := i.2; omega⟩).1.2
    have hdvd_F : rep Q₀ ∣ F i :=
      (dvd_pow_self (rep Q₀) (Nat.ne_of_gt hE₀)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ Q₀))
    exact fun hu ↦ (hrep_irr Q₀).not_isUnit (isUnit_of_dvd_unit hdvd_F hu)
  have hE_le : ∀ {i i' : Fin r}, i ≤ i' → ∀ Q : S, E i Q ≤ E i' Q := fun {i i'} hii' Q ↦ by
    dsimp only [E]
    by_cases hi : r - k Q ≤ i.1
    · rw [dite_eq_left hi, dite_eq_left (le_trans hi hii')]
      exact hmono Q (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hii' _))
    · rw [dite_eq_right hi]; exact Nat.zero_le _
  let d : List R := List.ofFn F
  have hd_chain : IsPIDInvariantFactorChain d := by
    refine ⟨fun x hx ↦ ?_, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact ⟨hF_ne i, hF_nu i⟩
    · simp only [d, List.getElem_ofFn]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun Q _ ↦
        pow_dvd_pow (rep Q) (hE_le (Fin.mk_le_mk.mpr (Nat.le_succ i)) Q)
  have hcop : ∀ i : Fin r, Pairwise (Function.onFun IsCoprime fun Q : S ↦ rep Q ^ E i Q) := by
    intro i Q₁ Q₂ hne
    have hna : ¬ Associated (rep Q₁) (rep Q₂) := fun ha ↦ hne (Subtype.ext (by
      rw [← hrep_mk Q₁, ← hrep_mk Q₂]; exact Associates.mk_eq_mk_iff_associated.mpr ha))
    exact ((isCoprime_of_irreducible_not_associated
      (hrep_irr Q₁) (hrep_irr Q₂) hna).pow_left).pow_right
  let eCRT : (∀ i : Fin r, R ⧸ Ideal.span ({F i} : Set R)) ≃ₗ[R]
      ∀ x : Fin r × S, R ⧸ Ideal.span ({rep x.2 ^ E x.1 x.2} : Set R) :=
    (LinearEquiv.piCongrRight fun i ↦ quotientSpanProdEquivPi (hcop i)).trans
      (piProdCurryEquiv fun x : Fin r × S ↦ R ⧸ Ideal.span ({rep x.2 ^ E x.1 x.2} : Set R))
  let Active := {x : Fin r × S // r - k x.2 ≤ x.1.1}
  have hsub0 : ∀ x : Fin r × S, ¬ (r - k x.2 ≤ x.1.1) →
      Subsingleton (R ⧸ Ideal.span ({rep x.2 ^ E x.1 x.2} : Set R)) := fun x hx ↦ by
    have h0 : E x.1 x.2 = 0 := dite_eq_right hx
    rw [h0, pow_zero]; exact subsingleton_quotient_span_one
  let τ : Active ≃ ι' :=
    { toFun := fun ⟨x, _⟩ ↦ (σ x.2 ⟨x.1.1 - (r - k x.2), by omega⟩).1
      invFun := fun j ↦
        let Q : S := ⟨q j, Finset.mem_image_of_mem q (Finset.mem_univ j)⟩
        let a : Fin (k Q) := (σ Q).symm ⟨j, rfl⟩
        ⟨(⟨(r - k Q) + a.1, by have := hk_le Q; omega⟩, Q), Nat.le_add_right _ _⟩
      left_inv := fun ⟨⟨i, Q⟩, hx⟩ ↦ by
        dsimp only at hx
        have hjQ : (⟨q (σ Q ⟨i.1 - (r - k Q), by omega⟩).1,
            Finset.mem_image_of_mem q (Finset.mem_univ _)⟩ : S) = Q :=
          Subtype.ext (σ Q ⟨i.1 - (r - k Q), by omega⟩).2
        refine Subtype.ext (Prod.ext (Fin.ext ?_) hjQ)
        have hstep : ∀ (Q' : S) (_ : Q' = Q)
            (hj : q (σ Q ⟨i.1 - (r - k Q), by omega⟩).1 = Q'.1),
            (r - k Q') + ((σ Q').symm ⟨(σ Q ⟨i.1 - (r - k Q), by omega⟩).1, hj⟩).1 = i.1 := by
          intro Q' hQQ' hj; subst Q'
          change (r - k Q) + ((σ Q).symm (σ Q ⟨i.1 - (r - k Q), _⟩)).1 = i.1
          rw [(σ Q).symm_apply_apply, Nat.add_sub_of_le hx]
        exact hstep _ hjQ rfl
      right_inv := fun j ↦ by
        let Q : S := ⟨q j, Finset.mem_image_of_mem q (Finset.mem_univ j)⟩
        let a : Fin (k Q) := (σ Q).symm ⟨j, rfl⟩
        change (σ Q ⟨(r - k Q) + a.1 - (r - k Q), _⟩).1 = j
        have ha : (⟨(r - k Q) + a.1 - (r - k Q), by have := hk_le Q; omega⟩ : Fin (k Q)) = a :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [ha]; exact congrArg Subtype.val ((σ Q).apply_symm_apply ⟨j, rfl⟩) }
  have hτ_span : ∀ u : Active,
      Ideal.span ({rep u.1.2 ^ E u.1.1 u.1.2} : Set R) =
        Ideal.span ({p (τ u).1 ^ e (τ u).1} : Set R) := fun ⟨x, hx⟩ ↦ by
    have hE_eq : E x.1 x.2 = e (τ ⟨x, hx⟩).1 := dite_eq_left hx
    obtain ⟨u, hu⟩ :=
      Associates.mk_eq_mk_iff_associated.mp
        ((hrep_mk x.2).trans (σ x.2 ⟨x.1.1 - (r - k x.2), by have := x.1.2; omega⟩).2.symm)
    rw [hE_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ⟨u ^ e (τ ⟨x, hx⟩).1, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]; rfl⟩
  let ePack := (piDropSubsingletonEquiv (fun x : Fin r × S ↦ r - k x.2 ≤ x.1.1) hsub0).trans
    (quotSpanPiCongr τ (g := fun j : ι' ↦ p j.1 ^ e j.1) hτ_span)
  let eFinList := quotSpanPiCongr (R := R)
    (finCongr List.length_ofFn : Fin d.length ≃ Fin r) (f := fun i : Fin d.length ↦ d[i])
    (g := F) (fun i ↦ by simp only [d, Fin.getElem_fin, List.getElem_ofFn]; rfl)
  exact ⟨d, hd_chain, ⟨ePi.trans (ePack.symm.trans (eCRT.symm.trans eFinList.symm))⟩⟩

/-- Combined existence and invariant-factor divisibility for an arbitrary homomorphic image of a
torsion module over a PID equipped with an invariant-factor decomposition. -/
theorem exists_invariantFactors_dvd_of_surjective_pid {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {d : List R} (hd : IsPIDInvariantFactorChain d)
    (eM : M ≃ₗ[R] ∀ i : Fin d.length, R ⧸ Ideal.span ({d[i]} : Set R))
    (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    _root_.Module.IsTorsion R M' ∧
      ∃ d' : List R, IsPIDInvariantFactorChain d' ∧
        Nonempty (M' ≃ₗ[R] ∀ j : Fin d'.length, R ⧸ Ideal.span ({d'[j]} : Set R)) ∧
        ∃ hlen : d'.length ≤ d.length,
          ∀ (k : ℕ) (hk : k < d'.length),
            d'[d'.length - 1 - k] ∣ d[d.length - 1 - k]'(by omega) := by
  have _ : _root_.Module.Finite R M := _root_.Module.Finite.equiv eM.symm
  have _ : _root_.Module.Finite R M' := _root_.Module.Finite.of_surjective f hf
  have hTorsM' : _root_.Module.IsTorsion R M' :=
    isTorsion_of_surjective f hf (isTorsion_of_equiv_pi_quotient (fun x hx ↦ hd.ne_zero hx) eM)
  obtain ⟨d', hd', ⟨eM'⟩⟩ := exists_invariantFactors_of_isTorsion_pid hTorsM'
  obtain ⟨-, hlen, hdvd⟩ := invariantFactors_dvd_of_surjective_pid hd hd' eM eM' f hf
  exact ⟨hTorsM', d', hd', ⟨eM'⟩, hlen, hdvd⟩

end PIDExistence

end Existence

/-! ### Concrete `ℤ`-module examples and obstructions -/

section Examples

/-- Over `ℤ`, `[2, 6]` is a PID invariant-factor chain. -/
theorem isPIDInvariantFactorChain_int_two_six :
    IsPIDInvariantFactorChain ([2, 6] : List ℤ) := by
  rw [isPIDInvariantFactorChain_cons_cons_iff, isPIDInvariantFactorChain_singleton_iff]
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩
  · rw [Int.isUnit_iff]; decide
  · rw [Int.isUnit_iff]; decide

/-- Over `ℤ`, `[4, 6]` is not a PID invariant-factor chain since `4 ∤ 6`. -/
theorem not_isPIDInvariantFactorChain_int_four_six :
    ¬ IsPIDInvariantFactorChain ([4, 6] : List ℤ) := by
  rw [isPIDInvariantFactorChain_cons_cons_iff]
  rintro ⟨_, _, h46, _⟩
  exact absurd h46 (by decide)

/-- Over `ℤ`, `[1, 2]` is not a PID invariant-factor chain since `1` is a unit. -/
theorem not_isPIDInvariantFactorChain_int_one_two :
    ¬ IsPIDInvariantFactorChain ([1, 2] : List ℤ) := by
  rw [isPIDInvariantFactorChain_cons_cons_iff]
  rintro ⟨_, hnu, _, _⟩
  exact hnu isUnit_one

/-- Over `ℤ`, `[0]` is not a PID invariant-factor chain since `0` is zero. -/
theorem not_isPIDInvariantFactorChain_int_zero :
    ¬ IsPIDInvariantFactorChain ([0] : List ℤ) := by
  rw [isPIDInvariantFactorChain_singleton_iff]
  rintro ⟨h0, _⟩
  exact h0 rfl

/-- Over `ℤ`, `(ℤ/(2)) × (ℤ/(6))` surjects onto `ℤ/(3)`, realizing `d = [2, 6]`, `d' = [3]`,
`1 ≤ 2`, and `3 ∣ 6`. -/
theorem exists_surjective_int_two_six_to_three :
    ∃ f : (∀ i : Fin ([2, 6] : List ℤ).length,
          ℤ ⧸ Ideal.span ({([2, 6] : List ℤ)[i]} : Set ℤ)) →ₗ[ℤ]
        (∀ j : Fin ([3] : List ℤ).length,
          ℤ ⧸ Ideal.span ({([3] : List ℤ)[j]} : Set ℤ)),
      Function.Surjective f := by
  have h36 : Ideal.span ({(6 : ℤ)} : Set ℤ) ≤ Ideal.span ({(3 : ℤ)} : Set ℤ) :=
    Ideal.span_singleton_le_span_singleton.mpr (by decide)
  let q := Submodule.factor h36
  let f : (∀ i : Fin ([2, 6] : List ℤ).length,
        ℤ ⧸ Ideal.span ({([2, 6] : List ℤ)[i]} : Set ℤ)) →ₗ[ℤ]
      (∀ j : Fin ([3] : List ℤ).length,
        ℤ ⧸ Ideal.span ({([3] : List ℤ)[j]} : Set ℤ)) :=
    { toFun := fun x j ↦ match j with | ⟨0, _⟩ => q (x ⟨1, by decide⟩)
      map_add' := fun x y ↦ by ext j; fin_cases j; exact map_add q _ _
      map_smul' := fun r x ↦ by ext j; fin_cases j; exact map_smul q r _ }
  refine ⟨f, fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := Submodule.factor_surjective h36 (y ⟨0, by decide⟩)
  refine ⟨fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => z, ?_⟩
  ext j; fin_cases j; exact hz

/-- Non-surjectivity obstruction via chain length: `ℤ/(6)` cannot surject onto `(ℤ/(2)) × (ℤ/(2))`,
since the target chain `[2, 2]` has length `2 > 1`. -/
theorem not_exists_surjective_int_six_to_two_two :
    ¬ ∃ f : (∀ i : Fin ([6] : List ℤ).length,
          ℤ ⧸ Ideal.span ({([6] : List ℤ)[i]} : Set ℤ)) →ₗ[ℤ]
        (∀ j : Fin ([2, 2] : List ℤ).length,
          ℤ ⧸ Ideal.span ({([2, 2] : List ℤ)[j]} : Set ℤ)),
      Function.Surjective f := by
  rintro ⟨f, hf⟩
  have hd' : IsPIDInvariantFactorChain ([2, 2] : List ℤ) := by
    rw [isPIDInvariantFactorChain_cons_cons_iff, isPIDInvariantFactorChain_singleton_iff]
    exact ⟨by decide, by rw [Int.isUnit_iff]; decide, dvd_rfl,
      by decide, by rw [Int.isUnit_iff]; decide⟩
  have hlen := invariantFactors_length_le_of_surjective_pid hd'
    (LinearEquiv.refl ℤ _) (LinearEquiv.refl ℤ _) f hf
  simp at hlen

/-- Non-surjectivity obstruction via tail divisibility: `(ℤ/(2)) × (ℤ/(6))` cannot surject onto
`ℤ/(4)`, since `4 ∤ 6`. -/
theorem not_exists_surjective_int_two_six_to_four :
    ¬ ∃ f : (∀ i : Fin ([2, 6] : List ℤ).length,
          ℤ ⧸ Ideal.span ({([2, 6] : List ℤ)[i]} : Set ℤ)) →ₗ[ℤ]
        (∀ j : Fin ([4] : List ℤ).length,
          ℤ ⧸ Ideal.span ({([4] : List ℤ)[j]} : Set ℤ)),
      Function.Surjective f := by
  rintro ⟨f, hf⟩
  have hd' : IsPIDInvariantFactorChain ([4] : List ℤ) := by
    rw [isPIDInvariantFactorChain_singleton_iff]
    exact ⟨by decide, by rw [Int.isUnit_iff]; decide⟩
  have hres := invariantFactors_dvd_of_surjective_pid
    isPIDInvariantFactorChain_int_two_six hd'
    (LinearEquiv.refl ℤ _) (LinearEquiv.refl ℤ _) f hf
  have h46 : (4 : ℤ) ∣ 6 := hres.2.choose_spec 0 (by decide)
  exact absurd h46 (by decide)

end Examples

end Module

end PaperLib
