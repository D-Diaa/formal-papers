/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import TauCeti.Algebra.PositiveDegrees.Examples

import TauCeti.Algebra.PositiveDegrees.FinitelyGenerated

/-!
# Constructions of Positive Degree Data, Tightened Cutoff Moduli, and Finite-Generation Bounds

This module develops functorial constructions of positive degree structures, existence and
pointwise minimality of tightened cutoff moduli for morphisms of positive degree structures, and
automatic linear cutoff moduli on finitely generated additive submonoids, building on
`TauCeti.PositiveDegrees` and `TauCeti.PositiveDegreeMap`. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

- `PaperLib.PositiveDegrees.comap`, `PaperLib.PositiveDegrees.mono`,
  `PaperLib.PositiveDegrees.mapEquiv`: pullback along injective additive maps, submonoid
  restriction, and transport along additive equivalences.
- `PaperLib.PositiveDegrees.prod`, `PaperLib.PositiveDegrees.pi`: binary and finite indexed
  products of positive degree structures.
- `PaperLib.PositiveDegreeMap.ofComap`, `PaperLib.PositiveDegreeMap.ofMono`,
  `PaperLib.PositiveDegreeMap.ofAddEquiv`, `PaperLib.PositiveDegreeMap.ofAddEquivSymm`,
  `PaperLib.PositiveDegreeMap.inl`, `PaperLib.PositiveDegreeMap.inr`,
  `PaperLib.PositiveDegreeMap.prodMap`: canonical morphisms for pullbacks, restrictions,
  equivalences, coordinate inclusions, and products.
- `PaperLib.PositiveDegreeMap.tighten`: idempotent tightening operator replacing any cutoff modulus
  by the pointwise minimal cutoff modulus via `TauCeti.PositiveDegreeMap.ofFinitePreimage`.

## Main results

- `PaperLib.PositiveDegrees.mapEquiv_refl`, `PaperLib.PositiveDegrees.mapEquiv_trans`,
  `PaperLib.PositiveDegreeMap.ofAddEquivSymm_comp_ofAddEquiv`,
  `PaperLib.PositiveDegreeMap.ofAddEquiv_comp_ofAddEquivSymm`: functoriality and inverse laws for
  equivalence transport.
- `PaperLib.PositiveDegrees.cutoff_prod_subset`, `PaperLib.PositiveDegrees.cutoff_pi_subset`,
  `PaperLib.PositiveDegrees.pi_const_nonnegIntegers`: product cutoff inclusions and identification
  with `TauCeti.PositiveDegrees.orthant`.
- `PaperLib.PositiveDegreeMap.finite_preimage_le`,
  `PaperLib.PositiveDegreeMap.exists_iff_finite_preimage`,
  `PaperLib.PositiveDegreeMap.ofFinitePreimage_modulus_zero`,
  `PaperLib.PositiveDegreeMap.ofFinitePreimage_modulus_le`,
  `PaperLib.PositiveDegreeMap.tighten_modulus_le_iff`,
  `PaperLib.PositiveDegreeMap.tighten_modulus_le_of_eqOn`,
  `PaperLib.PositiveDegreeMap.tighten_tighten`,
  `PaperLib.PositiveDegreeMap.exists_tighten_modulus_zero_lt`: inverse-cutoff finiteness
  characterization of morphisms and pointwise minimality, idempotence, and strict improvement of
  tightened cutoff moduli.
- `PaperLib.PositiveDegrees.exists_degree_le_mul_of_fg`,
  `PaperLib.PositiveDegreeMap.changeDegree_modulus_le_linear_of_fg`: automatic linear degree bounds
  and linear change-of-degree cutoff moduli on finitely generated allowed monoids, complemented by
  sharpness results on `TauCeti.PositiveDegrees.Examples.wedgeDegrees` and
  `TauCeti.PositiveDegrees.Examples.quadraticWedgeMonoid`.

## References

* [N. Bourbaki, *Commutative Algebra. Chapters 1--7*][bourbaki1989b] (1989), Elements of
  Mathematics, Chapter III, §§1--3, ISBN 3-540-19371-5.
* [W. Bruns and J. Herzog, *Cohen-Macaulay Rings*][brunsHerzog1998] (1998), Cambridge Studies in
  Advanced Mathematics 39, Chapter 1, §1.5 and Chapter 6, §6.1, doi:10.1017/cbo9780511608681, ISBN
  0-521-56674-6.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Chapter I, §§1--2,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

positive degrees, cutoff modulus, graded monoid, finitely generated monoid
-/

public section

namespace PaperLib

open TauCeti (PositiveDegrees PositiveDegreeMap)

namespace PositiveDegrees

section PullbackAndEquiv

variable {N M L : Type*} [AddCommMonoid N] [AddCommMonoid M] [AddCommMonoid L]

/-- Pullback of a positive degree structure `e` on `M` along an additive homomorphism `f : N →+ M`
onto an additive submonoid `P ≤ N` mapped into `e.monoid` on which `f` is injective. -/
def comap (e : PositiveDegrees M) (P : AddSubmonoid N) (f : N →+ M)
    (hP : ∀ n ∈ P, f n ∈ e.monoid) (hinj : Set.InjOn f P) : PositiveDegrees N where
  monoid := P
  degree := e.degree.comp f
  degree_pos {n} hn hne := by
    refine e.degree_pos (hP n hn) fun hfn ↦ hne ?_
    exact hinj hn P.zero_mem (by simpa using hfn)
  finite_le k :=
    (e.finite_cutoff k).of_injOn
      (fun n hn ↦ e.mem_cutoff.mpr ⟨hP n hn.1, hn.2⟩)
      (hinj.mono fun _ hn ↦ hn.1)

/-- The allowed monoid of `comap e P f hP hinj` is `P`. -/
@[simp, grind =]
theorem comap_monoid (e : PositiveDegrees M) (P : AddSubmonoid N) (f : N →+ M)
    (hP : ∀ n ∈ P, f n ∈ e.monoid) (hinj : Set.InjOn f P) :
    (comap e P f hP hinj).monoid = P := by rfl

/-- The degree of `n : N` in `comap e P f hP hinj` is `e.degree (f n)`. -/
@[simp, grind =]
theorem comap_degree (e : PositiveDegrees M) (P : AddSubmonoid N) (f : N →+ M)
    (hP : ∀ n ∈ P, f n ∈ e.monoid) (hinj : Set.InjOn f P) (n : N) :
    (comap e P f hP hinj).degree n = e.degree (f n) := by rfl

/-- Membership in the cutoff of a pullback positive degree structure `comap e P f hP hinj`. -/
theorem mem_comap_cutoff (e : PositiveDegrees M) (P : AddSubmonoid N) (f : N →+ M)
    (hP : ∀ n ∈ P, f n ∈ e.monoid) (hinj : Set.InjOn f P) {k : ℕ} {n : N} :
    n ∈ (comap e P f hP hinj).cutoff k ↔ n ∈ P ∧ f n ∈ e.cutoff k := by
  rw [TauCeti.PositiveDegrees.mem_cutoff, comap_monoid, comap_degree,
    TauCeti.PositiveDegrees.mem_cutoff]
  exact ⟨fun ⟨hn, hk⟩ ↦ ⟨hn, hP n hn, hk⟩, fun ⟨hn, _, hk⟩ ↦ ⟨hn, hk⟩⟩

/-- Restriction of a positive degree structure `d` to a smaller additive submonoid `P ≤ d.monoid`,
retaining the same ambient degree homomorphism. -/
def mono (d : PositiveDegrees N) (P : AddSubmonoid N) (hP : P ≤ d.monoid) : PositiveDegrees N :=
  comap d P (AddMonoidHom.id N) (fun _ hn ↦ hP hn) Function.injective_id.injOn

/-- The allowed monoid of `mono d P hP` is `P`. -/
@[simp, grind =]
theorem mono_monoid (d : PositiveDegrees N) (P : AddSubmonoid N) (hP : P ≤ d.monoid) :
    (mono d P hP).monoid = P := by rfl

/-- The degree of `n : N` in `mono d P hP` is `d.degree n`. -/
@[simp, grind =]
theorem mono_degree (d : PositiveDegrees N) (P : AddSubmonoid N) (hP : P ≤ d.monoid) (n : N) :
    (mono d P hP).degree n = d.degree n := by rfl

/-- Restricting a positive degree structure `d` to its own allowed monoid `d.monoid` leaves `d`
unchanged. -/
@[simp]
theorem mono_self (d : PositiveDegrees N) : mono d d.monoid le_rfl = d := by
  ext n <;> simp

/-- Transport of a positive degree structure along an additive equivalence `φ : N ≃+ M`. -/
def mapEquiv (d : PositiveDegrees N) (φ : N ≃+ M) : PositiveDegrees M :=
  comap d (d.monoid.map φ.toAddMonoidHom) φ.symm.toAddMonoidHom
    (by
      rintro m ⟨n, hn, rfl⟩
      simpa using hn)
    φ.symm.injective.injOn

/-- The allowed monoid of `mapEquiv d φ` is the image of `d.monoid` under `φ`. -/
@[simp, grind =]
theorem mapEquiv_monoid (d : PositiveDegrees N) (φ : N ≃+ M) :
    (mapEquiv d φ).monoid = d.monoid.map φ.toAddMonoidHom := by rfl

/-- Membership in `(mapEquiv d φ).monoid` pulls back along `φ.symm` to `d.monoid`. -/
@[grind =]
theorem mem_mapEquiv_monoid (d : PositiveDegrees N) (φ : N ≃+ M) {m : M} :
    m ∈ (mapEquiv d φ).monoid ↔ φ.symm m ∈ d.monoid := by
  rw [mapEquiv_monoid, AddSubmonoid.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    simpa using hn
  · intro hm
    exact ⟨φ.symm m, hm, φ.apply_symm_apply m⟩

/-- The degree of `m : M` in `mapEquiv d φ` is `d.degree (φ.symm m)`. -/
@[simp, grind =]
theorem mapEquiv_degree (d : PositiveDegrees N) (φ : N ≃+ M) (m : M) :
    (mapEquiv d φ).degree m = d.degree (φ.symm m) := by rfl

/-- Membership in a degree cutoff of `mapEquiv d φ` pulls back along `φ.symm`. -/
theorem mem_mapEquiv_cutoff (d : PositiveDegrees N) (φ : N ≃+ M) {k : ℕ} {m : M} :
    m ∈ (mapEquiv d φ).cutoff k ↔ φ.symm m ∈ d.cutoff k := by
  simp only [TauCeti.PositiveDegrees.mem_cutoff, mem_mapEquiv_monoid, mapEquiv_degree]

/-- Transporting a positive degree structure along `AddEquiv.refl N` leaves it unchanged. -/
@[simp, grind =]
theorem mapEquiv_refl (d : PositiveDegrees N) : mapEquiv d (AddEquiv.refl N) = d := by
  ext m
  · simp
  · rfl

/-- Transporting along a composite additive equivalence `φ.trans ψ` agrees with iterated
transport. -/
@[simp, grind =]
theorem mapEquiv_trans (d : PositiveDegrees N) (φ : N ≃+ M) (ψ : M ≃+ L) :
    mapEquiv d (φ.trans ψ) = mapEquiv (mapEquiv d φ) ψ := by
  ext l
  · simp
  · rfl

/-- Transporting along `φ` and then `φ.symm` restores the original positive degree structure. -/
@[simp]
theorem mapEquiv_symm_mapEquiv (d : PositiveDegrees N) (φ : N ≃+ M) :
    mapEquiv (mapEquiv d φ) φ.symm = d := by
  rw [← mapEquiv_trans, AddEquiv.self_trans_symm, mapEquiv_refl]

/-- Transporting along `φ.symm` and then `φ` restores the original positive degree structure. -/
@[simp]
theorem mapEquiv_mapEquiv_symm (d : PositiveDegrees M) (φ : N ≃+ M) :
    mapEquiv (mapEquiv d φ.symm) φ = d := by
  rw [← mapEquiv_trans, AddEquiv.symm_trans_self, mapEquiv_refl]

end PullbackAndEquiv

section Products

variable {N M : Type*} [AddCommMonoid N] [AddCommMonoid M]

/-- Binary product of two positive degree structures on `N × M`, with product allowed monoid
`d.monoid.prod e.monoid` and coordinate-sum degree `(n, m) ↦ d.degree n + e.degree m`. -/
def prod (d : PositiveDegrees N) (e : PositiveDegrees M) : PositiveDegrees (N × M) where
  monoid := d.monoid.prod e.monoid
  degree :=
    { toFun := fun p ↦ d.degree p.1 + e.degree p.2
      map_zero' := by simp
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        omega }
  degree_pos {p} hp hne := by
    rcases p with ⟨n, m⟩
    have hn0 : 0 ≤ d.degree n := d.degree_nonneg hp.1
    have hm0 : 0 ≤ e.degree m := e.degree_nonneg hp.2
    change 0 < d.degree n + e.degree m
    by_cases hn : n = 0
    · have hm : m ≠ 0 := fun hm ↦ hne (Prod.ext hn hm)
      have hmp : 0 < e.degree m := e.degree_pos hp.2 hm
      omega
    · have hnp : 0 < d.degree n := d.degree_pos hp.1 hn
      omega
  finite_le k := by
    refine ((d.finite_cutoff k).prod (e.finite_cutoff k)).subset ?_
    rintro ⟨n, m⟩ ⟨⟨hn, hm⟩, hk⟩
    have hn0 : 0 ≤ d.degree n := d.degree_nonneg hn
    have hm0 : 0 ≤ e.degree m := e.degree_nonneg hm
    change d.degree n + e.degree m ≤ k at hk
    refine ⟨d.mem_cutoff.mpr ⟨hn, ?_⟩, e.mem_cutoff.mpr ⟨hm, ?_⟩⟩
    · change d.degree n ≤ k; omega
    · change e.degree m ≤ k; omega

/-- The allowed monoid of `prod d e` is `d.monoid.prod e.monoid`. -/
@[simp, grind =]
theorem prod_monoid (d : PositiveDegrees N) (e : PositiveDegrees M) :
    (prod d e).monoid = d.monoid.prod e.monoid := by rfl

/-- Coordinatewise membership criterion for `(prod d e).monoid`. -/
@[grind =]
theorem mem_prod_monoid (d : PositiveDegrees N) (e : PositiveDegrees M) {p : N × M} :
    p ∈ (prod d e).monoid ↔ p.1 ∈ d.monoid ∧ p.2 ∈ e.monoid := Iff.rfl

/-- The degree of `p : N × M` in `prod d e` is `d.degree p.1 + e.degree p.2`. -/
@[simp, grind =]
theorem prod_degree (d : PositiveDegrees N) (e : PositiveDegrees M) (p : N × M) :
    (prod d e).degree p = d.degree p.1 + e.degree p.2 := by rfl

/-- Every degree cutoff of a binary product of positive degree structures is contained in the
product of the coordinate degree cutoffs at the same order. -/
theorem cutoff_prod_subset (d : PositiveDegrees N) (e : PositiveDegrees M) (k : ℕ) :
    (prod d e).cutoff k ⊆ d.cutoff k ×ˢ e.cutoff k := by
  intro p hp
  obtain ⟨⟨hn, hm⟩, hk⟩ := (prod d e).mem_cutoff.mp hp
  rw [prod_degree] at hk
  have hn0 : 0 ≤ d.degree p.1 := d.degree_nonneg hn
  have hm0 : 0 ≤ e.degree p.2 := e.degree_nonneg hm
  exact ⟨d.mem_cutoff.mpr ⟨hn, by omega⟩, e.mem_cutoff.mpr ⟨hm, by omega⟩⟩

/-- Finite indexed product of positive degree structures over `[Fintype ι]`, with coordinatewise
allowed monoid `AddSubmonoid.pi Set.univ (fun i ↦ (d i).monoid)` and sum degree
`x ↦ ∑ i, (d i).degree (x i)`. -/
def pi {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
    (d : ∀ i, PositiveDegrees (N i)) : PositiveDegrees (∀ i, N i) where
  monoid := AddSubmonoid.pi Set.univ fun i ↦ (d i).monoid
  degree :=
    { toFun := fun x ↦ ∑ i, (d i).degree (x i)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib] }
  degree_pos {x} hx hne := by
    have hnonneg : ∀ i, 0 ≤ (d i).degree (x i) := fun i ↦
      (d i).degree_nonneg (hx i (Set.mem_univ i))
    have hex : ∃ i, x i ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 0 < (d i₀).degree (x i₀) :=
      (d i₀).degree_pos (hx i₀ (Set.mem_univ i₀)) hi₀
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i₀))
  finite_le k := by
    refine (Set.Finite.pi fun i ↦ (d i).finite_cutoff k).subset ?_
    intro x ⟨hx, hk⟩ i _
    exact (d i).mem_cutoff.mpr ⟨hx i (Set.mem_univ i),
      (Finset.single_le_sum
        (fun j _ ↦ (d j).degree_nonneg (hx j (Set.mem_univ j)))
        (Finset.mem_univ i)).trans hk⟩

/-- The allowed monoid of `pi d` is the coordinatewise product `AddSubmonoid.pi Set.univ`. -/
@[simp, grind =]
theorem pi_monoid {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
    (d : ∀ i, PositiveDegrees (N i)) :
    (pi d).monoid = AddSubmonoid.pi Set.univ fun i ↦ (d i).monoid := by rfl

/-- Coordinatewise membership criterion for `(pi d).monoid`. -/
@[grind =]
theorem mem_pi_monoid {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
    (d : ∀ i, PositiveDegrees (N i)) {x : ∀ i, N i} :
    x ∈ (pi d).monoid ↔ ∀ i, x i ∈ (d i).monoid := by
  simp [pi_monoid, AddSubmonoid.mem_pi]

/-- The degree of `x` in `pi d` is the sum `∑ i, (d i).degree (x i)`. -/
@[simp, grind =]
theorem pi_degree {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
    (d : ∀ i, PositiveDegrees (N i)) (x : ∀ i, N i) :
    (pi d).degree x = ∑ i, (d i).degree (x i) := by rfl

/-- Every degree cutoff of a finite indexed product of positive degree structures lies in the
product of the coordinate degree cutoffs. -/
theorem cutoff_pi_subset {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
    (d : ∀ i, PositiveDegrees (N i)) (k : ℕ) :
    (pi d).cutoff k ⊆ Set.univ.pi fun i ↦ (d i).cutoff k := by
  intro x hx i _
  obtain ⟨hxm, hk⟩ := (pi d).mem_cutoff.mp hx
  rw [pi_degree] at hk
  exact (d i).mem_cutoff.mpr ⟨hxm i (Set.mem_univ i),
    (Finset.single_le_sum
      (fun j _ ↦ (d j).degree_nonneg (hxm j (Set.mem_univ j)))
      (Finset.mem_univ i)).trans hk⟩

/-- The finite indexed product of copies of `nonnegIntegers` over `ι` coincides with the standard
orthant positive degree structure `orthant ι`. -/
@[simp]
theorem pi_const_nonnegIntegers (ι : Type*) [Fintype ι] :
    pi (fun _ : ι ↦ TauCeti.PositiveDegrees.nonnegIntegers) =
      TauCeti.PositiveDegrees.orthant ι := by
  ext x
  · simp [AddSubmonoid.mem_pi]
  · simp

end Products

end PositiveDegrees

namespace PositiveDegreeMap

section FunctorialMaps

variable {N M N₁ M₁ N₂ M₂ : Type*} [AddCommMonoid N] [AddCommMonoid M]
  [AddCommMonoid N₁] [AddCommMonoid M₁] [AddCommMonoid N₂] [AddCommMonoid M₂]

/-- Canonical identity-modulus morphism from a pullback positive degree structure
`PaperLib.PositiveDegrees.comap e P f hP hinj` to `e` along `f`. -/
def ofComap (e : PositiveDegrees M) (P : AddSubmonoid N) (f : N →+ M)
    (hP : ∀ n ∈ P, f n ∈ e.monoid) (hinj : Set.InjOn f P) :
    PositiveDegreeMap (PositiveDegrees.comap e P f hP hinj) e where
  toAddMonoidHom := f
  map_mem hn := hP _ hn
  map_ne_zero hn hne hfn := hne (hinj hn P.zero_mem (by simpa using hfn))
  modulus := fun k ↦ k
  monotone_modulus := monotone_id
  degree_gt _ _ h := h

/-- Evaluating `ofComap e P f hP hinj` at `n : N` yields `f n`. -/
@[simp, grind =]
theorem ofComap_apply (e : PositiveDegrees M) (P : AddSubmonoid N) (f : N →+ M)
    (hP : ∀ n ∈ P, f n ∈ e.monoid) (hinj : Set.InjOn f P) (n : N) :
    ofComap e P f hP hinj n = f n := by rfl

/-- The cutoff modulus of `ofComap e P f hP hinj` is the identity on `ℕ`. -/
@[simp, grind =]
theorem ofComap_modulus (e : PositiveDegrees M) (P : AddSubmonoid N) (f : N →+ M)
    (hP : ∀ n ∈ P, f n ∈ e.monoid) (hinj : Set.InjOn f P) (k : ℕ) :
    (ofComap e P f hP hinj).modulus k = k := by rfl

/-- Canonical identity-modulus inclusion morphism from a restricted positive degree structure
`PaperLib.PositiveDegrees.mono d P hP` to `d`. -/
def ofMono (d : PositiveDegrees N) (P : AddSubmonoid N) (hP : P ≤ d.monoid) :
    PositiveDegreeMap (PositiveDegrees.mono d P hP) d :=
  ofComap d P (AddMonoidHom.id N) (fun _ hn ↦ hP hn) Function.injective_id.injOn

/-- Evaluating `ofMono d P hP` at `n : N` yields `n`. -/
@[simp, grind =]
theorem ofMono_apply (d : PositiveDegrees N) (P : AddSubmonoid N) (hP : P ≤ d.monoid) (n : N) :
    ofMono d P hP n = n := by rfl

/-- The cutoff modulus of `ofMono d P hP` is the identity on `ℕ`. -/
@[simp, grind =]
theorem ofMono_modulus (d : PositiveDegrees N) (P : AddSubmonoid N) (hP : P ≤ d.monoid) (k : ℕ) :
    (ofMono d P hP).modulus k = k := by rfl

/-- Forward identity-modulus morphism transporting `d` to `PaperLib.PositiveDegrees.mapEquiv d φ`
along an additive equivalence `φ : N ≃+ M`. -/
def ofAddEquiv (d : PositiveDegrees N) (φ : N ≃+ M) :
    PositiveDegreeMap d (PositiveDegrees.mapEquiv d φ) where
  toAddMonoidHom := φ.toAddMonoidHom
  map_mem hn := ⟨_, hn, rfl⟩
  map_ne_zero _ hne hφ := hne (φ.injective (by simpa using hφ))
  modulus := fun k ↦ k
  monotone_modulus := monotone_id
  degree_gt _ _ h := by simpa using h

/-- Evaluating `ofAddEquiv d φ` at `n : N` yields `φ n`. -/
@[simp, grind =]
theorem ofAddEquiv_apply (d : PositiveDegrees N) (φ : N ≃+ M) (n : N) :
    ofAddEquiv d φ n = φ n := by rfl

/-- The cutoff modulus of `ofAddEquiv d φ` is the identity on `ℕ`. -/
@[simp, grind =]
theorem ofAddEquiv_modulus (d : PositiveDegrees N) (φ : N ≃+ M) (k : ℕ) :
    (ofAddEquiv d φ).modulus k = k := by rfl

/-- Inverse identity-modulus morphism from `PaperLib.PositiveDegrees.mapEquiv d φ` back to `d`
along `φ.symm`. -/
def ofAddEquivSymm (d : PositiveDegrees N) (φ : N ≃+ M) :
    PositiveDegreeMap (PositiveDegrees.mapEquiv d φ) d :=
  ofComap d (d.monoid.map φ.toAddMonoidHom) φ.symm.toAddMonoidHom
    (by
      rintro m ⟨n, hn, rfl⟩
      simpa using hn)
    φ.symm.injective.injOn

/-- Evaluating `ofAddEquivSymm d φ` at `m : M` yields `φ.symm m`. -/
@[simp, grind =]
theorem ofAddEquivSymm_apply (d : PositiveDegrees N) (φ : N ≃+ M) (m : M) :
    ofAddEquivSymm d φ m = φ.symm m := by rfl

/-- The cutoff modulus of `ofAddEquivSymm d φ` is the identity on `ℕ`. -/
@[simp, grind =]
theorem ofAddEquivSymm_modulus (d : PositiveDegrees N) (φ : N ≃+ M) (k : ℕ) :
    (ofAddEquivSymm d φ).modulus k = k := by rfl

/-- Composing `ofAddEquivSymm d φ` after `ofAddEquiv d φ` yields the identity morphism on `d`. -/
@[simp]
theorem ofAddEquivSymm_comp_ofAddEquiv (d : PositiveDegrees N) (φ : N ≃+ M) :
    (ofAddEquivSymm d φ).comp (ofAddEquiv d φ) = TauCeti.PositiveDegreeMap.id d := by
  ext n <;> simp

/-- Composing `ofAddEquiv d φ` after `ofAddEquivSymm d φ` yields the identity morphism on
`PaperLib.PositiveDegrees.mapEquiv d φ`. -/
@[simp]
theorem ofAddEquiv_comp_ofAddEquivSymm (d : PositiveDegrees N) (φ : N ≃+ M) :
    (ofAddEquiv d φ).comp (ofAddEquivSymm d φ) =
      TauCeti.PositiveDegreeMap.id (PositiveDegrees.mapEquiv d φ) := by
  ext m <;> simp

/-- Left coordinate inclusion `n ↦ (n, 0)` as an identity-modulus morphism
`d → PaperLib.PositiveDegrees.prod d e`. -/
def inl (d : PositiveDegrees N) (e : PositiveDegrees M) :
    PositiveDegreeMap d (PositiveDegrees.prod d e) where
  toAddMonoidHom := AddMonoidHom.inl N M
  map_mem hn := ⟨hn, e.monoid.zero_mem⟩
  map_ne_zero _ hne h := hne (congrArg Prod.fst h)
  modulus := fun k ↦ k
  monotone_modulus := monotone_id
  degree_gt _ _ h := by simpa using h

/-- Evaluating `inl d e` at `n : N` yields `(n, 0)`. -/
@[simp, grind =]
theorem inl_apply (d : PositiveDegrees N) (e : PositiveDegrees M) (n : N) :
    inl d e n = (n, 0) := by rfl

/-- The cutoff modulus of `inl d e` is the identity on `ℕ`. -/
@[simp, grind =]
theorem inl_modulus (d : PositiveDegrees N) (e : PositiveDegrees M) (k : ℕ) :
    (inl d e).modulus k = k := by rfl

/-- Right coordinate inclusion `m ↦ (0, m)` as an identity-modulus morphism
`e → PaperLib.PositiveDegrees.prod d e`. -/
def inr (d : PositiveDegrees N) (e : PositiveDegrees M) :
    PositiveDegreeMap e (PositiveDegrees.prod d e) where
  toAddMonoidHom := AddMonoidHom.inr N M
  map_mem hm := ⟨d.monoid.zero_mem, hm⟩
  map_ne_zero _ hne h := hne (congrArg Prod.snd h)
  modulus := fun k ↦ k
  monotone_modulus := monotone_id
  degree_gt _ _ h := by simpa using h

/-- Evaluating `inr d e` at `m : M` yields `(0, m)`. -/
@[simp, grind =]
theorem inr_apply (d : PositiveDegrees N) (e : PositiveDegrees M) (m : M) :
    inr d e m = (0, m) := by rfl

/-- The cutoff modulus of `inr d e` is the identity on `ℕ`. -/
@[simp, grind =]
theorem inr_modulus (d : PositiveDegrees N) (e : PositiveDegrees M) (k : ℕ) :
    (inr d e).modulus k = k := by rfl

/-- Product of two morphisms of positive degree structures, with underlying map
`T₁.toAddMonoidHom.prodMap T₂.toAddMonoidHom` and sum modulus `k ↦ T₁.modulus k + T₂.modulus k`. -/
def prodMap {d₁ : PositiveDegrees N₁} {e₁ : PositiveDegrees M₁}
    {d₂ : PositiveDegrees N₂} {e₂ : PositiveDegrees M₂}
    (T₁ : PositiveDegreeMap d₁ e₁) (T₂ : PositiveDegreeMap d₂ e₂) :
    PositiveDegreeMap (PositiveDegrees.prod d₁ d₂) (PositiveDegrees.prod e₁ e₂) where
  toAddMonoidHom := T₁.toAddMonoidHom.prodMap T₂.toAddMonoidHom
  map_mem hp := ⟨T₁.map_mem hp.1, T₂.map_mem hp.2⟩
  map_ne_zero {p} hp hne h := by
    rcases p with ⟨n₁, n₂⟩
    by_cases hn₁ : n₁ = 0
    · have hn₂ : n₂ ≠ 0 := fun hn₂ ↦ hne (Prod.ext hn₁ hn₂)
      exact T₂.map_ne_zero hp.2 hn₂ (congrArg Prod.snd h)
    · exact T₁.map_ne_zero hp.1 hn₁ (congrArg Prod.fst h)
  modulus k := T₁.modulus k + T₂.modulus k
  monotone_modulus k l hkl := Nat.add_le_add (T₁.monotone_modulus hkl) (T₂.monotone_modulus hkl)
  degree_gt {p} k hp hgt := by
    rcases p with ⟨n₁, n₂⟩
    rw [PositiveDegrees.prod_degree] at hgt ⊢
    change ((T₁.modulus k : ℤ) + (T₂.modulus k : ℤ)) < d₁.degree n₁ + d₂.degree n₂ at hgt
    change (k : ℤ) < e₁.degree (T₁ n₁) + e₂.degree (T₂ n₂)
    by_cases h₁ : (T₁.modulus k : ℤ) < d₁.degree n₁
    · have ht₁ : (k : ℤ) < e₁.degree (T₁ n₁) := T₁.degree_gt k hp.1 h₁
      have ht₂ : 0 ≤ e₂.degree (T₂ n₂) := e₂.degree_nonneg (T₂.map_mem hp.2)
      omega
    · have h₂ : (T₂.modulus k : ℤ) < d₂.degree n₂ := by omega
      have ht₂ : (k : ℤ) < e₂.degree (T₂ n₂) := T₂.degree_gt k hp.2 h₂
      have ht₁ : 0 ≤ e₁.degree (T₁ n₁) := e₁.degree_nonneg (T₁.map_mem hp.1)
      omega

/-- Evaluating `prodMap T₁ T₂` at `p : N₁ × N₂` acts coordinatewise as `(T₁ p.1, T₂ p.2)`. -/
@[simp, grind =]
theorem prodMap_apply {d₁ : PositiveDegrees N₁} {e₁ : PositiveDegrees M₁}
    {d₂ : PositiveDegrees N₂} {e₂ : PositiveDegrees M₂}
    (T₁ : PositiveDegreeMap d₁ e₁) (T₂ : PositiveDegreeMap d₂ e₂) (p : N₁ × N₂) :
    prodMap T₁ T₂ p = (T₁ p.1, T₂ p.2) := by rfl

/-- The cutoff modulus of `prodMap T₁ T₂` at `k : ℕ` is `T₁.modulus k + T₂.modulus k`. -/
@[simp, grind =]
theorem prodMap_modulus {d₁ : PositiveDegrees N₁} {e₁ : PositiveDegrees M₁}
    {d₂ : PositiveDegrees N₂} {e₂ : PositiveDegrees M₂}
    (T₁ : PositiveDegreeMap d₁ e₁) (T₂ : PositiveDegreeMap d₂ e₂) (k : ℕ) :
    (prodMap T₁ T₂).modulus k = T₁.modulus k + T₂.modulus k := by rfl

end FunctorialMaps

section Tighten

open TauCeti.PositiveDegreeMap (ofFinitePreimage ofFinitePreimage_apply
  ofFinitePreimage_modulus_le_iff id_modulus)

variable {N M : Type*} [AddCommMonoid N] [AddCommMonoid M]
variable {d : PositiveDegrees N} {e : PositiveDegrees M}

/-- For every morphism of positive degree structures `T : PositiveDegreeMap d e` and target cutoff
`k : ℕ`, the inverse cutoff set `{n ∈ d.monoid | e.degree (T n) ≤ k}` is finite. -/
theorem finite_preimage_le (T : PositiveDegreeMap d e) (k : ℕ) :
    {n : N | n ∈ d.monoid ∧ e.degree (T n) ≤ k}.Finite :=
  (d.finite_cutoff (T.modulus k)).subset fun _ hn ↦
    d.mem_cutoff.mpr ⟨hn.1, T.degree_le k hn.1 hn.2⟩

/-- Existence criterion for morphisms of positive degree structures: an additive homomorphism
`T : N →+ M` mapping `d.monoid` into `e.monoid` underlies a `PositiveDegreeMap d e` if and only if
every inverse cutoff set `{n ∈ d.monoid | e.degree (T n) ≤ k}` is finite. -/
theorem exists_iff_finite_preimage (T : N →+ M)
    (hmem : ∀ n ∈ d.monoid, T n ∈ e.monoid) :
    (∃ U : PositiveDegreeMap d e, ∀ n, U n = T n) ↔
      ∀ k : ℕ, {n : N | n ∈ d.monoid ∧ e.degree (T n) ≤ k}.Finite := by
  constructor
  · rintro ⟨U, hU⟩ k
    refine (finite_preimage_le U k).subset fun n hn ↦ ?_
    exact ⟨hn.1, by simpa [hU n] using hn.2⟩
  · intro hfin
    exact ⟨ofFinitePreimage T hmem hfin, ofFinitePreimage_apply T hmem hfin⟩

/-- At target cutoff `0`, the finite-preimage minimal modulus vanishes because only `0` can map to
target degree at most `0`. -/
theorem ofFinitePreimage_modulus_zero (T : N →+ M)
    (hmem : ∀ n ∈ d.monoid, T n ∈ e.monoid)
    (hfin : ∀ k : ℕ, {n : N | n ∈ d.monoid ∧ e.degree (T n) ≤ k}.Finite) :
    (ofFinitePreimage (d := d) (e := e) T hmem hfin).modulus 0 = 0 := by
  refine Nat.eq_zero_of_le_zero ((ofFinitePreimage_modulus_le_iff T hmem hfin 0 0).mpr ?_)
  intro n hn hk
  let W := ofFinitePreimage (d := d) (e := e) T hmem hfin
  have hTn0 : W n = 0 := by
    rw [ofFinitePreimage_apply]
    exact (e.degree_eq_zero_iff (hmem n hn)).mp
      (le_antisymm (by simpa using hk) (e.degree_nonneg (hmem n hn)))
  have hn0 : n = 0 := by
    by_contra hne
    exact W.map_ne_zero hn hne hTn0
  simp [hn0]

/-- Pointwise minimality of `ofFinitePreimage`: its modulus is bounded above by the modulus of any
`PositiveDegreeMap` agreeing with `T` on `d.monoid`. -/
theorem ofFinitePreimage_modulus_le (T : N →+ M)
    (hmem : ∀ n ∈ d.monoid, T n ∈ e.monoid)
    (hfin : ∀ k : ℕ, {n : N | n ∈ d.monoid ∧ e.degree (T n) ≤ k}.Finite)
    (U : PositiveDegreeMap d e) (hU : ∀ n ∈ d.monoid, U n = T n) (k : ℕ) :
    (ofFinitePreimage (d := d) (e := e) T hmem hfin).modulus k ≤ U.modulus k := by
  refine (ofFinitePreimage_modulus_le_iff T hmem hfin k (U.modulus k)).mpr ?_
  intro n hn hk
  exact U.degree_le k hn (by simpa [hU n hn] using hk)

/-- The tightened morphism associated to `T : PositiveDegreeMap d e`, retaining the same underlying
additive homomorphism and replacing `T.modulus` by the pointwise minimal valid cutoff modulus
`k ↦ sup {d.degree n | n ∈ d.monoid ∧ e.degree (T n) ≤ k}`. -/
noncomputable def tighten (T : PositiveDegreeMap d e) : PositiveDegreeMap d e :=
  ofFinitePreimage T.toAddMonoidHom (fun _ hn ↦ T.map_mem hn) (finite_preimage_le T)

/-- Tightening preserves the underlying additive homomorphism of `T`. -/
@[simp, grind =]
theorem tighten_apply (T : PositiveDegreeMap d e) (n : N) :
    tighten T n = T n :=
  ofFinitePreimage_apply _ _ _ n

/-- The tightened cutoff modulus is characterized at each order `k` as the least upper bound of
source degrees `d.degree n` over `n ∈ d.monoid` with `e.degree (T n) ≤ k`. -/
theorem tighten_modulus_le_iff (T : PositiveDegreeMap d e) (k l : ℕ) :
    (tighten T).modulus k ≤ l ↔ ∀ n ∈ d.monoid, e.degree (T n) ≤ k → d.degree n ≤ l :=
  ofFinitePreimage_modulus_le_iff _ _ _ k l

/-- At target cutoff `0`, the tightened cutoff modulus vanishes. -/
@[simp, grind =]
theorem tighten_modulus_zero (T : PositiveDegreeMap d e) :
    (tighten T).modulus 0 = 0 :=
  ofFinitePreimage_modulus_zero _ _ _

/-- Pointwise minimality of `tighten`: for every morphism `U : PositiveDegreeMap d e` agreeing with
`T` on `d.monoid`, `(tighten T).modulus k ≤ U.modulus k` for all `k : ℕ`. -/
theorem tighten_modulus_le_of_eqOn (T U : PositiveDegreeMap d e)
    (hU : ∀ n ∈ d.monoid, U n = T n) (k : ℕ) :
    (tighten T).modulus k ≤ U.modulus k :=
  ofFinitePreimage_modulus_le _ _ _ U hU k

/-- Every morphism's cutoff modulus dominates its tightened cutoff modulus pointwise. -/
theorem tighten_modulus_le (T : PositiveDegreeMap d e) (k : ℕ) :
    (tighten T).modulus k ≤ T.modulus k :=
  tighten_modulus_le_of_eqOn T T (fun _ _ ↦ rfl) k

/-- Two morphisms agreeing globally as additive homomorphisms have equal tightenings. -/
theorem tighten_eq_of_eq (T U : PositiveDegreeMap d e) (h : ∀ n, T n = U n) :
    tighten T = tighten U := by
  refine TauCeti.PositiveDegreeMap.ext (fun n ↦ by simp [h n]) fun k ↦ ?_
  exact le_antisymm
    (tighten_modulus_le_of_eqOn T (tighten U) (fun m _ ↦ by simp [h m]) k)
    (tighten_modulus_le_of_eqOn U (tighten T) (fun m _ ↦ by simp [h m]) k)

/-- Tightening is idempotent. -/
@[simp]
theorem tighten_tighten (T : PositiveDegreeMap d e) :
    tighten (tighten T) = tighten T :=
  tighten_eq_of_eq (tighten T) T (tighten_apply T)

/-- Tightening absorbs modulus enlargement. -/
@[simp]
theorem tighten_enlarge (T : PositiveDegreeMap d e) (μ : ℕ → ℕ)
    (hμ : Monotone μ) (hle : ∀ k, T.modulus k ≤ μ k) :
    tighten (T.enlarge μ hμ hle) = tighten T :=
  tighten_eq_of_eq _ T fun n ↦ T.enlarge_apply μ hμ hle n

/-- Tightening interacts cleanly with `prodMap` composition. -/
theorem tighten_prodMap_comp {N₁ M₁ N₂ M₂ N₃ M₃ : Type*}
    [AddCommMonoid N₁] [AddCommMonoid M₁] [AddCommMonoid N₂] [AddCommMonoid M₂]
    [AddCommMonoid N₃] [AddCommMonoid M₃]
    {d₁ : PositiveDegrees N₁} {e₁ : PositiveDegrees M₁} {f₁ : PositiveDegrees N₃}
    {d₂ : PositiveDegrees N₂} {e₂ : PositiveDegrees M₂} {f₂ : PositiveDegrees M₃}
    (U₁ : PositiveDegreeMap e₁ f₁) (U₂ : PositiveDegreeMap e₂ f₂)
    (T₁ : PositiveDegreeMap d₁ e₁) (T₂ : PositiveDegreeMap d₂ e₂) :
    tighten ((prodMap U₁ U₂).comp (prodMap T₁ T₂)) =
      tighten (prodMap (U₁.comp T₁) (U₂.comp T₂)) :=
  tighten_eq_of_eq _ _ fun _ ↦ by
    simp only [TauCeti.PositiveDegreeMap.comp_apply, prodMap_apply]

/-- Tightening absorbs the coordinate-sum modulus overhead when composing `prodMap` with `inl`. -/
theorem tighten_prodMap_comp_inl {N₁ M₁ N₃ M₃ : Type*}
    [AddCommMonoid N₁] [AddCommMonoid M₁] [AddCommMonoid N₃] [AddCommMonoid M₃]
    {d₁ : PositiveDegrees N₁} {e₁ : PositiveDegrees M₁}
    {d₂ : PositiveDegrees N₃} {e₂ : PositiveDegrees M₃}
    (T₁ : PositiveDegreeMap d₁ e₁) (T₂ : PositiveDegreeMap d₂ e₂) :
    tighten ((prodMap T₁ T₂).comp (inl d₁ d₂)) = tighten ((inl e₁ e₂).comp T₁) :=
  tighten_eq_of_eq _ _ fun _ ↦ by
    simp only [TauCeti.PositiveDegreeMap.comp_apply, prodMap_apply, inl_apply,
      TauCeti.PositiveDegreeMap.map_zero]

/-- Tightening absorbs the coordinate-sum modulus overhead when composing `prodMap` with `inr`. -/
theorem tighten_prodMap_comp_inr {N₁ M₁ N₃ M₃ : Type*}
    [AddCommMonoid N₁] [AddCommMonoid M₁] [AddCommMonoid N₃] [AddCommMonoid M₃]
    {d₁ : PositiveDegrees N₁} {e₁ : PositiveDegrees M₁}
    {d₂ : PositiveDegrees N₃} {e₂ : PositiveDegrees M₃}
    (T₁ : PositiveDegreeMap d₁ e₁) (T₂ : PositiveDegreeMap d₂ e₂) :
    tighten ((prodMap T₁ T₂).comp (inr d₁ d₂)) = tighten ((inr e₁ e₂).comp T₂) :=
  tighten_eq_of_eq _ _ fun _ ↦ by
    simp only [TauCeti.PositiveDegreeMap.comp_apply, prodMap_apply, inr_apply,
      TauCeti.PositiveDegreeMap.map_zero]

/-- Enlarging `id nonnegIntegers` to modulus `k ↦ k + 1` and then tightening restores
`id nonnegIntegers`. -/
theorem enlarge_id_nonnegIntegers_tighten :
    tighten ((TauCeti.PositiveDegreeMap.id TauCeti.PositiveDegrees.nonnegIntegers).enlarge
      (fun k ↦ k + 1) (monotone_id.add_const 1) (by simp)) =
      TauCeti.PositiveDegreeMap.id TauCeti.PositiveDegrees.nonnegIntegers := by
  let T := (TauCeti.PositiveDegreeMap.id TauCeti.PositiveDegrees.nonnegIntegers).enlarge
    (fun k ↦ k + 1) (monotone_id.add_const 1) (by simp)
  refine TauCeti.PositiveDegreeMap.ext (fun n ↦ by simp) fun k ↦ ?_
  refine le_antisymm ?_ ?_
  · exact tighten_modulus_le_of_eqOn T
      (TauCeti.PositiveDegreeMap.id TauCeti.PositiveDegrees.nonnegIntegers)
      (fun n _ ↦ by simp [T]) k
  · rw [id_modulus]
    have hk := (tighten T).degree_le k (n := (k : ℤ))
      (TauCeti.PositiveDegrees.mem_nonnegIntegers_monoid.mpr (Int.natCast_nonneg k))
      (by simp [T])
    simp only [TauCeti.PositiveDegrees.nonnegIntegers_degree, Nat.cast_le] at hk
    exact hk

/-- There exists a morphism on `TauCeti.PositiveDegrees.nonnegIntegers` whose original modulus at
`0` is strictly larger than its tightened modulus at `0`. -/
theorem exists_tighten_modulus_zero_lt :
    ∃ T : PositiveDegreeMap TauCeti.PositiveDegrees.nonnegIntegers
        TauCeti.PositiveDegrees.nonnegIntegers,
      (tighten T).modulus 0 < T.modulus 0 ∧
        tighten T = TauCeti.PositiveDegreeMap.id TauCeti.PositiveDegrees.nonnegIntegers := by
  refine ⟨(TauCeti.PositiveDegreeMap.id TauCeti.PositiveDegrees.nonnegIntegers).enlarge
    (fun k ↦ k + 1) (monotone_id.add_const 1) (by simp), ?_,
    enlarge_id_nonnegIntegers_tighten⟩
  simp

end Tighten

end PositiveDegreeMap

namespace PositiveDegrees

/-- Automatic linear source-degree bound on finitely generated monoids: if `d.monoid` is finitely
generated and `T : N →+ M` preserves allowed and nonzero degrees into `e`, then some natural
constant `c` satisfies `d.degree n ≤ c * e.degree (T n)` for all `n ∈ d.monoid`. -/
theorem exists_degree_le_mul_of_fg {N M : Type*} [AddCommMonoid N] [AddCommMonoid M]
    (d : PositiveDegrees N) (e : PositiveDegrees M) (hP : d.monoid.FG) (T : N →+ M)
    (hmem : ∀ n ∈ d.monoid, T n ∈ e.monoid)
    (hne : ∀ n ∈ d.monoid, n ≠ 0 → T n ≠ 0) :
    ∃ c : ℕ, ∀ n ∈ d.monoid, d.degree n ≤ c * e.degree (T n) :=
  hP.exists_degree_le_mul d.degree (e.degree.comp T) fun n hn hn0 ↦
    e.degree_pos (hmem n hn) (hne n hn hn0)

end PositiveDegrees

namespace PositiveDegreeMap

section FGLinearModulus

open TauCeti.PositiveDegreeMap (changeDegree changeDegree_modulus_le_iff)

/-- On a finitely generated allowed monoid `d.monoid = e.monoid`, the canonical change-of-degree
morphism `changeDegree d e hP` has linearly bounded cutoff modulus. -/
theorem changeDegree_modulus_le_linear_of_fg {N : Type*} [AddCommMonoid N]
    (d e : PositiveDegrees N) (hP : d.monoid = e.monoid) (hfg : d.monoid.FG) :
    ∃ c : ℕ, ∀ k : ℕ, (changeDegree d e hP).modulus k ≤ c * k := by
  obtain ⟨c, hc⟩ := PositiveDegrees.exists_degree_le_mul_of_fg d e hfg (AddMonoidHom.id N)
    (fun _ hn ↦ hP ▸ hn) (fun _ _ hn0 ↦ hn0)
  refine ⟨c, fun k ↦ (changeDegree_modulus_le_iff d e hP k (c * k)).mpr ?_⟩
  intro n hn hk
  have hbound := hc n hn
  have hmul : (c : ℤ) * e.degree n ≤ (c : ℤ) * k :=
    mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg c)
  simpa [Nat.cast_mul] using hbound.trans hmul

end FGLinearModulus

end PositiveDegreeMap

namespace PositiveDegrees

section Sharpness

open TauCeti.PositiveDegrees.Examples

/-- The linear wedge monoid `Examples.wedgeDegrees.monoid` is not finitely generated, witnessing
sharpness of finite generation for automatic existence of cutoff moduli along `snd`. -/
theorem not_fg_wedgeDegrees_monoid : ¬ wedgeDegrees.monoid.FG := by
  intro hfg
  refine not_exists_positiveDegreeMap_wedge_snd ?_
  refine ⟨TauCeti.PositiveDegreeMap.ofFG (AddMonoidHom.snd ℤ ℤ)
    (fun _ hn ↦ snd_mem_nonnegIntegers_monoid hn)
    (fun _ hn hne ↦ snd_ne_zero_of_mem_wedgeDegrees hn hne) hfg, ?_⟩
  intro n
  simp

/-- On the quadratic wedge, the change-of-degree modulus from `δ(a, b) = a` to `δ'(a, b) = b`
equals `k ^ 2` and therefore admits no global linear upper bound `c * k`. -/
theorem not_exists_linear_changeDegree_quadraticWedge :
    ¬ ∃ c : ℕ, ∀ k : ℕ,
      (TauCeti.PositiveDegreeMap.changeDegree quadraticWedgeFst quadraticWedgeSnd
        quadraticWedgeFst_monoid_eq_quadraticWedgeSnd_monoid).modulus k ≤ c * k := by
  rintro ⟨c, hc⟩
  have hspec := hc (c + 1)
  rw [changeDegree_quadraticWedgeFst_snd_modulus] at hspec
  nlinarith

/-- Consequently, the quadratic wedge monoid `Examples.quadraticWedgeMonoid` is not finitely
generated. -/
theorem not_fg_quadraticWedgeMonoid : ¬ quadraticWedgeMonoid.FG := by
  intro hfg
  rw [← quadraticWedgeFst_monoid] at hfg
  exact not_exists_linear_changeDegree_quadraticWedge
    (PositiveDegreeMap.changeDegree_modulus_le_linear_of_fg
      quadraticWedgeFst quadraticWedgeSnd
      quadraticWedgeFst_monoid_eq_quadraticWedgeSnd_monoid hfg)

end Sharpness

-- Sanity check: binary products and coordinate inclusions behave non-trivially on `nonnegIntegers`.
example :
    let d := PositiveDegrees.prod TauCeti.PositiveDegrees.nonnegIntegers
      (TauCeti.PositiveDegrees.nonnegIntegers.scale 2)
    (2, 3) ∈ d.monoid ∧ d.degree (2, 3) = 8 ∧
      PositiveDegreeMap.inl TauCeti.PositiveDegrees.nonnegIntegers
        (TauCeti.PositiveDegrees.nonnegIntegers.scale 2) 5 = (5, 0) := by
  intro d
  refine ⟨⟨?_, ?_⟩, ?_, rfl⟩
  · exact TauCeti.PositiveDegrees.mem_nonnegIntegers_monoid.mpr (by norm_num)
  · simp [TauCeti.PositiveDegrees.scale_monoid, TauCeti.PositiveDegrees.mem_nonnegIntegers_monoid]
  · simp [d]

end PositiveDegrees

end PaperLib
