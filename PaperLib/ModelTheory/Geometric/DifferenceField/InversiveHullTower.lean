/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.RingHom.Flat
public import PaperLib.ModelTheory.Geometric.DifferenceField.InversiveHull

/-!
# Level Subring and Subfield Towers of the Inversive Hull

This module develops the canonical ascending level filtration of the inversive hull
`σ.InversiveHull` of a commutative difference ring `(R, σ)` and the corresponding level subfield
tower $K_0 \subseteq K_1 \subseteq K_2 \subseteq \cdots$ of a difference field `(K, σ)`, together
with level isomorphisms, shift equivalences, flatness of transition maps, characterizations of
inversiveness, and an unconditional strict-tower witness on univariate rational function fields.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `RingHom.inversiveHullSubringLevel`: the $m$-th level subring
  $R_m = (\sigma.\mathrm{toInversiveHullAt}\,m).\mathrm{range}$ inside `σ.InversiveHull`.
* `RingHom.inversiveHullSubringLevelEquivOfInjective`: ring isomorphism $R \simeq_{+\cdot} R_m$
  when $\sigma : R \to R$ is injective.
* `RingHom.inversiveHullLevel`: the $m$-th level subfield
  $K_m = (\sigma.\mathrm{toInversiveHullAt}\,m).\mathrm{fieldRange}$ inside `σ.InversiveHull`.
* `RingHom.inversiveHullLevelEquiv`, `RingHom.inversiveHullLevelAutSuccEquiv`: canonical field
  isomorphisms $K \simeq_{+\cdot} K_m$ and one-step shift equivalences
  $K_{m+1} \simeq_{+\cdot} K_m$.
* `RingHom.toInversiveHullAtZeroHom`: base-field embedding $K \to K_m$ sending $c \mapsto [c, 0]$.
* `RatFunc.diffSqEndo`: the squaring difference endomorphism $X \mapsto X^2$ on `RatFunc k`.

## Main results

* `RingHom.inversiveHullSubringLevel_mono`, `RingHom.iSup_inversiveHullSubringLevel`,
  `RingHom.map_inversiveHullAut_inversiveHullSubringLevel_succ`,
  `RingHom.mem_inversiveHullSubringLevel_iff_iterate_mem_zero`,
  `RingHom.inversiveHullSubringLevel_eq_comap_pow`: monotonicity, directed exhaustion, and
  automorphism shift/preimage identities for the subring filtration.
* `RingHom.toSubring_inversiveHullLevel`, `RingHom.inversiveHullLevel_mono`,
  `RingHom.iSup_inversiveHullLevel`, `RingHom.mem_inversiveHullLevel_iff_iterate_mem_zero`,
  `RingHom.inversiveHullLevel_eq_comap_pow`, `RingHom.inversiveHullLevel_eq_map_symm_pow`:
  matching filtration and preimage identities for the subfield tower.
* `RingHom.inversiveHullLevelAutSuccEquiv_comp_toInversiveHullAtZeroHom`,
  `RingHom.flat_inclusion_inversiveHullLevel`, `RingHom.flat_toInversiveHull`: $\sigma$-semilinear
  intertwining of base-field embeddings and flatness of all transition and level homomorphisms.
* `RingHom.isInversive_iff_inversiveHullLevel_zero_eq_top`,
  `RingHom.isInversive_iff_inversiveHullLevel_zero_eq_one`,
  `RingHom.strictMono_inversiveHullLevel_iff`: characterizations of inversiveness via collapse vs.
  strict ascent of the level tower.
* `RatFunc.not_isSquare_X_ratFunc`, `RatFunc.mk_diffSqEndo_X_succ_notMem_inversiveHullLevel`,
  `RatFunc.inversiveHullLevel_diffSqEndo_lt_succ`,
  `RatFunc.strictMono_inversiveHullLevel_diffSqEndo`, `RatFunc.not_isInversive_diffSqEndo`: strict
  level tower witness on `RatFunc k` over any field.

## References

* A. Levin, *Difference Algebra*, Algebra and Applications, Vol. 8, Springer, 2008,
  `doi:10.1007/978-1-4020-6947-5`.
* Z. Chatzidakis and E. Hrushovski, *Model theory of difference fields*, Trans. Amer. Math. Soc.
  **351** (1999), no. 8, 2997–3071, `doi:10.1090/s0002-9947-99-02498-8`.
-/

public section

namespace RingHom

section InversiveHullSubringTower

variable {R : Type*} [CommRing R]

/-- The $m$-th level subring $R_m \subseteq \sigma.\mathrm{InversiveHull}$ of a commutative ring
$R$ along a ring endomorphism $\sigma : R \to R$, defined as the range of the level-$m$ ring
homomorphism `σ.toInversiveHullAt m`. -/
@[expose] def inversiveHullSubringLevel (σ : R →+* R) (m : ℕ) : Subring σ.InversiveHull :=
  (σ.toInversiveHullAt m).range

/-- Definitional equality for `RingHom.inversiveHullSubringLevel`. -/
theorem inversiveHullSubringLevel_def (σ : R →+* R) (m : ℕ) :
    σ.inversiveHullSubringLevel m = (σ.toInversiveHullAt m).range :=
  rfl

/-- Membership criterion for `RingHom.inversiveHullSubringLevel`: an element $x$ belongs to level
$m$ if and only if $x = \mathrm{mk}\,\sigma\,a\,m$ for some $a \in R$. -/
@[simp, grind =]
theorem mem_inversiveHullSubringLevel_iff {σ : R →+* R} {m : ℕ} {x : σ.InversiveHull} :
    x ∈ σ.inversiveHullSubringLevel m ↔ ∃ a : R, InversiveHull.mk σ a m = x := by
  rw [inversiveHullSubringLevel_def, RingHom.mem_range]
  simp only [toInversiveHullAt_apply]

/-- Every representative `InversiveHull.mk σ a m` belongs to `σ.inversiveHullSubringLevel m`. -/
theorem mk_mem_inversiveHullSubringLevel (σ : R →+* R) (a : R) (m : ℕ) :
    InversiveHull.mk σ a m ∈ σ.inversiveHullSubringLevel m :=
  σ.mem_inversiveHullSubringLevel_iff.mpr ⟨a, rfl⟩

/-- Every value of `σ.toInversiveHullAt m` belongs to `σ.inversiveHullSubringLevel m`. -/
theorem toInversiveHullAt_mem_inversiveHullSubringLevel (σ : R →+* R) (m : ℕ) (a : R) :
    σ.toInversiveHullAt m a ∈ σ.inversiveHullSubringLevel m :=
  σ.mk_mem_inversiveHullSubringLevel a m

/-- Level $0$ of the subring filtration equals the range of the canonical base morphism
`σ.toInversiveHull`. -/
theorem inversiveHullSubringLevel_zero (σ : R →+* R) :
    σ.inversiveHullSubringLevel 0 = σ.toInversiveHull.range := by
  rw [inversiveHullSubringLevel_def, toInversiveHull_def]

/-- The subring filtration `σ.inversiveHullSubringLevel` is monotone: $m \le n$ implies
$R_m \subseteq R_n$. -/
theorem inversiveHullSubringLevel_mono (σ : R →+* R) :
    Monotone σ.inversiveHullSubringLevel := by
  intro m n hmn x hx
  obtain ⟨a, rfl⟩ := σ.mem_inversiveHullSubringLevel_iff.mp hx
  refine σ.mem_inversiveHullSubringLevel_iff.mpr ⟨(σ^[n - m]) a, ?_⟩
  have h := InversiveHull.mk_iterate_add σ a m (n - m)
  rwa [Nat.add_sub_of_le hmn] at h

/-- Every element of `σ.InversiveHull` belongs to `σ.inversiveHullSubringLevel m` for some
$m \in \mathbb{N}$. -/
theorem exists_mem_inversiveHullSubringLevel (σ : R →+* R) (x : σ.InversiveHull) :
    ∃ m : ℕ, x ∈ σ.inversiveHullSubringLevel m := by
  obtain ⟨a, m, rfl⟩ := InversiveHull.exists_rep x
  exact ⟨m, σ.mk_mem_inversiveHullSubringLevel a m⟩

/-- Every finite subset of `σ.InversiveHull` is contained in a single level subring
`σ.inversiveHullSubringLevel m`. -/
theorem exists_subset_inversiveHullSubringLevel (σ : R →+* R) (S : Finset σ.InversiveHull) :
    ∃ m : ℕ, (S : Set σ.InversiveHull) ⊆ (σ.inversiveHullSubringLevel m : Set σ.InversiveHull) := by
  classical
  choose f hf using σ.exists_mem_inversiveHullSubringLevel
  refine ⟨S.sup f, fun x hx ↦ ?_⟩
  exact σ.inversiveHullSubringLevel_mono (Finset.le_sup (f := f) hx) (hf x)

/-- The ascending subring tower `σ.inversiveHullSubringLevel` exhausts `σ.InversiveHull`: its
supremum is `⊤`. -/
theorem iSup_inversiveHullSubringLevel (σ : R →+* R) :
    ⨆ m : ℕ, σ.inversiveHullSubringLevel m = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨m, hm⟩ := σ.exists_mem_inversiveHullSubringLevel x
  exact (le_iSup σ.inversiveHullSubringLevel m) hm

/-- Iterating `σ.inversiveHullAut` $k$ times on a representative `InversiveHull.mk σ a m` applies
$\sigma^k$ to the numerator at the same level $m$. -/
theorem inversiveHullAut_iterate_apply (σ : R →+* R) (k : ℕ) (a : R) (m : ℕ) :
    (σ.inversiveHullAut^[k]) (InversiveHull.mk σ a m) = InversiveHull.mk σ ((σ^[k]) a) m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, inversiveHullAut_apply,
      ← Function.iterate_succ_apply' (f := σ)]

/-- Iterating `σ.inversiveHullAut.symm` $k$ times on a representative `InversiveHull.mk σ a m`
increments the level by $k$. -/
theorem inversiveHullAut_symm_iterate_apply (σ : R →+* R) (k : ℕ) (a : R) (m : ℕ) :
    (σ.inversiveHullAut.symm^[k]) (InversiveHull.mk σ a m) = InversiveHull.mk σ a (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, inversiveHullAut_symm_apply, Nat.add_assoc]

/-- Applying `σ.inversiveHullAut` maps level $m + 1$ of the subring filtration surjectively onto
level $m$. -/
theorem map_inversiveHullAut_inversiveHullSubringLevel_succ (σ : R →+* R) (m : ℕ) :
    (σ.inversiveHullSubringLevel (m + 1)).map σ.inversiveHullAut.toRingHom =
      σ.inversiveHullSubringLevel m := by
  ext x
  simp only [Subring.mem_map, mem_inversiveHullSubringLevel_iff, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, by rw [inversiveHullAut_apply, InversiveHull.mk_apply_succ]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨InversiveHull.mk σ a (m + 1), ⟨a, rfl⟩,
      by rw [inversiveHullAut_apply, InversiveHull.mk_apply_succ]⟩

/-- Applying `σ.inversiveHullAut.symm` maps level $m$ of the subring filtration onto level
$m + 1$. -/
theorem map_inversiveHullAut_symm_inversiveHullSubringLevel (σ : R →+* R) (m : ℕ) :
    (σ.inversiveHullSubringLevel m).map σ.inversiveHullAut.symm.toRingHom =
      σ.inversiveHullSubringLevel (m + 1) := by
  ext x
  simp only [Subring.mem_map, mem_inversiveHullSubringLevel_iff, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨InversiveHull.mk σ a m, ⟨a, rfl⟩, rfl⟩

/-- Preimage characterization of `RingHom.inversiveHullSubringLevel`: an element $x$ belongs to
level $m$ if and only if applying `σ.inversiveHullAut` $m$ times lands in level $0$. -/
theorem mem_inversiveHullSubringLevel_iff_iterate_mem_zero (σ : R →+* R) (m : ℕ)
    {x : σ.InversiveHull} :
    x ∈ σ.inversiveHullSubringLevel m ↔
      (σ.inversiveHullAut^[m]) x ∈ σ.inversiveHullSubringLevel 0 := by
  rw [mem_inversiveHullSubringLevel_iff, mem_inversiveHullSubringLevel_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    rw [inversiveHullAut_iterate_apply]
    have hm := InversiveHull.mk_iterate_add σ a 0 m
    rw [Nat.zero_add] at hm
    exact hm.symm
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hsymm := congrArg (σ.inversiveHullAut.symm^[m]) ha
    rw [inversiveHullAut_symm_iterate_apply, Nat.zero_add,
      Function.LeftInverse.iterate σ.inversiveHullAut.symm_apply_apply m] at hsymm
    exact hsymm

/-- Level $m$ of the subring filtration is the preimage of level $0$ under the $m$-th power of
`σ.inversiveHullAut`. -/
theorem inversiveHullSubringLevel_eq_comap_pow (σ : R →+* R) (m : ℕ) :
    σ.inversiveHullSubringLevel m =
      (σ.inversiveHullSubringLevel 0).comap (σ.inversiveHullAut ^ m).toRingHom := by
  ext x
  rw [Subring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingAut.coe_pow,
    mem_inversiveHullSubringLevel_iff_iterate_mem_zero]

/-- Level $m$ of the subring filtration is the image of level $0$ under the $m$-th power of
`σ.inversiveHullAut.symm`. -/
theorem inversiveHullSubringLevel_eq_map_symm_pow (σ : R →+* R) (m : ℕ) :
    σ.inversiveHullSubringLevel m =
      (σ.inversiveHullSubringLevel 0).map (σ.inversiveHullAut.symm ^ m).toRingHom := by
  ext x
  rw [mem_inversiveHullSubringLevel_iff_iterate_mem_zero, Subring.mem_map]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingAut.coe_pow]
  constructor
  · intro hx
    refine ⟨(σ.inversiveHullAut^[m]) x, hx, ?_⟩
    exact Function.LeftInverse.iterate σ.inversiveHullAut.symm_apply_apply m x
  · rintro ⟨y, hy, rfl⟩
    rwa [Function.RightInverse.iterate σ.inversiveHullAut.apply_symm_apply m y]

/-- The level-$m$ morphism `σ.toInversiveHullAt m` is injective if and only if $\sigma$ is
injective. -/
theorem injective_toInversiveHullAt_iff (σ : R →+* R) (m : ℕ) :
    Function.Injective (σ.toInversiveHullAt m) ↔ Function.Injective σ := by
  have heq : ⇑(σ.toInversiveHullAt m) = (σ.inversiveHullAut.symm^[m]) ∘ ⇑σ.toInversiveHull := by
    ext a
    simp only [Function.comp_apply, toInversiveHullAt_apply,
      inversiveHullAut_symm_iterate_toInversiveHull]
  rw [heq, (σ.inversiveHullAut.symm.injective.iterate m).of_comp_iff,
    injective_toInversiveHull_iff]

/-- When $\sigma : R \to R$ is injective, `σ.toInversiveHullAt m` induces a ring isomorphism
$R \simeq_{+\cdot} \sigma.\mathrm{inversiveHullSubringLevel}\,m$. -/
@[expose] noncomputable def inversiveHullSubringLevelEquivOfInjective {σ : R →+* R}
    (hσ : Function.Injective σ) (m : ℕ) : R ≃+* σ.inversiveHullSubringLevel m :=
  RingEquiv.ofBijective (σ.toInversiveHullAt m).rangeRestrict
    ⟨(Subtype.val_injective.of_comp_iff _).mp ((σ.injective_toInversiveHullAt_iff m).mpr hσ),
      (σ.toInversiveHullAt m).rangeRestrict_surjective⟩

/-- Definitional equality for `RingHom.inversiveHullSubringLevelEquivOfInjective`. -/
theorem inversiveHullSubringLevelEquivOfInjective_def {σ : R →+* R}
    (hσ : Function.Injective σ) (m : ℕ) :
    σ.inversiveHullSubringLevelEquivOfInjective hσ m =
      RingEquiv.ofBijective (σ.toInversiveHullAt m).rangeRestrict
        ⟨(Subtype.val_injective.of_comp_iff _).mp ((σ.injective_toInversiveHullAt_iff m).mpr hσ),
          (σ.toInversiveHullAt m).rangeRestrict_surjective⟩ :=
  rfl

/-- Coercing `σ.inversiveHullSubringLevelEquivOfInjective hσ m a` to `σ.InversiveHull` yields
`InversiveHull.mk σ a m`. -/
@[simp, grind =]
theorem inversiveHullSubringLevelEquivOfInjective_apply_coe {σ : R →+* R}
    (hσ : Function.Injective σ) (m : ℕ) (a : R) :
    ((σ.inversiveHullSubringLevelEquivOfInjective hσ m a : σ.inversiveHullSubringLevel m) :
        σ.InversiveHull) =
      InversiveHull.mk σ a m :=
  rfl

end InversiveHullSubringTower

section InversiveHullLevelTower

variable {K : Type*} [Field K]

/-- The $m$-th level subfield $K_m \subseteq \sigma.\mathrm{InversiveHull}$ of a difference field
$(K, \sigma)$, defined as the `RingHom.fieldRange` of `σ.toInversiveHullAt m`. -/
@[expose] noncomputable def inversiveHullLevel (σ : K →+* K) (m : ℕ) : Subfield σ.InversiveHull :=
  (σ.toInversiveHullAt m).fieldRange

/-- Definitional equality for `RingHom.inversiveHullLevel`. -/
theorem inversiveHullLevel_def (σ : K →+* K) (m : ℕ) :
    σ.inversiveHullLevel m = (σ.toInversiveHullAt m).fieldRange :=
  rfl

/-- Membership criterion for `RingHom.inversiveHullLevel`: $x \in K_m$ if and only if
$x = \mathrm{mk}\,\sigma\,c\,m$ for some $c \in K$. -/
@[simp, grind =]
theorem mem_inversiveHullLevel_iff {σ : K →+* K} {m : ℕ} {x : σ.InversiveHull} :
    x ∈ σ.inversiveHullLevel m ↔ ∃ c : K, InversiveHull.mk σ c m = x := by
  rw [inversiveHullLevel_def, RingHom.mem_fieldRange]
  simp only [toInversiveHullAt_apply]

/-- Every representative `InversiveHull.mk σ c m` belongs to `σ.inversiveHullLevel m`. -/
theorem mk_mem_inversiveHullLevel (σ : K →+* K) (c : K) (m : ℕ) :
    InversiveHull.mk σ c m ∈ σ.inversiveHullLevel m :=
  σ.mem_inversiveHullLevel_iff.mpr ⟨c, rfl⟩

/-- Over a field $K$, the underlying `Subring` of `σ.inversiveHullLevel m` coincides with
`σ.inversiveHullSubringLevel m` because the ring-homomorphism range of `σ.toInversiveHullAt m` is
already closed under inversion. -/
@[simp]
theorem toSubring_inversiveHullLevel (σ : K →+* K) (m : ℕ) :
    (σ.inversiveHullLevel m).toSubring = σ.inversiveHullSubringLevel m := by
  ext x
  rw [Subfield.mem_toSubring, mem_inversiveHullLevel_iff, mem_inversiveHullSubringLevel_iff]

/-- Level $0$ of the subfield tower equals `σ.toInversiveHull.fieldRange`. -/
theorem inversiveHullLevel_zero (σ : K →+* K) :
    σ.inversiveHullLevel 0 = σ.toInversiveHull.fieldRange := by
  rw [inversiveHullLevel_def, toInversiveHull_def]

/-- The level subfield tower `σ.inversiveHullLevel` is monotone: $m \le n$ implies
$K_m \le K_n$. -/
theorem inversiveHullLevel_mono (σ : K →+* K) : Monotone σ.inversiveHullLevel := by
  intro m n hmn x hx
  rw [← Subfield.mem_toSubring, toSubring_inversiveHullLevel] at hx ⊢
  exact σ.inversiveHullSubringLevel_mono hmn hx

/-- Every element of `σ.InversiveHull` belongs to `σ.inversiveHullLevel m` for some
$m \in \mathbb{N}$. -/
theorem exists_mem_inversiveHullLevel (σ : K →+* K) (x : σ.InversiveHull) :
    ∃ m : ℕ, x ∈ σ.inversiveHullLevel m := by
  obtain ⟨c, m, rfl⟩ := InversiveHull.exists_rep x
  exact ⟨m, σ.mk_mem_inversiveHullLevel c m⟩

/-- Every finite subset of `σ.InversiveHull` is contained in a single level subfield
`σ.inversiveHullLevel m`. -/
theorem exists_subset_inversiveHullLevel (σ : K →+* K) (S : Finset σ.InversiveHull) :
    ∃ m : ℕ, (S : Set σ.InversiveHull) ⊆ (σ.inversiveHullLevel m : Set σ.InversiveHull) := by
  classical
  choose f hf using σ.exists_mem_inversiveHullLevel
  refine ⟨S.sup f, fun x hx ↦ ?_⟩
  exact σ.inversiveHullLevel_mono (Finset.le_sup (f := f) hx) (hf x)

/-- The ascending subfield tower `σ.inversiveHullLevel` exhausts `σ.InversiveHull`: its supremum
in `Subfield σ.InversiveHull` is `⊤`. -/
theorem iSup_inversiveHullLevel (σ : K →+* K) :
    ⨆ m : ℕ, σ.inversiveHullLevel m = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨m, hm⟩ := σ.exists_mem_inversiveHullLevel x
  exact (le_iSup σ.inversiveHullLevel m) hm

/-- The set-theoretic union of the level subfields `σ.inversiveHullLevel m` equals the entire
inversive hull. -/
theorem iUnion_coe_inversiveHullLevel (σ : K →+* K) :
    ⋃ m : ℕ, (σ.inversiveHullLevel m : Set σ.InversiveHull) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  exact σ.exists_mem_inversiveHullLevel x

/-- Preimage characterization of `RingHom.inversiveHullLevel` ($K_m = \tilde{\sigma}^{-m}(K_0)$):
$x \in K_m$ if and only if $(\sigma.\mathrm{inversiveHullAut}^{[m]})\,x \in K_0$. -/
theorem mem_inversiveHullLevel_iff_iterate_mem_zero (σ : K →+* K) (m : ℕ)
    {x : σ.InversiveHull} :
    x ∈ σ.inversiveHullLevel m ↔
      (σ.inversiveHullAut^[m]) x ∈ σ.inversiveHullLevel 0 := by
  rw [← Subfield.mem_toSubring, ← Subfield.mem_toSubring, toSubring_inversiveHullLevel,
    toSubring_inversiveHullLevel, mem_inversiveHullSubringLevel_iff_iterate_mem_zero]

/-- Subfield preimage identity $K_m = K_0.\mathrm{comap}\,(\tilde{\sigma}^m)$. -/
theorem inversiveHullLevel_eq_comap_pow (σ : K →+* K) (m : ℕ) :
    σ.inversiveHullLevel m =
      (σ.inversiveHullLevel 0).comap (σ.inversiveHullAut ^ m).toRingHom := by
  ext x
  rw [Subfield.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingAut.coe_pow,
    mem_inversiveHullLevel_iff_iterate_mem_zero]

/-- Subfield image identity $K_m = K_0.\mathrm{map}\,(\tilde{\sigma}^{-m})$. -/
theorem inversiveHullLevel_eq_map_symm_pow (σ : K →+* K) (m : ℕ) :
    σ.inversiveHullLevel m =
      (σ.inversiveHullLevel 0).map (σ.inversiveHullAut.symm ^ m).toRingHom := by
  ext x
  rw [← Subfield.mem_toSubring, toSubring_inversiveHullLevel,
    inversiveHullSubringLevel_eq_map_symm_pow]
  simp [Subfield.mem_map]

/-- Applying `σ.inversiveHullAut` maps `σ.inversiveHullLevel (m + 1)` onto
`σ.inversiveHullLevel m`. -/
theorem map_inversiveHullAut_inversiveHullLevel_succ (σ : K →+* K) (m : ℕ) :
    (σ.inversiveHullLevel (m + 1)).map σ.inversiveHullAut.toRingHom =
      σ.inversiveHullLevel m := by
  ext x
  rw [Subfield.mem_map, ← Subfield.mem_toSubring, toSubring_inversiveHullLevel,
    ← σ.map_inversiveHullAut_inversiveHullSubringLevel_succ m, Subring.mem_map]
  simp only [← Subfield.mem_toSubring, toSubring_inversiveHullLevel]

/-- Applying `σ.inversiveHullAut.symm` maps `σ.inversiveHullLevel m` onto
`σ.inversiveHullLevel (m + 1)`. -/
theorem map_inversiveHullAut_symm_inversiveHullLevel (σ : K →+* K) (m : ℕ) :
    (σ.inversiveHullLevel m).map σ.inversiveHullAut.symm.toRingHom =
      σ.inversiveHullLevel (m + 1) := by
  ext x
  rw [Subfield.mem_map, ← Subfield.mem_toSubring, toSubring_inversiveHullLevel,
    ← σ.map_inversiveHullAut_symm_inversiveHullSubringLevel m, Subring.mem_map]
  simp only [← Subfield.mem_toSubring, toSubring_inversiveHullLevel]

/-- The canonical field isomorphism $K \simeq_{+\cdot} \sigma.\mathrm{inversiveHullLevel}\,m$
induced by `σ.toInversiveHullAt m` ($c \mapsto \mathrm{mk}\,\sigma\,c\,m$). -/
@[expose] noncomputable def inversiveHullLevelEquiv (σ : K →+* K) (m : ℕ) :
    K ≃+* σ.inversiveHullLevel m :=
  (σ.toInversiveHullAt m).rangeRestrictFieldEquiv

/-- Definitional equality for `RingHom.inversiveHullLevelEquiv`. -/
theorem inversiveHullLevelEquiv_def (σ : K →+* K) (m : ℕ) :
    σ.inversiveHullLevelEquiv m = (σ.toInversiveHullAt m).rangeRestrictFieldEquiv :=
  rfl

/-- Coercion to `σ.InversiveHull` of `σ.inversiveHullLevelEquiv m c` is
`InversiveHull.mk σ c m`. -/
@[simp, grind =]
theorem inversiveHullLevelEquiv_apply_coe (σ : K →+* K) (m : ℕ) (c : K) :
    ((σ.inversiveHullLevelEquiv m c : σ.inversiveHullLevel m) : σ.InversiveHull) =
      InversiveHull.mk σ c m :=
  rfl

/-- Applying `InversiveHull.mk σ · m` to `(σ.inversiveHullLevelEquiv m).symm x` recovers the
ambient element `(x : σ.InversiveHull)`. -/
@[simp]
theorem mk_inversiveHullLevelEquiv_symm (σ : K →+* K) (m : ℕ) (x : σ.inversiveHullLevel m) :
    InversiveHull.mk σ ((σ.inversiveHullLevelEquiv m).symm x) m = (x : σ.InversiveHull) :=
  (σ.toInversiveHullAt m).rangeRestrictFieldEquiv_apply_symm_apply x

/-- Evaluating `(σ.inversiveHullLevelEquiv m).symm` on `⟨InversiveHull.mk σ c m, hc⟩` recovers
`c`. -/
@[simp]
theorem inversiveHullLevelEquiv_symm_mk (σ : K →+* K) (m : ℕ) (c : K)
    (hc : InversiveHull.mk σ c m ∈ σ.inversiveHullLevel m) :
    (σ.inversiveHullLevelEquiv m).symm ⟨InversiveHull.mk σ c m, hc⟩ = c := by
  apply (σ.inversiveHullLevelEquiv m).injective
  ext
  simp

/-- `σ.inversiveHullAut` carries elements of `σ.inversiveHullLevel (m + 1)` into
`σ.inversiveHullLevel m`. -/
theorem inversiveHullAut_mem_inversiveHullLevel (σ : K →+* K) {m : ℕ}
    {x : σ.InversiveHull} (hx : x ∈ σ.inversiveHullLevel (m + 1)) :
    σ.inversiveHullAut x ∈ σ.inversiveHullLevel m := by
  rw [← σ.map_inversiveHullAut_inversiveHullLevel_succ m]
  exact Subfield.mem_map.mpr ⟨x, hx, rfl⟩

/-- `σ.inversiveHullAut.symm` carries elements of `σ.inversiveHullLevel m` into
`σ.inversiveHullLevel (m + 1)`. -/
theorem inversiveHullAut_symm_mem_inversiveHullLevel (σ : K →+* K) {m : ℕ}
    {y : σ.InversiveHull} (hy : y ∈ σ.inversiveHullLevel m) :
    σ.inversiveHullAut.symm y ∈ σ.inversiveHullLevel (m + 1) := by
  rw [← σ.map_inversiveHullAut_symm_inversiveHullLevel m]
  exact Subfield.mem_map.mpr ⟨y, hy, rfl⟩

/-- The one-step shift field isomorphism
$\sigma.\mathrm{inversiveHullLevel}\,(m + 1) \simeq_{+\cdot} \sigma.\mathrm{inversiveHullLevel}\,m$
obtained by restricting `σ.inversiveHullAut` and its inverse `σ.inversiveHullAut.symm`. -/
@[expose] noncomputable def inversiveHullLevelAutSuccEquiv (σ : K →+* K) (m : ℕ) :
    σ.inversiveHullLevel (m + 1) ≃+* σ.inversiveHullLevel m where
  toFun x := ⟨σ.inversiveHullAut x, σ.inversiveHullAut_mem_inversiveHullLevel x.2⟩
  invFun y := ⟨σ.inversiveHullAut.symm y, σ.inversiveHullAut_symm_mem_inversiveHullLevel y.2⟩
  left_inv x := Subtype.ext (σ.inversiveHullAut.symm_apply_apply x)
  right_inv y := Subtype.ext (σ.inversiveHullAut.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul σ.inversiveHullAut (x : σ.InversiveHull) y)
  map_add' x y := Subtype.ext (map_add σ.inversiveHullAut (x : σ.InversiveHull) y)

/-- Ambient coercion of `σ.inversiveHullLevelAutSuccEquiv m x` agrees with
`σ.inversiveHullAut x`. -/
@[simp, grind =]
theorem inversiveHullLevelAutSuccEquiv_apply_coe (σ : K →+* K) (m : ℕ)
    (x : σ.inversiveHullLevel (m + 1)) :
    ((σ.inversiveHullLevelAutSuccEquiv m x : σ.inversiveHullLevel m) : σ.InversiveHull) =
      σ.inversiveHullAut x :=
  rfl

/-- Ambient coercion of `(σ.inversiveHullLevelAutSuccEquiv m).symm y` agrees with
`σ.inversiveHullAut.symm y`. -/
@[simp, grind =]
theorem inversiveHullLevelAutSuccEquiv_symm_apply_coe (σ : K →+* K) (m : ℕ)
    (y : σ.inversiveHullLevel m) :
    (((σ.inversiveHullLevelAutSuccEquiv m).symm y : σ.inversiveHullLevel (m + 1)) :
        σ.InversiveHull) =
      σ.inversiveHullAut.symm y :=
  rfl

/-- The shift equivalence `σ.inversiveHullLevelAutSuccEquiv m` sends the $(m + 1)$-st level
parameterization `σ.inversiveHullLevelEquiv (m + 1) c` to `σ.inversiveHullLevelEquiv m c`. -/
@[simp]
theorem inversiveHullLevelAutSuccEquiv_inversiveHullLevelEquiv (σ : K →+* K) (m : ℕ) (c : K) :
    σ.inversiveHullLevelAutSuccEquiv m (σ.inversiveHullLevelEquiv (m + 1) c) =
      σ.inversiveHullLevelEquiv m c := by
  ext
  simp

/-- Composing `σ.inversiveHullLevelEquiv (m + 1)` with `σ.inversiveHullLevelAutSuccEquiv m`
recovers `σ.inversiveHullLevelEquiv m`. -/
theorem inversiveHullLevelEquiv_trans_inversiveHullLevelAutSuccEquiv (σ : K →+* K) (m : ℕ) :
    (σ.inversiveHullLevelEquiv (m + 1)).trans (σ.inversiveHullLevelAutSuccEquiv m) =
      σ.inversiveHullLevelEquiv m := by
  ext c
  simp

/-- The canonical base-field ring homomorphism $K \to \sigma.\mathrm{inversiveHullLevel}\,m$
landing in $K_m$ via $K \xrightarrow{\sim} K_0 \subseteq K_m$, sending $c$ to
`⟨σ.toInversiveHull c, ...⟩` (distinct from `σ.toInversiveHullAt m`, which sends $c$ to
$\tilde{\sigma}^{-m}(c)$). -/
@[expose] noncomputable def toInversiveHullAtZeroHom (σ : K →+* K) (m : ℕ) :
    K →+* σ.inversiveHullLevel m :=
  σ.toInversiveHull.codRestrict (σ.inversiveHullLevel m) fun c ↦
    σ.inversiveHullLevel_mono (Nat.zero_le m)
      (by rw [inversiveHullLevel_zero]; exact σ.toInversiveHull.mem_fieldRange_self c)

/-- Definitional characterization of `RingHom.toInversiveHullAtZeroHom` via
`RingHom.codRestrict`. -/
theorem toInversiveHullAtZeroHom_def (σ : K →+* K) (m : ℕ) :
    σ.toInversiveHullAtZeroHom m =
      σ.toInversiveHull.codRestrict (σ.inversiveHullLevel m) (fun c ↦
        σ.inversiveHullLevel_mono (Nat.zero_le m)
          (by rw [inversiveHullLevel_zero]; exact σ.toInversiveHull.mem_fieldRange_self c)) :=
  rfl

/-- Coercing `σ.toInversiveHullAtZeroHom m c` to `σ.InversiveHull` yields `σ.toInversiveHull c`. -/
@[simp, grind =]
theorem coe_toInversiveHullAtZeroHom_apply (σ : K →+* K) (m : ℕ) (c : K) :
    ((σ.toInversiveHullAtZeroHom m c : σ.inversiveHullLevel m) : σ.InversiveHull) =
      σ.toInversiveHull c :=
  rfl

/-- Composing the subfield inclusion `(σ.inversiveHullLevel m).subtype` with
`σ.toInversiveHullAtZeroHom m` recovers `σ.toInversiveHull`. -/
theorem subtype_comp_toInversiveHullAtZeroHom (σ : K →+* K) (m : ℕ) :
    (σ.inversiveHullLevel m).subtype.comp (σ.toInversiveHullAtZeroHom m) = σ.toInversiveHull := by
  ext c
  rfl

/-- Transition inclusions `Subfield.inclusion (σ.inversiveHullLevel_mono hmn)` commute with the
base-field embeddings `σ.toInversiveHullAtZeroHom`. -/
theorem inclusion_comp_toInversiveHullAtZeroHom (σ : K →+* K) {m n : ℕ} (hmn : m ≤ n) :
    (Subfield.inclusion (σ.inversiveHullLevel_mono hmn)).comp (σ.toInversiveHullAtZeroHom m) =
      σ.toInversiveHullAtZeroHom n := by
  ext c
  rfl

/-- Expressing the base-field embedding `σ.toInversiveHullAtZeroHom m` in level-$m$ coordinates:
$[c, 0] = [\sigma^m(c), m]$. -/
theorem toInversiveHullAtZeroHom_eq_inversiveHullLevelEquiv_iterate (σ : K →+* K) (m : ℕ)
    (c : K) :
    σ.toInversiveHullAtZeroHom m c = σ.inversiveHullLevelEquiv m ((σ^[m]) c) := by
  ext
  rw [coe_toInversiveHullAtZeroHom_apply, inversiveHullLevelEquiv_apply_coe,
    toInversiveHull_apply]
  have hm := InversiveHull.mk_iterate_add σ c 0 m
  rw [Nat.zero_add] at hm
  exact hm.symm

/-- `σ.inversiveHullLevelAutSuccEquiv m` intertwines the base-field embeddings
`σ.toInversiveHullAtZeroHom (m + 1)` and `σ.toInversiveHullAtZeroHom m` via $\sigma$ on $K$. -/
@[simp]
theorem inversiveHullLevelAutSuccEquiv_toInversiveHullAtZeroHom (σ : K →+* K) (m : ℕ) (c : K) :
    σ.inversiveHullLevelAutSuccEquiv m (σ.toInversiveHullAtZeroHom (m + 1) c) =
      σ.toInversiveHullAtZeroHom m (σ c) := by
  ext
  simp

/-- Ring-homomorphism form of the $\sigma$-intertwining identity between
`σ.inversiveHullLevelAutSuccEquiv m` and `σ.toInversiveHullAtZeroHom`. -/
theorem inversiveHullLevelAutSuccEquiv_comp_toInversiveHullAtZeroHom (σ : K →+* K) (m : ℕ) :
    (σ.inversiveHullLevelAutSuccEquiv m).toRingHom.comp (σ.toInversiveHullAtZeroHom (m + 1)) =
      (σ.toInversiveHullAtZeroHom m).comp σ := by
  ext c
  simp

/-- $\sigma$-semilinearity of `σ.inversiveHullLevelAutSuccEquiv m` with respect to the base-field
actions induced by `σ.toInversiveHullAtZeroHom`. -/
theorem inversiveHullLevelAutSuccEquiv_mul_toInversiveHullAtZeroHom (σ : K →+* K) (m : ℕ) (c : K)
    (x : σ.inversiveHullLevel (m + 1)) :
    σ.inversiveHullLevelAutSuccEquiv m (σ.toInversiveHullAtZeroHom (m + 1) c * x) =
      σ.toInversiveHullAtZeroHom m (σ c) * σ.inversiveHullLevelAutSuccEquiv m x := by
  rw [map_mul, inversiveHullLevelAutSuccEquiv_toInversiveHullAtZeroHom]

/-- Over a field $K$, every level map `σ.toInversiveHullAt m` is injective. -/
theorem injective_toInversiveHullAt (σ : K →+* K) (m : ℕ) :
    Function.Injective (σ.toInversiveHullAt m) :=
  (σ.toInversiveHullAt m).injective

/-- Over a field $K$, every base-field map `σ.toInversiveHullAtZeroHom m` is injective. -/
theorem injective_toInversiveHullAtZeroHom (σ : K →+* K) (m : ℕ) :
    Function.Injective (σ.toInversiveHullAtZeroHom m) :=
  (σ.toInversiveHullAtZeroHom m).injective

/-- For $m \le n$, the transition inclusion
`Subfield.inclusion (σ.inversiveHullLevel_mono hmn)` is injective. -/
theorem injective_inclusion_inversiveHullLevel (σ : K →+* K) {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (Subfield.inclusion (σ.inversiveHullLevel_mono hmn)) :=
  (Subfield.inclusion (σ.inversiveHullLevel_mono hmn)).injective

/-- For $m \le n$, the transition inclusion $K_m \hookrightarrow K_n$ in the inversive hull subfield
tower is flat (`RingHom.Flat`). -/
theorem flat_inclusion_inversiveHullLevel (σ : K →+* K) {m n : ℕ} (hmn : m ≤ n) :
    (Subfield.inclusion (σ.inversiveHullLevel_mono hmn)).Flat :=
  RingHom.Flat.of_isField (Field.toIsField (σ.inversiveHullLevel m)) _

/-- For every $m \in \mathbb{N}$, the subfield inclusion
`σ.inversiveHullLevel m →+* σ.InversiveHull` is flat (`RingHom.Flat`). -/
theorem flat_subtype_inversiveHullLevel (σ : K →+* K) (m : ℕ) :
    (σ.inversiveHullLevel m).subtype.Flat :=
  RingHom.Flat.of_isField (Field.toIsField (σ.inversiveHullLevel m)) _

/-- For every $m \in \mathbb{N}$, the level-$m$ homomorphism `σ.toInversiveHullAt m` is flat
(`RingHom.Flat`). -/
theorem flat_toInversiveHullAt (σ : K →+* K) (m : ℕ) :
    (σ.toInversiveHullAt m).Flat :=
  RingHom.Flat.of_isField (Field.toIsField K) _

/-- Over a field $K$, the base homomorphism `σ.toInversiveHull` into `σ.InversiveHull` is flat
(`RingHom.Flat`). -/
theorem flat_toInversiveHull (σ : K →+* K) : σ.toInversiveHull.Flat :=
  RingHom.Flat.of_isField (Field.toIsField K) _

/-- For every $m \in \mathbb{N}$, the base-field homomorphism `σ.toInversiveHullAtZeroHom m` into
`σ.inversiveHullLevel m` is flat (`RingHom.Flat`). -/
theorem flat_toInversiveHullAtZeroHom (σ : K →+* K) (m : ℕ) :
    (σ.toInversiveHullAtZeroHom m).Flat :=
  RingHom.Flat.of_isField (Field.toIsField K) _

/-- For any difference field $(K, \sigma)$, a level-$(m + 1)$ representative
`InversiveHull.mk σ a (m + 1)` already lies in `σ.inversiveHullLevel m` if and only if $a$ lies in
the image of $\sigma$. -/
theorem mk_succ_mem_inversiveHullLevel_iff (σ : K →+* K) (a : K) (m : ℕ) :
    InversiveHull.mk σ a (m + 1) ∈ σ.inversiveHullLevel m ↔ ∃ b : K, σ b = a := by
  rw [mem_inversiveHullLevel_iff]
  constructor
  · rintro ⟨b, hb⟩
    rw [InversiveHull.mk_eq_mk_iff_of_injective σ.injective, Function.iterate_succ_apply] at hb
    exact ⟨b, σ.injective.iterate m hb⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, (InversiveHull.mk_apply_succ σ b m).symm⟩

/-- Over a difference field $(K, \sigma)$, $\sigma$ is inversive if and only if level $0$ already
equals the entire inversive hull (`σ.inversiveHullLevel 0 = ⊤`). -/
theorem isInversive_iff_inversiveHullLevel_zero_eq_top (σ : K →+* K) :
    σ.IsInversive ↔ σ.inversiveHullLevel 0 = ⊤ := by
  rw [inversiveHullLevel_zero, RingHom.fieldRange_eq_top_iff, ← σ.bijective_toInversiveHull_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨σ.injective_toInversiveHull, h⟩⟩

/-- Over a difference field $(K, \sigma)$ and any $m \in \mathbb{N}$, $\sigma$ is inversive if and
only if the level tower stabilizes between $m$ and $m + 1$. -/
theorem isInversive_iff_inversiveHullLevel_eq_succ (σ : K →+* K) (m : ℕ) :
    σ.IsInversive ↔ σ.inversiveHullLevel m = σ.inversiveHullLevel (m + 1) := by
  rw [isInversive_iff]
  refine ⟨fun hσ ↦ le_antisymm (σ.inversiveHullLevel_mono (Nat.le_succ m)) fun x hx ↦ ?_,
    fun heq ↦ ⟨σ.injective, fun a ↦ ?_⟩⟩
  · obtain ⟨a, rfl⟩ := σ.mem_inversiveHullLevel_iff.mp hx
    exact (σ.mk_succ_mem_inversiveHullLevel_iff a m).mpr (hσ.2 a)
  · have hmem : InversiveHull.mk σ a (m + 1) ∈ σ.inversiveHullLevel m := by
      rw [heq]
      exact σ.mk_mem_inversiveHullLevel a (m + 1)
    exact (σ.mk_succ_mem_inversiveHullLevel_iff a m).mp hmem

/-- Over a difference field $(K, \sigma)$, $\sigma$ is inversive if and only if
`σ.inversiveHullLevel 0 = σ.inversiveHullLevel 1`. -/
theorem isInversive_iff_inversiveHullLevel_zero_eq_one (σ : K →+* K) :
    σ.IsInversive ↔ σ.inversiveHullLevel 0 = σ.inversiveHullLevel 1 :=
  σ.isInversive_iff_inversiveHullLevel_eq_succ 0

/-- At any level $m \in \mathbb{N}$, the inclusion $K_m < K_{m+1}$ is strict if and only if
$\sigma$ is not inversive. -/
theorem inversiveHullLevel_lt_succ_iff (σ : K →+* K) (m : ℕ) :
    σ.inversiveHullLevel m < σ.inversiveHullLevel (m + 1) ↔ ¬ σ.IsInversive := by
  rw [lt_iff_le_and_ne, σ.isInversive_iff_inversiveHullLevel_eq_succ m]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨σ.inversiveHullLevel_mono (Nat.le_succ m), h⟩⟩

/-- The level subfield tower `σ.inversiveHullLevel` is strictly increasing if and only if $\sigma$
is not inversive. -/
theorem strictMono_inversiveHullLevel_iff (σ : K →+* K) :
    StrictMono σ.inversiveHullLevel ↔ ¬ σ.IsInversive := by
  refine ⟨fun h ↦ (σ.inversiveHullLevel_lt_succ_iff 0).mp (h Nat.zero_lt_one), fun h ↦ ?_⟩
  exact strictMono_nat_of_lt_succ fun m ↦ (σ.inversiveHullLevel_lt_succ_iff m).mpr h

end InversiveHullLevelTower

end RingHom

namespace RatFunc

section SqEndoStrictTower

open scoped nonZeroDivisors

/-- The canonical squaring difference endomorphism on the univariate rational function field
`RatFunc k` over a field $k$, fixing scalars from $k$ and mapping $X \mapsto X^2$. -/
@[expose] noncomputable def diffSqEndo (k : Type*) [Field k] : RatFunc k →+* RatFunc k :=
  RatFunc.liftRingHom
    ((algebraMap (Polynomial k) (RatFunc k)).comp
      (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k)).toRingHom)
    (by
      refine nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ ?_
      have heq :
          (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k)).toRingHom =
            (Polynomial.expand k 2).toRingHom := by
        apply Polynomial.ringHom_ext'
        · ext c
          simp
        · simp
      rw [heq]
      exact (RatFunc.algebraMap_injective k).comp (Polynomial.expand_injective (by norm_num)))

/-- Definitional characterization of `RatFunc.diffSqEndo` via `RatFunc.liftRingHom` and
`Polynomial.aeval (Polynomial.X ^ 2)`. -/
theorem diffSqEndo_def (k : Type*) [Field k] :
    ∃ hφ, diffSqEndo k =
      RatFunc.liftRingHom
        ((algebraMap (Polynomial k) (RatFunc k)).comp
          (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k)).toRingHom) hφ :=
  ⟨_, rfl⟩

/-- Evaluation of `RatFunc.diffSqEndo` on an embedded polynomial
`algebraMap (Polynomial k) (RatFunc k) p` substitutes `X ^ 2` for `X`. -/
@[simp, grind =]
theorem diffSqEndo_algebraMap (k : Type*) [Field k] (p : Polynomial k) :
    diffSqEndo k (algebraMap (Polynomial k) (RatFunc k) p) =
      algebraMap (Polynomial k) (RatFunc k)
        (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial k) p) := by
  rw [diffSqEndo, RatFunc.liftRingHom_algebraMap]
  rfl

/-- `RatFunc.diffSqEndo` fixes every constant rational function `RatFunc.C c`. -/
@[simp, grind =]
theorem diffSqEndo_C (k : Type*) [Field k] (c : k) :
    diffSqEndo k (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, diffSqEndo_algebraMap]
  simp

/-- `RatFunc.diffSqEndo` fixes every scalar `algebraMap k (RatFunc k) c`. -/
theorem diffSqEndo_algebraMap_scalar (k : Type*) [Field k] (c : k) :
    diffSqEndo k (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c := by
  simp

/-- `RatFunc.diffSqEndo` maps the indeterminate `RatFunc.X` to `RatFunc.X ^ 2`. -/
@[simp, grind =]
theorem diffSqEndo_X (k : Type*) [Field k] :
    diffSqEndo k RatFunc.X = (RatFunc.X : RatFunc k) ^ 2 := by
  rw [← RatFunc.algebraMap_X, diffSqEndo_algebraMap]
  simp

/-- Iterating `RatFunc.diffSqEndo` $m$ times maps `RatFunc.X` to `RatFunc.X ^ (2 ^ m)`. -/
@[simp, grind =]
theorem diffSqEndo_iterate_X (k : Type*) [Field k] (m : ℕ) :
    ((diffSqEndo k)^[m]) RatFunc.X = (RatFunc.X : RatFunc k) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, diffSqEndo_X, ← pow_mul, ← pow_succ']

/-- Over any field $k$, the indeterminate `RatFunc.X` is not a square in `RatFunc k`: no rational
function $r \in k(X)$ satisfies $r \cdot r = X$. -/
theorem not_isSquare_X_ratFunc (k : Type*) [Field k] (r : RatFunc k) :
    r * r ≠ RatFunc.X := by
  intro hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using hr.symm)
  have hnum0 : r.num ≠ 0 := RatFunc.num_ne_zero hr0
  have hden0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hden_map0 : algebraMap (Polynomial k) (RatFunc k) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hden0
  have hpoly_rat :
      algebraMap (Polynomial k) (RatFunc k) (r.num * r.num) =
        algebraMap (Polynomial k) (RatFunc k) (Polynomial.X * (r.denom * r.denom)) := by
    have hdiv :
        (algebraMap (Polynomial k) (RatFunc k) r.num /
            algebraMap (Polynomial k) (RatFunc k) r.denom) *
          (algebraMap (Polynomial k) (RatFunc k) r.num /
            algebraMap (Polynomial k) (RatFunc k) r.denom) =
          algebraMap (Polynomial k) (RatFunc k) Polynomial.X := by
      rw [RatFunc.num_div_denom, RatFunc.algebraMap_X, hr]
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hden_map0 hden_map0)] at hdiv
    simpa only [map_mul] using hdiv
  have hpoly : r.num * r.num = Polynomial.X * (r.denom * r.denom) :=
    RatFunc.algebraMap_injective k hpoly_rat
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul hnum0 hnum0,
    Polynomial.natDegree_mul Polynomial.X_ne_zero (mul_ne_zero hden0 hden0),
    Polynomial.natDegree_X, Polynomial.natDegree_mul hden0 hden0] at hdeg
  omega

/-- In `(RatFunc.diffSqEndo k).InversiveHull`, the level-$m$ representative `[X, m]` is a
$2^m$-th root of the embedded indeterminate `(diffSqEndo k).toInversiveHull RatFunc.X`. -/
theorem mk_diffSqEndo_X_pow_two_pow (k : Type*) [Field k] (m : ℕ) :
    RingHom.InversiveHull.mk (diffSqEndo k) RatFunc.X m ^ (2 ^ m) =
      (diffSqEndo k).toInversiveHull RatFunc.X := by
  have hm := RingHom.InversiveHull.mk_iterate_add (diffSqEndo k) RatFunc.X 0 m
  rw [Nat.zero_add] at hm
  rw [RingHom.InversiveHull.mk_pow, ← diffSqEndo_iterate_X, hm, RingHom.toInversiveHull_apply]

/-- For every $m \in \mathbb{N}$, the formal $2^{m+1}$-th root `[X, m + 1]` belongs to level $m + 1$
of the inversive hull tower of `RatFunc.diffSqEndo k`. -/
theorem mk_diffSqEndo_X_succ_mem_inversiveHullLevel_succ (k : Type*) [Field k] (m : ℕ) :
    RingHom.InversiveHull.mk (diffSqEndo k) RatFunc.X (m + 1) ∈
      (diffSqEndo k).inversiveHullLevel (m + 1) :=
  (diffSqEndo k).mk_mem_inversiveHullLevel RatFunc.X (m + 1)

/-- For every $m \in \mathbb{N}$, the formal $2^{m+1}$-th root `[X, m + 1]` does not belong to level
$m$ of the inversive hull tower of `RatFunc.diffSqEndo k`: pulling back along
`((diffSqEndo k).inversiveHullLevelEquiv m).symm` would produce a square root of `RatFunc.X` in
`RatFunc k`. -/
theorem mk_diffSqEndo_X_succ_notMem_inversiveHullLevel (k : Type*) [Field k] (m : ℕ) :
    RingHom.InversiveHull.mk (diffSqEndo k) RatFunc.X (m + 1) ∉
      (diffSqEndo k).inversiveHullLevel m := by
  intro hmem
  let ξ : (diffSqEndo k).inversiveHullLevel m :=
    ⟨RingHom.InversiveHull.mk (diffSqEndo k) RatFunc.X (m + 1), hmem⟩
  let r : RatFunc k := ((diffSqEndo k).inversiveHullLevelEquiv m).symm ξ
  have hsq_hull :
      ((diffSqEndo k).inversiveHullLevelEquiv m (r * r) : (diffSqEndo k).InversiveHull) =
        ((diffSqEndo k).inversiveHullLevelEquiv m RatFunc.X : (diffSqEndo k).InversiveHull) := by
    rw [map_mul, Subfield.coe_mul]
    have hr : (diffSqEndo k).inversiveHullLevelEquiv m r = ξ :=
      ((diffSqEndo k).inversiveHullLevelEquiv m).apply_symm_apply ξ
    rw [hr]
    change RingHom.InversiveHull.mk (diffSqEndo k) RatFunc.X (m + 1) *
        RingHom.InversiveHull.mk (diffSqEndo k) RatFunc.X (m + 1) =
      RingHom.InversiveHull.mk (diffSqEndo k) RatFunc.X m
    rw [RingHom.InversiveHull.mk_mul_same, ← sq, ← diffSqEndo_X,
      RingHom.InversiveHull.mk_apply_succ]
  have hsq : r * r = RatFunc.X :=
    ((diffSqEndo k).inversiveHullLevelEquiv m).injective (Subtype.ext hsq_hull)
  exact not_isSquare_X_ratFunc k r hsq

/-- Over any field $k$, the level subfield tower of `RatFunc.diffSqEndo k` is strictly ascending at
every step $m < m + 1$. -/
theorem inversiveHullLevel_diffSqEndo_lt_succ (k : Type*) [Field k] (m : ℕ) :
    (diffSqEndo k).inversiveHullLevel m < (diffSqEndo k).inversiveHullLevel (m + 1) := by
  refine lt_of_le_not_ge ((diffSqEndo k).inversiveHullLevel_mono (Nat.le_succ m)) fun hge ↦ ?_
  exact mk_diffSqEndo_X_succ_notMem_inversiveHullLevel k m
    (hge (mk_diffSqEndo_X_succ_mem_inversiveHullLevel_succ k m))

/-- Over any field $k$, the level subfield tower `(RatFunc.diffSqEndo k).inversiveHullLevel` is
strictly monotone on $\mathbb{N}$. -/
theorem strictMono_inversiveHullLevel_diffSqEndo (k : Type*) [Field k] :
    StrictMono (diffSqEndo k).inversiveHullLevel :=
  strictMono_nat_of_lt_succ (inversiveHullLevel_diffSqEndo_lt_succ k)

/-- Over any field $k$, the squaring endomorphism `RatFunc.diffSqEndo k` is not inversive. -/
theorem not_isInversive_diffSqEndo (k : Type*) [Field k] :
    ¬ (diffSqEndo k).IsInversive :=
  ((diffSqEndo k).inversiveHullLevel_lt_succ_iff 0).mp (inversiveHullLevel_diffSqEndo_lt_succ k 0)

/-- Over any field $k$, the squaring endomorphism `RatFunc.diffSqEndo k` is not surjective. -/
theorem not_surjective_diffSqEndo (k : Type*) [Field k] :
    ¬ Function.Surjective (diffSqEndo k) := fun hsurj ↦
  not_isInversive_diffSqEndo k ⟨(diffSqEndo k).injective, hsurj⟩

end SqEndoStrictTower

end RatFunc
