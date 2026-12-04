module

public import PaperLib.Algebra.LinearRecurrence.SkolemMahlerLech
public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Endomorphism.Hopfian.Basic
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity

import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Dynamical Mordell–Lang Property and the Ghioca–Tucker Conjecture

For a scheme `X` over a field `K` and a `K`-endomorphism `f : X ⟶ X`, `f` satisfies the
**Dynamical Mordell–Lang (DML) property** (`AlgebraicGeometry.Scheme.Hom.HasDMLProperty`) if for
every `x ∈ X(K)` and every closed subvariety `V` of `X` over `K`, `{n ∈ ℕ | f^[n](x) ∈ V(K)}` is a
finite union of arithmetic progressions (`AlgebraicGeometry.IsFiniteUnionArithProg`). We bridge
`IsFiniteUnionArithProg` to `LinearRecurrence.IsSkolemZeroSet`, define periodic subsets, forward
orbits, `Scheme.Hom.HasDMLProperty`, and `Scheme.GhiocaTuckerDMLConjecture`, prove dense-orbit
criteria and iterate/isomorphism/conjugation/base-change descent, and give `[Nontrivial]` positive
(`𝟙 (projectiveSpace ℚ 1)`) and characteristic-`2` sharpness (`lechDiagEnd`) witnesses.

## Main declarations

* `AlgebraicGeometry.IsFiniteUnionArithProg`, `isFiniteUnionArithProg_iff_isSkolemZeroSet`,
  `IsFiniteUnionArithProg.of_finite`, `isFiniteUnionArithProg_arithProg`,
  `isFiniteUnionArithProg_biUnion`, `IsFiniteUnionArithProg.preimage_mul_add`,
  `IsFiniteUnionArithProg.of_forall_mod`: finite unions of arithmetic progressions in `ℕ`.
* `AlgebraicGeometry.Scheme.Hom.IsPeriodicSubset`, `Scheme.Hom.rationalPointOrbit`,
  `Scheme.Hom.HasDMLProperty`, `Scheme.Hom.hasDMLProperty_iff_isClosed`,
  `AlgebraicGeometry.Scheme.GhiocaTuckerDMLConjecture`: orbits, DML property, and conjecture.
* `AlgebraicGeometry.Scheme.Hom.hasDMLProperty_of_dense_orbit_imp_periodic`,
  `hasDMLProperty_of_dense_orbit_integral_imp_periodic`,
  `hasDMLProperty_of_isQuasiProjective_of_dense_orbit_imp_periodic`,
  `dense_orbit_periodic_of_iterate`, `dense_orbit_integral_periodic_of_iterate`,
  `hasDMLProperty_of_iterate`, `hasDMLProperty_of_iso`, `hasDMLProperty_of_conj`,
  `hasDMLProperty_of_conj_iterate`, `baseChangeEnd`, `hasDMLProperty_of_isPullback`,
  `hasDMLProperty_of_baseChange`: criteria & descent.
* `AlgebraicGeometry.Scheme.Hom.hasDMLProperty_id`, `hasDMLProperty_id_projectiveSpace_rat_one`,
  `lechDiagEnd`, `not_isFiniteUnionArithProg_lechZeroSet`, `not_hasDMLProperty_lechDiagEnd`,
  `exists_isQuasiProjectiveVarietyOver_charP_not_hasDMLProperty`: `[Nontrivial]` witnesses.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Finite Unions of Arithmetic Progressions -/

section ArithProg

/-- A subset `S ⊆ ℕ` is a **finite union of arithmetic progressions** if
`S = ⋃ p ∈ I, LinearRecurrence.arithProg p.1 p.2` for some `I : Finset (ℕ × ℕ)`, allowing `p.2 = 0`
(singletons `{p.1}`). -/
def IsFiniteUnionArithProg (S : Set ℕ) : Prop :=
  ∃ I : Finset (ℕ × ℕ), S = ⋃ p ∈ I, LinearRecurrence.arithProg p.1 p.2

theorem isFiniteUnionArithProg_def (S : Set ℕ) :
    IsFiniteUnionArithProg S =
      (∃ I : Finset (ℕ × ℕ), S = ⋃ p ∈ I, LinearRecurrence.arithProg p.1 p.2) := rfl

@[grind =]
theorem isFiniteUnionArithProg_iff (S : Set ℕ) :
    IsFiniteUnionArithProg S ↔
      ∃ I : Finset (ℕ × ℕ), S = ⋃ p ∈ I, LinearRecurrence.arithProg p.1 p.2 := Iff.rfl

private lemma arithProg_zero (a : ℕ) : LinearRecurrence.arithProg a 0 = {a} := by
  ext n; simp [LinearRecurrence.mem_arithProg_iff, eq_comm]

private lemma arithProg_zero_one : LinearRecurrence.arithProg 0 1 = Set.univ := by
  ext n; simp [LinearRecurrence.mem_arithProg_iff]

/-- Equivalence between `IsFiniteUnionArithProg` and `LinearRecurrence.IsSkolemZeroSet`. -/
theorem isFiniteUnionArithProg_iff_isSkolemZeroSet (S : Set ℕ) :
    IsFiniteUnionArithProg S ↔ LinearRecurrence.IsSkolemZeroSet S := by
  classical
  refine ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨I, rfl⟩; refine LinearRecurrence.isSkolemZeroSet_biUnion I fun p _ ↦ ?_
    rcases Nat.eq_zero_or_pos p.2 with hp0 | hp_pos
    · rw [hp0, arithProg_zero]
      exact LinearRecurrence.isSkolemZeroSet_finite (Set.finite_singleton p.1)
    · exact LinearRecurrence.isSkolemZeroSet_arithProg p.1 hp_pos
  · obtain ⟨F, P, -, rfl⟩ := (LinearRecurrence.isSkolemZeroSet_iff S).mp hS
    refine ⟨(F.image fun a ↦ (a, 0)) ∪ P, ?_⟩
    ext n; simp only [Set.mem_union, Finset.mem_coe, Set.mem_iUnion, Finset.mem_union,
      Finset.mem_image, Prod.exists]
    exact ⟨by rintro (hnF | ⟨a, d, hp, hn⟩)
              · exact ⟨n, 0, Or.inl ⟨n, hnF, rfl⟩, by simp [arithProg_zero]⟩
              · exact ⟨a, d, Or.inr hp, hn⟩,
      by rintro ⟨a, d, (⟨b, hbF, heq⟩ | hp), hn⟩
         · cases heq; rw [arithProg_zero, Set.mem_singleton_iff] at hn; exact Or.inl (hn ▸ hbF)
         · exact Or.inr ⟨a, d, hp, hn⟩⟩

@[simp]
theorem isFiniteUnionArithProg_empty : IsFiniteUnionArithProg ∅ := ⟨∅, by simp⟩

@[simp]
theorem isFiniteUnionArithProg_univ : IsFiniteUnionArithProg Set.univ :=
  ⟨{(0, 1)}, by simp [arithProg_zero_one]⟩

/-- Every arithmetic progression `LinearRecurrence.arithProg l m` (including `m = 0`) is a finite
union of arithmetic progressions. -/
theorem isFiniteUnionArithProg_arithProg (l m : ℕ) :
    IsFiniteUnionArithProg (LinearRecurrence.arithProg l m) := ⟨{(l, m)}, by simp⟩

/-- Every finite subset of `ℕ` is a finite union of arithmetic progressions. -/
theorem IsFiniteUnionArithProg.of_finite {S : Set ℕ} (hS : S.Finite) : IsFiniteUnionArithProg S :=
  (isFiniteUnionArithProg_iff_isSkolemZeroSet S).mpr (LinearRecurrence.isSkolemZeroSet_finite hS)

/-- Binary unions preserve `IsFiniteUnionArithProg`. -/
theorem IsFiniteUnionArithProg.union {S₁ S₂ : Set ℕ}
    (h₁ : IsFiniteUnionArithProg S₁) (h₂ : IsFiniteUnionArithProg S₂) :
    IsFiniteUnionArithProg (S₁ ∪ S₂) :=
  (isFiniteUnionArithProg_iff_isSkolemZeroSet _).mpr <|
    ((isFiniteUnionArithProg_iff_isSkolemZeroSet S₁).mp h₁).union
      ((isFiniteUnionArithProg_iff_isSkolemZeroSet S₂).mp h₂)

/-- Arbitrary `Finset`-indexed unions preserve `IsFiniteUnionArithProg`. -/
theorem isFiniteUnionArithProg_biUnion {ι : Type*} (s : Finset ι) {g : ι → Set ℕ}
    (hg : ∀ i ∈ s, IsFiniteUnionArithProg (g i)) : IsFiniteUnionArithProg (⋃ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hg a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma image_mul_add_arithProg (m r a d : ℕ) :
    (fun k ↦ m * k + r) '' LinearRecurrence.arithProg a d =
      LinearRecurrence.arithProg (m * a + r) (m * d) := by
  ext n; simp only [Set.mem_image, LinearRecurrence.mem_arithProg_iff]
  exact ⟨by rintro ⟨k, ⟨t, rfl⟩, rfl⟩; exact ⟨t, by ring⟩,
    by rintro ⟨t, rfl⟩; exact ⟨a + d * t, ⟨t, rfl⟩, by ring⟩⟩

/-- Image of a finite union of arithmetic progressions under `k ↦ m * k + r`. -/
theorem IsFiniteUnionArithProg.image_mul_add {S : Set ℕ} (hS : IsFiniteUnionArithProg S)
    (m r : ℕ) : IsFiniteUnionArithProg ((fun k ↦ m * k + r) '' S) := by
  obtain ⟨I, rfl⟩ := hS
  have himg : (fun k ↦ m * k + r) '' (⋃ p ∈ I, LinearRecurrence.arithProg p.1 p.2) =
      ⋃ p ∈ I, LinearRecurrence.arithProg (m * p.1 + r) (m * p.2) := by
    simp_rw [Set.image_iUnion, image_mul_add_arithProg]
  rw [himg]; exact isFiniteUnionArithProg_biUnion I fun _ _ ↦ isFiniteUnionArithProg_arithProg _ _

private lemma isFiniteUnionArithProg_preimage_arithProg (m r a d : ℕ) :
    IsFiniteUnionArithProg {k : ℕ | m * k + r ∈ LinearRecurrence.arithProg a d} := by
  classical
  set T : Set ℕ := {k : ℕ | m * k + r ∈ LinearRecurrence.arithProg a d}
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · by_cases hr : r ∈ LinearRecurrence.arithProg a d
    · rw [Set.eq_univ_of_forall (s := T) fun k ↦ by simpa [T] using hr]
      exact isFiniteUnionArithProg_univ
    · rw [Set.eq_empty_of_forall_notMem (s := T) fun k ↦ by simpa [T] using hr]
      exact isFiniteUnionArithProg_empty
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine IsFiniteUnionArithProg.of_finite (Set.Subsingleton.finite fun x hx y hy ↦ ?_)
      simp only [T, Set.mem_ofPred_eq, arithProg_zero, Set.mem_singleton_iff] at hx hy
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    · by_cases hne : T.Nonempty
      · set k₀ : ℕ := Nat.find hne
        obtain ⟨t₀, ht₀⟩ := LinearRecurrence.mem_arithProg_iff.mp (Nat.find_spec hne : k₀ ∈ T)
        let g := Nat.gcd m d; let m' := m / g; let d' := d / g
        have hg : 0 < g := Nat.gcd_pos_of_pos_left d hm
        have hm_eq : m' * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m d)
        have hd_eq : d' * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right m d)
        have hcop : Nat.Coprime d' m' := (Nat.coprime_div_gcd_div_gcd hg).symm
        suffices hT : T = LinearRecurrence.arithProg k₀ d' by
          rw [hT]; exact isFiniteUnionArithProg_arithProg k₀ d'
        ext k; simp only [LinearRecurrence.mem_arithProg_iff]; constructor
        · intro hk
          have hk_ge : k₀ ≤ k := Nat.find_min' hne hk
          obtain ⟨t, ht⟩ := LinearRecurrence.mem_arithProg_iff.mp hk
          have hdiff : m * (k - k₀) = d * (t - t₀) := by
            rw [Nat.mul_sub, Nat.mul_sub]
            have ht₀' : m * k₀ + r = a + d * t₀ := ht₀
            have ht' : m * k + r = a + d * t := ht; omega
          have hdiff' : m' * (k - k₀) = d' * (t - t₀) := Nat.eq_of_mul_eq_mul_right hg <| by
            calc m' * (k - k₀) * g = (m' * g) * (k - k₀) := by ring
              _ = d * (t - t₀) := by rw [hm_eq, hdiff]
              _ = d' * (t - t₀) * g := by rw [← hd_eq]; ring
          obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left ⟨t - t₀, hdiff'⟩; exact ⟨q, by omega⟩
        · rintro ⟨q, rfl⟩
          change m * (k₀ + d' * q) + r ∈ LinearRecurrence.arithProg a d
          rw [LinearRecurrence.mem_arithProg_iff]
          have hmd : m * d' = d * m' := by
            calc m * d' = (m' * g) * d' := by rw [hm_eq]
              _ = (d' * g) * m' := by ring
              _ = d * m' := by rw [hd_eq]
          exact ⟨t₀ + m' * q, by
            calc m * (k₀ + d' * q) + r = (m * k₀ + r) + (m * d') * q := by ring
              _ = a + d * (t₀ + m' * q) := by rw [ht₀, hmd]; ring⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isFiniteUnionArithProg_empty

/-- Preimage of a finite union of arithmetic progressions under `k ↦ m * k + r`. -/
theorem IsFiniteUnionArithProg.preimage_mul_add {S : Set ℕ} (hS : IsFiniteUnionArithProg S)
    (m r : ℕ) : IsFiniteUnionArithProg {k : ℕ | m * k + r ∈ S} := by
  obtain ⟨I, rfl⟩ := hS
  have hpre : {k : ℕ | m * k + r ∈ ⋃ p ∈ I, LinearRecurrence.arithProg p.1 p.2} =
      ⋃ p ∈ I, {k : ℕ | m * k + r ∈ LinearRecurrence.arithProg p.1 p.2} := by ext k; simp
  rw [hpre]
  exact isFiniteUnionArithProg_biUnion I fun p _ ↦
    isFiniteUnionArithProg_preimage_arithProg m r p.1 p.2

/-- **Residue-class ascent**: if `0 < m` and `{k | m * k + r ∈ S}` is a finite union of arithmetic
progressions for every `r < m`, then `S` is a finite union of arithmetic progressions. -/
theorem IsFiniteUnionArithProg.of_forall_mod {S : Set ℕ} {m : ℕ} (hm : 0 < m)
    (h : ∀ r < m, IsFiniteUnionArithProg {k : ℕ | m * k + r ∈ S}) :
    IsFiniteUnionArithProg S := by
  have hdecomp : S = ⋃ r ∈ Finset.range m, (fun k ↦ m * k + r) '' {k : ℕ | m * k + r ∈ S} := by
    ext n; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun hn ↦ ⟨n % m, Nat.mod_lt n hm, n / m, by rwa [Nat.div_add_mod n m],
      Nat.div_add_mod n m⟩, by rintro ⟨r, -, k, hk, rfl⟩; exact hk⟩
  rw [hdecomp]
  exact isFiniteUnionArithProg_biUnion (Finset.range m) fun r hr ↦
    (h r (Finset.mem_range.mp hr)).image_mul_add m r

end ArithProg

/-! ### 2. Periodic Subsets, Orbits, the DML Property, and the Ghioca–Tucker Conjecture -/

namespace Scheme.Hom

/-- Every iterate `f.iterateHom n` of an `S`-endomorphism `f : X ⟶ X` is an `S`-endomorphism. -/
instance instIsOverIterateHom {X S : Scheme.{u}} [X.Over S] (f : X ⟶ X) [f.IsOver S] (n : ℕ) :
    (f.iterateHom n).IsOver S where
  comp_over := f.iterateHom_comp_eq (comp_over f S) n

section PeriodicOrbit
variable {X : Scheme.{u}}

/-- A subset `Y : Set X` is **`f`-periodic** if `f.iterateHom n '' Y ⊆ Y` for some `n > 0`. -/
def IsPeriodicSubset (f : X ⟶ X) (Y : Set X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ f.iterateHom n '' Y ⊆ Y

theorem isPeriodicSubset_def (f : X ⟶ X) (Y : Set X) :
    f.IsPeriodicSubset Y = (∃ n : ℕ, 0 < n ∧ f.iterateHom n '' Y ⊆ Y) := rfl

@[grind =]
theorem isPeriodicSubset_iff (f : X ⟶ X) (Y : Set X) :
    f.IsPeriodicSubset Y ↔ ∃ n : ℕ, 0 < n ∧ f.iterateHom n '' Y ⊆ Y := Iff.rfl

private lemma image_iterateHom_mul_subset {f : X ⟶ X} {Y : Set X} {n : ℕ}
    (hn : f.iterateHom n '' Y ⊆ Y) (k : ℕ) : f.iterateHom (n * k) '' Y ⊆ Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro _ ⟨y, hy, rfl⟩
    have hstep : f.iterateHom (n * (k + 1)) y = f.iterateHom n (f.iterateHom (n * k) y) := by
      rw [Nat.mul_succ, Nat.add_comm, f.iterateHom_add, Scheme.Hom.comp_apply]
    rw [hstep]; exact hn ⟨f.iterateHom (n * k) y, ih ⟨y, hy, rfl⟩, rfl⟩

/-- If `Y` is `f`-periodic, then `Y` is `(f.iterateHom m)`-periodic for every `m : ℕ`. -/
theorem IsPeriodicSubset.iterateHom {f : X ⟶ X} {Y : Set X} (hY : f.IsPeriodicSubset Y) (m : ℕ) :
    (f.iterateHom m).IsPeriodicSubset Y := by
  obtain ⟨n, hn_pos, hn⟩ := hY; refine ⟨n, hn_pos, ?_⟩
  rw [← f.iterateHom_mul, Nat.mul_comm]; exact image_iterateHom_mul_subset hn m

/-- If `0 < m` and `Y` is `(f.iterateHom m)`-periodic, then `Y` is `f`-periodic. -/
theorem IsPeriodicSubset.of_iterateHom {f : X ⟶ X} {Y : Set X} {m : ℕ} (hm : 0 < m)
    (hY : (f.iterateHom m).IsPeriodicSubset Y) : f.IsPeriodicSubset Y := by
  obtain ⟨k, hk_pos, hk⟩ := hY
  rw [← f.iterateHom_mul] at hk; exact ⟨m * k, Nat.mul_pos hm hk_pos, hk⟩

@[simp]
theorem isPeriodicSubset_iterateHom_iff (f : X ⟶ X) (Y : Set X) {m : ℕ} (hm : 0 < m) :
    (f.iterateHom m).IsPeriodicSubset Y ↔ f.IsPeriodicSubset Y :=
  ⟨IsPeriodicSubset.of_iterateHom hm, fun h ↦ h.iterateHom m⟩

/-- Return times of `x₀ : X` into an `f`-periodic subset `Y` form a finite union of arithmetic
progressions. -/
theorem IsPeriodicSubset.isFiniteUnionArithProg {f : X ⟶ X} {Y : Set X}
    (hY : f.IsPeriodicSubset Y) (x₀ : X) :
    IsFiniteUnionArithProg {n : ℕ | f.iterateHom n x₀ ∈ Y} := by
  classical
  obtain ⟨d, hd, hsub⟩ := hY
  refine IsFiniteUnionArithProg.of_forall_mod hd fun r _ ↦ ?_
  set T : Set ℕ := {k : ℕ | d * k + r ∈ {n : ℕ | f.iterateHom n x₀ ∈ Y}}
  by_cases hne : T.Nonempty
  · let k₀ : ℕ := Nat.find hne
    have hk₀ : f.iterateHom (d * k₀ + r) x₀ ∈ Y := Nat.find_spec hne
    suffices hT : T = LinearRecurrence.arithProg k₀ 1 by
      rw [hT]; exact isFiniteUnionArithProg_arithProg k₀ 1
    ext k; simp only [T, Set.mem_ofPred_eq, LinearRecurrence.mem_arithProg_iff, one_mul]
    refine ⟨fun hk ↦ ⟨k - k₀, (Nat.add_sub_of_le (Nat.find_min' hne hk)).symm⟩, ?_⟩
    rintro ⟨t, rfl⟩
    have heq : d * (k₀ + t) + r = d * t + (d * k₀ + r) := by ring
    rw [heq, f.iterateHom_add, Scheme.Hom.comp_apply]
    exact image_iterateHom_mul_subset hsub t ⟨_, hk₀, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isFiniteUnionArithProg_empty

/-- Forward orbit `{f^[n](x) | n ∈ ℕ} ⊆ |X|` of `x : (X ↘ Spec (.of K)).RationalPoint K`. -/
noncomputable def rationalPointOrbit {K : Type u} [Field K] [X.Over (Spec (.of K))] (f : X ⟶ X)
    (x : (X ↘ Spec (.of K)).RationalPoint K) : Set X :=
  Set.range fun n : ℕ ↦ f.iterateHom n (x.hom (IsLocalRing.closedPoint K))

theorem rationalPointOrbit_def {K : Type u} [Field K] [X.Over (Spec (.of K))] (f : X ⟶ X)
    (x : (X ↘ Spec (.of K)).RationalPoint K) :
    f.rationalPointOrbit x =
      Set.range fun n : ℕ ↦ f.iterateHom n (x.hom (IsLocalRing.closedPoint K)) := rfl

@[simp, grind =]
theorem mem_rationalPointOrbit_iff {K : Type u} [Field K] [X.Over (Spec (.of K))] {f : X ⟶ X}
    {x : (X ↘ Spec (.of K)).RationalPoint K} {y : X} :
    y ∈ f.rationalPointOrbit x ↔
      ∃ n : ℕ, f.iterateHom n (x.hom (IsLocalRing.closedPoint K)) = y := Iff.rfl

/-- The underlying point `x.hom (IsLocalRing.closedPoint K)` belongs to `f.rationalPointOrbit x`. -/
theorem closedPoint_mem_rationalPointOrbit {K : Type u} [Field K] [X.Over (Spec (.of K))]
    (f : X ⟶ X) (x : (X ↘ Spec (.of K)).RationalPoint K) :
    x.hom (IsLocalRing.closedPoint K) ∈ f.rationalPointOrbit x := ⟨0, by simp⟩

end PeriodicOrbit

section DMLProperty
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- A `K`-endomorphism `f : X ⟶ X` satisfies the **Dynamical Mordell–Lang (DML) property** if for
every `x ∈ X(K)` and every closed subvariety (reduced closed subscheme) `ι : V ⟶ X` over `K`,
`{n ∈ ℕ | f^[n](x) ∈ V(K)}` is a finite union of arithmetic progressions. -/
def HasDMLProperty (f : X ⟶ X) [f.IsOver (Spec (.of K))] : Prop :=
  ∀ (x : (X ↘ Spec (.of K)).RationalPoint K) (V : Scheme.{u}) [V.Over (Spec (.of K))]
    [IsReduced V] (ι : V ⟶ X) [IsClosedImmersion ι] [ι.IsOver (Spec (.of K))],
    IsFiniteUnionArithProg
      {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
        Set.range (RationalPoint.map (comp_over ι (Spec (.of K))) (L := K))}

theorem hasDMLProperty_def (f : X ⟶ X) [f.IsOver (Spec (.of K))] :
    f.HasDMLProperty K =
      ∀ (x : (X ↘ Spec (.of K)).RationalPoint K) (V : Scheme.{u}) [V.Over (Spec (.of K))]
        [IsReduced V] (ι : V ⟶ X) [IsClosedImmersion ι] [ι.IsOver (Spec (.of K))],
        IsFiniteUnionArithProg
          {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
            Set.range (RationalPoint.map (comp_over ι (Spec (.of K))) (L := K))} := rfl

@[grind =]
theorem hasDMLProperty_iff (f : X ⟶ X) [f.IsOver (Spec (.of K))] :
    f.HasDMLProperty K ↔
      ∀ (x : (X ↘ Spec (.of K)).RationalPoint K) (V : Scheme.{u}) [V.Over (Spec (.of K))]
        [IsReduced V] (ι : V ⟶ X) [IsClosedImmersion ι] [ι.IsOver (Spec (.of K))],
        IsFiniteUnionArithProg
          {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
            Set.range (RationalPoint.map (comp_over ι (Spec (.of K))) (L := K))} := Iff.rfl

/-- **Topological closed-subset characterization of `HasDMLProperty`**: `f.HasDMLProperty K` holds
iff for every `x ∈ X(K)` and every closed `Z : Set X`,
`{n : ℕ | f.iterateHom n (x.hom (IsLocalRing.closedPoint K)) ∈ Z}` is a finite union of arithmetic
progressions. -/
theorem hasDMLProperty_iff_isClosed (f : X ⟶ X) [f.IsOver (Spec (.of K))] :
    f.HasDMLProperty K ↔
      ∀ (x : (X ↘ Spec (.of K)).RationalPoint K) (Z : Set X), IsClosed Z →
        IsFiniteUnionArithProg
          {n : ℕ | f.iterateHom n (x.hom (IsLocalRing.closedPoint K)) ∈ Z} := by
  let c : Spec (.of K) := IsLocalRing.closedPoint K
  constructor
  · intro hf x Z hZ
    let Zc : Closeds X := ⟨Z, hZ⟩
    let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zc
    have hset : {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
        Set.range (RationalPoint.map (comp_over I.subschemeι (Spec (.of K))) (L := K))} =
        {n : ℕ | f.iterateHom n (x.hom c) ∈ Z} := by
      rw [range_rationalPointMap_of_isPreimmersion (comp_over I.subschemeι (Spec (.of K)))]
      ext n; simp only [Set.mem_ofPred_eq, RationalPoint.map_hom,
        Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
        Closeds.coe_mk, I, Zc]
      change (x.hom ≫ f.iterateHom n) c ∈ Z ↔ f.iterateHom n (x.hom c) ∈ Z
      rw [Scheme.Hom.comp_apply]
    exact hset ▸ hf x I.subscheme I.subschemeι
  · intro hclosed x V _ _ ι _ _
    have hset : {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
        Set.range (RationalPoint.map (comp_over ι (Spec (.of K))) (L := K))} =
        {n : ℕ | f.iterateHom n (x.hom c) ∈ Set.range ι} := by
      rw [range_rationalPointMap_of_isPreimmersion (comp_over ι (Spec (.of K)))]
      ext n; simp only [Set.mem_ofPred_eq, RationalPoint.map_hom]
      change (x.hom ≫ f.iterateHom n) c ∈ Set.range ι ↔ f.iterateHom n (x.hom c) ∈ Set.range ι
      rw [Scheme.Hom.comp_apply]
    rw [hset]; exact hclosed x (Set.range ι) ι.isClosedEmbedding.isClosed_range

end DMLProperty
end Scheme.Hom

namespace Scheme

/-- The **Ghioca–Tucker Dynamical Mordell–Lang Conjecture** in characteristic zero: for every
field `K : Type u` with `[CharZero K]`, every quasi-projective variety `X` over `K`, and every
`K`-endomorphism `f : X ⟶ X`, `f.HasDMLProperty K` holds. -/
def GhiocaTuckerDMLConjecture : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsQuasiProjectiveVarietyOver K] (f : X ⟶ X) [f.IsOver (Spec (.of K))], f.HasDMLProperty K

theorem ghiocaTuckerDMLConjecture_def :
    GhiocaTuckerDMLConjecture.{u} =
      ∀ (K : Type u) [Field K] [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
        [X.IsQuasiProjectiveVarietyOver K] (f : X ⟶ X) [f.IsOver (Spec (.of K))],
        f.HasDMLProperty K := rfl

@[grind =]
theorem ghiocaTuckerDMLConjecture_iff :
    GhiocaTuckerDMLConjecture.{u} ↔
      ∀ (K : Type u) [Field K] [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
        [X.IsQuasiProjectiveVarietyOver K] (f : X ⟶ X) [f.IsOver (Spec (.of K))],
        f.HasDMLProperty K := Iff.rfl

end Scheme

/-! ### 3. Dense-Orbit Criteria, Iterate/Conjugation Invariance, and Base-Change Descent -/

namespace Scheme.Hom

section DenseOrbitHelpers

private lemma exists_finset_irreducible_closure_inter_eq {α : Type*} [TopologicalSpace α]
    [NoetherianSpace α] (O V : Set α) :
    ∃ s : Finset (Set α),
      (∀ Y ∈ s, IsClosed Y ∧ IsIrreducible Y ∧ closure (O ∩ Y) = Y) ∧
      closure (O ∩ V) = ⋃ Y ∈ s, Y := by
  classical
  have hex : ∃ n : ℕ, ∃ s : Finset (Set α), s.card = n ∧
      (∀ Y ∈ s, IsClosed Y ∧ IsIrreducible Y) ∧ closure (O ∩ V) = ⋃ Y ∈ s, Y := by
    obtain ⟨S, hSf, hSc, hSi, hSU⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible (s := closure (O ∩ V)) isClosed_closure
    refine ⟨hSf.toFinset.card, hSf.toFinset, rfl, fun Y hY ↦ ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset] at hY; exact ⟨hSc Y hY, hSi Y hY⟩
    · rw [hSU, Set.sUnion_eq_biUnion]; simp
  obtain ⟨s, hs_card, hs_props, hs_eq⟩ := Nat.find_spec hex
  refine ⟨s, fun Y hY ↦ ⟨(hs_props Y hY).1, (hs_props Y hY).2, ?_⟩, hs_eq⟩
  apply Set.Subset.antisymm (closure_minimal Set.inter_subset_right (hs_props Y hY).1)
  let W : Set α := ⋃ Z ∈ s.erase Y, Z
  have hW : IsClosed W := (s.erase Y).finite_toSet.isClosed_biUnion fun Z hZ ↦
    (hs_props Z (Finset.mem_of_mem_erase hZ)).1
  have hOV : O ∩ V ⊆ closure (O ∩ Y) ∪ W := fun z hz ↦ by
    obtain ⟨Z, hZ, hzZ⟩ := Set.mem_iUnion₂.mp (hs_eq ▸ subset_closure hz)
    by_cases hZY : Z = Y
    · exact Or.inl (subset_closure ⟨hz.1, hZY ▸ hzZ⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨Z, Finset.mem_erase.mpr ⟨hZY, hZ⟩, hzZ⟩)
  have hY_sub : Y ⊆ closure (O ∩ Y) ∪ W :=
    (hs_eq ▸ Set.subset_biUnion_of_mem hY).trans (closure_minimal hOV (isClosed_closure.union hW))
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp (hs_props Y hY).2.isPreirreducible
      (closure (O ∩ Y)) W isClosed_closure hW hY_sub with hY_cl | hY_W
  · exact hY_cl
  · refine (Nat.find_min hex (hs_card ▸ Finset.card_erase_lt_of_mem hY)
      ⟨s.erase Y, rfl, fun Z hZ ↦ hs_props Z (Finset.mem_of_mem_erase hZ), ?_⟩).elim
    rw [hs_eq]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun Z' hZ' ↦ ?_)
      (Set.biUnion_subset_biUnion_left fun Z' hZ' ↦ Finset.mem_of_mem_erase hZ')
    by_cases hZY : Z' = Y
    · subst hZY; exact hY_W
    · exact Set.subset_biUnion_of_mem (u := id) (Finset.mem_erase.mpr ⟨hZY, hZ'⟩)

private lemma isFiniteUnionArithProg_of_subsingleton {X : Scheme.{u}} (f : X ⟶ X) (x₀ : X)
    {Y : Set X} (hsub : Y.Subsingleton) :
    IsFiniteUnionArithProg {n : ℕ | f.iterateHom n x₀ ∈ Y} := by
  set N : Set ℕ := {n : ℕ | f.iterateHom n x₀ ∈ Y}
  by_cases hN : N.Subsingleton
  · exact IsFiniteUnionArithProg.of_finite hN.finite
  · obtain ⟨n₁, hn₁, n₂, hn₂, hne⟩ := Set.not_subsingleton_iff.mp hN
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ hn₂ n₁ hn₁ hne.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
    refine IsPeriodicSubset.isFiniteUnionArithProg ⟨n₂ - n₁, Nat.sub_pos_of_lt hlt, ?_⟩ x₀
    rintro _ ⟨y, hy, rfl⟩
    rw [hsub hy hn₁, ← Scheme.Hom.comp_apply, ← f.iterateHom_add, Nat.sub_add_cancel hlt.le]
    exact hn₂

private lemma topologicalKrullDim_pos_of_nontrivial (Y : Scheme.{u}) [IsIntegral Y]
    [Nontrivial Y] : 0 < topologicalKrullDim Y := by
  have hne_bot : topologicalKrullDim Y ≠ ⊥ := by
    rw [Ne, topologicalKrullDim, Order.krullDim_eq_bot_iff]
    exact fun hE ↦ hE.false ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
  have hne_zero : topologicalKrullDim Y ≠ 0 := by
    rw [Ne, TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton]; exact not_subsingleton Y
  match h : topologicalKrullDim Y with
  | ⊥ => exact (hne_bot h).elim
  | (⊤ : ℕ∞) => exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 0)
  | (0 : ℕ) => exact (hne_zero h).elim
  | (n + 1 : ℕ) => exact_mod_cast Nat.succ_pos n
end DenseOrbitHelpers

section DenseOrbitCriterion
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- **Noetherian dense-orbit criterion** (closed-subset form): on a Noetherian `K`-scheme `X`, if
every non-subsingleton irreducible closed `Y : Set X` satisfying
`closure (f.rationalPointOrbit x ∩ Y) = Y` for some `x ∈ X(K)` is `f`-periodic, then
`f.HasDMLProperty K`. -/
theorem hasDMLProperty_of_dense_orbit_imp_periodic [IsNoetherian X] (f : X ⟶ X)
    [f.IsOver (Spec (.of K))]
    (hper : ∀ (Y : Set X), IsIrreducible Y → IsClosed Y → ¬ Y.Subsingleton →
      ∀ x : (X ↘ Spec (.of K)).RationalPoint K,
        closure (f.rationalPointOrbit x ∩ Y) = Y → f.IsPeriodicSubset Y) :
    f.HasDMLProperty K := by
  rw [hasDMLProperty_iff_isClosed]; intro x V hV
  let x₀ : X := x.hom (IsLocalRing.closedPoint K)
  obtain ⟨s, hs_props, hs_eq⟩ :=
    exists_finset_irreducible_closure_inter_eq (f.rationalPointOrbit x) V
  have hY_sub (Y : Set X) (hY : Y ∈ s) : Y ⊆ V :=
    (hs_eq ▸ Set.subset_biUnion_of_mem (u := id) hY).trans
      (closure_minimal Set.inter_subset_right hV)
  have hset : {n : ℕ | f.iterateHom n x₀ ∈ V} = ⋃ Y ∈ s, {n : ℕ | f.iterateHom n x₀ ∈ Y} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hnV ↦ ?_, fun ⟨Y, hY, hnY⟩ ↦ hY_sub Y hY hnY⟩
    have hmem : f.iterateHom n x₀ ∈ closure (f.rationalPointOrbit x ∩ V) :=
      subset_closure ⟨⟨n, rfl⟩, hnV⟩
    rwa [hs_eq, Set.mem_iUnion₂] at hmem
  rw [hset]; refine isFiniteUnionArithProg_biUnion s fun Y hY ↦ ?_
  obtain ⟨hClosed, hIrr, hDense⟩ := hs_props Y hY
  by_cases hSub : Y.Subsingleton
  · exact isFiniteUnionArithProg_of_subsingleton f x₀ hSub
  · exact (hper Y hIrr hClosed hSub x hDense).isFiniteUnionArithProg x₀

/-- **Noetherian dense-orbit criterion** (integral closed-subscheme form): on a Noetherian
`K`-scheme `X`, if every integral closed subscheme `i : Y ⟶ X` over `K` with
`0 < topologicalKrullDim Y` and dense `i ⁻¹' f.rationalPointOrbit x` (`x ∈ X(K)`) has `f`-periodic
image `Set.range i`, then `f.HasDMLProperty K`. -/
theorem hasDMLProperty_of_dense_orbit_integral_imp_periodic [IsNoetherian X] (f : X ⟶ X)
    [f.IsOver (Spec (.of K))]
    (hper : ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [IsIntegral Y]
      (i : Y ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of K))],
      0 < topologicalKrullDim Y →
      ∀ x : (X ↘ Spec (.of K)).RationalPoint K,
        Dense (i ⁻¹' f.rationalPointOrbit x) → f.IsPeriodicSubset (Set.range i)) :
    f.HasDMLProperty K := by
  refine hasDMLProperty_of_dense_orbit_imp_periodic K f fun Z hIrr hClosed hNSub x hcl ↦ ?_
  let Zc : Closeds X := ⟨Z, hClosed⟩
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zc
  have : IsIntegral I.subscheme := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hIrr
  have hrange : Set.range I.subschemeι = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : Nontrivial I.subscheme := by
    obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Set.not_subsingleton_iff.mp hNSub
    rw [← hrange] at hz₁ hz₂; obtain ⟨y₁, rfl⟩ := hz₁; obtain ⟨y₂, rfl⟩ := hz₂
    exact ⟨⟨y₁, y₂, fun h ↦ hne (congrArg I.subschemeι h)⟩⟩
  have hdense : Dense (I.subschemeι ⁻¹' f.rationalPointOrbit x) := by
    rw [dense_iff_closure_eq,
      I.subschemeι.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_inter_range, hrange, hcl, ← hrange]
    ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y, rfl⟩⟩
  rw [← hrange]
  exact hper I.subscheme I.subschemeι (topologicalKrullDim_pos_of_nontrivial I.subscheme) x hdense

/-- **Quasi-projective dense-orbit criterion**: on a quasi-projective variety `X` over `K`, if
every closed subvariety `i : Y ⟶ X` of positive algebraic dimension `0 < Y.varietyDim K` with dense
`i ⁻¹' f.rationalPointOrbit x` (`x ∈ X(K)`) has `f`-periodic image `Set.range i`, then
`f.HasDMLProperty K`. -/
theorem hasDMLProperty_of_isQuasiProjective_of_dense_orbit_imp_periodic
    [hX : X.IsQuasiProjectiveVarietyOver K] (f : X ⟶ X) [f.IsOver (Spec (.of K))]
    (hper : ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [hY : Y.IsQuasiProjectiveVarietyOver K]
      (i : Y ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of K))],
      have : IsIntegral Y := hY.toIsIntegral
      0 < Y.varietyDim K →
      ∀ x : (X ↘ Spec (.of K)).RationalPoint K,
        Dense (i ⁻¹' f.rationalPointOrbit x) → f.IsPeriodicSubset (Set.range i)) :
    f.HasDMLProperty K := by
  have : IsNoetherian X := hX.toIsVarietyOver.isNoetherian K
  refine hasDMLProperty_of_dense_orbit_integral_imp_periodic K f
    fun Y _ _ i _ _ hdim x hdense ↦ ?_
  have hY : Y.IsQuasiProjectiveVarietyOver K :=
    Scheme.IsQuasiProjectiveVarietyOver.of_isClosedImmersion K i
  have : LocallyOfFiniteType (Y ↘ Spec (.of K)) := hY.toLocallyOfFiniteType
  rw [Scheme.topologicalKrullDim_eq_varietyDim K] at hdim
  exact hper Y i (by exact_mod_cast hdim) x hdense
end DenseOrbitCriterion

section IterateConjugation
private lemma iterateHom_intertwine {X Y : Scheme.{u}} (f : X ⟶ X) (g : Y ⟶ Y) (p : X ⟶ Y)
    (hp : f ≫ p = p ≫ g) (n : ℕ) : f.iterateHom n ≫ p = p ≫ g.iterateHom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [f.iterateHom_succ, g.iterateHom_succ, Category.assoc, hp, ← Category.assoc, ih,
      Category.assoc]

variable {K : Type u} [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- **Iterate descent for dense-orbit periodicity** (closed-subset form): for `0 < m` and an
irreducible closed subset `Y : Set X`, if `Y` is `(f.iterateHom m)`-periodic whenever some
`z ∈ X(K)` has Zariski-dense `(f.iterateHom m)`-orbit intersection with `Y`, then `Y` is
`f`-periodic whenever some `x ∈ X(K)` has Zariski-dense `f`-orbit intersection with `Y`. -/
theorem dense_orbit_periodic_of_iterate {f : X ⟶ X} [IsOver f (Spec (.of K))] {m : ℕ} (hm : 0 < m)
    {Y : Set X} (hIrr : IsIrreducible Y) (hClosed : IsClosed Y)
    (hper : ∀ z : (X ↘ Spec (.of K)).RationalPoint K,
      closure ((f.iterateHom m).rationalPointOrbit z ∩ Y) = Y →
        (f.iterateHom m).IsPeriodicSubset Y)
    (x : (X ↘ Spec (.of K)).RationalPoint K)
    (hdense : closure (f.rationalPointOrbit x ∩ Y) = Y) : f.IsPeriodicSubset Y := by
  classical
  let c : Spec (.of K) := IsLocalRing.closedPoint K
  let zr (r : ℕ) : (X ↘ Spec (.of K)).RationalPoint K :=
    RationalPoint.map (comp_over (f.iterateHom r) (Spec (.of K))) x
  have hcover : f.rationalPointOrbit x ∩ Y ⊆
      ⋃ r ∈ Finset.range m, closure ((f.iterateHom m).rationalPointOrbit (zr r) ∩ Y) := by
    rintro _ ⟨⟨n, rfl⟩, hnY⟩
    refine Set.mem_iUnion₂.mpr ⟨n % m, Finset.mem_range.mpr (Nat.mod_lt n hm), subset_closure ?_⟩
    refine ⟨⟨n / m, ?_⟩, hnY⟩
    simp only [zr, RationalPoint.map_hom]
    change (f.iterateHom m).iterateHom (n / m) ((x.hom ≫ f.iterateHom (n % m)) c) =
      f.iterateHom n (x.hom c)
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← f.iterateHom_mul, ← f.iterateHom_add,
      Nat.div_add_mod]
  have hClosedU (s : Finset ℕ) :
      IsClosed (⋃ r ∈ s, closure ((f.iterateHom m).rationalPointOrbit (zr r) ∩ Y)) :=
    s.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hex : ∀ s : Finset ℕ,
      Y ⊆ (⋃ r ∈ s, closure ((f.iterateHom m).rationalPointOrbit (zr r) ∩ Y)) →
      ∃ r ∈ s, Y ⊆ closure ((f.iterateHom m).rationalPointOrbit (zr r) ∩ Y) := by
    intro s; induction s using Finset.induction with
    | empty =>
      intro hsub
      simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty,
        Set.subset_empty_iff] at hsub
      exact (hIrr.nonempty.ne_empty hsub).elim
    | @insert a s _ ih =>
      rw [Finset.set_biUnion_insert]; intro hsub
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hIrr.isPreirreducible _ _
          isClosed_closure (hClosedU s) hsub with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨r, hr, hYr⟩ := ih hs
        exact ⟨r, Finset.mem_insert_of_mem hr, hYr⟩
  obtain ⟨r, -, hr_sub⟩ :=
    hex (Finset.range m) (hdense.symm.subset.trans (closure_minimal hcover (hClosedU _)))
  exact IsPeriodicSubset.of_iterateHom hm <| hper (zr r)
    (Set.Subset.antisymm (closure_minimal Set.inter_subset_right hClosed) hr_sub)

/-- **Iterate descent for dense-orbit periodicity** (integral closed-subscheme form): for `0 < m`
and an integral closed immersion `i : Y ⟶ X`, if `Set.range i` is `(f.iterateHom m)`-periodic
whenever `Dense (i ⁻¹' (f.iterateHom m).rationalPointOrbit z)` (`z ∈ X(K)`), then `Set.range i` is
`f`-periodic whenever `Dense (i ⁻¹' f.rationalPointOrbit x)` (`x ∈ X(K)`). -/
theorem dense_orbit_integral_periodic_of_iterate {f : X ⟶ X} [IsOver f (Spec (.of K))] {m : ℕ}
    (hm : 0 < m) {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i]
    (hper : ∀ z : (X ↘ Spec (.of K)).RationalPoint K,
      Dense (i ⁻¹' (f.iterateHom m).rationalPointOrbit z) →
        (f.iterateHom m).IsPeriodicSubset (Set.range i))
    (x : (X ↘ Spec (.of K)).RationalPoint K)
    (hdense : Dense (i ⁻¹' f.rationalPointOrbit x)) : f.IsPeriodicSubset (Set.range i) := by
  have hdense_iff (g : X ⟶ X) (z : (X ↘ Spec (.of K)).RationalPoint K) :
      Dense (i ⁻¹' g.rationalPointOrbit z) ↔
        closure (g.rationalPointOrbit z ∩ Set.range i) = Set.range i := by
    rw [dense_iff_closure_eq, i.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_inter_range]
    exact ⟨fun h ↦ Set.Subset.antisymm
      (closure_minimal Set.inter_subset_right i.isClosedEmbedding.isClosed_range)
      fun _ ⟨y, hy⟩ ↦ hy ▸ show y ∈ i ⁻¹' closure (g.rationalPointOrbit z ∩ Set.range i) by
        rw [h]; trivial,
      fun h ↦ by rw [h]; ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y, rfl⟩⟩⟩
  have hIrr : IsIrreducible (Set.range i) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ Y).image i i.continuous.continuousOn
  exact dense_orbit_periodic_of_iterate hm hIrr i.isClosedEmbedding.isClosed_range
    (fun z hz ↦ hper z ((hdense_iff (f.iterateHom m) z).mpr hz)) x ((hdense_iff f x).mp hdense)

/-- If `f : X ⟶ X` satisfies `HasDMLProperty K`, then so does every iterate `f.iterateHom m`. -/
theorem HasDMLProperty.iterateHom {f : X ⟶ X} [IsOver f (Spec (.of K))] (hf : f.HasDMLProperty K)
    (m : ℕ) : (f.iterateHom m).HasDMLProperty K := by
  rw [hasDMLProperty_iff_isClosed] at hf ⊢; intro x Z hZ
  have hset : {k : ℕ | (f.iterateHom m).iterateHom k (x.hom (IsLocalRing.closedPoint K)) ∈ Z} =
      {k : ℕ | m * k + 0 ∈ {n : ℕ | f.iterateHom n (x.hom (IsLocalRing.closedPoint K)) ∈ Z}} := by
    ext k; simp only [Set.mem_ofPred_eq, Nat.add_zero, ← f.iterateHom_mul]
  rw [hset]; exact (hf x Z hZ).preimage_mul_add m 0

/-- If `0 < m` and `(f.iterateHom m).HasDMLProperty K`, then `f.HasDMLProperty K`. -/
theorem hasDMLProperty_of_iterate {f : X ⟶ X} [IsOver f (Spec (.of K))] {m : ℕ} (hm : 0 < m)
    (h : (f.iterateHom m).HasDMLProperty K) : f.HasDMLProperty K := by
  rw [hasDMLProperty_iff_isClosed] at h ⊢
  let c : Spec (.of K) := IsLocalRing.closedPoint K
  intro x Z hZ
  refine IsFiniteUnionArithProg.of_forall_mod hm fun r _ ↦ ?_
  let xr : (X ↘ Spec (.of K)).RationalPoint K :=
    RationalPoint.map (comp_over (f.iterateHom r) (Spec (.of K))) x
  have hset : {k : ℕ | m * k + r ∈ {n : ℕ | f.iterateHom n (x.hom c) ∈ Z}} =
      {k : ℕ | (f.iterateHom m).iterateHom k (xr.hom c) ∈ Z} := by
    ext k; simp only [Set.mem_ofPred_eq, xr, RationalPoint.map_hom]
    change f.iterateHom (m * k + r) (x.hom c) ∈ Z ↔
      (f.iterateHom m).iterateHom k ((x.hom ≫ f.iterateHom r) c) ∈ Z
    rw [f.iterateHom_add, f.iterateHom_mul, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  rw [hset]; exact h xr Z hZ

/-- For `0 < m`, `(f.iterateHom m).HasDMLProperty K ↔ f.HasDMLProperty K`. -/
@[simp]
theorem hasDMLProperty_iterateHom_iff (f : X ⟶ X) [IsOver f (Spec (.of K))] {m : ℕ} (hm : 0 < m) :
    (f.iterateHom m).HasDMLProperty K ↔ f.HasDMLProperty K :=
  ⟨hasDMLProperty_of_iterate hm, fun hf ↦ hf.iterateHom m⟩

/-- **Isomorphism transport for `HasDMLProperty`**: if `σ : X ≅ Y` over `K` satisfies
`f ≫ σ.hom = σ.hom ≫ g`, then `g.HasDMLProperty K` implies `f.HasDMLProperty K`. -/
theorem hasDMLProperty_of_iso {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] {f : X ⟶ X}
    [IsOver f (Spec (.of K))] {g : Y ⟶ Y} [IsOver g (Spec (.of K))] (σ : X ≅ Y)
    [IsOver σ.hom (Spec (.of K))] (hσ : f ≫ σ.hom = σ.hom ≫ g) (hg : g.HasDMLProperty K) :
    f.HasDMLProperty K := by
  rw [hasDMLProperty_iff_isClosed] at hg ⊢
  let c : Spec (.of K) := IsLocalRing.closedPoint K
  intro x Z hZ
  let y : (Y ↘ Spec (.of K)).RationalPoint K :=
    RationalPoint.map (comp_over σ.hom (Spec (.of K))) x
  have hset : {n : ℕ | f.iterateHom n (x.hom c) ∈ Z} =
      {n : ℕ | g.iterateHom n (y.hom c) ∈ σ.inv ⁻¹' Z} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_preimage, y, RationalPoint.map_hom]
    change f.iterateHom n (x.hom c) ∈ Z ↔ σ.inv (g.iterateHom n ((x.hom ≫ σ.hom) c)) ∈ Z
    have hpt : σ.inv (g.iterateHom n ((x.hom ≫ σ.hom) c)) = f.iterateHom n (x.hom c) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc,
        ← Category.assoc σ.hom, ← iterateHom_intertwine f g σ.hom hσ n, Category.assoc,
        σ.hom_inv_id, Category.comp_id, Scheme.Hom.comp_apply]
    rw [hpt]
  rw [hset]; exact hg y (σ.inv ⁻¹' Z) (hZ.preimage σ.inv.continuous)

/-- Equivalence form of `hasDMLProperty_of_iso` across a `K`-scheme isomorphism `σ : X ≅ Y`. -/
theorem hasDMLProperty_iff_of_iso {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] {f : X ⟶ X}
    [IsOver f (Spec (.of K))] {g : Y ⟶ Y} [IsOver g (Spec (.of K))] (σ : X ≅ Y)
    [IsOver σ.hom (Spec (.of K))] (hσ : f ≫ σ.hom = σ.hom ≫ g) :
    f.HasDMLProperty K ↔ g.HasDMLProperty K := by
  have : IsOver σ.symm.hom (Spec (.of K)) := inferInstanceAs (IsOver σ.inv (Spec (.of K)))
  refine ⟨fun hf ↦ hasDMLProperty_of_iso σ.symm ?_ hf, hasDMLProperty_of_iso σ hσ⟩
  calc g ≫ σ.symm.hom = σ.inv ≫ (σ.hom ≫ g) ≫ σ.inv := by simp
    _ = σ.inv ≫ (f ≫ σ.hom) ≫ σ.inv := by rw [hσ]
    _ = σ.symm.hom ≫ f := by simp

/-- **Conjugation invariance**: if `σ : X ≅ Y` over `K` and `(σ.inv ≫ f ≫ σ.hom).HasDMLProperty K`,
then `f.HasDMLProperty K`. -/
theorem hasDMLProperty_of_conj {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] {f : X ⟶ X}
    [IsOver f (Spec (.of K))] (σ : X ≅ Y) [IsOver σ.hom (Spec (.of K))]
    (h : (σ.inv ≫ f ≫ σ.hom).HasDMLProperty K) : f.HasDMLProperty K :=
  hasDMLProperty_of_iso σ (by simp) h

@[simp]
theorem hasDMLProperty_conj_iff {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] (f : X ⟶ X)
    [IsOver f (Spec (.of K))] (σ : X ≅ Y) [IsOver σ.hom (Spec (.of K))] :
    (σ.inv ≫ f ≫ σ.hom).HasDMLProperty K ↔ f.HasDMLProperty K :=
  (hasDMLProperty_iff_of_iso σ (by simp)).symm

/-- **Conjugated-iterate descent**: if `0 < n`, `σ : X ≅ Y` over `K`, and
`(σ.inv ≫ f.iterateHom n ≫ σ.hom).HasDMLProperty K`, then `f.HasDMLProperty K`. -/
theorem hasDMLProperty_of_conj_iterate {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] {f : X ⟶ X}
    [IsOver f (Spec (.of K))] (σ : X ≅ Y) [IsOver σ.hom (Spec (.of K))] {n : ℕ} (hn : 0 < n)
    (h : (σ.inv ≫ f.iterateHom n ≫ σ.hom).HasDMLProperty K) : f.HasDMLProperty K :=
  hasDMLProperty_of_iterate hn (hasDMLProperty_of_conj σ h)

end IterateConjugation

section BaseChange

/-- **General pullback descent of `HasDMLProperty` along field extensions**: if `φ : K →+* L` is a
field homomorphism, `X_L` is a pullback of `X` along `Spec.map (CommRingCat.ofHom φ)` with first
projection `p₁ : X_L ⟶ X`, `f_L ≫ p₁ = p₁ ≫ f`, and `f_L.HasDMLProperty L`, then
`f.HasDMLProperty K`. -/
theorem hasDMLProperty_of_isPullback {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    {X X_L : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over X_L (Spec (.of L))]
    {f : X ⟶ X} [IsOver f (Spec (.of K))] {f_L : X_L ⟶ X_L} [IsOver f_L (Spec (.of L))]
    {p₁ : X_L ⟶ X}
    (hp : IsPullback p₁ (X_L ↘ Spec (.of L)) (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ)))
    (hf_L : f_L ≫ p₁ = p₁ ≫ f) (hDML : f_L.HasDMLProperty L) : f.HasDMLProperty K := by
  rw [hasDMLProperty_iff_isClosed] at hDML ⊢
  let cK : Spec (.of K) := IsLocalRing.closedPoint K
  let cL : Spec (.of L) := IsLocalRing.closedPoint L
  intro x Z hZ
  have hx_id : x.hom ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    rw [x.comp_eq, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hw : (Spec.map (CommRingCat.ofHom φ) ≫ x.hom) ≫ (X ↘ Spec (.of K)) =
      𝟙 (Spec (.of L)) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [Category.assoc, hx_id, Category.comp_id, Category.id_comp]
  let y : (X_L ↘ Spec (.of L)).RationalPoint L :=
    RationalPoint.mk (hp.lift (Spec.map (CommRingCat.ofHom φ) ≫ x.hom) (𝟙 (Spec (.of L))) hw) <| by
      rw [hp.lift_snd, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hset : {n : ℕ | f.iterateHom n (x.hom cK) ∈ Z} =
      {n : ℕ | f_L.iterateHom n (y.hom cL) ∈ p₁ ⁻¹' Z} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hpt : p₁ (f_L.iterateHom n (y.hom cL)) = f.iterateHom n (x.hom cK) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        iterateHom_intertwine f_L f p₁ hf_L n, ← Category.assoc,
        show y.hom ≫ p₁ = Spec.map (CommRingCat.ofHom φ) ≫ x.hom from hp.lift_fst _ _ _,
        Category.assoc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      congr 2; exact Subsingleton.elim _ _
    rw [hpt]
  rw [hset]; exact hDML y (p₁ ⁻¹' Z) (hZ.preimage p₁.continuous)

/-- Base-changed `L`-endomorphism `f_L : X ×_{Spec K} Spec L ⟶ X ×_{Spec K} Spec L` along
`φ : K →+* L`. -/
noncomputable def baseChangeEnd {K L : Type u} [CommRing K] [CommRing L] (φ : K →+* L)
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] (f : X ⟶ X) [IsOver f (Spec (.of K))] :
    pullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ)) ⟶
      pullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ)) :=
  pullback.map (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ))
    (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ))
    f (𝟙 (Spec (.of L))) (𝟙 (Spec (.of K))) (by simp) (by simp)

theorem baseChangeEnd_def {K L : Type u} [CommRing K] [CommRing L] (φ : K →+* L)
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] (f : X ⟶ X) [IsOver f (Spec (.of K))] :
    f.baseChangeEnd φ =
      pullback.map (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ))
        (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ))
        f (𝟙 (Spec (.of L))) (𝟙 (Spec (.of K))) (by simp) (by simp) := rfl

@[reassoc (attr := simp)]
theorem baseChangeEnd_fst {K L : Type u} [CommRing K] [CommRing L] (φ : K →+* L)
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] (f : X ⟶ X) [IsOver f (Spec (.of K))] :
    f.baseChangeEnd φ ≫ pullback.fst (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ)) =
      pullback.fst (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ)) ≫ f := by
  simp [baseChangeEnd_def]

/-- `f.baseChangeEnd φ` is a morphism over `Spec (.of L)`. -/
instance instIsOverBaseChangeEnd {K L : Type u} [CommRing K] [CommRing L] (φ : K →+* L)
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] (f : X ⟶ X) [IsOver f (Spec (.of K))] :
    IsOver (f.baseChangeEnd φ) (Spec (.of L)) where
  comp_over := by
    change f.baseChangeEnd φ ≫ pullback.snd _ _ = pullback.snd _ _; simp [baseChangeEnd_def]

/-- **Base-change descent for `HasDMLProperty`**: if `φ : K →+* L` is a field homomorphism and
`(f.baseChangeEnd φ).HasDMLProperty L`, then `f.HasDMLProperty K`. -/
theorem hasDMLProperty_of_baseChange {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] {f : X ⟶ X} [IsOver f (Spec (.of K))]
    (h : (f.baseChangeEnd φ).HasDMLProperty L) : f.HasDMLProperty K :=
  hasDMLProperty_of_isPullback φ
    (IsPullback.of_hasPullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom φ)))
    (f.baseChangeEnd_fst φ) h

end BaseChange

/-! ### 4. `[Nontrivial]` Non-Vacuity and Positive-Characteristic Sharpness Witnesses -/

/-- The identity morphism `𝟙 X : X ⟶ X` of any `K`-scheme `X` satisfies `HasDMLProperty K`. -/
theorem hasDMLProperty_id (K : Type u) [Field K] (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))] :
    (𝟙 X : X ⟶ X).HasDMLProperty K := by
  rw [hasDMLProperty_iff_isClosed]; intro x Z _
  set S : Set ℕ := {n : ℕ | (𝟙 X : X ⟶ X).iterateHom n (x.hom (IsLocalRing.closedPoint K)) ∈ Z}
  by_cases hx : x.hom (IsLocalRing.closedPoint K) ∈ Z
  · rw [Set.eq_univ_of_forall (s := S) fun n ↦ by simpa [S, iterateHom_id] using hx]
    exact isFiniteUnionArithProg_univ
  · rw [Set.eq_empty_of_forall_notMem (s := S) fun n ↦ by simpa [S, iterateHom_id] using hx]
    exact isFiniteUnionArithProg_empty

end Scheme.Hom

section Witnesses

/-- `projectiveSpace K n` over a field `K` is a smooth projective variety over `K`. -/
instance instIsSmoothProjectiveVarietyOverProjectiveSpace (K : Type u) [Field K] (n : ℕ) :
    (projectiveSpace K n).IsSmoothProjectiveVarietyOver K :=
  (Scheme.isSmoothProjectiveVarietyOver_iff_of_iso K
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1))))).mp inferInstance

/-- Projective `(n + 1)`-space `projectiveSpace K (n + 1)` over a field `K` is `[Nontrivial]`. -/
instance instNontrivialProjectiveSpaceSucc (K : Type u) [Field K] (n : ℕ) :
    Nontrivial (projectiveSpace K (n + 1)) := by
  have hP := instIsSmoothProjectiveVarietyOverProjectiveSpace K (n + 1)
  have : IsIntegral (projectiveSpace K (n + 1)) := hP.toIsIntegral
  have : LocallyOfFiniteType (projectiveSpace K (n + 1) ↘ Spec (.of K)) := hP.toLocallyOfFiniteType
  have hiso := Scheme.varietyDim_eq_of_iso K
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 2))))
  have hproj := TauCeti.SymmetricAlgebra.varietyDim_proj_add_one K (Fin (n + 2) → K)
  rw [Module.finrank_fin_fun] at hproj
  exact (Scheme.varietyDim_pos_iff_nontrivial K).mp (by omega)

/-- Positive `[Nontrivial]` witness: `𝟙 (projectiveSpace ℚ 1)` satisfies `HasDMLProperty ℚ`. -/
theorem hasDMLProperty_id_projectiveSpace_rat_one :
    (𝟙 (projectiveSpace ℚ 1) : projectiveSpace ℚ 1 ⟶ projectiveSpace ℚ 1).HasDMLProperty ℚ :=
  Scheme.Hom.hasDMLProperty_id ℚ (projectiveSpace ℚ 1)

/-- Coordinate `(ZMod 2)⟮T⟯`-algebra endomorphism `(X₀, X₁, X₂) ↦ ((T + 1) X₀, T X₁, X₂)`. -/
noncomputable def lechAlgEnd :
    MvPolynomial (Fin 3) (RatFunc (ZMod 2)) →ₐ[RatFunc (ZMod 2)]
      MvPolynomial (Fin 3) (RatFunc (ZMod 2)) :=
  MvPolynomial.aeval
    ![MvPolynomial.C (RatFunc.X + 1) * MvPolynomial.X 0,
      MvPolynomial.C RatFunc.X * MvPolynomial.X 1, MvPolynomial.X 2]

/-- Lech's diagonal `(ZMod 2)⟮T⟯`-endomorphism `(x, y, z) ↦ ((T + 1) x, T y, z)` on `𝔸³_{𝔽₂(T)}`. -/
noncomputable def lechDiagEnd :
    Spec (.of (MvPolynomial (Fin 3) (RatFunc (ZMod 2)))) ⟶
      Spec (.of (MvPolynomial (Fin 3) (RatFunc (ZMod 2)))) :=
  Spec.map (CommRingCat.ofHom lechAlgEnd.toRingHom)

theorem lechDiagEnd_def : lechDiagEnd = Spec.map (CommRingCat.ofHom lechAlgEnd.toRingHom) := rfl

/-- `lechDiagEnd` is a morphism over `Spec (.of (RatFunc (ZMod 2)))`. -/
instance instIsOverLechDiagEnd : lechDiagEnd.IsOver (Spec (.of (RatFunc (ZMod 2)))) where
  comp_over := by
    rw [specOverSpec_over, lechDiagEnd_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact lechAlgEnd.comp_algebraMap

private lemma lechDiagEnd_iterateHom (n : ℕ) :
    lechDiagEnd.iterateHom n = Spec.map (CommRingCat.ofHom (lechAlgEnd.toRingHom ^ n)) := by
  induction n with
  | zero => rw [Scheme.Hom.iterateHom_zero, pow_zero]; exact (Spec.map_id _).symm
  | succ n ih =>
    rw [Scheme.Hom.iterateHom_succ, ih, lechDiagEnd_def, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, pow_succ, RingHom.mul_def]

private lemma lechAlgEnd_pow_X (n : ℕ) :
    (lechAlgEnd.toRingHom ^ n) (MvPolynomial.X 0) =
        MvPolynomial.C ((RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n) * MvPolynomial.X 0 ∧
      (lechAlgEnd.toRingHom ^ n) (MvPolynomial.X 1) =
        MvPolynomial.C ((RatFunc.X : RatFunc (ZMod 2)) ^ n) * MvPolynomial.X 1 ∧
      (lechAlgEnd.toRingHom ^ n) (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    have hC (c) : lechAlgEnd.toRingHom (MvPolynomial.C c) = MvPolynomial.C c :=
      MvPolynomial.aeval_C _ c
    have hX0 : lechAlgEnd.toRingHom (MvPolynomial.X 0) =
        MvPolynomial.C (RatFunc.X + 1) * MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
    have hX1 : lechAlgEnd.toRingHom (MvPolynomial.X 1) =
        MvPolynomial.C RatFunc.X * MvPolynomial.X 1 := MvPolynomial.aeval_X _ 1
    have hX2 : lechAlgEnd.toRingHom (MvPolynomial.X 2) = MvPolynomial.X 2 :=
      MvPolynomial.aeval_X _ 2
    rw [pow_succ', RingHom.mul_def]
    exact ⟨by rw [RingHom.comp_apply, ih0, map_mul, hC, hX0, ← mul_assoc, ← map_mul, ← pow_succ],
      by rw [RingHom.comp_apply, ih1, map_mul, hC, hX1, ← mul_assoc, ← map_mul, ← pow_succ],
      by rw [RingHom.comp_apply, ih2, hX2]⟩

private lemma exists_add_one_pow_eq {R : Type*} [CommRing R] (u : R) (d : ℕ) :
    ∃ P : R, (u + 1) ^ d = u * P + 1 := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih => obtain ⟨P, hP⟩ := ih; exact ⟨P * (u + 1) + 1, by rw [pow_succ, hP]; ring⟩

private lemma coeff_X_add_one_pow_self (a : ℕ) :
    ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ a).coeff a = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X, ih,
      Polynomial.coeff_eq_zero_of_natDegree_lt, add_zero]
    exact ((Polynomial.natDegree_pow_le (p := (Polynomial.X + 1 : Polynomial (ZMod 2)))
      (n := a)).trans_eq (by
        rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C (1 : ZMod 2), mul_one])).trans_lt
      (Nat.lt_succ_self a)

/-- The characteristic-2 Lech zero set `{n : ℕ | (T + 1)^n - T^n - 1 = 0}` in `𝔽₂(T)` is not
a finite union of arithmetic progressions. -/
theorem not_isFiniteUnionArithProg_lechZeroSet :
    ¬ IsFiniteUnionArithProg
      {n : ℕ | (RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n -
        (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 = 0} := by
  have hinj := IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
  have hX : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X = RatFunc.X := rfl
  have hmem_iff (n : ℕ) :
      ((RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n - (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 = 0) ↔
      (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ n = Polynomial.X ^ n + 1 := by
    rw [sub_eq_zero, sub_eq_iff_eq_add']
    exact ⟨fun h ↦ hinj (by simpa only [map_add, map_pow, map_one, hX] using h), fun h ↦ by
      simpa only [map_add, map_pow, map_one, hX] using
        congrArg (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) h⟩
  rintro ⟨I, hEq⟩
  have h2pow (k : ℕ) : 2 ^ k ∈ ⋃ p ∈ I, LinearRecurrence.arithProg p.1 p.2 := by
    rw [← hEq, Set.mem_ofPred_eq, hmem_iff,
      add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 k, one_pow]
  have hpos : ∃ p ∈ I, 0 < p.2 := by
    by_contra! h0
    refine Set.infinite_of_injective_forall_mem
      (fun a b hab ↦ Nat.pow_right_injective (by omega : 2 ≤ 2) hab) h2pow
      (I.finite_toSet.biUnion fun p hp ↦ ?_)
    rw [Nat.eq_zero_of_le_zero (h0 p hp), arithProg_zero]; exact Set.finite_singleton p.1
  obtain ⟨⟨a, d⟩, hpI, hd⟩ := hpos
  have hprog (t : ℕ) : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (a + d * t) =
      Polynomial.X ^ (a + d * t) + 1 := by
    have ht : a + d * t ∈ {n : ℕ | (RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n -
        (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 = 0} := by
      rw [hEq]; exact Set.mem_iUnion₂.mpr ⟨(a, d), hpI, ⟨t, rfl⟩⟩
    exact (hmem_iff (a + d * t)).mp ht
  have ha0 : a ≠ 0 := fun ha ↦ by
    have h0 := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 0) (ha ▸ hprog 0); simp at h0
  let q : ℕ := a + 1
  have hnot_le : ¬ 2 ^ q ≤ a := Nat.not_le.mpr ((Nat.lt_succ_self a).trans Nat.lt_two_pow_self)
  obtain ⟨P, hP⟩ := exists_add_one_pow_eq ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ q)) d
  have hstep : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (a + d * 2 ^ q) =
      Polynomial.X ^ (2 ^ q) * ((Polynomial.X + 1) ^ a * P) + (Polynomial.X + 1) ^ a := by
    rw [pow_add, Nat.mul_comm d, pow_mul,
      add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 q, one_pow, hP]; ring
  have hcoeff := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff a) (hprog (2 ^ q))
  have hne_deg : a ≠ a + d * 2 ^ q := by
    have := Nat.pow_pos (a := 2) (n := q) (by omega); nlinarith
  simp only [hstep, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', hnot_le, ↓reduceIte,
    zero_add, coeff_X_add_one_pow_self, Polynomial.coeff_X_pow, hne_deg, Polynomial.coeff_one,
    ha0, add_zero] at hcoeff
  exact one_ne_zero hcoeff

private lemma primeSpectrum_asIdeal_eq_bot {L : Type*} [Field L] (P : PrimeSpectrum L) :
    P.asIdeal = ⊥ :=
  eq_bot_iff.mpr fun a ha ↦ by_contra fun ha0 ↦
    P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (mul_inv_cancel₀ ha0 ▸ P.asIdeal.mul_mem_right
      a⁻¹ ha))

/-- **Lech's positive-characteristic failure of `HasDMLProperty`**: on `𝔸³_{𝔽₂(T)}`, `lechDiagEnd`
fails to satisfy `HasDMLProperty (RatFunc (ZMod 2))` along `V(X₀ - X₁ - X₂)` at `(1, 1, 1)`. -/
theorem not_hasDMLProperty_lechDiagEnd :
    ¬ lechDiagEnd.HasDMLProperty (RatFunc (ZMod 2)) := by
  rw [Scheme.Hom.hasDMLProperty_iff_isClosed]; intro hDML
  let cF : Spec (.of (RatFunc (ZMod 2))) := IsLocalRing.closedPoint (RatFunc (ZMod 2))
  let ev₁ : MvPolynomial (Fin 3) (RatFunc (ZMod 2)) →ₐ[RatFunc (ZMod 2)] RatFunc (ZMod 2) :=
    MvPolynomial.aeval (fun _ : Fin 3 ↦ (1 : RatFunc (ZMod 2)))
  let x : (Spec (.of (MvPolynomial (Fin 3) (RatFunc (ZMod 2)))) ↘
      Spec (.of (RatFunc (ZMod 2)))).RationalPoint (RatFunc (ZMod 2)) :=
    Scheme.Hom.RationalPoint.mk (Spec.map (CommRingCat.ofHom ev₁.toRingHom)) <| by
      rw [specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; exact ev₁.comp_algebraMap
  let g : MvPolynomial (Fin 3) (RatFunc (ZMod 2)) :=
    MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2
  let Z : Set (Spec (.of (MvPolynomial (Fin 3) (RatFunc (ZMod 2))))) := PrimeSpectrum.zeroLocus {g}
  have hevC (c) : ev₁.toRingHom (MvPolynomial.C c) = c := MvPolynomial.aeval_C _ c
  have hevX (i) : ev₁.toRingHom (MvPolynomial.X i) = 1 := MvPolynomial.aeval_X _ i
  have hset : {n : ℕ | lechDiagEnd.iterateHom n (x.hom cF) ∈ Z} =
      {n : ℕ | (RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n -
        (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 = 0} := by
    ext n
    change lechDiagEnd.iterateHom n ((Spec.map (CommRingCat.ofHom ev₁.toRingHom)) cF) ∈ Z ↔ _
    rw [lechDiagEnd_iterateHom, ← Scheme.Hom.comp_apply, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change PrimeSpectrum.comap (ev₁.toRingHom.comp (lechAlgEnd.toRingHom ^ n))
        (IsLocalRing.closedPoint (RatFunc (ZMod 2))) ∈ PrimeSpectrum.zeroLocus {g} ↔ _
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe,
      PrimeSpectrum.comap_asIdeal, primeSpectrum_asIdeal_eq_bot, Ideal.mem_comap, Ideal.mem_bot,
      RingHom.comp_apply]
    obtain ⟨h0, h1, h2⟩ := lechAlgEnd_pow_X n
    have heval : ev₁.toRingHom ((lechAlgEnd.toRingHom ^ n) g) =
        (RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n - (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 := by
      dsimp only [g]
      rw [map_sub, map_sub, map_sub, map_sub, h0, h1, h2, map_mul, map_mul,
        hevC, hevC, hevX, hevX, hevX, mul_one, mul_one]
    rw [heval]; rfl
  have hfin : IsFiniteUnionArithProg {n : ℕ | lechDiagEnd.iterateHom n (x.hom cF) ∈ Z} :=
    hDML x Z (PrimeSpectrum.isClosed_zeroLocus {g})
  rw [hset] at hfin; exact not_isFiniteUnionArithProg_lechZeroSet hfin

/-- **Sharpness of characteristic zero in `Scheme.GhiocaTuckerDMLConjecture`**: in characteristic
`2`, there exists a `[Nontrivial]` quasi-projective variety `X` over `K` (`CharP K 2`) and a
`K`-endomorphism `f : X ⟶ X` with `¬ f.HasDMLProperty K`. -/
theorem exists_isQuasiProjectiveVarietyOver_charP_not_hasDMLProperty :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (X : Scheme.{0}) (_ : X.Over (Spec (.of K)))
      (_ : Nontrivial X) (_ : X.IsQuasiProjectiveVarietyOver K) (f : X ⟶ X)
      (_ : f.IsOver (Spec (.of K))), ¬ f.HasDMLProperty K := by
  let K := RatFunc (ZMod 2); let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 3) K))
  have hNontriv : Nontrivial X := by
    let p₀ : MvPolynomial (Fin 3) K →+* K := (MvPolynomial.aeval (0 : Fin 3 → K)).toRingHom
    let p₁ : MvPolynomial (Fin 3) K →+* K := (MvPolynomial.aeval (1 : Fin 3 → K)).toRingHom
    refine ⟨⟨PrimeSpectrum.comap p₀ (IsLocalRing.closedPoint K),
      PrimeSpectrum.comap p₁ (IsLocalRing.closedPoint K), fun h ↦ ?_⟩⟩
    have hc := primeSpectrum_asIdeal_eq_bot (IsLocalRing.closedPoint K)
    have hmem : MvPolynomial.X 0 ∈ (PrimeSpectrum.comap p₀ (IsLocalRing.closedPoint K)).asIdeal :=
      by rw [PrimeSpectrum.comap_asIdeal, hc, Ideal.mem_comap, Ideal.mem_bot]; simp [p₀]
    rw [h, PrimeSpectrum.comap_asIdeal, hc, Ideal.mem_comap, Ideal.mem_bot] at hmem
    simp [p₁] at hmem
  exact ⟨K, inferInstance,
    charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial (ZMod 2)) K) 2, X,
    inferInstance, hNontriv, inferInstance, lechDiagEnd, inferInstance,
    not_hasDMLProperty_lechDiagEnd⟩
end Witnesses
end AlgebraicGeometry
end
