module

public import PaperLib.Algebra.Group.ForwardDifference

/-!
# Group Polynomials and Polynomial Degree

This module develops coordinate-free group polynomials between additive commutative monoids and
abelian groups defined via vanishing of multi-increment (mixed) forward difference operators
`TauCeti.fwdDiffList`:

1. *Group polynomials and polynomial degree*:
   Group polynomials of bounded degree defined via vanishing of all `(n + 1)`-increment mixed
   forward differences (`GroupPolynomial.IsGroupPolynomialOfDegLe`), specialization to
   constant-step iterated differences
   (`GroupPolynomial.IsGroupPolynomialOfDegLe.fwdDiff_iter_eq_zero`), recursive degree
   characterizations (`GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff`,
   `GroupPolynomial.isGroupPolynomialOfDegLe_succ_iff`), general and continuous group polynomials
   (`GroupPolynomial.IsGroupPolynomial`, `GroupPolynomial.IsContinuousGroupPolynomial`), minimal
   degree (`GroupPolynomial.groupPolynomialDegree`, `GroupPolynomial.groupPolynomialDegree_def`),
   degree monotonicity (`GroupPolynomial.IsGroupPolynomialOfDegLe.mono`), and closure under
   addition, negation, subtraction, scalar multiplication, translation, forward differencing, and
   homomorphism precomposition.
2. *Explicit witnesses on `ℤ` and `ℝ`*:
   Positive quadratic witnesses of exact degree `2`
   (`GroupPolynomial.isGroupPolynomialOfDegLe_sq_int`,
   `GroupPolynomial.groupPolynomialDegree_sq_int`,
   `GroupPolynomial.isGroupPolynomialOfDegLe_sq_real`,
   `GroupPolynomial.groupPolynomialDegree_sq_real`,
   `GroupPolynomial.isContinuousGroupPolynomial_sq_real`) and negative singleton indicator
   witnesses via `Set.indicator`
   (`GroupPolynomial.not_isGroupPolynomial_indicator_singleton_zero_int`,
   `GroupPolynomial.not_continuous_indicator_singleton_zero_real`,
   `GroupPolynomial.not_isGroupPolynomial_indicator_singleton_zero_real`,
   `GroupPolynomial.not_isContinuousGroupPolynomial_indicator_singleton_zero_real`).

## Main declarations

* `GroupPolynomial.IsGroupPolynomialOfDegLe`, `GroupPolynomial.IsGroupPolynomial`,
  `GroupPolynomial.IsContinuousGroupPolynomial`: bounded-degree, general, and continuous group
  polynomial predicates.
* `GroupPolynomial.groupPolynomialDegree`: minimal degree of a group polynomial (with the standard
  `sInf ∅ = 0` convention off `GroupPolynomial.IsGroupPolynomial`).
* `GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff`,
  `GroupPolynomial.isGroupPolynomialOfDegLe_succ_iff`,
  `GroupPolynomial.IsGroupPolynomial.groupPolynomialDegree_le_iff`,
  `GroupPolynomial.groupPolynomialDegree_fwdDiff_le`: recursive degree characterizations, minimal
  degree characterization, and degree lowering under forward differencing.
* `GroupPolynomial.isGroupPolynomial_sq_int`, `GroupPolynomial.groupPolynomialDegree_sq_int`,
  `GroupPolynomial.isContinuousGroupPolynomial_sq_real`,
  `GroupPolynomial.not_isGroupPolynomial_indicator_singleton_zero_int`,
  `GroupPolynomial.not_isContinuousGroupPolynomial_indicator_singleton_zero_real`: domain-authentic
  positive and negative witnesses on `ℤ` and `ℝ`.
-/

@[expose] public section

section BoundedDegreeGroupPolynomials

open scoped fwdDiff

namespace GroupPolynomial

variable {Y Y₁ G : Type*} [AddCommMonoid Y] [AddCommMonoid Y₁] [AddCommGroup G]

/-- A function `ψ : Y → G` on an additive commutative monoid `Y` with values in an abelian group
`G` is a group polynomial of degree at most `n` if `TauCeti.fwdDiffList` vanishes on `ψ` for every
list of increments in `Y` of length `n + 1`. -/
def IsGroupPolynomialOfDegLe (n : ℕ) (ψ : Y → G) : Prop :=
  ∀ hs : List Y, hs.length = n + 1 → TauCeti.fwdDiffList hs ψ = 0

/-- Explicit definition of `GroupPolynomial.IsGroupPolynomialOfDegLe`. -/
theorem isGroupPolynomialOfDegLe_def (n : ℕ) (ψ : Y → G) :
    IsGroupPolynomialOfDegLe n ψ =
      (∀ hs : List Y, hs.length = n + 1 → TauCeti.fwdDiffList hs ψ = 0) := rfl

/-- Characterization of `GroupPolynomial.IsGroupPolynomialOfDegLe` via vanishing of mixed forward
differences of length `n + 1`. -/
@[simp, grind =]
theorem isGroupPolynomialOfDegLe_iff {n : ℕ} {ψ : Y → G} :
    IsGroupPolynomialOfDegLe n ψ ↔
      ∀ hs : List Y, hs.length = n + 1 → TauCeti.fwdDiffList hs ψ = 0 :=
  Iff.rfl

/-- Pointwise characterization of `GroupPolynomial.IsGroupPolynomialOfDegLe`. -/
theorem isGroupPolynomialOfDegLe_iff_apply {n : ℕ} {ψ : Y → G} :
    IsGroupPolynomialOfDegLe n ψ ↔
      ∀ hs : List Y, hs.length = n + 1 → ∀ y : Y, TauCeti.fwdDiffList hs ψ y = 0 :=
  ⟨fun h hs hlen y ↦ congr_fun (h hs hlen) y,
    fun h hs hlen ↦ funext fun y ↦ h hs hlen y⟩

/-- A function `ψ : Y → G` is a group polynomial if it satisfies
`GroupPolynomial.IsGroupPolynomialOfDegLe` at degree bound `n` for some `n : ℕ`. -/
def IsGroupPolynomial (ψ : Y → G) : Prop :=
  ∃ n : ℕ, IsGroupPolynomialOfDegLe n ψ

/-- Explicit definition of `GroupPolynomial.IsGroupPolynomial`. -/
theorem isGroupPolynomial_def (ψ : Y → G) :
    IsGroupPolynomial ψ = ∃ n : ℕ, IsGroupPolynomialOfDegLe n ψ := rfl

/-- Characterization of `GroupPolynomial.IsGroupPolynomial`. -/
@[simp, grind =]
theorem isGroupPolynomial_iff {ψ : Y → G} :
    IsGroupPolynomial ψ ↔ ∃ n : ℕ, IsGroupPolynomialOfDegLe n ψ :=
  Iff.rfl

/-- A function `ψ : Y → G` between topological spaces is a continuous group polynomial if it is
continuous and satisfies `GroupPolynomial.IsGroupPolynomial`. -/
def IsContinuousGroupPolynomial [TopologicalSpace Y] [TopologicalSpace G] (ψ : Y → G) : Prop :=
  Continuous ψ ∧ IsGroupPolynomial ψ

/-- Explicit definition of `GroupPolynomial.IsContinuousGroupPolynomial`. -/
theorem isContinuousGroupPolynomial_def [TopologicalSpace Y] [TopologicalSpace G] (ψ : Y → G) :
    IsContinuousGroupPolynomial ψ = (Continuous ψ ∧ IsGroupPolynomial ψ) := rfl

/-- Characterization of `GroupPolynomial.IsContinuousGroupPolynomial`. -/
@[simp, grind =]
theorem isContinuousGroupPolynomial_iff [TopologicalSpace Y] [TopologicalSpace G] {ψ : Y → G} :
    IsContinuousGroupPolynomial ψ ↔ Continuous ψ ∧ IsGroupPolynomial ψ :=
  Iff.rfl

/-- Continuity projection for `GroupPolynomial.IsContinuousGroupPolynomial`. -/
theorem IsContinuousGroupPolynomial.continuous [TopologicalSpace Y] [TopologicalSpace G]
    {ψ : Y → G} (h : IsContinuousGroupPolynomial ψ) : Continuous ψ :=
  h.1

/-- Group-polynomial projection for `GroupPolynomial.IsContinuousGroupPolynomial`. -/
theorem IsContinuousGroupPolynomial.isGroupPolynomial [TopologicalSpace Y] [TopologicalSpace G]
    {ψ : Y → G} (h : IsContinuousGroupPolynomial ψ) : IsGroupPolynomial ψ :=
  h.2

/-- The degree of a group polynomial `ψ : Y → G`, defined via `sInf` as the minimal `n : ℕ`
satisfying `GroupPolynomial.IsGroupPolynomialOfDegLe` (with the convention `sInf ∅ = 0` when `ψ` is
not a group polynomial). -/
noncomputable def groupPolynomialDegree (ψ : Y → G) : ℕ :=
  sInf {n : ℕ | IsGroupPolynomialOfDegLe n ψ}

/-- Explicit `sInf` definition of `GroupPolynomial.groupPolynomialDegree`. -/
theorem groupPolynomialDegree_def (ψ : Y → G) :
    groupPolynomialDegree ψ = sInf {n : ℕ | IsGroupPolynomialOfDegLe n ψ} := rfl

/-- If `ψ : Y → G` does not satisfy `GroupPolynomial.IsGroupPolynomial`, then
`GroupPolynomial.groupPolynomialDegree` evaluates to `0` via `sInf ∅ = 0`. -/
theorem groupPolynomialDegree_of_not_isGroupPolynomial {ψ : Y → G}
    (h : ¬ IsGroupPolynomial ψ) : groupPolynomialDegree ψ = 0 := by
  have hempty : {n : ℕ | IsGroupPolynomialOfDegLe n ψ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
  rw [groupPolynomialDegree_def, hempty, Nat.sInf_empty]

/-- Specializing `GroupPolynomial.IsGroupPolynomialOfDegLe` to `List.replicate` of length `n + 1`
at step `h` shows that the `(n + 1)`-fold constant-step forward difference `Δ_[h]^[n + 1] ψ`
vanishes identically. -/
theorem IsGroupPolynomialOfDegLe.fwdDiff_iter_eq_zero {n : ℕ} {ψ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe n ψ) (h : Y) : Δ_[h]^[n + 1] ψ = 0 := by
  rw [← TauCeti.fwdDiffList_replicate]
  exact hψ (List.replicate (n + 1) h) (List.length_replicate ..)

/-- Pointwise constant-step specialization of `GroupPolynomial.IsGroupPolynomialOfDegLe`:
`Δ_[h]^[n + 1] ψ y = 0` for all `y, h : Y`. -/
theorem IsGroupPolynomialOfDegLe.fwdDiff_iter_apply_eq_zero {n : ℕ} {ψ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe n ψ) (y h : Y) : Δ_[h]^[n + 1] ψ y = 0 :=
  congr_fun (hψ.fwdDiff_iter_eq_zero h) y

/-- A map `ψ : Y → G` is a group polynomial of degree at most `0` if and only if `Δ_[h] ψ = 0` for
every increment `h : Y`. -/
theorem isGroupPolynomialOfDegLe_zero_iff {ψ : Y → G} :
    IsGroupPolynomialOfDegLe 0 ψ ↔ ∀ h : Y, Δ_[h] ψ = 0 := by
  constructor
  · intro hψ h
    rw [← TauCeti.fwdDiffList_singleton]
    exact hψ [h] rfl
  · intro hψ hs hlen
    obtain ⟨h, rfl⟩ := List.length_eq_one_iff.mp hlen
    rw [TauCeti.fwdDiffList_singleton]
    exact hψ h

/-- Inductive characterization of bounded-degree group polynomials: `ψ` has degree at most `n + 1`
if and only if `Δ_[h] ψ` has degree at most `n` for every increment `h : Y`. -/
theorem isGroupPolynomialOfDegLe_succ_iff {n : ℕ} {ψ : Y → G} :
    IsGroupPolynomialOfDegLe (n + 1) ψ ↔ ∀ h : Y, IsGroupPolynomialOfDegLe n (Δ_[h] ψ) := by
  constructor
  · intro hψ h hs hlen
    rw [← TauCeti.fwdDiff_fwdDiffList_comm, ← TauCeti.fwdDiffList_cons]
    exact hψ (h :: hs) (by simp [hlen])
  · intro hψ hs hlen
    cases hs with
    | nil => cases hlen
    | cons h tl =>
      rw [TauCeti.fwdDiffList_cons, TauCeti.fwdDiff_fwdDiffList_comm]
      exact hψ h tl (Nat.succ.inj hlen)

/-- If `ψ` is a group polynomial of degree at most `n`, then it is a group polynomial. -/
theorem IsGroupPolynomialOfDegLe.isGroupPolynomial {n : ℕ} {ψ : Y → G}
    (h : IsGroupPolynomialOfDegLe n ψ) : IsGroupPolynomial ψ :=
  ⟨n, h⟩

/-- Monotonicity of `GroupPolynomial.IsGroupPolynomialOfDegLe` in the degree bound. -/
theorem IsGroupPolynomialOfDegLe.mono {m n : ℕ} {ψ : Y → G} (hmn : m ≤ n)
    (h : IsGroupPolynomialOfDegLe m ψ) : IsGroupPolynomialOfDegLe n ψ := by
  intro hs hlen
  rw [← List.take_append_drop (n - m) hs, TauCeti.fwdDiffList_append]
  have hdrop : (hs.drop (n - m)).length = m + 1 := by
    rw [List.length_drop, hlen]
    omega
  rw [h (hs.drop (n - m)) hdrop, TauCeti.fwdDiffList_zero]

/-- Any `GroupPolynomial.IsGroupPolynomial` map satisfies
`GroupPolynomial.IsGroupPolynomialOfDegLe` at its `GroupPolynomial.groupPolynomialDegree`. -/
theorem IsGroupPolynomial.isGroupPolynomialOfDegLe_degree {ψ : Y → G} (h : IsGroupPolynomial ψ) :
    IsGroupPolynomialOfDegLe (groupPolynomialDegree ψ) ψ := by
  obtain ⟨n, hn⟩ := h
  exact Nat.sInf_mem (s := {k : ℕ | IsGroupPolynomialOfDegLe k ψ}) ⟨n, hn⟩

/-- If `ψ` has degree at most `n`, then `GroupPolynomial.groupPolynomialDegree` of `ψ` is at most
`n`. -/
theorem IsGroupPolynomialOfDegLe.groupPolynomialDegree_le {n : ℕ} {ψ : Y → G}
    (h : IsGroupPolynomialOfDegLe n ψ) : groupPolynomialDegree ψ ≤ n :=
  Nat.sInf_le (s := {k : ℕ | IsGroupPolynomialOfDegLe k ψ}) h

/-- For a group polynomial `ψ`, its `GroupPolynomial.groupPolynomialDegree` is at most `n` if and
only if `GroupPolynomial.IsGroupPolynomialOfDegLe` holds at `n`. -/
theorem IsGroupPolynomial.groupPolynomialDegree_le_iff {n : ℕ} {ψ : Y → G}
    (h : IsGroupPolynomial ψ) :
    groupPolynomialDegree ψ ≤ n ↔ IsGroupPolynomialOfDegLe n ψ :=
  ⟨fun hle ↦ h.isGroupPolynomialOfDegLe_degree.mono hle, fun hle ↦ hle.groupPolynomialDegree_le⟩

/-- The zero function is a group polynomial of degree at most `n` for every `n : ℕ`. -/
theorem isGroupPolynomialOfDegLe_zero (n : ℕ) : IsGroupPolynomialOfDegLe n (0 : Y → G) :=
  fun hs _ ↦ TauCeti.fwdDiffList_zero hs

/-- The zero function is a group polynomial. -/
theorem isGroupPolynomial_zero : IsGroupPolynomial (0 : Y → G) :=
  ⟨0, isGroupPolynomialOfDegLe_zero 0⟩

/-- The degree of the zero function is `0`. -/
@[simp, grind =]
theorem groupPolynomialDegree_zero : groupPolynomialDegree (0 : Y → G) = 0 :=
  Nat.eq_zero_of_le_zero (isGroupPolynomialOfDegLe_zero 0).groupPolynomialDegree_le

/-- Any constant function is a group polynomial of degree at most `n`. -/
theorem isGroupPolynomialOfDegLe_const (n : ℕ) (c : G) :
    IsGroupPolynomialOfDegLe n (fun _ : Y ↦ c) := by
  intro hs hlen
  apply TauCeti.fwdDiffList_const_of_ne_nil
  intro hnil
  rw [hnil] at hlen
  cases hlen

/-- Any constant function is a group polynomial. -/
theorem isGroupPolynomial_const (c : G) : IsGroupPolynomial (fun _ : Y ↦ c) :=
  ⟨0, isGroupPolynomialOfDegLe_const 0 c⟩

/-- The degree of a constant function is `0`. -/
@[simp]
theorem groupPolynomialDegree_const (c : G) : groupPolynomialDegree (fun _ : Y ↦ c) = 0 :=
  Nat.eq_zero_of_le_zero (isGroupPolynomialOfDegLe_const 0 c).groupPolynomialDegree_le

/-- Any additive homomorphism `f : Y → G` is a group polynomial of degree at most `1`. -/
theorem isGroupPolynomialOfDegLe_of_addMonoidHomClass {F : Type*} [FunLike F Y G]
    [AddMonoidHomClass F Y G] (f : F) :
    IsGroupPolynomialOfDegLe 1 (f : Y → G) := by
  rw [isGroupPolynomialOfDegLe_succ_iff]
  intro h
  have h1 : Δ_[h] (f : Y → G) = fun _ ↦ f h := by
    ext x
    simp [fwdDiff, map_add]
  rw [h1]
  exact isGroupPolynomialOfDegLe_const 0 (f h)

/-- Any additive homomorphism `f : Y → G` is a group polynomial. -/
theorem isGroupPolynomial_of_addMonoidHomClass {F : Type*} [FunLike F Y G]
    [AddMonoidHomClass F Y G] (f : F) :
    IsGroupPolynomial (f : Y → G) :=
  (isGroupPolynomialOfDegLe_of_addMonoidHomClass f).isGroupPolynomial

/-- Group polynomials of degree at most `n` are closed under addition. -/
theorem IsGroupPolynomialOfDegLe.add {n : ℕ} {ψ φ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe n ψ) (hφ : IsGroupPolynomialOfDegLe n φ) :
    IsGroupPolynomialOfDegLe n (ψ + φ) := by
  intro hs hlen
  rw [Pi.add_def, TauCeti.fwdDiffList_add, hψ hs hlen, hφ hs hlen]
  ext y
  simp

/-- Group polynomials are closed under addition. -/
theorem IsGroupPolynomial.add {ψ φ : Y → G}
    (hψ : IsGroupPolynomial ψ) (hφ : IsGroupPolynomial φ) :
    IsGroupPolynomial (ψ + φ) := by
  obtain ⟨m, hm⟩ := hψ
  obtain ⟨n, hn⟩ := hφ
  exact ⟨max m n, (hm.mono (le_max_left m n)).add (hn.mono (le_max_right m n))⟩

/-- Group polynomials of degree at most `n` are closed under negation. -/
theorem IsGroupPolynomialOfDegLe.neg {n : ℕ} {ψ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe n ψ) : IsGroupPolynomialOfDegLe n (-ψ) := by
  intro hs hlen
  rw [Pi.neg_def, TauCeti.fwdDiffList_neg, hψ hs hlen]
  ext y
  simp

/-- Group polynomials are closed under negation. -/
theorem IsGroupPolynomial.neg {ψ : Y → G} (hψ : IsGroupPolynomial ψ) :
    IsGroupPolynomial (-ψ) := by
  obtain ⟨n, hn⟩ := hψ
  exact ⟨n, hn.neg⟩

/-- Negation preserves `GroupPolynomial.groupPolynomialDegree` for any `ψ : Y → G`. -/
@[simp, grind =]
theorem groupPolynomialDegree_neg (ψ : Y → G) :
    groupPolynomialDegree (-ψ) = groupPolynomialDegree ψ := by
  have hset : {n : ℕ | IsGroupPolynomialOfDegLe n (-ψ)} =
      {n : ℕ | IsGroupPolynomialOfDegLe n ψ} := by
    ext n
    exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  simp only [groupPolynomialDegree_def, hset]

/-- The degree of the sum of two group polynomials is at most the maximum of their degrees. -/
theorem groupPolynomialDegree_add_le {ψ φ : Y → G}
    (hψ : IsGroupPolynomial ψ) (hφ : IsGroupPolynomial φ) :
    groupPolynomialDegree (ψ + φ) ≤ max (groupPolynomialDegree ψ) (groupPolynomialDegree φ) := by
  have h1 := hψ.isGroupPolynomialOfDegLe_degree.mono
    (le_max_left (groupPolynomialDegree ψ) (groupPolynomialDegree φ))
  have h2 := hφ.isGroupPolynomialOfDegLe_degree.mono
    (le_max_right (groupPolynomialDegree ψ) (groupPolynomialDegree φ))
  exact (h1.add h2).groupPolynomialDegree_le

/-- Group polynomials of degree at most `n` are closed under subtraction. -/
theorem IsGroupPolynomialOfDegLe.sub {n : ℕ} {ψ φ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe n ψ) (hφ : IsGroupPolynomialOfDegLe n φ) :
    IsGroupPolynomialOfDegLe n (ψ - φ) := by
  rw [sub_eq_add_neg]
  exact hψ.add hφ.neg

/-- Group polynomials are closed under subtraction. -/
theorem IsGroupPolynomial.sub {ψ φ : Y → G}
    (hψ : IsGroupPolynomial ψ) (hφ : IsGroupPolynomial φ) :
    IsGroupPolynomial (ψ - φ) := by
  rw [sub_eq_add_neg]
  exact hψ.add hφ.neg

/-- The degree of the difference of two group polynomials is at most the maximum of their
degrees. -/
theorem groupPolynomialDegree_sub_le {ψ φ : Y → G}
    (hψ : IsGroupPolynomial ψ) (hφ : IsGroupPolynomial φ) :
    groupPolynomialDegree (ψ - φ) ≤ max (groupPolynomialDegree ψ) (groupPolynomialDegree φ) := by
  rw [sub_eq_add_neg, ← groupPolynomialDegree_neg φ]
  exact groupPolynomialDegree_add_le hψ hφ.neg

/-- Group polynomials of degree at most `n` are closed under constant scalar multiplication. -/
theorem IsGroupPolynomialOfDegLe.smul {R : Type*} [Monoid R] [DistribMulAction R G]
    {n : ℕ} {ψ : Y → G} (r : R) (hψ : IsGroupPolynomialOfDegLe n ψ) :
    IsGroupPolynomialOfDegLe n (r • ψ) := by
  intro hs hlen
  rw [Pi.smul_def, TauCeti.fwdDiffList_const_smul, hψ hs hlen]
  ext y
  simp

/-- Group polynomials are closed under constant scalar multiplication. -/
theorem IsGroupPolynomial.smul {R : Type*} [Monoid R] [DistribMulAction R G]
    {ψ : Y → G} (r : R) (hψ : IsGroupPolynomial ψ) :
    IsGroupPolynomial (r • ψ) := by
  obtain ⟨n, hn⟩ := hψ
  exact ⟨n, hn.smul r⟩

/-- Constant scalar multiplication does not increase the degree of a group polynomial. -/
theorem groupPolynomialDegree_smul_le {R : Type*} [Monoid R] [DistribMulAction R G]
    (r : R) {ψ : Y → G} (hψ : IsGroupPolynomial ψ) :
    groupPolynomialDegree (r • ψ) ≤ groupPolynomialDegree ψ :=
  (hψ.isGroupPolynomialOfDegLe_degree.smul r).groupPolynomialDegree_le

/-- Group polynomials of degree at most `n` are closed under argument translation
`y ↦ y + a`. -/
theorem IsGroupPolynomialOfDegLe.shift {n : ℕ} {ψ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe n ψ) (a : Y) :
    IsGroupPolynomialOfDegLe n (fun y ↦ ψ (y + a)) := by
  intro hs hlen
  rw [TauCeti.fwdDiffList_shift, hψ hs hlen]
  rfl

/-- Group polynomials are closed under argument translation `y ↦ y + a`. -/
theorem IsGroupPolynomial.shift {ψ : Y → G} (hψ : IsGroupPolynomial ψ) (a : Y) :
    IsGroupPolynomial (fun y ↦ ψ (y + a)) := by
  obtain ⟨n, hn⟩ := hψ
  exact ⟨n, hn.shift a⟩

/-- On an additive commutative group `Y'`, argument translation `y ↦ y + a` preserves
`GroupPolynomial.groupPolynomialDegree`. -/
@[simp]
theorem groupPolynomialDegree_shift {Y' : Type*} [AddCommGroup Y'] (ψ : Y' → G) (a : Y') :
    groupPolynomialDegree (fun y ↦ ψ (y + a)) = groupPolynomialDegree ψ := by
  have hset : {n : ℕ | IsGroupPolynomialOfDegLe n (fun y ↦ ψ (y + a))} =
      {n : ℕ | IsGroupPolynomialOfDegLe n ψ} := by
    ext n
    refine ⟨fun h ↦ ?_, fun h ↦ h.shift a⟩
    simpa [add_neg_cancel_right] using h.shift (-a)
  simp only [groupPolynomialDegree_def, hset]

/-- Single-step forward differencing `Δ_[h]` lowers the degree bound of a group polynomial from `n`
to `n - 1` (with `0 - 1 = 0` at degree `0`, where `Δ_[h] ψ = 0`). -/
theorem IsGroupPolynomialOfDegLe.fwdDiff_pred {n : ℕ} {ψ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe n ψ) (h : Y) :
    IsGroupPolynomialOfDegLe (n - 1) (Δ_[h] ψ) := by
  cases n with
  | zero =>
    rw [Nat.zero_sub, isGroupPolynomialOfDegLe_zero_iff.mp hψ h]
    exact isGroupPolynomialOfDegLe_zero 0
  | succ n =>
    exact isGroupPolynomialOfDegLe_succ_iff.mp hψ h

/-- Group polynomials of degree at most `n` are closed under single-step forward differencing
`Δ_[h]`. -/
theorem IsGroupPolynomialOfDegLe.fwdDiff {n : ℕ} {ψ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe n ψ) (h : Y) :
    IsGroupPolynomialOfDegLe n (Δ_[h] ψ) :=
  (hψ.shift h).sub hψ

/-- Group polynomials are closed under single-step forward differencing `Δ_[h]`. -/
theorem IsGroupPolynomial.fwdDiff {ψ : Y → G} (hψ : IsGroupPolynomial ψ) (h : Y) :
    IsGroupPolynomial (Δ_[h] ψ) := by
  obtain ⟨n, hn⟩ := hψ
  exact ⟨n, hn.fwdDiff h⟩

/-- Single-step forward differencing `Δ_[h]` lowers `GroupPolynomial.groupPolynomialDegree` by at
least `1` (with saturating subtraction at `0`, where constant polynomials map to `0` of degree
`0`). -/
theorem groupPolynomialDegree_fwdDiff_le {ψ : Y → G} (hψ : IsGroupPolynomial ψ) (h : Y) :
    groupPolynomialDegree (Δ_[h] ψ) ≤ groupPolynomialDegree ψ - 1 :=
  (hψ.isGroupPolynomialOfDegLe_degree.fwdDiff_pred h).groupPolynomialDegree_le

/-- Precomposing a group polynomial of degree at most `n` with an additive homomorphism preserves
the degree bound `n`. -/
theorem IsGroupPolynomialOfDegLe.comp_addMonoidHom {F : Type*} [FunLike F Y₁ Y]
    [AddMonoidHomClass F Y₁ Y] {n : ℕ} {ψ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe n ψ) (a : F) :
    IsGroupPolynomialOfDegLe n (ψ ∘ a) := by
  intro hs hlen
  rw [TauCeti.fwdDiffList_comp_addMonoidHom, hψ (hs.map a) (by simp [hlen])]
  rfl

/-- Precomposing a group polynomial with an additive homomorphism yields a group polynomial. -/
theorem IsGroupPolynomial.comp_addMonoidHom {F : Type*} [FunLike F Y₁ Y]
    [AddMonoidHomClass F Y₁ Y] {ψ : Y → G}
    (hψ : IsGroupPolynomial ψ) (a : F) :
    IsGroupPolynomial (ψ ∘ a) := by
  obtain ⟨n, hn⟩ := hψ
  exact ⟨n, hn.comp_addMonoidHom a⟩

/-- Precomposing a group polynomial with an additive homomorphism does not increase its degree. -/
theorem groupPolynomialDegree_comp_addMonoidHom_le {F : Type*} [FunLike F Y₁ Y]
    [AddMonoidHomClass F Y₁ Y] {ψ : Y → G} (hψ : IsGroupPolynomial ψ) (a : F) :
    groupPolynomialDegree (ψ ∘ a) ≤ groupPolynomialDegree ψ :=
  (hψ.isGroupPolynomialOfDegLe_degree.comp_addMonoidHom a).groupPolynomialDegree_le

/-- The zero function is a continuous group polynomial. -/
theorem isContinuousGroupPolynomial_zero [TopologicalSpace Y] [TopologicalSpace G] :
    IsContinuousGroupPolynomial (0 : Y → G) :=
  ⟨continuous_const, isGroupPolynomial_zero⟩

/-- Any constant function is a continuous group polynomial. -/
theorem isContinuousGroupPolynomial_const [TopologicalSpace Y] [TopologicalSpace G] (c : G) :
    IsContinuousGroupPolynomial (fun _ : Y ↦ c) :=
  ⟨continuous_const, isGroupPolynomial_const c⟩

/-- Continuous group polynomials are closed under addition when addition on `G` is continuous. -/
theorem IsContinuousGroupPolynomial.add [TopologicalSpace Y] [TopologicalSpace G] [ContinuousAdd G]
    {ψ φ : Y → G} (hψ : IsContinuousGroupPolynomial ψ) (hφ : IsContinuousGroupPolynomial φ) :
    IsContinuousGroupPolynomial (ψ + φ) :=
  ⟨hψ.continuous.add hφ.continuous, hψ.isGroupPolynomial.add hφ.isGroupPolynomial⟩

/-- Continuous group polynomials are closed under negation when negation on `G` is continuous. -/
theorem IsContinuousGroupPolynomial.neg [TopologicalSpace Y] [TopologicalSpace G] [ContinuousNeg G]
    {ψ : Y → G} (hψ : IsContinuousGroupPolynomial ψ) :
    IsContinuousGroupPolynomial (-ψ) :=
  ⟨hψ.continuous.neg, hψ.isGroupPolynomial.neg⟩

/-- Continuous group polynomials are closed under subtraction when subtraction on `G` is
continuous. -/
theorem IsContinuousGroupPolynomial.sub [TopologicalSpace Y] [TopologicalSpace G] [ContinuousSub G]
    {ψ φ : Y → G} (hψ : IsContinuousGroupPolynomial ψ) (hφ : IsContinuousGroupPolynomial φ) :
    IsContinuousGroupPolynomial (ψ - φ) :=
  ⟨hψ.continuous.sub hφ.continuous, hψ.isGroupPolynomial.sub hφ.isGroupPolynomial⟩

/-- Continuous group polynomials are closed under continuous constant scalar multiplication. -/
theorem IsContinuousGroupPolynomial.smul {R : Type*} [Monoid R] [DistribMulAction R G]
    [TopologicalSpace Y] [TopologicalSpace G] [ContinuousConstSMul R G]
    {ψ : Y → G} (r : R) (hψ : IsContinuousGroupPolynomial ψ) :
    IsContinuousGroupPolynomial (r • ψ) :=
  ⟨hψ.continuous.const_smul r, hψ.isGroupPolynomial.smul r⟩

/-- Continuous group polynomials are closed under argument translation when addition on `Y` is
continuous. -/
theorem IsContinuousGroupPolynomial.shift [TopologicalSpace Y] [ContinuousAdd Y]
    [TopologicalSpace G] {ψ : Y → G} (hψ : IsContinuousGroupPolynomial ψ) (a : Y) :
    IsContinuousGroupPolynomial (fun y ↦ ψ (y + a)) :=
  ⟨hψ.continuous.comp (continuous_id.add_const a), hψ.isGroupPolynomial.shift a⟩

/-- Continuous group polynomials are closed under single-step forward differencing `Δ_[h]` when
addition on `Y` and subtraction on `G` are continuous. -/
theorem IsContinuousGroupPolynomial.fwdDiff [TopologicalSpace Y] [ContinuousAdd Y]
    [TopologicalSpace G] [ContinuousSub G] {ψ : Y → G}
    (hψ : IsContinuousGroupPolynomial ψ) (h : Y) :
    IsContinuousGroupPolynomial (Δ_[h] ψ) :=
  (hψ.shift h).sub hψ

/-- Precomposing a continuous group polynomial with a continuous additive homomorphism yields a
continuous group polynomial. -/
theorem IsContinuousGroupPolynomial.comp_addMonoidHom {F : Type*} [FunLike F Y₁ Y]
    [AddMonoidHomClass F Y₁ Y] [TopologicalSpace Y₁] [TopologicalSpace Y] [TopologicalSpace G]
    {ψ : Y → G} (hψ : IsContinuousGroupPolynomial ψ) {a : F} (ha : Continuous a) :
    IsContinuousGroupPolynomial (ψ ∘ a) :=
  ⟨hψ.continuous.comp ha, hψ.isGroupPolynomial.comp_addMonoidHom a⟩

end GroupPolynomial

end BoundedDegreeGroupPolynomials

section GroupPolynomialWitnesses

open Finset Function
open scoped fwdDiff

namespace GroupPolynomial

private lemma isGroupPolynomialOfDegLe_sq {R : Type*} [CommRing R] :
    IsGroupPolynomialOfDegLe 2 (fun x : R ↦ x ^ 2) := by
  rw [isGroupPolynomialOfDegLe_succ_iff]
  intro h₁
  rw [isGroupPolynomialOfDegLe_succ_iff]
  intro h₂
  rw [isGroupPolynomialOfDegLe_zero_iff]
  intro h₃
  ext x
  simp only [fwdDiff_apply, Pi.zero_apply]
  ring

/-- The quadratic function `n ↦ n ^ 2` on `ℤ` is a group polynomial of degree at most `2`. -/
theorem isGroupPolynomialOfDegLe_sq_int :
    IsGroupPolynomialOfDegLe 2 (fun n : ℤ ↦ n ^ 2) :=
  isGroupPolynomialOfDegLe_sq

private lemma not_isGroupPolynomialOfDegLe_one_sq {R : Type*} [CommRing R] [CharZero R] :
    ¬ IsGroupPolynomialOfDegLe 1 (fun x : R ↦ x ^ 2) := by
  intro h
  have hval := h.fwdDiff_iter_apply_eq_zero 0 1
  simp only [iterate_succ_apply', iterate_zero_apply, fwdDiff_apply] at hval
  norm_num at hval

/-- The quadratic function `n ↦ n ^ 2` on `ℤ` does not have degree at most `1`. -/
theorem not_isGroupPolynomialOfDegLe_one_sq_int :
    ¬ IsGroupPolynomialOfDegLe 1 (fun n : ℤ ↦ n ^ 2) :=
  not_isGroupPolynomialOfDegLe_one_sq

/-- The quadratic function `n ↦ n ^ 2` on `ℤ` is a group polynomial. -/
theorem isGroupPolynomial_sq_int :
    IsGroupPolynomial (fun n : ℤ ↦ n ^ 2) :=
  isGroupPolynomialOfDegLe_sq_int.isGroupPolynomial

private lemma groupPolynomialDegree_sq {R : Type*} [CommRing R] [CharZero R] :
    groupPolynomialDegree (fun x : R ↦ x ^ 2) = 2 := by
  apply le_antisymm isGroupPolynomialOfDegLe_sq.groupPolynomialDegree_le
  by_contra hlt
  have hle : groupPolynomialDegree (fun x : R ↦ x ^ 2) ≤ 1 := by omega
  exact not_isGroupPolynomialOfDegLe_one_sq
    (isGroupPolynomialOfDegLe_sq.isGroupPolynomial.groupPolynomialDegree_le_iff.mp hle)

/-- The quadratic function `n ↦ n ^ 2` on `ℤ` has exact `GroupPolynomial.groupPolynomialDegree`
equal to `2`. -/
@[simp]
theorem groupPolynomialDegree_sq_int :
    groupPolynomialDegree (fun n : ℤ ↦ n ^ 2) = 2 :=
  groupPolynomialDegree_sq

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` is a group polynomial of degree at most `2`. -/
theorem isGroupPolynomialOfDegLe_sq_real :
    IsGroupPolynomialOfDegLe 2 (fun x : ℝ ↦ x ^ 2) :=
  isGroupPolynomialOfDegLe_sq

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` does not have degree at most `1`. -/
theorem not_isGroupPolynomialOfDegLe_one_sq_real :
    ¬ IsGroupPolynomialOfDegLe 1 (fun x : ℝ ↦ x ^ 2) :=
  not_isGroupPolynomialOfDegLe_one_sq

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` is a group polynomial. -/
theorem isGroupPolynomial_sq_real :
    IsGroupPolynomial (fun x : ℝ ↦ x ^ 2) :=
  isGroupPolynomialOfDegLe_sq_real.isGroupPolynomial

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` has exact `GroupPolynomial.groupPolynomialDegree`
equal to `2`. -/
@[simp]
theorem groupPolynomialDegree_sq_real :
    groupPolynomialDegree (fun x : ℝ ↦ x ^ 2) = 2 :=
  groupPolynomialDegree_sq

/-- On `ℝ` with its standard Euclidean topology, the quadratic function `x ↦ x ^ 2` is a
continuous group polynomial. -/
theorem isContinuousGroupPolynomial_sq_real :
    IsContinuousGroupPolynomial (fun x : ℝ ↦ x ^ 2) :=
  ⟨continuous_pow 2, isGroupPolynomial_sq_real⟩

private lemma fwdDiff_iter_indicator_singleton_zero {R : Type*} [CommRing R] [CharZero R] (k : ℕ) :
    Δ_[(1 : R)]^[k] (Set.indicator ({0} : Set R) (1 : R → R)) 0 = (-1 : R) ^ k := by
  rw [fwdDiff_iter_eq_sum_shift, sum_eq_single 0]
  · simp
  · intro b _ hb0
    have hne : (b : R) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    rw [zero_add, nsmul_one, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne),
      smul_zero]
  · intro h0
    exact absurd (mem_range.mpr (Nat.zero_lt_succ k)) h0

private lemma not_isGroupPolynomial_indicator_singleton_zero {R : Type*} [CommRing R] [CharZero R] :
    ¬ IsGroupPolynomial (Set.indicator ({0} : Set R) (1 : R → R)) := by
  rintro ⟨n, hn⟩
  have hval := hn.fwdDiff_iter_apply_eq_zero 0 1
  rw [fwdDiff_iter_indicator_singleton_zero (n + 1)] at hval
  have hu : IsUnit ((-1 : R) ^ (n + 1)) := isUnit_one.neg.pow (n + 1)
  exact hu.ne_zero hval

/-- At `y = 0` and increment `h = 1`, the `k`-th forward difference of the singleton
`Set.indicator` `𝟏_{0} : ℤ → ℤ` equals `(-1) ^ k`. -/
theorem fwdDiff_iter_indicator_singleton_zero_int (k : ℕ) :
    Δ_[(1 : ℤ)]^[k] (Set.indicator ({0} : Set ℤ) (1 : ℤ → ℤ)) 0 = (-1 : ℤ) ^ k :=
  fwdDiff_iter_indicator_singleton_zero k

/-- The singleton `Set.indicator` `𝟏_{0} : ℤ → ℤ` is not a group polynomial. -/
theorem not_isGroupPolynomial_indicator_singleton_zero_int :
    ¬ IsGroupPolynomial (Set.indicator ({0} : Set ℤ) (1 : ℤ → ℤ)) :=
  not_isGroupPolynomial_indicator_singleton_zero

/-- On `ℝ` with its standard Euclidean topology, the singleton `Set.indicator` `𝟏_{0} : ℝ → ℝ` is
not continuous. -/
theorem not_continuous_indicator_singleton_zero_real :
    ¬ Continuous (Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ))) (1 / 2 : ℝ) (by norm_num)
  have hx_ne : δ / 2 ≠ 0 := by positivity
  have hx_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hlt := hball hx_dist
  rw [Set.indicator_of_notMem (by simpa using hx_ne), Set.indicator_of_mem (Set.mem_singleton 0),
    Pi.one_apply, Real.dist_eq, zero_sub, abs_neg, abs_one] at hlt
  linarith

/-- At `y = 0` and increment `h = 1`, the `k`-th forward difference of the singleton
`Set.indicator` `𝟏_{0} : ℝ → ℝ` equals `(-1) ^ k`. -/
theorem fwdDiff_iter_indicator_singleton_zero_real (k : ℕ) :
    Δ_[(1 : ℝ)]^[k] (Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) 0 = (-1 : ℝ) ^ k :=
  fwdDiff_iter_indicator_singleton_zero k

/-- The singleton `Set.indicator` `𝟏_{0} : ℝ → ℝ` is not a group polynomial on `ℝ`. -/
theorem not_isGroupPolynomial_indicator_singleton_zero_real :
    ¬ IsGroupPolynomial (Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) :=
  not_isGroupPolynomial_indicator_singleton_zero

/-- On `ℝ` with its standard Euclidean topology, the singleton `Set.indicator` `𝟏_{0} : ℝ → ℝ` is
not a continuous group polynomial. -/
theorem not_isContinuousGroupPolynomial_indicator_singleton_zero_real :
    ¬ IsContinuousGroupPolynomial (Set.indicator ({0} : Set ℝ) (1 : ℝ → ℝ)) :=
  fun h ↦ not_continuous_indicator_singleton_zero_real h.continuous

end GroupPolynomial

end GroupPolynomialWitnesses
