module

public import PaperLib.Geometry.Incidence.LaguerrePlane.ElationDerivedAffine
public import Mathlib.Combinatorics.SetFamily.Intersecting

/-!
# Circle Geometries (Benz Planes), Isomorphisms, and Concrete Models

This module formalizes circle geometries (Benz planes) with $\rho \in \{0, 1, 2\}$ parallel
relations on a point carrier $P$ and circle carrier $C$, specializing to Möbius ($\rho = 0$),
Laguerre ($\rho = 1$), and Minkowski ($\rho = 2$) planes, together with circle extensionality,
intrinsic parallelism, carrier equivalences and automorphism groups, the bidirectional equivalence
between $\rho = 1$ circle geometries and `LaguerrePlane`, and concrete order-$2$ models.

## Main declarations

* `CircleGeometry`, `CircleGeometry.Rel`, `CircleGeometry.parallelClassOf`,
  `CircleGeometry.ParallelClass`, `CircleGeometry.Parallel`, `CircleGeometry.TangentAt`,
  `CircleGeometry.IsIntersectingFamily`, `CircleGeometry.IsCircleGeometry`,
  `CircleGeometry.IsMobiusPlane`, `CircleGeometry.IsLaguerrePlane`,
  `CircleGeometry.IsMinkowskiPlane`, `CircleGeometry.circleOfThree`, `CircleGeometry.tangentCircle`,
  `CircleGeometry.circleClassInter`, `CircleGeometry.circleEquivParallelClass`,
  `CircleGeometry.classInter`, `CircleGeometry.IsCircleGeometry.circleSet_injective`,
  `CircleGeometry.IsCircleGeometry.parallel_iff_eq_or_forall_not_mem_circleSet`.
* `CircleGeometry.Iso`, `CircleGeometry.IsIso`, `CircleGeometry.Aut`, `CircleGeometry.autSubgroup`,
  `CircleGeometry.toLaguerrePlane`, `LaguerrePlane.toCircleGeometry`,
  `CircleGeometry.mobiusOrderTwo`, `CircleGeometry.laguerreOrderTwo`,
  `CircleGeometry.minkowskiOrderTwo`.
-/

@[expose] public section

section CircleGeometryAxioms
/-- Incidence structure for a circle geometry (Benz plane) with $\rho$ parallel relations. -/
@[ext] structure CircleGeometry (ρ : ℕ) (P C : Type*) where
  /-- The set of points incident with a given circle (block). -/
  circleSet : C → Set P
  /-- The $\rho$ indexed binary parallel relations on points, given as subsets of $P \times P$. -/
  parallelRel : Fin ρ → Set (P × P)
namespace CircleGeometry
variable {ρ : ℕ} {P C : Type*} (CG : CircleGeometry ρ P C)
/-- Points $p, q \in P$ stand in the $i$-th parallel relation when $(p, q) \in \mathrm{rel}_i$. -/
def Rel (i : Fin ρ) (p q : P) : Prop := (p, q) ∈ CG.parallelRel i

lemma rel_def (i : Fin ρ) (p q : P) : CG.Rel i p q = ((p, q) ∈ CG.parallelRel i) := rfl

@[simp, grind =] lemma rel_iff {i : Fin ρ} {p q : P} :
    CG.Rel i p q ↔ (p, q) ∈ CG.parallelRel i := Iff.rfl

/-- The $i$-th parallel class of $p \in P$, consisting of all $q$ with `CG.Rel i p q`. -/
def parallelClassOf (i : Fin ρ) (p : P) : Set P := { q : P | CG.Rel i p q }

lemma parallelClassOf_def (i : Fin ρ) (p : P) :
    CG.parallelClassOf i p = { q : P | CG.Rel i p q } := rfl

@[simp, grind =] lemma mem_parallelClassOf_iff {i : Fin ρ} {p q : P} :
    q ∈ CG.parallelClassOf i p ↔ CG.Rel i p q := Iff.rfl

/-- Carrier of $i$-th parallel classes of $\mathcal{G}$ of the form `parallelClassOf`. -/
abbrev ParallelClass (i : Fin ρ) : Type _ := { s : Set P // ∃ p : P, s = CG.parallelClassOf i p }

/-- The $i$-th parallel class determined by a point $p \in P$. -/
def mkParallelClass (i : Fin ρ) (p : P) : CG.ParallelClass i := ⟨CG.parallelClassOf i p, p, rfl⟩

lemma mkParallelClass_def (i : Fin ρ) (p : P) :
    CG.mkParallelClass i p = ⟨CG.parallelClassOf i p, p, rfl⟩ := rfl

@[simp, grind =] lemma coe_mkParallelClass (i : Fin ρ) (p : P) :
    (CG.mkParallelClass i p).1 = CG.parallelClassOf i p := rfl

/-- Points $p, q \in P$ are parallel if $p = q$ or `CG.Rel i p q` for some $i < \rho$. -/
def Parallel (p q : P) : Prop := p = q ∨ ∃ i : Fin ρ, CG.Rel i p q

lemma parallel_def (p q : P) : CG.Parallel p q = (p = q ∨ ∃ i : Fin ρ, CG.Rel i p q) := rfl

/-- Two points are parallel iff they coincide or stand in some parallel relation `CG.Rel i`. -/
@[grind =] lemma parallel_iff {p q : P} :
    CG.Parallel p q ↔ p = q ∨ ∃ i : Fin ρ, CG.Rel i p q := Iff.rfl

/-- Every point in a circle geometry incidence structure is parallel to itself. -/
lemma parallel_self (p : P) : CG.Parallel p p := Or.inl rfl

/-- Two points are non-parallel iff they are distinct and fail every parallel relation. -/
lemma not_parallel_iff {p q : P} : ¬ CG.Parallel p q ↔ p ≠ q ∧ ∀ i, ¬ CG.Rel i p q := by
  simp [Parallel, not_or]

/-- In a $\rho = 0$ circle geometry, parallelism reduces to equality. -/
lemma parallel_zero_iff (CG₀ : CircleGeometry 0 P C) {p q : P} : CG₀.Parallel p q ↔ p = q :=
  by simp [Parallel]

/-- Circles $c_1, c_2 \in C$ are tangent at $p \in P$ if both contain $p$ and meet solely at $p$. -/
def TangentAt (c₁ c₂ : C) (p : P) : Prop :=
  p ∈ CG.circleSet c₁ ∧ p ∈ CG.circleSet c₂ ∧ CG.circleSet c₁ ∩ CG.circleSet c₂ = {p}

lemma tangentAt_def (c₁ c₂ : C) (p : P) : CG.TangentAt c₁ c₂ p =
    (p ∈ CG.circleSet c₁ ∧ p ∈ CG.circleSet c₂ ∧ CG.circleSet c₁ ∩ CG.circleSet c₂ = {p}) := rfl

/-- Characterization of `CircleGeometry.TangentAt` by point incidence and singleton
intersection. -/
@[grind =] lemma tangentAt_iff {c₁ c₂ : C} {p : P} : CG.TangentAt c₁ c₂ p ↔
    p ∈ CG.circleSet c₁ ∧ p ∈ CG.circleSet c₂ ∧ CG.circleSet c₁ ∩ CG.circleSet c₂ = {p} := Iff.rfl

/-- A set of circles $F \subseteq C$ is an intersecting family if every pair shares a point. -/
def IsIntersectingFamily (F : Set C) : Prop :=
  ∀ ⦃c₁ : C⦄, c₁ ∈ F → ∀ ⦃c₂ : C⦄, c₂ ∈ F → (CG.circleSet c₁ ∩ CG.circleSet c₂).Nonempty

lemma isIntersectingFamily_def (F : Set C) : CG.IsIntersectingFamily F =
    (∀ ⦃c₁ : C⦄, c₁ ∈ F → ∀ ⦃c₂ : C⦄, c₂ ∈ F → (CG.circleSet c₁ ∩ CG.circleSet c₂).Nonempty) := rfl

/-- Characterization of `CircleGeometry.IsIntersectingFamily` by pairwise nonempty circle
intersections. -/
@[grind =] lemma isIntersectingFamily_iff {F : Set C} : CG.IsIntersectingFamily F ↔
    ∀ ⦃c₁ : C⦄, c₁ ∈ F → ∀ ⦃c₂ : C⦄, c₂ ∈ F → (CG.circleSet c₁ ∩ CG.circleSet c₂).Nonempty :=
  Iff.rfl

/-- `IsIntersectingFamily` holds iff the image under `circleSet` satisfies `Set.Intersecting`. -/
theorem isIntersectingFamily_iff_intersecting_image {F : Set C} :
    CG.IsIntersectingFamily F ↔ (CG.circleSet '' F).Intersecting := by
  simp [IsIntersectingFamily, Set.Intersecting, Set.not_disjoint_iff_nonempty_inter]

/-- Unified circle geometry (Benz plane) axioms for $\rho \le 2$ equivalence relations on $P$. -/
def IsCircleGeometry : Prop :=
  ρ ≤ 2 ∧ (∀ i : Fin ρ, Equivalence (CG.Rel i)) ∧
  (∀ ⦃p₁ p₂ p₃ : P⦄, ¬ CG.Parallel p₁ p₂ → ¬ CG.Parallel p₁ p₃ → ¬ CG.Parallel p₂ p₃ →
    ∃! c : C, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c) ∧
  (∀ ⦃c : C⦄ ⦃p q : P⦄, p ∈ CG.circleSet c → ¬ CG.Parallel p q → q ∉ CG.circleSet c →
    ∃! c' : C, p ∈ CG.circleSet c' ∧ q ∈ CG.circleSet c' ∧
      CG.circleSet c' ∩ CG.circleSet c = {p}) ∧
  (∀ (c : C) (i : Fin ρ) (s : CG.ParallelClass i), ∃! p : P, p ∈ CG.circleSet c ∧ p ∈ s.1) ∧
  (∀ ⦃i j : Fin ρ⦄, i ≠ j → ∀ (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j),
    ∃! p : P, p ∈ s₁.1 ∧ p ∈ s₂.1) ∧
  (∀ c : C, ∃ p₁ p₂ p₃ : P, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c ∧
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
  ∃ c : C, ∃ q : P, q ∉ CG.circleSet c

lemma isCircleGeometry_def : CG.IsCircleGeometry = (ρ ≤ 2 ∧ (∀ i, Equivalence (CG.Rel i)) ∧
    (∀ ⦃p₁ p₂ p₃⦄, ¬ CG.Parallel p₁ p₂ → ¬ CG.Parallel p₁ p₃ → ¬ CG.Parallel p₂ p₃ →
      ∃! c, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c) ∧
    (∀ ⦃c p q⦄, p ∈ CG.circleSet c → ¬ CG.Parallel p q → q ∉ CG.circleSet c →
      ∃! c', p ∈ CG.circleSet c' ∧ q ∈ CG.circleSet c' ∧ CG.circleSet c' ∩ CG.circleSet c = {p}) ∧
    (∀ c i (s : CG.ParallelClass i), ∃! p, p ∈ CG.circleSet c ∧ p ∈ s.1) ∧
    (∀ ⦃i j⦄, i ≠ j → ∀ (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j),
      ∃! p, p ∈ s₁.1 ∧ p ∈ s₂.1) ∧
    (∀ c, ∃ p₁ p₂ p₃, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧ ∃ c q, q ∉ CG.circleSet c) := rfl

/-- Characterization of `CircleGeometry.IsCircleGeometry` by its unified Benz plane axioms. -/
@[grind =] lemma isCircleGeometry_iff : CG.IsCircleGeometry ↔
    ρ ≤ 2 ∧ (∀ i, Equivalence (CG.Rel i)) ∧
    (∀ ⦃p₁ p₂ p₃⦄, ¬ CG.Parallel p₁ p₂ → ¬ CG.Parallel p₁ p₃ → ¬ CG.Parallel p₂ p₃ →
      ∃! c, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c) ∧
    (∀ ⦃c p q⦄, p ∈ CG.circleSet c → ¬ CG.Parallel p q → q ∉ CG.circleSet c →
      ∃! c', p ∈ CG.circleSet c' ∧ q ∈ CG.circleSet c' ∧ CG.circleSet c' ∩ CG.circleSet c = {p}) ∧
    (∀ c i (s : CG.ParallelClass i), ∃! p, p ∈ CG.circleSet c ∧ p ∈ s.1) ∧
    (∀ ⦃i j⦄, i ≠ j → ∀ (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j),
      ∃! p, p ∈ s₁.1 ∧ p ∈ s₂.1) ∧
    (∀ c, ∃ p₁ p₂ p₃, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧ ∃ c q, q ∉ CG.circleSet c := Iff.rfl

/-- A circle geometry is a Möbius (inversive) plane if $\rho = 0$. -/
def IsMobiusPlane : Prop := CG.IsCircleGeometry ∧ ρ = 0

lemma isMobiusPlane_def : CG.IsMobiusPlane = (CG.IsCircleGeometry ∧ ρ = 0) := rfl

/-- Characterization of `CircleGeometry.IsMobiusPlane` as a circle geometry with $\rho = 0$. -/
@[grind =] lemma isMobiusPlane_iff : CG.IsMobiusPlane ↔ CG.IsCircleGeometry ∧ ρ = 0 := Iff.rfl

/-- A circle geometry is a Laguerre plane if $\rho = 1$. -/
def IsLaguerrePlane : Prop := CG.IsCircleGeometry ∧ ρ = 1

lemma isLaguerrePlane_def : CG.IsLaguerrePlane = (CG.IsCircleGeometry ∧ ρ = 1) := rfl

/-- Characterization of `CircleGeometry.IsLaguerrePlane` as a circle geometry with $\rho = 1$. -/
@[grind =] lemma isLaguerrePlane_iff :
    CG.IsLaguerrePlane ↔ CG.IsCircleGeometry ∧ ρ = 1 := Iff.rfl

/-- A circle geometry is a Minkowski plane if $\rho = 2$. -/
def IsMinkowskiPlane : Prop := CG.IsCircleGeometry ∧ ρ = 2

lemma isMinkowskiPlane_def : CG.IsMinkowskiPlane = (CG.IsCircleGeometry ∧ ρ = 2) := rfl

/-- Characterization of `CircleGeometry.IsMinkowskiPlane` as a circle geometry with $\rho = 2$. -/
@[grind =] lemma isMinkowskiPlane_iff :
    CG.IsMinkowskiPlane ↔ CG.IsCircleGeometry ∧ ρ = 2 := Iff.rfl
end CircleGeometry
end CircleGeometryAxioms

section CircleGeometryStructural
namespace CircleGeometry
variable {ρ : ℕ} {P C : Type*} {CG : CircleGeometry ρ P C}
/-- Every circle geometry has at most two parallel relations ($\rho \le 2$). -/
lemma IsCircleGeometry.rho_le_two (hCG : CG.IsCircleGeometry) : ρ ≤ 2 := hCG.1

/-- Each parallel relation `CG.Rel i` in a circle geometry is an equivalence relation. -/
lemma IsCircleGeometry.equivalence_rel (hCG : CG.IsCircleGeometry) (i : Fin ρ) :
    Equivalence (CG.Rel i) := hCG.2.1 i

/-- Reflexivity of the $i$-th parallel relation in a circle geometry. -/
lemma IsCircleGeometry.rel_refl (hCG : CG.IsCircleGeometry) (i : Fin ρ) (p : P) :
    CG.Rel i p p := (hCG.equivalence_rel i).refl p

/-- Symmetry of the $i$-th parallel relation in a circle geometry. -/
lemma IsCircleGeometry.rel_symm (hCG : CG.IsCircleGeometry) {i : Fin ρ} {p q : P}
    (h : CG.Rel i p q) : CG.Rel i q p := (hCG.equivalence_rel i).symm h

/-- Transitivity of the $i$-th parallel relation in a circle geometry. -/
lemma IsCircleGeometry.rel_trans (hCG : CG.IsCircleGeometry) {i : Fin ρ} {p q r : P}
    (hpq : CG.Rel i p q) (hqr : CG.Rel i q r) : CG.Rel i p r :=
  (hCG.equivalence_rel i).trans hpq hqr

/-- Symmetry of `CircleGeometry.Parallel` in a circle geometry. -/
lemma IsCircleGeometry.parallel_symm (hCG : CG.IsCircleGeometry) {p q : P} (h : CG.Parallel p q) :
    CG.Parallel q p := h.elim (fun e ↦ Or.inl e.symm) fun ⟨i, hi⟩ ↦ Or.inr ⟨i, hCG.rel_symm hi⟩

/-- Commutativity of `CircleGeometry.Parallel` in a circle geometry. -/
lemma IsCircleGeometry.parallel_comm (hCG : CG.IsCircleGeometry) {p q : P} :
    CG.Parallel p q ↔ CG.Parallel q p := ⟨hCG.parallel_symm, hCG.parallel_symm⟩

/-- When $\rho \ge 1$, two points in a circle geometry are parallel iff they stand in some
parallel relation `CG.Rel i`. -/
lemma IsCircleGeometry.parallel_iff_exists_rel (hCG : CG.IsCircleGeometry) (hρ : 1 ≤ ρ) {p q : P} :
    CG.Parallel p q ↔ ∃ i : Fin ρ, CG.Rel i p q :=
  ⟨fun | Or.inl rfl => ⟨⟨0, hρ⟩, hCG.rel_refl ⟨0, hρ⟩ p⟩ | Or.inr h => h, Or.inr⟩

/-- Every point belongs to its own $i$-th parallel class. -/
lemma IsCircleGeometry.mem_parallelClassOf_self (hCG : CG.IsCircleGeometry) (i : Fin ρ) (p : P) :
    p ∈ CG.parallelClassOf i p := hCG.rel_refl i p

/-- Two points have the same $i$-th parallel class iff they are $i$-parallel. -/
lemma IsCircleGeometry.parallelClassOf_eq_iff (hCG : CG.IsCircleGeometry) {i : Fin ρ} {p q : P} :
    CG.parallelClassOf i p = CG.parallelClassOf i q ↔ CG.Rel i p q :=
  ⟨fun h ↦ by have hq := hCG.mem_parallelClassOf_self i q; rwa [← h, mem_parallelClassOf_iff] at hq,
   fun h ↦ Set.ext fun _ ↦
     ⟨fun hpr ↦ hCG.rel_trans (hCG.rel_symm h) hpr, fun hqr ↦ hCG.rel_trans h hqr⟩⟩

/-- `CircleGeometry.mkParallelClass i` identifies two points iff they are $i$-parallel. -/
lemma IsCircleGeometry.mkParallelClass_eq_iff (hCG : CG.IsCircleGeometry) {i : Fin ρ} {p q : P} :
    CG.mkParallelClass i p = CG.mkParallelClass i q ↔ CG.Rel i p q :=
  Subtype.ext_iff.trans hCG.parallelClassOf_eq_iff

/-- An $i$-th parallel class containing a point $p$ equals `CG.mkParallelClass i p`. -/
lemma IsCircleGeometry.eq_mkParallelClass_of_mem (hCG : CG.IsCircleGeometry) {i : Fin ρ}
    {s : CG.ParallelClass i} {p : P} (hp : p ∈ s.1) : s = CG.mkParallelClass i p := by
  obtain ⟨q, hq⟩ := s.2
  exact (Subtype.ext hq).trans (hCG.mkParallelClass_eq_iff.mpr (by rwa [hq] at hp))

/-- Every $i$-th parallel class is closed under the $i$-th parallel relation. -/
lemma IsCircleGeometry.mem_parallelClass_of_rel (hCG : CG.IsCircleGeometry) {i : Fin ρ}
    {s : CG.ParallelClass i} {p q : P} (hp : p ∈ s.1) (hpq : CG.Rel i p q) : q ∈ s.1 := by
  rwa [hCG.eq_mkParallelClass_of_mem hp, coe_mkParallelClass, mem_parallelClassOf_iff]

/-- Every point lies in a unique $i$-th parallel class. -/
lemma IsCircleGeometry.existsUnique_parallelClass (hCG : CG.IsCircleGeometry) (i : Fin ρ) (p : P) :
    ∃! s : CG.ParallelClass i, p ∈ s.1 :=
  ⟨CG.mkParallelClass i p, hCG.mem_parallelClassOf_self i p, fun _ ↦ hCG.eq_mkParallelClass_of_mem⟩

/-- Distinct $i$-th parallel classes in a circle geometry are disjoint. -/
lemma IsCircleGeometry.parallelClass_disjoint_of_ne (hCG : CG.IsCircleGeometry) {i : Fin ρ}
    {s₁ s₂ : CG.ParallelClass i} (hne : s₁ ≠ s₂) : s₁.1 ∩ s₂.1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hp₁, hp₂⟩ ↦
    hne ((hCG.eq_mkParallelClass_of_mem hp₁).trans (hCG.eq_mkParallelClass_of_mem hp₂).symm)

/-- Three pairwise non-parallel points in a circle geometry lie on a unique circle. -/
lemma IsCircleGeometry.existsUnique_circle (hCG : CG.IsCircleGeometry) {p₁ p₂ p₃ : P}
    (h₁₂ : ¬ CG.Parallel p₁ p₂) (h₁₃ : ¬ CG.Parallel p₁ p₃) (h₂₃ : ¬ CG.Parallel p₂ p₃) :
    ∃! c : C, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c :=
  hCG.2.2.1 h₁₂ h₁₃ h₂₃

/-- Given $p \in c$ and non-parallel $q \notin c$, there is a unique circle through $p$ and $q$
meeting $c$ solely at $p$. -/
lemma IsCircleGeometry.existsUnique_tangentCircle (hCG : CG.IsCircleGeometry) {c : C} {p q : P}
    (hpc : p ∈ CG.circleSet c) (hpq : ¬ CG.Parallel p q) (hqc : q ∉ CG.circleSet c) :
    ∃! c' : C, p ∈ CG.circleSet c' ∧ q ∈ CG.circleSet c' ∧
      CG.circleSet c' ∩ CG.circleSet c = {p} := hCG.2.2.2.1 hpc hpq hqc

/-- Every circle meets every $i$-th parallel class in a unique point. -/
lemma IsCircleGeometry.existsUnique_circleClassInter (hCG : CG.IsCircleGeometry) (c : C)
    (i : Fin ρ) (s : CG.ParallelClass i) : ∃! p : P, p ∈ CG.circleSet c ∧ p ∈ s.1 :=
  hCG.2.2.2.2.1 c i s

/-- Any two parallel classes of distinct types $i \neq j$ meet in a unique point. -/
lemma IsCircleGeometry.existsUnique_classInter (hCG : CG.IsCircleGeometry) {i j : Fin ρ}
    (hij : i ≠ j) (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j) :
    ∃! p : P, p ∈ s₁.1 ∧ p ∈ s₂.1 := hCG.2.2.2.2.2.1 hij s₁ s₂

/-- Every circle in a circle geometry contains at least three pairwise distinct points. -/
lemma IsCircleGeometry.exists_three_mem_circleSet (hCG : CG.IsCircleGeometry) (c : C) :
    ∃ p₁ p₂ p₃ : P, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := hCG.2.2.2.2.2.2.1 c

/-- Every circle geometry has a circle and a point outside that circle. -/
lemma IsCircleGeometry.exists_notMem_circleSet (hCG : CG.IsCircleGeometry) :
    ∃ c : C, ∃ q : P, q ∉ CG.circleSet c := hCG.2.2.2.2.2.2.2

/-- Every circle geometry has at least one circle. -/
lemma IsCircleGeometry.nonempty_circle (hCG : CG.IsCircleGeometry) : Nonempty C :=
  ⟨hCG.exists_notMem_circleSet.choose⟩

/-- The point carrier of any circle geometry is nontrivial. -/
theorem IsCircleGeometry.nontrivial_point (hCG : CG.IsCircleGeometry) : Nontrivial P :=
  let ⟨c⟩ := hCG.nonempty_circle; let ⟨p₁, p₂, _, _, _, _, h, _, _⟩ :=
    hCG.exists_three_mem_circleSet c; ⟨⟨p₁, p₂, h⟩⟩
variable (CG)

section CircleOfThree
variable (hCG : CG.IsCircleGeometry) {p₁ p₂ p₃ : P}
  (h₁₂ : ¬ CG.Parallel p₁ p₂) (h₁₃ : ¬ CG.Parallel p₁ p₃) (h₂₃ : ¬ CG.Parallel p₂ p₃)
/-- The unique circle passing through three pairwise non-parallel points in a circle geometry. -/
noncomputable def circleOfThree : C := (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose

lemma circleOfThree_def :
    CG.circleOfThree hCG h₁₂ h₁₃ h₂₃ = (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose := rfl

@[simp] lemma first_mem_circleOfThree : p₁ ∈ CG.circleSet (CG.circleOfThree hCG h₁₂ h₁₃ h₂₃) :=
  (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose_spec.1.1

@[simp] lemma second_mem_circleOfThree : p₂ ∈ CG.circleSet (CG.circleOfThree hCG h₁₂ h₁₃ h₂₃) :=
  (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose_spec.1.2.1

@[simp] lemma third_mem_circleOfThree : p₃ ∈ CG.circleSet (CG.circleOfThree hCG h₁₂ h₁₃ h₂₃) :=
  (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose_spec.1.2.2
end CircleOfThree
/-- A circle containing three pairwise non-parallel points equals `CircleGeometry.circleOfThree`. -/
lemma eq_circleOfThree_of_mem (hCG : CG.IsCircleGeometry) {c : C} {p₁ p₂ p₃ : P}
    (h₁₂ : ¬ CG.Parallel p₁ p₂) (h₁₃ : ¬ CG.Parallel p₁ p₃) (h₂₃ : ¬ CG.Parallel p₂ p₃)
    (hp₁ : p₁ ∈ CG.circleSet c) (hp₂ : p₂ ∈ CG.circleSet c) (hp₃ : p₃ ∈ CG.circleSet c) :
    c = CG.circleOfThree hCG h₁₂ h₁₃ h₂₃ :=
  (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose_spec.2 c ⟨hp₁, hp₂, hp₃⟩

section TangentCircle
variable (hCG : CG.IsCircleGeometry) {c : C} {p q : P}
  (hpc : p ∈ CG.circleSet c) (hpq : ¬ CG.Parallel p q) (hqc : q ∉ CG.circleSet c)
/-- The unique circle through $p \in c$ and non-parallel $q \notin c$ tangent to $c$ at $p$. -/
noncomputable def tangentCircle : C := (hCG.existsUnique_tangentCircle hpc hpq hqc).choose

lemma tangentCircle_def :
    CG.tangentCircle hCG hpc hpq hqc = (hCG.existsUnique_tangentCircle hpc hpq hqc).choose := rfl

@[simp] lemma point_mem_tangentCircle : p ∈ CG.circleSet (CG.tangentCircle hCG hpc hpq hqc) :=
  (hCG.existsUnique_tangentCircle hpc hpq hqc).choose_spec.1.1

@[simp] lemma other_mem_tangentCircle : q ∈ CG.circleSet (CG.tangentCircle hCG hpc hpq hqc) :=
  (hCG.existsUnique_tangentCircle hpc hpq hqc).choose_spec.1.2.1

@[simp] lemma circleSet_tangentCircle_inter :
    CG.circleSet (CG.tangentCircle hCG hpc hpq hqc) ∩ CG.circleSet c = {p} :=
  (hCG.existsUnique_tangentCircle hpc hpq hqc).choose_spec.1.2.2

/-- `CircleGeometry.tangentCircle` is tangent to $c$ at $p$. -/
lemma tangentAt_tangentCircle : CG.TangentAt (CG.tangentCircle hCG hpc hpq hqc) c p :=
  ⟨CG.point_mem_tangentCircle hCG hpc hpq hqc, hpc,
    CG.circleSet_tangentCircle_inter hCG hpc hpq hqc⟩
end TangentCircle
/-- Any circle through $p$ and $q$ meeting $c$ only at $p$ equals `CircleGeometry.tangentCircle`. -/
lemma eq_tangentCircle_of_mem (hCG : CG.IsCircleGeometry) {c c' : C} {p q : P}
    (hpc : p ∈ CG.circleSet c) (hpq : ¬ CG.Parallel p q) (hqc : q ∉ CG.circleSet c)
    (hpc' : p ∈ CG.circleSet c') (hqc' : q ∈ CG.circleSet c')
    (hi : CG.circleSet c' ∩ CG.circleSet c = {p}) : c' = CG.tangentCircle hCG hpc hpq hqc :=
  (hCG.existsUnique_tangentCircle hpc hpq hqc).choose_spec.2 c' ⟨hpc', hqc', hi⟩

section CircleClassInter
variable (hCG : CG.IsCircleGeometry) (c : C) (i : Fin ρ)
/-- The unique intersection point of a circle $c \in C$ and an $i$-th parallel class $s$. -/
noncomputable def circleClassInter (s : CG.ParallelClass i) : P :=
  (hCG.existsUnique_circleClassInter c i s).choose

lemma circleClassInter_def (s : CG.ParallelClass i) :
    CG.circleClassInter hCG c i s = (hCG.existsUnique_circleClassInter c i s).choose := rfl

@[simp] lemma circleClassInter_mem_circleSet (s : CG.ParallelClass i) :
    CG.circleClassInter hCG c i s ∈ CG.circleSet c :=
  (hCG.existsUnique_circleClassInter c i s).choose_spec.1.1

@[simp] lemma circleClassInter_mem_class (s : CG.ParallelClass i) :
    CG.circleClassInter hCG c i s ∈ s.1 := (hCG.existsUnique_circleClassInter c i s).choose_spec.1.2
end CircleClassInter
/-- Any point lying on both a circle $c$ and an $i$-th parallel class $s$ equals
`CircleGeometry.circleClassInter`. -/
lemma eq_circleClassInter_of_mem (hCG : CG.IsCircleGeometry) {c : C} {i : Fin ρ}
    {s : CG.ParallelClass i} {p : P} (hc : p ∈ CG.circleSet c) (hs : p ∈ s.1) :
    p = CG.circleClassInter hCG c i s :=
  (hCG.existsUnique_circleClassInter c i s).choose_spec.2 p ⟨hc, hs⟩

section CircleEquivParallelClass
variable (hCG : CG.IsCircleGeometry) (c : C) (i : Fin ρ)
/-- Canonical bijection between the points on a circle $c$ and the $i$-th parallel classes. -/
noncomputable def circleEquivParallelClass : CG.circleSet c ≃ CG.ParallelClass i where
  toFun p := CG.mkParallelClass i p.1
  invFun s := ⟨CG.circleClassInter hCG c i s, CG.circleClassInter_mem_circleSet hCG c i s⟩
  left_inv p := Subtype.ext (CG.eq_circleClassInter_of_mem hCG p.2
    (hCG.mem_parallelClassOf_self i p.1)).symm
  right_inv s := (hCG.eq_mkParallelClass_of_mem (CG.circleClassInter_mem_class hCG c i s)).symm

lemma circleEquivParallelClass_def :
    (CG.circleEquivParallelClass hCG c i : CG.circleSet c → CG.ParallelClass i) =
      fun p ↦ CG.mkParallelClass i p.1 := rfl

@[simp, grind =] lemma circleEquivParallelClass_apply (p : CG.circleSet c) :
    CG.circleEquivParallelClass hCG c i p = CG.mkParallelClass i p.1 := rfl

@[simp, grind =] lemma circleEquivParallelClass_symm_apply (s : CG.ParallelClass i) :
    ((CG.circleEquivParallelClass hCG c i).symm s : P) = CG.circleClassInter hCG c i s := rfl
end CircleEquivParallelClass

section ClassInter
variable (hCG : CG.IsCircleGeometry) {i j : Fin ρ} (hij : i ≠ j)
  (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j)
/-- The unique intersection point of an $i$-th class $s_1$ and a $j$-th class $s_2$ ($i \neq j$). -/
noncomputable def classInter : P := (hCG.existsUnique_classInter hij s₁ s₂).choose

lemma classInter_def :
    CG.classInter hCG hij s₁ s₂ = (hCG.existsUnique_classInter hij s₁ s₂).choose := rfl

@[simp] lemma classInter_mem_left : CG.classInter hCG hij s₁ s₂ ∈ s₁.1 :=
  (hCG.existsUnique_classInter hij s₁ s₂).choose_spec.1.1

@[simp] lemma classInter_mem_right : CG.classInter hCG hij s₁ s₂ ∈ s₂.1 :=
  (hCG.existsUnique_classInter hij s₁ s₂).choose_spec.1.2
end ClassInter
/-- Any point lying in both an $i$-th class $s_1$ and a $j$-th class $s_2$ ($i \neq j$) equals
`CircleGeometry.classInter`. -/
lemma eq_classInter_of_mem (hCG : CG.IsCircleGeometry) {i j : Fin ρ} (hij : i ≠ j)
    {s₁ : CG.ParallelClass i} {s₂ : CG.ParallelClass j} {p : P} (h₁ : p ∈ s₁.1) (h₂ : p ∈ s₂.1) :
    p = CG.classInter hCG hij s₁ s₂ :=
  (hCG.existsUnique_classInter hij s₁ s₂).choose_spec.2 p ⟨h₁, h₂⟩
variable {CG}
/-- Distinct points lying on a common circle in a circle geometry are never parallel. -/
theorem IsCircleGeometry.not_parallel_of_mem_circleSet (hCG : CG.IsCircleGeometry) {c : C}
    {p q : P} (hp : p ∈ CG.circleSet c) (hq : q ∈ CG.circleSet c) (hne : p ≠ q) :
    ¬ CG.Parallel p q := fun h ↦ h.elim hne fun ⟨i, hrel⟩ ↦
  hne ((CG.eq_circleClassInter_of_mem hCG hp (hCG.mem_parallelClassOf_self i p)
    (s := CG.mkParallelClass i p)).trans
    (CG.eq_circleClassInter_of_mem hCG hq hrel (s := CG.mkParallelClass i p)).symm)

/-- Any two circles sharing three pairwise distinct points in a circle geometry are equal. -/
theorem IsCircleGeometry.eq_of_three_mem_circleSet (hCG : CG.IsCircleGeometry) {c₁ c₂ : C}
    {p₁ p₂ p₃ : P} (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hp₁₁ : p₁ ∈ CG.circleSet c₁) (hp₂₁ : p₂ ∈ CG.circleSet c₁) (hp₃₁ : p₃ ∈ CG.circleSet c₁)
    (hp₁₂ : p₁ ∈ CG.circleSet c₂) (hp₂₂ : p₂ ∈ CG.circleSet c₂) (hp₃₂ : p₃ ∈ CG.circleSet c₂) :
    c₁ = c₂ :=
  (CG.eq_circleOfThree_of_mem hCG (hCG.not_parallel_of_mem_circleSet hp₁₁ hp₂₁ h₁₂)
    (hCG.not_parallel_of_mem_circleSet hp₁₁ hp₃₁ h₁₃)
    (hCG.not_parallel_of_mem_circleSet hp₂₁ hp₃₁ h₂₃) hp₁₁ hp₂₁ hp₃₁).trans
  (CG.eq_circleOfThree_of_mem hCG (hCG.not_parallel_of_mem_circleSet hp₁₁ hp₂₁ h₁₂)
    (hCG.not_parallel_of_mem_circleSet hp₁₁ hp₃₁ h₁₃)
    (hCG.not_parallel_of_mem_circleSet hp₂₁ hp₃₁ h₂₃) hp₁₂ hp₂₂ hp₃₂).symm

/-- In a circle geometry, circles are extensional: `CircleGeometry.circleSet` is injective. -/
theorem IsCircleGeometry.circleSet_injective (hCG : CG.IsCircleGeometry) :
    Function.Injective CG.circleSet := fun c₁ _ h ↦
  let ⟨_, _, _, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ := hCG.exists_three_mem_circleSet c₁
  hCG.eq_of_three_mem_circleSet h₁₂ h₁₃ h₂₃ hp₁ hp₂ hp₃ (h ▸ hp₁) (h ▸ hp₂) (h ▸ hp₃)

/-- For every circle $c$ in a circle geometry, there exists a point $q \in P$ not lying on $c$. -/
theorem IsCircleGeometry.exists_notMem_of_circle (hCG : CG.IsCircleGeometry) (c : C) :
    ∃ q : P, q ∉ CG.circleSet c := by
  obtain ⟨c₀, q₀, hq₀⟩ := hCG.exists_notMem_circleSet
  by_cases hq₀c : q₀ ∈ CG.circleSet c
  · obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ := hCG.exists_three_mem_circleSet c₀
    by_contra! hall
    exact hq₀ (hCG.eq_of_three_mem_circleSet h₁₂ h₁₃ h₂₃ hp₁ hp₂ hp₃
      (hall p₁) (hall p₂) (hall p₃) ▸ hq₀c)
  · exact ⟨q₀, hq₀c⟩

/-- For every parallel-relation index $i$, a circle geometry has at least three pairwise distinct
$i$-th parallel classes. -/
lemma IsCircleGeometry.exists_three_parallelClasses (hCG : CG.IsCircleGeometry) (i : Fin ρ) :
    ∃ s₁ s₂ s₃ : CG.ParallelClass i, s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ := by
  obtain ⟨c⟩ := hCG.nonempty_circle; let e := CG.circleEquivParallelClass hCG c i
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ := hCG.exists_three_mem_circleSet c
  exact ⟨e ⟨p₁, hp₁⟩, e ⟨p₂, hp₂⟩, e ⟨p₃, hp₃⟩, fun h ↦ h₁₂ (Subtype.ext_iff.mp (e.injective h)),
    fun h ↦ h₁₃ (Subtype.ext_iff.mp (e.injective h)),
    fun h ↦ h₂₃ (Subtype.ext_iff.mp (e.injective h))⟩

private lemma exists_avoiding_two_of_three {α : Type*} {Q₁ Q₂ : α → Prop}
    (h₁ : ∀ x y, Q₁ x → Q₁ y → x = y) (h₂ : ∀ x y, Q₂ x → Q₂ y → x = y)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∃ d, ¬ Q₁ d ∧ ¬ Q₂ d := by
  by_cases ha : ¬ Q₁ a ∧ ¬ Q₂ a; · exact ⟨a, ha⟩
  by_cases hb : ¬ Q₁ b ∧ ¬ Q₂ b; · exact ⟨b, hb⟩
  rw [not_and_or, Classical.not_not, Classical.not_not] at ha hb
  refine ⟨c, fun hc₁ ↦ ?_, fun hc₂ ↦ ?_⟩ <;> rcases ha with ha₁ | ha₂ <;>
    rcases hb with hb₁ | hb₂ <;> first
      | exact hab (h₁ a b ha₁ hb₁) | exact hab (h₂ a b ha₂ hb₂)
      | exact hac (h₁ a c ha₁ hc₁) | exact hbc (h₁ b c hb₁ hc₁)
      | exact hac (h₂ a c ha₂ hc₂) | exact hbc (h₂ b c hb₂ hc₂)

/-- Given any two points $p, q$, there exists an $i$-th parallel class avoiding both $p$ and $q$. -/
lemma IsCircleGeometry.exists_parallelClass_avoiding_two (hCG : CG.IsCircleGeometry) (i : Fin ρ)
    (p q : P) : ∃ s : CG.ParallelClass i, p ∉ s.1 ∧ q ∉ s.1 := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hCG.exists_three_parallelClasses i
  exact exists_avoiding_two_of_three
    (fun _ _ h₁ h₂ ↦ (hCG.eq_mkParallelClass_of_mem h₁).trans
      (hCG.eq_mkParallelClass_of_mem h₂).symm)
    (fun _ _ h₁ h₂ ↦ (hCG.eq_mkParallelClass_of_mem h₁).trans
      (hCG.eq_mkParallelClass_of_mem h₂).symm) hab hac hbc

/-- Any two non-parallel points in a circle geometry lie on at least one common circle. -/
theorem IsCircleGeometry.exists_circle_of_not_parallel (hCG : CG.IsCircleGeometry) {p q : P}
    (hpq : ¬ CG.Parallel p q) : ∃ c : C, p ∈ CG.circleSet c ∧ q ∈ CG.circleSet c := by
  suffices ∃ r : P, ¬ CG.Parallel p r ∧ ¬ CG.Parallel q r from
    let ⟨r, hpr, hqr⟩ := this
    ⟨CG.circleOfThree hCG hpq hpr hqr, CG.first_mem_circleOfThree hCG hpq hpr hqr,
      CG.second_mem_circleOfThree hCG hpq hpr hqr⟩
  have hρ := hCG.rho_le_two
  rcases (by omega : ρ = 0 ∨ ρ = 1 ∨ ρ = 2) with rfl | rfl | rfl
  · obtain ⟨c₀⟩ := hCG.nonempty_circle; obtain ⟨_, _, _, _, _, _, hab, had, hbd⟩ :=
      hCG.exists_three_mem_circleSet c₀
    obtain ⟨r, hpr, hqr⟩ := exists_avoiding_two_of_three (Q₁ := (p = ·)) (Q₂ := (q = ·))
      (fun _ _ h₁ h₂ ↦ h₁.symm.trans h₂) (fun _ _ h₁ h₂ ↦ h₁.symm.trans h₂) hab had hbd
    exact ⟨r, by simpa [parallel_zero_iff] using hpr, by simpa [parallel_zero_iff] using hqr⟩
  · obtain ⟨s, hps, hqs⟩ := hCG.exists_parallelClass_avoiding_two 0 p q; obtain ⟨r, hr⟩ := s.2
    have hrr : r ∈ s.1 := hr ▸ hCG.mem_parallelClassOf_self 0 r
    have hnp {x : P} (hxs : x ∉ s.1) : ¬ CG.Parallel x r := by
      rw [CG.not_parallel_iff]; refine ⟨fun h ↦ hxs (h ▸ hrr), fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0; exact hxs (hr ▸ hCG.rel_symm hi)
    exact ⟨r, hnp hps, hnp hqs⟩
  · obtain ⟨s₀, hp₀, hq₀⟩ := hCG.exists_parallelClass_avoiding_two 0 p q
    obtain ⟨s₁, hp₁, hq₁⟩ := hCG.exists_parallelClass_avoiding_two 1 p q
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    let r := CG.classInter hCG h01 s₀ s₁
    have hr₀ := CG.classInter_mem_left hCG h01 s₀ s₁
    have hr₁ := CG.classInter_mem_right hCG h01 s₀ s₁
    have hnp {x : P} (hx₀ : x ∉ s₀.1) (hx₁ : x ∉ s₁.1) : ¬ CG.Parallel x r := by
      rw [CG.not_parallel_iff]; refine ⟨fun h ↦ hx₀ (h ▸ hr₀), fun i hi ↦ ?_⟩
      fin_cases i
      · exact hx₀ (hCG.mem_parallelClass_of_rel hr₀ (hCG.rel_symm hi))
      · exact hx₁ (hCG.mem_parallelClass_of_rel hr₁ (hCG.rel_symm hi))
    exact ⟨r, hnp hp₀ hp₁, hnp hq₀ hq₁⟩

/-- Intrinsic characterization: $p, q \in P$ are parallel iff $p = q$ or no circle contains both. -/
theorem IsCircleGeometry.parallel_iff_eq_or_forall_not_mem_circleSet (hCG : CG.IsCircleGeometry)
    {p q : P} : CG.Parallel p q ↔ p = q ∨ ∀ c : C, ¬ (p ∈ CG.circleSet c ∧ q ∈ CG.circleSet c) := by
  classical refine ⟨fun hpq ↦ if hne : p = q then Or.inl hne else
    Or.inr fun c ⟨hpc, hqc⟩ ↦ hCG.not_parallel_of_mem_circleSet hpc hqc hne hpq,
    fun h ↦ by_contra fun hnp ↦ h.elim (fun e ↦ hnp (e ▸ CG.parallel_self p)) fun hnoc ↦ ?_⟩
  obtain ⟨c, hp, hq⟩ := hCG.exists_circle_of_not_parallel hnp; exact hnoc c ⟨hp, hq⟩
end CircleGeometry
end CircleGeometryStructural

section CircleGeometryIsomorphisms
namespace CircleGeometry
variable {ρ : ℕ} {P₁ C₁ P₂ C₂ P₃ C₃ : Type*}
/-- Carrier equivalence between two circle geometry structures with $\rho$ parallel relations. -/
@[ext] structure Iso (CG₁ : CircleGeometry ρ P₁ C₁) (CG₂ : CircleGeometry ρ P₂ C₂) where
  /-- The bijection on points. -/
  pointEquiv : P₁ ≃ P₂
  /-- The bijection on circles. -/
  circleEquiv : C₁ ≃ C₂
  /-- The permutation on parallel-relation indices. -/
  relEquiv : Equiv.Perm (Fin ρ)
variable (CG₁ : CircleGeometry ρ P₁ C₁) (CG₂ : CircleGeometry ρ P₂ C₂)
/-- Incidence and parallel-relation preservation and reflection for `CircleGeometry.Iso`. -/
def IsIso (f : CG₁.Iso CG₂) : Prop :=
  (∀ (p : P₁) (c : C₁), f.pointEquiv p ∈ CG₂.circleSet (f.circleEquiv c) ↔ p ∈ CG₁.circleSet c) ∧
    ∀ (i : Fin ρ) (p q : P₁),
      CG₂.Rel (f.relEquiv i) (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Rel i p q

lemma isIso_def (f : CG₁.Iso CG₂) : CG₁.IsIso CG₂ f = ((∀ p c,
    f.pointEquiv p ∈ CG₂.circleSet (f.circleEquiv c) ↔ p ∈ CG₁.circleSet c) ∧
    ∀ i p q, CG₂.Rel (f.relEquiv i) (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Rel i p q) := rfl

/-- Characterization of `CircleGeometry.IsIso` by preservation of circle incidence and parallel
relations. -/
@[grind =] lemma isIso_iff {f : CG₁.Iso CG₂} : CG₁.IsIso CG₂ f ↔ (∀ p c,
    f.pointEquiv p ∈ CG₂.circleSet (f.circleEquiv c) ↔ p ∈ CG₁.circleSet c) ∧
    ∀ i p q, CG₂.Rel (f.relEquiv i) (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Rel i p q := Iff.rfl
variable {CG₁ CG₂} {CG₃ : CircleGeometry ρ P₃ C₃}
/-- A circle geometry isomorphism preserves and reflects circle incidence. -/
lemma IsIso.mem_circleSet_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (p : P₁) (c : C₁) :
    f.pointEquiv p ∈ CG₂.circleSet (f.circleEquiv c) ↔ p ∈ CG₁.circleSet c := hf.1 p c

/-- A circle geometry isomorphism preserves and reflects each indexed parallel relation. -/
lemma IsIso.rel_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (i : Fin ρ) (p q : P₁) :
    CG₂.Rel (f.relEquiv i) (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Rel i p q := hf.2 i p q

variable (CG₁) in
/-- Identity carrier equivalence of a circle geometry incidence structure. -/
def Iso.refl : CG₁.Iso CG₁ := ⟨Equiv.refl P₁, Equiv.refl C₁, Equiv.refl (Fin ρ)⟩

variable (CG₁) in
lemma Iso.refl_def : Iso.refl CG₁ = ⟨Equiv.refl P₁, Equiv.refl C₁, Equiv.refl (Fin ρ)⟩ := rfl

@[simp, grind =] lemma Iso.refl_pointEquiv : (Iso.refl CG₁).pointEquiv = Equiv.refl P₁ := rfl

@[simp, grind =] lemma Iso.refl_circleEquiv : (Iso.refl CG₁).circleEquiv = Equiv.refl C₁ := rfl

@[simp, grind =] lemma Iso.refl_relEquiv : (Iso.refl CG₁).relEquiv = Equiv.refl (Fin ρ) := rfl

variable (CG₁) in
/-- The identity carrier equivalence is a circle geometry isomorphism. -/
theorem IsIso.refl : CG₁.IsIso CG₁ (Iso.refl CG₁) := ⟨fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl⟩

/-- Inverse carrier equivalence of a circle geometry isomorphism. -/
def Iso.symm (f : CG₁.Iso CG₂) : CG₂.Iso CG₁ :=
  ⟨f.pointEquiv.symm, f.circleEquiv.symm, f.relEquiv.symm⟩

lemma Iso.symm_def (f : CG₁.Iso CG₂) :
    f.symm = ⟨f.pointEquiv.symm, f.circleEquiv.symm, f.relEquiv.symm⟩ := rfl

@[simp, grind =] lemma Iso.symm_pointEquiv (f : CG₁.Iso CG₂) :
    f.symm.pointEquiv = f.pointEquiv.symm := rfl

@[simp, grind =] lemma Iso.symm_circleEquiv (f : CG₁.Iso CG₂) :
    f.symm.circleEquiv = f.circleEquiv.symm := rfl

@[simp, grind =] lemma Iso.symm_relEquiv (f : CG₁.Iso CG₂) :
    f.symm.relEquiv = f.relEquiv.symm := rfl

/-- The inverse of a circle geometry isomorphism is a circle geometry isomorphism. -/
theorem IsIso.symm {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) : CG₂.IsIso CG₁ f.symm :=
  ⟨fun p c ↦ by simpa [Iso.symm] using
      (hf.mem_circleSet_iff (f.pointEquiv.symm p) (f.circleEquiv.symm c)).symm,
   fun i p q ↦ by simpa [Iso.symm] using
      (hf.rel_iff (f.relEquiv.symm i) (f.pointEquiv.symm p) (f.pointEquiv.symm q)).symm⟩

/-- Composition of carrier equivalences between circle geometry incidence structures. -/
def Iso.trans (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) : CG₁.Iso CG₃ :=
  ⟨f.pointEquiv.trans g.pointEquiv, f.circleEquiv.trans g.circleEquiv,
    f.relEquiv.trans g.relEquiv⟩

lemma Iso.trans_def (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) : f.trans g =
    ⟨f.pointEquiv.trans g.pointEquiv, f.circleEquiv.trans g.circleEquiv,
      f.relEquiv.trans g.relEquiv⟩ := rfl

@[simp, grind =] lemma Iso.trans_pointEquiv (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) :
    (f.trans g).pointEquiv = f.pointEquiv.trans g.pointEquiv := rfl

@[simp, grind =] lemma Iso.trans_circleEquiv (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) :
    (f.trans g).circleEquiv = f.circleEquiv.trans g.circleEquiv := rfl

@[simp, grind =] lemma Iso.trans_relEquiv (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) :
    (f.trans g).relEquiv = f.relEquiv.trans g.relEquiv := rfl

/-- The composite of two circle geometry isomorphisms is a circle geometry isomorphism. -/
theorem IsIso.trans {f : CG₁.Iso CG₂} {g : CG₂.Iso CG₃} (hf : CG₁.IsIso CG₂ f)
    (hg : CG₂.IsIso CG₃ g) : CG₁.IsIso CG₃ (f.trans g) :=
  ⟨fun p c ↦ (hg.mem_circleSet_iff _ _).trans (hf.mem_circleSet_iff p c),
   fun i p q ↦ (hg.rel_iff _ _ _).trans (hf.rel_iff i p q)⟩

/-- A circle geometry isomorphism preserves and reflects `CircleGeometry.Parallel`. -/
lemma IsIso.parallel_pointEquiv_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) {p q : P₁} :
    CG₂.Parallel (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Parallel p q := by
  simp only [parallel_iff, f.pointEquiv.injective.eq_iff]
  exact or_congr_right ⟨fun ⟨j, hj⟩ ↦ ⟨f.relEquiv.symm j,
      (hf.rel_iff (f.relEquiv.symm j) p q).mp (by simpa using hj)⟩,
    fun ⟨i, hi⟩ ↦ ⟨f.relEquiv i, (hf.rel_iff i p q).mpr hi⟩⟩

/-- Equivalence of parallel classes induced by an isomorphism of circle geometries. -/
def IsIso.parallelClassEquiv {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (i : Fin ρ) :
    CG₁.ParallelClass i ≃ CG₂.ParallelClass (f.relEquiv i) where
  toFun s := ⟨f.pointEquiv '' s.1, by
    obtain ⟨p, hp⟩ := s.2; rw [hp]; refine ⟨f.pointEquiv p, Set.ext fun q ↦ ?_⟩
    simp only [Set.mem_image, mem_parallelClassOf_iff]
    exact ⟨fun ⟨x, hx, hxq⟩ ↦ hxq ▸ (hf.rel_iff i p x).mpr hx,
      fun hq ↦ ⟨f.pointEquiv.symm q, (hf.rel_iff i p _).mp (by simpa using hq),
        f.pointEquiv.apply_symm_apply q⟩⟩⟩
  invFun s₂ := ⟨f.pointEquiv.symm '' s₂.1, by
    obtain ⟨p₂, hp₂⟩ := s₂.2; rw [hp₂]; refine ⟨f.pointEquiv.symm p₂, Set.ext fun q₁ ↦ ?_⟩
    simp only [Set.mem_image, mem_parallelClassOf_iff]
    exact ⟨fun ⟨y, hy, hyq⟩ ↦ hyq ▸ (hf.rel_iff i _ _).mp (by simpa using hy),
      fun hq ↦ ⟨f.pointEquiv q₁, by simpa using (hf.rel_iff i (f.pointEquiv.symm p₂) q₁).mpr hq,
        f.pointEquiv.symm_apply_apply q₁⟩⟩⟩
  left_inv _ := Subtype.ext (by simp [Set.image_image])
  right_inv _ := Subtype.ext (by simp [Set.image_image])

@[simp, grind =] lemma IsIso.coe_parallelClassEquiv_apply {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f)
    (i : Fin ρ) (s : CG₁.ParallelClass i) :
    (hf.parallelClassEquiv i s).1 = f.pointEquiv '' s.1 := rfl

@[simp, grind =] lemma IsIso.coe_parallelClassEquiv_symm_apply {f : CG₁.Iso CG₂}
    (hf : CG₁.IsIso CG₂ f) (i : Fin ρ) (s₂ : CG₂.ParallelClass (f.relEquiv i)) :
    ((hf.parallelClassEquiv i).symm s₂).1 = f.pointEquiv.symm '' s₂.1 := rfl

/-- Membership in the image parallel class `IsIso.parallelClassEquiv` reflects membership in $s$. -/
lemma IsIso.mem_parallelClassEquiv_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (i : Fin ρ)
    (s : CG₁.ParallelClass i) (p : P₁) :
    f.pointEquiv p ∈ (hf.parallelClassEquiv i s).1 ↔ p ∈ s.1 := f.pointEquiv.injective.mem_set_image

/-- Singleton intersection of two circles is preserved and reflected by circle geometry
isomorphisms. -/
lemma IsIso.circleSet_inter_eq_singleton_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f)
    (c₁ c₂ : C₁) (p : P₁) :
    CG₂.circleSet (f.circleEquiv c₁) ∩ CG₂.circleSet (f.circleEquiv c₂) = {f.pointEquiv p} ↔
      CG₁.circleSet c₁ ∩ CG₁.circleSet c₂ = {p} := by
  simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun h x ↦ ⟨fun ⟨hx₁, hx₂⟩ ↦ f.pointEquiv.injective ((h (f.pointEquiv x)).mp
      ⟨(hf.mem_circleSet_iff x c₁).mpr hx₁, (hf.mem_circleSet_iff x c₂).mpr hx₂⟩),
    fun hx ↦ hx ▸ ⟨(hf.mem_circleSet_iff p c₁).mp ((h _).mpr rfl).1,
      (hf.mem_circleSet_iff p c₂).mp ((h _).mpr rfl).2⟩⟩,
    fun h y ↦ ⟨fun ⟨hy₁, hy₂⟩ ↦ f.pointEquiv.symm_apply_eq.mp ((h (f.pointEquiv.symm y)).mp
      ⟨(hf.mem_circleSet_iff _ c₁).mp (by simpa using hy₁),
       (hf.mem_circleSet_iff _ c₂).mp (by simpa using hy₂)⟩),
    fun hy ↦ hy ▸ ⟨(hf.mem_circleSet_iff p c₁).mpr ((h p).mpr rfl).1,
      (hf.mem_circleSet_iff p c₂).mpr ((h p).mpr rfl).2⟩⟩⟩

/-- Circle tangency at a point is preserved and reflected by circle geometry isomorphisms. -/
theorem IsIso.tangentAt_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (c₁ c₂ : C₁) (p : P₁) :
    CG₂.TangentAt (f.circleEquiv c₁) (f.circleEquiv c₂) (f.pointEquiv p) ↔
      CG₁.TangentAt c₁ c₂ p :=
  and_congr (hf.mem_circleSet_iff p c₁)
    (and_congr (hf.mem_circleSet_iff p c₂) (hf.circleSet_inter_eq_singleton_iff c₁ c₂ p))

/-- Circle disjointness is preserved and reflected by circle geometry isomorphisms. -/
theorem IsIso.disjoint_circleSet_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (c₁ c₂ : C₁) :
    CG₂.circleSet (f.circleEquiv c₁) ∩ CG₂.circleSet (f.circleEquiv c₂) = ∅ ↔
      CG₁.circleSet c₁ ∩ CG₁.circleSet c₂ = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
  exact ⟨fun h x ⟨hx₁, hx₂⟩ ↦ h (f.pointEquiv x)
      ⟨(hf.mem_circleSet_iff x c₁).mpr hx₁, (hf.mem_circleSet_iff x c₂).mpr hx₂⟩,
    fun h y ⟨hy₁, hy₂⟩ ↦ h (f.pointEquiv.symm y)
      ⟨(hf.mem_circleSet_iff _ c₁).mp (by simpa using hy₁),
       (hf.mem_circleSet_iff _ c₂).mp (by simpa using hy₂)⟩⟩

/-- Circle geometry isomorphisms transport `CircleGeometry.IsCircleGeometry`. -/
lemma IsIso.isCircleGeometry_of_isIso {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f)
    (hCG₁ : CG₁.IsCircleGeometry) : CG₂.IsCircleGeometry := by
  let hfs := hf.symm; have hc (p : P₂) (c : C₂) := (hfs.mem_circleSet_iff p c).symm
  have hnp {p q : P₂} (h : ¬ CG₂.Parallel p q) := mt hfs.parallel_pointEquiv_iff.mp h
  obtain ⟨c₀, q₀, hq₀⟩ := hCG₁.exists_notMem_circleSet
  refine ⟨hCG₁.rho_le_two, fun i ↦ ?_,
    fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ (f.circleEquiv.existsUnique_congr' fun c ↦
      and_congr (hfs.mem_circleSet_iff p₁ c)
        (and_congr (hfs.mem_circleSet_iff p₂ c) (hfs.mem_circleSet_iff p₃ c))).mp
      (hCG₁.existsUnique_circle (hnp h₁₂) (hnp h₁₃) (hnp h₂₃)),
    fun {c p q} hpc hpq hqc ↦ (f.circleEquiv.existsUnique_congr' fun c' ↦
      and_congr (hfs.mem_circleSet_iff p c')
        (and_congr (hfs.mem_circleSet_iff q c') (hfs.circleSet_inter_eq_singleton_iff c' c p))).mp
      (hCG₁.existsUnique_tangentCircle ((hc p c).mp hpc) (hnp hpq) (mt (hc q c).mpr hqc)),
    fun c i s ↦ (f.pointEquiv.existsUnique_congr' fun p ↦
      and_congr (hfs.mem_circleSet_iff p c) (hfs.mem_parallelClassEquiv_iff i s p)).mp
      (hCG₁.existsUnique_circleClassInter (f.circleEquiv.symm c) (f.relEquiv.symm i)
        (hfs.parallelClassEquiv i s)),
    fun {i j} hij s₁ s₂ ↦ (f.pointEquiv.existsUnique_congr' fun p ↦
      and_congr (hfs.mem_parallelClassEquiv_iff i s₁ p)
        (hfs.mem_parallelClassEquiv_iff j s₂ p)).mp
      (hCG₁.existsUnique_classInter (f.relEquiv.symm.injective.ne hij)
        (hfs.parallelClassEquiv i s₁) (hfs.parallelClassEquiv j s₂)),
    fun c ↦ ?_, ⟨f.circleEquiv c₀, f.pointEquiv q₀, mt (hf.mem_circleSet_iff q₀ c₀).mp hq₀⟩⟩
  · have heq := hCG₁.equivalence_rel (f.relEquiv.symm i)
    exact ⟨fun p ↦ (hfs.rel_iff i p p).mp (heq.refl _),
      fun hpq ↦ (hfs.rel_iff i _ _).mp (heq.symm ((hfs.rel_iff i _ _).mpr hpq)),
      fun hpq hqr ↦ (hfs.rel_iff i _ _).mp
        (heq.trans ((hfs.rel_iff i _ _).mpr hpq) ((hfs.rel_iff i _ _).mpr hqr))⟩
  · obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ :=
      hCG₁.exists_three_mem_circleSet (f.circleEquiv.symm c)
    exact ⟨f.pointEquiv p₁, f.pointEquiv p₂, f.pointEquiv p₃,
      (hc _ _).mpr (by simpa using hp₁), (hc _ _).mpr (by simpa using hp₂),
      (hc _ _).mpr (by simpa using hp₃), f.pointEquiv.injective.ne h₁₂,
      f.pointEquiv.injective.ne h₁₃, f.pointEquiv.injective.ne h₂₃⟩

/-- Being an intersecting family of circles is preserved and reflected by isomorphisms. -/
theorem IsIso.isIntersectingFamily_image_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f)
    {F : Set C₁} : CG₂.IsIntersectingFamily (f.circleEquiv '' F) ↔ CG₁.IsIntersectingFamily F := by
  refine ⟨fun h c₁ hc₁ c₂ hc₂ ↦ ?_, ?_⟩
  · obtain ⟨q, hq₁, hq₂⟩ := h (Set.mem_image_of_mem _ hc₁) (Set.mem_image_of_mem _ hc₂)
    exact ⟨f.pointEquiv.symm q, (hf.mem_circleSet_iff _ c₁).mp (by simpa using hq₁),
      (hf.mem_circleSet_iff _ c₂).mp (by simpa using hq₂)⟩
  · rintro h _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩; obtain ⟨p, hp₁, hp₂⟩ := h hc₁ hc₂
    exact ⟨f.pointEquiv p, (hf.mem_circleSet_iff p c₁).mpr hp₁, (hf.mem_circleSet_iff p c₂).mpr hp₂⟩

/-- Being a circle geometry is invariant under circle geometry isomorphisms. -/
theorem IsIso.isCircleGeometry_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    CG₁.IsCircleGeometry ↔ CG₂.IsCircleGeometry :=
  ⟨hf.isCircleGeometry_of_isIso, hf.symm.isCircleGeometry_of_isIso⟩

variable (CG₁) in
/-- A carrier automorphism of a circle geometry incidence structure is a self-equivalence. -/
@[ext] structure Aut extends CG₁.Iso CG₁

namespace Aut
/-- Group structure on `CircleGeometry.Aut`, where $g \cdot h$ acts as $g$ after $h$. -/
instance instGroup : Group CG₁.Aut where
  one := ⟨Iso.refl CG₁⟩; mul g h := ⟨h.toIso.trans g.toIso⟩; inv g := ⟨g.toIso.symm⟩
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
  inv_mul_cancel g := Aut.ext (Equiv.ext g.pointEquiv.symm_apply_apply)
    (Equiv.ext g.circleEquiv.symm_apply_apply) (Equiv.ext g.relEquiv.symm_apply_apply)

@[simp, grind =] lemma mul_pointEquiv_apply (g h : CG₁.Aut) (p : P₁) :
    (g * h).pointEquiv p = g.pointEquiv (h.pointEquiv p) := rfl

@[simp, grind =] lemma mul_circleEquiv_apply (g h : CG₁.Aut) (c : C₁) :
    (g * h).circleEquiv c = g.circleEquiv (h.circleEquiv c) := rfl

@[simp, grind =] lemma mul_relEquiv_apply (g h : CG₁.Aut) (i : Fin ρ) :
    (g * h).relEquiv i = g.relEquiv (h.relEquiv i) := rfl
end Aut

/-- Conjugation by `CircleGeometry.Iso` induces a group isomorphism on `CircleGeometry.Aut`. -/
def Iso.autMulEquiv (f : CG₁.Iso CG₂) : CG₁.Aut ≃* CG₂.Aut :=
  ⟨⟨fun g ↦ ⟨(f.symm.trans g.toIso).trans f⟩, fun h ↦ ⟨(f.trans h.toIso).trans f.symm⟩,
    fun g ↦ by ext x <;> simp, fun h ↦ by ext x <;> simp⟩, fun g₁ g₂ ↦ by ext x <;> simp⟩

lemma Iso.autMulEquiv_def (f : CG₁.Iso CG₂) :
    (f.autMulEquiv : CG₁.Aut → CG₂.Aut) = fun g ↦ ⟨(f.symm.trans g.toIso).trans f⟩ := rfl

@[simp, grind =] lemma Iso.autMulEquiv_toIso (f : CG₁.Iso CG₂) (g : CG₁.Aut) :
    (f.autMulEquiv g).toIso = (f.symm.trans g.toIso).trans f := rfl

@[simp, grind =] lemma Iso.autMulEquiv_symm_apply (f : CG₁.Iso CG₂) (h : CG₂.Aut) :
    f.autMulEquiv.symm h = f.symm.autMulEquiv h := rfl

variable (CG₁) in
/-- Subgroup of incidence-preserving automorphisms inside `CircleGeometry.Aut`. -/
def autSubgroup : Subgroup CG₁.Aut :=
  ⟨⟨⟨{ g : CG₁.Aut | CG₁.IsIso CG₁ g.toIso }, fun {_ _} hg hh ↦ hh.trans hg⟩, IsIso.refl CG₁⟩,
    fun {_} hg ↦ hg.symm⟩

variable (CG₁) in
lemma autSubgroup_def : (CG₁.autSubgroup : Set CG₁.Aut) = { g | CG₁.IsIso CG₁ g.toIso } := rfl

@[simp, grind =] lemma mem_autSubgroup_iff {g : CG₁.Aut} :
    g ∈ CG₁.autSubgroup ↔ CG₁.IsIso CG₁ g.toIso := Iff.rfl

/-- Conjugation by a circle geometry isomorphism maps `CircleGeometry.autSubgroup` into the target
automorphism subgroup. -/
lemma Iso.autMulEquiv_mem_autSubgroup {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) {g : CG₁.Aut}
    (hg : g ∈ CG₁.autSubgroup) : f.autMulEquiv g ∈ CG₂.autSubgroup := (hf.symm.trans hg).trans hf

/-- Conjugation by an isomorphism of circle geometries induces an isomorphism on `autSubgroup`. -/
def Iso.autSubgroupMulEquiv {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    CG₁.autSubgroup ≃* CG₂.autSubgroup :=
  ⟨⟨fun g ↦ ⟨f.autMulEquiv g.1, f.autMulEquiv_mem_autSubgroup hf g.2⟩,
    fun h ↦ ⟨f.symm.autMulEquiv h.1, f.symm.autMulEquiv_mem_autSubgroup hf.symm h.2⟩,
    fun g ↦ Subtype.ext (f.autMulEquiv.symm_apply_apply g.1),
    fun h ↦ Subtype.ext (f.autMulEquiv.apply_symm_apply h.1)⟩,
   fun g₁ g₂ ↦ Subtype.ext (f.autMulEquiv.map_mul g₁.1 g₂.1)⟩

lemma Iso.autSubgroupMulEquiv_def {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    (f.autSubgroupMulEquiv hf : CG₁.autSubgroup → CG₂.autSubgroup) =
      fun g ↦ ⟨f.autMulEquiv g.1, f.autMulEquiv_mem_autSubgroup hf g.2⟩ := rfl

@[simp, grind =] lemma Iso.autSubgroupMulEquiv_coe_apply {f : CG₁.Iso CG₂}
    (hf : CG₁.IsIso CG₂ f) (g : CG₁.autSubgroup) :
    (f.autSubgroupMulEquiv hf g : CG₂.Aut) = f.autMulEquiv g.1 := rfl

@[simp, grind =] lemma Iso.autSubgroupMulEquiv_symm_coe_apply {f : CG₁.Iso CG₂}
    (hf : CG₁.IsIso CG₂ f) (h : CG₂.autSubgroup) :
    ((f.autSubgroupMulEquiv hf).symm h : CG₁.Aut) = f.symm.autMulEquiv h.1 := rfl
end CircleGeometry
end CircleGeometryIsomorphisms

section CircleGeometryLaguerreEquivalence
namespace LaguerrePlane
variable {P L C : Type*}
/-- Canonical $\rho = 1$ circle geometry associated to a `LaguerrePlane` via collinearity. -/
def toCircleGeometry (LP : LaguerrePlane P L C) : CircleGeometry 1 P C :=
  ⟨LP.circleSet, fun _ ↦ { pq : P × P | LP.Collinear pq.1 pq.2 }⟩

lemma toCircleGeometry_def (LP : LaguerrePlane P L C) :
    LP.toCircleGeometry = ⟨LP.circleSet, fun _ ↦ { pq : P × P | LP.Collinear pq.1 pq.2 }⟩ := rfl

@[simp, grind =] lemma toCircleGeometry_circleSet (LP : LaguerrePlane P L C) :
    LP.toCircleGeometry.circleSet = LP.circleSet := rfl

@[simp, grind =] lemma mem_toCircleGeometry_parallelRel_iff (LP : LaguerrePlane P L C)
    (i : Fin 1) (pq : P × P) :
    pq ∈ LP.toCircleGeometry.parallelRel i ↔ LP.Collinear pq.1 pq.2 := Iff.rfl

/-- The parallel relation of `LaguerrePlane.toCircleGeometry` agrees with
`LaguerrePlane.Collinear`. -/
lemma toCircleGeometry_rel_iff (LP : LaguerrePlane P L C) (i : Fin 1) (p q : P) :
    LP.toCircleGeometry.Rel i p q ↔ LP.Collinear p q := Iff.rfl

/-- In a Laguerre plane, parallelism in `LaguerrePlane.toCircleGeometry` coincides with
`LaguerrePlane.Collinear`. -/
lemma toCircleGeometry_parallel_iff {LP : LaguerrePlane P L C} (hLP : LP.IsLaguerrePlane)
    {p q : P} : LP.toCircleGeometry.Parallel p q ↔ LP.Collinear p q :=
  ⟨fun | Or.inl rfl => LP.collinear_self hLP p | Or.inr ⟨_, h⟩ => h, fun h ↦ Or.inr ⟨0, h⟩⟩

/-- Every generator line of a Laguerre plane is a parallel class of `toCircleGeometry`. -/
lemma exists_lineSet_eq_parallelClassOf {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) (l : L) :
    ∃ p : P, LP.lineSet l = LP.toCircleGeometry.parallelClassOf 0 p := by
  obtain ⟨c₀⟩ := LP.nonempty_circle hLP
  refine ⟨LP.circleLineInter hLP c₀ l, Set.ext fun q ↦ ?_⟩
  simp only [CircleGeometry.mem_parallelClassOf_iff, toCircleGeometry_rel_iff,
    LP.collinear_iff_lineOf_eq hLP, LP.lineOf_circleLineInter hLP c₀ l,
    LP.mem_lineSet_iff_lineOf_eq hLP, eq_comm]

/-- Bijection between lines of a `LaguerrePlane` and parallel classes of `toCircleGeometry`. -/
noncomputable def lineEquivParallelClass {LP : LaguerrePlane P L C} (hLP : LP.IsLaguerrePlane) :
    L ≃ LP.toCircleGeometry.ParallelClass 0 where
  toFun l := ⟨LP.lineSet l, exists_lineSet_eq_parallelClassOf hLP l⟩
  invFun s := LP.lineOf hLP s.2.choose
  left_inv l := by
    let p₀ := (exists_lineSet_eq_parallelClassOf hLP l).choose
    have hp₀ : LP.lineSet l = LP.toCircleGeometry.parallelClassOf 0 p₀ :=
      (exists_lineSet_eq_parallelClassOf hLP l).choose_spec
    exact LP.lineOf_eq_of_mem hLP (by rw [hp₀]; exact LP.collinear_self hLP p₀)
  right_inv s := Subtype.ext ((Set.ext fun q ↦ by
    simp only [LP.mem_lineSet_iff_lineOf_eq hLP, CircleGeometry.mem_parallelClassOf_iff,
      toCircleGeometry_rel_iff, LP.collinear_iff_lineOf_eq hLP, eq_comm]).trans
    s.2.choose_spec.symm)

@[simp, grind =] lemma coe_lineEquivParallelClass_apply {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) (l : L) : (LP.lineEquivParallelClass hLP l).1 = LP.lineSet l := rfl

@[simp, grind =] lemma lineEquivParallelClass_symm_apply {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) (s : LP.toCircleGeometry.ParallelClass 0) :
    (LP.lineEquivParallelClass hLP).symm s = LP.lineOf hLP s.2.choose := rfl

/-- Every `LaguerrePlane` satisfying `IsLaguerrePlane` yields a $\rho = 1$ circle geometry. -/
theorem isCircleGeometry_toCircleGeometry {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) : LP.toCircleGeometry.IsCircleGeometry := by
  refine ⟨by decide, fun _ ↦ ⟨LP.collinear_self hLP, fun h ↦ h.symm,
      fun h₁ h₂ ↦ Collinear.trans LP hLP h₁ h₂⟩,
    fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ ?_, fun {c p q} hpc hpq hqc ↦ ?_, fun c i s ↦ ?_,
    fun {i j} hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun c ↦ hLP.exists_three_mem_circleSet c, LP.exists_notMem_circleSet hLP⟩
  · exact LP.existsUnique_circle_of_not_collinear hLP
      ((LP.toCircleGeometry_parallel_iff hLP).not.mp h₁₂)
      ((LP.toCircleGeometry_parallel_iff hLP).not.mp h₁₃)
      ((LP.toCircleGeometry_parallel_iff hLP).not.mp h₂₃)
  · exact LP.existsUnique_tangentCircle_of_not_collinear hLP hpc
      ((LP.toCircleGeometry_parallel_iff hLP).not.mp hpq) hqc
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    have hs : s.1 = LP.lineSet ((LP.lineEquivParallelClass hLP).symm s) :=
      (congrArg Subtype.val ((LP.lineEquivParallelClass hLP).apply_symm_apply s)).symm
    rw [hs]; exact LP.existsUnique_inter hLP c _

/-- Every `LaguerrePlane` yields a structure satisfying `CircleGeometry.IsLaguerrePlane`. -/
theorem isLaguerrePlane_toCircleGeometry {LP : LaguerrePlane P L C} (hLP : LP.IsLaguerrePlane) :
    LP.toCircleGeometry.IsLaguerrePlane := ⟨LP.isCircleGeometry_toCircleGeometry hLP, rfl⟩
end LaguerrePlane
namespace CircleGeometry
variable {P C : Type*}
/-- Canonical `LaguerrePlane` associated to a $\rho = 1$ `CircleGeometry`. -/
def toLaguerrePlane (CG : CircleGeometry 1 P C) : LaguerrePlane P (CG.ParallelClass 0) C :=
  ⟨fun s ↦ s.1, CG.circleSet⟩

lemma toLaguerrePlane_def (CG : CircleGeometry 1 P C) :
    CG.toLaguerrePlane = ⟨fun s ↦ s.1, CG.circleSet⟩ := rfl

@[simp, grind =] lemma toLaguerrePlane_lineSet (CG : CircleGeometry 1 P C)
    (s : CG.ParallelClass 0) : CG.toLaguerrePlane.lineSet s = s.1 := rfl

@[simp, grind =] lemma toLaguerrePlane_circleSet (CG : CircleGeometry 1 P C) :
    CG.toLaguerrePlane.circleSet = CG.circleSet := rfl

/-- Every $\rho = 1$ circle geometry yields a `LaguerrePlane` satisfying `IsLaguerrePlane`. -/
theorem isLaguerrePlane_toLaguerrePlane {CG : CircleGeometry 1 P C} (hCG : CG.IsCircleGeometry) :
    CG.toLaguerrePlane.IsLaguerrePlane := by
  have hcol {p q : P} :
      (∀ s : CG.ParallelClass 0, ¬ (p ∈ s.1 ∧ q ∈ s.1)) ↔ ¬ CG.Parallel p q := by
    rw [hCG.parallel_iff_exists_rel le_rfl]
    refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun h s ⟨hps, hqs⟩ ↦ h ⟨0, ?_⟩⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      exact h (CG.mkParallelClass 0 p) ⟨hCG.mem_parallelClassOf_self 0 p, hi⟩
    · rwa [hCG.eq_mkParallelClass_of_mem hps] at hqs
  exact ⟨fun p ↦ hCG.existsUnique_parallelClass 0 p,
    fun c s ↦ hCG.existsUnique_circleClassInter c 0 s,
    fun {_ _ _} h₁₂ h₁₃ h₂₃ ↦ hCG.existsUnique_circle (hcol.mp h₁₂) (hcol.mp h₁₃) (hcol.mp h₂₃),
    fun {_ _ _} hpc hpq hqc ↦ hCG.existsUnique_tangentCircle hpc (hcol.mp hpq) hqc,
    hCG.exists_notMem_circleSet, hCG.exists_three_parallelClasses 0⟩

/-- Round-trip identity: converting a $\rho = 1$ circle geometry to `LaguerrePlane` and back. -/
theorem toLaguerrePlane_toCircleGeometry {CG : CircleGeometry 1 P C} (hCG : CG.IsCircleGeometry) :
    CG.toLaguerrePlane.toCircleGeometry = CG := by
  refine CircleGeometry.ext rfl (funext fun i ↦ ?_)
  obtain rfl : i = 0 := Subsingleton.elim i 0
  ext ⟨p, q⟩
  simp only [LaguerrePlane.mem_toCircleGeometry_parallelRel_iff, LaguerrePlane.collinear_iff,
    toLaguerrePlane_lineSet, ← CG.rel_iff]
  exact ⟨fun ⟨s, hp, hq⟩ ↦ by rwa [hCG.eq_mkParallelClass_of_mem hp] at hq,
    fun hpq ↦ ⟨CG.mkParallelClass 0 p, hCG.mem_parallelClassOf_self 0 p, hpq⟩⟩
end CircleGeometry
namespace LaguerrePlane
variable {P L C P₁ L₁ C₁ P₂ L₂ C₂ : Type*}
/-- Canonical isomorphism from $\mathcal{L}$ to `LP.toCircleGeometry.toLaguerrePlane`. -/
noncomputable def isoToCircleGeometryToLaguerrePlane {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) : LP.Iso LP.toCircleGeometry.toLaguerrePlane :=
  ⟨Equiv.refl P, LP.lineEquivParallelClass hLP, Equiv.refl C⟩

lemma isoToCircleGeometryToLaguerrePlane_def {LP : LaguerrePlane P L C} (hLP : LP.IsLaguerrePlane) :
    LP.isoToCircleGeometryToLaguerrePlane hLP =
      ⟨Equiv.refl P, LP.lineEquivParallelClass hLP, Equiv.refl C⟩ := rfl

@[simp, grind =] lemma isoToCircleGeometryToLaguerrePlane_pointEquiv {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) :
    (LP.isoToCircleGeometryToLaguerrePlane hLP).pointEquiv = Equiv.refl P := rfl

@[simp, grind =] lemma isoToCircleGeometryToLaguerrePlane_lineEquiv {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) :
    (LP.isoToCircleGeometryToLaguerrePlane hLP).lineEquiv = LP.lineEquivParallelClass hLP := rfl

@[simp, grind =] lemma isoToCircleGeometryToLaguerrePlane_circleEquiv {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) :
    (LP.isoToCircleGeometryToLaguerrePlane hLP).circleEquiv = Equiv.refl C := rfl

/-- `LaguerrePlane.isoToCircleGeometryToLaguerrePlane` is a `LaguerrePlane.IsIso` isomorphism. -/
theorem isIso_isoToCircleGeometryToLaguerrePlane {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) :
    LP.IsIso LP.toCircleGeometry.toLaguerrePlane (LP.isoToCircleGeometryToLaguerrePlane hLP) :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- Carrier equivalence induced on `LaguerrePlane.toCircleGeometry` by `LaguerrePlane.Iso`. -/
def Iso.toCircleGeometry {LP₁ : LaguerrePlane P₁ L₁ C₁} {LP₂ : LaguerrePlane P₂ L₂ C₂}
    (f : LP₁.Iso LP₂) : LP₁.toCircleGeometry.Iso LP₂.toCircleGeometry :=
  ⟨f.pointEquiv, f.circleEquiv, Equiv.refl (Fin 1)⟩

lemma Iso.toCircleGeometry_def {LP₁ : LaguerrePlane P₁ L₁ C₁} {LP₂ : LaguerrePlane P₂ L₂ C₂}
    (f : LP₁.Iso LP₂) : f.toCircleGeometry = ⟨f.pointEquiv, f.circleEquiv, Equiv.refl (Fin 1)⟩ :=
  rfl

@[simp, grind =] lemma Iso.toCircleGeometry_pointEquiv {LP₁ : LaguerrePlane P₁ L₁ C₁}
    {LP₂ : LaguerrePlane P₂ L₂ C₂} (f : LP₁.Iso LP₂) :
    f.toCircleGeometry.pointEquiv = f.pointEquiv := rfl

@[simp, grind =] lemma Iso.toCircleGeometry_circleEquiv {LP₁ : LaguerrePlane P₁ L₁ C₁}
    {LP₂ : LaguerrePlane P₂ L₂ C₂} (f : LP₁.Iso LP₂) :
    f.toCircleGeometry.circleEquiv = f.circleEquiv := rfl

@[simp, grind =] lemma Iso.toCircleGeometry_relEquiv {LP₁ : LaguerrePlane P₁ L₁ C₁}
    {LP₂ : LaguerrePlane P₂ L₂ C₂} (f : LP₁.Iso LP₂) :
    f.toCircleGeometry.relEquiv = Equiv.refl (Fin 1) := rfl

/-- Any `LaguerrePlane` isomorphism induces an isomorphism on `toCircleGeometry`. -/
theorem IsIso.toCircleGeometry {LP₁ : LaguerrePlane P₁ L₁ C₁} {LP₂ : LaguerrePlane P₂ L₂ C₂}
    {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) :
    LP₁.toCircleGeometry.IsIso LP₂.toCircleGeometry f.toCircleGeometry :=
  ⟨hf.mem_circleSet_iff, fun _ _ _ ↦ hf.collinear_pointEquiv_iff⟩
end LaguerrePlane
namespace CircleGeometry
variable {P₁ C₁ P₂ C₂ : Type*} {CG₁ : CircleGeometry 1 P₁ C₁} {CG₂ : CircleGeometry 1 P₂ C₂}
/-- Carrier equivalence induced on `CircleGeometry.toLaguerrePlane` by `CircleGeometry.IsIso`. -/
def Iso.toLaguerrePlane {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    CG₁.toLaguerrePlane.Iso CG₂.toLaguerrePlane where
  pointEquiv := f.pointEquiv
  lineEquiv :=
    { toFun := fun s ↦ ⟨f.pointEquiv '' s.1, by
        have h0 : f.relEquiv 0 = 0 := Subsingleton.elim _ 0
        simpa [h0] using (hf.parallelClassEquiv 0 s).2⟩
      invFun := fun s₂ ↦ ⟨f.pointEquiv.symm '' s₂.1, by
        have h0 : f.relEquiv.symm 0 = 0 := Subsingleton.elim _ 0
        obtain ⟨p₂, hp₂⟩ := (hf.symm.parallelClassEquiv 0 s₂).2
        rw [IsIso.coe_parallelClassEquiv_apply, Iso.symm_pointEquiv] at hp₂
        exact ⟨p₂, by simpa [h0] using hp₂⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [Set.image_image])
      right_inv := fun _ ↦ Subtype.ext (by simp [Set.image_image]) }
  circleEquiv := f.circleEquiv

lemma Iso.toLaguerrePlane_def {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    (f.toLaguerrePlane hf).pointEquiv = f.pointEquiv ∧
      (f.toLaguerrePlane hf).circleEquiv = f.circleEquiv := ⟨rfl, rfl⟩

@[simp, grind =] lemma Iso.toLaguerrePlane_pointEquiv {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    (f.toLaguerrePlane hf).pointEquiv = f.pointEquiv := rfl

@[simp, grind =] lemma Iso.toLaguerrePlane_circleEquiv {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    (f.toLaguerrePlane hf).circleEquiv = f.circleEquiv := rfl

/-- Any $\rho = 1$ `CircleGeometry` isomorphism induces an isomorphism on `toLaguerrePlane`. -/
theorem IsIso.toLaguerrePlane {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    CG₁.toLaguerrePlane.IsIso CG₂.toLaguerrePlane (f.toLaguerrePlane hf) :=
  ⟨fun _ _ ↦ f.pointEquiv.injective.mem_set_image, hf.mem_circleSet_iff⟩
end CircleGeometry
end CircleGeometryLaguerreEquivalence

section CircleGeometryOrderTwoModels
namespace CircleGeometry
/-- Circle carrier of $\mathrm{CM}(0, 2)$: $3$-element subsets of $\{0, 1, 2, 3, 4\}$. -/
abbrev MobiusTwoCircle : Type := { s : Finset (Fin 5) // s.card = 3 }

/-- Canonical Möbius plane of order $2$ ($\mathrm{CM}(0, 2)$) on $5$ points. -/
def mobiusOrderTwo : CircleGeometry 0 (Fin 5) MobiusTwoCircle :=
  ⟨fun c ↦ (c.1 : Set (Fin 5)), Fin.elim0⟩

lemma mobiusOrderTwo_def :
    mobiusOrderTwo = ⟨fun c : MobiusTwoCircle ↦ (c.1 : Set (Fin 5)), Fin.elim0⟩ := rfl

@[simp, grind =] lemma mem_mobiusOrderTwo_circleSet {c : MobiusTwoCircle} {p : Fin 5} :
    p ∈ mobiusOrderTwo.circleSet c ↔ p ∈ c.1 := Iff.rfl

/-- `CircleGeometry.mobiusOrderTwo` satisfies `CircleGeometry.IsCircleGeometry`. -/
theorem isCircleGeometry_mobiusOrderTwo : mobiusOrderTwo.IsCircleGeometry := by
  refine ⟨by decide, fun i ↦ Fin.elim0 i, fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ ?_,
    fun {c p q} hpc _ hqc ↦ ?_, fun _ i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i,
    fun c ↦ ?_, ⟨⟨{0, 1, 2}, by decide⟩, 3, by simp⟩⟩
  · rw [parallel_zero_iff] at h₁₂ h₁₃ h₂₃; let s : Finset (Fin 5) := {p₁, p₂, p₃}
    have hcard : s.card = 3 := by rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]),
      Finset.card_insert_of_notMem (by simp [h₂₃]), Finset.card_singleton]
    refine ⟨⟨s, hcard⟩, by simp [s], fun c' ⟨hp₁, hp₂, hp₃⟩ ↦ Subtype.ext
      (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [c'.2, hcard])).symm⟩
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact hp₁
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact hp₂
    exact Finset.mem_singleton.mp hx ▸ hp₃
  · rw [mem_mobiusOrderTwo_circleSet] at hpc hqc
    let s' : Finset (Fin 5) := insert p (Finset.univ \ c.1)
    have hcard' : s'.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpc]), Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, c.2]
    refine ⟨⟨s', hcard'⟩, ⟨by simp [s'], by simp [s', hqc], ?_⟩, fun c' ⟨_, _, hi⟩ ↦ Subtype.ext ?_⟩
    · ext x; simp only [mem_mobiusOrderTwo_circleSet, Set.mem_inter_iff, Set.mem_singleton_iff, s',
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hx₁, hx₂⟩ ↦ hx₁.resolve_right (· hx₂), by rintro rfl; exact ⟨Or.inl rfl, hpc⟩⟩
    · refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hcard', c'.2])
      simp only [s', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxc : x ∈ c.1
      · have hmem : x ∈ mobiusOrderTwo.circleSet c' ∩ mobiusOrderTwo.circleSet c := ⟨hx, hxc⟩
        rw [hi, Set.mem_singleton_iff] at hmem; exact Or.inl hmem
      · exact Or.inr hxc
  · obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h₁₂, h₁₃, h₂₃⟩ :=
      Finset.two_lt_card.mp (by rw [c.2]; decide)
    exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩

/-- `CircleGeometry.mobiusOrderTwo` is a Möbius plane (`CircleGeometry.IsMobiusPlane`). -/
theorem isMobiusPlane_mobiusOrderTwo : mobiusOrderTwo.IsMobiusPlane :=
  ⟨isCircleGeometry_mobiusOrderTwo, rfl⟩

/-- Non-tautology witness: `CircleGeometry.mobiusOrderTwo` is not a Laguerre plane. -/
theorem not_isLaguerrePlane_mobiusOrderTwo : ¬ mobiusOrderTwo.IsLaguerrePlane :=
  fun ⟨_, h⟩ ↦ absurd h (by decide)

/-- Non-tautology witness: `CircleGeometry.mobiusOrderTwo` is not a Minkowski plane. -/
theorem not_isMinkowskiPlane_mobiusOrderTwo : ¬ mobiusOrderTwo.IsMinkowskiPlane :=
  fun ⟨_, h⟩ ↦ absurd h (by decide)

/-- Degenerate $\rho = 0$ incidence structure on $5$ points with a single universal block. -/
def univCircleMobius : CircleGeometry 0 (Fin 5) Unit := ⟨fun _ ↦ Set.univ, Fin.elim0⟩

lemma univCircleMobius_def : univCircleMobius = ⟨fun _ : Unit ↦ Set.univ, Fin.elim0⟩ := rfl

@[simp, grind =] lemma univCircleMobius_circleSet (u : Unit) :
    univCircleMobius.circleSet u = Set.univ := rfl

/-- Non-tautology witness for `CircleGeometry.IsCircleGeometry` on a nontrivial carrier. -/
theorem not_isCircleGeometry_univCircleMobius : ¬ univCircleMobius.IsCircleGeometry :=
  fun h ↦ let ⟨_, _, hq⟩ := h.exists_notMem_circleSet; hq trivial

/-- Canonical Laguerre plane of order $2$ ($\mathrm{CM}(1, 2)$) on $\{0, 1, 2\} \times \{0, 1\}$. -/
def laguerreOrderTwo : CircleGeometry 1 (Fin 3 × Bool) (Fin 3 → Bool) :=
  LaguerrePlane.orderTwoLaguerrePlane.toCircleGeometry

lemma laguerreOrderTwo_def :
    laguerreOrderTwo = LaguerrePlane.orderTwoLaguerrePlane.toCircleGeometry := rfl

@[simp, grind =] lemma mem_laguerreOrderTwo_circleSet {c : Fin 3 → Bool} {p : Fin 3 × Bool} :
    p ∈ laguerreOrderTwo.circleSet c ↔ p.2 = c p.1 := Iff.rfl

/-- `CircleGeometry.laguerreOrderTwo` is a Laguerre plane (`CircleGeometry.IsLaguerrePlane`). -/
theorem isLaguerrePlane_laguerreOrderTwo : laguerreOrderTwo.IsLaguerrePlane :=
  LaguerrePlane.isLaguerrePlane_toCircleGeometry LaguerrePlane.isLaguerrePlane_orderTwoLaguerrePlane

/-- Non-tautology witness: `CircleGeometry.laguerreOrderTwo` is not a Möbius plane. -/
theorem not_isMobiusPlane_laguerreOrderTwo : ¬ laguerreOrderTwo.IsMobiusPlane :=
  fun ⟨_, h⟩ ↦ absurd h (by decide)

section MinkowskiPermOfThree
variable {p₁ p₂ p₃ : Fin 3 × Fin 3}
  (hx₁₂ : p₁.1 ≠ p₂.1) (hx₁₃ : p₁.1 ≠ p₃.1) (hx₂₃ : p₂.1 ≠ p₃.1)
  (hy₁₂ : p₁.2 ≠ p₂.2) (hy₁₃ : p₁.2 ≠ p₃.2) (hy₂₃ : p₂.2 ≠ p₃.2)
/-- Permutation constructor through three non-parallel points on $\{0, 1, 2\}^2$. -/
def minkowskiTwoPermOfThree : Equiv.Perm (Fin 3) where
  toFun x := if x = p₁.1 then p₁.2 else if x = p₂.1 then p₂.2 else p₃.2
  invFun y := if y = p₁.2 then p₁.1 else if y = p₂.2 then p₂.1 else p₃.1
  left_inv x := by
    rcases (by omega : x = p₁.1 ∨ x = p₂.1 ∨ x = p₃.1) with rfl | rfl | rfl <;>
      simp [hx₁₂.symm, hx₁₃.symm, hx₂₃.symm, hy₁₂.symm, hy₁₃.symm, hy₂₃.symm]
  right_inv y := by
    rcases (by omega : y = p₁.2 ∨ y = p₂.2 ∨ y = p₃.2) with rfl | rfl | rfl <;>
      simp [hx₁₂.symm, hx₁₃.symm, hx₂₃.symm, hy₁₂.symm, hy₁₃.symm, hy₂₃.symm]

@[simp, grind =] lemma minkowskiTwoPermOfThree_apply (x : Fin 3) :
    minkowskiTwoPermOfThree hx₁₂ hx₁₃ hx₂₃ hy₁₂ hy₁₃ hy₂₃ x =
      if x = p₁.1 then p₁.2 else if x = p₂.1 then p₂.2 else p₃.2 := rfl
end MinkowskiPermOfThree
/-- Canonical Minkowski plane of order $2$ ($\mathrm{CM}(2, 2)$) on $\{0, 1, 2\}^2$. -/
def minkowskiOrderTwo : CircleGeometry 2 (Fin 3 × Fin 3) (Equiv.Perm (Fin 3)) :=
  ⟨fun σ ↦ { p | p.2 = σ p.1 },
    fun i ↦ if i = 0 then { pq | pq.1.1 = pq.2.1 } else { pq | pq.1.2 = pq.2.2 }⟩

lemma minkowskiOrderTwo_def : minkowskiOrderTwo = ⟨fun σ : Equiv.Perm (Fin 3) ↦ { p | p.2 = σ p.1 },
    fun i ↦ if i = 0 then { pq | pq.1.1 = pq.2.1 } else { pq | pq.1.2 = pq.2.2 }⟩ := rfl

@[simp, grind =] lemma mem_minkowskiOrderTwo_circleSet {σ : Equiv.Perm (Fin 3)}
    {p : Fin 3 × Fin 3} : p ∈ minkowskiOrderTwo.circleSet σ ↔ p.2 = σ p.1 := Iff.rfl

@[simp, grind =] lemma mem_minkowskiOrderTwo_parallelRel_iff {i : Fin 2}
    {pq : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)} :
    pq ∈ minkowskiOrderTwo.parallelRel i ↔
      if i = 0 then pq.1.1 = pq.2.1 else pq.1.2 = pq.2.2 := by
  by_cases hi : i = 0 <;> simp [minkowskiOrderTwo, hi]

/-- Two points of `CircleGeometry.minkowskiOrderTwo` are non-parallel iff both coordinates
differ. -/
lemma minkowskiOrderTwo_not_parallel_iff {p q : Fin 3 × Fin 3} :
    ¬ minkowskiOrderTwo.Parallel p q ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rw [not_parallel_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨fun h1 ↦ h 0 (by simp [h1]), fun h2 ↦ h 1 (by simp [h2])⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg Prod.fst h), fun i hi ↦ ?_⟩⟩
  fin_cases i <;> simp_all

/-- Existence and uniqueness of a tangent circle in `CircleGeometry.minkowskiOrderTwo`. -/
lemma minkowskiOrderTwo_existsUnique_tangentCircle {σ : Equiv.Perm (Fin 3)}
    {p q : Fin 3 × Fin 3} (hpc : p ∈ minkowskiOrderTwo.circleSet σ)
    (hpq : ¬ minkowskiOrderTwo.Parallel p q) (hqc : q ∉ minkowskiOrderTwo.circleSet σ) :
    ∃! τ : Equiv.Perm (Fin 3), p ∈ minkowskiOrderTwo.circleSet τ ∧
      q ∈ minkowskiOrderTwo.circleSet τ ∧
      minkowskiOrderTwo.circleSet τ ∩ minkowskiOrderTwo.circleSet σ = {p} := by
  rw [mem_minkowskiOrderTwo_circleSet] at hpc hqc; rw [minkowskiOrderTwo_not_parallel_iff] at hpq
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (σ q.1) q.2 * σ
  have hsp1 := σ.injective.ne hpq.1; have hsp2 : σ p.1 ≠ q.2 := hpc ▸ hpq.2
  have hsx {x : Fin 3} (hxp : x ≠ p.1) (hxq : x ≠ q.1) : σ x = q.2 := by
    have := σ.injective.ne hxp; have := σ.injective.ne hxq; have := Ne.symm hqc; omega
  refine ⟨τ, ⟨by simp [τ, Equiv.swap_apply_of_ne_of_ne hsp1 hsp2, hpc], by simp [τ], ?_⟩,
    fun τ' ⟨hp', hq', hi'⟩ ↦ Equiv.ext fun x ↦ ?_⟩
  · ext ⟨x, y⟩; simp only [Set.mem_inter_iff, mem_minkowskiOrderTwo_circleSet,
      Set.mem_singleton_iff, Prod.ext_iff]
    refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ by
      subst hx hy; exact ⟨by simp [τ, Equiv.swap_apply_of_ne_of_ne hsp1 hsp2, hpc], hpc⟩⟩
    have hfix : Equiv.swap (σ q.1) q.2 (σ x) = σ x := hy₁.symm.trans hy₂
    by_cases hxp : x = p.1; · exact ⟨hxp, hy₂.trans ((congrArg σ hxp).trans hpc.symm)⟩
    exfalso; by_cases hxq : x = q.1
    · subst hxq; rw [Equiv.swap_apply_left] at hfix; exact hqc hfix
    · rw [hsx hxp hxq, Equiv.swap_apply_right] at hfix; exact hqc hfix.symm
  · rw [mem_minkowskiOrderTwo_circleSet] at hp' hq'
    by_cases hxp : x = p.1
    · subst hxp; simp [τ, Equiv.swap_apply_of_ne_of_ne hsp1 hsp2, hp'.symm, hpc]
    by_cases hxq : x = q.1; · subst hxq; simp [τ, hq'.symm]
    have hnot : (x, σ x) ∉ ({p} : Set (Fin 3 × Fin 3)) :=
      fun h ↦ hxp (congrArg Prod.fst (Set.mem_singleton_iff.mp h))
    rw [← hi', Set.mem_inter_iff] at hnot
    have : τ' x ≠ σ x := fun h ↦ hnot ⟨h.symm, rfl⟩
    have : τ' x ≠ σ p.1 := by rw [← hpc, hp']; exact τ'.injective.ne hxp
    have : τ' x ≠ q.2 := hq' ▸ τ'.injective.ne hxq
    rw [(by simp [τ, hsx hxp hxq] : τ x = σ q.1)]; omega

/-- `CircleGeometry.minkowskiOrderTwo` is a Minkowski plane (`CircleGeometry.IsMinkowskiPlane`). -/
theorem isMinkowskiPlane_minkowskiOrderTwo : minkowskiOrderTwo.IsMinkowskiPlane := by
  refine ⟨⟨le_rfl, fun i ↦ ?_, fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ ?_,
    fun {_ _ _} ↦ minkowskiOrderTwo_existsUnique_tangentCircle,
    fun σ i s ↦ ?_, fun {i j} hij s₁ s₂ ↦ ?_, fun σ ↦ ?_, ⟨1, (0, 1), by simp⟩⟩, rfl⟩
  · fin_cases i <;> exact ⟨fun _ ↦ by simp, fun h ↦ by simpa using Eq.symm (by simpa using h),
      fun h₁ h₂ ↦ by simpa using Eq.trans (by simpa using h₁) (by simpa using h₂)⟩
  · rw [minkowskiOrderTwo_not_parallel_iff] at h₁₂ h₁₃ h₂₃
    refine ⟨minkowskiTwoPermOfThree h₁₂.1 h₁₃.1 h₂₃.1 h₁₂.2 h₁₃.2 h₂₃.2,
      ⟨by simp, by simp [h₁₂.1.symm], by simp [h₁₃.1.symm, h₂₃.1.symm]⟩,
      fun τ ⟨hτ₁, hτ₂, hτ₃⟩ ↦ Equiv.ext fun x ↦ ?_⟩
    rw [mem_minkowskiOrderTwo_circleSet] at hτ₁ hτ₂ hτ₃
    rcases (by omega : x = p₁.1 ∨ x = p₂.1 ∨ x = p₃.1) with rfl | rfl | rfl <;>
      simp [h₁₂.1.symm, h₁₃.1.symm, h₂₃.1.symm, hτ₁.symm, hτ₂.symm, hτ₃.symm]
  · obtain ⟨q, hq⟩ := s.2; rw [hq]
    fin_cases i
    · exact ⟨(q.1, σ q.1), ⟨rfl, by simp⟩,
        fun r ⟨hr₁, hr₂⟩ ↦ Prod.ext (by simpa using Eq.symm hr₂)
          (hr₁.trans (congrArg σ (by simpa using Eq.symm hr₂)))⟩
    · exact ⟨(σ.symm q.2, q.2), ⟨(σ.apply_symm_apply q.2).symm, by simp⟩,
        fun r ⟨hr₁, hr₂⟩ ↦ Prod.ext (σ.eq_symm_apply.mpr (hr₁.symm.trans (by simpa using hr₂.symm)))
          (by simpa using Eq.symm hr₂)⟩
  · obtain ⟨q₁, hq₁⟩ := s₁.2; obtain ⟨q₂, hq₂⟩ := s₂.2; rw [hq₁, hq₂]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨(q₁.1, q₂.2), ⟨by simp, by simp⟩,
        fun r ⟨h₁, h₂⟩ ↦ Prod.ext (by simpa using Eq.symm h₁) (by simpa using Eq.symm h₂)⟩
    · exact ⟨(q₂.1, q₁.2), ⟨by simp, by simp⟩,
        fun r ⟨h₁, h₂⟩ ↦ Prod.ext (by simpa using Eq.symm h₂) (by simpa using Eq.symm h₁)⟩
    · exact (hij rfl).elim
  · exact ⟨(0, σ 0), (1, σ 1), (2, σ 2), rfl, rfl, rfl,
      fun h ↦ by injection h with h1; exact absurd h1 (by decide),
      fun h ↦ by injection h with h1; exact absurd h1 (by decide),
      fun h ↦ by injection h with h1; exact absurd h1 (by decide)⟩

/-- Coordinate transpose self-equivalence of `CircleGeometry.minkowskiOrderTwo`. -/
def minkowskiOrderTwoTransposeIso : minkowskiOrderTwo.Iso minkowskiOrderTwo :=
  ⟨Equiv.prodComm (Fin 3) (Fin 3), ⟨fun σ ↦ σ.symm, fun σ ↦ σ.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Equiv.swap 0 1⟩

lemma minkowskiOrderTwoTransposeIso_def : minkowskiOrderTwoTransposeIso =
    ⟨Equiv.prodComm (Fin 3) (Fin 3),
      ⟨fun σ ↦ σ.symm, fun σ ↦ σ.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩, Equiv.swap 0 1⟩ := rfl

@[simp, grind =] lemma minkowskiOrderTwoTransposeIso_pointEquiv :
    minkowskiOrderTwoTransposeIso.pointEquiv = Equiv.prodComm (Fin 3) (Fin 3) := rfl

@[simp, grind =] lemma minkowskiOrderTwoTransposeIso_circleEquiv_apply (σ : Equiv.Perm (Fin 3)) :
    minkowskiOrderTwoTransposeIso.circleEquiv σ = σ.symm := rfl

@[simp, grind =] lemma minkowskiOrderTwoTransposeIso_relEquiv :
    minkowskiOrderTwoTransposeIso.relEquiv = Equiv.swap 0 1 := rfl

/-- Non-identity positive witness for `CircleGeometry.IsIso` swapping parallel relations. -/
theorem isIso_minkowskiOrderTwoTransposeIso :
    minkowskiOrderTwo.IsIso minkowskiOrderTwo minkowskiOrderTwoTransposeIso := by
  refine ⟨fun ⟨x, y⟩ σ ↦ ?_, fun i ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ ?_⟩
  · simp [Equiv.eq_symm_apply, eq_comm]
  · fin_cases i <;> simp

/-- Carrier equivalence on `mobiusOrderTwo` swapping $0$ and $1$ and fixing circles. -/
def mobiusOrderTwoBadIso : mobiusOrderTwo.Iso mobiusOrderTwo :=
  ⟨Equiv.swap 0 1, Equiv.refl MobiusTwoCircle, Equiv.refl (Fin 0)⟩

lemma mobiusOrderTwoBadIso_def : mobiusOrderTwoBadIso =
    ⟨Equiv.swap 0 1, Equiv.refl MobiusTwoCircle, Equiv.refl (Fin 0)⟩ := rfl

@[simp, grind =] lemma mobiusOrderTwoBadIso_pointEquiv :
    mobiusOrderTwoBadIso.pointEquiv = Equiv.swap 0 1 := rfl

@[simp, grind =] lemma mobiusOrderTwoBadIso_circleEquiv :
    mobiusOrderTwoBadIso.circleEquiv = Equiv.refl MobiusTwoCircle := rfl

@[simp, grind =] lemma mobiusOrderTwoBadIso_relEquiv :
    mobiusOrderTwoBadIso.relEquiv = Equiv.refl (Fin 0) := rfl

/-- Non-tautology witness for `CircleGeometry.IsIso`. -/
theorem not_isIso_mobiusOrderTwoBadIso :
    ¬ mobiusOrderTwo.IsIso mobiusOrderTwo mobiusOrderTwoBadIso := fun hf ↦ by
  have h := (hf.mem_circleSet_iff 0 ⟨{0, 2, 3}, by decide⟩).mpr (by simp); simp at h

/-- Positive witness for `CircleGeometry.IsIntersectingFamily` on `mobiusOrderTwo`. -/
theorem isIntersectingFamily_univ_mobiusOrderTwo :
    mobiusOrderTwo.IsIntersectingFamily Set.univ := fun c₁ _ c₂ _ ↦ by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  have hcoe : ((c₁.1 ∩ c₂.1 : Finset (Fin 5)) : Set (Fin 5)) = ∅ := by
    rw [Finset.coe_inter]; exact h
  have hle := Finset.card_le_card (Finset.subset_univ (c₁.1 ∪ c₂.1))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.coe_eq_empty.mp hcoe)), c₁.2, c₂.2, Finset.card_univ, Fintype.card_fin] at hle; omega

/-- Non-tautology witness for `CircleGeometry.IsIntersectingFamily` on `laguerreOrderTwo`. -/
theorem not_isIntersectingFamily_univ_laguerreOrderTwo :
    ¬ laguerreOrderTwo.IsIntersectingFamily Set.univ := fun h ↦ by
  obtain ⟨⟨_, _⟩, hb₁, hb₂⟩ := h (c₁ := fun _ ↦ false) trivial (c₂ := fun _ ↦ true) trivial
  simp only [mem_laguerreOrderTwo_circleSet] at hb₁ hb₂
  exact Bool.false_ne_true (hb₁.symm.trans hb₂)

/-- Distinct-point positive witness for `CircleGeometry.Rel` on `minkowskiOrderTwo`. -/
theorem rel_distinct_minkowskiOrderTwo : minkowskiOrderTwo.Rel 0 (0, 0) (0, 1) := rfl

/-- Distinct-point negative witness for `CircleGeometry.Rel` on `minkowskiOrderTwo`. -/
theorem not_rel_minkowskiOrderTwo : ¬ minkowskiOrderTwo.Rel 0 (0, 0) (1, 0) := by simp

/-- Distinct-point positive witness for `CircleGeometry.Parallel` on `minkowskiOrderTwo`. -/
theorem parallel_distinct_minkowskiOrderTwo : minkowskiOrderTwo.Parallel (0, 0) (0, 1) :=
  Or.inr ⟨0, rfl⟩

/-- Distinct-point negative witness for `CircleGeometry.Parallel` on `mobiusOrderTwo`. -/
theorem not_parallel_mobiusOrderTwo : ¬ mobiusOrderTwo.Parallel (0 : Fin 5) 1 := by
  simp [parallel_zero_iff]

/-- Positive witness for `CircleGeometry.TangentAt` on `CircleGeometry.mobiusOrderTwo`. -/
theorem tangentAt_mobiusOrderTwo :
    mobiusOrderTwo.TangentAt ⟨{0, 1, 2}, by decide⟩ ⟨{0, 3, 4}, by decide⟩ 0 :=
  ⟨by simp, by simp, Set.ext fun x ↦ by
    simp only [Set.mem_inter_iff, mem_mobiusOrderTwo_circleSet, Set.mem_singleton_iff]
    fin_cases x <;> decide⟩

/-- Negative witness for `CircleGeometry.TangentAt` on `CircleGeometry.mobiusOrderTwo`. -/
theorem not_tangentAt_mobiusOrderTwo :
    ¬ mobiusOrderTwo.TangentAt ⟨{0, 1, 2}, by decide⟩ ⟨{0, 1, 3}, by decide⟩ 0 := fun ⟨_, _, h⟩ ↦ by
  have hmem : (1 : Fin 5) ∈ mobiusOrderTwo.circleSet ⟨{0, 1, 2}, by decide⟩ ∩
      mobiusOrderTwo.circleSet ⟨{0, 1, 3}, by decide⟩ := ⟨by simp, by simp⟩
  rw [h, Set.mem_singleton_iff] at hmem; exact absurd hmem (by decide)
end CircleGeometry
end CircleGeometryOrderTwoModels
